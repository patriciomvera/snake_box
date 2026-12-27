import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1313607 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126458870415456) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466419) (lf 6241869909) (lf 3342661)) (node (lf 113809185431691) (lf 1679561) (lf 13208400238713586106406) (lf 3342709)) (node (lf 84628054144109948558278664) (lf 14027432077) (lf 64329148424243) (lf 102265050841116)) (node (lf 53328528777233) (lf 5973385237) (lf 1056865) (lf 15369355310))) (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 1482931) (lf 1008927827197264028) (lf 3342675)) (node (lf 10035389081661512728584) (lf 127007486189767) (lf 66528037642313) (lf 3539325)) (node (lf 50029859659795) (lf 114363102478478) (lf 112434528969722038816768052) (lf 102265185058846)) (node (lf 1876137) (lf 65426915254343) (lf 3326221) (lf 131953878499386))) (node (node (lf 1138699) (lf 1414164371814629418) (lf 53332287299617) (lf 3408225)) (node (lf 10403111059) (lf 14027399305) (lf 59930565173291) (lf 9664380944)) (node (lf 6862900449933387776138) (lf 62128917192721) (lf 113643749955258445950943320) (lf 12482723875)) (node (lf 1384615) (lf 66526426882073) (lf 3490079) (lf 16107044931))) (node (node (lf 24740957921293) (lf 4228243487) (lf 133606435250403) (lf 3391851)) (node (lf 17044108140551) (lf 120410416439435) (lf 110016382146554406048989228) (lf 13087473688)) (node (lf 86441664369572064459407374) (lf 50033618231379) (lf 133056612221114) (lf 15704342563)) (node (lf 1053944578863022218) (lf 1117012018828214424) (lf 3326259) (lf 15033172054)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (lf 12550840499) (lf 6510321749) (lf 3424585)) (node (lf 96217938911371) (lf 1876173) (lf 128108608413863) (lf 3424633)) (node (lf 118757524684948) (lf 44535523139655) (lf 13651122102529593851954) (lf 119857237147676)) (node (lf 352291) (lf 14295916693) (lf 3162371) (lf 133052584837166))) (node (node (node (lf 13355786375) (lf 136355146301546) (lf 13355786375) (lf 13355786375)) (lf 2007221) (lf 6510338127) (lf 3473751)) (node (lf 936828446616682632) (lf 1035937878814244998) (lf 136905372803303) (lf 3441023)) (node (lf 50031738707979) (lf 53331750412365) (lf 136905641074869) (lf 10603905054)) (node (lf 10846892702916925472774) (lf 65426781003847) (lf 3522833) (lf 704579))) (node (node (lf 5033287691) (lf 12550824091) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 14161240211) (lf 1663051) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 10478164982626875817996) (lf 132505178595529) (lf 136905574121688) (lf 1597603)) (node (lf 1908905) (lf 66526963769369) (lf 3309861) (lf 16643981379))) (node (node (lf 1171471) (lf 614467) (lf 1876069) (lf 3375473)) (node (lf 47830836371463) (lf 1679437) (lf 1974385) (lf 123155503644696)) (node (lf 10671571094) (lf 63227757748243) (lf 208915800162412) (lf 16241279011)) (node (lf 1360121175480778766) (lf 51133398278171) (lf 3391803) (lf 15704342614)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 16308986035) (lf 6241755165) (lf 3359055)) (node (lf 113810124955783) (lf 47834058006599) (lf 1044962122311188646) (lf 3187075)) (node (lf 17044376608787) (lf 12322848423588720623630) (lf 16309313715) (lf 126454307012636)) (node (lf 1400995) (lf 16443482325) (lf 3293443) (lf 113262180548666))) (node (node (lf 11208417415) (lf 1458326) (lf 6376087583) (lf 3391835)) (node (lf 3422740499) (lf 7047094345) (lf 136904835915945) (lf 83572547584016)) (node (lf 120407194837147) (lf 62128917192783) (lf 8121147495) (lf 15369224222)) (node (lf 11745419399) (lf 103367511432038939215052822) (lf 3326235) (lf 15033172035))) (node (node (lf 10403029131) (lf 12550824091) (lf 15101296856) (lf 3342691)) (node (lf 29139004497941) (lf 50033081278475) (lf 15772442795) (lf 136349106503696)) (node (lf 1302559) (lf 132506252353741) (lf 16712007896) (lf 14630469667)) (node (lf 58827026571307) (lf 136903762026649) (lf 3359023) (lf 123159127523406))) (node (node (lf 43432789811215) (lf 1663171) (lf 958565) (lf 3482023)) (node (lf 10671562903) (lf 6241787981) (lf 1657395039200706640) (lf 128653061865496)) (node (lf 18144022470681) (lf 102158438020455122562727954) (lf 1056863) (lf 102266258800686)) (node (lf 96218677297294) (lf 12765570287955624935450) (lf 3309887) (lf 123159932829786)))) (node (node (node (node (lf 2617319431) (lf 16643981413) (lf 2617319431) (lf 2617319431)) (lf 3825639475) (lf 123709890977949) (lf 3490127)) (node (lf 7600842271574514024582) (lf 47834057990151) (lf 66528037642343) (lf 3416479)) (node (lf 32437539397651) (lf 114912858267791) (lf 66528306159669) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 48934106587207) (lf 3482023) (lf 12483076154))) (node (node (lf 22541666230281) (lf 66524279021593) (lf 1843297) (lf 3539291)) (node (lf 5570453523) (lf 15638012103) (lf 9150634525732254580904) (lf 95667175669776)) (node (lf 120407194820755) (lf 62127843418129) (lf 7986798679) (lf 133051511095326)) (node (lf 1384489) (lf 53332287348809) (lf 3359007) (lf 15435874371))) (node (node (lf 11476885643) (lf 1482909) (lf 1859683) (lf 3457383)) (node (lf 954862087519248530) (lf 129206509478091) (lf 7315742797) (lf 10939990040)) (node (lf 34636696870927) (lf 132506252353681) (lf 1990843) (lf 1876003)) (node (lf 58827831861259) (lf 136903761928345) (lf 3506479) (lf 131955220676686))) (node (node (lf 25840603750407) (lf 11953940565911115726914) (lf 2007269) (lf 3391859)) (node (lf 711652314142883974) (lf 14832738507) (lf 1990771) (lf 86871887822876)) (node (lf 53328528793625) (lf 5973385299) (lf 778303) (lf 11677646894)) (node (lf 1384593) (lf 990912328639266970) (lf 3195205) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 128657893703776) (lf 1138823) (lf 1138823)) (lf 63225878454323) (lf 51133398294557) (lf 3162439)) (node (lf 87420906365063) (lf 1745097) (lf 13208400238163494748198) (lf 3252619)) (node (lf 84628054252200188107210772) (lf 15906611405) (lf 13651122103080490647634) (lf 13087506460)) (node (lf 53328528744465) (lf 7852433429) (lf 8658034801) (lf 126455514972206))) (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 12148170901) (lf 995415378645057692) (lf 3359063)) (node (lf 9731956873) (lf 113812943986823) (lf 66528037642281) (lf 3359103)) (node (lf 32437673615371) (lf 114363102445710) (lf 136905641320661) (lf 10603749406)) (node (lf 1876149) (lf 48934106488855) (lf 3211535) (lf 133053390143546))) (node (node (lf 1006739467) (lf 1414164371814629402) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 12013723795) (lf 15638143177) (lf 59930564976683) (lf 119856431841296)) (node (lf 8043618171440365453450) (lf 123709085573325) (lf 113643749955258445950812216) (lf 12483584058)) (node (lf 11342766217) (lf 53332287332377) (lf 3522847) (lf 16107724912))) (node (node (lf 9887797121271134789642) (lf 1432179320012783646) (lf 8634112179769926238370) (lf 3457387)) (node (lf 47830836387863) (lf 129206509461643) (lf 132507057873101) (lf 113259898847256)) (node (lf 87421577519247) (lf 63227757764691) (lf 8658002013) (lf 15704809578)) (node (lf 1433647) (lf 1117015867454455960) (lf 3178809) (lf 827478)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 12148170899) (lf 6510321741) (lf 3162443)) (node (lf 113810124955787) (lf 1876181) (lf 127008828350631) (lf 3449251)) (node (lf 118757524684936) (lf 44535523139599) (lf 16443662563) (lf 123155772080156)) (node (lf 417827) (lf 14832836821) (lf 3187075) (lf 136351119769646))) (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 12013854871) (lf 6510338079) (lf 3490135)) (node (lf 1204243) (lf 5436416071) (lf 132506789404873) (lf 3473791)) (node (lf 85232590957988797898440714) (lf 62127843434573) (lf 1103514964915290292) (lf 119857371365406)) (node (lf 11745435815) (lf 65426781003799) (lf 3375385) (lf 1597526))) (node (node (lf 2885902347) (lf 1532083) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 14161436819) (lf 50033081294923) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 10537361557) (lf 132506252353743) (lf 16712106216) (lf 13825761358)) (node (lf 15637749897) (lf 66526426767385) (lf 3326245) (lf 16644595832))) (node (node (lf 43431850270731) (lf 680003) (lf 827491) (lf 3408241)) (node (lf 87421443301523) (lf 5436448843) (lf 62129722695761) (lf 10201374744)) (node (lf 10671571086) (lf 63228026183699) (lf 208915800162396) (lf 16241680498)) (node (lf 11142112669538808283150) (lf 50033349713947) (lf 3473723) (lf 16107044950)))) (node (node (node (node (lf 1597587) (lf 16108003440) (lf 1597587) (lf 1597587)) (lf 16308920467) (lf 105180088500219139439820828) (lf 3408207)) (node (lf 113811198697607) (lf 56630151028807) (lf 127558852591782) (lf 3219847)) (node (lf 17044376608779) (lf 12322848423588720590862) (lf 1099011914909499570) (lf 128653330300956)) (node (lf 1466531) (lf 14832803989) (lf 3326211) (lf 12482953274))) (node (node (lf 13355901063) (lf 1360022) (lf 6376054863) (lf 3440987)) (node (lf 5570224147) (lf 99135754527527676485877768) (lf 136905372803273) (lf 85771570872336)) (node (lf 120407060603027) (lf 53331750412305) (lf 8121147479) (lf 126454441230366)) (node (lf 15503581351) (lf 103367511432038389123694614) (lf 3391773) (lf 15033983072))) (node (node (lf 10403045515) (lf 1532085) (lf 15101296848) (lf 3359079)) (node (lf 46731190542357) (lf 99739700883462732043010058) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 18144022454295) (lf 123709085556881) (lf 136905574121688) (lf 14631067738)) (node (lf 32438747488267) (lf 136904298930377) (lf 3408175) (lf 15369617486))) (node (node (lf 43433863553039) (lf 1728707) (lf 1876195) (lf 3506545)) (node (lf 10268893319) (lf 5436448781) (lf 1657395039200673872) (lf 131951596797976)) (node (lf 18144022470673) (lf 981901281160872082) (lf 1056831) (lf 11677491246)) (node (lf 1433769) (lf 12765570287405265141786) (lf 3350935) (lf 15369715802)))) (node (node (node (node (lf 1543626759) (lf 16644874360) (lf 1543626759) (lf 1543626759)) (lf 7852171315) (lf 123709890928797) (lf 3539279)) (node (lf 1187857) (lf 56630687883271) (lf 62129454243913) (lf 3441021)) (node (lf 50029725442067) (lf 113813078204559) (lf 7852679253) (lf 10603487262)) (node (lf 1384611) (lf 65426915254355) (lf 3514795) (lf 15369453626))) (node (node (lf 40133852274697) (lf 1405154423310975000) (lf 53332555800657) (lf 3244381)) (node (lf 10134659219) (lf 13490512009) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 102815008776331) (lf 62128917192777) (lf 2039929) (lf 136350046027806)) (node (lf 2751782921) (lf 66526963769431) (lf 3408159) (lf 15436636262))) (node (node (lf 13624369291) (lf 12483723420) (lf 63229100089443) (lf 3211625)) (node (lf 1237015) (lf 113813212455051) (lf 7315742765) (lf 95667712540696)) (node (lf 86441664369572614550798358) (lf 8855378520966094717072) (lf 1925339) (lf 1876131)) (node (lf 102816082649227) (lf 1117015867454554312) (lf 3522863) (lf 133054732320846))) (node (node (lf 43433863667727) (lf 1646787) (lf 1892455) (lf 3424627)) (node (lf 1253401) (lf 15906480331) (lf 65428794531891) (lf 10469269532)) (node (lf 53328528793617) (lf 6241820755) (lf 1720445434319323198) (lf 119858445107246)) (node (lf 1974441) (lf 1810525) (lf 3227973) (lf 133055537627226))))) (node (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 11289668610479358230546) (lf 6241869901) (lf 3211591)) (node (lf 96217938927759) (lf 1876169) (lf 128108608643271) (lf 3375481)) (node (lf 84628054252200188107210760) (lf 14832738445) (lf 13651122103080490647602) (lf 113260167282716)) (node (lf 1335331) (lf 14564368595) (lf 8658034785) (lf 128654538260526))) (node (node (node (lf 9597689991) (lf 131957099724906) (lf 9597689991) (lf 9597689991)) (lf 16443154611) (lf 6510338139) (lf 3408215)) (node (lf 14026940559) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 50029859659787) (lf 113813011087502) (lf 136905641320629) (lf 13087522846)) (node (lf 125356406538402) (lf 65426915254295) (lf 3375377) (lf 136351925076026))) (node (node (lf 1812062219) (lf 1414164371814563866) (lf 106389051217826615441096736) (lf 3473761)) (node (lf 14161207443) (lf 14564270217) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 1286173) (lf 132505178595533) (lf 113643749955258445145505848) (lf 1597475)) (node (lf 15637749927) (lf 66526426865689) (lf 3178789) (lf 16241279043))) (node (node (lf 112709673787531) (lf 1597507) (lf 8929260084949279064226) (lf 3244397)) (node (lf 47830433718279) (lf 129207314768011) (lf 130307833233612) (lf 10201251864)) (node (lf 87421510402190) (lf 63228026216531) (lf 7852630109) (lf 16107044899)) (node (lf 1360121175480811558) (lf 1794139) (lf 3309881) (lf 1876054)))) (node (node (node (node (lf 1335435) (lf 15704342629) (lf 1335435) (lf 1335435)) (lf 16308936883) (lf 6510321693) (lf 3260747)) (node (lf 113811198697611) (lf 1026937276964864194) (lf 127558852821190) (lf 3473785)) (node (lf 118757524668552) (lf 44535523106831) (lf 16443662515) (lf 10469810204)) (node (lf 811043) (lf 16443449557) (lf 3195139) (lf 12482797626))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 11946737814) (lf 6376087639) (lf 3539287)) (node (lf 1543675923) (lf 7047028807) (lf 132506789404841) (lf 3506559)) (node (lf 87421711769747) (lf 53331750412361) (lf 1117027413064843444) (lf 123155906297886)) (node (lf 11342766215) (lf 103367511432038939215151174) (lf 3424537) (lf 14630469699))) (node (node (lf 5033517067) (lf 1532059) (lf 123709890961617) (lf 3162467)) (node (lf 1220629) (lf 58829979623499) (lf 15906726115) (lf 131951059927056)) (node (lf 14832345237) (lf 123709085573265) (lf 16712106200) (lf 704547)) (node (lf 1400875) (lf 136904298930389) (lf 3260711) (lf 13825130574))) (node (node (lf 25839664226311) (lf 811075) (lf 860261) (lf 3441009)) (node (lf 10268893331) (lf 6241755211) (lf 13577380161132188991568) (lf 15369175064)) (node (lf 10671538318) (lf 102157552558725185994768402) (lf 208915800096860) (lf 16643981347)) (node (lf 11745452199) (lf 12765570287955625001034) (lf 3506491) (lf 16241279062)))) (node (node (node (node (lf 873787397950750854) (lf 16241279077) (lf 873787397950750854) (lf 873787397950750854)) (lf 8929061900174174208146) (lf 123709890978005) (lf 3440975)) (node (lf 113811198828687) (lf 56630687899719) (lf 127008761233574) (lf 3375485)) (node (lf 32437673631771) (lf 12322848423038629232654) (lf 2007157) (lf 131951865233436)) (node (lf 1859747) (lf 9003002018649834406036) (lf 3350935) (lf 119859250413626))) (node (node (lf 13356032135) (lf 11946737814) (lf 6376054815) (lf 3473755)) (node (lf 3422773267) (lf 14027399367) (lf 136905372803241) (lf 86871082516496)) (node (lf 120407060603019) (lf 62127843434513) (lf 7986896999) (lf 128653464518686)) (node (lf 15503515783) (lf 1777753) (lf 3490077) (lf 1876035))) (node (node (lf 11476787339) (lf 1532061) (lf 15101264080) (lf 3408231)) (node (lf 117108525703317) (lf 99740291179273090748661770) (lf 1941613) (lf 86871619387416)) (node (lf 18144022421519) (lf 132506252353737) (lf 1990891) (lf 15033172003)) (node (lf 58827831894059) (lf 123709622395033) (lf 3440943) (lf 126457662455886))) (node (node (lf 25840603750411) (lf 1859779) (lf 1908965) (lf 3539313)) (node (lf 10671546515) (lf 7315628109) (lf 16175145169) (lf 133051108442136)) (node (lf 53328528793629) (lf 1089987672217763986) (lf 974943) (lf 13087653934)) (node (lf 1433745) (lf 14832853195) (lf 3547567) (lf 126458467762266)))) (node (node (node (node (lf 2617368583) (lf 128658296356966) (lf 2617368583) (lf 2617368583)) (lf 7852204085) (lf 123709890863261) (lf 3162451)) (node (lf 10035172900632860393480) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3473789)) (node (lf 50031738724379) (lf 114363102478534) (lf 8121131093) (lf 10940039198)) (node (lf 1482915) (lf 48934106587159) (lf 3547567) (lf 126456320278586))) (node (node (lf 900812294115631238) (lf 1531963) (lf 53332555800609) (lf 3318163)) (node (lf 10403094675) (lf 14564335817) (lf 1925227) (lf 13087408144)) (node (lf 120407194820747) (lf 53331750363153) (lf 66528440393817) (lf 11677319203)) (node (lf 7046766631) (lf 53332287348761) (lf 3440927) (lf 15704342595))) (node (node (lf 13624500363) (lf 4228341807) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 17044108140563) (lf 120410282221707) (lf 7584194637) (lf 102264782405656)) (node (lf 86441664369572614550798350) (lf 8855446076609772716176) (lf 1925307) (lf 15435874339)) (node (lf 129204361715851) (lf 1008925627771322520) (lf 3277107) (lf 136353267253326))) (node (node (lf 81605370651179753903570950) (lf 1679555) (lf 13208400238713586335814) (lf 3506547)) (node (lf 31337759301641) (lf 13758980237) (lf 64329148555347) (lf 10940022812)) (node (lf 18143888220177) (lf 7852433491) (lf 1056889) (lf 123156980039726)) (node (lf 1974417) (lf 6510321755) (lf 3260741) (lf 136354072559706))))) (node (node (node (node (node (lf 1335431) (lf 133055940280416) (lf 1335431) (lf 1335431)) (lf 11289920812058490978322) (lf 6241869853) (lf 3342663)) (node (lf 113810124972175) (lf 1745101) (lf 128108608643239) (lf 3408249)) (node (lf 84122707067016) (lf 1695823) (lf 13651122103080490516530) (lf 10469687324)) (node (lf 319523) (lf 14832804051) (lf 8657969249) (lf 131953073193006))) (node (node (node (lf 11208302727) (lf 133056611369066) (lf 11208302727) (lf 11208302727)) (lf 1482901) (lf 6510338135) (lf 3424599)) (node (lf 14026940553) (lf 927851487757353094) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 50031738740763) (lf 1712209) (lf 134706483601589) (lf 113260301500446)) (node (lf 1368103) (lf 52232641470535) (lf 3490065) (lf 13826023502))) (node (node (lf 2885804043) (lf 11584834533905444192282) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 12013756563) (lf 15638012041) (lf 1630362445917470762) (lf 15369109520)) (node (lf 10478164982626875818004) (lf 123709085573321) (lf 136905641238745) (lf 1335363)) (node (lf 1384585) (lf 53332287234073) (lf 3227941) (lf 16241942642))) (node (node (lf 112159850864778) (lf 581699) (lf 8929278099347788546210) (lf 3285391)) (node (lf 47830836371475) (lf 8634058123378647646346) (lf 131957302001868) (lf 119856968712216)) (node (lf 87421510402190) (lf 50033618214931) (lf 1711438234930479196) (lf 16107462768)) (node (lf 1360121175480811534) (lf 51133398278219) (lf 3359035) (lf 15435874390)))) (node (node (node (node (lf 1597579) (lf 15705350250) (lf 1597579) (lf 1597579)) (lf 12550824083) (lf 6241820701) (lf 3342667)) (node (lf 96217938911367) (lf 1630279) (lf 127558852821158) (lf 3506553)) (node (lf 1269787) (lf 12322848423588720623686) (lf 134706483716275) (lf 15369207836)) (node (lf 1368227) (lf 14564368533) (lf 3260675) (lf 13087752250))) (node (node (node (lf 13355835527) (lf 136355683172466) (lf 13355835527) (lf 13355835527)) (lf 1458342) (lf 6376087631) (lf 3359067)) (node (lf 3422724115) (lf 5973352521) (lf 136904835915977) (lf 3539327)) (node (lf 87421711769739) (lf 62127843434569) (lf 8121147507) (lf 10604027934)) (node (lf 15503532199) (lf 103367511432038939215151126) (lf 3522841) (lf 14631329882))) (node (node (lf 9597722763) (lf 102816351084699) (lf 123709823844560) (lf 3309923)) (node (lf 15944596496403) (lf 58829979639883) (lf 15772442827) (lf 133050571571216)) (node (lf 990878240020267148) (lf 132505178595473) (lf 136905574121688) (lf 1335382)) (node (lf 32438747504683) (lf 123709622493337) (lf 3326247) (lf 119860592590926))) (node (node (lf 25840603766799) (lf 1630403) (lf 893029) (lf 3457393)) (node (lf 87421443301511) (lf 7315497035) (lf 1657395039200706664) (lf 126454038577176)) (node (lf 87421510402190) (lf 102158438002440724053245970) (lf 1056887) (lf 16644333688)) (node (lf 11745419407) (lf 12765570287955625000986) (lf 3522875) (lf 16643981398)))) (node (node (node (node (lf 1006706695) (lf 16242221170) (lf 1006706695) (lf 1006706695)) (lf 1482805) (lf 123709890977997) (lf 3457359)) (node (lf 7600842263877932630150) (lf 56630687948871) (lf 1908841) (lf 3391869)) (node (lf 50029859676187) (lf 114912858300615) (lf 8121131123) (lf 133051376877596)) (node (lf 434221) (lf 52232775721043) (lf 3449251) (lf 123157785346106))) (node (node (lf 13745036271623) (lf 66524279119897) (lf 6375989279) (lf 3490139)) (node (lf 5570256915) (lf 14564270279) (lf 8855486620552901755048) (lf 10939924496)) (node (lf 102815008776339) (lf 62128917192781) (lf 7986896983) (lf 131951999451166)) (node (lf 8486285992611741450374) (lf 53332287348821) (lf 3522845) (lf 1876163))) (node (node (lf 13624270987) (lf 12550840477) (lf 123709823844560) (lf 3424615)) (node (lf 954862087250813074) (lf 120410416455883) (lf 7584194667) (lf 10200834072)) (node (lf 17044242358287) (lf 123709085524113) (lf 1990875) (lf 15033720928)) (node (lf 58827026554891) (lf 136904298930329) (lf 3457327) (lf 128656685744206))) (node (node (lf 43432789794827) (lf 696393) (lf 1941733) (lf 3359091)) (node (lf 10671546503) (lf 14027432139) (lf 132506990739664) (lf 136349643374616)) (node (lf 18144022437905) (lf 1744981) (lf 974911) (lf 113261375242286)) (node (lf 1974447) (lf 14832853147) (lf 3178821) (lf 128657491050586)))) (node (node (node (node (lf 4764852231) (lf 131956831289446) (lf 4764852231) (lf 4764852231)) (lf 7852171285) (lf 1008927827197329564) (lf 3277139)) (node (lf 10035389081661512728588) (lf 98531217821732469624815622) (lf 66527500754985) (lf 3506557)) (node (lf 32437673615379) (lf 936862535504150670) (lf 8121131061) (lf 95668115193886)) (node (lf 1482921) (lf 52232775721031) (lf 3383707) (lf 128655343566906))) (node (node (lf 900812294652502150) (lf 34638576050203) (lf 53332555735073) (lf 3375457)) (node (lf 12013707411) (lf 15638077641) (lf 59930565173323) (lf 113259361976336)) (node (lf 120409073901723) (lf 62127843385361) (lf 66528306077753) (lf 11678277678)) (node (lf 7046897705) (lf 66526426882121) (lf 3473695) (lf 15705071722))) (node (node (lf 15944059559947) (lf 4228341791) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 47830433718291) (lf 129207314800843) (lf 7584194605) (lf 10201096216)) (node (lf 86441664369572614550765582) (lf 1728595) (lf 1794235) (lf 15436374118)) (node (lf 837765199679471754) (lf 1117015867454554264) (lf 3309875) (lf 14630469718))) (node (node (lf 87420906365067) (lf 1745091) (lf 13208400238713586335782) (lf 3309941)) (node (lf 48929945346057) (lf 14832771277) (lf 64329148555315) (lf 95667980976156)) (node (lf 53328528777241) (lf 5704933397) (lf 1056881) (lf 11677769774)) (node (lf 131953073651856) (lf 53332555816989) (lf 3293509) (lf 15369764960))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c61988429061d 0xc82419c2bd0519 0x11f241ac325056a 0x1a9432948378a62) (w 0x20ee35285b89073 0x20f640084991011 0x1bca41fc3c90ddd 0x210641688050792)) (q (w 0x20fe411883f1001 0x19b2421c68b0d11 0x13cc422c6890d16 0x1186230848c908f) (w 0x190a2e8c6a50ba1 0x14c42a048498d16 0x20ec31f484b8932 0x15ea427c15f109b))) (q (q (w 0x18fa428c59f0d46 0x1a9435148538d4a 0x215e2bd863f10ab 0x20e434248598896) (w 0x14c424c884b08fa 0x179e35285e690b7 0xd04364485d8c7e 0x166432c485f903e)) (q (w 0x215642a86848cb3 0x71425d48618af6 0x219617b883290c7 0x1a9433448678646) (w 0xa32435c6a310d3 0x16742e1486d85b6 0x169e32485a690df 0x19a2423c8471095)))) (q (q (q (w 0x21ce0f288718ba2 0x1aba43ac6ad0af5 0x170e2e1857b0b3a 0x21de2eb86710b7d) (w 0x8c243cc28f0645 0x60c225487b81b6 0x14cc3f3487d8682 0x109c3ef487f8a62)) (q (w 0x14e43f74881884a 0x1fc243fc87f1046 0x220644087e1085a 0x1de2441c12702b9) (w 0xc92442c78b0a66 0x7540f3486790ce 0xae424484b8910f 0xd1416d831c9113))) (q (q (w 0x15f428f85689117 0x194e4348652911b 0x17ea447c84509dd 0x104c13c863b0d06) (w 0x1a5c34c86408827 0x18ee1a584548bf7 0x52448c0f102d1 0x1a52449c7ab0e9e)) (q (w 0x1924323459f8b3e 0x185e3388616912b 0x11e440d83d70aa5 0xd5422a489788ea) (w 0x186632486189133 0x11222cfc59f0b71 0x10b439545b9909a 0x18be352862e9137))))) (q (q (q (q (w 0x166c2f6489d8c7e 0x228634c85e8913f 0x227c31b48a38b76 0x1ebc3a98014913f) (w 0x229631786948ea7 0x229e3ab87b30029 0x1d0e3c787430029 0x172c13c85950c01)) (q (w 0x105c1a3828c8b2b 0x1aa6354857a8b97 0x22a63bd80950f9d 0x22ae21784330fbd) (w 0x1f422ebc5990bad 0x52456c8a70116 0x1eac3a787cd0116 0x1f82457c8ad084e))) (q (q (w 0x22bc458c4290866 0x22ce1a1828c915f 0x22d639384350f99 0x22de00780130281) (w 0x22d421b84330e51 0x1f9421687f2916b 0x1d6e3ad80149173 0x1a2c31348bb851a)) (q (w 0x22fe1d885bd117b 0x1a14311c6a50c45 0x13cc2ce86749183 0x231607881069187) (w 0x1852463c59d0bb5 0xc4c1d888c9917a 0x2336311863e9197 0x1702467c6990d2d)))) (q (q (q (w 0x191c22448d18b36 0x7cc0d248d38b36 0x1d3c3bc825311ab 0x176246bc7930fca) (w 0x166e2e081e90b36 0x17063f2874f0349 0x1e923a7c5f704f1 0x1cea46cc7930a66)) (q (w 0x5aa46dc7290a66 0x3ac0b448dd8112 0x10d4213872c91bf 0x22c044877691c3) (w 0x4ec09b875291c7 0x2240b748e5827e 0x2540b748e78276 0x23ae352861091d3))) (q (q (w 0x1a6431848ed8c7e 0x1fba478c62511df 0x15f440448f38afa 0xd9439548f58b02) (w 0x1ffc0d248f78e72 0x196431447578eae 0x23e61d884810cb3 0x154411481c90349)) (q (w 0x64c11748fb8a9a 0x225c47d88fd831e 0x36244bc53b07ae 0x5361138393029a) (w 0xe4e38f84350ef1 0x1f9247dc26f0551 0xa3247fc731086a 0x114c18e827105f2)))))) (q (q (q (q (q (w 0x240e110822e9203 0x240245fc8bf02bd 0x2ec0a649058686 0x4340858451029b) (w 0x1c7c12f8770920f 0x98412e87209213 0x240c46a49099212 0x36247ec8fd0366)) (q (w 0xe3c11380bd0296 0x3c4462890702d2 0x36644d8728817b 0x36421a84310fbd) (w 0x1c9421a87aa81b3 0x241e0d981f09137 0xc8c19082a900ba 0x156447b490b811a))) (q (q (w 0x9d424a48f78abe 0x1264240490d84de 0x24463998737121f 0x244e39d84350fdd) (w 0x1264488865309e5 0x1f32329c7330e6e 0x52488c3b10626 0x5239fc73f0eea)) (q (w 0x1ca23a5c7a70e96 0x238647087e10856 0x245639c845b0e69 0x194e39d85310ca5) (w 0x9840f4887702bd 0x6de0c781b6922f 0x246629c85350fd9 0x1e7439981150e21)))) (q (q (q (w 0x1ab632486ac9237 0x152a2e1c5c302bd 0x8c248ec47508f2 0x1664337491f841e) (w 0x1de41dd878a8b33 0x1c2c20387f08cdf 0xa0c143835c9243 0x248e352865e86bb)) (q (w 0x21142a249258d0a 0x24a61528322924f 0x19ea495c1d50489 0x21a432f467b8d16) (w 0x19de35286768cbf 0x1a5232fc65f098d 0x19dc33446a59246 0x15ac2cb869a925b))) (q (q (w 0x11dc27245978d12 0x24be46786868d13 0x1714498c6910b11 0x75c2e2c1990002) (w 0x24445641d183a2 0x22b628b873a83af 0x1952499c6990cf1 0xf233cc6790d32)) (q (w 0x16240004935858a 0xad447d45898b16 0x24de467866a8b17 0xcc19149398ada) (w 0x24f60d881f09277 0xc8249fc139114d 0xb842c5c3250b16 0x17a434c85d29283))))) (q (q (q (q (w 0x1e940ea878a8bd3 0x16762ce85ee9287 0x11960ca847308c9 0x5b22f7c5e70d29) (w 0x10342b349458122 0x1f4421387cc928f 0x252e1a084f29293 0x13ca308c8690c21)) (q (w 0x1540b54869924e 0x22c44a4405580b2 0x249e06281689163 0x198a4a4c1f70e6d) (w 0x1a6433046638ce2 0x19c61a483228cc3 0x13da4a6c59d0481 0x21c40f3494f8956))) (q (q (w 0x254626a84f690e3 0x17dc30ec6910c39 0x182e348860a92a7 0x255613c82d30bee) (w 0x11542e5c4150b95 0xd2c227495788a2 0x24404a873e92b3 0x257626b856c92b7)) (q (w 0x195a4afc4d709e1 0x105c14646578d16 0x258e1c5828c92c3 0x12e24b2c0950641) (w 0xa3225cc4f70392 0x10544b0496787a6 0x25ae0e4855092d3 0x22ca0eec1dd03e1)))) (q (q (q (w 0x21c427848b3868e 0x256c438c4d703aa 0xc943df878f00d2 0xd2c3e1855b0abe) (w 0x4c137831d064e 0x25b62bc8571001e 0xc7e1a68087063d 0x176a4b7c0950649)) (q (w 0x10b43d545db9186 0x10b444948c38f5e 0x31c11849718ea6 0x25d607a816912e7) (w 0x1b6637086d90029 0x1fc0fc803f0151 0x449885f68dc3 0xec01b893184f2))) (q (q (w 0x40c08280d3019e 0x8a4296403b82fa 0x40e1c3845081a7 0xa320cdc19b0029) (w 0x1fc0b5497786aa 0x115417f845092f3 0xa0414383e112f7 0x1f3c21687cc92fb)) (q (w 0x3040b6497f9156 0x10cc3e9498182d6 0x3d40b449838fca 0x224a4c3c139130b) (w 0x6624c4c74b0866 0xaf422845958b2a 0x10cc3f4498b88a6 0x10cc35f498d8fae))))))) (q (q (q (q (q (q (w 0x3dc3a5498f8d82 0x1ddc21987789323 0x1fac21987d89327 0x1e4c2168794932b) (w 0x9c44b688c2932f 0x1de4216877a9187 0x2666203856c92db 0x266e3f5842d0ff1)) (q (w 0xa9a231c47308c5 0xa1c210499d856e 0xd04225441f883e 0x267e32486728843) (w 0x56c4d0c84d088d 0x10d4071815a9347 0x269e1058230934b 0x1a642dd48d591aa))) (q (q (w 0x26ae0d9822e9353 0x150a4d6c35308a5 0x145c42ac57b10aa 0x215c22349af8a5e) (w 0x26c647786a690af 0xff44d9c57b07da 0x4124dac4250b02 0x24c201cc0390472)) (q (w 0x912082c2cb05a2 0xb4608a89a51146 0x110a272c30309c9 0x26de198831111da) (w 0xfa4dcc4d70989 0x112a014c0290576 0x56a15dc3b1119a 0x18c24ddc12704be)))) (q (q (q (w 0xfc44dd86319352 0xd8449849a9824e 0xf3c14649bd86ce 0xf344b349bf87aa) (w 0x25de1a8897692cf 0x2706167811707e1 0x112a272c4e509ed 0x4540ad49c3909a)) (q (w 0x1b4a4e3c25f138b 0xfc24e4c6b102e6 0x7040f849cb87fa 0x16c0298320939b) (w 0xfbc44e8446939f 0x140c324867c93a3 0x17cc307467d8c6e 0x183e00082d50b26))) (q (q (w 0x13b2323c99f0c8d 0x5aa24dc49b0676 0x2124223499f8262 0xf2422346278c4e) (w 0x274e0e081b69093 0x1ab62bd86ad0c55 0x1a9c2bd49d58762 0x6b60d6823293af)) (q (w 0x1a9a4ecc3fd10ad 0x15ec34bc6970d32 0x9e24edc5670d4f 0x214c22146018c02) (w 0x192431546a38d46 0x15ec34b856c8c57 0x214e2ce86ae8d2f 0x56a4eec5ef0ad9))))) (q (q (q (q (w 0x2114276484d909a 0x1e0c3c384991096 0x27860b4871e93bf 0xc724f1c32709d9) (w 0x110a4f2c321005e 0x27924f3c4ed0c8e 0x6bc24749e98696 0xc744f282a893d7)) (q (w 0x2186430884a8553 0x8bc1188031036d 0x27be108890893db 0x11224f5c4b113d5) (w 0x21ac2bd489d913a 0x193434885f690d7 0x7f435c45f784f2 0xeba4f8c17b0c9b))) (q (q (w 0x159a4f9c643117a 0x27de27689f5926e 0x12342478035054d 0x12524fdc49713f3) (w 0x1522431c48d10c6 0x49c12349fd8952 0xb6616c82a8848f 0x12da4ffc28d1166)) (q (w 0x280e2a88a01838a 0x114a502c5150ad5 0x38c36d4a07864e 0x28261da83d70762) (w 0x110a22bc32708ad 0x9e2466c3b1119a 0x6f425345ff8bfe 0x15ea253c47d0906)))) (q (q (q (w 0x254c13c46a38d46 0x18de324863692a7 0x1e1a429c8530af5 0x21863c1853110c2) (w 0x5b2505c0f102d9 0x214c1214a0d81ee 0x15ec4d883ee941f 0x114c1c584549363)) (q (w 0x284e14b830e9423 0x13da50ac4970a81 0x23041d64a178952 0x28660b889a49183) (w 0x119250dc0710d71 0x654231446584ea 0x8560c9821488c7 0x14aa1b9c27306e5))) (q (q (w 0x654233452b88f2 0xa9e13782a688cf 0x7820efc19103bd 0x9cc1ba41e18322) (w 0x222623a888886eb 0xb9a296c4790a59 0x9c443242e784e2 0x12de23a84b690cb)) (q (w 0x139a25dc4750975 0x22c4ad44e788ee 0x2676137899c92b7 0x212a069c39101a5) (w 0x11b4252484b8b06 0xa7e133829e894b 0xb4a16ac26905a9 0x11c429042d384d2)))))) (q (q (q (q (q (w 0x81e0c582068a43 0x6a2102c18b0409 0x11bc2704187830e 0xdc613583708353) (w 0xdba1b6c26b06d9 0x99c14e436f84d6 0x117e0c6845e853b 0x23820c6c18d08b9)) (q (w 0x10c44dd445d915e 0x77604481dc89c3 0x272a0d6c0f30359 0x161c43e48af884a) (w 0x216e2c1885a90fb 0x2352210c5870841 0x161c4db48d58022 0x26ee20d8450936f))) (q (q (w 0x242a307c2690c1d 0x6240e8490b801e 0xaee21382ba83a3 0xb42082c2690209) (w 0x10944ec426984be 0x26f613589bc85a3 0x279a466c4271199 0x10944e849cb8b0e)) (q (w 0x194e329873293a3 0x2822482c2811209 0x164400049d9886a 0x164e2c980008b23) (w 0x22c6c58d0001 0x171c0cc40018b1e 0x6662e481988b1f 0x9e2131c5f104c5)))) (q (q (q (w 0x17f413c45c78bf2 0xace30482b284f3 0x15ea2e4c6af0af5 0x1a642d9457b8d56) (w 0x16b634585ac8b67 0x16d2159c68b0565 0x17d42d445b58c92 0x16be2fa85ae8b53)) (q (w 0x180a2dbc5f50b6d 0x1a4c2c645f18d22 0x171e34985c68b1b 0x17322c7c6830b1d) (w 0x199c30645cd8cce 0x633380008beb 0x164213cc66704f1 0x18f42ff45918c7a))) (q (q (w 0x16862f985a08bf3 0x173a2d8c5f30b61 0x17cc2f045cf8be6 0x164e2f985928bc3) (w 0x520c7c18f0029 0x65400a419d833a 0x6160c28014832b 0x520c8c1910029)) (q (w 0x1d1c00a41938326 0x17f638e80148be7 0x522ffc75f0029 0x1d9c00a46038ed6) (w 0x183637e80148c13 0x5231ec76f0029 0x1adc00a46498ec6 0x1e00381a4802b))))) (q (q (q (q (w 0x692006c00d0349 0x1d240d240118022 0x117e136845e834b 0x117a0c6c26d0319) (w 0x11ac0c6426d88d6 0x117e3db875a831b 0x119a235c27508c5 0x714444446788e6)) (q (w 0x34e23c80d28ccf 0x6120cac2750329 0x9942f941858e8a 0x6963db81a48be7) (w 0x17fa2fec7250bf9 0x1f1c30145ff8f76 0x18263e186088c07 0x18f2306c7030c19))) (q (q (w 0x1efc324463d8f96 0x5635e80148c93 0x26da341c25d1255 0x10c44d4468b8852) (w 0x1a4e001890a8d23 0xb42134c17104d1 0xa2448242d18b02 0x1aae2a6878a8d33)) (q (w 0x212a357c28f0639 0x125235bc5391182 0x284a35ec2a5036a 0x135c27646fd859e) (w 0x15543c284990e3b 0x1d1c26b89388e8f 0x184a3a4c5550f0a 0xb3c37e83f111de)))) (q (q (q (w 0x1d243c3834b0eee 0x11542aa8785064e 0xe2c20d86ff023a 0x4bc39f474987f6) (w 0x5ac0b680f704b6 0x23ac37e877712b6 0x15543c287470cd2 0x1d7e01682328eb7)) (q (w 0x5b40b480530326 0x185445e83b101b6 0xd2c3bb82970dfa 0x834109875b0f0e) (w 0x114422983b5064e 0x15543c2877513de 0x281c3a346158a72 0x1d6e37e87768e8f))) (q (q (w 0x12e23b1c3270696 0x1e1c3b187678d12 0x15ec30b85990e8e 0xa343c587490c2a) (w 0x1e143bd87750f02 0x14e44b687710aaa 0x90a30ac7830ef2 0xf342a64747823a)) (q (w 0x1e0414686150e93 0x118c2ac85130eea 0x1e2a30ac5550eea 0xa3430a857d0e92) (w 0x114230ac7750f02 0xa3430a838d0722 0x40a30ac7750f02 0x1e041468615070a)))))))) (q (q (q (q (q (q (q (w 0x6da30ac5570eea 0x2f411981c7004e 0x25ec4f783e101e2 0x15543ba84630a26) (w 0x24223a4c615050e 0x314064855902d2 0xa1c3a4876386e6 0x1c0c947498c2a)) (q (w 0x84c0e4876b801a 0x1dd4289854b041a 0x118c3a487630f02 0x185414385550eea) (w 0xfbc08e86fe8e93 0x1d6a3b1c3fb083a 0x1d6e22983270686 0x22843a386ff083a))) (q (q (w 0x14e42bd89d70c2e 0x8043b8877912da 0x118c3c185130ab2 0x1e143bd86150eea) (w 0x8c23b7c7490aaa 0x1dbc1b980c50196 0x96a065c615050e 0xd44229841d0442)) (q (w 0x144c2ac857f0f0e 0x32c2be86aa8edf 0x4744378a188d57 0x5a437f86390e3e) (w 0xd44229841d0ec6 0x15643b8857f0f0e 0xdcc36d80c50192 0x1e2c35583d70ef2)))) (q (q (q (w 0x15c43b7835f0afa 0x1dd423187490196 0x15543bd8615050e 0x218421787768193) (w 0x212a065c3510686 0x127c2ca442f925e 0x8a42964463893a 0x8bc07b89d2893f)) (q (w 0x1aae484852d8462 0x1d6c3a4c3fb0ad5 0x21442bd86950c2e 0x1de44b685390d56) (w 0x18543c185590a1a 0x14542aa87850ef6 0x21ac278475b8192 0x1ede2be878a8edf))) (q (q (w 0x1564229841d04b5 0x14942bf878706a2 0x57230ac6150f6e 0x18543ad47b78c62) (w 0x15fc3c340c98192 0x155c064461586a2 0x1d6e16b82a88193 0x1a438f810f02d5)) (q (w 0x18dc18889c107e2 0xb3c2bd88750c2e 0xc7402b82e690d7 0x1a2427b48898646) (w 0x26e4331857a9183 0x164a482c7850f0e 0x1b6a485c0e901ce 0x36c07883af0782))))) (q (q (q (q (w 0x1a4035816d137a 0xc4435c82990522 0x11541938359061e 0x1de444289d71212) (w 0x27f43c5873d0efe 0x15b426b84d90f0e 0x18bc30b88bd0d2a 0xfc431a863311de)) (q (w 0x106c1c886ff023a 0xb3c3b883fb0716 0x15b445283f09257 0x13c2497c407023a) (w 0x5b249cc6610cd6 0x218c4ce802f0066 0x242449c89b908b2 0x24e63c384d70f02))) (q (q (w 0x1164187828f10c5 0x1e0443a89050c32 0x259c44289391353 0x24bc37f8a071376) (w 0xb3c3b8878709ae 0x155c3bd87771256 0x1dd43c0828d0ab2 0x24e62aa87850192)) (q (w 0x24c24dbc52313f9 0x33c02182990522 0x51c0a4830f0622 0x18e431a85b70c2e) (w 0x101c08e817d07e2 0x4b40da818e9377 0x5b40b4823500a6 0x5ac027814e93cf)))) (q (q (q (w 0x3d40ca4a09825e 0x279e28889e701ee 0x28244f384f513f1 0x13644dd4a1388a6) (w 0x1ae450986ff125e 0x2424229832706b2 0x1cf43b9877f0eea 0xb3c2ac87710192)) (q (w 0x1e142ab877b0eee 0x26f24ddc7790aaa 0x10161f883f3080a 0x1ac38f816b021e) (w 0xa64148806900e2 0xd6418783110d72 0x1cf43bf8453064e 0x275c43a88ef0c32))) (q (q (w 0x1de444286db1376 0x11441c783cf12ce 0x1ddc167892b1272 0xddc06485550f0a) (w 0x15643ba8781051a 0x13c2035c5570ef6 0x166422a892b864e 0x1e1c26b856d0d3a)) (q (w 0x24e61fd863b0f0a 0x11422cfc59f0ad9 0x12842ca49399272 0x13b403080d10946) (w 0x16dc2cc8149028e 0x5f42b686a10d3a 0x1cfa068c407023a 0x144c4318213054a)))))) (q (q (q (q (q (w 0x1e043ba8a0913ce 0x26ee2ac89090192 0x1bfc49782cd01a1 0xc9c1a686b91376) (w 0x1cf43b9877f08a6 0x155c3bd85590ee2 0x1e143c384d70f16 0x24ac22940d18aaa)) (q (w 0x3444288669059b 0x15543c2878709ae 0x24ae243822e81a3 0x2214068834b08a5) (w 0xf3c4b3838d0db6 0x24e41c5838f070a 0xa341bb855500d6 0x155c4b687750f02))) (q (q (w 0x1dc0ac840480d7 0xc3c18882990522 0x56644289a881a3 0xc42202c8ef13ad) (w 0xc9c1ac89399436 0x26ee20389c09353 0x13b44e0c45913f5 0x23ac33086691372)) (q (w 0xdca309c4d70c26 0x89c06b49fb818a 0x2ee0b4814f0176 0x284e07b81b50465) (w 0x2ec097812d0e7e 0x10744d64a1987ae 0x287649b85689437 0x1c39f4a1f89e2)))) (q (q (q (w 0x288e0068a218022 0x24e2512c0250179 0x269249cc32706a6 0x3c44be4a27822e) (w 0x50c10982309453 0x5b402983e5083a 0x24240358a2902d2 0x279c4314a2b8ab2)) (q (w 0x25c002802f0286 0x114c4d683510686 0x5b40b480531456 0x1e043ba89091452) (w 0x15641f2806b0192 0x1e1c26b8696805f 0x27ec08346978f0a 0x96c11082270a26))) (q (q (w 0x12140fe80d3007a 0x279434b84e5095a 0x1ddc442897d063a 0xa1c0648781059e) (w 0xbc2aa878507ca 0x107417f82f907f6 0x275a069c55900d6 0x34c1f888ef110a)) (q (w 0x1bfc08e83fb005e 0x1ac2ac8771083a 0x1ddc167815881a7 0x32419383510686) (w 0xbc2aa878500d6 0x8c2017c0d308a6 0x96a069c21301ea 0x28640ff8159833e))))) (q (q (q (q (w 0xd4c17f830106a2 0x152a4f2c909050e 0x149411085131256 0x2794229841d04b6) (w 0x24244bd80d306e6 0x3dc39f492b850e 0x2ec0b6812f0182 0x24e4188871f00d2)) (q (w 0x1dd44bd83d70c26 0xc9c064802f050e 0x24bc37f830105fe 0x1dc41a18777059e) (w 0xd443c384d70ab2 0x184e2aa878500d6 0x9a40ae84c30b3d 0x12a4272426982e2))) (q (q (w 0x1c7c069895a8987 0x1ddc190806904d2 0x135c497811d059e 0x1de437f84c30f0e) (w 0xfec17c841d0db6 0x1e044bd845307ae 0xbc49586130f0a 0x15541f285590ee2)) (q (w 0x1dba017c06b0192 0x4c438f406b89ae 0x167e0e0822e84d3 0xbc309c5570ef5) (w 0xbc2ab896c805f 0x1e2c1e689b6805f 0xa342bf857d0f0e 0xbc06487810eea)))) (q (q (q (w 0x15f4261878a9257 0x15543c0857f0f0e 0xbc49586150192 0xbc495861508a6) (w 0x21d4468815a805f 0x24ae46786548c2b 0xeba452c8a507dd 0x38c497c3ef11e2)) (q (w 0x24e629783650782 0x5a414780db0765 0x45c22c871f10c6 0xd941f78503021e) (w 0x26de3c5852f0f02 0x13ca318c63107dd 0x15ac34e89e58b32 0x1e1c28b87830932))) (q (q (w 0x474452856a93cf 0x18bc33b89b69433 0x135c2b386950c46 0x28643b8855d0f0a) (w 0x1e1c3c5851706ca 0xfec19389e70ef2 0x115401787890f16 0x106c37f838b12da)) (q (w 0x1e0414684150ef6 0x17e413149b78eea 0x26a42b3829109b2 0x18bc30b8695061e) (w 0xb3c43583ed0c6a 0x1dfc193834b0eee 0xd9450c852f0ee6 0x1e241fd85170ef2))))))) (q (q (q (q (q (q (w 0x12fc2b34263805e 0x12fe46783ed0a06 0x1a14343862f0cee 0x1152435c5170a5e) (w 0x1dc42ae878504c6 0xddc3bc83651432 0x106c37f838b07f6 0x1e2c28b84150ef6)) (q (w 0x1e04146802f0f12 0x15aa131c9b70eea 0x25b413149a9919e 0x1dd43c0828d082a) (w 0x26de47d832284c7 0x98a4f3c0570006 0xa341c583910a9a 0xfba131c7750f02))) (q (q (w 0x14062b587470a02 0x28a62768611061d 0x1cfa515c0e30c29 0x5aa516c0f701ea) (w 0x27e43c14a2f92b6 0x145c26b89de9463 0x28ce24b8a3093bf 0x141c1d7820110f5)) (q (w 0x165e2cb854290f7 0x14bc28189c10a81 0x131433186289383 0xb3c14b845b075a) (w 0x277c3c34a3586ca 0x20e041816c93bf 0x116c42589251371 0x1a443c49258a2e)))) (q (q (q (w 0x30439f48798762 0x28de0bb89a49373 0x183a51cc1c90975 0x98c228460f85de) (w 0x185c47780d09477 0x1e143148625059e 0x2424071855d075e 0x34639e877f0e3e)) (q (w 0x2882314c4071431 0x1e040fc8a1984b2 0x286251ec35b1443 0x28f450cc78103f6) (w 0x1ddc068838f1412 0x98c229832706ca 0xa343bc83cf0db6 0x28ec1da87750f02))) (q (q (w 0x1e2c01787890a5e 0x18bc34a856a81a3 0x15743c282cf07da 0x1bfc20386290ee2) (w 0xd943c5851701a2 0x1ddc01787890ef2 0x1a406d816c81a3 0x22f418883af147b)) (q (w 0x18d631a86330c2e 0xfca51fc52f0d59 0x4140b4810f0c6a 0x36c07180df0e3e) (w 0xeb41d782990522 0xd94297873d0efe 0x28fa31ac7770ef2 0x1e2c1bb863501a2))))) (q (q (q (q (w 0xc9c1e786db076a 0xa3451d826308a6 0xbc3c487750f02 0x137c26e859481a3) (w 0x8e425082cd0c6b 0x1a142a18541046e 0x1cf43b9877f0cd2 0xb36229834b0f0e)) (q (w 0xb34311867710f5 0x1e2c29783770a2e 0xd941e786db076a 0x1e041468a3b0ef2) (w 0x34401787890eea 0x14fc27940d184c6 0x28fe0d781fe859b 0x19a434282cd0a89))) (q (q (w 0x5a2166c6850a82 0x27e2520c10f01b6 0x1e2c3ba89df1472 0x88400882149487) (w 0x125c4fc86ab03f6 0x14bc3c087750a82 0x1412522c02f0f12 0x1e0c355845b0402)) (q (w 0x1e243ba84f513f2 0x28f41d846ab805e 0x19dc3554a3d8626 0x14bc5218a450d0a) (w 0xbc3c48517064e 0x136c2ca46ab8f16 0x1e0c2b4849d09b2 0x8e42a0849713f2)))) (q (q (q (w 0x21543428695046e 0x1dfc3ba86ab10a2 0x145c297873d0ee6 0x16563c5802f0f12) (w 0x1aae09e81390e7d 0x242407181770c29 0xfe408786ab0e3e 0x277c4318317054a)) (q (w 0x16541a6834b0d72 0x156c2af878508ce 0x114c19380d10ef6 0x1e2c297826306ee) (w 0xe141da802f0f12 0x28ec1e786db0ef2 0x3463ba8781051a 0xc5c15286ab07f1))) (q (q (w 0x1e1423389df10c6 0xe4c4c9855b0696 0xed41c2832712da 0xbc3c4845108a6) (w 0x98c3ba8781051a 0x1532068c0d10f16 0x12a42a842638a2a 0x14024efc7830b2b)) (q (w 0x28ea280c407023a 0x1e0414680d1079a 0x101c1f74a3b8eea 0x25ec51d4a43822e) (w 0x19f633e83ec948b 0x291e0a882551211 0x19f42a0845b1465 0x1e1423382cf10d6)))))) (q (q (q (q (q (w 0xd9431487710aba 0x14bc3bb87750ef2 0x1bfc33ec7890a2e 0x28ec435c3fb083a) (w 0xbc52283b50ef6 0x101c33e4a338f16 0x71c0ff467d8f16 0x291c38f8a49817a)) (q (w 0xd4433e86ff12fa 0xbc519845306a6 0x29141da877b1476 0x28ce4d489d68cfb) (w 0x1c7a523c5170a5e 0xd944e04a4b82c2 0xed406587750ef2 0x28ec35488430cf6))) (q (q (w 0x32e01787890a5e 0x28ec065886b08a5 0xbc3c48517076a 0x29143bd867d0f16) (w 0xa7c13b836e8197 0x2dc2c986070c42 0xfb41f8801f008a 0xa6449846079062)) (q (w 0x21ae3c08a228cfb 0x26ca4a9c95306dd 0xc2422149b3859e 0x23bc44a83ad07da) (w 0x1aa44eb8875117a 0xa7e00f829e9383 0x1292511c3310d45 0x21542a08a4d837e)))) (q (q (q (w 0x2946199864c949f 0xd944e04a538886 0x295e297887494ab 0x2782529c89514a5) (w 0x128c2794a5981b6 0x297628b8a3294b7 0x291a52fc4d70acd 0x15aa530c78b07fa)) (q (w 0x19940d44a638a2e 0x159c24b89508353 0x15543c246658a82 0xc4414f830e94cb) (w 0xb3c303868a853f 0x23ac31785550f0a 0x110c29885330c7e 0x1cf43b983311446))) (q (q (w 0x19bc53087890f16 0x1a2e2aa87888c0f 0x1e1c3378a5310e9 0x6c18a4a538c0e) (w 0x9b2533c2990762 0x29a618a84cb052e 0x18141b78277053d 0x2dc000858d0c3e)) (q (w 0xfc41f68045003e 0x23ac317830f0622 0xb3c52884430c7e 0x14c429985550f0a) (w 0x19bc303878714a6 0x1e243c5873d0ee6 0x61a000c3fd14c2 0xc4c24081bb002e))))) (q (q (q (q (w 0x9e4196849d0566 0x195c3b9877f0b9a 0xbc4176830e802f 0x12400d85928377) (w 0x294413bc313061e 0x22141d883ad0166 0x1cf43bc82970cde 0x150424e86010ee6)) (q (w 0x5c30f83710a2e 0xec41bd80b30376 0x22f44218619075a 0x1dfc14b86a910ea) (w 0x1de4000878b0ee6 0x59a00bc66f110a 0x2ce0aa871f0262 0x1dec0aac5570f11))) (q (q (w 0x1aa44218a4e82cf 0x36c03480b28377 0x171c32d81ba8167 0xec405983128377) (w 0x6ec19682910896 0x103420585170dfe 0x1e2c3b9877f02ce 0x19bc3bc80010ef6)) (q (w 0x1aa445e801709d2 0x221443a88950c32 0x29342a140178812 0x96443540b38a82) (w 0x171c32d80b282cf 0x66426f84f08167 0x193c0c685050432 0x296c2a084a10bf2)))) (q (q (q (w 0x210c33d8517135e 0x6ee2bd85990d52 0xa7e27685650a81 0x1dfc25e81bb0d15) (w 0x1e120ddc73d0ee6 0x15ec2cc81bb12be 0x102414f84990f0e 0x166435488430816)) (q (w 0x5c3c383310af6 0x5e3c588850cde 0x141428180b906d9 0x7ec12c800c8377) (w 0x55214fc7811432 0x145c0aa42b38a5e 0x1dec00b878b1466 0x17ec22340178002))) (q (q (w 0xacc00b41558ad6 0x6000877b0f16 0x297a00bc55b0ef5 0xae424742b38a2e) (w 0x21bc0ad42ed892a 0x27cc22342f181b6 0xdb62dc815a861f 0xa1c1b7c97708a5)) (q (w 0x43be87810eea 0x137e16188c0893b 0x12740688355089e 0x3462ad80010efa) (w 0x1e1c24ec4d70ad1 0x1e2c3c4851701a2 0x156c3c289d7119e 0x275c4678749110a))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c3c48517110a 0x262c1fd8a3281a3 0x1e2428b80d10196 0x43be878b060e) (w 0x3462aa80cb910a 0x25dc14084df08a9 0xbc14187810eea 0x344000877d0196)) (q (w 0x150c06886968a87 0xfec4c540d1910a 0x1df4065802f01a2 0x3a408240018002) (w 0x34614b83ac8197 0x170a2a1c29713a9 0x48406545b981c6 0x32e1f783b307da))) (q (q (w 0x4322e3c4610f05 0x13b20a6c10b029a 0x28ea195c32b09ba 0x1736227835506a2) (w 0x181614084ab1181 0x181e46788430cc9 0x58230fc211045d 0x18c40ad407780ee)) (q (w 0x196e0c0864c8c63 0x1312332c8d310e9 0x18144fc468b8aca 0x27e23a4c4670952) (w 0x12a42468749056a 0x1dd42338001060e 0x27562fd856c91a7 0x1dbc4f9c5370ef1)))) (q (q (q (w 0x1e1c19884d71467 0x1df4469c78911a6 0xa5c3bc4a4d8f0a 0xccc3268786949f) (w 0x293c189464d8662 0x1c7c098816b00d2 0x112420686ff14a3 0x21d430b88950c9a)) (q (w 0x29343c185350af6 0x5c3be877b0f12 0x1e0c06d85428c9b 0x1de43a481690a6e) (w 0x1e1c32d86ff0262 0xc1c19384410662 0x1e243ba871f0002 0x5ac03483128883))) (q (q (w 0x1bfc2468131051e 0x5aa2a1c65b0952 0xd418986ab00d2 0x125c247848d051e) (w 0x150c3c384d709da 0x15ea2a1c6170b32 0x1c7c000854313e6 0x103432d86968a87)) (q (w 0x15ec30b8a510dfe 0x11042a187830a6a 0x1df43bd87890c9a 0x5c3c2877508ce) (w 0x123415b89f88883 0x8c4112852a8a87 0x20ca326c0db0a96 0x154217fc38b05fe))))) (q (q (q (q (w 0x138c27b46ab8966 0x1d26257855089c7 0x57a419c52b0a99 0x1e1207fc0a101fe) (w 0x293c23e48d391a6 0x4526c551092e 0x14d4354865708b6 0x1e243be88d30f06)) (q (w 0xcc44af4a4f8f0a 0x14d442886690f0e 0x1a2c0dd4a518f0a 0x187425382970612) (w 0x10242fc874f0cba 0x112c42b832d0652 0x195c428863f08b6 0x275c33086a90cf6))) (q (q (w 0x293c1da89f10a6a 0x234c3c18a5109d2 0x429d87730efe 0x1e14220877d0f12) (w 0x12c42a841bb802e 0x110615f85508613 0x115230ec4510375 0x187420b8a3b0882)) (q (w 0x110600081bb0ef6 0x1876354867b0a05 0x1e0c27684970919 0x1e1c147829709ae) (w 0x114c1938977147a 0xf343ba8781076a 0x18ac30c88510cd2 0x1de429b878510ea)))) (q (q (q (w 0x48c03b468b8002 0xd8c1b4874f0b12 0x27641d782990522 0x1dc4345871f01c6) (w 0x1cf43b9877f0abe 0x1b6c20b82e9076a 0x18ac468846707ae 0x1e044b3855b10ea)) (q (w 0x1de429b877b0eea 0x1e240dd80010882 0xcc413b83b280ef 0x27f408287870532) (w 0x140c2848515016a 0x14dc39e847b031a 0x17e4327860106ca 0x6ee3b9877f0596))) (q (q (w 0x14aa13bc5290a99 0x6ec1f744418452 0x186431586370cf6 0xedc43a86a9136a) (w 0x14dc1b28a550772 0xff425e87890002 0x6ee3bc877d00ee 0xecc065810f14b1)) (q (w 0xa5c1f783b9076e 0x1cf43bf836514aa 0x14d443a86370c56 0x1e0c3bc878900ee) (w 0x1df403b83fd0376 0x1dc43b185cc8197 0x28ec43a86370aba 0x14dc00080cb0d56)))))) (q (q (q (q (q (w 0x6ee03b878906ca 0x173614182871475 0x115e1fd845709e5 0x1a2e00087491489) (w 0x49c4f048d38196 0xecc06d855d0ee2 0x43c4698783052e 0x18ac31b845707de)) (q (w 0x125c42888750cd2 0x40dd85510f0e 0x1e241b285370196 0x2065c77900ee) (w 0x32c52741bb8aa2 0x195c52644578d16 0x1e0c29a845b0d52 0x32c3c2878908ae))) (q (q (w 0x29543bc40cb8002 0xff406583b50f12 0x2794322445780ee 0x234e4f987888d17) (w 0x27ac435445788ae 0x115e22b877c93b3 0x34629a836501a1 0x141c0c6851b0bed)) (q (w 0xa4411882010a12 0x3441d783ad01b6 0x21d4354862b0cf6 0xba41da87730efe) (w 0x14dc3ba878112ce 0x422b877906ca 0x141e03b87890196 0x141a271c97709c5)))) (q (q (q (w 0x43c4f044bd897a 0xfcc06d80e30a0f 0x21d43158637075e 0xd9425e8785059e) (w 0xf5c3bc86db0a6e 0x1dc06583b508ae 0x155403bc0010f12 0x115e4f884468197)) (q (w 0x1e0a25ec5250a99 0x272a28dc7790a72 0x21aa4e5c33109ae 0x146a4f0c513041a) (w 0x125c4e587870952 0xff41da87850002 0x1dc285854a8a37 0xaf430249cb8002))) (q (q (w 0x146c4e5854293fb 0x32c3bc85390f06 0x146e3ba83070efa 0x18bc41883a907d9) (w 0xcc4221863f11d6 0xea41d08a288753 0x12a43c3833109ae 0x1e0c1fe82cf092e)) (q (w 0x43bc81bb0a72 0x32c3be851b0f0a 0xea62fb826c8743 0xe8603b83a10c25) (w 0x12c022864f14d1 0xcb419489bd0bf2 0x19842218a67115e 0x18fc30c862b0c6e))))) (q (q (q (q (w 0xb3c428887513ae 0x27041b080cb0f0a 0x1dcc3bf83fd0ef2 0x1df403b84f90e7a) (w 0x1c72065c3b50742 0x32c309451b8662 0xc9c4a840cb80ee 0x18fc34a84430ace)) (q (w 0x146c53245f787fa 0x12a442887870cd2 0xe8403b8001092e 0x74498451b8efa) (w 0xd9c1968329008a 0x1bf4457831506c2 0x18641fe82cf1366 0x299414b88750c6e))) (q (q (w 0x1e0c32b82970902 0x1dfc24b851b0d52 0xe8403b873d0ee6 0x32c0dd40458efa) (w 0x171a022c779008a 0x184a065c28f052e 0x1152022c077008a 0x11401782bf07a6)) (q (w 0x15420ddc00100ee 0x1dc022802f07a6 0x1aba000c1bb0002 0x26d41d680458592) (w 0x110c193877906ca 0x214443a863f0c56 0x1ddc3c483b511a6 0x21c0b540778002)))) (q (q (q (w 0x49c18ac71f0377 0x1141f64329821e 0x116311862f075a 0x141a00bc077002d) (w 0xebc1f780db02a6 0xb4443a862b0c6e 0xed43bc853706ca 0x1de03b877a82a7)) (q (w 0x1bfc35c8a091441 0x60c1c5838f0e3e 0x1b6c1ee817902fe 0x12a434b432d8efa) (w 0xcb41e8828d0eb6 0x43bb87810eea 0x110c19388570586 0xed43be88510c7e))) (q (q (w 0x5c03b87790a6e 0x6ea00bc7890efa 0x1c7c37f86b90262 0x1de0bc817f0306) (w 0x1b6c1e884410a95 0x43bb832d80ee 0x1dec3bc853710ae 0x54e1da878902a6)) (q (w 0x1932026c04d12a9 0x1b6a1d0c8c1050e 0x5c0a945078306 0xadc15440178efa) (w 0x28142a64153863a 0x5c46988510d2a 0x98e1318566802f 0x125c254871d0f0d))))))) (q (q (q (q (q (q (w 0xa6c23e451b8aa2 0x2d42a48589092e 0x116c28185090a2a 0x1e1c26b8262816b) (w 0x214434a85510952 0x60422442638f0a 0x80411745098682 0x1abe32384f08b8f)) (q (w 0x5c3c58a470f11 0x1a8e19386a2802f 0x21444218a150bed 0x181c32145f78d52) (w 0xd9402246078c82 0x1c760758a2e8dfb 0x2752418c555002d 0x292a457c78509ae))) (q (q (w 0xb241908069010e 0x18bc1f783f10756 0x15b4350869510de 0x1dec2ac87710652) (w 0x234e00087770aae 0x19fe2fc867f0a41 0x1e1426b88d30d2d 0xd0435c87790f0e)) (q (w 0x20c44578443064e 0x20c63c380170efa 0x258a14ec01f0539 0x221434b48af85f2) (w 0x23ae00b85550a76 0x254643a863707e1 0xc9c1a088d30d71 0x154428a849713ee)))) (q (q (q (w 0x15543c284d70a9a 0x1e1c2aa877904c6 0x1de2131c78b076a 0x1e0c2aa86970a72) (w 0xb8c190426384c6 0x5c131877c91a7 0x13da131c8eb1062 0x220c38f483185f6)) (q (w 0xb6c19080690116 0x2556502854a91d7 0x1df42238641119e 0x142c4ec49638952) (w 0x1e0c254854b0a4a 0x98c00b87790a72 0x1ae41a788c09367 0x1b6c1ee8183050e))) (q (q (w 0x22c50c49b58efa 0xbec38f83211383 0xa341a284f713e2 0x196c37f89b507a2) (w 0x1dd42aa89fd12c6 0x5c00087770f02 0x258e13184a90efa 0x60c4ad80eb0db5)) (q (w 0x1ae40b4816b136b 0x43c09383290e3e 0x18dc0a982c907e2 0x111c2218875064e) (w 0x21443b8877b0c7e 0x1ddc3ba85590aae 0x1df44d989630002 0x148c2a64963802e))))) (q (q (q (q (w 0xd2425988c09367 0x14e44ef49cb851a 0xb6614082d893b3 0x1bfc4ad80eb0175) (w 0x196e32d816902d6 0xfc422b810f0e3e 0xb2417c82fd0ef6 0xa0414382a90eb6)) (q (w 0x155c17344578eea 0x272c14182a913ce 0x18fc31b84571397 0x165442b885110ea) (w 0x27642aa87810eea 0x1a8c00087770ef2 0x1df44b1877913b2 0x27222bc263002e))) (q (q (w 0x18c32d801d0032 0x47438f86b90b26 0x1dc409383290252 0x168439e87730ab2) (w 0xe6424b8481021e 0xfb41f884f706ce 0xbe417d82fd09b6 0x18042b6877b0592)) (q (w 0xa1c174875b0552 0x1dcc3bf87750502 0x1e0c3bc83b70772 0x1a5431b86571396) (w 0x214443a86a90b4a 0x1dd42aa87850b2a 0xed43bc89d90f02 0x6600087770f16)))) (q (q (q (w 0xd141a489b30519 0x1dd422b83b50032 0x1ddc00b877d0f02 0x66131878b0002) (w 0x278200ec53110a1 0x16c0b54063890a 0x1a2217ec3250253 0x286437f432985f6)) (q (w 0xb241f8811d068b 0x43bb88eb063a 0x144c2458234876f 0xec439f821301b6) (w 0x23ac1db828f054a 0x15643b880010eee 0x8ca1dbc5570ef6 0x199c14783b101b6))) (q (q (w 0x14541db88c11112 0x181c43786230c5e 0x1ddc223864b0c7e 0xede2ab853b0002) (w 0x7f435c81810689 0x4b437f43459116 0xc840c0895b02d2 0x27c417d86b90e3e)) (q (w 0xc8222bc4f703fa 0x115c17d86b9136a 0x18a22bc4f703fa 0xa1c24f8457095a) (w 0x14ec1a289f10e3e 0x278428a85f680c7 0x230444484ad090a 0x43bb83b700c6)))))) (q (q (q (q (q (w 0x14ec33788850ef2 0x18e2ab877b0aaa 0x256a1a2c3451111 0x49c190871f124e) (w 0xfb41f782c9021e 0xa3c1d6862511de 0x11431f8447068a 0x1dc43bd806306be)) (q (w 0x43bb85590aae 0x14ec33788850ef2 0x20c446040458aaa 0xca619484b880c7) (w 0x1e043ba80450552 0x155429d80010eee 0x14ec442866f0d46 0x222415c88c0808b))) (q (q (w 0xd2414085570aaa 0x5c3be8045068b 0x64000877704c6 0x131c24d804c802f) (w 0x15ec48286610b32 0x1dfc29a845b13ae 0x1e1c26b80010ee6 0xa742e140198f0a)) (q (w 0x11635488bd0762 0x48c264804902b9 0x242c022404983b2 0xcec300874f0be2) (w 0x11620584090876 0x1dba026c3bb0895 0x19844378049008a 0x1de429b89d70b92)))) (q (q (q (w 0x1dfc3c384d70032 0x1024000873d0ee6 0x1e142af87710816 0x5c1fe877b0ab6) (w 0x125c46040458efa 0xc8414782d708fa 0xb4c26242638646 0x1354305845b0092)) (q (w 0xc9c27b874f0166 0x150422584970562 0x1984421886f0c7e 0x275c35485c910a2) (w 0x1263c5851709d2 0xa1c147864d0761 0x119c25488c1091a 0xa763c485370eea))) (q (q (w 0x180415582b108f9 0x3a407381230b26 0x98c03485c302ba 0xc9c14e878308b6) (w 0x195c437863f0896 0x1aa42e48851117a 0x1ddc39e87730efe 0x1e2429b87850002)) (q (w 0x10243b9877f0092 0x157c3b880010816 0x1dec2ad80450f0a 0x14dc3be801707fa) (w 0x2d2024c7890ef2 0xe641d186150246 0x146c3c1845b094e 0x15ec49986570b32))))) (q (q (q (q (w 0x1dcc3bf89d70d52 0xeec1da85370e7a 0x17e432e83b90cde 0x12421d83b90e9e) (w 0x1e1402284e90ef2 0x1dfc2af855b0ee2 0x1dec20584090ee6 0x1e243be801707fa)) (q (w 0x150415880b2808b 0x12631f86850896 0x1e1c26b83410edd 0xe8205ac5370f0a) (w 0x18ac22583b1064e 0x14dc42888750c7e 0x123414784a90f12 0x2d43ba84670952))) (q (q (w 0x1de409881bb0d72 0x103437f80450e3e 0x1dec2ad80010eee 0x1df400b83fd0f12) (w 0xfe418d816e81cf 0xec4074c35f01b6 0x125c156887b091a 0x1dcc3bf85410166)) (q (w 0x256a14ec47b0a6e 0xaae0988323130a 0xa3c1d880e90759 0x225422583270556) (w 0x188c33b829d0d1e 0x39c3c585170092 0x119c3b9877f08f6 0x2d427485370eea)))) (q (q (q (w 0x1de409881bb0d72 0x103437f80450e3e 0x156c000877707f6 0x102420587890ef6) (w 0x1263be801707fa 0x164c16481d90995 0x39e147829b063a 0xec401081bd030d)) (q (w 0x2ac073848308fa 0x98c300895b0b9e 0x195c2258327067a 0x1aa431f862b0cc2) (w 0x116c428887513ae 0x1dcc3bf80490f06 0x1e142af87710e7a 0x6ec35c80b50a6e))) (q (q (w 0x11438f87790262 0x43bb840d0dfe 0x102c3c4877b0ab6 0x1df400b83fd0812) (w 0x1b6c38e81688043 0x1ddc3bc8021077a 0x11438f81310002 0x103437f83fd0ef6)) (q (w 0x1dec2ab877d002e 0x8600b877d07fa 0x11624682c310c5 0x1261a0868b0841) (w 0x28ca055c32d0aa1 0x135c3c48021087e 0x1dec2ad87850f0e 0x2d63be801707fa)))))))) (q (q (q (q (q (q (q (w 0xfe2055c4a90155 0xd7c16b89f104d2 0xab424b83ad1182 0x18ac42180b30a82) (w 0x1dcc3bf88750d52 0x1024010843d07f6 0x1ddc20686ff0816 0xff43bd855b0002)) (q (w 0x2ce274877d002e 0x53c4f8831500cd 0xb8416b828d01aa 0x1b6c3c0877507f2) (w 0x2cc3bc406780ee 0x11ec055878b0a2e 0x1dec010878913e6 0x1ddc3be801707fa))) (q (q (w 0x256a03bc0b50002 0x5ac0b48067018a 0x1ae40bd871f0262 0x2d403b834f0692) (w 0x103437f802107f6 0x1df400b83fd0ef6 0x1c7a033c0010eee 0x1c7a03bc9f11382)) (q (w 0xd3c35c817b133e 0x1aa432b807704c6 0x1e0c29a801908b6 0x10242ad878500ce) (w 0x8420686ff0816 0x1df400b83fd0ef6 0x663c480010eee 0x1df400b83fd0c25)))) (q (q (q (w 0xd941d740178032 0x861b283ac8033 0xfb41b285590f11 0x57c3b885bb11de) (w 0x1de438f80e30d22 0x1e2428b886080cf 0xed42aa84cf008a 0x1734459831d0f16)) (q (w 0x1e040008777002e 0xadc44481fd0eea 0x114c51d89670832 0x173445984551436) (w 0x1dd43c080010eee 0x22cc2294077802e 0x43bb80170b9a 0x2612055c7750f02))) (q (q (w 0x2d64ad80b3825a 0x1b6c3bd83fb00ce 0xc8c0348419137e 0x115415b831d0592) (w 0x22cc055841d1476 0x43bb80170b9a 0x1c7a033c7750f02 0xc8c0338177016a)) (q (w 0x11544df82b70db6 0x43bb85cd1166 0x1dc35c87750f02 0x5c055841d1476) (w 0x14dc356802080cf 0x108c34c828f0ef2 0x22cc22a8453076a 0x43bb80170b9a))))) (q (q (q (q (w 0x19c3bd87750f02 0x2ae44f824480ef 0xadc05ac3f50639 0x173445984171476) (w 0x1e040008777002e 0x22cc22980770eea 0x43bb80170b9a 0x1a5a06ac7750f02)) (q (w 0x1de429b83fb0ab6 0x1e042e688b3089e 0x5c00087770eea 0x2d2073c07701aa) (w 0xe642a040b58542 0x19ec42188370a06 0x125c22d86a90cae 0x1e1430284e50f06))) (q (q (w 0x1aac3c585170ab6 0x28ec07387790a6e 0x1dc06a844f082e 0x1ddc00b85cd1166) (w 0x1de3ba87810002 0x1734459842308a5 0x1dd43c080010eee 0x1e24017828100ce)) (q (w 0x1e242ab801700ee 0xadc444400180ee 0x19e2c0877c802f 0x114c3b182530ee1) (w 0xd94068862511de 0x1dd41da89670ef2 0x3243c487830f02 0x12d443584b30952)))) (q (q (q (w 0x15fc3c3857d0f16 0x1ddc3bd84550002 0x28c203bc00100ce 0x1e243c28467146a) (w 0xf3429284e30ef2 0x152c1da83d312ce 0x13540fd886b0aa2 0x1e043ba807709ee)) (q (w 0x19c3bb877b0ade 0x15f43c5857f0f0e 0x1e1c27a80778002 0x1542064c0010afe) (w 0x42be878b079a 0x1e1c03b89770192 0x19c3c087750afe 0x1edc4dd40678002))) (q (q (w 0x3262ce824480ef 0x54a068c5810001 0xbe406ac303142e 0x1e043ba896708a6) (w 0x1e1c1a5857d0f16 0x1df403380010afe 0xe442a640e781a2 0xd2c073845481d3)) (q (w 0x4033857f0f0e 0x8c2033c0d10efa 0x12a424640e7842a 0xf3420b836e830f) (w 0x15f43c3878b12ce 0x1df43c087750afe 0x346033800101a2 0x1e2a0ddc34312cd)))))) (q (q (q (q (q (w 0x15fc2be87870d56 0x113c20a8417051a 0x1e043ba85810efa 0x6f606880670002) (w 0x1e1c4bb841508a1 0x6f43c087750afe 0x16043be80d100ce 0x134c2b040018002)) (q (w 0x4f402d805900cf 0xe140b584e70a26 0x1cfc1ee807f050e 0x121c0da80f501e2) (w 0x884484822f0462 0x12dc43581ff04a6 0x3462a382c30392 0x6f620689d5088d))) (q (q (w 0x28e2068c0d10001 0x2552068c0d10586 0xe3429541d98ae6 0x8ba134c54b04c7) (w 0x1abc210429d93de 0x8a42a542ab8682 0x8cc07a821485a7 0xc5648482d7845e)) (q (w 0x111c32088cf03b1 0x95437f840d0302 0x7040fc83150d72 0xb4c1da857310d6) (w 0x10340aa41d98002 0x10340c08154862b 0xc6e2b98a1e82ab 0xaec3c280cb11c5)))) (q (q (q (w 0x4bc0c184d702d6 0x1de439f86db0636 0x8cc06d80f701e2 0xd040aa86ff01a6) (w 0x7040fc829d0d72 0x7642a5851510d6 0x42bb857305a6 0x3441da877d0f0e)) (q (w 0x21ac0e082d68197 0x34612a82591212 0x76636d80871415 0xcc40bf89090eee) (w 0x21ac221844704a6 0x1ae434f81f9112a 0x1bfc20681550ad6 0x15cc3c4851701a2))) (q (q (w 0x3461da85550002 0xaaa16bc499108d 0x8cc35c80f10a0e 0x242443581c103f2) (w 0x42b9825504b2 0xa944e789b8865b 0x21c191816b02da 0x1e0c3bb86b90e3e)) (q (w 0xc9c198834102ea 0x13bc27884470932 0x1a7434f8599112a 0xcb437f840d0ada) (w 0x15cc068878509ae 0x1e2c3be83b50002 0x145c2cb40d18f0e 0x342196c5770ae6))))) (q (q (q (q (w 0x147431a40cb8196 0x15cc53140d18a3e 0x1b6a19ec641119e 0x8e40ec43999416) (w 0xd0431a87770d72 0x13bc2a283310676 0x1cf43b9877f09e6 0x76625185770ae6)) (q (w 0x15cc25182390a89 0xa743c443a18aee 0x7042a9878b0a2e 0x2424129886b0392) (w 0x13ca14ec5150002 0xe8e2b9833b0942 0x14741d181d901a1 0xa742a6878b0a3e))) (q (q (w 0x210c2b5856d0a2a 0x19043218599119e 0x1cf43b9877f0c8a 0xe620ecc0010ae6) (w 0x242437f808702fe 0x7e4435825304b2 0xcc41a087770d72 0x15cc0ec84470886)) (q (w 0xe241fc41d98002 0x1cfc504805701ae 0x5a44c280f10056 0x964484899f0262) (w 0x10343bd86ff04aa 0x21aa14ec3fb07fa 0xe262a6822912d6 0x5b40e380a303fd)))) (q (q (q (w 0xe2433743998216 0x1e1c000829d03b2 0xa7608e83ee83b3 0x1df21c4c24b045d) (w 0x18d2065c0cb03b2 0x164a0ecc4a10946 0xa321d1c11f0246 0x21421dbc41d0836)) (q (w 0xe141b943b98a6a 0x10ee1c5896087db 0x22fa0f0c1e103e1 0x138c4b3443d81c6) (w 0x210c2a04457879a 0x121604a83228903 0xb9a24dc38513f5 0x23c41d6449f85ee))) (q (q (w 0x23b418843ad87e6 0xf7c14183e2894f 0xf8e1a6845287bf 0xa605481c70051) (w 0x62256c8431095 0x47434140198a6e 0x27f426183e08967 0x10c40ae44c58716)) (q (w 0x60437c44c9822e 0x141e2a8873a89c7 0x257228dc5570e71 0xfe22a9c6830bde) (w 0xc7419282ff00a6 0x24b427642ff85c2 0xd261a4831c89db 0x13ba2cbc6790a05))))))) (q (q (q (q (q (w 0x7a22d0c5710b32 0x168434e45cf8bb6 0x176e2a8883c8b43 0xc8a2f7c0c30325) (w 0x31c11a449f893e 0x17de0d982328be3 0x6460c8818f03e1 0x181e137827112dd)) (q (w 0xbf2305c97302dd 0x17a412242fd8116 0x184e09e893e8bd3 0xc1c4c281d702d5) (w 0x24450641d791c2 0x23840eb86130c87 0x11720ebc8b11102 0x261c47088b10122))) (q (q (w 0x238222ec8e11102 0x5aa326c45d02da 0x3dc4494657827a 0x109c44088e10cae) (w 0x261c326845d03ae 0x39a0ebc88111c2 0x39e11981b7033e 0x15c4259840713b9)) (q (w 0x193622d850288bb 0x206a32dc40d0aa5 0x231c0f24667923a 0x132c33086548cdf) (w 0x1cc0f444838906 0x19e63af80e68cab 0x224a344c0f70bdd 0x5bc345c0f701ea)))) (q (q (q (w 0x9040d385c68d1f 0x171e463859d03ca 0x1a261198689045d 0xb9a151c2a30ce1) (w 0x2444944671899e 0x1a7e4ba80d88d2f 0x1d4c048803102d9 0x25fc06c86890d3e)) (q (w 0x25c234fc42d0f5e 0x1a8e06c80f701ea 0x75c22881bb08a5 0x15d62ba864c8d5f) (w 0x96a15cc2b911f5 0x7fc0b5819f11ca 0xc0f1842d09d2 0x25fc06c869f0116))) (q (q (w 0x21b2326c09b028a 0x114c190838b056e 0x75c1a5832308aa 0x1c74326899a8e3b) (w 0x1a7c04588b90f5e 0x193606c842d12fe 0x1b0c1a68029063d 0x5ac02d80510c9a)) (q (w 0x22c21681d701f6 0xa64bf80d90d3e 0x25fc06c808b1415 0x1a7c21680290dce) (w 0x1936097816a8053 0x1a7c04580290e12 0xa6216897f01b2 0xbf402c890711f5))))) (w 0x1a8c34fc16b0006 0xa4454896d02da 0xd1c21688ab01b2 0x38ec97f03ae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(11,70730204205267426326708425),(12,103367400751576146292432918),(14,15237587132163759521854),(16,846786654426053264943509856326),(20,119853143482415),(23,1094498417932353582),(28,693282995252667918627511648273),(29,3122240455364105195389349438561857214248787978),(34,74962256293719262833090758),(36,316946806048821131826755272721),(38,871548477747684348347026112544),(42,11476918411),(49,1085496168627699915),(51,73148719967821232088760490),(53,38689980168235117118619710),(59,17780331215454958779525266803148406798),(65,87421241925767),(85,1562783159517790234),(89,10671595667),(90,8523391177981945307337),(93,66498742214450520209424524),(94,123705729687688),(100,1950092727471652890),(101,1080987067548942382),(104,2454461274167221145002836253540386),(105,16308756627),(106,5050916745209359846354154501521602),(108,14631026783),(115,73148498426724169733521542),(116,136904030486741),(127,389328223416177169592833030571921693089806),(129,123709555384531),(130,2028466290842674116885172300431366),(148,111611101692043),(166,121510531637384),(169,8486479669388635619522),(170,38689906309194081013833745),(172,12483633308),(179,95668787191854),(194,80273610948643),(195,1121528813870399686),(198,194620672491619),(199,873790146729820294),(200,7158124910807975280774),(201,873796743799586950),(202,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(206,873797843311214726),(210,13087703208),(212,14610325769466728251436),(214,11342651527),(219,1035923583082487942),(221,75264044999737504878420162),(222,38689611161288901661032477),(232,2170465435547780508135207559380998),(235,1835103),(236,2454451369437833468400015279292450),(238,1058442130840871051),(239,102266259726474),(240,8633913992245169733770),(258,1378133375302656018),(259,1378164161628233746),(266,1089973376486105234),(291,94904034426425421198606367),(305,134706416525492),(308,1121529363693248692),(310,194621209362531),(315,136903694917813),(316,14794739153262386675778),(334,104575551798932480008347677),(335,132502829375534),(337,1085481323139809415),(339,113263121064070),(340,8486439136441897910466),(341,316946806196395084416431685649),(345,114852675774871425656905820),(348,128108541304966),(349,2596440612436383308479007469862934),(358,1020101282462024567373597179984),(360,4353868500592994271264),(361,16712007861),(362,12175328513094859710474),(363,38690090862213657396969552),(364,8671005656920886976706),(371,1053962173263995018),(374,127008761258150),(376,130871791313366320427556890),(382,113812742332555),(383,564566854609590104025751634059),(388,136904701575337),(391,21270041497080665636292930020198055958),(394,38689906309194081013858333),(397,522479686430359615),(399,8301967189356127182993),(404,614091105900292577526392905928),(405,13577380161131920351309),(406,4464630030378300071992),(414,1589837196633538623),(418,133606837706953),(420,1085481323207401670),(430,1080987070167130256),(438,21269615559050743809752956564605714454),(439,8892357587952868163778),(440,12470512453668838203410),(441,119860996235410),(442,133055135768722),(452,1532070),(457,95668115595310),(460,8855410028568279982230),(464,113643491664796120766554137),(465,123615100291544634567647238),(468,282281160255261593010564563010),(470,2393557093464592176565495817355290),(475,8412728729037172129949),(476,15237587128865224638526),(495,136354476007576),(497,123709823770769),(502,119861331779730),(514,1562819447361355838),(521,2028478672963555933725056765018140),(527,123160135155868),(528,106389641527148872540094481),(535,14056963983500848717912),(541,68917073748282960992862402),(542,19608019702233996015977962838052511758),(544,16443654356),(555,616566986015765833424005963970),(558,32644945160718757900181533),(559,125903880405126),(560,1094503917638443206),(561,20106703344301110340738612848971055138),(562,16242229475),(563,133056612294850),(565,15705358563),(576,127244165425923024166387800),(577,292186191837495108840894840870),(578,936862535235526815),(589,119861331779735),(590,1711438234930520171),(591,70730204160228680669446282),(594,13282160193960348811304),(595,13023824698389683585038),(598,15532703509397612847192),(601,11585037213481465929757),(603,1080992019110232232),(604,74962293209726508034818248),(605,1117024664621220008),(606,136905506881717),(607,4650209049288385172251914334521745915045961810),(609,75264524655623515829674192),(610,596757829619423452587550703768),(612,86441553689108172293513230),(623,8892384605151780503753),(624,10551947470165694996502),(625,5829873742162616893457),(626,8892384613399460028624),(627,16108069068),(630,13688060625574446301264),(640,63145348290971401981518527232611934237),(643,1044953871409938462),(644,871548477452536443168008413201),(653,120407127375902),(656,13724918087124272185396),(661,134706416484532),(662,126455783997599),(673,8560329705974532784322),(681,38689795673764533572591642),(698,111829918476951087208980562),(701,1909596618668884030),(708,14351864145614343323654),(709,1035941727305842822),(710,14499438098204019736582),(711,14647165183078376472610),(712,14942159955973048975366),(713,15089733908562725388294),(714,136905372786904),(715,13245293733458880512082),(716,3481969),(717,1292567181070221326),(718,3547451),(719,1458345),(720,1715933587683737695),(723,3514641),(724,3547409),(726,3449113),(727,3547417),(728,3350811),(729,3416349),(730,3514653),(731,3547421),(732,2596440611529651937663506589097998),(736,12080971862),(737,316948316837003108563388907534),(738,2028404384168011861222355525255174),(739,1950092727471693866),(740,1945625415687847998),(741,68917073748282960456048834),(742,1013427025824710702),(743,316946806048744553038152515598),(744,3383599),(747,3481903),(749,70126184048847469897654368),(752,3350835),(755,3383611),(756,1364624775913488410),(759,873796744135131270),(760,91269868208275),(761,80273610948675),(762,3285323),(763,15503581334),(764,14942313105852063088706),(765,3121505),(766,711649014735487006),(767,1035908187906162790),(768,15052993570294320398402),(769,1089951383434608754),(770,1085496168560591049),(771,113812541137055),(772,1080944184179867760),(773,87421241942158),(774,702641815480746012),(775,269902967976462551764787347462),(776,3023183),(777,8265127720761850642528),(778,316948316837003108563388940310),(779,3481935),(780,3514703),(782,316948317648898574874971881534),(783,16308986022),(785,3383639),(787,103670111835338168452448288),(788,38689906295681632461873181),(789,3514711),(791,3383643),(792,1906774311216573471323296314376214),(794,2292182186367447838471540521107490),(795,3514715),(797,132506252411087),(798,1116972981198831736),(801,13892837511),(803,3023201),(804,1053922586415644778),(806,87421711663243),(809,5030631862443535623144077128941598),(810,11142189238979146334225),(811,120407194714251),(812,2941271),(813,316946806159501577024807608346),(815,1661887643309064234),(816,3416427),(817,3481963),(818,316948316947827721182359568416),(819,1876088),(823,1950092726666346534),(824,1022436975872401546),(827,3383667),(828,73148498426724169733521551),(829,3449203),(830,136127403826747570550662301185919206703114),(831,2434178864865468816033824912195636),(833,1414189110826229786),(836,106663769268362),(837,87421308977238),(839,716157012677836886),(840,27808651491856696322809878),(841,936862535369744523),(843,1040445877024710791),(844,1013426478284120262),(847,7637852862659167371403),(849,119856901996639),(850,3121515),(851,1715941834691952702),(852,1891582220159402046),(853,136905372664009),(854,1544805048851873854),(855,9187505490382569357407),(859,2454458798286921186300601679102022),(862,127008761307271),(876,684627416971264024),(880,515043508500448168123758108806),(894,68625614536136685305107811785943744599),(910,119860793958487),(927,783706608773414958),(929,837749804301860922),(931,11584965139944509423645),(932,136904701575369),(933,927821796849270862),(937,981864992377716826),(939,123157383282784),(941,69521315238607998034706626),(947,614091105900292577526392914120),(949,8412589094907325776018),(1049,1121529362619465908),(1050,113813011112078),(1052,3383655),(1053,3383583),(1054,9150621011627119288416),(1055,9150621011629736509529),(1056,9150666047626010296409),(1057,3449209),(1058,3088753),(1060,871548477747684348347361263641),(1061,13872496542763753201752),(1062,106691171848117653227126806),(1063,106691171848117653227094030),(1064,1860057022767808574),(1065,1418704259285499966),(1066,316949224417054763541892415544),(1067,316948316947827721182896439328),(1068,316948316947827718983336312864),(1069,36574286196931022469922886),(1070,2892091),(1071,8855473062466563088465),(1073,74962256293719262832951494),(1074,1026940026280878283),(1075,68916778559838786648817806),(1076,316949224417041258240568590392),(1077,98967724818478),(1079,3547423),(1080,316946806159425017481215205390),(1081,1661862350514634790),(1082,1927611017178366014),(1083,2482463),(1084,6937099130071479023229522543820815),(1086,106389641527148872540037137),(1087,16644882551),(1089,708130115585585138057680773134),(1091,11142315339769518088206),(1092,8634058125577939419334),(1093,1085481323408703627),(1094,208915330334773),(1095,1697927435847041128),(1096,10671571097),(1097,80273610948694),(1098,3514721),(1099,16711950489),(1100,132506252411081),(1101,13087522911),(1102,104879037654952797627088928),(1104,3416379),(1105,2580767),(1106,14056842373115293614106),(1107,1008886590141939808),(1108,8043496567099238236206),(1109,14630510671),(1110,1116979576859156510),(1111,8412710712439840768194),(1113,8412728724089973891266),(1114,13825720415),(1115,878304192523108507),(1116,15369715807),(1117,64080595611984007657504902),(1118,3449175),(1120,1085496168627699916),(1121,1013423728699367519),(1122,87421443276936),(1123,3547439),(1124,2810191),(1125,2393557092557860886839529589358606),(1126,2596440612436530886939045735743510),(1127,3416445),(1128,3514655),(1129,1058460275534053515),(1130,125356070846611),(1131,5771837486),(1132,136351925067834),(1133,136350046019614),(1134,96217939001483),(1135,87421510426771),(1137,716150965162065966),(1139,842269348257251467),(1140,932341340804694166),(1143,3416411),(1145,16644055126),(1146,16644833409),(1147,842259997576028190),(1148,2393581855892376708450113976320022),(1149,126457260597382),(1150,15504015535),(1151,15369224287),(1152,68917073707744516361486534),(1153,1482918),(1155,127005338452110),(1156,102266259619903),(1158,15503745190),(1159,108203325499062034197168166),(1160,56831271654679736190198901637774491662),(1161,136350046027871),(1162,8929278060856559296542),(1163,28411490926041094410125326),(1164,16241320039),(1165,8486340030308973068315),(1166,2040037),(1167,12550586515),(1168,1008926173768187997),(1169,3383659),(1170,36574249303445074409619530),(1173,3121511),(1175,2393557093766934316439944311291926),(1176,2028448957264014187361744988487686),(1177,3416435),(1178,977373487780929670),(1179,3121521),(1180,2454456316664039130489589294383129),(1181,936862532081139847),(1182,96218677100679),(1184,8486488676033771954310),(1185,9150422825756194070571),(1186,113810125013127),(1187,14020102020550485614621),(1188,96217871548446),(1189,13577380161131920498705),(1190,1950092727471718442),(1191,1085497268072218825),(1192,316948316837138248990689050650),(1193,2312442308819152052944432278290450),(1195,8412728727938734350530),(1196,1085491220020134095),(1197,932332543839166510),(1198,1711438234729144412),(1199,1657395039200698448),(1202,936862535503962271),(1203,9187505493132019597506),(1204,8412728729038447247554),(1205,16711876777),(1206,119858445148206),(1208,981864992377716831),(1209,10403102867),(1210,1302675),(1211,8892357587952331268290),(1212,87421510361227),(1213,15101264077),(1214,136354543018136),(1215,14631419999),(1216,10671513742),(1217,15369617503),(1218,10671571091),(1219,14698143891),(1220,927821796849270879),(1221,15101296841),(1222,128656685744223),(1223,113259362115600),(1224,7600774713732014096462),(1225,113261375381550),(1226,131955220676703),(1227,119859250454586),(1228,1711438234393468957),(1230,119310837670022),(1231,120407194837134),(1232,86745150360733360006561824),(1233,21269615559050744104900861743958540310),(1234,86441406115155582617075737),(1235,12147933331),(1236,229256765276252),(1237,15503605935),(1238,123709823754385),(1239,38690090857699611402289208),(1240,316948316837138248991225921562),(1241,136905506881749),(1243,8486439136441763217542),(1246,2028466291749516060052333485178886),(1247,8412728726838417309849),(1249,86745150360733359738060832),(1250,708130114515660456140170567702),(1251,86441664356061815668711446),(1252,5756068777307792465944),(1254,96218677321870),(1255,114363102093451),(1256,316941969902793790644325449754),(1257,126455515504774),(1259,1873567821649920062),(1261,38689980181746465756643390),(1265,13577744960948678787176),(1266,1914100217960792144),(1268,1085491219147604103),(1269,136904701657257),(1270,126455783997608),(1274,1661898639029403740),(1275,38689906381259372707414096),(1276,8560329705973794537666),(1278,1085496168560664777),(1279,581901340111485294469973606594),(1280,8855486620552901755047),(1281,75264487744119319828168871),(1283,15101296721),(1284,990879339733221515),(1287,38689980082641982837899290),(1288,15101239504),(1289,15503450247),(1291,1121528814205984976),(1293,123708816728209),(1294,202868486209644),(1297,2596440617272418659862646610321470),(1298,1013397337601597575),(1299,708129208743646459652649230361),(1301,2596440611529651937663506589106201),(1302,783713756471443502),(1303,932332544376061998),(1307,86441406115155032525709329),(1309,8301953677456122576942),(1311,1080990915840237712),(1312,10670530583),(1313,12765570287405264789533),(1316,8855450560964926316688),(1323,15790989454375851376702),(1326,38690090871221955559391294),(1329,1711438235266080860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313607,get4 s1313607 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313607 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c4e780330ea5 0x5b40b580c10e3a 0x364455842d1152 0x1712014c97f0052) (w 0x51a02fc05f00c2 0x1ad2030c11b019e 0x1afa067c07300f6 0x33e067872700de)) (q (w 0x13ca08dc2970625 0x1ec2e145c5866a 0x1c9c08a87048e3b 0x45438a471f8f22) (w 0x153a3a7c7a10e6e 0x17222a7c2bd057e 0x22741f8475f929a 0x1d8e2bc857307fe))) (q (q (w 0x1b743cb88970f49 0x1ede0fa86ce8edf 0x205c00680070c05 0x20de0f980069063) (w 0x1d0a423c1f30ed5 0x21863cd800d000e 0x21b6077808f02d9 0x218243dc36513a1)) (q (w 0x342fe48818022 0x1cc40088731000e 0x6c40798234910b 0xb3c1998762913b) (w 0x224047819c913f 0xd9428b86289153 0x22c617682a69157 0x229a45fc3650c51)))) (q (q (q (w 0x23863cb813b026e 0x23962bc85730555 0x23ae3fe83c90dcd 0x1c0244fc89f0f09) (w 0x17a476c79707fe 0x22400a48f1806e 0x2392482c08f010a 0x227c3be48e589ae)) (q (w 0x1ae43bd87770dfe 0xff42068708913f 0x249e28b87da9217 0x1b3a494c517104d) (w 0x15dc497492d8a2e 0x189c00c492f8af2 0x24fe26c803a8c4f 0x15e42bb8573061d))) (q (q (w 0x25560f981a4861f 0x258614082830845 0x262a485c90b1241 0xed4228492192c2) (w 0x119c247496387f6 0xa324b7c55d0ab2 0x11921abc35306ae 0x2802232c4d30aaa)) (q (w 0x266e2a5854d0586 0x14ac1c682831405 0x126427749b59336 0x9ec4bb86049373) (w 0xbdc14649bb8506 0x270625a855085ef 0x11f24e5c55d0e69 0x131a23ec5350b2e))))) (q (q (q (q (w 0xff4395459783aa 0x27660d7888493ab 0x141a4eec3fb140d 0x277e1da85078776) (w 0x2786395855b0e69 0xaa447d82f91111 0xbe60c7822e8553 0x4744a841938326)) (q (w 0xf0436e495184ba 0x7dc1ad49e78f4a 0xd6a042c095010a 0x6424f7c1f703ea) (w 0x3dc4f786070d3e 0x25ec22a816d01ea 0xf0431e469f876a 0x21434f49ef8db2))) (q (q (w 0x2161da897b08aa 0x1a7e39d83c10e51 0x1b5414683910a9a 0x97c04287250e62) (w 0x2161da845112f6 0xed436a85510d3d 0xfdc0f7816a8d3f 0x88412c822f12c2)) (q (w 0x170400889ee92c3 0xa144b08837001a 0x21415f869f0aa2 0x97c1da845508a2) (w 0x440c78688810b 0x20dc44281a5001a 0x1a7e48e854d0452 0x1ffe3ff83bb0ccd)))) (q (q (q (w 0x27c61dd83c10dd1 0x27c437b83bd1011 0x1f841e486e493e7 0x27ce4f987ef13f7) (w 0x97c1da80850d3e 0x17c44c2408583e6 0x13d425b45f181ea 0xa1c1ad4a03857e)) (q (w 0x4f40c74a058506 0xef43e64a078272 0x8941174a0b8dc6 0x105c16e83f8941b) (w 0x285617083f885bb 0x852495c92b08fd 0x2866119822f0186 0x15443c583c10ef1))) (q (q (w 0x25ec22a828d057e 0x1e043ba83b50b9a 0x1df41de8778943f 0x15cc04286db143e) (w 0x71c435408584ba 0x3c4084810b044e 0x1ffc4234a1f876a 0x88c05f81a50b82)) (q (w 0xed407881090462 0x21412e8a1f03e6 0x287e160803c817f 0x11440a681f303ea) (w 0x1152436c86d08aa 0x2f414682c18582 0x1dd43c085cd12f6 0x15cc1da80bf10da)))))) (q (q (q (q (q (w 0xf205fc08504ba 0x42408680f30582 0x7cc0fa8885044e 0x1ca416385068583) (w 0x42408680f3007a 0x7cc0fa8885044e 0x2141da82c10e5a 0x8f405f890904be)) (q (w 0x2fe12c8884810b 0x141e14089bf1131 0x33a436c1fb1109 0x2862067c34b06b2) (w 0x280c19143598712 0xb9c41a43898572 0x15444f942e78502 0x15dc2414835876a))) (q (q (w 0x63c303874a8907 0x212c00e86849133 0x35645780d4803b 0x25ee4bb835703fd) (w 0x280e30080750b25 0x75a233c27508cd 0x11d450048c39186 0x27c64f889fa9403)) (q (w 0x257a457c271115d 0x443b5495f8afe 0x27ee2be8a628ed7 0x624aec57f12b9) (w 0x3bc0414019885a 0x28a62188a429443 0x82218c4311105 0x5c451340218a6e)))) (q (q (q (w 0x32e0eb80ca9107 0x24e234cc2870d31 0x9ac4a94939885a 0x19fe238867e92a7) (w 0x196a2a9c57f0aa5 0x24744cd465b8b0e 0x762c1801c9337 0x26ba370c0030dc1)) (q (w 0x15fc4fb49af8afa 0x1d6e140875a93ef 0x18d2511c5871445 0x10b41d6463588de) (w 0xaae2c382aa875b 0x5520ecc46d03b1 0x11bc06841558b02 0xbfe00782fe81a3))) (q (q (w 0x10f2231c46d08c5 0x160c166443d886a 0x171e12e85c6859b 0xcaa3b5c1a50ed5) (w 0x97c218432b8afe 0x8621680208863 0x288a159c5830565 0x15fc43844298852)) (q (w 0xe264e6838890e3 0x2202216c42d0df9 0x140a046fd8f36 0x47443d41418006) (w 0x111a440c0850ae6 0x15cc0de49cd912a 0xccc38241bd8af2 0x155c3954a238d66))))) (q (q (q (q (w 0x28c615c831c944f 0x269a519c9670a99 0x8841184a3581ea 0x85400281b69473) (w 0x290e1108a3d86b2 0x2802522c02b0465 0x152c2a7822f0366 0xc522a7c2290442)) (q (w 0x266a18ac5790ae6 0x11642894a478366 0xffc4404a4b86be 0x1df43c487790ef6) (w 0x63a440c25d0dfe 0x8ca526c00d034a 0x15dc47c4a4f948e 0xbb425d48f98af2))) (q (q (w 0x17bc1174a51891e 0x295651a801094a7 0x243a52cc05d0b15 0x145c0aa490f8aee) (w 0x1ff252dc0850af2 0xd6c2274a5f8aae 0xe1e1418287070e 0x32a530c55b0e55)) (q (w 0x10e42748a6384ba 0x10e427480ca94cb 0x29a6233848c94cf 0x124c49081af02cd) (w 0x115401782b70aae 0xadc21d4167864e 0x3c233848d0ac2 0x114c0b38a130e7e)))) (q (q (q (w 0x1664278832708aa 0x1e1426b895d0d3a 0x24244ba85730f02 0x1de20b3c25d047a) (w 0x15e437f829d06ca 0x7041ac4a6b84ba 0x29ac12c886b06b3 0x1e2c4fd86950c5e)) (q (w 0x11042ad854b0ef6 0x17340b385550f12 0x28620b3c25d0ae6 0x29b60cf84418382) (w 0xbc51d827d12f6 0x59c1fd84531316 0x15cc532877d0b9a 0x125c12e8781047a))) (q (q (w 0x23042ad84229477 0x3c4be897706de 0x152c1188a2d01e2 0x1734114822104b2) (w 0x1e0411e89090ae6 0x1e1c0fd886b092e 0x1e12537c25d1476 0x192c2aa85af127e)) (q (w 0x14fc22381bd0f12 0x60452d80410db6 0x28b4078840d02aa 0x8c437f878b01b6) (w 0x8a411082590a96 0x242404285790ae6 0x1dcc3bf873d047a 0x21ac0fe86b9092e))))))) (q (q (q (q (q (q (w 0x1df451d878703f6 0x111a3b9c25d14de 0x15e42b98181081a 0x9740fe86b9010a) (w 0xd9408e892e8f0b 0x15542ad87890ef6 0xdbc22a83fb098a 0x3c43bc800f12ee)) (q (w 0x88411880db145a 0x15cc3c2877d0b9a 0x1e0411e8909010a 0x144370478584ba) (w 0x59c4bc82c3127f 0xfec51680f11477 0x88422a84530462 0x13cc1938a670efa))) (q (q (w 0x67c3c2878703fe 0x97411e89090ae6 0x1dce334863f0ee6 0x1dcc3c2c23d04b5) (w 0x1e1a3b9c25d0dfe 0xc92532c25d14ca 0x227c117848b12b6 0x28d42aa820d0a26)) (q (w 0x15cc4e8835f0f0a 0x7f435c8181010a 0x15e408e83f10592 0x10343bd87730c5e) (w 0x242437f877d14ca 0x604440825d047a 0x1ae42bc81550a2a 0x1bfc3be8a6503fa)))) (q (q (q (w 0x152a245c08504ba 0x296c3c588818952 0x145424585570f12 0x1ae4042857902aa) (w 0x1bfc3be8a6503fa 0x29ac3bd415584ba 0x13142aa855b0f12 0x115407887730c5e)) (q (w 0x3c4bd845307f6 0x17341108231145a 0x1e140cf87810ae6 0x8f4484825d02aa) (w 0x1e1c51d81fe8917 0x115422983fb0916 0x28b4078800f12f6 0x5542e682210462))) (q (q (w 0x24242b98785033e 0x55612e8781047a 0x35c1fd8a091459 0x70405e81670466) (w 0x25d443581c70392 0x24243c3815504b2 0x15cc53185cd047a 0x9740aa829f04ba)) (q (w 0x59e110852c82ab 0x24240fd886b02aa 0x8b214fc25d047a 0xa544de448b8416) (w 0x1d8c46682ef0536 0xd041ff89d10556 0x2142bc85770ae6 0x5543c1877f0e7a))))) (q (q (q (q (w 0xba262c11d04ba 0x5f4262877d1242 0x3c402087790db6 0x2864119868901b6) (w 0x1dd40fc81c10d72 0xa7c0b3877b0f0e 0x1bfc11e890902aa 0x5540b3886b04ba)) (q (w 0xbe11e825d1212 0x238c19a82971195 0x4bc3bc816b00d2 0x1ae4119868901b6) (w 0xbc43581f90382 0x1e0c04285790aee 0xa7c0b387870eea 0x8f412e890902aa))) (q (q (w 0x97414f80ca805f 0x29140278096853f 0x2f44c280bb12b6 0x70420c8131133e) (w 0x21ac12d81f9038e 0xbc14f85cd02ce 0x55411e89090ae6 0x2264344402f84ba)) (q (w 0x5ac0b6805b01ee 0x1a240d8818e82ab 0x3d407b819082cf 0x7cc52a815484bb) (w 0x1afc30380950d8e 0x97c01781f50d6a 0x7d435a86bf12ca 0xbc12f83410662)))) (q (q (q (w 0x9740b64155864e 0x5214fc0950c0e 0x13160b6898101ee 0x131448281ef0be1) (w 0x7bc2f8874a898b 0x26422e6c08f012a 0x173414f816d1302 0x7d401784c5066a)) (q (w 0xb4c1f044c5805e 0xe2c0f98961096e 0x1f4c19a86c68b9b 0x259448385cd001a) (w 0x5ac078805b00b2 0x13a40b6845508a6 0x7cc0fa8089064e 0x23e22e6c02f098a))) (q (q (w 0x20040d382b70bb6 0x36c3f086930712 0x174474890703e2 0x12144b289cf051e) (w 0x173436283350fa2 0x1314001808903ea 0x554193802f010a 0x1b1419a87d08713)) (q (w 0x15dc1b283ac898b 0x24c04685fc875b 0x1264447884a8b9b 0x97c2b9873b115a) (w 0x27d427745db810a 0x1cd426b857313ba 0xe240aa872d0ab6 0x7bc4db45f184be)))))) (q (q (q (q (q (w 0xf4c118822f0062 0x1ae62a58551044a 0x9ec14085151465 0x1ae424b84b70be2) (w 0xc9c274847b0bb6 0x1ce40f988850e62 0x156c39a84d70aae 0xcd439381550e5a)) (q (w 0xe2401781f50d6a 0xcc2f745db84be 0x125448682330d26 0x1ccc0d989ab05da) (w 0x156c2ab84670bb6 0x1ad419a8727064e 0x97c1c4802f03ea 0x17c639888fc8bb7))) (q (q (w 0x1152049c0931275 0x294a349c8fb056e 0xc740f7808d04e2 0x17c404986930646) (w 0x120a046c25f005e 0xeb439a8915047e 0x1ce4171828f0592 0x8342fe83230642)) (q (w 0x23540d381ef0362 0x1ccc04682330462 0x2142ed872b0be2 0x7cc4428731064e) (w 0x7d435a83350e4e 0x5541c4872d005e 0x97c1c4872904be 0x1734105822e8127)))) (q (q (q (w 0xbc0f9888503de 0x2fc37c415584be 0x1ca415d8181047f 0x1cb40aa8323051e) (w 0x15dc2b980db011a 0x7d435a8093010a 0x236017825f03e6 0x5562a582250461)) (q (w 0x69c112899b0ca5 0x13a42b982330462 0x7cc44285f70126 0xa3c15dc02f04be) (w 0x17321c4c08d0646 0x2341c481ef0916 0x97c01781f3110a 0x110c1ff823e811b))) (q (q (w 0x7cc04285790ae6 0xaea1c4c25f005e 0x1cca15dc3b101b6 0x152c39d43ad91fa) (w 0x2452241c4970932 0x225423f838914c2 0x13cc33486731072 0x173610684668713)) (q (w 0x176e12f85f1005d 0x176c39982290905 0x97c01781f3110a 0x17c6106822e8907) (w 0x15dc39482970575 0x23439380850af2 0x13cc334862304be 0xeb42b980930906))))) (q (q (q (q (w 0x23612f802f0e62 0x126c06282c101f1 0x2214106822f0362 0x8c412f802f03e6) (w 0x11fc22c85130aae 0x1ce4106822f034e 0x210c2a08515115a 0x13cc334866d1072)) (q (w 0x15cc2ed87330932 0x221404980850aee 0x97c39d802f03e6 0xebc525847e8577) (w 0x1ca433486231072 0x6cc399849909e6 0x8c411780db034e 0x15e42bb8573041a))) (q (q (w 0x7cc4428093010a 0xb0612f873b005e 0xebc23f84fd0a81 0x19b431188391086) (w 0x126427987290cd2 0x15cc0d381b30e66 0xbc04285790aee 0x36c12f873b0126)) (q (w 0xbc0f988851206 0xe221d6c25f0e72 0x8cc39981a70932 0x15dc2b983ad0bee) (w 0x97c396873b0126 0x1cca15dc02f0576 0x8bc28a81b305ae 0x1cec15d820d0582)))) (q (q (q (w 0x221404980850ae6 0xaee12f802f03e6 0x8342928a47045d 0x13a42a782ba8583) (w 0x97c01781f3110a 0x1204336408d811a 0x208424c882e8577 0x3400881908713)) (q (w 0xeb60f981a5106e 0x24c042857305ad 0x15cc15d84f285af 0xaee04980850aee) (w 0x20dc00680110bfd 0x15cc434448183e6 0x120e04980850aee 0x1c00680110c79))) (q (q (w 0x22c424a454f9036 0x194e07a89728bb7 0x195a339c4d70555 0x1a4e046802f0112) (w 0x29540b380090c79 0x114c45346b99036 0x25741fd840d0d7f 0x257c335835b119e)) (q (w 0x13a414f855b0c92 0x9f413d81f50126 0x240d282590c1a 0x1ae448e8a5502ce) (w 0xbc04681f30d26 0x1b6e00488928d27 0x5562fb84b702a9 0x24bc1fd83ff0d7d)))))))) (q (q (q (q (q (q (q (w 0x1b6c1b2815501b6 0x964301860d023a 0x6943a9835b0582 0x2413d827d0c0e) (w 0x1ae448e8a5502ce 0x7d404684e9010a 0x556349802f03e6 0x201c3f880190fc1)) (q (w 0xb4c47e84b68583 0x7cc0aa891d001a 0xb4a35cc02f09d2 0x3435c869f0586) (w 0xbc0f9825f123a 0x1554235469f82aa 0xd7c1b2882f0a26 0x88408e8407125e))) (q (q (w 0x96438c88fd0452 0x1a4c3fe80db010a 0x1a7c40d800d0fde 0x1a4e01781f302aa) (w 0x206c34fc2210019 0x8c4017815503e6 0x89400646b98d26 0x8c435c891d148e)) (q (w 0x7cc0aa86930466 0x5b20aac4e9005e 0x23401786938112 0x59c0f7860a8d73) (w 0x7cc04681a50466 0x182e35c8a39005e 0x13f428982fd0fb5 0xa5c23f889908b2)))) (q (q (q (w 0x69c04680f701ea 0xd7c41c822b005e 0x188c1d8828f075e 0x182c06d85770cd2) (w 0xaec28a80850af2 0x18d42b644fd82aa 0x1f543fa8291080e 0x5ac17e8711027a)) (q (w 0x1d741d083ad04b2 0x13f437785ff1016 0xaec241837d043a 0x3d407881550ae6) (w 0x6cc0f7808d01ee 0x210c33588cf005e 0xa3c1d7826b0cda 0x15dc33486230762))) (q (q (w 0x2142bc860b01b6 0x15ac068856c843b 0x1c4409e87f5080e 0x1d741d6825902d6) (w 0x128425185ff1016 0xebc135821d0932 0x19a43358623119e 0x2142bc85770ae6)) (q (w 0x3dc07a80db02aa 0xbc0d981ef011a 0x1284068421d8c16 0x12643ae87b90946) (w 0x119417287f48577 0x257c0ec881d06c2 0x12643ae87b909aa 0x100c2b5437d842e))))) (q (q (q (q (w 0x1c4409e87f503b2 0x1894467825902d6 0x85c15d837d075e 0x202c3dc875d075a) (w 0x13cc27884990bfe 0x15e42bb8573043a 0x36c0aa8093010a 0x7bc04680f701ea)) (q (w 0x182c01781ed0366 0xa4c068899883db 0x1c1c09e87cd0fbe 0xa3c12c816b05fa) (w 0x8e441c88cf121e 0x13cc24186690cd6 0x1ea43f382d70932 0x170444986e50e9a))) (q (q (w 0x69c0f781b303da 0x3c40aa80930ae6 0x23430580f701ea 0x1fb2068c02f03e6) (w 0x34448141ed8a2e 0x7c452c87d2843b 0x202c1d88089052e 0x6943b585c102ce)) (q (w 0x2142bc8577043a 0x182c07b80f501b6 0x188c01781f3011a 0x15cc04984f30cd2) (w 0x32049c0d1045e 0x59c23981dd0b9a 0x13a4049890d14a2 0x23430580f50a76)))) (q (q (q (w 0x554117802f03e6 0x202c34f409381a2 0x17fc068822f03e6 0xbc30580f501ee) (w 0x5540498499011a 0x7742f884668127 0x29442398195001a 0x3dc0f980d10126)) (q (w 0x55429d860b01ea 0x23601784e9011a 0x25940dd835d07b9 0xbb452885db0a9a) (w 0x3c4112820d08ce 0x7c402e85f7045e 0xc04481dd001a 0x204c34481b3121a))) (q (q (w 0x24340fa81f703e6 0x176046802f0366 0x162a049c29f005d 0x174049800300b6) (w 0x2540b5802f012a 0x23740174093805e 0x556245801081a3 0x23c0f7860901ea)) (q (w 0x204c0f980d102d6 0x346046802f03ee 0x7bc0b181550c11 0x7dc40981f3011e) (w 0x5544c0860882ab 0xbc04681f701a2 0x14004816682ab 0x1a4c0aac02f02aa)))))) (q (q (q (q (q (w 0xbbc01d4163805e 0x15ac2b683f10a7e 0x8a4523882d080e 0x18942d788ef119e) (w 0xa5c1d888f90c5a 0x36c07886f30fd6 0x1fe438a81a702c6 0x16409e812f03e2)) (q (w 0x5540208089001a 0x24c3ec80d1021e 0x1f044098811103e 0x7dc0f986cd0eca) (w 0x15dc2b9805d03ea 0x23401780850af2 0x97c017808d1292 0xee163803e805f))) (q (q (w 0x14aa02ec3f512b1 0x21aa042c38d0ab2 0x2422046c86d04c2 0x232049c1f704a6) (w 0x23604981f703f6 0x1712049c32712bd 0x24ac2b440d18932 0x15dc2b984d708b6)) (q (w 0xf0414b88f882ab 0x59e203893882c7 0x18d20eec9dd09e5 0x145c40b421d867e) (w 0x145c418425f9036 0x1c00680110c7a 0x440ca425f84be 0x6562398007001a)))) (q (q (q (w 0x1daa149c1b314a1 0x440c7429f8412 0xb1e0d2800d0577 0xb5e36783350fb5) (w 0x1ff2176c5171055 0xc72177c719080e 0x164a0a9c15304de 0x2572088c1130222)) (q (w 0x1422089c641119e 0x221217ec5790ae6 0xd760fc833f84a6 0xbf435a802f0e42) (w 0x1574390437d8226 0x1c841be89ca8743 0x1cda1bec72d005e 0x257a1bec37d011a))) (q (q (w 0x1c82201c95d126e 0xdf437c802f04aa 0x120e104884686fb 0x257a245c29f0461) (w 0x157c39544fd8c8e 0xbc19f87208a13 0x14ae2a581c5067f 0x14fe2bc85731091)) (q (w 0x29122e6c3c10031 0xaf42a845db805a 0xf5c07c42bd857e 0xdf41fe85088be3) (w 0xdf601787210e5a 0x8a401780850e41 0x2344cd40858a96 0x724442460b836a))))) (q (q (q (q (w 0x151c305822f0412 0x182e042802f0e42 0x182c11985f106f9 0xdf42a3852a86fb) (w 0x21619f896b010a 0x23412989d91369 0x156401787210e62 0x1c84042820f045e)) (q (w 0x22944fd4085805e 0xcfe1b28579080e 0x6bc399849902a9 0x2341298737110a) (w 0x145c0d3802f0e42 0x92c11787350e72 0xbc390855d0ab2 0x2942042c0850e76))) (q (q (w 0x188c2e641558392 0x8cc0d7829e86fb 0xf0400e452b8462 0x182e2be8a5c8be3) (w 0x17ee22385fb13f5 0x1542316c6ad0031 0x19b625a864784d2 0xc22349c52f0c15)) (q (w 0x532134c4b104d2 0x15020a6c451038e 0x15f431a81d9077e 0x12642d08568877f) (w 0x168626b857f0a2e 0x105420b80b50519 0x3d407b86d8816b 0x3400886d88d3f)))) (q (q (q (w 0x1ab637680070dda 0x4400680070c91 0x1c3a546b9901e 0x1afe3e98011001a) (w 0x1cc16784a70889 0x129e19087d6888b 0x1b6e000802f0ee1 0x57421881150e11)) (q (w 0xbe600382f88ddb 0x69437fc011001a 0x4417c473d8ed6 0x14ec333800d0ed6) (w 0xffc22242f9834a 0x1e5c3ca86bb0f22 0x11160eb879f0e02 0x1ac23b1c0730fb5))) (q (q (w 0x21623b9c18102fe 0x49c37c45858b0a 0x45c3804779823a 0x1c8407187928ef7) (w 0x5e4362477d8dba 0x21dc218477f82ee 0x523c0c02f03ce 0x1c2ff4015801a)) (q (w 0x1e0e405800d0022 0x27b23c2c0111061 0x1bc3c0478b9486 0x1f4e2e385c88f03) (w 0x1112337c66f0b91 0x60421c87910666 0x171a222c7010d76 0x1e02407c5c903aa))))))) (q (q (q (q (q (q (w 0x15ea41cc1d502f6 0x283a424c02f0afe 0x14e43f04869805e 0x223e03d891690ef) (w 0x21244cc62b0581 0x1784340489f84c2 0x86e10d82070a42 0x148623c84750a91)) (q (w 0x26fa2a4c4d70b2d 0x26fa2f0c70f0e06 0x1f94383841d0f56 0x15fc19a806a8d03) (w 0x2ae05583f08e07 0x49c452c06f02b9 0x1e060ea87809163 0x224a2fcc4090bf1))) (q (q (w 0x2572465c16b025e 0x102c2fc48cd887e 0xea619d83a88bf3 0x112246ac663098d) (w 0x4bc4bc48dd87fa 0x24160bf831491d3 0x16220dec17f0379 0x163c0d441238246)) (q (w 0x162608a87068353 0x163e26b88d51091 0x15a2064c0c90b91 0x362263c4c70d4a) (w 0x1152352c8b505be 0x106c1ab48d5869a 0x286c4df845508a2 0x3ac0968164921f)))) (q (q (q (w 0x1034199866481d7 0xd0c3ad41658e0e 0x24be114825a9257 0x24de12c81f30b81) (w 0x237249cc2590b81 0x199246ec57f0682 0x75c3f08341081a 0xabc498493b8afe)) (q (w 0x10c1c180ad0036 0x111c224856b05e6 0x5240a3815d02b6 0x16d446888950d2a) (w 0x103412185ed0bce 0x1604215802f022a 0x49c1fe836c8037 0x10e2c0842b005e))) (q (q (w 0x42408380271269 0xf3c1ab4027844e 0x48a056c45108a6 0x105c4b34107823e) (w 0x1aba08fc8d50d5e 0x7543af41238832 0x10744b34149805e 0x25fa179c45308aa)) (q (w 0x4c409688930122 0x4c60b4816d00a6 0x6640c685190a09 0x1d42c8418d8c9e) (w 0x5243f4407580f2 0x9060ea82408333 0x19721c1c20d13d9 0x116c2c7441d8bf2))))) (q (q (q (q (w 0x266c11289b48857 0x164629787ec8a33 0x16d634989630039 0x28622f3c06f110d) (w 0x248c2a4464f8356 0x7542f488868cbb 0x67c013822c8bd3 0x268445840278442)) (q (w 0x8b62c0802f07fa 0x27b23afc1f91271 0x20ba49ac4a903ee 0x1f724a4c5330a6e) (w 0x111c22483bb0666 0x4ac2d8862092c3 0xeca05bc0b706e2 0x2132095c26704d6))) (q (q (w 0x99e4e884470756 0x99c1cd83a50c61 0x111c1dd86d084cf 0x288c026437192c2) (w 0x1361b8840d0e32 0x1b3c1dd811710f5 0xdc636886b30d86 0x268a1cdc3651451)) (q (w 0xd0433243a5822e 0xd041dd882c8757 0xbf21d9c449088e 0x1d5a19ec40d067a) (w 0x15fc40244498962 0x1fe444087f48b63 0x18c616887ce8c43 0x2136071807b02bd)))) (q (q (q (w 0xfba43dc1110c01 0x280a1cec637073a 0xdac1bc82eb00f2 0x21bc1f783f10992) (w 0x172442b88ef055e 0x45c1ff89d70cca 0x1db438c882f06d7 0xdaa4b0c7c91032)) (q (w 0x1c4c40687bd0ec2 0xe7430a4965904e 0x99e133885710ea 0xdaa1cec3ff0749) (w 0x205c3c243a58a5e 0x25ce1fe86c28f0b 0x260638a81170ff1 0x99a4c8c86f0991))) (q (q (w 0x14dc38b4999824e 0x1f3c08e87049347 0x26f60d78a18936f 0x11b6238846d0a81) (w 0x9d613a826f0919 0x1fec38b811704cd 0x272e14f89ec88e3 0x1fbc38383a50fd9)) (q (w 0x1ea43f1874d0fbe 0x1c0088014874b 0x274601e810c802b 0x26620e1c1c30465) (w 0x27763fe89d987fa 0x13ca4fac9431051 0x16443f74a0383b2 0x95c35f45919292)))))) (q (q (q (q (q (w 0xeec38349498e0a 0x443064a0f8e32 0x208250dc00d000e 0x246648c87e70a6e) (w 0x18224d1c9a30e0d 0x288e00680070022 0x42a51ac3fd0fed 0x14942a541c38386)) (q (w 0x29161b189309477 0x1b02123c1d5048d 0x264431c416582ca 0x5d40bd86b28c73) (w 0x1c6425987fc9323 0x1a0a525c7a51052 0x1e9438c873b022a 0x1e840ea882494a3))) (q (q (w 0x1314039887094a7 0x253252cc7d10d8a 0x7fa4a6c64b03aa 0x138c35a4a5b833e) (w 0x5d444744e39322 0x29763eb87350e26 0x1c2a530c175138d 0x14dc3324a6382e6)) (q (w 0x16262c487928ccb 0x1992532c45b0b2d 0x1cdc35a87390682 0x26643bd82668ccb) (w 0xffc45886b284cf 0x21d413388d111da 0x14cc1ff87188ef7 0x2982133c77b04ce)))) (q (q (q (w 0x5ec116477b81b6 0x2bc1bf821a845b 0x1d1c51485010ad6 0x228447788cf028e) (w 0x5cc26485bb0b66 0x1bc42740af80de 0x14dc41586cf10fa 0x1c3a9437f877a)) (q (w 0x18523a3c011001a 0x5d4369484f822a 0x5fc37c48ed82f2 0x288a533c8ed0daa) (w 0xcc44e14a239026 0x1fcc3a349c3909a 0x1fce1e487a48e8f 0x3fe43785a901fd))) (q (q (w 0x29ae37281830d81 0x1dcc36981830d65 0x14cc4ee88d88ee7 0x57c03786ba93bb) (w 0x1fce3f986dc94df 0x14cc46d884d0ded 0x192c437863f10a2 0x1b8c38f89a494e3)) (q (w 0x29d6206871894e7 0x1ac253bc40d0e09 0x29e609388b1134a 0x29ba53dc06f02bd) (w 0x1c72537ca790efa 0x103438a4a7981c6 0x29fe0fe8a2294fb 0x1ac2540c0e314f5))))) (q (q (q (q (w 0x2a0e0ae89a500de 0x229636088a50e51 0x282e5058a77088d 0x191a542c5330b81) (w 0x67c0e081c90c3e 0x5ec0c186d48c3f 0x1ad40bc86b0950f 0x14e43fa4a89950e)) (q (w 0x14cc3ef4a8b8fbe 0x12cc3f44a8d8ffa 0x236452585330e0e 0x5fc3824a4b951a) (w 0x14cc4164a8d8dc6 0x225422183310fd6 0x242c2aa8a4b0bda 0x5fc38a4a8f8872))) (q (q (w 0x240c50c4a918de6 0x2a564ae879e9527 0x2a5e3f781ed0ad5 0xf7426a82bd129d) (w 0x154428a838d0ace 0x138254cc4a91102 0x1afa4d0c3fd1342 0x155c3ed4a9b84b2)) (q (w 0x1b3c0fe882a953b 0x2a7419983310aae 0x3e254ec44b0a6e 0x27b41178231036a) (w 0x3ec54d8a0a953f 0x227c53c86b49417 0x227c53c87369543 0xccc1988aa103fa)))) (q (q (q (w 0x282e2258a9d1416 0x227c3938a9b14e5 0x14dc28d4a7381f6 0x29cc426887514f3) (w 0x192c4378895113e 0x14a41ee4a0b9416 0x220425486470aa2 0x156c2c889190c0a)) (q (w 0x199c3b546058aae 0x2a6e12c878494e7 0x268a54ec5370aae 0x21e254eca9d0aae) (w 0x21e635485c3117a 0xc9c11f80e3113e 0x2a762068a0b153a 0x18142ab834f0d9d))) (q (q (w 0x209c1368548869f 0x20ac1d1855b0ca2 0x155c3d187c50ed2 0x1bc03c826d869e) (w 0x227c07189a502be 0x146c29c853701f6 0x21bc49188750a6e 0x112c325863f112a)) (q (w 0x282c44f8439153a 0x299c0bc80be869f 0xd3e07d834f0747 0x215c29b853904d9) (w 0x26940af806f00f2 0x3ec44f843901c6 0x18fc491864b10de 0x9b6505834f088e))))))))) (q (q (q (q (q (q (q (q (w 0x227c1368a7910ad 0x13ac2a0426d869e 0xd3e354884313b6 0x9b607d83a304d9) (w 0xe8e42c832710f1 0x13ae28585430aa1 0x2a2c3fd86210952 0x2132285c4e90f5e)) (q (w 0x111c3c8864b10de 0x146e0bc83fd1332 0x1f3c28589c30ff1 0x14e429b81790a36) (w 0x148c1ee85508a17 0x1fec31084a9068a 0x29ba28dc4e91516 0x111c0fe864b10de))) (q (q (w 0x14dc21c851b07fa 0x146e44f89dd0a72 0x242c2a1c2590e8d 0x1e82302c43907fa) (w 0x1c22310c7f91332 0x19464cc8a610a86 0x19443d185551529 0x190443788cf0c42)) (q (w 0x146c30284470c96 0x14dc07180fb0a16 0x227c0bc826d13ba 0x1e444d087ce8c0b) (w 0xac420e84a48c43 0x18fc2a080390896 0x16f441d88430b5a 0xac60bc806f02be)))) (q (q (q (w 0x38c0bc889f0745 0x227c302871d0c42 0x1076136817901c6 0x38c0bc855706fd) (w 0x181444f81fb03f2 0x19cc3fc44a5877a 0x16b61fe8973146a 0x57c537806f0d85)) (q (w 0x16b4223864b10de 0x3ec44f837f0aaa 0x7e407183bd02f2 0x12944ee850b0a36) (w 0x5e407d889f0c0a 0x954238437f877a 0x15642af87fb07fa 0xdfc29b8179113e))) (q (q (w 0x1c7438f861486ff 0xef420e44a5913e 0x12a41148646883b 0x157c20e450b9102) (w 0x1c741de8630883b 0xe8c28dc0e302f2 0xef40bc889f083a 0x188220ec37f01c6)) (q (w 0x38c0bc871d077a 0x5e444f85570746 0x29b41bf80e3077a 0x157c28d441d883a) (w 0xef40bc889f0746 0xdfe20e837f01c6 0x57c0ad807b0e3d 0x1bc1a08870883b))))) (q (q (q (q (w 0x152c24385128a37 0x18161068a728b7b 0x2e41e183c712a5 0x18fc12383ef088e) (w 0x20ec17588a111de 0x138434880430b76 0xbae09383fd02f2 0x36c118820d0ed5)) (q (w 0x1e4c2aa87e905d6 0x13e43ef87e30fca 0x16b62d6844685d7 0x1b0c35d82470d95) (w 0x21bc2ce815f00de 0x2932123c5ad0c96 0x14c4416462184b2 0x18c6225842110be))) (q (q (w 0x23ac42088dd0da1 0x194607d84390792 0x155c1bf889f05d5 0x16b632885ac85d7) (w 0x91c1da850d0a99 0x15542cf820103f6 0x49c35d465181b6 0x57c0ad806f0d86)) (q (w 0x7ec2d6864b10de 0x5e444f80db0ca2 0xbac0fc85550aae 0x19460e082328b5b) (w 0xbae2ac82eb0b5a 0xcc4244831d0f99 0x2a6422387eb106a 0x1a44467863f0592)))) (q (q (q (w 0xff419385bb1076 0x1e4c3ef804309c2 0x5e407d855b0872 0x78c4f6822f06fe) (w 0x13860f181fe8087 0x1f6453b871f0aa5 0x16b652e888f0f22 0x1d7c38385890cb5)) (q (w 0x142c3f5851b0d82 0x196e44f87930fd2 0x154e20681150aa5 0x1d0c30486490c1a) (w 0x27b4021865a8ce7 0x36c175837f03c6 0x30c11082148087 0x2082021c2eb0086))) (q (q (w 0x107232dc52f0a62 0x2944414441d913e 0x7b415888568d23 0x1fbc4f985910d82) (w 0x3ec21c87a90fc6 0x1bc2e142b182f2 0x21362c886c10e3f 0x162430a4879913e)) (q (w 0x227c43c85910ebe 0x10c06d837f02f2 0x11ec158404385d6 0x217c29886d08563) (w 0x18fc43a844b0c62 0x20ba318c83b11a2 0x14d4215483b8a6a 0x14ec51c8a728857)))))) (q (q (q (q (q (w 0x28e42e048798462 0x19ba021c04306fe 0x1e4c3f4859103aa 0x1ff411686d091bb) (w 0x10c43fc49538f4a 0x25cc1a0806f0f42 0x2142218c4470896 0x254c218863f0cb6)) (q (w 0xb443ef44318c62 0x18c621c89f30b22 0x1b44414851b1059 0x10ac41649738f4a) (w 0x20bc411882913ea 0x67c4de442b8f4a 0x26f60fd80429343 0x1b3c35d84d714c9))) (q (q (w 0x7aa4e1c6cb0d9a 0x270c037842114a6 0x217c44a88c70cc2 0x161443a85c913ae) (w 0x10c42ad842b0cb6 0x5e444f81f9136a 0x78c4d089bd0342 0xbac0cf8a19034e)) (q (w 0x71441a41eb8086 0x10c0f5819f1432 0x10e17580fb0872 0x15441c682b707b9) (w 0x7ae2548881030e 0xac2125c24b0461 0x7ac274837f113e 0x10c175855d08ce)))) (q (q (q (w 0x92c06d843901f6 0x272a125c04303fa 0x196c16842b1923a 0x27b4104854f0e8e) (w 0x20ec41144218562 0x157c210442b8cb6 0x5e444f81e30496 0x14aa210c04305d6)) (q (w 0x954383465b923a 0x36c2af87df073a 0x1232411c89f0cb6 0x157c318483b88ea) (w 0x3ec44f88230c63 0x10c175837f02f2 0xa0c16188329047 0x27b41048647096e))) (q (q (w 0x97c425880a9067 0x824511854f053e 0x1b34496884a8413 0x27b242fc6d110be) (w 0x214434288330412 0x208c0f188330856 0x10c175889f0842 0x10860cf866c8413)) (q (w 0x67c44f82690c61 0x1bc0fc885e8c63 0x1a1442c80db0b86 0x187c328842b10a2) (w 0x7ec1bf889f0c62 0x5e417580430412 0x95c2a7420981f6 0x10ac2af88eb12c2))))) (q (q (q (q (w 0x227c0f1824b0562 0x10c175817901f6 0x1712125c2090792 0x1e42c942578b32) (w 0x56c0af8121024a 0x1a8419b886f0c02 0x135c1fe856713ee 0x1f8c3f487df0fd6)) (q (w 0x122a03cc74d0f52 0x14542af807901b6 0x15442a6855d092e 0x27cc03cc89f123a) (w 0x10c0bc80fb0872 0x8241e383c3076a 0x27ca090c24b06fe 0x10c10481210c3e))) (q (q (w 0x662021c0fb0872 0xaea090c79310fe 0x49600681a5000e 0x17b20bcc27110cd) (w 0x13ac4404199939a 0xb4451342098952 0x227c10487330a72 0x1caa104c0430e4a)) (q (w 0x14dc136824b85a2 0x227c10487390842 0x83443642098086 0xaee0fd81e313da) (w 0x1ca2175c1fd0d69 0x1ad2104c0430412 0x2754199826d03f2 0x227c53884470896)))) (q (q (q (w 0x824394804301f6 0x1cda104c0430e4e 0x125c323433392be 0x1cac280823e86ff) (w 0x14d439989a10ab6 0xccc39a85550e72 0x1cdc1988721113e 0x166446780430e4e)) (q (w 0x1914320859d0c5e 0x112c42c864b0c7e 0x227c10487370662 0x2fa104c0430e4e) (w 0x1ad4021823f83f2 0x3ec1048a67150e 0xef439442098086 0x82602182090663))) (q (q (w 0x2a1c1dec23f0d69 0xd1428543c394ce 0x22042a8838d07ba 0x10843c543c78952) (w 0x78c1e382bb0897 0x82402180fb0872 0x1be41a083bc8413 0x16742cc84b30666)) (q (w 0x2754223864b0c8a 0x15542ab87350e56 0x14044f042bb8e6e 0x18bc467833392ba) (w 0x192c31f86410b3a 0x8fc37c840d088e 0xaec39c89a109c2 0x82439b8721113e))))))) (q (q (q (q (q (q (w 0xaac35a42bb8086 0x253422342ab8e6e 0x27b437c8201081a 0x135c15581f9047e) (w 0x1cdc390889f03c6 0x82615d80430412 0x1ce4395853505a1 0x82439a85550ab6)) (q (w 0x10c44f82bb0e66 0x10c07d83c30662 0xaee0fd80be8413 0x192c2ce84b30df2) (w 0x1cd439589d5088e 0xf2439085550aae 0xef602182090e76 0xf2444f855b0495))) (q (q (w 0x9b4394424b8a5e 0x1ce40fd824b0ac2 0x82439d83c9077a 0x2a1c175424b8086) (w 0x92e02180fb0496 0x163a089c113088d 0x102446d85850752 0x1cd40ea81130816)) (q (w 0x1c8c44f84f90aaa 0x11ec39b873b0e5e 0x1a5431a856884db 0x8e411b833b0812) (w 0x26bc2c2885710a2 0x1c6c39188ad0a5e 0x26e2175c73b0792 0x215c42885650cd2)))) (q (q (q (w 0x9b43998531003a 0xf2444f82eb0e72 0x110a136c7370e76 0xbae43a8895069e) (w 0xd3e4f6820d1109 0x82412583c304d9 0x826021872101f6 0x1cac39d852f05a1)) (q (w 0x7ae21c855f03d6 0x8fc37c840d0225 0x7ac39b84d70556 0x119c39c80fb113e) (w 0x8242ae87350ab2 0x7ae02183310086 0x7ac11fc25514cd 0x14220f5c20901f6))) (q (q (w 0x1084158424b85a2 0x9b40e4883284db 0xed41e4873b0aa2 0xaac11f824a8557) (w 0x1ce40f587330a6a 0x3ec44f81e30ab2 0x1702021c0430412 0x14943a386fd13b2)) (q (w 0x7ae440855703f6 0x1b4c104c2590d59 0x1b7437886f30aa6 0x288a155c043047f) (w 0x96435c42b184b2 0x8c4437877a8663 0x6c22382010c96 0x20341988713081a))))) (q (q (q (q (w 0xea63cf87bd0ec2 0xfb21dec2590e79 0x8c42de80ed0aae 0x12f410685251206) (w 0xf1e1de83c384b6 0x7ac2aa891d0556 0xcc4ce41eb913e 0x1026286854a8557)) (q (w 0x102e0d784b1045e 0x1086356825914cd 0x7ac205891d078e 0x9120f5c0430816) (w 0xff4093844710ba 0x9642a186fd03aa 0x192c2ce8a4a848b 0x914485844710ae))) (q (q (w 0xea40f5889f0872 0x91a122c5570aaa 0x8040fd81f90aae 0x6bc119822f01b6) (w 0x9162aa889f048a 0x91e35881f90841 0x264436382590029 0x23344af401582f6)) (q (w 0x7542e386750d42 0x96419882b10dfa 0x69c299866e8753 0x1c0448181d50e0e) (w 0x227c12d87190e26 0x540fe83a8878f 0x1b0429981488753 0x25cc36586bb0402)))) (q (q (q (w 0x6bc0fd81f9045e 0x5d40bd83c70752 0x15540f5889f048a 0x20a42a9871883d7) (w 0xe8c2524245905a 0xbc432543a3913e 0x49c123844710f2 0x1b7437383fd045a)) (q (w 0x11c2116c043113e 0x162445242478a6e 0x5e419242f1913e 0x12240af841d00d2) (w 0x152c43780db07a2 0x240c32582310a9a 0x96c22382210452 0x227c21c83bd1216))) (q (q (w 0x26842ad822d123a 0x18b4383417983d6 0x88411880db1346 0xef438b8a1b0e12) (w 0x227c48e817902ea 0x5e62ad81eb1342 0x150c3c283fd0bf5 0x45c3ca422d84b2)) (q (w 0x1bc0ae86ed0e02 0x192c43782f106e2 0x254c116890b088e 0x5e44d0889f0872) (w 0x7f400a81eb0ab6 0x153a0aec1eb1342 0x2a5a116c259045a 0x233c06d85910746)))))) (q (q (q (q (q (w 0x111c11086410462 0x10e4116890b04b6 0xff429782ea86e3 0x150c12f854f0f0a) (w 0x1c5a1d4c2590562 0xea448587190d26 0x5e40ae837102ea 0x268444f84390ab6)) (q (w 0x14bc337415d83d6 0x1e142a781a703aa 0x96450c86fd0d72 0x1c4c2f3870082f3) (w 0x215c463840d0d66 0x5e40fe85910b92 0x7f4285817909c6 0x5740f589a1113e))) (q (q (w 0xea648e83bc86e3 0x16b433982ff0ac1 0x122406d80ed06ea 0x15342a5823107a2) (w 0x8a411081a7036a 0xea448e825b1206 0x10c0ae8371047e 0x172211fc1eb1342)) (q (w 0x1c040ea85c71346 0xea411f81750e26 0x227c0f589a102ba 0x36c2c883a2847f) (w 0x8840d3823111ba 0x8fc0bc825b1206 0x227c0f589a102ba 0x14bc21f806a85ff)))) (q (q (q (w 0x1c6438987170d26 0x5e417f81750e2a 0x227c0ae8371047e 0x6320aec1eb1342) (w 0x65c446820309ae 0x128c2fc85e50476 0x1a5449985410942 0x21444eb82eb0d0a)) (q (w 0x1bdc2978517135e 0x1b7c36e86f30dea 0x269a0c6c6eb0dae 0x280c278419781da) (w 0xff44cc893883d7 0x9642a180150dfa 0xeec13387fc847f 0x20e43c942678872))) (q (q (w 0x99c3f486c10fbe 0x7ec0fe823f09c6 0x165444f85550aae 0x16ea11fc15d076a) (w 0xff40bd88b11352 0x153c1dd893885d7 0x99c1d242ff84b2 0x268417f84e3113e)) (q (w 0x99e0fe83b50b2a 0x1c643fe8115015d 0xbaa057c7a50da2 0x1b043ef879303da) (w 0x5742ad826685d7 0x214c3484267847e 0x22843414371913e 0x1fa42c487930b76))))) (q (q (q (q (w 0x16441b883bb05e2 0x99c0fe817909c6 0x227c2ca823f1342 0x82211fc15d076a) (w 0x82602185551342 0xe0410f84fb0cfd 0x233c0a3856b13e2 0x16ec19b833b0b66)) (q (w 0x36c30a815b06da 0x45400d82010462 0x82447686d3081a 0x1b5c36f86dd0de6) (w 0x10c44f84390dd6 0x1a4a0a3c23f02ba 0x150c3c2854f07fa 0x26841d482590ab6))) (q (q (w 0x24bc2a6415b8aaa 0x227c0ae815b076a 0x87e1dd83a48413 0x10e42ad890b015e) (w 0xeac368426782b6 0x99a19bc82d14ea 0x227c0ae815b09c6 0x18f2133c2090aaa)) (q (w 0x1c741dd87dd11a6 0x283a19dc591074a 0x29c051833b02ea 0x8c40da810d01b6) (w 0x65c1108903044e 0x56c1da855b04b6 0x51c2aa820904ce 0x1e4a053c15d113e)))) (q (q (q (w 0xea449741478a36 0x5741da83090a9a 0x1b040a387ea82b7 0x25cc1dd81478fd2) (w 0x172429e85688413 0x7542e384d70d42 0x1ae437e8a230a9e 0x1e92133c25903f2)) (q (w 0x154c3c94245848a 0xeec3f487eb0e0e 0x227c1048267048a 0x56c053823f02ba) (w 0x56e2aa844a814f 0x96432381c90751 0x24744da8a1882bb 0x155411fca5b0413))) (q (q (w 0x56e05381e302b6 0x91612d822113d9 0x24740ad81f9077a 0x252a0adc0a703c6) (w 0xbfc11642678932 0xbaa00ac1fb002a 0x242c05788570776 0x156c215801509c6)) (q (w 0x56c44f84390aaa 0x11040ff4015814e 0x156c21840af84b2 0x56c44f80af09c6) (w 0x15540f180a7002a 0xbc41dd8336845b 0x8b4057889f09c6 0x1554215887511a2)))))))) (q (q (q (q (q (q (w 0x56c44f81e3002a 0xe0c12d4015814e 0x28f44f6415b83f2 0x15540fc878a845b) (w 0x5600a80a703c6 0xbae40585310291 0x153c3b582f18dfa 0x1b2217fc2010662)) (q (w 0x207c3ce881d0a36 0x1b3426b89b88613 0x83417f43318d96 0xcee0f183a913da) (w 0xdb635d81490d95 0x23441b6817b14f5 0x8040a3853910ea 0xc24119822f01b6))) (q (q (w 0x51e19d81fb0382 0x7e41d482ff13d9 0x1ae217fc1e304b2 0x834539876b05e2) (w 0xbc60f189ed0402 0xc263ce81491039 0xcee3d281491051 0x29c44f82ff028d)) (q (w 0x14ec5394147802a 0x6c38742ff841a 0x1bf423487590f6a 0x27b410682010ed6) (w 0x29c0a384e303c6 0xbc200dc14702b2 0x54053801b03f2 0x51e1dd875e8037)))) (q (q (q (w 0x5e2178c4d71251 0x145c24e417982ba 0xdc640f8821103a 0x5444f8a6d02f1) (w 0x5643c540158036 0x5400d80a703c6 0x19d41a0895e802b 0x7e42e387370d6a)) (q (w 0x75412c80bf10da 0x5439085550e6a 0x1de446d80c88037 0x6c1e185570e56) (w 0x227c2aa873503aa 0x5439080430daa 0x268400a80be814f 0x16741994159814e))) (q (q (w 0x21d42e486950c6e 0x1cdc394853710a2 0x5e639c889f0a16 0x10340bc86930e75) (w 0x29c39c81590df2 0x29e00a8721113e 0x277c10084b513d9 0x1ca429c88570292)) (q (w 0x1ccc390889f03c6 0x7f427185550e6a 0x215c1dd872882b3 0x138c0ac873b0a62) (w 0x566399889f03fa 0x14542a581c9069d 0x14e442886950ad6 0x1be420687330e52))))) (q (q (q (q (w 0x99c0ad86b482f3 0x1cec29888510cd2 0x10340ac873702f2 0x227c0f1801b0df2) (w 0x6e00a80a70e66 0x99c00e81470d69 0x1cec45682bb0e6e 0x1ce41dc866902ba)) (q (w 0x29c399889f0036 0x7e425b4147802a 0xf6422384e303fa 0x14542a6854b076a) (w 0x1034349856b0e76 0x18fc34a81470df2 0x1ccc00d87390772 0x227c00a86d5014e))) (q (q (w 0x7e450d40158086 0x14dc1ff87fa8037 0x25943fb4043848e 0x9b430f8832814f) (w 0x1bc2c885c2828f 0x7f429586d101b6 0x5662ac86670a16 0x56e32d80db0739)) (q (w 0x18bc03c837907dd 0x159c4fb8695055e 0x15442a684970a2a 0x135c08b815b076a) (w 0x10c3f587e90fbe 0x268c2af89eb1216 0x1574233889f0872 0x1fe2021c01504aa)))) (q (q (q (w 0x2044415871506d6 0x276a03cc7c10eca 0x153428a807909ae 0x242c0538857076a) (w 0x10e412a80430abe 0x10e00a855d113e 0x1a5412a8a7512b9 0x20b4414859110a2)) (q (w 0x227c2ae81590086 0x52021c0150ab2 0x78c0a340798ab2 0x157c3fe40a7802a) (w 0x10ac417871906d6 0x29c3e4876d1032 0x5444f825500f2 0x187c50d40438086))) (q (q (w 0x1e612a891d04a6 0x5d403c82550e31 0x1642021c0150086 0x54021853b0ab2) (w 0x227c10f885680f3 0x242c021853b0ab2 0x5412a84390abe 0x724247404380f2)) (q (w 0x5943e64079835e 0x136428863f009a 0x29f2053c70f1435 0x215c42c885f0682) (w 0x51e21588510d0a 0x1b043f5893b0e0d 0x10ac21c81470776 0x95427141598a76)))))) (q (q (q (q (q (w 0x6a0adc0150086 0x95400dc70f04a6 0x10c0ad817502cb 0xeec1254043802a) (w 0x1cec46d815b8e52 0x1cea0bcc5590a16 0x1ccc136853502b6 0x1ce444f81e302f2)) (q (w 0x56e02180150ab2 0x10340ad86650e51 0x227c12a84e30df2 0xd7402180150ab2) (w 0x111a00ac043002a 0x153c1e4853314d6 0x17242b585151102 0x7542e3864b0d42))) (q (q (w 0x1bf435686b907fa 0x7ec2ab82590a86 0x148c1ee40438aaa 0x15542ca888113fa) (w 0x292c4f9819882b7 0x27cc42b84391216 0x1dcc0bcc4391216 0x56c2aa85570086)) (q (w 0x96443040438872 0x40401b81d08333 0xe5422c80cd0996 0xa3416485270a26) (w 0xa3c045888b064a 0xec40c9835f06ce 0x36c07b830f0072 0x34c10b820d0462)))) (q (q (q (w 0x188c32585af0aee 0x60c29f863f1246 0x107c222834510c2 0x1e4c3d283fd0332) (w 0x1e3c35d879f0f2a 0x1e6c36e87990f1a 0x27cc1ef8043005e 0x10e42ab81fb02b6)) (q (w 0xde2aa801501a6 0x8043b582eb14e5 0x7ec37e86b913da 0x14b2021c1e304b2) (w 0x5401b81e305fe 0x3342ab8178819b 0x155401b80430ee6 0x10c01788608087))) (q (q (w 0xdc296820d03f6 0xde00a81e301a6 0x1ffc36381830c4d 0x36c0c98939001a) (w 0x20c435681a507fa 0x96410a85430462 0x61a021c4390166 0xaf415b894f099a)) (q (w 0x1654440838d07ba 0x1c1c28087de819b 0x215a080c7930fda 0x156c485859113e6) (w 0x10c3b98439019a 0xdc2ad8a1303f6 0x145c18a415b802a 0x1c043d187a50fe6))))) (q (q (q (q (w 0x3340ad8187805e 0x10e42ad80430ee6 0xdc0fd80151426 0x75429b87d28087) (w 0xbc35c88311272 0x33605982590332 0x22044fe838d07b9 0xb840c9415b8b2a)) (q (w 0x9bc0c9421f84e2 0x87c190831d0116 0x69c03481e8843f 0x4e407a868902de) (w 0xc9c10f80130016 0x17240268859118e 0x1dcc509859113e6 0x540fd8561019a))) (q (q (w 0x10e401b804302b6 0x3343b9815b030e 0x5421c81fb0086 0x7ec5214043806e) (w 0xdc00a81e30a5a 0x14cc3f440378086 0x13628880788087 0x7fc03cc1af045e)) (q (w 0x171a066c1e3006e 0x19a413387a114a6 0x239209cc8510b92 0x1b743cf87a10306) (w 0xdb419d8139005e 0x1554204887f0612 0x7041178201106a 0x33421c81ff0392)))) (w 0x66c1e3006e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,711639116379045935),(11,70730204205267426326708425),(12,12618090910408166268950),(13,102814807367708),(14,36574286196931022201487422),(16,12618090910408166268998),(19,99516071198864),(20,14630510679),(23,516155),(27,596743319594624159887301263407),(28,693282995252667918627511648273),(29,1049431082355728518),(33,128650981597290),(34,74962256293719262833090758),(36,316946806048821131826755272721),(38,133606166388905),(42,11476918411),(46,8892344073855182692555),(47,16616688715103144019930474951534026758),(48,85837127803393394184757267),(49,1085496168627699915),(51,73148719967821232088760490),(53,38689980168235117118619710),(58,122406174417886809864421391),(59,17780331215454958779525266803148406798),(60,16309346473),(65,87421241925767),(66,10603716638),(70,16174530623),(73,202324166189163),(83,98967322066972),(85,232760536037143350028437635098),(86,8412728728487013326993),(87,8929305097852251512976),(89,10671595667),(90,571997215223593969963784331458),(91,282277532887434866873424109578),(93,66498742214450520209424524),(94,123705729687688),(95,92369581219870),(100,38689980082641982837833754),(101,131956429144110),(102,601695079751765680986897760303),(103,8892344068353730928655),(104,111225898316026437949841425),(105,16308756627),(106,41377109994087445669194070180339712194),(108,14631026783),(115,73148498426724169733521542),(116,136904030486741),(117,716158662683549838),(127,71946372038738822674668787067001118734),(128,517286693199920006494791190548759783850046),(129,123709555384531),(130,2028466290842674116885172300431366),(131,117570471193471488694116358),(136,123615100178952994481725446),(137,316946806159501596269281476640),(141,100949106390486919353589774),(143,616563056637858646062888263775),(144,5030617007164097216256603729575983),(145,616563056637858646062888362079),(146,125356406538407),(148,111611101692043),(149,12618104422856248549398),(152,716158662481797206),(160,837756402579759239),(163,2765621837830481952020195993088266589845307424),(164,38689980141206370179760175),(166,123709555024025),(169,1035947225267167434),(170,9150666052579115155622),(172,329433212684682469766927387957803830722592),(174,16712089757),(177,2454429084703073424759330862997526),(178,12550545436),(179,299616249482075198741457092633),(188,2765610945138471067560703692755934935039467552),(194,80273610948643),(198,2765621837829589516089278342797420362000220184),(199,873790146729820294),(200,7158124910807975280774),(201,106662426919046),(202,15235186856),(203,12147957907),(204,837761900204933178),(205,873791246241448070),(206,873797843311214726),(210,13087703208),(212,2271899778577775211286597128749090),(214,11342651527),(219,1035923583082487942),(221,75264044999737504878420162),(222,3984933617467857805337),(225,118758598451350),(232,2170465435547780508135207559380998),(235,1835103),(236,299615645683329272013247643682),(238,13577817018542716682333),(239,102266259726474),(240,8633913992245169733770),(245,7464243683368047159212507136426018),(246,133049028091990),(258,1378133375302656018),(259,1378164161628233746),(260,9187568551774012260532),(266,1089973376486105234),(269,4427745561524495081490),(270,2292182181531633852519286414000145),(278,8929260061856380600488),(287,75264561576132708438229136),(288,11585037197538547351599),(290,1035930180554915996),(299,15680308985534809235473),(302,7158124917955404873866),(303,1117025760575815797),(305,134706416525492),(307,111225898316026437949988881),(308,1121529363625836713),(310,9187568552323768082606),(314,15571148995),(315,136903694917813),(316,14794739153262386675778),(329,9150666051479267565736),(334,104575551798932480008347677),(335,125356876390568),(337,1085481323139809415),(339,113263121064070),(340,4746653366473757405117045034991750),(341,119310837670039),(344,131952670908528),(345,14020070494803673833564),(348,128108541304966),(350,16711819465),(352,103372086810108639601950742),(355,1026919682362630278),(358,124523824063859528122957904),(360,4353868500592994271264),(361,16712007861),(362,12175328513094859710474),(363,8929151952371149840465),(364,8671005656920886976706),(366,8302021236950171861131),(371,8634058125027780444298),(374,1090003059340124272),(375,1117012564825276509),(376,8929278040516533821549),(377,9187505493131415535773),(379,8412670175645147922626),(380,16711581864),(382,106389641527147771350720529),(388,4746653355892335664174074098499631),(397,522479686430359615),(399,8301967189356127182993),(404,614091105900292577526392905928),(405,1657386792259280973),(406,4464630030378300071992),(408,911196413096941575295514501136),(411,337599987989856966822883478162977159888928),(413,5030616993863773342167530157260847),(414,36574249303439574166642705),(415,36574249204354884806352922),(420,1085481323207401670),(427,8412728724089973784721),(428,16241819817),(430,102814941585438),(438,4746544404475157444751875641827344),(439,8892357587952868163778),(440,940907578724466818134221725798),(441,119860996235410),(442,133055135768722),(446,124826055505240290765250582),(447,136905439477865),(451,72543851184605551442641040),(452,9150675058121249792105),(457,95668115595310),(460,8855410028568279982230),(461,12765664862997775114269),(464,129203219939358),(468,16711483549),(470,125356406595726),(473,58491062446367912084334588903823769617),(475,8412728729037172129949),(479,4192704813597812861973959344860469212970549282),(497,123709823770769),(502,119861331779730),(513,62129588371536),(514,1562819447361355838),(516,136905507012787),(521,2028478672963555933725056765018140),(526,47524079486250547640262190856686264342),(532,35667481079691966308540478),(533,136355684073591),(534,8377150211930747717907568852140119),(535,14056963983500848717912),(541,68917073748282960992862402),(542,2393542236974530736983432948293646),(544,133053390684329),(548,9187528014429160898656),(555,616566986015765833424005963970),(558,32644945160718757900181533),(559,125903880405126),(560,1094503917638443206),(561,2454431560583041301546289728946210),(562,1062978720112394410),(563,16242262243),(565,15705358563),(566,13872528070710259392600),(574,35063091988392191936053318),(576,1035953270701809766),(577,8412589098755616530578),(578,936862535235526815),(589,119861331779735),(590,1711438234930520171),(591,70730204160228680669446282),(595,8634013086278767951950),(598,15532703509397612847192),(601,11585037213481465929757),(603,1080992019110232232),(604,74962293209726508034818248),(605,1117024664621220008),(606,136905506881717),(607,4650209049288385172251914334521745915045961810),(609,75264524655623515829674192),(610,8265069165717538734161),(611,4722888959807229542442),(612,86441553689108172293513230),(623,8892384605151780503753),(625,711654512695975969),(626,8892384613399460028624),(627,16108069068),(630,13688060625574446301264),(638,194071386480720),(640,63145348290971401981518527232611934237),(643,8892357587951592947865),(645,136905439977703),(652,75264561576132711256842407),(656,16711983320),(662,126455783997599),(673,119858043002970),(676,13355951674954057474095),(679,136351522816120),(698,111829918476951087208980562),(701,1909596618668884030),(709,1035941727305842822),(710,14499438098204019736582),(712,16644980855),(714,136905372786904),(715,13355929156955920621615),(716,3481969),(717,1292567181070221326),(718,3547451),(719,1458345),(720,4464630041924447559775),(723,3514641),(724,3547409),(727,3547417),(728,131956428775520),(730,557109591964627067424224297022),(731,3547421),(732,2596440611529651937663506589097998),(734,75264635376620353525006503),(736,12080971862),(737,316948316837003108563388907534),(738,13577380161131920351249),(739,238048227221546),(740,1945625415687847998),(741,68917073748282960456048834),(742,103367622207080622914215958),(743,316946806048744553038152515598),(744,3383599),(747,3481903),(749,1171591),(752,8302012226449093894172),(756,3947882487389488365582),(759,873796744135131270),(760,299616552525258933874517852185),(761,80273610948675),(762,3285323),(763,15503581334),(766,711649014735487006),(767,1035908187906162790),(768,15052993570294320398402),(769,1089951383434608754),(770,133602676637816),(771,113812541137055),(772,1080944184179867760),(773,4464643553821968793662),(774,702641815480746012),(775,269902967976462551764787347462),(776,3023183),(777,8265127720761850642528),(778,316948316837003108563388940310),(779,3481935),(780,3514703),(782,316948317648898574874971881534),(783,16711639209),(784,8412471994168711987334),(785,3383639),(787,21269980649851854681295169527417667606),(788,38689906295681632461873181),(789,3514711),(791,3383643),(794,279807395206457740615961870370),(796,104877672438231267207782414),(797,132506252411087),(798,1116972981198831736),(801,13892837511),(803,136905439903924),(804,1053922586415644778),(806,87421711663243),(807,1089973376486072489),(809,10671579283),(810,11142189238979146334225),(811,120407194714251),(812,2941271),(814,15237519570472431738927),(815,1661887643309064234),(816,3416427),(817,3481963),(819,1876088),(823,38689980082641982032527398),(824,1022436975872401546),(827,3383667),(828,73148498426724169733521551),(829,3449203),(830,136127403826747570550662301185919206703114),(832,8302030247994227081244),(833,1414189110826229786),(836,106663769268362),(837,87421308977238),(839,716157012677836886),(841,544998783139414078),(843,1040445877024710791),(844,123708951339206),(847,716155913770188824),(849,119856901996639),(850,129206240657503),(851,1715941834691952702),(852,1891582220159402046),(853,136905372664009),(854,98967322034200),(855,9187505490382569357407),(859,2454458798286921186300601679102022),(860,128654941421674),(862,127008761307271),(863,113261778632782),(876,684627416971264024),(877,102266259095598),(880,62871522033746114272919691),(894,102266662355002),(895,1026927379749421224),(897,35667481124729061489754129),(910,2596440611529356789766573640638486),(911,2596440611528729532905826700935185),(926,15302295720),(927,783706608773414958),(929,837749804301860922),(931,119858848399450),(932,136904701575369),(933,927821796849270862),(935,8855274911783164182555),(937,981864992377716826),(939,123157383282784),(941,8486488676587890385090),(943,10537279574),(945,8929151935873978343439),(947,614091105900292577526392914120),(951,837735507831504920),(953,702645114417979425),(956,711654509138894875),(958,837756402310529047),(959,1008885483583037465),(960,32342123247850964247633937),(961,126455918166118),(962,133052987932786),(987,133052651946000),(1001,38689980082641982837874730),(1031,38689980141206370381160495),(1049,75264561576132708505338024),(1051,125356406595719),(1053,127008962789574),(1054,9150621011627119288416),(1055,9150621011629736509529),(1056,9150666047626010296409),(1057,3449209),(1058,3088753),(1059,8412589094907325833362),(1060,1909591120775200827),(1061,13872496542763753201752),(1062,337600320053427373449650429308147123609622),(1063,2596440611528729586949022229438486),(1064,1860057022767808574),(1066,316949224417054763541892415544),(1067,316948316947827721182896439328),(1069,36574286196931022469922886),(1073,74962256293719262832951494),(1074,1026940026280878283),(1076,4722897959306681270298),(1077,98967724818478),(1078,132503232036894),(1079,3547423),(1080,34156102367667107039404046),(1081,1661862350514634790),(1082,1927611017178366014),(1083,123153289109600),(1085,16617053857906804222867422093791944710),(1086,106389641527148872540037137),(1087,16644882551),(1088,136905574195431),(1089,86441553801714655652192281),(1091,11142315339769518088206),(1092,8634058125577939419334),(1095,28412671558197507069829142),(1096,10671571097),(1097,80273610948694),(1099,16711950489),(1100,129666223386726824151810070),(1101,13087522911),(1102,97868280176775),(1103,10603716655),(1104,3416379),(1105,2580767),(1106,5801160379221589802771945644883994),(1107,1008886590141939808),(1108,7158151948349799022735),(1109,316949224306275218258498379805),(1110,1116979576859156510),(1111,1026942225639629000),(1113,8412728724089973891266),(1114,13825720415),(1115,878304192523108507),(1116,15369715807),(1117,64080595611984007657504902),(1118,3449175),(1119,316947713149000699972029997085),(1120,1085496168627699916),(1121,113812541005919),(1122,87421443276936),(1124,2810191),(1125,5866771760855013965910),(1127,3416445),(1128,3514655),(1129,1058460275534053515),(1130,123709555335313),(1131,5771837486),(1132,136351925067834),(1135,87421510426771),(1136,8264857502583775559738),(1137,716150965162065966),(1139,842269348257251467),(1140,87421711687819),(1143,3416411),(1144,136123913954124955811270482328714163101705),(1145,16644055126),(1146,16644833409),(1147,842259997576028190),(1148,257522661258232982507863982102),(1149,126457260597382),(1150,15504015535),(1151,15369224287),(1152,68917073707744516361486534),(1153,1482918),(1154,4280081522647210631193),(1155,127005338452110),(1156,102266259619903),(1157,123159933321309),(1158,15503745190),(1159,8412728714190879137937),(1160,56831271654679736190198901637774491662),(1161,136350046027871),(1162,8929278060856559296542),(1163,28411490926041094410125326),(1164,16242229367),(1165,8486340030308973068315),(1166,2040037),(1167,12550586515),(1168,123709689503900),(1170,36574249303445074409619530),(1171,1089984367642452046),(1173,8486515704232968560834),(1174,1089950282781990928),(1176,2028448957264014187361744988487686),(1177,3416435),(1178,1121528814004224168),(1179,11745337430),(1180,11275575382),(1182,96218677100679),(1183,62871522033747764010164363),(1184,8486488676033771954310),(1185,9150422825756194070571),(1186,113810125013127),(1187,14020102020550485614621),(1188,927844338850447388),(1192,2596440611529836535731724501770269),(1194,13087703215),(1195,8412728727938734350530),(1196,1085491220020134095),(1197,932332543839166510),(1198,208914793455708),(1199,202317723689040),(1201,15100256345),(1203,9187505493132019597506),(1204,8412728729038447247554),(1205,16711876777),(1206,119858445148206),(1207,1044962120163614886),(1208,981864992377716831),(1210,1302675),(1211,8892357587952331268290),(1212,87421510361227),(1213,68917073707745065244672168),(1214,136354543018136),(1215,14631419999),(1216,8855419025868774957083),(1217,15369617503),(1218,10671571091),(1219,14698143891),(1220,927821796849270879),(1221,15101296841),(1222,128656685744223),(1223,113259362115600),(1225,113261375381550),(1226,131955220676703),(1227,119859250454586),(1228,21269615559050744215693932671453626399),(1229,1121530463741853863),(1230,119310837670022),(1231,120407194837134),(1232,133056410632361),(1233,133051376918556),(1234,86441406115155582617075737),(1237,15503605935),(1238,123709823754385),(1239,4464630031477811691576),(1240,316948316837138248991225921562),(1241,136905506881749),(1242,75264561576132711256850599),(1243,8043708243427744768027),(1244,13577380165530571079783),(1245,8892384612849704247497),(1247,8412728726838417309849),(1248,136905372663977),(1250,708130114515660456140170567702),(1251,86441664356061815668711446),(1252,5756068777307792465944),(1255,114363102093451),(1256,65289373713508319225839750),(1257,126455515504774),(1259,1873567821649920062),(1265,13577744960948678787176),(1266,1914100217960792144),(1267,9150422813659485626426),(1268,1085491219147604103),(1269,136904701657257),(1270,126455783997608),(1271,74959009283906837427200087),(1273,136354475475033),(1274,9150639005139001606187),(1276,8560329705973794537666),(1277,208915330392156),(1279,581901340111485294469973606594),(1280,1080992019110232231),(1282,1080981022584717456),(1283,8080547694432385982598),(1284,990879339733221515),(1286,16443154598),(1288,15101239504),(1289,15503450247),(1290,8117553796213210562699),(1291,1121528814205984976),(1292,133053390684326),(1294,202868486209644),(1295,941344690761965702),(1296,87421443252359),(1297,131953476305008),(1298,1013397337601597575),(1300,1558295504352436253),(1301,2596440611529651937663506589106201),(1302,783713756471443502),(1303,932332544376061998),(1304,8597218680626048745606),(1305,9187577552375861838018),(1307,86441406115155032525709329),(1308,1482902),(1309,136905507012789),(1311,1080990915840237712),(1312,10670530583),(1314,156546505898354161178027518096747805097990),(1315,1121530463741403303),(1316,8855450560964926316688),(1317,777501306706093033125370060847),(1319,1121530463741403286),(1321,8855491099955487432747),(1322,125355601158291),(1323,15790989454375851376702),(1324,4543769826039658703862692223344687),(1325,131953543463056),(1327,136355750281306),(1329,8264843959342521901073),(1332,1089999768255258822),(1333,684626314707779617),(1337,98968060362872),(1338,1116978477548707933),(1343,98967321976944),(1344,5801001905668187577310696190451729),(1345,47522984132125641791178723186801106970),(1346,98967321780343),(1348,711652313672720417),(1350,7600761203479598972961),(1351,22655985245877914182769337640733492615960590934063),(1352,8855139800492855271457),(1353,16241868966),(1355,14020642521776344760406),(1357,133052182536306),(1359,6567824608945344020626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313607 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba02ac05503bd 0x33401b80af83c6 0x56e4d081fe8273 0x61e0f18037019a) (w 0x111c31f859110a1 0xf2413386b083bf 0xcdc41f88410b32 0x8fc21581470af6)) (q (w 0xdc21c81e3030e 0x51e09c8773019a 0x1e920c3ca5b0c8d 0x125c0c3802f067a) (w 0xbf4322859909e6 0x1e8c3d0840d0682 0x78c01786bb0e02 0x33401b8139028e))) (q (q (w 0x4bc2ed8192806f 0x64a066c16902da 0x33606980cd01ee 0x4e612c81f90349) (w 0xf720a3c8e9019a 0x152c2de8385095e 0x10a20c3c20d097a 0x87e21c890b151e)) (q (w 0x18fc2ce8a4b10a1 0x273c19384430c96 0x2a34043816b0286 0x27cc0bc8a91043e) (w 0x6f20bcc4391216 0x1e84380879f09ae 0x155c0bc802f0dba 0x14b42aa818713e6)))) (q (q (q (w 0x96c10689030452 0x34c21c81e303fa 0x5e600a8037028e 0x1a220c3c07f0cad) (w 0x4a20dec193036a 0x3dc041412980fe 0x23a409c81928107 0x7209cc0b30106)) (q (w 0x4e401b421f8a2e 0x4a40334139802a 0xa1c0c984e7030e 0x12bc24383dd04fe) (w 0x8a4296854d0a96 0x96c02a82211206 0x19e4ba808303fa 0x18f4017840d0c15))) (q (q (w 0x4a630187430c1a 0x5fc38b860b0e31 0x27cc2c8818d03be 0x1e520c6c4391216) (w 0x1e943c98701067e 0x43c0c6802f0f46 0x4a403f818702d6 0x884296847b0b22)) (q (w 0x25d404181fd04b6 0xdc0bc813900ce 0xde0f18439002a 0xf2033c1c10751) (w 0x96a085c10b0386 0x9fc08583db00ce 0x176c0c9820d04f6 0x14c06982310466))))) (q (q (q (q (w 0x19e078816902da 0x9ec13f83db0211 0x176c0c982150446 0x5a40b680530462) (w 0x4260ae80b301e2 0x19c084802704b5 0x155c0a1406781e2 0x21a2069c0d3028e)) (q (w 0x224c30182010a6e 0x43c4ba82310e86 0x34c0b4816d00a6 0x5b402980671442) (w 0x10e401b80f102d2 0x189c3a94037802a 0x3d406d86030d16 0x4263b186ce81a7))) (q (q (w 0x1a7a01dc1cb0075 0x7e453f410b81e2 0x4e601782428253 0x221a0a3c2851375) (w 0x202c240415d805e 0x46e219811a82f3 0xb620c6c27d0eb5 0x9ec28341c384fa)) (q (w 0x77e0cf82688397 0x251a111c437111d 0x12d449a42438b02 0x92e2c189b8848f) (w 0x17a2133c27d1255 0xe141c34269805e 0x9f6017887084f7 0x6a2055c02f0155)))) (q (q (q (w 0x161c02441a988de 0x48e09181d68093 0x1c7208fc11f03ad 0xbc0644287886e) (w 0xabe21383b28193 0x140215dc4250c4d 0x14dc21642d9805e 0xbae48e89b485c3)) (q (w 0x3fa17ec91d0a31 0xbc52c40ff82ee 0x7ae2be81ea85ff 0x72a187c533077d) (w 0xbc12041cb850a 0x1ae2bf806a8483 0x9b2142c261050d 0x36c15d426d8a16))) (q (q (w 0x242c3c287470b82 0x95412981690ee6 0x7f42af8439049a 0x15640fd826d13e6) (w 0xdc0f18439002a 0x3c4126816884db 0x9b600a803704da 0x97c05384d70485)) (q (w 0x212a121c6b91446 0xa1e3ec87d5124e 0x13bc1a084d70d95 0x94c1ac42bb89e6) (w 0xcce0f1831583fe 0x34a19bc26d006e 0x5a403f80f113e6 0x34e041843902d6)))))) (q (q (q (q (q (w 0x1fc085817f0c19 0x20c0b58169130a 0x42c48580d28217 0x10e42af824d04aa) (w 0x69400681bc81a7 0x25d4129861f1066 0x78c19b80d3123a 0x15641368037002a)) (q (w 0x296c2204015806e 0x12624c8048806f 0xed44f980f10731 0x1aec0c186dc81a7) (w 0x936542854e8217 0x200a136c15d0fd1 0x7642b4433789ae 0x210c467840f0a82))) (q (q (w 0x1aa44eb8693046e 0xd1628b802f135e 0x1f44262831b0e05 0xc6e26b85170d8a) (w 0x1a7417085990125 0x1fc448582b30d2a 0x1574401831b0abe 0x8e410e40939012)) (q (w 0x13bc279851f0a3a 0x1fc210ec5410a8a 0x17242ce84b30aae 0x24cc25f42b3805e) (w 0x203c40142e191de 0x46a18dc02f002a 0x1d40af434f8c22 0x8c410280db0bbe)))) (q (q (q (w 0x14141b482010432 0x19ec2e4886f0c3a 0x80c23140758d52 0x141426c84db06c6) (w 0x145c22d85970c3a 0x1aa433d857b0cc6 0x1b345408736840b 0x1cd210cc89f0de6)) (q (w 0x1bc2dc436b893a 0xe0635986d306f3 0xe0e36583790de1 0x145c10c836b093a) (w 0x21442e4869510de 0xe821b5c591113e 0x1c8c36a86f9068a 0xde437743878e36))) (q (q (w 0x156c3ca438d8d92 0x4541ccc55d072b 0xe1c5418381022e 0x227c2e4886f0432) (w 0x1bd210cc59106d6 0xdae39c86cf06f2 0x8662c8889f0432 0x8e402fc05f0139)) (q (w 0x3f407080dd046e 0x214442689af0b4a 0x1ca43f686c100de 0x1d343f187a90e0e) (w 0x164444f82190dca 0x1bdc1bc87ee813b 0x164444f873b0da2 0x279a04ec09d0433))))) (q (q (q (q (w 0x132408a86e70abe 0x1bc2e4886f1506 0xf0436986d50d62 0x22921c3c89f06f3) (w 0x21bc070833910f6 0x1bc2e4884d01fe 0x1b043f583c50796 0x1f8c3d487070e52)) (q (w 0x2741c386e50e9a 0x2762c8889f0432 0x81430e88f70e41 0x1c6c44f8733122a) (w 0x74207fc7350e46 0xec433780df01ca 0x123c24681a7051e 0x22f4233873501fe))) (q (q (w 0x6fc24b846d0d52 0x1c8c42886850a82 0x37e44f8855046e 0x1c842ad82d90e55) (w 0x214434a80df0aba 0x275c47785c90b3a 0x37e36a86f9113e 0x1414135818b00e9)) (q (w 0x1d6354867b0c3a 0xa3c1d8815703d1 0xe34247848d034e 0x175c233838308b6) (w 0x2a0c35488bd0af6 0x1d41cc85c910de 0xe045418117022a 0x21542a0849701be)))) (q (q (q (w 0x172428b868510de 0x1bba03ac89f10a2 0x246c3fa871102ce 0xdac2c8807481bf) (w 0x1b9a03ac591113e 0xde403a40e5917e 0x17a03ac591113e 0x38406e80fd0b4e)) (q (w 0x170c43a82370472 0x1f8c3a6889f135e 0x1ca4360806f0f52 0x18042088a9680bf) (w 0xf141e588a50222 0x17c07088d10d2a 0x1bc2e1887510a2 0x1c1c39487ed0d82))) (q (q (w 0x1b943a687e30f52 0x17e2c8889f00ea 0x271a03ac34f0b89 0x203c39040dd81c6) (w 0x1ce2070c89f0e6a 0x4e207ec7290a6e 0x251447040ff8402 0x1f4416080db02d2)) (q (w 0x1adc34282970c46 0x1f843f883651096 0x8f42af80d3100e 0x27ca069c8051012) (w 0x1e5c017801d00ce 0x2024403851701a6 0x9540494067900a 0x6f2049c015100a))))))) (q (q (q (q (q (q (w 0x27cc04940d392ea 0x34a049c0150fc2 0x24c07881690276 0x200440387b30b22) (w 0x24e00a81e300ce 0x78c033815b1001 0x229a033c0150126 0x20c0b5898500fe)) (q (w 0x2cc47488a680ff 0x1fc41b286290e16 0x20c03f88e10c26 0x7ec129875680ff) (w 0x1fc445f870a8127 0xc6c3ab855b04b2 0x24c3cb81fb0a2e 0x145c03f8067002a))) (q (q (w 0x5440487e1100e 0x28441f040678b22 0xdf43ca407f88aa 0x27ec01786950dba) (w 0x28240cd41118d26 0x262c1f0838f04fe 0xdc0ff415788a2 0x59e0f18333006f)) (q (w 0x1e4a0c5c963135d 0xbc196819b93ce 0x39436941d18d26 0x39628b83c113ce) (w 0x1a4a102c2d90ff1 0xbc2024237880e 0x1c1c01782368473 0x1e4c3ef8939046f)))) (q (q (q (w 0x43c19f42c18fde 0x101c052869302d6 0x153c3a385c100fe 0x94c490801b0f0a) (w 0x59c2af81f904aa 0x28c0b6401b80ce 0x8b2051c0f1017a 0x20c0f181b71206)) (q (w 0x59c051801b03f2 0x23a4069431b80ce 0x1c02196c25b034a 0x7aa19cc795080e) (w 0x212403585990f7a 0x7ac3fc406b805e 0x6242cc826b06ca 0xbc064857b0c3a))) (q (q (w 0xcfe28b81110672 0x1e941b282390539 0x8e638c87fd05de 0xb042468459067e) (w 0x21242cc81ea85df 0x1da441787a31056 0xa341bb82ef0f8a 0xa9c0878143001e)) (q (w 0xc9c052834d02d6 0x8c425d807f01b6 0x85c12c82211242 0xc6c4ba832d0346) (w 0x25f40fc80830b22 0x19c0b380a30036 0x17fc12c832c854f 0xbc1a2801d0c1a))))) (q (q (q (q (w 0x27bc0c285f30a2e 0x1b6431e86090e86 0x61c4c386031126 0x7e40418591054e) (w 0x19c0b380a30036 0x173452083ee8037 0x27ec34a86230c5e 0x1d1c2e0840706ca)) (q (w 0x29c3c286ad0a9e 0xf20b3c25504a6 0x2f40b680250146 0x6160fd80f10396) (w 0x6140fd855f02cd 0x176c029809682cf 0x36c1a5816d02d2 0x18ac1fd85cd08a6))) (q (q (w 0x1bf40178a570d26 0x1ab42a787470b82 0xa9e0c281fb03c6 0x1d443e783690cf9) (w 0xec402082ad05ea 0x15a400c812b075e 0x22f40ce854108da 0x9fc1bb86850d2a)) (q (w 0xbc1f088510d52 0x4441fd833908a2 0x39428b80db01ea 0x44611c8a391242) (w 0x3dc177c5db02d9 0x4462c881108637 0x1fbc3c982370fbd 0x248403f834b0222)))) (q (q (q (w 0xc6c0c282a704b2 0x446033801b02ce 0xb2c01c81a90ad9 0x25440e785ab0d2a) (w 0x1f6c13480c910a2 0x101c0be834b0212 0x1c5c06d807f023a 0x85c12c8a391242)) (q (w 0x1e143fd83c1005e 0x1fb441786cf0f46 0x164408887690dea 0x59c0c281fb09d2) (w 0x6c0fe80670036 0xe3c50480968223 0x11444c5834b07c2 0x25e4cf841908a6))) (q (q (w 0x1fc161855b09c9 0x6a60d1845508a6 0x114402b838507f1 0x25dc09e841502d6) (w 0xfe20e7c78f0e86 0x15e09e816b00ae 0xf841c2827f033a 0x1a4c3e3423788a2)) (q (w 0xfec20a89770f96 0xd540e7802f046e 0x25c12d81a30352 0x6140f1831b03fa) (w 0x156c35c4097930e 0x62e0c581d08353 0x4420e7c67902d9 0x19c00d8167012e)))))) (q (q (q (q (q (w 0x38c44c8a568037 0x201c39689f30dd2 0x19e44f88090fc2 0x1bdc39d81770431) (w 0x38c2e640978da2 0x1b0c0bb86e68223 0x220c38b41678e56 0x74637a87ed0e72)) (q (w 0x1b4c10cc1770d65 0x74434984070df2 0x234404b809d02ce 0x25e44f859110ea) (w 0x2024403890b0d25 0x1e141cd85c0813b 0x7e40b2835d0e8e 0x16444eb88ef0666))) (q (q (w 0x59600d8253113e 0x25a0b3c32703d5 0x25e00d8165015e 0xab437d81050e09) (w 0x21a41f980b10046 0xd9400c8021080e 0x128431a40218ef2 0x843fc87ad0ea2)) (q (w 0x6fc22883e106ee 0x15041fd83390ad2 0x1a4c28b834d08da 0x85c03f80e50316) (w 0x1a54342825b1242 0x23bc35488bd10a2 0x444356402193ae 0x8412c80bf0a86)))) (q (q (q (w 0x153a010c6a9117a 0x8411c802384b2 0x742010c89f0582 0x7e401087fb1536) (w 0x164443a88d1012e 0x6c0338165113e 0x6e41874021802a 0x100443487570406)) (q (w 0x1a4c09382590ad2 0x1fc404e87970a2e 0x1f84403872d100a 0x1a143d888090eaa) (w 0x19e2c888510d2a 0x59401bc1e3006d 0x11444d685e0812f 0x27634983fb080e))) (q (q (w 0x1ebc34983fb0159 0x27612d81a3013a 0x1ed4101816708a5 0x21a41fd84010eb2) (w 0x6940938693121e 0x96405f85430dfa 0x2144334809d0562 0x243c11c409d913e)) (q (w 0xb0404e881b0f96 0x19c2c8809703f2 0x6c44f81650042 0x27fc3ed4097802a) (w 0x5342e283d5079e 0x56c0ff86cf0712 0x27641587c7102e 0x17d413c832f05a9))))) (q (q (q (q (w 0x13740f582070bba 0x15b41f883610172 0x1c5c1fd82171452 0x7e448780ad0f0a) (w 0x7540e98827013a 0x1fec09380c910d2 0x20bc39c87a31056 0x1f1c3b488150fda)) (q (w 0x19c04b87c5102e 0x840b2801503c6 0x23bc42886950cd2 0x164400d889f13ae) (w 0x19e4e486d48043 0x25e39b81710e29 0x1e1204ec2530a9d 0x157c01040af84a6))) (q (q (w 0x2e612c87568163 0x7438588011342 0x27cc3748517068a 0x20243aa88050f2e) (w 0x227c2c880150f62 0xde058803681cb 0x51425085f30825 0x288c003800d0022)) (q (w 0xc3c39b400d84b6 0x416394871b0e46 0x4ac20e81710825 0x1b5c0ec411181c6) (w 0x11bc25081110dbe 0xa44088416585ea 0x1f64379807b0626 0x44617a846f02ca)))) (q (q (q (w 0x1d343d481eb0fd5 0x85c12c81050222 0xa2c1bb81bf001a 0xc9c1da83e10a82) (w 0x114c228898b07c6 0x15a41fd846f05ea 0x19a428b818b0d26 0x22f442886950d0a)) (q (w 0x23442bd86170d52 0xf9400a889f10ea 0x2c407285910042 0x3601b81f90036) (w 0x1c62072c171138d 0x1cec07180e50046 0x343f786f70f4a 0x21d4468803703f2))) (q (q (w 0x6c44f80b10b22 0x9644d08784801b 0x114c19382cd0712 0x38c07287170832) (w 0x1ce43d1882b0782 0x201c37a87ed105e 0x21440108015001a 0x2c42c8887511a2)) (q (w 0x200a006c01b113e 0x145c2b484d70ab6 0x214434a8015100a 0x296c1ac4105913e) (w 0x135c0d4411183fe 0x22dc1fc41298252 0x964056886504e6 0x11441e781290346)))))))) (q (q (q (q (q (q (q (w 0x27ec2b483fb08a6 0x1152094c6950a2e 0x105420b8357137e 0x7e409440ad815a) (w 0x840f181050222 0x227c058859110a2 0x442058c00d0036 0x202440d87cb015a)) (q (w 0x8400a81e30162 0x2b401b40b1801a 0x2c440b88070f8e 0x360108015001a) (w 0x234407280b90e15 0x1ba43cb80e310ea 0x16443f0872d0126 0x7f402f402183f6))) (q (q (w 0x21b42a786ad02e2 0x7ec12a8253014e 0x17a01bc01b001a 0x1ad405f86f902fa) (w 0x340fd801b0daa 0x19c0b88218815b 0x17e00d805f0163 0x114c067815d0351)) (q (w 0x1e1205cc6fd0832 0x38c05c85430b9a 0x17c49c82590d5a 0x7f40fd801b015a) (w 0x5dc38f405f801a 0x1bdc39d86d101c6 0x840fe805f0fde 0x175c35488bd002a)))) (q (q (q (w 0x342c880370af6 0x271a010c01b113e 0x36c468803782e6 0x96401388750e16) (w 0x24c36287570f2e 0x17e0fe81fb0e5a 0x1a4c203855f0e8d 0x94c05387850a9e)) (q (w 0xdba049c89f04aa 0x1a4c1fd8451079e 0x2b639887250e72 0x5844888299020d) (w 0x1e3c3d587a70bc6 0xd2c06782650e8a 0x114c1b7823b064e 0x26bc2a083fb037e))) (q (q (w 0x2fe44f85170d26 0x1e8c36780370e2d 0x4341da83cf017e 0x9c06d80f3007a) (w 0x96c0d18217044e 0x1a140e581fd01f6 0x185c35488bd10a2 0x24c43a88d10af6)) (q (w 0x164402f80ad03f6 0x227c0068021002a 0x134c35c40378036 0xfcc26081cd0592) (w 0x49c26a861d0192 0x6543a3856906ca 0x2e43c286fd04be 0x2b401b82591272))))) (q (q (q (q (w 0x275c47788510d2a 0x17c049857b0bae 0x340fd8021002a 0xde2c8801b113e) (w 0x1c6406d81730b85 0x1b4412c802700de 0x7f401b873b0a9e 0x6c44f85910042)) (q (w 0x1d5a006c00d03f6 0x1fc200dc2530c3e 0x1e5c38582d90ab6 0x191c22482088043) (w 0x754401802104b2 0x1a5445088ef0b8e 0xbc42889d70b92 0x201c29b801b0f2e))) (q (q (w 0x6e00680150fc2 0x187c0d28a730dfd 0x8648e853b04a6 0xde0cf81c90c8d) (w 0x286400380110c41 0x194370400784b6 0x1d0c01eca3306ae 0xf3444b891d0f1e)) (q (w 0x13cc3fc405f8a9a 0x7a41d88019061a 0x228447785d70202 0x15ec3348695117a) (w 0x19642886a913ae 0x24743d5803d0d15 0xf62a683cd112e 0x1942ad87bf140d)))) (q (q (q (w 0x5ac2c685a300fa 0x7a41b48069003e 0x75409583af0762 0x22f42eb818903a6) (w 0x14dc354857b0cde 0x25d402f802f007a 0x96404d801b02a2 0x8c406d81b5034e)) (q (w 0x15341da84af092e 0x27b4114854b1206 0x840ff80070442 0x340f18037123a) (w 0x1a6404c80a8803f 0x28cc1ab89ad060a 0x247454f80130016 0xf3444b854b0076))) (q (q (w 0x24fc4bc403b8a9a 0x7c3e3860306ae 0x12bc1e6803b12ea 0x152c2a681b50912) (w 0x884114890313da 0x6c44b81ff000e 0xdc010891d03c6 0x91c2a54007801a)) (q (w 0x8b200dc2210452 0x1c00d86470952 0x78c0068021006e 0x115400b807e800f) (w 0x5e26b824a801b 0x3200fc3350235 0xcd413e400d92fa 0x200c0a487968077)))))) (q (q (q (q (q (w 0xc6c1fd8156807b 0x2144467890912ba 0x135c12586690cd6 0xf0410e405f8f3e) (w 0x1ef437886690d0a 0xbc0a488510ec2 0x484184849900be 0xcec109819f04b6)) (q (w 0x80401e81f906da 0x1c2ac81c1045e 0x8bc026801503c6 0x2092026c0070382) (w 0x2da02fc7a10292 0xebc4ae837b07d2 0xb72032c7930f3e 0xebc3fb89bf06be))) (q (q (w 0x9b409387bf0c92 0x12c08780650292 0x175c46881e702c2 0x21d40378695117a) (w 0x38442886a90af6 0x29240d683b5113e 0xf402f804d029a 0x80410980db06da)) (q (w 0x96c1178233028a 0x67c0d081f90382 0x1c2ac84f9002a 0x964385403d83c6) (w 0x200c3cb87570566 0x100c193807e8097 0x2142026c3391242 0x25740518695113e)))) (q (q (q (w 0x9642ab8339009a 0x1c2ac86fd0f3e 0xc9c18584a680bf 0x15ac164851d00d6) (w 0x1a4203811d07e2 0x69c2ab81e90fee 0x85c12c89030e26 0x6244fa81d50d72)) (q (w 0x1a5447785d70b8e 0x21444eb857b0b92 0x12c0ff805f005e 0x1c0f18559007a) (w 0xbc3e9403d802a 0x156401e87a114a6 0x1e443f403d800e 0x27d40ea80428097))) (q (q (w 0x292c2f585d703ca 0x96448181a70aae 0x23640258043849a 0x1c2ac803d0aee) (w 0xcd403a403d83c6 0x1e743c8849900e6 0x1e4c3d287a10d76 0x1c2aa803c8097)) (q (w 0x1362ab804c807b 0x27c01c806111e1 0x16a42d785b70142 0x1cc16783110c36) (w 0x5f4193834b0f22 0x1e4c36e89e700fe 0x1d043c687990f4a 0x5cc08b86148073))))) (q (q (q (q (w 0xe40c2889f0e42 0x36c0a387950672 0x8c44f687010aae 0x1aec10b820d04b2) (w 0x1e5c46c81fd0dfa 0x15642aa879f002a 0x78c003803d03f6 0x15b41b3860e8073)) (q (w 0x1cc036829d12a2 0x69c3fb81e9080e 0x96448187130aae 0x74c3f486b90d96) (w 0x175c2e3818903aa 0x15ec2e4869511de 0xbc003885113ae 0x15642aa81fd0086))) (q (q (w 0x78c003803d03f6 0x1bc2003c039005e 0x212a01cc7e90782 0x131a01ec24b108a) (w 0x1fa43f384d708b6 0x10e0f687ed0fd6 0x1b44157834109f9 0x20243f7882d1052)) (q (w 0x135c28b803c80bf 0x20144018801007b 0x1243cb4061900e 0xbc3d0879d0d76) (w 0x201410f88008093 0xeec3cb4065900e 0x1ae01780490f26 0x1fc43cb88ab0e15)))) (q (q (q (w 0x1b60ac87e1100e 0x116c26b865f0495 0x1e637786f500eb 0xf043f680750fcd) (w 0xf04379407580f2 0x5c0bc40798fd6 0x1f9c1e086ee80fb 0x145c0e887fa8127)) (q (w 0x1e741e0803c8133 0x1b743c987a30f42 0xbc400e403d8f3e 0x26e01783710496) (w 0x26c01c80170125 0x1d3c4d28736802f 0x234400b87eb0de6 0x214443a86690d2a))) (q (q (w 0x213a00bc03d005e 0x641ca4039805e 0x145c42586850c46 0x1e843ce877d0782) (w 0x1e9436e87930f46 0x23442ad80988137 0x37a04cc01d10ea 0x208439987e70ab6)) (q (w 0x156c102409f8132 0x16ec45088ef119e 0x1d3c39b8715146e 0x20ac3f586cd0de6) (w 0x1bd204fc02f013e 0xf0454b40a193f6 0xc9c22783fb0142 0x2144334869509e6))))))) (q (q (q (q (q (q (w 0xed401785910932 0x27c04980790143 0x28aa03cc09b0b22 0x1bdc39d8719022a) (w 0x24140ac409f8fde 0x1d5c053825f0d5a 0x1c02051c9f304a6 0x1e843cb86bb067a)) (q (w 0x1e5a053c02f0f46 0x2014374870b068a 0x5643d88755100e 0x27cc2c880a3014e) (w 0x1b62ad806c8147 0x1fbc417855b0471 0x212c3c140ad8b22 0xf042b4869b1086))) (q (q (w 0x97c51186ad09ae 0x2de12986b90b82 0x1bcc39b80dd0e29 0x164405b80168173) (w 0x27401c87a4802f 0x1c6437b873b01c6 0x5e2c880170fde 0x26c0178079013d)) (q (w 0xe62c880170aba 0x1e636d825310d5 0x5e434d83bb0959 0x1d5c121854f04be) (w 0x94c2ae88d71446 0x26e11e80cb03e6 0x2434233815512dd 0x26a04fc55d0366)))) (q (q (q (w 0x1c065809f04aa 0x28c3b980608137 0x5fc02f406193e6 0x202453a87190dee) (w 0x1dcc036406180c2 0x18405680a700ca 0x1864f981f503e6 0x7cc149847311f9)) (q (w 0x1e5c46889c480cb 0x56443a872d0e16 0x298c39640a380d6 0x17a053c4e30d8a) (w 0x1644051880914ea 0x1ac036405f814e 0x3c402f80ad014e 0x18412d802701b6))) (q (q (w 0x7202fc1f500ca 0x97c0bc802f0776 0xac437e87570a9e 0x7cc032893704b2) (w 0x1c065809b00be 0x1e40fc831480bf 0x28741254061800e 0x5e42ae86b909ae)) (q (w 0x27c12981f31446 0x1840f9809d04be 0xadc242406184a6 0xc9c143807f08aa) (w 0x164424c82cd0b8a 0x118a035c6850cd2 0x1504208840f09b6 0x209417689fb0ad2))))) (q (q (q (q (w 0x20ac3b287c10e2a 0xdc4342859100d6 0xfec4fd406d8d2a 0xed405084511056) (w 0x5dc0be86f88137 0x26c036801700ce 0x19a434a83710662 0x164401e802f10a2)) (q (w 0x16640ee89fa802f 0x212c343868d119e 0x1e744f385170932 0xbc3c987a30f42) (w 0x74035892c807b 0x8da035c59110a2 0xfec3fc898b130e 0x1c543d089fb05b2))) (q (q (w 0x2284477806b1056 0x164442889d70d2a 0xc6c01e825b03ea 0x17c00386db00ca) (w 0xd143ce406b80c2 0x208440f86ef0e22 0x1644035875d0f72 0x18400386db00ca)) (q (w 0x1c440b8873280d7 0xe403380970132 0x85c00b859100d6 0xf40f981f504b6) (w 0x18400386db00ca 0x279c54b401780be 0xed422883fb0136 0xf400b80930d4e)))) (q (q (q (w 0x1b6c032805f0b22 0x195a00bc00700c2 0x261c18d863d1152 0x1b440be82390072) (w 0x1fbc3e587190dee 0x164412d8017105e 0x1940fa81f300be 0x5e00380610db6)) (q (w 0x153c12f802f0be1 0x1bf40bc86ad1446 0x7cc00b82591272 0x1c03086db00ca) (w 0xa542088930802f 0x27ec1b183690536 0x188c46783af0762 0x10442586850d0e))) (q (q (w 0x1d0438087430a2e 0x1e8c3d087990f1a 0xf5445740398f26 0xa1c229845502a6) (w 0x1a1416685c5064e 0x74428892d0cd2 0x5cc30a401d8932 0x1b3439b874f007b)) (q (w 0xe4017801d0e2a 0x115450f810c803b 0x246c017803c8073 0x1c44364879d0e66) (w 0x3c401c83b5003a 0x9c06d80ed01e6 0x7cc12d81a3044e 0xbc2da401d83ea)))))) (q (q (q (q (q (w 0x1bf40bc825f0f0a 0x164400e82590562 0x1b6c03281f300be 0x7600b800700c2) (w 0x3c439d8173109d 0x964013871901b6 0x1dbc2a786d1005e 0x7d400b80fb003a)) (q (w 0x17c21c859103e6 0x5e00380610db6 0x760fd81f700f1 0x87200bc007002e) (w 0x1ba43348685107a 0x1ec43aa88050d8a 0x155c485885710a2 0x1b6c0fa804910fe))) (q (q (w 0x1c00b855913e6 0xc8c29382f6804f 0x11ac28982e70b16 0x2c0628791051e) (w 0x58c47c85570aaa 0x69c0f781b101f2 0x83424c822f0462 0x1e7436e877d13ce)) (q (w 0x1e4c3d0878f0dfa 0x1e8201cc02f0f36 0x1fe201ec7eb0172 0x10640282d10aae) (w 0x155c3ca83fd0225 0x1e7a024c5550f3e 0x662026c555009a 0x1340f9803912ea)))) (q (q (q (w 0xe601787a10f4a 0x1e5c02481f50215 0x66c3d086db0072 0x1c00b8559005e) (w 0x5c2ac86db00ca 0x29d442b4039800e 0x21fc01c80271012 0x126415d402793e6)) (q (w 0x7d412c875702f2 0x21fc428866903e6 0x20241688a5e8093 0x1b6c2aa80270092) (w 0xe400b80070ab2 0x5c02089f310fe 0x9e4f9887f0072 0x13ba020c1f50ee5))) (q (q (w 0x19a4401883d09ae 0x8a026c87f10a2 0x1bdc43e86d103f2 0x1b6c02680410092) (w 0x21fc428863f000e 0x5c2ac855513e6 0x1b32020c0270072 0x1bcc402818303ea)) (q (w 0x156436d80270082 0x1ae2013c007002e 0x1060f9825900fa 0x214433480070db6) (w 0x7cc011404990fe 0x1360f982b08047 0x3141b983ed0205 0x83411885130aae))))) (q (q (q (q (w 0x1554235825b0452 0x9e01380170ab2 0x9c01180390091 0x5c2ac86db0aaa) (w 0x1b6c013804d000e 0x8e00b80070ab2 0xdcc1f6828313a1 0x65c44e85130aae)) (q (w 0x7cc114820d044e 0x1664020402783ea 0x153c12d86fd1092 0x8c0f980271446) (w 0x1554032887f08d6 0x5c00385590db6 0x15640fb86da8047 0x1e00b8023000e))) (q (q (w 0x120a00bc0970de5 0x193a011c22f041e 0x45409c4027833e 0x1bd40b887168073) (w 0x1e5c17f88028083 0x105c0a3828c8093 0x27b2026c55b082a 0x5f435a405f8b3e)) (q (w 0x18605880670df2 0x5aa011c1b30045 0xa5c3ed4067940e 0x1ae00c83b11042) (w 0xa0414482fb0971 0x162a036c889063a 0x291203ec05b00a6 0xac0f0409386d2)))) (q (q (q (w 0xc2af855b0466 0xd0c3388494812f 0x24434b82a5064a 0x75c00180d912fe) (w 0x48c0a04099836a 0x124c23a8a130012 0x2642af81b5054a 0x2640de88b48133)) (q (w 0x26600480050006 0x26e00488ff0245 0x50204bc1b1012d 0x73a04dc6430136) (w 0x22d407b8099000a 0x26604b85570136 0x26204dc95703ad 0x1a8c4a240998abe))) (q (q (w 0x27e00180d912fe 0x3dc0b440998132 0x10d43f440a18132 0x47c11f40a38e6a) (w 0x27a2053c8ff116a 0x99c4b380a700ba 0x22d404b88ff0012 0x1af42ab81d70142)) (q (w 0x22d42ab855b08ce 0x1a3a004c55f0142 0xc06c897f0122 0x2600480290132) (w 0x284c11981b1039d 0x1607b80050aae 0x5a202ec27b06e9 0x1607b8005027e))))))))) (q (q (q (q (q (q (q (q (w 0x27a41a582a30651 0x1684051409183ae 0x1cdc39987390ab6 0x26600280091226) (w 0x7542ad85710085 0x24404c84350f26 0xe4c004891311fe 0x1445a855b0146)) (q (w 0x155c23386bd0aae 0x176c00288b50ab6 0xe7c23e4005812e 0x157c0024009872e) (w 0x10cc3a54005813e 0x5aa021c0050d16 0x1a8c045809180fa 0x25e4bf80d9000a))) (q (q (w 0x4c404589750285 0x25c2ac816d02d2 0x25e01480d912fe 0x10d42fe40998aae) (w 0x10d4399409f9126 0x10d439b40a18fce 0x19dc2ba40a78fd6 0x212c42d8685074e)) (q (w 0x1ce448a88ad0012 0x28c48984350932 0x54c2cc89e2815b 0x249442582c90d1a) (w 0x126426b8571076a 0x7b43f6809b0163 0x29c0518913015a 0x226c47f88b50142)))) (q (q (q (w 0xc7204dc55b0132 0x1822050c26f04e2 0x822056c00f0026 0x113c459854d0a52) (w 0x226c47f826712ce 0x26c2af809903ae 0x259c5188550816f 0x75c44d88ff1166)) (q (w 0x2dc20b841507ea 0x22d404d800503ae 0x135c27685748137 0x11440eb40b78ae2) (w 0x26e04d80d88173 0x2fe3f784330fb9 0x17fc30185170161 0x2c6304863d0c92))) (q (q (w 0x216c19383a7016d 0x126422d844f0012 0x17fc30180b10a2e 0x1824449863d0c92) (w 0x261c04d40b183ae 0x3160458940816f 0x26c00280b70162 0x10ba058c0990ab6)) (q (w 0x159c24c845b0012 0x17fc301851709ae 0x1824449863d0c92 0x162c04589850ae2) (w 0x2c41fd83f707ea 0x26c04c80050ab6 0x17602e81d68013 0x2dc4c486570135))))) (q (q (q (q (w 0xa1a058c009000a 0x15c403a837101a2 0x19a405f898d132a 0x17542e888cf1086) (w 0x3c40ea815d0ba6 0x156c02580e7131a 0x1a4044855f1326 0x4f44bc898f0162)) (q (w 0x142b880b71312 0x26004809b0132 0x1422f88c30d5d 0x1406280090136) (w 0x197434a404b8136 0x1d0c2c5856d12b6 0x135c22d855f07ea 0x182432485ff0c06))) (q (q (w 0x3141fd855b0ae2 0x26c04c80050096 0xd6a025c09b130e 0xb744b38455057a) (w 0x3c09e897900ba 0x261c4c181d71312 0x2404d8099000a 0x1404840098096)) (q (w 0x224a025c09b0116 0xa4025800512ea 0x244bf809b0012 0x10ec35284de8013) (w 0x226c31d845302a6 0x75c1a5818d11fe 0x18a025c00901b2 0x1d9a02ec32908ea)))) (q (q (q (w 0x18a03ac8c108ea 0x54c16f805d0586 0x9c41fa895912ce 0x230423a82b9063a) (w 0xd2c00282670ab6 0x230202ec00903ae 0x1b415c88fb0502 0x1b622981d680c7)) (q (w 0x1b41c580b30845 0x22417189708113 0x18c0e1863b02a6 0x240eb834b000a) (w 0x247a025c05d0096 0x54c16d89710d46 0x75c1a5800512ce 0xa43d588b90012))) (q (q (w 0xaa2031c04b00ba 0x158403189590d56 0x240eb834b000a 0x17401487ab012e) (w 0x259c31d40638096 0x1eac02580630386 0xd2c02e80291172 0x13da025c00903ae)) (q (w 0x1d202ec47508ee 0x114c20b84e50586 0x18e4c1897f03ae 0x5a44c3800f0085) (w 0xf4c03683f70876 0x75c004855b00c6 0x12c45a898312fe 0x2622021c1d708aa)))))) (q (q (q (q (q (w 0x2622009c00f0026 0x141c2898700ae 0x75c4bf8415116a 0x25dc20a845100af) (w 0x25fc4c180130086 0x12c0eb8009000a 0x75c05a806c8013 0x22d447f889b01b2)) (q (w 0x20ec02240438012 0xa844c288ba808b 0xc8418e808b04de 0x2400283f507ee) (w 0x1b40eb8415082e 0x11744cb404b8086 0x25426b813712da 0x5b434080531126))) (q (q (w 0x1fa4006889101e2 0x114c22a87df000a 0x12c01481d70086 0x34c04588d280c7) (w 0x10c00487ab00c6 0x34a031c04b0052 0xf4c45783210116 0x22e422a845300c6)) (q (w 0x10c02580290f56 0x75a031c1d70012 0x133c2464075830a 0x3425582a10692) (w 0x18ec508807507c2 0x1fac0eb80090086 0x36025802900c6 0x285c18189670b29)))) (q (q (q (w 0x18c3f5806d001a 0x12c01488b90f56 0x112006c00903ae 0x156c2338455133a) (w 0x344bf80090aae 0x1d22021c1d7000a 0x1054146804307a6 0x240eb806d082e)) (q (w 0x34009898312fe 0x1342294043800a 0x25fc4c180130086 0x2400281d7001a) (w 0x75c1a588b4801b 0x21cc4af4043801a 0x269436e404b8af2 0x75443787930e42))) (q (q (w 0x18e4af804b0cea 0x1841198393034e 0x16409a80f9120e 0x2400285790016) (w 0x75c45a834d064e 0x10c05380d9001a 0x18c1c9406d821e 0x18411a81a70366)) (q (w 0x27c09980c1018e 0xc5c1fc810f00da 0x26fc02283850632 0xc9c00285790376) (w 0x3641a1834d0012 0x226c4598043014e 0x23fc45a81d7001a 0x156c051846708a2))))) (q (q (q (q (w 0x10e0eb80d90abe 0x36444d88ff0b95 0x10c45a800d03ae 0x10c2ab80d88087) (w 0x262409e83f88087 0x15c4c3886506ea 0x260c021800d000a 0x29a2022c0b912fe)) (q (w 0xa3415f82b50ab6 0x25fc0228417082a 0x140eb89830026 0x2852009c00d0012) (w 0x11645d8375027a 0xc6410a8067045d 0xf3c1e68863046e 0xd2c00280450516))) (q (q (w 0x4c1a183470012 0x261c2ad84670abe 0x11602181d7001a 0x1e3c0d381d50095) (w 0x181c05687750f7e 0xc9c0028045121a 0x10c00681d70696 0x156c2af80090026)) (q (w 0x22ea022c1d708a2 0xfdc0b588c30116 0x140228415130e 0x4c1a183470086) (w 0x56a002c1d7001a 0x5ac02c813b120e 0xd2c004834d0116 0x4c021800d03ae)))) (q (q (q (w 0x2401487ab01a6 0x155c002c043000a 0x332022c97f0027 0x1174383804b9412) (w 0x1abc1c7806512da 0x265c45984d708a2 0x22e43ef87eb0fd2 0x15542ac80450696)) (q (w 0x1eac002800d03ae 0x2402180130052 0x1174032896c8087 0x106c1c887070a9a) (w 0x1fa44cb88b309ae 0xd2c45c87df0fd6 0x1564021844d008a 0x4c01487ab0aaa))) (q (q (w 0x75c004800d000a 0x26039803a800b 0x3640987c30519 0x20b2009c57d000d) (w 0x1c014c57d0afe 0x15fc3ec403b800a 0x11647a80068087 0x2a24374877f0e59)) (q (w 0x1408e80aa80af 0x140034059859e 0x112030c57d000f 0x160c0034045800a) (w 0x1400987dc80c7 0x19619b88048027 0x1da033c6391451 0x1441287371302))))))) (q (q (q (q (q (q (w 0x1d62c085b080db 0x8c203bc0051361 0x249c3ee40898936 0x25e002815e8123) (w 0xfc204cc00502c1 0x141f7409b800a 0x28e00283b0813f 0xc42053c005075d)) (q (w 0x1418940ab800a 0x2c600285c2815b 0x21d205ac005122d 0x142bd40b7800a) (w 0x2fe00282d88173 0x1b6a000c0050001 0x1443440c1800a 0x31e0028848818b))) (q (q (w 0x2662064c0050cdd 0x1400a40cd800a 0xf6002803c802b 0x72067c00501c9) (w 0x1403c401d800a 0x34600282e080f3 0x24f2002c00500d5 0x3544b3402b8056)) (q (w 0xd2c3e388170c76 0x1aaa035c34b08a6 0x1192035c06b07a6 0x1ce4129856100aa) (w 0x20840848297087a 0x7dc50b87890f0a 0xc0c37a81fd03f6 0xf4c1eb88af0876)))) (q (q (q (w 0x115422983b512ce 0x1f1c40b85730ade 0x1ae03587ed0fb6 0x1bd40be81fd0d9d) (w 0x1ae035845507ae 0x1ac38b81fb1535 0x270413b878480d7 0x205c0358977079a)) (q (w 0x18ac051406b8f8e 0x226044851281ab 0x14ec2a584b50c0a 0x155423580d98aae) (w 0x6941b740dd9102 0x374292847903f6 0xf344d940dd88a2 0x1cf206ec06b01ba))) (q (q (w 0x1ac25e89c10a42 0x11ac2a380d881bf 0x155402e84c309ca 0x37406f844d00d6) (w 0x1fac1b2806680d7 0x15fc3fc87150e6e 0x1c404b40678ae6 0xd44261845281b3)) (q (w 0x205c2ca896708ae 0x37648c84a90f8e 0x6ec45980e908a1 0xe206fc7c7102e) (w 0x2bc2b587a30436 0x28a41b0836703be 0x16ec45088ef119e 0x10ec37a87fb1106))))) (q (q (q (q (w 0xfec1e983d70e2e 0x37c229845505e6 0x15dc2b787c7102e 0x1ce43f689190a76) (w 0x36606d80d8815f 0x16fa06fca0d0a99 0x152c04b849704ae 0x1edc112807102ee)) (q (w 0x17dc50c822f01b6 0x1f1c40b80230366 0x88a011c5770ade 0x69c51c80db0082) (w 0x8c3c482591206 0x37441588970dea 0x10639c80af0fb6 0x56a04bc1f90f09))) (q (q (w 0x36411940e18042 0x173c33a81a710de 0x5dc1bf807b0b8a 0x10404b86cf05ae) (w 0x225c37a80230f12 0x37441585770ade 0x246405787db0e72 0x5b402980d28047)) (q (w 0x246401187c702d2 0x28cc1a986e08083 0x14411480af9242 0x23a44bc8097030e) (w 0x3c430188fd01c2 0x205c02080f701ea 0x246401180dd0f8e 0x23f2011c56f000e)))) (q (q (q (w 0x15bc00a8001102e 0x24642bb8023100e 0xfe162803e8047 0x1da020c897000d) (w 0x1964002407786ca 0x8c40d380db08fe 0x114a002c2211206 0x9d44fc409786ae)) (q (w 0x27e415a848c81b3 0x3862cc80b881bb 0x5c43f080410dc9 0x1fac2bf870702ea) (w 0x540fa800081c7 0x1fac2bf8793005e 0x61c05740e583fa 0x224c114897900a2))) (q (q (w 0x104041897504b6 0x1ca407287e1000e 0x1eac3af857f01c6 0x1460fe87eb0fca) (w 0x1440fc82530b81 0x1ca407588ca80a3 0x1b040c0870702f6 0x20e02887e114d6)) (q (w 0x2242057c12d11bd 0x2bc041889300a6 0x604383817b0e52 0x1443f08a6b0d82) (w 0x940a588c48107 0x20c077816902da 0x29ac0bd87070e52 0x14436087e10302)))))) (q (q (q (q (q (w 0x3bc512816c804b 0xdbc03187ea8107 0xf5c1e786810fde 0x51401287e50f56) (w 0x2be0d6893880c7 0x1c1c0b980830e51 0x9402886c1015e 0x1ca434582ee8107)) (q (w 0xc04186e502ee 0x2ea041c0510d82 0xbcc2a8844d140a 0x14c027808b000e) (w 0x2cc449857f0c9a 0x2f4372817d0e0e 0x14436087e50f56 0x7ec3f58083004a))) (q (q (w 0x532027c1c9038e 0x5dc38386e500c6 0x1b04027872902e6 0x102027c02500a2) (w 0x1b940c288970052 0x1c1c0b9817d0e52 0x144360804f1272 0x186405b4025804a)) (q (w 0x13e2be873a8083 0xa5c028c0d5016d 0x20e15b88ae80c7 0x28a057c3210646) (w 0x26c3f58633117a 0x204c3e189690ff2 0x26e1da83fb0ade 0x26c059c3d30051)))) (q (q (q (w 0x2bc3ec830d0616 0x114c22a80db021e 0xc9c409816d02d6 0x7d43c3409b80d2) (w 0x1c6038807b0d9a 0xc8c229808308a9 0x204c03887d90642 0xc9c04d873700d2)) (q (w 0x1f0c179802880e3 0x2cc4b440839026 0x10f204dc8130f86 0x1bcc00b8699051e) (w 0x204c3e183d712ce 0x1fac01483b502a2 0x15cc2b784550106 0x1b42aa882a8167))) (q (q (w 0xf5c3fc801700ce 0x1c5422984550136 0x2cc3ec81510ae6 0xbcc014832700e2) (w 0xc9c40987c30052 0x20c010825a80cf 0x63c37081fe80db 0x8bc1188031148e)) (q (w 0x67c114822114aa 0x259c1e9830500da 0x114c40987c307ae 0x1cdc014806d88aa) (w 0x19e402832700ce 0x824038c229148d 0x45445180988137 0xb0c25b40398072))))) (q (q (q (q (w 0x20ac035882e8167 0x2d2035c57f0afa 0x155c044406f80de 0xdc48e829e8113) (w 0x14dc01140b58422 0x2f624f83248177 0x5aa06ac1db03e1 0x2ec03b408b8116)) (q (w 0x38e40387f10fc2 0x544362805700dd 0x39605087a680df 0x28ea066c3fd0199) (w 0x7cc0fb8179096e 0x21fc29c80bb07a6 0x39c25e817881cf 0x39e43f85390176))) (q (q (w 0x228407380ff00bd 0x225c37789a50b76 0x15dc0668801024e 0x1ccc43f85390ade) (w 0xd405e40cd8a72 0x256c2ae8251046a 0x4ec09b8a2d0e7e 0x2140178771027e)) (q (w 0x15cc05a8006806b 0x8c40178771017b 0x39c07a8a2e81cf 0xd60428777006a) (w 0x176c02982490e85 0x8c40b68653005e 0x296c244831e80a7 0x240c00d82d3036e)))) (q (q (q (w 0x4bc02d825b033e 0x238401087910e86 0xbc329805301ee 0x1d0a029c573000e) (w 0x3d401087910116 0x15cc003802f01ee 0x54029816900a6 0xd604280350ae6)) (q (w 0x3dc12e88fd00f9 0x5ac003816d123a 0x21404a86070ae6 0x93c11a4053806a) (w 0x4dc0c881b103e2 0xd401787910f4e 0x2140b78053010a 0x8d40f7803480b7))) (q (q (w 0x16c047874b041e 0x21401780530f22 0xd404288e7006a 0x16e01780530f22) (w 0x238c01780d50f21 0x16c07b80f50e96 0x14c042803503c6 0xf042a687dc80fb)) (q (w 0xb4c048408b876a 0x14312849701a2 0x8a4203808b0032 0x1f3c35f894906ca) (w 0x15743eb855f08b6 0x1f6c3ea807d0356 0x238c0ed8559120e 0x3d4078874b0dc6)))))))) (q (q (q (q (q (w 0x1f3402d80db01ee 0xd40f180530f22 0x15dc2b9802f010a 0x7140d98078800b) (w 0x94c003864705d6 0x23413085730ab2 0x2f4117800502a2 0x30c48188468033)) (q (w 0xbc3cd878f045e 0x140a880191212 0x15cc0388006806b 0x6ac37e808d1212) (w 0x64484802f006a 0x1a00cc00502a2 0x1bf201ac0210ae6 0x8cc11882250356))) (q (q (w 0xd44848007149e 0x140a8808d0032 0x26a002c02f0ae6 0x6654980070366) (w 0x291c0f785250759 0x7cc00c8605045e 0x66003891d0a76 0xd613782710649)) (q (w 0xb1a028c0bb00a1 0xc4003891d0382 0x22405d87e080a7 0x3842a6854b090e) (w 0xc8c19381bb09e6 0xb4c2a684970912 0x54003891d0452 0x2bc46a4035806a)))) (q (q (q (w 0xd4402834d07c6 0x14c0cf81b714b6 0x400a8007123a 0x274a01ac22b0062) (w 0x2c2029ca3f0062 0x1cb438580bb02e2 0x3b422987e10dd2 0x28418e819d115e)) (q (w 0x121c2448089014a 0xb4c12c854d0586 0x24740cf81b70452 0xc406d8001002a) (w 0x20404380690456 0xd6003803500a6 0xd402dc1f9058d 0x1c48e803100a6))) (q (q (w 0x7e43028a92806b 0x1c029c22f0a76 0x2a4c0e4840880fb 0xd4117807d03fe) (w 0x7045394035800e 0x8c411982210a76 0x7fa01ac035000e 0x2844480407d8382)) (q (w 0x8845394081869a 0x2862042c53b03f2 0x43c0a740878aaa 0x1f5429c8301018a) (w 0x12443e683b705e6 0x259c06b850f04b6 0x152c15583cd07a6 0x7244b582330426))))) (q (q (q (w 0x24740ff807d1526 0x1f4444b87910f4e 0x640008015006a 0x296c1008007000a) (w 0x1f4117408b8032 0x1da03ec0190116 0x105c05d87cf136e 0x26b43ed87cd07f6)) (q (w 0x153451984870112 0x1afc12c822905a6 0x14c0fc808500be 0x1e9c3c887d100fa) (w 0x640008015006a 0x160028007123a 0xf4c16984890101 0x7d446a805b00be))) (w 0x8bc1188031123a 0x214002804300ea 0xcc0050052 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(2,131953878630478),(3,2031744),(4,4169446089253156413457),(6,1080980472493310064),(8,125356406538387),(9,16644685902),(10,8590729263),(11,8855148809893817745441),(12,131953878769742),(13,16712081589),(14,1974318),(15,100949475365900790123339790),(16,2039995),(17,16241320050),(18,704545),(19,133053390643369),(20,16644964481),(21,96218677174407),(23,516155),(27,16712089769),(28,18740527145024475680129038),(29,2031856),(30,708174244883314844925967597600),(31,977373488317800582),(32,184176788553790),(33,131955220815950),(34,2031840),(36,579423645832352694958021148719),(37,8966108518404163084436),(38,72846304054487886520344770),(39,136350046101534),(40,73144734849532535377477654),(41,136901681266833),(42,102266259726495),(43,1008893188151312417),(44,32342160285471893740666909),(45,1026919682295341190),(46,16175112400),(48,2031737),(49,316948317169161625720263786518),(50,1080992568462647392),(51,1080934836585889873),(53,133056007512178),(54,75264487721590322749251696),(55,554643082094090383697098563606),(56,1121528260758724775),(58,16107962497),(60,11678318638),(63,1117016416606290072),(65,8855450579656489574512),(67,129205099987110),(68,1099011914909556914),(73,19109680895795185690677187267669344262),(75,8412728728488221622417),(76,10551816850382935736334),(78,136351992578168),(79,1558296054712647706),(81,12618104419557713690646),(83,12618104419557713788950),(85,1504246261309063182),(86,1504246261309030414),(87,8412710712440176369806),(89,1080992019110371496),(90,16711639219),(91,235304079245374),(92,233105055989822),(93,16241320023),(95,940939013525417476616874319901),(96,12483674158),(98,576525627449294874),(99,233104384860219),(100,4722897941713689853990),(101,131956429144110),(102,69519064334946859039023136),(103,10551803339584254976022),(105,127006613430410),(108,1044962122311254216),(110,8560329705973995913410),(111,136903694655654),(113,599230686903379401957360255002),(114,13960241230),(126,133051511136286),(141,12322888959833724805134),(146,125356406538407),(163,1085496168560730313),(194,132506251944089),(195,120407194738827),(201,106662426919046),(240,8633913992245169733770),(260,9187568551774012260532),(269,4427745561524495081490),(273,2914797253721464234006),(288,1414189110826254383),(290,1035930180554915996),(305,134706416525492),(314,15571148995),(322,38689980015079740278038550),(355,1026919682362630278),(361,16712007861),(373,9187568551774012211367),(380,16711581864),(382,9187568551774012203175),(405,1657386792259280973),(470,125356406595726),(475,8412728729037172129949),(560,1094503917638443206),(563,16242262243),(606,136905506881717),(610,8265069165717538734161),(676,13355951674954057474095),(679,136351522816120),(716,3481969),(717,1292567181070221326),(743,316946806048744553038152515598),(744,3383599),(747,3481903),(749,1171591),(759,873796744135131270),(763,15503581334),(770,133602676637816),(779,3481935),(780,3514703),(784,8412471994168711987334),(789,3514711),(797,132506252411087),(803,136905439903924),(810,11142189238979146334225),(816,3416427),(819,1876088),(833,1414189110826229786),(836,106663769268362),(863,113261778632782),(880,62871522033746114272919691),(960,32342123247850964247633937),(1051,125356406595719),(1059,8412589094907325833362),(1083,123153289109600),(1099,16711950489),(1104,3416379),(1107,1008886590141939808),(1113,8412728724089973891266),(1124,2810191),(1127,3416445),(1128,3514655),(1143,3416411),(1145,16644055126),(1146,16644833409),(1150,15504015535),(1152,68917073707744516361486534),(1153,1482918),(1156,102266259619903),(1157,123159933321309),(1158,15503745190),(1166,2040037),(1168,123709689503900),(1177,3416435),(1183,62871522033747764010164363),(1185,9150422825756194070571),(1194,13087703215),(1198,208914793455708),(1203,9187505493132019597506),(1205,16711876777),(1213,68917073707745065244672168),(1221,15101296841),(1229,1121530463741853863),(1233,133051376918556),(1237,15503605935),(1257,126455515504774),(1266,1914100217960792144),(1269,136904701657257),(1270,126455783997608),(1280,1080992019110232231),(1288,15101239504),(1292,133053390684326),(1297,131953476305008),(1305,9187577552375861838018),(1308,1482902),(1309,136905507012789),(1315,1121530463741403303),(1325,131953543463056),(1337,98968060362872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1313607 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15fc3e188b30105 0x25ac12d83cd0086 0x6840cf800500ea 0x1201ac0050052) (w 0x1c448140438052 0xd400c8a2303fe 0xb0c50040198086 0x83425e8a3b045e)) (q (w 0x142bf8018806b 0x8bc4818a72800b 0x15f42a740198a76 0x17e00c89030087) (w 0x6602f8019000d 0x17e00d891d0249 0x2404181848909ed 0x13412c89210846))) (q (q (w 0x2bc01689d3058e 0x17431d8a1108a6 0x17c00388f50696 0x1c47a834b01ca) (w 0x7ec002801900be 0x1e043f44019800a 0x1afa016c7290d82 0x1400981fb0036)) (q (w 0x1600281f70032 0x4e00280210075 0x1200cc0b5045d 0x15f404e404d8042) (w 0x1400381fb00bb 0x162002c04d0026 0x840294013880e 0x5e00b803c809b)))) (q (q (q (w 0xe201ec27501b9 0x14e40314039805e 0x166135809280a7 0xb202fc20d0111) (w 0x149402f4025804a 0x1140a38244805b 0x157c003802903f6 0x18440d87cb051a)) (q (w 0x11420b8419082a 0x156c003802903ee 0x78c12c824480bf 0x7ec04e801d0a9e) (w 0x362030c0070052 0x156c2ab846709ea 0xc1c229898b00c2 0x1c014805f000a))) (q (q (w 0x17e003857d008a 0x1b42030c57d0ff9 0x7f401440638afa 0x74039806280e3) (w 0x1c0148071000a 0x20a44a180128053 0x4e0f1857d0e32 0x1c62031c57d0f49)) (q (w 0x1c6030811d0afa 0x69c03bc59b0131 0xa4481823101b6 0x740228185009e) (w 0x1c402182210ae6 0x1c0fd805d00c6 0x4c031404f80be 0xc1c01e82448027))))) (q (q (q (q (w 0x13c03f84f503c6 0x7ec02e80451242 0x1400e800700be 0xf9c2b18502807b) (w 0xd94479407d8ade 0x1864055807d013e 0x174c2ec88ef1266 0x116448181a703d2)) (q (w 0x4c2aa806b007a 0x13c490807f064e 0x18402e806300e2 0x11400385730086) (w 0x740fd802900be 0x10c0034013800a 0x1e0fd801304b2 0x1f7c3c985550049))) (q (q (w 0x1e003803a8027 0xc1404b401d85f2 0x234400b40258152 0x15cc0f4806d0bb2) (w 0x5c0348024802f 0xfc00081ff12f6 0x28cc5238031079a 0x8a40d382310a9a)) (q (w 0x225c0cf89030442 0x1f0c010807504b6 0x14ec33381450afe 0x1c5200bc573000e) (w 0x7412c80258afe 0x28a014c0170382 0xee00f80319192 0x1cc08d82970061)))) (q (q (q (w 0x1b3403387eb103e 0xed428789eb0afe 0x7cc4b5854b0002 0x15cc2b780050392) (w 0x10e411980db045e 0x9412c8a19009a 0xa400c8075002e 0x9412c801d000e)) (q (w 0x1640534001802e 0xcac0f48047002f 0x32414c82910c56 0x14405b85990bae) (w 0x268c38b80c7005e 0x1c5437d87010e0e 0xc344f240258e1a 0xa605d80510172))) (q (q (w 0x5ac069897b127d 0x1ec01487290f56 0x429d866700d2 0xb0c0028497112e) (w 0xed4110823101b6 0x291c0ff8079079a 0x240c4cd8487005a 0x74114854d05a6)) (q (w 0xb942694029800e 0x1fa43ef805501a6 0x33c26b80bf01fa 0x135437287ab0f26) (w 0x2e427780230176 0x23bc46788d10cd2 0x17642e885d71142 0x225c01481e90ba6)))))) (q (q (q (q (q (w 0x266c243802d004a 0x36c2a683b500f2 0x8a452382210462 0x240c0d382d3092e) (w 0x1c010801d04b2 0x1b82011c0050002 0x34c4bd8967060a 0xbc484878f012e)) (q (w 0x8444b853b0cce 0x15341e682d30586 0x96003801d0452 0xa4431581d3002d) (w 0x14405b80c90532 0x343f5853705d2 0x20443b287a11056 0x7fc01680250046))) (q (q (w 0xed41e6848700f2 0x266c52382c301b6 0xb4c0d382310a9a 0x7448182210452) (w 0x1c0108001000a 0x207c0178052801b 0x29a00bc7a10fd6 0x185c31580ab07d6)) (q (w 0x8e06380b7018a 0x12c39981770199 0x20742ad87f50046 0x1cc0048335076e) (w 0x14c36487bb0dde 0xed444b853b0cce 0x8e002800707a6 0x1fa4025855b0025)))) (q (q (q (w 0x1b043d58009076e 0x7e429d86670046 0xf4c0f980c104b6 0x67c06180d70402) (w 0x27ac00b8897079a 0x8bc0e4854b0a1e 0x70411980db006e 0x84006896b076a)) (q (w 0x4e0028001000e 0x1cc29c82970075 0x8e35d879d0f26 0x5c011802f0025) (w 0x152c06d850f13d6 0x3041da822f0466 0x25ac0e080370392 0x8400681f903e6))) (q (q (w 0x360008007000a 0xac24a84d103c1 0x5e32a86c48027 0x14ec4f6860505f9) (w 0x15a011c1c1000e 0x3cc43b8285009a 0x1a2406d85ef0e5a 0x2004011822f0466)) (q (w 0x543d98007000a 0x8e00680010196 0x200c004804d0d89 0x1c2c12c8a190aaa) (w 0x36c396807b0072 0x8cc34482010f2e 0x1c002822f0032 0x32c00a87b3100a))))) (q (q (q (q (w 0x42004c00d0002 0x1c29d86670416 0x1c2c12c805a8023 0x1c29d866702e2) (w 0x1ba4396806f0446 0x8c406d80ed01ea 0x6bc0da88a70022 0x540118009034e)) (q (w 0x3400080050196 0x176c01980128013 0x17dc00c890d0bde 0x4600381b31356) (w 0x89406f80b30a95 0x240088209004e 0x4e0038019045e 0xd429d8667106d))) (q (q (w 0x1c00480110026 0x8c4aa81928047 0x8cc0618013006a 0x240088007045e) (w 0x1c01a801c8027 0x2400880130356 0x8c11482ea8047 0x4c00380111336)) (q (w 0x10400f40098012 0x4601787e10a72 0xeb2009c021000d 0x134003401f8452) (w 0x274c0f7801e8047 0xc29d86671336 0x20040398010803f 0x5440286c50f2e)))) (q (q (q (w 0x13448188470196 0x14010801f045e 0x4003853b0cce 0x24005800f001a) (w 0x296c0438048801f 0x1c00c8005060e 0x32c00a8023100a 0x199c47e800d0002)) (q (w 0x4600780070a76 0xa3c52d846104c5 0x125c056854b0aa2 0x1cc2ec85cf0c32) (w 0x1b142628049002e 0x140d38007060e 0x543cb802f100a 0x3c00881b30196))) (q (q (w 0x191a00bc00d0002 0x152c11480070aaa 0x45403b4019800e 0x38a00fc02f00f6) (w 0x61c48587f1023a 0x28e406d801f0e5a 0x1884385802f005a 0x240058003035e)) (q (w 0x1e5c00b853b0cce 0x6cc0658001002a 0x3400881a7001e 0x8a42a68007000a) (w 0x188400c848704b6 0x240058003035e 0x44003853b0cce 0x13fc10d4005801e))))))) (q (q (w 0x25742b48119081e 0x233c34182410a92 0x79200bc8a10cc2 0x200c0ea80170ba6) (w 0x1884385800500ca 0x14ec3338797005e 0x240058003000e 0x5440281af034e)) (q (w 0x3c00881b30196 0x6009800d0002 0x1c0fd801b0039 0x2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h62 h80 h91 h92 h96 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s1313607 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4135,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1235,(R u62 Z2335 62),Z3641⟩,⟨Z330,(R u98 Z1735 98),(R Z2619 u55 55),Z3849⟩,⟨Z587,(R u98 Z1944 98),Z2922,Z3945⟩,⟨Z792,(R u34 Z2132 34),(R u63 (R u62 Z3267 62) 63),Z4027⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u94 (R u82 Z1319 82) 94),(R Z2379 u126 126),Z3706⟩,⟨(R Z378 u24 24),Z1778,Z2664,Z3879⟩,⟨Z631,(R (R Z2008 u111 111) u119 119),Z2989,Z3965⟩,⟨(R u82 Z909 82),Z2178,Z3380,Z4061⟩⟩,⟨⟨Z194,(R (R Z1469 u30 30) u61 61),Z2453,Z3759⟩,⟨(R u65 Z443 65),(R u98 Z1838 98),Z2707,(R Z3907 u107 107)⟩,⟨Z665,Z2031,Z3092,Z3985⟩,⟨(R u88 (R u82 Z997 82) 88),Z2233,Z3465,Z4095⟩⟩,⟨⟨Z261,(R u63 Z1573 63),Z2525,Z3803⟩,⟨Z517,Z1893,Z2776,Z3927⟩,⟨Z750,Z2065,(R (R u125 Z3175 125) u126 126),Z4007⟩,⟨(R Z1074 u86 86),(R Z2273 u107 107),Z3561,(R Z4115 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4139,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z1262 91),(R u62 Z2341 62),Z3654⟩,⟨Z340,(R u98 Z1740 98),Z2630,Z3860⟩,⟨(R (R Z614 u80 80) u92 92),Z1959,(R Z2938 u61 61),Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2152 98),Z3317,Z4031⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 (R u82 Z1332 82) 94),(R u63 Z2390 63),Z3721⟩,⟨(R Z401 u80 80),(R Z1796 u107 107),Z2678,Z3883⟩,⟨Z638,Z2013,Z3007,(R Z3970 u107 107)⟩,⟨(R Z938 u27 27),Z2184,Z3399,(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),(R u94 Z1479 94),Z2459,Z3763⟩,⟨(R u65 Z450 65),Z1852,(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R Z695 u30 30),Z2043,(R (R Z3118 u123 123) u128 128),Z3992⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2242,Z3495,Z4099⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),Z2541,Z3826⟩,⟨Z530,Z1905,Z2859,Z3931⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2080,(R u62 (R (R Z3199 u30 30) u61 61) 62),Z4011⟩,⟨(R (R Z1154 u24 24) u55 55),Z2283,Z3591,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1274 91),(R u62 Z2349 62),Z3680⟩,⟨Z344,Z1751,(R Z2644 u123 123),Z3866⟩,⟨Z619,(R Z1982 u55 55),(R u125 Z2956 125),Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3325,Z4053⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u63 Z2398 63),Z3735⟩,⟨(R u1 Z420 1),(R u34 Z1811 34),Z2682,Z3895⟩,⟨Z648,Z2019,(R u63 Z3023 63),Z3974⟩,⟨(R u91 Z960 91),Z2195,Z3449,Z4085⟩⟩,⟨⟨(R u65 Z225 65),(R u125 Z1492 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3774⟩,⟨Z471,Z1867,(R u125 Z2744 125),Z3916⟩,⟨Z724,Z2051,(R (R (R Z3122 u92 92) u123 123) u128 128),Z3997⟩,⟨Z1027,Z2265,Z3536,Z4105⟩⟩,⟨⟨Z309,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R u91 Z544 91),(R u34 Z1916 34),(R (R Z2883 u24 24) u55 55),Z3935⟩,⟨Z778,Z2089,(R u63 Z3235 63),Z4018⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2300 u61 61),Z3611,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1290 18),Z2359,Z3686⟩,⟨Z352,Z1764,Z2652,Z3875⟩,⟨Z624,Z1991,Z2969,Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),Z2172,Z3335,Z4057⟩⟩,⟨⟨Z158,Z1414,Z2435,Z3741⟩,⟨(R u1 Z426 1),(R u98 Z1828 98),Z2697,Z3900⟩,⟨Z657,Z2027,(R u63 Z3035 63),Z3978⟩,⟨Z970,Z2228,Z3460,Z4091⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u94 Z1538 94) 96),Z2488,Z3789⟩,⟨(R Z510 u66 66),Z1881,(R u62 Z2761 62),Z3921⟩,⟨Z738,Z2057,(R u127 (R u125 Z3163 125) 127),Z4002⟩,⟨Z1043,Z2269,Z3542,Z4110⟩⟩,⟨⟨Z317,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R Z560 u107 107),(R u98 Z1936 98),Z2912,Z3940⟩,⟨Z784,(R u34 Z2119 34),(R u63 Z3246 63),(R Z4023 u107 107)⟩,⟨(R u96 (R u88 Z1225 88) 96),(R Z2324 u111 111),Z3633,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4136,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1242,Z2336,Z3642⟩,⟨Z331,(R u98 Z1736 98),(R Z2620 u55 55),Z3854⟩,⟨Z588,(R u98 Z1948 98),(R Z2933 u61 61),Z3948⟩,⟨Z795,(R u34 Z2137 34),(R u63 Z3269 63),Z4028⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1322 82),(R Z2380 u126 126),Z3716⟩,⟨(R u88 Z385 88),Z1779,Z2665,Z3880⟩,⟨Z632,(R (R Z2009 u111 111) u119 119),Z2994,Z3967⟩,⟨(R u82 Z914 82),Z2179,Z3384,Z4062⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1470 u30 30) u61 61),Z2456,Z3760⟩,⟨(R u65 Z446 65),(R u98 Z1839 98),Z2710,Z3908⟩,⟨Z669,Z2039,Z3094,Z3986⟩,⟨(R u82 Z999 82),Z2236,Z3467,Z4096⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1574 u27 27) u32 32),Z2537,Z3806⟩,⟨Z519,Z1894,Z2782,Z3928⟩,⟨Z761,Z2067,(R u62 Z3189 62),Z4008⟩,⟨Z1129,(R Z2274 u107 107),Z3581,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z1264 91),(R u62 Z2343 62),Z3661⟩,⟨Z341,(R u98 Z1742 98),Z2636,Z3861⟩,⟨(R (R Z616 u80 80) u92 92),Z1962,(R u125 Z2943 125),Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2154 98),Z3318,Z4032⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1381 91),(R u63 Z2392 63),Z3722⟩,⟨Z406,(R u34 Z1800 34),Z2679,Z3884⟩,⟨Z643,Z2014,(R Z3016 u126 126),Z3971⟩,⟨(R u91 Z948 91),Z2186,Z3432,(R Z4082 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),(R u125 (R u94 Z1480 94) 125),Z2460,Z3764⟩,⟨(R u65 Z452 65),Z1854,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u94 Z703 94),Z2045,(R (R (R Z3119 u92 92) u123 123) u128 128),Z3994⟩,⟨(R u82 Z1012 82),Z2243,Z3496,Z4100⟩⟩,⟨⟨Z304,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨Z539,(R u34 Z1906 34),Z2871,Z3932⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2083,(R u62 (R (R Z3200 u30 30) u61 61) 62),Z4012⟩,⟨(R Z1155 u55 55),Z2294,Z3594,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z1277 91),Z2351,Z3682⟩,⟨Z345,Z1752,(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z620,(R Z1983 u55 55),(R Z2962 u123 123),Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3327,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u63 Z2399 63),Z3737⟩,⟨(R u1 Z421 1),Z1824,Z2690,Z3896⟩,⟨Z651,Z2020,(R u63 Z3024 63),Z3975⟩,⟨(R u91 Z961 91),Z2196,Z3452,Z4086⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u94 Z1527 94) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3784⟩,⟨Z472,Z1874,(R Z2749 u119 119),Z3918⟩,⟨Z725,Z2052,(R (R Z3123 u92 92) u128 128),Z3998⟩,⟨Z1037,Z2266,Z3538,Z4107⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨(R u91 Z546 91),(R u34 Z1918 34),(R (R Z2884 u24 24) u55 55),Z3936⟩,⟨Z779,(R Z2112 u107 107),(R u63 Z3236 63),Z4020⟩,⟨(R u96 (R u88 Z1213 88) 96),(R Z2302 u61 61),Z3613,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1297 18),Z2368,Z3688⟩,⟨Z353,Z1766,Z2653,Z3876⟩,⟨Z625,Z1997,(R u62 Z2971 62),Z3961⟩,⟨(R u82 Z901 82),Z2173,Z3337,Z4058⟩⟩,⟨⟨Z159,(R (R Z1415 u27 27) u32 32),Z2446,Z3745⟩,⟨(R u65 Z434 65),(R u98 Z1829 98),Z2699,Z3902⟩,⟨Z658,Z2028,Z3071,Z3979⟩,⟨(R u18 Z973 18),Z2229,Z3462,Z4092⟩⟩,⟨⟨(R u65 Z238 65),(R (R u94 (R Z1551 u86 86) 94) u126 126),Z2499,Z3794⟩,⟨Z512,Z1882,(R u62 Z2762 62),Z3922⟩,⟨Z747,Z2060,(R u127 (R u125 Z3164 125) 127),Z4004⟩,⟨Z1063,(R Z2270 u107 107),Z3543,Z4111⟩⟩,⟨⟨Z320,(R u98 Z1730 98),Z2594,Z3837⟩,⟨Z565,(R u98 Z1937 98),Z2916,Z3941⟩,⟨Z786,(R u34 Z2122 34),(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4024⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2329,Z3635,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1256 u27 27),(R u62 Z2337 62),Z3644⟩,⟨Z334,(R u98 Z1737 98),Z2623,Z3858⟩,⟨Z590,(R u98 Z1949 98),(R Z2934 u61 61),Z3949⟩,⟨Z830,(R u98 Z2145 98),(R u63 Z3270 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4158,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1323 82),(R u63 Z2385 63),Z3718⟩,⟨(R u88 Z389 88),Z1791,Z2670,Z3881⟩,⟨Z633,(R (R Z2010 u111 111) u119 119),Z2995,Z3968⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2180,Z3392,Z4063⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1471 u30 30) u61 61),Z2457,Z3761⟩,⟨(R u65 Z447 65),(R u98 Z1840 98),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨Z671,Z2040,Z3096,Z3990⟩,⟨(R u82 Z1000 82),Z2239,Z3488,Z4097⟩⟩,⟨⟨Z277,Z1659,Z2538,Z3813⟩,⟨Z521,Z1898,(R (R Z2804 u86 86) u126 126),(R Z3929 u107 107)⟩,⟨(R (R Z771 u80 80) u95 95),Z2076,(R u62 Z3194 62),Z4009⟩,⟨(R (R Z1151 u24 24) u55 55),Z2276,Z3586,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4143,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z1265 91),(R u62 Z2345 62),Z3666⟩,⟨Z342,(R u98 (R Z1745 u66 66) 98),(R (R Z2641 u119 119) u123 123),Z3862⟩,⟨(R (R Z617 u80 80) u92 92),Z1965,(R u125 Z2945 125),Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3319,Z4051⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),(R u63 Z2394 63),Z3724⟩,⟨(R u1 Z408 1),(R u34 Z1802 34),Z2680,Z3885⟩,⟨Z645,Z2016,(R Z3017 u126 126),Z3972⟩,⟨(R u91 Z951 91),Z2191,Z3434,Z4083⟩⟩,⟨⟨(R u1 Z213 1),(R u125 (R u94 Z1483 94) 125),Z2472,Z3765⟩,⟨Z459,Z1860,(R u125 Z2731 125),Z3914⟩,⟨(R u94 Z716 94),Z2046,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z3995 u107 107)⟩,⟨Z1023,Z2261,Z3503,(R Z4103 u107 107)⟩⟩,⟨⟨Z306,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨(R u91 Z541 91),(R u34 Z1910 34),(R Z2880 u55 55),Z3933⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2086,(R u62 (R (R Z3201 u30 30) u61 61) 62),Z4013⟩,⟨(R u88 Z1156 88),(R Z2297 u61 61),Z3595,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4147,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1286,Z2356,Z3683⟩,⟨Z346,Z1754,(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨Z621,(R Z1984 u55 55),Z2965,Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),Z2166,Z3328,Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u63 Z2401 63),Z3738⟩,⟨(R u1 Z423 1),(R u98 Z1826 98),Z2691,Z3897⟩,⟨Z653,Z2021,(R u63 Z3029 63),Z3976⟩,⟨(R u91 Z963 91),Z2223,Z3456,Z4088⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u94 Z1529 94) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3786⟩,⟨Z498,Z1875,Z2753,Z3919⟩,⟨Z729,Z2054,(R u127 (R u125 Z3161 125) 127),Z3999⟩,⟨Z1038,Z2267,Z3539,Z4108⟩⟩,⟨⟨Z314,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨(R u91 Z550 91),(R u34 Z1922 34),(R u88 Z2904 88),Z3937⟩,⟨Z781,(R Z2114 u107 107),(R u63 Z3242 63),Z4021⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u125 Z2310 125),Z3620,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4153,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1303 18),Z2370,Z3697⟩,⟨(R Z374 u24 24),Z1769,Z2655,Z3877⟩,⟨Z628,(R (R Z2005 u111 111) u119 119),(R u62 Z2977 62),Z3962⟩,⟨(R u82 Z903 82),Z2174,Z3339,Z4059⟩⟩,⟨⟨(R Z190 u66 66),Z1447,Z2448,Z3756⟩,⟨(R u65 Z437 65),(R u98 Z1836 98),Z2700,Z3905⟩,⟨Z659,Z2029,Z3074,Z3981⟩,⟨(R u18 Z974 18),Z2230,Z3463,Z4093⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1568 63),Z2511,Z3799⟩,⟨Z513,Z1887,(R u62 Z2767 62),Z3924⟩,⟨Z748,Z2063,(R u127 (R u125 Z3165 125) 127),Z4005⟩,⟨Z1065,(R Z2271 u107 107),Z3559,Z4112⟩⟩,⟨⟨Z322,(R u98 Z1731 98),(R Z2615 u55 55),Z3840⟩,⟨Z573,(R u98 Z1938 98),Z2920,Z3942⟩,⟨Z788,(R u34 Z2125 34),(R u63 (R u62 Z3265 62) 63),Z4025⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u62 Z2332 62),Z3637,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1259 u27 27),(R u62 Z2339 62),Z3651⟩,⟨Z335,(R u98 Z1739 98),Z2624,Z3859⟩,⟨(R (R Z612 u80 80) u92 92),Z1958,(R Z2935 u61 61),(R Z3950 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),(R u63 Z3272 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4159,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 (R u82 Z1331 82) 94),(R u63 Z2388 63),Z3719⟩,⟨(R u88 Z398 88),(R Z1794 u107 107),Z2673,Z3882⟩,⟨Z634,Z2011,Z3001,Z3969⟩,⟨Z917,Z2181,Z3397,Z4080⟩⟩,⟨⟨(R u1 Z206 1),(R Z1473 u61 61),Z2458,Z3762⟩,⟨(R u65 Z449 65),(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨(R Z694 u30 30),Z2042,Z3111,Z3991⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2241,Z3491,Z4098⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 (R u1 Z1663 1) 34),Z2539,Z3823⟩,⟨Z525,Z1903,(R (R Z2805 u86 86) u126 126),Z3930⟩,⟨(R (R Z772 u80 80) u111 111),Z2077,(R u62 (R Z3198 u61 61) 62),Z4010⟩,⟨(R (R Z1153 u24 24) u55 55),Z2281,Z3589,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4144,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z1273 91),(R u62 Z2348 62),Z3670⟩,⟨Z343,Z1746,(R (R Z2642 u119 119) u123 123),Z3863⟩,⟨Z618,(R Z1979 u55 55),Z2947,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3323,Z4052⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u63 Z2396 63),Z3733⟩,⟨(R u1 Z414 1),(R u34 Z1810 34),Z2681,Z3886⟩,⟨Z646,Z2017,(R u63 Z3019 63),Z3973⟩,⟨(R u91 Z952 91),Z2193,Z3439,Z4084⟩⟩,⟨⟨(R u65 Z221 65),Z1490,(R (R Z2482 u111 111) u128 128),Z3773⟩,⟨Z460,Z1866,(R u125 Z2743 125),Z3915⟩,⟨(R Z719 u80 80),Z2047,(R (R Z3121 u92 92) u123 123),(R Z3996 u107 107)⟩,⟨Z1025,Z2262,Z3506,Z4104⟩⟩,⟨⟨Z308,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z543,(R u34 Z1911 34),(R (R Z2881 u24 24) u55 55),Z3934⟩,⟨(R (R Z776 u95 95) u111 111),Z2088,(R u63 Z3233 63),Z4014⟩,⟨(R u88 Z1161 88),(R Z2299 u61 61),Z3596,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4148,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1288,Z2357,Z3684⟩,⟨Z349,Z1763,Z2647,Z3874⟩,⟨Z622,Z1985,(R u62 Z2966 62),Z3958⟩,⟨(R u18 Z894 18),Z2171,Z3333,Z4056⟩⟩,⟨⟨Z146,Z1410,(R u63 Z2402 63),Z3739⟩,⟨(R u1 Z424 1),(R u98 Z1827 98),Z2696,Z3899⟩,⟨Z656,Z2025,(R u63 Z3030 63),Z3977⟩,⟨Z966,Z2224,Z3458,Z4090⟩⟩,⟨⟨(R u65 Z233 65),(R u94 Z1532 94),(R (R Z2487 u80 80) u128 128),Z3787⟩,⟨(R Z509 u66 66),Z1880,(R u62 Z2755 62),Z3920⟩,⟨Z735,Z2055,(R u127 (R u125 Z3162 125) 127),Z4000⟩,⟨Z1039,Z2268,Z3540,Z4109⟩⟩,⟨⟨Z315,(R u34 Z1720 34),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨(R u91 Z555 91),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z3938⟩,⟨Z782,Z2117,(R u63 Z3243 63),Z4022⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u125 Z2312 125),Z3632,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1308 18),(R Z2378 u126 126),Z3703⟩,⟨(R Z377 u24 24),Z1770,Z2656,Z3878⟩,⟨Z630,(R Z2006 u111 111),(R u62 Z2978 62),Z3963⟩,⟨(R u82 Z907 82),Z2175,Z3341,Z4060⟩⟩,⟨⟨(R Z191 u66 66),Z1461,Z2450,Z3758⟩,⟨(R u65 Z440 65),(R u98 Z1837 98),Z2706,Z3906⟩,⟨Z660,Z2030,Z3086,Z3982⟩,⟨(R u18 Z985 18),Z2231,Z3464,Z4094⟩⟩,⟨⟨Z249,(R u63 Z1569 63),Z2512,Z3801⟩,⟨Z516,Z1892,(R u62 Z2768 62),Z3926⟩,⟨Z749,Z2064,(R u127 (R u125 Z3166 125) 127),Z4006⟩,⟨(R Z1070 u86 86),(R Z2272 u107 107),Z3560,(R Z4114 u107 107)⟩⟩,⟨⟨Z328,(R u98 Z1732 98),(R Z2616 u55 55),Z3848⟩,⟨Z574,(R u98 Z1942 98),Z2921,Z3943⟩,⟨Z790,(R u34 Z2126 34),(R u63 (R u62 Z3266 62) 63),Z4026⟩,⟨(R u88 (R Z1231 u86 86) 88),Z2333,Z3639,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
