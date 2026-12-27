import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2563858 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 129207314768011) (lf 129207784521898)) (node (node (lf 43432789794827) (lf 128655075131446) (lf 43432789794827) (lf 43432789794827)) (lf 11142112670088899674150) (lf 132506252353681) (lf 13724936101522781667380)) (node (lf 10671562887) (lf 12685058197) (lf 123709622395033) (lf 3326221)) (node (lf 121506840682637) (lf 1135011022429913260) (lf 12986944728738332016672) (lf 3162451))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 15906480331) (lf 139104127639725)) (node (node (lf 96217938911367) (lf 1884262) (lf 96217938911367) (lf 96217938911367)) (lf 11215841098488869093392) (lf 133605361361107) (lf 1693419988130267192)) (node (lf 10268876937) (lf 66524279136281) (lf 120960977551514) (lf 3260709)) (node (lf 10805829787) (lf 1630279) (lf 57731273482279) (lf 3162467))) (node (node (node (lf 5033287691) (lf 102265050841116) (lf 5033287691) (lf 5033287691)) (lf 102815948431499) (lf 114912858300559) (lf 132507057856689)) (node (node (lf 114910844690577) (lf 131956025983066) (lf 114910844690577) (lf 114910844690577)) (lf 63225475784723) (lf 14832804051) (lf 1711436585126035516)) (node (lf 50031738740763) (lf 1531963) (lf 123709890978005) (lf 3162419)) (node (lf 123705863954589) (lf 7047028807) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 95117487743115) (lf 126454441230366) (lf 95117487743115) (lf 95117487743115)) (lf 90673421238059478307651596) (lf 62128917192777) (lf 134706483716307)) (node (node (lf 1269907) (lf 133057014022256) (lf 1269907) (lf 1269907)) (lf 133603213598867) (lf 66526426865689) (lf 2040033)) (node (lf 120409073868947) (lf 103366643761306) (lf 9298167940976811344028) (lf 3547567)) (node (lf 56628540153895) (lf 1663051) (lf 1080992019110232232) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 83572547584016) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 1053962173263995018) (lf 62129722712109)) (node (node (lf 81605370723237347941498886) (lf 1523770) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 8855446076609906966672) (lf 139104664576213)) (node (lf 1499289) (lf 31339772796967) (lf 51133398212635) (lf 3522833)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 15101304993) (lf 3490139))) (node (node (node (lf 13745036271623) (lf 100065759117336) (lf 13745036271623) (lf 13745036271623)) (lf 8560118009301034123400) (lf 15906611405) (lf 1080994218401956012)) (node (node (lf 6420178585566483398790) (lf 2031736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849705) (lf 16309182611) (lf 16712114393)) (node (lf 12416393353) (lf 11511308765289616048152) (lf 53332555817045) (lf 3162411)) (node (lf 18144022470681) (lf 13893181639) (lf 1612345298024710182) (lf 3408231))) (node (node (node (lf 10403029131) (lf 123155772080156) (lf 10403029131) (lf 10403029131)) (lf 129204361715851) (lf 114363102478478) (lf 16175145169)) (node (node (lf 7674638256168252850316) (lf 128657893703776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11289668611578937106450) (lf 16443449557) (lf 16980484317)) (node (lf 102815008792731) (lf 32439015923739) (lf 139103053766869) (lf 3408183)) (node (lf 123705863938193) (lf 7047159881) (lf 66528037642313) (lf 3408241))) (node (node (node (lf 112710479126669) (lf 136350046027806) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 114912858316945) (lf 134156727894226)) (node (lf 14161240211) (lf 1482805) (lf 66526426767385) (lf 3187075)) (node (lf 8043618172539944263826) (lf 68723570860085) (lf 6510338139) (lf 3293509)) (node (lf 10847144912192706764806) (lf 50033081278475) (lf 59930564976683) (lf 3449251)))) (node (node (node (node (lf 4764852231) (lf 102264245534736) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 6241755211) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 126456320278586) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688294) (lf 63228026200147) (lf 1135043461982863540)) (node (lf 1302663) (lf 1396149973036711974) (lf 12765570287405265141786) (lf 3408159)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 63229100089443) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 119856968712216) (lf 110510650499207) (lf 110510650499207)) (lf 58827831894059) (lf 1695823) (lf 62129722695761)) (node (node (lf 44531361898509) (lf 126457662455886) (lf 44531361898509) (lf 44531361898509)) (lf 1080961229026328744) (lf 5973385299) (lf 136904835801273)) (node (lf 1269787) (lf 136901614297241) (lf 68725718605853) (lf 3457325)) (node (lf 53328528793625) (lf 15503843527) (lf 127008828350631) (lf 3178857))) (node (node (node (lf 11476787339) (lf 136349911810076) (lf 11476787339) (lf 11476787339)) (lf 1053944578930204810) (lf 53331750412365) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 100617462112403) (lf 9003002018649834406036) (lf 139104127525053)) (node (lf 102814874558603) (lf 11584834533905444192282) (lf 139103053766813) (lf 3522871)) (node (lf 1008894837687255184) (lf 15638012103) (lf 13282196226605859799080) (lf 3506545))) (node (node (node (lf 918828892453732493) (lf 123156980039726) (lf 918828892453732493) (lf 918828892453732493)) (lf 12684992653) (lf 132506252353743) (lf 2007157)) (node (lf 99516339658901) (lf 7852204085) (lf 14564368537) (lf 3293443)) (node (lf 33537319477275) (lf 68723570745373) (lf 6376087583) (lf 3162443)) (node (lf 100616656707719) (lf 129206509478091) (lf 1630361895557480490) (lf 3375485)))) (node (node (node (node (lf 11208302727) (lf 123154966773776) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 7315628109) (lf 139104396091627)) (node (node (lf 113811198713999) (lf 138550948364346) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 1522279351851835410) (lf 2039929)) (node (lf 1253401) (lf 101167352135846) (lf 120410684874907) (lf 3522847)) (node (lf 10551960982613844549658) (lf 1679561) (lf 15705358563) (lf 3473761))) (node (node (node (lf 900803498022609030) (lf 131951596797976) (lf 900803498022609030) (lf 900803498022609030)) (lf 10994736881380184383498) (lf 12322848423588720623686) (lf 1657386792527921200)) (node (node (lf 97316511015049) (lf 138552290541646) (lf 97316511015049) (lf 97316511015049)) (lf 1466419) (lf 7852466261) (lf 68727329366077)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 53332555702301) (lf 3457327)) (node (lf 53328528777233) (lf 1035941177416278150) (lf 127558852591782) (lf 3457387))) (node (node (node (lf 13624500363) (lf 1294366) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 62128917192783) (lf 1666395641519816786)) (node (node (lf 1220755) (lf 138553901154406) (lf 1220755) (lf 1220755)) (lf 133602810945683) (lf 14497235142) (lf 2072825)) (node (lf 120407194820755) (lf 102816351084699) (lf 139103053717661) (lf 3473723)) (node (lf 1482925) (lf 14027399305) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 25840603766799) (lf 113261912113206) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 132505178579089) (lf 68727329415253)) (node (lf 954862087519248530) (lf 16443154611) (lf 16711885001) (lf 3482023)) (node (lf 121506840682651) (lf 139100906021037) (lf 53332555735073) (lf 3440975)) (node (lf 127005875364007) (lf 129206375243915) (lf 129758144512170) (lf 3539325))))) (node (node (node (node (node (lf 141838208024582) (lf 3473791) (lf 141838208024582) (lf 141838208024582)) (lf 1035927981128999046) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 25840603750407) (lf 131953610063926) (lf 25840603750407) (lf 25840603750407)) (lf 11142112670088899674126) (lf 8855446076609906966728) (lf 139104933028083)) (node (lf 12282224793) (lf 16443220149) (lf 9150593986187708924056) (lf 3244303)) (node (lf 121508719763613) (lf 1135011022429913244) (lf 15101305049) (lf 3211609))) (node (node (node (lf 1368199) (lf 138548129792016) (lf 1368199) (lf 1368199)) (lf 12416524425) (lf 13758980237) (lf 130307900154029)) (node (node (lf 113810124955783) (lf 1917034) (lf 113810124955783) (lf 113810124955783)) (lf 97318524526737) (lf 120410819158163) (lf 1693419988130136120)) (node (lf 14563877013) (lf 66524279119897) (lf 990912328639266970) (lf 3309861)) (node (lf 10805829775) (lf 56630151028807) (lf 1612345848116297798) (lf 3309923))) (node (node (node (lf 2885902347) (lf 1277980) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 113813078204559) (lf 16175177937)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284424723) (lf 16443416787) (lf 16980549869)) (node (lf 85231410240267290920763402) (lf 33539064487979) (lf 123709890977997) (lf 3277107)) (node (lf 123705863954577) (lf 5973352521) (lf 62129454243881) (lf 3342701))) (node (node (node (lf 112709673787531) (lf 128653464518686) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 62128917192721) (lf 134706483716275)) (node (node (lf 1466515) (lf 136355548954736) (lf 1466515) (lf 1466515)) (lf 837769598330101906) (lf 66526963769417) (lf 1974497)) (node (lf 120409073868939) (lf 846779546229620890) (lf 9298167940976811278492) (lf 3178821)) (node (lf 30239724199943) (lf 50033081294923) (lf 1117024664621220008) (lf 3252619)))) (node (node (node (node (lf 9799024774) (lf 85771570872336) (lf 9799024774) (lf 9799024774)) (lf 3825541159) (lf 1053962173398212746) (lf 68726792478797)) (node (node (lf 87420906365067) (lf 113262180548666) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 8855446076609906933904) (lf 139104664576181)) (node (lf 12282224787) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3522841)) (node (lf 8117288054694580748428) (lf 4228341807) (lf 15101206689) (lf 3539291))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 14832738445) (lf 1135037413930401964)) (node (node (lf 7600770206283894702214) (lf 2064508) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849681) (lf 133605361344659) (lf 16712114361)) (node (lf 14563877001) (lf 101717107974297) (lf 53332555817037) (lf 3244331)) (node (lf 18144022470673) (lf 113812943986823) (lf 128108608643271) (lf 3424615))) (node (node (node (lf 11476770955) (lf 126454307012636) (lf 11476770955) (lf 11476770955)) (lf 129205167022219) (lf 114363102445710) (lf 16175145137)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11289920813158069854226) (lf 16443482325) (lf 16980484285)) (node (lf 120407194837147) (lf 11584834534455804051498) (lf 121510733455517) (lf 3424567)) (node (lf 123705863905425) (lf 5973286921) (lf 66528037642281) (lf 3441009))) (node (node (node (lf 774704907479523466) (lf 138549069316126) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685025453) (lf 123709085573321) (lf 134156727894194)) (node (lf 14161436819) (lf 3825639475) (lf 12691900403601361141784) (lf 3219847)) (node (lf 8043618172539944263818) (lf 68723570860077) (lf 6510338127) (lf 3342661)) (node (lf 100617059377319) (lf 12175328513094859710474) (lf 1630362445917470794) (lf 3539321)))) (node (node (node (node (lf 4765048839) (lf 1179664) (lf 4765048839) (lf 4765048839)) (lf 7046897705) (lf 7315497035) (lf 13429734148749316948012)) (node (node (lf 113809185431687) (lf 128655343566906) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688270) (lf 50033483997203) (lf 1117027414004367540)) (node (lf 1499295) (lf 12416639155) (lf 121510733439179) (lf 3440927)) (node (lf 8117414157133615890572) (lf 4228243487) (lf 194621209362531) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 58827026554891) (lf 44535523139655) (lf 62129722695729)) (node (node (lf 82209907429036952849072140) (lf 128656685744206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1080961229026328720) (lf 6241820755) (lf 1121530463204868280)) (node (lf 32437673631771) (lf 136901614280857) (lf 68725987057749) (lf 3359023)) (node (lf 53328528793617) (lf 13893165191) (lf 127558852821190) (lf 3342697))) (node (node (node (lf 13624270987) (lf 138548935098396) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 62127843434573) (lf 1990771)) (node (node (lf 3422773267) (lf 128658296356966) (lf 3422773267) (lf 3422773267)) (lf 133602945179827) (lf 1777875) (lf 1139544861982818492)) (node (lf 120407060603019) (lf 103916399648939) (lf 123709890928797) (lf 3211577)) (node (lf 160532187676712) (lf 13490512009) (lf 136905372803303) (lf 3539313))) (node (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 123709085573265) (lf 68727597867123)) (node (lf 117108525703317) (lf 7852236853) (lf 15101272265) (lf 3326211)) (node (lf 51129505521691) (lf 103916399665309) (lf 6375989279) (lf 3342667)) (node (lf 127005875314855) (lf 113813212455051) (lf 130307900137643) (lf 3391869)))) (node (node (node (node (lf 13355786375) (lf 126453501706256) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 7315496973) (lf 132507057873101)) (node (node (lf 96217938911371) (lf 1687630) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688749) (lf 14698586323) (lf 66528305946681)) (node (lf 48932092911641) (lf 1515577) (lf 120960977617098) (lf 3178789)) (node (lf 86441664369572614550798350) (lf 1745097) (lf 16242229475) (lf 3490145))) (node (node (node (lf 900812294652502150) (lf 133051108442136) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 12322848423588720623630) (lf 1657386792527724592)) (node (node (lf 114908697059465) (lf 123159932829786) (lf 114908697059465) (lf 114908697059465)) (lf 32439284441139) (lf 7852499029) (lf 1711436585663037532)) (node (lf 50029859659795) (lf 1116994424628740248) (lf 68725987057693) (lf 3506479)) (node (lf 53328528744465) (lf 1646665) (lf 127008761233574) (lf 3539307))) (node (node (node (lf 7453250302387237781643) (lf 113260301500446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 53331750412305) (lf 1666395641519816754)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 1777753) (lf 2072817)) (node (lf 102815008776331) (lf 846779546229620890) (lf 139103053652125) (lf 3506491)) (node (lf 12081004712) (lf 15638143177) (lf 136904835915945) (lf 3506547))) (node (node (node (lf 43432789811215) (lf 119858981978166) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 132506252353737) (lf 68727597867093)) (node (lf 10671562899) (lf 12685090997) (lf 14564270233) (lf 3514795)) (node (lf 121506572230805) (lf 139100906021021) (lf 12986944728738600517712) (lf 3457359)) (node (lf 127005338427527) (lf 129207314800843) (lf 1062978719843958954) (lf 3359103))))) (node (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (lf 1035927981531652230) (lf 981897982156300426) (lf 68727060930667)) (node (node (lf 43432789794823) (lf 136351656640566) (lf 43432789794823) (lf 43432789794823)) (lf 11142112670088899641358) (lf 8265082710607389065360) (lf 136905641320661)) (node (lf 1302681) (lf 9002857885867424759956) (lf 1794139) (lf 3375377)) (node (lf 121508719730837) (lf 1135011022429847708) (lf 15101305041) (lf 3359067))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (lf 15637881001) (lf 14832771277) (lf 1135039063399416012)) (node (node (lf 113811198697607) (lf 1966192) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849709) (lf 16309248211) (lf 1693419987324829752)) (node (lf 10805780617) (lf 66524279021593) (lf 120410617757850) (lf 3326245)) (node (lf 87971601793166) (lf 56630151012359) (lf 1612345848116297766) (lf 3342691))) (node (node (node (lf 5033385995) (lf 113260167282716) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 114363102478534) (lf 16175177905)) (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878470707) (lf 14295916693) (lf 16980549853)) (node (lf 85232590957988797898440714) (lf 33539064487963) (lf 139103322218715) (lf 3309875)) (node (lf 88521223381137) (lf 7047094345) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 112710479093899) (lf 131951999451166) (lf 112710479093899) (lf 112710479093899)) (lf 12684992683) (lf 123709085573325) (lf 134706483585203)) (node (node (lf 1728659) (lf 138554572243056) (lf 1728659) (lf 1728659)) (lf 1089971177462849682) (lf 53332287234073) (lf 138555110064352)) (node (lf 6862900449933387776138) (lf 102816283967642) (lf 9298154428528259072156) (lf 3195205)) (node (lf 56628540203047) (lf 58829979623499) (lf 1925227) (lf 3375481)))) (node (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 1679437) (lf 68726792478765)) (node (node (lf 96216999387275) (lf 119859250413626) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 8855446076609772716176) (lf 134706483601589)) (node (lf 1302675) (lf 1396149973103861810) (lf 12765570287955625000986) (lf 3244315)) (node (lf 8117414157133615939732) (lf 4228341791) (lf 1013430876934635680) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 1245208) (lf 84122371432583) (lf 84122371432583)) (lf 58827026571307) (lf 15906480269) (lf 1135039063399170220)) (node (node (lf 7600842271574514024582) (lf 119860592590926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030833297) (lf 1089990970819895442) (lf 16712016089)) (node (lf 119307280490633) (lf 136901614297269) (lf 68725987057755) (lf 3309867)) (node (lf 53328528793629) (lf 15503794375) (lf 128108608643239) (lf 3457383))) (node (node (node (lf 13624254603) (lf 128653330300956) (lf 13624254603) (lf 13624254603)) (lf 837765199746654346) (lf 113813011087502) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11289920815357093109778) (lf 14832803989) (lf 16980353213)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 139103053766861) (lf 3473719)) (node (lf 1008894837821505688) (lf 14027399367) (lf 13282160193960348811304) (lf 3457393))) (node (node (node (lf 918828891648401546) (lf 100067235512366) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 132505178595529) (lf 134156727763122)) (node (lf 86321931657363) (lf 4094074931) (lf 15101272277) (lf 3227907)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 6510338079) (lf 3211591)) (node (lf 96218610196615) (lf 12175328519691929477130) (lf 1630362445917470762) (lf 3187075)))) (node (node (node (node (lf 9597689991) (lf 113259361976336) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 6241787981) (lf 13429788191944845393964)) (node (node (lf 96217938927759) (lf 131953878499386) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 63227623530515) (lf 1135041812513849524)) (node (lf 1499271) (lf 12416639143) (lf 121510733439131) (lf 3473695)) (node (lf 1302559) (lf 630857) (lf 194621209395299) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 10994520702001000833034) (lf 44535523139599) (lf 62129454063665)) (node (node (lf 82209907429036952849072136) (lf 131955220676686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1080961229026295952) (lf 7852433491) (lf 2072701)) (node (lf 50029859676187) (lf 136901614182553) (lf 53332555767837) (lf 3408175)) (node (lf 18143888220177) (lf 127007486173319) (lf 127558852821158) (lf 3359083))) (node (node (node (lf 11476885643) (lf 100066161770526) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 53331750412361) (lf 64329148424243)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 102816485367955) (lf 1777863) (lf 778303)) (node (lf 120409073885339) (lf 103916399648923) (lf 123709890863261) (lf 3359035)) (node (lf 1417385) (lf 14564335817) (lf 132506789404873) (lf 3359091))) (node (node (node (lf 17043571204103) (lf 102266795671606) (lf 17043571204103) (lf 17043571204103)) (lf 15906218125) (lf 132505178595473) (lf 66528306159701)) (node (lf 810733705035423890) (lf 12416622771) (lf 16711950553) (lf 3350935)) (node (lf 51129237069837) (lf 139100906021045) (lf 1843297) (lf 3359055)) (node (lf 127004935774343) (lf 129207314784459) (lf 129207851638955) (lf 3416479)))) (node (node (node (node (lf 1171591) (lf 128652524994576) (lf 1171591) (lf 1171591)) (lf 12416589993) (lf 14027432139) (lf 132507057873069)) (node (node (lf 113810124955787) (lf 1785946) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688745) (lf 16309199059) (lf 66527500640313)) (node (lf 10330573028833030774804) (lf 66524279136309) (lf 990912328639266970) (lf 3195173)) (node (lf 10551960982613844549646) (lf 1745101) (lf 16242262243) (lf 3514795))) (node (node (node (lf 1138699) (lf 138548666662936) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 12322848423588720590862) (lf 1657386792259289136)) (node (node (lf 114910844559501) (lf 126458467762266) (lf 114910844559501) (lf 114910844559501)) (lf 63225610018867) (lf 6241820693) (lf 1711436585663037500)) (node (lf 32437673615371) (lf 1116994424628641944) (lf 105180088500219139439820828) (lf 3522863)) (node (lf 88521357631641) (lf 5436416071) (lf 1908841) (lf 3178861))) (node (node (node (lf 9887797121271134789642) (lf 119857371365406) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315267629) (lf 62127843434513) (lf 1666395641519685682)) (node (node (lf 12013707411) (lf 136355146301546) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 66526963769429) (lf 2072801)) (node (lf 120407194820747) (lf 103366643826858) (lf 9298167940976811344076) (lf 3522875)) (node (lf 1368103) (lf 15638012041) (lf 132506789159081) (lf 3277173))) (node (node (node (lf 43433863553039) (lf 123157516910646) (lf 43433863553039) (lf 43433863553039)) (lf 26941189316623) (lf 123709085524113) (lf 68727597867061)) (node (lf 12282175635) (lf 12416622741) (lf 16711884953) (lf 3547567)) (node (lf 121506572230797) (lf 139100905971869) (lf 12986944728738600517664) (lf 3490127)) (node (lf 127005875298439) (lf 120410416439435) (lf 129758144315562) (lf 3383707))))) (node (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1053955576194228362) (lf 62129722712141)) (node (node (lf 43433863667727) (lf 138550679928886) (lf 43433863667727) (lf 43433863667727)) (lf 11142112669538808283150) (lf 8855378520966094717072) (lf 136905641320629)) (node (lf 1253511) (lf 1499191) (lf 51133398278171) (lf 3490065)) (node (lf 121508719730829) (lf 1135011022027194524) (lf 123709890896033) (lf 3391835))) (node (node (node (lf 13356032135) (lf 86871619387416) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 15906513101) (lf 1135039063399415980)) (node (node (lf 113811198828687) (lf 1982578) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 14698569875) (lf 16712114409)) (node (lf 14563942553) (lf 11511025036863824265240) (lf 1810525) (lf 3211559)) (node (lf 1318945) (lf 1468216364308684806) (lf 1612345848116068390) (lf 3359079))) (node (node (node (lf 9597722763) (lf 119857237147676) (lf 9597722763) (lf 9597722763)) (lf 129205167055019) (lf 936862535504150670) (lf 132507057660081)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 14832836821) (lf 16980549821)) (node (lf 87421711769739) (lf 33539064422427) (lf 123709890977949) (lf 3359031)) (node (lf 123705863938201) (lf 5436416009) (lf 66527500754985) (lf 3375473))) (node (node (node (lf 95118293082253) (lf 133051511095326) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 132505178595533) (lf 133605898215603)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 1089973376486105234) (lf 66526963769369) (lf 3162371)) (node (lf 8043492070650799079562) (lf 1548349) (lf 9298167940976408625308) (lf 3227973)) (node (lf 56628540137479) (lf 58829979639883) (lf 59930565173291) (lf 3424633)))) (node (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 5436448843) (lf 68727060930637)) (node (node (lf 113809185431691) (lf 123157785346106) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 1728595) (lf 136905641074869)) (node (lf 1499283) (lf 1396149973103861798) (lf 12765570287955624935450) (lf 3359007)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 1859683) (lf 3342685))) (node (node (node (lf 92918464454791) (lf 113259898847256) (lf 92918464454791) (lf 92918464454791)) (lf 58827831877675) (lf 8707854109071898132620) (lf 1974385)) (node (node (lf 1187857) (lf 123159127523406) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 1744981) (lf 16712016057)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 53332555816989) (lf 3326251)) (node (lf 18144022437905) (lf 13490512007) (lf 128108608413863) (lf 3539303))) (node (node (node (lf 10403045515) (lf 131951865233436) (lf 10403045515) (lf 10403045515)) (lf 1053937981860438154) (lf 1712209) (lf 16174948529)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 102816619602099) (lf 16443416725) (lf 139104664395965)) (node (lf 120407060603027) (lf 11584834534455803985946) (lf 121510733389981) (lf 3506487)) (node (lf 1008894837821472912) (lf 14564270279) (lf 13282196222757367775272) (lf 3482023))) (node (node (node (lf 918828892453707914) (lf 1425454) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 114912858284177) (lf 133605831098546)) (node (lf 117108525670547) (lf 4094107701) (lf 16711885013) (lf 3260675)) (node (lf 1286173) (lf 68723570810909) (lf 6376087631) (lf 3342663)) (node (lf 127005338443943) (lf 120410416455883) (lf 1630362445917274154) (lf 3219847)))) (node (node (node (node (lf 1122439) (lf 119856431841296) (lf 1122439) (lf 1122439)) (lf 12416524455) (lf 7315529805) (lf 13429788193594314162220)) (node (node (lf 113810124972175) (lf 136351925076026) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 63228026183699) (lf 1135043461982617780)) (node (lf 819742003801768070) (lf 12282388647) (lf 121510733373595) (lf 3490079)) (node (lf 10551960966121102983182) (lf 178126521466952) (lf 133606435250403) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 128653061865496) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616842) (lf 43435743043599) (lf 1657386792527921232)) (node (node (lf 88520417992841) (lf 136353267253326) (lf 88520417992841) (lf 88520417992841)) (lf 1080961228892078224) (lf 6241853525) (lf 68727329366109)) (node (lf 50031738724379) (lf 833265998702641304) (lf 68725987057741) (lf 3440943)) (node (lf 53328528777241) (lf 15503777927) (lf 1044962122311188646) (lf 3391851))) (node (node (node (lf 13624369291) (lf 102265185058846) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 62127843434569) (lf 63228563054643)) (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 133603213615283) (lf 1728711) (lf 25636356158)) (node (lf 102815008776339) (lf 103916399583387) (lf 139103322218653) (lf 3391803)) (node (lf 1482921) (lf 15638077641) (lf 132506789404841) (lf 3391859))) (node (node (node (lf 43431850270727) (lf 1490998) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 123709085556881) (lf 66528306159669)) (node (lf 954862087250813074) (lf 12685058227) (lf 15101272217) (lf 3449251)) (node (lf 51131384602653) (lf 103916399599773) (lf 53332555800609) (lf 3408207)) (node (lf 100617059360903) (lf 120410282221707) (lf 129758144512202) (lf 3473789)))) (node (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 14832738507) (lf 139104127639757)) (node (node (lf 113811198697611) (lf 1835104) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 14295916691) (lf 1693419988130267224)) (node (lf 10330573028833030774792) (lf 66524279136297) (lf 120960977617050) (lf 3227941)) (node (lf 10551960982613777399822) (lf 14228750536) (lf 1892455) (lf 3539297))) (node (node (node (lf 1812062219) (lf 86871887822876) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 12322848423038629232654) (lf 16175177961)) (node (node (lf 114910844559497) (lf 128657491050586) (lf 114910844559497) (lf 114910844559497)) (lf 63225878454323) (lf 14564368595) (lf 1711436585662906428)) (node (lf 50029859659787) (lf 1116994424494424216) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 88521357631633) (lf 5973286983) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 86321394720907) (lf 123155906297886) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 62128917192781) (lf 1666395090623021106)) (node (node (lf 14161191059) (lf 138554169589866) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 53332287332377) (lf 2040049)) (node (lf 120409073901723) (lf 103366643826842) (lf 8265136760400524181660) (lf 3350935)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 136904835670185) (lf 3309941))) (node (node (node (lf 25840603750411) (lf 126456051843126) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 132505178546321) (lf 13724918087124272185396)) (node (lf 1253523) (lf 16443187381) (lf 123709622493337) (lf 3383707)) (node (lf 121508719730843) (lf 139100905906333) (lf 12986944728738600452128) (lf 3539279)) (node (lf 819750800968704134) (lf 129206509461643) (lf 1062978719843958954) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c2474c4a509b1 0x21ba438c819053e 0x23b640988eb853e 0x23be22c856b0871) (w 0xfc4478c3d5073d 0x1122479c44d0896 0x2a47ac44d079a 0x136425488f7820e)) (q (w 0xffc1f8839f0752 0x168c1d084d891f3 0x23e42fb858f0cc2 0x1a2436188a3105a) (w 0x23f63fe87a691f7 0x1cda387c7fd0e1d 0x16fc46748ff8fd2 0x139c41a4901918e))) (q (q (w 0x232c2738838906b 0x144054490391c6 0x241e070835e920b 0x231a484c4690891) (w 0x1f9a41ac8d7106a 0x165c2d9490b8fd2 0x74254800a921b 0xf5c1ed844b09b2)) (q (w 0x244602885fc921f 0x41c1cf800b07e2 0x136427d88f301fe 0x244e27d839e91e7) (w 0x19842fb83f111f2 0x23ce34486c311e6 0x1e5a399c7fd0e65 0x160447cc7e70fd2)))) (q (q (q (w 0x245e2df869e922b 0x67448cc70f0f25 0x201640286d69237 0x247e38b891d8df6) (w 0x1fec36b4921833a 0x24963f289238dfe 0x1e4a493c7fd0fc9 0x1ff43fd49298ffa)) (q (w 0x24b636b892b8f26 0x23f43f2492f8b02 0x24c62df89170b46 0x206a3aac7fd0ea9) (w 0x2032499c8d508c6 0x1c8a49ac86508c6 0xe5c0e987690f22 0x24e649286a2926f))) (q (q (w 0x16a449dc6f90f59 0x1bfc3f286a0927b 0x249e4938746927f 0x178a4a0c3fb0a35) (w 0x129428d49438436 0x251e00e844a928b 0x2526225841d11e1 0x1fec4a5c7fd0f8d)) (q (w 0x16fc36b863d129b 0x2546237839e929f 0x10bc1cf495388d2 0x255e073866e92ab) (w 0x254238cc6fd0e31 0x24c226844b07e2 0x1d9c3f187be92a3 0x1c1a30ac3970c2a))))) (q (q (q (q (w 0x25663e887078f3a 0xa024adc247052d 0x19842fb495d83ca 0x1b1436183fb0a36) (w 0x1cce39987c692bf 0x1c524b0c2dd06b9 0x6924b1c7390f9e 0xe2436b496581c2)) (q (w 0xb7c17088771112 0x118c0dd858092cf 0x12a44b3866e92d3 0x25a440989510016) (w 0x1bfc37b87fb0f2e 0x139c48b87e50fce 0x23cc2d9882d1142 0xfc41cf83a9121e))) (q (q (w 0x1b0c33885f707fe 0x22a436d88a50d12 0x257c44e85690db2 0x23ce36e889f1146) (w 0x1b5c487c38b10dd 0x11bc444844b0132 0xfc42fa839f06ba 0x25444a9844492a3)) (q (w 0x2164053829492a3 0x18f40d9829911d6 0x254440984630b02 0x1e5c3e585a503ba) (w 0x1bfc37b87a70ff6 0x24c43f287e70742 0x163c2b48671122e 0xe4436b49318b7e)))) (q (q (q (w 0x1bdc43b88591002 0x20b43d58109020a 0x24c426d84e711f6 0x165c33188a10b7e) (w 0x257c44e856911e6 0x227c45188a51152 0x1b1c36e86db0db2 0xe4442c48f38d12)) (q (w 0x66a498c87711f7 0x252422649518282 0x257e11882829293 0x2a4b3c1fb0b71) (w 0xec445e496b85c2 0x1c6c3f6874092db 0x1a5a165c1d30596 0xda435e42ff85fe))) (q (q (w 0x172c31c47418cfa 0x6401d496f853a 0x1e9e4a587a68033 0x6724b8c467073d) (w 0xb8a4b9c3910362 0x71c44f497585ea 0x227c2a288aa92ef 0x1ce41424979913a)) (q (w 0x25ee0ce87150df2 0x174c4bec1f90b69 0x229443788771142 0x1b8c45245d39152) (w 0x22ac1bd888892ff 0x1fcc3fa87949303 0x1bac3c184ea9307 0x1bae1bd835e89d7)))))) (q (q (q (q (q (w 0x2a3c1c0a70349 0x1bfc3f849858136 0x26263ce879a930f 0x1df23bdc7cf0ef5) (w 0x1cee39d877d8f3a 0x15fa4c5c6f70e95 0x54c005498d9232 0x1e124c8c14f131f)) (q (w 0x26563c989938ffa 0x1c444cbc7f50ead 0x266e4c8888c9333 0x5344cec1510015) (w 0x1fc24cdc99b133f 0x11ac1cf49a19326 0x26961d884449347 0x1b5a4d1c5431345))) (q (q (w 0xff444d48019002 0x15341f78520934f 0x244e27889129353 0xc3a4d5c6f90e71) (w 0x240b449ad8636 0x11941cf416982d6 0x2a4d7c89b02d7 0x5660ac89b182ba)) (q (w 0xd324d9c7fd0e8d 0x1bec3a749b58572 0x18f437e87d2936f 0x1c5c4db83109373) (w 0x26ee1c68858936f 0x1b5c39c87cf1005 0x1cf24dec2850e73 0x8f414949bf8dfa)))) (q (q (q (w 0x15362a6839e9383 0x1c5a4e1c7f50fe5 0x1fbc38e46fb8df6 0x69238bc1d30ea6) (w 0x271e0ad89c5813a 0xe5a4e4c0a70525 0x1bd439249cb8ec6 0xff429046f583a6)) (q (w 0x273604d81a48e4b 0x113207dc0fb0015 0x1541ae49cf89ae 0x24b42bf49d186be) (w 0x2756122800a93a7 0x2a4ebc09d0015 0xa420abc15b02ae 0x275c44d49d9848e))) (q (q (w 0x27761c7886e93b7 0x1d224efc2470bf9 0x2786188834d132e 0x26124f1c6830cd5) (w 0x17e24c2c1a5021a 0x1ff43ba49e58b2e 0x1e1a4f4c79313cf 0x165c33749eb8fea)) (q (w 0x27be32b85a893db 0x16e24f8c77b0e29 0x1d2a4f9c1ef0bae 0xc3c14288ff91fe) (w 0xe5c275876493eb 0x111402980a889d7 0x5a402d49f78896 0x11224fcc41f0a86))))) (q (q (q (q (w 0xe7c04f83f308ca 0xff428d49fb8016 0x27fe0fc85b893fb 0x2292500c1f9052d) (w 0x1b8437188a90b7e 0x21641c9886e9407 0x126c25389fa940b 0x281e2df85a693f7)) (q (w 0x36c266817b01f1 0x28262c8886281f3 0x16444644a0b90ce 0x283e2a7818a941b) (w 0x284642481351175 0x27c509c2450525 0x25ee1c9897a942b 0x16723e6c6f90f99))) (q (q (w 0x22ea50bc0570bfa 0x286642488d10a62 0x286e13282730bf9 0x123250ec4270c59) (w 0x1ed250fc39b073a 0xed422547b58ffa 0xdb4118834e9443 0xcf40eb833a9447)) (q (w 0xcf624785248677 0x30a3ecc7e90fb1 0x1f52512c04b00a2 0x76419c47fd8ffa) (w 0x79445e433983aa 0x1ed43f84a2790f6 0x28ae24d839e9453 0x28b63eb87f50e91)))) (q (q (q (w 0x196c35f89870fa9 0x1a923eac2c506da 0x43400549878fca 0x112a518c111145f) (w 0x23fc1854a33889e 0x1b541628231050e 0x28d63f686e691ff 0x28de0e980030e36)) (q (w 0x21a2116c22d0466 0x1fd43eb42338ce6 0x196c516830c8faf 0x8c41434a2d8daa) (w 0x8ce119886a9473 0x1b9e37486e70005 0x1972374c9c30f91 0x249c3524a3b8ce6))) (q (q (w 0x98c1284a3d861e 0x29063fa8734947f 0x2a521c46d073d 0x291e00e8a4581c2) (w 0x16a237ec6fd0eb9 0x1d543f8475d83ca 0x15402b86008eab 0x292e1fd844c9493)) (q (w 0x1802526c1110015 0x18f2527c05100a6 0x17e2528c463053e 0x252c3ba4a538c32) (w 0x252e11582968eeb 0x146c2a6c5490a99 0x295e0ac852494ab 0x29660b084a70a49))))))) (q (q (q (q (q (q (w 0x23fa52dc5bd07bd 0x58428f48ff83ca 0x1ee63e787b894bb 0x9ac14947598eb2) (w 0x8541494a5f84ca 0x17ba531c20314c3 0x1d641a74a658462 0x1fd43db47598bde)) (q (w 0x29a6236844a94cf 0xd2a535c5910be1 0x1ccc1414a6d8dfa 0x1ede52087b694df) (w 0x1e063b187ed0f01 0x268a3b8c7ed0ee1 0x77418749a38a82 0x29c630286c09483))) (q (q (w 0x146c29080e91361 0x29ce19088a89363 0x2c2b883fd1139 0x29d6089810f10b2) (w 0x15cc53bc11310b1 0x2a53dc89b14f3 0x29d453d4a7d81d2 0x12942924a758046)) (q (w 0x29fe302863a94f7 0x11323d5c7e90f55 0x11ac4d747e98762 0x150c2904a819136) (w 0x111424d83a9073e 0x2a1602784489507 0x126c0058a811506 0xe7a541c89b094e)))) (q (q (q (w 0x150c2238a878752 0x2a2629289fd009e 0x146a545c543073d 0x150c28d4a8d8a82) (w 0x2a46087800a951f 0x2a02544ca8d1512 0x22745418a89151a 0x21642b68571113e)) (q (w 0x8c53c889b0226 0xdb44214a7594ea 0xa4c02a81a494f3 0x81410182150b16) (w 0x28c44ed84d90762 0x10c454084ed021a 0x22742b8885914ea 0x8c2188a81151a))) (q (q (w 0x2a4e263839e9513 0x227442c802314ad 0x227c2b4856d14af 0x1122544ca89152b) (w 0x2a3c1cf4a97814e 0xea42b8889d151a 0x81454b844510b2 0x2a244d28a9514ea)) (q (w 0x7c0138446951b 0x2a265448a8d152b 0x226c2b9856f14ad 0xea42224a579512) (w 0x2a3644d8a811513 0x276e44d80a313b5 0x226c42c8a99939e 0x127c44e856f0ae2))))) (q (q (q (q (w 0x216224fca570936 0x81444e8a970ae2 0x2a044d28a951506 0x127c52b8a751136) (w 0x5642c489849507 0x23b403e89f4930b 0x22a445288130642 0x1acc23d847d105a)) (q (w 0x86434a83df020a 0xeb40eb82170436 0x2614437820503fe 0x150c2a2839f09e6) (w 0x21dc0ee86d51362 0x15cc42c849f14ea 0x2a0c2b7889d094a 0x2a6223dc02314ae))) (q (q (w 0x227444d8859094e 0x227c2b4856b0ada 0x28c223dca5708f6 0x127e23d829300b2) (w 0x15044c2c0e10a3d 0xff41f7800b073e 0x15c444f889d13f6 0x85424f88590ada)) (q (w 0xec41d482050406 0x127e013847b14ea 0x147a4d8ca630409 0x26c41d6839f0a82) (w 0x135c518805907ee 0x216444f889d02b2 0x226c2b9856b0ade 0x9c23d8a75093e)))) (q (q (q (w 0x27d620f851e893f 0x15cc4fdca3110b1 0x127c22180531136 0xfbc1cf449f88f6) (w 0x15cc44f889b09da 0x136408688590ada 0x295e24f847b094e 0x2274531c57113f5)) (q (w 0x14c52bc00b14ae 0x15b444f4a8388f6 0x136408684f310b2 0x2a0c531889d094e) (w 0x11ec029800b093e 0x226c540844a94c7 0x15b42b9889f1507 0x27ec54aca63093e))) (q (q (w 0x24fa52bca570736 0xc3c45587470ce6 0x176445483210dba 0x1b544d885b30b7a) (w 0x414416887703ba 0x1364252859d114e 0x1641cd8a9510b2 0x13cc24f8a7514c6)) (q (w 0x2274200856b113e 0x24fe52b847b0ade 0x11ac44e8569113d 0x24fc44d844b07fa) (w 0x295c531849f08f6 0x15ac4d3889c927f 0x76415b49a78ad2 0x86c37085e2952b)))))) (q (q (q (q (q (w 0x136424e859d0b66 0x2a0423884ed1362 0x29d4218844b07fe 0x24fc02c8a63093e) (w 0x11ec52b89a7113e 0x126c27684d89363 0x15bc44e83f7073e 0x269c44f893f093e)) (q (w 0x226a23dc47b14ae 0x11ee011847b1362 0xa042d285e70c71 0x13b4279839e893f) (w 0xcfe0ea833e8bcf 0xe7a49fc5fd1145 0x14400549b18982 0x298e2a08a8a94af))) (q (q (w 0x19cc53ac6e11151 0xad40ea82b29517 0x269c04e89ce8567 0x226c2b688591462) (w 0x574292889f0ad6 0x15b442c8a31134e 0x144c54642b5913e 0xe7c21883a909b2)) (q (w 0xad42a185e70a82 0x273e15c8364934f 0x1f545168a8d9112 0x22842c888a28fab) (w 0x163c2dd8601152f 0x22a419086730faa 0x229c23d80510dc2 0x2a662c481a48fab)))) (q (q (q (w 0x135c28984a50faa 0x15d428289790a4e 0x21dc15a85471086 0x20b4518815d0226) (w 0x226c2b98859020a 0x14c54c47d5934e 0x28c43ea815d0a4a 0x269c44d857310b2)) (q (w 0xfbc44d47d5856a 0x216426c85730bce 0x3840058a31004a 0x129428d851f00ae) (w 0x111a4d3c7d5056a 0x13b42f389af07de 0x2c01284d909e6 0x147c44d8a4701c2))) (q (q (w 0xad451888590ae6 0x1f5428f49af8faa 0x291c02b851a948f 0x111a4d7c7d5135e) (w 0x21642b9889b1502 0x291e02b815d009e 0x2a3254dc58b0349 0x1f42c88a2d11fe)) (q (w 0x21bc45083210ce6 0xa5c2dd88a91156 0x70c40986e10dba 0x41443b882d034a) (w 0x16742b988590226 0x14c200889b1146 0x291c29083fd00b2 0x229c3ea82b508f6))))) (q (q (q (q (w 0x26bc24d84d7134e 0x742b98a828fab 0x1f54518800b10b2 0x26bc26b80e50936) (w 0x26cc3e342b5856a 0x79431c830f0fab 0x21bc47686051406 0xc8414b88a31142)) (q (w 0x22ac02c83ff0762 0x112422588a9114a 0x70c37086e30dba 0x226c23d86d50b1a) (w 0x276c5188569113e 0x44c43b810d0ade 0x15c442c8105105a 0x2a6402b844891ff))) (q (q (w 0x1cdc3d6849e934f 0x1bfc37b86f90f8e 0xc3c3a3874b0e9a 0x79436a83210b7e) (w 0x226c4d388fe893f 0x276c5188569113e 0x15c442c810d0ade 0x111a37cc2b5113a)) (q (w 0x1be426a85e707e6 0x28c42b4889f1136 0x2164086856f13b6 0x1be615a889d0ae2) (w 0x28c422680571535 0x15c442c810d13b6 0x227c2b7889b0df2 0x1cde15a889d0ad2)))) (q (q (q (w 0x1d2e31e87a70b4d 0x1d362b486e1113d 0x1a8224fc29f093d 0x1bdc26887e70ce2) (w 0x1f2c2c381c101ea 0xadc31e81a503ae 0xa5c11e829900aa 0x16fc24f886f052a)) (q (w 0x11ec3a688a90642 0x20b42b8885913b6 0x11cc4098a81089e 0x15bc44d8471114a) (w 0xa5a07ac569113e 0x280c3a5449f8492 0x127c43788ed03ca 0xec445080f51146))) (q (q (w 0x229439b83a109ae 0x2a04239847109da 0x276c43b86f9089e 0x44c518810d020a) (w 0x15c444d889f10b2 0xad444e856f0ad2 0x1ee42f740f588f6 0x5ae235816a856b)) (q (w 0x1cf223dca6f0c75 0x1fc436045879372 0x28d43b146f78dfe 0x28da37cc3970006) (w 0x1a5a37fc2bb0586 0x1cf636787378606 0xd923a5c08b0349 0x70c0d2474d85ba)))))))) (q (q (q (q (q (q (q (w 0xe742b147638116 0x118c2c045618ac2 0x1eb602b844c8ac7 0x1f423e5c4a50a3d) (w 0x132c33447e78f3a 0x26be250851f11ff 0x203a4d9c3fb0889 0x31a436c86d00f2)) (q (w 0x2a4dcc4250856 0x28d60878a2d822a 0x291e0cc89190af9 0x19ba4fac9f50a49) (w 0x16c42cd4a8185ba 0x2a363fa87109507 0x15f254dc6731271 0x27ac3ff492d925a))) (q (q (w 0x2a7e36b850b153b 0x1be2550c5690a5a 0x16e21f4c3e307d2 0x101a551c3d7079a) (w 0x2a9628f851b00ae 0x199617c86650d25 0x197a553c4290c55 0x1e12554c5f10692)) (q (w 0x134237bc50b0dee 0x17aa3c2c4d709aa 0xf4c01d4aab8c0a 0xe340cc4aad8036) (w 0x2a343c34aaf8282 0x5042878aaf0f0f 0x140427f839e951b 0xf9c09a850e89ff)))) (q (q (q (w 0x2c11e81da8a03 0x2ac60fd81ef047b 0x2ace17c830306b9 0x66255ac9190b01) (w 0x1a9255bc38d0266 0x24562df84e7122a 0x33406480150075 0x2aee296850e9573)) (q (w 0xe1a530ca61052d 0x15c5424abd8dba 0x14344ca857c950b 0x1e6e3f3879a957f) (w 0x18da3f3c2dd0cd5 0x662560c5c108c2 0x116431b4ab5956a 0x2b1602f805a9587))) (q (q (w 0x1602563c24b0e99 0x139c2be4ac988aa 0x247e48f8aae9597 0x24b2566c7ff0dad) (w 0x14b44964acf8a76 0x1fcc3fa87fe95a3 0x1aec3ffc6d70fe7 0x1dae3b5839695a7)) (q (w 0x1e2256ac7f10d79 0x24a43a3491d923a 0x200e40186d68e8f 0x1fee3fd89290af5) (w 0x1fce36b87f30d81 0x932494c24b12d5 0x201a56bc2e30012 0x2b6636b83510dfa))))) (q (q (q (q (w 0x1d4256dc3ff0015 0xc3440387518ec2 0x14c0d24add8dae 0x2b8601284d895bf) (w 0x2b8e22480210889 0xd32572c01d0899 0x1d441884ae786da 0x2b841dc84d895d3)) (q (w 0xe8426d84d895d7 0x2496492891695db 0xc64577c0230401 0xc640eb8aee95e3) (w 0x25364a686d695df 0x16d2579c5bf0b45 0x2bde2ed8af583e6 0x2be634382d30cd5))) (q (q (w 0x16ea3b3c767072d 0x250c2dd4afb876a 0x1fd456649438b66 0x1fd61a787578eae) (w 0xd4257ec3e10bf9 0xb406243518282 0x2a3e1fa8a8e95ff 0x19b2580c21b0bc1)) (q (w 0x143a581c68705a6 0x4142814b058282 0x13640848502960f 0x1da63b483969613) (w 0x19a2585c5710dad 0xbe434b4b0d8b1e 0x1852587c6690cde 0x23e434f4b1184ba)))) (q (q (q (w 0x16a410685d09627 0x1fec36b420d8b46 0x10ec4f4857e8ba3 0x1e041cb47fb80f6) (w 0x1e263ce87888f03 0x13423cec1630a49 0x13b45754b1581e6 0x17dc02c8404962f)) (q (w 0x1d5c1a64b198bf2 0x2c2c495857e8eaf 0x4c4286492b8a5a 0x1b5c54e850c9617) (w 0x2c6e2a08940953b 0x136258ec0e30015 0x7742d24b1f8762 0x2c8e03d819a9643))) (q (q (w 0x1cf200cc2190031 0x15b44b9473d8996 0x2abe2b88aae92e7 0x2aea24fc09b093d) (w 0x2744d34abb8ad2 0x27e62aa89f8934f 0x2b424f0c38913c1 0x15b455a4ad18ad2)) (q (w 0x2afe2b48abe956b 0xa495c56d1255 0x1bcc00146f18de2 0x1bb637680028de7) (w 0x74a001c6ef0005 0x1c740e946ef8e36 0x1c7638f81d28e37 0x74a38fc72103a5)))))) (q (q (q (q (q (w 0x1cc413041d38e46 0xe5e3b2839684c3 0x98236bc8070dad 0x1d8438442618f9e) (w 0x1c2e3b0870a8e13 0x1ca2390c7ed0f41 0x1fbc38d47238fda 0xe5e3f783968e37)) (q (w 0x1c72376c7e30dd9 0x1f8c3b3471d8fc6 0xe3e280028e53 0x1bc238fc7c50e3d) (w 0x1e443b446f18f22 0x1c063af87008e63 0x1bca397c75f0e5d 0x130c33246f38ebe))) (q (q (w 0xe2e1c58a228ccb 0x27e23afc5711519 0x15450b47618856 0x1d9e09b8ae68ecb) (w 0x24da3b4c31312e9 0x171c49b47918786 0x15412747a18b8a 0xd7c132824e8f8b)) (q (w 0x2407487cf86ca 0x1fb64a6863a8fc7 0x1d123f7c3470bdd 0x130447f47458de2) (w 0x19ac261866e900f 0x25d64f8819a91ff 0x11144fcc0530811 0x26842874a178896)))) (q (q (q (w 0x14c409b86c11447 0x42c0054a8d86da 0x2c96298850095cf 0x18ea586c48f1619) (w 0xc0407b4b278f9a 0x2ca60c5818f01b2 0x19b2595c051049d 0x7742dc4b2d891e)) (q (w 0x11744ba843a965f 0x18143f9497580f6 0x25d60d789748fe7 0x147a3f6c6050fd9) (w 0x1bec0cc4b31891e 0xfa259ac8051667 0xf9c37b4b37892e 0x195435f46f78c0a))) (q (q (w 0x2ce6134862c8cab 0x2cf62fb8b3b8c02 0x1f0259fc01f0015 0x184e12f86130e62) (w 0x24da3e0c0530015 0x196a5a0c6110c1e 0x253431b4b438572 0x2d163028636929b)) (q (w 0x143259ec3fb1679 0x3da5a3c1350a62 0x2d260c9818f01b6 0x142a24cc7810931) (w 0xf9c54f478187ce 0x2d2e22c85d0953f 0xe7a109c2130b99 0x197a2e6c5590ab6))))) (q (q (q (q (w 0x123c2854b4d8b1e 0x1a2424e8b14969f 0x1f0e37a87c296a3 0x172c31e820f0d41) (w 0x2d4e30286ba8b97 0x2d561d0848f09b1 0x12b25abc8ef0a16 0x16ca5acc4d901ca)) (q (w 0x16ca5adc3ad0baa 0x165c5ad4b5d875a 0x2d7e2cb8b0e96b7 0x1a025b0c5970bed) (w 0x19a2340c6a505e2 0x2d962648b63893a 0x1a7a5b1c68916c5 0xeb42dc46818d02))) (q (q (w 0xb4c345866a96cf 0x1054208843896d3 0x2db6210840696d7 0x84e34f82130d45) (w 0x14fa5b7c0e50015 0x17da29fc7290f1a 0x263a3c6c61b07ea 0x263e28d8521094e)) (q (w 0x10f421c804107d9 0x2dce253800a96e3 0x18dc31e84191621 0x10442f54b758b7e) (w 0x1bd43d94b778832 0x2dee1d684d896f3 0x1afc5bec9830af9 0x2e0615c8adc96ff)))) (q (q (q (w 0x2d4a5c1c807161d 0x54c53d4b538ce6 0x2e1e00e800a970b 0x2e262dd83d10b69) (w 0x2bbe34b82ff15dd 0x2c625c5c15506bd 0x2e362cb8b61083e 0x2e3e1b082f705c9)) (q (w 0x26340cc4b9186ca 0x2e5615c830c9727 0x19aa5cbc96b06c9 0xd825ccc68b05ae) (w 0x2e761258b9b82a2 0x41c5cfc0ff0015 0x19b409889b49743 0xf845a749b58a3e))) (q (q (w 0x1f8e07587e2969f 0x114c5d1c60f0c6d 0x2e9e3ff86be974b 0x2ea61cd83ad16b1) (w 0xc625d5c2dd13a1 0x27c421d4bad85ba 0x153c2a5839e975f 0x18042148b389763)) (q (w 0x1cac11b4b398bee 0x260c36042378e3a 0x1cae29d836d0afe 0x16d42d9802703fd) (w 0x13e4277839e9307 0x188c02a824c9767 0x2d725dac5f70c02 0x10944784b5d8bb2))))))) (q (q (q (q (q (q (w 0x53c28f48f1898e 0xd8407382e4976f 0x1c8c11a4bb986ba 0x1f6432c4bbb8dde) (w 0x16f42d94bbd9002 0x2f061818694977f 0x2a59bc491166d 0x26542874bc385b6)) (q (w 0x12ac3374bc58afa 0x279c4c98b56978f 0x10a4210851a96af 0x2f2e212839e9793) (w 0x2d125e6c2dd06bd 0xb5c3364b4588b2 0xb745784bcf8d0e 0x2f462cb8b5c95e3))) (q (q (w 0x25025e9c3b10b65 0x9a41264bd5897e 0xe842c885a297af 0x251e1d9894697b3) (w 0x2a5edc08f0899 0x2f7e0498bdd811e 0xfae4e5877107d5 0x1dc626584c31281)) (q (w 0x26944a387c10895 0xc0c1af4be18762 0x2f965d8852097c7 0x2f8658f80e517c1) (w 0x2f9e1cd83a916b1 0x1b4a5eac4c717a9 0x19cc35f4be98cca 0x23e647c857c97d7)))) (q (q (q (w 0xe5c009876d074d 0xe5c3b64bed8b4a 0x1db61cd855e872f 0x7862e381e10b49) (w 0x11225f7c4d30d65 0x1f7c33f4bf187c2 0x107c5494bf38e62 0x2fd638c8aae9527)) (q (w 0x2fce17984b917e5 0x19a25fbc3ff0891 0x1aea5fcc49d0d0a 0x14925f9c6c117e6) (w 0x24225fdc4ab02c2 0xfc4222490987e2 0x290e2338a4287e3 0x112a544c46d1511))) (q (q (w 0x27e61d889a513f2 0x11345fec0570349 0x3006170836497ff 0xb224d8c41f1361) (w 0x1cc43ef42c98e86 0x18dc3cd85808e87 0x300e1da844c8fbf 0x2eda0fec1fd15f5)) (q (w 0x12fc2564c058956 0x30260728b1e980f 0x302e2d983db1285 0x7fa589cb130b01) (w 0x109c1cf4c0d842a 0x1e6e3cd863c981f 0x18f2608c4630ac6 0x25ac1af4c138b7e))))) (q (q (q (q (w 0x305e28984d8982b 0x2dfa60cc3a909b1 0x19ec5a04c1b8a76 0x4dc2864c1d8cfa) (w 0x30862cb8942983f 0x1b0c34b81d90c59 0x308e0118b6e8d87 0x91c14a81fb0b31)) (q (w 0x17f43228292984b 0x30a61228360984f 0xd92414c1051051 0x139c5684c2b848e) (w 0x22142738828985b 0x30be2cb86009053 0xd92618c36d0d81 0x27c2244c338496))) (q (q (w 0x30de1b981da986b 0x4f43794c3986ee 0x4fc3784c3b8272 0x154c1cf4c3d8276) (w 0xbdc1b24c3f8aaa 0xd82621c3611883 0xa2c6064c4582aa 0x163c5df4c0d803e)) (q (w 0x31260488294988f 0xd82625c2ab0525 0x165c5b24c4d848e 0x3146339869e989f) (w 0xa5a629c09f0899 0x92462aca610406 0x3166013829698af 0xa5a541c6531505)))) (q (q (q (w 0x146a51fc295147e 0x16d262dc52101d2 0x10742044c5d83de 0x15f44ca850a98bf) (w 0x17e4210840498c3 0x1d0c3404c638c02 0x3196170835e8e87 0x314064821f1559)) (q (w 0x63c06d8192955b 0x319e10d820281b7 0x2cee5b085971675 0x31a616b86870cd5) (w 0xa42586cb0d1555 0x39c1ae4c6b83de 0x15c40cd4c6d86c2 0x13c0054c6f826a))) (q (q (w 0x20fa639c0e118e3 0x1d545384c758372 0x112a1c5c36d0716 0x16923aac3b30126) (w 0x13c28e4c778f56 0xff4222844d11e2 0x27c052800a98f3 0x31f633886b298f7)) (q (w 0x136263fc3fd0015 0x77451e4c819846 0x28f62d985bb0b7a 0xa4a641c0e3170d) (w 0x26fc1414c858c9a 0x161e2c38284990f 0x25c62228a8912e1 0x29be53f823114dd)))))) (q (q (q (q (q (w 0x9ac644c2f7070d 0x14842608bca9917 0x32361e68bcb8a4a 0x19bc33482f905c5) (w 0x255e2548956991f 0x28fa62fcc5f0895 0x1af2648c29700aa 0x12943374c938c1a)) (q (w 0x19a417c866e992b 0xb8c3374c97894a 0x2e4264bc4a5192e 0x16462a4c99848a) (w 0x326e22584490762 0x7fa5ffc09d17fd 0x32762d985bb0436 0x159a64fc0a31441))) (q (q (w 0x10a43164ca18852 0x18045eb85f69947 0x1ede3db85ee97af 0x1122652c3b10b75) (w 0x692646c44d191a 0xeb41cf4ca782ba 0x32ae1d88c9c9953 0xe9a656c29f1021)) (q (w 0x10942464397872e 0x32be22684490752 0xa0232ec7d70cb9 0xb141854281937e) (w 0x32ce1d885b89963 0x2f0265ac18100b5 0x178435946cf8d9e 0x32de59c85209783)))) (q (q (q (w 0x16ea65cc2730c59 0x148265dc01f0042 0x942dd4cbd8aa2 0x33062278bf0997f) (w 0x19b2661c1e5118d 0xeac5344cc581ca 0xaec1b4834a94d3 0x1a0c3f34cc78712)) (q (w 0x17e421086008d07 0x1f4043880c9993 0x216c03c88149997 0x117431e4ccb9996) (w 0x27764ee8876999b 0x24823efc4590fbd 0x330c43e4ccf810e 0x21640d988129987))) (q (q (w 0x12943344cd1913e 0x3356099884899a7 0x17e266bc53b0af9 0x116421d4cd98c3a) (w 0x337622c889a99b7 0x32e41b04cdf8c6e 0x1aca65cccc90bf2 0x1b5a670c3d507ae)) (q (w 0x21c42c4a6d94da 0x1bc43964ce39136 0x26243ed4ce5846a 0xa440278b3e8fb7) (w 0xd846368b3f8526 0x145426084ac99cf 0x33a639085948a2b 0x1b541f38a2314e1))))) (q (q (q (q (w 0x33ae11d81da9447 0xbfa676c2a5167d 0x229c17fc66b11fe 0x33c6050800a99df) (w 0x33c2679c29110dd 0x23e43514cf18136 0x33d60fb886e91f3 0x16ea487c90f1111)) (q (w 0x165c2da4cf78b2e 0x33ee17d835c99f3 0x33f610e82170521 0x23f42d24cff83b6) (w 0xa5410e8cea9a03 0xde45dc4d03852e 0x341e31085f89a0b 0x297c1b04d09847e))) (q (q (w 0xbd467d4d0b8476 0x87410b828e85eb 0x116c23188b499f7 0x14b429788529a1b) (w 0x34460fb82969a1f 0x344e42884e71049 0x345646184e71061 0x245268bc6d91155)) (q (w 0x21da68cc1bb08c6 0x346e44483898712 0x3476447852f1081 0x164a68fc9e70875) (w 0x10e2690c6f50f4a 0x4440ab4d2387ce 0x101a693c1a51a4b 0x349a203c52513ea)))) (q (q (q (w 0x76a693c10d19e2 0x14ec4624d29865e 0xd82687cd0f108e 0x34ae0ad81a500a2) (w 0x320e0d28c8306bd 0x320a696c59110fd 0x14c53d4c839a56 0x10f41e0863c9a57)) (q (w 0x1c1438389e70fa2 0x117436a802b016a 0x1c1669389dc8057 0x18023e8c24718c5) (w 0x19c45964c63848e 0x349e0728406965b 0x34be1cc839b0ac9 0x218a50ccd0f1431))) (q (q (w 0x1c144984d318c0a 0x34ce57081168e0b 0x32ec69ac1fb0529 0x34e60f68c489a6f) (w 0x34ee048808d0015 0x34f623b847d073d 0x34fe00e80230529 0xaa46a0c2a503b5)) (q (w 0xbbc20a87909a87 0x1aec31b825b041e 0x14823c8c6390d7a 0x17da6a2c40102a6) (w 0x122a6a3c5f900b2 0x1212244c4890732 0x11642bf4485873a 0x35262df86388917))))))))) (q (q (q (q (q (q (q (q (w 0x592622c37b1889 0xf9c2874d4b80ae 0x11fe23f839e9a9b 0xee26a7c1550a3d) (w 0x35462568b59000e 0x178a4a6c6051299 0x1ac6358822507b6 0x21726a9c2310bd9)) (q (w 0xf3c4864d558a5a 0x176c2da4d5787b6 0x356e2eb86509ab3 0x8fc6aec5e31305) (w 0x10040054d5f83aa 0x358e6648ca89ac3 0x359630d85d5073d 0x5b26b3c4a90cdd))) (q (q (w 0xfec2244d6980ae 0x11cc04c84489ad7 0xe0c0ec83849adb 0x164449e88028707) (w 0x24f61eb85e2870b 0x17826b7c4e7104d 0x121a2f0c3d7190a 0x2baa243c39b073a)) (q (w 0xa42642c4d907a2 0x38c1734d7180a2 0x27c64d42e78632 0x35c66b882949937) (w 0x35ce110821b0529 0x2a1402a864f0525 0x35de0d481989aeb 0xd7c1b082451639)))) (q (q (q (w 0x149c28f8a189af3 0x35f6026806e9af7 0x179a6bfc4270bf9 0x3c40974d818a86) (w 0x1dac03f86f29b07 0x1b3e26586ce9b0b 0x269a28ac0e90a29 0x15c458249a78b0a)) (q (w 0x14062b78500960b 0x2d1a5a8c4f116a1 0x15cc5914b478ae2 0x2c962b78b249647) (w 0x1f7a2b8c57112a1 0x1464d47df8ad6 0x2d462ac8b5092a3 0x2f9a1c6c38d0ae1))) (q (q (w 0x15ac66d457189f2 0x122e2b5848a97cf 0x2d2a64cc0091931 0x15bc54f4b4b8ad6) (w 0x25d62b98974953f 0x22264dc2690c51 0x19aa66dc6ed0e06 0x59234bc8ff0d2e)) (q (w 0x16920b2c005000e 0xfec6464d878b22 0x9c2d78c669b13 0x22e422d88228b5f) (w 0x2a361f38a8c9b17 0x227a1c1c3830609 0x77414a4d8d8dc6 0x44c4dd4d8f80e6))))) (q (q (q (q (w 0x1b5460d43898712 0x1e544e18a709377 0x36460858cf09837 0x8f616982df0479) (w 0x364e45586050bd9 0x2cfa6cac1b71085 0x2e242f14d9780aa 0x1d4c1934d998b6a)) (q (w 0x16fc47343278e36 0x51c0d2475391b2 0x166a6cec09b1b37 0x1641264d9f8cce) (w 0x173a126c5f90bee 0x14bc5e245cf96f2 0x206422e88ae96f3 0x368604f800a978b))) (q (q (w 0x368e2fc8cc90c59 0x36961f083e7127d 0x369e2ce86670a49 0x17c26d4c3e70a21) (w 0x1b545bc4dab87ce 0x36b6070816696f3 0x2eba210c4210c55 0xea5d7c19707ce)) (q (w 0xc9449b4daf87ba 0xbfe16e82fe864b 0x2eb434b81f30b31 0x15542f34db185ba) (w 0x2bc410a8bac9b67 0x25664ac80b49b6b 0x1a526dbc2cf03b5 0x19cc4424db98986)))) (q (q (q (w 0x36f61f785e69b77 0x31b41b0805702cd 0x37062df86a09b7f 0x339a601c0a51805) (w 0x12945704ce7848e 0x306e60d848a9b87 0x1e726e2c1550a41 0x328c2fe4dc78802)) (q (w 0x29c43748a7e9b93 0x372e500859a8dd3 0xd941b083771b6d 0xdcc167835a9b9b) (w 0x374604882969b9f 0x2eb26e9cafd1575 0x1b644354dd58046 0x1b5636a8aca9baf))) (q (q (w 0x288a6ecc45d14fd 0xde40ed4a238a62 0x16641db85b89bb7 0x145e28b8dbe9bbb) (w 0x1a5616e82cf0d29 0x377e1b2804f14bd 0xd726e7c1511b9d 0xdd46ed4ddf9bbe)) (q (w 0x3786527895a9bb7 0x196a6f1c2cf070d 0x9bc2fc4de58fae 0x20326f4cda31bcf) (w 0xf842924deb853e 0x37be0fc83189bdb 0x37c602880590891 0x1afa6f9c7ff17d5)))))) (q (q (q (q (q (w 0x1fc4596c50d165a 0x37d640289230f12 0x2cfa6fbc5bf0b49 0xb141864df982c2) (w 0x33fe17a8cfe9bf7 0xd7a694c32d1a51 0x2f8c3f34dfd86ea 0x15402c8a7a97c7)) (q (w 0x380611d8c6c9bff 0x380e45881e510f1 0x257a702c133108d 0x1ede1c482310f6e) (w 0x1c4e32d87d90e25 0x1d661c482310eb1 0x381e45783e71175 0x24b2702c1411c09))) (q (q (w 0x3d4447882b09ce 0x32c61c48cb09c13 0x382e09b8141107d 0x1402706c1351081) (w 0x6c440c4e0f93d6 0x139c2bd4e11835e 0x1e40f2897a9c27 0x3856408889110ae)) (q (w 0x1cee141873b0875 0x23a2140c2810dad 0x23a21e8c3d107b6 0x321270bc3cd07aa) (w 0x16ac071800b07fa 0x201c6e188e90cda 0xf441cf8a930996 0x129428f89f514f6)))) (q (q (q (w 0x122c043891a990b 0x386e1c488029c33 0x1d5a70ec1331aed 0x367c1b247578712) (w 0x1e740b1824b0c02 0x341e1218d069b3f 0x387e17f86ab0fcd 0x256a710c6ab0cd9)) (q (w 0x692711c01d0046 0x19146f44e25803a 0x2c746624e278bf2 0x10b6216862c9c53) (w 0x14199832d022d 0x21c4bd4e2b8012 0x38be3c38b469c5b 0x6340c480690ab9))) (q (q (w 0x38ce1c988589c63 0x234a71ac8ed1149 0xa144af888103ca 0x38e610e82b09c6f) (w 0xac271dc6051aa5 0x38f606480c5043e 0xcfa71fc2dd0cd9 0x11743f6433f83b2)) (q (w 0x9d413780c89c83 0x3916293818e9c87 0x1cc2723c1ed0529 0x117c5d147318a66) (w 0x392602a8ab29747 0x1daa129c2531b45 0x1802725c5370a66 0x92c5594e4d8802))))) (q (q (q (q (w 0x2a045d686971846 0x393e17f87e705ba 0x1cc2564c4e31591 0x1e8c2c947318a6e) (w 0x2bee0fd8afa8f47 0xd7a728c5d718b9 0x3662729c14d05aa 0x1bd272ac5b51ae6)) (q (w 0x377a72bc31f063a 0x7046414ddf848a 0x5341af4e598292 0x397635c86389cb7) (w 0x69272fc4ab14b9 0x9241494e61812a 0x2345094e63949e 0x270604689c09427))) (q (q (w 0x15fa732c7b90bd9 0x27c1494e678a5a 0x316a735c2491cd3 0x138c1cb4e6d87f6) (w 0x10046cf439789ba 0x39be0a3874a9b3f 0x2b8a738c3fd1845 0xff42244e7387f6)) (q (w 0x4f43734e75811e 0x39e62a385209cef 0x386a6acc1ef1ab1 0x274a73dc6051cca) (w 0x17a42874e7d88b6 0x27ac5964e7f8d82 0x118c7334b2d9386 0xd34599875a9ccf)))) (q (q (q (w 0x15b41c4836d0266 0x5042968b928eb7 0x1402599c56d0712 0x7c63345018f0e) (w 0x3a062978c1e98cf 0x3a0e1c4852f13a5 0x3a1618f81df0615 0x1bbc09cc1391ced)) (q (w 0xc441b581e303be 0x1d4456c834b198e 0x78e1c486d70dfa 0x169273bc31f146d) (w 0x138c2bd45958b2a 0xe241188a6c9d0f 0x20c03f86f094db 0x258e4b182828de3))) (q (q (w 0x180452780551919 0x3a2e1f38b049d13 0x3a36131826f0bf9 0xd2a23cc47908fd) (w 0x115421c447f8462 0x1dcc3b583ed0746 0x35c469f8b1c87db 0x2bd2747c1f90632)) (q (w 0x1f0c30b4af5844a 0xbdc17d83188f87 0x3a4e1d185a29d23 0x2f1a74ac3891245) (w 0xf9c5324bc785be 0x3a5e0f582e694cb 0x227274cc0531d19 0xb3274dc8ab15a2))))))) (q (q (q (q (q (q (w 0x246c2c042cd8e8a 0x246e1228b9a8e8b 0x5125cdc3a10b71 0xa520a2c6ed0e1a) (w 0xa544374e9d814a 0x1cc0ee827d1d3f 0x34c1664ea18532 0xb360528d3481a7)) (q (w 0x298269ac3a1088d 0x14b435f4ea3813e 0x188e31185fc9d4b 0x256a6e8c2471ba1) (w 0x90c3114ea783ba 0x21bc67189209d53 0x29414b4eab90b2 0x205422c881e9d5b))) (q (q (w 0x4d452348159a1a 0x34362ed85b8948f 0x2482757c4cb0d29 0x116c4564eb180f6) (w 0x3ace2be85810a5a 0xa4a5d3c52d174d 0x3ade11d8eb58546 0x672539ca731059)) (q (w 0x7ac14a4eb9810e 0x7944de4ebb854e 0x103c0418d84937b 0x143c63784970962) (w 0x27ac1e187190a1a 0x2b344e986d7125a 0x1e4a6c2c1350a5e 0x14bc5234d019a02)))) (q (q (q (w 0x2c9e5938714948f 0x2db602c85f316d9 0x204a75ec4010bf9 0x122a75fc89b00fa) (w 0x205a3cdc4590f36 0x21aa760c8230a5a 0x13c0b34d559aaa 0x3b1622d892a9d87)) (q (w 0x31ba593c603164d 0x14d43b54ec78a02 0x1c6463745358a72 0x3b2615c87568a73) (w 0x2072765c1f305cd 0x4ec37c4ecd87ce 0x1afc20b86129d9f 0x19c0c746138d76))) (q (q (w 0x76c6db8dfc9da3 0xbe617c81da9da7 0x3b56002800702d9 0x3b4276bc0690315) (w 0x36c6b44ed186fe 0x3cc0c54ed9885e 0x165276ec54b1db7 0xb6c72d45958e42)) (q (w 0x3b860a6800a9dbf 0x63a771c05f0189 0xb143ab4ed99db2 0x1bb438681429dcb) (w 0x1154743414381aa 0x143c59b850c8e1b 0x3a1e29688d8966f 0x3b9e45986051169))))) (q (q (q (q (w 0x3ba614c80730191 0x3bae46f852d117d 0x3bb61c082710315 0x2efe1d08bbf1585) (w 0xca24c0c9811085 0x149c29143298e2e 0x1c5e0d688428a47 0x210a1a8c23106a1)) (q (w 0x98c0ed4eef8a5e 0x3bce0f28d869de3 0x237229cc5390f15 0x3bd646988db1b82) (w 0x224444a8dc1112d 0x6b40d9880a9def 0x37ae6f588649df3 0x203229cc5391649))) (q (q (w 0x215a63acef918ea 0x225277cc88b010e 0x6b455b4cad995a 0x107401a84829df7) (w 0x11ea77ec0c90186 0x212223dc22b0c06 0x6c44164eff8356 0x3c0e1be81da9e03)) (q (w 0x3c1641784e7116d 0x2022783c4e7112d 0x3c1422d882109ce 0x2d82784c57d0afe) (w 0x239a785cc2f04d2 0x20aa786c83d09ce 0x14ec428482b9e0e 0x15f42968d8a9e0f)))) (q (q (q (w 0x14b47864d8b8b02 0x3c1c4734f0d9e12 0x362e7868d8a9e0f 0x214c45c808718dd) (w 0x3c1422c89029e1b 0x3c162ba857d0afe 0x3c3e0d981bb104d 0x3c3c40681b11011)) (q (w 0x3c3e77388b89013 0x3c4645c8ee70d81 0xf841f38f0b1145 0x63c26680f69e17) (w 0x12ec3a14f138312 0x1d0e2cb8e4e8977 0x24ba727cb65161d 0x28742fe4f1588b2))) (q (q (w 0x231468a8eb29e2f 0x3c267848d8b1d82 0x231278cc41f00b5 0x344a78dc8990282) (w 0x1572689c82b1df6 0x5044084f1d884a 0x6740cc8079102e 0x3c861ce85029e3f)) (q (w 0x2f6a791c1530a39 0x24f42254bdb87fe 0x2ea473889a49e4b 0x302c4a1893d163e) (w 0x24f66cc83b117a6 0x1d124a1c1d71d95 0x116c68f474588b2 0x92c3004d1f8f26)))))) (q (q (q (q (q (w 0x261e49189869ce3 0xec44a44ecb8b7e 0x347668e888c9e4f 0x1f9422f84610975) (w 0x248c497892d124a 0x16fc52844bb8b7e 0x2e162008b8494a3 0x35225ebc3fb17ad)) (q (w 0xa7c6084f298c0a 0x2adc55788469823 0x29ae1188a6a9e57 0x16d2796c60515a5) (w 0x2302797c1f30442 0x51c4e24f3194e2 0x329e0458ca6938b 0x189c31284271c85))) (q (q (w 0x2ff60458bfc9e67 0xea79ace09112d 0xf6606180c907b2 0x36ba79bc7931e11) (w 0x9d42164daf844e 0x10b613b8e3484eb 0x270271ac3731ca5 0xe241a649c18546)) (q (w 0xd3e1c4834e869b 0x1d9a1a5c3890695 0xe244af47678712 0x348e2b78d2292bf) (w 0x3bea729c5691d01 0x6fc7374e818ada 0x241e07189069cdf 0x38b26bbc3911aed)))) (q (q (q (w 0xb3c5f14e2d8ae6 0x38761c88e1c97c7 0x38a2564c56b1591 0x15a47334e29800e) (w 0x29be1c48a6e9ccf 0x2b624dec38f1379 0x15b45c94ad98712 0x2e4e1c48e368adb)) (q (w 0x1d6a70cc56b1c31 0x15a4523475b835a 0x15ce2b98cce948f 0xd823fac3890fe9) (w 0x75c6d845178a2e 0x26d61c489b4999f 0x36126d8c3930621 0x165c3344d858ad2))) (q (q (w 0x35d604f8d749c6f 0x3a126fdc3891bf5 0x15ac3864e85871e 0x35362b78d4c8e1b) (w 0xd4223fc38908fd 0xe4c70c43518712 0x15a62b48ba69c33 0x15ca523c1ad148d)) (q (w 0x15bc59b45738726 0xfb62b583ec8adf 0x12122b5c1ad1b09 0x2d4c40e44858736) (w 0x9a613481da966f 0x292a5d3c6051191 0xb7c6a54d858742 0x3bee337851f0a36))))) (q (q (q (q (w 0x23344688a191be5 0x6ac6374f39919e 0x208c462885300f2 0x353a637ce3310d6) (w 0x1d046904f3b891e 0x25be3028e3b12de 0xe2a537c45d14dd 0x9cc6d1438b826e)) (q (w 0x27660f589d89a43 0x217a001c0030591 0xb2663a88191dfe 0xe9a5d7c135175d) (w 0x164446f43a78ede 0x31d614484488edf 0x24f274bc1d71d2d 0x24f65e98ca50436))) (q (q (w 0xd32537c29f14dd 0xe2a1a6c36d0266 0x218c41f885d0a62 0x257a1c5c86510ae) (w 0x2dec1cf4eff937e 0x12945c18efa96f7 0x1c9c00081e89707 0xbb4104871b0596)) (q (w 0xd441a7828704b6 0x265c4d5823112be 0x60a087110e2a 0x20520f4c1dd147d) (w 0x2fda104c44f17ee 0x35c212dc3ff1e2e 0x2cfc69542cb83d6 0x21621a8cdff0526)))) (q (q (q (w 0x864100471b9e02 0x1c9e0dd88128403 0xd6a77dcce3050d 0x55c0d24f1786ee) (w 0x42c38d81a719e2 0x2f8c34b4f3d8e36 0xb7456385991e7f 0x34d62278d349e83)) (q (w 0x17f4224826f1439 0x9241ff809f0526 0x14b45be8ea49e87 0x3d162968a7096fb) (w 0x28127a3c5750dc9 0x4244164f498226 0x3a4c3b54f4b89ce 0xbc433a86f511fa))) (q (q (w 0x2c4c30386090f26 0x11643ef8581122a 0x3a8c451889b0b22 0xc5c6db8de1040e) (w 0x16fc6bc836506f2 0x2c8414b42f1848a 0x1b542c8879311fa 0x2274300852f1146)) (q (w 0x58c02780571086 0x16fc12282f102a2 0xde476942f19522 0xbc441646d586c2) (w 0x2a178c8a11e7a 0x1f7e1bd891b1dbe 0x229c7a5810905e1 0x33ec5d642f18b36)))))))) (q (q (q (q (q (q (q (w 0xde402781db03d6 0x9144b0836506ea 0x3d241788a9105ba 0x22941c488891e8e) (w 0x1534237844685e3 0xff4292852109ae 0x245675588fd811e 0x14ac23080831d9d)) (q (w 0x24bc4908b350cea 0x245444e8925125a 0x21bc2df8c111026 0x1ad425d803d10b2) (w 0x210c523889c922b 0x2c48a815102c6 0x43c42c882d09ce 0x320a48ac8a10226))) (q (q (w 0x1c6c421815706f6 0x20b448a81a7036e 0x291e78a889a922b 0x1b5636a82411da5) (w 0xbc47a381091229 0x20c42b5883a922b 0x320a41dc827104a 0x2f0c1af4b138292)) (q (w 0x245648a88a49643 0x1c9644d85270e49 0x23f444d8ce30e89 0x3044409891f113a) (w 0x20b442c85bf09ce 0x3d1c08988a11112 0x42448a82f110de 0x23f60478bf68e8b)))) (q (q (q (w 0x38f401a85cd1da1 0x3c543924c11818a 0x3b6c1cf4725925a 0x304423784690b9a) (w 0x67a608c05f011e 0x5044218c1119c6 0x1d2c38d8859035a 0x1f1c37d8a511026)) (q (w 0x222444e8923100a 0x33ee0d3886f1142 0x1d2c393c7271059 0x253a3a5c1a70206) (w 0x14c77e84590532 0x17c60885211136 0x21640d688430aa2 0x22843a5871b19a2))) (q (q (w 0x1d1467d81a70aea 0x1d1648a82f11e8e 0xf841fd8a6b1145 0x15f425d85270a42) (w 0x2b3453389230f26 0x247c44e8f4b148e 0x21bc35a8ae710b2 0x3f438d474b9112)) (q (w 0x2c3a5810b8216 0x24541788f471142 0x2f6445147458e8a 0x113c44d88fd088e) (w 0x16fc49784bb1e2a 0x204c7a588010f56 0x1ad449187c714a2 0x15c02788a110de))))) (q (q (q (q (w 0x6dc416474b948a 0x40e0a388430206 0x40c0dbc1090e35 0x21623a5c74b0207) (w 0x1d2c52247178e2e 0x22947a382f10e8a 0x2274598865e8e8b 0x2b34293852f0fae)) (q (w 0x228c22c859113a6 0x7ac7518de11136 0x228442181db114e 0xd9416e859b0572) (w 0xdec1ba8379048a 0x22223a5c24506c2 0x3d2c3924915923e 0x1c9642c8915113a))) (q (q (w 0x24560848d13104d 0x209c4158aaf1a29 0x1d2c392482b8212 0x1d2e1248e4c8e4b) (w 0xbc47a381130e49 0x2cd442c47258e8a 0x1c9409882f10226 0x1c9624e866c85e3)) (q (w 0x2a42523c1c50311 0xb6c1b242f185e2 0x3bbc44e4a6b848e 0x2cc62a8851e95cf) (w 0x2c0d389cd036d 0x42e17887450216 0x228c44e8da91135 0x42c0818a448e8b)))) (q (q (q (w 0xd4062410385e2 0x40e08188a48217 0x22a2178c3fd1919 0x133c0c841038206) (w 0xd8466c8de297b3 0x30461258a5306ca 0x20ea67dc6db1a1d 0x33ec49684e70212)) (q (w 0x65441dca0510de 0xa94233807099f7 0x2854224805b1896 0xf841f3889b013e) (w 0x3d2c5bc4071848a 0x210c451813500e2 0x2092038c59b1822 0x2cd427381350212))) (q (q (w 0x33ec0388eef125a 0x22aa038ca770206 0x209656884678db6 0x40c7a58195140a) (w 0x2d0c1ad4b7994ee 0x2df43c983670ffa 0x19cc7a5852d0afa 0x228c3ef85911156)) (q (w 0x312a3efc8a1114e 0x9143ef47fd811a 0x3a6a038c07116f2 0x389c1498a051e96) (w 0x166c527824b14a6 0x29dc0ca810300e2 0x1c436d8f4080e3 0x389c14940718206)))))) (q (q (q (q (q (w 0x1c444e47df949e 0x29ac00540719522 0x229c1c288a294d7 0x1b6c79f4a779142) (w 0xb741b282470b32 0x2de61c488889687 0x20aa5becad11155 0x3046273882b8226)) (q (w 0x2264089891f10d5 0x1bec6088ad10db6 0x1c45bc8103100a 0x243c412810280e3) (w 0x201437d8c10904b 0x201437d882a99f7 0x30d432385fc9a27 0x191e12483ff1cd6))) (q (q (w 0x1f7a165c2a90595 0x7ac14847df8492 0x1c444e4d158552 0x2c866148b2080e3) (w 0x2ef442185271e75 0x2a567cacf125a 0xdcc25381db0596 0x210c2938d4f06ee)) (q (w 0x2c841b389bb16fe 0x228c2c88acf1e92 0x26ee45388a10206 0x1c44dd8d9f1521) (w 0x22ac7a588a70ce6 0x2dca4ddc1030db6 0x2ef42c888a30802 0x149c28f8521091e)))) (q (q (q (w 0x1492567c673125a 0x22825b9c10f1ac2 0x22ac4448389159e 0x1c44dd88a71e96) (w 0x2a4ddc1030db6 0x1f2c4dd4acf9e82 0x1cf471f47cb80e2 0xb74567835f0956)) (q (w 0x16642a58b0e9853 0x12945b98113122a 0x24b440284e70df6 0x149c03889bb1852) (w 0x30a45bc49158f96 0x26ec3e5891500e2 0x20ea038c1030db6 0x40c548815b02a2))) (q (q (w 0x304474d47cb80e2 0x243c41dc8050df6 0xf943d047cb8f96 0xba434f83710922) (w 0x19cc5f58abf0a1e 0x22ac45181db1086 0x264c45088a7113a 0x242c3ca89c30f26)) (q (w 0x33b4687857d0f2e 0x2402a81510596 0x40c3e580710262 0x1e5e7a58071148a) (w 0x2de40cc8b7d10b9 0x424784879f0e32 0x1e5c0988d750226 0x1c402a87cb0ffa))))) (q (q (q (q (w 0x1c3c79b49158206 0x139c6ba882b0212 0x1c402a87fd122a 0x2a443cb81030f96) (w 0x5840b1800a8f2f 0x22ac29d88428f97 0x2de448ac92d1057 0x53c48a49bb82a6)) (q (w 0x1f2c4dd8b790016 0x1e5e03887971e96 0x166c3cb8a491521 0x584005479780e2) (w 0x40c36d87968f97 0x2acc36d86968f2f 0x1f9c074800b00aa 0x1c408182dd1502))) (q (q (w 0x227248ac5990f2e 0x344a412c915104a 0x20942738915121e 0x2a1475988c4904b) (w 0x1e4c2278ec116fa 0x33ec491892f125a 0x2c02a87fd16f2 0x40c41286db00e2)) (q (w 0x1e5c0388957122a 0x1b6c5c148258b32 0x564540800b02a6 0x20944ab8103094a) (w 0x209603887970b32 0xe1c0eb82f515e1 0x1540a889d11436 0xb7436d800b00ae)))) (q (q (q (w 0x186441d4915821e 0x2c02b80550bfa 0x20940818915121e 0x1c407080710f2e) (w 0x13c02a8c269077 0x1104202491580ae 0x20ec48a8a449377 0x20ee412810300e2)) (q (w 0x131c57586431ad5 0x129428d85670736 0x54c2fe86190c36 0x2c02b804f00aa) (w 0x209408180710aea 0x1c4070883b0f2e 0x1c408981b680e3 0x6de23a88fc80e3))) (q (q (w 0x226c2b3c5911b55 0x1e5e403855c8c33 0x209642181b91025 0x15ec55d840f0f41) (w 0x1e4c4f5867d0cf6 0x248c5668939130e 0x264625467d8a5a 0x24e603888a89077)) (q (w 0x26ca559c4751ce9 0x375255fc3fb1796 0x9141b242ff85fe 0x2df614b886e96e7) (w 0x112a344c6890e49 0xb7c6b3472580a6 0x30461fb851a9707 0x309e1fe8a850a41))))))) (q (q (q (q (q (q (w 0x2a56fcadf0a41 0x129c52e4c099812 0x30466088aa494bb 0x30a655284010a35) (w 0x250a67dc49b02d5 0x123c51d494395ea 0x2916522851e9a27 0x2ce26b0cc2b10dd)) (q (w 0x359e4038b0f1362 0x1ba537c07d14dd 0x32a44744da984da 0x37561228c549953) (w 0x323a6f0c3cd09b1 0x3da6f1caeb0b2e 0x9d42fe40df81be 0x393621385f69c4f))) (q (q (w 0x2312735ca7310ed 0x39d646f88b91a9a 0x3532749c41f0805 0x3cc445f4eb3923a) (w 0x270c4f58e750a1a 0x18145464ecf81ea 0x2274451889b1156 0x2a3607a88a51086)) (q (w 0x217442d8a9f10c5 0x3d40a0850c9da3 0x20b4616889e9da7 0x121478e4c2d9152) (w 0x227c2738986890b 0x3d473588a9105a 0x20cc708885e930f 0x6a442c48099012)))) (q (q (q (w 0x29c20d4c843105a 0x1fc42f78d4d068e 0x201449187b90f12 0x3d430283891c36) (w 0x384603e873a9067 0x3a2e4608e8b10c9 0x264c1f387ef1a99 0x44458e47ef8f6a)) (q (w 0xe247648df49dbf 0x201c2b24df581ea 0x3b265c685970852 0x3bbe1cc839b0ab9) (w 0x116c03e8d1f0afd 0x4146164d1f81ea 0x3bf62478a9e985b 0x6ec784c1051059))) (q (q (w 0x22741c48c2c9e3b 0x3cc678e889e985b 0x2c54f848f15c1 0x30b479888131cde) (w 0x226c36f889d1146 0x4342b083890a4e 0x4346f14c2d8dc6 0x3d47098f089bc7)) (q (w 0x39bc712800a9c27 0x384c22d8813037e 0x27ac4c4850d0262 0x378c2478acd100a) (w 0x227c36f81131152 0x149c616889d1136 0x3bbc2b083410712 0x22ac07a810d0dc6))))) (q (q (q (q (w 0x227c73e8812985b 0x35326f1c0f51136 0x1ce41434e7d8f0e 0x1e5a798c0f503ca) (w 0x1e5e5c685970852 0x3d422d898d1645 0x228c0a08eb2931b 0xe24293889b10b2)) (q (w 0x24747694b2381ea 0x1e5c575848f10b2 0x3bbc1c485271646 0x227407a86e3185a) (w 0x27ac6a688a29647 0x3d41c48c2d959a 0x20ce1f388329d67 0x2c8c44d88a51146))) (q (q (w 0x3d437b4f378a4e 0x3ace759889a8def 0x348a79dcf371139 0x1fc426c89e70742) (w 0x116437b8a71091e 0xdb409b8df48def 0x3b467698ed09e7b 0x210a79fcb231149)) (q (w 0x7827a0c5271e7a 0x30744e58ce999d2 0x21dc4508c3f0776 0x180c307867b171a) (w 0x194c29386c10d7e 0x1eac56689c30bca 0x3d1e07a83891002 0x3d45af8b4f1675)))) (q (q (q (w 0x3d260828e6a969f 0x1dac4e58ce90de9 0x3d2476586a10972 0x2d3c45085bf174a) (w 0xdac43b8c3f0776 0x194c2938f4706d2 0x27ac79d889b0bca 0x248c3f287c7159a)) (q (w 0xe2459188010f56 0x3d042aa85531e7e 0x21625d2c11301ea 0x3d1e6fa8ce98282) (w 0x2c3c1d0858f15e5 0x3b4c450848f09b2 0x15545d28859169e 0x149c79f8f410aa6))) (q (q (w 0x1eac56689eb1e76 0x3d41c48b231002 0x11647094b4f9152 0x229444d889f10b2) (w 0x20144c48df50282 0x172a5d2c0f50712 0x2b0c26e8b410d72 0x16fc22c8b4b0e1a)) (q (w 0x226c45288a1113e 0x1f1c3f28ba506d2 0xe2440289231312 0x1e5424546b981ea) (w 0x1e5c35c88a8974b 0x3cec5918527169e 0x30fc3cb46b9913a 0x1ae479b8bd11d92)))))) (q (q (q (q (q (w 0x389452b81a4969f 0x2f46733881294af 0x69c0df88a5113e 0x20144c485fd14ae) (w 0x1434098850b07c2 0x2b344f58aeb091e 0x157421480f50712 0x149c0868aeb0982)) (q (w 0x1b8477785611e6e 0x2c8e59186b9169e 0x149c2478ed310b1 0x1b847778b2315d6) (w 0xe245a78acd13d6 0x173a35cc0f50d72 0x115424c45cf8792 0x173a591c4b108a2))) (q (q (w 0x29fc2bd8b450422 0x1fbc22c87930f8e 0x2294451889f0c0a 0x3d41b4836b1136) (w 0x2d141d08c468b9f 0x1ed43e68d230bd6 0x11643f887f713ce 0x1fbe1f38a710c0a)) (q (w 0x35323b4c0e30ed1 0x21923fbca711342 0x1ae444e49a19a62 0x2bfe00e8afe8d73) (w 0x22aa5a7c0f516ad 0x247460f46b98d72 0x311e2c186b896af 0x149c0828ce91d65)))) (q (q (q (w 0x3bbc26385030f2e 0x33a644e86b9188e 0x22925d3cba71195 0x173c44f88a30fde) (w 0x1a6436f889b113a 0x149c2cf879719d2 0x134c58745cf988e 0x131c58347ef8b32)) (q (w 0x21dc18485a8960f 0x2c142bd81090866 0x2b644f589890f56 0x19f456688051002) (w 0x227c42c88a10282 0x3d41c48f4706d6 0x17dc2fe858f0456 0x149c44d8b071152))) (q (q (w 0x140c20f842909b6 0x3bbc3f7889d098e 0x311c35c84c70aba 0x1e0443143098b9e) (w 0x173e5a588a48867 0x136c1c485270dbe 0x311c184889b113e 0x181453243098d72)) (q (w 0x22b422c88c08cfb 0x20e40d888648d73 0x6c607a892d1696 0x2aaa3c0ce8b11b5) (w 0x3bf458747ef87ce 0x22aa41cc8df0b32 0x307c42643098612 0x213607a8389153e))))) (q (q (q (q (w 0x311e0868113191d 0xe2456689eb1099 0x1b74184484d81ea 0x39ac56e887699d3) (w 0x2b2c41b4d3181ea 0x2a7c4c488c911ba 0x228a41bc0f5100a 0x149c44e8acb953e)) (q (w 0x384e2938aca9beb 0x2122745c6db0611 0x4dc1d0884f11de 0x1df42478d4d09b2) (w 0x2b34402884d13d6 0x228c07a83e70712 0x2112426c89b113a 0x23be45788ad1ca6))) (q (q (w 0x3a2c67485271099 0x122c5a78792909b 0x2dec2478e129ca7 0xe2444d855b0ab2) (w 0x384e184884d113a 0x123c1c48df51135 0xd047098599188e 0x37d638b889e988f)) (q (w 0x23247038b0510bd 0x323c071866e9c0f 0x3ace24781091c27 0x384a768c3891da1) (w 0x123c5bd81090b32 0x26247038f051da2 0xe24566880513d6 0x10ca709c0f50682)))) (q (q (q (w 0x384a219c0f51da6 0xc242ac855b0a4e 0x123c48e84329c27 0x156c1c4852716f6) (w 0x1c6a219c0f50ab2 0x27ac7038ed11d66 0x3d41a08389159a 0x384c44d84330b32)) (q (w 0x311c67483090a4e 0x10ce44e8e8b109a 0x2e32426c2ab0529 0x155c44f491d8d92) (w 0x10a45b1855e988f 0x22ea5c6cb8d0b2e 0xe643b64ce98dba 0x216c22c88648edb))) (q (q (w 0xe245ab88489c0f 0x2bac24786dd01ea 0x1b743b648498a4e 0x10cc184891d1092) (w 0xc246748309188e 0x2b0c588863c9093 0x11645a585bf09ba 0x2144427884b0e1a)) (q (w 0x1f1c3c48c1f11de 0xe2449188050f26 0x103444e80f50aea 0x2bac24784c10abe) (w 0x149c36d891d0eda 0xc2421985e50d6a 0x261a206c8490aea 0x22a445285bf020a)))))))))) (q (q (q (q (q (q (w 0x15d41c481131142 0x10cc42486db123a 0xf8c30a484f8612 0x2b0c31e8b0504ba) (w 0x16fc3e3878909ba 0x248c40284591696 0xe2442c88a9114a 0x213c44d88a101ea)) (q (w 0xeec2f286b50a4e 0x103436d85cd123a 0x227418484331092 0x10ce393889e881b) (w 0xc2618486d90819 0xeb45c480231939 0x226a30ac597081b 0xe24293889f0b9e))) (q (q (w 0xc242c18e8b09b6 0x173e4878a9e8613 0x1c9e3f382dd15dd 0x210c42c8e0f1599) (w 0x212607a889b1146 0x228a427c6e30ac1 0x3d445588a50fe6 0x21ac2808f0c8fe7)) (q (w 0x140645c885311be 0x210c42c81350fed 0x140444d88a51146 0x320c0988c2c8a03) (w 0x55c64147f781ea 0x44438287f306ce 0x1c1442448518226 0x3a4455e48538a4e)))) (q (q (q (w 0x23be4e881f91bbe 0x23bc4378a050a01 0xb7400589d106ce 0x2144429810f022a) (w 0x149c184884f1112 0x320a280c5610b12 0x27ac1b3850d0262 0x3d43828acd0fe6)) (q (w 0x392400548518226 0xbfc56787e70d2e 0x12a4428885305ba 0x14042cc8aeb091e) (w 0xc2442788891a5e 0x15842c185890a4e 0x1fce1b387f28a03 0x226c08987050fee))) (q (q (w 0x15842c485010352 0x149c184884f1112 0x1fde2c485608a03 0x1ffe07a87ff1e21) (w 0x1fdc082810910a5 0x140618488890a02 0x2a7c53386711619 0x213e1f38acd1e5a)) (q (w 0x2c5a428c3091111 0x92c52648538982 0x10a420f810d0bfa 0x1ce414148ef8aca) (w 0x38f4665842d121f 0x8ac125800b003a 0x2bac25485fd1d52 0x21bc21584250dc6))))) (q (q (q (q (w 0x21444ef8a050fee 0x214c2b28429083e 0x140469785611d92 0x2144477858301ea) (w 0x15842808ec910a6 0x213a280c89d1a5e 0x273c186456581ea 0xf9c22e8e108fef)) (q (w 0x10b445188a51026 0x8ac600484f81ea 0x206c0f2880e90a7 0x2284798887691df) (w 0x140248ece3319c6 0x16a280c5610dc2 0x261e00585618136 0x44c44b8d1b1c11))) (q (q (w 0x1b7c4c3800b048a 0x223c1f38d1e912f 0x222c449886f1022 0xae45398adc930f) (w 0x1b7c1af887713ba 0x44444b89870226 0x140a44bc0f5021a 0x273e77784c70dbe)) (q (w 0x6f40df88971139 0x69c74983090a4e 0x1b8c0c081790306 0x3b1444741818a02) (w 0x225e44588571022 0x1fea55ec2d719d5 0x38c69947fb88b6 0x2c3648d8ba095df)))) (q (q (q (w 0x73c5868b79112d 0x246c60a4897834e 0x2c345bc8f34961b 0x225c0e282ab1a7e) (w 0x60c0d383090a4e 0x60428086e302f2 0xedc4f981da912f 0xd7c586823b05ae)) (q (w 0x225c4468b1186c2 0x1b7c0bc81830612 0xa6448748978a02 0x76a487c0f510de) (w 0x2e841208aa71ab6 0xd7c11582d7121e 0x73c665898706c2 0x69c1848527090a))) (q (q (w 0x140437181790306 0x12160c08a0510de 0x2bbc44d848f106d 0x714444835f05ba) (w 0x69c1848527090a 0x1b8c36f81790306 0x225c0c08a050a02 0x49c4e74485913a)) (q (w 0x1ce2242c4850dc6 0x15cc439473981ea 0x22e444c886b1622 0x60c0bc8181090a) (w 0x6062808309034e 0x353401f80770285 0x279c4c9843b0a16 0xf9c22d857f0f26)))))) (q (q (q (q (w 0x3d43fd407781ea 0x38944e6800a8287 0x1fee0a4810d090b 0x1de43180771019) (w 0xd7a41bc9311bc5 0x20da439c361157a 0x60442887fb0a4e 0x33fa44bc5010dc6)) (q (w 0x424005833f048a 0x7e408a8bad021e 0x1b7c42888971133 0x243e0fd8c48912f) (w 0x35c41a98cc50015 0x1cf40ed81ef18d6 0x267c586837706e6 0x273e155890f0dbe))) (q (q (w 0x225e2808851112e 0x1fec44b89cf19a1 0x1404371818110a2 0x149c3718986912f) (w 0x2cac5c08364930f 0xddc43b89dd14e6 0x6946418113020a 0x362a4e7c0f50292)) (q (w 0x3d449187930212 0x66c73e881c954f 0x20da4c6c0f5131a 0x273c502889f154e) (w 0x149c4c386e30dbe 0x225c0c085010612 0x261e4b587ce906f 0x273e0a48e251cde)))) (q (q (w 0x142c21d8b230af9 0x1c3c4f5877b0f26 0x2a9e07a87110e2a 0x21444e78a051d55) (w 0x225c2808181106e 0x154770483781ea 0x227255ec961179a 0x3c744094837906e)) (w 0x60444b8837139e 0x9cf8a02 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,390663100894647685971235939760735902752782),(1,17531416866987303042629638),(12,109962371203209),(21,2292107901804066561900119276527630),(56,74961887142613322434355294),(59,318530550611822324992321901941454901854236),(105,34456525915544701768908806),(109,8117414157133615882380),(111,954879131560116373),(122,95),(124,121508115734677),(125,87421443195014),(129,74962256289190918019096670),(133,62871558931738411075223692),(156,1751932692720738310),(161,29319845682389374684356625),(162,27202970889757340920266758),(171,102815008776326),(172,120407194820742),(178,837756402579759239),(180,981886983952629915),(181,123709286916303),(192,5111768931825728390109236733526177),(212,86871888822305),(216,594258977035104407958980255806),(219,1085496716705276043),(233,222104838832168),(240,13208413748962376736809),(241,309513421755069538678564274207),(244,8633913992243559088167),(254,1040455772629557383),(256,1035923583015133318),(260,72544219795188814967480401),(262,891425031574052344718489616454),(265,931039717331005828323848421448),(278,32340684347767820887670790),(281,9298275992726473170974),(283,32038452888361113923944458),(286,73448995856160252103032966),(294,8707921672960638042284),(297,9298240006267967193133),(301,623994324019910590635405590667),(304,128452353101016640017219596),(308,130304208887976),(314,138554573168781),(320,3468267135425726201894),(345,131953275027600),(346,1914089222441615402),(356,1008893188419747873),(357,1085468127255666827),(358,1040445325188653191),(371,8929061902373466046630),(376,986402128183541899),(378,102816753819818),(380,134702188298408),(383,76171477315281164759916679),(388,1094496220117319739),(402,299606879753503323454850826265),(403,2103172047373022330904),(404,4427475311459307946008),(412,136351858475181),(413,136351858475160),(414,120410080493651),(415,136351858401432),(421,1414163272303001642),(422,11585118260681968443421),(423,1414163272302936090),(424,8966104004910004715659),(449,623995531137845708197954027668),(450,34760565381074805980643366),(452,516155),(453,4868357726708106529163214493966366),(454,10551947470165694996494),(459,36573585112556085078188038),(467,1837511533753065478),(488,133606300934345),(492,435805674616520401644369838214),(500,27506161805062804009533446),(501,32039633624114613744893962),(502,67797402372312750923445173886997069834),(504,1058460275534569670),(515,8634062630277010899082),(518,1040455772226896046),(528,1135037413930393772),(534,131951059410991),(537,123155504037921),(563,1974396),(572,132505379938449),(573,586835264369383258416033947662),(575,11585037196439035723823),(578,788217906391629970),(579,1080981022584717456),(580,1080987069898670224),(581,12987016787981905813536),(588,4206235996809310306322),(591,1058442130840871051),(605,20605488388512722794067303033911885856),(629,4427619444241717592088),(639,123709622419609),(640,9298253509369731334300),(650,133055739748507),(651,66800641758581733673123996),(657,986403780672307293),(666,1837521980522823709),(668,2535566147130843135409465820684302),(671,37480131907821365445066780),(678,139103053766856),(688,61057211016663929829032075),(689,106389641527148872540094481),(690,601676642194003867164813680702),(691,109412029908202684592807978),(692,4612208489316584243260),(693,34760196392132542531362845),(694,29319845686886377241960474),(695,856689267197407851383156326406),(696,1121529362753642697),(697,43433863675935),(707,279805883901564223847603159054),(714,117581244339748101895807014),(727,128106460790951),(741,113652604392412726822567977),(742,139103053611165),(743,56221470560953651318898767),(744,3579091739248066953278),(745,8338468814851498491950),(752,70428415436174596618125454),(755,15101272268),(777,7707625169460437423097580949741640),(778,8966176092742357532846),(780,109415387251655096578826282),(785,1058458625931321514),(803,1085496716705521803),(810,114852565067372739238002739),(814,1878064824006098994),(818,136355885244595),(830,896306371543924372040243961903),(832,931043344219167655751412547668),(833,9335174031210079281335),(836,139104530112690),(842,9298262511619103187123),(843,9298276039463032750258),(856,131957033476281),(860,8855419053355559501905),(865,9150688574425945243852),(871,134706416558269),(874,9334894775043940892811),(875,28991799358),(883,213856219643910),(884,37783101309053563100954672),(885,1139513522008596634),(886,218254266155014),(887,213308745809960),(888,1823983689688825871),(889,224851335921670),(890,224853617901608),(891,4381309993554684600886126585700412),(892,3099395317538511470598),(893,3514655),(894,3547451),(895,17833685210871661313736710),(896,3350797),(898,102816552321087),(899,3514641),(900,3547409),(901,3547417),(902,12987052816778924777545),(903,3383583),(905,1292596872448065586),(907,86871888371745),(908,3547423),(909,86871619936289),(910,218256548134952),(911,220455571390504),(912,3187043),(913,3186987),(914,936862535571259531),(915,5111781311830436557243762615967918),(916,218258695880776),(917,309517654397566396361548759069),(919,3350827),(920,1824026575072108616),(921,3023151),(923,1135043461982617789),(924,2482238),(925,1906744597028558015456429025345550),(926,136355885326525),(928,14020088512500382261301),(929,76171477315286115515064503),(930,104580717454789894455574554),(931,2892087),(933,1058470171944280203),(934,1094477526070542490),(936,3547447),(937,9298276032309361516649),(938,114363102011527),(939,423371354281492506),(940,32644945066126123295170586),(941,4612122900030191558685),(942,13208332681418425950255),(943,3394610777814538125343),(944,557139818393957665187208216715),(945,1013397337668722827),(946,1090000867430719627),(947,11585118278274758623261),(948,12483764403),(949,224306009833544),(950,1008927827197239452),(951,9298212923639857995875),(952,1103511116020621519),(954,3023183),(957,3481935),(958,3514703),(960,7018308004812538888719964559761467),(961,932341340871843994),(962,1098999269653274772),(963,2842911),(964,3514715),(966,1085496717980950733),(968,63145794036037720617211347521329856569),(971,623995230714383416589069009102),(973,34155991763780352463994912),(974,986403780672577675),(976,36573880323514957748928556),(977,222109000056931),(979,3023207),(981,3449191),(982,932353984919879819),(986,3383659),(987,32644945066125572801159182),(988,3481963),(992,111610229284998),(993,37480832969660159670714408),(994,1053937981860438171),(997,986391133134340230),(998,3481969),(999,8633918497494601515146),(1000,71032730812578761746538634),(1002,3023159),(1003,3416435),(1004,3449203),(1005,3039585),(1007,1135036313881665675),(1009,1053958323832209555),(1011,1099011914909311159),(1012,127007486197902),(1014,37783101309054662612598832),(1015,109412398870107956041179215),(1017,9298240005715727712318),(1018,423371354281426970),(1019,93698650868113931621564471),(1021,842269348324434077),(1022,1085463728873414795),(1023,623994323983012554901719334972),(1024,28186492990),(1025,28454928446),(1026,28723363902),(1027,133605831188693),(1028,1008893188151312417),(1034,1080977169931051089),(1042,85771571437601),(1044,9150404803109803728950),(1045,138548934877277),(1049,37783101309053563839307835),(1050,9150621011629736509529),(1051,5111768931825728390109236733526048),(1052,343045836853380262709939699123293732331582),(1053,1085481321395208337),(1060,70729761217668684261843006),(1062,1085463728604979342),(1063,594281946330502151987611951146),(1064,1094496220117319866),(1065,1094477524124196907),(1078,6715398548333900587023),(1080,8264925050529462878257),(1081,8965964399368870363290),(1099,5111768931825728390109236733526191),(1100,9150679562275532497071),(1140,133605361385670),(1141,95665095319569),(1142,95667176218673),(1143,8486322008206566809616),(1144,14832836817),(1145,1139545412208287850),(1146,113813011112078),(1147,10268852362),(1148,299616551934922590019721297952),(1149,10603716663),(1150,1058460275534078091),(1151,133605831123122),(1152,9150621011627119288416),(1153,9150666047626010296409),(1154,6420237140058287759494),(1155,12617998483),(1156,1058459725644046478),(1157,3449209),(1158,1094503917638443206),(1159,1040428282691068039),(1160,1062978718232862859),(1161,14564294809),(1162,1085496714557874315),(1163,13872496542763753201752),(1164,2892063),(1165,846779546028187787),(1166,8486430115495793778730),(1167,3468397747512306565151),(1168,423372451981025294),(1169,27716730942),(1170,36574286196931022201487422),(1171,3088695),(1172,8966176068551625236614),(1173,37782510941179012079419423),(1174,3579091739248066805792),(1175,3579091737048506679328),(1176,12215107647),(1177,8855473062466563088465),(1178,8855148803293056737310),(1179,3099395317540793450536),(1180,9150620989088540139614),(1181,3481959),(1182,9150675063626660593871),(1183,129755929460842),(1184,1058466873409683663),(1185,8929264587446643253417),(1186,133605428519114),(1187,13960339591),(1188,977397681265098894),(1189,96218408665131),(1190,37783101309060161110409278),(1191,36574175471425634928410672),(1192,936862534161784971),(1193,116562259992721),(1194,71334740879533037279838348),(1195,133605830647955),(1196,111526358554691710335696904),(1197,1058448728514674830),(1198,91277699689437103546294314),(1199,11142315338119512449038),(1200,1094478076094898346),(1201,10588710347877613125646),(1202,87971601735822),(1203,1044962120431952007),(1204,106389641527148872540037137),(1205,1094477525801844870),(1206,981898531575742554),(1207,4237642543515028428393852329292736487647207468),(1208,1085484072322023622),(1209,10551974489564368805902),(1210,279798327893830694183488397329),(1211,88521223381088),(1212,121504357154906),(1213,28411527860064937077628942),(1214,1044962122311065775),(1215,1843312),(1216,103912170799132),(1217,8560329705972183711912),(1218,120960977617043),(1219,73450877460084016599351430),(1220,3514721),(1221,3449143),(1222,318528223509544070314848703213915903049742),(1223,990912328102027398),(1224,120407060603014),(1225,3383643),(1226,2892123),(1227,3416379),(1228,2580767),(1229,707150362641645626),(1230,842259452384133254),(1231,102814874558598),(1232,8855491084563197567006),(1233,1013431426891784399),(1234,127007553347786),(1235,1013431426086068363),(1236,1139531116141191322),(1237,3481903),(1238,1396217593471623206),(1239,1094498968963555482),(1240,121510196502728),(1241,1058466322915647686),(1242,777500098112323837167787278395),(1243,1292567181607190566),(1244,8154384215269987958920),(1245,8043721780623295242378),(1246,3800452647788931833870),(1247,3547439),(1248,96218878451851),(1249,3416445),(1250,932333094467510411),(1251,932347937941610635),(1252,932341891634380959),(1253,213310893555784),(1254,788217906391629963),(1255,343045006045318078232779713094014198866017),(1256,103366643826827),(1257,3579091739247529934880),(1258,842269349062525062),(1259,932332543839166598),(1260,8670811988390934077609),(1261,87420973473870),(1262,12215238719),(1263,1062978718233223343),(1264,2213875031463086571546),(1265,1139547611231699122),(1266,1094504467595583658),(1267,3383631),(1268,2892111),(1269,3416411),(1270,1094503917571162290),(1271,108203104070562660382826534),(1272,2744607),(1273,1085494517078286505),(1274,120410617782426),(1275,62871780463815627174445190),(1276,8634116677870720508108),(1277,1130526),(1278,990912328639307915),(1279,1044962120432017583),(1280,1040432130981970062),(1281,15100354663),(1282,11678236735),(1283,13208413754460270542886),(1284,8633787858466026315806),(1285,8929278060856559296542),(1286,8634085096041432768608),(1287,66196252509633430609363084),(1288,8265123215508995563547),(1289,842269899086766219),(1290,932347939015483531),(1291,8634058125577939419334),(1292,1135030266030686301),(1293,129206173802669),(1294,1135039063399211180),(1295,1080987070167130256),(1296,1040445877024571527),(1297,2535581007247460636867288379924506),(1298,6494024117452704669832),(1299,8486484158686758821927),(1300,3121515),(1301,120410684883144),(1302,12282118282),(1303,10671440006),(1304,1302666),(1305,113812742193233),(1306,1499274),(1307,1918659564040838266886),(1308,91277847263391892178780174),(1309,13651153631026661179442),(1310,571996609764109550678333390903),(1311,8633913992245169733770),(1312,1396207697866981431),(1313,132505379938511),(1314,990912328638742662),(1315,56825306493165181198278796),(1316,129207784136843),(1317,1058466322848465038),(1318,10671505546),(1319,129207784038539),(1320,111225640025575111036100625),(1321,1139543212648317098),(1322,1139531116342493384),(1323,770203507882147986),(1324,120410080764051),(1325,7969930299079226622057),(1326,120960977428627),(1327,103915594293390),(1328,96218677321870),(1329,123709890977992),(1330,109411771653779054783848495),(1331,3416427),(1332,1085481323139809415),(1333,71031291808897980798419078),(1334,3948026603128125538351),(1335,37783101309046414865981457),(1336,14020088508102268911676),(1337,136349642858551),(1338,1843320),(1339,73148646198791157179727910),(1340,85770296074299),(1341,133605361270938),(1342,116008879734918),(1343,13577366650333239574576),(1344,1094498968359362743),(1345,124807925784691),(1346,114363102093451),(1347,116562125750471),(1348,132505044336841),(1349,123703447691379),(1350,76171182126839191989092411),(1351,1058469622188753101),(1352,12282052742),(1353,121510599155912),(1354,1080963428250878096),(1355,128658296430691),(1356,1013431422864801934),(1357,37783396492988639521259576),(1358,3468402267056396288026),(1359,3948017612972844769342),(1360,4612122917624525439038),(1361,127007620407462),(1362,8634067138824709456076),(1363,47688366783666849503730564545430831118),(1364,7505387856700126030729720984199195),(1365,13356005721448725102666),(1366,62871485144761566481203340),(1367,1288079525166710815),(1368,8523206506205483950226),(1369,1085487920612253835),(1370,29319698112933787565547546),(1371,10551960980964577107997),(1372,515043509127709532471063355532),(1373,12765709902292852490266),(1374,8965964399369407144070),(1375,8670956116774760267930),(1376,13577312604388663763017),(1377,13577312604388730871887),(1378,61057026490673648194666635),(1379,8966176068551893532811),(1380,12987052816778052313120),(1381,8633490607695070879806),(1382,27918057534),(1383,5111781311830436381587432015020166),(1384,4612122917624927993888),(1385,4612208495364099768382),(1386,1855551773738893372),(1387,56221766037669437796352171),(1388,423370803921633306),(1389,1058459725509836934),(1390,423372453591834674),(1391,8117553768722198642827),(1392,14497235079),(1393,114363102478471),(1394,113813011087495),(1395,119857237205085),(1396,1950092727203282982),(1397,1035946675645563080),(1398,14093590599),(1399,7969939295831846011032),(1400,73450729886136926427529384),(1401,13208413754460270772294),(1402,1040455771153162409),(1403,1121523315976364201),(1404,1121529913046130869),(1405,1040455772629491847),(1406,129758144053323),(1407,7674566194725924208775),(1408,1080992019110232231),(1409,1121529911972389045),(1410,12765561280205473407007),(1411,9150593988387067723935),(1412,74961665912330613857763511),(1413,12765845008632473411666),(1414,73449180359629785277874310),(1415,9298276039463033012434),(1417,846779545021571229),(1418,73752592536779443454320793),(1420,8707921672962785788108),(1421,8670983144970466771151),(1422,12013617286),(1423,127008090243279),(1424,6936818045462168944774),(1426,104576695564619044209549341),(1427,1292663392767180848),(1428,66498742218954119836795020),(1430,8458366497383650343857979038072858),(1431,127558852591655),(1432,1139531116342124698),(1433,37782510941179011878092831),(1434,423372451981025306),(1435,7707895048851962056212470370631696),(1436,9298240006267967611082),(1437,76171292834334579537576138),(1438,76171182131347190535807180),(1439,792729753094414482),(1440,37783101318056363772248104),(1441,614091710621456779331247661210),(1442,111225787599529900205940815),(1443,12765709898993713274909),(1444,544757697290793403921059741836),(1445,4169401060405654708286),(1446,1666456664415027250),(1447,1022603758613384357447966777418),(1448,1139544310682984601),(1449,114852565094406983399596124),(1450,14496194631),(1452,1089990971088339142),(1453,1094507216374653129),(1454,136904701657289),(1455,76171477315286115515269330),(1456,1094504467595583690),(1457,139104530219221),(1458,133605831155925),(1459,127558852616358),(1460,1139544311555612853),(1461,12322848430735546228806),(1462,130305953980587),(1463,14161100934),(1464,6775141880085588885621298107613254),(1465,842270998598467723),(1466,61147003124512628533347499552801423432),(1467,1630361895557636173),(1469,1040450275407184076),(1470,93469629595694),(1471,309520072249205632218914324512),(1473,133605830877331),(1474,1094503916765421707),(1475,9799065738),(1476,127008761258150),(1477,986391685037965469),(1478,5132051339615880619121600573849756),(1479,73146911988722182323912850),(1480,8929066404872709161106),(1481,747786514375139103323181146126),(1482,1396214294936748087),(1483,8965959886421984624774),(1484,1139544311555645621),(1485,127558852329543),(1486,1058449279075721355),(1487,10268786822),(1488,1253514),(1489,13577366650333038387277),(1490,15348200029416728420384),(1491,8855491120847081283680),(1492,1089998118048170185),(1493,1094478076094898315),(1494,1094477526137757862),(1495,2170450587824128617940609004707854),(1496,121510733349021),(1497,16711885004),(1498,71032730754029767500349595),(1499,990912328638898323),(1500,8929070911221921120426),(1501,17531343052985563827470346),(1502,4280162592940142247998),(1503,911193692718559914615343013959),(1504,616567892894588971334980010152),(1505,842273747645841542),(1506,8265069165717538734161),(1507,1094498968963309715),(1508,130306826453197),(1509,986403230916870298),(1511,1121529911972421813),(1512,106390785351392678063595552),(1513,127558852821199),(1514,1058466323519676623),(1515,71032730817082911062605962),(1516,74054823978158554413744268),(1517,1058459725174284427),(1518,932325396946477190),(1519,113809252556943),(1520,127008090226895),(1521,8966135536155247419546),(1522,986399382491603098),(1523,12322934001327489499150),(1524,76473708738656327737770163),(1525,14020088512500852293692),(1526,7261360160768925166130698052501575),(1527,1121530463204827320),(1528,114363101986891),(1529,7707625170669437038695704552898632),(1530,1950108670390173727),(1531,1058460275534053515),(1532,136905506963669),(1533,1094495119531794579),(1534,914318695957930123),(1535,932353985255563403),(1536,1094477525197996179),(1537,1040445326933483655),(1538,1094495670428213395),(1539,1089990971155439762),(1540,1040450275071049862),(1541,9150666051479267909830),(1542,100067437764751),(1543,130306356682952),(1544,8634067138824709456011),(1545,13577348635934461657136),(1547,995415928669298886),(1548,118761350357193),(1549,309519165923789313519502458912),(1550,37783396502006285545832488),(1552,74962367014719950362837190),(1553,14161338506),(1554,68613440138143526198296711),(1555,990912328505090187),(1556,8117553796213143863435),(1557,1058448728716075162),(1559,1094503917571096746),(1560,14020088505352482938909),(1561,1058448728715903115),(1562,936862535503962251),(1563,851283145454321821),(1564,103916399558813),(1565,1842004685268148230),(1566,1824007878944710662),(1567,123709890822301),(1568,851283146058317978),(1569,102816485294234),(1570,1139531114798727325),(1573,1085463728873414798),(1574,1058449279075868826),(1575,1094503917571219669),(1576,13872514559911175979096),(1577,932356186829086859),(1578,8486322025257252274310),(1579,71032878224384719387189382),(1580,896312544523829383),(1581,120960977551507),(1582,1044962122311000233),(1583,70730204160228680669446282),(1584,240188780772735502628699062304),(1585,1058470170803527855),(1586,1094478076094660755),(1587,1049465169229701263),(1588,1121529913046163637),(1589,1040428282691272873),(1590,103366643761299),(1591,708177872841365309530366246959),(1592,85221950218374),(1593,10403045510),(1594,7674777890848593273003),(1595,1896072624640639014),(1596,8080651300866537078923),(1597,113811198722191),(1598,1121523865061097589),(1599,986402131471908998),(1600,118760544723082),(1601,846779545021571226),(1602,133606300934298),(1603,15975159617400802197518),(1604,1135011021960085660),(1605,1135011021960126620),(1606,986402131404865678),(1607,8966135548799832473746),(1608,8633913992245169840270),(1609,14020088509751536091181),(1610,133605831172274),(1611,8966135553747634798738),(1612,8929066404873044705419),(1613,1080994218401956011),(1614,8523413684433464967302),(1615,1040445877024710791),(1616,9298226489421435928732),(1617,1135039063399309484),(1618,127008761307302),(1619,986376289995858059),(1620,8966158071747785162956),(1621,8523413689381267292294),(1622,8855274904080005603375),(1623,72543814313632103021019278),(1624,11437499272096421175334),(1625,127558852665510),(1626,547230554390646771201988477067),(1627,76171182131347190535766170),(1628,76171182131347188388020378),(1629,127008760782983),(1630,1139531115805253786),(1631,127008760971399),(1632,113808983597131),(1633,8486511180284925698087),(1635,11585118260682304167978),(1636,129207784546474),(1637,927828394320977935),(1638,13577312602188029493265),(1639,623996742166819330510323900585),(1640,123155906691105),(1641,134156727894235),(1642,8264843959344266731547),(1643,106390084249006641569333277),(1644,1085496717980573866),(1645,23575750664013640577925126),(1646,113257281757265),(1647,13577731441903123890273),(1648,1121530461661241528),(1649,113260301246479),(1650,17531121683048928624328710),(1651,1058449279075877039),(1654,8892118868581959295122),(1655,9298276030114432434290),(1656,96217938935951),(1657,96768433111086),(1658,100616522227758),(1659,1094503917571063974),(1660,1094503917638443174),(1661,1013430326843285711),(1662,101716571013289),(1663,842274846889312426),(1664,1589827849979445286),(1665,6899915548466227757198),(1666,76473487157030168680571050),(1667,1139539913509134509),(1668,1139539913509036205),(1669,842269349196808334),(1670,1121523314097201318),(1671,1135026963334570077),(1672,824254950485901447),(1673,13651540942794041221170),(1674,1085468127255675049),(1675,2039932),(1676,299615645461932319828600889361),(1677,12483739711),(1678,8265123232005697019962),(1680,76171182140359338062487722),(1681,12322906976431257542726),(1682,12550660251),(1683,8634062628074497925258),(1684,136901614297260),(1685,1094495116310208651),(1686,8486321992267675230262),(1687,1135028616763613340),(1688,1116992773347065906),(1689,7969939295830436675730),(1690,932356183070220359),(1691,1040455770549117063),(1692,792729753027223687),(1693,96217066512527),(1694,123709286916241),(1695,11812593799),(1696,1085466478122492072),(1697,132503232192687),(1698,1058466873409249419),(1699,129758144512139),(1700,13577348635934797389872),(1701,7490215850328657715346),(1702,12765628834750780792858),(1703,990912328639144093),(1704,599232500292505204447992463560),(1705,13355929156955920621615),(1706,9298140884736309698590),(1707,1094503917571219657),(1708,1121523315976298665),(1710,614090803558139179633424580776),(1711,5030631863957386563715866889134251),(1712,1058448728715903022),(1713,8671010170416454492330),(1714,8892398125847945208020),(1715,623996742166846378499186073800),(1716,8043694749126906568850),(1717,1058466322915647630),(1718,1013423729169260689),(1719,5829855740962542395422),(1720,96768768655499),(1721,128104850071694),(1722,1085481321395085451),(1723,86441664338046867269173273),(1724,846779546028163206),(1725,9298167934925336166493),(1726,918845935957803149),(1727,1058460825156141226),(1728,123709890978009),(1729,65288783476248604570755208),(1730,1058466322848006215),(1731,13208386729564038815782),(1732,1058466322848104590),(1734,1974368),(1735,96768767614991),(1736,100617059295375),(1737,13356577678601401155626),(1738,85768416796697),(1739,792729752087707787),(1740,9150666051479267508390),(1741,720663362090942603),(1742,788217906391654539),(1743,1058472370967634059),(1744,932341339932188806),(1745,9298240006267967209642),(1746,1062942976655351883),(1747,8634098664021563957402),(1748,918831641232777354),(1749,13355924648408021327914),(1750,981871590655615114),(1751,128103306305670),(1752,11437229051170372501535),(1753,123709890961565),(1754,73450729886136926427553966),(1755,842273747646120104),(1756,1135041812513841332),(1757,9150404784419448447030),(1758,1013430327245922507),(1759,65893947393870761792094364),(1760,13872496542763753201720),(1761,133605361385607),(1762,990912328102273181),(1763,1058466323049701515),(1764,76171182131344440615600298),(1765,8929246549407895470222),(1766,6899906535768945041562),(1767,6899906541816393212043),(1768,8670811983992216232071),(1769,856725842479575808657630912538),(1770,69520134529876093897367686),(1771,136899801874462),(1772,111225787599529898527817745),(1773,139100906021032),(1774,1053969871388590215),(1776,118761350373577),(1778,1878064824006230066),(1779,1058470169125691562),(1780,9298240006267967250602),(1781,8855148803289835233310),(1782,120410617364555),(1783,1040432681274720431),(1784,114363102224523),(1785,37783396492988639789695036),(1786,123155906789409),(1787,13208413754460270772262),(1788,8080516174183870578843),(1789,1396179110363332663),(1790,1139513522210095258),(1791,133605361016971),(1792,846779546028318867),(1793,8486430115490425069607),(1794,981870484633411611),(1795,8855364983771751915550),(1797,711654509138894875),(1798,6862891406993494630427),(1802,38219077798235187768618725565786349600),(1803,133605361328329),(1804,34155733486838173420224543),(1805,28454928443),(1806,86441664356074460052430873),(1807,9298253512116429856951),(1808,1121529911972405426),(1809,129205167054983),(1811,9298240006266356580493),(1812,134156727246986),(1813,1121498024188821643),(1814,2914801762269296590879),(1815,10588994098295986184221),(1816,41875225666782005104206695762565955729),(1818,102816485187731),(1819,1099011915513651410),(1820,1080965627274182828),(1821,109412398870107956040917039),(1822,594274089419844137426158207116),(1823,1099011913835569335),(1824,309519165923775795572653817873),(1825,8744693534779314937998),(1826,6936696433977169379421),(1827,792729753027199111),(1829,1837537373954220104),(1830,1058470171273437386),(1831,9298276039463033053394),(1832,1085494518957334697),(1833,534824252704771123529059483680),(1834,74962256293718159898493070),(1835,1842038771873669164),(1836,1013413282802032797),(1837,846779546229514387),(1838,111225787617547597250011184),(1839,1094495670428459155),(1840,788217906391629969),(1841,1058470169058599051),(1842,1914089222441812010),(1843,106390084321065885076029457),(1844,932341891634380939),(1845,136351656902713),(1846,1058466873409659027),(1847,87421711687819),(1848,1058470170803527819),(1849,1058466322915647623),(1850,856730678146176996341057290266),(1851,299598718729367594470465421318),(1852,1013430326238879898),(1853,37783101309056862575353898),(1855,63145347823023719496319548222385512474),(1856,1288082823701585949),(1857,29319919523412165397839901),(1858,11437526291494759424041),(1859,9298194897145512566875),(1860,8670987648569691422859),(1862,129206173704365),(1863,1040432681274704047),(1864,103916131229862),(1865,1053963823470985419),(1866,27716730939),(1867,8929061902373466005673),(1868,1058443230822129803),(1869,9298140851200600817696),(1870,932341891634348167),(1871,96768164479022),(1872,3288653839),(1873,932341341543014539),(1874,14020088509750865256508),(1875,1058448728514478119),(1877,7600842271571225067552),(1878,932341341542989959),(1879,9298262516566905512115),(1880,3468343704314966171665),(1882,788225053955334286),(1883,842269349196734606),(1884,86441664446150301964304415),(1885,824254950418817166),(1886,1062978719373934731),(1887,113259361722383),(1888,9298140877039728304144),(1889,8043492070650799079567),(1891,2170445636063934506370168323809294),(1893,36574175471425635465281592),(1894,8633724794875492786192),(1895,69291121041790809157195973726378098714),(1897,12765561280206010277919),(1898,981886983952621703),(1899,66498483964537087903039633),(1900,321263112565330333312722423503567937839244),(1901,66498779112442267255906444),(1902,66196547657538609962229900),(1903,12013789322),(1904,842259452384067718),(1905,62870046285209169762017416),(1906,4243174508307478405146),(1907,8855491110951476633678),(1908,7674566190327541407759),(1909,9298212975316300472413),(1910,5111711970866114490478215791067284),(1911,1135030266232520905),(1912,98967926169768),(1913,108203104088588605979025455),(1914,931005871798913197877985361976),(1915,931005871798895159290219675704),(1916,7600896314764337471503),(1917,91281500151065700165042214),(1919,15975362285431414972430),(1920,83569393541151),(1921,1139514621117661341),(1922,7140022271288023457882377219178528),(1923,9298275991627162722397),(1924,1302552),(1925,8966158046450628026443),(1927,9298240005716868702286),(1928,940910601039015841510602686524),(1929,465519862336850895076083253388),(1930,34155733495850322625019936),(1931,6899884019420209848474),(1932,66800715464475091397607563),(1933,9298140900131283918875),(1935,5801308944721869864794707848331295),(1936,9150593986187239162008),(1937,8117553796212875042955),(1938,74962256302714915336290446),(1939,1040450825162973326),(1940,111225787635561995961163824),(1941,86446239585475346231984159),(1942,37783212016547850399481918),(1943,1040455771018895529),(1944,3800308532600788828174),(1945,76171182140358783877128334),(1948,41875712504037242514240564064210632764),(1950,8965680620359905665053),(1953,9298240006266692165771),(1954,114852565058373787260248124),(1956,136351656960057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563858,get4 s2563858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48c75283671c61 0x126426c84af0cf6 0x4c406a84510742 0x3534386843b087e) (w 0x270c3c9877b091e 0x248c4018a9f13d6 0x228c67183e7159a 0x334438d88ab1152)) (q (w 0x27744378d8d139e 0x222444d86530a4e 0x225c41b83090dc6 0x126607a85010302) (w 0x87466882231449 0xd940ed8113199e 0x5fc1b983770f9e 0x126416e8115157a))) (q (q (w 0x1b8c41b81811112 0x22741848501112e 0xaa472341818dbe 0x60c58688730142) (w 0x2672050c1490ff6 0x2b2a24ccb4305fe 0x126444d867b9262 0xc2429388890142)) (q (w 0x2c3c254848f0a02 0x2860c08599100e 0x126644585cf1125 0x1c9c4ee8acb1135) (w 0x2c3c24780a10932 0x166440383090a4e 0x28644e86df0302 0x154c2aa8db316f5)))) (q (q (q (w 0xd7c4f58b0a8303 0x3d43ff8367159a 0x12160a484848933 0x149c3338acb0931) (w 0x30e448d4499891e 0xeb45c48c8103de 0x2dec24c8583187e 0x22642c485830e0a)) (q (w 0x12622e7c5550aa6 0x213c788449993ba 0x332c14187351386 0x38e41118a25085a) (w 0xd940ed822b199e 0xdcc1bb818310de 0x2af4502815106ce 0x126408a8113146a))) (q (q (w 0x173c29381810cce 0x173c2068c3e8303 0x1cf455e42238302 0x60411181150fce) (w 0x246c7708b0c8303 0x10362b288a48447 0x1b9224cc8ab1146 0x140405088890302)) (q (w 0x116446d41818612 0x12140c182228acb 0x29c2242c10d0222 0x232446587ef1452) (w 0x2a9c0ce45cf91a2 0xa540058073019e 0x50c40f82a71426 0x194c72980f510ca))))) (q (q (q (q (w 0x19c468186b2819f 0x270c0ce8ea500e6 0x122c3cf87950e32 0xf9c46f886311b6) (w 0x4ba067c0f5019e 0x334438d83350066 0x60c0ed85cf019e 0x16ac1b3818506ee)) (q (w 0x2b8426c82230b62 0x163c3708527179e 0xc140ed40cf890a 0x5ec11d86af0bb6) (w 0xd7c1ae83b712ce 0x5ee33086670446 0x2ac42ed8ddd0015 0xddc1b281db048a))) (q (q (w 0x199c0bd817f06e6 0x24c4067417b8952 0x22240bd84851136 0x12161db8966819f) (w 0x45c2b0c1490ac1 0x1214111800b06a6 0x1ab4215866d05c2 0x33c27e8bb30d52)) (q (w 0x2eb2067c88902f6 0x33c71f81f90d56 0x17b2067c88902f6 0x5ee45c88b31dce) (w 0x3432357c98d00ed 0x7ec2dd472783de 0x35640ed47fb876e 0x31a43fd822306ee)))) (q (q (q (w 0x3a4c1848889019e 0x33e28081810142 0xd741b0815112d5 0x34cc737884e906f) (w 0x274433186b3066a 0x2f3c0ed8907049e 0xcd611589dd10de 0x9044b58e5b0015)) (q (w 0x2b8455e8837066a 0x222426c85ab1136 0xc240508501019e 0x36ac45143358302) (w 0x227c2be87930f6a 0xd84789822b034e 0x136c2c7800b02a2 0x534632483781ea))) (q (q (w 0xf9c2b24837906e 0x159607a843f087a 0x1b8429388371135 0x2ecc21584fd179e) (w 0x332c357889e906f 0x4c40bc80c519a2 0x2192357c16f0a4e 0x225e43588630fde)) (q (w 0x1e4c38c87b51d72 0x69c44f857d0f3e 0x21bc44d86af1e26 0x744ee8111002e) (w 0x10ac41b8007022a 0x136c27e8bb311e2 0x163c4448bcf066a 0x14040c086e1019e)))))) (q (q (q (q (q (w 0x3d429383090142 0x1abe4cf835e866b 0x1c640cd807710bd 0x3143c58cd11996) (w 0x149c09881790a1a 0x226c1af80f502de 0x21bc088801d002e 0x2e9c468417993ba)) (q (w 0x1abc08a8178906f 0x199c2ae84250856 0x222419a848f0982 0x14040c086e1019e) (w 0x1bdc45241798612 0x173c19ac8ab1146 0x1abe293889b0b1e 0xb7469481f30631))) (q (q (w 0x39bc40a85d08def 0x174607a810d0016 0x19c46d58b7f11bd 0x1ed41b2866d0456) (w 0x226607a857d0f26 0xd9c44c82e1022d 0x31841f388a29133 0x174438d8899091e)) (q (w 0x226c2e780f50b1e 0xd9c35784db09fa 0x76c37b89dd02fe 0x22240bc837706e6) (w 0x28428086e10b1e 0x33c0c085270612 0xedc0fa85b88b9f 0xddc0ed85db0b9e)))) (q (q (q (w 0xc24444817906e6 0x2af20bcc5010302 0x8ac42745cf822a 0x320c0df83610ba3) (w 0x1da357c86f0292 0x26e42168cd11c5a 0x16d40ee82150432 0x14412081db0bb6)) (q (w 0x267c1af836112d6 0x31a4370816f0a4e 0x222444d86af113e 0x1de4ee886f0dc2) (w 0xedc0b7cc810b75 0x22242e78077000a 0xd9c19a889e80ef 0x149c370889b00ee))) (q (q (w 0x3d475c886480ef 0x173e0d8889e866b 0x2af426d89dd1136 0x277444d86af09fa) (w 0x4442e746af957a 0x1abc08a89dd1136 0x13f426d86e10a4e 0x270c35f88aa8b9f)) (q (w 0x16dc0ee82850e6a 0x19a421685db0ce2 0x13542698e6f03b6 0x31a40d2898700e6) (w 0x29c445146af90de 0x1c644e188ab066a 0x1c6c2be879f0f2a 0x277443786af113e))))) (q (q (q (q (w 0x3d444d84fd09b6 0x1abe2698a80866b 0x76c2ed81f50b6d 0x60c3578335076e) (w 0x173c1b3817f06ee 0x15744448c6900ee 0x1b840678179100e 0x140418485270302)) (q (w 0x50a03bc89d0142 0x24c424c40cf8366 0x88c17f889b1cb2 0x1dc2cc88890a4e) (w 0x50e18485010142 0x1afc46e8c1d11b5 0x2a7c1dd82070d82 0x20e461f81db1386))) (q (q (w 0x1f9c3828acd0ffe 0xdcc1bb81830e7a 0x2c3c247852706ce 0x5e607a8599100e) (w 0x50c50284991135 0x22240bc8e590a4e 0x140418480a100ee 0x50c05086e48287)) (q (w 0x2d5421f4143913a 0x5e607a83e7153e 0x15820c0c6e10285 0x7d60888a2f048a) (w 0x232217fc9310819 0x2d2c46841b18362 0x13f40d882ff11ca 0x19ea0d8c93109b6)))) (q (q (q (w 0x7d40d88aeb091e 0x226c2158eef1d26 0x6042cc88070aba 0x1dc0a183091112) (w 0x6c629385010142 0x2bac0fac48f1595 0x1aa40fa866885ff 0x6c44ee859905fe)) (q (w 0x3bbc0a185271136 0xd920a1c0770302 0x45455e817f13aa 0x174444d41b185ba) (w 0x5440c180cd06ca 0x36d40058abd0402 0xb7470f8115175a 0x2e0c0d88a0510de))) (q (q (w 0x22240a181130b32 0x109418485010142 0x201c0c0855d0856 0x1de44e80770b32) (w 0x28626084c715d5 0x52408889cd172d 0x2b8433387d08287 0x91c111891b06ba)) (q (w 0x2bbc01b812e8303 0x76c67f81b10cce 0xddc65c8c0106ca 0x6040bf8373030a) (w 0x179c1cf85890286 0x14042a985550dc6 0x277a01bc077048e 0x15720a1c429083e))))))) (q (q (q (q (q (q (w 0x3bbc3cb81430142 0xde4288077006e 0x5fe2cb86151acd 0x21dc5398a570fed) (w 0x5260a48105021a 0x2ce465c81510809 0x8ac0f285a50b1e 0x247445088771406)) (q (w 0x262c3d585890292 0x5fc2aa88511002 0x21bc28080770dc6 0x52607a803713ba) (w 0x43c08a899f159d 0x1dc28081490e86 0x44448e414990a2 0x5fe57584a90016))) (q (q (w 0x5fc28181051239 0x17f4115824b0142 0x2842ae8429083e 0xdc4378eef10a2) (w 0xde03b81490f2e 0x28d20c2cccb0505 0x107c2fe81b18496 0x3bbc050855d0852)) (q (w 0x52401b80770f2e 0x526370803790a2 0x149c4528b4b113d 0x21ba0fac4db13ba) (w 0x5fe125822b02fe 0x17f40bf81f51135 0xdc42881430dbe 0x2842ae841f0852)))) (q (q (q (w 0x52477780770f2e 0x17f40d88850806f 0x2842ae8429083e 0x1dc0a487971dde) (w 0x1de36e8037806e 0x5e20a4c0a10abd 0x228a0bcc8030ef6 0x2e520bfc8431d8e)) (q (w 0x123c36b866f0ea2 0x6c607a8527153e 0x3c220fac6db006d 0x22945a5820189ce) (w 0x226c29388a9113e 0x22720fac1f500ee 0x7d629381f51092 0x122c3c98b07169d))) (q (q (w 0x1b6c44d88a507ce 0x69c498889f0a4e 0x7d4451889d0e0a 0x214401b80770eda) (w 0xdc36e8b8c83eb 0x117403e858685ff 0xc264528813085a 0x1ebc4df8a311df5)) (q (w 0x22940f285bf0b4a 0x163c45088a910ee 0x17dc437822b0496 0x157c20f81430bfa) (w 0xdc36d86c90142 0x1db40fa82ff10a2 0x50c0a4433580ee 0x1dc3b6833513ba))))) (q (q (q (q (w 0x1de42881f505fe 0x123c49684db16f5 0x3d444d88a3153e 0x355c0c086148287) (w 0x3aaa0a1c89d0286 0x29cc08281070446 0x226c2cc88a30362 0x10144ef414981ea)) (q (w 0xdec2ad891b0d92 0x16fc2c78d008303 0x1b244528b190916 0x60443781e50db6) (w 0x149c0a188a10292 0x21441bd85590ab6 0x21dc454889b113a 0x1dc2e68557113e))) (q (q (w 0x3d40bc4143806e 0x5245ce88a28293 0x3fc437800b19c6 0x1c6c27d81070446) (w 0x17340a181a71626 0x149c44e889b113e 0x1dc2ab885106f6 0x4441114143806e)) (q (w 0xdec0a189dd1262 0x1de428803700ee 0x1da0a1c0f51539 0x28b203bc0370db2) (w 0x1b144e88e3f0952 0xdc42882dd0d9a 0x40c44f403780ee 0x354203bc0f5022a)))) (q (q (q (w 0x52601b8aeb0142 0x5e661f8db31751 0x6620c0c0f511f1 0x3d40ce419981ea) (w 0x6c607a8580833b 0x66a0fac0f50af9 0x3d40cb419b81ea 0x67e07a819e832f)) (q (w 0x143a17fc0f512d1 0x3d4286433581ea 0x10a607a850a881b 0x15ea215c0f50afd) (w 0x3d4288449981ea 0x10ee07a843a898f 0x10e221ec0f50879 0x3d421f443981ea))) (q (q (w 0x140607a8920887f 0x24b2281c0f512f5 0x3d42b1450b81ea 0x143e07a8a9a8a1b) (w 0x2b72288c0f5156d 0x3d4491455781ea 0x156e07a86d68ab3 0x2b322aec0f51001)) (q (w 0x3d4402455f81ea 0x158e07a88028ac3 0x2b622bdc0f516e1 0x3d459a457d81ea) (w 0x160607a8b6a8aff 0x3a522c3c0f50e55 0x3d449745b781ea 0x174607a894c8b9f)))))) (q (q (q (q (q (w 0x2ef21c2c0f50709 0x3d468c461581ea 0x1abe07a89d28cf7 0x35da364c0f51249) (w 0x3d439d46d781ea 0x1cae07a8ad28def 0x37ca39ac0f51c29 0x3d43ab473b81ea)) (q (w 0x1d0e07a8e1c8e7b 0x386a3abc0f51c81 0x3d473d476d81ea 0x1ebe07a8e7e8f2f) (w 0x1fb23f3c0f514d9 0x3d459647ed81ea 0x78e07a81e28fef 0xa023ffc0f51d05))) (q (q (w 0x3d44de428181ea 0x200e07a8eaa9003 0x3ac23fac0f50fe9 0x3d4782480581ea) (w 0x212607a8ee49073 0x3b2a25dc0f50975 0x3d4796484f81ea 0x226607a8bae90a3)) (q (w 0x3caa47cc0f51e71 0x3d478f491b81ea 0x248e07a8cd69243 0x29da038c0f500e1) (w 0x3d43a2492581ea 0x40e07a81028e8b 0x253a496c0f51e29 0x3d448f492f81ea)))) (q (q (q (w 0x253607a8eb8923f 0xa5a07ac0f51271 0xb6c18b800b003a 0x253e00e8d109273) (w 0x140a4b4c7890ac1 0x298c0a4497b83ca 0x26360e08842930f 0x278239ac73510e9)) (q (w 0xf9c3db499d86da 0x26e60d788128f6f 0x210c444836d08fd 0x80a23fc8ab1146) (w 0x319c149401f803e 0x2abc70649bd8522 0x1ec0ce49cf8332 0x91c6df860093a7))) (q (q (w 0x28a61f789a493c3 0x62a52bc9190855 0x151c0bc4a6d80be 0x137c272876a82f3) (w 0x1bda272cc3b09bf 0x21ba53bc3e70462 0x2a6e14c829f1d1e 0x112a54ecb9b0879)) (q (w 0x21c21e4aa7811e 0x2ade20e84829563 0x1fa255ec9f117cd 0x4cc0cd4acb80b2) (w 0x2b3e0aa8dcc959b 0x672569c21d1d2d 0x1e4c0d8496392c6 0x253422c8ad98e1e))))) (q (q (q (q (w 0x12cc06a86f895bb 0x12f406886f895df 0x27a64f4842a897b 0x34608e80d10331) (w 0x2c1e0c588f1025d 0x64a585c1870199 0x1c642ad40bd817a 0x30ca588c19f161b)) (q (w 0x23c7714b1382b6 0x2c8e4e1855e962f 0x64a595c4f70b19 0x2cb6316827504e6) (w 0x33259ac0091b2d 0x2d0e034818b025a 0x15f25a7c24714c1 0x10744dd4b558462))) (q (q (w 0xf541e789b29377 0x57e0af852096af 0xd925b5cead1b41 0x11325b8c2db01c2) (w 0x1dd421e4b7998be 0x180c22e83a10c76 0x166c4ef881313fe 0x14c04682990442)) (q (w 0x256c4ec8a4f00e6 0x2294751889b03d6 0xe2444482451a2a 0x1be24ecc931140a) (w 0x106c01480d5096a 0x2d432f865b0c76 0x1f5c3e381970166 0x1ddc4f387190e12)))) (q (q (q (w 0x22aa014c1af0efe 0x1b341b380b58dd2 0x22742908b210a4e 0xac014843b07ce) (w 0x228422e81af0b22 0x1cc02780531026 0xa5c14c82a71e5e 0xf40f588590522)) (q (w 0x34544528ea31136 0x28141c48889048a 0x2764451859d1262 0x454084800b105a) (w 0x229c08783190572 0xe2444481eb175a 0xa42014c931140a 0x373459083171916))) (q (q (w 0x1449883650daa 0x28141c48889048a 0x65c03d88128057 0x1e2c45287190ffa) (w 0x91442c8b251446 0x35650283891112 0xd9c06a8ddb1155 0x226206ac3891112)) (q (w 0x2294409807b08ba 0x36dc1478ced0546 0x6a406a835d062e 0x4c402781511086) (w 0x2449888590056 0x28141c48889048a 0xc5c6458d708057 0x2b3c1b286d51642)))))))) (q (q (q (q (q (q (q (w 0x424015889d02c6 0x91400280291262 0x35650283891112 0x373c0a88f1703b5) (w 0xd7220dc3891112 0xe2444484b59bb6 0xa4474c82968d9b 0x1c2612283171b6e)) (q (w 0xd940278dcb1491 0x24c406a88a30e12 0xe2444482450052 0x1b7c45440d5940a) (w 0x2274084802a8f17 0x24c416e836502c6 0xe244448a05048a 0x280c22c889e8057))) (q (q (w 0xa6445285a50c76 0x2cd448a858f0c06 0xac451860113be 0x14c43fb87a90f92) (w 0x210c45588a1113a 0x7e4098816300ae 0xd9c20d86cd03ba 0x2eac16e8bad06ca)) (q (w 0xe24444824501aa 0xae0148931140a 0xac06aca351261 0x191e3238f428057) (w 0x113c45285310dd1 0x2a141b38d75113a 0x9141b2835d02c6 0x226c5028a150532)))) (q (q (q (w 0x191c45183891112 0x1b3420d88ab1086 0x91404f8297062e 0x28141c4888901aa) (w 0xac44d80291262 0xae33988aa8053 0xd9206ac2f503b5 0xe244448b7118e2)) (q (w 0xa5c01489310626 0x24c418a8a05129e 0x91451a40298052 0xe2444480290837) (w 0x2632014c931140a 0x191e296889f0a62 0x9146858a6103b5 0x1ba63ba843a8d9b))) (q (q (w 0x12323d4c1f90b75 0x349444447c98182 0x1c1244cc0290712 0x44c01447058226) (w 0x17e430e8cb8922b 0x2dcc51880288c3b 0x222448a89dd1132 0xbdc366494f8712)) (q (w 0x4440d18edf1af2 0xe2444487051132 0x253c48a89dd0052 0x50409a89808053) (w 0xbde03d843a8347 0x1c1613582710199 0x131a44cc59111b9 0x107c20247878f0e))))) (q (q (q (q (w 0x1dfc38c819a922b 0x102463a824e929f 0xd3a4c0c2631be2 0x10ea12fc25f04b2) (w 0x1e40cd494f929e 0x22444008874931b 0x26641a749d99726 0x1abc508857e93bb)) (q (w 0x246c4e7888c93bf 0x17dc20e8b189237 0x196c3ec855c939f 0x2846293842a940b) (w 0x3cf2511c7cd0ac5 0x14c43fb4b258a62 0x2dee11f8eb496e3 0x67a32ec65d0abd))) (q (q (w 0x4d436b4b7f810e 0x24401680ca8daf 0xad615a85628197 0x2ca25c0c5551dad) (w 0x14b40fa4487890e 0x33e1f380ce9707 0xac253eca7d179d 0x158a5c6c1d703b2)) (q (w 0x156456a4b938f72 0x1cc54e4ad58c0a 0x7bc63582970442 0xa4c00f8290953b) (w 0x2e5607582e4803f 0x6c25cbc4630855 0x195c2634b9b88b2 0x2e760fd8eac8caf)))) (q (q (q (w 0x1582529c24714a5 0x30342254ba78efa 0x2ef604b844a975f 0xd7215ac3e70569) (w 0x1aba3e2c35f0f8a 0x2bcc4504bcd8a5a 0x115c229876a982b 0x115e29d86ae88a7)) (q (w 0x2a4a60ec6730e55 0xf3e224844b079e 0x307e28d8d4b0a3d 0x30b61b783710ddd) (w 0x2802623c26b03b5 0x23415b4c499976 0x24e262fcd71052e 0x24e618b8297009e))) (q (q (w 0x30fa630c0290abd 0x1bc0624c678752 0x107c697803507fa 0x112c00d8b9e98eb) (w 0xd941c1401b8132 0xe0c18b89508707 0xe0c19589508707 0x2e4e5c985f08707)) (q (w 0x30fa07dc10101f5 0x16346d6817d0216 0x13dc2398a850132 0x132c266838282fb) (w 0x31401a8c3f073e 0x10244c0804d052e 0x163420f817d0dba 0x13dc0ed8d6d08e6)))))) (q (q (q (q (q (w 0x5f615380990546 0x2646be801b0189 0x5f45fb8c67083e 0x112c6b684f70b1a) (w 0x6e15184730132 0x16342a38c7514c5 0x1b7423983ef09fe 0x6c5fe80fa82fb)) (q (w 0x35b404c82a302fa 0x3ee37182b08037 0x163409780f91531 0x87c062842309fe) (w 0x11cc07d81d7043a 0x2a07cc0970036 0xb45fe80fb92ca 0x25c07c826d018a))) (q (q (w 0xe2c43540f988e6 0x9b461f806e82fb 0xb422580c50756 0x2102016c4730126) (w 0x1be41f8847160a 0x163420f802d173d 0xce2016c47309ee 0x24e0978e3901fa)) (q (w 0x1bc44e81350669 0x145c0be855f13d6 0x21bc0148e3d04d6 0x1b8c2c68c3f0a4e) (w 0xffc06284ff006a 0x14c02c804d07e6 0x1b7423980f9005a 0x1362016c3e10036)))) (q (q (q (w 0x36a401a80c50886 0x16342a3851314c6 0xb41f783fd09fe 0x364049402d88e6) (w 0x2cac37186e10b06 0x112404780b90016 0xb400d847315c6 0x23040a088948037)) (q (w 0x1be780889e805b 0x24e589824b171d 0x196a05ccae90ab5 0xb142be40f98ce6) (w 0xa0c0ce8dea82fb 0x1b5a19cc9bf0e32 0x26641a643839c5e 0x31aa1c5c2c50e86))) (q (q (w 0x26640cf43ab8552 0x123220fc34d0266 0x924300442387aa 0xfec74444cd87fe) (w 0x144e374863a89ff 0x240b087e3080d 0x1b5e1c4891e8b07 0x1342374c5511b89)) (q (w 0x39c76147438936 0x247e02989ba8fc7 0x2f24b2c14d0311 0x21c21f40bd8182) (w 0x260603c85028183 0x21624cccc770ab9 0x26ee03980290a02 0x2b8e04d808d19a2))))) (q (q (q (q (w 0xb3c68a8d410521 0x2b8e3708ae295d3 0x1fb2502c5911409 0x10b40c24b1388b2) (w 0x333440641858052 0x1bc42f4b8f90ca 0x28344634bf78e36 0x2e3e5c7885a941b)) (q (w 0x2f0a5fec41d1afd 0x2f6434a4c67822a 0xa42b04bd99d5e 0x31de26184ac98eb) (w 0x1e72641c1090351 0x2b7444f4cc589a6 0x335e70c889a95bb 0x335a674c5731169))) (q (q (w 0x22e445688af0a5a 0x33ae42c8ce90ae6 0x1c644e186bf18dd 0x226c21f877f0eee) (w 0x7341f087051996 0x16740848a1b0076 0x2bac2dc85b50742 0xb7450c8c8903aa)) (q (w 0x2162382c367062e 0x31be0148719129a 0x302676cd5510bd 0x167457e894d13e2) (w 0x2bac26c8af70742 0x373431688591136 0x141aa870506ee 0x1aa433881130052)))) (q (q (q (w 0xe6c37084830d4e 0x36e434a839d1852 0x1b647578c67059e 0x2292382c6df05ba) (w 0x2ac41048afd978a 0x16d41d08aad0b3a 0x42457584d9039a 0xa40cc87150ef6)) (q (w 0x1240a888591136 0xd82104c131009e 0xe7424182090e0a 0xb3c6dc86950736) (w 0x1b8436c86a90d4e 0xc5c63386df0226 0x2bdc575420985ba 0x92c120859d03b6))) (q (q (w 0x1a541cd86a90412 0x1b6463382cf1b72 0x544536420985ba 0x1a9e0d38df519a2) (w 0xc5c1228ae3052d 0x8a40ed46a998ce 0x2b7656e8ce88e0b 0x1aca571c1131375)) (q (w 0xc4c07981230d2a 0x133c27786b295ef 0xb3c16d8af701ee 0xe745ac4af78626) (w 0x4245fb4d018906 0x2b8e370811315c6 0x1a9c0c38a9300b5 0x2b744574d0d9bea))))))) (q (q (q (q (q (q (w 0xa442c8ce919ae 0x22bc29688ac99af 0x147c6768add1172 0xd846868cd70a4e) (w 0x335a56ec4db0052 0x58c0a88a191bea 0x13e427780f715ba 0x1b64370810909a6)) (q (w 0x1a9a56ec86f09b6 0x3abc34a8209099e 0x21bc36c86e118ce 0x30a104c1130d52) (w 0x373402f82270442 0x69c6fa8cd102a2 0xfdc5158d4e899f 0x33ac2ef8be51762))) (q (q (w 0x133c43786d91b9a 0x205457e46958dc2 0x31bc3bf843b102b 0x2ada515cccb1136) (w 0x4940e64ab787ae 0x28ac55b80c9018e 0x3224138805b07c2 0x1b7c1b086951916)) (q (w 0x133c354886f0db2 0x319c08986e115c6 0x113c31e88a4824b 0x1a5606180c50532) (w 0x22942458bc50c79 0x36bc0e68695085a 0x1f343c9889b0212 0x21640cc87150e1e)))) (q (q (q (w 0x58c02481511432 0x16f426781250262 0x1b643708c67000a 0x44c01486a910de) (w 0x1aca092cae30dbe 0xb6c571812515ba 0x1b7c6338313059e 0x49610486a90226)) (q (w 0x1a5615980390e09 0x22e44578ad11159 0x1c1601488590ae6 0x1c140d38e311be9) (w 0x13e427780f70d2a 0x1acc26d8cc50212 0x334227cc86f000a 0x340234ac1a70186))) (q (q (w 0x12c02880c71796 0x31e00283b900b2 0xce44b187d3171d 0x1a54063842d1996) (w 0x177c2ed82270442 0x13e42de86ad03b6 0xd64120804b00b2 0x494115805106a6)) (q (w 0xa4354886f0412 0xb6c16e86e10db2 0x319c18b8313059e 0x227a063c1130dbe) (w 0x82601481258d5e 0x9f42c8863d11c1 0x25b213ec5a70b46 0x227c775827d1d0e))))) (q (q (q (q (w 0x157428087c70f56 0xa410483a10ab2 0xce667686ae84fb 0x113c2ed827d10be) (w 0x37c464681db089a 0xd64120824b00b2 0x319c16782dd00a2 0x1b6437080c70dbe)) (q (w 0x44c01486a910de 0x1fcc1b0427d8b7a 0xa4092844f150a 0x58c0a88a18824b) (w 0x227463f8dc489f3 0x227c29685271056 0x1b8400281251156 0x9cc1b041258db2))) (q (q (w 0x176c22681db009e 0x17f4738859b0b56 0xb7413e812507fe 0x1b7c63382cf05b6) (w 0x32cc2cd4125818e 0xc5c16e83ff1ce2 0x9f609280c718ce 0x16c032805f0919)) (q (w 0xe2246c8f50892 0xacc11481090ae2 0x146e6848d011e 0x26ec02d40398dc2) (w 0xc4c01c8c8904e2 0x1aa408980c718ce 0x49416e86d90dbe 0x2fba01cc355062e)))) (q (q (q (w 0x9c636c879d1b72 0x319c18982cf0072 0x230201cc2dd024a 0x20dc775852d0c0a) (w 0x19c459186bf0d7a 0xff41f98bb30d66 0x319c18983670072 0x9f445581250dc2)) (q (w 0x1b7c06386d90052 0x113c4ef88588073 0x58c0a88a8509f2 0x2864104427d8052) (w 0x113c26a86b317b2 0x1646f8844d04e2 0xb3c1b080510096 0x1b6413e81250626))) (q (q (w 0x319c08980c70dc2 0xd4c01c412585ba 0x23c43594039824a 0x38f457b86a70d9e) (w 0xb741a98377099e 0x1aa436c86df0626 0x17c063808f034e 0x1b8401c8df519a2)) (q (w 0x3c4a063cc670226 0x54402f80c70212 0xe40d38df519a2 0x319c16782db0dc2) (w 0xffc2ce40398226 0x217a063cca50fd2 0x379463041258afe 0x82643388611416)))))) (q (q (q (q (q (w 0xf62138ca491971 0x17e2030c00500c2 0x24640fa427d848e 0xd56586838c859f) (w 0x2602067c52d019d 0x65440c88711012 0x22ac30288a287b3 0x33c44f448d8c6e)) (q (w 0x117421e40cf9136 0x177e1f08aaa899f 0x1aa60ca88fb1621 0x112a35fc0e10f05) (w 0x217a367c44d083a 0x140e46588710a06 0x1c16521872512e1 0x1c566f88a8506c9))) (q (q (w 0x1b1c19f8d030f89 0x19ac70f86ab0d16 0x1fa42cc468b85ba 0x14402c81090d16) (w 0x15b2345cbad0496 0x22ac36e889f0a5e 0x210c0cc871116e2 0x320c297c859113a)) (q (w 0x4c40a8815b02c6 0x2eac1b3868b06ca 0x1a2e16e8715089e 0x6ac6fa84731025) (w 0x58c42c88430a5e 0xd9c098815102b6 0xb7438a844f1756 0x166426b8a808a5f)))) (q (q (q (w 0x2f8c0ed46ab889a 0x113435581f30b62 0x2b1c132805100b2 0x2eac345852f0e9a) (w 0x996483800a83e7 0xa444d81f31469 0x228450288a683e7 0xd5c6fc452f9146)) (q (w 0x1a2e0ec8d0486af 0x1132314cc9b0c52 0x1aae05283b307de 0xcbc388c0390631) (w 0x2eac13241f183e2 0x1c5655389f684cb 0x2e2a3e2cb311be9 0x6ac40947f386f6))) (q (q (w 0x38a20d5c84310b2 0x46403748678012 0x21c61c9894c80df 0x2e02470c38f12b9) (w 0xe2456648fb8392 0x25364fe8c10920f 0x6a4aec9fd1851 0x754030401b8396)) (q (w 0x24861c9892080c3 0x282492c0291249 0xe2453b40a18736 0x107e1c4841e92c7) (w 0x189249cc3591271 0x1438a46258c52 0x1b360ad86cc8c53 0x67238ac1c51685))))) (q (q (q (q (w 0x2404943918722 0x14be014852e8127 0x2401c0291005 0xa418440018712) (w 0x5fe014817e8613 0x11221c9c3930ad5 0x1c22b5c473012e 0xe3c79840718d32)) (q (w 0xd46004835092db 0x34c2366c09b0d99 0x91c30e49df8052 0x27f627b8dc28c3b) (w 0x391a502c2730c55 0x58c5b94a0b814a 0x8840528f249457 0x29de1da8967059a))) (q (q (w 0x1d5255bcabd0339 0x3c9c6404abd92a6 0x329465d83b1000a 0x303c2244acd9956) (w 0xdac6494add91ea 0x241c09989dc95c7 0x10a40988e4493bb 0x18142c34af7898e)) (q (w 0x100e20e840295fb 0x2662591c04f00c1 0x233646388cd141a 0x266602780531795) (w 0x5fa5a1c7690cd9 0x227444f889b15ce 0x2dce3168b1882ff 0x2e060d3818d0351)))) (q (q (q (w 0x2e2e4358f1b1ce9 0x5b40b480490325 0x2e3e776818c82d3 0x31aa111c37b0445) (w 0x223a5d5cc5d0442 0x2f1642f88bb0dae 0x2f2e25482e10cdd 0x2e060d381691701)) (q (w 0x5b25ecc3df12a9 0x240554be5809e 0x24c419c4bef800e 0x232441b82b48673) (w 0x1aba498c8bb115e 0xbac0694c0f88b6 0xbae188830f01a7 0x2272608c52d10a1))) (q (q (w 0x1bec42c8889155e 0x37d2614c0290ac2 0x19ea633c1a7031e 0x209c432880d0642) (w 0x217c430885510d2 0x19ee49688e28643 0x1eea413c9890ac1 0x2b640cd47bb97ea)) (q (w 0xce619c885e95b3 0x2fd60238be50321 0xa5a0b4c1690319 0xecc5bc4b6b96d6) (w 0x1d1e3a3842a98df 0x18f431c84591e1d 0x67459385fc98ff 0x3344629805111d6))))))))) (q (q (q (q (q (q (q (q (w 0x254c00588591026 0x744ed844f02d6 0xa4226844500e6 0x1364254849d114a) (w 0x1eac2d448eb9136 0x1802593c58f0aba 0xc92134c5f704d2 0xc8e27084e90646)) (q (w 0x16346a389150bed 0x111c1d085a6864b 0x23840f280730c6a 0x227a270c44f12da) (w 0x2932274c6e301ea 0x574518463581ca 0x324c1788a309927 0xaa41144c9b814e))) (q (q (w 0x209444f4cc583de 0x332e66e88a4904b 0x129457084011489 0x92462f4a45928a) (w 0x35243d38af298bf 0x6c422a8e4a8f4f 0xa9c0ed445583ea 0x3b44b24cd78546)) (q (w 0x5ac39289a481db 0x1c961d88b1f0982 0x22a24b2c00516f1 0x304e45288a11826) (w 0x10ea4b4c9691a99 0x1f8c1ae4cdd87ce 0x14c48a47e386c2 0x4d47058840922b)))) (q (q (q (w 0x1fd2420ce05111a 0x3840c64ce98462 0x33ae2f38ba8831b 0x269422580531811) (w 0x2fb42d14d01928e 0x204c2168dd897db 0x19ec4674d03914a 0x29ec01b467b916e)) (q (w 0x103c20b85ea9a0b 0x34363718cd0882f 0xf241e589590c79 0x2e5c0ba80b28797) (w 0x256623187071312 0x2202688c59712ad 0x9c4b24d159a5a 0x9e053829718aa))) (q (q (w 0xe7a4b2c23111c1 0x22225abcbd516ae 0xc3c68cc0731d4e 0x1c643a88973155e) (w 0x39ac014855b0052 0x20b443b857500de 0x3c01f81449a3f 0x664068830f1bf6)) (q (w 0x1c64385875112e6 0x19cc49186a30fd6 0x139c01486db1156 0x3462068c57500de) (w 0x1d444b9830f1bf6 0x2f7a3f5c0290e32 0xfec6b5881318b6 0x3444528ccb05fe))))) (q (q (q (q (w 0x6c40fa844f0a4e 0x347c44e87eb0f3e 0x39ac43b88a909ce 0x346416857500de) (w 0x12f217fc0290ab5 0xc3c007807f078e 0x25cc0cc811f023a 0xbfc38c870b0ea2)) (q (w 0xa40d881f5082a 0x209c2ba806f09ce 0x20b401480d110de 0x1be73588771152) (w 0x740ac8d2b1461 0x47619581da81a3 0x6a208fc96b1855 0x2e842808bf70a8e))) (q (q (w 0x1cc53d851f00a6 0x129406888590052 0x25b2068c01d18e6 0x1cc08f886f10a6) (w 0x74005810f10ee 0x22240a086a883eb 0x43c42c887703ea 0x34444e8073021a)) (q (w 0x7d600e800b1142 0x2c9a1e3c6fb18e9 0x79452788a10052 0x12f6450887703ea) (w 0x24ec6688a030b45 0x21642c785630a02 0x21bc678808d0c02 0x240148073097a)))) (q (q (q (w 0x22840fa805300a2 0x48c0c58c88897b 0x13643658117024e 0x31341d086671436) (w 0x7456384bd1856 0x26c02780470012 0x14c02885fd149e 0x49e068809f006e)) (q (w 0x22240a080291621 0x1cc04d8859024e 0x7d2093c0d1113a 0x49c0fac00b01c2) (w 0x288c6a44127803a 0x22a437188a5085a 0x180c450802909ea 0xe843d38a74897b))) (q (q (w 0x1b8c452842d11d6 0x12f430184311142 0x140225ec12710de 0x17f42c784bd19a2) (w 0x2a44828053149e 0xa4093801d00e6 0x23c0fa40a990b2 0x1be2054c01d0152)) (q (w 0x12446d58043074a 0x10fc20b83bd092e 0x337454f85911a9a 0x158c3dc877b07ce) (w 0x10b2021c5610f12 0x3bca093c47308e2 0x11ec30041f58b7e 0xffc62943bd8bee)))))) (q (q (q (q (q (w 0x12f660483b108f7 0x13d62d986ad1815 0x16ce6278d57073d 0x2a356c0290d5d) (w 0x2ec45db46f98046 0xa42e744a38946 0x1e9e0148bcc8e17 0x1fae2738ba11059)) (q (w 0x173a429ce6f1461 0xa4082882d09ce 0x15cc44d48eb9152 0x248e03c8500920b) (w 0x63a4b9c02908ad 0x17c07b8b118602 0x2ec44a04b278012 0xe6c6c484a102ca))) (q (q (w 0x22942168a7e82cb 0x288e511863c97bf 0x302640f807910c9 0x227c409850d1149) (w 0x1404f8dd4989f 0x18c6f8805a9a33 0x347e0478a8507e6 0x30ae6158c891899)) (q (w 0x322629385211a1d 0x2a52687c0730a01 0x199c5c84a9583ae 0xa5432585b49a53) (w 0x2c3a325c1fb1976 0x26bc334851f0d8a 0x2b82362c9570956 0x8c65f49af9c9e)))) (q (q (q (w 0x32ec0fd8e54997f 0x16d41128d989a57 0x34c601485629a5b 0x89e1ee82270bc5) (w 0x1e8a1eecd210bf1 0x8c44af88e10de2 0x1bc44b685928f47 0xa7437781d30e42)) (q (w 0x8c471d87a30536 0x327426b8c8e8ddf 0x1b341228c408e43 0x19345d746cd9af2) (w 0x19361d88bd3194a 0x1e8e65280231955 0x2baa5d7c6cf073d 0x2745174c419bc2))) (q (q (w 0x27d2690cf270146 0x3ea6a0c4a51926 0x25604a81bf1cde 0x10a207dc3b1175d) (w 0x127407d4995932a 0x2d0c3594baf963e 0x352e0e18e609687 0x4e23bac7751999)) (q (w 0xe240ce819900ea 0xf746f48ce680eb 0x13fc5eb4139848e 0x2f5e09d857e8713) (w 0xf8429389e90875 0x146a4f4c5250a3e 0x1c3c1f087931422 0x27a4098819b129e))))) (q (q (q (q (w 0x115e22c8456929f 0xc1607883330609 0xcce226805916f1 0x27a60fb81f900e1) (w 0x16be14a85af0895 0x85611082150b71 0x33fa508c46507e1 0x3546f74ce784d6)) (q (w 0xa4457483ab054a 0x339c1ae40d583f2 0x339e0fc82911bde 0xf84409813112e9) (w 0x9ac74682a3189a 0x1c441988cff105a 0x1f5c32d86731152 0x33c444d88590abe))) (q (q (w 0x339c15c82db16d6 0xa435a81390b1e 0x22940fc829112b6 0x2a72198c24701aa) (w 0x6ac22e89d313e2 0x1c24455837b1026 0x2c1988c4d011a 0x226c42c801d1272)) (q (w 0xb745b58cf1114e 0x7e44ad802905b6 0x339c12380d5114a 0x191415b40d5848e) (w 0x7e414885fd1d1a 0x14c0468def19fa 0xb6e087800b1402 0x45416d82491469)))) (q (q (q (w 0x34dc112823c85b7 0x8f60fc8e8f0522 0x3bc40ed826f13c9 0x165c169823d0442) (w 0x8f616d81f919f2 0x317c02986410bf5 0x379c0ed82d10016 0xb6c0fc897d0ff6)) (q (w 0x280406a823d15a6 0x67433987128663 0x204c0d788a91156 0x23441686df0db6) (w 0x216458e810918be 0x76c1688cf1003a 0xb6c15c81f90052 0x17ee039823d114e))) (q (q (w 0x17ec0ec876905cd 0x7e450083310b1e 0x35411e8ad305b6 0x3bc41688a2c85cf) (w 0x35456982e70492 0x3a3a11ec23d05b6 0x35416d823d0ed2 0x32ec58e40d590de)) (q (w 0x8f606a859d00a2 0x1164168cb331139 0x22ac44f8bf70a4a 0x135c36c88590dc2) (w 0x1ea444d81130212 0xc1c34c85d3194a 0x7e406a859d0b3e 0x6bc4e942db90de))))))) (q (q (q (q (q (q (w 0x1c6442c882d05cf 0x226c2ad81130212 0x36641558813194a 0x28fc02a805905b6) (w 0x22244a1823d052a 0x3542ce81f90052 0x3cbc69f423d90de 0xd4c1ac8db71af2)) (q (w 0x3542ce823d0476 0x3f419f423d90de 0x216207ec2510016 0x156c089871905ce) (w 0x204c652882d1136 0x35c477882ab0656 0x106c0148d2d01fa 0x8f46f7802515ea))) (q (q (w 0x7e406a859d0f52 0x35c451a40fd90de 0x7e41968ef105b7 0x167411e8def15ea) (w 0x3f607e886f01aa 0x201408486e31011 0x27c04d889b10b2 0xaac4098a010052)) (q (w 0x3542ce8bab1b32 0x21bc0fc80fd0522 0x3542ce8c491522 0x133a11ec86f01fa) (w 0x226c40982e78eea 0x43c005809f011a 0xc1c11e86990ba6 0xe844be85bd0b3e)))) (q (q (q (w 0x3542ce8c490f52 0xa4414c8a0100e6 0x3f643781f901fa 0x21bc052809f1521) (w 0x2fd429c8842847b 0x321468288ab113a 0xcac41681af0db6 0x1d340ed8e9105fa)) (q (w 0x35c40288053054a 0xa442c8bef0156 0x74639889b1026 0x8f406a88a3044a) (w 0x21bc0fc80fd1b22 0x2fd4371817e8523 0x20b40d78d0514f6 0x76c74882fd0656))) (q (q (w 0x14c02782a50e9a 0x2ac1658d7100a2 0x35414889ff0042 0x3f46c88bef10b2) (w 0x204c11e886f03f2 0x3a3c1698d428523 0x21bc14882cb9bde 0x34fc005429181fa)) (q (w 0xcc643781f91ae2 0x279c66e88e91139 0x333417387c70742 0x229422e85bd0d62) (w 0x1b7444f42e79026 0xe845d384ce867f 0xa414c82e713fe 0x21bc07e80d51146))))) (q (q (q (q (w 0x8f444d8291114a 0x36445f783311026 0x1482173c23d10de 0x3344455889d0a8a) (w 0x67c4e98a7f0282 0x1dfc4f387190f8e 0x216406a88a3153a 0x229454d889b08ba)) (q (w 0xa2463980290522 0x14c5d688891d1e 0x2fbc173801d0016 0x8f40fc80fd1b22) (w 0x2272198c86f1026 0x144c4218f0b1cf2 0x1b744558605083e 0x106e44488a51146))) (q (q (w 0x3c2c20fca7b1139 0x106c44f8cd1156e 0x31cc029833103b6 0x2c54d82b905a6) (w 0xb9c6f78bad003a 0x2fbc14888a508ba 0x8f444d8d9110b2 0x35443781f90052)) (q (w 0x107a11ec81301fa 0x133c3bb8a671b56 0xec444d42918742 0x2c7402a80590522) (w 0x163c4ff8def004a 0xadc7978221043a 0x3f406a88a3114a 0x2804131822b1026)))) (q (q (q (w 0x21bc0fc823d052a 0x44c0ce88588523 0x6ec0d8879f0e32 0x3634014845b09ce) (w 0x22a44098acb1136 0xb2c195882d0dbe 0x98c14882a903b6 0x7e411e82951402)) (q (w 0x6ee51a886f01fa 0x216208ec21d0239 0x2b2c089889b00f6 0x6ec0398a01146a) (w 0x36aa0ddc86f1026 0x227444d8b810f76 0x1646ff87e91a0a 0x2224500822b00aa))) (q (q (w 0x28d41328859011a 0x228c08a8113021e 0xbf408e8e9101aa 0xcb40fc8d2d0b1e) (w 0x76c07e82d31bde 0x21bc15582a3054e 0x21bc0fc82db0376 0x40a0819e823b)) (q (w 0x6ee09b88428003 0x197a0fcc3e11551 0x1b9c39482c1092a 0x185c3e187bd0f7e) (w 0x4412e82110c66 0xa1c14083c10082 0x24ec2ad89bf1b0e 0x104c2af87d70ac6)))))) (q (q (q (q (q (w 0x2faa020c5911726 0x1b220b9c17302e2 0x12944da42118052 0x2b5211ec8a70ce2) (w 0x333c57842638ce6 0x132c260866c84cb 0xa465d38d22850f 0x1c9401b85411951)) (q (w 0xb2e2568d328583 0x229a16dc5910fdd 0x14ac4e542e799ee 0x1a455642fd8a52) (w 0x2ef2195c4690d9e 0xcc64a9839f0752 0x1bba1e0c23103c5 0x1ee416282bb0586))) (q (q (w 0x156c2b183c1137e 0x152c5d98ca88577 0x325445342c38a9e 0x104e2d98a448783) (w 0x106e407807b10f1 0x107e410807b116d 0x239446c829f12f5 0x151428f449580f2)) (q (w 0x14e623884488a27 0x1e8a2d9c66f114d 0x385c45345d384ee 0x185e65687348bf7) (w 0xf4601b83d114c5 0x229a320c697114d 0x2c340cd46458cd6 0x132626487368cdf)))) (q (q (q (w 0x185234bc6d114b9 0x1ee42f58a9f0d6e 0x1ac61f380290ac6 0x310c5a78d0b03b5) (w 0x300445346c9848e 0x319436387368da3 0xb844ab866b11fe 0x228c13188a48cd7)) (q (w 0x320c43b46ef9156 0x1d8416047099092 0x67c60f88a100e6 0x3fc5d083a115e6) (w 0x325447484a50b1e 0x1bec15c822b113a 0x1cf43fa8b250f56 0x22a4452855d0ac2))) (q (q (w 0xa427b86e10dc6 0xdb442c81330682 0x37d40d486dd1156 0x1fc432a42c19086) (w 0x19562ac873d0286 0x229a2e5c44f0b95 0xdb442c81330e12 0x210c6fa86dd1156)) (q (w 0x1b846fa42c18582 0x178c112812e8e13 0x397434f412f844e 0x1b9c249876b0b92) (w 0xc7c0078ea1185a 0xae418683111cae 0x2e84354803d13a2 0x22240d48c8310ee))))) (q (q (q (q (w 0x15744c5890b0582 0x5c41b385590f8e 0x157c4f58b4706e2 0x1b7445588430052) (w 0x38dc45042259bea 0x18dc45186711406 0x103c30783e50e56 0x2d1c19a848f044a)) (q (w 0x1f1c6fa86dd1156 0xa42af89eb0ab2 0x145a112c84302e2 0x371c3ce894d1bfe) (w 0x2274113c4a51742 0x1c2445481a9044a 0xd9c45282c11112 0x222411381a8844b))) (q (q (w 0xf0c31e42278582 0x1e4418f8ea11682 0xc34188869d0d36 0x2e840cf89d10572) (w 0x2d1c2588c8310ee 0x5c41128227113a 0x22a40d4836706de 0x37d436e88ab0e12)) (q (w 0x15744c582c11112 0x27ac2ac87f10f8e 0x22942b086fb0abe 0x2e820b8c0291086) (w 0x17f2112c4a51b8e 0x123c1f08ae11252 0x4d45a383350fee 0x6a427b8225113a)))) (q (q (q (w 0x157c4f582c11112 0x1b043018a711146 0x22942ac87f102e2 0x1b7445580291086) (w 0x27f400541719bea 0x397c252851f02c6 0x5c42938531113a 0x37d436e88ab0352)) (q (w 0x216442182c11112 0x19ba0b8cdf50dc6 0x15c76d4225810e 0x11dc202804d1a7a) (w 0xb061608888844f 0x21121b7ca8d1111 0x20bc43c888b0716 0x2d221b8c85b1172))) (q (q (w 0x2292136c26d04d6 0x234562438b982a 0xff45d88f2287cb 0x309c67d851a881f) (w 0x30d4314449387fa 0x298c4d189a70752 0x2e2249c3fd0926 0xe3c0be82c504fe)) (q (w 0x23bc03e8e02871f 0x12c64f288a680fb 0x229a28bcd6f10d1 0xb4c45344a5894a) (w 0xb5e16b88a685a7 0x229a16cc2d9114d 0x1a3445345c98d0e 0x19a633488a68cdf)))))))) (q (q (q (q (q (q (q (w 0x229a336c66d114d 0x194c34945978b2e 0x1a364b588a68d0f 0x229a2cec6530b39) (w 0x199c45346638cc6 0x198633088a68ccf 0x12b2172c65305c9 0x23cc45344ad8ca6)) (q (w 0x127624e88a68d27 0x229a250c4a1114d 0x12a445344ab8956 0xb7616e88a68953) (w 0x229a348c6530d21 0xb8445346858d0a 0xb7e16f88a685c3 0x229a34dc6530ec9))) (q (q (w 0x194c2cd469d94f6 0x1c2654088a68b37 0x229a389cb0f114d 0x2b1c45347259252) (w 0x1cd658188a68e53 0x2d623b0cb5f114d 0x2d8c45347658ca6 0x1dd65ad88a68ed3)) (q (w 0x229a3bfc90d114d 0x201c453479196a2 0x1ea647f88a68f47 0x229a3ddcbf9114d) (w 0x194c5d447bd96c2 0x1f0e47488a68f7f 0x229a3fbcbfb114d 0x2d9445348059842)))) (q (q (q (w 0x15c63298570900f 0x229a422cc05114d 0x1a0c45348e9992e 0x23ce59d88a68d07) (w 0x326247fcc69114d 0x194c28a490b8ca6 0x243663288a68a2b 0x229a494c9e3114d)) (q (w 0x334c45349399b86 0x255e4b088a69287 0x229a4b0cbcf114d 0x37fc453496b991e) (w 0x25ee5f188a692eb 0x229a4becc85114d 0x219c45349a79732 0x26d65b488a690cf))) (q (q (w 0x229a4f1caf9114d 0x194c49e49e5985e 0x23e632988f8927b 0x229a492c6531249) (w 0x1a2445349e7978e 0xd461a888a68d13 0x229a01bc037114d 0x21cc4534945928a)) (q (w 0x27f665488a690e7 0x2ee23a6c74d114d 0x388445349ff8ca6 0x29ee53e88a694e3) (w 0x229a4f6c9ed114d 0x194c0494a7d99f2 0x189632986248127 0x14ba0f9c1f3114d))))) (q (q (q (q (w 0x2dc4453452f8ca6 0x2a6e3298b909503 0x233254ec653180d 0x194c10448cd8ca6) (w 0x31e32980c68413 0x1a2a54fc65318ed 0x88c453468b8ca6 0x291652288a68447)) (q (w 0x33aa554cd05114d 0x2e144534ab78ca6 0x2b1e5e588a6958b 0x229a565cd11114d) (w 0x1c8445340d181a2 0x2b4e5a188a68e43 0x229a578cbaf114d 0x194c5ca411f823e))) (q (q (w 0x26be4d788a695eb 0x229a57ccd41114d 0x1b14453416582ca 0x2a605488a68d8b) (w 0x3f20bcc65302f1 0x99445340fd8ca6 0xa1e14388a684cb 0x229a165c6530595)) (q (w 0x104c45342c38586 0xf461e888a68827 0x229a329c66b114d 0x50c45d417182e2) (w 0x2272335c0290a16 0xd8230cc8a10c32 0x25a2453c90d13aa 0x101a486c0290a62)))) (q (q (q (w 0x4443664969894a 0x27e2366cd251462 0x2542278a8d1a3e 0x22ac45282b70fda) (w 0x1445186cd1112 0x2560ec81d70532 0x14c41b687af069d 0x254444d4137826e)) (q (w 0x227c215844f08b6 0x210c6ce81c10c8e 0x1fc43c48997026e 0x15642b0855f0f26) (w 0xd3e36688891a36 0x227404a82ab1026 0x228c45586cd1a36 0xb1436f89de812b))) (q (q (w 0xa5c7358a4086db 0x22241b689750dbe 0x15744c581050136 0x227a1b6c6cd1a36) (w 0x229415b8b131a96 0x56464d889b06da 0x346c0eb81d9012a 0x1445186cd1156)) (q (w 0xdb445240958532 0x346c64d889b0eae 0xdb614c88a30d9a 0x204c1b6834f1139) (w 0x228c455809519ae 0x229430282b4812b 0x39ac34e86df113a 0x262c188830f058a)))))) (q (q (q (q (q (w 0x7743f4889b0aba 0xa4c14a822b00b2 0x346c0828095166a 0x228c36688891156) (w 0x328204aca310136 0x14942fe84c10b12 0x1d9c44e84010a42 0x1b3444488ab1086)) (q (w 0x32d4290434f8492 0x12f444d436d8802 0x2e0c21584db08b6 0x227c1b6889d0c8e) (w 0xd3c73781c11026 0x26c00288ab0342 0x267442141a18492 0x6844e68d9d0262))) (q (q (w 0x1d3c3a48989132e 0x222445582c50622 0x28c424f81dd0d9a 0x6842cb87de8343) (w 0x1b3468d80951462 0x1404d8c56812b 0x686607889a8137 0x1fa400580591391)) (q (w 0x1b64735434f814e 0x116e162855686db 0x158e2b185911cc9 0x162601488b11166) (w 0x219442f89350c75 0x36c0b6818e8c8f 0x1d3e4db819e8e93 0x28ca3b3c5bf1b0d)))) (q (q (q (w 0x3bcc43a47af80e6 0x14ba4bac8931122 0x21da4cec877058a 0x26de45088a31de6) (w 0x67a4e4c2c516a9 0x1c342b749f9810a 0x15be2b087891312 0x19b2386c3991e41)) (q (w 0xe02073c0e901ce 0x39c0054a4184d6 0x2a3615c866c81cf 0x274a581c49d02d5) (w 0x151c01b470f8e1e 0x260e09c898293a7 0x1aba587c5970271 0x108432846b78d6e))) (q (q (w 0x26423a84490b5e 0x16be03c88008843 0x7e0ea823b003d 0x21820ddc1bb1139) (w 0x2c960ee81e51712 0x227a59dc38f0d51 0x22ea5a0c82d1b2a 0x24fa0d6c847035a)) (q (w 0x18ec21d86030bd2 0x26fc3e3877d0506 0xa42ad85590ac2 0x1174437862f085a) (w 0x14c028808b1026 0x276c678801d0016 0x144c3e245e980e6 0x211e07183c08f8b))))) (q (q (q (q (w 0xa40cc48e991d2 0x137e37984de9687 0x24c25a3cd7303b5 0x1bbc45449318052) (w 0x29e653c88aa96a3 0x158a366c6cd10dd 0x151c6a74b558c0a 0x2d6e227858c96b3)) (q (w 0x33422d7c29f0b5d 0x26542154b5f97ba 0x2d864a98aa6932b 0x111e0478953088d) (w 0x4540728bdd0899 0x2d960148d0e96c7 0x1114084816b17ee 0xa42804b6990b2))) (q (q (w 0x69c0c581aa96e3 0x13c02389bb1703 0x2da426084c516c6 0x113408a80e50016) (w 0x1e1e0a087869377 0x2d8e01489231025 0x2d8c4dcc9b91059 0x2bc25b1c8590212)) (q (w 0x2aba063c0c71546 0x27ac63047878f0e 0x73c262816a96d3 0x21042938af70322) (w 0x2da424784c70852 0x73e1b3835b113a 0x23e24dcc9b91851 0xadc07a8dcf0dc6)))) (q (q (q (w 0x2a7c52f86b303b6 0x26e40f9835b0daa 0x3a8c2f0804d039e 0xa5c18b83150896) (w 0x16402b8a010526 0x134c08a800b07fa 0xa45b1886f01ca 0x21644dd83e10212)) (q (w 0x45407287c10862 0x4545b741cf9376 0x22243c3889c862b 0x11cc5fb831306ca) (w 0x42442c848f0896 0xff40e7808f07c2 0x1644dd831500ae 0x1232189c9bb062a))) (q (q (w 0x1b64359802d0b7a 0x197c50681030072 0x15742bf87c70fb2 0x31c18c82b90ab2) (w 0x134c08a848f0052 0xb6261849d089e 0x232c46385bf1199 0x2c0435980f5119e)) (q (w 0x14b4447403983ba 0x6643c384291e36 0x1f1c38c8993113a 0x1e1c44a41998fa6) (w 0xd940cc848d1182 0x24f45e985bd0db2 0xa401683170072 0x113c2698115091e))))))) (q (q (q (q (w 0x2fdc24e859d0986 0x11cc4a9847508de 0xf8408488590896 0xff40e7808f0626) (w 0x26ec02b805907fe 0xb607281150016 0xe602680570315 0x66645d8787111d)) (q (w 0x16320e7c1c514d9 0xb20e5c4730396 0x49c609402d89ae 0x15643e38471089e) (w 0x207218ac0290627 0xc66407881b1de6 0x22221adc4951045 0xa7c4c0448d94f2))) (q (q (w 0xd6e1ad8886892b 0x113422783e11329 0x130e00e8025128e 0x254c55e8aa70015) (w 0x178624e84d701ca 0x230451381b30929 0x327224ac85d102e 0x191225ec4bd0b2e)) (q (w 0x12f405446c38d86 0x41c26b84d3005a 0x12f634986448153 0x41c0548adb0899) (w 0x1252054c4d701ca 0x202430b8bc50dae 0x341c0ed43218642 0x269c159833b0452)))) (q (q (q (w 0xf6230bc6d90642 0x130a1ecc8cb1986 0x12541ad86938a5a 0x21bc404833907b2) (w 0xcec11484b486b7 0xc842fa86670566 0x21bc1ad86d90c2e 0xb9c00b85e1091e)) (q (w 0x290c227844d0046 0x74367839f07ae 0x45c4a3849d09ae 0xace072802d0152) (w 0x12f2190c5f51d59 0x3a742f28a9505c6 0x12744a38a430642 0x223403a89ca8643))) (q (q (w 0x1bec78d852d0a6e 0x15fc2e784b71d82 0xc8419c86af0ac2 0x17844048029178a) (w 0xeec227844d0046 0x135c00e86cf073e 0xacc7118947093a 0x39401680a9022e)) (w 0xeb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915281890429065996001294),(1,17531416866987303042629638),(12,109962371203209),(13,1013423727491358865),(15,8486344547104082747565),(19,579425459663898571157869510815),(20,63),(21,138546586230899),(22,116012369764510),(27,121510666289266),(28,8117481711128026448011),(32,20605366681673887102344423472401563686),(33,284758551601755814940188852238),(48,53199119357152700186869899),(55,74962071605560355104497695),(56,1035928528602734689),(58,71032657025605217029439602),(59,1117024664420090039),(62,69520835506133846053937167),(73,71031291804385585078034547),(74,76170849851235041938956320),(77,8671005642625087955083),(80,126458669998286),(90,76166496081818039397875760),(92,34088551858214),(94,66498631664601462463430801),(96,12322780866295170981919),(99,69823436017550810080723083),(101,62870636662092568835793031),(103,67707446519986385519370257),(104,14698012786),(105,34456525938062699905761286),(106,129208119910446),(109,8117414157133615882380),(111,954879131560116373),(115,1098963530491674738),(118,56826413324833400894414988),(122,1117019163707097185),(124,13651153631026661310514),(125,1040448076048302222),(126,127005874872366),(129,9150666050926625734753),(133,62871558931738411075223692),(142,15503646766),(143,71031291772857637833588850),(146,8264852966543722807322),(147,1013424829015400495),(151,614090803631881119930512515220),(155,940939013525403961419945697309),(156,9298240006267967332527),(161,414381199000584218),(162,27202970889757340920266758),(164,8486497689285307252936),(171,102815008776326),(172,120407194820742),(175,990912328102273183),(178,4766908538978287230469930816168050),(180,4462669911486872350414054800654482),(181,123709286916303),(183,1040455773233660042),(184,86871888511009),(185,114852565094406978030247963),(188,1040455223813054579),(189,896344759624742151614636867626),(190,517946396431958042),(191,579423646275164631311231213582),(192,36574286124867380446691360),(194,91282754745888277596069930),(198,8117414157133615890579),(203,1288047087694594062),(204,554663030919640546513952964639),(205,10551816850933027127310),(206,1288063580436160526),(207,1288063580369010702),(208,7600495458113886093329),(209,851248505401106459),(212,86871888822305),(213,86871888756769),(214,8265123215508592926751),(216,1585320401054597152),(219,1085496716705276043),(221,119857236893723),(229,8302025743848468324497),(231,66496713050082214595928203),(233,222104838832168),(240,13208413748962376736809),(241,37781108826483329887191071),(244,8633913992243559088167),(248,1121499123834757255),(249,102816619053134),(250,886401642377635721902182293551),(252,7505387883296789250697935456788507),(254,1040455772629557383),(256,87419295375449),(260,70730646661362233630933022),(262,891425031574052344718489616454),(264,544999334170386520),(265,931039717331005828323848421448),(266,127006882013353),(273,9334894770645156020338),(274,2914864812663677116442),(275,37389000051368593396386383260223217809),(278,32340684347767820887670790),(281,9298275992726473170974),(283,32038452888361113923944458),(286,94908794393493469892411451),(294,8707921672960638042284),(297,9298240006267967193133),(301,623994324019910590635405590667),(303,1414190210337841178),(304,128452353101016640017219596),(305,37783396492999086156791868),(306,5111781309110353287455068074131570),(308,1058470170803470504),(310,544757696995631995089851752600),(312,76171182131347188388020363),(314,138554573168781),(318,1062978719843836079),(320,279249568330498086),(323,121510330515570),(328,3948013103325702045758),(346,3984978655114472964138),(349,309519165923631669388991914015),(352,102265185861665),(353,9187519001732012286066),(356,1008893188419747873),(357,539807146944924219088103948403),(358,1040445325188653191),(359,1292586425544015904),(360,65891069291908865689124895),(361,100617462112370),(363,102816485367922),(364,99517816004722),(365,896306371617738378730550288463),(366,102816619585650),(367,100617327632498),(368,102816350888050),(370,819754100241612915),(371,1058472919313989746),(373,6287829246201465172184499453247494),(376,986402128183541899),(378,102816753819818),(379,12322785372643845726225),(380,134702188298408),(382,1747449987975569480),(383,432),(386,75264635128894884081279129),(388,8855085730906832756774),(393,74961887331805744241033263),(394,9150621012183318388783),(396,7261682063565633461007351812579344),(401,4464512927989814886425),(402,4787230566592869173743951543910560),(403,2103172047373022330904),(404,4427475311459307946008),(405,62569475050789542951002254),(408,954876934147530897),(409,8634058125027579355278),(410,1558296054712582170),(412,623989487689330235919275655198),(413,136351858475160),(414,120410080493651),(415,2072672),(421,1414163272303001642),(422,11585118260681968443421),(423,69823103827521102949793926),(424,986385087162572914),(426,3357586677029776121870),(427,8080525187430506422427),(438,139100435972153),(439,76171182126839191989338268),(440,5111677307638172462085565896876110),(449,37782289539703984942719001),(450,4243233078742872473638),(452,8670987648569691291822),(453,13208949747138566045766),(454,10551947470165694996494),(455,4243016879570935824399),(456,1288059732145463310),(457,4243188036147985244189),(459,36573585112556085078188038),(467,1837511533753065478),(469,1085494515534741673),(478,4766925866810822756533348409401358),(480,124259512238194),(483,287),(485,279801350429790208583092281358),(487,995414828620832910),(488,1049462423068196978),(494,9298240006267967348906),(498,61057211016662830317445259),(500,27506161805062804009533446),(501,32039633624114613744893962),(502,67797402372312750923445173886997069834),(504,1058460275534569670),(513,1053962173599563979),(515,8634062630277010899082),(518,1558296054712647706),(519,8080619774019407945867),(521,8671010167118389411954),(523,1630361895557537869),(525,7600878292668978028559),(527,9150512881256066441231),(528,5111763977948954719381432126767249),(529,8855446081008154804368),(532,1558296054712647754),(533,1585320401323032608),(534,131951059410991),(537,123155504037921),(540,1504246261309063238),(541,1504246261309063182),(542,1504246261309030414),(543,1504245711217672206),(547,7822351843439678726283),(553,1837530776011939919),(554,123323420671523352985853984),(555,37783101264010418793480221),(557,517948045967949879),(563,1974396),(572,132505379938449),(573,1058459725174530187),(575,94909975052706117683920943),(578,127558852403335),(579,39881302521181481559271841915175305356),(580,1080987069898670224),(581,12987016787981905813536),(582,138550948626493),(585,123709756661899),(588,1585320401323098192),(590,14295916658),(591,1058442130840871051),(592,120410819158130),(593,986405429805555859),(594,14698569842),(596,14161174642),(597,120410684416114),(598,981901281160478835),(600,1062978720179241074),(605,2515318406800869481697668424515616),(609,62566892222856708867375136),(611,1558295504352788506),(612,1135043461982658749),(614,1058470171138973835),(615,12322933991431280402446),(623,29319734988387194570358790),(624,59489078611643519304379446552884011050),(626,240187269025021027455676391430),(628,1117025214175568006),(629,4427619444241717592088),(634,1080990919330308294),(636,9298167922280885215325),(639,1058470171944542347),(640,34087008198670),(641,39881383564149585715570954143646613518),(645,436899747295903776),(646,12987016787981636993041),(647,4612231017210124419128),(648,1288061931168718877),(649,1139534415481421978),(650,121510196109427),(651,9150296712870456139806),(657,986403780672307293),(663,1053968764427460658),(666,1837521980522823709),(668,1085491219147604110),(671,37480131907821365445066780),(678,139103053766856),(683,34088619008050),(684,3383358),(685,3539006),(686,3440702),(687,3407934),(688,3506238),(689,4243237584543737692202),(690,827016490425324027076103684110),(691,109412029908202684592807978),(692,4612208489316584243260),(693,1013423729169129617),(694,29319845686886377241960474),(695,2454456317570733495196165209276422),(696,1121516167875862643),(697,43433863675935),(701,827043686533867342118183862342),(702,32438948806682),(703,34087008198682),(704,1504253408134668358),(705,8634062628076712738963),(707,37782916796570231252451357),(708,70730646877534465519370282),(714,117581244339748101895807014),(715,129208120270962),(717,15436898419),(718,15705333875),(727,4169428061659701960721),(729,124258908258418),(731,3383355),(740,136905640812658),(741,113652604788732243011837993),(742,139103053611165),(743,436897547735777312),(744,4612194984016132833342),(745,1040455772629549103),(751,13356357008817132494946),(755,15101272268),(756,87420973473905),(765,120410550640754),(777,7707625169460437423097580949741640),(778,522480785270915134),(780,109416273159295822887477290),(782,76170997623352613364146330),(785,1058458625931321514),(786,72544293987523164351414387),(788,7674777888649368551563),(794,14161272970),(800,9298276030114096889970),(802,134155586650226),(803,911196412728069753011326812190),(805,1085494518957334663),(806,8892371099300633428145),(809,1117016964952383602),(810,309519769833269760531089547290),(811,104576326593708772664172570),(814,522480784197009458),(816,134705409843314),(817,134705409581170),(818,136355885244595),(819,124808731189362),(820,134155586912370),(821,67707889093214920880947226),(822,134154512908402),(823,134704470073458),(829,614090803299794646622169186336),(830,896306371543924372040243961903),(832,931043344219167655751412547668),(833,9335174021861613166706),(834,136905641074802),(835,1117027411990839411),(836,139102516559986),(837,9334894774494520754291),(838,842271545871089778),(840,1135043461982355571),(841,62566892348960247212818464),(842,67706339863979995392180257),(843,9335119974817928274067),(845,1062974317032202355),(846,120410080493682),(851,67707963308071667656384545),(852,30238650351630),(853,986402131606364295),(854,53332488618016),(855,436899746759032864),(856,37783175096033157212422223),(859,37783248892016100811194400),(860,8855419053355559501905),(863,932341340871843987),(865,614090803779500115116485394546),(866,1117016967099867250),(868,1058448728514576526),(870,12550660142),(871,113813212414094),(872,842266599142613106),(875,50031738748959),(883,213856219643910),(884,1139531115805499549),(885,1139513522008596634),(886,218254266155014),(887,76171182126785859567468604),(888,1823983689688825871),(889,224851335921670),(890,224853617901608),(891,198094285300995605387404460046),(892,11208376458),(893,3514655),(894,3547451),(895,17833685210871661313736710),(896,3350797),(898,1085484072321990795),(899,3514641),(900,1017928977057505394),(901,53332220182560),(902,1117015867454496920),(903,15237366423341660102673),(904,1121499123901980838),(905,9298276030116244635762),(906,4462667441652123926058495919726737),(907,86871888371745),(908,3547423),(909,86871619936289),(910,218256548134952),(911,220455571390504),(912,571996609321662459771211530354),(913,3186987),(914,8670811986191574941810),(915,1121523314097250473),(916,8670811988389457387634),(917,563013732344234046),(919,3350827),(920,1824026575072108616),(921,3023151),(922,1121511768218574962),(923,1135043461982617789),(924,2482238),(925,4612231017210392854588),(926,32989308665882),(928,14020088512500382261301),(929,9003002020299303198868),(930,12766200861180406939674),(931,1400672816600842272),(932,4462669911486872350414054800588938),(933,1058470171944280203),(934,842273747041992818),(935,18740379571075734428663822),(936,3547447),(937,9298276032309361516649),(938,114363102011527),(939,37783101309046415067316241),(940,32644945066126123295170586),(941,4612122900030191558685),(942,13208332681418425950255),(943,3394610777814538125343),(944,76171477279255118197964914),(945,1013397337668722827),(946,981903480251269235),(947,108203325485551235583762470),(948,139103389261938),(949,224306009833544),(950,3473467),(951,9298212923639857995875),(952,1103511116020621519),(954,1085496718316347506),(957,3481935),(958,3514703),(959,1058473471284658290),(960,7018308004812538888719964559761467),(961,932341340871843994),(962,1098999269653274772),(963,3357676757270472687647),(964,3514715),(965,1974392),(966,1085496717980950733),(968,1139527814250438770),(971,4612194984015730008106),(973,34155991763780352463994912),(974,986403780672577675),(976,36573880323514957748928556),(977,124259646742642),(979,563003285842821152),(980,124259109585010),(981,3449191),(982,932353984919879819),(983,113812741693455),(986,3383659),(987,267427390608980068933149515790),(988,3481963),(989,136904366006386),(990,1062978720179503218),(991,1040451375187173491),(993,120411020378226),(994,9335038905074752634913),(996,72543814259587258091184289),(997,986391133134340230),(998,3481969),(999,8633918497494601515146),(1000,71032730812578761746538634),(1002,3023159),(1003,3416435),(1004,3449203),(1005,3039585),(1007,1135036313881665675),(1009,65893393987035604224016527),(1011,481918149437308975),(1012,127007486197902),(1013,75874423283801),(1014,4612194984014522073136),(1015,109412398870107956041179215),(1017,1139531114798792861),(1018,32989308600346),(1019,986399381619105906),(1021,127008761045127),(1022,1085463728873414795),(1023,3579078221850168524829),(1024,463901001410535438),(1025,113261375897632),(1026,74962256311735308865028210),(1027,124259378307186),(1028,1008893188151312417),(1034,1080987069696835665),(1042,123155772473377),(1043,2891838),(1044,9150404803109803728950),(1045,138548934877277),(1049,37783101309053563839307835),(1050,9150621011629736509529),(1051,9298240005718076661856),(1052,871584749913088801011032358944),(1053,1085481321395208337),(1056,8043618172539943247899),(1058,990912325082046578),(1059,124259511984242),(1060,517946946456313882),(1062,1085463728604979342),(1063,4464621029226359275576),(1064,4612208498113751253054),(1065,10671595665),(1075,16375767154),(1078,6715398548333900587023),(1080,1288072927291637791),(1081,6936818041063652671602),(1099,7342856270845887489854323978526750),(1100,9150638968851158327395),(1107,6936818041062712983666),(1136,11142297321521979711530),(1140,1017933924792713330),(1141,1116980125272506400),(1142,95667176218673),(1143,8486322008206566809616),(1144,14832836817),(1145,76171182131349938308202610),(1146,113813011112078),(1147,10268852362),(1149,8301958157414907936913),(1150,1058460275534078091),(1151,1121520564580032626),(1152,9150621011627119288416),(1153,9150666047626010296409),(1154,113252852039711),(1155,10551803340134145040398),(1156,1058459725644046478),(1157,6899902034917157068915),(1158,4612167953620597448730),(1159,1040428282691068039),(1160,1062978718232862859),(1161,14564294809),(1162,995415378242396303),(1163,13872496542763753201752),(1164,2892063),(1165,86446239720617420114886687),(1166,8486430115495793778730),(1167,119860794843279),(1168,86446239720610822038487071),(1169,279249017567961105),(1170,1053968764359983142),(1171,3088695),(1172,1139547610090455154),(1173,37782510941179012079419423),(1174,4169401058206027333664),(1175,4464621029225822404656),(1176,623994323983093688972834766890),(1177,8855473062466563088465),(1178,8855148803293056737310),(1179,3099395317540793450536),(1180,120411019862130),(1181,3481959),(1182,9150666051479267827827),(1183,129755929460842),(1184,1058466873409683663),(1185,134155586986098),(1186,120960977551474),(1187,13960339591),(1188,977397681265098894),(1189,96218408665131),(1190,1053963273782313099),(1191,4442367667335618643084914249162766),(1192,936862534161784971),(1193,116562259992721),(1194,71334740879533037279838348),(1195,846779546565165170),(1196,8701433523733667265032464413892622),(1197,1058448728514674830),(1198,990912328639283339),(1199,11142315338119512449038),(1200,1121511768487010418),(1201,264946674421302480245042307086),(1202,91277847448039477437923375),(1203,1044962120431952007),(1204,8634062628074497851506),(1205,8338874179505261527154),(1206,463901001343385614),(1207,4237642543515028428393852329292736487647207468),(1208,1085484072322023622),(1209,563003285104230429),(1210,7261682063565781206096727329161263),(1211,88521223381088),(1212,121504357154906),(1213,8338770595064497520754),(1214,128107802738802),(1215,1843312),(1217,5111761502372030161432095437013160),(1218,120960977617043),(1219,8486515705333084176584),(1220,3514721),(1221,3449143),(1222,86440483710397902728937489),(1223,990912328102027398),(1224,120407060603014),(1227,3416379),(1228,986403230782185611),(1229,707150362641645626),(1230,8634112154473709068347),(1231,102814874558598),(1232,8855491084563197567006),(1233,1013431426891784399),(1234,127007553347786),(1235,1139534963089514610),(1236,1139531116141191322),(1237,3481903),(1238,1396217593471623206),(1239,9298276030116109803634),(1240,121510196502728),(1241,1058466322915647686),(1242,1139534962821079154),(1243,108207494967663784778072111),(1246,8597218666330316988586),(1247,3547439),(1248,96218878451851),(1249,3416445),(1250,932333094467510411),(1251,932347937941610635),(1252,4243233054552609906714),(1253,213310893555784),(1254,788217906391629963),(1255,8707921672962785812686),(1256,103366643826827),(1257,1013431426018943090),(1258,842269349062525062),(1259,932332543839166598),(1260,747786514375157185341655736334),(1261,87420973473870),(1262,18136064199188913963900942),(1263,136351656902706),(1264,581900130816564151434351984796),(1265,1121520564311597170),(1266,1058472919582457970),(1267,1017933924591100018),(1268,824254950284402785),(1269,3416411),(1270,1058472920119394418),(1271,108203104070562660382826534),(1272,2744607),(1273,1085494517078286505),(1274,120410617782426),(1275,62871780463815627174445190),(1276,10551893428619366842375),(1277,1130526),(1278,8523382169133691535474),(1279,6936818044912748806259),(1280,1040432130981970062),(1281,15100354663),(1282,1135037413930401981),(1283,13208413754460270542886),(1284,8633787858466026315806),(1285,932341891634372743),(1286,8634112177563386011744),(1287,66196252509633430609363084),(1288,1058469621383405766),(1289,842269899086766219),(1290,932347939015483531),(1291,8634058125577939419334),(1292,1135030266030686301),(1293,129206173802669),(1294,1135039063399211180),(1295,1080987070167130256),(1296,1040445877024571527),(1297,508963937866727472),(1298,6494024117452704669832),(1300,1040451924406165709),(1301,986391134678147211),(1302,12282118282),(1303,10671440006),(1304,1302666),(1305,113812742193233),(1306,1499274),(1307,1918659564040838266886),(1308,91277847263391892178780174),(1309,13651153631026661179442),(1310,571996609764109550678333390903),(1311,8633913992245169733770),(1312,1135011022429913265),(1313,132505379938511),(1314,1058466873409732722),(1315,56825306493165181198278796),(1316,129207784136843),(1317,1058466322848465038),(1318,10671505546),(1319,129207784038539),(1320,111225640025575111036100625),(1321,9335137998015013806255),(1322,1139531116342493384),(1323,1292586425543950368),(1324,120410080764051),(1325,7969930299079226622057),(1326,120960977428627),(1327,103915594293390),(1328,96218677321870),(1329,123709890977992),(1330,109411771653779054783848495),(1331,3416427),(1332,1085481323139809415),(1333,71031291808897980798419078),(1335,37783101309046414865981457),(1336,1121511768352768114),(1337,136349642858551),(1338,1843320),(1339,9150666051477992497287),(1341,75262532168530987465097330),(1342,1058473471284396146),(1343,13577366650333239574576),(1344,1032495794575179479080858001434),(1345,124807925784691),(1346,114363102093451),(1347,116562125750471),(1348,132505044336841),(1349,123703447691379),(1350,134154512384051),(1351,1058469622188753101),(1352,12282052742),(1353,121510599155912),(1354,131953543487632),(1355,128658296430691),(1356,1013431422864801934),(1357,6899902032168378056819),(1358,981904029939548275),(1360,4612122917624525439038),(1361,127007620407462),(1362,8634067138824709456076),(1364,995408780903792754),(1365,13356005721448725102666),(1366,62871485144761566481203340),(1367,1288079525166710815),(1368,12322785372643577421855),(1369,1085487920612253835),(1370,29319698112933787565547546),(1371,8523409191830430490739),(1372,515043509127709532471063355532),(1373,12765709902292852490266),(1375,8670956116774760267930),(1376,13577312604388663763017),(1377,13577312604388730871887),(1378,1058466319492538482),(1379,124257364500594),(1380,12987052816778052313120),(1381,1058472916428152946),(1382,8523413692131724148910),(1383,8080516178031825715357),(1384,4612122917624927993888),(1385,75264635327072511286788210),(1386,4612208498113751007292),(1387,56221766037669437796352171),(1388,240186966941153587736965496846),(1390,1067469673812541582),(1391,8117553768722198642827),(1392,14497235079),(1393,14020088509751536082989),(1394,113813011087495),(1395,119857237205085),(1396,72844680538322124993282214),(1397,1035946675645563080),(1398,14093590599),(1399,28110587807869520008265734),(1400,8523368653386201284722),(1401,13208413754460270772294),(1402,950359589014364275),(1403,856711332602670283501880361034),(1404,120410281861234),(1405,1040455772629491847),(1406,309519165923789306921090285597),(1407,7674566194725924208775),(1409,1013425928662540402),(1410,12765561280205473407007),(1411,4239479217460481894408915371786376),(1412,74961665912330613857763511),(1413,547232368480420023590592848008),(1414,2351166),(1415,76171182131349937167130738),(1416,66497598520821549844570252),(1417,37783101309056311812931632),(1418,73752592536779443454320793),(1419,62871780292669494613074056),(1420,8707921672962785788108),(1421,8670983144970466771151),(1422,12013617286),(1423,127008090243279),(1424,6936818045462168944774),(1425,53199119357154349924098187),(1426,68311725110943160459386910),(1427,4462655047742850250367179798225035),(1428,66498742218954119836795020),(1429,1013430876397371545),(1430,623994324093756131316914692244),(1431,127558852591655),(1432,1139531116342124698),(1433,37782510941179011878092831),(1434,96768768565387),(1435,7707895048851962056212470370631696),(1436,9298240006267967611082),(1437,4243016879570935865370),(1438,76171182131347190535807180),(1439,792729753094414482),(1440,123155772538913),(1441,157232310509594),(1442,111225787599529900205940815),(1443,1049437680969285774),(1444,544757697290793403921059741836),(1445,4169401060405654708286),(1446,1666456664415027250),(1447,1058448728514699406),(1448,76171477301774759091486780),(1449,114852565094406983399596124),(1450,37783175123059703584112682),(1451,1058466323519627468),(1452,1013430326775996573),(1453,1013430876934242385),(1454,136904701657289),(1455,67707483562114764608946209),(1456,954876933744763019),(1458,9596829727),(1459,127558852616358),(1460,347),(1461,932341341542989970),(1462,130305953980587),(1463,14161100934),(1464,2147737614),(1465,623994324019996184319509495980),(1466,61147003124512628533347499552801423432),(1467,1630361895557636173),(1468,8634058125027579117706),(1469,1058442131310518414),(1470,93469629595694),(1471,10551893428620440625178),(1472,66496749943567612967485473),(1473,12987070831177367224352),(1475,9799065738),(1477,7018337715373481954060030612308060),(1478,131953543487662),(1479,623988277582909994478114914452),(1481,481939041164967978),(1483,12987016787981905428497),(1485,12987016787981637378080),(1486,1040445325121503367),(1487,10268786822),(1488,1253514),(1489,13577366650333038387277),(1490,15348200029416728420384),(1493,1040455770481967273),(1496,121510733349021),(1497,16711885004),(1498,71032730754029767500349595),(1499,990912328638898323),(1501,17531343052985563827470346),(1502,936862535235395729),(1503,911193692718559914615343013959),(1504,616567892894588971334980010152),(1505,842273747645841542),(1508,130306826453197),(1510,4612122917624391122976),(1512,106390785351392678063595552),(1513,127558852821199),(1514,1058466323519676623),(1515,409861653098913811),(1516,39216931939441972540383522010923368584),(1517,1058459725174284427),(1519,111230030490288337657135151),(1520,127008090226895),(1522,8043618172539877081231),(1523,12322934001327489499150),(1524,76473708738656327737770163),(1525,14020088512500852293692),(1526,886396504000112935318688727112),(1527,927828394523099279),(1528,114363101986891),(1529,7707625170669437038695704552898632),(1531,123155906756641),(1534,129206643695786),(1535,932353985255563403),(1537,1040445326933483655),(1540,8855148803294063091727),(1541,9150666051479267909830),(1542,100067437764751),(1544,37783212016547850600800318),(1545,13577920662914648899632),(1547,995415928669298886),(1548,118761350357193),(1549,309519165923789313519502458912),(1550,4612231017211466842174),(1551,66499000698567076326113426),(1553,14161338506),(1554,68613440138143526198296711),(1556,119859250970656),(1557,76170997447705630625464474),(1560,14020088505352482938909),(1561,1058448728715903115),(1563,851283145454321821),(1564,103916399558813),(1565,1842004685268148230),(1566,1824007878944710662),(1567,123709890822301),(1568,1035946675645587662),(1569,102816485294234),(1570,1139531114798727325),(1571,103915929870504),(1573,1085463728873414798),(1574,1058449279075868826),(1575,12987588814957059964960),(1576,13872514559911175979096),(1577,932356186829086859),(1578,8486322025257252274310),(1580,896312544523829383),(1581,120960977551507),(1582,1044962122311000233),(1584,416),(1585,1058470170803527855),(1587,67707963312575267686416417),(1589,1040428282691272873),(1590,103366643761299),(1591,8634058125023820988551),(1592,85221950218374),(1594,428),(1596,8080651300866537078923),(1597,113811198722191),(1598,1121523865061097589),(1599,7464550728467797728579036809797680),(1600,118760544723082),(1601,100615918420001),(1603,15975159617400802197518),(1604,9298068826046585380957),(1605,1135011021960126620),(1606,986402131404865678),(1608,8633913992245169840270),(1609,14698143899),(1613,120410416210079),(1614,8523413684433464967302),(1615,1040445877024710791),(1617,1135039063399309484),(1618,127008761307302),(1619,986376289995858059),(1621,8523413689381267292294),(1623,72543814313632103021019278),(1624,11437499272096421175334),(1625,127558852665510),(1627,76171182131347190535766170),(1628,76171182131347188388020378),(1630,1139531115805253786),(1631,15503999111),(1632,113808983597131),(1633,8486511180284925698087),(1634,72846340961464289745772680),(1635,11585118260682304167978),(1636,129207784546474),(1637,131955220553809),(1640,123155906691105),(1642,8264843959344266731547),(1643,98967926202513),(1644,1085496717980573866),(1645,23575750664013640577925126),(1646,12322906976431257542670),(1647,13577731441903123890273),(1648,1121530461661241528),(1649,113260301246479),(1650,17531121683048928624328710),(1652,481918149437284378),(1654,9298167939323516395550),(1655,9298276030114432434290),(1657,96768433111086),(1658,100616522227758),(1661,1013430326843285711),(1662,101716571013289),(1664,1040450275138724038),(1665,111230030490288337657126959),(1667,1139539913509134509),(1668,1139539913509036205),(1669,842269349196808334),(1670,132501755527201),(1671,78619242397727),(1673,13651540942794041221170),(1674,8634112154473641828406),(1675,2039932),(1676,8486434621845811880075),(1678,8265123232005697019962),(1679,936862535705043083),(1680,1040450825162973343),(1681,12322906976431257542726),(1683,8634062628074497925258),(1684,562088555572449353610422337682),(1685,9150666051479267565703),(1687,1135028616763613340),(1688,424),(1689,7969939295830436675730),(1690,932356183070220359),(1691,1040455770549117063),(1692,792729753027223687),(1693,96217066512527),(1694,123709286916241),(1695,11812593799),(1697,132503232192687),(1698,1058466873409249419),(1699,129758144512139),(1700,13577348635934797389872),(1705,13355929156955920621615),(1706,9298140884736309698590),(1708,1121523315976298665),(1710,614090803558139179633424580776),(1711,5030631863957386563715866889134251),(1712,1058448728715903022),(1713,8671010170416454492330),(1714,8892398125847945208020),(1716,8043694749126906568850),(1717,1058466322915647630),(1721,128104850071694),(1725,9298167934925336166493),(1728,123709890978009),(1729,65288783476248604570755208),(1730,1058466322848006215),(1732,1058466322848104590),(1734,1974368),(1735,96768767614991),(1737,13356577678601401155626),(1740,9150666051479267508390),(1741,720663362090942603),(1742,788217906391654539),(1743,1058472370967634059),(1745,9298240006267967209642),(1746,1062942976655351883),(1747,8634098664021563957402),(1749,13355924648408021327914),(1750,981871590655615114),(1752,11437229051170372501535),(1753,123709890961565),(1755,842273747646120104),(1757,9150404784419448447030),(1758,1013430327245922507),(1759,65893947393870761792094364),(1760,13872496542763753201720),(1762,990912328102273181),(1763,1058466323049701515),(1764,76171182131344440615600298),(1768,8670811983992216232071),(1769,856725842479575808657630912538),(1771,136899801874462),(1780,9298240006267967250602),(1781,8855148803289835233310),(1782,120410617364555),(1786,123155906789409),(1787,13208413754460270772262),(1788,8080516174183870578843),(1789,1396179110363332663),(1790,1139513522210095258),(1792,846779546028318867),(1795,8855364983771751915550),(1809,129205167054983),(1811,9298240006266356580493),(1813,1121498024188821643),(1818,102816485187731),(1821,109412398870107956040917039),(1822,594274089419844137426158207116),(1825,8744693534779314937998),(1827,792729753027199111),(1829,1837537373954220104),(1830,1058470171273437386),(1832,1085494518957334697),(1834,74962256293718159898493070),(1835,1842038771873669164),(1840,788217906391629969),(1841,1058470169058599051),(1843,106390084321065885076029457),(1844,932341891634380939),(1845,136351656902713),(1846,1058466873409659027),(1847,87421711687819),(1848,1058470170803527819),(1849,1058466322915647623),(1851,299598718729367594470465421318),(1856,1288082823701585949),(1858,11437526291494759424041),(1862,129206173704365),(1869,9298140851200600817696),(1871,96768164479022),(1872,3288653839),(1878,932341341542989959),(1883,842269349196734606),(1885,824254950418817166),(1886,1062978719373934731),(1887,113259361722383),(1894,8633724794875492786192),(1895,69291121041790809157195973726378098714),(1897,12765561280206010277919),(1898,981886983952621703),(1900,321263112565330333312722423503567937839244),(1902,66196547657538609962229900),(1905,62870046285209169762017416),(1908,7674566190327541407759),(1909,9298212975316300472413),(1911,1135030266232520905),(1912,98967926169768),(1913,108203104088588605979025455),(1914,931005871798913197877985361976),(1915,931005871798895159290219675704),(1916,7600896314764337471503),(1919,15975362285431414972430),(1921,1139514621117661341),(1923,9298275991627162722397),(1927,9298240005716868702286),(1928,940910601039015841510602686524),(1932,66800715464475091397607563),(1933,9298140900131283918875),(1940,111225787635561995961163824),(1945,76171182140358783877128334),(1953,9298240006266692165771),(1954,114852565058373787260248124),(1956,136351656960057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217c42e8d550985 0x22ac349889e8153 0x251c50f86db113a 0xb424781171012) (w 0x135c03a876501ca 0x343c22642b389a6 0xc86014800b07fe 0x2f321adcd0f0895)) (q (w 0x2c1ff8445089e 0xc8442f885d10d6 0x31ec4fb43218052 0xc8436d8a1f0896) (w 0x394159810719a2 0x134c26b80750eca 0xc8607288f68567 0x4c41b181911081))) (q (q (w 0x9d40ec82e50afe 0x166c2fc8da307ba 0x20c4272888c84eb 0x173c78d86930a6e) (w 0x34014857f0d5e 0x137c41e41998332 0xd8e2e7892b0a56 0xa7414d82bd03a5)) (q (w 0x330c4708c3d1b62 0x10a41b1887d1196 0x1d4401f889d17ae 0x14042bf8789137e) (w 0x388c43785610ab6 0x66600680290332 0x22f446c8693118d 0xa413a822b0332)))) (q (q (q (w 0x134c3b284c1098a 0xacc3aa8475089e 0x135c00e844d07c2 0xb419081170152) (w 0x666247807501ca 0x15fc5eb803f06c5 0x3401484c30a02 0x18da13ac44f113e)) (q (w 0x156430a87c70d6e 0x9d446088bb118a 0x32942dc858f0b7a 0x123c01480a90332) (w 0x11d42278c2300ea 0xc8408b82b30eaa 0x2a626b80e5005a 0xa42e7806f0a2d))) (q (q (w 0x113c05486d9113e 0xb419081170eaa 0x1d6159807501ca 0x2f6c03a832117ed) (w 0x191a03ac4d70566 0x1c643e6819d1bd6 0x140c215879f0f32 0x75450e85510592)) (q (w 0x149c30181dd03fe 0x21bc29085fd1546 0x13c02889990b36 0xfec01484ff08f6) (w 0x26cc2278a4b00e6 0x744b889530016 0x126c52583fb1366 0xb40728075094a))))) (q (q (q (q (w 0x3945c3407589ae 0x66626b844d0153 0x29443f68dd710d1 0x219449a8deb10c2) (w 0x9d6431880d10be 0x16f430a8c7d1041 0x207418c85910ece 0x7942ae87ab0b5e)) (q (w 0x30240d9819c8567 0xaca18cc81f1196 0x156c3a881e5135a 0x231c0d989228567) (w 0x21b428041b39036 0x6cc15988768643 0x1f1c37d82750632 0x21bc65585590ac2))) (q (q (w 0x664002844718a6 0xb4247802912e2 0x167424d84d709a6 0xc820ccc075094a) (w 0xc6408382b31012 0x123c437800b0366 0x158437d84d301ca 0x9d64a585f08367)) (q (w 0x5143798535172d 0x9d440e88db1192 0x1e4c32f82c7058a 0x299c2ae87d90ab2) (w 0x15fc01f8a970abe 0x3408388090a02 0x2c014859d194a 0xa405481b310ee)))) (q (q (q (w 0xf8428280e5091e 0x126c1f7839f0776 0x6641fe8c23194a 0x129401680750b3a) (w 0x290c4a3800a828b 0xff424d80e5028a 0x2a422541458332 0x126c26b814512a6)) (q (w 0x215a0a2c19907fa 0x17c4162822b1536 0x28243ec8a670cbe 0x218c430855d0abe) (w 0x308c652814510aa 0x6641f0851907fa 0x123c01484a50b3a 0x51603a802d01ca))) (q (q (w 0x21d20ccc333052d 0x39a20d9c87b0f0e 0x32ac326809f0666 0xccc62a42758b3a) (w 0x9d4102809f0567 0x21042bf42759902 0x242c65582048633 0x37d418c42058046)) (q (w 0x113402b81cf040a 0x285c13a8a1f011e 0xa46408023022e 0x16740728859005a) (w 0x1304262839d00ea 0x51426984d70eca 0x69c01c8df4840b 0x66604f819884eb)))))) (q (q (q (q (q (w 0xc6649081cf1235 0x62c01c80470899 0x10341c78d1c8643 0xc8442081ad033e) (w 0xa418c81a710ee 0xc6602787ac835b 0x158437d8789035a 0x1408b819910de)) (q (w 0x39442c848f0052 0x135c3b284c1098a 0x1d4102814509a6 0x2b940054199805a) (w 0x3940cc81ad8812 0x134c26b8765073a 0x6b20ccc075028a 0x135c3b2839d01ca))) (q (q (w 0x6b603a814509a6 0x15fc09880591535 0x1404039844d0052 0x6640d686a70052) (w 0x3943b284c50982 0x51426b84d3005a 0x23bc175419990b2 0x21bc43680790106)) (q (w 0xd0401e80291a32 0x156c2bf85010ea2 0x199c1b241ad8052 0x1641eb8bd3040b) (w 0xbae680844d15e2 0x27c02882051955 0x6b418c82eb000a 0x127442c84d316c2)))) (q (q (q (w 0x6b601684d70332 0x21ba102c02906b5 0x1bec03989210566 0x1401485610a02) (w 0x228c1a48b928567 0x156c3a883111112 0x6cc5e9858f0afe 0x31c1f083d703ba)) (q (w 0xa404f8c5301f6 0x12744a982b3091e 0x21bc58689208367 0x6b410289530366) (w 0x1d40a284d30052 0x135c0cc849d10b2 0x254c66841ad805a 0x6ce0d68199093a))) (q (q (w 0xfcc026810b073d 0x3344085c08f088e 0x135c0cc849d0366 0x69c0728005022e) (w 0x42a0d6c02d035a 0x41c404410b92a6 0x1cc5bc41b38016 0x6cc102c0290a02)) (q (w 0x1d40a284d701ca 0x8120d9c1ad10b2 0x216403a814509ae 0x135c2254075835a) (w 0x12740d98953028b 0x745af41998332 0x1d603a80e50332 0x2de40ccccfb0895))))) (q (q (q (q (w 0x1d426b80e5170e 0x1b45c08c28835b 0x26c42398297047e 0x256c0b584c508d6) (w 0x1134525895b02da 0x2292036c44b0d9e 0x113c01481271446 0x49e2dc85bd08e2)) (q (w 0x21bc09386e10625 0x6b4054844b00da 0x135c07280291846 0x32ac18a406d80ea) (w 0x293a054c86f0b3a 0x244422641278b36 0x7fc2dc416d87fe 0x113450e812703aa))) (q (q (w 0x4bc05483ff02da 0x5ac2c5849d098a 0x1b84371862908d6 0x1d426b84d30dba) (w 0xb40368005022e 0x24f462a40a981ca 0x11c424e859d0dc2 0x314c225805902d6)) (q (w 0x14054847b013e 0xb426b807500da 0x3944e38a4c805b 0x2222036c58b005a) (w 0x1d440828a731bf6 0x1d6014802d0ab6 0x1d2054c4d717fd 0x2c0c03688770dc2)))) (q (q (q (w 0x2dbc04e814480db 0x44c036802d128e 0x2bf4455406d805a 0x227c45188a51112) (w 0x44c01640759086 0x516036889e825f 0x112c22786df11d5 0x10c44ed814509ae)) (q (w 0xb20b6c02d01ca 0x2a8468b41ad8c6a 0x123c187889d1cd6 0x6cc0f288a08367) (w 0x6ce2ae898b10ee 0x6cc102cc5510dd 0x274088812f0052 0x27320d9c02d035a))) (q (q (w 0x32ac1eb834f0f92 0x1d1c18742b397a6 0x33840c88a730a4e 0x21dc19b80df14be) (w 0x273454a82b703a2 0x274014834f14c2 0x23aa0e8c49d089e 0x7440ff821719c2)) (q (w 0x198424e8af10662 0x113c0ee82b30b3a 0x3940d98be1018e 0x134c088812f00da) (w 0x16401681ad013a 0xffc02b83f3009a 0x5141f081ad07fa 0x1b6016810502da))))))) (q (q (q (q (q (q (w 0x394226801d13ad 0x1b6016806d09ae 0x6b403681a70151 0x13c44a4402d805a) (w 0xb460c406d89aa 0x31e0258e268153 0xda097c7370cd9 0x3c640c74145895a)) (q (w 0x1f4643416d80ca 0x101a03ec2810ab6 0x163c32241ad8956 0x16641e041b38bda) (w 0xcb4011871083a3 0x66c0ba805c83ff 0x158438386fb0166 0x1824303876b0e02))) (q (q (w 0xa7c1e584b70c76 0x1f4c38c819c80bb 0x209c286842b00ba 0x2ce0168b1e80bb) (w 0x2ecc059417589b6 0xb343278a20842f 0x2f544b8429f814a 0xe7c26584128567)) (q (w 0x165c3ba878d1286 0x2cc1d882b2859b 0x201c56642b387f6 0x2522175c5970166) (w 0x4e2189c0a50766 0x2eac0ed43158db2 0x2c3c12389a71a0e 0x19c443343198b2e)))) (q (q (q (w 0xcc650885e68643 0xcde293844f0ad9 0x269214ac2a90529 0x29aa1a4c0b311e2) (w 0x7de0fb874b0f96 0x7c60ff81f103b5 0x165c37184f51901 0x32020ffc00505ce)) (q (w 0x1b8c36e84f50fbe 0x7fc2cb8c9d05ce 0x20141cd876083ff 0xbe466c86210dc2) (w 0x86c2cb86690b66 0x127425882e70efe 0x176418b86c285f3 0x332417c839f1aca))) (q (q (w 0x1dfc17385970962 0xe6447942f983fe 0x26d43d48d650bc6 0x1ef413482d313c6) (w 0x86c2cb82f900b2 0x7fe0ff82e70efe 0xb9c2cb8c0b1901 0x7fe37086e303fe)) (q (w 0x86e0ff85971ac5 0x260c4b54269893a 0x7546cc85e3062e 0x332425886e30c5a) (w 0x165c10d87a90736 0x3572134c2690dc2 0x18b46f4829303aa 0xb7c20284430dc6))))) (q (q (q (q (w 0x279425882690012 0x1ea41cd81ff1992 0x1b7437085970436 0xedc254800a8437) (w 0x1b740ff86e10ec2 0x9a610d87bd00b2 0x2b5c0ed8b4718b9 0x1b8416f82d91abe)) (q (w 0x110c1da87250016 0xe743d48b190dc6 0x1ef402c82690736 0x9a610d81ff0b2e) (w 0x1b741ce86e311e5 0x86e10d82690be6 0x7fc37084d70ec1 0x291a0ffc21b0dba))) (q (q (w 0x66a10dc0550096 0xa520cdc081027e 0x30dc439426983de 0xa454b8b928527) (w 0x9ac15842958bca 0x5445c342d39572 0x7541c08e3d029a 0xe6413b82d303ae)) (q (w 0x1b8c36e81c900d2 0x75c5c68ab885bf 0x72437182df1692 0x1a41ce839904ee) (w 0xb7e0a88a348393 0x2cf41fd8e4d1ce5 0xd3e1fd869c85f3 0x20b440981af10b1)))) (q (q (q (w 0x228c3398c10835f 0xd6e454889d1156 0xd8e05983db17a5 0x12945228a8f0bcd) (w 0x168c1df869e8777 0x166447443cb8b8a 0xf6e1bc836087b3 0xaa432886db0c55)) (q (w 0x254c47e43dd83aa 0xb9e1db82e687e7 0x136404785e70845 0xb9a202c44d088a) (w 0xa455042e78046 0x2cc27e893c8813 0x2ac43be8c74881b 0x165c02b8cb88827))) (q (q (w 0x9c202bc24b13ca 0x1ce44af42718496 0x108e014886f11b6 0x1562214c59111b5) (w 0xa428544438052 0x11ee0df8e60888f 0x2c2a24ac48f1699 0xa414244ad8b0a)) (q (w 0xa0e0148282850b 0x67a0cec0290339 0xa4186419f8052 0xc3e014830e861b) (w 0xc42185c0290615 0xa428743118052 0x12f60148ad0896b 0x2ad2260c0290aad)))))) (q (q (q (q (q (w 0xa45a544c38052 0x1356014855c89a7 0x28f226fc0290afd 0xa42e844e58052) (w 0xe1601483848a03 0x15b2281c0290c29 0xa437b450b8052 0x143e014872a8a1b)) (q (w 0x1d5a28bc0290e75 0xa43f645198052 0xa0601482808a57 0x12ea2abc0290ad1) (w 0xa442744bb8052 0x156e01488508ab3 0x24ba2aec0291259 0xa474d455f8052))) (q (q (w 0x50e01481428ac3 0x2b522b4c0291839 0xa45c9456d8052 0xad601482b48aff) (w 0x1972092c0290249 0xa456c458b8052 0x16be014867a8b47 0x10a1aac02906a9)) (q (w 0xa44c640438052 0x17160148a228b73 0x253a1dec0290779 0xa45eb45cf8052) (w 0x115e01484568ba3 0x22f0c0290ca9 0xa415d40018052 0x178e0148b128577)))) (q (q (q (w 0x892020c0290081 0xa414842258052 0x17b601486ee8523 0x1f2131c02904c5) (w 0xa40d0407d8052 0x17c6014870e8343 0x1d3a2f9c02916a9 0xa422d46158052)) (q (w 0x185e0148b7e88b7 0x15ba310c02913f1 0xa42b1456f8052 0x18ae0148a388ac7) (w 0x2d4205cc0290171 0xa402e46358052 0xcde014833680bb 0xd6a0cdc0290335))) (q (q (w 0xb7c3a640298052 0xc4e189886e85bf 0x9b21adc1951905 0x342430e426d83b2) (w 0x6e60dc89588c3b 0x149204ac3070129 0xff40ae8647805a 0x227c03c805c8c9b)) (q (w 0x17640988a310b2 0x1a721e3c3c7120d 0xff447a464f87fa 0x2a1232ac64f009e) (w 0x19340048c1f084a 0x54c21881f3094a 0x3a34591465d8c9e 0x734321825b195e))))) (q (q (q (q (w 0x16646b585fd0212 0x15432e839f0f46 0x298c1fe8a55009e 0x240a98c1f0caa) (w 0x10c40f9864f094a 0x193c02787e90c9a 0x12fc63c41cd87fa 0x12fe1d880b30e0a)) (q (w 0x1bec42c8d0d0339 0x2acc039809d18ea 0x49466a888e8c87 0x1b7c783412590be) (w 0x193e00280710d5a 0x209432781130249 0x113c521849b081e 0x2a2455985390892))) (q (q (w 0x49632183fd097e 0xff4092802d0f39 0x20442c3880a824b 0x3d0c0ee8924897f) (w 0x314c50082970742 0x15409281cd07fa 0x9ec31d4587809e 0x35ac4838603089e)) (q (w 0x1f3445186fb0bfa 0x1db43fa8ce918ea 0x229444488591086 0x4941fe858710de) (w 0x13c02a8131091a 0x6c064458782ba 0x37d40d581a908e6 0x1240ae8587034e)))) (q (q (q (w 0x98c434401b809e 0x37d443588630dc2 0x69c6c481a5114a 0x2740d5426386b6) (w 0x4940e68263011e 0x22241e3884284c7 0x1cc04e8859078f 0xbc4246801b04c6)) (q (w 0x27c646401b8036 0xe641d48404813b 0x6c01683fd081e 0x118c44f401b824a) (w 0x2294437881300ba 0x3234249808f16be 0x494326803d0012 0x14841a480051b3e))) (q (q (w 0x27400d816307fa 0x6e1fe801b02c6 0x136202ec3fd0c8d 0x15341d4844b07aa) (w 0xb428d408f8a2a 0x6c0e683fd011e 0x80a00dc05d009e 0x212443b408f83aa)) (q (w 0x15462a409d9112 0x27c1fe87e9000a 0x27c1fe8c8d0036 0x330c03c8614824b) (w 0x217a0e6c3371032 0x2acc16481cd0d5a 0xae417181d9143a 0x2c6c2a482870a4e)))))))) (q (q (q (q (q (q (q (w 0x113c43b8945094a 0x17f46b5859b15ba 0x6c1fe800909fe 0x154098812510de) (w 0x5740b1804f02a6 0x25cc43541cd80ba 0x206a131c85f107e 0x16e440e88ef070a)) (q (w 0x295463a86fb04c6 0x113c52188e90936 0xb2447a84490742 0xff4559844d0a72) (w 0x13c0a981310036 0x166402e815d02c6 0xa1e092886f039a 0x1740b181cd07b1))) (q (q (w 0xe9c1c242c98036 0x25d40f286f30b82 0xbc64e488951122 0x23a219bc13109bd) (w 0x215443188571392 0xb1c18843a78b32 0x224c04181e505e2 0x1d4459d86a91122)) (q (w 0xb2426a87ab05fe 0x73414383a710ee 0x21bc00d803d0862 0x5740b18131024a) (w 0x17402787e900ba 0x39b4005401b87fa 0x129428f405d8036 0x57656388e8824b)))) (q (q (q (w 0x36ac2f5825919c9 0x168431c41cd87ce 0x96622182810f8e 0x291a143c0911099) (w 0x1b02164ccd701e2 0x229212fc36b04be 0x1afc00542f18556 0x25aa080c9c50202)) (q (w 0xdf405e43a78b2e 0x2a05ec71719ae 0x32406583a980be 0x34ec38b871b034e) (w 0x334423c857519a2 0x11642e740cb8aea 0xff630282b487b3 0xe32020c0410ac5))) (q (q (w 0x28fa1c6c52d14ae 0x360a047c251011e 0x92475e425189ee 0x103e3a882fe880b) (w 0x124e059870d16ad 0x1bca27fccc510dd 0xe9421f45158276 0x1ae421e451b810a)) (q (w 0x50444445398aca 0x1b9c17e4141913a 0x10e421d8011077e 0xbf60cd813b0a12) (w 0x334221cc52d0ad1 0xaac065443b8546 0x152629685168197 0x19b22a6c1e5061d))))) (q (q (q (q (w 0x21ba16cc2d90b92 0x36cc594456594ee 0x14c4421458789da 0x330c18745a18a2e) (w 0x170666180b88b73 0x185659d8ef90d51 0xc42321c4a90cd9 0x1d0c50c464783ba)) (q (w 0x1b4059464d8a4e 0x223c77f82fe80db 0x11744b1464f9192 0x204c452889d1146) (w 0x10b403989db1112 0x204c0da88428cab 0x198651f886e8cbb 0x444334c10717ed))) (q (q (w 0x1a4e08381a88cf7 0x19ee088867b0a8e 0x21bc07b81c9141d 0x3140668091171a) (w 0x1a427686e3000e 0x13dc0d481af0bce 0x4440d3867b0b1a 0x1a458888fa8cf7)) (q (w 0x19a400b867a8d5f 0x69c57f40178222 0x251c16583d08cf7 0x4541d7803107be) (w 0x6bc2c68553187e 0x44400381a717ee 0x4443498107002e 0x244c034867a8063)))) (q (q (q (w 0xc427b8cd11bea 0x3dc47d42cb8222 0x2444378b8d0392 0x13b400380c5019a) (w 0x1b8c0d780691b66 0x69c5fb80310bce 0x72608882cb0352 0x256c2058f33085d)) (q (w 0xac40ed86af1daa 0x6400a8ab904da 0x1b8c3aa81c9005e 0x13cc2f38db300d2) (w 0x6a40d786dd09da 0x5c01882cb17ee 0x560888005034e 0x22744518a970d61))) (q (q (w 0x22a200bc59d197e 0x273c2c785030ce6 0x12742628b2d002e 0x22ac570848f0936) (w 0x30fc27686dd1136 0x34f423b84730902 0x6a40d786e108fa 0x41c00a8111034e)) (q (w 0x227200ac1110cd2 0x5e63a877d19ba 0x666fa8015131d 0x200445085d516cd) (w 0x21bc0398299181a 0x11e406580c5019a 0x54005805f034e 0x33445fb80351bea)))))) (q (q (q (q (q (w 0xe8452d402f860e 0x1cc14c843d0c7a 0x2282018c0c5019a 0x26fc4008285165e) (w 0x9e418840cb85fe 0x32a0e4c85903c6 0xbfc3a881c919c6 0xd2c1b382c88197)) (q (w 0x21bc1f2822b144a 0xc41eb83cd0196 0x1bf401788a508b2 0x31d417f87c70efa) (w 0x69c162889f0b6e 0x54005805f1112 0x33445fb80351bea 0x42443b402f9136))) (q (q (w 0x244c2a5802f0063 0x2aa45fb8bb10a9e 0x2c0a980190036 0x2fdc07f8df5002a) (w 0x53c3e288aa8033 0x22aa017cdf5094e 0xbc0058153197a 0x666fa80150032)) (q (w 0x21c1628b250171 0x8c4084850d10ee 0x113c14c8cd710de 0xe7c01a80c50186) (w 0x3cc44d88a30b3a 0x14c1fb812501e2 0x9d400d81530802 0x22ac005855100be)))) (q (q (q (w 0x2fdc00a81a7005e 0xf844448cd11bea 0x3c4520402f8032 0x32e02f81cf031e) (w 0x31406183cd182e 0x3b74489839f006a 0x69c02f805307ee 0x1ad46688df517ee)) (q (w 0x26445fb8015173e 0x546fa8019005e 0xbe00a800a8033 0x63c0e4c3670c69) (w 0x1b8436e8521009a 0x69c3718153024a 0x6401785471a8a 0x3fc0d4404d8582))) (q (q (w 0x54c2a38bb682a7 0x6600c804d094e 0x204a026c01502b1 0x41441681b5194e) (w 0x43400a88430016 0x151c56f4153834e 0x5402681530016 0xba026c1a7021a)) (q (w 0x54e00c802f821a 0x4140d38ca70865 0x6600c804d02a6 0x2122026c1051681) (w 0x214c0264153891a 0x32410f803a809b 0x414219403b818a 0x1974416404d809a))))) (q (q (q (q (w 0x11741de41b5820a 0x14c32a8ab70b36 0x23b401b889b1d7e 0x36744e28d9b10de) (w 0x5440988a50016 0x6d461f81a7021a 0x69c2f386e30b1a 0x51c032858683c7)) (q (w 0x4342c6800b09ee 0x78c00a81a70aaa 0x1b8c2434065836a 0x366c0238585020a) (w 0x69c0178147138a 0x13400c81b500ca 0x22a42d088aa805f 0x7fc5754065913a))) (q (q (w 0x22240dd809d093a 0x11f4240801906de 0x44c737848d1a7a 0x28c423b85e70dba) (w 0xea0a3c04d005e 0x163454c8d2f0092 0x18c01d40498116 0x39bc02484f30bce)) (q (w 0x22c00a86dd020a 0x11cc0a34049834e 0x1340178a310092 0x273c31a402f8032) (w 0x2cb40c583670d36 0x34cc24e84c502d2 0x6a40048019034e 0x17fc31a4049805e)))) (q (q (q (w 0x5a459683670d36 0x6a40d3849d098a 0x2401780191ad2 0x27c4558406380aa) (w 0xe8443788590c2e 0x18c57584d91402 0xbc44d813100aa 0xe04520806080c7)) (q (w 0x18c0c7818b0602 0xbc0d4805f034e 0x18d400088a280c3 0x167c42c8889113a) (w 0x13141c08aeb1436 0x62c43783670602 0x2f9448f808d031e 0x124183806100e6))) (q (q (w 0x1b742a986e100be 0xbc00c81a70352 0x2423e8481089e 0x623b85e71a7a) (w 0x215a024c4131165 0x218a030c8490c2a 0x222a031c85719d2 0x124674899b0522)) (q (w 0x127426c83a100c6 0x4c4017801500c2 0xbec128404990ee 0x270459a8381017e) (w 0x154c07981cf0dba 0x12443740619a7a 0x1542fe810900c2 0x5a40e78b2d06ce))))))) (q (q (q (q (q (q (w 0x69c2a980f3044e 0x1204227802f0032 0x11dc2f38d3d0012 0xbc16080010dba) (w 0x12601782c08003 0x2e3a030c0151521 0x19b407780e10cde 0x1b7424e8b1d0016)) (q (w 0x540d380371a7a 0x18e00080490032 0x212407783670319 0x5040058d3d187e) (w 0x640d388591112 0xbc030887708fa 0x40248063002a 0x204c03d86a88003))) (q (q (w 0x226c00c88590282 0x6bc018802f0002 0x3c0a000c02f0002 0xa44451404986fe) (w 0x18e24e84d880c3 0x360a045c28f10dd 0x2fe66b80bf1c56 0x80c077c4b11145)) (q (w 0x154263828f07ce 0x120c0c584270262 0x30c01980350242 0x2fdc0d3808d017e) (w 0x33446fa805f1136 0x51e209811c817f 0xbc00080ff17ed 0x1b4c0788686831b)))) (q (q (q (w 0x274455836702d2 0x2a742698b090a5a 0x227c44e8df5034e 0x136c42c80190282) (w 0xbc5fb84fd09f6 0x258c07788a0836b 0x335c4378ce30abe 0x2f9402a86950532)) (q (w 0x5a463380f1025a 0x22744448bf7034e 0x33446fa805f1136 0x20145b4874481df) (w 0x95431086fe825b 0x1fd42e2820f0df6 0x156443b8c750e7a 0x22a445081030b7e))) (q (q (w 0x22ac05e86948377 0x1aa4296886f00e6 0x4ac09184d319d2 0x228c2478b0910ee) (w 0xd9c0dd8805025a 0x222422781b501de 0x640a0889f113a 0x226c23c88a510b2)) (q (w 0x634005805f007a 0x136c6688df5002a 0x13f445488f109f6 0x45fb8913084e) (w 0x1ef403040bd805e 0x21bc1248bfc80c3 0xe8414884131146 0x2fdc2278913017a))))) (q (q (q (q (w 0x216444d8019113a 0xbc000818d0016 0x82c18840bd802a 0xa441778751046e) (w 0x5f422d825705fe 0x21dc04e82c50c2a 0x216400c81410212 0x10742138061005e)) (q (w 0xe841e683b9073e 0x22744448bf7089e 0x2c01e80191136 0x540178001031a) (w 0x9241f0860080c3 0x1d14263886f0b2e 0x31d4354878919c6 0x216400c8141113a))) (q (q (w 0x21dc00a818d0016 0xbc0008bf70212 0x18405e84d9091e 0x22a42c7838a81df) (w 0xf8421b80bf0c02 0x1d14263886f0492 0x1aa43c487ab19c6 0x123c0778c7509aa)) (q (w 0x50444e803709b2 0x334423c88590032 0x540c6800b1136 0x2f4030810910ee) (w 0x1d94017800117ee 0x18600c80bd00c2 0x125c271862107d1 0x3b4c19a84991152)))) (q (q (q (w 0x1bec44e85270dbe 0x42404e40bd9312 0x69c0b4836717ee 0x37d442c80190282) (w 0x2f463a40bf805e 0x50444f8889017e 0x2da401788590032 0x3cc257889b01fe)) (q (w 0x2f60178df517ee 0x2c541b386710aad 0x127407f81691156 0x120c05e80370f22) (w 0xe6c1ce84f101e6 0x37d444e889f00c2 0x640d3800117ee 0xfaa000c44f005e))) (q (q (w 0x16fc27185011746 0xba4105832880c3 0xae417184c10622 0x18445486850cda) (w 0x1d4455d849904be 0x26244cb89c30f8e 0x318422182ff0f12 0x14b401e887718ea)) (q (w 0x3fc4558ba10212 0x10c42278791093a 0x46444e88891bea 0x227c4508953095e) (w 0x229442c80190282 0x2fdc23489130166 0x40178cd108ea 0xe3c0f38cda80c3)))))) (q (q (q (q (q (w 0x18040cf8877124a 0x86c26c81090742 0xf841b3848f092e 0x2aec01e85e10286) (w 0x3fc455800b0a5a 0x227444480150db2 0x2fdc0798cd1015e 0x640a0889f1bea)) (q (w 0x1e2437d859b10b2 0x2f601788a118ea 0x22744558dd30051 0x3fc0b44029913e) (w 0x180c11580290b9a 0x27431b817d06ce 0x22a408185bf10ee 0x31d43e38789017a))) (q (q (w 0x50445280610886 0x540d38859113e 0x2224218844f0032 0x254c079846f08ea) (w 0x244c05988a11bea 0x45fb8cd108d2 0x140449f4029805e 0x22ac3fa8a030456)) (q (w 0x216444481411142 0x5a4596803906ce 0x5ac36e8c3f01e6 0x13dc07f80b30016) (w 0x11ac0d781ab114a 0xa4239847108ca 0x540d3844f0002 0x30fa000c02f0032)))) (q (q (q (w 0x13dc014c58d0152 0x69c0d78cd10356 0x2a461f82c080c3 0xbc00081a70b1a) (w 0x2f641d886e813b 0xf8407f8b5f0891 0x2fe63a8789160a 0x400a852710b2)) (q (w 0x27400c889d1112 0x5405f40ef805e 0x1f844248680817f 0x97436986f506ce) (w 0x19c418e831f0c06 0x16fc48b85590c6e 0x22ac36d88a51826 0x15e429685290aee))) (q (q (w 0x110c05f87c70fca 0x227c0a080f510ee 0x2224000801510b2 0x22844548019113a) (w 0x276077802f013a 0x227a05fc09910dd 0x13dc454801500e2 0x163c66440ef813a)) (q (w 0xe844b685a90456 0x1eac48483f100e6 0x18aa096c1e509aa 0x4b445189651dd2) (w 0x26fc077887703ca 0x22240d3886f05fe 0x13c41cf80691142 0x37d4000806109f6))))) (q (q (q (q (w 0x3be017809d09ee 0x1d240ed837d0dc9 0xf3c01982ab0876 0x3bc04c80c50192) (w 0x1a400c81a71a3e 0x18427d84f1073e 0x27427b8df50002 0x7541c0409d805e)) (q (w 0x1d2404c82d303ae 0x1554034832b1a3e 0x179c01440ef8732 0x6a436e86e301de) (w 0x69c030809d17ee 0xa6000802f0032 0x19cc34f8a031141 0x22744198780813b))) (q (q (w 0x163477b8ef50a4e 0x1f9404e84db0236 0x19cc63a84430f12 0x37a08dc6e3034e) (w 0xec5f2818b0d5e 0x179c38980690952 0xdc2c684ed09e6 0x6400a85990236)) (q (w 0x1b7441688ab1136 0x6bc0d481a70002 0xbc454802917ee 0x46e593818a81bf) (w 0x219a096c00b17ca 0xec09680db0e6e 0x13b427985e700d2 0x6400a80370b1a)))) (q (q (q (w 0x69c00086dd0052 0xbc5fb81af0352 0x4b6301856881b7 0x136c2c683250a4e) (w 0x166c22187e5013a 0x22ac45480df01b6 0x640d38bf70dba 0x2760148001005e)) (q (w 0x2ce45b989151c85 0x31206dc58d064a 0x34ec43740df8752 0xea4066829913b2) (w 0x26fc06d80df00e6 0x3b3421f40db85fe 0x1ec59b40df899e 0x37e5c580df083e))) (q (q (w 0x1f7c1f080c110dd 0x216400580df1672 0x36c44e889b114a 0x1e244e180ff0212) (w 0x31841d083d30efa 0xe64697876518ea 0x1b7429389870142 0x69c27b858d0dc6)) (q (w 0x40178019002a 0x2862cd809d0052 0x1d92060c439113d 0x2c641cc839d0772) (w 0x304301859b002a 0x227445480291156 0x227a06dc0a10032 0x159c32d83430aae))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c53388a30b22 0x37e454867318c2 0x194415582ad0499 0x136c34f85bd0dca) (w 0x33442cd800101b6 0x30406f86030ce6 0x110c3f288ab1152 0x2274014889b1142)) (q (w 0xbc05088890032 0x19dc33a89368183 0x21dc16281e10cb6 0x182457983a30212) (w 0x13543d585910c0e 0x2c641fc8ba081b7 0x36c2f540df8bee 0x227a06dc59107ce))) (q (q (w 0x227a0c6c5bf19be 0x228c06f86031586 0x22742cd85bf01b6 0x299c22187c71152) (w 0x226c4508c610fae 0xa404e80a11112 0x30436d88a50032 0x1cc400886e8143)) (q (w 0x334062829919ae 0x30602f80f10242 0x232c48084350c6d 0x14b435486030c36) (w 0x228c1cf8ced085e 0x1274263814307ce 0x31d43c4889d091e 0x36e45584430f8e)))) (q (q (q (w 0x12406d812b15d5 0x2f940628033006a 0x62c0c980390262 0x17c08488770182) (w 0x334444d88a10016 0x5c40008015034e 0x3fc00c8037005e 0x2cac014809d0142)) (q (w 0xa404e80a1006e 0xa60008019034e 0x73c5208be50191 0x21da04ec05f02d2) (w 0x2860d381090182 0x3340628be50195 0x2840c540c180be 0x2c02f88a117ca))) (q (q (w 0x2fdc00c8df5002a 0x401486e119a2 0x272050c02f034e 0x80c0908297171a) (w 0x32406580550212 0x6406080330142 0x17c36c86df17ee 0x33446fa80150016)) (q (w 0x69c00080290dc2 0x4a45e0409d805e 0x2c5c1cf80330996 0x27477781491a3e) (w 0x37d400c80150016 0x1b845fb84fd19a2 0x1b7c01781a70002 0x2fdc07f80290db2))))) (q (q (q (q (w 0xa601780290dc2 0x163401b81790581 0x40178019034e 0x21ba04ec0290166) (w 0xf2431b40a18ffa 0xf8c6d284eb0c06 0x1e243e38491066a 0x110c0a184d30456)) (q (w 0x42443b817d18ea 0x1b944528ccb0d32 0x226c44e88890232 0xdc3df85cd0a4e) (w 0x216400c81411bea 0x2cc04e889f005e 0x1bec0cf40db8052 0x22a42b78c75010a))) (q (q (w 0x36a06fc89f10b2 0x21640a080df0dbe 0x6444e8527006e 0xa4059809d1136) (w 0xd9c42440db805e 0x37e0c581690262 0x2f9421786cb031d 0x48406280c100a6)) (q (w 0x40d380f3073e 0x5407f800b00be 0xbc04e8cd11bea 0xa400c87bf01b6) (w 0x69c084887701be 0x2c02f88890032 0x33446fa801501fe 0x37e06d802f013a)))) (q (q (q (w 0x21ba094c78500c5 0x3ccc3ac81438556 0x4a41cf842f0c06 0x1240ed83e70606) (w 0xcc01a826b1146 0xd9c06280c913ca 0x5a40988be500aa 0x40d3818b04ea)) (q (w 0x226c00c889d1112 0x2c02f80290166 0x33446fa801501fe 0x37c06d802f013a) (w 0x193c22c89628253 0x279415788a30846 0x14c028804910de 0x30414c8cd700e6))) (q (q (w 0x69c09080cd018a 0x6444e88890002 0x17c01480b31136 0x334400a80ff0016) (w 0x4a407880df01b6 0x126017809d1bea 0x76c1cf826f1db1 0x3140648033006a)) (q (w 0x3cc0248c6717ca 0x17c06d812901e2 0x2746fa8cd10016 0xbc00c8015034e) (w 0x622024c0ff0002 0x4ac0628be50246 0x17c00c8001034e 0x37d400a80ff0016)))))) (q (q (q (q (q (w 0xbc02484f719a2 0x17345f588aa8183 0x228a064cdf50a4e 0x32c301861f14ca) (w 0x270c064842f0e2a 0x22240d38c6114ce 0x3266688df500be 0x228c30182990f6d)) (q (w 0xdc4f2842f0e2a 0x2f9444d886f0192 0x2d7c0298051011a 0x2224014800100e6) (w 0x13ec1cf8019113a 0x17c27e88a909e2 0x37d400a80ff0016 0xbc02484f719a2))) (q (q (w 0x312060c0c106ce 0x2c02f80c10256 0x12427b8df519a2 0xbc00a81a701fe) (w 0x13c08d40498002 0x32608e8e6a8183 0x102c21782730c4d 0x9dc06484b503fe)) (q (w 0x3bc0608749015a 0x36cc03486e30076 0x22a426d84ed09e6 0x1b7404e85e71156) (w 0x2fdc0d481af0dc2 0xbc00080290092 0x600a81a70032 0x3b8a00cc5470775)))) (q (q (q (w 0x2c01a85fb00a6 0x49434e80ff1762 0x2fdc00a81a702aa 0xa60008cd11bea) (w 0xfcc02f8037031d 0xbe00081a702a2 0x2fdc01dc015173d 0x1240a88c328093)) (q (w 0x2e204ec0011bea 0x279443788a103ca 0x3066688df507ca 0x13642e0848f0811) (w 0x21bc23c83cd00ae 0x244c1cf8b4f018a 0x3041f083f900a6 0x76c019809d0572))) (q (q (w 0xdec1bb83731156 0x22745fb81a7005e 0x92c668805f0052 0x1240a8872910ee) (w 0x3722017c0011bea 0xdc1bb83ff036e 0x3cc3c886a70312 0x2fdc0d3824b005e)) (q (w 0x17c00081510052 0xbe6688df50092 0x20045ec83ad1141 0xa641108913073e) (w 0x21dc0d380cd085e 0x1cc1f2886f05be 0x76c01986a701e6 0xdc633837706e6))))) (q (q (q (q (w 0x2400a805b16be 0x12402f81510052 0x33445fb80011bea 0x270c7a2889e813b) (w 0x2742278cdd0eee 0x228c44e88a50c4e 0xd9c44d8073005e 0x319c1bd88ab06ee)) (q (w 0x5402d8b5f006e 0x17c0a880290012 0x37d40008cd10092 0x11e415780cc813b) (w 0x3cc0ed8033013a 0x319c353837706e6 0x69c02d8b5f006e 0x240148bf7002a))) (q (q (w 0x12402f800102a2 0x62202dccd11bea 0x2d204ec0f106e6 0x21c1b3837b19da) (w 0xdc1f3850d18ce 0x2c1c07989531136 0xabc10e844f114a 0xcc51280c50532)) (q (w 0x914028886f03b6 0xa444e822b0482 0x17c04e802f1146 0x37d4024815119a2) (w 0x21e0d3800117ee 0x8744a980f3160d 0xcc06280c30806 0x3cc543810a816b)))) (q (q (q (w 0x63c0c4816d006e 0x14c05a81db06ee 0xbc04e808700b6 0xa4024815100be) (w 0x37d45fb8001034e 0x9041b0402999a2 0xddc076800b02a2 0x400a81a700ce)) (q (w 0xbe6688df517ee 0x5440048a9b0051 0x2fdc08480011bea 0x228437487be8093) (w 0xa0429581e51156 0x41ea810910ee 0x113c0148df517ee 0xdec29588aa8053))) (q (q (w 0xa41cf842518ce 0x113c58388a501e6 0x31414c82af043a 0x144512886f1146) (w 0x8ac122824b00b2 0x2740ed80330092 0x2fdc00081a702a2 0x2e7c0178cd11bea)) (q (w 0x2e7a014cbf7002a 0x37d4668802900be 0x145a014c01517ee 0xa24056402f8a4e) (w 0x2a41e98aad095a 0x542c68c3f030e 0xd7c07284d906ca 0x69c000814d01c6))))))) (q (q (q (q (q (q (w 0xec0d481af0052 0x15b44f688a28067 0x34f426886710d22 0xcc23985851882) (w 0xd7c1b380d901ca 0x53471a88a501c6 0x22ac37086e30002 0xec0d481af0dba)) (q (w 0x36447d40338052 0x2c0a680330bce 0x5401d81a9035e 0x46a019c0290002) (w 0xee02f84ed1b66 0x16340c584c51a79 0x154c05481448093 0x1260248c3f0a8e))) (q (q (w 0x228430080431145 0x14444d80370b36 0x2a41d68073122a 0x149c2c28c3f155a) (w 0x1245ac889d09b2 0x240a8805f0076 0xcc0d78001034e 0x10e01481190352)) (q (w 0x11cc62081471135 0xe84021858d089e 0xec0248d3309b2 0x6a40d7815100be) (w 0xa400081a70232 0xee42c80330012 0x73c2c680f31a79 0xdc0288a9a8087)))) (q (q (q (w 0x30fc01a80a9018a 0x2d6408480430b0a 0x69c0a8805f0092 0x13dc01980090002) (w 0x4b434d40358052 0x228c12582711536 0x22a445286730ab6 0x2400086e10dc6)) (q (w 0xd6c01986dd1156 0x20b401a817110b2 0x10e29380290076 0xcd42b486031b49) (w 0x2a6c0b1889d0a62 0x5dc2ad40498012 0x12412588a30c6a 0x31843c489c302e6))) (q (q (w 0x226c454867318ea 0x1b8c0e586e1114a 0x5c41ad88430086 0x436e88ab006a) (w 0x20b427b88590066 0x340a01ac0290076 0x21bc45181850e66 0x10e11582450496)) (q (w 0x17b44e98125002d 0x204c22e807b1146 0xd9c37088a9114a 0x22ac44d804306c2) (w 0xa442c86e30dba 0x401a81ab02a2 0x34a426c40178066 0x15a024c3650212))))) (q (q (q (q (w 0x1f5c3d5838b01f2 0xe8421e87770ef2 0x5c138858f0092 0x1b8445483650572) (w 0x1ec0a884f70012 0x10c452881308ba 0x20b436e88ab1136 0xa442c86e30076)) (q (w 0x401980350356 0x140406388a2802f 0x3cc50180390316 0x5ac22785851142) (w 0x22ac00b80610166 0x1b8c0a886dd114a 0x20b427b80350356 0xa400081a70076))) (q (q (w 0x17a445240178066 0x4340ad81a50053 0x60008017034e 0x400a8a2f002d) (w 0x600b804d0dc6 0x162a00ac4a50b9d 0x21461d4017891e 0x1cc0f483108067)) (q (w 0xd617f8b710ea2 0xe1201cc5271299 0x21ba007c00f0022 0x8ec437403b854a) (w 0x126685886e8087 0x2162026c72710dd 0x21ba02bc89f00de 0x1b24437405b9a56)))) (q (q (q (w 0xa4c1bb887280bf 0x19e18c886e80c3 0x168a037cc6310dd 0x249c65840878262) (w 0x7a04ec5bd0d4a 0x1184385401f854a 0x2d638c819c815b 0x137a060ce0704c5)) (q (w 0x31600080c38282 0x272063c175088d 0x32945e984db03ba 0x1cc2d1409d8166) (w 0x1fa41ff8a348193 0x2cc1d883308197 0x1b426d80c881b7 0x14dc21540c98166))) (q (q (w 0x29244be40df88a2 0xf0418b8b1d14fa 0x396062859705ce 0x2afc039844f010d) (w 0x32c4d284db09f6 0xfec24980b30762 0x13743398612810f 0x154422386ad1156)) (q (w 0x1fc42908ac90a4e 0xf1c2db81310f26 0x17940ca8ce3044a 0x3b644d88a91112) (w 0x13ec1d6801709b1 0x19cc3ad88431762 0x21dc16286db1156 0x351447b40179112)))))) (q (q (q (q (q (w 0x1b6c455875b1086 0x22a4062801718b6 0x15c4448877058a 0x3140ca80ed01fa) (w 0x15a00bc62f113e 0x100448280fd1742 0xb340628195002e 0x35145d04017818a)) (q (w 0x1bec4168e811086 0x1ab463a84e70a4e 0x22a444480c50aba 0x5c452889f1996) (w 0x21c44f40179136 0x322043c0c5002e 0x13ec55f844f0262 0xfec05983b1134a))) (q (q (w 0x227c0ca808700ae 0x2a043c0c5002e 0xe246468c031596 0x6c043859701a2) (w 0x5e062801707f6 0x15144bc848d17d5 0x15d428285270a8e 0x53c3fd800a810f)) (q (w 0x163c547851f12ba 0xd3432d848f1086 0x1b7445586731476 0x1fc43ec86fd010e) (w 0x5c2db84d505fe 0x21dc16288a9018a 0x241443780fd1112 0x165c47480e50193)))) (q (q (q (w 0x5c06d80c50192 0x2efc2c040178002 0x15cc07e40c98832 0x137422a40e59136) (w 0x3b606f8ac90ed6 0x2b8c0768e570619 0x119c077c2c50ce6 0x13544c580e510ee)) (q (w 0x226c22187930fe2 0x5c44488a91146 0x3ce288853e81e3 0x157424584dd0192) (w 0x21dc07780f1114a 0x3142828ac901ca 0x228c45488890b3a 0x1f1c3c9889b113e))) (q (q (w 0x1df437d84430fe2 0x5c26a898b18ea 0x6c54840c98002 0x28a2077c59d03fa) (w 0x39ac3858913089e 0x314059809d09b6 0x222406480170b3a 0x3bc43b889f1152)) (q (w 0x400b80c50192 0x32600d8a34813b 0x137c29381310249 0x3be05984db088e) (w 0x2114078c94d0015 0x136c167887081fb 0x149c2a5854f13fa 0x3f6252811501fa))))) (q (q (q (q (w 0x2b8c30686710365 0x113c4a3410b845e 0x4c407084c30016 0x45a08cc0b309b6) (w 0x244c01181810642 0x4944fa8cb30a4e 0x129426d811912fa 0x46600d81950166)) (q (w 0x1a8c3388a8d0619 0x46e05984a509b6 0x3f424689dd1085 0x227c062809d0db6) (w 0x5c45188890462 0x4740ca8ce31136 0x3f4665801481fb 0x226c44f80c5013a))) (q (q (w 0x408e819519c6 0x137a00ac0c50192 0x3ca019cb710066 0x157424584dd16ee) (w 0x3b445586db114a 0x1414474858f0066 0x31d437d88a31112 0x226c5648c6114ce)) (q (w 0x27400084430f26 0x227c00b88a9018a 0x39ac08c40f3802a 0x54079801b1742) (w 0x31404e88a9113e 0x27637180158002 0x15042a18d8113f9 0x3cc4a68a3481e7)))) (q (q (q (w 0x39400a8017094a 0x3140648001018a 0x104417b82a081cb 0x114c39f853d0c76) (w 0xc7c72b871d0f1e 0xda41b584b31bf6 0x18145a9834d1476 0x1b7445586350576)) (q (w 0x15d40628505058a 0x228c4548889002a 0x1fc43e388771136 0x262c63a877d0886) (w 0xbfc37e84d50fb2 0x27445280e5002e 0x15b4293823c81cb 0x2224421848d1862))) (q (q (w 0x177a07ec8ab0c0a 0x4c43d285210b26 0x3f42a384df0066 0x229407286dd1156) (w 0x1fc437e8a67013a 0x226c22182ff18c2 0x3142cf88891146 0x24f2072c015002e)) (q (w 0x5c072859d013a 0x3cc6de8944813b 0x54062809d0166 0x1c200ac00101ca) (w 0x123c0fc409d822a 0x2b2426e8b74818b 0x39622c855d0916 0x336a07ec1311b11)))))))) (q (q (q (q (q (w 0x9dc5bc803d0ba2 0x184a01ec0730862 0x1e9c25e84dd09c6 0x46622187f10a5a) (w 0x18da090cac11c95 0x137a091c4170c0e 0x502094c563068e 0x2272095c1310a42)) (q (w 0x112c4d9807306aa 0x18dc20c8396825b 0x4b422786ad0e16 0xe2c2d283a10026) (w 0x228445488a50b7e 0x13543d584430f8e 0xe22009c89b113e 0x4c40a08d890132))) (q (q (w 0x50432b857c8133 0xf841fd822b113a 0x1e2444485f70bf2 0x3a840cb414598ea) (w 0x204c1d08099140e 0x18dc2278463025a 0x4c0a286031a92 0x166c44f80e51136)) (q (w 0x22a445285bf1112 0x110c3e387931142 0x13543d58c750df6 0x1b742f2801508ce) (w 0x31409540139156 0x4cc42185511662 0x1f6444481310282 0x137c6308a6709aa)))) (q (q (q (w 0x4c4558a971146 0xbc28f4013802a 0x140c32d848f068a 0x4c426a87d90ce6) (w 0xd14689851e805f 0x19cc2b486bd0a4e 0xcc07640998262 0x180c0a2889b018b)) (q (w 0x22242cd802f0132 0x1fc43c980131152 0x5426a87d90886 0x20b472b8030805f) (w 0x1a7c27184e71c96 0x14cc1b587a10d42 0x15a435e87410a6e 0x1fc43f286731112))) (q (q (w 0xbc26f40318886 0x4c3398119113a 0x363431785e51152 0x395c04e8876805f) (w 0x137427186110ed6 0x16fc3e380311746 0x84422187e51b82 0x19cc00a88a1114a)) (q (w 0x163204ec8a90026 0xafc4bb83270b96 0xc8c51d882d058a 0x147c3078611091e) (w 0x4cc04388430132 0x19cc44481310282 0x110c3f887e50f8e 0x227c26d84d50fb2))))) (w 0x8446e0809d09be 0x19cc450802f114a 0x110c3f288a90026 0x2f802a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,33),(1,17531416866987303042629638),(7,517972787932028935),(9,9150422798268067217439),(10,136354945515551),(11,1117021915707818015),(12,1058469622188318834),(13,14698537099),(15,8892366574258851537069),(19,579425459663898571157869510815),(20,131952066838671),(21,138546586230899),(22,1728719),(23,9150643508734668832799),(24,56219662843097468090769505),(25,1842015682263515167),(26,579412159893152001696259637279),(27,121510666289266),(28,1053962723421937757),(29,132503030833198),(30,318540521099832605864570109338141866450950),(32,307043890308155370335036063782),(33,102815948431406),(36,842268248410013742),(38,1121523314097201198),(43,74962071794728035014606963),(45,9150666051479267237934),(46,1058466873409659014),(47,1058448727105191982),(48,6899870505871676227698),(49,118761551609970),(50,9298276025714439249980),(51,8855495628299160141870),(54,127007485796494),(55,1058470170803527726),(56,1035928528602734689),(58,623994323983093671377293148192),(59,1117024664420090039),(62,69520835506133846121111594),(69,792727004046802990),(71,4746653355894328169277149863297158),(73,71031291804385585078034547),(74,9298199440881474789408),(77,8671005642625087955083),(80,1085460978416574510),(84,14497210569),(86,508960090112991264),(89,15503917263),(90,238046415151118),(92,3691397158),(94,1085481321059459118),(95,113809185431598),(96,5111761499046524597998770563842078),(97,119859249938463),(98,871547571053319629126928433183),(99,1040445319886372896),(100,14698537143),(101,1058472919918108814),(103,67707446519986385519370257),(104,14698012786),(105,34456525938062699905761286),(106,129208119910446),(109,129208120254671),(111,12987070831176561827872),(114,61151627521332319459823603763085172768),(115,1098963530491674738),(118,123323420671536547729367072),(119,69823546688956921161187359),(120,8634067138824708964486),(121,1040455223813562482),(122,1117019163707097185),(124,13651153631026661310514),(125,1040448076048302222),(126,1058466322848006171),(128,7637740264422146023577),(129,9150666050926625734753),(133,940943844211168035737010921517),(140,309521584107537497796823965728),(141,7626953603620931704135374533492791),(142,15503646766),(143,71031291772857637833588850),(144,1010270297844469834767580012637),(145,111234531356220838533414989),(146,120960977158258),(147,1058472365866967155),(148,284758853980834194289043177503),(151,76171477175660780352585842),(155,940939013525403961419945697309),(156,9298240006267967332527),(161,132503030603822),(169,76169189527141825707958298),(171,102815008776326),(172,120407194820742),(174,1017933924523991154),(175,990912328102273183),(178,4766908538978287230469930816168050),(183,1040455773233660042),(184,86871888511009),(186,15503843417),(189,896344759624742151614636867626),(190,517946396431958042),(191,579423646275164631311231213582),(198,111229440473698957228081255),(203,1288047087694594062),(204,8302021237500062253198),(205,10551947481160811274251),(206,157232310509582),(208,927794855726546961),(209,851248505401106459),(214,70730241049186287003713650),(216,1585320401054597152),(219,1085496716705276043),(220,1062186709440144928164131512334),(228,9298276037814302253171),(230,60149737269758787654810196241998233606),(232,1053968771340189810),(233,222104838832168),(248,1121499123834781831),(249,102816619053134),(250,886401642377635721902182293551),(251,71032730817071915745009831),(255,1058472921126355058),(256,87419295375449),(258,8486322022506594091054),(260,70730646661362233630933022),(262,891425031574052344718489616454),(265,931039717331005828323848421448),(266,127006882013353),(267,136904701501644),(273,9334894770645156020338),(278,32340684347767820887670790),(281,9298275992726473170974),(294,8707921672960638042284),(297,9298240006267967193133),(300,34156139364758386114945066),(301,623994324019910590635405590667),(304,128452353101016640017219596),(305,76170591488721168286089246),(306,5111781309110353287455068074131570),(308,1085494515534733454),(312,9298240006267967332491),(318,1062978719843836079),(320,26391433527334),(321,1360113478899417102),(323,1085463728604979335),(328,481935193277063238),(330,1035891143395065898),(335,1085494517682266247),(345,1085496718316495055),(346,486447589735653418),(349,37783101309035419481268255),(353,9187519001732012286066),(360,65891069291908865689124895),(363,102816485367922),(364,1121511768084078706),(365,896306371617738378730550288463),(366,102816619585650),(367,842273747042017394),(368,102816350888050),(370,819754100241612915),(371,129208119517298),(373,8671010159969080557682),(376,97318524297328),(378,102816753819818),(380,76171182131347190535807111),(382,454664764074847113837390175494599036100635),(383,432),(386,75264635128894884081279129),(388,8855085730906832756774),(389,1396146674501828646),(391,170428060852262),(392,170427993702438),(393,977397681264582702),(394,9187559541825710022831),(409,8634058125027579355278),(411,10402136095),(412,623989487689330235919275655198),(413,136351858475160),(414,120410080493651),(415,2072672),(420,127008425763018),(421,1414163272303001642),(423,1058466322848104562),(424,986385087162572914),(427,8080525187430506422427),(433,127008761307337),(438,139100435972153),(440,5111677307638172462085565896876110),(449,37782289539703984942719001),(450,517972787932479526),(452,8670987648569691291822),(453,13208949747138566045766),(454,309514329630138465305336471566),(456,1288059732145463310),(457,4243188036147985244189),(467,71032915243979706371031154),(469,1085494515534741673),(480,124259512238194),(485,113652235457531251960594505),(492,542281209981927381692559122446),(493,1139513521673158810),(494,72846414752957380297089193),(502,67797402372312750923445173886997069834),(504,1058460275534569670),(510,4612194984015260409898),(514,1062978719373975691),(515,8634062630277010899082),(516,563003285842837578),(518,8855477611153214087283),(519,311),(525,7600878292668978028559),(528,5111763977948954719381432126767249),(532,8855491060922825105507),(533,1585320401323032608),(534,131951059410991),(545,413),(547,53332488683552),(555,4612194978516896579613),(557,63225878478903),(572,132505379938449),(573,788217356501598353),(575,94909975052706117683920943),(578,127558852403335),(580,1080987069898670224),(581,12987016787981905813536),(582,138550948626493),(586,1666456670857748530),(590,14295916658),(591,1058442130840871051),(592,120410819158130),(593,986405429805555859),(594,14698569842),(596,14161174642),(597,120410684416114),(600,1062978720179241074),(605,307045703955184262902547415072),(606,563003285842886688),(607,3772914467097409416087126382215184),(608,3758546994),(609,3579064711049474465818),(612,1135043461982658749),(614,1058470171138973835),(618,420),(623,2147737626),(624,59489078611643519304379446552884011050),(626,69823804902845404135489591),(628,1117025214175568006),(634,1080990919330308294),(636,9298167922280885215325),(639,72846340961464289342849070),(640,563012083009781840),(641,63779392733266),(645,3579082725447983947802),(647,68727262249052),(649,1139534415481421978),(650,15089846496904746188806),(651,563016481593065532),(652,4612194984014454849553),(653,12322888955435275247623),(657,986403780672307293),(663,1053968764427460658),(666,1837521980522823709),(668,6774919089568719059797132448415758),(676,4612231017210728636476),(678,1396172513092231215),(685,563013732679901276),(686,508960090113040416),(688,1135026959375073312),(689,517973337956999210),(690,9150666051477992169518),(693,1013423729169129617),(696,1121516167875862643),(697,43433863675935),(701,827043686533867342118183862342),(703,58830449360938),(705,8634062628076712738963),(708,70730646877534465519370282),(709,63779392602162),(714,117581244339748101895807014),(715,129208120270962),(717,15436898419),(718,15705333875),(727,74962256262181963698995232),(729,124258908258418),(731,3383355),(732,767592345856524664549379858479),(740,136905640812658),(744,50029926801427),(745,1040455772629549103),(753,4612194984015663063088),(755,15101272268),(760,1860030078961049617),(761,4612203994514123972650),(780,109416273159295822887477290),(782,8670987630975357657242),(785,1058458625931321514),(786,72544293987523164351414387),(788,7674777888649368551563),(794,9298276037814301646908),(800,9298276030114096889970),(801,134152365170802),(802,134155586650226),(803,170435509936178),(805,1085494518957334663),(806,623995532539942390578665390173),(809,1117016964952383602),(816,8633913987295756763182),(817,134705409581170),(818,136355885244595),(819,124808731189362),(821,67707889093214920880947226),(822,134154512908402),(830,896306371543924372040243961903),(833,9335174021861613166706),(834,136905641074802),(836,139102516559986),(837,9334894774494520754291),(838,842271545871089778),(843,9335119974817928274067),(853,986402131606364295),(854,53332488618016),(860,8855419053355559501905),(863,932341340871843987),(866,1117016967099867250),(870,12550660142),(871,113813212414094),(872,842266599142613106),(875,50031738748959),(883,213856219643910),(884,1139531115805499549),(885,1139513522008596634),(886,218254266155014),(888,1823983689688825871),(889,224851335921670),(890,224853617901608),(892,11208376458),(893,3514655),(894,3547451),(900,1017928977057505394),(901,53332220182560),(904,1121499123901980838),(905,9298276030116244635762),(908,3547423),(911,220455571390504),(912,571996609321662459771211530354),(913,3186987),(919,3350827),(920,1824026575072108616),(922,1121511768218574962),(923,1135043461982617789),(933,1058470171944280203),(934,842273747041992818),(936,3547447),(937,9298276032309361516649),(938,114363102011527),(942,13208332681418425950255),(943,3394610777814538125343),(945,1013397337668722827),(947,108203325485551235583762470),(948,139103389261938),(949,224306009833544),(951,9298212923639857995875),(952,1103511116020621519),(957,3481935),(958,3514703),(959,1058473471284658290),(961,932341340871843994),(964,3514715),(965,1974392),(966,1085496717980950733),(971,4612194984015730008106),(973,34155991763780352463994912),(974,986403780672577675),(979,563003285842821152),(980,124259109585010),(981,3449191),(983,113812741693455),(986,3383659),(988,3481963),(989,136904366006386),(993,120411020378226),(999,8633918497494601515146),(1000,71032730812578761746538634),(1002,3023159),(1004,3449203),(1005,3039585),(1007,1135036313881665675),(1009,65893393987035604224016527),(1011,481918149437308975),(1013,75874423283801),(1015,109412398870107956041179215),(1017,1139531114798792861),(1019,986399381619105906),(1021,127008761045127),(1023,3579078221850168524829),(1025,113261375897632),(1034,1080987069696835665),(1044,9150404803109803728950),(1045,138548934877277),(1050,9150621011629736509529),(1051,9298240005718076661856),(1052,871584749913088801011032358944),(1059,124259511984242),(1065,10671595665),(1081,6936818041063652671602),(1099,7342856270845887489854323978526750),(1100,9150638968851158327395),(1107,6936818041062712983666),(1136,11142297321521979711530),(1140,1017933924792713330),(1151,1121520564580032626),(1153,9150666047626010296409),(1154,113252852039711),(1157,6899902034917157068915),(1158,4612167953620597448730),(1159,1040428282691068039),(1161,14564294809),(1164,2892063),(1166,8486430115495793778730),(1170,1053968764359983142),(1172,1139547610090455154),(1176,623994323983093688972834766890),(1177,8855473062466563088465),(1180,120411019862130),(1181,3481959),(1182,9150666051479267827827),(1184,1058466873409683663),(1186,120960977551474),(1192,936862534161784971),(1193,116562259992721),(1194,71334740879533037279838348),(1195,846779546565165170),(1199,11142315338119512449038),(1200,1121511768487010418),(1202,91277847448039477437923375),(1203,1044962120431952007),(1204,8634062628074497851506),(1206,463901001343385614),(1207,4237642543515028428393852329292736487647207468),(1213,8338770595064497520754),(1215,1843312),(1218,120960977617043),(1220,3514721),(1221,3449143),(1230,8634112154473709068347),(1231,102814874558598),(1232,8855491084563197567006),(1233,1013431426891784399),(1234,127007553347786),(1236,1139531116141191322),(1237,3481903),(1239,9298276030116109803634),(1243,108207494967663784778072111),(1246,8597218666330316988586),(1247,3547439),(1252,4243233054552609906714),(1253,213310893555784),(1256,103366643826827),(1258,842269349062525062),(1263,136351656902706),(1264,581900130816564151434351984796),(1265,1121520564311597170),(1267,1017933924591100018),(1268,824254950284402785),(1269,3416411),(1271,108203104070562660382826534),(1273,1085494517078286505),(1274,120410617782426),(1277,1130526),(1278,8523382169133691535474),(1279,6936818044912748806259),(1282,1135037413930401981),(1283,13208413754460270542886),(1284,8633787858466026315806),(1285,932341891634372743),(1286,8634112177563386011744),(1289,842269899086766219),(1290,932347939015483531),(1292,1135030266030686301),(1295,1080987070167130256),(1300,1040451924406165709),(1301,986391134678147211),(1302,12282118282),(1303,10671440006),(1304,1302666),(1305,113812742193233),(1306,1499274),(1307,1918659564040838266886),(1309,13651153631026661179442),(1313,132505379938511),(1314,1058466873409732722),(1316,129207784136843),(1321,9335137998015013806255),(1324,120410080764051),(1326,120960977428627),(1328,96218677321870),(1329,123709890977992),(1331,3416427),(1332,1085481323139809415),(1333,71031291808897980798419078),(1335,37783101309046414865981457),(1336,1121511768352768114),(1338,1843320),(1341,75262532168530987465097330),(1343,13577366650333239574576),(1344,1032495794575179479080858001434),(1345,124807925784691),(1349,123703447691379),(1352,12282052742),(1353,121510599155912),(1354,131953543487632),(1355,128658296430691),(1357,6899902032168378056819),(1362,8634067138824709456076),(1364,995408780903792754),(1365,13356005721448725102666),(1367,1288079525166710815),(1376,13577312604388663763017),(1377,13577312604388730871887),(1378,1058466319492538482),(1379,124257364500594),(1383,8080516178031825715357),(1385,75264635327072511286788210),(1392,14497235079),(1393,14020088509751536082989),(1395,119857237205085),(1396,72844680538322124993282214),(1398,14093590599),(1399,28110587807869520008265734),(1402,950359589014364275),(1403,856711332602670283501880361034),(1404,120410281861234),(1405,1040455772629491847),(1422,12013617286),(1424,6936818045462168944774),(1432,1139531116342124698),(1433,37782510941179011878092831),(1436,9298240006267967611082),(1439,792729753094414482),(1441,157232310509594),(1442,111225787599529900205940815),(1449,114852565094406983399596124),(1453,1013430876934242385),(1454,136904701657289),(1458,9596829727),(1461,932341341542989970),(1462,130305953980587),(1464,2147737614),(1466,61147003124512628533347499552801423432),(1468,8634058125027579117706),(1469,1058442131310518414),(1470,93469629595694),(1473,12987070831177367224352),(1483,12987016787981905428497),(1485,12987016787981637378080),(1486,1040445325121503367),(1488,1253514),(1490,15348200029416728420384),(1493,1040455770481967273),(1496,121510733349021),(1497,16711885004),(1498,71032730754029767500349595),(1501,17531343052985563827470346),(1502,936862535235395729),(1505,842273747645841542),(1508,130306826453197),(1512,106390785351392678063595552),(1513,127558852821199),(1519,111230030490288337657135151),(1523,12322934001327489499150),(1524,76473708738656327737770163),(1526,886396504000112935318688727112),(1527,927828394523099279),(1528,114363101986891),(1529,7707625170669437038695704552898632),(1531,123155906756641),(1534,129206643695786),(1545,13577920662914648899632),(1549,309519165923789313519502458912),(1554,68613440138143526198296711),(1557,76170997447705630625464474),(1560,14020088505352482938909),(1564,103916399558813),(1568,1035946675645587662),(1569,102816485294234),(1570,1139531114798727325),(1571,103915929870504),(1573,1085463728873414798),(1574,1058449279075868826),(1575,12987588814957059964960),(1576,13872514559911175979096),(1578,8486322025257252274310),(1580,896312544523829383),(1581,120960977551507),(1584,416),(1589,1040428282691272873),(1590,103366643761299),(1591,8634058125023820988551),(1592,85221950218374),(1594,428),(1599,7464550728467797728579036809797680),(1604,9298068826046585380957),(1605,1135011021960126620),(1606,986402131404865678),(1608,8633913992245169840270),(1609,14698143899),(1613,120410416210079),(1614,8523413684433464967302),(1615,1040445877024710791),(1617,1135039063399309484),(1618,127008761307302),(1621,8523413689381267292294),(1623,72543814313632103021019278),(1627,76171182131347190535766170),(1632,113808983597131),(1635,11585118260682304167978),(1637,131955220553809),(1640,123155906691105),(1645,23575750664013640577925126),(1646,12322906976431257542670),(1649,113260301246479),(1650,17531121683048928624328710),(1654,9298167939323516395550),(1655,9298276030114432434290),(1657,96768433111086),(1658,100616522227758),(1662,101716571013289),(1665,111230030490288337657126959),(1674,8634112154473641828406),(1675,2039932),(1676,8486434621845811880075),(1680,1040450825162973343),(1681,12322906976431257542726),(1683,8634062628074497925258),(1688,424),(1690,932356183070220359),(1691,1040455770549117063),(1692,792729753027223687),(1695,11812593799),(1697,132503232192687),(1698,1058466873409249419),(1699,129758144512139),(1700,13577348635934797389872),(1705,13355929156955920621615),(1706,9298140884736309698590),(1708,1121523315976298665),(1712,1058448728715903022),(1717,1058466322915647630),(1721,128104850071694),(1725,9298167934925336166493),(1728,123709890978009),(1730,1058466322848006215),(1732,1058466322848104590),(1734,1974368),(1735,96768767614991),(1737,13356577678601401155626),(1742,788217906391654539),(1743,1058472370967634059),(1747,8634098664021563957402),(1750,981871590655615114),(1755,842273747646120104),(1757,9150404784419448447030),(1758,1013430327245922507),(1759,65893947393870761792094364),(1760,13872496542763753201720),(1762,990912328102273181),(1763,1058466323049701515),(1768,8670811983992216232071),(1782,120410617364555),(1786,123155906789409),(1787,13208413754460270772262),(1788,8080516174183870578843),(1789,1396179110363332663),(1790,1139513522210095258),(1792,846779546028318867),(1795,8855364983771751915550),(1809,129205167054983),(1818,102816485187731),(1821,109412398870107956040917039),(1827,792729753027199111),(1829,1837537373954220104),(1832,1085494518957334697),(1834,74962256293718159898493070),(1835,1842038771873669164),(1841,1058470169058599051),(1843,106390084321065885076029457),(1845,136351656902713),(1847,87421711687819),(1848,1058470170803527819),(1851,299598718729367594470465421318),(1858,11437526291494759424041),(1871,96768164479022),(1878,932341341542989959),(1883,842269349196734606),(1885,824254950418817166),(1887,113259361722383),(1895,69291121041790809157195973726378098714),(1909,9298212975316300472413),(1912,98967926169768),(1913,108203104088588605979025455),(1927,9298240005716868702286),(1928,940910601039015841510602686524),(1940,111225787635561995961163824),(1956,136351656960057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563858 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f41a28aef0a2d 0x1c4305800d09be 0x363444488a10062 0x1f941e588a3133a) (w 0x140c45084d50f56 0x19cc017852f152e 0x222445480130886 0x1814094400d802a)) (q (w 0x228c00688a50c6a 0x544508889005e 0x122a006c0130d6a 0xbe22c801385fa) (w 0x492018c5270249 0x6c51640718aa2 0x149c522408793ce 0x2665cd848b09b6))) (q (q (w 0x3622048c09110dd 0x33043af409d80e6 0x22aa094c52d1666 0x222436d80c5818a) (w 0x227c45484430f26 0x110c3c9412b9136 0x226c09588a50132 0x4ae44f80c3001a)) (q (w 0x6c0b2877101cd 0x2512073c0d11b12 0x39c5218953195e 0x3440ca83fb1ad6) (w 0x39e061800d0256 0x222409980191085 0x39c061800d09be 0x210c03880c48033)))) (q (q (q (w 0x1e4c44481310266 0x30c45484df0886 0x21c4744071801a 0x3406180711136) (w 0x6600c80150b32 0x4cc28f85471085 0x222425284df0262 0x340618019113e)) (q (w 0xe5420a8b74801b 0x36000800c8033 0x2140ce40718db2 0x21e05a879e810b) (w 0x2d65bd8ebb03b5 0x2a062c93901e1 0x180c25f40e7958a 0x39c40a8823080a))) (q (q (w 0x1cc08a80b50016 0x136c29380c4816b 0x12942ae848b0132 0x39e1a8886e818b) (w 0x38428580390015 0x1a144fe89f50262 0x12943e185ab15a6 0x1c2a01cc9390b2e)) (q (w 0x3ea078cb710f5e 0x16ca07dc0b309de 0x24f2095c02d163a 0x21c0d8412d8b3a) (w 0x4ce2478522810f 0x4f62268c5918a9 0x392c2458b970111 0x22637686f30e06))))) (q (q (q (q (w 0x281a0a0c4dd17d9 0x1eac0f38b710022 0x64356401189aa 0x138c056401988be) (w 0x2dc46c78310815b 0x8b20a2c4d51316 0xc4404182c7057a 0x51e26a898b16e2)) (q (w 0x20c18880d3061d 0x6201fc03f03ca 0x2f9a00cc4430f8e 0x1160408197008a) (w 0x1d445a1803f0339 0x149c356403f8e32 0x1afc37c8c908103 0x462069c783014e))) (q (q (w 0x15406941198ce6 0x98202ac783004e 0x25bc4af836b0162 0x2194733886a8163) (w 0x25120a4c85d101a 0x53651483ef084a 0x53e7038ced0d59 0x12ec26e80191395)) (q (w 0x149c41c4019815a 0x129457c8105154a 0x56e2b880fa82a3 0x596302853b1861) (w 0x197c2478ded0afd 0x15320b4c4d50fb2 0x21ba0b5c2ff0ea2 0x8fc437416d83d6)))) (q (q (q (w 0x5de123886e82e7 0x21ba052c0a510dd 0x7b4437417983f6 0x6164b3886e8303) (w 0x93a0c7c2a910dd 0x914437419384ee 0x6a6146886e833f 0x21ba0d5c28b10dd)) (q (w 0x29c437409f813e 0x236046886e814f 0x21ba0d7c1ef10dd 0xa8c43741b3854e) (w 0x6ee50a886e836b 0x21ba0e5c49f10dd 0x9dc5da41cf94c2 0x7864f9886e83ab))) (q (q (w 0x21ba0f1cc2510dd 0x242c43741e992a2 0x7b613b8c9c83d7 0x21ba0f7c2771955) (w 0x350c43741f998d6 0x7f659f886e83f7 0x21ba101ccfd10dd 0x312c437420b8fa2)) (q (w 0x84669f886e841f 0x21ba10dcd7310dd 0x388c437421d9c8e 0x886700886e843f) (w 0x21ba112ce5110dd 0x398c43742279bf2 0x8be13b824c845b 0x21ba11bca1310dd)))))) (q (q (q (q (q (w 0x9dc401423b9d5a 0x8fe6e8886e847b 0xe22120ceb710dd 0x2c84437424584ee) (w 0x9263a5886e848f 0x21ba126ca6b10dd 0x21cc437424f8fbe 0x97e6ac886e84a3)) (q (w 0x21ba130c2770f9d 0x243c437426d8ff6 0x9d6242886e84df 0x21ba13cc9bd10dd) (w 0x3134437428593c2 0xa2e30e886e8513 0x21ba13ec27d10dd 0x1334437428d94a6))) (q (q (w 0xa4e13b8582851f 0x21ba14bc3ab10dd 0x28ac43742a1973a 0xa961ab886e8547) (w 0x18a2153cae910dd 0x1aac43742a984ee 0xab6505886e8557 0x21ba157cc9b10dd)) (q (w 0x34e443742b196d6 0xb065d5886e857f 0x21ba163c2770e41 0x9c43742c99a6e) (w 0x47e08f886e804f 0x21ba165cd1910dd 0x4e443742cd9b3a 0xb3e615886e8273)))) (q (q (q (w 0x21ba169c64b10dd 0x9dc13242238446 0xb8e4f4886e84cb 0x21ba177c9d510dd) (w 0x2bec43742f79caa 0x7e00f886e85f7 0x21ba17ec42110dd 0x2544374301914e)) (q (w 0x26e04d886e812b 0xbaa14fc29f10dd 0xc54437427784ee 0x7de0fb886e85d7) (w 0x21ba134c26910dd 0xf74437406180c2 0xc5623d886e861b 0x21ba01ac03510dd))) (q (q (w 0xa1c437408f811e 0xbc6178886e850f 0x21ba080c10110dd 0xf44374145828a) (w 0x34e069886e807b 0x21ba09ec13d10dd 0x2d4437405580aa 0x15400d80d2816b)) (q (w 0x91424a894080ab 0x42c15c87e681a7 0x3442c410b86d6 0xc660f28310862f) (w 0x28c2080c1bd0201 0x1eac2ca409b8136 0x662df84d50032 0xabc0dec2010ac1))))) (q (q (q (q (w 0xc1c7a4816a863f 0x228418b83070136 0x2272191c6d90643 0x1b5c26f807301fa) (w 0xfb207ec85916e2 0x1143d385330066 0x226c66580df0916 0x2294455885901fa)) (q (w 0xc8c2f288a1113e 0xbfc38c84430f26 0x3f64448c750efa 0xfec17c8b3900b9) (w 0xc1c04d80fc80bb 0xb1418c88a085f3 0xbe417f87511112 0xbe619086e10002))) (q (q (w 0x3f218cc14f10bd 0x26c07ec3210dc2 0x36143ae409b860e 0x9142c788a101a2) (w 0x26c26a87ab05f2 0x229404c889a848b 0x110c3c9889f05f2 0x18c42d34099848a)) (q (w 0x117c5de8bf30742 0x14b4409844f08c2 0x22740f28e670f4e 0x228445288ab0ac2) (w 0x1eac22187f10f26 0x1e9c44e424589aa 0x914192c8ab1996 0x1a6404d889f0132)))) (q (q (q (w 0x3f417c83210646 0x1b7c00083210dc2 0x68440940998642 0x214c409409b9056) (w 0x686157885881fb 0x229444d82010ab9 0x313a157c8a9113e 0xbe644f88530402)) (q (w 0x2b9c3ff80c71995 0x116a190c843113a 0x5c42c83071e92 0x18e2191c8890132) (w 0x16f4481830f0faa 0x13940ee82990c06 0x72c1168d470efe 0xe9c0058e6b09ae))) (q (q (w 0x16c183810d020a 0x5c19188590b2e 0x1b7436d88a90132 0xb9c08682c68397) (w 0x21640e5822d8b2e 0xc8c1838099002e 0x165c1698a2e8397 0x2c36281fe858f)) (q (w 0x93c163805b0dca 0x21640e5822d0b2e 0xc8c1838099002e 0x227a0e5c6d9002f) (w 0x193422187930916 0x229408684a306e2 0x2c3478ba101b2 0x2d745d9826d073e))))))) (q (q (q (q (q (q (w 0x97c0ed805d0002 0x1b7c316822f1a8e 0xc1c04c80170396 0x754136800a845f) (w 0x32dc59c8c5b1492 0x264117878d07ea 0x4c419e41d58396 0x1f64162817d0cbe)) (q (w 0x8ac2fa888909aa 0x16ac26c422f8b1e 0xc6c338848f0d66 0xb146fd865b0cbe) (w 0x1f6417f87510b1e 0x2ecc0ea888909aa 0x17f2163c099002e 0xb1c1fa81d5045e))) (q (q (w 0x197c1628888845f 0x2f2424784d50fb2 0xb1c0ea858f045e 0x8be192889e83ab) (w 0x113c04342c78396 0x269444f84db00e6 0x5c04c80b302b6 0x5d42b0408790b2)) (q (w 0x26418dc89f05a7 0xb1c191c0010396 0x5a0eac1d50002 0x85a0eac1d50dbe) (w 0x5c04c83fb0c46 0x21a0b9c1d502e6 0x85c1f880a70882 0x5c04c83b102b6)))) (q (q (q (w 0x1f6c0d8408782e6 0xd2426d844f01a6 0xb141fd80b3134a 0x21c191889f1112) (w 0xefc2bd40878132 0x27ea069c7730ed6 0x14dc6a280d30066 0x210c25b877d0a4e)) (q (w 0x115c2ae8c750d5a 0x22ac452889b1996 0x222428285e5113e 0x21c16380870396) (w 0x1b8400080170dbe 0x2fc4094087802e 0x2274599812908c6 0x34e44f88ab114a))) (q (q (w 0x165c17d828f0255 0x264043830704ee 0x4ae474889c8253 0x227c4558ccb1666) (w 0x1b6442c81291112 0x21c2cb8307002e 0xb9c51741298132 0x1b642cb8129049e)) (q (w 0x8b404c8017010e 0xc1c04c80870252 0x1b7c00080170dc2 0x2ecc26c4017802e) (w 0x21e1d982ab005a 0x222416280350341 0xc5a01ac01b002e 0x48424540998db2))))) (q (q (q (q (w 0x216445186050066 0x227c45588a51136 0x110c3e387931142 0x5c01a88890132) (w 0x2aac05f8cc0806b 0x216401a80c28243 0x4141b640358002 0xbfc3a883071bf6)) (q (w 0x22cc07288d28253 0x1e4c46488db11ba 0x2222072c4430f8e 0x54a094c0350252) (w 0x19820a5c1310296 0x5c053801b0c8e 0x197c1f0813282a7 0x228c54b8aab0916))) (q (q (w 0x227c45588a51136 0x13543ec84430f26 0x54c099cc6114ce 0x5c17f87510296) (w 0x4a444482c5006a 0x64454a80f68297 0x12c74f8a1f195e 0x77408681e900b2)) (q (w 0xc540128311011e 0x4c41b3848d0202 0x8ac199817d0696 0x1d4418380a7004e) (w 0xd400b82ff0dfa 0x52c0948889058a 0x4094814b045e 0x2352013c6dd004b)))) (q (q (q (w 0x2a2c4ce40358852 0x5c18380271156 0x228a012c889004a 0x229444d889d05b6) (w 0x354a013c8a11156 0x2a5c4db89650c66 0xc1c45088a51146 0x1eac17f89bf1112)) (q (w 0x5c6308a6709aa 0x24f41574025804a 0x167400a86dd10b2 0x313a00ac017004a) (w 0x2cc07d84db017e 0x5636c80148097 0xf24725408f8002 0x2b0c5cd848b0066))) (q (q (w 0x1e4c44f804b1136 0x1b8445284430f8e 0x2164302800d16ba 0x167445588a51146) (w 0x5c444808f004a 0x23c04a80248097 0x32012c0010096 0x228c42c82bb1a2e)) (q (w 0x5c0128889114a 0x204c2318bde8097 0x1f1c44f8853114a 0x1bf423f804b0886) (w 0x5445582c505fe 0x9400b88891146 0x123c28e889c8097 0x2d4c51d85270a12)))))) (q (q (q (q (q (w 0x12c53a83e10262 0x8c44e486050bde 0x1fc445288a31156 0x299c26a87d90886) (w 0xb1400b802518c2 0x5600080151112 0x156c22384b90cfd 0x12e69080b2804b)) (q (w 0x85c059839d1a41 0x22a410084ba811f 0x216435a88a1113e 0x44528015001a) (w 0x54400d8a30814f 0x222400a82f90642 0x31d44c48317014e 0x4454889f002e))) (q (q (w 0xc7c42c40a78db2 0x226a07bc89f1152 0x22a407b85bf168a 0x228c45088ab113e) (w 0x29c22187c7114a 0x216207bc00d002e 0x29c07b8101812a 0xf8427040f7801a)) (q (w 0x1814280818d0bde 0x228445588a90b7e 0x1eac17f89bf0f8e 0x22946308a6709aa) (w 0x29c22188a30462 0x4a607b8889002e 0x22ac454810b12dd 0x229445181290b3e)))) (q (q (q (w 0x31843e387f114ce 0x222400a80f70886 0x3de0008017014e 0xc1c094c8e90185) (w 0x52e00b8599002a 0x15444e81bf17a1 0x216400b83070342 0x154474822e80ab)) (q (w 0x1fc40b288430296 0xc1c2cc84430f26 0x228c4528889002a 0x227c05388ab002e) (w 0x29c069888880ab 0x15444f801501de 0x14cc1e4876a81a7 0x122c5a280df0066))) (q (q (w 0x2224069889b0aba 0x227c45588a3114a 0x29c22187c70f26 0x1540538101002e) (w 0x136c09884c280ab 0x23a41618039024a 0x402a4039860e 0x1cc43ee802480ab)) (q (w 0xa7414d81d30e3e 0x1bf412c8ac1198e 0x110c17f87970f8e 0x3dc34c80151142) (w 0x29c4558605113e 0x222402a8231114a 0x2aba012c0171146 0x136c44e8b831232))))) (q (q (q (q (w 0x34e10b80b3029a 0x1d401c838d1139 0x6540698ccb19c6 0x22ac44f8055004a) (w 0x222400b80a701ee 0x3f403a4039802a 0x23c44d8ccb14de 0x2224012803910b2)) (q (w 0x5c45188a501ee 0x15444f80a71156 0xe636e80258002 0x210c0e082cd1461) (w 0x1664474889d026e 0x228c0128889002a 0x1fc400688591156 0x1e2417f86fd0886))) (q (q (w 0x25400b830718ea 0x1b8401c800d10b2 0x1b8418b4055804a 0x35240584075804a) (w 0x8c4216881317be 0x19f409540958c0a 0xf8404a856b1136 0x38ec302858f0bde)) (q (w 0x9400a88a91156 0x1fc43e38d3100ea 0x318453382ff137e 0x110c4518231114a) (w 0x222418380170072 0x1b84012401580aa 0x147a00ac001002a 0x6c0ac800b0956)))) (q (q (q (w 0x1b6c00a4025993e 0x22a4015852e8073 0xe444482c50057 0x15600a86df002e) (w 0x216203ac6e30029 0x1542cc83070252 0x23a40de4095802e 0x25402a8599060e)) (q (w 0x227c3c58039002e 0x1560008075002a 0x1d601c800d0202 0x1c2c34f83c50425) (w 0x1ecc076889b02ea 0x19cc7428ae30dea 0x167c00a862f058a 0x1fc43f2879300aa))) (q (q (w 0x8c466387510886 0x22ac44482ff0dfa 0x113c01240958072 0x31c2b0870b0a4e) (w 0x9602a803902ea 0x1bd472b81df061d 0x299c3a887f10216 0x1bf41188cc718c2)) (q (w 0x110c3c980ed05fe 0x222404a80251136 0x22a46c680391156 0x54451800d10b2) (w 0x1b7c0008075002e 0x44c006c877002a 0x3200bc317002b 0x2aaa012c0c30192)))))))) (q (q (q (q (q (q (q (w 0xe645188ab152e 0x2292012c02510b1 0x44c01240558072 0xe6407d4025801a) (w 0x40124075842e 0x2560398074804b 0x112a053c4a905b1 0x92451a40b18742)) (q (w 0x35442c859b0186 0x1ec05a40c3801a 0x43c252873507b2 0x226c42c88a50dca) (w 0x3404c889f004a 0x22ac66582d10186 0x944448859113e 0x9411e407b8132))) (q (q (w 0x392a03dc07b0133 0x22ac3028ac10066 0x16dc3e386ad00e2 0x226c452811d1142) (w 0x21640128ccb1146 0x2224006889f0132 0x5c370801500f6 0x5e44b885c802b)) (q (w 0xc5c36f80010029 0x3d2006c00d0226 0xd040064015822a 0x2c34b8c6c804b) (w 0x5dc2cd824904fa 0x35244544033801a 0x89c14c8071914a 0x4e401980071536)))) (q (q (q (w 0x166c13e860302ee 0x110c3e388a1001a 0x77400c88a08067 0x227c0688df516fa) (w 0x1ad462288a51152 0x6600681770bca 0x2df40ee8df71141 0x163c45288a901a2)) (q (w 0x34c449d80190272 0x66006803302ee 0xa6431e85f10f8d 0x226c6658cd11026) (w 0xb8c11d823f19e6 0x227c45085bf0206 0x6445288591152 0x2a00cc00d02ee))) (q (q (w 0xfec09e87f7014a 0x7cc00681770596 0x10c41fd806f0b36 0x166c1754033801a) (w 0x47a00cc00d0032 0x346cf805f003a 0x58410f800a80df 0x3400c8d9f00de)) (q (w 0x113c0a0870a8033 0xf841d08123088a 0xa541c580ad0b7e 0x229444f88a1152e) (w 0x110c3e388a31152 0x10c469887b91276 0x199431286d280df 0x1fcc2a88b311352))))) (q (q (q (q (w 0x1ee006815506f6 0x266115801900dd 0x226c1c584370721 0x21dc42c8a97052a) (w 0x24ec17f87191152 0x1ad407280b59a62 0x2cc45b68be88187 0xdec37487f30aa2)) (q (w 0x30a063c00d02aa 0x26611580190132 0x2646fa807b018d 0x6e4409407b8032) (w 0x1cc05f8299032e 0x1d9c0ee8b7d19e6 0x229442c889f1142 0x31d445488431146))) (q (q (w 0x1c646fa8d311276 0x1cbc11a409985fe 0x304c31b853504ba 0x11405685bf0916) (w 0x226c66580b51086 0x229442c889f1142 0x110c3e387931152 0x34c43bd82ff0e32)) (q (w 0x2b607280251bea 0x1ec6228df50132 0x1ee00680190d6a 0x238c46b85f311cd) (w 0x231c41b8562816b 0x1ee03d86e48187 0x17cc45884571095 0xf8419b8520818f)))) (q (q (q (w 0x122c2c885270afe 0x110c3c988b911b2 0x101a063c0c701a3 0x310c1b281eb15ea) (w 0x1b6403d40d3801a 0x21842f9886a81ab 0x3de2c888d881eb 0xbbc52c83e10071)) (q (w 0x3469887b9010e 0x3d44324039914a 0x1ec00c803881eb 0x30c464403981aa) (w 0x3ee16a800c8187 0x3207ec2d70019 0xdcc006410186ea 0x48e121800c8217))) (q (q (w 0x32094c24b0019 0x1a34006412b82ee 0x5060b1800c826f 0x320a5c1610019) (w 0xd64006415182aa 0x5561ae800c82a7 0x320acc3610019 0xdec006415b86be)) (q (w 0x58e1b2800c82c3 0x8d20b2c0250471 0xb740064173804a 0x10e021800c82eb) (w 0x320bbc19f0019 0xd4c006417d85c2 0x6461bc800c831b 0x320cac3770019)))))) (q (q (q (q (q (w 0x6ec006415782ae 0x686384800c833f 0x320d8c9d10019 0x1b4400641b983c6) (w 0x6f6341800c8377 0x320dfcc6d0019 0x23fc00641c18f3a 0x7560f5800c8397)) (q (w 0x320efc02519c9 0x12400641e38416 0x7a617a800c8093 0x320f5cdb70019) (w 0x36fc00642019b8e 0x84e0128bba8417 0x32116c9570019 0x367c006423192c2))) (q (q (w 0x87e10f800c846b 0x3211ccdfd0019 0x884006423b92f6 0x8fe71a800c8443) (w 0x32113c2270019 0x9040064237846e 0x90e4cf800c8483 0x32123c2470019)) (q (w 0x944006424b849a 0x93e130800c849b 0x32128cdc50019 0x1d3400642599ce2) (w 0x9864ff800c84bb 0x3213bc2850019 0x358400642858512 0xa2e145800c8513)))) (q (q (q (w 0x3214acacf0019 0x29ec006415f82be 0xaee61c800c8557 0x3213ec27d0019) (w 0xa4c006428d851a 0x24e049800c8527 0x32161ca5d0019 0xa8c00641f383e6)) (q (w 0xa96152800c8547 0x32162c7110019 0x2a6c00642a7854e 0xb3627c800c858f) (w 0x32168c68b0019 0x2b1c00642d58fc6 0x47e08f800c85af 0xa165c2cb0019))) (q (q (w 0x4e40064003804a 0xb3e167800c8273 0x3216cc6530019 0x88c00642db9886) (w 0x996132800c8447 0x3216ec2ef0019 0xc04006401f803e 0xb9e366800c85c3)) (q (w 0x32033c0670019 0x2f0c00641f783ee 0x7c60f8800c85d7 0x32030c0610019) (w 0x296400642df85be 0x17e02f800c85df 0x3217ac3db0019 0x940e6427184e2))))) (q (q (q (q (w 0x36375800c839b 0x228a012c025007d 0x149c128403f8032 0x16242f7848b07c2) (w 0x1e4c06380d10c0a 0x229469887b90886 0xfc06a80c301ea 0x401c822b0032)) (q (w 0xfe0e781da8073 0x31e0438b650409 0x31a024c049007d 0x31e42c807b0072) (w 0x217a068c33701a5 0x34c0a880d10182 0x1ec01c86d9018e 0x2a01cc0010032))) (q (q (w 0x25a203dc847010e 0xafa043c3c102a6 0xc4c49c40c18366 0x6c1e08769026e) (w 0x31e01c80190b32 0x12940ae89af0015 0x6c01c80190b32 0x6c03d40c7818e)) (q (w 0xe400c8599018e 0x226c062889e80f7 0x22940ae84430f26 0x1ec01c80190b32) (w 0x5dc51a40398002 0x58a062c03900f7 0x454175800b0296 0x65c42c40c78036)))) (q (q (q (w 0x2df417f871900e6 0x1de03b803881a3 0x356197816d0589 0x28b207ac10f05b9) (w 0x58c151815d8296 0x4ca0b6c039018a 0x7ac15c80c705ea 0x33d406840c781aa)) (q (w 0x31c098814105d6 0x1dc0b680c50032 0x7404540c78072 0xe1c005826b19ea) (w 0x279c11689e30546 0xa540638175037a 0x166403b80d5018a 0x6600080390032))) (q (q (w 0x2ec423685dd0619 0x76c25382c313ea 0xb74095801f0216 0x20b427388a88073) (w 0x129c6bd80ff088e 0x56c16e86db0072 0x113c04040398032 0xecc24d844b0a3e)) (q (w 0x2060c782ac80ef 0x32341f78077073d 0xe403bc0a514d2 0x7410e40398032) (w 0x2c08581db031e 0x5dc0958407094e 0x26a062c01f02b6 0x20ac28b409b8286))))))) (q (q (q (q (q (q (w 0x36ec32c40c79156 0x22a2068cd15110e 0x1b6c0628367018e 0x640ad889f0072) (w 0x113c26f82628073 0x31605283b30896 0x62063c0190db6 0x10d435641338db6)) (q (w 0x226c415857f032e 0x1c6454b88a310b2 0x31c115813305fe 0x5440bb814b0016) (w 0xe444f812b0262 0xe609585990782 0x1dc01c81771639 0x1de00c803902a6))) (q (q (w 0x31e4648a0d02d1 0x2362099c89911ad 0x1b6c09986730ede 0x13542c587d90cbe) (w 0x31c03b8407091e 0x5dc095822b0032 0x1de01c81530572 0x4dc1268081010d)) (q (w 0xe40a9818d00ee 0x6409581770b32 0x1de04d889e8073 0x5540b18151054a) (w 0x2062cd828d0066 0xe1c0c381830199 0x11e42a582ce810f 0x26146798219010e)))) (q (q (q (w 0x2fbc07581fb03b6 0x17c14282c705b6 0x31e10f800a810f 0x20404380cd8296) (w 0x7c2cd828d0492 0x20601980390032 0x21e0b182a30199 0x7f40c08235023d)) (q (w 0x5f40fd81db19e6 0x7c040808701fa 0xc32040c0390032 0x14944fa82790882) (w 0x3ac0fd81db007e 0xb1c06982db02c6 0x314005403f803e 0x54409881fb0202))) (q (q (w 0xfc113814b0282 0x21e04080190072 0x21c04d810103b5 0x63c0a8801f113e) (w 0xe4040803f044e 0x1b6c015403f8032 0x6401f81550572 0x2a01fc0810072)) (q (w 0x76c679818101ce 0x74407e817d03f6 0x7c01c8081007e 0x1b6c17e40398032) (w 0x401c403f8286 0xe436f80188073 0xa9c2cd81f68073 0x206095828904ba))))) (q (q (q (q (w 0x20604081410199 0x2342043c0c90071 0xb8c15c8a0d01f2 0x1ec454816319e6) (w 0x1b7c26a87d90db6 0x8ec320407b8102 0x26e36f86db02ea 0x3bc436d810b00ed)) (q (w 0x63c0f5816302b6 0x166404d807b0076 0x6404380010102 0x5040ae40198072) (w 0x6601c80190077 0x4ac16380ff00ad 0xe4115806e8073 0x58404c40778002))) (q (q (w 0xe601c807702b2 0x1ee435a861901c9 0x166c01c81e31a62 0x4115801903aa) (w 0x5846fa80ac80ef 0xe40f1807702b2 0x166c00c86b503aa 0x1ee401340398dca)) (q (w 0x68c26f40279a62 0x1de35a889d10b2 0x1dc17080a518dd 0x93203bc12b0596) (w 0x334411181610182 0x6403b407b9bea 0x76a03bc03900f6 0x2c15881910302)))) (q (q (q (w 0x1dc0dd82db02b2 0x122a03bc0390596 0xbc26f407b95ce 0x216445084bb005f) (w 0xbfc38c889b113a 0x31d43be84430f26 0xe400c88a50d6a 0xbc461403980ee)) (q (w 0x238c43485af116e 0x1c643c9877d0072 0x6417f844318ea 0xbe44f800100ee) (w 0x1b9201cc2d705b9 0x294024402f805e 0x1de0dd82db0016 0x24c2040c0bf0891))) (q (q (w 0x2162043c22b0256 0x26e098809989be 0x78a017c001005e 0x7540f140ad9492) (w 0x4c2ae40c1815a 0x1e4c17f871908b2 0x4e63a877d0886 0x4f2062c6d9005d)) (q (w 0x2aac11583e116ca 0x22fc46285910be6 0x34c43dc88c1117a 0x2e5a064c59b0272) (w 0x3c2bf8cdb0a12 0x110c3c988df0b22 0x10244f78310819b 0x112404483e103ce)))))) (q (q (q (q (q (w 0x3343d3844f08c2 0xe841d982050456 0x10c45b8807316f2 0x1e4c17f87510596) (w 0x4e4698893b0886 0x32409f813b0b36 0x2c071815a8113 0x113c49983670eaa)) (q (w 0x18143d3852d0d82 0x110c3f888d311b2 0x113c040880e819b 0x2aac3d38e6707c2) (w 0x2244408d15110e 0x110c3c982cb019a 0x166c09c8d310f72 0x1ec410640818192))) (q (q (w 0x3c5bc86e70742 0x12f41e18b7100e6 0xd447288db0f4e 0x4ec09f808111aa) (w 0x34c449d82cb0d32 0x137c064859b0272 0x17ac05f8bf0806b 0x26840a48a09089e)) (q (w 0x2184435833910c6 0x34c43dc84430f26 0x2d0a040c59b0272 0x1c6404080350262) (w 0x314017801905fe 0x36b410f8242806b 0xb2c00c812b00ee 0xc4c5704081806a)))) (q (q (q (w 0x1eec16b800b005a 0xb2c01a80810b32 0x17440e6402f805e 0x272c3918172806b) (w 0x178c2998ac104aa 0x122c02285f30c0a 0x230445e88bf01be 0x1e4c17f8719115a)) (q (w 0x31d43be84430f8e 0x2067878588808b 0x19e410985c317d9 0x143c2c8825705e6) (w 0x22c478788b31e22 0x166c09c801308be 0x34c449d84430fe2 0x22609f852d0f4e))) (q (q (w 0x64062802f045d 0x4c4039805e805f 0xba062cb43033a 0x312017c89f0002) (w 0x1aec3fc80c58e32 0x227445586730a5a 0x1b6c2cd85f90c06 0x31a064c12b1152)) (q (w 0x4ac165807701c2 0x216400c802f0192 0x31e44f802f0dbe 0xbc06380bd19a1) (w 0x166c06040bd8256 0x216406282fe8183 0x244121811e818b 0x37d466880a1041e))))) (q (q (q (q (w 0x4ac05e80c1018a 0xba050c02f0032 0x1fac2b040bd8db6 0x6405e82cb1152) (w 0x334444f802f0dbe 0x284017801f007e 0x2140cd8514803f 0x226c44e80ed09be)) (q (w 0xbfc38c88ab1152 0x2f442c84430f26 0x7e44f801f0032 0x236446f85910069) (w 0x1c640cd8d310f72 0x1b7c00f403585fe 0x227a00fc001005e 0x122a00ac01f002a))) (q (q (w 0x4e2017c8b31dd6 0x228c01fc6d90dbe 0x3c01e40858b36 0x7741c28b710742) (w 0x9040ed832d058a 0x3e06a80af017e 0x110c3c98bd11155 0x229444e86d9001e)) (q (w 0x2284042859b007e 0x21ac090842a801f 0x218450481491aaa 0x21400787930f72) (w 0x229436c84431a62 0x436f859b007e 0x227c00c801f002a 0x10c0f882dc801f)))) (q (q (q (w 0x11602288c4807b 0x20426f8ac10111 0x110c3e388b91e1e 0xa441d280348103) (w 0x164404084590fde 0xbc0228d310f72 0x137a017c4430f26 0x11401788b10026)) (q (w 0x6445286d9029e 0x542cd803f001e 0x164428d81cc8027 0x1b7c009402f87ce) (w 0x66c0174013802a 0x34c437d877d0f72 0x23244578c750ba2 0x4c42f88c71176))) (q (q (w 0x166c01f800f0002 0x2272007c0150032 0x286424587951502 0x22ac421813106ce) (w 0x1b64144822d05be 0x22940ba81f30256 0x3b3c5d240138dbe 0xb7c09883671432)) (q (w 0x123c01e825d045a 0x166449481a1021e 0x10c40ba80190026 0x3c36f88a503e6) (w 0x444f801f002a 0x2a4531400f85ce 0x3c17782c31b7a 0x144c015401385ba))))))))) (q (q (q (q (q (q (q (q (w 0xb6c0b182b915ea 0x4e019800f0026 0x112c0cc89a30a3d 0x3c00980a50766) (w 0x4ac69382dc8027 0x144c3718ca2802b 0x9f414584a70586 0x75400a80d3058e)) (q (w 0x66009859b001e 0xae40b48a3b01ed 0x2d431a836702b6 0x1b8c26a87d91146) (w 0x4ac203848f0dba 0x6400382c70456 0x4e00781d50026 0x662a084a10a3d))) (q (q (w 0x1c4c2cc8201023d 0x4942898d8115c2 0x660078019094a 0x6200fc2db0091) (w 0x1b8c09c40138026 0xd62cd86dd005f 0x228a01ec6dd001d 0x7240ad403f8c32)) (q (w 0xae40154045806a 0x3c01a803d008a 0x3a01ac00f0dc6 0x1cdc32240458dc6) (w 0x166410880388093 0xad201cc0350256 0x21ac42d885d1342 0x3ca4455408190c6)))) (q (q (q (w 0x1f1c45288a91142 0xe414c88a30886 0x3c371812b007a 0x21dc0a288588073) (w 0x21601c81630572 0x13dc0e38c410b19 0xac401b801d022e 0x199c04281ab1916)) (q (w 0x3c02f86dd0272 0x5640b181bb0026 0x1da042c0350072 0x9540ef40778596) (w 0x181415a8d490ba2 0x228c44d819b0022 0x1f1c44e88a11156 0x229463a86fb0886))) (q (q (w 0x1b7442c807710ee 0x22a4009800f010a 0x3c37180350072 0x552009c859066e) (w 0x400940358092 0x106c323808a8027 0xbfc3a88b7100e6 0x3c37080128073)) (q (w 0x210c48688aa8027 0x126451889b113a 0x36b2009c2e70025 0xbc095815502c2) (w 0x166c14782eb0496 0x454218803303e6 0xbaa017c013001e 0x17c144825d024e))))) (q (q (q (q (w 0xce0958013022a 0x52c02fc1410015 0xcc01d801280ef 0x90c0b880988077) (w 0x45401d80ad0b36 0xcc098802f0026 0xd9c01e8634805f 0x7cc0178115048e)) (q (w 0x3a019c0130862 0xce02280330dc2 0x4c0bb81150029 0xae436e802a8077) (w 0x3c00c803b02c6 0x4a00cc02f0066 0xae00980f5022a 0xac01e802704b9))) (q (q (w 0x4c01780330032 0x3c371800f0dc2 0x18d41b381548033 0x9e015802f007a) (w 0x62019c2330411 0x9c15c8033066e 0x66000802f007a 0x640ba87a90069)) (q (w 0xbc2cc8013007a 0x4e00786e30056 0x4a00cc5191025 0x3e173800f0dc2) (w 0xa24009c59d127a 0x1b943638642804f 0x13b4097402b82b6 0x228a017c0b30952)))) (q (q (q (w 0x1b7401740339b26 0x56c2b282dd0056 0xb72013c00f004e 0x1674007802b84da) (w 0x5fa01ac289005f 0x6bc00a82f700e6 0x3c11c800d03b6 0x1c2ce81770086)) (q (w 0xa240138859006a 0x56c14483670c6a 0xd9c36e8634801b 0x2272006c00d0512) (w 0x228c44d88ab07fa 0x4006815a804f 0x61400e821a801b 0x12a416e8035876e))) (q (q (w 0x76c0ad86c70cda 0x10c00686e50472 0x1ee4019403b801e 0x229402d858f1a62) (w 0xb642c78032807b 0x1ee4452803d05ba 0x1b74144822b1a62 0x58c006803b001e)) (q (w 0x4e0958012801b 0xb72017c12b005d 0x4ac2ce800f00b6 0x226c29c833e8077) (w 0xbdc2dd80730742 0x3ec20381db035e 0x10c007803b01d6 0x31d43be859d02ee)))))) (q (q (q (q (q (w 0x101c013403b8256 0xec01780eb114a 0x340bb822b0026 0xd412640138256) (w 0x5dc0c68013026e 0xb1a009c00d001e 0x34009802781c6 0xee09a889c806b)) (q (w 0xf616882db03b5 0x3415c803910b1 0x5e4005819f046e 0x9ac0dd800f19e6) (w 0xe601a801302b2 0x88c022c17f10b1 0x6bc15880730dba 0x8400580531b4e))) (q (q (w 0x7c0dd81f9042a 0xe40ed82c100ce 0x3c01a800d01fa 0x64455405b8026) (w 0x16c45188a51136 0x7e415882990366 0x19c01c81db035e 0xd400680fd0376)) (q (w 0x36000800f0026 0xd8c1778a930585 0xbec16e80138166 0x66007812b0b3a) (w 0xec465281a90665 0x64095859d0256 0x129c0174019801e 0x4ac00c8177080e)))) (q (q (q (w 0x6408580648033 0x8940ed815b06ce 0x34095859d0db6 0x227200cc043001e) (w 0xbe455889f0a92 0x2164421803b0091 0x76c07d802a806b 0x340078019044a)) (q (w 0x66095859d0086 0x9e00c80270511 0x16740698013058d 0x76c0ca80648027) (w 0xf40ac82db06ce 0x2272009c013052e 0x228c4558813019e 0x6401380128073))) (q (q (w 0x19b2009c00f001a 0x4dc25480b30992 0x1b6c14f82dd05c2 0x5dc006800f0026) (w 0x9a401081e08033 0x640bb8968804f 0x255201dc0130256 0x175431f864900d6)) (q (w 0xb740bc8275050e 0xc0c33684a9093a 0x5dc021800f0216 0x194405d84fe807b) (w 0xe7407f8a050676 0xb74254866d0e6e 0x175c0c780270156 0xdc01e81db04d2))))) (q (q (q (q (w 0x10c006800f0db6 0x5dc205801302b6 0x6600c803b0256 0x63409b80270499) (w 0x4c00c8177001e 0x39c0224019801a 0x5c40bc8137033e 0x9cc0ca8cf30962)) (q (w 0x7c0ed81fb00e6 0xa5c0ac82db02c6 0x3400986e30032 0x52c015400d801e) (w 0x6607082dc8027 0x6e2006c09b0019 0x40064027803a 0xac4541844c801b))) (q (q (w 0x9dc0df82d50416 0x9ac027825a8057 0x3c15081fd0016 0x5e400e8b7c8077) (w 0xf607081fc803b 0x36007811d0019 0x3c0bb84f502dd 0x3c1d8812b0b3a)) (q (w 0x1140bb8014808b 0x1ae409a84de802b 0x8ac04080870d5a 0x306c43e40498256) (w 0x220c440888710f2 0x5450c804880b7 0x1b8411f8843008a 0x76c16e80fb0472)))) (q (q (q (w 0x34095859d04be 0x205200ac043001e 0x22d44608d2305e2 0x1df43e38c7f11b6) (w 0xa6463a8443010e 0x9b400740458256 0x52024c12b0b3a 0x4a00ac0490002)) (q (w 0x3c00a812b0b3a 0x16f41d080448027 0xbec16485b50b76 0x4ac2ce86d902f2) (w 0x5437080130032 0x58a009c00d001e 0x5600982c701c6 0xea022c40d022d))) (q (q (w 0x384022403b81c2 0x1b6401d802a808b 0x1dc1218013001a 0x1674022402b802a) (w 0xae00a800f0056 0x1b6437083370631 0x3400a802b00ee 0x2a541358260802b)) (q (w 0x244010804d056e 0xae0bc8b7d19e6 0x4c01580010029 0x132009c00f001a) (w 0x56007800d0762 0x8a474f80b70315 0x2162015c1b300d2 0x36401580398072))))))) (q (q (q (q (q (q (w 0x19b45388685073e 0x1b6455484a9075a 0x176c0d7804d0dc2 0x6b4205800f001a) (w 0xb8409b8387002a 0x4c03386d905ba 0x3402181db02ee 0x76c02683b7001e)) (q (w 0x56007800d0086 0x1acc5d98aa9085d 0x97c2ed82030cc6 0x1b640ca82bb0c4e) (w 0x1224023805302b2 0x4dc04f86e1011a 0xae007801f02c6 0x13641cf866716b9))) (q (q (w 0xee5d9800f00c6 0x16c41d687bb073d 0x3c554842f0076 0xe1c645827319e6) (w 0x14c02384890056 0x1b6409b809f011a 0x58c033800d0dc2 0x3c00a801f02b2)) (q (w 0x134623402b8026 0xac0bc802119e6 0x3400a8159003e 0xedc00c4015801e) (w 0x3402181db009a 0x1d200cc015001e 0x3415080e118e2 0x7e00c8015001e)))) (q (q (q (w 0x76c02781af16f9 0x3c1c38155026e 0x2c0a080388043 0x1b640da826b0442) (w 0x90c010803d001a 0x19c00686e10db2 0x7c00c8015001e 0x3c00c801d0026)) (q (w 0x5dc053800a802b 0x4c006801505b6 0x22e41c1882e8033 0x286444f879b115a) (w 0x16f450c805b10b2 0x229413a810712d2 0x210c126836700ce 0x7414c8026803b))) (q (q (w 0x1840bb8019005a 0x75c37086d905b6 0x8c424781cb001e 0x66009800d002a) (w 0x16b435984db0cd5 0x13c16681e916fa 0x1b6415582dd00ee 0x17240e5800f0dc2)) (q (w 0x8c40748131091e 0x2d0c00b817a803b 0x1f4c3e387190f6a 0x1a4217844f0c7a) (w 0xdc2de85d9073e 0x1b644528275093a 0xa64002840b001a 0x84200bc00f04de))))) (q (q (q (q (w 0x5541158017152a 0x189c07e810b02a2 0x72c2c786d903b2 0x6400e802d0262) (w 0x3400a823100ce 0x59a00bc013001e 0x740028017094a 0x54118801901d2)) (q (w 0xc12002c013001a 0x140b88bf70216 0x1b8400a80fd0b92 0x3436f800d0026) (w 0x16173800f023a 0x236446f87531de5 0x2744b6400d910e 0x144508877123a))) (q (q (w 0xcfa009c22b001f 0x216444e88430726 0xb9200ac00502c2 0x5400bc15b01c6) (w 0x6c48e40138026 0x5c11581910326 0x66037803e802f 0x640d381891be9)) (q (w 0x374004819304ce 0x5436e815b05ca 0x4c6308a67002e 0x2472009c22b000a) (w 0x56002859b00ba 0x370418e85d1146d 0x19cc008807f0536 0x22ac44e896d11c2)))) (q (q (q (w 0x1f9445088a910ee 0x229469889ab0886 0x81c00a800110b2 0x8ac002812303b6) (w 0x342f988a08023 0x34c449d88a3114a 0x4c11580050022 0x18dc1d08a32801b)) (q (w 0x16fc0f280730b4e 0x2284454887712da 0x34c449d84430f8e 0x24742fc8603114a) (w 0x17e430180708023 0x21644508b7104f6 0x166c00884430f8e 0x228a006c00d000a))) (q (q (w 0x2284454887703ea 0x2294698893b0023 0x1b640008005001a 0x74c15e80b8801b) (w 0x794140829d0536 0x8ac12981648027 0x1744378872d0026 0x338c03f805d113a)) (q (w 0x17942cd88a116e2 0x5642c88770027 0x7942f985c3028d 0x228445588a3136e) (w 0x21dc00bcd311276 0x34452801510b2 0x102006c001000a 0x7942e38385028e)))))) (q (q (q (q (q (w 0x22a443b88a3136e 0x34c449d88591142 0x6636d800c802b 0x41c07f81b70015) (w 0x1e41878e6b1026 0x13544c581e516e2 0x2dc40068ce3000a 0x21dc42c88a1000a)) (q (w 0x249423a80b0803b 0x1cc03c8ce31026 0x1445081e516e2 0x392c28b401f90b2) (w 0xc379887d05da 0x2dc4041807f0dc6 0x36ec32d83cb01ae 0x3444438d15110a))) (q (q (w 0x1f6400f887f10aa 0x34c426a87e51276 0x34002801d0886 0x400686df0032) (w 0xc2c0838e6a8007 0x4a415c80fb0016 0x262c00182db0472 0x228400281e509aa)) (q (w 0x4c452400d8db2 0x21dc42c8005001a 0x1ad436c8014801b 0x4c00b88a48027) (w 0x14006887710b2 0x4e0f28280801b 0x5669889ab0505 0x39da00bc6df0019)))) (q (q (q (w 0x227412b854d0ba2 0x338c3398d890d7a 0x262c22187f11152 0x1fc041807309aa) (w 0x1400988ab16e2 0x4c11585f90c06 0x46444f4013800a 0x22a4007889d0dc6)) (q (w 0x4c13d88ab0c5e 0xc174800d002e 0x17944508b710b36 0x3436d8859000a) (w 0x7c006400390ee 0xcdc00088770006 0x8f4002400390b2 0x1d40368056801b))) (q (q (w 0x1cc001800d01b6 0x16742e9400f96e2 0xc0068005001e 0x9c4548400390b2) (w 0x1445fe400f8b36 0x1d410b8a350552 0xc00680050762 0x45436c86df001e)) (q (w 0x2545b8400f8006 0x249469a8a7e8027 0x2dc4039827f04f6 0x15445083e10be6) (w 0x1f1c00288a50026 0x22ac6308a670886 0x3400786df1146 0x1cc065400f8db2))))) (q (q (q (q (w 0x4b4006800316e2 0x962009c00f001a 0x4542cd8a9107fe 0xcc13f8b70802f) (w 0x2a5c44f87670dba 0x22a445188a1114a 0x318453384d50f56 0x4c00b80050206)) (q (w 0x454001800d001e 0xacc44e40138006 0x22a4455889f0232 0x1b6c37185e50c5e) (w 0x22a462888aa802f 0x2cc5e984db0b7a 0x1f9400b859d0db6 0x34009800f0886))) (q (q (w 0x4c08a84e8802f 0x2164001800f002e 0x1ec44f40038002 0x434163400f9136) (w 0x5e0498a2e8027 0x7600180198222 0x2c4528293001d 0x3e63a8989000a)) (q (w 0x8bc0e084d703d9 0x242ce82c700b2 0x214c36c8005001e 0x3e00e80030222) (w 0x93a00bc0170005 0x5200fc005163a 0xb1c115842d1d7e 0x3c002801f0012)))) (q (q (q (w 0x8ac00a4009803a 0xc0888008801f 0x322466586ac8013 0x39bc11580590186) (w 0xc086800b058e 0x444004801d0db2 0x8ac03e40158006 0x24001842d0026)) (q (w 0x8ba004c005002a 0x1b6400180091926 0x2ff2004c0030226 0x25c1f8842d001e) (w 0x1d410b859d00e6 0xc00281ef0762 0x17d4163400f8012 0x28c22685bb0b3a))) (q (q (w 0x3c00383b50046 0x1582003c0090006 0x6c492802d15da 0x21dc00581e50126) (w 0xc002889f1142 0x43436c80070012 0x1e00181110006 0x1c004c11102ad)) (q (w 0x44c00140078006 0x1e0008007001f 0x4e00382af0005 0x462ce81ef0021) (w 0x1426a87ab0032 0x229400980070006 0xc00480030222 0x1b7c003c001001e)))))))) (q (q (q (q (q (w 0x20a42a688348013 0x4e17f8751088e 0x7b400985b910f9 0x41417f8e6b0ea2) (w 0x57c2ce84d70a4e 0x2c02c80930a4a 0x4e0018005058e 0x6c41b3802f1151)) (q (w 0x41473584c10572 0xc00586db10ee 0x43400380090026 0x44400140078006) (w 0x55c00780070013 0x400181110006 0xc0898016800f 0x5636e80068027))) (q (q (w 0x1c00187630015 0x226c68188aa8017 0x110c3e386e31146 0x1400980070016) (w 0x2e001810d002a 0x1eac370801112fd 0x2c009800509aa 0x55c004800f000e)) (q (w 0xe00181110006 0x32003c02505fd 0x80451840098002 0xc4356400b894a) (w 0x332c00083251926 0xc42007c0030db2 0x3a008c3c10572 0x1574452400f8dbe)))) (q (q (q (w 0x22a427380011136 0xc2009c82d113e 0xc2b084471926 0x139c00986db0002) (w 0x20b4004800f1152 0x4e370800f913e 0x44401481570349 0xc2400ac1c3021a)) (q (w 0x7fc45081e50b7e 0x229400180050016 0x3c43b889b0012 0x3c37180131152) (w 0x1f1c00a8d028017 0x1436e88ab0886 0x3c44d80091146 0x44c00786e30016))) (q (q (w 0x3cc09240098012 0x3c444f400b8006 0x2cc26d83b110b2 0x1c450400f8012) (w 0x7cc002885910ee 0x4e00180090862 0x3c2f38b650d9d 0x2442c80b30762)) (q (w 0x23c007c0010026 0xae44ef40138012 0x10c40f9804b0d12 0x4c0048003001e) (w 0x1584276889e802b 0x2cc08d804b09b6 0xc21881f310ee 0xbfc3a884430fca))))) (q (q (q (q (w 0x4c73588a9002a 0x2421881f3001e 0x324c1a740138006 0x1444f82450006) (w 0x1b7c37088770006 0x2421881f30db2 0xc34c8013001e 0x7cc0088876802b)) (q (w 0x4600180090862 0x143708245113d 0x10c40f988770d32 0x4200bc6d90006) (w 0x228400b81e5081e 0x1421881f310ee 0x1b7c00980150b32 0x3e0018009001e))) (q (q (w 0x7cc43b8e6b02d5 0x3c00180090862 0x400280131142 0xc00380048013) (w 0x142e9800c800f 0x2282007c0030b2e 0x4643b8007800e 0x22007c00f10b2)) (q (w 0x3e00780138212 0x3a00ac0ff0011 0x3bc482400f8002 0x5e44f8003000a) (w 0x1a40d181c515ed 0x65c57385070a12 0x244c0398447189e 0x226c059806d09b6)))) (q (q (q (w 0x227444f80090ae6 0x31d437d84430f26 0x5c63089eb000a 0xb4c19240198d6a) (w 0x1b6c00c8017113e 0x2cc0a68912802f 0x660048003001a 0x5c00c831b0019)) (q (w 0x4c42c8877000e 0x3636e80078002 0x41c00a805f0015 0x2d6a005c0070012) (w 0xdc01a8cdd038e 0x13dc059889b19c6 0x227400380090006 0x3c4518d310ef6))) (q (w 0x2e005800d000a 0x600088590022 0x166436e8cef04c9 0x40ba86e10016) (w 0xc002800f000e 0x408280088003 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h95 h96 h107 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2563858 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z966 u81 81),Z1898,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z315,Z4045,Z315,Z315⟩,(R Z1151 u55 55),Z2057,(R Z2990 u50 50)⟩,⟨(R u75 Z543 75),(R u82 Z1331 82),Z2267,Z3380⟩,⟨Z712,(R Z1548 u96 96),(R Z2460 u64 64),Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),(R u98 Z1937 98),Z2788⟩,⟨⟨Z343,(R (R Z4073 u32 32) u96 96),Z343,Z343⟩,(R Z1203 u32 32),Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u75 Z593 75),Z1404,(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨(R u75 Z751 75),Z1746,Z2598,Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3945,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1057,Z1988,Z2898⟩,⟨⟨Z399,Z4129,Z399,Z399⟩,Z1245,(R u98 Z2148 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z634,Z1447,Z2356,Z3553⟩,⟨Z807,(R u34 Z1802 34),Z2653,Z3816⟩⟩,⟨⟨⟨Z276,Z3975,Z276,Z276⟩,Z1100,Z2028,Z2946⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4162,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1280,Z2239,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),Z2378,Z3620⟩,⟨Z926,Z1852,(R Z2696 u114 114),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3895,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R Z1903 u97 97),Z2757⟩,⟨⟨Z323,(R (R Z4050 u32 32) u96 96),Z323,Z323⟩,Z1158,Z2061,Z2997⟩,⟨(R u107 (R u75 Z548 75) 107),Z1343,Z2285,Z3399⟩,⟨Z718,(R u63 Z1566 63),(R u128 Z2477 128),Z3739⟩⟩,⟨⟨⟨Z146,Z3923,Z146,Z146⟩,Z1021,(R u98 Z1948 98),(R Z2802 u114 114)⟩,⟨⟨Z347,(R (R Z4077 u32 32) u96 96),Z347,Z347⟩,Z1215,(R u107 Z2106 107),(R u128 Z3109 128)⟩,⟨(R u75 Z599 75),(R Z1420 u32 32),Z2330,Z3517⟩,⟨Z778,(R u107 Z1777 107),(R (R Z2620 u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3952,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1065,(R (R Z2008 u111 111) u119 119),(R u128 Z2902 128)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R Z1256 u17 17),(R u98 Z2157 98),(R u128 Z3217 128)⟩,⟨Z647,Z1464,Z2361,Z3574⟩,⟨Z818,(R u34 Z1813 34),Z2664,Z3827⟩⟩,⟨⟨⟨Z288,Z3979,Z288,Z288⟩,(R u82 Z1109 82),Z2041,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z450 65),Z1288,Z2243,Z3318⟩,⟨Z667,Z1507,(R u63 Z2385 63),Z3639⟩,⟨(R Z941 u17 17),Z1867,Z2710,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3902,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R u34 Z1910 34),Z2768⟩,⟨⟨Z332,Z4059,Z332,Z332⟩,(R (R Z1177 u95 95) u119 119),Z2070,(R Z3013 u114 114)⟩,⟨(R u107 (R u75 Z556 75) 107),(R (R Z1367 u11 11) u59 59),(R Z2302 u61 61),Z3462⟩,⟨Z722,(R u63 Z1572 63),Z2499,Z3756⟩⟩,⟨⟨⟨Z174,Z3930,Z174,Z174⟩,Z1038,Z1958,Z2871⟩,⟨⟨Z357,Z4108,Z357,Z357⟩,(R Z1230 u96 96),(R u34 Z2119 34),Z3117⟩,⟨Z618,Z1430,Z2339,Z3531⟩,⟨Z784,(R u107 Z1789 107),Z2636,Z3793⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3959,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1074 u81 81),Z2013,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1264,Z2166,Z3223⟩,⟨Z652,(R Z1473 u61 61),Z2365,Z3579⟩,⟨(R Z829 u96 96),(R u98 Z1828 98),(R Z2673 u50 50),Z3831⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4025,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1119 82),Z2045,Z2965⟩,⟨Z497,(R u18 Z1303 18),(R u107 Z2253 107),Z3325⟩,⟨Z674,Z1520,(R u63 Z2398 63),Z3661⟩,⟨Z951,Z1881,(R (R Z2726 u55 55) u61 61),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3909,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u34 Z1922 34),Z2781⟩,⟨⟨Z336,Z4064,Z336,Z336⟩,Z1182,(R (R Z2088 u33 33) u43 43),Z3071⟩,⟨Z565,(R (R Z1389 u95 95) u123 123),Z2320,Z3467⟩,⟨(R Z747 u11 11),(R u98 Z1735 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3761⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3936,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1048 u17 17),(R Z1979 u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z385,Z4113,Z385,Z385⟩,Z1235,(R u34 Z2131 34),Z3195⟩,⟨Z630,(R Z1442 u96 96),Z2344,Z3540⟩,⟨Z792,(R Z1795 u97 97),(R (R Z2645 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3966 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2019,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4157,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1271,(R (R (R u107 Z2217 107) u111 111) u123 123),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z657,Z1490,Z2374,Z3594⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2681,Z3837⟩⟩,⟨⟨⟨Z308,Z4038,Z308,Z308⟩,Z1130,Z2053,Z2971⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),(R u107 Z2257 107),Z3335⟩,⟨Z701,Z1535,Z2450,Z3683⟩,⟨Z961,Z1888,(R (R Z2748 u119 119) u125 125),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3884,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z967 u81 81),(R Z1899 u97 97),Z2753⟩,⟨⟨Z317,Z4046,Z317,Z317⟩,(R Z1153 u55 55),Z2058,Z2992⟩,⟨(R u75 Z544 75),(R u82 Z1332 82),Z2275,Z3385⟩,⟨Z713,(R Z1549 u96 96),(R u128 Z2473 128),Z3726⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3917,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u82 Z1010 82),(R u98 Z1938 98),Z2789⟩,⟨⟨Z344,(R (R Z4074 u32 32) u96 96),Z344,Z344⟩,Z1211,Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u75 Z595 75),Z1410,(R Z2327 u125 125),Z3495⟩,⟨(R u75 Z755 75),Z1752,(R (R Z2615 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3946 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,Z1997,(R u128 Z2899 128)⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,Z1247,(R u98 Z2151 98),(R u128 Z3214 128)⟩,⟨Z639,Z1452,Z2357,Z3559⟩,⟨Z812,(R u34 Z1810 34),Z2654,Z3817⟩⟩,⟨⟨⟨Z277,Z3976,Z277,Z277⟩,(R u82 Z1103 82),Z2031,Z2947⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4163,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R Z1282 u81 81),Z2240,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z664,(R Z1498 u125 125),Z2379,Z3632⟩,⟨Z934,Z1854,(R Z2699 u114 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3896,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z972 18),(R Z1904 u97 97),Z2761⟩,⟨⟨Z328,Z4053,Z328,Z328⟩,Z1161,Z2062,Z2998⟩,⟨(R u75 Z550 75),(R Z1363 u59 59),(R Z2297 u61 61),Z3439⟩,⟨Z719,(R u63 Z1568 63),(R u128 Z2481 128),Z3741⟩⟩,⟨⟨⟨Z159,Z3924,Z159,Z159⟩,Z1023,(R u98 Z1949 98),(R Z2804 u114 114)⟩,⟨⟨Z348,(R (R Z4078 u32 32) u96 96),Z348,Z348⟩,Z1218,Z2109,(R u128 Z3110 128)⟩,⟨(R u75 Z600 75),Z1423,Z2331,Z3521⟩,⟨Z779,Z1779,Z2623,Z3787⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3955,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1069,(R (R Z2009 u111 111) u119 119),(R u128 Z2903 128)⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,(R Z1259 u17 17),(R u98 Z2160 98),(R u128 Z3218 128)⟩,⟨Z648,(R Z1469 u61 61),Z2362,Z3575⟩,⟨Z821,(R u34 Z1814 34),Z2665,Z3828⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3980,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1113 82),Z2042,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R Z2247 u43 43),Z3320⟩,⟨Z668,Z1509,(R u63 Z2390 63),Z3641⟩,⟨Z948,(R Z1875 u33 33),(R (R Z2721 u55 55) u61 61),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3903 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z985 18),(R u34 Z1911 34),(R Z2776 u50 50)⟩,⟨⟨Z333,Z4060,Z333,Z333⟩,(R (R Z1179 u95 95) u119 119),Z2071,(R Z3015 u114 114)⟩,⟨(R u107 (R u75 Z557 75) 107),(R u75 Z1370 75),Z2307,Z3463⟩,⟨Z723,(R u63 Z1573 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3758⟩⟩,⟨⟨⟨Z184,Z3931,Z184,Z184⟩,Z1039,Z1959,Z2872⟩,⟨⟨Z377,Z4109,Z377,Z377⟩,(R Z1232 u96 96),(R u34 Z2122 34),(R Z3121 u123 123)⟩,⟨Z621,Z1436,Z2341,Z3536⟩,⟨Z786,(R u107 Z1790 107),(R (R Z2641 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3960,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z2014,Z2912⟩,⟨⟨(R u1 Z423 1),Z4153,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1265,(R u107 (R u75 Z2200 75) 107),(R Z3228 u125 125)⟩,⟨Z653,Z1478,Z2368,Z3582⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1829 98),Z2678,Z3832⟩⟩,⟨⟨⟨Z300,Z4033,Z300,Z300⟩,(R u82 Z1120 82),Z2046,Z2966⟩,⟨Z498,(R u18 Z1306 18),(R u107 Z2254 107),Z3327⟩,⟨Z675,Z1532,(R u63 Z2402 63),Z3670⟩,⟨Z952,Z1882,Z2736,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3912,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R u34 Z1924 34),Z2782⟩,⟨⟨Z340,(R (R Z4067 u32 32) u96 96),Z340,Z340⟩,Z1186,(R u107 Z2091 107),Z3087⟩,⟨Z584,Z1394,(R (R Z2323 u111 111) u125 125),Z3488⟩,⟨Z748,(R u98 Z1736 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3937,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,(R Z1982 u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,Z1236,(R u34 Z2134 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z631,(R Z1443 u96 96),Z2345,Z3542⟩,⟨Z795,Z1799,(R (R Z2646 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨Z244,Z3969,Z244,Z244⟩,(R u18 Z1087 18),Z2020,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,Z2223,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z658,(R Z1494 u95 95),Z2375,Z3595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1839 98),Z2682,Z3840⟩⟩,⟨⟨⟨Z309,Z4040,Z309,Z309⟩,Z1132,Z2054,Z2977⟩,⟨(R u75 Z539 75),(R u82 Z1325 82),(R u107 Z2258 107),Z3337⟩,⟨Z704,Z1536,(R Z2456 u64 64),Z3684⟩,⟨Z962,Z1892,(R Z2749 u119 119),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z969 u81 81),(R Z1900 u97 97),Z2755⟩,⟨⟨Z318,Z4048,Z318,Z318⟩,(R Z1154 u55 55),Z2059,Z2994⟩,⟨(R u107 (R u75 Z545 75) 107),Z1337,Z2276,Z3392⟩,⟨Z716,(R Z1550 u96 96),(R u128 Z2475 128),Z3733⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3918,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R Z2800 u114 114)⟩,⟨⟨Z345,(R (R Z4075 u32 32) u96 96),Z345,Z345⟩,Z1212,(R u107 Z2102 107),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u75 Z596 75),Z1414,(R (R Z2328 u111 111) u125 125),Z3496⟩,⟨(R (R Z774 u95 95) u111 111),Z1765,(R (R Z2616 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3949,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R (R Z2005 u111 111) u119 119),(R u128 Z2900 128)⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,Z1248,(R u98 Z2152 98),(R u128 Z3215 128)⟩,⟨Z643,Z1453,Z2358,Z3560⟩,⟨Z814,(R u34 Z1811 34),Z2655,Z3823⟩⟩,⟨⟨⟨Z282,Z3977,Z282,Z282⟩,(R u82 Z1107 82),Z2039,Z2948⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4164,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R Z1285 u81 81),Z2241,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z665,(R (R Z1499 u95 95) u125 125),Z2380,Z3633⟩,⟨Z935,Z1860,Z2700,Z3858⟩⟩⟩,⟨⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R u18 Z974 18),Z1905,Z2762⟩,⟨⟨Z329,Z4055,Z329,Z329⟩,Z1167,Z2063,Z3001⟩,⟨(R u107 (R u75 Z551 75) 107),(R (R Z1364 u11 11) u59 59),(R Z2299 u61 61),Z3445⟩,⟨Z720,(R u63 Z1569 63),(R Z2483 u111 111),Z3745⟩⟩,⟨⟨⟨Z172,(R (R Z3925 u32 32) u96 96),Z172,Z172⟩,Z1027,(R u98 Z1950 98),(R Z2805 u114 114)⟩,⟨⟨Z352,Z4104,Z352,Z352⟩,Z1224,(R Z2115 u97 97),(R u128 Z3114 128)⟩,⟨Z606,Z1424,Z2332,Z3524⟩,⟨Z781,(R u107 Z1780 107),Z2624,Z3789⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3956,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1070 u81 81),(R (R Z2010 u111 111) u119 119),Z2904⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,(R Z1260 u17 17),(R u98 Z2161 98),(R u128 Z3219 128)⟩,⟨Z650,(R Z1470 u61 61),Z2363,Z3577⟩,⟨(R Z826 u96 96),(R u98 Z1826 98),(R Z2670 u50 50),Z3829⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4017,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2043,(R (R Z2961 u123 123) u125 125)⟩,⟨Z486,(R u18 Z1293 18),(R u107 Z2250 107),Z3321⟩,⟨Z670,Z1510,(R u63 Z2392 63),Z3644⟩,⟨Z949,(R Z1877 u33 33),(R (R Z2722 u55 55) u61 61),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3906,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),(R u34 Z1916 34),(R Z2778 u50 50)⟩,⟨⟨Z334,Z4061,Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),Z2074,(R Z3016 u114 114)⟩,⟨(R u107 (R u75 Z558 75) 107),(R u75 Z1375 75),Z2309,Z3464⟩,⟨Z724,(R u34 Z1719 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3759⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,(R Z1044 u17 17),Z1962,Z2878⟩,⟨⟨Z378,Z4110,Z378,Z378⟩,(R Z1233 u96 96),(R u34 Z2125 34),Z3177⟩,⟨Z622,Z1440,Z2342,Z3538⟩,⟨Z788,Z1791,(R (R Z2642 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3964,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z2016,Z2922⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1267,(R u107 (R u75 Z2205 75) 107),(R u63 Z3246 63)⟩,⟨Z654,Z1479,Z2370,Z3589⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2679,Z3833⟩⟩,⟨⟨⟨Z305,Z4034,Z305,Z305⟩,(R u82 Z1121 82),Z2047,Z2968⟩,⟨(R Z506 u66 66),(R u82 Z1316 82),(R u107 Z2255 107),Z3328⟩,⟨Z680,Z1533,Z2435,Z3680⟩,⟨Z953,Z1886,Z2745,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3913,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u82 Z1007 82),(R u98 Z1932 98),Z2783⟩,⟨⟨Z341,(R (R Z4069 u32 32) u96 96),Z341,Z341⟩,Z1189,(R u107 Z2093 107),Z3091⟩,⟨(R Z588 u11 11),Z1398,(R Z2324 u111 111),Z3489⟩,⟨(R Z749 u11 11),(R u98 Z1739 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩⟩,⟨⟨⟨Z194,Z3939,Z194,Z194⟩,Z1052,(R Z1983 u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z395,Z4127,Z395,Z395⟩,Z1239,(R u34 Z2135 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z632,(R Z1445 u96 96),Z2351,Z3543⟩,⟨Z804,(R u34 Z1800 34),Z2647,Z3810⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3971,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1089 18),Z2021,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2235,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z659,(R (R Z1495 u95 95) u125 125),Z2376,Z3596⟩,⟨Z917,(R u98 Z1841 98),Z2692,Z3847⟩⟩,⟨⟨⟨Z310,Z4041,Z310,Z310⟩,Z1135,Z2055,Z2978⟩,⟨(R u75 Z541 75),(R u82 Z1328 82),(R u107 Z2259 107),Z3339⟩,⟨Z706,Z1545,(R Z2458 u64 64),Z3686⟩,⟨Z963,Z1893,(R (R Z2750 u119 119) u125 125),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R Z1901 u97 97),Z2756⟩,⟨⟨Z320,Z4049,Z320,Z320⟩,(R Z1155 u55 55),Z2060,Z2995⟩,⟨(R u107 (R u75 Z547 75) 107),Z1341,Z2283,Z3397⟩,⟨Z717,(R Z1552 u96 96),Z2476,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3919,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R Z2801 u114 114)⟩,⟨⟨Z346,(R (R Z4076 u32 32) u96 96),Z346,Z346⟩,Z1214,(R u107 Z2103 107),(R u128 Z3108 128)⟩,⟨(R u75 Z598 75),(R Z1415 u32 32),Z2329,Z3500⟩,⟨Z777,(R (R Z1768 u33 33) u43 43),(R (R Z2619 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3951,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1064,(R Z2006 u111 111),Z2901⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,Z1251,(R u98 Z2154 98),(R u128 Z3216 128)⟩,⟨Z646,Z1455,Z2359,Z3572⟩,⟨Z816,(R u34 Z1812 34),Z2656,Z3826⟩⟩,⟨⟨⟨Z287,Z3978,Z287,Z287⟩,(R u82 Z1108 82),Z2040,Z2958⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1286 u81 81),Z2242,Z3317⟩,⟨Z666,Z1500,Z2381,Z3635⟩,⟨Z937,Z1866,Z2707,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3901,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),(R u34 Z1906 34),Z2767⟩,⟨⟨Z330,Z4056,Z330,Z330⟩,(R Z1176 u95 95),Z2064,Z3007⟩,⟨(R u107 (R u75 Z554 75) 107),(R (R Z1366 u11 11) u59 59),(R Z2300 u61 61),Z3460⟩,⟨Z721,(R u63 Z1571 63),Z2488,Z3749⟩⟩,⟨⟨⟨Z173,Z3928,Z173,Z173⟩,Z1032,Z1955,Z2859⟩,⟨⟨Z353,Z4105,Z353,Z353⟩,Z1227,Z2117,(R u128 Z3115 128)⟩,⟨Z617,Z1429,Z2333,Z3525⟩,⟨Z782,(R u107 Z1781 107),Z2630,Z3792⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3957,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1072 u81 81),Z2011,(R u128 Z2905 128)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1262,(R u98 Z2163 98),Z3222⟩,⟨Z651,(R Z1471 u61 61),Z2364,Z3578⟩,⟨(R Z828 u96 96),(R u98 Z1827 98),(R Z2671 u50 50),Z3830⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4019 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2044,(R (R Z2964 u123 123) u125 125)⟩,⟨Z492,(R u18 Z1299 18),(R u107 Z2252 107),Z3323⟩,⟨Z671,Z1519,(R u63 Z2396 63),Z3651⟩,⟨Z950,Z1880,(R (R Z2724 u55 55) u61 61),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3908,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u82 Z998 82),(R u34 Z1917 34),(R Z2779 u50 50)⟩,⟨⟨Z335,Z4063,Z335,Z335⟩,(R (R Z1181 u95 95) u119 119),Z2083,(R Z3017 u114 114)⟩,⟨(R u75 Z559 75),(R u75 Z1381 75),Z2311,Z3465⟩,⟨(R Z746 u11 11),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2525,Z3760⟩⟩,⟨⟨⟨Z187,Z3935,Z187,Z187⟩,(R Z1046 u17 17),Z1971,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z384,Z4112,Z384,Z384⟩,(R Z1234 u96 96),(R u34 Z2128 34),Z3194⟩,⟨Z628,(R Z1441 u96 96),Z2343,Z3539⟩,⟨Z790,(R u107 Z1792 107),(R Z2644 u123 123),Z3803⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3965,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2017,Z2932⟩,⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1268,(R u107 (R u75 Z2211 75) 107),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z656,Z1481,Z2371,Z3591⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2680,Z3835⟩⟩,⟨⟨⟨Z307,(R (R Z4035 u32 32) u96 96),Z307,Z307⟩,Z1129,Z2052,Z2969⟩,⟨(R Z509 u66 66),(R u82 Z1319 82),(R u107 Z2256 107),Z3333⟩,⟨Z687,Z1534,Z2448,Z3682⟩,⟨Z960,Z1887,(R (R Z2747 u119 119) u125 125),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3914,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),(R u98 Z1936 98),Z2787⟩,⟨⟨Z342,(R (R Z4070 u32 32) u96 96),Z342,Z342⟩,Z1192,(R u107 Z2094 107),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z590 u11 11),Z1403,(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨(R Z750 u11 11),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2594,Z3764⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3940,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,(R Z1984 u55 55),(R u128 Z2896 128)⟩,⟨⟨Z398,Z4128,Z398,Z398⟩,Z1242,(R u98 Z2145 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z633,(R Z1446 u96 96),Z2354,Z3547⟩,⟨Z805,(R u34 Z1801 34),Z2652,Z3813⟩⟩,⟨⟨⟨Z275,Z3972,Z275,Z275⟩,(R u18 Z1094 18),Z2025,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4161,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,Z2236,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z660,(R (R Z1496 u95 95) u125 125),Z2377,Z3613⟩,⟨Z922,Z1850,Z2693,Z3848⟩⟩,⟨⟨⟨Z314,Z4044,Z314,Z314⟩,Z1141,Z2056,(R Z2989 u50 50)⟩,⟨(R u107 (R u75 Z542 75) 107),(R u82 Z1329 82),Z2262,Z3341⟩,⟨Z707,Z1546,(R Z2459 u64 64),Z3688⟩,⟨(R Z964 u81 81),Z1894,(R Z2751 u125 125),Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
