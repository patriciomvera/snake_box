import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2400306 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115557073053) (lf 4722911483303528431672) (lf 9518817198302440800262)) (node (lf 14161436819) (lf 15906513101) (lf 15369109520) (lf 14161436819)) (node (lf 1384611) (lf 66526426882073) (lf 123156980039726) (lf 1384611)) (node (lf 106114751766673) (lf 15571108038) (lf 131955220676686) (lf 106114751766673))) (node (node (lf 11208417415) (lf 581699) (lf 974911) (lf 11208417415)) (node (lf 118209782145171) (lf 62127843434513) (lf 10201284632) (lf 118209782145171)) (node (lf 11745419399) (lf 136903761928345) (lf 15369420854) (lf 11745419399)) (node (lf 12148170901) (lf 15906660523) (lf 1015898) (lf 12148170901))) (node (node (lf 42333143965709) (lf 1876173) (lf 3309861) (lf 42333143965709)) (node (lf 50031738707979) (lf 8265082710607389065360) (lf 117658213859356) (lf 50031738707979)) (node (lf 3020251149) (lf 123709890863261) (lf 1015866) (lf 3020251149)) (node (lf 100617260679318) (lf 1974385) (lf 1015922) (lf 100617260679318))) (node (node (lf 13892706439) (lf 13490512009) (lf 3252619) (lf 13892706439)) (node (lf 1581209) (lf 16443482325) (lf 1335386) (lf 1581209)) (node (lf 96218677297294) (lf 15101305049) (lf 737347) (lf 96218677297294)) (node (lf 136901614297241) (lf 531487984525656114) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1597575) (lf 4362592303) (lf 136905573990584) (lf 1597575)) (node (lf 1237015) (lf 4058707078566841499718) (lf 9664692240) (lf 1237015)) (node (lf 1876137) (lf 119311441764505) (lf 11677876270) (lf 1876137)) (node (lf 132503030800529) (lf 15168225446) (lf 14362034262) (lf 132503030800529))) (node (node (lf 756688309946753158) (lf 1630403) (lf 576525630872207422) (lf 756688309946753158)) (node (lf 118209782145159) (lf 62128917192721) (lf 131951596797976) (lf 118209782145159)) (node (lf 11879653543) (lf 423388948615282714) (lf 12214829110) (lf 11879653543)) (node (lf 16443220149) (lf 1859787) (lf 136354475212896) (lf 16443220149))) (node (node (lf 9731956875) (lf 118211393167559) (lf 3195205) (lf 9731956875)) (node (lf 1286173) (lf 1728595) (lf 131951865233436) (lf 1286173)) (node (lf 15906250925) (lf 6510338135) (lf 117660629778496) (lf 15906250925)) (node (lf 35737953558553) (lf 4722875450107657584688) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 9731956873) (lf 15638012041) (lf 85771570872336) (lf 9731956873)) (node (lf 1843393) (lf 4353854988144777773126) (lf 1335410) (lf 1843393)) (node (lf 35737416622097) (lf 1859683) (lf 1876163) (lf 35737416622097)) (node (lf 136901614182553) (lf 136905641074869) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1335443) (lf 1581121) (lf 576529479565541436) (lf 1335443)) (node (lf 100615582834835) (lf 114363102478534) (lf 95667712540696) (lf 100615582834835)) (node (lf 1026919682631073954) (lf 136903762043081) (lf 105565330604086) (lf 1026919682631073954)) (node (lf 8855301943827363070096) (lf 16175145129) (lf 14362230870) (lf 8855301943827363070096))) (node (node (lf 5033385995) (lf 11953940565911115726914) (lf 8658067521) (lf 5033385995)) (node (lf 14563877015) (lf 123709085573321) (lf 10940022812) (lf 14563877015)) (node (lf 15637815465) (lf 53332555817045) (lf 13825065018) (lf 15637815465)) (node (lf 4353710855362368126998) (lf 1941613) (lf 1876082) (lf 4353710855362368126998))) (node (node (lf 113809185431687) (lf 118211393151111) (lf 3244363) (lf 113809185431687)) (node (lf 1269903) (lf 117661905731730) (lf 11678277678) (lf 1269903)) (node (lf 61026184060967) (lf 6376054863) (lf 131954281152576) (lf 61026184060967)) (node (lf 106115288719541) (lf 1085497268139327664) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 14027202705) (lf 13893214411) (lf 9664151568) (lf 14027202705)) (node (lf 1008911880117485712) (lf 118211661586583) (lf 100067235512366) (lf 1008911880117485712)) (node (lf 106114751783085) (lf 1876195) (lf 16643981379) (lf 106114751783085)) (node (lf 279256166205636634) (lf 8121147447) (lf 279256166205636634) (lf 279256166205636634)))) (node (node (node (lf 9597689991) (lf 12953559217) (lf 1056863) (lf 9597689991)) (node (lf 100615582834823) (lf 113813011087502) (lf 10201096216) (lf 100615582834823)) (node (lf 11745435815) (lf 136903762026649) (lf 117659958689846) (lf 11745435815)) (node (lf 819754100241744018) (lf 136905372803241) (lf 1876058) (lf 819754100241744018))) (node (node (lf 13624270987) (lf 1679561) (lf 8657969217) (lf 13624270987)) (node (lf 7969822186296669536392) (lf 123709085573265) (lf 105563585773596) (lf 7969822186296669536392)) (node (lf 10994466657705893576714) (lf 68725987057749) (lf 1876026) (lf 10994466657705893576714)) (node (lf 100617327796375) (lf 7584211023) (lf 16107061360) (lf 100617327796375))) (node (node (lf 11745222795) (lf 1646665) (lf 3195235) (lf 11745222795)) (node (lf 1286289) (lf 16443416787) (lf 1335363) (lf 1286289)) (node (lf 792729753094504590) (lf 576514084926357592) (lf 13825065027) (lf 792729753094504590)) (node (lf 106115288719513) (lf 65428794531891) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 12013723795) (lf 14027432139) (lf 113259361976336) (lf 12013723795)) (node (lf 1400995) (lf 118211594469526) (lf 13087653934) (lf 1400995)) (node (lf 132503030849705) (lf 15638225095) (lf 117661569302606) (lf 132503030849705)) (node (lf 35738222026781) (lf 2039929) (lf 35738222026781) (lf 35738222026781))))) (node (node (node (node (lf 1138823) (lf 103915929829532) (lf 136904835801273) (lf 1138823)) (node (lf 99516339626131) (lf 15906611405) (lf 131951059927056) (lf 99516339626131)) (node (lf 1482915) (lf 66526963769369) (lf 11677769774) (lf 1482915)) (node (lf 132504104607917) (lf 15571108006) (lf 13825359950) (lf 132504104607917))) (node (node (lf 13355901063) (lf 614467) (lf 909407) (lf 13355901063)) (node (lf 12282159239) (lf 53331750395921) (lf 123155503644696) (lf 12282159239)) (node (lf 12282290311) (lf 8265118743802991411352) (lf 131953610063926) (lf 12282290311)) (node (lf 16443154611) (lf 1941707) (lf 15369764960) (lf 16443154611))) (node (node (lf 918828891648401546) (lf 1026937276964864194) (lf 3326251) (lf 918828891648401546)) (node (lf 10537361555) (lf 8855378520966094717072) (lf 10469720092) (lf 10537361555)) (node (lf 11879686315) (lf 123160135106764) (lf 12885450816) (lf 11879686315)) (node (lf 1515577) (lf 62129856946257) (lf 16644014200) (lf 1515577))) (node (node (lf 113811198697607) (lf 14564335817) (lf 3187075) (lf 113811198697607)) (node (lf 1843353) (lf 16443416725) (lf 15033720928) (lf 1843353)) (node (lf 1450033) (lf 15101305041) (lf 1597530) (lf 1450033)) (node (lf 136902151184565) (lf 2007157) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 1204363) (lf 4228341815) (lf 136904768684216) (lf 1204363)) (node (lf 47832447000599) (lf 3468348217263261270030) (lf 85772107743256) (lf 47832447000599)) (node (lf 1482925) (lf 123709622509769) (lf 136351119769646) (lf 1482925)) (node (lf 132504104607889) (lf 1908841) (lf 123159664394326) (lf 132504104607889))) (node (node (lf 900812294115631238) (lf 1663171) (lf 8658067577) (lf 900812294115631238)) (node (lf 7896026202252887867526) (lf 123709085573325) (lf 10201481240) (lf 7896026202252887867526)) (node (lf 12416524455) (lf 423388948615217178) (lf 12885426234) (lf 12416524455)) (node (lf 9002857885867424759956) (lf 1859755) (lf 15033401440) (lf 9002857885867424759956))) (node (node (lf 96216999387275) (lf 13893181639) (lf 3227973) (lf 96216999387275)) (node (lf 414364153013288972) (lf 63228026216531) (lf 10469916700) (lf 414364153013288972)) (node (lf 15906349229) (lf 6510338127) (lf 12885639232) (lf 15906349229)) (node (lf 66524816023607) (lf 132507057660081) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 11879456911) (lf 8560262142083443769480) (lf 10939924496) (lf 11879456911)) (node (lf 15100780697) (lf 4353854988144777773078) (lf 16643981347) (lf 15100780697)) (node (lf 62126769446959) (lf 1594329250314862626) (lf 16107044931) (lf 62126769446959)) (node (lf 7084382990303170461848) (lf 134705476960436) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 1597587) (lf 576496490592567352) (lf 576529479028670524) (lf 1597587)) (node (lf 10268893319) (lf 936862535504150670) (lf 100065759117336) (lf 10268893319)) (node (lf 1368103) (lf 119311441666201) (lf 12214362166) (lf 1368103)) (node (lf 1466419) (lf 16712016073) (lf 136353804124246) (lf 1466419))) (node (node (lf 9597722763) (lf 1646787) (lf 8658034785) (lf 9597722763)) (node (lf 12416393353) (lf 132505178595529) (lf 95667980976156) (lf 12416393353)) (node (lf 15637881001) (lf 68725987057755) (lf 14362001466) (lf 15637881001)) (node (lf 4353710855362368028694) (lf 16175177933) (lf 16643981413) (lf 4353710855362368028694))) (node (node (lf 11745239183) (lf 13893165191) (lf 3342667) (lf 11745239183)) (node (lf 1237135) (lf 1744981) (lf 12215148598) (lf 1237135)) (node (lf 4058562945784431820814) (lf 1843297) (lf 12885835840) (lf 4058562945784431820814)) (node (lf 101717107974297) (lf 132506990543024) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 10403094675) (lf 113813212455051) (lf 105562780467216) (lf 10403094675)) (node (lf 352291) (lf 118761685926086) (lf 11677417518) (lf 352291)) (node (lf 97318524526737) (lf 1908965) (lf 16644595832) (lf 97318524526737)) (node (lf 279256166205571098) (lf 7986896983) (lf 279256166205571098) (lf 279256166205571098)))) (node (node (node (lf 10134610055) (lf 12953526449) (lf 1056831) (lf 10134610055)) (node (lf 118209782161559) (lf 1712209) (lf 13087473688) (lf 118209782161559)) (node (lf 12282306727) (lf 136904298930377) (lf 12214550582) (lf 12282306727)) (node (lf 98968060313746) (lf 9150666052578913616040) (lf 16107044954) (lf 98968060313746))) (node (node (lf 11476885643) (lf 1745097) (lf 8657838145) (lf 11476885643)) (node (lf 1269787) (lf 132505178595473) (lf 10469531676) (lf 1269787)) (node (lf 96218878664843) (lf 68725987057741) (lf 16107044922) (lf 96218878664843)) (node (lf 101167352135846) (lf 7584210991) (lf 136355548954736) (lf 101167352135846))) (node (node (lf 13892706443) (lf 14027399367) (lf 3228003) (lf 13892706443)) (node (lf 1581213) (lf 14295916693) (lf 1597603) (lf 1581213)) (node (lf 96768768688294) (lf 576514084926357584) (lf 13826023502) (lf 96768768688294)) (node (lf 136902151184567) (lf 531488535422451794) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 14161207443) (lf 14832738507) (lf 117657408552976) (lf 14161207443)) (node (lf 1466531) (lf 1777753) (lf 113261375242286) (lf 1466531)) (node (lf 106114751783057) (lf 15638225063) (lf 13825163342) (lf 106114751783057)) (node (lf 68723839311931) (lf 66528440393817) (lf 68723839311931) (lf 68723839311931))))) (node (node (node (node (lf 1204359) (lf 4362592315) (lf 136905574121688) (lf 1204359)) (node (lf 954862087250813074) (lf 1695823) (lf 9664610320) (lf 954862087250813074)) (node (lf 1417385) (lf 123709622509781) (lf 15369355310) (lf 1417385)) (node (lf 132503030833297) (lf 127558517047462) (lf 136353267253326) (lf 132503030833297))) (node (node (lf 13356032135) (lf 680003) (lf 909375) (lf 13356032135)) (node (lf 14429642887) (lf 62128917192777) (lf 10201374744) (lf 14429642887)) (node (lf 6715398561535624495238) (lf 9150593986187708924056) (lf 12214747190) (lf 6715398561535624495238)) (node (lf 12685090997) (lf 1941675) (lf 131956428636256) (lf 12685090997))) (node (node (lf 1171471) (lf 1630279) (lf 3350935) (lf 1171471)) (node (lf 10537361547) (lf 8855446076609906933904) (lf 123155772080156) (lf 10537361547)) (node (lf 12684992683) (lf 121510263619740) (lf 13087801408) (lf 12684992683)) (node (lf 35737953558581) (lf 62129856946225) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 13892968591) (lf 15638077641) (lf 3219847) (lf 13892968591)) (node (lf 1581201) (lf 9003002018649834406036) (lf 16107044899) (lf 1581201)) (node (lf 35737416622125) (lf 15101272273) (lf 15033172035) (lf 35737416622125)) (node (lf 136901614280857) (lf 68727597867123) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 1335435) (lf 4228341807) (lf 576529479565672540) (lf 1335435)) (node (lf 47832446984199) (lf 4058707078566841466894) (lf 10200834072) (lf 47832446984199)) (node (lf 1876141) (lf 136904298930391) (lf 11677958190) (lf 1876141)) (node (lf 7084346957107568115856) (lf 13282160193960214593576) (lf 15369683030) (lf 7084346957107568115856))) (node (node (lf 900812294652559497) (lf 1728707) (lf 8658067569) (lf 900812294652559497)) (node (lf 1253401) (lf 132505178595533) (lf 136349643374616) (lf 1253401)) (node (lf 15637749927) (lf 423388398255423514) (lf 548922) (lf 15637749927)) (node (lf 1499191) (lf 1663147) (lf 16107044965) (lf 1499191))) (node (node (lf 113809185431691) (lf 14430052551) (lf 3162439) (lf 113809185431691)) (node (lf 8117414155484147122316) (lf 118211795902611) (lf 136349911810076) (lf 8117414155484147122316)) (node (lf 1433647) (lf 6376087639) (lf 123158187999296) (lf 1433647)) (node (lf 66524279136281) (lf 132506990739664) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14026940557) (lf 1663051) (lf 95667175669776) (lf 14026940557)) (node (lf 15101075613) (lf 4353854988144777674774) (lf 16644333688) (lf 15101075613)) (node (lf 62125695688721) (lf 827491) (lf 16107724912) (lf 62125695688721)) (node (lf 9150449853405299277976) (lf 8121147507) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 873787397950750854) (lf 576496490592567344) (lf 1056887) (lf 873787397950750854)) (node (lf 12282175639) (lf 114363102478478) (lf 10201022488) (lf 12282175639)) (node (lf 30239724199943) (lf 136903762043033) (lf 13087719478) (lf 30239724199943)) (node (lf 63225878470707) (lf 16712016041) (lf 14362312790) (lf 63225878470707))) (node (node (lf 10403045515) (lf 1679555) (lf 8658034753) (lf 10403045515)) (node (lf 14563877001) (lf 114912858284177) (lf 100066027552796) (lf 14563877001)) (node (lf 1400875) (lf 53332555816989) (lf 737338) (lf 1400875)) (node (lf 4353710854812276670486) (lf 16175177901) (lf 16644874360) (lf 4353710854812276670486))) (node (node (lf 13892722831) (lf 14430036103) (lf 3318163) (lf 13892722831)) (node (lf 10335993998) (lf 14564368595) (lf 1335354) (lf 10335993998)) (node (lf 97318524477583) (lf 53332555800657) (lf 136352327729216) (lf 97318524477583)) (node (lf 136901614297269) (lf 132506722107568) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013707411) (lf 13893197963) (lf 9664225296) (lf 12013707411)) (node (lf 811043) (lf 118761685926038) (lf 105564793733166) (lf 811043)) (node (lf 132503030849709) (lf 1941733) (lf 1015875) (lf 132503030849709)) (node (lf 279255615845777434) (lf 7986896951) (lf 279255615845777434) (lf 279255615845777434)))) (node (node (node (lf 11208351879) (lf 106115490054320) (lf 974959) (lf 11208351879)) (node (lf 12282159251) (lf 62128917192783) (lf 113259898847256) (lf 12282159251)) (node (lf 100617059360903) (lf 123709622395033) (lf 123157516910646) (lf 100617059360903)) (node (lf 12416622771) (lf 1941731) (lf 933978) (lf 12416622771))) (node (node (lf 13624369291) (lf 1876169) (lf 3293443) (lf 13624369291)) (node (lf 50031738724379) (lf 132506252353741) (lf 13087506460) (lf 50031738724379)) (node (lf 11745468587) (lf 68725987057693) (lf 933946) (lf 11745468587)) (node (lf 101167352135830) (lf 7449731119) (lf 16107143280) (lf 101167352135830))) (node (node (lf 113811198697611) (lf 14564270279) (lf 3211625) (lf 113811198697611)) (node (lf 1843357) (lf 14832836821) (lf 13825761358) (lf 1843357)) (node (lf 96768768688270) (lf 576514084926324816) (lf 14362001475) (lf 96768768688270)) (node (lf 101717107875993) (lf 531488535422451762) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 12013756563) (lf 15906480331) (lf 9664413712) (lf 12013756563)) (node (lf 1859747) (lf 66526963769431) (lf 117659421818926) (lf 1859747)) (node (lf 132504104607919) (lf 15637995687) (lf 123159127523406) (lf 132504104607919)) (node (lf 68723570860061) (lf 66528440393785) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 1335431) (lf 4362592311) (lf 136905574121656) (lf 1335431)) (node (lf 954862087519248530) (lf 61028331806795) (lf 136349106503696) (lf 954862087519248530)) (node (lf 1482921) (lf 136903762043093) (lf 131953073193006) (lf 1482921)) (node (lf 132504104607913) (lf 15570878630) (lf 13825441870) (lf 132504104607913))) (node (node (lf 7305658333200028598407) (lf 811075) (lf 778303) (lf 7305658333200028598407)) (node (lf 14429905047) (lf 53331750363153) (lf 15369175064) (lf 14429905047)) (node (lf 7046897705) (lf 423388948615282762) (lf 136351656640566) (lf 7046897705)) (node (lf 16443187381) (lf 15906463915) (lf 15033319520) (lf 16443187381))) (node (node (lf 43433863553039) (lf 12027628456416746422278) (lf 3178821) (lf 43433863553039)) (node (lf 85772310036618) (lf 8855446076609772716176) (lf 15369207836) (lf 85772310036618)) (node (lf 12685025453) (lf 6510338139) (lf 113262583201856) (lf 12685025453)) (node (lf 35737953558569) (lf 62129856716849) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 7600842263877932630150) (lf 15638143177) (lf 83572547584016) (lf 7600842263877932630150)) (node (lf 1843345) (lf 1761367) (lf 16107462768) (lf 1843345)) (node (lf 35737416622121) (lf 123709823844560) (lf 15033983072) (lf 35737416622121)) (node (lf 136902151184553) (lf 68727329415253) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1597579) (lf 4228309039) (lf 576529479565672508) (lf 1597579)) (node (lf 10268893331) (lf 114912858300615) (lf 10939990040) (lf 10268893331)) (node (lf 1876149) (lf 123709622509721) (lf 12214288438) (lf 1876149)) (node (lf 8855234388183685070992) (lf 16712081641) (lf 131955757547606) (lf 8855234388183685070992))) (node (node (lf 2885787659) (lf 1859779) (lf 8658067553) (lf 2885787659)) (node (lf 12416393367) (lf 114912858316945) (lf 10201563160) (lf 12416393367)) (node (lf 12416589993) (lf 1810525) (lf 1597498) (lf 12416589993)) (node (lf 4353710855362368127014) (lf 129757540335786) (lf 16108003440) (lf 4353710855362368127014))) (node (node (lf 9731956871) (lf 14430101703) (lf 3195211) (lf 9731956871)) (node (lf 1269911) (lf 116562394103954) (lf 10469998620) (lf 1269911)) (node (lf 61026184060971) (lf 6376087631) (lf 15369502784) (lf 61026184060971)) (node (lf 66524816023577) (lf 132506990739632) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 11879456905) (lf 12175202411205714526218) (lf 100065222246416) (lf 11879456905)) (node (lf 15101075601) (lf 119311441649815) (lf 1335420) (lf 15101075601)) (node (lf 62126769446929) (lf 860261) (lf 1597554) (lf 62126769446929)) (node (lf 279256166205636650) (lf 8121147479) (lf 279256166205636650) (lf 279256166205636650)))) (node (node (node (lf 4764917767) (lf 576496490592534576) (lf 1056879) (lf 4764917767)) (node (lf 14429659287) (lf 114363102445710) (lf 105563317338136) (lf 14429659287)) (node (lf 100617059377319) (lf 136904298930389) (lf 113261912113206) (lf 100617059377319)) (node (lf 100617462112403) (lf 136905372803273) (lf 15033172058) (lf 100617462112403))) (node (node (lf 11476787339) (lf 1745091) (lf 8657969249) (lf 11476787339)) (node (lf 14564139161) (lf 132506252353743) (lf 10469457948) (lf 14564139161)) (node (lf 32438747504683) (lf 68725718605853) (lf 15033172026) (lf 32438747504683)) (node (lf 101717107957911) (lf 1080994217999302828) (lf 1876092) (lf 101717107957911))) (node (node (lf 113811198713999) (lf 7896134315035445444742) (lf 3162467) (lf 113811198713999)) (node (lf 1286297) (lf 14832804051) (lf 12886237248) (lf 1286297)) (node (lf 96218744414351) (lf 4722803383716721393744) (lf 12885917760) (lf 96218744414351)) (node (lf 106115288719529) (lf 1085497268139327664) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 10403111059) (lf 5436448843) (lf 13087408144) (lf 10403111059)) (node (lf 1368227) (lf 118761685827734) (lf 11677491246) (lf 1368227)) (node (lf 106114751783081) (lf 2007269) (lf 1597564) (lf 106114751783081)) (node (lf 1548349) (lf 7986667575) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13355835527) (lf 1597507) (lf 974943) (lf 13355835527)) (node (lf 14429642899) (lf 53331750412305) (lf 117657945423896) (lf 14429642899)) (node (lf 12282355879) (lf 136904298930329) (lf 12214640694) (lf 12282355879)) (node (lf 12685058227) (lf 15906660555) (lf 16643981402) (lf 12685058227))) (node (node (lf 13624500363) (lf 1745101) (lf 3178789) (lf 13624500363)) (node (lf 50031738707987) (lf 132506252353737) (lf 113260167282716) (lf 50031738707987)) (node (lf 11745452171) (lf 123709890928797) (lf 16643981370) (lf 11745452171)) (node (lf 101167352037526) (lf 1648379043718479918) (lf 16643981426) (lf 101167352037526))) (node (node (lf 11745222791) (lf 15638012103) (lf 3211631) (lf 11745222791)) (node (lf 1253521) (lf 16443449557) (lf 14362632278) (lf 1253521)) (node (lf 96768768655502) (lf 123709890961617) (lf 14362894422) (lf 96768768655502)) (node (lf 136901614297257) (lf 531488535422320690) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 14161240211) (lf 14832771277) (lf 123154966773776) (lf 14161240211)) (node (lf 10773348927599370633250) (lf 53332287348761) (lf 11677679662) (lf 10773348927599370633250)) (node (lf 132503030849681) (lf 15235342503) (lf 15369617486) (lf 132503030849681)) (node (lf 68723839311901) (lf 4722911483303528562776) (lf 68723839311901) (lf 68723839311901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x171623f816d0a01 0x171e0b6816f09e9 0x171c236816b08e5 0xee41a582888b8f) (w 0x98c1214289853a 0xa6412d82948b93 0x17360b482168b97 0x173e02b82af0529)) (q (w 0x90a2e8c16f042d 0x73c10b43138626 0x17560e181bc8ba7 0xa5a2ebc12d0735) (w 0x9e42e445d98036 0x90a2eec2970bb7 0xf2215ac2af056a 0x5ac10b45df8536))) (q (q (w 0x166c19a84c88bc3 0x17960fc84c88bc7 0xd722f3c38b07fd 0x81c28745e98552) (w 0xd242c445eb840a 0xd342cb45ed868e 0xa622f6c5ed0b16 0x81427945dd8bba)) (q (w 0xbf41ae45ef8412 0x17ce05380d48be3 0x17d61ea8281079d 0x17de12d826305ed) (w 0x84a0ccc19d0331 0x47c1c145f983f6 0x157c26f80148bf7 0x13c403285168bfb)))) (q (q (q (w 0x180610282148bff 0x52301c4310b55 0x1652270c56309c2 0x52302c5a1069a) (w 0x52303c4ef0aee 0x52304c54509ae 0x52271c4e30ace 0x31426ac52f09aa)) (q (w 0x93c148460b8186 0xc2618483128c1b 0xc4e27f80650af5 0xd461a783510b11) (w 0x183e2be80650a01 0x151c308c2ab0485 0xd3428d46138a9e 0xd342cc46158a32))) (q (q (w 0xd1c2cc46178b1a 0xd1c2d046198b46 0x134c00a461b8b56 0x4ec0ae44d38a2a) (w 0x187e08f81c08c3b 0x6f2310c3150811 0x1940ae462383c2 0x163426f81108c4b)) (q (w 0x111e223823089bf 0x13be2db84ef0221 0x189e2a883b90a8d 0x18a6271834709c1) (w 0x13ea315c05b0c11 0x702316c05b00b2 0x352317c0f701f6 0x18ac2a3463180b2))))) (q (q (q (q (w 0x8a411682f88c57 0x18d603280d48c67 0x18de2aa83ed0aa5 0x18e62a483f30aa5) (w 0x155231dc17d0439 0x16f231ec4310856 0x93c14b463f871e 0x14340be85bc8c83)) (q (w 0x19161c7858e8c87 0x191e217842b0b51 0x192608c8391070d 0xe1a325c38f0a0d) (w 0x47c0b0464d823e 0xa54328c03f0c9f 0x7e4267465380ba 0x7e429e465583f6))) (q (q (w 0xb2c2a946578996 0x7fc28646598a96 0xef42a3465b8966 0x8a411783888cbb) (w 0x134427c80148cbf 0x15241a6854a89a3 0x18cc31780148cc3 0x156c26e80148c5f)) (q (w 0x21e0d0808689bb 0xbd20d0c1750be9 0x68c0cd4663859a 0x45c0bb815e8ccb) (w 0xdcc1bb84068ccf 0x98c13383d48cd3 0x98c13c82c68cd7 0x142a336c2970532)))) (q (q (q (w 0x165a337c4fd05fa 0x19c626285ab066e 0x19ce1ba8281076d 0x19d611d823f058d) (w 0x173233bc1ff0425 0x7c233cc4270832 0x14063467b832a 0x19fe097818c8cfb)) (q (w 0xf72340c3030801 0x27c00a4683832a 0x6540da4685814a 0x15f41a785968d0f) (w 0x1a2e0fe84108d13 0x6ca340c1cd0d01 0x58c10a468d8392 0x1a460b182168d1f))) (q (q (w 0x1a4e0e481cb0959 0x1a560c382030439 0x1a241a3834b0af5 0x1a5e0e684008d13) (w 0x131234cc2b30485 0x138c06186710d16 0x1a6e2d584190a6e 0xf3c1e982650581)) (q (w 0x6be0ca81ae8d3b 0xf8234fc2a90791 0x2240d946a1832a 0x1a8e094815c8367) (w 0xd9a352c3e50b0d 0x19426846a7856e 0x10642e846a980c2 0x5a424145d1884e)))))) (q (q (q (q (q (w 0x5340b586ab8a0e 0x1aae2e386aa8d5b 0x352357c1cd0aa9 0x6d2358c0610042) (w 0x9c412146b38112 0x90a35ac3050616 0xbe417a8249060a 0x1ae61a7854a8d6f)) (q (w 0xd1c2a546bb8a8e 0xc2c12482f68d7b 0xd9c14782f68d7f 0x1adc12182d505ae) (w 0x1af42a6428f8d7e 0x1b0612782f88d7b 0x184a361c24f0531 0x184e2a385450562))) (q (q (w 0xbca362c1fd0971 0x9417c46c7849e 0xb7412146c98042 0x1b3603282948d97) (w 0x18aa309c6130c19 0x90a315c54700c2 0xbe2367c3050616 0xc6c12146d184a2)) (q (w 0x1524138828e8da7 0x153c2a2854b069a 0x4140f6428f8d7a 0x1b561d8840c8d7b) (w 0xbda147c28f0d75 0xa4c15586bb8d9e 0x18ac16686128527 0x15241a3854d0526)))) (q (q (q (w 0x15142a7828f069a 0xbe42a5834f0a8e 0xa3e2a5834d0a92 0xfaa149c2d70485) (w 0x184e202840b034e 0x19842a3824f051d 0x6541ef428f8d72 0x1b5e13a82988d73)) (q (w 0x18ac26b85450d0a 0xd3c2a3828f013e 0x4fc0b0428f8a96 0x151c127828e89af) (w 0xa3e330854b069e 0xa62308c2b10c21 0xadc148462b80ca 0xe0409681248cc3))) (q (q (w 0x136c31980a70cbe 0x18ac004822f0452 0x8a42b1834d0abe 0x13841a685fc8d0b) (w 0x126c24780148db3 0x1a161158684891f 0x1b6e2bf834f0b31 0x1b762c2834f0b3d)) (q (w 0x1372080c1010029 0x90a36fc4e1069e 0xddc30946e1857e 0xd3c28b46e3880a) (w 0xd3c25046e58a36 0xd342bc46e7893a 0x14d22bcc3510af6 0x1302374c533069a))))) (q (q (q (q (w 0x13fa375c589017a 0x1282376c4fd069a 0x104a377c49f069a 0xd342cd46f1866e) (w 0x10ec2ab46f38b1e 0x97412b46f5885e 0x1be60fc86008def 0x6f2340c3f10d01)) (q (w 0x10bc21446fb832e 0x1bfe16583288dfb 0x1c06132825b070d 0x19da381c30d05e9) (w 0x10d410946778862 0x1c1e21c84288e0b 0xf52384c187079d 0xc5c369470b871e))) (q (q (w 0x1b8615e86e08da7 0x176c1218281075d 0x1a8c0b0470d84c6 0xf401a82948d47) (w 0x1c4619a83588e1f 0x1c4e08d83910705 0xd7238ac33306b1 0xccc2064717853e)) (q (w 0x1c6e19e83588e33 0xb0a38ec29b06b5 0x12ca38fc36701ce 0x2f40f847218cee) (w 0x8c17a472383fa 0xa6c1ab472585e6 0x1a5e18086968e4f 0x6fa394c0230531)))) (q (q (q (w 0xd5a395c0250046 0xc341b3472d85f6 0x1cc607484f48e5f 0x4bc0df47338bde) (w 0x1cde03d81bc8e6b 0xe541c1812b0815 0x1cee08d83828e73 0x95a225c44b0461)) (q (w 0x1cf61c08383004a 0x175e1c085d70711 0x12ca39fc38f0809 0xccc27f474181ba) (w 0x1d160e782128e87 0xd623a3c33306b5 0x1c741e9474985f6 0x1d3605e832a8e97))) (q (q (w 0xb1a3a7c20b09e5 0x35c063475180aa 0x1d561c783cc8ea7 0x3523abc42d0851) (w 0x73c382475980ce 0x1d76122828c8eb7 0x10223afc1c9042d 0x1d4043476183b6)) (q (w 0x21e07d819a80eb 0xfaa092c0f70249 0x8a412b419b86ee 0xb3e11682ce84af) (w 0x176a168c22d05a1 0xdcc1cd43eb8456 0xede1ba83b68737 0x19920ccc0fb0331))))))) (q (q (q (q (q (q (w 0x84435545db81f6 0x1aa602d86a88ccb 0x4e2355c2290ded 0xdbc1c640f381e6) (w 0x9be111826e8273 0xdaa123c221048d 0x10cc34040f581ea 0xdbe02c84d686d7)) (q (w 0x6d21c6c4370bd1 0x18cc35b44d78416 0x1ade1a482ec8d03 0x1c5237bc43b06b1) (w 0xd1c1944715868e 0x1d961fb84288ec7 0x3fa000c43d0001 0x110407f443d887e))) (q (q (w 0x8c6224823081ff 0x115a1dfc45f077d 0x118c226443f88c6 0x112623284588883) (w 0x8c2226c465089d 0x118422d423188ca 0x112e230844a889f 0x110a000c4550001)) (q (w 0x3dc00a4443888a 0x40e081801481ef 0x5207ec0fd0029 0x3ec00a40f981f2) (w 0x111626c801481f7 0x5222ac4e90029 0x12c400a445789ce 0x116e276801488b3)))) (q (q (q (w 0x44200ac46b0029 0x340884007800e 0x460088110801b 0x3d2088c4db0221) (w 0x3f207ac36d044e 0x87c22240fd845e 0x4462b4811086db 0x115a222c56f08a9)) (q (w 0x12f422c44558ada 0x11662b9845a88af 0x1c5200ac4770029 0x6ac008445b885e) (w 0x117e12282908357 0x82c27a81db09e1 0x118e05384f088c3 0x3ea0ccc1b70331))) (q (q (w 0x12ca0dbc00d000e 0xcbc1a08329017a 0x11ae0fd860088cb 0x13ea23bc08b05d5) (w 0x7f437844b18d8e 0x28c04e80fc89b3 0x139e34883d289b7 0x1342274c1fb0429)) (q (w 0x13b60068011000e 0x6f2378c1cf0801 0x64c2ea4715813a 0xe3c34783d48ecf) (w 0x28405484d08d1f 0x1dae12a82f88ed3 0x10423b6c4310e61 0xcbc07484f50cb6))))) (q (q (q (q (w 0x143428483e5067e 0x142c27c85050486 0x1dbe1b483da8cb7 0x13fc376834f0961) (w 0x78c0f384ec8963 0x17bc23047718a0a 0x2f4194446189e6 0xcbc16584f30ee7)) (q (w 0x13fc19f84fd0966 0x13e428282430a12 0x10a41fa84628eeb 0x39c236446388c2) (w 0x13ec1dc84628eef 0x102428485070d8e 0xb5c3ba873f05ea 0x90c16e82e10cb6))) (q (q (w 0xa52231c4f90a0a 0x12c4231465b84ea 0x141412182dd05ae 0x7fc208446389f2) (w 0x10a2258c3e5066e 0x7407b47758772 0x73c06e87208ef3 0x1dee01c84d08e43)) (q (w 0x14323bec1c3042d 0x38c24887330e42 0x1c8628580e909ea 0x1d6a3bfc3370d15) (w 0x1dd4283478183fe 0x90c18b871e8eeb 0x1c8423184f90a0a 0x86c1da83ce8e3f)))) (q (q (q (w 0x17e427a47718ee2 0xe3c20581c30ee2 0xc5c38f873309e6 0x1c8427c85050486) (w 0x1dc61f184088e3f 0x1dc238fc71f0a19 0xfd4278877f03b6 0x1dc607684b30852)) (q (w 0x3a427a85c709d1 0x1ccc15c84f30a0e 0xd9c38f86a70a1a 0x1414121831708c6) (w 0x852231c72109f2 0x179c1e644e983f2 0xf941f683b30bcf 0x1c860b186008e3f))) (q (q (w 0xd5a276c50509d9 0xa1e2148327050e 0xa1a093c1270271 0x25c17a41398596) (w 0x1e0e0c284ec850f 0xbdc179807b059d 0x11b23c3c24d0f0b 0x12441ad829f01be)) (q (w 0xf723c4c50b0606 0xb24194478b86d2 0x1e241ac478d8176 0x1e24199850c8f13) (w 0x1e3e04b82f68f13 0x10023c8c29d06b9 0x8c422e83ff024e 0xffe337835c824f)))))) (q (q (q (q (q (w 0x13fa22ec0a90ed5 0x97c1c1476b8f12 0x70c10947898712 0x1e5612a82f68f27) (w 0x1d023cbc07d0379 0x1dac28084ff0efe 0x142c286850907ca 0x96c3c2474189e6)) (q (w 0x8ec3c3476b8476 0x1e6607a83da8f0f 0x1e52347c71d0d1d 0x29417b479b814a) (w 0x1e7e14e835a8f3b 0x4923d0c1db0439 0x1e8e1c18381004a 0x7040df819d010d))) (q (q (w 0x1e9e05181230f4b 0x936126831105ed 0x1c9417a809f09a1 0xbdc022875c8e4b) (w 0xb541f547a981aa 0x4bc3c182c087d7 0x90a3c1c3cf079a 0x1e523d5c311060e)) (q (w 0x97439e47958152 0xc6412147ad8702 0xb8430943218642 0x17223d7c38f0e7e) (w 0x184a2e4c2dd04fe 0xf321cbc23b072e 0x99430947b18766 0xed427642658476)))) (q (q (q (w 0x102c1f4878303d2 0xe3c39f83970c26 0xa1428283b90a0e 0x8fc1c786128f67) (w 0x14141dc87b30a0e 0xbfc24887410852 0xfcc28683330272 0x1ece280850909fe)) (q (w 0x29c17a878d0f51 0xed439c84ec8f1b 0xfa411f8783073a 0xe3c39f86130816) (w 0x1e3427844ed8a0a 0xccc284842907ea 0xee414e84fd09fe 0x13f43c384ed0a0e))) (q (q (w 0x14343a082850f66 0x9b419344ed8a02 0x1e360ef840a8f07 0x118e11d823f08c5) (w 0x1dda325c3b90c95 0x39c2e347778542 0x13cc3b887770792 0x192c1c5850d0a12)) (q (w 0x184c27f838f0a0e 0x13b43a084630a0a 0x1dc617d845a89db 0x140428684ff09da) (w 0xfcc32584288eef 0x1d043bb830d09fa 0x1ec2325c50909da 0x118c3ba87b38dc2))))) (q (q (q (q (w 0xfcc27c85050da6 0x1d043bb830d09fa 0x13b6325850909da 0x117a325c1fb0d1d) (w 0x9c4306445f84da 0xba422f83268e83 0x1dd61d9824288bf 0xba23bbc24f0701)) (q (w 0xd6428047b58596 0x13433a47b785f6 0x1cfc13a82910532 0x1e1417b82d90ed2) (w 0x13f427886c7049e 0x1da628483f307ea 0x198a3dcc3e30821 0x90c3548663813e))) (q (q (w 0x13e414882950492 0xb2439247bb8a0a 0x1eec27d4725864e 0xfa420447bb89da) (w 0x9b413a87248f7b 0x13b427d87410f76 0x9442ec82f68e4b 0x14402684d08bb3)) (q (w 0x140438e872480a3 0xf9c1ed44d18f6e 0xefc07a82a50896 0x9bc228844d089e) (w 0xc9c19482770062 0x13b41ad84f70a06 0x10a4284850d0596 0x13ec3b484d109fa)))) (q (q (q (w 0xc628087b709da 0xd6a13bc2ff08ed 0xc427f42a58552 0x17643bd82968063) (w 0x91a193c24f0c1a 0x5e17582e9002e 0xbda123c2cb08bd 0x1b1c127832700f6)) (q (w 0x13f43378246864f 0xfb428087b7064e 0x13b427d80310a16 0xa6c39643278a12) (w 0x1443c1829887b7 0xb243c28675059a 0x14627f86c7049e 0xf6c028866f06ad))) (q (q (w 0x13b427d83270536 0x14627f80310a02 0x10a41df84490f31 0xfb4276850d07ca) (w 0x13ec3a486c70592 0xc9e1e0850909da 0xf6e11d82490f09 0x142a1f3c0370529)) (q (w 0x1c9c22f4327864e 0xc9c27e866f0596 0xfb428084ff00a2 0x13ec28480310a16) (w 0xf94208403189da 0xd5c1e1840c80a3 0x9ec365432787ca 0x183413e83cc8787)))))))) (q (q (q (q (q (q (q (w 0xa42225c2ad071e 0xab434c444d84e2 0x114609783d4889f 0x1dda149c27b0525) (w 0x94c14c4477871e 0x14043a1850c89a3 0xb5416740318062 0xbdc03d86c689ef)) (q (w 0x1dc3604503849e 0x99c2eb407780fe 0x7a4205466f8702 0x4a409241e9872a) (w 0x1c7614082428d33 0xbaa13ec27d0521 0xc243c742eb8596 0x1c9612286608613))) (q (q (w 0x13ea393c0dd0061 0x117a396c4ed049e 0x117e27e82cb07e6 0x1844367872d0899) (w 0x13b427d803108c6 0xbec22f84f90a0a 0x13ec01884630c22 0xcdc27c850509da)) (q (w 0x1c9c259850d09fe 0x118c308860c88bf 0x13ec27c85050062 0x1c9c1a2827b09da) (w 0x118c308845f06ce 0x13b427d84f90a0a 0x1194279472d8062 0x184422f8367068a)))) (q (q (q (w 0x13ec27c850508c6 0x13f427f82cb09da 0x142439380310e5a 0x117e17082428063) (w 0x118e280842f0a19 0x118a232c3350655 0x1eca018c0310eda 0x1432231c6d3062e)) (q (w 0xa0c1e640318062 0x79c20542838486 0x13e616f819a89db 0x106c1ae4505880e) (w 0x6fc04e80868e4f 0x106c028472d8376 0x99c098839a8e83 0xa96152846c8e93))) (q (q (w 0xa923b4c41b06b1 0x141c018841b01ca 0x140428687430a02 0x8403d80f6854b) (w 0x1d0e19986f68a1b 0x134a3b6c3350ded 0xcf437b477b8186 0xee41dd85fe8f07)) (q (w 0x1e3e0e785268f0b 0x14723ccc33506b5 0xa5c28b47b786ba 0x1dee062877a8f77) (w 0x1efe17f834906b9 0x10f23e0c16b0429 0x90a0b2c16502ce 0xd9c0b3c341067e))))) (q (q (q (q (w 0x10f613885ce867f 0x1484008800d09a5 0xee43c287ba8b9f 0xf341f286d48f77) (w 0x148428a86d30a4e 0x14a42928239082e 0x99c13183b90a46 0x1f0e14f846e8dab)) (q (w 0xbec335817f06ae 0xef42788423082e 0xee429186d50a3a 0x5fc38b846e86af) (w 0xc6c28e866b0dab 0x148c211841705f6 0x1f161de84f10772 0x105c19d8339024d))) (q (q (w 0x124a093c3b9083a 0x49c28e831d0de2 0x147c289817d0a22 0x96420e841705f6) (w 0xf941ab83bd09e2 0x148c29487c50a4e 0x148c1ea85250772 0x49e13182670772)) (q (w 0x96600e81550d31 0xf3412c839f0709 0x96628b829107aa 0x177412c87850a45) (w 0x97413181270a2e 0x148428a823b04ce 0x96619a8762824f 0x1eaa18ec0070b9d)))) (q (q (q (w 0x4e428c838f0f62 0x105c17d85210a2a 0xce6211841d084a 0xccc09c82470a2d) (w 0xf9420b87188273 0xcee20b840c848f 0xcec19b80dd0969 0x14a41f282470a3a)) (q (w 0x179a123c5250762 0xbec123c24707ca 0x14a4292841d082e 0xce422685168677) (w 0x1eac186851d0666 0x148428a833b0a4e 0x4e219cc5290a4a 0x108c20e8425082e))) (q (q (w 0xe3c3d941398a52 0x147418bc3170da6 0xbec29085150272 0x4e619c85190a4a) (w 0x14a409c82470a4d 0x149420e841705f6 0x1eec29141398a36 0xd943db41398272)) (q (w 0xa6c211841705f6 0xce61ce83ce848f 0x57209cc2470271 0x5a4235433b82fe) (w 0xe1602e829886af 0x93c28fc7b50a31 0x914211841d05f6 0x173e28d85250272)))))) (q (q (q (q (q (w 0xecc3aa829b06b9 0x1474211841705f6 0xee4291838f08c6 0x145429085cf0a2e) (w 0x1a660bf815e8bcf 0xe840b046f18582 0x7c01286f10eaa 0x179c3d582570e7a)) (q (w 0x148428a838f08c6 0xee42918139024e 0x173c28b83bd09e2 0xbec36a83d4824f) (w 0xee42918423082e 0x173c28b83bd09e2 0xe941e945e7848e 0xdf412386f182b6))) (q (q (w 0x105c17d85e70daa 0xee429181390846 0x173c28b83bd09e2 0xbec15e871e848f) (w 0x14740938527082e 0x14a41dc8523048e 0x49e2e785170a4a 0x146c09386cf0a3d)) (q (w 0xbec29085150a4a 0x4e41228423083a 0xa5a093c2470a3a 0x148418e413980ca) (w 0xc761068428848f 0x147228fc11902b5 0x1f0a2e7c46f053e 0x179e27885ff00a6)))) (q (q (q (w 0x11ba175c3f305d5 0xa4236ac5230542 0x143417b42b38566 0xe2c1e4450d85e6) (w 0x72433c4719870e 0x1e162fa82c08e3f 0x84a3d8c0650d11 0x7e421384190392)) (q (w 0x1f0e27b82f68f77 0x17b23e2c07901f5 0x93c31547c7814a 0x17b4344803d0f93) (w 0x3da3e5c7b101aa 0x17b4344856700ee 0x1f363d887cb01aa 0xa5c1f5c3eb05ed))) (q (q (w 0x944368862b0f9f 0x1ec42d187cd0fa3 0x6aa3e6c5ed0d12 0x15340bb82190436) (w 0x186c34d846b07c6 0x1f403981630286 0x1f34271815f02c2 0x106406a87cb0fa2)) (q (w 0x14dc34487b10b46 0xfc3e441ab8bda 0x17b404f84e302c2 0x1ec434481ab0f8e) (w 0x186e3af828e8433 0x22426b81950b4d 0x14dc10c8113083e 0x17b40d580a70a3a))))) (q (q (q (q (w 0x8660b7846a8357 0xdaa20fc11f037d 0x3dc0b0436b87ca 0x8ac31544d781f2) (w 0x2943e8469b8452 0x1dc27047b180ca 0x1ec403280d5007a 0xd1c2cc83490b12)) (q (w 0x16243e486890356 0x1a240d583470692 0x109c20c875e8f8f 0xb1c336876a8f93) (w 0x194320807102fa 0x1384127862b04e6 0x16243d887c7013e 0x6ac1a385990692))) (q (q (w 0x10640b1861b0d12 0x146c04b84a1084e 0xd242c487c7014e 0x57230dc1ab068e) (w 0x19430d87cb827e 0x1ec43e3809f09c2 0xd1c2cc83490b12 0x4920d5c6890356)) (q (w 0x4b61c08389025a 0x94436882d505ed 0x127c04f848e8c37 0x1f3612783888f8f) (w 0xb3a3e8c24f0259 0x186e368861b000a 0x16d2368c16b0c01 0xd1c23e47d38cd2)))) (q (q (q (w 0xd1c27f47d588fe 0xdcc3bb47d78a02 0x9d4314477786e2 0x18a636180a5013e) (w 0x1b020d5c1ab0fad 0x1b0c14b862907d6 0x1b021f5c777049e 0x18a612786c30f9e)) (q (w 0x1f3e2d283470b35 0xbda36bc24f0dad 0x54a12fc26704be 0xfac34447d7808e) (w 0x7400f838887d7 0x1f6e19282f48fb3 0x1f7616682dd05e9 0x1f3c156827d07a5))) (q (q (w 0x9f60d5816302da 0x9f43e7866b0485 0x1864319816302da 0x1a2402a87d50356) (w 0x34c17b82f905aa 0xf243e7416d87d6 0x11340b6829b055a 0xb541c5825f0486)) (q (w 0x1b041c3877705ee 0x18cc2118419049e 0x97e1f5868901a6 0x54c344824f02d9) (w 0x44c0228423084e 0x5b61f581ab04be 0x6ae051809d0bf9 0x2ae001800b0155))))))) (q (q (q (q (q (q (w 0x1f1212fc1ab01a9 0x9f60df81bb0146 0xe0a156c1ff0e09 0x5b42f643c9871e) (w 0x11f438f86ee82db 0x3a407380e3051e 0x8521f5c34d02da 0xa3c0fc85ed82d2)) (q (w 0x374074847d0986 0x1f437480d500aa 0x109c20c809d037a 0x31a30cc57902da) (w 0x186427086b101ba 0x5b41f5851b04fa 0xfae1a685630af2 0x11f230cc5d30b3d))) (q (q (w 0x27436c46898b9a 0xf942d046d98146 0x19ac3ba471f8b3a 0x39c344828e8eeb) (w 0x10641f581c301d2 0xfae1a6816d084e 0x5a421384190ef9 0xa3c1a680e708fa)) (q (w 0x11f2344c16d01d2 0xa3c1a680e70cf2 0x177a33cc16d01d2 0xd9a2efc4230832) (w 0x90c369840905c2 0x1bcc2ef829504e6 0x73c2cf838f0726 0x158c30b838b0cf2)))) (q (q (q (w 0x1bbc2bc83eb00b6 0x39c23e816901c6 0x5b4074828f069a 0x9cc14a42e18d12) (w 0x5b420583650da6 0x16c1a685630c2e 0xb84344857907d6 0x11f437781690c32)) (q (w 0x3a407380e3051e 0xd340b684270832 0x724213867684e7 0x38c37786d90c2a) (w 0x37426180e9051e 0xb86302834d02da 0x37426187bb0dd1 0x38c37780e9051e))) (q (q (w 0x84a1f5c34d02da 0x7e421384190baa 0x1f4261828f0dd2 0x3a41f5851b018e) (w 0xb8406a816d01ba 0x9cc1a8834d0626 0x58408f80aa85c3 0xb8401e803f01aa)) (q (w 0x1bb41a88313052a 0x38c1a6857904e6 0x47c28d40ab82da 0x1bbc13986ed0f92) (w 0xadc379816f01c6 0x39c23e85790156 0x5b4074828f069a 0x4bc1b2840a85c3))))) (q (q (q (q (w 0x5840a181910262 0x2ac15b80e901ce 0x1bb4170815f02da 0xd3413983130af2) (w 0x1bcc0b7861906a2 0x11f437780ab056e 0x3a407380e3051e 0x5b42138419069a)) (q (w 0x116c2a540ab8af2 0xb8621b879084e7 0x16f213bc3f704ed 0x109c23243138872) (w 0x34003844486a3 0x5c400343eb8b62 0x5c40db446582ee 0x1c26a456382ee))) (q (q (w 0x13822eac539001a 0x13522efc00d000e 0x146a302c4d30416 0x1d3a30ac5350416) (w 0x3dc0ad4617841e 0x444006800701f2 0x19e619a851a8c33 0x5740ad80350ef1)) (q (w 0x1b4e16587628d13 0xf7a30cc0110c31 0xb5c16743df8596 0x3400886088db3) (w 0x1822374c54f000e 0x17c08146ed80be 0x1f40e046f380b2 0x1bb602c86ec8e9f)))) (q (q (q (w 0x15223b1c0b7050d 0x834295477985fa 0x1e4608f877d89ea 0x1f26288820b0a55) (w 0xa7c1ad47918f22 0x1f563c482568f9f 0x7f40f087410aa9 0x82c25c8511066e)) (q (w 0x14ac2a5855301ae 0x4ac0ad474181c2 0x1d042ab47df825e 0xa7c2f8474181c2) (w 0xa7c2f885328fc3 0x11c429b82870a62 0x37c07180b700ca 0x14fc213841b01aa))) (q (q (w 0x1d042f7820503c2 0x1f8e09e81608be3 0x17c60e080810be1 0x17c408f85ef0e81) (w 0x1f9602f80d48be3 0x38c2fe87e109c5 0x137422c80150c5e 0x17c02c80530d52)) (q (w 0x824213841b01aa 0x562f881e10e82 0x1ea4213841b07fd 0x140414f8427084a) (w 0x11b435484fb01c6 0xcd427f43ff81be 0x78405b83fe8d53 0x543a082090be2)))))) (q (q (q (q (q (w 0xffe2138726802b 0x1e6200ac01501a9 0x8242f384270836 0x12d428d8741040e) (w 0x81c00a80d501ae 0x38c28e45f18e82 0x1d0410380150be2 0x17ac3a04015815e)) (q (w 0xa7c15485808be3 0xccc19a84ce8e4f 0x1f9e08e81608fc3 0x54068864f0be1) (w 0x423f4c7410bde 0x8143f5c5d50a72 0x47402f815e8fdb 0x7743f681430bde))) (q (q (w 0x1fa43a085f103a6 0x14dc17e87108fdb 0x14fc213841b01c6 0x12dc2f881e10a66) (w 0x1fb426a85350186 0x81400a87e90076 0x143a947418e82 0x18bc03f87628ea7)) (q (w 0x1fa401d87410ea6 0x5600a85f1012a 0x18bc2f8c07d0c3d 0x83429b4741814e) (w 0x109c15247538a02 0x14ec213838c8ec7 0x1d4c3b1820d08e2 0x8fc16087e987aa)))) (q (q (q (w 0x3a410d80e5064a 0x1e4403b837d03b6 0x70400a87410bde 0xbd412e82fb00fa) (w 0x29c317807f05f2 0x1d0608f806680ef 0x1fb608f85ef0f21 0x1fbe11f824f0581)) (q (w 0xdf436187850589 0xc92162c5f705ee 0xb162fb82c505aa 0x14d22fbc00b09ed) (w 0x1d8c10684b704b2 0x3a405d875307aa 0x1d4e05382f706fa 0x1d8e26683030915))) (q (q (w 0x1e162cf83030941 0xb142fb815d0ea5 0xf401d80150592 0x86c07481db018a) (w 0x1dc01a87ed01ca 0x47c3f44035814e 0x9741be83250fde 0xd417a82f905f6)) (q (w 0x76c074821b01ca 0xd605380150fda 0x1e9201ec5ef0ef9 0x29c03b800b006a) (w 0x1de37083d4806b 0x109c21282a10519 0x1da162c4710a62 0xc140f6812f0266))))) (q (q (q (q (w 0x106c38b407781d2 0xb1429d45ef884e 0x17bc29b830d00ee 0xbd417c82fb048a) (w 0x47c0e0819d0102 0x29c0228633002a 0x11c403285310a72 0x16431785f300a6)) (q (w 0x1de05380350be6 0x187a12cc0bd04b1 0x18bc162c2f50102 0x17de05385f300b2) (w 0x1d0438bc13d02b5 0x7440eb821b0022 0x19402984730902 0x29c2f980590c5e))) (q (q (w 0x120601a8077040a 0x75c10d87170021 0x6742f785470afe 0x29c17d811f0382) (w 0x1d4e10285f300ca 0x443bec11f0e2d 0x15340e881d70436 0x17dc24087530b46)) (q (w 0xd42f980590c5e 0x1de03b8205014e 0x4cc28f83ab0705 0x7040ce81ed025e) (w 0x3a400a830d023e 0x18bc03b82c5014e 0x29c01a85f300b2 0x12cc12c850080ef)))) (q (q (q (w 0x17ba162c20d09fe 0x14fc29b84818606 0x13fe24a853108e2 0x11b428084810c59) (w 0x13fc106850b0922 0x29c17b824f00ce 0x1b0416482c48903 0x11b42f784fa858b)) (q (w 0x29c162820d0a02 0x13ee36084fe858b 0xc94335838d0a75 0x11c429b84fb05aa) (w 0x39424082fb058a 0x36c0ed80e90436 0xd42f98077007a 0xd60538015084e))) (q (q (w 0x70203bc0050f4d 0xf40f6811d033a 0x1dc01a42c5802a 0x120606380d4806b) (w 0x181227dc5eb0f91 0x31a27fc05f00b2 0x56428fc0db0076 0x13fc27d80d50436)) (q (w 0x82c12345f7806a 0x2942fb45d58baa 0x5c40ac813b0c0a 0x78c0f384ff0baa) (w 0x12da0acc03509f6 0x14e22fbc537066a 0x181600882470416 0x56430281710e2d))))))))) (q (q (q (q (q (q (q (q (w 0xd427d81e303ce 0xbd417d85ee82b3 0x2f419a83288c5b 0x147431682c90c2a) (w 0x109c06d80e9096a 0x82c2ff809f09f6 0x5340ae805308de 0x13fc0ae43298416)) (q (w 0x91c0b883298652 0x13ec0f181e70416 0x8424044ff806a 0x4f427f448181f2) (w 0x78c0f3820b048e 0x572123c03509f6 0x120227fc605027a 0x13fc2ea815d0276))) (q (q (w 0x14bc06d81e703c6 0xd427d821b02b2 0x1e6430a413b848e 0x4ec0328531053e) (w 0x3a425b84710a6e 0x109c20d80db01ca 0x4ee01a824709f6 0x185c230820d0a1d)) (q (w 0x185209dc0350276 0x36c25a841b0e22 0x13ec074851d0606 0x54249813b0a4e) (w 0x56621380350416 0x143c2a0836b0a79 0x125409d853f006a 0x13ea09dc01502b2)))) (q (q (q (w 0x4ec29b803501d2 0x106c388413b82b2 0x2943f24159884e 0xdae053862e848f) (w 0x18ba166c2cd0485 0x1260538049009e 0x8e411f82cf0fb5 0x130c19e85a0809f)) (q (w 0x1a942c144818fc2 0x1756240835889ff 0x1d1a2ffc4270ed1 0x8ec1a246058552) (w 0x120433843458472 0x18b6090815e8c2b 0xf3a335c23f0581 0x79c2034671871e))) (q (q (w 0xd4c0b687428d4b 0x1d1e1ca83828e87 0xae615c80570529 0x191c2d584330b85) (w 0x1bd4301854c8c8f 0x1bd60ed81ba8c07 0x58c0be869f0a45 0x39423780e90a3a)) (q (w 0x10240d482028d3f 0x80e10585190276 0x87410181450651 0x4ec205838b0d3e) (w 0x3a428e82ff0a32 0x109420d82fb01b6 0x83427882050a22 0x3a428e41458416))))) (q (q (q (q (w 0x51429383030407 0x82c10285110926 0xca60ed840a828b 0x128a1c5c0f704f9) (w 0x16a234fc2fd0602 0x1a7e34f84ad05fe 0x1d4e2c58303093d 0x1da6051836f0c11)) (q (w 0x1e660d18081010d 0x27430481b906dd 0x6ea3d3c2050146 0x107c3d387c9823e) (w 0x1f6e1b7827c8f4f 0x19641b483e10aa5 0x95c0e083890326 0x1f8c02f806501a6))) (q (q (w 0x1ba42a484210726 0x1e9c0ef820503aa 0x155c3bf854a8cb3 0x10141f182050836) (w 0x1e9e10280dd0972 0x1f8611d823f0585 0x1e9e10287a70a99 0xbfc2aa811f0cb2)) (q (w 0x51417d85490602 0x107a32cc205092e 0x196401ac0a7006a 0x147c3444659828a) (w 0x164a28fc22d00fe 0x76c3a9c69f0ea6 0x31c03e81bd0fcb 0x33c0ae82f50076)))) (q (q (q (w 0xbec06d80e901a2 0x33c20f40d18a3e 0x19640a280d10436 0x3460d181ba819f) (w 0x147e17a87990379 0x1fa625582ff0b4d 0x18ba3f2c13b0fc9 0xbd40de80590102)) (q (w 0x91e05385f3048e 0x107c04e85db0f91 0x1f9412387530ec2 0x51432c80e9019e) (w 0xdc0ad40cf85f6 0x1d84053851e806f 0xbfc28584fd08c2 0x124407485010606))) (q (q (w 0xbec0a280cf007a 0x38401e40cf841a 0xbf41848548828b 0x9a4130840b0aaa) (w 0x45c08e802b0472 0x15142a782fb037e 0x1de42aa402b812a 0xb6c17182870812)) (q (w 0x35c01580b900ea 0x2540de82fb01be 0x38400a84fb0a9a 0x38c0678205028a) (w 0xdc0af402b819e 0x1d62178356806f 0x102c20382df0ee9 0x33e22184528173)))))) (q (q (q (q (q (w 0x5b2055c2e70155 0x1fc36c414581d2 0x6ae05381aa848f 0xa4a130c22b0785) (w 0x10c42354269845a 0x6de00881b6850f 0xbaa028c42b00a1 0x98c3b54293869a)) (q (w 0xc2611e839685b7 0xa921cbc3f30f69 0x17cc12f42a582da 0xf0e21b879e84bf) (w 0x1a5a10cc4390431 0x10ac258444387ee 0x114e21884108857 0xd6a230c4330e89))) (q (q (w 0x81c3af44b1868e 0x147e219835c8a17 0xc9a317c2090bc1 0x10d427343278846) (w 0x139e102864a8847 0x6da325c34706b1 0xd2413b41b78222 0xd261a6839684ef)) (q (w 0xf0a1a6c31107b5 0xd1c3b643978696 0xb861a582e08787 0x11aa1a5c43106ad) (w 0x10e431743578876 0xc9e20b832687b7 0x1a3a20bc43b09cd 0x4743d2446b8876)))) (q (q (q (w 0x18be0ff845289cf 0x109c20d80e90f6d 0x1c6232cc20b0056 0x109420d816302aa) (w 0x1a3e05e86d282ab 0x13ea001c0030cf9 0xeb40b046598cb2 0x1b5234bc29b052a)) (q (w 0x145c0af817b02fa 0x83427884fb0d2e 0x173a34bc6590416 0x82c27d80e501d2) (w 0xaa428e45cf8cb2 0x148c07280e908de 0xdf427d83d50da7 0x145c32c829b052e))) (q (q (w 0x173e34b820b0b9e 0x13ec2e7817d0da5 0x1964105820d09e2 0x13c42f3820289e3) (w 0x82c10684fb0cb2 0x109c20d871a8407 0x1aa401585fe8417 0x3a406d85010966)) (q (w 0xa7c24444f1841a 0xa7c25f45cf8b0e 0xac2e7820b08d2 0x1b341d3815c8bcf) (w 0x13642cb43a780ca 0xec42d584c50836 0xe9c2f3829b07a6 0x3a406d83d309e2))))) (q (q (q (q (w 0x82a1d3c29b01ca 0x74430c420b8056 0x4c30444d983ae 0x7f402844f1801e) (w 0xf414d86f08bcf 0xf4101811f074e 0x27437d43a7874e 0x47409f86088bff)) (q (w 0x1966376815f02ba 0x1ba409983a5079d 0x9f40e0813d033a 0x4c01e820502b6) (w 0x1a5e101809d0016 0x1a5a354c3ad02b9 0x1a5e101803d023e 0x1962369c11f02bd))) (q (q (w 0x80c102803d0d2e 0x109c21082ec8d2f 0x1b660cf81bc8dab 0x14041d3802b07fd) (w 0xe9e106869701d2 0xf3e1b98375079d 0xffe10186d3074d 0x74410e80d30db1)) (q (w 0x1bc634b83ff0406 0x80c378877d0c31 0x34c0df46f1879e 0x1bc40eb81170df7) (w 0xe9c34b83ff0406 0x47c37d815e874f 0x1bb404e861e87ff 0x1a5e102803d0406)))) (q (q (q (w 0xf4378c11f0405 0x77c09e86e88df7 0x80c0cb815b0e5a 0x81401e86ed0d2e) (w 0xf410186d30df6 0x1b4e0ed83fe8d2f 0xe9c10680e9054a 0x1a3a34bc6970406)) (q (w 0xe34280468f866a 0x13c407d446d88da 0x57c0ae811d0076 0x70237dc07d0dda) (w 0x80c01e86fb0f22 0xec34446fb840a 0x27427886090d13 0xf410186fb0146))) (q (q (w 0x27432c44f1840a 0x1966102803d0406 0x193237dc4f101aa 0x6740f681330eba) (w 0x10940df81c1002a 0xa840228203084e 0x151c37d805308e6 0x154427886590c6a)) (q (w 0xf434b83a7040a 0x1096101803d023e 0xe6e1c187890735 0xe6c1b8813d09b1) (w 0x1a5c1d381bf03ae 0x13660ad8203084a 0x6c278c09d01f1 0x57c0ad803709b2))))))) (q (q (q (q (q (q (w 0x4226cc2030cbe 0x47c26c45ff8bfe 0xb0c1b344d98406 0xb0e11d823f05ae) (w 0x109c39980e508d9 0x141c212846d8056 0xe9e10684d9074e 0x834102846d09e9)) (q (w 0x8341028730884b 0x11b4105850088db 0x81427a80db0966 0x13d42128643041a) (w 0x82e10683a7040a 0x3da106c38f080d 0x152a212c27d023a 0x106c06c84b90e22))) (q (q (w 0x11b6102802b084e 0xb1610180a30589 0x136604e80a309ad 0x11b6102846d08e5) (w 0x36c234871108f9 0x5ec01584270836 0xaa4236820b074e 0x11fc074847288db)) (q (w 0x86c2ff84248a03 0x3a42d1857d0d36 0x31a283c17102ee 0x136431a80dd0be2) (w 0x151c2a680650d36 0x81428082a10a0e 0x11b410583a70406 0x5ec073854c8a03)))) (q (q (q (w 0x82c1d382050a02 0x1b542a4450188da 0x91431a85f30112 0xa842a381390e1e) (w 0xac2a680e708e6 0x11b414d8203040a 0x3a4283c20b00b2 0x1b542c545f18a02)) (q (w 0x91431a85f30112 0xa842be81390e1e 0x141c0bd85f108fe 0x80c015850100b2) (w 0x11b414d820b074e 0x11fc150857c88db 0x141e0cb81ba8a03 0x17c620381a30379))) (q (q (w 0x1194006801109ad 0x17fe0b881770222 0x1162321c1d10021 0x16d4003800d0022) (w 0x5c40e881db0cb3 0x1bb43274697825e 0x1ba410581430dab 0xe9c097820303aa)) (q (w 0x1d3c06a46fb840a 0x1c663ea83888e23 0x1ba43f1846d02a9 0x82c102812f03aa) (w 0x1e9a0aac203074e 0x5541bc86ab0bde 0x11cc09d802b0e32 0x1942a3800502e6))))) (q (q (q (q (w 0x4bc0ea86e90fc6 0x1bec102820b074e 0x1a5c2aa811f0406 0x82c1d38203040a) (w 0x55604e87968057 0x19421284d90c6a 0x197c3ed43798d36 0xac1058203023e)) (q (w 0x17f40d586328057 0x3a419141ab8012 0x82c20f820288db 0x17f61d3821b0bdf) (w 0x7b434bc19d0c3d 0x17f42f78015025e 0xfe410583a70406 0x91435b45ef8056))) (q (q (w 0x17bc04e87688bfb 0x47c102820b0406 0x82a35bc2030416 0xdbc07e46f18de2) (w 0x1adc0bb86f10736 0xfe42f7809d0146 0xe9c10183c10056 0x19d4191402b8416)) (q (w 0x19d608f836e8bdf 0x115421281d108c9 0x9f2212c17d0b5e 0x16bc33a84250c86) (w 0x197c0be817102ee 0x2740814171823e 0x6740ea81c1058a 0x5d4374820304fa)))) (q (q (q (w 0x82c015855102f2 0x5c41b78205074e 0xe9c101811f0cbe 0x352015c02b0416) (w 0x4ec0de41718112 0x5de18387608277 0x142101c09b0379 0x4407e4205866e)) (q (w 0x82e1b88007001a 0x34162c01101ed 0xb640cd43a78222 0x132c19b859c884b) (w 0x190e1f2852688cb 0xd62268c06309a1 0x97436546b78ea6 0x1b2e17a82f90c66))) (q (q (w 0xca2378c3010525 0x13e420546fb8a0a 0x79c1ca8731880e 0x1d16053841e8e67) (w 0x101c35281e30415 0xc2c130860c8d4b 0xd7c25386e70dde 0x9d43e386ca84c3)) (q (w 0x9a6253827b04d2 0x9a4366834b0921 0x119c24b85d9092a 0x37407380e9068a) (w 0x1bbc055816d061a 0x125c215848a84f7 0x90c25580e90682 0x16c3e3848f0fba)))))) (q (q (q (q (q (w 0x129c14882950492 0x176425080ab0936 0x9ec25682610dde 0x1f1c35f424982da) (w 0x1764124827504d2 0x5b413086ef0156 0x9260b68363095e 0x1b9a130c3e50c5d)) (q (w 0x1c07c42498492 0xac0f942698022 0x9ee01584f283e7 0xe3c3d143418062) (w 0x22c17f829286bf 0x6541fa81b08857 0x4400384e28363 0xac0d74491801a))) (q (q (w 0x12462d18490835f 0xf521f5c01107d5 0xac3ab449b8576 0x13ce01581f0894f) (w 0x164235cc2cb0d71 0x1012377c3f507ee 0x15423aec37706e6 0x9f23b4c6ad0b8e)) (q (w 0x14c19d476b806e 0x1af608586bc8677 0x84a1edc1c307b5 0xa1a1fec41107fa) (w 0x4643a3476d82c6 0x1dd601582128e8f 0x10a23bcc1fb0862 0x35c375477d8056)))) (q (q (q (w 0x1de20f8c02b03e2 0x7ec0f847898396 0x15243bc81c9093e 0x7c628c8591032a) (w 0x162a24fc42d0c09 0x10ec390460581d2 0x10ec10a47218b16 0x1e5e015858b0f23)) (q (w 0x19ea274c43b09d1 0x5ac143467b8056 0x1e9e01587928f3f 0x19c23dac1fb0862) (w 0x163c32280b98172 0x11ea2c6c55f0b1a 0x165223dc16901ce 0x6ba0f8c53303e2))) (q (q (w 0x7ba0a8c151083a 0x7be0ca81af8056 0x164433d80db0dd5 0x7f406d84c08c8b) (w 0x165428c85330c8a 0xccc02841f183e2 0x162c2c985910b12 0x146299859503f6)) (q (w 0x7ec2c5843b0f4d 0x1c8228cc5330b2a 0x1626299859503f6 0x1e5a322c3b50ce1) (w 0x1bae299859503f6 0x58c390c11f0ed5 0x7c42af85190dd6 0x16242a446eb89fa))))) (q (q (q (q (w 0x162428c858c8b13 0x10ec368854900a2 0x14cc2ca81fb0b16 0x1642028c5490dd6) (w 0x4cc39d451987da 0x67c0d281ba8b13 0x58c0e18720833f 0x10c401582870426)) (q (w 0x7ec0f941bb83f6 0x10c423d82148b1b 0x14cc0fd80510056 0x6ea028c5950a92) (w 0x152429985950abe 0x14427e41bb83e2 0x45c39640518376 0x9ce13985568377))) (q (q (w 0x11ee1f783f30b7d 0x13f62e183330b3d 0x126a2afc45b0a35 0x18c31646d18722) (w 0x1a8e02e86a28c5b 0x114a375c3330821 0x51c338473b87c6 0x18c0b041478296)) (q (w 0x1dae1c785228297 0x1c9c23c829d0905 0xdcc2b4873c8e4f 0xe1a2b4c371047a) (w 0x10b42d24797872a 0x1ede17f84968f4f 0xd74199829f0af5 0x5cc0ae47c786b2)))) (q (q (q (w 0x1a4c3c784928fab 0x1a4c35784968f1f 0x1f6e1c7840a8d5f 0x9a6088800d04d1) (w 0x17823eec2450691 0x16c41f545e18396 0xef41dd858087d7 0x12c619984b08fcb)) (q (w 0x1fb6244833308f9 0x16f213fc27f0581 0xf7a3f7c4c903fe 0x2f425f43df883a) (w 0x46c39647f18af6 0x8bc11483808fe7 0x1fde17e845a8feb 0x4b23fcc3ed0b05))) (q (q (w 0x1fee11780090452 0x1b422f0c4350bc1 0x14642c941898312 0xcd41cb447b88f6) (w 0x164e10482148a33 0xf82368c3b30ea9 0x1ffe0ca87fd8596 0x605f80c10001)) (q (w 0x12e205fc2930a95 0xbec3ee40c1866a 0x1b4622786d08527 0xe3c20583190642) (w 0x50c134431983c2 0x10dc21785bc8287 0x41c085818e886f 0x177e00885de831f)))))))) (q (q (q (q (q (q (q (w 0x1f7624e83030b09 0x14fa2efc5990bbd 0xc0c23348018606 0xd6c3ee829f090e) (w 0xc0c2e1446786b2 0x200424a4803895e 0x201619e84cc9003 0xd741ac83330b9d)) (q (w 0x119c1998802900f 0x12bc17f85949007 0x201640285c29013 0x137a401c803100d) (w 0x185435b44df87de 0x67e0cf872c900f 0x6da405c3e90645 0x1e143e347d38fa6))) (q (q (w 0x119c40187ed0b42 0x200e1be82f88f8f 0x28605080a901f9 0x1bea406c3ed090d) (w 0x121237dc1db0be2 0x175a407c583053e 0x93c3bb866f0f0e 0x1fce08387f28cdf)) (q (w 0x1612408c3ed0b75 0x93c17b47f98ff2 0x44400382c49027 0x9741924007801a) (w 0x1772088c2f505f2 0x97612786c30456 0x2043cc8177059d 0xb162fb853482ef)))) (q (q (q (w 0xc9601182ef0d55 0x1e822fbc38f0651 0x16720d4c18f0352 0xd4c4034815866a) (w 0x1a560828694900f 0x119e1a9861508cd 0xbdc16a8081059d 0x163a40bc24f0d82)) (q (w 0x132240cc4a905fe 0x14ca40dc4690552 0x206a40ec49505fe 0x16f238dc35d0e36) (w 0x17a638d84890bd2 0x1c6e24582ff0981 0x206e1a987530bd1 0x6fc37d81771005))) (q (q (w 0x20720bbc0a7037a 0x10241f1871b0d16 0x5dc2ea82fb1012 0x5de06d83530c2a) (w 0x29c0de881708cd 0x5dc35b817701b6 0x39406d83530c2a 0x16c314417781c2)) (q (w 0x76c06d880688cf 0x1d2a2eac17703b2 0x18541e78011076a 0xed434e46b786a6) (w 0x3dc027800d08ce 0x29c31986b70f4a 0x7441a983cf0baa 0x86c0eb81db03b2))))) (q (q (q (q (w 0x13e03b80db02ee 0x1e1417a82c90ee5 0x17a417d87631002 0x13c40d80a70c2a) (w 0x7640ed80db06a6 0x1612027c0e502ee 0x4ea0bbc487008e 0x5343b4413b814e)) (q (w 0x76601581f483a3 0x6aa0fac02b0e45 0x38c0b641ab801e 0x90612087b28593) (w 0x1cca2eac1d50be1 0xd1c24f45e9820e 0x173610485cc893f 0x1b6211ec23d04c9))) (q (q (w 0xb5416141a5834a 0x83e10785e084cb 0xbaa161c4330801 0x10541fe42eb868e) (w 0x2e61e780b8868f 0x9020d5c0130355 0xac0d84241846a 0xff621786ea8363)) (q (w 0x1ae211ec2630479 0xfdc3ff440187ee 0x10ce01584e887ef 0x19aa1a3c421068d) (w 0x28c278423b8476 0x11f419a846889d3 0x137e26f865888d3 0x131429b877f0b2d)))) (q (q (q (w 0x16ac2d383e501b6 0x3a42d4804f01d2 0xea41c444f1809e 0x8160fe82048bc3) (w 0x12da2f8c0bd099d 0x165a32cc535066e 0x47c1cd466b83ea 0x14cc17e85368d3b)) (q (w 0x1ade07485368a67 0x104224fc49f08e1 0x10460fe859b066e 0xf720ddc1070375) (w 0x75c34a46b987ca 0x14cc29f41d7820e 0x1a5602587ca8a67 0x1e921fec1fb07f9))) (q (q (w 0x135a36cc1c10102 0x14c07846eb8d36 0x136026865a8e47 0xbec17e82f500a1) (w 0xd741e382168e67 0x306060854a878f 0x170a1e3c3c70851 0x1642f9474b8f3e)) (q (w 0xf9e01f83e68ec7 0xd1e19981fb068d 0x56a3b4c45b0a81 0x1cda3c2c179022e) (w 0x113c14847378102 0x1f2e19e84528f67 0x13ca026c2bb0099 0xa623b3c2130ece)))))) (q (q (q (q (q (w 0x3a402847ff8bc2 0x1732401c0ab02da 0xd3c2c04807839e 0xd3c23e48178b36) (w 0x13fc1a7871e9037 0x1e5418282ce89ff 0x5b4002880308ba 0x117603286ea860b)) (q (w 0x362ff861d0019 0x1a02042c0850199 0xb3635f8013059a 0xa422ffc30d0eb9) (w 0xbca30ec2290456 0x7b2179c22d0452 0x3ec1c581c1012a 0x406081810101ee))) (q (q (w 0x40e1b983750799 0x1a06298834f0a69 0x1afe2d0834f0b0d 0x1f3232dc05b0cb5) (w 0x93c281850d01fa 0x140c22686ce8a07 0x93c14b822b0072 0xc140b687770c1a)) (q (w 0x206c23c40399006 0x1b9c14781cf0ba2 0xd9c18780e701d2 0x5b439786dd102e) (w 0x702286c0391006 0x1bae2f985d18e82 0x17cc00580810ba1 0xbd412382d7059e)))) (q (q (q (w 0xc140b680e706c2 0x14344018039014e 0x12fc1a784c2848f 0x1afc286c677069f) (w 0x109c36e86e7039e 0x38c06e872f0072 0x5b440180e9051e 0x1b7427f84528ba3)) (q (w 0xd3c14787af03fe 0x5b406e80e906c2 0x174401c86bf065e 0x1b7201cc2470206) (w 0xa3c16c873f0f02 0x3a417a834f0dce 0x1b8436780dd01c6 0xe40b68427057a))) (q (q (w 0x1b6c17381ab014e 0xd940b641038d7e 0x20437542478072 0x1f84167800b00fe) (w 0xc140b6810301ce 0x29c12382f50072 0x1ddc12786ba8207 0x29c0d581030556)) (q (w 0xe601c816d05ce 0x200a081c5890fe5 0x8ac35a40398072 0xaf613a8502848f) (w 0x1afa182c5d90c1a 0x1b7a156c427055a 0x114e004800f0026 0xd3c36e82ad051d))))) (q (q (q (q (w 0xe437286af01ba 0xab60b680e9061e 0xc3e21386770d7d 0x5b4213833f0a19) (w 0x1b7401c86e50396 0x114c35f8145051e 0xab62bc86db055a 0x109c071878f0ced)) (q (w 0xc1219fc03902da 0x13fe15684538d0a 0x5b415682470c19 0xab615684ff0eee) (w 0xb360b6809f0599 0x2ac260833f0b29 0x51414780dd055a 0x3741a242ad82da))) (q (q (w 0x5b4156830b06ce 0xab6055803903e2 0x1e72185c73b0809 0x7ac334425184a2) (w 0xa4219fc10f0212 0xc3c1a74291873e 0xe437281c901ba 0x3a414780e30492)) (q (w 0xe3c3d6424982da 0x9243978578861f 0xd84229816d055a 0xe405581f102da) (w 0x92439788028493 0x102a124c16d055a 0x1ce41c783e903d6 0x16c22a42ad8e7e)))) (q (q (q (w 0xd3e06e816c868b 0x7341b0c08b0361 0xa3c0e485f8873f 0x1b9c3728681028a) (w 0xe421384190d7e 0x109e02d86c28833 0xadc33785030752 0x944342824902da)) (q (w 0x5b4124841906ca 0x114e01c80ab03e2 0x134c22b87bb091d 0x1b5a27fc03909aa) (w 0x51414784ff00b6 0x9443ae82cd069e 0x2ac0f88453061a 0x5b420c82ab0072))) (q (q (w 0x10a401cc2c90492 0x51635785108157 0xbda0b6c5f10b41 0x17e2124c01f0036) (w 0xe43a642518056 0xb2601c84a6851f 0x11e2166c03906b1 0xe43e7407580ea)) (q (w 0xd663b683d2869f 0x177a1e9c0390ef9 0xe437e44198732 0x114e1cc878c8853) (w 0x80a0ccc0790331 0x10c42a8420383c2 0x86423e442d885a 0xd6e01c835a8433))))))) (q (q (q (q (q (q (w 0x1dd2253c793083d 0x17942a844ff83f2 0x170c21a85568a1b 0x8243e044358c7a) (w 0x1684218854a8af3 0x176601c87c68ba3 0x177e2be842f0b0d 0xe2208cc1190f2d)) (q (w 0x155a2f2c2550242 0x16aa189c42d0626 0x1282216c4370f4e 0x1c8c06a443781ae) (w 0xfc41fa85be8be3 0x14941f6852687e3 0xe417445f987e2 0xd7601c835c85d3))) (q (q (w 0xcaa1c6c0390719 0xe4176432b8072 0xcb601c832c85db 0xa2a146c0390519) (w 0xe437b428b8072 0x1a0601c87648c7b 0x1ea220bc039082d 0xe423546858072)) (q (w 0xc601c803088d7 0x1e0a00bc039002d 0xe418e46af8072 0x1ad601c8772863b) (w 0xd0228fc0390a3d 0xe43ab43418072 0x1afe01c87068d77 0x1bfa027c039009d)))) (q (q (q (w 0xe427846d78072 0xe601c83c689e3 0x17021e3c01b0fcd 0x3a42a946db885e) (w 0x13b236ec5c10862 0x78c3de44ed8732 0x79c28284ec8dbf 0x1522282c1070732)) (q (w 0x12e22cac5950862 0x10c42a746e581ba 0x10c42a246e78b6e 0x78c30c46eb8aee) (w 0xb6c16046f783ce 0x5f407483d50bea 0x1a2c26542db871e 0x60c35280db07c6))) (q (q (w 0xe3c20a839d0ce2 0x1a2e1f8853d0b82 0xe9423b833b05b5 0x14141af817d0ce2) (w 0x1bbc1f881ad0d16 0x186c01085e085b7 0x1eaa19dc6ef049e 0xfc42b785b104e2)) (q (w 0x15bc15e43a58dde 0xaf637783a50676 0x140a19dc6ef084e 0xe3424242498492) (w 0x169c3d982af0b72 0xbec18683070f56 0x93c1f8856f0b62 0xabe37782bd0c1a))))) (q (q (q (q (w 0x1b0c157833b0491 0xabe377856f057a 0xd6a15ec2450519 0x12142d3829f102a) (w 0x35c26580df01c6 0xcee1578583082a 0x1cfc3ed81a70849 0x109e199859c874b)) (q (w 0x14f223bc41506b9 0x69c0f5425184a2 0x5bc06c84848bc3 0x72433b82170996) (w 0xcec2558421082a 0x19de213835a8c37 0x36c26585190b05 0x167407485a7055e))) (q (q (w 0x154c30d85c0855f 0xccc16d42af855e 0xabc2dc85c10b3a 0xccc20b853c85b7) (w 0x154c1f882af0b72 0xb6e2ce85c105b6 0xab4097839d0ce1 0x184c074851983d6)) (q (w 0xc3439f87db034e 0x16e41c782db0b4e 0xfc4377833b055e 0x19c2157c5b1035a) (w 0x69c1f583b50d22 0x1cfc22985530386 0x108420a85f70816 0xb6e1c782af0a4a)))) (q (q (q (w 0xe3c2b785b108c6 0x58c39080308677 0x8542bc82130386 0x754068840887e3) (w 0x17de14385c088a7 0x852309c0e70909 0x12140b780dd0cae 0x16e4074855301ce)) (q (w 0xcee21084150676 0x186219cc3390705 0xce435e819d0722 0x47c3a280e30382) (w 0x5bc0b485b90062 0x13c42a984210b62 0xabc29280a7082a 0x184c0b1833b08f6))) (q (q (w 0x38c2e984aa8383 0x154c2df84210382 0x149420a833b09e2 0x173428441c1855e) (w 0x1fa40f087da8673 0x1054027433b88f6 0x14942a981c10b4e 0xbbc20545d3855e)) (q (w 0xabc20f852485df 0x28c33a84448c27 0xabc2928613013a 0x70c20a82508c27) (w 0x9462e085d30c26 0x1622309c12f0375 0x34410646198756 0xa6c1ae40d183aa)))))) (q (q (q (q (q (w 0x132c40a863c8c37 0x16443f485d30b4e 0x149405380950382 0x196c407463d855e) (w 0xd740e085a70536 0x169c20a863d01b2 0x1fa404e80a3088a 0x29c04a81c10b22)) (q (w 0x169a31ec2af0a4a 0x170223bc1c108ee 0xcec2c846578cee 0xbec0e082af0a4a) (w 0x132c19e862e8677 0xc0c1fd84ab01ae 0xcec17a83a50b7e 0x18f42e981c10b4e))) (q (q (w 0x203a19dc5c105f6 0x52438543fb81b2 0xcec23b462f8eaa 0x36435784ca88ef) (w 0xbdc1278477101e 0x7042d382db08f6 0x170419d863d0ba6 0x11de0b185f685b7)) (q (w 0x16c41c787ab0bea 0x17d616d85d30ade 0x7042d383470b39 0x14f42fa85bf0ba6) (w 0x61432243478b82 0x1aac1c3811b07d6 0x11ec1c782af0a4a 0x126c0c283ea8beb)))) (q (q (q (w 0x11ec1c785f50312 0x13e433f820c8313 0x62430d870b0c5e 0x11ec1c785d500ee) (w 0x105419d82db068e 0x7042d382af0a4a 0x18f412885d30422 0x14f40fd85c08313)) (q (w 0x174c20a85790ba6 0x94428481890b72 0x7061dd80aa8313 0x2aa128c1890155) (w 0x23c22242af877a 0xca427840938126 0xca61dc80aa85b7 0x154a19dc00b0d11))) (q (q (w 0x82435f434788c2 0x17407d44618776 0xa3224dc14b00bb 0x2a430442a18542) (w 0x153419b86e48153 0xc0405f45d38666 0x17d604586f0817f 0x186e052809f0c11)) (q (w 0x1b5a31ec02b0a55 0x118c39f4677866e 0x41c27c4689871e 0x1b9c375831689f3) (w 0xc5e30184350626 0xc4c37387af0d4d 0x1a2e18b8603086a 0x1a4629584310a81))))) (q (q (q (q (w 0x1b7416586b50971 0x1ad426746a78c06 0x174416586a70862 0xcbc34886030dba) (w 0x180c2ca831706ce 0x76605d81d8865f 0x1bac197830902cd 0xc5c30186e706ce)) (q (w 0xc20b3c4350626 0x1dbc39e432f82a6 0x1b7420a873f07c6 0xafc3458317086a) (w 0x180c375831302ce 0x59c16585d082cf 0xe3c2ca86030dba 0x14620b3c313086a))) (q (q (w 0xfa417a80af014e 0x59c39f83a50fb6 0x1bac3708435062e 0x2be30183130dce) (w 0x1b9c05787af06cd 0xc4c21a83170c06 0x59e2278754815f 0xafe288842b092d)) (q (w 0x1fd2189c1950a75 0x22c2884317871e 0x1e3c0a24431892e 0x10d60fc867a828b) (w 0x14661c787f50e79 0x1e922cac0af0155 0xe022e8c0050146 0x9a2301c73d04b6)))) (q (q (q (w 0x33c0794269827a 0x4f43ea40cf84de 0x10142f0840a81e7 0x101607480ae84df) (w 0x1c120e6c1cd0585 0xcd414745e18396 0x165610885948d17 0x111e15182a7088d)) (q (w 0x1a400c80b30051 0x9ac1c382970256 0xc6c1c9824b0816 0xa63ec864e8033) (w 0xdc0b0804b0321 0x14fc0e5852a8097 0x2ce1fa83d280d3 0x4ae29b87bf0929))) (q (q (w 0xaba131c263058d 0xbf4166426b8312 0x60c0c383ea8637 0xfae17d82e0830f) (w 0x622348c175036d 0x1aae05586a787e6 0x2ac104c2090c79 0xd9433646b5815e)) (q (w 0x20642d2466d852e 0x15443f782148d7f 0x1c9c28085a48daf 0x1b86175859a8a03) (w 0x14ec2a0849f0a69 0x1b9618b856c893f 0x14da373c02b0a69 0x36c07482c506b6)))))))))) (q (q (w 0x81c31e841b0056 0xa375c6cd0536 0x1354358800381b6 0xd6a358c02b04ea) (w 0x14dc154841b058a 0x3a401584710a76 0x18f40bd817d01b6 0xd4429a42c5840e)) (w 0xd721a8c02b0176 0xd4431a809f103a 0x6a3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122407096840672632358789126),(1,12953280647),(3,1026919682631073959),(6,68915892971990466314748043),(8,1026919682631073939),(10,12416393279),(11,98531808126558274660712520),(12,1121520016233717961),(20,1017914132845117575),(21,516155),(24,11677450286),(26,118209782341695),(27,96768768655499),(28,316948317538137040139917443128),(30,12886327359),(36,968374534997680271),(37,594269253753459172555980325003),(38,132505043869835),(39,106115154051169),(40,14362869846),(46,62569069307998209462886534),(52,1116998264596930615),(58,510074822127205710385287487535),(59,1499271),(66,4462655056206179551408873255616652),(67,12081062034),(73,84122774093938),(80,1022435325195247754),(84,64986847178252377344000064),(85,70376663924798),(87,1572993),(89,576523981604479031),(92,9187564043773922443440),(95,58032903971529828295974934),(96,864776896872423488),(103,23576857725379736531984394),(104,1121528810648805542),(121,96218878451854),(122,2900067),(123,873790146729820294),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,14905419600110310195234),(128,74960559017599351705911430),(129,15168102569),(136,74961665925842512922214550),(140,136902486646953),(146,819750800968704134),(147,119309226336310),(149,8264825962539822743610),(150,1017922379652120710),(156,114363102445743),(157,118209782366271),(161,1026919682966642856),(162,1116998272919207993),(163,136905372442797),(165,932341341542989959),(168,34760712756848120325087279),(170,101167351947411),(172,436899197540098077),(178,117269494144196338226946082),(179,75264524664629064743116994),(182,85770228949019),(184,10335928343),(187,9150512881256066572303),(195,1085473625149415538),(196,974962),(199,1080963428250927248),(204,12416606359),(205,16443408564),(207,103916198355110),(208,1085495067303862445),(210,103916131229846),(212,616568195125877223662843969680),(213,13087727702),(215,32989308665898),(216,517946396499173398),(217,5571448169104933314598),(219,1026919683100868776),(221,101167352111273),(224,576525631073271855),(230,36574359997414816983998489),(232,1080969473349263407),(235,1085473625350676636),(236,85216110985258),(244,136903694557337),(247,517946946456313898),(248,14362787926),(249,32989308600346),(250,562999985160208413),(257,1121514516997619865),(258,4612231017210325721117),(260,12885418031),(261,124806650757288),(262,136905574195384),(263,544997681681326127),(268,5313225305310219477051),(280,14499591248083033849922),(285,1008923428546789520),(286,16711819465),(288,1085495068646342861),(291,8412728726839155613899),(292,7969961827574884720778),(294,136903627710614),(296,70376395489342),(299,963883583378350214),(300,436899197137412125),(302,8412692696942423695502),(303,824243403734728790),(304,4612231017210392879133),(305,8855446081008154804368),(306,8855450582408893153424),(308,1026919682832425128),(309,576523429768314927),(311,75264192533143952200892568),(313,105559626547264),(315,436896998114123801),(317,11677458478),(318,873799495061913738),(319,8265136755452319170704),(321,596757225045801650684908077250),(323,68723839295536),(324,508960089509019718),(325,360331405865566222),(326,495439944778039310),(327,414381198463688733),(328,1067477920216899782),(329,977390528264626263),(336,4169459600052776476686),(338,1080987068824666158),(342,616566985683652374254644019352),(343,576525628791570479),(345,1085481323207401670),(346,8412670175645416308881),(348,1013423729169260689),(350,896276804355612686),(351,475423986818706656885985697856),(353,4464643554371925901368),(354,97318523625527),(356,563014832191553595),(358,70375254491224),(359,14228807826),(360,14363025554),(365,1044953873759264896),(368,62128917250127),(372,531473140380483654),(373,4243188036150737166358),(374,531473140380385302),(375,9187523502031762817175),(377,14497276099),(386,972895730972352706),(388,136905372664009),(389,75264192533107112520720444),(391,75264524619587021289668802),(393,1080927140004159539),(395,16712081603),(396,75264524628588721643905177),(397,576527279267217495),(398,576525630871920687),(400,9187505488733100589209),(402,119310837670039),(403,309521584070648515997811310680),(404,576525631073411134),(405,50583642390554),(406,50033282596890),(407,6419962367698016714766),(412,6420043461079752704017),(413,873795096478441611),(415,1121522214183026840),(416,1425454),(418,8855369480777396961392),(419,58032903967031726092812313),(420,517963990832963654),(421,562985691509022737),(422,136903627759817),(423,576514084792033297),(424,281782879756235095598203008320839841431581),(427,563003284097818672),(428,8892393607397661745211),(429,70375254491216),(430,70375254458448),(431,9187564040474582171816),(432,4243142982560129671193),(437,968374534997622918),(438,80273610948675),(439,11745411211),(444,932346290217803914),(450,932356186829086859),(453,7158165463545855164550),(454,62128917250065),(459,62128917282895),(461,1117024664151195814),(463,4464630027627574779929),(466,136905372664019),(467,8412526040113757872262),(475,131957301805228),(479,1765472634030112814),(481,436899197540114461),(483,824254950485975175),(484,136905372745894),(487,16175112368),(489,70376663924795),(493,101712409403439),(495,4280162600086766542898),(499,114363102224523),(501,119304595710031),(504,58639654336163371742117948),(507,4243192539750297198647),(509,927827842552307793),(510,4612208489316584267835),(511,101167352119471),(512,4280162589091381600311),(514,1843329),(520,72540272106374352739983389),(523,75264524164657480039145531),(524,9187564044322738634842),(527,101167352111254),(529,72846488431799445993537592),(530,16443400372),(531,68727127941213),(532,563014831990120510),(533,4243188036150669795353),(534,16107962497),(536,7084369463005371957271),(537,436884901942657053),(538,4243043903368260198426),(539,10536828952),(542,113813212225681),(543,3187043),(544,3187015),(545,4722911482202070376473),(546,80273610948722),(547,117269494288329120636485649),(548,3219811),(549,1121528812796502221),(550,114363102503110),(551,8892357580805304344770),(552,1085495067505270953),(553,1121515066753458342),(554,1080944184179867760),(555,702641815480746012),(556,1116972981198831736),(557,68725987041368),(558,932341339932147846),(559,9039931538342447481026),(560,64878769872943),(561,75264524646614667106132162),(562,85770296508509),(563,1026938926433222795),(564,702640713217318928),(565,75264524038553939881738300),(566,8006850814871858585752),(571,97314430001211),(573,16644751479),(576,10469777501),(583,684627416971264024),(584,1008905284121591904),(589,512565815771121345115649622159),(591,131951059804218),(595,55314813283405400298209340),(600,576529478290464848),(616,113813010899079),(617,819735405792378934),(618,80273610948666),(619,7158124910807975280774),(620,7158160955548516860042),(621,124806851911818),(622,927821796849270862),(623,9150548929847785488503),(624,80273610948698),(625,1008886590141939808),(627,824254949143756935),(628,873798944500670602),(630,1121528812863496361),(631,98967590600828),(632,136352395354240),(633,32989308665882),(635,14564352146),(636,16443449513),(637,12886392895),(638,136347495702621),(639,576496490391207965),(640,1080987069696835665),(641,7969961827574884679814),(642,136905372475561),(643,828762948898177171),(645,576496490122706969),(646,8855301932278463569979),(652,9187564040476729917640),(655,66526963761232),(665,1117015867252219962),(687,819723858168447030),(689,564559297937638673671957897362),(692,15369683150),(700,576522879072960559),(708,124257230577833),(710,562985691508981786),(713,576496490458251311),(714,64878568546366),(738,8264925050529462878257),(739,864786795631353905),(740,1026942225639678146),(741,113813011112078),(742,576496490189807633),(743,927820696397815889),(744,12282282119),(745,864759854173741120),(746,1121523862846480534),(747,9150666049830000328902),(748,9150512885655724359777),(749,16443138194),(750,68916778559838786648817806),(751,123159127793742),(752,544971293200973879),(753,1080949679992873053),(754,124259243778183),(755,4612231017210392829981),(756,16711688361),(757,12214345791),(758,4722659250934311673873),(759,594278926709731764407953981584),(760,67706930236359245284180118),(761,118209782169742),(762,4464630029828477083673),(763,62676525342768),(764,16644489335),(765,127558516924591),(766,7342335619424651501590),(767,136904567431383),(768,576496490458341424),(769,8560307181378789294274),(770,117660696969302),(771,80273610948732),(772,864771402066083904),(773,86322065752122),(774,118211460325578),(775,1008884938055467054),(776,8412728724089973891266),(777,100617193644201),(778,15033663581),(779,11677458487),(780,101717107892393),(781,968379483135492160),(782,13960339651),(783,100617260753046),(784,1121530462063755417),(785,1121496924475826326),(786,113811266068650),(787,1080977173152391232),(788,1026938926433222798),(789,113813011087535),(790,113811266068615),(791,136905372598445),(792,96217603424395),(793,14430003350),(794,113811198787734),(795,136352327721024),(796,117660630048832),(797,1085473625686343855),(798,12885426239),(799,136904835039344),(800,118211460325518),(801,9150404784419448447030),(802,136905372336301),(803,16644833409),(804,132504440135849),(805,576514084792131672),(806,127556637876399),(807,100617059385486),(808,914331341415366795),(809,936862534228893835),(810,85766269542459),(811,70376395382864),(812,85770296336442),(813,13960339595),(814,927847083804196911),(815,1597606),(816,1085491219147604166),(817,118761685950611),(818,1080959577744744497),(819,869295345141883022),(820,16711983288),(821,8264704347755818401821),(822,8855414550312466382990),(823,1117024664151580879),(824,136905372827824),(825,131957301846188),(826,12282355851),(827,4612203982418153283610),(828,819708464736944157),(829,517946946456313882),(830,85772309971079),(831,7084382987553988771984),(832,576521231281930295),(833,4353954082180724908087),(834,65289927052778483911098447),(835,35667554709024130031992854),(836,9187577559522888917186),(837,436899196600541213),(838,35665710034614558912618518),(839,4243188036150669828125),(840,72846193157825370428661928),(841,1116976274834137143),(842,96768768483467),(843,833266548525621398),(844,1085463728604979342),(845,13893132463),(846,9150666048727602815144),(847,1117015863091470423),(848,4353949569234174959671),(849,932341341543014539),(850,9187577554575019221164),(851,974935),(852,111612242813070),(853,70376126865470),(854,1080943079768596527),(855,563003285641371677),(856,7637866383354191036479),(857,5571448169104866164774),(858,105561036013615),(859,12952797242),(860,4612231018861204095026),(861,563014832191553598),(862,1116998273120706712),(863,8855446079355061403737),(864,118211594543254),(865,118211393175694),(866,7084252354570109820987),(867,118761685926095),(868,118211594215559),(869,8412710711340798935190),(870,114363102478511),(871,8412728726839155589314),(872,75264524628591471295570114),(873,1121502422369697967),(874,7084373979254953754688),(875,72542633429233973080866864),(876,116010759012502),(877,8657977441),(878,15100551282),(879,1121515068766822581),(880,72539792432471194164977686),(881,136904768684244),(882,16711704688),(883,737343),(884,864790096045736000),(885,932356185284665399),(886,864787345521631296),(889,873797845257437327),(890,1121502422369714342),(891,75264044855604722401665196),(892,576496490391142429),(893,1121523863517585558),(896,14027399334),(897,1121520016703504534),(898,544971293200973880),(900,1085497268139204777),(901,136905372598448),(902,68917110623752861074866346),(903,114363102093451),(904,824250001341440142),(905,132506319249577),(906,101167352135827),(907,96768768712870),(908,1017931177355690118),(909,7895909108658951888924),(910,8744783628215627874498),(914,1085491219147604039),(916,932356183674699911),(917,109413756493959),(918,101167352152230),(920,136904768422068),(921,7748497284557959864409),(922,824256049930616982),(923,116010826260627),(927,136905574195416),(929,563003285842886721),(930,118209849516207),(931,136904365695145),(932,1117024664621359281),(933,9150125554641991589935),(935,824250001677009043),(936,72543814259588907627249807),(937,1117015867252736089),(938,136905372827856),(940,62266099870727869073277062),(941,544971293200973849),(942,16711983320),(943,4722659250933976137753),(944,1121530462130938039),(945,968374536943911051),(947,453131393819343980141442719770),(948,53332421574714),(949,1121524412534620214),(950,97315168198715),(952,119305401016411),(955,15369691343),(956,68723839295544),(957,819741454247182390),(959,4722929496600848326685),(960,4612230989720588623897),(962,1085468127255675049),(963,14497276105),(964,563016478237351991),(965,1022381994384711730),(968,436884902144081968),(972,16443400371),(973,14497276039),(975,563012080190840879),(976,1121502422705299632),(977,1044959370579132584),(978,100616455241874),(981,9187505488733838868674),(983,1121528813669032152),(984,1026938926433427591),(985,72846193301955953345216706),(986,101713214709819),(987,7084234324780115484736),(988,1103452285839310908),(991,576514084456497177),(993,968389931650171026),(994,873796744135131270),(996,101167352135855),(997,4612208489314839396381),(998,124259244040358),(1000,8338896709048270700678),(1001,6789212565475876470904),(1003,33248374904215516744040465),(1005,136905372663992),(1006,9150512885652569923662),(1007,101716571013289),(1009,96218878623886),(1010,131955220668463),(1012,1008889887065841751),(1013,98967590600762),(1014,79171347521552),(1016,927827290380263451),(1018,1900739),(1019,563016480385097815),(1020,136353267245134),(1021,13087719598),(1022,4353949569234779168818),(1023,113812742389902),(1024,1116976276981882938),(1026,1116978477548707933),(1027,4722911454161839267857),(1028,963853891463290969),(1029,616568194535689516738900566168),(1030,1116971880411979792),(1031,927820695726727249),(1032,1117024656970113136),(1033,118761685901462),(1036,8855401009271242760281),(1038,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400306,get4 s2400306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c10386b10c79 0xf52358c065058a 0xaa414b853b06fa 0x11c425b83510536) (w 0x14dc07280db01c2 0xb140af86b101d2 0xac03286eb04da 0x14c4103863d0836)) (q (w 0x1ada162c6170056 0x82420d804f0056 0xd46015850e8413 0x9ec10482c5858a) (w 0x1a6c32984d88413 0x2ec195427b80ca 0x1b34136827b0c6a 0x4fc327427b8dce))) (q (q (w 0xf56032869b09b2 0x1fc03987b905c9 0x14e43088675018e 0xf5431a836506c6) (w 0x9ec34d841b0056 0x7fc0648209058a 0x32401586590c7a 0x1cc06e84b680e7)) (q (w 0x1502039c0e90056 0x1362039c0730056 0x31e032869b0ca2 0x31c21085fd0c55) (w 0x25429b8051103a 0xb140158089014e 0x107a063c0730412 0x139c26b4015802a)))) (q (q (q (w 0x5407880c50186 0x31c03286350d36 0x560398209058a 0x114c06885cb0bdd) (w 0x193c08f803f07ce 0x3420f80a7012a 0x13c40ed866906f2 0x106c03980150cce)) (q (w 0x361048065058a 0x47c1f3807102bd 0x19434d84d90c9e 0xcec038870e802b) (w 0x56409d881c807f 0x14dc25b853500fa 0x1ce015811d01ee 0x1cc33e874f09ad))) (q (q (w 0x39c34d80650c6a 0x18d401f80d901be 0x824006869b002a 0x360158531058a) (w 0x5627881db083d 0xe241d580d30c9d 0x19a42b18453064a 0x1bd403c855b03b6)) (q (w 0x67c10e403f89e2 0x13c40ed811f007e 0x1b4c278403f802a 0xf9c07485ee80e7) (w 0x19b4011824f01f2 0x172063c0b102c2 0x99c32f80c70036 0x1e422981a3080e))))) (q (q (q (q (w 0x76c08f86f50e5a 0xfc039817b09e2 0x8ac14c4015802a 0x9e414b403f8452) (w 0xdf4336405d8532 0x13c40ed8761080e 0x974125846c80e7 0x2c605882df0cda)) (q (w 0xa5c02e80e9058d 0x2c416d839306fa 0x4a41d3818100e6 0x8427881db0cd2) (w 0x14ec20885bc818f 0x181207bc3bb0992 0x1b1c07b80ab0d4e 0xf8c02e824305b2))) (q (q (w 0xb6c3b0839306fa 0xfc018804f0cd2 0x13c40ed821d0402 0x394058807281ef) (w 0x8408d83a701ee 0x31c27881db0cd2 0x13c40d480728163 0x1a9c183858a80e7)) (q (w 0x1d84203837d0bba 0x31e01f81db0cd2 0x1a9c15a86410b15 0x3bc05580c707d2) (w 0xfc27881db0cd2 0x1692063c04f0776 0x2c403980c701de 0x1ce0698031009e)))) (q (q (q (w 0x1e84058c18f0e59 0x1cc07284f103b6 0x1cc27881db033e 0x31e33585aa80e7) (w 0x64c06d804f098a 0x13c40ed8073037a 0x1ce02780e90a6e 0x1cc02780e90af9)) (q (w 0x10b200ac00d002a 0x5600a807381d2 0x6fc03c85db0419 0x5403cc1db0dea) (w 0x3de074864681df 0x1e427840ef81de 0x832077c01501de 0xe2a09dc1db0346))) (q (q (w 0x76c334844f0cb6 0x1b9410683e9013a 0xf0409d81bd0042 0x51c1d3413b83b6) (w 0x1f4a010c1bd0042 0xfe43d08021028e 0x1a010c1db0cd2 0x76c33480210306)) (q (w 0x3dc27840218276 0x5407780210277 0x141432384f08043 0x5401081d701da) (w 0x15f42ef804e802b 0xb0a00ac01501d2 0x8fc120402185fa 0x66158801881db)))))) (q (q (q (q (q (w 0xcea077c4390af1 0xee41504159801e 0x60618b868882f7 0xc120c7c3170631) (w 0xfcc05541a385e6 0x6fe3fa86028353 0xbb20ebc02b0b29 0x10e41f8420187e6)) (q (w 0x87605786d68413 0x1d9a01cc43b0071 0xac25342418056 0x844057821484bb) (w 0x9e618b830e842b 0xa5205cc38f0171 0x131213dc5cb0e3a 0xee41e942a1817a))) (q (q (w 0xad61d583888563 0xf1a162c0470905 0x17143eb42b5856a 0x76c13e42d988fe) (w 0x1cc02785670276 0x1a9c16442db81d2 0x14dc1be82f90b16 0x541de81b90df6)) (q (w 0xa9402785ab0b4a 0x76c39b80e900e6 0x48c27187150276 0x4ec0ed804f05b6) (w 0xad20dcc0e900e6 0x107c32f87c50046 0x4ec0ed811f0f92 0x76c05841b98372)))) (q (q (q (w 0x1e82058c0e50276 0x4ec0ed80b1033e 0xb62058c1b906de 0x169400a83bd0226) (w 0xa9402785370056 0x3a403980b1023e 0x39424440b181ca 0x76c05c419f808e)) (q (w 0x15dc0dcc13b0162 0xad6217804e854b 0xa9415a85670371 0x11fc01587d68373) (w 0x44c00a83bd0a6e 0x6e4058818b02c6 0x106c0cf81528317 0x58c0c5804f056a))) (q (q (w 0x541de81130372 0x5609d80b100f2 0xd04058817d07fd 0x3a409d81db002a) (w 0x13e18b80b8802b 0x14fa03cc11f0711 0x1cd2058c495039e 0xe5c2a340b98252)) (q (w 0x1a4287413b8666 0x54e199858680d3 0x195425b81ff0a81 0x54e0a9857a8317) (w 0x5820cfc1790d21 0x2443e2813f0936 0x24620f87c9023e 0x118c00c845f06cd))))) (q (q (q (q (w 0xe3c15b80ed0302 0xf840c9861e8033 0x11942e040ed86d2 0xb742e482828373) (w 0x14400a81f083b7 0x12e09f804a80a3 0x1eba141c19503e9 0x151a0edc38f03b6)) (q (w 0x152a152c4bf03f2 0x193215ac4a10392 0xb261dd8031049e 0xa0633882810e15) (w 0x103216cc23f0da1 0xb842a642db885e 0x9d41c242dd861a 0xb96281824f05bf))) (q (q (w 0xbb61f2819507bd 0x1ffa179c2fd0a3d 0x1e92091c12304a6 0x1824091801b003a) (w 0x1e7c2d5401b802a 0x139a00ec5370b4a 0xeb43944123800a 0x18c08e814b0246)) (q (w 0x4761de86b480c7 0x52e1dd811f0061 0xe6a129c3ed0d75 0x12fa187c3830266) (w 0xb9625e83b905ca 0x133204cc0990245 0x1d240ad425384a6 0xb2403183ab05ca)))) (q (q (q (w 0x19bc1dd84b30296 0x18e1dc84bf0782 0x18c25a8683096d 0x13341f6866f06d2) (w 0x18e1e083b9097e 0x52e26082ed0985 0xf7c0c983d50c3d 0x12fc1dd84b307ca)) (q (w 0x52c25a84c30772 0x94c03184c1096e 0x104a031c4cd07ca 0x18a20a5c42f078a) (w 0xfd40c4425380aa 0x1c10583c88593 0x17602e8242800f 0xb961cc84510815))) (q (q (w 0x1222176c09f0d81 0x1de410b85bd02de 0x17218cc421082a 0x14f202ec24f0eee) (w 0x6740a143258056 0x8c2c4815f0c3e 0x1c643958029003e 0x1e42fd8373006a)) (q (w 0xf40068285023e 0x14416580ec803f 0xd41b784db0842 0xc9400f803d023e) (w 0xd3c238401f89f6 0xac006841b01ca 0x352006c01f0666 0x1ada001c0a50006))))))) (q (q (q (q (q (q (w 0x3600f802b001a 0xe3c2d384630615 0x6e43c085bf082e 0x7fc064856f0b62) (w 0x12ac29e85c10aa6 0x7c19485b8803f 0x58200fc0af0312 0x1112011c12100be)) (q (w 0x942014c05f00b2 0x1b6c0554035864a 0xd201ec3250312 0x169a064c5090776) (w 0x9aa076c6db01d2 0xfa43524251864a 0x19c40b38183030e 0x17a41c7835f073a))) (q (q (w 0x59e00a856f0b62 0x16e40b3831b0b7d 0x170419980350776 0x169c076859d0a12) (w 0xa0b3c58301d2 0xb54176400380c2 0x1ecc02d8249088a 0xc3e883a90d86)) (q (w 0xd41dd85b9049e 0x16c42c181670b22 0x3b400a85090ade 0x6240768509055e) (w 0x9442844003864a 0xd6057803481db 0x32600180af0191 0x3b20b3c3330b81)))) (q (q (q (w 0x1642076c003015e 0xd4c17d87e90346 0x3b42c182bb059a 0x6240e085b902ce) (w 0xc0578509064a 0x13e40c640ed8b3a 0x1c2c317820d0fb6 0x154c0e181cf0b7e)) (q (w 0xa6c2e681678006 0xc2a984ab015e 0x3242dc80ed090a 0xc05786570a12) (w 0x121405783388193 0xadc0b380030aa6 0x3b606485a70956 0x3b42dc83bb0069))) (q (q (w 0x160a01ac0030a12 0xc940c48035055e 0x39c0018509015e 0x37c01ac0c90b4e) (w 0x7fc06b84ca8193 0xd601a80030aa6 0xc9406485ed0909 0xc2a980af0a12)) (q (w 0x169a001c5c1006a 0x167201ac6db0dba 0x6e414740c9817a 0x19414a826d0b3a) (w 0x33a076c4cb0006 0xcac0a0802f0082 0x5342ce80cb03e6 0x6e400180c9050a))))) (q (q (q (q (w 0x7f40768071090a 0x7ca017c5c10996 0xbc0ae81350192 0x132c0fe800300ca) (w 0x16fa017c5c10a7a 0x203c3aa80e5068e 0xec41ad83250536 0x132c2d3833d0826)) (q (w 0x10a2020c4ab0b72 0x203c1ad40cb8772 0xcf4065804101be 0x7f419281890b4e) (w 0x7a020c5830996 0x160c07180e9064a 0xbc02084cb005e 0x7e01a85c10a7a))) (q (q (w 0x17042c6855301b6 0x18bc1c781be806b 0x5241e586728083 0x18ac366837f075e) (w 0x9b4345859c8197 0xc03281610196 0x5f421985528197 0x32c2c183b90b72)) (q (w 0x32e0b1803d0006 0x154a067c50b0aa5 0x132c0b185f701b6 0x3b601a81350196) (w 0x5060be85f70aa5 0x132c06d875f0aa5 0x58c36d83250192 0x1494255853d01da)))) (q (q (q (w 0x16e20a4c09d011e 0x18d42c183b90282 0x58c01e80030292 0x50629e80ed0176) (w 0x16e40be84770aa5 0xf6001803d0772 0x35c09f80cb0995 0x50401480d50126)) (q (w 0xc29e80ed0176 0x132c06d80ce8127 0x160c1ea80c90a4a 0x35404984ab007a) (w 0x3b405d81410052 0x1b6c00181630a7a 0xf5434685248053 0x12ac19281890112))) (q (q (w 0xa4032815f0226 0x18b4222403d8006 0xc312813f0186 0x36c01e85528127) (w 0xa400180930c6a 0x132c0648034807b 0x189409a853d007a 0xd6a001c0290006)) (q (w 0xc21386db07f6 0xba001c01f0b82 0xd6a014c00301ae 0x37c014880f0372) (w 0xe00180d70db6 0xe1a014c24b0565 0x1132017c1310252 0x37400f40358556)))))) (q (q (q (q (q (w 0x1b52001c0030b4e 0x7e30f809d002a 0x7c09f854509d1 0x154200fc0150c3e) (w 0x11cc12d83d102f6 0x114029824504ae 0x151c1d0815f0c9a 0x162405c81330fbe)) (q (w 0x67403e81ed0c6a 0xdbc3e2827d0202 0x47c2a283f900ee 0xf60568015003e) (w 0x154415880650a8d 0x4f43f1815b033e 0x65c39681df0dd2 0x14ac08f854f015e))) (q (q (w 0xf42aa8639003e 0xac42a34093802a 0x3442a8804b0036 0x24c04381070216) (w 0x47c057803d0aaa 0x5431c801f0a56 0xda43fe854a8037 0x1cb40cf81e1061e)) (q (w 0x64c08f854f032e 0x5427a8003003e 0x155c1b486b8807b 0x24406887190aaa) (w 0x3ec08581d30096 0x1514309803d010e 0x152400f8193023e 0x125c04c86390006)))) (q (q (q (w 0xf600a84f50036 0x56c0ce81dd04d1 0x6c24b803d07fe 0x13d400f811f0a9e) (w 0x65c379401b802a 0x7c2a78545036e 0xbec16e403d802a 0x151c15882f50c6e)) (q (w 0x15440cc80810d82 0x42c0ba872d010e 0x47c057864f007a 0x184c00a801f0a56) (w 0x65c05487a4807b 0x184c01e813f0286 0x7c08f80150a9e 0x4f430c81b6807b))) (q (q (w 0xf41ff815b033a 0x47c2a7801f0036 0xeec00dc01509ea 0x12741dc84a8803f) (w 0x24615b8304807b 0x1a7a049c0bd0cf5 0x148a054c2fb04de 0xb32056c4a90116)) (q (w 0x1b8205cc38d08d2 0x13ba056c5a5015a 0x1682064c491085e 0x10bc29440cb8856) (w 0x33e05780150a3a 0x1502076c79905e9 0x156a083c537085e 0x4a6114822b0cc2))))) (q (q (q (q (w 0x4c636f83090485 0x4ce2b3842f0aed 0x3240a0c1830c89 0x4cc3d584ed0262) (w 0x4c61bb8405015e 0x165a0a4c4010b41 0x41c0a4842f0802 0xf8c20280cf0006)) (q (w 0x2bc00a813103e2 0x79c0f180c88263 0x1e2c38640c9815e 0xeac1af4149882a) (w 0x102c08381950292 0x33c0a68015079a 0x8fc1bb83e30266 0x32400181310766))) (q (q (w 0x4ce1c780af080a 0x52611f810b0335 0x52409983990e11 0x4c605781310766) (w 0x4c420280c90419 0x10b2098c0af0282 0x191c0988133880a 0x4d40d74131880a)) (q (w 0x3de07b80ae8283 0x4c4018817d00e5 0xb02039c0af0836 0x3dc140870b047a) (w 0x4cc20280e50c4a 0x106c098803100e6 0x7bc0834073815e 0x1cc09a81f70006)))) (q (q (q (w 0x322067c405019e 0x1014067863b027a 0x4c401880af0266 0x1ce03980f70836) (w 0x1cc15740ab8156 0x360068540815f 0x19ea064c0730d01 0x5d438b40cf83f6)) (q (w 0x2ce03980b281ef 0xf4a083c2c50b01 0x1cc10b413180e6 0x526039835c8267) (w 0x103a0b3c0730599 0x1cc1ad417b80e6 0x6260398212830f 0x1dfa0c6c0730c01))) (q (q (w 0x1cc221419780e6 0x676039864a8333 0xc720d1c0730df1 0x1cc2e641b980e6) (w 0x78e039859283a7 0x9020f3c0730bb1 0x1cc12e41ef80e6 0x84e039834e83ff)) (q (w 0x4aa0d4c0730351 0x1cc27f412b80e6 0x90603987be842f 0x12c2124c0730d55) (w 0x1cc403425180e6 0x70603981c084b7 0xcba039c0730171 0x143429d40b98b8e)))))))) (q (q (q (q (q (q (q (w 0x7600e854c84bb 0x80c04d831501d9 0x107a076c1e10c42 0x17c02c84e3013a) (w 0x9a604e87108407 0x35406180f301e1 0x7540088015013a 0x45c06a815503c2)) (q (w 0x3ce04e85a304d2 0x100c3d581a10631 0x2041f9858b05ea 0x274009861f0006) (w 0x14dc00a854d0386 0x168c0ef81d50022 0x45e07980530406 0xee408f80f70b49))) (q (q (w 0x4429b81170262 0x183c10181df03aa 0x3ce2d1814d01e6 0x13a08bc0650c51) (w 0x994167404f82fa 0x786103863c8343 0x852101c3f50155 0x84c28b420782c6)) (q (w 0x9a627d80aa84cb 0x12e406e82130a99 0x11cc001819503ea 0x155c06a80530ba6) (w 0x153c08b85470a56 0xc14184b88427 0x155c2a582130186 0xb2109c61b0a56)))) (q (q (q (w 0x99c01780b500de 0x1e6c0af8027070e 0x1824376812104aa 0x12e2013c61b0426) (w 0x314016c54b03ea 0x1acc29581950c62 0x14ac1648557032a 0xc013836f0226)) (q (w 0xa6c0c3402789f6 0x5640d98630805f 0xfd40f0813302c6 0x58c099406f8226) (w 0xde0f0806f006e 0x3140ac818b040d 0x2d62fc80aa80df 0x486108876304d1))) (q (q (w 0x4820acc37b06dd 0x25c0e484a90772 0xdc0e4849d0c62 0x48631880970422) (w 0x22404b86870929 0x3520d9c3f503c2 0x72408981b300de 0x78402c80370706)) (q (w 0xec090406f8422 0x6d408981610f9a 0x1640378195071e 0x7240a2848f092a) (w 0x25c04f80890bca 0xfd405385eb0422 0xdc0d884d48077 0x27c04485e50076))))) (q (q (q (q (w 0x20c06640378422 0xac00685348077 0x16a412c84cc801b 0x20e101852280df) (w 0x59a090c3b102f5 0xc3428e82fb0cf2 0x49c055417b896a 0x5ee0bd85f906a2)) (q (w 0x6ce28785f90261 0x6a20f0c33d0bcd 0x5ec0f88351024e 0x3a4071814482f7) (w 0x5ee06e817a840f 0x414338817506bd 0x84e10b84be8423 0x167a12ac2a10b2d))) (q (q (w 0xc2133c4cd017a 0xa6c0a442698382 0x9b62af852884d7 0x5ee0bd851d05f6) (w 0x14ea0bfc17f0501 0xf940cc427d8772 0xa0e0f287ea8333 0x148a147c3b90991)) (q (w 0x96426442958772 0x14040a442a18a76 0x1cfc0d380068557 0x5d60bc81750fb6) (w 0x5e628c82790611 0x181a157c1990a81 0x1dec0618609019e 0x155a067c0bb018a)))) (q (q (q (w 0x14e2158c18b0d8a 0xace055802b8056 0x43401581890dd1 0x19a40e18109021e) (w 0xb060fd85b68577 0x43437485390576 0xc215dc109021e 0xdc415983bb0bf6)) (q (w 0x15a2162c02b06e6 0xb142d783cd056e 0xaec26f837506e6 0xaee084810f021a) (w 0xb161b983710bf5 0x2ac1de87770afd 0xb1401842cd8056 0xa162c02b059a))) (q (q (w 0x17fc2da82cd87da 0x1d7215dc2bb058a 0x1782162c33f063e 0xb142da85390582) (w 0x42437482bb0a42 0xaee015810d021e 0xf3a160c7710dc5 0x42427786e90eda)) (q (w 0xb1629c810f021a 0xb3e0e582fd0071 0xb761fa85fb0a41 0xb142d7802b04d1) (w 0x131c067863484d3 0x15fc0da81f50112 0x65415983b90b32 0x9413485fb0a42)))))) (q (q (q (q (q (w 0xdc41c183810226 0xb142d7802b06e6 0x43408484ef0a72 0x168a067c003021e) (w 0x13bc29c82bb06ae 0x1ba4015803102d6 0x16bc086810f0212 0xdc416e402b858a)) (q (w 0x33c015800306e6 0x7d406d84c68057 0x43c08684ef0b32 0x148400181950212) (w 0xae29c802b002a 0x14aa067c6650429 0x135a084c2b10316 0x1ec05282f105be))) (q (q (w 0x1ec1688065045a 0xa641d487d0821b 0x1ec16880a505e2 0xb42069c0d3021a) (w 0x1ee03d80d3014e 0x34e1d8833305b5 0x1b3a086c02b0485 0xac2eb410f8056)) (q (w 0x4601580108317 0x1eaa116c02b0f5d 0xac19042438056 0xa66015846284d3) (w 0x18a2158c02b0f61 0xac0db42b38056 0xaee015844e836f 0x63a162c02b0d95)))) (q (q (q (w 0xac233418f8056 0x91e015824685a3 0x1bda0c0c02b0301 0xac0a142db8056) (w 0x9ee015827a8287 0x67a00cc02b0031 0xac16c419f8056 0x76e01581da85b3)) (q (w 0x94a003c02b000d 0xac08b42538056 0xae0158174822f 0x1ee363807b1025) (w 0xb7622581758486 0x5f4027864505b5 0x89411386a0809f 0x5f6296800307ea))) (q (q (w 0x43a16dc30d00f5 0x37425d4035806a 0x894111832d017a 0x89411082e8821f) (w 0x1b2401287c285db 0x31406187a506da 0x960be8513014e 0x1ec2b087710ae9)) (q (w 0x156414f828a85e3 0x11406c847505e2 0x88c11080250be6 0xba2012c17d0a26) (w 0x88406b849905fe 0x942ae83f3044a 0xbb2012c0030aca 0x15aa145c00307e6))))) (q (q (q (q (w 0x89c1f042898512 0x64c112c003044a 0x15c424c80950c46 0xfcc14582fd05fe) (w 0x2560be85130006 0x90c033806b0501 0x1f417a85f30be2 0x1754043800b0102)) (q (w 0x5410f838f01da 0x144c03b80a7004a 0x8842ac828902fa 0x15c404a855d0446) (w 0x15940c9822507da 0x2041b6406b8006 0x1ac03b86c105a2 0x159404a855d014e))) (q (q (w 0x14b2035c17d0a26 0x1ac0de81c3042e 0x12ec04a855d014e 0x144c00a8543004a) (w 0x1832012c56502fa 0x43c012406b848e 0x432012c5610a5a 0x256114824b04e2)) (q (w 0x43e1ca81df0e61 0x181a0bec3e90219 0xb12052c0a5013e 0x1d620c9c34305ae) (w 0x30c005800501b2 0x34055421f813a 0x1c2c11d86e28443 0x896283872c8447)))) (q (q (q (w 0x922113c61f0061 0x1f941134247801a 0x18d40674227801a 0x92607185a4819f) (w 0x38400680d70439 0x3842a880df0cca 0x14042f18186843b 0x37c06b80e30b4a)) (q (w 0x876047821d0c6a 0x61a144c1f50b79 0x1ccc0b3428b8a02 0x9242dd80150bc6) (w 0x1fc061807d0c46 0x163a047c08f043a 0x19ec00140c98192 0x14ec05d80e104ba))) (q (q (w 0x23c291821d0186 0x3642808240811f 0x30e2c783530952 0xa9c2238441002d) (w 0x6741988241004a 0x107425485ad0906 0xa142c788190596 0x166c04780030186)) (q (w 0x3742d2401781b2 0xa842d24017802e 0xc2c782cb01ce 0x3c2061c0170b36) (w 0x163c35f80ad002a 0x33c2a840ad811e 0x19a067c00d002a 0x14ec12e80cf03fe))))))) (q (q (q (q (q (q (w 0x5404e855101aa 0x5c061800b000a 0x33e0e48216800b 0x148c06780e90aa1) (w 0x2b400284c90a76 0x12a400180c3002e 0x19dc2de4005811e 0x5c26480050176)) (q (w 0x16001859b0b1e 0x1cdc00bc1c303a5 0x19424180310d82 0x1404f855100aa) (w 0x27c159800d002a 0xaac2d240ad800a 0x132410285bc8187 0x30c38180dd0b76))) (q (q (w 0x17cc17a805305f6 0xc403e80810a76 0x166c05687e5044e 0x34002809f0006) (w 0x19ec0fe85bc800b 0x14ec2cd84c9017a 0x2063bc85bc80fb 0x1f406d85510392)) (q (w 0xc04784a90a76 0x16002852300fb 0x20a056c2890991 0x120a041c00d000a) (w 0x1b041298737002e 0x542a881170062 0x5e001800d0106 0x1a9c00680050155)))) (q (q (q (w 0x148a00bc0170b1e 0x5c04e809f0192 0x20200bc00d000a 0x154410f87450386) (w 0x5c03e8523002a 0xc4120858e8063 0x36406e85a50a02 0x5e00b808f0952)) (q (w 0x2742a8825d03dd 0x5c26480bd002a 0xb2411040178b36 0x1400b85230063) (w 0x342f040178a76 0x206006813280fb 0x622041c00d0429 0x340da408f801a))) (q (q (w 0x30e00687048157 0x8c2064c00d0845 0x3423540cf804a 0x601280008267) (w 0x6a2012c00d0071 0x341044039801a 0x6a600687908313 0x18a0dac00d0381)) (q (w 0x343ad4063801a 0x2be00680ae8383 0x2d205cc00d0171 0x3416740b5801a) (w 0x36006820283a7 0x1cca010c3ef0041 0x540804203802a 0x8261f782208203))))) (q (q (q (q (w 0x9a0e9c3ef03a5 0xee41104027835a 0x1ec27b86c0842b 0x17540ea82ee843b) (w 0x8c61238050844f 0x23a068c11f01a1 0xee42de42498386 0xc1a485a084bb)) (q (w 0x13ba144c24505f6 0xa2439f82e507d2 0x18bc2bb824b021a 0xa2414883808513) (w 0xa262de863f0eaa 0x88a0a4c5cf0291 0x161a111c38f0056 0x28c0914291815e))) (q (q (w 0x13741dc84548247 0xda41fb80028557 0x2ac0ec8170858b 0x6541fa81350226) (w 0x5c4114838882e3 0x134c00180f901fa 0x55c32f417189aa 0x4b40d680f902e2)) (q (w 0x3e411480fd035a 0x35c0e0848e825b 0x1b942b9820508ae 0x138430381fb0f3e) (w 0x5403c86090682 0x8a407e812d0a2a 0x3e600184d501f2 0x148a07ec1b508a9)))) (q (q (q (w 0x4c07c412d8626 0x55e1f6822081f3 0x5c614082430e7d 0x7662bd83b90b35) (w 0xb3e2de83b90b0d 0x764199825d02a5 0xb5e14784be84bb 0x30a172c697083d)) (q (w 0x73424a42e983f6 0x14a20e6c53f1002 0xf8c097867101a6 0x1dac39f87db04de) (w 0x55c2d440d38a46 0xbb63f2822084df 0x18e26780630991 0xbe2177c3bb0261))) (q (q (w 0x50a178c2f709ee 0x4be0af8161025e 0x80217bc3ed0261 0xa6c1aa8297048a) (w 0x861f280208403 0x165a161c3e50585 0x130c2a585a10d5e 0xc163da87da85f3)) (q (w 0x88208cc1190681 0xbac29a430f88f6 0x202c3ed42eb8a6e 0x7ec0c44313841a) (w 0xc6612381f08313 0x166a081c1030d39 0x52c0d4431b83a6 0x52e294833303f6)))))) (q (q (q (q (q (w 0xc7629a85330ed1 0x14da097c12f083d 0x7fc1a0431d863a 0x47c172812e83ff) (w 0x26c36c8202825f 0x80e32c82608137 0x1282130c109011d 0x1de218fc59f0382)) (q (w 0x1ac0484321839e 0x1e242c3406b856e 0x151c29885850a2e 0x161404d87dc8123) (w 0x7ec09083588137 0xc9615b812187ca 0x85629882150a75 0x14ca194c1d90441))) (q (q (w 0x282195c2fb00f6 0x19bc15986c304ea 0xace03d80508143 0x252196c2fb05fa) (w 0x9429b409585a6 0x142169c32b00d2 0x93c01a42f385e6 0x68c25a403580f6)) (q (w 0xcc6237816f065f 0x88219cc3bb0411 0xee4098433b803e 0xd0e1a58586867f) (w 0x8941c580990939 0x14204cc1c3039e 0x26e2c282fd0136 0x1cb40dd810b0095)))) (q (q (q (w 0x26c01281c30132 0x1fe42c28581023e 0x2661f780ae804b 0x145a04dc10900f9) (w 0x1e41a04295852a 0xb4e169853a80f3 0x89608f82250715 0x16ea1a3c7890b55)) (q (w 0x3ac257434f836a 0x88c33f87da86a3 0x1c2c3aa83b30486 0x19fa1a9c3170c5e) (w 0x9e438587db0056 0x1061c781bf0082 0x6fe29a82510a81 0x8b2128c00d0a1d))) (q (q (w 0xbd20edc1db0622 0xa040b88243084a 0x8b6184810c82e3 0x6ea13cc3110611) (w 0xc1429441bb83be 0xf640fa41df82f6 0xc1c02e4197832e 0x169202ec03f00f6)) (q (w 0x14c2140c57d0772 0x15c131427d84fa 0x15e03d86c30c1a 0xf742d083e50b3d) (w 0x8cc114818a84c7 0x814262418b845e 0x81429443058b56 0xb7618b82dc860f))))) (q (q (q (q (w 0x4b4056c0ad0b35 0xee42c2412d8a76 0x2bc29843098b76 0x5ec1f982b2815f) (w 0xc4614082208567 0xee42c381f5097d 0xfd41fb826286ab 0x1d4401f4263832a)) (q (w 0xfe11a82330c3a 0x150429f833d064d 0xe7c25042338a76 0x1d4c03943278b3e) (w 0x8ce4008232867b 0x1cc1acc2fb00f5 0x8142cd433d867a 0x8cc19e85bb0b7a))) (q (q (w 0x172119c00d00c6 0x4ac028833d869a 0x1282095c4710552 0x1c6c17f880903ea) (w 0xd360ce84c28553 0xcf402882a900e5 0xd04032812b032a 0x8cc096800d0776)) (q (w 0x36c07280e1002a 0x13140ca80c680e7 0x1ce06d80730a6e 0x61a063c6cd0681) (w 0x39428080db0902 0x1cc1fa831100e6 0xbfc0ce40738006 0x14fc1f281cc8257)))) (q (q (q (w 0x12040b3412d8a82 0x32e06584ae82cf 0x59e06d835902cd 0x1d4c1a6868f064d) (w 0x384096816700a2 0x36c240800307ea 0x60c1898006825b 0xe7401486710436)) (q (w 0x17a416e87a30752 0x54096838f009e 0x170a014c07301c2 0x79a096c4af073e) (w 0xa601480e501c2 0x12041ce802f0ea9 0xe3c02785e90f46 0x1cc00a80db0052))) (q (q (w 0xbe1ac87528053 0xc29b82550cf5 0x131429b85ab03fa 0x492014c02901b6) (w 0x4fc1a0404f829a 0x49609e834080e7 0x19a02fc05f0681 0x56c1a04067829a)) (q (w 0x4fe0af8340827b 0xd020adc1610681 0x1641a0411f823e 0x14e029834080b3) (w 0xd02032c0650681 0x18ac1a0415f82e6 0x59e1b7834082c3 0xd020b9c6490681))))))))) (q (q (q (q (q (q (q (q (w 0xac41a04183887a 0x86e26b834083fb 0xd02119c69b0681 0x1f7c1a0415d82ba) (w 0xac615c83408553 0xd0215cc6350681 0x193c1a041398272 0xc462fd834085ff)) (q (w 0xd02189c6a30681 0x1aa41a043278f0a 0xd663188340869b 0xd021adc6950681) (w 0x17941a0435d8e8e 0xd8e312834086bf 0xd021b2c61f0681 0x12c1a0436787aa))) (q (q (w 0x67e0cf83408097 0xd021b4c6990681 0x53405c40f781ee 0xae01583408173) (w 0xd0208bc1170681 0x5fc1a04037806e 0xb7e16f834082ff 0xd020acc1590681)) (q (w 0x8c1a04027804e 0x3ce07983408047 0x87a1b6c45d0681 0x88c1a0421f829a) (w 0x34606883408447 0xd02172c2e50681 0x5343fd41238246 0x6ee0dd8340829b)))) (q (q (q (w 0xd02097c12f0681 0x15c1a04225844a 0xdbe268834080af 0xd02012c0250681) (w 0x3c07c41038206 0xc142cb40f98012 0xacc09843058b52 0xa400a850f0006)) (q (w 0x1ec09581f08683 0x3842498341024e 0x12d428e851b066a 0x994014801501b6) (w 0x12d428e851b066a 0xa4072846f01b6 0x132200ac0e9002a 0x407f402983ea))) (q (q (w 0x36e3bc85c28003 0x1062070c1c906c1 0x9a4204840b07d2 0x9a411682370942) (w 0x207404582ea81cb 0x14dc0d681f1092a 0x35c12c84ce81d3 0x16ac2d082cb0196)) (q (w 0x12e406b82be81ff 0x3fe07f8540824f 0x70c0e480e50569 0x396119854b0ef2) (w 0x23a095c81d08b5 0xb4c295422d8392 0x27c10d4233802a 0xb7c03281fd022e))))) (q (q (q (q (w 0x804120409f849e 0x30406b84970862 0x15342a582fd033a 0x30603281ad0aaa) (w 0x7f62cb831b0b3d 0xa8412c81d30999 0x6b40f881fd0596 0x131412a843483a7)) (q (w 0x1de407f41d383a6 0x3040e980d7028a 0x6b4164823303e2 0x62c04f40c1802a) (w 0xcfc2a3409f8182 0x4c410a40c18aa2 0xb3a0e9c2c9013e 0x74c18481cb0ef2))) (q (q (w 0xb2404f82150182 0x814167409f802a 0x18c11081d90612 0x62c01a821501ba) (w 0x1252031c09f0592 0x1502060c0d7055e 0x7c406084b70406 0x6b4295853f00c6)) (q (w 0x10c405f40c1802a 0x155407180bf892e 0x84a0e9c1ad03e2 0x2ec21a41fd8396) (w 0x22404582b90916 0x1322044c0e30362 0x7f41dc850d0126 0x374044830903b2)))) (q (q (q (w 0x38c34940898262 0xb2406081d30112 0x18c0f8809f002a 0x35c0e64063835a) (w 0x12da044c5370592 0xf9404481090f96 0x14dc29f852b0a82 0x840f84089802a)) (q (w 0x860d680270aae 0x6b401080d70289 0x7842ab40218aaa 0x15542a680210972) (w 0x292010c089002a 0x79c08b824f05be 0x3641a380d70f12 0xba406b812c8117))) (q (q (w 0x6b404581f10396 0x8404480150136 0x36c06b86928117 0x4e404a80ce8127) (w 0xa9c2c283bf018e 0x61c14d82a3053e 0x1de434980df090e 0x16a404985c3100a)) (q (w 0x84098808b0b66 0x18c1e082c90112 0x30a031c0dd0043 0x14ac03480630212) (w 0x18e0d680150a7e 0x2261a885f50b41 0x152a045c1ad017d 0x24e25c8557040a)))))) (q (q (q (q (q (w 0x18c06e810900fa 0x85a03ec0150042 0x155426681ad040e 0x5403180dd00fa) (w 0x83c29d40218042 0x54010853f0a56 0xb24177855080c7 0x1f603180150042)) (q (w 0x72c04081510165 0x1f403180818042 0x18e01082c9069e 0xc432e832d04e5) (w 0x542aa80210a9a 0x1554071808a8063 0x3432e803503e2 0x8400a81ad0062))) (q (q (w 0x1f60d680b48063 0x14c419582c30a81 0x5429f80690a6e 0x6b400a809080d3) (w 0x1d0c2cf408b877a 0xef42c2807b05f6 0x10fc0b282868123 0x25407a8262812b)) (q (w 0x2440f88779038a 0x13ac2d985a90b86 0xb240d680690102 0x8403e83bd0062) (w 0x206071849480d3 0xd40f885410332 0x1f41de81ad0a62 0x19ea048c0690042)))) (q (q (q (w 0x54044810902da 0xd415b81f10242 0x840d680910116 0x1a403e803100c6) (w 0x12b407584cc80c7 0x167c2e180e103ea 0x16140ca803503e2 0xef403480630a7e)) (q (w 0x840d6803100fa 0x23408a80aa8063 0x840a6803080c7 0x2010c003035a) (w 0x18c0d784f3026e 0x63bc81c7038a 0xc608c829303d1 0x5429582c50a95))) (q (q (w 0x10241c9817c80c7 0xc43f581e50816 0xb2c13b849504d2 0x14dc29a817503e2) (w 0xc601081ad0a5e 0x15e0ba822b00ad 0xb7c025837f075d 0x12e039831304ea)) (q (w 0x8bc11580f9075d 0x2a41a482f880d3 0x37c14b824506fa 0xd8c0c8807101b2) (w 0xeb41ae806502b6 0x8402b81f10752 0x16aa02bc015035a 0x5040ae407d8196))))) (q (q (q (q (w 0xb1c06c80710212 0x58403280c70496 0x15c0188195002a 0x15e13e82508063) (w 0xaac0ac803706b1 0x1e1c185810d0cc6 0xa3c3f840378486 0x7c4070803d01ae)) (q (w 0x2ec09a8023006e 0x7ec0fa867b035e 0xa04167862704ba 0x15c0ca800d03b2) (w 0x1a401081ad002a 0x14da018c031076e 0xbec1354037893e 0x1c610c854a80d3))) (q (q (w 0xeba044c1270a99 0xdfc0ad408b8282 0x2240fd808b0756 0xdb400b807103ea) (w 0x9ec0f8804b01fe 0x6540328161067a 0x840d68015006e 0xdbc0c18235047e)) (q (w 0xca2018c03104e2 0x8b401e404b87ea 0x9740fd828b01be 0x9c0068281059e) (w 0x226313822080e3 0x38401e80d705ad 0x12c00682cf03ea 0x65403881f10112)))) (q (q (q (w 0xfd40d6801500ae 0x32018c031007b 0x202bc53b0776 0x60fd819507ea) (w 0x7c419e80610689 0x5c2de859b0002 0xeec27285ad0aa2 0x6b400a8057001a)) (q (w 0xeec01c40578042 0x18602b82ec8073 0x184018407187ea 0x7a4141403187ea) (w 0xb6407482690fb6 0x84018831705ba 0x112407a83f680c3 0x3fc072800d077e))) (q (q (w 0xa141e0801500c2 0xb740f8831705b2 0x360d680310042 0x1c2c171806d0199) (w 0x434015873f0446 0x9e418b81db0486 0x1b411f82c080db 0x4cc08481f7071e)) (q (w 0x8a036c0150666 0x1b4305835f0756 0x14dc19981330212 0x8e00a852b0a82) (w 0x116c06f82fb0445 0x150429a802301d2 0x3401080310a6e 0x1b619984168047))))))) (q (q (q (q (q (q (w 0xe7417d802b0ce1 0x9c2a5817908b6 0x292044c54d0aae 0xe9411182f506b6) (w 0x5fc0a4402b8056 0xc5c01582fb0486 0xb140bc402b8b56 0x1684015808b83e2)) (q (w 0xc40068023035a 0x1a4111402b8042 0x10da034c0d906a6 0x185403481f101c2) (w 0x1a60d6841700da 0x23606f83150445 0x7ec046822d0945 0xac03485970116))) (q (q (w 0x6b400a80230112 0x3600680210062 0x1f6c0f481e5000d 0x152a011c31704d2) (w 0x2015c54d057e 0x38425084a5091a 0x7c4011807d0056 0x5416e82d900c2)) (q (w 0x840188317035a 0xe9417a4001801a 0xa42011c315012e 0xae000800d07ea) (w 0x105a030c65d0441 0x8841de857d02a6 0x40158061015e 0xc41fa8021002a)))) (q (q (q (w 0x540134001801a 0x7c40fa8126801b 0x155c2a58195001a 0x6b400a852b0a9a) (w 0xdc0af8362801b 0xcf2013c001024a 0xd8a015c02100ca 0xac0f880ff0eda)) (q (w 0x6b4092800d004e 0x14da006c0570002 0x34317829b037e 0x1682013c0010042) (w 0x9c0318287058a 0xb74108816303e2 0x6b400683b50c8a 0xf2006c0010042))) (q (q (w 0x7aa013c00d00e2 0x1b8c0cd820d016e 0x18bc32281850476 0x540068027071e) (w 0x4140858021035a 0x72404040018002 0x42404780150a56 0x400a852b01ba)) (q (w 0x9e1588488801b 0x9a015c02d0aad 0x20c0b1816f069a 0x7d424540278b7a) (w 0x9c07080e30942 0x19406e81090056 0x7c400a800d032a 0x6b4010800105b6))))) (q (q (q (q (w 0xae230853a804f 0x2b2016c0390aa1 0x65406e802d08c2 0xfd400a8027001a) (w 0x8400082db03e2 0xc5c00c400d835a 0x4010800d0033 0x341fa8214801b)) (q (w 0xa40ca8354804f 0x12c05982cf01ba 0x340008027032a 0x38c3c582ac801b) (w 0x6b400a852b032a 0x1b8c0c083e307ea 0x841c783170532 0x982013c001001a))) (q (q (w 0x1f6c0e1802701ba 0x3418b838f0532 0xc0108001002a 0x14a43fb851a8003) (w 0x149c0bd807b03e2 0x4ba006c0010a3a 0x194006802186ce 0x52c18c40278006)) (q (w 0x14740bd807b0a36 0x54288850f0a46 0x75411240298002 0xbfc09f80730286) (w 0x1dc08f865f0376 0x9e01380650052 0xa60ba823900b9 0x19da013c0270005)))) (q (q (q (w 0x146c294802d817a 0x143c01a80510006 0x9c06e84b50a2a 0x19401040278002) (w 0xa013c0270043 0x54288802703be 0x32018c0010a1e 0x149c0018529064a)) (q (w 0x5428880270062 0x146a006c0010a1e 0x32013c52900da 0x1184288400d8042) (w 0x860068001002a 0x148c01082b30005 0xcec2a840218002 0xde0108031802a))) (q (q (w 0x16c361829b05e5 0x1422a82750cb6 0x1600682210776 0x1dc00284610b49) (w 0x1601b8021001a 0x142aa84610b75 0x121a002c00d002a 0x1ec02a82fb071a)) (q (w 0xfb423d85a90142 0x8400180051022 0x149c196826c800b 0xe6000851d0002) (w 0xf6196801504e5 0x7b402181a50075 0x2dc0c980f10d7a 0x1fc15d811b089a)))))) (q (q (q (q (q (w 0x94c10e86d90e6e 0x18cc36082d505a2 0x54127807b014e 0x1fb412d84ae8077) (w 0x67430a80d901ae 0xf4196800d0b42 0xc7c06b84c28087 0x10c0fd81e10fee)) (q (w 0xf401d831d00a2 0x128a01ec0050072 0x16ac0fd80d70382 0x5401e854d060a) (w 0xe4002803b063a 0xbc06b806e807b 0x16a427e82cb033a 0x14418e803d0b3e))) (q (q (w 0xc01c80050076 0x81c1748528800b 0x1428780150a22 0xce429d402f8002) (w 0x154400f82088073 0x38c254401f802a 0x7c23085bd0642 0x62c01a80510072)) (q (w 0x7e0178005001a 0x5429580b10185 0x1284102848a805f 0x1c941a44039895e) (w 0x32409083a30b42 0x24c01c81cf0602 0x38c06e8109005e 0xadc094806b00a2)))) (q (q (q (w 0x141428015003e 0x99c33b401f8006 0xc2cf80dd099a 0x1401a85c300a2) (w 0x7c002c5730a7e 0x32002c005059a 0xb6c02883f30056 0xae1ab8528803f)) (q (w 0xbe00681b50a75 0x67435680df0d7d 0x166c2de833306ae 0x9d402d86c3036a) (w 0x1dc018802f01fa 0x54010800d003a 0x740da8016803b 0x44c05c401d801a))) (q (q (w 0xbc402286d9002e 0x29c01482530d82 0x10741f98051049e 0xfc0068015003a) (w 0x7600180050042 0x5428880270009 0x428e80010a1e 0xb7400e4021803a)) (q (w 0x63c3db4027800a 0xccc0138051033a 0x8400a85570a96 0x12013c005003a) (w 0x4ac29a402985ba 0x9ac144402f8a82 0x11f2018c3c11012 0x1b430a80d90696))))) (q (q (q (q (w 0xb640178031082e 0x340138317031e 0x74010802900a2 0xd2c23f4027800a) (w 0x1cc2014c4e3009a 0xa404e85d50f6a 0x14dc2a685ab071e 0x740068015004e)) (q (w 0x76002802100ee 0xb6c02883f3006d 0x72010c005003a 0x7e0108005003e) (w 0x16f42cd802d0991 0x7c010800d08c2 0x7416d805107e6 0xc00e80dd000a))) (q (q (w 0x1400c801c801b 0x6c2884005801a 0x6ca006c001002a 0x660028001052a) (w 0x5c17d82e10049 0x47c36c87a505ea 0x5417380a70356 0x3400c830f000a)) (q (w 0xee40c58024803b 0x340028015003a 0x1dc22a401d8032 0x7e00b811f02ce) (w 0x12d200cc019003a 0x5bc0cb846f01b2 0x14a428d83570442 0x148c14a80010a1e)))) (q (q (q (w 0x7600680050002 0x58c29883570b0d 0x49417d813d05c2 0xb9436c81b705ea) (w 0x34002811f06ca 0x7405380190376 0xb3c2ad81888033 0xfcc110827d0772)) (q (w 0x34002801900a2 0x47c3d24019803a 0x59c22a4021814e 0x7400c801e804b) (w 0x84079826e8033 0xa0411880010a3a 0x143a00cc0050032 0x1444291816b0056))) (q (q (w 0x760008019002a 0x170a00fc1b50031 0x18dc0b5853f06ae 0x6400a801f07da) (w 0x141768018803f 0x54002813a8043 0x9e00a85570a96 0x89c04383db0379)) (q (w 0x29c3d282f106fa 0x14c4152818c8053 0x552015c005002a 0xfac342402d87b6) (w 0x87c015829d005a 0x29c00287e50052 0x6400f802702d6 0xfcc010401f803a)))))))) (q (q (q (q (q (q (w 0x7ba00fc01f00a2 0x3642f9850d0176 0x5c2a886ad0092 0x41c1464021814e) (w 0x9e2c087e50a02 0x9c06c850d03c5 0x29c17882450042 0x14ec00a85510032)) (q (w 0x7400f8005002e 0x143f28230803b 0xa3200ec019003a 0x1f94280847f008e) (w 0x68c262401f8afa 0xbc4122801e8043 0x29c010821f01b2 0x428e80050a6e))) (q (q (w 0x169400a854d02d6 0x1f941188019003a 0x3ea00cc0050032 0x4bc1b2805f00b2) (w 0x6600c8002803b 0xa54110401f81ce 0xaa2010c0050002 0xb9407181ed0756)) (q (w 0x40c0b3822509b6 0x9e08f80150ba2 0x1374152809d03fd 0xee4091816701ba) (w 0x1400a822104fa 0x8400d811f0032 0x7405180248037 0x8408f801b002e)))) (q (q (q (w 0x6200dc00505da 0x7600d85f9004e 0x8600d80150c6d 0xc1f6874b0a7d) (w 0x7600d801d0042 0x6c00e88110005 0x1444198850e803b 0x1c0a010c001002a)) (q (w 0x84053811f0db2 0xfcc02880e701ba 0x8600c801d0036 0x54288832f0a1d) (w 0x19c12f40258002 0x1c0c0d0800b00fe 0x74406e8025014e 0xc343cd8021003e))) (q (q (w 0x1400a83f300a2 0xc00c801d0036 0x14405387028017 0xc00283f30342) (w 0x2c2918017003e 0x64000801b003a 0x3bc0fd85768017 0x1514297856d00f2)) (q (w 0x2c11782290a2a 0x82a005c001002a 0x34408f81bb01ee 0x77c28740178622) (w 0x5c006800b0002 0xf0a00bc00b071e 0x146c24984b50606 0xda408f851d0a4e))))) (q (q (q (q (w 0x402980df01b2 0xff200cc00d0016 0x147428d85290c86 0x95a00dc0010a1e) (w 0xf5c11d87010222 0xe440ee87130742 0x440cf832702e6 0x27417283650db2)) (q (w 0x3dc0b382250202 0x47c03b800b000a 0x4600680190036 0x5428b85f90239) (w 0x6600880050002 0x14ac32e86370371 0x170a00dc005002a 0x167c266801d832e))) (q (q (w 0x6a200fc3ed0a7e 0x1fc415281f3029e 0x7c11083bd0a62 0x4400280150036) (w 0xef417b401b81b2 0x6c29b857d0b52 0xbc200dc011000a 0x29c14f821f057a)) (q (w 0x1fe4406801f02ee 0x1411083ed08f6 0x6600d80190022 0xef429880750b0d) (w 0x1400a80190cba 0x16aa00cc01b0022 0x153423f8169050e 0x4400d80190a6e)))) (q (q (q (w 0x660738011802a 0x75a008c0dd0021 0x167c00884cd003a 0x540ab853f0aaa) (w 0x146c18384b48037 0x89200ec0010a1e 0x540b381090492 0x74006811f00ee)) (q (w 0x27422c401d8022 0x48c08f81ff02ce 0x133429f852703f2 0x40068011003a) (w 0x14c41a18478801b 0x6c006865d077a 0x3600280150032 0x8c12b4011802e))) (q (q (w 0x13c31783870e02 0xe3c00281e9000e 0x5ec3ed873f034e 0x146a00bc00b0002) (w 0xf0400a801701a6 0x3406e851d0022 0x5e000817b0016 0x40bd879b00a1)) (q (w 0x145c1de8017048e 0x5e00880050002 0x51c11d827f0109 0x175401980070c5e) (w 0xe3c126811b01aa 0x29c1b587a5018a 0x1410f800b01b2 0x8ec19186e28033)))))) (q (q (q (w 0x1041ce8755047a 0x35c00c838f01b2 0x3400580dd002a 0x1dc0088005002e) (w 0x9243ed4017802e 0x143c0bd84b503f2 0x2c00080150a22 0x6e00a80f08033)) (q (w 0x76381830d0749 0xcdc2be82990615 0xa942c3857b00da 0x19741de8531097e) (w 0xe3c00280150442 0x2c00680170022 0x43c0c280068023 0x14405385d502e2))) (q (q (w 0x2c1c7801107e6 0x1e00680170032 0x3b4003801d0035 0x441f98051014e) (w 0x5c005800d0032 0x2642b940038006 0xdac028831700f2 0x8a4004822f0016)) (w 0x428a8013001e 0x280030ab6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400306 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1540,(R Z3094 u188 188),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z452 65),(R u98 Z1943 98),Z3911,(R u65 Z452 65)⟩,⟨(R u82 Z901 82),Z2233,Z4025,(R u82 Z901 82)⟩,⟨Z1222,(R (R (R u115 Z2641 115) u119 119) u123 123),Z4110,Z1222⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z3243 63),(R u65 Z128 65)⟩,⟨Z554,Z2021,(R Z3930 u109 109),Z554⟩,⟨(R u115 Z962 115),Z2269,Z4043,(R u115 Z962 115)⟩,⟨(R u82 Z1322 82),(R u117 Z2733 117),(R (R Z4132 u109 109) u126 126),(R u82 Z1322 82)⟩⟩,⟨⟨Z262,(R u98 Z1740 98),Z3495,Z262⟩,⟨Z638,Z2059,Z3950,Z638⟩,⟨(R u18 Z1082 18),Z2370,(R (R Z4064 u93 93) u126 126),(R u18 Z1082 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2859,(R (R Z4166 u121 121) u126 126),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1829 98),Z3854,(R u79 Z344 79)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z2160 98),(R Z3998 u109 109),(R u80 (R u79 Z809 79) 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u80 Z2474 80),(R Z4083 u109 109),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1430,(R (R Z2938 u61 61) u185 185),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z1562 63),(R (R Z3120 u123 123) u128 128),(R u65 Z27 65)⟩,⟨Z512,(R Z1979 u167 167),(R Z3917 u126 126),Z512⟩,⟨(R u82 Z909 82),Z2253,(R Z4031 u121 121),(R u82 Z909 82)⟩,⟨Z1227,(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z4114 u109 109),Z1227⟩⟩,⟨⟨(R Z188 u66 66),(R u98 (R u65 Z1689 65) 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z188 u66 66)⟩,⟨Z558,Z2031,Z3936,Z558⟩,⟨(R u82 Z997 82),(R (R Z2299 u61 61) u173 173),(R Z4049 u126 126),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R u125 (R u117 Z2743 117) 125),Z4139,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1777,Z3633,(R u79 Z328 79)⟩,⟨Z671,Z2064,Z3957,Z671⟩,⟨(R u82 Z1115 82),(R u63 Z2388 63),Z4068,(R u82 Z1115 82)⟩,⟨Z1400,(R Z2884 u184 184),Z1400,Z1400⟩⟩,⟨⟨(R u80 Z384 80),(R u98 Z1841 98),Z3896,(R u80 Z384 80)⟩,⟨(R u80 (R u79 Z813 79) 80),(R Z2191 u171 171),(R Z4012 u121 121),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1190,Z2488,Z4090,Z1190⟩,⟨Z1440,Z3007,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,(R (R Z3200 u61 61) u190 190),(R u65 Z31 65)⟩,⟨Z541,(R (R Z2005 u111 111) u119 119),Z3922,Z541⟩,⟨(R u82 (R Z916 u66 66) 82),Z2257,Z4035,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1234,(R u115 Z2680 115),(R Z4121 u121 121),Z1234⟩⟩,⟨⟨(R u1 Z212 1),(R u34 (R Z1729 u2 2) 34),(R u63 Z3268 63),(R u1 Z212 1)⟩,⟨(R u80 Z598 80),Z2042,Z3942,(R u80 Z598 80)⟩,⟨(R u82 Z1009 82),Z2330,(R Z4053 u93 93),(R u82 Z1009 82)⟩,⟨(R Z1364 u155 155),Z2753,(R Z4148 u121 121),(R Z1364 u155 155)⟩⟩,⟨⟨Z333,Z1790,Z3665,Z333⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2116 u109 109) u121 121),Z3982,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1136,(R u63 Z2399 63),Z4075,Z1136⟩,⟨Z1421,(R Z2908 u119 119),Z1421,Z1421⟩⟩,⟨⟨(R u80 Z399 80),(R u117 Z1881 117),(R Z3902 u93 93),(R u80 Z399 80)⟩,⟨(R u80 Z829 80),Z2211,Z4017,(R u80 Z829 80)⟩,⟨Z1210,(R u98 (R u82 Z2577 82) 98),Z4099,Z1210⟩,⟨(R (R Z1470 u61 61) u157 157),(R u63 Z3025 63),(R (R Z1470 u61 61) u157 157),(R (R Z1470 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u80 Z1646 80),(R u63 Z3235 63),(R u65 Z115 65)⟩,⟨Z546,(R (R Z2010 u111 111) u119 119),Z3926,Z546⟩,⟨(R u115 Z950 115),Z2265,Z4039,(R u115 Z950 115)⟩,⟨(R Z1282 u93 93),Z2691,(R Z4126 u109 109),(R Z1282 u93 93)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),(R u63 Z3273 63),(R u65 Z233 65)⟩,⟨Z615,Z2046,Z3946,Z615⟩,⟨(R Z1046 u53 53),Z2341,(R Z4058 u93 93),(R Z1046 u53 53)⟩,⟨Z1381,(R u63 Z2814 63),(R Z4162 u121 121),Z1381⟩⟩,⟨⟨(R u79 Z340 79),Z1799,Z3767,(R u79 Z340 79)⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z2151 98),Z3991,(R u80 (R u79 Z805 79) 80)⟩,⟨(R Z1176 u95 95),(R (R Z2458 u16 16) u176 176),Z4079,(R Z1176 u95 95)⟩,⟨Z1426,Z2916,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1932 98),Z3906,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2222 u111 111) u123 123),Z4021,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1215,(R u115 Z2623 115),Z4103,Z1215⟩,⟨Z1503,Z3071,Z1503,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1551 u93 93) u126 126),Z3117,(R u65 Z24 65)⟩,⟨Z491,(R u98 Z1948 98),Z3914,Z491⟩,⟨(R u82 Z903 82),Z2242,Z4026,(R u82 Z903 82)⟩,⟨Z1223,(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z4111 u121 121),Z1223⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3244 63),(R u65 Z129 65)⟩,⟨(R u79 Z555 79),Z2026,Z3931,(R u79 Z555 79)⟩,⟨(R u115 Z963 115),Z2271,Z4046,(R u115 Z963 115)⟩,⟨(R u82 Z1323 82),(R u125 (R u117 Z2734 117) 125),Z4134,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R Z1745 u66 66) 98),Z3525,(R Z296 u66 66)⟩,⟨(R u79 Z645 79),Z2060,(R Z3951 u109 109),(R u79 Z645 79)⟩,⟨(R u82 Z1103 82),(R (R Z2376 u109 109) u126 126),Z4065,(R u82 Z1103 82)⟩,⟨Z1394,Z2862,(R Z4167 u126 126),Z1394⟩⟩,⟨⟨Z345,(R u98 Z1836 98),Z3866,Z345⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z2163 98),Z4000,(R u80 (R u79 Z810 79) 80)⟩,⟨Z1182,(R u80 Z2476 80),(R Z4084 u109 109),Z1182⟩,⟨Z1433,Z2965,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z1566 63),(R (R Z3122 u123 123) u128 128),(R u65 Z28 65)⟩,⟨Z522,(R Z1980 u167 167),Z3918,Z522⟩,⟨(R u82 Z910 82),Z2254,Z4032,(R u82 Z910 82)⟩,⟨Z1228,Z2647,Z4115,Z1228⟩⟩,⟨⟨(R Z190 u66 66),(R u98 (R u65 Z1692 65) 98),(R u63 Z3265 63),(R Z190 u66 66)⟩,⟨Z562,Z2039,(R Z3937 u121 121),Z562⟩,⟨(R u82 Z998 82),(R (R Z2300 u61 61) u173 173),(R Z4050 u93 93),(R u82 Z998 82)⟩,⟨Z1337,(R u125 (R u117 Z2744 117) 125),(R Z4140 u126 126),Z1337⟩⟩,⟨⟨Z329,(R u115 Z1778 115),Z3635,Z329⟩,⟨(R (R Z695 u16 16) u142 142),Z2076,(R Z3958 u121 121),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1120 82),(R u63 Z2390 63),(R Z4069 u109 109),(R u82 Z1120 82)⟩,⟨Z1401,Z2901,Z1401,Z1401⟩⟩,⟨⟨(R u80 Z387 80),Z1850,Z3899,(R u80 Z387 80)⟩,⟨(R u80 Z816 80),(R Z2193 u171 171),Z4013,(R u80 Z816 80)⟩,⟨Z1191,(R (R Z2511 u51 51) u53 53),Z4095,Z1191⟩,⟨Z1441,(R (R Z3016 u121 121) u126 126),Z1441,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1629 u16 16) u160 160),(R (R Z3201 u61 61) u190 190),(R u65 Z32 65)⟩,⟨(R u79 Z543 79),(R Z2006 u111 111),Z3923,(R u79 Z543 79)⟩,⟨Z917,Z2258,Z4036,Z917⟩,⟨Z1235,(R u115 Z2681 115),Z4122,Z1235⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1730 98),(R u63 Z3270 63),(R u65 Z221 65)⟩,⟨(R u80 Z608 80),Z2043,Z3943,(R u80 Z608 80)⟩,⟨(R u82 Z1011 82),Z2332,(R Z4054 u93 93),(R u82 Z1011 82)⟩,⟨(R Z1366 u155 155),(R u117 Z2782 117),Z4149,(R Z1366 u155 155)⟩⟩,⟨⟨(R u79 Z334 79),(R u115 Z1791 115),Z3670,(R u79 Z334 79)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2117,Z3984,(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1154 u151 151),Z2435,(R Z4076 u121 121),(R Z1154 u151 151)⟩,⟨Z1423,(R (R Z2909 u119 119) u128 128),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z437 65),Z1882,Z3903,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2217 u111 111) u123 123),(R Z4018 u93 93),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1211,(R u98 (R u82 Z2583 82) 98),Z4100,Z1211⟩,⟨(R (R Z1471 u61 61) u157 157),(R u63 Z3030 63),(R (R Z1471 u61 61) u157 157),(R (R Z1471 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u80 Z1649 80),(R u63 Z3236 63),(R u65 Z125 65)⟩,⟨Z548,Z2011,Z3927,Z548⟩,⟨(R u115 Z952 115),Z2266,(R Z4040 u109 109),(R u115 Z952 115)⟩,⟨(R (R Z1286 u93 93) u121 121),Z2699,(R Z4129 u109 109),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),(R u63 Z3274 63),(R u65 Z237 65)⟩,⟨Z618,Z2047,Z3947,Z618⟩,⟨Z1052,Z2343,(R Z4061 u93 93),Z1052⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2815 63),Z4163,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1826 98),Z3769,(R u79 Z341 79)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z2152 98),Z3992,(R u80 (R u79 Z806 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2459 u16 16) u176 176),Z4080,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1427,(R (R Z2933 u61 61) u185 185),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1936 98),Z3907,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2223,Z4022,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1216,(R u115 Z2624 115),(R Z4104 u109 109),Z1216⟩,⟨Z1504,Z3074,Z1504,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z1557 63),(R (R Z3118 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R Z509 u66 66),Z1958,(R Z3915 u121 121),(R Z509 u66 66)⟩,⟨(R u82 Z906 82),Z2250,Z4027,(R u82 Z906 82)⟩,⟨Z1224,(R (R u115 Z2643 115) u119 119),Z4112,Z1224⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z3245 63),(R u65 Z130 65)⟩,⟨(R u79 Z556 79),Z2028,Z3932,(R u79 Z556 79)⟩,⟨Z964,Z2275,(R Z4047 u121 121),Z964⟩,⟨(R u82 Z1325 82),(R u125 (R u117 Z2735 117) 125),Z4137,(R u82 Z1325 82)⟩⟩,⟨⟨Z300,Z1746,Z3613,Z300⟩,⟨(R u79 Z646 79),Z2062,Z3952,(R u79 Z646 79)⟩,⟨(R u82 Z1107 82),(R (R Z2380 u109 109) u126 126),Z4066,(R u82 Z1107 82)⟩,⟨Z1395,Z2863,Z1395,Z1395⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1837 98),Z3868,(R u79 Z346 79)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2166,Z4009,(R u80 (R u79 Z811 79) 80)⟩,⟨Z1184,(R u80 Z2479 80),Z4085,Z1184⟩,⟨Z1436,Z2966,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z1568 63),(R (R Z3198 u61 61) u190 190),(R u65 Z29 65)⟩,⟨Z532,(R Z1983 u167 167),Z3920,Z532⟩,⟨(R u82 Z912 82),Z2255,(R Z4033 u126 126),(R u82 Z912 82)⟩,⟨Z1229,(R Z2670 u51 51),Z4117,Z1229⟩⟩,⟨⟨(R Z193 u66 66),(R u98 (R u65 Z1694 65) 98),(R u63 Z3266 63),(R Z193 u66 66)⟩,⟨Z565,Z2040,Z3938,Z565⟩,⟨(R u82 Z1000 82),(R (R Z2302 u61 61) u173 173),(R Z4051 u93 93),(R u82 Z1000 82)⟩,⟨Z1341,(R u125 (R u117 Z2746 117) 125),Z4145,Z1341⟩⟩,⟨⟨Z330,(R u115 Z1780 115),Z3642,Z330⟩,⟨Z722,Z2094,Z3959,Z722⟩,⟨Z1129,(R u63 Z2394 63),Z4070,Z1129⟩,⟨Z1404,(R (R Z2906 u119 119) u128 128),Z1404,Z1404⟩⟩,⟨⟨(R u80 Z394 80),Z1852,Z3900,(R u80 Z394 80)⟩,⟨(R u80 Z819 80),(R Z2195 u171 171),Z4014,(R u80 Z819 80)⟩,⟨Z1192,(R u34 (R u18 Z2551 18) 34),Z4096,Z1192⟩,⟨Z1446,(R u63 Z3019 63),Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1630 u16 16) u160 160),(R u63 Z3233 63),(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z544 79),(R (R Z2008 u111 111) u119 119),(R Z3924 u93 93),(R u79 Z544 79)⟩,⟨Z934,Z2259,Z4037,Z934⟩,⟨Z1248,(R u115 Z2682 115),(R Z4123 u126 126),Z1248⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1731 98),(R u63 Z3271 63),(R u65 Z231 65)⟩,⟨(R u80 Z609 80),Z2044,Z3944,(R u80 Z609 80)⟩,⟨Z1023,Z2333,(R (R Z4055 u93 93) u109 109),Z1023⟩,⟨(R Z1367 u155 155),(R u117 Z2783 117),Z4150,(R Z1367 u155 155)⟩⟩,⟨⟨(R u79 Z335 79),(R u115 Z1792 115),Z3756,(R u79 Z335 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2145 98),(R Z3986 u93 93),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1161,Z2446,Z4077,Z1161⟩,⟨Z1424,(R (R Z2910 u119 119) u128 128),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z440 65),(R u117 Z1894 117),Z3904,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2219 u111 111) u123 123),Z4019,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1212,(R u98 (R u82 Z2586 82) 98),(R Z4101 u126 126),Z1212⟩,⟨(R (R Z1473 u61 61) u157 157),(R u63 Z3031 63),(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1654 u95 95) u128 128),(R u63 Z3241 63),(R u65 Z126 65)⟩,⟨(R u79 Z550 79),Z2019,Z3928,(R u79 Z550 79)⟩,⟨Z960,Z2267,Z4041,Z960⟩,⟨(R u82 Z1316 82),(R u125 (R u117 Z2731 117) 125),(R (R Z4130 u109 109) u121 121),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1737 98),Z3325,(R u65 Z238 65)⟩,⟨Z628,Z2051,Z3948,Z628⟩,⟨(R u117 Z1053 117),Z2345,(R (R Z4062 u93 93) u121 121),(R u117 Z1053 117)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2826 63),(R Z4164 u126 126),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z342,(R u98 Z1827 98),Z3794,Z342⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z2154 98),Z3994,(R u80 (R u79 Z807 79) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2460 u16 16) u176 176),Z4081,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1428,(R (R Z2934 u61 61) u185 185),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1937 98),(R Z3908 u109 109),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2229,Z4023,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1217,(R u115 Z2630 115),Z4105,Z1217⟩,⟨Z1510,Z3075,Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z1560 63),(R (R Z3119 u123 123) u128 128),(R u65 Z26 65)⟩,⟨(R Z510 u66 66),Z1961,Z3916,(R Z510 u66 66)⟩,⟨(R u82 Z907 82),Z2252,Z4030,(R u82 Z907 82)⟩,⟨Z1226,(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z4113 u126 126),Z1226⟩⟩,⟨⟨Z139,(R u34 (R u1 Z1669 1) 34),(R u63 Z3246 63),Z139⟩,⟨(R u79 Z557 79),Z2029,Z3933,(R u79 Z557 79)⟩,⟨(R u18 Z985 18),(R (R Z2297 u61 61) u173 173),Z4048,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),(R u117 Z2736 117),(R Z4138 u121 121),(R u82 Z1329 82)⟩⟩,⟨⟨Z310,(R Z1769 u51 51),Z3632,Z310⟩,⟨(R (R Z669 u93 93) u109 109),Z2063,Z3954,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1113 82),(R u63 Z2385 63),Z4067,(R u82 Z1113 82)⟩,⟨Z1399,Z2869,Z1399,Z1399⟩⟩,⟨⟨Z349,(R u98 Z1839 98),Z3895,Z349⟩,⟨(R u80 (R u79 Z812 79) 80),Z2170,Z4010,(R u80 (R u79 Z812 79) 80)⟩,⟨Z1187,(R (R Z2482 u111 111) u128 128),Z4086,Z1187⟩,⟨Z1438,Z2971,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z1571 63),(R (R Z3199 u61 61) u190 190),(R u65 Z30 65)⟩,⟨(R u79 Z539 79),Z1985,Z3921,(R u79 Z539 79)⟩,⟨(R u82 Z914 82),Z2256,(R Z4034 u93 93),(R u82 Z914 82)⟩,⟨Z1231,(R u115 Z2678 115),Z4120,Z1231⟩⟩,⟨⟨(R u1 Z200 1),(R u98 (R u65 Z1695 65) 98),(R u63 Z3267 63),(R u1 Z200 1)⟩,⟨(R u80 Z597 80),Z2041,(R Z3939 u126 126),(R u80 Z597 80)⟩,⟨(R u82 Z1007 82),Z2329,(R Z4052 u93 93),(R u82 Z1007 82)⟩,⟨(R Z1363 u155 155),(R (R u117 Z2749 117) u119 119),Z4146,(R Z1363 u155 155)⟩⟩,⟨⟨(R u79 Z331 79),(R u115 Z1789 115),Z3663,(R u79 Z331 79)⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z2115 u109 109) u121 121),(R Z3960 u126 126),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1133,(R u63 Z2396 63),Z4072,Z1133⟩,⟨Z1413,(R (R Z2907 u119 119) u128 128),Z1413,Z1413⟩⟩,⟨⟨(R u80 Z396 80),(R Z1875 u53 53),Z3901,(R u80 Z396 80)⟩,⟨(R u80 Z823 80),Z2205,(R Z4016 u126 126),(R u80 Z823 80)⟩,⟨Z1202,(R u34 (R u18 Z2557 18) 34),(R Z4098 u121 121),Z1202⟩,⟨(R (R Z1469 u61 61) u157 157),(R u63 Z3024 63),(R (R Z1469 u61 61) u157 157),(R (R Z1469 u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1631 u16 16) u160 160),(R u63 Z3234 63),(R u1 Z103 1)⟩,⟨(R u79 Z545 79),(R (R Z2009 u111 111) u119 119),Z3925,(R u79 Z545 79)⟩,⟨Z948,Z2261,Z4038,Z948⟩,⟨Z1264,Z2690,(R Z4124 u109 109),Z1264⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1732 98),(R u63 Z3272 63),(R u65 Z232 65)⟩,⟨(R u80 Z610 80),Z2045,(R Z3945 u93 93),(R u80 Z610 80)⟩,⟨Z1025,Z2339,(R Z4056 u93 93),Z1025⟩,⟨Z1370,(R Z2805 u126 126),(R Z4152 u126 126),Z1370⟩⟩,⟨⟨Z336,Z1794,Z3765,Z336⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z2148 98),Z3988,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1167,(R Z2456 u176 176),(R Z4078 u126 126),Z1167⟩,⟨Z1425,(R Z2911 u128 128),Z1425,Z1425⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1906 34),Z3905,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2221 u111 111) u123 123),Z4020,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1213,(R u98 (R u82 Z2587 82) 98),(R Z4102 u126 126),Z1213⟩,⟨Z1500,(R u63 Z3037 63),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1659,(R u63 Z3242 63),(R u65 Z127 65)⟩,⟨(R u79 Z551 79),Z2020,Z3929,(R u79 Z551 79)⟩,⟨(R u115 Z961 115),Z2268,Z4042,(R u115 Z961 115)⟩,⟨(R u82 Z1319 82),(R u117 Z2732 117),(R Z4131 u109 109),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1739 98),Z3488,(R u65 Z239 65)⟩,⟨Z637,Z2054,Z3949,Z637⟩,⟨(R u117 Z1065 117),Z2368,(R Z4063 u93 93),(R u117 Z1065 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2829 u51 51) u53 53),(R Z4165 u121 121),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1828 98),Z3820,(R u79 Z343 79)⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z2157 98),Z3996,(R u80 (R u79 Z808 79) 80)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2472,Z4082,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1429,(R (R Z2935 u61 61) u185 185),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1942 98),Z3909,(R u65 Z450 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2230,(R Z4024 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1218,(R u115 Z2636 115),Z4107,Z1218⟩,⟨Z1516,(R Z3092 u188 188),Z1516,Z1516⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
