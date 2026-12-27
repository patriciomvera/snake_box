import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8855234388183685070992) (lf 2007157) (lf 9518817198302440800262)) (node (lf 97316511015049) (lf 1532079) (lf 10469425180) (lf 97316511015049)) (node (lf 50029859676187) (lf 1712209) (lf 14362280022) (lf 50029859676187)) (node (lf 98967590600866) (lf 121510263619740) (lf 98967590600866) (lf 98967590600866))) (node (node (lf 13356032135) (lf 16443187381) (lf 843831) (lf 13356032135)) (node (lf 12013723795) (lf 1745101) (lf 10604183582) (lf 12013723795)) (node (lf 121506572181645) (lf 1728595) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637749897) (lf 127558852821158) (lf 15637749897) (lf 15637749897))) (node (node (lf 13624500363) (lf 101716906541208) (lf 3178789) (lf 13624500363)) (node (lf 47830836387863) (lf 14564335817) (lf 12885426230) (lf 47830836387863)) (node (lf 1318945) (lf 14832803989) (lf 1318945) (lf 1318945)) (node (lf 8707709976289488486540) (lf 129758144512170) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 113809185431691) (lf 103916399665309) (lf 9664118800) (lf 113809185431691)) (node (lf 119307280507029) (lf 14832738507) (lf 138550948364346) (lf 119307280507029)) (node (lf 106113677893785) (lf 119311441764505) (lf 106113677893785) (lf 106113677893785)) (node (lf 62126769446929) (lf 62129655382064) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 134706483601589) (lf 1204363)) (node (lf 114910844559497) (lf 1581121) (lf 10469720092) (lf 114910844559497)) (node (lf 87421711769739) (lf 7583965201) (lf 16912449626) (lf 87421711769739)) (node (lf 127004935774343) (lf 6174736464) (lf 127004935774343) (lf 127004935774343))) (node (node (lf 110511187435657) (lf 9002857885867424759956) (lf 66528305946681) (lf 110511187435657)) (node (lf 7748434236364146507923) (lf 127007486189767) (lf 12886237248) (lf 7748434236364146507923)) (node (lf 8117414157133615939732) (lf 133055269994707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58827831861259) (lf 132506789404873) (lf 58827831861259) (lf 58827831861259))) (node (node (lf 112710479093899) (lf 32989308665882) (lf 3162419) (lf 112710479093899)) (node (lf 118207768879251) (lf 14564270217) (lf 737334) (lf 118207768879251)) (node (lf 35736342749201) (lf 119311441649815) (lf 35736342749201) (lf 35736342749201)) (node (lf 26391433494542) (lf 68727060930667) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 113811198713999) (lf 139100906021021) (lf 126453501706256) (lf 113811198713999)) (node (lf 101715094446217) (lf 15906513101) (lf 131954281152576) (lf 101715094446217)) (node (lf 417827) (lf 50583642456138) (lf 417827) (lf 417827)) (node (lf 132503030849705) (lf 132506789224625) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 10134560903) (lf 1089973376486105250) (lf 138554908508340) (lf 10134560903)) (node (lf 7674638247921714299016) (lf 12953559217) (lf 10940039198) (lf 7674638247921714299016)) (node (lf 837756402579759242) (lf 114912858284177) (lf 138553901154406) (lf 837756402579759242)) (node (lf 11879653543) (lf 50583441113120) (lf 11879653543) (lf 11879653543))) (node (node (lf 10403029131) (lf 35737953558553) (lf 139104664395965) (lf 10403029131)) (node (lf 99516339658901) (lf 118211393151111) (lf 983075) (lf 99516339658901)) (node (lf 17594266632214) (lf 14564368595) (lf 17594266632214) (lf 17594266632214)) (node (lf 129205167022219) (lf 128108541313192) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 3342675) (lf 918828891648401546)) (node (lf 118208171532435) (lf 129206509478091) (lf 16107044918) (lf 118208171532435)) (node (lf 4362346525) (lf 972895731106496662) (lf 4362346525) (lf 4362346525)) (node (lf 1450033) (lf 139104127639757) (lf 1450033) (lf 1450033))) (node (node (lf 6420178585566483398790) (lf 139101174472877) (lf 138548129792016) (lf 6420178585566483398790)) (node (lf 6789122479188201341064) (lf 1695823) (lf 983107) (lf 6789122479188201341064)) (node (lf 1859747) (lf 1810525) (lf 1859747) (lf 1859747)) (node (lf 132504104607917) (lf 132506722107568) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 991287) (lf 11208351879)) (node (lf 3422740499) (lf 680003) (lf 10603937822) (lf 3422740499)) (node (lf 86322065875085) (lf 941365585509941392) (lf 16107110512) (lf 86322065875085)) (node (lf 12416589993) (lf 133056612294818) (lf 12416589993) (lf 12416589993))) (node (node (lf 11476787339) (lf 94300641405253634983526424) (lf 139104060407996) (lf 11476787339)) (node (lf 954862087519248530) (lf 14027399367) (lf 105564793733166) (lf 954862087519248530)) (node (lf 10671579287) (lf 14832836821) (lf 10671579287) (lf 10671579287)) (node (lf 12685025453) (lf 59380809154602) (lf 12685025453) (lf 12685025453))) (node (node (lf 43433863553039) (lf 68723570860061) (lf 83572547584016) (lf 43433863553039)) (node (lf 963857191810515078) (lf 113263389532298) (lf 105565599039546) (lf 963857191810515078)) (node (lf 88521357631641) (lf 8120901719) (lf 88521357631641) (lf 88521357631641)) (node (lf 62126769446959) (lf 132507057627309) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 7600842271574514024582) (lf 9298023808194401697964) (lf 113259898847256) (lf 7600842271574514024582)) (node (lf 7969822190145161576584) (lf 936862535504150670) (lf 131955220676686) (lf 7969822190145161576584)) (node (lf 1482915) (lf 8389369885) (lf 1482915) (lf 1482915)) (node (lf 132503030800529) (lf 134156727894226) (lf 132503030800529) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 68727597867123) (lf 1138823)) (node (lf 114910844559503) (lf 1532063) (lf 102265050841116) (lf 114910844559503)) (node (lf 50031738724379) (lf 5436465225) (lf 15704342618) (lf 50031738724379)) (node (lf 1368103) (lf 138553297895580) (lf 1368103) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 12685058197) (lf 712759) (lf 7305658333200028598407)) (node (lf 14161207443) (lf 14228750536) (lf 442403) (lf 14161207443)) (node (lf 121508719730837) (lf 102158438002440724053245970) (lf 121508719730837) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 127558852591782) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 3195173) (lf 7453250302387237781643)) (node (lf 30238650327059) (lf 15638077641) (lf 548918) (lf 30238650327059)) (node (lf 2214846493) (lf 16443416725) (lf 2214846493) (lf 2214846493)) (node (lf 1433647) (lf 129758144315562) (lf 1433647) (lf 1433647))) (node (node (lf 87420906365063) (lf 139100906021045) (lf 105562780467216) (lf 87420906365063)) (node (lf 101715094462601) (lf 15906480331) (lf 113262583201856) (lf 101715094462601)) (node (lf 106113677893777) (lf 119311441666201) (lf 106113677893777) (lf 106113677893777)) (node (lf 106114751783085) (lf 62129386946608) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 1335435) (lf 133602810945683) (lf 139104664330421) (lf 1335435)) (node (lf 114910844690577) (lf 35738154893344) (lf 131951865233436) (lf 114910844690577)) (node (lf 102814874558611) (lf 132505178595533) (lf 16107044965) (lf 102814874558611)) (node (lf 127005338427527) (lf 6174736416) (lf 127005338427527) (lf 127005338427527))) (node (node (lf 900812294115631238) (lf 3825655847) (lf 68727262117948) (lf 900812294115631238)) (node (lf 1220629) (lf 127008023060679) (lf 1335386) (lf 1220629)) (node (lf 8117414157133615939724) (lf 117661972979858) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 132506789404841) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 32989308600346) (lf 3211577) (lf 95118293082253)) (node (lf 87421443301511) (lf 15638012041) (lf 827446) (lf 87421443301511)) (node (lf 2214846481) (lf 118211661586583) (lf 2214846481) (lf 2214846481)) (node (lf 11879702695) (lf 139104396091627) (lf 11879702695) (lf 11879702695))) (node (node (lf 113810124955787) (lf 106115557138589) (lf 128652524994576) (lf 113810124955787)) (node (lf 119307280490633) (lf 14027432077) (lf 12885884992) (lf 119307280490633)) (node (lf 1368227) (lf 50583642456090) (lf 1368227) (lf 1368227)) (node (lf 132504104607919) (lf 132506990739664) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 11208302727) (lf 1089973376418857106) (lf 991347) (lf 11208302727)) (node (lf 7674638256168252850316) (lf 12953526449) (lf 10603642910) (lf 7674638256168252850316)) (node (lf 837755303000948874) (lf 132505178595473) (lf 131957099724906) (lf 837755303000948874)) (node (lf 12416524455) (lf 1859683) (lf 12416524455) (lf 12416524455))) (node (node (lf 11476770955) (lf 66524816023607) (lf 139104597410012) (lf 11476770955)) (node (lf 117108525703317) (lf 127007486173319) (lf 1335416) (lf 117108525703317)) (node (lf 17594266632206) (lf 14832804051) (lf 17594266632206) (lf 17594266632206)) (node (lf 6862972516324592599178) (lf 131957033337000) (lf 6862972516324592599178) (lf 6862972516324592599178))) (node (node (lf 1171471) (lf 1548349) (lf 3318163) (lf 1171471)) (node (lf 118208171532423) (lf 113813212455051) (lf 16241279030) (lf 118208171532423)) (node (lf 2214797329) (lf 118761685827734) (lf 2214797329) (lf 2214797329)) (node (lf 35737416622125) (lf 139104127639725) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 7600842263877932630150) (lf 139101174472861) (lf 86871619387416) (lf 7600842263877932630150)) (node (lf 7969714099905612644488) (lf 43985767317574) (lf 13825163342) (lf 7969714099905612644488)) (node (lf 10773348927599370633250) (lf 6241869909) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132503030833297) (lf 1990771) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 13355835527) (lf 16443154611) (lf 942183) (lf 13355835527)) (node (lf 10403094675) (lf 11953940565911115726914) (lf 126454441230366) (lf 10403094675)) (node (lf 103914386186389) (lf 1080978823360118928) (lf 138554572243056) (lf 103914386186389)) (node (lf 11879653513) (lf 128108608643271) (lf 11879653513) (lf 11879653513))) (node (node (lf 13624270987) (lf 106115288703129) (lf 3293443) (lf 13624270987)) (node (lf 1237015) (lf 14564270279) (lf 131953073193006) (lf 1237015)) (node (lf 10671579279) (lf 16443449557) (lf 10671579279) (lf 10671579279)) (node (lf 15906250925) (lf 58830449360938) (lf 15906250925) (lf 15906250925))) (node (node (lf 43432789794827) (lf 35738221977629) (lf 86871082516496) (lf 43432789794827)) (node (lf 88520954929301) (lf 128656552321162) (lf 113262180548666) (lf 88520954929301)) (node (lf 88521357631633) (lf 8120901717) (lf 88521357631633) (lf 88521357631633)) (node (lf 62125695688721) (lf 1080994218401956012) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 79724190736521) (lf 1581243) (lf 10201284632) (lf 79724190736521)) (node (lf 7969822190145161560200) (lf 114363102478478) (lf 13825409102) (lf 7969822190145161560200)) (node (lf 1417385) (lf 139103053717661) (lf 1417385) (lf 1417385)) (node (lf 132504104607889) (lf 134156727894194) (lf 132504104607889) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 139104664576213) (lf 1204359)) (node (lf 97316510998665) (lf 1433759) (lf 105563585773596) (lf 97316510998665)) (node (lf 50031738740763) (lf 7583965263) (lf 16107044954) (lf 50031738740763)) (node (lf 56628540203047) (lf 138553297830044) (lf 56628540203047) (lf 56628540203047))) (node (node (lf 84122371432583) (lf 16443220149) (lf 8121131065) (lf 84122371432583)) (node (lf 12013756563) (lf 1630279) (lf 1335350) (lf 12013756563)) (node (lf 6936696433977169445004) (lf 133605092925651) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1400875) (lf 127008761233574) (lf 1400875) (lf 1400875))) (node (node (lf 86321394720907) (lf 33539064422427) (lf 3309861) (lf 86321394720907)) (node (lf 30238650327047) (lf 14027399305) (lf 13825065014) (lf 30238650327047)) (node (lf 35736342749209) (lf 9003002018649834406036) (lf 35736342749209) (lf 35736342749209)) (node (lf 26391433527334) (lf 129207784521898) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 113809185431687) (lf 103916399599773) (lf 113259361976336) (lf 113809185431687)) (node (lf 119307280507017) (lf 13758980237) (lf 12885639232) (lf 119307280507017)) (node (lf 106113677861009) (lf 119311374647496) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030849709) (lf 132507057856689) (lf 132503030849709) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 133603213598867) (lf 138554908754132) (lf 1335443)) (node (lf 6493974569610265067656) (lf 35738154827808) (lf 10469965852) (lf 6493974569610265067656)) (node (lf 102814874558603) (lf 114912858316945) (lf 128658296356966) (lf 102814874558603)) (node (lf 783718705347707014) (lf 6174670880) (lf 783718705347707014) (lf 783718705347707014))) (node (node (lf 900812294652502150) (lf 3825655831) (lf 68726725247036) (lf 900812294652502150)) (node (lf 86321931657363) (lf 118210990497927) (lf 15436374118) (lf 86321931657363)) (node (lf 8117414157133615890572) (lf 133055135768722) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 128108608430249) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 12685107379) (lf 3350935) (lf 112710479126669)) (node (lf 118208171548823) (lf 8560262142083443769480) (lf 15435874358) (lf 118208171548823)) (node (lf 4362346527) (lf 118761685926086) (lf 4362346527) (lf 4362346527)) (node (lf 97318524477583) (lf 132507057873101) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 113811198697611) (lf 139101174472885) (lf 131951059927056) (lf 113811198697611)) (node (lf 119309428007061) (lf 15906611405) (lf 138551351017536) (lf 119309428007061)) (node (lf 1400995) (lf 50583642390554) (lf 1400995) (lf 1400995)) (node (lf 132503030849681) (lf 132506990739632) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 13355786375) (lf 3825639475) (lf 991335) (lf 13355786375)) (node (lf 7674638256168252850312) (lf 12953460897) (lf 105563719991326) (lf 7674638256168252850312)) (node (lf 837756402512576650) (lf 132505178579089) (lf 15704457322) (lf 837756402512576650)) (node (lf 11342766217) (lf 133606435250403) (lf 11342766217) (lf 11342766217))) (node (node (lf 13624254603) (lf 66524279136281) (lf 139104597409980) (lf 13624254603)) (node (lf 117110136348821) (lf 127008023044231) (lf 16912769148) (lf 117110136348821)) (node (lf 17594266599438) (lf 16443416787) (lf 17594266599438) (lf 17594266599438)) (node (lf 11879686315) (lf 59380809351242) (lf 11879686315) (lf 11879686315))) (node (node (lf 25840603766799) (lf 35738222026781) (lf 3187075) (lf 25840603766799)) (node (lf 711652314142883974) (lf 129206375243915) (lf 983094) (lf 711652314142883974)) (node (lf 4362346521) (lf 118211594469526) (lf 4362346521) (lf 4362346521)) (node (lf 35737416622121) (lf 139104396091597) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 7600842271574581174410) (lf 139100905971869) (lf 10200989720) (lf 7600842271574581174410)) (node (lf 7969822190145161576596) (lf 43985767317518) (lf 126457662455886) (lf 7969822190145161576596)) (node (lf 1384611) (lf 8389369947) (lf 1384611) (lf 1384611)) (node (lf 106114751733905) (lf 134706483716307) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 11208417415) (lf 12685090997) (lf 942135) (lf 11208417415)) (node (lf 12013707411) (lf 1679561) (lf 128653464518686) (lf 12013707411)) (node (lf 103914386186381) (lf 1080978823360086160) (lf 16241328242) (lf 103914386186381)) (node (lf 15637815465) (lf 128108608413863) (lf 15637815465) (lf 15637815465))) (node (node (lf 11476885643) (lf 106115288604825) (lf 3326211) (lf 11476885643)) (node (lf 17044108140551) (lf 15638012103) (lf 11677925422) (lf 17044108140551)) (node (lf 10671546511) (lf 14564368533) (lf 10671546511) (lf 10671546511)) (node (lf 15906349229) (lf 130307900334251) (lf 15906349229) (lf 15906349229))) (node (node (lf 43433863667727) (lf 68723839311901) (lf 10939924496) (lf 43433863667727)) (node (lf 84122774184073) (lf 1679437) (lf 12482986042) (lf 84122774184073)) (node (lf 88521357598865) (lf 8120901705) (lf 88521357598865) (lf 88521357598865)) (node (lf 35737416605713) (lf 1135037413930401964) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 97316511015053) (lf 1581231) (lf 10201530392) (lf 97316511015053)) (node (lf 1269787) (lf 114363102445710) (lf 138552290541646) (lf 1269787)) (node (lf 1482921) (lf 139103053652125) (lf 1482921) (lf 1482921)) (node (lf 7084346957107568115856) (lf 134156727763122) (lf 7084346957107568115856) (lf 7084346957107568115856))))) (node (node (node (node (lf 1335431) (lf 92487031301390908245950482) (lf 139104664576181) (lf 1335431)) (node (lf 114910844559501) (lf 105565599940766) (lf 113260167282716) (lf 114910844559501)) (node (lf 87421711769747) (lf 5436465169) (lf 983130) (lf 87421711769747)) (node (lf 127005338443943) (lf 1135028616360984732) (lf 127005338443943) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 16443154581) (lf 8121032793) (lf 92919001391241)) (node (lf 14161240211) (lf 118211393167559) (lf 12483584058) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 133605092909203) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58827831894059) (lf 66528037642343) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 95118293049483) (lf 32989308665898) (lf 3326245) (lf 95118293049483)) (node (lf 87421443301523) (lf 15638143177) (lf 14362001462) (lf 87421443301523)) (node (lf 2214846489) (lf 119311441748119) (lf 2214846489) (lf 2214846489)) (node (lf 26391433527310) (lf 1941613) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 113810124972175) (lf 139100906021037) (lf 9664413712) (lf 113810124972175)) (node (lf 119309428007063) (lf 14832771277) (lf 126456722931776) (lf 119309428007063)) (node (lf 864779649745649808) (lf 119311240331416) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106114751783081) (lf 132507057660081) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 89070240874630) (lf 837768498751226002) (lf 134706416484532) (lf 89070240874630)) (node (lf 7674566190327676371080) (lf 35737886392352) (lf 138548935098396) (lf 7674566190327676371080)) (node (lf 837756402579759250) (lf 132505178595529) (lf 15436021862) (lf 837756402579759250)) (node (lf 1035923583015338118) (lf 5906235424) (lf 1035923583015338118) (lf 1035923583015338118))) (node (node (lf 9597722763) (lf 3691405351) (lf 139104664527069) (lf 9597722763)) (node (lf 117108525670547) (lf 127008023109831) (lf 16107044899) (lf 117108525670547)) (node (lf 1302559) (lf 133055269986450) (lf 1302559) (lf 1302559)) (node (lf 129204361715851) (lf 131957033582792) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 112711552966797) (lf 12685107371) (lf 3342661) (lf 112711552966797)) (node (lf 118207768879239) (lf 58829979639883) (lf 15704342582) (lf 118207768879239)) (node (lf 2214830105) (lf 118761685926038) (lf 2214830105) (lf 2214830105)) (node (lf 11879702671) (lf 132507057873069) (lf 11879702671) (lf 11879702671))) (node (node (lf 113810124955783) (lf 106115557073053) (lf 9664659472) (lf 113810124955783)) (node (lf 119309428007049) (lf 8707854109071898132620) (lf 16107044931) (lf 119309428007049)) (node (lf 1466531) (lf 50033282596890) (lf 1466531) (lf 1466531)) (node (lf 106114751766673) (lf 132506990543024) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 991319) (lf 10134610055)) (node (lf 7674638256168252833928) (lf 869298094524989600) (lf 113260301500446) (lf 7674638256168252833928)) (node (lf 3394471143134332141588) (lf 132505178546321) (lf 138554169589866) (lf 3394471143134332141588)) (node (lf 15637749927) (lf 128658297348258) (lf 15637749927) (lf 15637749927))) (node (node (lf 10403045515) (lf 66524816023577) (lf 139104597278908) (lf 10403045515)) (node (lf 954862087250813074) (lf 1035941177416278150) (lf 11677384750) (lf 954862087250813074)) (node (lf 17044175241230) (lf 14295916693) (lf 17044175241230) (lf 17044175241230)) (node (lf 12684992683) (lf 59380809351210) (lf 12684992683) (lf 12684992683))) (node (node (lf 43432789811215) (lf 68723839311931) (lf 3219847) (lf 43432789811215)) (node (lf 963853893275631750) (lf 129206509461643) (lf 16912449590) (lf 963853893275631750)) (node (lf 4362346513) (lf 1777753) (lf 4362346513) (lf 4362346513)) (node (lf 35737416622097) (lf 139104396091565) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 7600842271574581174406) (lf 139100905906333) (lf 105563317338136) (lf 7600842271574581174406)) (node (lf 7969822186296669536392) (lf 114363102478534) (lf 128656685744206) (lf 7969822186296669536392)) (node (lf 1417379) (lf 6241869853) (lf 1417379) (lf 1417379)) (node (lf 132504104607913) (lf 133605898215603) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 13355901063) (lf 12416622741) (lf 843863) (lf 13355901063)) (node (lf 10403111059) (lf 1745097) (lf 131951999451166) (lf 10403111059)) (node (lf 103914386137229) (lf 1080978823225868432) (lf 16912449656) (lf 103914386137229)) (node (lf 15637881001) (lf 127558852821190) (lf 15637881001) (lf 15637881001))) (node (node (lf 13624369291) (lf 105565532881064) (lf 3350935) (lf 13624369291)) (node (lf 30238650343447) (lf 13490512009) (lf 12482723894) (lf 30238650343447)) (node (lf 720663361889681550) (lf 16443482325) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15906218125) (lf 129758144512202) (lf 15906218125) (lf 15906218125))) (node (node (lf 87420906365067) (lf 106115557187741) (lf 95667175669776) (lf 87420906365067)) (node (lf 101715094462613) (lf 14027432139) (lf 12483231802) (lf 101715094462613)) (node (lf 88521223381137) (lf 8120901657) (lf 88521223381137) (lf 88521223381137)) (node (lf 35737416572945) (lf 1135039063399170220) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 114908697059469) (lf 1581215) (lf 86871887822876) (lf 114908697059469)) (node (lf 32437673631771) (lf 113813011087502) (lf 126458199326806) (lf 32437673631771)) (node (lf 1482925) (lf 138553297895628) (lf 1482925) (lf 1482925)) (node (lf 8855301943827497320616) (lf 133605831098546) (lf 8855301943827497320616) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7860ed81e10971 0x78422f81d908c5 0xbce18282f283c3 0x71a22fc2c10545) (w 0x75c14744b980aa 0x148e08281308a43 0xe7a292c2c106cd 0xd8c1514527872a)) (q (w 0x14ae0cb83b28a53 0x117a296c01705f9 0x14c617e852f85be 0x14ce18683110545) (w 0xa3a29ac2d30545 0x33c1a9453783b2 0x105420b84fe8a73 0x143c20f850089ff))) (q (q (w 0x414099441f89fe 0x105c21184d489ff 0x140420c84c6882f 0x14c417f4423882e) (w 0x105420c84cc8a03 0x1354210850e8a63 0x69c0e3450f8a62 0x5bc106800e8a63)) (q (w 0x110422a84488a77 0xd4a103c173040e 0x4d2220c2b90582 0x11560a38449817e) (w 0xa2a29ec217041d 0xf2c1f5453f84ae 0x14be198852e8a83 0x3a255c4ab001d)))) (q (q (q (w 0x129c00744a98952 0xa6c21f844e894f 0xabc17b429b888e 0x111e1b08528887f) (w 0x43e0888009021d 0x1312088c2030491 0x362227c4fb0832 0x12940074529813e)) (q (w 0x131c1ac84d4894b 0x12d625a818086b3 0x150e24984190941 0x12a6271806b0951) (w 0x1516260841909d5 0xfba2a3c3950781 0xeac1d1454987aa 0x48c05c454b830e))) (q (q (w 0x1c22a6c2230682 0x153e17e82f70076 0x154612b8255091d 0x154e0c8819707e1) (w 0x155616082c707e1 0xbfc16082df063d 0xba41ef455785fa 0xa7c150831e8ab3)) (q (w 0x156e15982fc863f 0x9060bd817f0481 0x232102c2050491 0x8fa019c0330072) (w 0xbf22aec17b02fe 0x204078455f8602 0xe461af83908ac3 0xa3a216c3c90859))))) (q (q (q (q (w 0x8cc23e456383a2 0x69c25e45658462 0xc3c151456789be 0xf401f83c48ad3) (w 0xe401d83c48ad7 0x15be119828e8adb 0x10ca2b8c3cb0781 0x89421945738796)) (q (w 0xf9c1ed45758872 0x15de1d483ea87cf 0x11b22bcc2530519 0x70c0ec84bb03ae) (w 0x8d611a84ea8977 0xbfa2bdc3c907c1 0xdc17d457d855e 0x160612c84848aff))) (q (q (w 0xbda2c1c3390545 0x1bc2544585854e 0xaec1a744a989c6 0xd4a2c4c2b70b0f) (w 0x6741d8452f8a5e 0xa8a1d8c3eb07de 0xac41aa458b8676 0x163e19982a28b1b)) (q (w 0x10422c8c059038d 0x10c62188593844a 0x1656023826f0249 0x7220bac175001d) (w 0xa6c0b941db83b6 0x165e19d84328537 0xe0e1c182a10709 0xfe21c2c4470a71)))) (q (q (q (w 0x161c1aa4599867e 0x12dc02a84608b0f 0x167606081308b37 0xe8a2cfc2570491) (w 0x10ca2d0c2c30572 0x7dc1f645a3837a 0xed61e483b48b4b 0x5600a82bf0059)) (q (w 0xdb215fc10506d9 0xeea2d3c2cf0202 0x15c09945a9859e 0x16b615783548b57) (w 0xbf22bfc03f0afd 0xc1c17a45af80ce 0x51c2ce45b180ae 0x16ce1af838a8b3b))) (q (q (w 0x3c22dac3750715 0xc041c645b7804a 0xd3400f834e8b73 0xbec00d82f68b77) (w 0x16fe0a8838a8b7b 0x17062dd82b70699 0x10422e1c3570711 0x17161fc83ff0436)) (q (w 0x4141b545c7872a 0x172e0a1838c8b93 0xe922e6c3050711 0xdaa295c39f0a56) (w 0xdc42e145cf81fa 0x17461ab838a8b87 0xd122e9c10306d9 0x10416c45d58166)))))) (q (q (q (q (q (w 0x4c22ebc3c1077e 0xabc1a645d98286 0x177615282f28bb7 0xe5a118c231051d) (w 0x5ac0c6439782e2 0x63e0b5818e831b 0x6ca1ccc1710731 0x5bc10941b382da)) (q (w 0x8460b782108427 0x14f2107c16f041d 0xcfc218453d82de 0xa6614c83228863) (w 0x20b4c169040d 0x10f400042078876 0xc8e22181728003 0xc8a0b9c44502e5))) (q (q (w 0x114c103432388ae 0x62268000840f 0x3a0b5c16b001d 0x5c4007417982f2) (w 0x5b60b6800e82e3 0x3a0b7c16f001d 0x1244007417782ee 0x10f6256800e8877)) (q (w 0x3a221c4b3001d 0x1c0c0400f88ba 0x2e0058180800f 0xf9a006c00d0301) (w 0x52c2d5418185d2 0x2c003816e87cf 0x113617082fa888b 0xfba229c2cf06d1)))) (q (q (q (w 0x9141dc445785da 0x117612b828c848b 0x16621b7c2cf06dd 0xcd41ff44918666) (w 0xb3c1da433587f6 0x12b601d82da876b 0x12da259c2fd05ee 0x8dc14545998832)) (q (w 0x178619285da8bbf 0xfba2f1c39307fd 0xc841fe45e58ac6 0x44e00281128bcf) (w 0x178e10183210bc5 0x10e41d581b903f9 0x17a61ea83eb07de 0xd4a2f5c269086d))) (q (q (w 0xf2c2eb45ed8176 0x89611284388bdf 0xd3a2f8c2e1077d 0xdf415145f3819a) (w 0xc841b445f586f6 0x101419285d48bef 0x165e19c85968bab 0xda415283210699)) (q (w 0x28c19642a585e6 0xaac179c353069a 0xaac1d4839e8bf3 0x17f615583528bf7) (w 0x14e22ffc0cd06a5 0x7ec1f84539856a 0x180e1ca83be8c03 0x1816202832507f1))))) (q (q (q (q (w 0x12f2303c2ab0745 0x9ac00544bd8b32 0x1826172808e8b33 0xd32305c01d0319) (w 0x534145460d8556 0x18460c8818c8c1f 0xe82309c21b041d 0xe3a30ac3a5057a)) (q (w 0xb842eb4617860a 0xd4a30cc3950c06 0x3fc2ec461b856a 0xb0416385408bb3) (w 0x10a6214842a8c3b 0x186a2fcc29f0bf1 0xc141c6461f81a6 0x86010818c8c43))) (q (q (w 0xe7a219c3d50865 0xefa010c3a10042 0xb9c22f4623879a 0x9dc21c445f8672) (w 0x7f2313c3d30c4b 0x5541c541fd836a 0x18ae05d81308c53 0x10d2316c04b0119)) (q (w 0xabc1cf462f87ae 0xac429683528c63 0x188e16886228a5b 0x10aa319c0190319) (w 0xa7c1c044038806 0x18de17085828c6b 0x16122b4c30b0ad1 0xc9c1a74585861e)))) (q (q (q (w 0x18742cb82a28c73 0x12b417e463b8796 0xd92256c2af087e 0xd9231ec29d0542) (w 0xa9c259463f858e 0x190e10c820e8c83 0x163a2d2c3ab0b49 0x28c2ed464585c2)) (q (w 0x182a323c2af06a6 0x19261cf8353032e 0x192e1cf82c70a55 0x4fa2ffc4470bfd) (w 0x1874259464d820e 0x10da30ec29d0576 0x6ec21a464f880e 0x194e17280508ca3))) (q (q (w 0x5aa32ac3950a55 0x143a32bc01d0146 0x129232cc423055e 0xf24267465b820e) (w 0x8de11b84d48cbb 0xf1232fc35f0b69 0xc3416d4661872a 0xcc4280466385fe)) (q (w 0x16362c682b106a6 0x11d232dc1090cb5 0x17409945b38b66 0x16fa333c4c50ccb) (w 0xc542a445bf86ee 0x3400584a48a93 0x19ae1ba84c88cd3 0x73600c81cd0c21))))))) (q (q (q (q (q (q (w 0xfe2308c0070cd1 0x4ca334c33b0662 0x4141f3466d80a6 0x55c0eb845c8cdf) (w 0x19ce1ca86688ce3 0xbfa33ac523097d 0x86421b406d80da 0x19e613a84368cef)) (q (w 0x5233dc2df05b5 0x19f604780930336 0x19fe137826b0c21 0x26e095809b0259) (w 0x1a060dc81bb0871 0x1a0e03280610949 0x12921b6c2cf06d9 0x1842342c09f0afe))) (q (q (w 0x4ca343c23b047a 0xaa415146898202 0x1c603882fa8553 0xbf21dbc1a7076d) (w 0xd4a158c2b100ca 0x5ba345c34d0cae 0x184c1fc416f8142 0x19ec17e468d87fe)) (q (w 0x14be29782fc8cf7 0xd5215bc2bb056d 0x65c0c645898b12 0xaac1cfc39f074a) (w 0x1a4615783a48d1f 0x8c2349c2af073d 0x14bc2d6423183b2 0xd4a297c2af0afa)))) (q (q (q (w 0x91a15ec2c7057a 0x6c15b4695834e 0xe9215bc355069e 0x190234bc0190036) (w 0x35a320c29d0882 0x71234cc0030012 0x75c146469b8306 0xf0417183c48d3b)) (q (w 0x16402e845a8d3f 0x125c02a84648d43 0x17409a46a18d42 0x25a352c0bf0d47) (w 0x52c23146a7809a 0xf3c1e046a9892a 0x124c210849a879f 0x2c00384a68937))) (q (q (w 0x2c21d44a7801a 0xf7221dc00d000e 0x1aae1f683f105d2 0x85e0c98217047d) (w 0xe92356c3070719 0xe541d046af872a 0x1ace199832a8d63 0x123e1ba8377091d)) (q (w 0x1ad6283835f08f5 0x14222c4c3270b11 0x123e247848906f2 0x179a1edc2ed07b5) (w 0xf6c21b45e78802 0x16ec06a43db886a 0xb9c1c046b7869e 0xc7235cc33f0bea))))) (q (q (q (q (w 0xc6218dc31b053a 0xa4079431d8542 0x64c0c882968d77 0x1af619a82a28323) (w 0x8961e582250ae5 0x15ce21a86b90871 0x149a35cc3170545 0x8235fc2c70576)) (q (w 0x6ae0bd81ab0766 0x1b061fd83350821 0xeca361c03f0229 0x9ac21d46c58586) (w 0x284309443b84de 0x19a4192834f07f2 0x55c22d4613866a 0x111c07d46c7829a))) (q (q (w 0x19e2364c04d010a 0x105c2634679880e 0x5c29446c98d92 0xd9416480f1011e) (w 0x1a142b082fa8a53 0x117c22382b105c2 0x4b422f83390a52 0x9fc14b86c9024a)) (q (w 0x4404486848a53 0x49429480f501f6 0x1842294c2970d92 0xbea2b0c1f703e2) (w 0x166c04784c505ca 0x1a1625b805300ba 0x13140fa801505f9 0x14c02e859b0d0a)))) (q (q (q (w 0x124c13e84b7052a 0xc14262468584fe 0xc241f146cb89a2 0x4ac24046cd88c2) (w 0x1b32367c0fd01fe 0x18440f784d103a2 0x7d436646d18ac2 0x158426881d10da2)) (q (w 0x1b4620984d28d9b 0x69c1e384cf0a8e 0xc240e383e1034a 0x71e25b859b08c2) (w 0x151e0f781f50c21 0x1b340e383a70999 0x151c2b084d103a2 0x124c26a827b097e))) (q (q (w 0xaa0e3c27d04fe 0x3d404480118022 0x51c1c843a781f6 0xe441d384748723) (w 0xc041b8829f0682 0x2c407d43a788be 0x30422084c68ac3 0x17426240c18176)) (q (w 0x15841c884748d9b 0xe9c1518387058a 0x71c0be84d50526 0xdc414a827f0926) (w 0xe1e173845f0602 0x11d21c8c1050991 0xb1405d80c101f2 0x11d42b084808183)))))) (q (q (q (q (q (w 0x30409881470286 0x172c24043a7858a 0xe1c1c883a70bea 0x12fc149830108be) (w 0x9fc24981c704f6 0xbea1c3c371052a 0x1741a784c50c8a 0x4c409980bb00a6)) (q (w 0x13440fd8460874f 0xc1e1c68621060e 0x12dc1c583a706b1 0xdc413f849304fa) (w 0x1004114438d870e 0x92421580ab0406 0xe32055c259022e 0x1a0a08bc3710ba2))) (q (q (w 0xd341a9854f0146 0x1314153852d05fa 0xe2c183835706b2 0xe1c1b8827f04fa) (w 0x9ec25f8391022e 0x170a08bc27f0926 0x2ec09b4203860a 0x17407e820301ea)) (q (w 0x14a436484c5024a 0x12040fd80b109a2 0x51c0a1846108ea 0xa4414981170296) (w 0x124c0e3827d096e 0x4208bc29504fe 0x158409680f50d92 0x1c2008c17d0162)))) (q (q (q (w 0x1c613f827d0b7a 0x1c4329809b0d85 0x11841f384c50afe 0x5fc13f849304f6) (w 0xe54267420381fa 0xa8c34281328493 0x11d407e8147016a 0x96613f8493038e)) (q (w 0x134c19284090689 0xa8c26a84130846 0x80c12c812d009a 0xa4c14881c70022) (w 0x1312008c295022e 0x1c423084c90cde 0xa8c172804d0092 0x44094812b016a))) (q (q (w 0x71c13d84bf0522 0xa5408b827f0926 0xcf405883668023 0x8a4052811480e3) (w 0x1b2401883670676 0x1c4094812d0406 0x9ec14882930022 0xa5408b827f038e)) (q (w 0x1c61a784228023 0x135c055c3790155 0xa441498227086e 0x9ec25f80ff038e) (w 0x45c13f84930286 0x50c07f80aa8407 0x10dc20386d08157 0x4424080ab09ae))))) (q (q (q (q (w 0x9ec25f82910526 0x9fc24981c709aa 0xca40384011822e 0x131417e82a70576) (w 0x4cc05d805300ba 0xa7c13e84b70262 0x101c0a180ff0022 0x71c05584d7086e)) (q (w 0x45c149827f0926 0x2ae13d84bf0522 0xbf4153859d098d 0x11d40a38667044f) (w 0xc4028807d0d92 0x1204094812d01fa 0x12dc14882930156 0x124c0e3817f04fa))) (q (q (w 0xa7414a811704fe 0x19b411340518022 0x9f425b8665098a 0x2c423a81470022) (w 0x1440e382030902 0x12fc1c8827f0926 0x4613f849304f6 0xa8a028c2c10181)) (q (w 0x156417484370816 0x92401040ab82fe 0x104c287857b09a6 0x144055843909ae) (w 0x134436286cf026e 0xa4c0e881fb010e 0x135413d84bf0522 0x45c14a81c702fa)))) (q (q (q (w 0x12dc02e80110602 0x14613f849304fa 0x9fc060c14b0925 0x11841c885aa8407) (w 0x12fc02884610406 0x14613f849304f6 0x60c28786590745 0x74410083e90392)) (q (w 0x5fc0be827d096e 0x1442628011038e 0x196432a84d28407 0x15ec26784130a1e) (w 0x1344055843909ae 0x74410181fb0622 0x45c0e384d50522 0x14426280110602))) (q (q (w 0x14bc30583a28157 0x1b1428784230cb2 0x2ac029859b03f6 0x5f40088051098a) (w 0x9f413f8493038e 0x10dc174858a8023 0x146160845f0ae6 0x2ae12a81510519)) (q (w 0x3cc10e81390249 0x129208bc0b10ac2 0x6020e3c0c70196 0xd432941818376) (w 0x89e36386a88407 0x1752124c00d0889 0xb0430e425986c2 0x45e0ac81168523)))))))) (q (q (q (q (q (q (q (w 0x1d603a800300ed 0x177a03bc37b04b1 0xc089425982aa 0xa4e16f82d88227) (w 0xeca0a7c14f0909 0x6ca14ac3a10c2a 0xb661e083bf0082 0xb961e0869f07bd)) (q (w 0x1c005800d0885 0xb2e165802c860f 0x1c005800d02e1 0xd161ec83ee8653) (w 0xd661b585e70855 0x5b21bcc5a3086d 0x12221c3c00d000e 0x4cc27f80ff81fe))) (q (q (w 0xe4602a81c8871b 0x3fa1d0c1a70771 0xb3c15f40ff820a 0xee62c785ba874f) (w 0xf06081810508fd 0x10b21ecc0550a61 0x5bc1a743df84ae 0x72602e81c882df)) (q (w 0xdfa200c33b0819 0x10260948125009a 0x13a2205c0550269 0x7fa0f0c4bb03c2) (w 0x2841a7440d8332 0x6fc0dd8092888b 0x12ee02984fe896f 0x156a263c0450249)))) (q (q (q (w 0x1094145406580ca 0x74422e44258856 0xffc19a832a8857 0x153e119853e8a53) (w 0x158a2adc22d0515 0x8bc123456382aa 0xb3c1d041c5838a 0x71612b81c4845f)) (q (w 0xfbc2aa82ed0545 0xd761ae8388848f 0x91a1d0c405086d 0x4141ac42478672) (w 0x446082811106ea 0x6ee0da81bb0785 0x148a2b9c3150d71 0x15e421a458b8176))) (q (q (w 0xea418b83f08af3 0x13fe02e84fe8b1f 0x4b2117c3c7045d 0x8cc145459b8096) (w 0x147c1ba85068b3b 0x98413286108b47 0x99631084d084c3 0x11d22ddc6cd0925)) (q (w 0x11da11bc565046e 0xf3a11ac565046a 0x2c1c341ad835a 0x7cc0fc8248870f) (w 0x15960eb8590879f 0x1646249859d0941 0x16762798103090d 0x16f624084190919))))) (q (q (q (q (w 0x49a2e1c04b0255 0x9dc2e145cb809a 0x2c413a81288bab 0x159e2b385148bbf) (w 0xfc20e4c22b0391 0x114047422b8756 0xc0e181835c8bcf 0x13ea1aec45f024d)) (q (w 0x1882305c4c50466 0x13bc14d461d86ee 0x121214dc4af0a16 0xddc2d344858286) (w 0x6740da8386895f 0x107420d84cc89df 0x1740a1838c8837 0x142e27984990912))) (q (q (w 0x1a1c2d3c419060d 0x1322329c23b047a 0xc1a332c5070832 0xf6a138c27104da) (w 0xa52333c17f04da 0x106428f466f831a 0x1064237468589ae 0x120c34484dc8d53)) (q (w 0x12fc20c84de8d13 0xf661ec846e8d73 0x1b0e0a6814708ed 0x1b1e0a6815508e5) (w 0x1b2626884190a31 0x3400580070955 0x11e41af84fa800f 0x141c08284de8957)))) (q (q (q (w 0x1b3e31085048d9b 0x11ce0a5815308e5 0x11cc22d814708b1 0x1b4631084e888e7) (w 0x1b4e0b181ef052d 0x1b56137826b000d 0x188236bc3cb05b1 0x9bc36946d986ea)) (q (w 0x10fc17183ee8da7 0xc4c0fd86db895a 0x1b7e173837e8dbb 0x1662370c2a106cd) (w 0x58c14b459984de 0xabc1a9416384be 0xf160d883c48dc7 0xf6a25cc4b908dd))) (q (q (w 0xaec1b346518ca2 0x1402372c34f06aa 0xaac2f646e7855e 0x7dc1d586aa8bdb) (w 0x166414b46ab82f6 0x58414b46e982c2 0x105428a46eb84be 0x11bc02c84fa8ddb)) (q (w 0xb2e0d082ca80b3 0x1a720f0c1c303c1 0x524205469d8292 0xc7614f831c8ddf) (w 0xa8a0edc05503b5 0x2ec351460d8c1a 0x40e081836c8de3 0x1252172c16d05c9)))))) (q (q (q (q (q (w 0x118a361c6c30d8e 0xc2423146f382a6 0x1bd60af84c688c7 0xf8e0ec842707c5) (w 0x3c2213c6f308ed 0x1252379c0ad02be 0xc941fe4485890a 0x1be60af81248def)) (q (w 0x12140a8814d08fd 0x138c0a6849688ff 0x1bee014808e890b 0x10961ba82570849) (w 0x1bf62b881b70dad 0xbda10dc21b0ced 0x29c1ff46778ad2 0x55422c46ff814a))) (q (q (w 0x12441bf445982ae 0xcc619882a28e03 0x6ca381c2570221 0x1bda0d9c3c30376) (w 0xec17e46f7880a 0x1a2c0b886908e0b 0x632323c2af0c8e 0xb342a981cb0026)) (q (w 0x1c1e1d483f10746 0x1c2621f82e10959 0xb9231cc0d10c71 0x5d414a42e582ee) (w 0x5c4172429582d6 0x1c2e15c834c85cb 0x1c362e083950d19 0xd4a11ac2350981)))) (q (q (q (w 0xa2a387c01b002e 0x105427a4711846e 0x197c23b44f589f6 0x95c388471389d6) (w 0x1ad431447118e26 0x1c4423dc4e508f6 0x130421084e68e23 0xc7618e86de89cf)) (q (w 0xe2a36fc60b0515 0x119423c84ab02a6 0x133c20c851482a7 0x1c560d381c48e27) (w 0x1c5e27b84e3098a 0x164624a82570b21 0x119238cc14d09c9 0x1392232c4e302ae))) (q (q (w 0x126238dc46702ae 0x9141b644998e32 0x69c2b24245859e 0x5da233c4670acb) (w 0xf741dc84b700be 0x13ea25bc3ef05da 0xdfa38cc4f3084a 0x1c5a38ec29d053e)) (q (w 0xa1425e84b703a2 0xccc1bf82e70c72 0x11940aa84790be6 0x138c38e87190282) (w 0x5641b8871088cb 0x119c28145f38706 0xfbc117846a88cf 0x119c22e81d103ae))))) (q (q (q (q (w 0x178c1b4422f863a 0xb3c0d386950776 0x83c10c84c6863b 0xd3c1fe81710272) (w 0xccc1a0833f0922 0x12dc173837f0772 0x4e631c871d0706 0x12f4232822f0856)) (q (w 0x8be2f98243050a 0x11941b8831d0e25 0xda612b8285097a 0x132409c81d10389) (w 0xda4281871b034e 0xa1425e822f0282 0x1c3209cc5450486 0x18641d8422f8c72))) (q (q (w 0xccc1bf82e705da 0x4e438e8243045e 0x199209cc68504fe 0x89c2c885450e06) (w 0xe2c214860e845f 0x4e609c854286d3 0x1c021c1c1ed050d 0xee630c839505da)) (q (w 0xd3a1ddc2e708ad 0xdb438944298bee 0x10ae1b8844f020a 0xbb41d841398272) (w 0xee428743b185ce 0xeea09cc13908af 0x19921ddc2e10376 0x108426b41398272)))) (q (q (q (w 0x10b4389445d8a22 0xf2412244658d92 0x113c23286c90e26 0x115c332813906e2) (w 0xf262d5846e848b 0x1182232c6ed0a19 0xb3c15244678842 0x14241b883b90a2e)) (q (w 0x91427e81390a36 0xc7209cc24508ba 0x12f42a2871304ae 0xe0c1174245850a) (w 0xee41b882450486 0xdfc1738247089e 0x12f209cc1390672 0xf7c389422f850a))) (q (q (w 0xdc409c86c90a8a 0x126a09cc6650772 0x4e428742458b92 0xa96229849c8273) (w 0x9fc18ec42b0a85 0x1a1422b86650272 0x9540d3824a8273 0x138c2ce848709ee)) (q (w 0xee615587068707 0xf7e2798523092d 0xe12215c3a70a85 0x40c38942ad855a) (w 0x16f2081c6650b7a 0xe0a1c2c54502a2 0xa1425e83710206 0x17fc18b81528707))))))) (q (q (q (q (q (q (w 0xdc42fa82ab0772 0x114c389415386fa 0x117435a838a88bb 0x69c2d484e4893b) (w 0xc5c24e871308b2 0x17ec1dc85ff0726 0xc840a985f50556 0xa1425e83710c1a)) (q (w 0x4e41c1837b06fa 0xe0e314847882a7 0x16f20a9c1530a1d 0x127622786c90c3a) (w 0x141405581d9045d 0xe1424e84e50912 0x12ac1c1415382a6 0x138c2fa82ab0bfe))) (q (q (w 0x1b221c1c37d06e2 0xdc422e44898c42 0xdf41bd860d0642 0x17fc23d43838706) (w 0xdc41c185f50556 0x143c09c815306fa 0x121412a86de82a7 0xdc408184e3090e)) (q (w 0xee42fa410382a6 0x1a3405083fe8707 0x16e41c143b9869e 0xe9c232445d86e2) (w 0xdc422e84658936 0x4e40a98103089e 0x91419083b888bb 0x17d418b8383072e)))) (q (q (q (w 0x40c09c824306e2 0x199422e8153044e 0xf7c2f685f4848b 0xa962e482a487bf) (w 0xdec306832107be 0xf7e1b8813906fa 0xdc41ef846509e9 0x150c0a6854487bf)) (q (w 0x183419082a488bb 0x11961bd837d06e2 0x119424d814d09cd 0x54c09c83df090a) (w 0x126431041038206 0x91408184f30a0a 0x163a081c37102a6 0x324079415383da))) (q (q (w 0x1a3c1514245815a 0xbb4302828508cb 0x121630c83950c3e 0x150c155858b06a5) (w 0xe5417686050546 0xe02243c1390c32 0x18641ca82ed0c0a 0x126e14e86348933)) (q (w 0x40c24ec4990a1d 0x121428744ab8272 0x13ca25bc1390206 0x186424383cb0d9e) (w 0x12dc287813906e2 0x188428c44878206 0x109e22c8426896f 0x85c12480290ac1))))) (q (q (q (q (w 0x89c3618527032e 0xe941e9842f07f6 0x18641ca84850556 0x12ac2fa850f0282) (w 0x40e0818139090e 0x142c389842b089d 0x9fc13e84bd06e2 0x16a21e9c103042f)) (q (w 0x18341cb442b834e 0xa7c14e83f9085f 0x6340b0819088b3 0x11042d0801d01aa) (w 0x9f413983970706 0x6442fd850e8323 0x17d422c832704fe 0x6461e981390206))) (q (q (w 0x90406f85cf0249 0xc841ef8141052e 0xaac1a983db037e 0xc9c10783fb072e) (w 0x9fc21a85f508b2 0x199c1e982730ca2 0x90c09c81030322 0xedc28141bf86e2)) (q (w 0x12f41fd8393037e 0x644333827d041e 0xf1c2fa8459064e 0x4e41e98273086a) (w 0xee20c8c2430206 0x172424b41bf885e 0xa94332424189e6 0x6fc190827f0482)))) (q (q (q (w 0x1014121810306e2 0x64409c83d306fa 0xaac32486148323 0x12740c841bf872a) (w 0x6fc28742418272 0x9041be837b0546 0x4e4081819104fa 0x64625785428207)) (q (w 0xe2a0dfc0bf0261 0x40c1ab8371070a 0x126c24c83b08483 0xc76142831c854b) (w 0xaec0e8869b0745 0x117c2fa8247058e 0x12f42878713034e 0x9040818139063a))) (q (q (w 0x69c223847a834f 0xdc4120837d0c76 0x1b220d3c1030272 0xdc4120c44f0b9a) (w 0x69e0d3810306ae 0x18042394217842e 0xd5c1b8827f0716 0xce41b382c70a4a)) (q (w 0xdf422381a70206 0x90408182170272 0x69e081835706e2 0x85e0d3849d0271) (w 0x85c2fa86bf0a1d 0x40e0818139034e 0x1ae209cc4450d6d 0x85e14081a78206)))))) (q (q (q (q (q (w 0x1a8c05d85d10851 0x113c2a18713059e 0x85c0d38283097a 0x150a10bc66506e2) (w 0xa0c22e4241829a 0x40e10b81030d72 0x40e081827b034d 0xe92085c10b02e1)) (q (w 0x42a0c5c2b50316 0xce42e0410b821a 0x115c08142178666 0xb9c17685e48207) (w 0x1c4c0c885bc848f 0x64622781a70506 0x1c1d585b907e1 0xa2c0e882530c5e))) (q (q (w 0xcfc37b8209051e 0x139411982470702 0xa0c23f81910a0e 0x6460d3810306e2) (w 0xdc422783850911 0x12bc24941918322 0x133c26484810506 0x143c0d38191098a)) (q (w 0x91e24c81028323 0xb1e305853709f1 0xc0c12d835b0535 0x7540e9828b0716) (w 0x146424582330ade 0x188416382dd06e2 0xb1c13282c706e2 0xa041c084bd054a)))) (q (q (q (w 0x69c0818371042e 0x74e24d8191048e 0x74c0eac28308fd 0xa9436841d3834e) (w 0x40c1b882170702 0x74c0ea84e30936 0x6460c88247034e 0x155422d86f106a5)) (q (w 0x15bc0e881d70b1e 0xab423e41d38556 0x163c0fc818d08aa 0x128402e86ad08de) (w 0xa0c1d483a303a6 0xa0425e844f0556 0x106425b41d386e2 0xdf41b8844f03a6))) (q (q (w 0x69c08181910bea 0xe0c1b185b283a7 0x118426a85f5062e 0x185a0eac3710d5a) (w 0x754268830507c6 0x12f40e984c509aa 0x40c0c881a70502 0x53425041038a1e)) (q (w 0x5360a684928323 0x40c0d382830481 0x40e0d3827b0a8a 0x69e20c841d0a39) (w 0x69c269841309a9 0x7561c6868883a7 0x12f210bc27d0979 0x1c3c32342338816))))) (q (q (q (q (w 0x7640e485368483 0x96e0228126848f 0x85a132c2810979 0x14c09a429b80ba) (w 0xb1e03082fc854b 0x134a16ec3e3071d 0x117c07d41a7834e 0x117c04b4303824e)) (q (w 0x21c096431781e6 0xd6e03085e6863b 0x3ae09380eb012d 0x4240934383809a) (w 0x5f41d94385808a 0xe5e33d82fe871b 0xbd211ac2370469 0xf5c312405780ae))) (q (q (w 0xefc16f85d6846f 0xeec0db84388763 0x8fa0dbc3d70ae2 0xb3c2d842218442) (w 0xd7603f835c8767 0xa3a1dbc0ad024d 0x72414743b9845a 0x7360e682fc8393)) (q (w 0xa3e19980a70655 0x13521ddc3770ba5 0xaec31b43bf8806 0x182215dc2fb05fa) (w 0x57c35d42fb85be 0xab614e82ac878f 0x160a1d6c3ad0599 0xf4e07880f50592)))) (q (q (q (w 0x25a045c08b0639 0xb5c1cc431d82ca 0xbf21edc6910afa 0xa5a1efc2ff05be) (w 0xf8e0b281f5047a 0x11221c2c15b0709 0x57c1c14145828a 0xfee02e84bc8707)) (q (w 0x98e13382630651 0x192a133c2a505f9 0x10da205c61f056a 0x14cc158442f8206) (w 0xc373868a8563 0x1a4c3488697055e 0x9b6136864e886b 0xfaa222c21b0491))) (q (q (w 0xf341d883ef09de 0xc409643eb8d3e 0xaa018c115021e 0xae07b80f502ca) (w 0xad41d2801d06a1 0x43e082836e81ef 0xffa0b2c46708d1 0x452106c327041a)) (q (w 0x6442754351806e 0xe961f585ee8323 0xf542b982b90631 0x1c4a15cc3ed07e2) (w 0x1994342844f076a 0x32437943198d92 0x9160af8244876b 0xfae262823108f1))))))))) (q (q (q (q (q (q (q (q (w 0xc62224c3570b69 0xc661c9850f072a 0x1544241825d09c1 0xc6018812888af) (w 0x24c048815f0029 0x1166052853c8123 0x116e012815d01e5 0x101c10d833107f9)) (q (w 0x92419486bc8663 0x1c142c243318662 0x10e2233c2a70ad2 0x11a62fa82a307aa) (w 0x87e07c821f01e5 0x137408083c10905 0xf5c2bb40ff81fe 0xbf401d86468203))) (q (q (w 0x16221e0c52d087e 0xe5437f43d7800a 0xc941b0834e88f3 0x1afc345861488f7) (w 0x5ba241c3950556 0x5be19283350cd2 0x1c1c1fa830f085d 0x11a415585fb069a)) (q (w 0xdee1bd83a0861f 0x11a418785630aa9 0x95c246851f06f6 0xc3e275825304aa) (w 0x10e4170843f0205 0x12b408143a187aa 0xca42038437085f 0x17ec08083a30aa6)))) (q (q (q (w 0xa8c31d82ab0752 0x17ba080c0510742 0x1b21d0c3cb0be2 0x1b632382af05ae) (w 0xea633986bf0545 0x33423b835f071d 0xdd4229435f89d6 0x18c065813e890b)) (q (w 0x2dc111812a8197 0x127a05bc009008a 0x4aa111c46d00aa 0x13e02781c105da) (w 0x112c20980bd0471 0x5cc1918169040e 0x6a42cf8099042a 0x77c26184a30996))) (q (q (w 0xa3412b824b03ba 0x4c412b828b04ae 0x2642ad81308133 0x10c41fe409984ae) (w 0xc3c36440bd8c86 0x69c211828b0462 0x1064275850f083a 0x42402f813e82d3)) (q (w 0x2b42e5844682e7 0x5cc06584430c72 0xfd41bc41a9819a 0x15cc29581ff0632) (w 0x1340c4808d011e 0xab422383550046 0x110c30f82b5004a 0x40c0d4813b020e))))) (q (q (q (q (w 0x11bc0b9847b050a 0x143c0a8848d02ae 0x13ac0aa847d019a 0x108c0a0841904fe) (w 0x14ba0e0c41d034e 0x11bc0e081dd80ce 0x55423e80cd02ae 0x9fc275850f0846)) (q (w 0xd5c2df41c18832 0x110c0d486390b7a 0x1994031805f0276 0x774081827f09d6) (w 0x108c2878419019a 0x14520d4c41d034e 0x15ac22141df86da 0xddc0ef8479072a))) (q (q (w 0x10740d385bd0226 0x3f420c86650a1e 0x168c31281fe8227 0x23c1b5857305d2) (w 0x1341908189011a 0x9422383550046 0x41c221861f056a 0x4fc07e811302e6)) (q (w 0x77427d81030352 0x9fc14282830cca 0x10740d3847b0832 0x8e2878423019a) (w 0xe5431386d70815 0x41c28a86850886 0x44c29886710212 0x14bc27d810300b2)))) (q (q (q (w 0x10740d384230276 0x75c14184df0a1e 0x13ac14284bd08de 0x145202cc41904fe) (w 0x75c20c84df0a62 0x1a5c0394113897a 0x44c1ca856d086a 0x11bc02c813f00a6)) (q (w 0xa14141850f0046 0x11ec20c827f09d6 0x108c066841d034e 0x16f40eb80aa8047) (w 0x8c0ae815908de 0xa1425e828309be 0x8e20c827f09d6 0x8c23e823502d1))) (q (q (w 0x9fc26f84bd0382 0x8e20c8283050a 0xf6202cc4190942 0x1ce38a854503f6) (w 0x2ae2a281fb0971 0x10cc1f286070545 0xc1c37b84070aea 0x1a040f481cb088a)) (q (w 0x7dc13683068227 0x44e3408113050e 0x9f40fd83d90979 0x604217413b83a2) (w 0xc1c203857905da 0x7b40f481e5044e 0x44c09d84eb050e 0x8c25082430846)))))) (q (q (q (q (q (w 0x69c1ca851503a2 0x199209dc419083a 0x13ac0a48099020a 0x12840f681eb08de) (w 0x69c1ca85150046 0x4ec3428419083a 0x26403984bc8133 0xe5428a813b0d0a)) (q (w 0x1064250841d034e 0xa8a039c1d10046 0x6942b3869f0c26 0x71405540998bf6) (w 0x108c08986850132 0x1284121841d034e 0x1cc0e880230832 0xce407b4099897a))) (q (q (w 0x40c21a8693064a 0x1cc20e81a70132 0xfa40e640998846 0x2ae15786310d22) (w 0x41405585ab09f5 0x11bc27581490cca 0x1cc04c81ed03d6 0x8c20c84a10846)) (q (w 0x148c116853e80e7 0x1284332827d09d6 0x26634280230832 0x2ae20c827d0321) (w 0x181415185490791 0x10740d380ab0132 0x41421185fb00e6 0x8c20c84a10cca)))) (q (q (q (w 0x10e42d282708133 0x181414382a307aa 0x168c1b540f78bf6 0x171419086650832) (w 0x10740d384230c26 0x128433281050486 0x26407b84190046 0x10740d3842309f6)) (q (w 0x26601184190486 0x1a4c319801d0b19 0x162c29740f78d22 0x108c20c80230942) (w 0x106425086650976 0xa8a089c0230156 0x44c07b413b87be 0x108c04c86310756))) (q (q (w 0x111c23981308133 0x1284211830b0626 0x69c1ca86db0832 0x2643328105083a) (w 0x8c20c84a100e6 0x16b42ed80bb0846 0x51c0df41138846 0x108c20c836108fa)) (q (w 0x10dc05086428293 0xe9c2d184050dee 0x11bc2b98149069e 0x90c211830100ae) (w 0x13ec16784a1020a 0x69c1ca85150226 0x2643328419083a 0x1cc1f840578046))))) (q (q (q (q (w 0x4dc05583fa80e7 0x128433281050a46 0xd5405d80230832 0x13ec02b80730736) (w 0x26420c84230226 0x1ce291866480af 0x64436e842b09f5 0x52c055846f097a)) (q (w 0xe5428a83930942 0x108c01186650832 0x2ae04c841d034e 0xe5428a810f0941) (w 0x8c04c86650832 0x10740d380570642 0x44e25d82fc8133 0x26427d82af0ad2))) (q (q (w 0x199402b83250156 0x128420e81a70846 0x18da02bc4190046 0xbdc1e087090d7e) (w 0x178204cc103055e 0x40c04c856908be 0x69c21180570157 0x1c2c2e04057883a)) (q (w 0x15e02b850e826f 0x5c419380d10b59 0x1be373806f00d6 0x4ea0a4c15b02e5) (w 0x176c192813b855e 0x9ac137800c82b3 0xe6c050835482bb 0x3aa050c3f907fa)))) (q (q (q (w 0xa7c23340eb82be 0x60615783c082d3 0xe120c8c6af034d 0xcf405b41a5816e) (w 0x1b1a05bc109070a 0x16ba0d4c4750046 0x6fe29982a3054e 0x11ba088c111034d)) (q (w 0x69a0e0c4a10296 0x9fc24941c587fe 0x9ec1ca82d88397 0x77633a84c8839b) (w 0x11da0efc3d7034d 0x15ec23841a98352 0x7ae10481a683cb 0x69a0fdc20b034d))) (q (q (w 0xe540d341ff87fa 0x8261f9840e840f 0xe62105c53b034d 0xfdc0d3421587e6) (w 0x8c61fa81a6845b 0x69a11cc3f30659 0xc940d34243880a 0x9c61f9832e8497)) (q (w 0x84a145c327034d 0xfcc108421387e6 0xa362e381a68423 0x69a14fc3f305e5) (w 0x149c0d342f38c0a 0x1de03b81a6860f 0x69a187c491034d 0x180c0d34319866a))))))) (q (q (q (q (q (q (w 0xc961f985f88647 0x69a193c655034d 0x19cc0d3432d8cd2 0xcd636081a6865f) (w 0x69a19ec68d034d 0xd640d3436b8a52 0xdb633081a686b3 0x74a1bbc6f7034d)) (q (w 0x40c0d341d387e6 0xde635881a68207 0xf6a1c9c3f30801 0x9b40d3439587e6) (w 0xe6633c81a684db 0x69a106c20d034d 0x2ac0d343318662 0x40608081a68157))) (q (q (w 0x69a1bdc37b034d 0x2640d3439b8906 0x28605081a68133 0x69a1d3c3a9034d) (w 0x2f40d3406f80de 0x5660ac81a6817b 0x69a0b7c16f034d 0x7340d343a988f6)) (q (w 0x736210843c834f 0x45604d81150255 0x1a1a1e4c0530abd 0x1b821eac2730b36) (w 0x9fc26043d7853a 0x50c0e543d98926 0xf96008829687b7 0xf5415180df0881)))) (q (q (q (w 0x151c21c829705d2 0x9b6139826d00ee 0x8ec1ea83430411 0x9cc13683e5086e) (w 0x1304240847508c2 0x5340a181470296 0xf62104c1410926 0x9b623a814702aa)) (q (w 0x5460a883db0981 0xd0e0a5815707b1 0x9140b982ad0949 0x108c01480cd06c6) (w 0x1140e342458bea 0x1332156c13f011e 0xc7431985a1082a 0x1a1c2a3804b0c5a))) (q (q (w 0xf8c1f284d50476 0x534260827304fa 0xd0c2308029048a 0x9b40a884810bea) (w 0x82421142458282 0x151c074804b063a 0xf9411d83d50d0e 0x5040a684c104e6)) (q (w 0xedc2524209848a 0x1fc02f80630cb6 0xede066842280ff 0xf6603f83d5827e) (w 0x144340840d01f1 0x42408d81c7050a 0x9fc059857307b2 0x18440cc80f087b3))))) (q (q (q (q (w 0xe1413a8277038e 0x1fc04683d9025a 0x474028845a84eb 0x71c09f865b0232) (w 0x1fe03f8275008a 0x3c421b81990441 0x11408c811d038e 0x9fc04a808f055a)) (q (w 0x111c211407f80fe 0x49c079804d023b 0x71c32d84a5015a 0x1fe03f805f00c6) (w 0x196c2ea85df0c21 0x82403f8025004e 0x120203fc2450282 0x1fe03f815182a2))) (q (q (w 0x11d413f81550981 0x51c249420980fe 0x1fe03f84750412 0x9fc03f80c108c1) (w 0x3040ab84c08183 0xf4a03fc07f08c2 0x1302060c2a10682 0x3c40e3814d0022)) (q (w 0x53426040118282 0x4642a382ad02af 0x25402280110162 0x460a88141011e) (w 0x129426080cb0299 0x47c08c80ad052e 0x8260a880450282 0x504104811d01f5)))) (q (q (q (w 0x151a043c08705d6 0xe140e3411d84d6 0x22c08e84c1029a 0x50407d80f108be) (w 0x5041ea408b82a2 0x133c17481b28443 0xdd4160842d0546 0x1324149828501f2)) (q (w 0x95c1108109038e 0x13040a68283097e 0x14cc2b9854709a2 0x23404580b30162) (w 0x135c0a08011010e 0x1292008c15100fe 0x133a045c05f00c6 0xc9c2648321090a))) (q (q (w 0x18fc0e983af06aa 0x5c0d180f90586 0x1fc26b80190036 0xa5c0a8867f098a) (w 0x660a0814d0982 0x100c267836d0a1d 0xec2648375085a 0x135400c84a50072)) (q (w 0x534260829704a6 0x14cc2b984d10116 0x1fc26b80b3015a 0x5040a880110106) (w 0x27c00b84a48033 0xc0c078801b806e 0x5440a080870032 0x47437c40198022)))))) (q (q (q (q (q (w 0x20e0a88141012e 0x1fc26b81d30221 0x94c25f84c90926 0x20c03e829702c6) (w 0x129404f814d0982 0x5c00c8151038e 0x20e008814101e2 0x49c043c1d30205)) (q (w 0x114030803701b2 0x5c041800900be 0x440a8814101e2 0x20e2a38156802f) (w 0x640a08209012d 0x2c40414019802e 0x2b4045801902a2 0x460a88011002e))) (q (q (w 0x151c33f83170259 0x5440a0823b047a 0x103200bc0ed01ce 0x66046808f0ae6) (w 0x49c04c806703bd 0x64045810706ba 0x13042ae814d050a 0x13540268413002e)) (q (w 0x5440a08361088e 0x108c00880ed01ce 0x46406584a4802f 0x5040e380f3015a) (w 0x5340a88045002e 0x54402586870982 0x6e413c40198022 0x23414181170df2)))) (q (q (q (w 0x5340e3805f0212 0x54403f81410512 0x4406f8019002e 0x23400d81248107) (w 0x8ec11e85470cfe 0x6e06f81510282 0x4400d80830981 0x6ec32e401b8032)) (q (w 0x5340b9829307c2 0x14cc2b9861109a2 0x23c0e881990602 0x4403f84d7011a) (w 0x3cc059821f0032 0x54400b81410036 0x20c045814c8107 0x50400d80f3015a))) (q (q (w 0x108a041c151002e 0x13042a3808d0e1e 0x6c00c821f0106 0x108a04cc0170282) (w 0xdc02782a30882 0x23404c84a50072 0x1a1c2a3867f012e 0x2b404184c1047a)) (q (w 0x6c079821f0166 0x50400880170032 0x19ac26b401182a2 0x40c093401780fe) (w 0x13040a6808b015a 0x504129867f0806 0x660a8807f09ae 0xa8c2528039009d))))) (q (q (q (q (w 0x50409280b3015a 0x6431e401b82a2 0x3d4093801987a6 0x22c06380ad00ce) (w 0x19fc260823f029a 0x5040bf80170036 0x3d200bc4d502a2 0x22c03380c70032)) (q (w 0x9ac1b884c1029a 0x2c437c8127043a 0x5440a080170c22 0x3bc038401789aa) (w 0x27c053867f052e 0xdc0a684a50982 0x5440a080170cb6 0x20401380250052))) (q (q (w 0x2f200bc01100f6 0xe141b886b3077e 0x37406681c7018e 0x13040a6865b027e) (w 0x504129867f04c2 0x940a8807f09ae 0x6600b8011004e 0x4fc06e86f5038d)) (q (w 0x940a881410cb6 0x6e00c80170022 0x53426080e307c9 0x4400c81410036) (w 0x7fc08584588073 0xb9c151833f061e 0x50434381ef0126 0x3041b2404f82a2)))) (q (q (q (w 0x494147804f0056 0x1132015c14102a2 0x40c1d482a30a66 0x9c01281d30056) (w 0x5342608019002e 0xe400880290036 0x12c34383d2802f 0x5440a08017009a)) (q (w 0xe400d814d0982 0x3a42a38296802f 0x960a881410162 0x12c0428687052d) (w 0x13040128017025a 0x4400c801b029a 0x1182008c1510282 0x4613680110686))) (q (q (w 0x83a00bc0870845 0x6610d8437049a 0x2a00dc0570d71 0x3a012c23b047a) (w 0xc232400f8296 0x19f4164834c8053 0x5540a7402b811e 0x86410840398352)) (q (w 0x115c2c084ec809f 0x1c6082820480af 0x1ee0b485350ced 0xbe203fc533058d) (w 0x562041c0610a66 0x49a043c3950b42 0x96a045c035007e 0x794111409982be)))))))) (q (q (q (q (q (q (q (w 0x136202ac13500aa 0x76a02bc05708ae 0x133c235850d030a 0x64420f409f8a26) (w 0x31e0e684a48183 0x143c0368207073d 0x108c1a3834b019e 0x740c8850e80db)) (q (w 0x28c03680d50696 0x3fc098406d8846 0x3ce0b081268197 0x42036c1d300d9) (w 0x168409d410b883a 0xd1c1e086570482 0x10740ee41118696 0x1a4c140827d044e))) (q (q (w 0x12cc20d8313042a 0x63a08bc29f0542 0x7414081198d26 0x32c13e847e823b) (w 0xfc04c8119023a 0x45c18f806105fe 0x1a2c00e80d50966 0x85405185430176)) (q (w 0xccc19b82a100da 0x108c1a3834b053e 0x32c348841a8197 0x32e0368423042a) (w 0x60c1c886a908c1 0x45c1528086822f 0xa0425e827b03c2 0x45e125807b0782)))) (q (q (q (w 0xc06a810d0132 0xd2c2a180cb0146 0x46605d8423068e 0x4760b282810465) (w 0x2ec08680990232 0x28c00180d50a86 0x64c140818c8133 0x56404382c501f6)) (q (w 0x59c15283c10006 0x26403f811d04f6 0x92c2a183470176 0x354211834b0196) (w 0xe8a043c0a30006 0xf04140818d0d8a 0x2e403f817d023a 0x1fe125807b0006))) (q (q (w 0x27a04cc69d02c9 0x12f202ac1e100aa 0x118c27440998132 0x97c13480550132) (w 0xbfa02ac4bd04a6 0x4ac0238203005e 0x1ec08b828100aa 0xd6a017c10d0496)) (q (w 0x37403f802f0a66 0xd1c05d808701b6 0x92c2a1806d0696 0xc06a84230196) (w 0x8b4128402f8146 0x143c2be80290082 0xb9c1bf82690502 0xa94086824b05fa))))) (q (q (q (q (w 0xb4c17382f68053 0x2ec01780290702 0xd2c065824b0a86 0x1cc35c40298846) (w 0x15629186b8805f 0x2ec2a18029005d 0xd437d82a28053 0x14cc030808305a6)) (q (w 0xd620c81c0805f 0xa40a08011005e 0xd2c051800301aa 0xa621180cb0496) (w 0x3e00780cf08e5 0x3c09a8053072d 0x1b41a580a30176 0xac421180290a86))) (q (q (w 0x31c21180cb0496 0x92c01481110146 0x8c007c4230196 0x1184290822e8053) (w 0x129403582fd0626 0x3c05180d30696 0xa611a80290846 0xd2c17e830106bd)) (q (w 0x3c05182f10952 0x1352014c4230052 0x1862a2802f85ba 0xc0425e80590d92) (w 0x143c0978181050a 0xa6014800f068e 0x1b6014869905b5 0x302039c2a10655)))) (q (q (q (w 0x7c039806d04e2 0x28c01480d7003a 0x3c1db800f04fe 0xa61a58422803f) (w 0x7c014813d05fd 0x92c21a401f801e 0x10742108423087a 0x3c051828502e2)) (q (w 0x108a014c01f0022 0xa6007802901a6 0x6fc32283370115 0x9fc21380390622) (w 0xd2c17f82fd07be 0x1ac00f81410d32 0x3c1db800f0052 0xd241b08500801f))) (q (q (w 0xa605e8124803f 0x143a01cc16101e6 0x2cc01c406b8bb6 0x7fc139826b0822) (w 0x440ee40398c86 0x3c035406d8926 0x2f2035c00301b2 0xc0c12f843f0836)) (q (w 0xb4c0b0812501e6 0xdc00f40738092 0x39c072844700e6 0x364007806b01c2) (w 0x7fa035c00301aa 0xc413986430b26 0x58408681d30206 0x5c079407386c2)))))) (q (q (q (q (q (w 0x38403984470092 0xc06a80d9068e 0x704291407380d6 0x150c20c86b90cca) (w 0x66c37580bb00da 0xc06a80e3004e 0x1fe11c810280f7 0x11c022827d0401)) (q (w 0x1ec3748599024a 0xc06a816101c6 0x3ec2ca802480f7 0xc06a816100f6) (w 0xc9420d407b80e6 0x10c17082a30206 0x6d436980750256 0x58414b81e3008e))) (q (q (w 0xb34155850e8107 0x4ac024831b0546 0xf8c0ce81d30206 0x36414b80830016) (w 0x37c039806b02c2 0x1ec05980b101ba 0xeb2024c00301aa 0xc6c2cc850f0556)) (q (w 0x19941d9846e8107 0x150c20c8713089e 0xef420e8334810f 0x21c16a804305de) (w 0xa8c036831b00ea 0x97c13980bb0106 0x2c4059811f04fa 0x364035807301ba)))) (q (q (q (w 0x1ec091800301aa 0x10e024825f0c86 0x113c33285a308a5 0xe419084190e26) (w 0x74c12f827300da 0xc7401d85590786 0x10c0fa8033011a 0x9cc1378599023e)) (q (w 0x2ec03d80dd0092 0x1ac00180d502c2 0xe6043806c8067 0xe420e83790a1d) (w 0x9c0d0819500da 0x166408d802501f6 0xe6086816104de 0x1ae41b685310e25))) (q (q (w 0x12f435081d30a1e 0x79c021c29703a2 0x58411e83e3052e 0x2c36980428093) (w 0x9f408180310162 0x10e0b083e5083a 0x58406f80170061 0x1cc0198039021a)) (q (w 0x2ec00180d500d6 0xf401c80490086 0x1cc019803f021a 0xc06a80d90176) (w 0x6c1f2403380d6 0xe62cc816104f6 0x74c02381030259 0x166401c80df004a))))) (q (q (q (q (w 0x81c355402582c2 0x5f428781d3066a 0x9ec107829704e6 0x940be823d03ee) (w 0x354035803302c2 0xd12012c00301b2 0x3c371403383e2 0x106427840398bb6)) (q (w 0xfe0298144807b 0x10e1038623074d 0x81c01c832d0869 0xf601e84c2808f) (w 0x83c103817d0041 0x1262b983ee8043 0x17f2035c28b02d9 0x1aa036c2a3074e))) (q (q (w 0x1a12035c34f0c36 0x1ce332838b06ea 0xce1e68033034d 0x50417d81fd07dd) (w 0xc8c1d8803300e6 0x81c34f8327079a 0x10e412786fc8067 0x1fc19380330796)) (q (w 0xd5434f80130312 0xcbc1d386e70322 0x1a5c0c5839b06ae 0xc002861b056a) (w 0x61c1c34013840e 0xe742a081ab05b2 0xa740db81aa8067 0x1b2430b844e80e7)))) (q (q (q (w 0x6840cf80f10282 0xde403983870756 0xd540fd809d0066 0xd5c145820d038a) (w 0xb54035816d07ae 0xf4419182df05a2 0xbcc036829d0d3e 0xa32019c013040e)) (q (w 0x81c004828b02de 0x83c1c6802080d7 0xcd40be866e8043 0xa7434f81af0042) (w 0x81c19e824b00da 0x86009806b05ca 0xe9c036824b069d 0xb8c1e2802080db))) (q (q (w 0x1b410383cd05ca 0x104191801300d6 0x1a7c009806b02da 0x86019820700da) (w 0x892019c15b0c99 0x642020c3a50742 0x4e009801d056a 0x192a00ec67b0af9)) (q (w 0x8c268406b855e 0x601e800080db 0x9201ec12f01fd 0x1fc35940258012) (w 0x1d6103833c80e7 0x1ee02582770259 0x1fe008814700b1 0x1fc008841908f9))))))) (q (q (q (q (q (q (w 0x33c012817480ff 0x10642d183888107 0x47c07583570602 0x3c408d80f90a9a) (w 0x8f413983b50106 0x1fc0fa83e3004e 0xa8a013c1410022 0x23404a804d0882)) (q (w 0xc405980e901be 0x1ec0064083852e 0xa9c03c407b815a 0x4ac02680450546) (w 0x37c387835106a6 0xc404180b301da 0x9f414b823b00f6 0x9bc25a407984e6))) (q (q (w 0x1e4342407b84d6 0x21e0a0807f004e 0x45404d80370105 0x8ec003804b0256) (w 0x21c1ba86d5052e 0xdc4013814100fe 0x29c077834e806f 0x12c08a86f9062e)) (q (w 0x2406480ad001a 0x10241a88090801b 0xa8c2fa8533009a 0xd4c1e3833300e6) (w 0x1a9a025c031069e 0x12c22380ef08be 0x14cc04b40318062 0xca2025c12100e6)))) (q (q (q (w 0x20c19a83510b86 0xd3c11c804b00f2 0xc405980ed01d2 0xa5c11d800d0a7a) (w 0x940bb86528063 0x8ec0068031019e 0x9c0a0807f052e 0x4140388358801b)) (q (w 0x17242534031894e 0x190c018807a8097 0x9bc21d815d0daa 0x34129827304d6) (w 0x9ec0138011006e 0xc606785b6801b 0x8a41c982bb0205 0x26c092837d014a))) (q (q (w 0x2040428089088e 0x2c406483b501ea 0x117c2bf8102806f 0x84c1c9822880e3) (w 0x4b41b185f500e2 0x9402280f5024a 0x2c4018803702f2 0x1fc13d85a70476)) (q (w 0x7bc01381410022 0xc840e24025801a 0x1c1ba810b0096 0x574321807b0652) (w 0x97c139826b0876 0x9c00681ef004a 0x42003c1430b7a 0x1e003800d80b2))))) (q (q (q (q (w 0x7e297801f0071 0x9fc00380350021 0x36097800c800f 0x1e006800708b9) (w 0x23c049819b0059 0x9608481a4801b 0x1292013c5870545 0xdbc267402d8046)) (q (w 0x132426280130642 0xad401181d306aa 0x4fc07e858d0a1e 0xb4031815b01a6) (w 0x1341768126805b 0x1241f882bd0546 0x86409240318ae6 0x9c018804d079e))) (q (q (w 0x2b405786e4804f 0x1f405083f08063 0xcec0948127009e 0x2a41ae80270672) (w 0xcc141815b0062 0x9e068834f020e 0xd5c30b80230989 0xa2a018c007069e)) (q (w 0x19c018803583a6 0xc601680d10066 0x1b401a8027056d 0x34401980670062) (w 0xac0064027805a 0x1d41bb83dc801b 0x5ec0e983ed041e 0x54165808902fa)))) (q (q (q (w 0xd341898137062a 0x74c0148384802b 0x7e40f9800b016a 0x4240048015011a) (w 0x524066800d0ae6 0x56c001805f008a 0x56c22f80b68017 0x1b240118060802b)) (q (w 0x3418080150016 0x9fc141815b000e 0x17c0018285097a 0x9c0a480cd008a) (w 0x92c00b80248017 0x56c005800f03a6 0x2e0138149019a 0xc03282b30cc5))) (q (q (w 0x3610380408007 0x54c2a483a90545 0x176423080bb03da 0x95412c83e708ea) (w 0x15142de86b909aa 0xda426a400f8036 0x123c02b854509ae 0x3c00d812f08fe)) (q (w 0x3e21181d3007a 0x3c25e805d03a9 0x4e2007c12f08fe 0x92c03b837706ae) (w 0x152c18082b9071e 0x18440f4822b0756 0x108c00b8399046e 0x1094342401585e2)))))) (q (q (q (w 0x1ae400bc54509aa 0x74c007812f002a 0x4bc143400f8036 0x1c211400f801e) (w 0x3e332800f000f 0x5605d80210845 0x13f2011c4490071 0x136c27d84c50a9e)) (q (w 0x2fc23e402589c6 0x113a013c131088e 0x6f42cb4029801e 0xc2c2b480510662) (w 0xb60b586908057 0xac17e81cf0db5 0x2ac14880430a96 0xa1c2118039055e))) (q (w 0xa60e98029025e 0x3e014800f0049 0x1382012c2af0225 0x18ac2d6402b8892) (w 0x41401285690496 0xa40e980390056 0x1c3328423001e 0x1f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1841990940500246534),(1,8634116671819178164359),(3,33),(5,118208171581585),(6,9335137998015349506162),(7,1085494516675723295),(8,442401),(9,1058472920454586482),(10,129208119345175),(11,9298023754309808078880),(12,1139544860908740754),(13,16174759991),(14,70730683811605593160007818),(15,1040449725315358862),(16,1058472920454709362),(17,8523364149781540331552),(18,571993285587427803139313762335),(19,537330964339471369891859390490),(22,69823804979453880693768326),(23,4169324484366300471328),(28,127008090284239),(31,644050484533125145),(35,8671010164368804790386),(40,139102785249468),(42,837719560617713686),(44,450590),(53,8855477611153885683919),(55,571996912696964135681015406706),(59,9335020892325443477618),(85,1085494518622118002),(123,8523413693780991525032),(128,626470506182407361891413753970),(135,3948013104425213583391),(184,124804368777350),(200,1058472919313989746),(214,1085496717980688557),(228,23878683261842879380979743),(229,12952453150),(233,115),(245,102816485367922),(259,129208120270962),(261,842271545871089778),(262,1017931725836279922),(267,1581102),(279,1302574),(280,134705409843314),(282,12886147129),(289,139104664330354),(291,34155069282441135797829663),(292,98968060395688),(293,118211795902578),(305,1139535512979595432),(306,1531950),(307,7674777888639838052374),(325,118211661160562),(330,8855477611149120323718),(332,12470512451469814947858),(333,106108173934607),(340,1040448076048335047),(351,414381198463688735),(366,4464621016580431929376),(377,1139534964968824946),(387,1058473471284658290),(396,124259109585010),(436,37783396389389903293841439),(437,1017931175476478066),(443,1139528917520367730),(445,1139527816330846322),(449,4462667441652123926058495919726737),(463,1040455772025503878),(468,968391028141899890),(473,481935193209561105),(476,292764215570333719),(477,50032745603101),(482,1058470170803527819),(484,113812741693455),(501,62265288029301453409869856),(523,87),(529,214),(532,7969961796231957798986),(538,8523413693781327339694),(543,1040449725382910154),(547,119311441690777),(551,1687630),(554,30238650343438),(564,9335137985368885264541),(594,80273610948662),(598,8634116676221453066444),(599,481935193209561117),(606,1425454),(639,3357663238224448061471),(647,230),(657,409860003831472150),(663,1040449725315334286),(667,508942495779250208),(668,1040450275608043655),(673,1294366),(674,1572928),(683,8855414550312466382990),(690,3947959051882494025745),(692,132505379938511),(697,132505379938449),(711,1085494517279621265),(726,1040449725517127830),(733,927828388281180175),(734,1277980),(744,14563377184),(750,109408990912586),(756,5132046386646391757549858316468368),(757,1139544860908806301),(765,1085494518957662409),(779,62128313196576),(785,1085496717980852429),(792,1044962122311327951),(800,1053960524197863574),(805,1080990919330308294),(812,1695943),(815,563016479981961241),(818,90),(822,78617229123610),(833,932325396946477110),(834,2064508),(840,1040455773166624934),(847,129207784546474),(849,355810211233259542),(850,2914833287466285522969),(860,1523770),(865,105563720712225),(868,1966192),(869,131955220422710),(870,102262634700827),(876,563012081935835168),(877,72846414748457629229113520),(887,292759816382890001),(888,680086977596620831),(905,1917034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x7a014c66d0aad 0x3c364402b80a6 0x114414c810e8063 0xbd41b9805b0002) (w 0x30c28a82cf057e 0x135402a8015018a 0x113c18284170962 0x17741a940018d72)) (q (w 0x185c29180bb06ae 0x2ec01084cf059e 0x1ae400084190a46 0x74c332844f0846) (w 0x1ac01c40018062 0x7400480d48063 0x1a4001852f003e 0x2632c80288007))) (q (q (w 0xc3416e802709a9 0xc25e80250602 0x1964364812f0012 0x199408284230072) (w 0x196401c864b040e 0x74c00784230d72 0x143c00385450002 0x12fc27f82168003)) (q (w 0xbd2001c4c9098a 0x5428a82cf0536 0x1b2436683050262 0x6c20c844f0cca) (w 0xe001841d0006 0xe3a004c1710059 0x92007c1350792 0xe41ab838f0602)))) (q (q (q (w 0x1ae400184230cca 0x32406780088007 0x143c00380028013 0xc0e580590007) (w 0x560b882948007 0xe7a00dc1c30bd1 0x70c21a401d8386 0x9e0e180f6804b)) (q (w 0xe2014c1c3008d 0x402c402d80de 0x424980338006 0xd611780018006) (w 0xd40e980290845 0xa8425640378a1e 0xc416e802d0602 0x62018c4d509a2))) (q (q (w 0x90c1bb85ad01a2 0xb401240198496 0x5c01880ab0032 0x12fc0e984230992) (w 0xd401980030982 0x4401b80010a1e 0xc26040198066 0x1b2c01740258066)) (q (w 0x9400c8033005b 0x4401984d1006a 0x159423040258066 0xb3c1dd84810016) (w 0x5c006822f099e 0x12fc26284230992 0x6401980030982 0x9428781d30002))))) (q (q (q (q (w 0x9ec000c0330022 0x2e0f580008007 0x2006c1b10001 0x9a400040118416) (w 0x661328000802f 0x2012c2830001 0xf14000402f849a 0xce13180008063)) (q (w 0x201ac1ad0001 0x17ac0004037841a 0x18c40cb80268003 0xb5c01840278d22) (w 0x81c155801c8063 0x35201ec1d30032 0x4c1038021006e 0x130435284e28083))) (q (q (w 0x108a021c477092a 0x10628781d30082 0x10e36180430031 0x1b2400c82470059) (w 0xb600c86c907d6 0xaac2fd82310699 0x6000810108d2 0x12bc2de801706f6)) (q (w 0x1c4c22780ab0cca 0x10421181d3005a 0x11f2016c0430d86 0x10602e841908aa) (w 0x11d426a865f0991 0x113c00c86850082 0x150c287802d0d86 0xbc1bb402d804a)))) (q (q (q (w 0x130405f800e805f 0xd5c157849508ee 0x6436485370072 0x142007c02d046a) (w 0xbe0e98569005e 0x4400e83190551 0x922008c1d30032 0xc1c0c8800b032e)) (q (w 0x4400282b306d6 0xc4c01f82fc800b 0x2e20c847d08de 0x2c230831304cd) (w 0x19642a286ef001e 0x2e01684230032 0x16b4320824b06cd 0xa401c800b0176))) (q (q (w 0xb40e980190846 0x94361850f0a86 0x3434f400b8006 0xbcc01e80150546) (w 0x74c1038013006e 0x113c36c8684801b 0x1b243328029001a 0x143c0e980190846)) (q (w 0x113c3788020801b 0x3e0e980190846 0x9c31180310009 0x641038035001e) (w 0x150c287800d03a6 0xee409a4005800e 0x91c0ec844f0056 0x2c2a284230d92)))))) (q (q (q (q (w 0xa2c2d6400d8032 0x7c01d86830012 0x108c00581d3087e 0xc04365830908c2) (w 0x130426a84d105ba 0x6a004c019001a 0xbc36d803303f2 0xe422383610202)) (q (w 0x2ac0058019004e 0x163c234400d83a6 0x1234237801700ee 0x72425781d103ae) (w 0x1c4c3328419089e 0x2c0e98019001a 0x108c2a28009000a 0x5c03b8000801f))) (q (q (w 0x3426284af0902 0x133c0e9800b0156 0x3c21184c9000a 0xe0c22340018012) (w 0x2ec1d484290ae6 0x123423780fd0d46 0x12bc1d9813303a2 0x6402e81c9059e)) (q (w 0xdd420c800b03a6 0x113c2e88038801b 0x19943428375001a 0x74c05585450e26) (w 0x108c00280010012 0x12942238538801b 0x4a4022804d015a 0x118407e815f0256)))) (q (q (w 0x16ec26283b30266 0x2ac011800b0032 0x120421184c903a6 0xdd41b4825304ba) (w 0x133c26a84d70992 0x24000800d0982 0x1c2a1850f000a 0x3004a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h59 h91 h95 h97 h109 h112 h114 h124 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1231,Z2965,(R (R u1 Z18 1) u2 2)⟩,⟨Z385,(R u127 (R u95 Z1594 95) 127),(R Z3944 u91 91),Z385⟩,⟨Z622,Z2011,(R Z4122 u124 124),Z622⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2377 u109 109) u112 112),(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R u63 (R u59 Z3036 59) 63),(R u65 Z130 65)⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),(R Z3979 u124 124),(R u65 Z446 65)⟩,⟨Z715,Z2064,Z715,Z715⟩,⟨(R u82 Z1012 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1444 u91 91) u124 124),Z3488,(R u65 Z239 65)⟩,⟨Z519,(R u98 Z1836 98),(R Z4035 u91 91),Z519⟩,⟨Z777,(R u98 Z2161 98),Z777,Z777⟩,⟨Z1126,(R (R Z2748 u119 119) u125 125),Z1126,Z1126⟩⟩,⟨⟨Z330,Z1532,(R Z3901 u91 91),Z330⟩,⟨Z595,(R u98 Z1936 98),Z4064,Z595⟩,⟨Z815,Z2253,Z815,Z815⟩,⟨Z1202,(R (R (R Z2883 u55 55) u64 64) u184 184),Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,Z3001,(R u65 Z28 65)⟩,⟨Z398,Z1606,(R Z3951 u109 109),Z398⟩,⟨Z646,(R u48 Z2031 48),(R Z4132 u109 109),Z646⟩,⟨Z953,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z953,Z953⟩⟩,⟨⟨Z185,Z1337,Z3087,Z185⟩,⟨Z455,Z1778,Z3988,Z455⟩,⟨Z720,(R (R Z2111 u97 97) u109 109),Z720,Z720⟩,⟨Z1043,Z2679,Z1043,Z1043⟩⟩,⟨⟨Z282,(R (R (R Z1470 u31 31) u61 61) u157 157),Z3553,Z282⟩,⟨Z542,(R u98 Z1840 98),(R (R Z4040 u91 91) u109 109),Z542⟩,⟨Z785,Z2205,Z785,Z785⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2755,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z336,Z1536,Z3912,Z336⟩,⟨Z605,(R u98 Z1943 98),Z4075,Z605⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2297 u47 47) u61 61) u173 173),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1215,Z2904,Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1283 u91 91),(R (R Z3017 u114 114) u124 124),(R u65 Z116 65)⟩,⟨Z402,(R u95 Z1634 95),Z3962,Z402⟩,⟨(R Z668 u109 109),Z2044,Z4157,(R Z668 u109 109)⟩,⟨(R u82 Z997 82),(R (R (R u48 Z2461 48) u64 64) u176 176),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1400,Z3222,(R u65 Z225 65)⟩,⟨Z497,Z1790,(R Z4013 u124 124),Z497⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z2145 98),(R (R (R Z747 u31 31) u47 47) u143 143),(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨Z1069,(R (R Z2697 u114 114) u124 124),Z1069,Z1069⟩⟩,⟨⟨(R Z296 u66 66),(R Z1498 u125 125),Z3706,(R Z296 u66 66)⟩,⟨Z551,Z1881,(R Z4046 u91 91),Z551⟩,⟨(R u48 Z793 48),(R Z2220 u123 123),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1182,Z2787,Z1182,Z1182⟩⟩,⟨⟨Z347,Z1541,Z3917,Z347⟩,⟨Z612,Z1958,(R Z4099 u124 124),Z612⟩,⟨(R u82 (R u65 Z866 65) 82),Z2329,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1223,(R (R Z2910 u119 119) u128 128),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R u63 (R u59 Z3025 59) 63),(R u65 Z126 65)⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),(R Z3971 u109 109),(R u1 Z420 1)⟩,⟨Z702,(R Z2059 u112 112),(R Z4163 u124 124),Z702⟩,⟨(R u82 Z1007 82),(R (R Z2539 u97 97) u114 114),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1418,(R (R Z3227 u125 125) u128 128),(R u65 Z232 65)⟩,⟨(R Z510 u66 66),(R u98 Z1826 98),Z4019,(R Z510 u66 66)⟩,⟨(R u95 Z762 95),(R u98 Z2154 98),(R u95 Z762 95),(R u95 Z762 95)⟩,⟨(R u82 Z1113 82),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z310,Z1510,Z3895,Z310⟩,⟨(R Z564 u91 91),(R (R Z1900 u97 97) u109 109),Z4050,(R Z564 u91 91)⟩,⟨Z804,(R u48 Z2229 48),Z804,Z804⟩,⟨Z1191,Z2795,Z1191,Z1191⟩⟩,⟨⟨Z352,Z1548,Z3928,Z352⟩,⟨Z616,(R Z2006 u111 111),Z4110,Z616⟩,⟨(R u82 Z903 82),(R u48 Z2345 48),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1227,(R (R Z2959 u123 123) u125 125),Z1227,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2966,(R u65 Z24 65)⟩,⟨Z389,(R u127 (R u95 Z1595 95) 127),Z3945,Z389⟩,⟨Z628,(R u48 Z2016 48),(R Z4128 u109 109),Z628⟩,⟨Z917,(R (R Z2378 u109 109) u112 112),Z917,Z917⟩⟩,⟨⟨Z139,(R u82 Z1331 82),(R u63 (R u59 Z3037 59) 63),Z139⟩,⟨(R u65 Z447 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3983 u91 91),(R u65 Z447 65)⟩,⟨Z716,Z2088,Z716,Z716⟩,⟨Z1021,(R (R Z2645 u119 119) u123 123),Z1021,Z1021⟩⟩,⟨⟨Z244,Z1447,Z3489,Z244⟩,⟨Z524,(R u98 Z1837 98),(R Z4036 u91 91),Z524⟩,⟨(R u48 Z781 48),(R u98 Z2163 98),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1129,(R (R Z2750 u119 119) u125 125),Z1129,Z1129⟩⟩,⟨⟨Z331,Z1533,Z3903,Z331⟩,⟨Z599,(R u98 Z1937 98),Z4067,Z599⟩,⟨Z817,Z2258,Z817,Z817⟩,⟨Z1210,(R (R (R Z2884 u55 55) u64 64) u184 184),Z1210,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1271,Z3010,(R u65 Z29 65)⟩,⟨Z399,(R (R (R Z1629 u31 31) u64 64) u160 160),Z3957,Z399⟩,⟨Z650,Z2040,Z4145,Z650⟩,⟨Z962,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z962,Z962⟩⟩,⟨⟨(R Z190 u66 66),(R u59 Z1350 59),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z190 u66 66)⟩,⟨Z459,Z1780,(R Z3998 u109 109),Z459⟩,⟨Z721,(R (R Z2112 u97 97) u109 109),Z721,Z721⟩,⟨Z1053,Z2680,Z1053,Z1053⟩⟩,⟨⟨Z287,(R (R (R Z1471 u31 31) u61 61) u157 157),Z3582,Z287⟩,⟨Z543,(R u98 Z1841 98),(R Z4042 u91 91),Z543⟩,⟨(R u48 Z786 48),Z2211,(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u95 Z1160 95),Z2781,(R u95 Z1160 95),(R u95 Z1160 95)⟩⟩,⟨⟨Z341,Z1538,Z3913,Z341⟩,⟨Z606,(R u98 Z1944 98),(R Z4077 u124 124),Z606⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2299 u47 47) u61 61) u173 173),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1217,(R (R Z2906 u119 119) u128 128),Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1287 u91 91),(R u63 (R u59 Z3019 59) 63),(R u65 Z117 65)⟩,⟨Z403,(R u95 Z1637 95),(R Z3964 u91 91),Z403⟩,⟨(R Z669 u109 109),Z2047,Z4158,(R Z669 u109 109)⟩,⟨(R u82 Z998 82),Z2488,(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1401,(R (R Z3224 u125 125) u128 128),(R u65 Z226 65)⟩,⟨Z498,Z1791,(R Z4014 u124 124),Z498⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 Z2148 98),(R (R (R Z748 u31 31) u47 47) u143 143),(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1070,(R (R Z2699 u114 114) u124 124),Z1070,Z1070⟩⟩,⟨⟨Z300,Z1500,Z3756,Z300⟩,⟨Z556,Z1882,(R Z4047 u91 91),Z556⟩,⟨(R u48 Z795 48),(R (R Z2221 u111 111) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1184,Z2788,Z1184,Z1184⟩⟩,⟨⟨Z349,Z1542,Z3919,Z349⟩,⟨Z613,(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z4104 u109 109),Z613⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2330 48),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1224,Z2912,Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1323 82),(R u63 (R u59 Z3029 59) 63),(R u65 Z127 65)⟩,⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),Z3975,(R u65 Z437 65)⟩,⟨Z703,(R Z2061 u112 112),Z4164,Z703⟩,⟨(R u82 Z1008 82),Z2623,(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1432,Z3325,(R u65 Z233 65)⟩,⟨Z512,(R u98 Z1827 98),Z4030,Z512⟩,⟨(R u95 Z764 95),(R u98 Z2157 98),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u82 Z1115 82),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z315,Z1512,Z3897,Z315⟩,⟨Z592,(R (R Z1903 u97 97) u109 109),Z4053,Z592⟩,⟨Z805,(R u48 Z2235 48),Z805,Z805⟩,⟨Z1192,(R Z2802 u114 114),Z1192,Z1192⟩⟩,⟨⟨Z380,(R u127 (R u95 Z1583 95) 127),(R Z3930 u109 109),Z380⟩,⟨Z617,(R (R Z2008 u111 111) u119 119),(R Z4112 u124 124),Z617⟩,⟨(R u82 Z906 82),Z2374,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1228,(R (R Z2960 u123 123) u125 125),Z1228,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2997,(R u65 Z25 65)⟩,⟨Z391,(R u127 (R u95 Z1599 95) 127),Z3946,Z391⟩,⟨Z634,(R u48 Z2019 48),(R Z4129 u109 109),Z634⟩,⟨Z935,(R (R Z2379 u109 109) u112 112),Z935,Z935⟩⟩,⟨⟨Z172,(R u82 Z1332 82),(R u59 Z3075 59),Z172⟩,⟨(R u65 Z449 65),Z1746,(R Z3984 u91 91),(R u65 Z449 65)⟩,⟨Z718,Z2093,Z718,Z718⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),Z1023,Z1023⟩⟩,⟨⟨Z275,Z1455,Z3495,Z275⟩,⟨Z529,(R u98 Z1838 98),(R Z4038 u91 91),Z529⟩,⟨Z783,Z2166,Z783,Z783⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2752 u119 119) u125 125),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z333,Z1534,Z3906,Z333⟩,⟨Z600,(R u98 Z1938 98),(R Z4069 u109 109),Z600⟩,⟨Z820,(R (R Z2270 u112 112) u124 124),Z820,Z820⟩,⟨Z1212,Z2898,Z1212,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1280,(R (R Z3012 u114 114) u124 124),(R u65 Z31 65)⟩,⟨Z400,(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z3959 u124 124),Z400⟩,⟨Z652,Z2041,Z4153,Z652⟩,⟨(R Z964 u91 91),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R Z964 u91 91),(R Z964 u91 91)⟩⟩,⟨⟨(R Z191 u66 66),(R u59 Z1351 59),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z191 u66 66)⟩,⟨Z486,Z1781,Z4006,Z486⟩,⟨Z723,(R (R Z2115 u97 97) u109 109),Z723,Z723⟩,⟨Z1058,Z2683,Z1058,Z1058⟩⟩,⟨⟨Z288,(R u95 Z1474 95),Z3613,Z288⟩,⟨Z545,Z1850,(R Z4044 u91 91),Z545⟩,⟨(R u48 Z787 48),(R (R Z2217 u111 111) u123 123),(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1161,Z2782,Z1161,Z1161⟩⟩,⟨⟨Z342,Z1539,Z3914,Z342⟩,⟨Z607,(R u98 Z1948 98),Z4078,Z607⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z2300 u47 47) u61 61) u173 173),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1218,(R (R Z2907 u119 119) u128 128),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1290 18),(R u63 (R u59 Z3023 59) 63),(R u65 Z118 65)⟩,⟨Z404,(R u95 Z1640 95),Z3966,Z404⟩,⟨(R Z670 u109 109),Z2053,(R Z4160 u124 124),(R Z670 u109 109)⟩,⟨(R u82 Z999 82),Z2525,(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1404,(R (R Z3225 u125 125) u128 128),(R u65 Z227 65)⟩,⟨Z504,Z1792,Z4016,Z504⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 Z2151 98),(R (R (R Z749 u31 31) u47 47) u143 143),(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1103 82),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z308,Z1503,Z3866,Z308⟩,⟨(R Z559 u91 91),Z1888,(R (R Z4048 u91 91) u124 124),(R Z559 u91 91)⟩,⟨(R u48 Z796 48),(R (R Z2222 u111 111) u123 123),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1187,Z2793,Z1187,Z1187⟩⟩,⟨⟨Z350,Z1545,(R Z3923 u91 91),Z350⟩,⟨Z614,(R (R (R Z1982 u47 47) u55 55) u167 167),Z4108,Z614⟩,⟨(R u82 Z901 82),(R u48 Z2332 48),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1225,Z2946,Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1325 82),(R u63 (R u59 Z3031 59) 63),(R u65 Z128 65)⟩,⟨(R u65 Z440 65),(R u98 Z1735 98),Z3976,(R u65 Z440 65)⟩,⟨Z705,(R Z2062 u112 112),(R Z4165 u124 124),Z705⟩,⟨(R u82 Z1009 82),Z2630,(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1437,Z3327,(R u65 Z237 65)⟩,⟨Z517,(R u98 Z1828 98),(R Z4032 u124 124),Z517⟩,⟨(R u95 Z767 95),(R u98 Z2158 98),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u82 Z1120 82),Z2733,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z320,Z1516,Z3899,Z320⟩,⟨Z593,Z1905,(R Z4055 u109 109),Z593⟩,⟨Z808,(R u48 Z2240 48),Z808,Z808⟩,⟨Z1196,(R Z2804 u114 114),Z1196,Z1196⟩⟩,⟨⟨Z382,(R u127 (R u95 Z1588 95) 127),(R Z3938 u124 124),Z382⟩,⟨Z618,(R (R Z2009 u111 111) u119 119),Z4113,Z618⟩,⟨(R u82 Z907 82),Z2375,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1229,(R (R Z2961 u123 123) u125 125),Z1229,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1259,Z2998,(R u65 Z26 65)⟩,⟨Z395,(R u95 (R Z1600 u91 91) 95),Z3949,Z395⟩,⟨Z645,(R u48 Z2020 48),(R (R Z4131 u109 109) u124 124),Z645⟩,⟨Z950,(R Z2381 u112 112),Z950,Z950⟩⟩,⟨⟨Z184,(R u82 Z1334 82),(R u59 Z3079 59),Z184⟩,⟨(R u65 Z450 65),Z1777,Z3986,(R u65 Z450 65)⟩,⟨Z719,Z2106,Z719,Z719⟩,⟨Z1038,Z2652,Z1038,Z1038⟩⟩,⟨⟨Z281,(R (R (R Z1469 u31 31) u61 61) u157 157),Z3496,Z281⟩,⟨Z539,(R u98 Z1839 98),(R Z4039 u91 91),Z539⟩,⟨(R u48 Z784 48),Z2200,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2753,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z335,Z1535,(R Z3908 u109 109),Z335⟩,⟨Z601,(R u98 Z1942 98),Z4073,Z601⟩,⟨(R Z827 u112 112),(R (R Z2275 u112 112) u124 124),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1213,Z2901,Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1282 u91 91),(R (R Z3015 u114 114) u124 124),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z401,(R (R (R Z1631 u31 31) u64 64) u160 160),Z3960,Z401⟩,⟨(R Z667 u109 109),Z2043,(R Z4156 u124 124),(R Z667 u109 109)⟩,⟨(R Z969 u91 91),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R Z969 u91 91),(R Z969 u91 91)⟩⟩,⟨⟨(R u65 Z221 65),(R u59 Z1356 59),Z3220,(R u65 Z221 65)⟩,⟨Z492,Z1789,Z4009,Z492⟩,⟨Z724,(R (R Z2116 u97 97) u109 109),Z724,Z724⟩,⟨Z1065,(R (R Z2694 u114 114) u124 124),Z1065,Z1065⟩⟩,⟨⟨Z293,(R u95 Z1475 95),Z3641,Z293⟩,⟨Z547,Z1866,(R Z4045 u91 91),Z547⟩,⟨(R u48 Z790 48),(R (R Z2219 u111 111) u123 123),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u95 Z1163 95),Z2783,(R u95 Z1163 95),(R u95 Z1163 95)⟩⟩,⟨⟨Z344,Z1540,(R Z3916 u124 124),Z344⟩,⟨Z611,Z1955,Z4095,Z611⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2302 u47 47) u61 61) u173 173),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1222,(R (R Z2909 u119 119) u128 128),Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R u63 (R u59 Z3024 59) 63),(R u65 Z125 65)⟩,⟨Z405,(R Z1658 u128 128),Z3969,Z405⟩,⟨(R Z694 u142 142),Z2056,Z4161,(R Z694 u142 142)⟩,⟨(R u82 Z1000 82),(R (R Z2537 u97 97) u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1413,(R (R Z3226 u125 125) u128 128),(R u65 Z231 65)⟩,⟨(R Z509 u66 66),(R Z1795 u97 97),(R Z4017 u91 91),(R Z509 u66 66)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z2152 98),(R (R (R Z750 u31 31) u47 47) u143 143),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1107 82),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z309,Z1504,Z3868,Z309⟩,⟨(R Z562 u91 91),Z1894,(R Z4049 u91 91),(R Z562 u91 91)⟩,⟨(R u48 Z797 48),Z2223,(R u48 Z797 48),(R u48 Z797 48)⟩,⟨Z1190,Z2794,Z1190,Z1190⟩⟩,⟨⟨Z351,Z1546,Z3925,Z351⟩,⟨Z615,(R (R Z2005 u111 111) u119 119),Z4109,Z615⟩,⟨(R u82 Z902 82),(R u48 Z2333 48),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1226,Z2958,Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1328 82),(R u63 (R u59 Z3035 59) 63),(R u65 Z129 65)⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),Z3977,(R u65 Z443 65)⟩,⟨Z714,(R Z2063 u112 112),(R Z4167 u124 124),Z714⟩,⟨(R u82 Z1011 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1442 u91 91) u124 124),Z3328,(R u65 Z238 65)⟩,⟨Z518,(R u98 Z1829 98),(R Z4034 u91 91),Z518⟩,⟨(R Z772 u111 111),(R u98 Z2160 98),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u82 Z1121 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z328,Z1529,Z3900,Z328⟩,⟨Z594,(R u98 Z1932 98),(R Z4063 u124 124),Z594⟩,⟨Z814,(R u48 Z2242 48),Z814,Z814⟩,⟨Z1199,(R Z2805 u114 114),Z1199,Z1199⟩⟩,⟨⟨Z383,(R u127 (R u95 Z1589 95) 127),Z3940,Z383⟩,⟨Z621,(R (R Z2010 u111 111) u119 119),Z4118,Z621⟩,⟨(R u82 Z910 82),(R (R Z2376 u109 109) u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1230,(R (R Z2964 u123 123) u125 125),Z1230,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
