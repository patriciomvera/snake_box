import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2398822 : Store4 := (node (node (node (node (node (lf 155655) (lf 62126769446959) (lf 120960373571738) (lf 113261912113206)) (node (lf 113811198828687) (lf 31339772715033) (lf 139104396091627) (lf 113811198828687)) (node (lf 1946378259) (lf 106115557105825) (lf 8121147479) (lf 1946378259)) (node (lf 56628540203047) (lf 113813078204559) (lf 3195173) (lf 56628540203047))) (node (node (lf 13356032135) (lf 132504104607913) (lf 1576312102153994270) (lf 1687630)) (node (lf 14161207443) (lf 106115288604825) (lf 1925327) (lf 14161207443)) (node (lf 121508719730837) (lf 118211393167559) (lf 136904835801273) (lf 121508719730837)) (node (lf 12416524455) (lf 1728595) (lf 3178869) (lf 12416524455))) (node (node (lf 11476787339) (lf 100067639189650) (lf 15638257831) (lf 128658296356966)) (node (lf 87421443301523) (lf 4362575901) (lf 1085497268139327664) (lf 87421443301523)) (node (lf 1318945) (lf 15638143177) (lf 139104664527037) (lf 1318945)) (node (lf 128654538801323) (lf 16443482325) (lf 136349106503696) (lf 128654538801323))) (node (node (lf 43432789811215) (lf 65424767508519) (lf 1080992019110232232) (lf 43432789811215)) (node (lf 6715326495144419672198) (lf 4362592303) (lf 68727329415253) (lf 6715326495144419672198)) (node (lf 106113677910161) (lf 14832738507) (lf 974911) (lf 106113677910161)) (node (lf 1433647) (lf 1777753) (lf 95668115193886) (lf 1433647)))) (node (node (node (lf 1204363) (lf 62126769446929) (lf 68725718556701) (lf 128655075131446)) (node (lf 7600842271574581174406) (lf 66524816023577) (lf 139104396091597) (lf 7600842271574581174406)) (node (lf 10671595675) (lf 106115490054304) (lf 7986896951) (lf 10671595675)) (node (lf 100617059377319) (lf 1712209) (lf 3211559) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 1466419) (lf 133606435250403) (lf 133054732320846)) (node (lf 7748434236364146507923) (lf 9150418326558640242840) (lf 1695919) (lf 7748434236364146507923)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 136904768684216) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 16309215443) (lf 3219847) (lf 11879653513))) (node (node (lf 13624500363) (lf 7852204085) (lf 1908841) (lf 138553901154406)) (node (lf 100615985504407) (lf 106115557138589) (lf 4501537042520553046066) (lf 100615985504407)) (node (lf 18144022437905) (lf 1663051) (lf 139104597409980) (lf 18144022437905)) (node (lf 3288703019) (lf 4353854988144777773078) (lf 117657945423896) (lf 3288703019))) (node (node (lf 43433863667727) (lf 4353710854812276670486) (lf 549498535348551754) (lf 43433863667727)) (node (lf 101715094462613) (lf 516127) (lf 136905641320661) (lf 101715094462613)) (node (lf 106113677861009) (lf 15906513101) (lf 8658067569) (lf 106113677861009)) (node (lf 279249568330465294) (lf 136903762043081) (lf 117658348077086) (lf 279249568330465294)))) (node (node (node (lf 10134560903) (lf 106114751783081) (lf 14832738461) (lf 113262583201856)) (node (lf 7674566190327676371080) (lf 106115288719513) (lf 1135039063399415980) (lf 7674566190327676371080)) (node (lf 10671579275) (lf 1679561) (lf 2039929) (lf 10671579275)) (node (lf 127005875364007) (lf 114912858284177) (lf 3326259) (lf 127005875364007))) (node (node (lf 900812294652502150) (lf 63225475784723) (lf 1892455) (lf 131955757547606)) (node (lf 954848893111279762) (lf 279256165601591322) (lf 70926084153393) (lf 954848893111279762)) (node (lf 88521357615247) (lf 1646665) (lf 1024123) (lf 88521357615247)) (node (lf 8560118009301034123400) (lf 1089988771796639890) (lf 95667175669776) (lf 8560118009301034123400))) (node (node (lf 95118293049483) (lf 16443154611) (lf 136905372803303) (lf 138554169589866)) (node (lf 118209782161559) (lf 139101174472861) (lf 134706483585203) (lf 118209782161559)) (node (lf 35736342732825) (lf 13758980235) (lf 1056891) (lf 35736342732825)) (node (lf 15906218155) (lf 119311441748119) (lf 105563585773596) (lf 15906218155))) (node (node (lf 87420906365063) (lf 101167352135846) (lf 15906726115) (lf 87420906365063)) (node (lf 119309428072601) (lf 1581121) (lf 139104933028053) (lf 119309428072601)) (node (lf 1417385) (lf 1695823) (lf 8657969217) (lf 1417385)) (node (lf 11879702671) (lf 136903761928345) (lf 131951999451166) (lf 11879702671)))) (node (node (node (lf 11208351879) (lf 106114751766673) (lf 1135028616360984732) (lf 128655746220096)) (node (lf 10134659219) (lf 136901614297241) (lf 1974503) (lf 10134659219)) (node (lf 103914386186389) (lf 1630279) (lf 4722911483302723125304) (lf 103914386186389)) (node (lf 1035927981531652230) (lf 941365585509941392) (lf 3342663) (lf 1035927981531652230))) (node (node (lf 10403029131) (lf 11289920813158069854226) (lf 531481387455791142) (lf 1966192)) (node (lf 30238650343447) (lf 549473242755448858) (lf 576522881690370096) (lf 30238650343447)) (node (lf 87971601793174) (lf 13490512009) (lf 2072701) (lf 87971601793174)) (node (lf 58827026554891) (lf 16443416787) (lf 126453501706256) (lf 58827026554891))) (node (node (lf 112711552966797) (lf 12685058197) (lf 136905372803273) (lf 136355683172466)) (node (lf 100615985488007) (lf 1135012671898681516) (lf 134156727763122) (lf 100615985488007)) (node (lf 88521357631633) (lf 1053955576194228362) (lf 1007735) (lf 88521357631633)) (node (lf 12684992653) (lf 972895731106496662) (lf 126454307012636) (lf 12684992653))) (node (node (lf 113810124955787) (lf 1515577) (lf 1941613) (lf 113810124955787)) (node (lf 7969822190145161576584) (lf 4722659250934311747616) (lf 1135041812513849524) (lf 7969822190145161576584)) (node (lf 1368103) (lf 423382350740111374) (lf 3227907) (lf 1368103)) (node (lf 1450033) (lf 14832787611) (lf 105564793733166) (lf 1450033))))) (node (node (node (node (lf 141838208024582) (lf 62125695688721) (lf 14765670554) (lf 117659958689846)) (node (lf 6420178585566483398790) (lf 66524279136281) (lf 139104127639757) (lf 6420178585566483398790)) (node (lf 1946378251) (lf 106115288670369) (lf 8121147447) (lf 1946378251)) (node (lf 56628003266567) (lf 13893197967) (lf 3227941) (lf 56628003266567))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 1859683) (lf 126457662455886)) (node (lf 12013756563) (lf 136902151184553) (lf 1925295) (lf 12013756563)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 136905574121688) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 14430150867) (lf 3342709) (lf 11342766217))) (node (node (lf 13624270987) (lf 133053122248883) (lf 15504007367) (lf 131956831289446)) (node (lf 100615582834835) (lf 8389140541) (lf 1990771) (lf 100615582834835)) (node (lf 18144022470681) (lf 14564270217) (lf 139104664395965) (lf 18144022470681)) (node (lf 128654404575370) (lf 14832803989) (lf 86871619387416) (lf 128654404575370))) (node (node (lf 43433863553039) (lf 4353710855362368127014) (lf 1117020816129196200) (lf 43433863553039)) (node (lf 7895918115861830975622) (lf 4362592287) (lf 13724918087124272185396) (lf 7895918115861830975622)) (node (lf 88521223381137) (lf 15906480331) (lf 778303) (lf 88521223381137)) (node (lf 26941189349415) (lf 66526426882073) (lf 100066161770526) (lf 26941189349415)))) (node (node (node (lf 9799024774) (lf 91882494649641645356941328) (lf 16980353237) (lf 131953610063926)) (node (lf 1187857) (lf 106115288719541) (lf 139104396091565) (lf 1187857)) (node (lf 10537361555) (lf 106115489988768) (lf 7986798679) (lf 10537361555)) (node (lf 100616656707719) (lf 62127843434513) (lf 3244331) (lf 100616656707719))) (node (node (lf 110511187435657) (lf 3691421747) (lf 15705358563) (lf 136353267253326)) (node (lf 86321931657363) (lf 9150449853405299277976) (lf 1080992568866095278) (lf 86321931657363)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 1121530463204868280) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 14430134419) (lf 83572547584016) (lf 15637815465))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 66528037642343) (lf 131957099724906)) (node (lf 118208171548823) (lf 139101174472885) (lf 4501537042520552914994) (lf 118208171548823)) (node (lf 35736342749209) (lf 58829174300683) (lf 139104597278908) (lf 35736342749209)) (node (lf 7315365933) (lf 4353854988144777674774) (lf 1245208) (lf 7315365933))) (node (node (lf 87420906365067) (lf 101717107957911) (lf 549498535348551722) (lf 87420906365067)) (node (lf 119307280507029) (lf 4228309039) (lf 136905641320629) (lf 119307280507029)) (node (lf 725166411895472272) (lf 14027432077) (lf 8658067521) (lf 725166411895472272)) (node (lf 279249018239107086) (lf 119311441666201) (lf 1294366) (lf 279249018239107086)))) (node (node (node (lf 11208302727) (lf 97318524493969) (lf 16980353181) (lf 117660629778496)) (node (lf 7674638247921714299016) (lf 136902151184567) (lf 1080994218401956012) (lf 7674638247921714299016)) (node (lf 711654513434574986) (lf 1745097) (lf 70926621122649) (lf 711654513434574986)) (node (lf 127005875298439) (lf 132505178595473) (lf 3350935) (lf 127005875298439))) (node (node (lf 1138699) (lf 3691405331) (lf 531481937547378758) (lf 136353804124246)) (node (lf 954862087250813074) (lf 549473243426603050) (lf 576522881959002192) (lf 954862087250813074)) (node (lf 88521357582479) (lf 14027399367) (lf 8255332459) (lf 88521357582479)) (node (lf 1400875) (lf 7852433491) (lf 105562780467216) (lf 1400875))) (node (node (lf 112710479093899) (lf 12685090997) (lf 136904835915977) (lf 133057014022256)) (node (lf 100615985488019) (lf 139100905971869) (lf 133605898215603) (lf 100615985488019)) (node (lf 35736342732817) (lf 15772278987) (lf 1056887) (lf 35736342732817)) (node (lf 12685025453) (lf 119311441649815) (lf 113260167282716) (lf 12685025453))) (node (node (lf 113809185431687) (lf 101167352135830) (lf 130307900334283) (lf 113809185431687)) (node (lf 6789122479188201341064) (lf 35738222010417) (lf 139104933028021) (lf 6789122479188201341064)) (node (lf 1482921) (lf 52232104501263) (lf 3162371) (lf 1482921)) (node (lf 11745452199) (lf 977398781112287384) (lf 136350046027806) (lf 11745452199)))) (node (node (node (lf 13355835527) (lf 132504104607917) (lf 6376054863) (lf 131954281152576)) (node (lf 10403094675) (lf 106115288703129) (lf 1974479) (lf 10403094675)) (node (lf 121508719763613) (lf 56630687948871) (lf 136905641238745) (lf 121508719763613)) (node (lf 1384489) (lf 1080978823360118928) (lf 3342687) (lf 1384489))) (node (node (lf 11476770955) (lf 100617462112403) (lf 15638257891) (lf 1982578)) (node (lf 47830836387863) (lf 1548349) (lf 16175177961) (lf 47830836387863)) (node (lf 87971601793166) (lf 14564335817) (lf 4722929499901061333052) (lf 87971601793166)) (node (lf 10994736874783114616842) (lf 14832836821) (lf 128652524994576) (lf 10994736874783114616842))) (node (node (lf 918820095555379338) (lf 16443220149) (lf 136905372803241) (lf 138554706460786)) (node (lf 118208171532423) (lf 1135011022027194524) (lf 133605831098546) (lf 118208171532423)) (node (lf 106113677910173) (lf 1679437) (lf 1007711) (lf 106113677910173)) (node (lf 15906349229) (lf 118761685926038) (lf 131951865233436) (lf 15906349229))) (node (node (lf 113811198697611) (lf 31339772813337) (lf 68727060930667) (lf 113811198697611)) (node (lf 7969822190145161560200) (lf 4722659250934311682080) (lf 1135043461982617780) (lf 7969822190145161560200)) (node (lf 30239724216359) (lf 423381800648753166) (lf 3326211) (lf 30239724216359)) (node (lf 62125695688749) (lf 14832722075) (lf 113261375242286) (lf 62125695688749))))) (node (node (node (node (lf 1138823) (lf 62125695672337) (lf 14765605018) (lf 1490998)) (node (lf 7600842263877932630150) (lf 66524816023605) (lf 139104127639725) (lf 7600842263877932630150)) (node (lf 87421711769747) (lf 869298094524989600) (lf 7986896999) (lf 87421711769747)) (node (lf 56628540137479) (lf 13893165199) (lf 3326245) (lf 56628540137479))) (node (node (lf 92919001325703) (lf 8855234388183685070992) (lf 63229100089443) (lf 128656685744206)) (node (lf 14161240211) (lf 136902151184537) (lf 1892559) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 136905574121656) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 133605092925651) (lf 3252619) (lf 15637749927))) (node (node (lf 11476885643) (lf 133052988022930) (lf 15504007335) (lf 133056342933606)) (node (lf 118207768879251) (lf 4094074909) (lf 64329148555315) (lf 118207768879251)) (node (lf 18144022470673) (lf 15638012041) (lf 139104127525053) (lf 18144022470673)) (node (lf 128654538793098) (lf 1761367) (lf 100065759117336) (lf 128654538793098))) (node (node (lf 25840603750411) (lf 4353710855362368126998) (lf 1117024664621220008) (lf 25840603750411)) (node (lf 7896026205551422750854) (lf 516151) (lf 13724936103172250435636) (lf 7896026205551422750854)) (node (lf 106113677893785) (lf 13758980237) (lf 576527830432333886) (lf 106113677893785)) (node (lf 279249568330498086) (lf 136903762043093) (lf 105563719991326) (lf 279249568330498086)))) (node (node (node (lf 2617368583) (lf 106114751783085) (lf 14832803997) (lf 133053121708086)) (node (lf 97316511015049) (lf 136901614297269) (lf 132507057627309) (lf 97316511015049)) (node (lf 10537361547) (lf 106115221553312) (lf 7986798647) (lf 10537361547)) (node (lf 127005875314855) (lf 114912858316945) (lf 3244337) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 3557187603) (lf 16242229475) (lf 1753174)) (node (lf 99516339658901) (lf 8254890027) (lf 1974385) (lf 99516339658901)) (node (lf 1302559) (lf 1035941177416278150) (lf 8389615731) (lf 1302559)) (node (lf 15637881001) (lf 133605092909203) (lf 85771570872336) (lf 15637881001))) (node (node (lf 86321394720907) (lf 12685058227) (lf 62129454243913) (lf 133056611369066)) (node (lf 100615582834823) (lf 106115557073053) (lf 4501537041969656250418) (lf 100615582834823)) (node (lf 35736342749201) (lf 13893214411) (lf 139104060407996) (lf 35736342749201)) (node (lf 11879686315) (lf 4353854987594686316566) (lf 126454038577176) (lf 11879686315))) (node (node (lf 96216999387275) (lf 101717107859607) (lf 549498535348355114) (lf 96216999387275)) (node (lf 119307817394327) (lf 4228309023) (lf 139104664576213) (lf 119307817394327)) (node (lf 864779649611399312) (lf 15906611405) (lf 8658034801) (lf 864779649611399312)) (node (lf 97318524477583) (lf 136903762043033) (lf 126454441230366) (lf 97318524477583)))) (node (node (node (lf 13355786375) (lf 106114751783057) (lf 139103053717661) (lf 1572928)) (node (lf 7674638256168252850312) (lf 101717107875993) (lf 1135037413930401964) (lf 7674638256168252850312)) (node (lf 1286173) (lf 1745101) (lf 4722911483303528562776) (lf 1286173)) (node (lf 1035923583082487942) (lf 132505178579089) (lf 3342661) (lf 1035923583082487942))) (node (node (lf 5033517067) (lf 7717969971) (lf 531481937547378726) (lf 1884262)) (node (lf 954862087519248530) (lf 549473243426603034) (lf 576522881959002160) (lf 954862087519248530)) (node (lf 87421577519247) (lf 14564270279) (lf 1007731) (lf 87421577519247)) (node (lf 58827026571307) (lf 14564368595) (lf 113259361976336) (lf 58827026571307))) (node (node (lf 95118293082253) (lf 12416622741) (lf 136904835915945) (lf 136355548954736)) (node (lf 118208171532435) (lf 139100905906333) (lf 134156727894226) (lf 118208171532435)) (node (lf 35736342700049) (lf 13893197963) (lf 1056863) (lf 35736342700049)) (node (lf 11879686285) (lf 118211661586583) (lf 117658213859356) (lf 11879686285))) (node (node (lf 113810124972175) (lf 101167352037526) (lf 15772442827) (lf 113810124972175)) (node (lf 7969714099905612644488) (lf 35737953509409) (lf 1135043461982863540) (lf 7969714099905612644488)) (node (lf 1482925) (lf 423382350740144198) (lf 3187075) (lf 1482925)) (node (lf 11745419407) (lf 1117012018828214424) (lf 138549069316126) (lf 11745419407)))) (node (node (node (lf 11208417415) (lf 132503030833297) (lf 6376054815) (lf 136352327729216)) (node (lf 10403111059) (lf 136902151184565) (lf 1974447) (lf 10403111059)) (node (lf 103914386137229) (lf 56630151012359) (lf 136905641238713) (lf 103914386137229)) (node (lf 3825541159) (lf 1080978823360086160) (lf 3342691) (lf 3825541159))) (node (node (lf 13624254603) (lf 133602945179827) (lf 128108608643271) (lf 2031736)) (node (lf 47832447000599) (lf 4362575925) (lf 16175177937) (lf 47832447000599)) (node (lf 87971601760398) (lf 15638077641) (lf 4722929499900524331068) (lf 87971601760398)) (node (lf 96218878664843) (lf 16443449557) (lf 131951059927056) (lf 96218878664843))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 132506789159081) (lf 1171471)) (node (lf 118209782210711) (lf 532543) (lf 2007157) (lf 118209782210711)) (node (lf 88521357598865) (lf 7315529805) (lf 1007679) (lf 88521357598865)) (node (lf 15906218125) (lf 118761685827734) (lf 136349911810076) (lf 15906218125))) (node (node (lf 96217938911367) (lf 35737953558553) (lf 68727060930605) (lf 96217938911367)) (node (lf 1269787) (lf 4722659250934043246624) (lf 8121147507) (lf 1269787)) (node (lf 56628003282983) (lf 14027448523) (lf 3350935) (lf 56628003282983)) (node (lf 62125695688745) (lf 14161633435) (lf 1425454) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 62125695639569) (lf 14094516378) (lf 126456051843126)) (node (lf 7600842271574581174410) (lf 66524816023593) (lf 130307900154029) (lf 7600842271574581174410)) (node (lf 87421711769739) (lf 106115490054320) (lf 7986896983) (lf 87421711769739)) (node (lf 10847144912192706764806) (lf 936862535504150670) (lf 3162407) (lf 10847144912192706764806))) (node (node (lf 110511187370119) (lf 8855301943827497287824) (lf 194621209395299) (lf 131955220676686)) (node (lf 14161436819) (lf 7084382990303170461848) (lf 1892527) (lf 14161436819)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 136905573990584) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 16309199059) (lf 3187075) (lf 12416589993))) (node (node (lf 13624369291) (lf 7852171315) (lf 1044962122311188646) (lf 136354877866086)) (node (lf 87421443301511) (lf 8389107741) (lf 4501537042520553046098) (lf 87421443301511)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 139104597410012) (lf 35736342749213)) (node (lf 1417261) (lf 4353854988144777773126) (lf 113259898847256) (lf 1417261))) (node (node (lf 25840603750407) (lf 4353710855362368028694) (lf 1925227) (lf 25840603750407)) (node (lf 84122774184073) (lf 516143) (lf 139104933028083) (lf 84122774184073)) (node (lf 106113677893777) (lf 14832771277) (lf 8658067577) (lf 106113677893777)) (node (lf 279249568330498062) (lf 119311441764505) (lf 113260301500446) (lf 279249568330498062)))) (node (node (node (lf 9597689991) (lf 97318524526737) (lf 16980353229) (lf 136351656640566)) (node (lf 6493974569610265067656) (lf 106115288719529) (lf 139104127393965) (lf 6493974569610265067656)) (node (lf 10671579283) (lf 178126521466952) (lf 7986667575) (lf 10671579283)) (node (lf 100617059360903) (lf 132505178595529) (lf 3162419) (lf 100617059360903))) (node (node (lf 900812294115631238) (lf 7717953587) (lf 16242262243) (lf 126458199326806)) (node (lf 117108525703317) (lf 8254808107) (lf 70926084186161) (lf 117108525703317)) (node (lf 88521357615255) (lf 1035945575462789254) (lf 8389615723) (lf 88521357615255)) (node (lf 15637749897) (lf 16309182611) (lf 86871082516496) (lf 15637749897))) (node (node (lf 95117487743115) (lf 12148170901) (lf 62129454243881) (lf 136355146301546)) (node (lf 118207768879239) (lf 139101174472877) (lf 134706483716275) (lf 118207768879239)) (node (lf 18143888220177) (lf 15772262603) (lf 1139544861982818492) (lf 18143888220177)) (node (lf 12684992683) (lf 119311441748167) (lf 138548666662936) (lf 12684992683))) (node (node (lf 113809185431691) (lf 100617327796375) (lf 549497984988561450) (lf 113809185431691)) (node (lf 101715094462601) (lf 4228243487) (lf 139104664576181) (lf 101715094462601)) (node (lf 160532187676712) (lf 8707854109071898132620) (lf 8658034753) (lf 160532187676712)) (node (lf 11879702695) (lf 136903762026649) (lf 128653464518686) (lf 11879702695)))) (node (node (node (lf 10134610055) (lf 132504104607919) (lf 139103053652125) (lf 126456722931776)) (node (lf 7674638256168252833928) (lf 136901614297257) (lf 1974507) (lf 7674638256168252833928)) (node (lf 86322065875085) (lf 14228750536) (lf 4722911483303528562744) (lf 86322065875085)) (node (lf 1035927981128999046) (lf 132505178546321) (lf 3211591) (lf 1035927981128999046))) (node (node (lf 9597722763) (lf 7717937171) (lf 531481937547149350) (lf 1917034)) (node (lf 1237015) (lf 549473243426537498) (lf 576522881958805552) (lf 1237015)) (node (lf 720663361889681550) (lf 15638012103) (lf 1007723) (lf 720663361889681550)) (node (lf 7181033515) (lf 14832804051) (lf 1179664) (lf 7181033515))) (node (node (lf 112710479126669) (lf 16443187381) (lf 128108608430249) (lf 138554572243056)) (node (lf 118209782145171) (lf 864795044384964764) (lf 134156727894194) (lf 118209782145171)) (node (lf 88521357631641) (lf 15772246155) (lf 1056831) (lf 88521357631641)) (node (lf 15906250925) (lf 118761685926086) (lf 1277980) (lf 15906250925))) (node (node (lf 96217938911371) (lf 100617260679318) (lf 1062978719843958954) (lf 96217938911371)) (node (lf 7969822190145161576596) (lf 4722659250934311747632) (lf 1117027414004367540) (lf 7969822190145161576596)) (node (lf 12081004712) (lf 423382350740144142) (lf 3195139) (lf 12081004712)) (node (lf 792729753094504590) (lf 14832787659) (lf 100067235512366) (lf 792729753094504590)))) (node (node (node (lf 13355901063) (lf 106114751733905) (lf 6375989279) (lf 138551351017536)) (node (lf 12013723795) (lf 136901614280857) (lf 1925351) (lf 12013723795)) (node (lf 121506572181645) (lf 12027664488512367419398) (lf 136905641107641) (lf 121506572181645)) (node (lf 11879653543) (lf 1080978823225868432) (lf 3244397) (lf 11879653543))) (node (node (lf 10403045515) (lf 133602945163411) (lf 15638257863) (lf 2064508)) (node (lf 47832447049751) (lf 4362575917) (lf 16175145137) (lf 47832447049751)) (node (lf 87421510402190) (lf 14027399305) (lf 139104664527069) (lf 87421510402190)) (node (lf 95669055742090) (lf 14564368533) (lf 133050571571216) (lf 95669055742090))) (node (node (lf 25840603766799) (lf 1499191) (lf 136904835670185) (lf 25840603766799)) (node (lf 118209782145159) (lf 4362592311) (lf 68727597867123) (lf 118209782145159)) (node (lf 106113677910169) (lf 14027432139) (lf 974943) (lf 106113677910169)) (node (lf 8707709976289488486540) (lf 118211594469526) (lf 138548935098396) (lf 8707709976289488486540))) (node (node (lf 113810124955783) (lf 66524816023607) (lf 13429788191944845393964) (lf 113810124955783)) (node (lf 2080612379) (lf 106115557171361) (lf 8121147495) (lf 2080612379)) (node (lf 30239724199943) (lf 13893198023) (lf 3178789) (lf 30239724199943)) (node (lf 35737416622097) (lf 14765670602) (lf 131953073193006) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f232ec3a907ad 0x17e232fc5b70406 0x16ca330c2030412 0x16c633085b10402) (w 0x79a330c33b062d 0x7fc17e466380be 0x18d4225863c8ccb 0x19a616082fa8ccf)) (q (w 0x9ca335c3eb062d 0x13fc2b2466d8342 0x19c61af86608cdf 0x19ce1c68391062d) (w 0x167a33ac36f062d 0x11fe23f85830b4a 0xbf22cfc18103c9 0x33c1ee46778402))) (q (q (w 0x13fc280862e8cf3 0x191c28586328cf7 0x89c0ef46338cf6 0x10403d806f006e) (w 0x140c303422782ee 0x1434323467b89fe 0x79a307c67b0c1e 0x5342db467b836e)) (q (w 0x15fc2d3858e8cfb 0x4fa2c7c16f0472 0x95c27d467f81ba 0xccc19d83dc8d03) (w 0x1a1622585188d07 0x1522343c24b0481 0xbe2344c1cf03a2 0x139c26c468b8586)))) (q (q (q (w 0xb8e17182fa8d1b 0x4f2347c4590a45 0x1dc00546918196 0xa5407946938bee) (w 0x1a5e16e82fa8d2b 0x18fa34cc2210619 0x75c185469b8ad6 0x101234ec2cf0a9a)) (q (w 0x19aa34fc40f069a 0x1e4310466b87ce 0x106c31646a18016 0x188404085fc8d47) (w 0x184425485f88d4b 0x18ac28186008d4f 0xb7417485e48d53 0xb3c106830a8d57))) (q (q (w 0x1abe20783168d5b 0x18f2358c3ed0a4d 0x1ace302861504fe 0x1ad631685010c79) (w 0xc2a35bc20d02ed 0x15f42c246b9859e 0x284201457d82de 0x1aee06081388b0b)) (q (w 0x17aa35ec4e70a4d 0x84435b46bf883a 0x1b0603b813e8d6f 0x1814361c5030c79) (w 0x85e10b83068d8b 0x135a23fc47f02dd 0x43c09c46c789ce 0x1b2e27385228d93))))) (q (q (q (q (w 0x18f2366c5670c79 0x15bc31e46cf8ada 0x1adc35c456f8c2a 0x1ae631f85fd02ee) (w 0xb3c368c21b0615 0xb9c17485e08da7 0x1b561aa83fe8bc3 0x177e16182c10bbd)) (q (w 0x18b236bc2c10bb1 0x109431b46d98d7e 0x104409246db8c76 0x1b7e17781e88dbb) (w 0xe7a367c6cf0c71 0xada1cfc313062a 0x1992370c2c7036e 0xad2332c5630aaa))) (q (q (w 0x11ec23546e3846a 0x1b9e0ab81388dcb 0x131a1ecc3a307b1 0xe8c18b46e98742) (w 0x1bb611a84c88dd7 0xada377c1ad068d 0x6cc0f546f1858e 0x1bd60db81ea8de7)) (q (w 0x158c13146f78ac6 0x15fc2d385728df3 0x1a8237dc16f0006 0xefc05a46fd80fe) (w 0x15d42b98002816b 0x14f623d853c8ae7 0x99a2bac4dd0a75 0x167c31a46ff8506)))) (q (q (q (w 0x1c0e087800a8e03 0x1a2e2b185550d15 0xae2382c18104cd 0x1c1e2b1855b046a) (w 0x4f2384c18103d5 0x57c2e5470b80fe 0x18f412f86b30506 0x1c360c082628d67)) (q (w 0x1c3e310841f0bd5 0xb0417c471186a6 0x1c562b185550e27 0x133238bc23504c5) (w 0x11e425b4719846a 0x1c7632f81e68e37 0x80c0f3471f8c72 0x1c8e20586ae8e43))) (q (q (w 0x1a8c310472587fe 0x158c38e85fc8d47 0x1c262b187088e4f 0x7a2394c3bd09ed) (w 0x2e4132472b8302 0x1cbe11a82648e5b 0x99a398c1810ded 0x6dc3834733816e)) (q (w 0x96c2a347358c76 0x96c27b47378a9a 0x133239cc54d0a8e 0xee41d8473b8742) (w 0x1cfe14783068e7b 0x79a3a0c2bb056d 0x17438447438ac6 0x1d1e1e0854c8e8b)))))) (q (q (q (q (q (w 0x2a3a4c7310c69 0x7fc2de474b80fe 0x78410085ff8bfe 0x17fe2d885fe8e9b) (w 0x1d3e2af85550d09 0x79228bc4dd0a2d 0xea42034751836e 0x12de23d84b68ea7)) (q (w 0x1742336c66d0329 0x841ef4755858e 0xeec18b4757803a 0x6401083868eb3) (w 0x1d76087813e8eb7 0x1bc23afc33507b5 0xf7a378c5630ab6 0x157c37f47618652))) (q (q (w 0xd8420146ff8ac6 0x14a412b84f88ec7 0x6dc37847658a46 0x1d9e0e781f68de3) (w 0x10d23b4c06303cd 0x1db6224876b8302 0x1dbe293827904c9 0x1bfa3b8c44b0969)) (q (w 0x92c15346ff8302 0x149c0d684608ee7 0x11ec25947758a46 0x1de62b1867a8eef) (w 0xc2a336c66d04ed 0xc223bdc30d04a6 0x1df63438241049a 0x1dfe25384a30855)))) (q (q (q (w 0x1e0611582330df5 0x1e0e2a1825b09f5 0x14602882cd0245 0xaa23c2c0fd056d) (w 0xaa61858309034e 0x9c23c3c06b0275 0x1e260b9828b032a 0xc223c5c3e30e9d)) (q (w 0x151a3c6c30d03a6 0x139c2a3478f877a 0x1e4e0c082688f23 0x10123cac3a907b5) (w 0x19e23cbc40f069e 0xf0426a46798cd6 0x1e6e16086968f33 0x1e7629181ad0a4d))) (q (q (w 0x101a3afc75f07bd 0x8ec13947638ec6 0x1e8627e85648f3f 0xd623d1c0ff056d) (w 0x1e9620183ff008e 0x1e9e12884d109ed 0x159224ac36d0929 0x137428a47a98ae2)) (q (w 0x1eb60b283088f57 0x4ea193c32707bd 0x2dc1e547af8212 0x1ece10f830c8f63) (w 0xc223dac19f0329 0xc6c1e547b785a2 0xc3e2ca830e8f73 0x3ca2cac5310ac9))))) (q (q (q (q (w 0xbb439647bb8046 0x1ef603c813e8e5b 0xad23dfc45b0a49 0x7c1ed47c1858e) (w 0x9e418647c387ae 0x1f1e0d6830c8f8b 0xf5a3e4c221060d 0x6523e5c7c3065a)) (q (w 0x1f361388273003a 0xffa3e7c0bb0795 0x9ca3e8c36d06c6 0x8f426b47d38142) (w 0x114429147d589d6 0x1f6639187908faf 0x14a43edc1a508c1 0x1f7e3ed82748fbb))) (q (q (w 0x14523f0c34f07fd 0x145622584ff0ada 0xde21bbc06106ed 0xfbc29347e380c2) (w 0x1f9e1dd83fe8fcb 0xc1a3f4c31b0865 0x9f417e47eb8576 0x1fbe14985268fdb)) (q (w 0x1d2a2ffc2f10bfd 0xf043c1474b80f2 0x1fc6359870e8f07 0x9a2370c5310dc1) (w 0xbb413247f385ca 0x1e8e17487a28feb 0x15923f1c41f0fc5 0x15ec00147f78a1e)))) (q (q (q (w 0x15de2bb80028af7 0x5ba001c5790005 0x16040b745798afe 0x5be2c1816e8aff) (w 0x161a210c59b0841 0x16a42bb45818b4e 0x15fe2d4857e8aef 0x5ba001c5a50005)) (q (w 0x164c2c8416f8b4a 0x15ee2c9857a8b07 0x1b822c3c3b90f4d 0x6413b459185ce) (w 0x1c050866c8b27 0x169616186968b37 0x1e622d3c3510809 0xee426d45a9876e))) (q (q (w 0x76c24946e189ae 0xb3418547998a96 0xdde1c583768f4f 0x9ca3fcc19304e9) (w 0x1faa3fdc23f01a6 0x14dc2b247eb84f2 0x20e01f80828ffb 0xf7a3ffc19f04e1)) (q (w 0x109426348018656 0x201626e84c69007 0x1592403c0710279 0x11ec29d48098a6a) (w 0x203606c813c9017 0xc3418481d30449 0x20460aa82fc901f 0x151a381c1110e05))))))) (q (q (q (q (q (q (w 0x13c42a348138f32 0xe841a483fe902b 0x20661d083da902f 0xf7a2cdc0a70b35) (w 0x105c18b481b8036 0xeec3c74415882a 0xf7240ec7390f1f 0xe9426a481f8196)) (q (w 0x13bc26b43a589da 0xb240bb44ed847a 0xd961b280909043 0x1d4a400c0df1001) (w 0x137428a4823821a 0x209e19583dc904b 0x20a620280a50761 0x2062415c0a304e5))) (q (q (w 0x122439c4819816e 0x2941ac8404905b 0x20be3d283b10012 0x20c6208840d062d) (w 0x6ea419c2230619 0xc1a41ac16f0b16 0x12242a348378526 0x9d412582449073)) (q (w 0x3640c9883b84ee 0xc8c1f483dc907b 0xfa41f28316907f 0x6fe02281be87cb) (w 0xfbe1f883ef062d 0x1d92420c2a50619 0xd9c33048438782 0x20a41ff46618776)))) (q (q (q (w 0x211612981769053 0x100a423c2a50a51 0xb442a648498216 0x13cc14685249097) (w 0x213e24f842c909b 0x13e2428c5051005 0xb542a6485384b6 0xa5c2944855890a)) (q (w 0xa601480f890af 0x130242cc3af09b5 0x152a246c48d043a 0x11e42a4485b83b6) (w 0x217e207879090bb 0xf923fcc0cd0ff1 0xc5a430c3a90fa2 0x218442f486386ce))) (q (q (w 0x122c2a4485f87ca 0xc5c244879090c3 0x219e1d3872310cb 0x10ca434c1ab08c1) (w 0x13c43ba486b884a 0x1bc00547758626 0x1522437c07310db 0x205418b4871890a)) (q (w 0x6a401748158e46 0x20c42024873861a 0x11240fc84b490eb 0xc2243bc525060e) (w 0xa4c184487982ce 0xd861b0875890f7 0xd341fb87990f21 0xeb41ed479989ce))))) (q (q (q (q (w 0x21fe126824090fb 0xba440c2290999 0xebc424408d811a 0x29404e83269093) (w 0x220e26e84ca864f 0xc5a416c3151059 0x1f7c292488586d2 0x1f7e3ce829707a2)) (q (w 0x207a443c3150925 0x34c09c481f8cd6 0x222e29f85229113 0x1522446c4f30a4d) (w 0xa8c294488f89de 0x1ba637483d69123 0x13e2449c1d70a91 0x149244ac525077a))) (q (q (w 0x32409e489784b6 0x226e03a813c9133 0x227600e80a10015 0x101a44fc32907b9) (w 0xe061d583df0702 0xbea29ec52f0a79 0xed426a48a18402 0x2941ff48a3877a)) (q (w 0xb4c2a548a5880a 0x229e150830c85a7 0xa6c18448a9843e 0x1e9a456c2c91157) (w 0xb2418448af8432 0x22ce16688209163 0x5da45ac1610619 0x2a45bc29b0542)))) (q (q (q (w 0x5c1c348b9807e 0x11aa45dc3290ec2 0xdbc23c88bd836e 0xca4039838686df) (w 0x22fe391840280e7 0x11ba460c17903d1 0x1d3c31a446f8846 0x230e141870f094a)) (q (w 0x1b6406b80df0015 0x231e252870e918b 0x19841c388bb0105 0xf5c25483ff080e) (w 0x232604e84068107 0x1c3a421c8430a45 0x201429148cb8942 0x233e25485fc919b))) (q (q (w 0x22761eb889d07b9 0x992468c3bb0805 0x175a469c55f0ac6 0x18fc07e88310b22) (w 0xdfc392840707fe 0x17f436c83df0642 0x1c3c25086370952 0x18f446185ca91ab)) (q (w 0xf841f2866b1187 0xdfc46283d70c0a 0x1b643b1840706aa 0x2354387849b0c72) (w 0xe1c45d886c86ff 0x1b641e986610106 0xfec46a809d0e1e 0x164431f408386fe)))))) (q (q (q (q (q (w 0xc8441887230bae 0x17f436c808307ae 0x1c3c25086370952 0x230a041c37f01fa) (w 0x1f0c06783e107ca 0x2314005834d0c0a 0x27404186d507fe 0x126c31c88d506fe)) (q (w 0x18fa041c70f0db2 0xdfe23c847b103a 0xda4039865f0969 0x1ce42a581db0926) (w 0x145426e84df0c7e 0x155431e866706fe 0x12b41f0863b0746 0x128431b84a907fa))) (q (q (w 0x18d436c80830752 0x185228ac70f094a 0x94c0bb82a30cca 0x12d4224852504f2) (w 0x1cc2db865f0292 0x152c23c8369091e 0x17f41fe85550a8e 0xf9438780830952)) (q (w 0x14541f685cb0bd6 0x156c2af88050db2 0x128436d863b0742 0x129431a80830752) (w 0x11aa039c6d90e1e 0x155425a843503c6 0x17f40f1c55b0abe 0x128436d86370952)))) (q (q (q (w 0x18d436c80830752 0x11aa332c70f094a 0x1384187857d036a 0x113426684c7048e) (w 0x18fc23d8665089e 0x14541f2835b00e6 0x18ec1d0855b0abe 0x1b6c31b84a90bfa)) (q (w 0x1b6404183a90942 0x1ce38784a50c6a 0xe342db865f0cc5 0xe1c19d81b7062e) (w 0x18dc039800b007e 0x158c25484a10bfa 0xe8c1d585eb0e1e 0x20c1fe86d9079e))) (q (q (w 0xc3e388840480e7 0x18521adc6670971 0xdfc23443cf8cee 0x10141a4834d07ca) (w 0x18dc46386350db6 0x1c3c2ad8073061e 0x1ce04186d90752 0x1cc187c49b0c71)) (q (w 0x233431e40738e1e 0x197c02f877886ff 0x17ac1c8844d8b6e 0x22e2227c70f0bfa) (w 0x113c234c387002e 0xeac387832107ba 0x11a2227c6d90106 0x20c1d5870f07aa))))) (q (q (q (q (w 0xe41b744698db2 0x11a41ee83290016 0xc5c2fe83ab0ab6 0x18dc1d486db089e) (w 0x18e425286350942 0x1c3c25484050936 0x1b6404183a300e6 0xdbc1c6844c86df)) (q (w 0x17f431b844f062e 0x12a425084050c72 0xe8c2f5870f0936 0xdbe03986d90106) (w 0x1daa1bec70f06fa 0x112431a85fd0db6 0xdf41a384a50952 0xf7446280110c0a))) (q (q (w 0xd5418b800b0642 0x1cc1b78711069a 0xe8c1d5870f0abe 0x4636c80830752) (w 0x1c3c25481b70bf9 0xc843a2838680e7 0x18d425485fd0e46 0x441fb870f094a)) (q (w 0x18fa1a6c6d90106 0x156c039834d0dca 0x1ce387849b0c72 0x1cc1a6c4a10c6d) (w 0x150c11340738e1e 0xa4c14b88c50a7e 0x213429483dd0a46 0x1a7c224866707ca)))) (q (q (q (w 0x1c8c190808307f2 0x18e436c870f0022 0x1b6c2af8434844f 0x1b6404183a91196) (w 0x8c4266436f8c6a 0x6d40dc857d0aee 0x18ec1d0855b0abe 0xea446586db0c6e)) (q (w 0x60c0be86d90106 0x21bc387417d8c6a 0x1c9c36c80830756 0xc7c2cb859902fa) (w 0x89c1b781830866 0x12a402e86390bfa 0xcc419083870936 0xdc435f855f0e46))) (q (q (w 0x232c36d80730c0a 0x1c3c25286350752 0x1b64041801107ee 0x1b6c0f1863682fb) (w 0x1b6404183a91196 0x9da0c1c5fd0c6a 0x6d62ad855f1102 0x6540b984f90fbd)) (q (w 0xf441f481b50eb6 0x60c22486671086 0x181431d83a30742 0x18d41d486db00e6) (w 0x5f431f847b095a 0x1c3c25288cb0c6e 0x20c36c801107ee 0x1c3c254870f061e)))))))) (q (q (q (q (q (q (q (w 0x12e4466866680e7 0xe842ad855f0aaa 0xcf433083890c76 0xe441c786390cbe) (w 0x18d41d484a10db6 0x1cc1b38317094a 0x1b6404183a30022 0x4638784a90e1e)) (q (w 0xc5a039c35f0731 0x3543ae408391a2 0x175c0ad861482fb 0x6d613e82f88307) (w 0x6e616085630aaa 0x2a0f1c27d04c9 0xedc4314227813e 0x5b2118c407080a))) (q (q (w 0xd6a18fc2990606 0x1fb430a43318a52 0x6d616081b486df 0x36c1bec1110015) (w 0x440be813d0276 0x354364438f8d46 0x1f4226c00b0867 0x1a8c008838f00ee)) (q (w 0x11a619a832c889f 0xeac270c3df07b6 0x1f4099800b0a2b 0x1a8c253801100ee) (w 0x10da2bbc4a9089e 0x65c0d085290cce 0xcc20cbc55f02f2 0x5842db838b0606)))) (q (q (q (w 0x188425380110aaa 0x12a4227849d0c72 0x7dc0fc836f03f2 0xcdc2038049032e) (w 0xc6419683d507a6 0x129c31a85630aaa 0x113c0a0849d0c72 0x37430280cb0b96)) (q (w 0x5f40058111027e 0x12a435180110aee 0x156c2af8718832f 0x15dc09f80dd0c0a) (w 0x18dc21286a30022 0x12a425386350946 0x19741eb863b0742 0x15dc0be800b0222))) (q (q (w 0x65c25486a30022 0x18f4359874e832f 0xf841e8876307ca 0x4fc06e8605032e) (w 0x129c31a800b0222 0x5f4227849d0c72 0x4425486a30aee 0xcc61d484da832f)) (q (w 0x8a411a836f8c76 0x135412884da8b2f 0x90426d45998752 0x1f022ccc3a90b32) (w 0xb5a332c55b0ac6 0x15340e9830109e6 0xc543e887390a8e 0x18fc392872306b2))))) (q (q (q (q (w 0xf7c0fb83250cca 0x3f4002844f0eae 0x16642cb81090bae 0x65c06d813f04be) (w 0x1a8c008857702fa 0x1cec25484a30efe 0x165c2cc863b084a 0x1dfc2ad855f04be)) (q (w 0x128c31b84a70c6a 0x12a42bb86a302fa 0x1c5430a46658022 0x9d40fb82790606) (w 0x5043328605031e 0x4fc08485d7089e 0x15dc351819701b6 0xfd2332c0110952))) (q (q (w 0xef428f832501e2 0xea426a83df07b6 0x36c13b8275048a 0x165c15c46bf8022) (w 0x70c0ba86bf0c0a 0x3f433281b303e6 0x65c00280db027e 0x1a8c227857702fa)) (q (w 0x158c254877f0946 0x78a0cbc0110ab6 0x18fa0d9c55f0ac6 0x1c0c00841e3896e) (w 0x20e3b1808283e7 0x1afa104c2090b49 0x113e13b82750496 0x18da2bbc3d5080d)))) (q (q (q (w 0x6dc31b45978ea2 0x6e60a881b88ccb 0x1b260ff81530f35 0xca43b083b507b9) (w 0x18e41c985b68db3 0x99a1c9c20103fe 0x4ea36dc55f0ac6 0x441b888890dfa)) (q (w 0x1c0c03f880c8dcb 0x2042372c0110dca 0x4e406085cb04fa 0x1b9430285630aaa) (w 0x7fc1b8807f0d42 0x17f400880750b6e 0x1d6008813b032e 0x4406381b90b95))) (q (q (w 0x1c0c2eb807f027a 0x1b9430280110212 0x9dc302407580ea 0x6e611482350183) (w 0x175c03886c90b6d 0x442aa810903e6 0x6ca13ec1970bfa 0x10c3a9863b046a)) (q (w 0x35430285cb0016 0x2dc06e80db0196 0x1a8c1c7827d0272 0x1c6a03ac01100ea) (w 0x10b431c84770716 0x6ce2aa849f092e 0x18da13ec67b0c6d 0x1b2624b84990e92)))))) (q (q (q (q (q (w 0x65c2fe865f0c72 0x2c035860500ba 0x37406a838f01b6 0x1bf600886a30272) (w 0x65c2fe856304f9 0x6cc1c7805d0dfa 0x1ac2db86210dfa 0x2c02080430ea6)) (q (w 0x4e406a838f01b6 0x3020d9c0110d46 0x94c31a82450e62 0x18e4185830d0932) (w 0x65c2fe81f90cbe 0x64038810f00ba 0x7cc00d83df0752 0x18541c781b3026a))) (q (q (w 0x79c351801100ea 0x65c2fe8563036e 0x912060c38f00ba 0x9f613b82750516) (w 0x125c11281a70611 0xb1c31f869d0616 0x1caa37ec1970576 0x127c31c86350cbe)) (q (w 0x65c2fe8563092e 0x8d437e82b48e1f 0x30431b827d0c0a 0xf7c1fc83a90c76) (w 0x175c03880190036 0x42408781f3026a 0x1a8c1c781b301fa 0x1d430a855b0ac6)))) (q (q (q (w 0x4d625080c18022 0x20a431e86c70c7d 0x17f41cf86ff0de2 0x1c1c31d41b3832e) (w 0xe3418b86e1071f 0x3f41fc81b30722 0x18d40cb85fd036e 0x6cc26d838e8367)) (q (w 0x126c252877d0856 0x3043728605070e 0x1ebc2eb810f01fa 0x18dc0cb85fd036e) (w 0x36c00f80b7026a 0x4ec38180c70b96 0x4403a8615027a 0x10ac26d87348367))) (q (q (w 0x65c2fe84a50efa 0x18dc06086e50c0a 0xff408780fd026a 0x1d430a813b0366) (w 0xe0c20340758022 0x2c38181390142 0x30403a807900fe 0x1e4c31a40758022)) (q (w 0x30606a813880ff 0xc5a09ac1110275 0x91413941b38646 0x20ec0ca81730342) (w 0x8040b08614871f 0x17f403a80110cbe 0x167c302439f832e 0x158c3a0854c8dcb))))) (q (q (q (q (w 0x16940c146fd8ab6 0x50400885550de2 0x65c2fe839f00ea 0x1a0c44286fc8de3) (w 0x18fc1fe83f9070e 0x1b6407e81b70de2 0x65c2fe83290ec2 0x126c31c84a10c6e)) (q (w 0x7cc03a8011025e 0xca409f80108653 0x1a0e22484b487fb 0xf4420346d98a52) (w 0x9ec2be847d0db2 0x2c2e583550502 0xff406a80cb01b6 0x1d42aa82790d66))) (q (q (w 0x108431f839f0652 0xf141b88011025a 0x4fc05b86da84f7 0xca4008818104f6) (w 0x19fc30281970bfa 0x2a13dc0110652 0x19fc302428186aa 0xdfa1fec0110652)) (q (w 0x1c8c37f8425067a 0x17f42e5863b0c6e 0xf441ea83870942 0x1d4c20284070742) (w 0x65c2ad855f06aa 0x2dc1fe827b0652 0x36c00580110196 0x4409f801101aa)))) (q (q (q (w 0x8d4469427b8652 0xa0c294864686ff 0xdfc32243fd84f2 0xe1c118833d07fa) (w 0x1d4c20383d107aa 0x2c30385cd06aa 0x2dc06580db094a 0xca433f813f02fa)) (q (w 0x79213dc27b0022 0x60421b432983f2 0x9ee13d830e86ff 0xc3e1a0833707b9) (w 0x5042b185550cd1 0x4408485d700ea 0x6dc387863687fb 0x16dc031856303ce))) (q (q (w 0x65c13d85fd0c42 0xe7c1fe861502c2 0xff6008813f00ea 0x18c0cb86c90bf9) (w 0x108631081970bfa 0x57430a81b50b95 0x155421085b702c2 0x175c03a81410ac6)) (q (w 0xff431c80110212 0x6d6008827b027e 0x1bdc21283730871 0x5e43ab83a90c76) (w 0xdce0cb85fd0abe 0x125c31b842b089e 0x188403a84990c6a 0x11d43f343fd83e6))))))) (q (q (q (q (q (q (w 0x10ac30a829307ea 0x1afc38a832501e2 0x9e41ef83db1002 0x9dc13a83a9047a) (w 0x3c603a81411076 0x9442a587c10c7d 0x158c1148245049a 0xa2c1e744218ab6)) (q (w 0x1d40a085630aaa 0xf3e13c81970bfa 0x18f221cc06303d1 0x18fa227c2790e9e) (w 0x185424385470d16 0x113c14983e50a3e 0x9cc13c83cf02ee 0x18e403a81410842))) (q (q (w 0x22741f086350316 0x64c3ab83a90042 0xdcc31b43cf81e2 0x1d5c31a83f9079e) (w 0x18141fe80f10326 0x3f431085d7036a 0x4fc088810903e6 0x440be827b0022)) (q (w 0x156c237859881e3 0x17f40db834901ba 0x101c1ab8637032e 0x36c0058075025e) (w 0x6d600880f101aa 0x1dba0f9c2790a4d 0x158c19183170782 0x18ec11a80b70abe)))) (q (q (q (w 0x4407880dd0c0a 0x158c03f83e507ae 0x2dc0cb85fd0abe 0x374302863b046a) (w 0x99203fc01101e2 0x8d403f83738fe2 0x157c2b181b50c76 0x100c06e8605016e)) (q (w 0x3c403a812f0ec6 0x214a03fc27b0022 0x6dc15941b58a86 0x7440ee804a879f) (w 0x157c2b1837283a3 0x18ec11a80b700ea 0x3c406e86050752 0x77613d807f0022))) (q (q (w 0x99426584dd03e5 0x7742ad855f0ac6 0xf441d4863b046a 0x181405b807f0742) (w 0x1fe00880f101ba 0x4416182c70305 0x158c15940f180ea 0x65c2fe81b70ab6)) (q (w 0x6433640f181e2 0x65c07882290372 0x4403a807f0266 0x3c4384860481e3) (w 0x17f403f805d036e 0x11a2078c635032e 0x60e1ef83db0036 0x3c631f80f10c75))))) (q (q (q (q (w 0x10140dcc36d08ed 0xc3c3b241dd869e 0x18dc0ee831707ca 0x4c41d4842d01e2) (w 0x1fc09981830746 0x98a078c0750022 0x60411a81dd8fe2 0x17f403a855f0ac6)) (q (w 0x6441d41f3832e 0x1bcc0784263871e 0x98c302818103e6 0x65c2fe805d0ac6) (w 0xea431d83ab0c6a 0x1d400881330306 0x158c0ee40f180fe 0x17f431a81810abe))) (q (q (w 0xeac1318605046a 0x60c1d4863b032e 0x1fc03a80110266 0x6042af86f883bb) (w 0x181411a85fd0c6a 0x18ec0cb83ab04c6 0x4409981830752 0x14a20f9c07f00ea)) (q (w 0x9ee18b83e5061e 0x9ec3cb87310c6d 0x18140ee81f304f2 0x17f4098805d04c6) (w 0xeac1d18635032e 0x4409981830752 0x3c6078807f00ea 0x3c20c1c0410389)))) (q (q (q (w 0xc8c04141dd8932 0x1a82041c3df07b6 0x230422341f38716 0x158c391830f0646) (w 0x65c2fe820300ba 0x77431c806b0b6e 0x3c424f842f080a 0x4cc09880430ea6)) (q (w 0x78c03a801100fe 0x3c42aa849f0c6e 0x7cc0cb85fd0406 0x14004806b0b6e) (w 0x4403f81dd0c72 0x11ec341844683c7 0x18fc24f8637085e 0x6c00c83a90aaa))) (q (q (w 0x2c03885b70406 0x4cc07880830756 0x440f180750262 0x17f40ee863900fe) (w 0x146c2a341dd832e 0x1c8c20283630e72 0x10bc223830f062e 0x127c413801b0032)) (q (w 0xe8c1d5800b03ba 0x3c40f180830752 0x4403f81330262 0xe043a5408380ea) (w 0x20c03a81330262 0x17f203fc01100fe 0x28409f4083832e 0x104c20240f1821e)))))) (q (q (q (q (q (w 0x34c00541dd8212 0xe0c07841e381b2 0x18f43cc854b0e7a 0x158c2aa82fd0512) (w 0x12b403a81410022 0x1a8c1a9863f073e 0x7742e5840300fe 0x18fc08481570826)) (q (w 0x4416082c30bae 0x792078c2bb00ea 0x74424941f382f2 0x101c2c3827b8a92) (w 0x34c34f800b06aa 0x9c4099812f01b2 0x1acc30281f304ea 0x14441f1874f04f2))) (q (q (w 0xe7c25680830ac6 0x1d40af85cb0c5a 0x4425286350942 0x9ea187c07f0d46) (w 0x10141db83b109ce 0x1a7c0058355080e 0x4cc09780d901a6 0x91213dc4a104ea)) (q (w 0x3642a4827309ce 0x6540ba81d7000e 0xc1c13d819f044a 0x1b9425281610526) (w 0x18d40db830f0c7a 0x18fc25084a50c6e 0x18540ad85d7058e 0x442b182bb01e2)))) (q (q (q (w 0x20c3518075032e 0x3c603f839f095a 0x20c2b184a50e01 0x6dc03f86a3073e) (w 0x20c35184a10c6e 0x1a5a13dc60500fe 0x3c403a8141073e 0x6dc1a643538aaa)) (q (w 0xd8e041807f0d46 0xd8c1cf87430105 0x1a04187863c86e7 0xc3e03a82ff0526) (w 0x67c183854305b5 0xc3c138819502e2 0x65c114878909ae 0xd4c30a815b04f6))) (q (q (w 0x10ac1b1801100ea 0x1fc35184a1094a 0x101c1db83b10566 0x4bc06c80d3080a) (w 0x9ec078855b0ac6 0x1fc1b180750022 0x65c3c2813e832f 0x44078855b0ac6)) (q (w 0x3c61b9805d06c6 0x9d413880d9044d 0x20c2b181f3032f 0xd8c008827b073e) (w 0x1fc35180f106aa 0xa4c3c5863c8107 0x129431a808304f2 0xd4c30a815f0b96))))) (q (q (q (q (w 0x18b435180750022 0x4631c827b00fe 0x1a8a03ac1810c69 0x46008807f0936) (w 0x1fe18b83a7117d 0x5da041c1ff05f5 0xcd419740f183be 0xc3e083813a84f7)) (q (w 0xd4e241887f0a91 0xc5c1a086870a49 0x135c26a80a706a6 0x149a1a9c8a309ce) (w 0x29c1a983638d0e 0xd4e27384d709aa 0xdce03180690b5d 0xdcc2f3805f0b69))) (q (q (w 0xe0618d837886e7 0x9021c1c38b0971 0x29c1a0846102e6 0x18121cfc4d709aa) (w 0x2f4134407580ea 0x1494053868687fb 0xe7e26b84d5073e 0x10862f880ff0bb5)) (q (w 0xe7e24b849f073d 0xd8a227c3a909a9 0x135c26a80a7073e 0x184403485e486c7) (w 0x11a60e781c2873f 0x4ec06382e50d25 0x4f2237c1e10272 0x11bc1be80c700fa)))) (q (q (q (w 0x11f617285e286fb 0xa4417282e70bed 0xba435d847c890f 0x11be174847d08de) (w 0xba423e815f06f9 0x11bc0878291090e 0xba423e815f090e 0x1b84340437d8522)) (q (w 0x1f4005446f89ae 0x121e17385f888fb 0x11f22aac0a304ed 0xdf430a455b80ee) (w 0x9dc051888886fb 0x15f60ae88068abf 0x101c3b1808106b1 0x176e3a384f68b6b))) (q (q (w 0x151a2f2c02701e9 0x1f409f45f990b6 0xdf616e837c8cd3 0x135a27ac5db09e9) (w 0xb7424345db8efe 0x1a0e1c58378890f 0x2041d584a709c1 0x37433f80770016)) (q (w 0xb9c2fe40818e06 0x9da040c0810d17 0x121c155818f0496 0x128c0e142ab86fa) (w 0x684243807d03ee 0x140b8828f034e 0xef419283f480fb 0xea426a83db07be))))))))) (q (q (q (q (q (q (q (q (w 0xdf417385fd0efe 0x37403e82ab04fa 0x1a2a0d0c081000e 0x68604081a1031e) (w 0x135213ec39d0ce9 0xea433ac3db0a3e 0x121c0c7883b0efe 0x20400381a10526)) (q (w 0xb94302408181ba 0x302349c0810343 0xeb427040c1820a 0x101c3b183588d3f) (w 0x19a606d86688d43 0x2a351c18f04ed 0x4fa359c06b00e2 0x10aa35dc227010a))) (q (q (w 0x152235fc4970932 0x155c25c46c989ce 0x3e405a80f28db3 0x124a05ac0c7004a) (w 0x6a4079436d86da 0x4e405086a08927 0xa8c18646a18012 0x1b96211846a8db7)) (q (w 0xdb62a4836d0a95 0x149c378c3410fb5 0xc4c3ee46f38a4a 0x13e637984f9077a) (w 0xd5c37bc10d0809 0xe6c188839c8df3 0xe7618a83988737 0x3d237ec4cf0859)))) (q (q (q (w 0x104c0b546ff8056 0x1c1e02381128e03 0x118e260849908c5 0xc5a384c2a30a49) (w 0x15a43bb470f872e 0x6b41a084648e23 0x1b3431f44658a42 0x1a6e34d86148a43)) (q (w 0x1b3620a82d50a9d 0x118238ac29304e1 0x3da38cc49b094a 0x7b4186471b86fa) (w 0x374040813d04ea 0x1c9e14985288103 0x96c398c1d302ed 0xa4c2938309061a))) (q (q (w 0x18f41f185ca8e6b 0x18b404085ea8e77 0xba41f087350e76 0xa3c18640818342) (w 0x68404082110e6b 0x157e069855e8103 0x20616e80810c29 0x13443a0c0a70489)) (q (w 0x44409f474384a2 0xcf424e84608e8b 0x1d2616e86148e8f 0x9c239dc73b0c59) (w 0xa4c39d474b84a2 0x1c0c0c782750d26 0x68417485eb025e 0x17aa3a7c7490102))))) (q (q (q (q (w 0x7bc183475185d2 0xf5c19b87ca8eaf 0x1dc1d5800a8eb7 0x37433f866907b6) (w 0x18e41c587108ebb 0x18dc2db863f0c42 0xc1c12d8177059e 0x12a4251849d03de)) (q (w 0x11243f781610312 0x1d3c3ae873b0e4e 0x2043a883e10342 0x13a420c47118e92) (w 0x914201876309ce 0x9c406982510e86 0x1fbc0ad871104ea 0x1d443a7875d0e76))) (q (q (w 0xf840d087490102 0x1d443ae873b0526 0x1d3c3a481a107c2 0xc043b382da8103) (w 0x1c4435b83068e23 0x9bc128824509ce 0x83416783068e93 0x1d7612881770e9f)) (q (w 0x9d4138809f0489 0xb9c04085fc8ecb 0x9640d481768103 0x3e4184830d03a6) (w 0x17dc0af80c90e36 0x17de1be83e1090e 0x1c6c139824f02ed 0x83410883e10192)))) (q (q (q (w 0x18141be815f061a 0xb9c16e85f70c2a 0x2063a8808105ca 0x93e1eb83370a51) (w 0xb961f085290e75 0x5da1bec67d0bd5 0x16422fbc219043e 0x3fc15a467d81fe)) (q (w 0xf040da471b858e 0x1d9e1be8614836b 0x22a23b5c1651159 0x15ac2d2476f82d2) (w 0x12361ca848c8ad7 0x14f225bc569096d 0x31c2be453d8ad2 0x169606f86a28afb))) (q (q (w 0x93a351c5371179 0x1c41e424f87d2 0x8262b882088eef 0x1a8205ac1730169) (w 0x159c3d046a1821e 0xdde20f83768acf 0xf1a20ec41d0f9d 0xb8433b47798836)) (q (w 0x21c00280888cef 0x22600380b4810f 0x19da05ac52d0acd 0x5c40d45678ae2) (w 0x1e160c7883a8cef 0x44e00280070225 0xc1a234c46903ed 0xc1a3c5c28b0596)))))) (q (q (q (q (q (w 0x34c3cf47938516 0x16d62da813e8f33 0x1e6e2b185610795 0x9cc00580a709c1) (w 0x28c122479f8d26 0x1f2e24e868a8f83 0x1f3e12280070329 0x9d23bcc31b0ef1)) (q (w 0x41444447d1802e 0x1f7e0c886f28fbb 0x1a0a052c0a509b5 0x9443e046838636) (w 0x17d23e0c13f04e6 0x137427385f59016 0x1f9e174855d0aae 0x3b43f6c3d101c5))) (q (q (w 0x9143f387ef09aa 0x27c12685f10bde 0x9d413887d10266 0xba4251877f03ea) (w 0x17f415d81a10526 0x1cf420147e785ce 0x6d406e812f01a6 0x1fc60d082930f82)) (q (w 0x188431a87790c59 0x37413784db0742 0x20160d080810ac2 0x2014406c703027d) (w 0x129c254877f031e 0x1fc427385fd0e22 0x1f9c0d082e704b6 0x228c1f9471182b6)))) (q (q (q (w 0x9d40b980dd0eca 0x129c3bf87df08c2 0x17f43f8c5250682 0xb9c0af87110fde) (w 0x1352388c1a10526 0x70c12280050fda 0x7dc04f824d039e 0x1fbc3ef80ed04e2)) (q (w 0x70e149830d106e 0x46c127849104f9 0x12427384e902ce 0x1d243a181cf0076) (w 0xc3413881f70eca 0x35c41b825b0526 0x1d3c19884f88077 0xec0c4826f02ee))) (q (q (w 0x129c06b80df0016 0x1dfc0e1825b0952 0x1f9c38885e10946 0x20dc3e58293061a) (w 0x1ee42f4403b8342 0x158c2b080b70076 0x179c25385ed0102 0x1c4417485e10952)) (q (w 0x68441b8293061a 0x1d742fa403b8f96 0x9cc3ef818909ba 0x128c2f7803b04ea) (w 0xaec38885e10be2 0x155c1498837061a 0x6843e582e90aba 0x29c05185b48077))))) (q (q (q (q (w 0x185208dc55b00ee 0xaaa01dc2dd0076 0x63c06c819700fa 0x684088810f0016) (w 0x1ec203ec4870d56 0xc6c04085630ac2 0x1a9c24384a70c2e 0x9da0e1c2dd05ce)) (q (w 0x70c09f81f50236 0x128c35581a100fa 0x1f409f411b890e 0x1a4c06e827503ea) (w 0x1aac0d0811b0c26 0x1f601d82dd090e 0x46e2b085570d09 0x1a0c31641cf8102))) (q (q (w 0xb9c2b185b70d4a 0x1f2c31c424f80ba 0x4ec02281f684fb 0x78c0d042ab80ee) (w 0x78c23e813c83c7 0x78e0d0855f0556 0xec040811b0c79 0x9e413e84a70c6a)) (q (w 0xc1c09984688237 0x1f40d0811b04ea 0x18b208dc1e30946 0x158c2b086210f72) (w 0x19fc05b86350102 0x1dc0fb8045027e 0x12a425381a10236 0x73c2f9411b8ea2)))) (q (q (q (w 0x17b43e585f10076 0xba40d0811b0322 0x5da01dc07d0f8a 0x20ac44441338f32) (w 0x1dc18741cf81a6 0xaae186807c83c7 0xaac13681f50279 0xee01d81a10236)) (q (w 0xe2c0fac4a90c41 0x1c0c33f426d8b6e 0x63c06e879f00ee 0x68408d862d0322) (w 0x2dc40642ab8952 0x1884127831b0f36 0x20415583c50c6a 0x68408d818f0322))) (q (q (w 0x1f40b084a904fa 0x1c8c2d3403b8076 0xb2c0bb407d80fe 0xba401d85ea80ff) (w 0x20606481388077 0xec345411b8212 0x93e0ad87b68077 0x1b6213ec44509ad)) (q (w 0x2a155c03b03f2 0x1a2a23ec197031e 0x85430a426d84da 0x1a2c01d82dd04da) (w 0x16dc1c5862084db 0x112c29285f2890f 0x129c34544918892 0x9440f782708ac7))))))) (q (q (q (q (q (q (w 0xa2c2b185ed0922 0x1a2c108820d02ee 0x1aac17481a10076 0x9b40fc85570972) (w 0xb5c2a542e98076 0xaae13682aa8923 0x187a2b1c28b0d6d 0x128c3648619096e)) (q (w 0x2c0c780d91076 0x74c13681f90342 0xb74345803b03ae 0x70c09f426d85d2) (w 0xba434981c38c26 0x156c136811105ba 0xa340bb82e90d16 0x9b601d81a70342))) (q (q (w 0x7c40f78555027d 0x158c30e826d01a6 0x1a2c01d81a105ba 0x34c41541f185d2) (w 0x1c0c069813e84db 0x7b60cb800b03da 0x7b60f6800708f9 0x684088867f0385)) (q (w 0xb74174868b00ee 0x1a2c01d81a103da 0x1fba0e1c1f105d2 0x7bc13887490fe2) (w 0x4fc0648009095a 0x44409d815b0342 0x70c174868b00ee 0x1de31e81f10076)))) (q (q (q (w 0x68403b813308f9 0x84410681f105d2 0xee01d868b0386 0x1a2c03bc4a70c69) (w 0x18e401d82ab0896 0xc201dc68b093a 0x1c8c2a54133868a 0x70e110873e8343)) (q (w 0x7b624584f510c1 0x77a0f7c38b096d 0x844183405b80b6 0xea43e141f18546) (w 0xb7642784768557 0xf6c1ef83350eb1 0x12b61d4867685d3 0x14a200cc0190fa1))) (q (q (w 0x12d227ac33d0676 0x80c1c1455588f2 0x158e10185ae8ab7 0x14ea2d3c0d704e5) (w 0x16d623d856909be 0x1494384829d02ed 0xa3414b81768bc3 0x11402487528bcf)) (q (w 0x17ce06c800a808b 0x19ea2fac03b056d 0x109435146138076 0x149427981768cf7) (w 0x1f24183821b097e 0x1a1616781768d07 0x1a4e341868b8596 0x2292352c05f0dbd))))) (q (q (q (q (w 0x150427884c10ce2 0x116c29285290a86 0x1a9e34982210d06 0x1c92355c4e70a49) (w 0x1cc29483ed0e7a 0x14942a084c109ea 0x1b6c0b586ab0d4e 0xb44349822108b6)) (q (w 0xada353c49b0d06 0x6dc15bc03b0a6e 0x1b8e29a86e28db3 0xec36c864d0c12) (w 0x3f409781310f82 0x13d403985fd0462 0x14942a084c1093a 0x125c15d86a70936))) (q (q (w 0x1aac11086830db6 0xc5a098c69308b6 0x13c426084f5072a 0x116c11086830a82) (w 0x1efc34946838d26 0x5da098c1310d06 0x4c4151829d0916 0x14340c087168d07)) (q (w 0xa8c0bb469385d6 0x1b6609886a7853a 0x16a384c49d0bf9 0x1cbc322405b838a) (w 0x143432241c58e0a 0x7160e285090e0b 0x1834303853510a1 0x2dc1d081c50c12)))) (q (q (q (w 0xf40e2c13f080e 0x712388c03b006e 0x1c440ef81830092 0x44424c803b03c2) (w 0x7840b0815b00b6 0x86c18584c106ce 0x2fc05c85c88307 0x1c041cb8722838b)) (q (w 0x125c260830b0306 0x9e42a484dd0a3a 0x86c09882a50526 0x1a0c36c82cf0d92) (w 0x142413241838e12 0x60c2a64367846a 0x60e34186d9059e 0x172601d85090e2d))) (q (q (w 0x7142e280bb0c05 0x5260a485b68177 0xc220e2c03b03cd 0x17c2f745c58596) (w 0x712341c1b70b76 0x442b246d980be 0x1c460db86d88e03 0xea43b182e90805)) (q (w 0xcdc1a0865c8e2f 0xccc19d865c8e5f 0x2c1aa875a8e7b 0x197426c843d013e) (w 0xd841e085a90556 0x1c5c3a9872f062e 0xd861d484030ec6 0xc2a21ec41f06f5)))))) (q (q (q (q (q (w 0x2fc134473f82c2 0xad601d82b48e93 0x18b23a8c0170271 0x1434285860501be) (w 0x1a6c279856e8ebb 0x1e6e03486208f33 0x168a3cfc0630b6d 0x91c11c84e30b06)) (q (w 0x91e07f82b48473 0x106020803701e1 0x3c63a685b10c35 0x6fa271c47b0d45) (w 0xc2a0dfc4770946 0x340c345838432 0x15e42c081e503ce 0xbde15d82f6801b))) (q (q (w 0x15e611f87d309b5 0x16522c0c1070f0d 0xec17c45a38076 0x1d3601d85648b63) (w 0x8223c3c03b0e01 0xa742934209829a 0xec38d47b189d6 0x754091471b8a62)) (q (w 0xece1d984e483ab 0x1b8a272c5350f0d 0x139c2a546e38076 0x1ee629b874c8f6f) (w 0x15aa3dfc15f114d 0x108c35147c58402 0xace01d82b28f93 0xecc26647cb846a)))) (q (q (q (w 0x10a41a943b38992 0x178622a85e08fa3 0x17a2120c0a70481 0x10bc22345e98176) (w 0xaec371442f893e 0x1c8602f87208fcf 0x13e2387c3950e1d 0x15223f6c6f304a2)) (q (w 0x2a12bc25704a6 0xd0443447ef8186 0x10523f8c6bd0d56 0x1af435587b70682) (w 0x11841a08526882b 0xdb2402c84d09e6 0x20360ba84f3049a 0x1f22408c42909d9))) (q (q (w 0x13cc1b647c988f2 0x114c1f885289037 0x18cc380481d8532 0x93412982709053) (w 0x20f611f88589057 0x1d92421c1890ec9 0xb8a427c1e902f2 0x14b432642e383fe)) (q (w 0x117c294452d8a5e 0xd140174851862e 0x214e2b48638805f 0x2166287850b0c0d) (w 0x14941dd834107e5 0x2f42e143bb8a4e 0x14a242dc3c50176 0xa7c293486388a2))))) (q (q (q (q (w 0x14cc314429f89e6 0x8041cf48698c4a 0x1db6211876c873f 0x1d921bfc31b06fd) (w 0x1540944881831a 0x227629a8628910b 0x492442c2d51109 0x1d92452c40d015e)) (q (w 0xa2456c6bd034a 0x1340484029852a 0x18bc2868602852b 0xb8417d460390b2) (w 0x2166209854c8c5f 0x49214ac02b0529 0x214216cc2d903b2 0x13ac29247758eea))) (q (q (w 0x133e267852490a3 0x181a45dc1cd02ed 0x183245ec5090a0a 0x7b2306c8bd0e0a) (w 0x14cc32841ed859e 0x189629b86248e0b 0x17ba327c5370c9d 0xb2c1b645ef8a6e)) (q (w 0x158c2f848c182ea 0x17c60b4830a8ac7 0x1822461c25b09ad 0x6dc32546098a6e) (w 0x22ae16588aa8c97 0x892462c487096d 0x20ca463c17302ea 0x1414320483382d2)))) (q (q (q (w 0x14d4298865a9197 0x5160a285d6919b 0x108410180ff0b59 0x16b638d85d68843) (w 0xdb2468c3570015 0x9d2469c17509de 0x86c18348d581da 0x2366146888c91af)) (q (w 0x236e16782190e7d 0x237610f81670db5 0x1d9246fc28f0d31 0xf0c05948e19056) (w 0xc12059c1230252 0x21e21e1c1670432 0x17e403f487985a2 0x1c6203fc4e70f6e))) (q (q (w 0x1c6635586bd0682 0x1af4451845f07e5 0xeec03f48e38d56 0xc6c20e48e589ce) (w 0x75c42c816a91cf 0x216618483070432 0x196a0f6c17503d9 0x1942296c52d0e0a)) (q (w 0x1902382c5370a62 0x8427046418a6e 0x136a474c27507be 0x133a222c715088a) (w 0x10fc32e44cf8876 0xf4c223443f8e4e 0x113c21f851b04de 0xf4e1d48445099e)))))))) (q (q (q (q (q (q (q (w 0x110c34083bd0cb9 0x10fe1d4846f09b2 0x1a0418a83c10f49 0x11161f48460862b) (w 0x756166830303a9 0xc22181c2cd0785 0xc0e18181671042 0x19121e1c167115d)) (q (w 0x1962237c4fd09fe 0x128427044cf8a0a 0x195c05a86528c8b 0x19460db86508ca7) (w 0x220232bc4fd0b29 0x133c323465982e6 0x194c32a446f88de 0x191e2828642899f))) (q (q (w 0x194e31185050c51 0x23a232ac2cf11ad 0xf4c13a46818752 0x1aac22a844111ca) (w 0x110c1d283f487a7 0xe961ed83df066a 0x21c2220c89306d9 0xcd41fa4871859e)) (q (w 0x1bca19ac3db07be 0x67c18343f589ce 0xf4a440c2710f9a 0x6dc0f948938526) (w 0x22be0eb822483e7 0x20da32dc7a10cb5 0x13e43b248d785b6 0x1f343e7876491d7)))) (q (q (q (w 0x137e26f880a8f9f 0x2102337c5370cdd 0x1af43f883f511aa 0x1c8c03f480b8522) (w 0x1aac405845508a6 0x1fe14881310522 0x1bd2098c1690f65 0x37434047b380c6)) (q (w 0x2413686ba8d03 0x142c3184245848a 0x142c2ea426d8c86 0x6400545d58bb2) (w 0x4e409e81070bb3 0x4d22f9c7fb0be6 0x64c0cb413580d6 0x36440346318016))) (q (q (w 0x1acc06e813c8d77 0x111e26984468d67 0xfc04283270015 0x1c0ca855e864f) (w 0xfc256800a8abf 0x1fee06e8139027a 0x1b42405c03b0169 0x98c09e46d1859a)) (q (w 0x4ca46ac0dd0abe 0x7840784133835e 0x216e12f885a81e3 0xac215cc03b0571) (w 0x106c1c042b18076 0x7b60c181ec8703 0x1dc220dc1590b01 0x14dc1e745818ada))))) (q (q (q (q (w 0x1cae175872a879f 0x158a171c14d05c5 0x107c2b244218842 0x146627f8518883f) (w 0xf3a1b3c03b06cd 0x142c1bf43cf8076 0x107e177841e86ff 0x6fa297c52f0b69)) (q (w 0xc4c1ce41bf8906 0xb2c4638792873b 0x1596238842a8ac7 0x23941dd88e30f22) (w 0x1cd21e9c3d309ce 0xa2c2e245b5843e 0x9cc3a088e88e6b 0x98c14781ce8e83))) (q (q (w 0x1dc606e813d11aa 0xc9c46d85b502ed 0x4f439a87710eee 0x1762193c0dd0272) (w 0x4e409e803f039e 0xe942af45d981ba 0x37419387fb075a 0xc9e2ec8291051e)) (q (w 0x168a1d2c47b0c6d 0x1d322afc63f0d6a 0xd6a299c6370a66 0x128424f8771890e) (w 0x78432f87b90c6e 0x18dc29b87008ff7 0xec3fd8639092e 0x18fa46ac1610d6a)))) (q (q (q (w 0x80c0f748e58a62 0x235646a85ea83df 0x18ea476c4a10c41 0x127c31a48ef9012) (w 0x1ff431b48f18c6e 0x10742e547fd85ce 0x1f8a20ec62d0e76 0x10740b485b7090e)) (q (w 0x23c431c86210636 0x1ff423384970942 0x107635a88d50c5a 0xe02299c5330c75) (w 0xb9c40447fd80c6 0x168c31f48098c76 0x168c03f83d28b47 0xf4e20e82931012))) (q (q (w 0x197c2d1c4a51189 0x18dc0b084990c72 0x202631f81e1093e 0x18dc0db84990e3d) (w 0x16dc02f81e1093e 0x175c16387a28e3f 0x20242f5871f02ce 0x127c31b81b70c7e)) (q (w 0x1c7c03f88928e3f 0x141c285863b0c6a 0x18b41e985610ab2 0x80c2dd407f883a) (w 0x18c21e9c1b70c96 0x106c005441d839e 0x15861c583808837 0x20aa2ddc7b90c6d)))))) (q (q (q (q (q (w 0x9f611e825b04fa 0x1fea318c6b50b75 0x1c7e31c81770432 0xc340fc87710c71) (w 0x128403f828f0b6a 0xc2a3b8c631093e 0x18cc03f87350e3e 0x1dc42af8631093e)) (q (w 0x157c39a87710d0a 0x237c0bb463180fe 0x157c39a86310da6 0xa2c184407f80fe) (w 0x16dc0a285ea8abf 0x1d342518704828b 0x129c319807f0bfa 0x18e2318c07f0bfa))) (q (q (w 0x18da38fc1610cbe 0x18ec31c863f09be 0x50c2eb44df8a5a 0x1d940cf87ce8287) (w 0x165427f86348a5b 0x210a2cac63f0076 0x87c243477182e6 0x165431e47a382ee)) (q (w 0x175c16384de8b2b 0xa3c32c44df8c7e 0x18e42d186368cb3 0x168e0b0871f0c7e) (w 0x18da3fdc3a907fd 0x168c2eb85eb0cfa 0x18fc2ca849f0bfa 0x135422183de8b47)))) (q (q (q (w 0xea421f831504d6 0x168a18ac49f094a 0x137a21fc595094e 0xb6a221c595093e) (w 0xc2418681d304fa 0x16543188443062a 0x1c4431b427d887e 0x18e42db865f093e)) (q (w 0x16540b3815b0bd6 0x2a21fc5fd04fa 0x3743ee8139020e 0x195c32644438eee) (w 0x137e1b982e70c26 0x137c40582030b7d 0x1294267865b0bfa 0x9f422182e7119a))) (q (q (w 0x165421f85fd0c62 0x5da221c595093e 0x1964267c8b30abe 0x110c1e18595087e) (w 0x111c13b444384fa 0x209c0c9832b08ca 0x41c09e800b0cee 0x3742ec87dd0272)) (q (w 0xcae462863684ef 0x712223c6510389 0xdcc223832b0c96 0x127c18681f9094a) (w 0x18c418a85fd04ee 0xf0c26741c58b2a 0x10fc22181c50b6a 0x18f42ca84a704fa))))) (q (q (q (q (w 0x9de14588b0838b 0x1ee213ec7a10c75 0x125c31a863709fe 0x61a18ac63d038a) (w 0x15fc2c785890002 0x71424c83148003 0x7161478770830f 0xc56237803b11dd)) (q (w 0x18d431e866f0c6d 0x110e3ff87cc887f 0x12e221fc03b087d 0x23a406888590f46) (w 0x1fc31c86670752 0x110c11e868103f2 0x10fc2508187060e 0x111e18a85fd00fe))) (q (q (w 0x199c27f851710e1 0x18e431a863d02ee 0x9e4145828f08cb 0x111e0c3843f088e) (w 0x18842db86670ab5 0x24a267c1610c72 0xfc01c873d005a 0x2c46887530e4a)) (q (w 0x34406f80d702d6 0x133c0bb83a911d2 0xc0417f843f0942 0x111c16882cb059e) (w 0x61c18a85fd00fe 0x18e43d1835a805b 0x1cd4186878d03f2 0x10fc2508187005a)))) (q (q (q (w 0x10fc39a84648073 0xb401c828f04f2 0x18cc2dd402d830e 0x18ea01cc02d0946) (w 0x14dc31b43158a6a 0x10fe108830c86b7 0xb4251846f0a65 0x113c22587aa888f)) (q (w 0x10ac3a6864f0c82 0xb422380390946 0x18d427f863c88cb 0x5da232c63908ca) (w 0x1cbc19c86b70362 0x9ac137832d0e9e 0xcc4155865d07b6 0x111c25484ed0752))) (q (q (w 0xb401c84a30856 0xb623283e1030e 0x13fc01684970b75 0x18f2016c6350c7a) (w 0xe629b803b04fa 0x58438f87690b6d 0x213ec4a50c42 0x3fc15b82b9058a)) (q (w 0x197c0fd81670bae 0x1a40f581e703fa 0x1294310827d0bd6 0xec29b80390986) (w 0x17f431c88f1036e 0x6016843104be 0x197c18585b50d09 0x1a4309873503f2))))))) (q (q (q (q (q (q (w 0xc9c2f584a50c42 0x17f403f863911e2 0x61c01684310002 0xb424c802d094e) (w 0xb622585188003 0x7aa01cc2890acd 0x222203fc1e5073e 0x43443a418782b2)) (q (w 0x2ac0b180f283fb 0xade209840284fb 0x1f4a15cc1570101 0x28c05242c5814e) (w 0xc9e1a4843c814b 0x20ea196c5f90921 0x4443de439f800e 0xdb616b836c87b7))) (q (q (w 0x1452223c35107fd 0x111c3d2446581ae 0x124642d85e8888f 0x201a267c2bb0565) (w 0x35443e44df81b6 0x145e063870a8a2b 0x197228cc3fb070d 0x1dcc26b41b38366)) (q (w 0xd9a299c5270f3a 0x5c1ee455f817a 0x5242f5401b8036 0x5542db41498b96) (w 0x1dec0bb457f8b96 0x163e22d88568b13 0x165630e84ff0c2d 0x1802101c2030e55)))) (q (q (q (w 0x18e22d1c6230a1a 0x436243a5874a 0xa8421f45bb8022 0xb0427f85dc887f) (w 0x7642a445bf8dae 0x177619286788bb3 0x18542eb81470bd5 0x2ac06280f48bd3)) (q (w 0x15fe2bf86148c3b 0x17f2318c50d0c09 0xb8445046418cca 0x118c3e384c08c97) (w 0x18c6318863488c7 0x18fa326c2790acd 0x604305464f874a 0x214c31f460b8c86))) (q (q (w 0x195e0d387f08ca3 0xf2a1e3c011078d 0x441e643cb8022 0xf2600883c8879b) (w 0xdd21bcc01106f1 0x441bd43758022 0x2d600880b486f7 0x1ee232dc0110fed)) (q (w 0x443d4466f8022 0x600880008cef 0xa8c44a845b1121 0x460c1817308b6) (w 0x2ee05d84910bc5 0xf2a22dc23d02ed 0xe841e44491817a 0x139c34788648bc7))))) (q (q (q (q (w 0x19f61d083cc8cf3 0xf3a340c4e90f39 0x187c30c85d1058e 0xdd61a483748ba3) (w 0xe02342c55703cd 0x5e436f468f80c2 0x1c7e25385fc8e23 0x1cae146874b0a4d)) (q (w 0x7923a5c0df113d 0xb72006c00d033a 0x128c2fe419d86d2 0xb8617086768e9b) (w 0xffa018c3430061 0x1a421e4327864e 0x19de0af8138887b 0x19b2173c2e70e41))) (q (q (w 0x2dc1e645938b26 0x1dc642f86bc8e43 0x7660e981d9012d 0x131e2a98551098d) (w 0xffa3b9c1e90bf9 0x15c430a437586ea 0x1e8e24d87a18c72 0x18d431d86930c09)) (q (w 0x1eae22c888a8f53 0x154423584250c75 0x11ae31b81b70c6a 0x1e7429385f91089) (w 0x179c3d447b98a96 0x131e21284c68bcf 0x20ba3dec7a30c41 0x1a1a29fc4e70a7e)))) (q (q (q (w 0x92c0538177052e 0x15bc34d86c709aa 0x15bc29282790bce 0x12742fe86bf0932) (w 0x122c29f85e78f42 0x125c2b787a30d36 0x74c2f3453f8f42 0x11ac27386c90f8f)) (q (w 0xd041f4853f0982 0x15bc34d83110626 0x12742fe84970932 0x12ec2f3446b8f42) (w 0x1a6c39185470bf2 0x19ec31d44bb8f42 0x15bc34d84bb09ce 0x125c31b84990c6a))) (q (q (w 0x11ac3d0849d0bfa 0xd04357854688d7 0x1e842b784c10a36 0x1a6c23584790f1e) (w 0x1a6c3e385488977 0x1bb225fc7a1097e 0x181228dc5530aa2 0x18ec212851b0a5a)) (q (w 0x1374273851f0c6a 0x126424e84970c6e 0x12ec25f84f30f42 0x1a6c2b7846b08f2) (w 0xed424b87a488d7 0x1e843d1870f072a 0x200a1cac46b0cc2 0x151c31b83a109ba)))))) (q (q (q (q (w 0x154c2a8849707fe 0x18ec1cc836900e6 0x1e843d1839d10ca 0x17d2039c56f0d36) (w 0xaec1ccc4970cca 0x18d21cec7a10aa2 0x1e841ca849900e6 0xe56235833b0cc2)) (q (w 0xdd21dac43b0855 0x1d6c29143758cfa 0x153225dc7d708d7 0x125c3d28489073a) (w 0x1a6c20180fd0f46 0x122424087a4873b 0x12741ce85fc897f 0x4ec10e831e873b))) (q (q (w 0x12401e804303be 0x5b2024c3fb06b2 0x4c09e8347072e 0x3641cf82630042) (w 0x101c08781110016 0x163c14c81770092 0x13cc2a182790f52 0x127429185290bfa)) (q (w 0x103c3d18499092e 0x1c8c22c86cb0826 0x4e34d8395073a 0x1a6c3cc82570a55) (w 0x4c2b74021872a 0x116444587a10742 0xe842b7839d0e46 0x1263d083950d36)))) (q (q (q (w 0x1a6c2b783950f55 0x1e841ce87230026 0x131a009c69b0ade 0x1264291863509ba) (w 0xe54365863b0c6e 0x36634d84810ade 0x18ec21287e90c59 0xc5c43386350746)) (q (w 0x364224845908a2 0x154c24484810c6e 0x1a6c2b780490f42 0x200c31b40d98026) (w 0x125c31d84dd021f 0x1c8c43386351072 0x154422c8451102a 0x5b634d856f0aa6))) (q (q (w 0x74c31a80730981 0x103c246854d0932 0xa9a039c69b0622 0xf74294881f01ba) (w 0x130424b8333105e 0x1b2c3d1854d03a6 0xc4c0b88021072a 0x15bc34d8073102a)) (q (w 0x8762a1852283bf 0xec433f80dd0b25 0x17f413c87a90b36 0x1b2c24c849d0a52) (w 0xa9e34d856f072a 0xfe410e85490e86 0x1cc40a831303be 0x77e34d856f072a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136352395354240),(1,218254266155014),(6,2068959301366527182478705550524458),(8,1121529364297031849),(9,115461607121025),(12,101167351849095),(13,118761685377159),(16,9187541525775651348609),(20,65288746528717261354746001),(22,4722911480553876947000),(23,1049431081818857606),(24,977373488317800582),(28,4464621008332886638617),(29,63),(32,71333560143779537324466315),(34,133605092581515),(36,105563787632723),(40,58337054090517623562469515),(45,39216972464638634777536187064275566730),(57,72846488539932025062531201),(58,126456051392551),(59,1433702),(62,1139544309810544779),(63,510089330454598243596951175206),(64,824246703410593945),(65,38688024583653881232490513),(67,927837191354318991),(68,55616823422433217888854151),(70,7379494858986439647366),(82,133605830647955),(89,465519862336850895076083253388),(90,68727597850686),(93,963870386419859479),(96,968361891486474387),(108,1067458675474440271),(120,1080969473349263407),(135,70726661984498327273398354),(137,86871888846983),(141,824246703410618521),(152,869295894494912657),(153,128103306305670),(154,87971601719435),(161,85764121813017),(162,86871888756769),(164,86871620321313),(182,72846488544438923224424530),(183,218256548134952),(190,118208171499662),(193,139104932995265),(195,6752224489640446550161),(203,828762947891486858),(206,8929282592500579123370),(208,139104597115068),(217,8966158070098450612428),(218,134706416558269),(220,8670987649669068832938),(223,76473229078266168074403995),(225,1085473625686335657),(226,1089977224978096297),(231,828762947488833683),(232,8744666513181148037259),(234,58337496888945382551404692),(236,7674696810111240904840),(238,139101778206877),(239,596758434119150170910020067457),(241,788217906391654539),(246,1139543762806513837),(247,4612194984014454841361),(248,1121502422705234089),(249,752159965804101679),(250,1433678),(254,111064097464459),(257,4169428061659701846030),(260,563012080190611473),(267,1085473625686343855),(275,98416425255046),(280,114912522731674),(284,36272091640008663909163026),(288,116010692018355),(290,40213325504489306854348913691786870918),(291,549472143243730973),(295,1139516820946149533),(299,139104060121269),(305,73148498413213370851410063),(310,1080990368768385136),(315,869295345544462493),(317,1035947225669755014),(318,55616380669045303061651592),(320,113813077770374),(330,515043810768819082324989821067),(335,1139547609419391129),(339,4888635182739134818982288105357441),(340,74960522106096258303393944),(341,133605160050823),(344,32988704620570),(345,67074236235818),(346,67074236235802),(347,139102315061402),(348,824246153520562329),(354,116010826260627),(361,1139544860908757149),(364,5111711971772919535653629929406612),(366,1090000867967975594),(368,549504033309073455),(369,4722659249833927499793),(370,1044952773643403353),(371,508932599234945041),(372,995413729243398294),(379,6973445756352803045424),(385,869295894427836561),(391,720663362090942603),(394,1982587),(403,8117513191789357686798),(404,797171222059499558),(405,8634004047192535212080),(406,9335151500565276950684),(408,133605831139506),(410,9150553451042148909206),(422,1695850),(425,9335174031210683580598),(429,1917051),(432,133606300901530),(433,9187577560622870315190),(434,62871706699349633019265160),(435,63225677144086),(438,626471413208890014737200677020),(439,124259243802738),(441,927828394320977935),(442,66495273902263153411538966),(443,508950193568473105),(444,43985767284750),(445,43435675926542),(446,86871082803233),(447,3837386685927263756335),(448,463918595744325646),(449,4722875446807444717585),(455,73148498413213370851410054),(457,941366125936386095),(458,14564196481),(460,1085434584432500762),(461,131955422773392),(466,131957099831405),(473,7545363418564829420328417107542066),(474,15705383139),(477,9187577548526832779416),(481,106114483200145),(483,531473140380483654),(484,531473140380483606),(485,531473140380385302),(486,531472590289027094),(487,58827899027503),(489,8855491076861515391019),(492,972895731307823254),(493,113810125013131),(498,136903762043084),(503,136903761952921),(506,76473745663680668939780263),(510,35666521691353802938302489),(522,9335174031207529119901),(525,716158662213771398),(526,8523224525001301680266),(527,4722915986900672438303),(528,72541379050645752696397851),(535,1089998668676251814),(537,118208238706835),(540,2914864813214439620625),(542,355825057190502431),(543,869290946692645017),(544,9335151511563211866289),(545,8486331036855090684078),(546,75264487757631218289139880),(547,1053963273178300555),(550,968361891486318726),(551,134156727894231),(557,1094475326778867880),(561,614091105973980459235259318432),(562,8486470661088258187398),(564,70729134109445421756694666),(565,75264635318065312367788238),(567,136355684073591),(574,6789226074074862731402),(575,37480722275684918531293224),(579,113259362263121),(584,4353827965996116664345),(585,55617118610871343442477204),(586,1135037413930541228),(598,133605092352135),(603,563012083009585200),(605,75264635367604908268863694),(607,9335137999114122969294),(611,4759782451802939383890),(615,103912036515882),(623,968361891486376071),(624,8486470663288824971398),(625,563012083009732655),(626,8590901363),(630,1139544311555612853),(634,136903225057464),(636,623997044361407791257462669479),(650,1094493471136538771),(651,932333094467477639),(652,8154397743114857177230),(656,16913465473),(663,4612231017211802509372),(665,616567893005251421378190950552),(670,563012083009683516),(682,1067423488015138864),(685,4722875446807444709393),(687,517961789661962265),(688,4169428079254035374094),(689,76473413397076021429518480),(690,15906685155),(691,508942495779250208),(693,68723839205408),(695,16644571265),(697,213856219643910),(698,9039481125597648617532),(699,968384983914987671),(700,1094498966614499475),(701,224851335921670),(702,87421443252359),(703,105563317993505),(704,544997684567400496),(705,869298093786661009),(706,120956615057555),(707,136355885244595),(708,869291496649851040),(711,1121528812863414441),(712,563008780447752218),(714,1117019164310954048),(715,1053876400886767654),(716,1094498968694866066),(719,3800308532600855978026),(721,1035941176207663182),(722,968374537145409671),(723,968375087236792467),(724,133605831188693),(726,85770295984159),(728,576496490458316832),(730,869295344739156113),(733,136352394903671),(735,9150620974244126269501),(738,1139516820946329760),(740,63225677144102),(744,76170960576725028734124079),(746,1035945572509343772),(748,1139544861982433421),(749,134156727500975),(750,968386083560824967),(751,138548934615101),(752,9187577554022981533865),(753,950324398467506198),(754,65289410570967669760229511),(756,105563720744993),(759,128653464657950),(760,869298093987930257),(761,73449032767654550889013386),(762,67074236170266),(763,106114953126033),(764,139104597278893),(767,1080959577744744497),(769,126458199982199),(772,128655075270710),(773,8855473083357954695207),(774,133056343490679),(775,136354878374007),(777,58827093696526),(782,65289927079803932852248712),(786,128656685883470),(791,4722659249833994739744),(792,15436529783),(793,136354878636151),(800,15704899627),(802,8671005660769378549894),(803,1080990362393010288),(805,4722875425365692899360),(806,833228057832972320),(807,138554573144173),(808,16913399937),(809,1089997567486255182),(810,1139543209829400749),(811,76473745663680668939722921),(812,1089998116370178217),(813,576527828351696951),(814,133605160050886),(815,95667176218673),(816,14832836817),(817,2287612463763440263185),(818,15703859243),(819,136354877808745),(820,968370137823658119),(821,119311441690777),(822,8486326530506415587462),(823,8590901355),(824,119311240405195),(825,116562259992721),(826,75264598406562216347639958),(827,869282149592932502),(828,76473745663681218024767700),(831,968374535870169230),(832,1121529912375287977),(833,8633787874405186363407),(834,580990743364321294),(835,101717040849042),(836,139104596893867),(837,139101174472872),(838,1139547611231568050),(839,3800421136337515831313),(840,968361891486441614),(841,517970585754984495),(842,55314591967526261657600136),(843,576496490458251296),(844,1085473625417785504),(845,16913006721),(846,1139531664957218976),(847,73450730012249808406995078),(848,1053955573241077907),(849,59380809351215),(850,216198623187427345),(851,136902151184556),(852,1117005969500332110),(853,1139547611231748280),(854,1139516820342284448),(856,1121530462063755417),(857,7932924198398517723281),(858,16644751479),(859,106114953126063),(860,7121253952754528780334),(861,824246703410520199),(862,1139547611231617208),(863,1974499),(864,788217356300238987),(865,16643973175),(866,16644489335),(867,1139547611231699122),(868,1139547611231781052),(869,1139547611231748312),(870,9335151509361906786461),(871,16644964481),(872,1085473624679514269),(873,1139543209829310624),(874,120960373612683),(875,1035913683047817277),(876,216198623455862801),(877,1121502421899878560),(878,7563885732483294199948),(879,216198623187427342),(880,133605831123122),(881,63225945579546),(882,1022384192871030826),(883,716158662750707862),(884,534855084039548722297055371362),(885,118211661627592),(887,65289669010057027776749704),(888,1080992019110371495),(889,9187577558973266985127),(890,481919248143532046),(891,120959836332171),(892,129207381500043),(893,1918659564040838266886),(894,134705611301043),(895,65289410570967669760229521),(896,70376932425790),(897,10671579270),(898,16913350779),(899,914317596245057682),(900,1974318),(901,932333094467453063),(902,35667111987164711735410735),(903,132505379938449),(904,752127529204310030),(905,4722659250934043115549),(906,1121502422369714342),(907,133605092442262),(908,9335174031208804188328),(909,68722832433181),(910,52593586324470443358371854),(911,1892398),(912,680108420758126662),(913,16980353224),(914,139102315430088),(915,1121523865061171383),(916,1117027414004408500),(917,1121515066753458342),(918,4353683833214512390169),(919,133606300901577),(920,103915929870504),(921,5571448169104933314598),(922,1139516820879220896),(923,139104060407989),(924,9335169527061367455956),(925,136353804386393),(926,133605092892873),(927,869298093987979409),(928,599232500181779688614419398806),(929,16443400371),(930,87421241901195),(931,1049465171041706152),(932,35666521691353802938302495),(933,972895730905047175),(934,1925166),(935,1139516820946280621),(936,720663361889624199),(937,133605092835482),(938,864776898751234109),(939,869298094524981415),(940,121510599164104),(941,8597218685024632193230),(942,83022188568679),(943,118211594494102),(944,968389382498336903),(945,14094540954),(946,1089972277175812262),(947,105563720646689),(948,2914864813214439653393),(949,106115020071065),(950,8597205120342162858031),(951,106114214731921),(952,1139547611231609016),(953,783660423244464142),(954,626472924366146531820909822121),(955,1089998115698892935),(956,4353895520541424107599),(957,106115020226720),(958,869294795654430866),(959,1859759),(960,2029371555880986820614),(961,136355885326525),(962,8929048386624566739079),(963,8590934134),(964,69520355895311878990446726),(965,1139516820879220912),(966,106115221528736),(968,1139547611231781084),(969,869298094457921712),(970,133605160050838),(971,139103993176218),(973,113252852031503),(974,136905573990569),(975,79170139185167),(976,16107700353),(977,13893107841),(978,1053963273178300620),(979,869291496716894365),(982,869298094524833945),(983,87971601817742),(984,1121529912375124149),(985,3947959050232421203985),(986,1035925232752582790),(987,1139547611231649980),(988,1139547611298758872),(989,55616491349509745386070151),(990,12885958734),(991,869291496448450713),(992,74055635504290659795386510),(993,118761685926023),(994,563012080190742560),(996,130307362480175),(997,549502380484780074),(998,8486331036855090659496),(999,73148498417721920294600872),(1000,9335174031210683621558),(1002,1121529913046130869),(1004,1139547611231781064),(1005,1080992019110232231),(1006,824246703410618515),(1007,75264635363083714307678375),(1008,129207381934285),(1009,360331405596811281),(1010,1121530461929537689),(1011,103911566794778),(1012,4353900032388126924879),(1013,106114683740217),(1014,623997044361407791257462661287),(1015,824242854582894726),(1016,76473745663680668939780273),(1017,531454995955236886),(1018,4353683833214512390166),(1020,1040432681274515591),(1021,133605428486346),(1022,3800421136337515962385),(1024,1040449725516931207),(1026,626472924366146514227314466984),(1030,9335174029561348661427),(1031,72542670448848202592682128),(1032,9335147005214604058805),(1033,9335151511563212128460),(1035,14764630091),(1036,118761684885527),(1037,76473745650166568704188588),(1038,1121523314298642585),(1040,869298643475431581),(1041,1094492920508293259),(1042,1103448436743397464),(1044,9150621006130567921726),(1045,103916131229862),(1046,9335169527061703000269),(1047,73148646153821141134328012),(1048,14832697501),(1049,1085473625417654417),(1050,32038452888361113923944458),(1051,1121502422705299632),(1052,1139544862318362829),(1053,1089971726278901906),(1054,133605830877331),(1055,1121523315238314134),(1056,1121502421899804825),(1058,103916265373864),(1059,1121523865061171353),(1060,133605428011155),(1061,1139540462862344349),(1062,1139547610493149365),(1063,599218596354145338991917260814),(1064,1121529913448792245),(1066,1139539913106366621),(1067,1121523865061089449),(1070,139104597016685),(1071,1139547611231625431),(1072,1139544862318100653),(1073,1121528813870317752),(1075,9335174031211086110920),(1076,1089999766509543502),(1077,4353949574183454040134),(1078,932325396946477190),(1079,113809252556943),(1080,1139544861915488429),(1081,60453412252694212653424774),(1082,111064097464474),(1083,616567891160405859624914133100),(1084,1139516820946133137),(1085,1121502422705299616),(1087,103916064104594),(1088,69520355917831526730317998),(1089,9039454100151123722290),(1090,76472675437228434505547921),(1091,1080994218402029740),(1093,9335174027911947329752),(1094,1139547609419415733),(1095,1139544312226742453),(1099,1121523863249158325),(1100,824246703410585742),(1101,932333094467453073),(1102,133054732394574),(1105,133605831155925),(1106,7859033637662647066764),(1107,869291496448458905),(1108,869287647553724561),(1109,1139516820744831129),(1110,626472924107829046800597549225),(1111,8855504605810728960144),(1113,106115557032093),(1114,869295894964723857),(1115,106115288629401),(1116,85221950218374),(1117,98967926169768),(1118,126456051982451),(1119,139102315413658),(1120,9335151511563211907253),(1121,1094498966950027442),(1123,1080963428250927248),(1124,115462278144147),(1125,1053968764628787306),(1126,16913416315),(1127,1695790),(1129,9335147007963584495797),(1131,623997042553370139366838861980),(1132,1139547609419407541),(1133,1139516820207952017),(1134,1121502421430018193),(1135,1085473625350676640),(1136,1089975026022015142),(1137,626472924476808980763803721880),(1138,2064507),(1139,35667112104275346087731225),(1140,69521167673662056447795350),(1141,623997044361407791257462694068),(1142,1925198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398822,get4 s2398822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c20583f9054d 0x1b2c0ef81770b1e 0x15bc34d8021072a 0x8744418546843b) (w 0x5dc2c78605046a 0x842a9855103be 0x3640b686cb0c76 0xe543d080490026)) (q (w 0x1c22009c69b0ade 0x1e8400985eb00d2 0x12644584c08043 0x18dc2fe80210c25) (w 0x116402481f9092e 0x15bc207840b062e 0x127434d83950f42 0x1ba431640498f42))) (q (q (w 0x18dc31a84250d1e 0x154c2a884970932 0x1b2c31d80130bd6 0x148c26e83330d36) (w 0x11641c483970b6e 0x3661ca856f0f42 0x103c20583170092 0x125c41740498d36)) (q (w 0x1e8c18883130cf2 0xe542b780490d36 0x1cc18b416d8f42 0x148c0bb84f10916) (w 0x15bc2c7869b109a 0xdea039c7a1072a 0x77e05f83cd102e 0x18ec24b886b0c6d)))) (q (q (q (w 0x1cc224832710ce 0xc6c0ef860502da 0x154c1e284990c6a 0x124010856f0f42) (w 0x8600985eb0d36 0x20e439b851d0f9d 0xe8c43383170912 0x1e8c03984510eb6)) (q (w 0x12741ca858f0092 0x1ce34d856f0f42 0x15340e980d90981 0x116442681770916) (w 0x1e841ca858f00e6 0x18b4024869b0ade 0x1ee434d40738042 0x206426540d9872a))) (q (q (w 0x154413c82350fea 0x17ac03986050aa6 0x18ec26e83950026 0x8431680d909ce) (w 0x4e2b7869b0092 0x18d424b83a1021d 0x154429488630eb6 0xe543d087a30aa6)) (q (w 0x364273863b09ba 0x1a6c02480210c5a 0x4fa009c0130ade 0x1c042866d0146) (w 0x1ef2010c0d30012 0x142c38040138026 0x185438985d68093 0xaec2d840738026))))) (q (q (q (q (w 0x171c2e9815110c2 0x116413c82990d9a 0x5dc24585230a4e 0x1f3206cc58f11b2) (w 0x1394314410f8a3a 0x184406c84e70ca6 0x36624d80130932 0x184430082df0e01)) (q (w 0x126c24c80d90b46 0xa7c120413f8026 0x139c29984d509ae 0x125c215886901b2) (w 0x36624c849b027e 0x1a242fc83f708ed 0xa340d68177090a 0x1b2c27384d506a6))) (q (q (w 0x4fe312889d0d7a 0x8042aa82f70d91 0x10b42ae86110026 0x17ea0b6c44904f2) (w 0x1af4365816d0efe 0x364313813f085a 0x4fe24f862481b3 0x33434a40d981b2)) (q (w 0x5c07a416d804a 0x8c04b8095022e 0x25e1298896802f 0x1a0208bc29d10a1) (w 0x5d440d41df9146 0x7a41e981ea843b 0xa9e3c68012853f 0xb7e1ff87070805)))) (q (q (q (w 0x7da17bc8c7060d 0x1b3c000431f807e 0xd661d4860c864f 0x12521bdc6c50e01) (w 0x1b3a1cac1db0a8a 0x7b6009852103da 0x12421cbc5090f0d 0x141431d439d87c6)) (q (w 0xf8e1a08460873f 0x1a5a101c05f0405 0x154403481e7055a 0xab432543fb8402) (w 0x8042a8803b03ce 0xfee01d83fa855b 0x16121b2c35f06c9 0x58c37f409d813a))) (q (q (w 0x116618885dc88a3 0xd1a23bc0cd0fdd 0xd0c3ac445788ae 0x65a244c0f301ee) (w 0x1d1c049448d8316 0xe7c31a41338266 0xe7c38044918e02 0x18b447385ca892b)) (q (w 0x1852265c6350bd6 0x13962e585eb0296 0x18521c9c393096d 0xd7c0ce451b85c2) (w 0xf941f780e2833b 0x1476009878686bf 0x16e228fc4870c71 0x4c30b85ed05c6)))))) (q (q (q (q (q (w 0x14ae382870085c7 0x18da296c0490c59 0x195c3b245338cde 0x1c6c31f453f833e) (w 0x197c3524555859e 0x1ecc31b456f8b6e 0xdcc36f45858b6e 0x163e32081e686e7)) (q (w 0x12422c9c39f0f0d 0xb6c31b83f50a6e 0x14b22cdc17111ba 0x18dc2f5853701ba) (w 0x17f431a86390ade 0x1e2444087cd0b36 0x414984a1094a 0x14b6137801d02f2))) (q (q (w 0x166e2da87310619 0x86443d845b11c1 0xa4c45a8161043e 0x74c22d45a38e2a) (w 0x16d443d830d11c2 0xd322d8c7150526 0x12422e3c2bb079e 0x864252845b062a)) (q (w 0x8a42e38837043e 0x11022e9c0010e2a 0x15d443b444189ce 0x175c31f864f058e) (w 0x6dc33185eb02b6 0x16dc31c86370a6e 0x110441b81f90526 0x20dc46387650942)))) (q (q (q (w 0x14b42e980010526 0x1c5411485c70bfa 0x15d62fe852d0002 0x438a82290b8d) (w 0x4296857510f6 0x1a0c14f452d8bfa 0x1084158429f83ca 0x203a14fc29f07a6)) (q (w 0x165a158c30d033e 0x7cc1a643d3893e 0xa4c29682750cbe 0x7ce2fe86390002) (w 0x14b40f981611135 0x16d4126873083e7 0xd36149887b061a 0x10860cf821902ed))) (q (q (w 0x9cc114855502ed 0x14ca2aac5eb0bae 0x1aac1cfc4a1073e 0x6340d282db0c6a) (w 0x1084183855502e2 0xd340b381f304ea 0x4149852d04e6 0x1bcc0fc83d28843)) (q (w 0x10841268251106e 0x14b4139827502f2 0x15bc2fe80010526 0x5e431c81f30bd6) (w 0x4149852d04ea 0xec0fa86210bfa 0x1cd42cd887a83e7 0x26405841f58526))))) (q (q (q (q (w 0xb2c446825d077e 0xf4416f409989e6 0x215c0da809d01c6 0x6340d286f307ea) (w 0x17dc18382cf02ee 0x7d40b481610132 0x9cc00e865110f2 0x2660f982930e2a)) (q (w 0xd04230849f0439 0xa4c126884d111a 0x7cc36780990ca2 0xb3c10c8836813b) (w 0x2c404e81768163 0x2760f986cf0ca2 0xaec2eb82470bd5 0x58404e821f060e))) (q (q (w 0x264114834d02ce 0x7cc2a886cf0526 0x27614f85fc8133 0x1f0431b805d0de9) (w 0x9cc1148179013a 0xb4447682750bfa 0xc1c37983f50576 0x9d40c4819f031a)) (q (w 0x27614780990076 0x37409783b10805 0x13c4076816b01a6 0xfd442b82d10a86) (w 0x69415883070de6 0x2640c4819f031a 0xfca097c09d051e 0x1284215877103be)))) (q (q (q (w 0xc34076834108aa 0x188435581ab0d7a 0x5cc04e812f0eca 0x1b3c0f98651051e) (w 0x1b3c0f9409d83e6 0x129438c87ce825f 0x26431082930ac6 0x230204cc12f013a)) (q (w 0x6d60bb81a589e6 0x77e25182930e9e 0x266097809d0132 0x1ec408b86f10e29) (w 0x264328409d847a 0x204cc49b03e6 0x1cd40bb412f8a42 0x18820f9c8df0da6))) (q (q (w 0x59c17b40998132 0x7d614582c904ee 0x1e92087c45f021d 0x91e391882d0dd6) (w 0x9761d783a901c5 0x1c8a039c55d00e5 0xb2c469427788a6 0xac615b85e8853f)) (q (w 0xade10f82a10609 0xada17bc4e709a9 0x103c41642b782d2 0x4160828186869b) (w 0x16ea0c3c00708c9 0x15c432543b18aa6 0xbae175859e877f 0x1bd20f9c1f30025))))))) (q (q (q (q (q (q (w 0x1b5422343d38076 0x6fe1a781be8843 0x7aa0f3c2ef03cd 0xbb413342ef85de) (w 0xd3e28383ca85db 0x43a00bc163002d 0xec03f410f88a6 0xbc400982fa80ff)) (q (w 0xb62b6802c82c7 0x1b6217dc28d1009 0x1e0c26c41ff83fe 0x119608486e6888f) (w 0xf1a278c06303d5 0x154c31b84c70a26 0x18ec31686350636 0x15040e18176878f))) (q (q (w 0x1c8413944c78916 0x1344263854d05fe 0xc6c1d081f30aa6 0x144e04c84990c6a) (w 0x135c2a58229099d 0x13b424e86410a26 0x18b41d08551078e 0x148424b842b0132)) (q (w 0x110a1e3c4990002 0x161c1458793042e 0x15342a584bf098e 0x85e24c809906e2) (w 0xf5425e81a3068d 0x238422e873907a2 0xf1c12383a30e82 0x2641b8834d0f4a)))) (q (q (q (w 0x5dc0f982ff0932 0x1b3c10b82cb059e 0x91e1d483c68347 0x100c210848d0e05) (w 0x68c41e824705be 0xbfc16884990856 0xb2c167817703e6 0x1b3c24b86cf042e)) (q (w 0x82a0d1c12f0002 0x163a0b7c16f0b1a 0x16dc03181f9092e 0x264097878b0446) (w 0x42ab849d0bfa 0x1cec3bc420b864e 0x136c19883a10c5a 0x5ac0208744842f))) (q (q (w 0x584265404180b6 0x9ac19a873b0082 0x103c20982170b0e 0x7cc31a85530132) (w 0xb3c430848b0436 0x126421581ed0b52 0xa4424e84970346 0x18f400081770caa)) (q (w 0x106193812f0416 0x1c3c0d881790b09 0x1c8c22e84c1067e 0x70c11083950816) (w 0x17f424b8041051e 0x40978557093a 0x26431e81a3064e 0x10638882708003))))) (q (q (q (q (w 0x1f3a02dc0370165 0xb3c3a783070fe2 0x5c40ba80010526 0x4be2b4863e8167) (w 0x14fa0d1c4310166 0x70e0b980010526 0xe020f6c2fb02ed 0x7ce04c8371090e)) (q (w 0x132c1f088ad05c9 0x5cc0f9816102d2 0x4149809903da 0x7ce21883c50aa6) (w 0xc3439a81c302ed 0x10c4000829303e6 0x17f20d1c1a3025e 0x5e40bb81e90312))) (q (q (w 0x1aac32c41f38aae 0x5dc31a820b88aa 0x82a10bc0010526 0x153a105c0010526) (w 0xeec1f9849f110e 0x91e000829302d2 0x114c12384a70ac5 0x213444682cb05f6)) (q (w 0xa4c10b817309e6 0x70a10bc3c50002 0x1cd40bb82478416 0x85c145c30d04d7) (w 0x68c0008293025e 0x7e4364884e825f 0x1d3c18385fd115e 0x5d42ab80b1059e)))) (q (q (q (w 0x4149812f02e2 0x912097c5690c7e 0x75c36487410eee 0x2641b881750e9e) (w 0x414980dd04e6 0x8940c881ec8347 0x584180819f0346 0x414980dd04ea)) (q (w 0xfd4010838e8347 0x5dc105818b0312 0x68c41b878b059e 0xdc40b080dd04ea) (w 0x8600082930132 0xcc21b831d0df5 0x12c40e4822f046e 0x5e40f9863b0016))) (q (q (w 0x9c431a83f5003a 0x66c10585a704e6 0xad42fa81770452 0x20dc3c582bb059e) (w 0x154400082930132 0x7b200ec6510aa6 0x5aa019c0010386 0x184c35885fd042a)) (q (w 0x127c0bb863709e6 0x414980330416 0x18da019c1f90042 0x2cc2fe849f0c26) (w 0x740fc80330e9e 0x18b401085eb01fe 0x4bc00082930ca2 0x9ac31f401d822a)))))) (q (q (q (q (q (w 0x74019c30d054e 0x762b480010526 0x15a400082930065 0x2c43cf85fc8167) (w 0x414980990e9e 0x17f43b881c4822b 0x18b401085eb00d2 0x8600082930132)) (q (w 0xd0416584f30341 0x840bb888d109a 0x18fc0008293022a 0x712010c5690166) (w 0x5dc059c42b11c6 0x5a410a878b094e 0x1842fe85b70946 0x4149809900d2))) (q (q (w 0xa4c10580b2825f 0x17f425181b50002 0x57c0b085b700c6 0x18fc08a812f0bd6) (w 0xa2a059c0010132 0xca097c0010526 0xa4c01083c50166 0x7600e85690002)) (q (w 0x3b41a0877107e5 0x1af435588a304ea 0x82c0e281890856 0xa4c3a784a302ee) (w 0x1dc447140218002 0xcc23887d88067 0x1af435583410956 0xa4c04c83710eca)))) (q (q (q (w 0x18e2019c20b0002 0x8343b9401d803a 0x1942059c55703f2 0x414982a7025e) (w 0x13cc3ef85628337 0x5da0d0c0010526 0xc1c030819f0166 0x56c16885b70bd6)) (q (w 0x19442eb88790342 0x7400082930132 0x1b22059c19b02f2 0x2c43b28307115e) (w 0x5d40b882cf0e9e 0xca058c0010526 0x1d940bb86bd01da 0x2c4097829304ea))) (q (q (w 0x7d42eb40338002 0x2cc328801d0066 0x5cc25382fa803b 0x4bc00e80210002) (w 0x7605986510162 0x2c601d85310091 0x20d42c5822d0005 0x17d415a80350376)) (q (w 0x81423d88370576 0xe0c25981f9040e 0x41bb87e3063a 0xe04c855b0716) (w 0xd62db865f0871 0xfd431a83150b25 0x5dc105801d0066 0xa4c3c58837059e))))) (q (q (q (q (w 0xc343c580210002 0x2010c0010526 0x2ce010824703be 0x13cc165885d10ed) (w 0x7431c80010526 0x5e408a81e881db 0xec07681770066 0x7e412380b30bfa)) (q (w 0x116c3f640218042 0x8400082930f9a 0x10ac23a88c88067 0x8fc162883d04e6) (w 0x5cc0c584f90016 0x2ce00082930042 0x3b60b385ad0bd5 0xec3c6803502c2))) (q (q (w 0x1f340198229022b 0x414981790166 0x17f431f86390132 0x1d7420f40338042) (w 0x65c29882270bd6 0x18d4019871504ea 0x18fc00082930132 0xce010801d0bfa)) (q (w 0x7bc2db81670b61 0x1c6c2eb849f0c6e 0x1c540cb82290bd6 0x18e400082930132) (w 0xcc01085fd0c7e 0x8ec08a81768167 0x18fc31c80990452 0xa4c0bc80210bfa)))) (q (q (q (w 0x127c31b41158002 0x1a417781b7025f 0x45413980d30bd6 0x5e40c681930016) (w 0x2642fe80330166 0x128c019c0010526 0x1cac1f185248167 0xa4c47581c504a2)) (q (w 0x1c5401984a70042 0x11a441b40d38002 0xa4c00c80b30d6e 0xcc25380d3013a) (w 0x9d404f800b0002 0x6600082930e2a 0x2c00082930af1 0x129c2158019031e))) (q (q (w 0x96c3ab40b38066 0x129c05984f90de6 0xa4c01080190066 0x6601984a30002) (w 0x9d427087430de5 0x2641b880dd04e6 0x6400280010526 0x18d4058862c8067)) (q (w 0xcc010801d0c7e 0x2c601088e48067 0x1141f286fd0371 0x1c9c1ab87fb0082) (w 0x197c1c184490a4a 0x414984a30bfa 0x18431c8019003a 0x1252020c0990b6e)))))))) (q (q (q (q (q (q (q (w 0x3f41b040b3803a 0x8431f84490006 0x18e403085610c5a 0xc7a001c099003a) (w 0x13843b1826f0d6e 0xf941d480450662 0x7bc2fe80030e4e 0x274020842b0c6e)) (q (w 0xec2b0862d0166 0x16dc31a85eb00c2 0x8400086390c7e 0x2641b88019000a) (w 0xfca001c0330162 0xcec33086710ff6 0x4cc39380310126 0x23ac0bb84e9009e))) (q (q (w 0x84379818904b6 0x20dc00c806d000a 0xa4c10a830d02d2 0xb6a018c0030002) (w 0xc441581f7037a 0x1b441b830d02ce 0x840008293042a 0x3b2018c0030032)) (q (w 0x1c542d885a30452 0x237446b40338002 0x6543da817302e2 0xc018863f0066) (w 0x6400280210002 0x197c24f832a8007 0xdc431c863f0066 0x129c00180210132)))) (q (q (q (w 0x5e401a40198006 0x17f401d86390132 0xc600180190322 0x8e201ac49f0005) (w 0x14ec0808409098a 0x16441e784e30a7a 0xe9431b82c70a62 0xc418185d7006a)) (q (w 0x4149851104be 0x17f431f8639031a 0x7400180190322 0x6624b80038042) (w 0x5842f5806907a5 0xc3404c85850c6e 0x5e401d80010526 0xec21c40198032))) (q (q (w 0x7e40bc80990b6e 0x6600c80030446 0xc10d822108b5 0x20dc15d83ce803b) (w 0x438a8229003a 0x7e4309401d8032 0xa4c00e88e1060e 0x18fc01985b700c6)) (q (w 0x6400080030306 0x125c31b40018132 0xc38480030002 0xe0a185ca8003) (w 0x1c0200cc2d9024d 0x1b6c272401d8a06 0x2e417640218282 0xce2b386388063))))) (q (q (q (q (w 0x1e4201ac3bd09f5 0x18fa020c7b703b6 0x31413e40458ad6 0x186335861c809f) (w 0x2a2036c79b0bd5 0x13bc1694099818a 0x2a60ac86ba813b 0x7f2058c76b0289)) (q (w 0x125c1ad40b386aa 0x118440887d081a7 0x5da076c173012e 0x1fa208ac68d0496) (w 0xd4c21186350ab2 0x5dc3d8828d01b2 0x1cbc229862d0942 0x1b2c35e879d0892))) (q (q (w 0x173206cc31509ce 0x1de41e48607017a 0x213408a83a10c42 0x45618a855902e6) (w 0x5dc14b847106a5 0x128431683bb022a 0x127c1f883e90682 0x139c24280d907c2)) (q (w 0x1b241ad8723062a 0x104c16b40d9862a 0x151412b81770546 0x1ce13c8072822b) (w 0x1cc0a081d90afd 0xd0c08a82d5059e 0x36439183f10676 0x154417c861480e7)))) (q (q (q (w 0x54c2db41158aba 0x764099c5d70c2a 0x9e415d81150282 0xb543658345067a) (w 0x1cc3ce8177059e 0x1c8c2a2825709ce 0x1af2039c0d9062a 0x1cc35580d98682)) (q (w 0x1ce47283150e46 0x46a08ac559086d 0xd5c411411b82ae 0x31c007813c8287) (w 0x10fc3b3400f8282 0x1f541b140c78282 0x2ec2f1415389d6 0x11cc2ac81dd07fe))) (q (q (w 0xa8c14b82d706a6 0xf840b987b70082 0x1e741f2862d07de 0x139c3c8835b0906) (w 0x2ee4728073062a 0xf9405d847111c5 0x120c273879d07de 0xc54472879106b6)) (q (w 0x36407640bb80e6 0x2ec0bb8253012e 0x1e443db835b0902 0xc5403988e50082) (w 0x25e063814880e7 0x3d205dc0010551 0x1e72063c0f904aa 0x1fac37140d989ce)))))) (q (q (q (q (q (w 0xa643fc40ed86ce 0x59e003869e82af 0x1edc35e80d91089 0x5460a885d681b3) (w 0x3620b8c50b0ef1 0x6bc01740d98082 0x4243a887ae805f 0x626252861682eb)) (q (w 0x428e418b8a16 0xe601c85ca831b 0x18fa0c7c7c50c91 0x6320c9c6390f8a) (w 0x1c3c2418d80e6 0x4009839e800f 0x18d406f87610752 0x142c0c64195894a))) (q (q (w 0x129431a81950c5a 0x65606f8760831b 0x17a20cbc4a106b5 0x354005419b8002) (w 0x21fc22340d581b6 0x68e06586768343 0x12640d7c50d0c69 0x6e60ad830e836b)) (q (w 0xc320ddc4a7035d 0xd0c43941a98352 0x48a0dec0f301ee 0xd7423f41c384aa) (w 0x16e02d813a838b 0x18ea0e4c18107a5 0x197c3b441d78ea6 0x17f42db86390c42)))) (q (q (q (w 0x16dc3fe862083b3 0x76e28f85fd0c6a 0x18d20eec2230b6d 0x7a60c081df8932) (w 0x7b624c870d0c69 0x4c0f9c0010c09 0x7e42ab81e483eb 0x4332860503d2)) (q (w 0x7e434241f78026 0x8160fb865083fb 0x1b3c220821d0485 0x8140fb80130002) (w 0x155c2a981ec83ef 0x8a400980010c0a 0x7dc009830704f2 0x29c37282f683db))) (q (q (w 0x154436484790d0e 0x4c36780010c6e 0x199400081ed0486 0x7dc00983070496) (w 0x7d42a9872c83db 0x81e24d8620840b 0x16dc328820b80c6 0x172c10285eb02c2)) (q (w 0xc1c13c8521054a 0x7b400981f70616 0x155c0f541f78452 0x7d40fb81e983d2) (w 0x7b60f686650ca2 0x7de2f58069040d 0x81621585e102ed 0x90c05384e705ee))))) (q (q (q (q (w 0x1b3c32882cf10fe 0x85e12680130002 0xaec11485510565 0x16da0f6c66503da) (w 0x22d4310822589e2 0x155c11082a30936 0x60400985210cca 0x7b4198422783ea)) (q (w 0x18dc10581c8845b 0x4c0b085b703ea 0x82e2a887ca8393 0x17d407e87330271) (w 0x154c2a8830d04f2 0xaec0e481810aae 0x72633281f50026 0x7240e988c302ed))) (q (q (w 0x7b4332820b0c76 0x10c421582bb03ea 0x18d20e4c1df044e 0x7e424c822f85d6) (w 0x724290829d060e 0x8de0fa86650026 0x86c18382790d25 0x4424c81770c6a)) (q (w 0x4c29081f50986 0x18b2008c2370392 0x99c0fa80bd045a 0xc1c0af82790b96) (w 0x10ac0bb821b0616 0x154c2188181044e 0x72400981f50aae 0x77c008863b046e)))) (q (q (q (w 0x72601885ca8023 0x18d40c081f705dd 0x17ac0fa86650932 0x136c31d40118022) (w 0x89e345801283ef 0x1304116c70f0449 0x15241e08307035a 0x60411085570a9a)) (q (w 0x430284990c6a 0x155c11641ad8026 0x4c00086050302 0x17ac0b085b6845b) (w 0x118c0f5806900c6 0x1b8411684c108ba 0x10ac11081ed0aae 0x181424c86350302))) (q (q (w 0x60c33282070002 0x1812116c0130022 0x82e00980010416 0xaec105822d0c75) (w 0x443328207035a 0x17ac39f8224835b 0x9e415085cb0062 0x154c26b8541060e)) (q (w 0x81c0f686650aae 0x18140c081ad0442 0x10ac00980010022 0x1cfc2db40318862) (w 0x4c03480630bd6 0xc601881de835b 0x15440efc2bb0f95 0x82e00980010c0a))))))) (q (q (q (q (q (q (w 0x18ec10581ad03d1 0x81c33282210062 0xc600980010c0a 0x199400081e90c09) (w 0x7740d641e98026 0x7f20d6c01300c6 0x6b40f441dd8cca 0x81c0088031044e)) (q (w 0x4415186ce8023 0x5ba018c013060e 0x5be0bb81c70456 0x1e04252834b0c41) (w 0x12bc0fd807508da 0x79c0bd817f02de 0x22c2f5872d05de 0xbc42a9855102d6))) (q (q (w 0x430286370cca 0x1c72045c5cb0026 0x1cfc33281e10aae 0x1b3c10e82a50116) (w 0xc1c13c80310022 0x18e2018c0130616 0x1b22018c0310022 0x8d431d86c70f92)) (q (w 0xc40ad85eb0e5a 0xc2c13c81ed0aa6 0x172c00086050c6e 0xc1c00886cf054a) (w 0x18ea018c1dd0026 0xc4328408b8882 0x4432840318022 0x1b1c1da86aa82b7)))) (q (q (q (w 0xa8c15982350c76 0x42a8860502ee 0xb3c15d81ed0cca 0x4c018815b0596) (w 0x56e00886ce8063 0xc600880310d9d 0x17e2f5805f0b6d 0x7220b5c5f70025)) (q (w 0xc2c183816904f2 0x4c00086050aa6 0x172c05c87f282d3 0x5dc1518131046a) (w 0x1b1c31d8169059e 0x1b4252842b00ea 0x430281ed0aa6 0xc402f816b0bd6))) (q (q (w 0x4c0ad8651034a 0x1b6c0bb405f8022 0x4c0b088db02d6 0x1a4c31d41698ca2) (w 0x129421586430d8e 0x5be2de80630c4e 0x18c31084a5045d 0x19940f0865f0b6e)) (q (w 0x5a400086050062 0x4c32881a500be 0x5ba0bdc01102b6 0xc40f6830704f2) (w 0x17c0b480010c0a 0x4c32881a502f6 0x15440ef801102b6 0x18ec00086050cca))))) (q (q (q (q (w 0x12940f6842b0d8e 0x5a42de80630c4e 0x4c32881a500be 0x5ec008803102b6) (w 0x189c252860b0652 0x5a40bd85bd00c6 0x56c32881a500be 0x4c00085570062)) (q (w 0x812008c0110cca 0x18ec018c6c709ce 0x56e24b801080bf 0x4a0b4c55f0c59) (w 0x6ac0bb416f8d4e 0xf940bdc88d0a52 0x44242848302de 0x19420bfc15b0ca2))) (q (q (w 0x18ea0bdc16f02f6 0x5bc43884e70b92 0x604328830704f2 0x1814008849f0c6a) (w 0x6b6009800102b6 0x1dd20dfc1bf0f2d 0x1f6421641c787ca 0x71c1888483037e)) (q (w 0xb3c165816f02ee 0x127c0ad86510026 0xdcc2f541bf8022 0x1f0c042800b02fa) (w 0x73416e83f706ae 0x1c8c0b583e902f6 0x15242a686c909e6 0x6fc0d681f902fe)))) (q (q (q (w 0x127c25086350302 0x4c000860503c2 0x5ee008815b0ca2 0x56c0f0821903b5) (w 0x5f6009817b0c5a 0x5f418382790b91 0x181431a81810942 0x21c4273863b0002)) (q (w 0x194400982cf0022 0x5f6008849f02b6 0xd4c355876d0c69 0x181400885530fa2) (w 0x5bc00986510002 0x17aa0bfc15b02fa 0x18b42ab85530e92 0x5ec0bf863b046a))) (q (q (w 0x6b600980010c0a 0xb2c0b584a103b5 0x440f08309061a 0x4c328817b0c5a) (w 0x56e0ad817d02de 0x56c0af83fd0b95 0x155c2a9862d035a 0x5ec0bf863b046a)) (q (w 0x430286350302 0x56e008849f0026 0x440ad84970d9d 0x17f424e86ce8023) (w 0x1fec27b415b8022 0x5ee008870882d7 0x176a0bec21d02ed 0x18ec13284e70452)))))) (q (q (q (q (q (w 0x8342a980ff01da 0xa942e580b904f2 0x7c40d281770e9e 0x18142ab80110bfa) (w 0x4c000815b0306 0x1041b3863a81db 0x2e407685d70826 0x1d3c13c82a50b96)) (q (w 0x430281a502ee 0x60c00885fd03e2 0x1da020c01302b6 0x154426e84c9084a) (w 0x8d400885fd0aa6 0x1de00980010c0a 0x2f41a7831b0c41 0x18d424783e50c5a))) (q (q (w 0x430284a70a92 0x4c00885fd02b6 0x1ab40af85cb07c2 0x4c00885fd0952) (w 0xe841eb816881db 0x11842128337099a 0x3b429184a70c6a 0x154431d823500ee)) (q (w 0x9e431b86050aa6 0x1ab40af85cb0e9e 0x7c40c180410bd6 0x442fe815b0002) (w 0xebc34340418026 0x139c3bf85db09aa 0x1d3c0ad80010082 0x5f400980110bfa)))) (q (q (q (w 0x60c00885fd03e2 0x17f4251801302b6 0x1efc2e540418022 0x1d3203bc0130bd6) (w 0x8440bb40ed8022 0xb2c16780110bfa 0x18ea0afc0130082 0x85c16780310fce)) (q (w 0x104165815b0306 0xeca0b4c01301da 0x15440c285730b42 0x8d428885390aa6) (w 0x17f42538635084a 0xc431d86370022 0x3b41658217059e 0x175c0b481010206))) (q (q (w 0x104168815b0306 0x8d42a982690026 0x85c018863b0aae 0x3fc03b80bd01da) (w 0x5dc16885d702d2 0xb2c167815b0306 0x4060af80130082 0x18ec080824906cd)) (q (w 0x2f407682170062 0x175c0b480ff00ee 0x56c0c1817705a2 0x4c02082cb059e) (w 0x154c2a884c902be 0x129c31a8425046a 0x18ec31b80110bfa 0x60c10b82cf0062))))) (q (q (q (q (w 0x3b402082cb02b6 0xd4400540318026 0x103c3b184050756 0xc431681c70cd2) (w 0x5a407e80ff0bd6 0x5bc2eb8177094e 0x442fe815b0306 0x10416582d1059e)) (q (w 0x5ec32881f50026 0x18ea009c7010023 0x4432d403182ce 0x12600880488083) (w 0x16aa03bc0110971 0x170a05ec5af0296 0x2f605e8155029a 0x107a076c0110f0d))) (q (q (w 0x4441441018022 0x52e00883968207 0x720a6c42902a5 0xea431d401d8022) (w 0x55611e863a82a7 0x18ea0adc4ef0c75 0x10a431d415f89b2 0x5a6269863a82cf)) (q (w 0x18ea0b7c01105f9 0xe9c31d417b89ce 0x5fe1d6863a82fb 0x12d20c0c4d10c75) (w 0x4429d41858022 0x6b6274863a834b 0x1a5a0dfc01105f1 0x130c39441c78022)))) (q (q (q (w 0x77632e863a8393 0x18ea0efc4c30eed 0x212431d41e990be 0x7c62cc863a83db) (w 0x20ea0fac4c3071d 0x130c13141fb8986 0x81633a863a83fb 0x18ea103c6c70c75)) (q (w 0x113c31d420b8556 0x1f603e863a841b 0x18ea108c6c90c75 0x1cf431d42178d56) (w 0x89638b863a843b 0x18ea113c7b70c75 0x44317422b882a 0x8be261846e845b))) (q (q (w 0x18ea11ac0110ab5 0x130c46642378be6 0x8ee41e863a8473 0x18ea052c0a50c75) (w 0x6cc31d423d8ff6 0x8fe28a863a8367 0x10ba121c6570c75 0xbdc31d42458986)) (q (w 0x926365863a848f 0x18ea125c7b10c75 0x442484117822e 0x130c0ce42518986) (w 0x94e008852a833b 0x20a12ac25d0c75 0x27431d40838022 0x46008837a813b))))))))) (q (q (q (q (q (q (q (q (w 0x18ea12bc4c30629 0x68431d41438286 0x1e26180068343 0x18ea06cc0d90c75) (w 0x12b431d425d8f2a 0x996447863a84c7 0x18ea134c29f0c75 0x64c30a414d829a)) (q (w 0x9ae30780128327 0x5da137c8bd0025 0x2a107c213041e 0x106a139c6690d82) (w 0x14d4009427d89be 0xa360a0877a8517 0x5462e581510c29 0x1424145c03b0515))) (q (q (w 0xa460008605051f 0x4d626f81350899 0x892149c2910265 0x7c41b780a5013e) (w 0x9601280f2813f 0x2962ef87550c3d 0x1d9a003c0df000d 0x1d2c14041f190da)) (q (w 0xe1a140c0a107a2 0x185214bc06f0ce6 0x18fc31b86390726 0x17f41dc83b71026) (w 0xe24339838d0942 0x424d83870952 0x95214fc0a110de 0x9561e8874b01a2)))) (q (q (q (w 0xa9e25081b71195 0xec0f38013094a 0x17f40788255032e 0xa7c000849b0952) (w 0x54a02ec05d0bd6 0xec0ff8013054e 0x9c20ffc4a5032e 0x13d429487db0e86)) (q (w 0x16ac14485c10a4e 0x5bc252827903fe 0xf442f5803b017a 0x2f600080f101a2) (w 0x16cc30c81b705cd 0x12842fe80bd0c36 0x17424d83870952 0xa042f58001053e))) (q (q (w 0x14a40c0810e80bb 0x63408140bd8a4e 0x65c050803b01c6 0x65c07640f180ba) (w 0x129423b80f0821f 0xe1c1c8823081e3 0x66c08681f10ece 0x5be002800106aa)) (q (w 0x11e01e80470249 0x129430b86d705c5 0x4c28584a90bfa 0x4961aa82970076) (w 0x12a42fe80010325 0x49408684050826 0x65c000817d0936 0x174050862d02de))))) (q (q (q (q (w 0x3b2078c0f106aa 0x65c07881258a0e 0x2f202ec05d0c5a 0xcbc13d81030532) (w 0x65c01d84a9094a 0x2f428383cc817b 0xc641d080b70c5a 0xf54050801f01c6)) (q (w 0x17fc0b1401f80ba 0xec1ad801280bb 0x1294301810e8143 0x129413740bd803e) (w 0x54c29a801f0076 0x11c2f440bd817a 0x3a43d640478282 0x37431640e38246))) (q (q (w 0x12431a40bd817a 0xec05e8197094a 0x2841ac8602817b 0x2f605e84a1094a) (w 0x6e2071c16501c5 0x434203407980f2 0x1b72078c0bd06aa 0x434335805302ca)) (q (w 0x1407080e501d6 0x5940d440538002 0x400280e101de 0x40e45987ac81d7) (w 0x1407080ef01d6 0x14445b40eb8002 0x3840b280eb01f6 0x1460298001000a)))) (q (q (q (w 0x38a075c1650f19 0x47c202403d807a 0xe6c2bb834681c7 0xf407181291062) (w 0x5dc0d582b701ce 0x5940748305015a 0x14c07880e501d6 0x14070805101d2)) (q (w 0xf54201403d8002 0xd6a071c1ab068e 0x117c13540eb8df2 0x40cc80e30362) (w 0xe6c01d88b3000a 0x38c191845681c7 0x12a071c39b1166 0xc5c37c83510382))) (q (q (w 0xb3404380eb01c6 0x3c40b280e5087e 0x2bc07380e900a6 0x22cc000800501c2) (w 0x14401e811d0242 0x3a401e88b30262 0x400280e100a2 0xa8434c403d821a)) (q (w 0x1b4445b405182ca 0x59401e80510206 0xf6000800501c2 0x430281b50141) (w 0xd6c0dd801280a3 0x4e00086050076 0x14e418810b024d 0x106a043c2c1038d)))))) (q (q (q (q (q (w 0x1aca054c1050152 0x18e2070c1590182 0x17ac2db863f0412 0x127c1ad40e38c2a) (w 0x12601d804881cb 0x3b2020c03b0081 0xec0f240e780e6 0x3ae01d81ea81d3)) (q (w 0x6fa077c03b04cd 0xec05a40f18076 0x3601d800c816b 0x94a07dc03b04a1) (w 0xec04141038076 0x7601d801c8107 0x762008c03b0021 0xec02e411d8076))) (q (q (w 0xf6004803c8077 0xe72001c0030bd5 0x43be405d8a02 0x16e004805a823f) (w 0x4441ed80bd080d 0x9b4076412186aa 0x17f2094c197094a 0x129431a4131877e)) (q (w 0x5660a9862d0a16 0x55419682e10ba1 0x128433682290e86 0x140948159094a) (w 0x4341fc801f032e 0x12a42fe80010242 0x185a094c49b02a6 0x1242dc41598092)))) (q (q (q (w 0x3b2041c2c10106 0x56431680830baa 0x20e2fe862d0bd2 0x75c316818b021d) (w 0xa520acc00106aa 0xdf427281f10ce6 0x140a085e90166 0x7340e041638012)) (q (w 0xce402584a90126 0x19cc2508297009a 0x38a049c35500de 0x104c00081210936) (w 0x101c0be8093080a 0x1294041409386aa 0x1ee0cb800100f6 0x1a240e885d90095))) (q (q (w 0x19b43a1815506da 0x1425084a50952 0xd54203801f0002 0x1ea00fc49b0242) (w 0x24c20c801f00de 0x101c0be81d70622 0x7e0908355080a 0xcba01dc06f0075)) (q (w 0x29401d8387094a 0x1f411880b30952 0x126c0eb8005003e 0x101c0be815902c6) (w 0x7e000812106aa 0x18f431a84ff01d9 0x10ac20c82470077 0xc4418984a1094a))))) (q (q (q (q (w 0x2408682df032e 0x12e090801f0252 0x10ac0fb82290569 0x29407e81970942) (w 0x4a41aa804b0e4a 0x129400f810d0002 0x12940c78646803f 0x7c0cb80ed0a0a)) (q (w 0x12e25485fd0936 0x12c08785050311 0x4442f48001003e 0x494316404b8002) (w 0x1ee05e81f480df 0xd540048005080e 0x20e252807d803e 0x1f2025c4a90096))) (q (q (w 0x12c25484a5021a 0x1f611780ec8097 0xc8428c833b07ad 0xffa049c3f90e46) (w 0x14252809300f6 0x12c00f83550012 0x65c0378083007e 0x1812002c4a9003e)) (q (w 0x2fc30240098296 0x22f404f8602803f 0x1284215810f0097 0x100a002c4a5000a) (w 0x1414076407b82a6 0x24e01183648107 0x29621581691001 0x31a059c27901e1)))) (q (q (q (w 0x69205ec0cf0046 0x30413e40c789ba 0x354385800a81c7 0x16a03cc0c100f2) (w 0x4ec06a80370386 0xde168824f0272 0x18dc02881ef0c71 0x431880ec80a3)) (q (w 0x2394028805b893e 0xdc31f80e30b6e 0x4e406a81e30bfa 0x50403c86210212) (w 0x53c09a85b6806f 0x172c0a080370bae 0x1e636180ec806f 0x1622060c4a30025))) (q (q (w 0x4206ac1410786 0xdc000835b0042 0x239402d401181aa 0x440a0830505a2) (w 0x16e03a80ee8043 0xa8c1d88001093e 0x354008802104f2 0x430285eb0172)) (q (w 0x3042fe80370b96 0x17f4000805a8023 0x98407440218762 0x16e31b81b701da) (w 0x92c08b814d0889 0x1cc02d829101ab 0x430282830c7a 0x16e06085fd0b96))))))) (q (q (q (q (q (q (w 0x8ac224864f0309 0x18e414e811701aa 0x127c05040e38592 0x38c1d8802101d3) (w 0x5dc05c805b051e 0x88c10f82190bd6 0x4302801103f2 0xc06080370b96)) (q (w 0xe01b8149006e 0x33c008c03d0015 0x50445480028043 0x22cc2f88002806f) (w 0x33c3dd403d806e 0x13c015805280b7 0x434091404f815a 0x16c027800b009a))) (q (q (w 0xc0bb829b015a 0xf410c80370282 0xdc01e82191042 0x5dc0a08582806f) (w 0x2201ec003056e 0x3b2027c2390002 0x210447280538762 0xc01e8219059e)) (q (w 0x1dbc0bb403d8282 0xf6001803d00b7 0x18fc2eb85910c6d 0xf414d88328183) (w 0xa3401e40e38006 0x61424f866681df 0x99413486b108f2 0xa6c165829102b6)))) (q (q (q (w 0x35402940f18006 0x18fc16386e30182 0x18142eb80ff01e2 0x7e401e81730002) (w 0x17f401b80e30c72 0xde2f580ef042a 0x50401b85c511c9 0xde001803d0536)) (q (w 0x5da01ec0030162 0x9606788b7004a 0x51400180c50021 0xa844594011806e) (w 0x42c0054053828a 0x3060a280b1821a 0x9400880530379 0x5140018141059a))) (q (q (w 0xc5a06ac03d006e 0x3d4013801507b2 0x33c01280590cd6 0x354093812b0182) (w 0xdc0a280030282 0x33c2f24025807a 0x75445b402787d6 0x30424480530616)) (q (w 0x20c420880270022 0xdc0a280030282 0x86c0bb4011804a 0x7430240258442) (w 0x944538176803b 0x1e9c01e80030282 0x51401e80250282 0x540174025806e))))) (q (q (q (q (w 0x211c01080f907ba 0x2ac0a083ed054a 0xdc0a280030022 0x561a888748023) (w 0x14e447280010039 0x16da00ec0110c7a 0x28424f86350406 0x181431e85030bd6)) (q (w 0x9431c80370002 0x25c35c40118022 0xf40a080110bfa 0xf7a008c037003a) (w 0x145c1c2800b02fe 0x21200ec0cb0d22 0xfc00e402184c6 0xc00881a30d22))) (q (q (w 0x1dfc04f401d8282 0xfc000801d0042 0xc0d181410d22 0xa84249401d8022) (w 0x8604d81770f7e 0x1a4401f85170015 0x93c04440258346 0x9404288b702ee)) (q (w 0x1a4401f80cb0042 0xba2012c69d0346 0x941fc8293082e 0x4445580cb0346) (w 0x7600e81410006 0x74356843f02ed 0x760a080031156 0x137c46d80210015)))) (q (q (q (w 0xfc06588ab003a 0x440d181410d22 0x98c348401d8006 0xfb401a815e8043) (w 0x2c0bf80a3047e 0x504348803f0042 0xc008801d0346 0xfac007808c8043)) (q (w 0xc2412c80f701e6 0x32c0a086910ef6 0xc14d81730022 0xe00e804f0042) (w 0x1c409980db08c9 0x6bc076400f8006 0x2541b5808e8023 0x504007813c803b))) (q (q (w 0x50409e400f81b6 0x84038857e8043 0x3e06d800f0006 0x13943b380930cd5) (w 0x3c0018141047a 0x1392010c2630416 0x82c010883107d6 0x8600780030bd2)) (q (w 0x9631e84fd0515 0xc272802107da 0xc943774021801e 0x15c02a831702ee) (w 0x9c00d8090804f 0x2f407a80f9015e 0x1d9c06780230042 0xc0a084e50bd2)))))) (q (q (q (q (q (w 0xc3b34021801e 0x8c2724027801e 0x9e0078003004e 0x12dc31b819d0415) (w 0xda41c4854d0c7e 0x5dc0e988bb03f2 0x7405e80f9034e 0x18e400d8459062e)) (q (w 0x33c07a80af0e1e 0x842f484e5004e 0x3c0a080030ece 0x2bc22c83170822) (w 0x9c0a080cf01ea 0xc00785e909ca 0x1dc17a86148037 0xf841c4844b005a))) (q (q (w 0x1c3c31c83ed0c7a 0x1d9c272801b07ce 0x76001800f0042 0x18d411e852f025d) (w 0x19842a3863f003a 0xda433883ed0c7a 0xf9c38786390cd6 0x843b384e50036)) (q (w 0x7615d800f0006 0x198400e825b02d5 0x6c1f3867107da 0xc007802109ca) (w 0x153c05a863e803b 0x4ac056823d0392 0x19c41b58369003a 0xfb41f3866b0c7a)))) (q (q (q (w 0x13942f4801b0cc2 0xc0a0800f0042 0xeac0858400801f 0x6c37b800a8037) (w 0x6e00185e9001e 0x18d430280d1107d 0x13f428285090c7a 0x20c408681d701da)) (q (w 0x17a4272800f0016 0x114200ec01b0006 0x31405588310cd6 0x139400d8411003a) (w 0x6e00187670bd2 0xeac08582b10c7d 0x12aa00ec0030bd2 0xccc107819f048a))) (q (q (w 0x244047870f067a 0x221418b81770056 0xd4403d80ad015e 0x1408683570086) (w 0x2c209804d008e 0x3c0a0801d0c7e 0xc3b385e909ca 0x12dc31c40218036)) (q (w 0x23c1c4870f03f2 0x18dc18b802b0122 0xd5c0218351114a 0x17a42728141009a) (w 0x182013c0030ece 0xae20888310056 0xac093824d0031 0x2c05583ab0132))))) (q (q (q (q (w 0x13940078141004e 0x14e400187670bd2 0x17a400d80210162 0x2a00cc00f0006) (w 0x640a08433001e 0xae400482248037 0xd0c04840098196 0x20c4215821d0366)) (q (w 0x27c0a1840d0822 0x134302828f00f6 0x242bf86b300d6 0x50421980030036) (w 0x1ac00540098032 0x54409980cb026e 0x10cc00780030012 0x6438180190282))) (q (q (w 0xc2724009801e 0x1ec209863e8033 0x54408482570a62 0x6600480030032) (w 0x32c00787030449 0x6600485350032 0x7431b81430015 0x14d42f485310a6e)) (q (w 0x3c00180090032 0x36413b82488007 0x3e20985d68013 0x66167808b0615) (w 0x18d200dc0410c59 0x15ec2ce401d8092 0x342b34021884e 0x9e161822c801b)))) (q (q (q (w 0x79a015c17900fd 0x4b403681b70402 0x126431b86390e3e 0x894316402d893e) (w 0x1854252802c805f 0x1dc0e581c4806b 0xa1414382f30b02 0x2fc01740378896)) (q (w 0x1a43a6402f816e 0x54c0ca800a807b 0xea01fc23b000a 0x11e0698041806a) (w 0x18e2026c2ad0e99 0x13e25185fd07f6 0x65c027804d0c4d 0x159c01b81c6809b))) (q (q (w 0x188c25185fd0402 0x13401e862b0c4e 0x11c1ad8537032e 0xea01bc041006a) (w 0x185401b80350a62 0xf6024862c806f 0x3e408a80cd00e9 0x5c10981a70bfa)) (q (w 0xf341f083a10562 0x139401181410796 0x4b431a831b0ece 0x152a00bc0030c5a) (w 0xe841588119104a 0xa41f08171025a 0x50405b801f02da 0x1be4005876709ca)))))))) (q (q (q (q (q (q (w 0x18b409685e903da 0xe241ba401f8006 0x188418d801f002e 0x18d400186330c5a) (w 0x7b437c800b0c7a 0x5dc24b86390cce 0x51c007809d10aa 0x14d4472835b0bd2)) (q (w 0xd401b812d0082 0x1854020835b0942 0x7e06b8030802f 0x52004c1e90011) (w 0x7a425d4015821a 0x772011c15302f6 0x37c1af843d0632 0x101c11287630692))) (q (q (w 0x11aa014c153025a 0xc60a9817b03d2 0x5c039802d01f5 0x1cc011803c806b) (w 0xa407e83988047 0xb0c3108073003e 0x12742fe80230c7e 0x5c01a802d0c6a)) (q (w 0xb431a8073007a 0x31c106401f802e 0x1cc251842b0c9e 0x4c4018863f0586) (w 0xb4018863f0586 0x18d400f803d0c72 0x5c0398035005a 0x8e02580ec803f)))) (q (q (q (w 0x402014c50901cd 0x425385fd0d8a 0x3ac15787f2805b 0xb6072802c806b) (w 0xb4354813f01d9 0xa6014802d8002 0x126431f83a50d45 0x2421181670c6e)) (q (w 0x3b4287862d013e 0x129c2fe800100e6 0x43028029005a 0xb60d687e48053) (w 0x6a014c4a50051 0x104c42540378006 0x10ac00080228083 0x128c011c35b0052))) (q (q (w 0x18140148010808f 0x1042e740498002 0x8f43f084730cd6 0x1912020c1531062) (w 0x9743af80410226 0x4017809f02a6 0x2dc05c8029025a 0x14c429a80bf0c5a)) (q (w 0x82017c0230092 0x10d403380650466 0x1d433380350fe6 0x14d42ac86350c72) (w 0x8c2338001005e 0x1cc01480470bfa 0x8600086050092 0x8601080d30091))))) (q (q (q (q (w 0x81c12380a7023d 0x1294215804a8047 0x65c25080ed0002 0xbe01085ea8053) (w 0x2ea01ac43f0d71 0xba40d0815b0196 0x47c11e815f081e 0x27c0a9843308ea)) (q (w 0x78401a40418002 0x76c46d805a806b 0x172a01ac8ab006a 0x18b418d803500ba) (w 0x188431e85310082 0xa400888e50c6a 0x1b6a017c02f051e 0x1594108868b0486))) (q (q (w 0x39c01740238046 0xbe24b849f035e 0x6a01ac5ef00f1 0x17bc01a80230012) (w 0xd6c03c40098042 0x8c00c805e8047 0xa400486a1023e 0x26147802f04d2)) (q (w 0x1442db81350035 0x4c310863f0bfa 0x8400487050bd6 0x8a004c02f0052) (w 0x6bc08140198306 0xbc00480190932 0x6ba000c0010c0a 0x8d43a64009893e)))) (q (q (q (w 0x5842db84a10c42 0x18e433380210bd6 0x400480e7093e 0x81c12082468013) (w 0x44252811c8033 0x17ac0b08637036e 0x4c2fe80010042 0x125c000c00906b6)) (q (w 0x4e03980108013 0x1264004835b0021 0x6442fe40018002 0x460f081fc8013) (w 0x17f200dc5a50bf9 0x6ec2fe402188fa 0xbe0f0811c8053 0x17f201ac2730bf9))) (q (q (w 0xc3164007800e 0x600081f28007 0x5e00080170bd5 0xca020c0010c29) (w 0x11e3a6804104fe 0x18e4310866706fd 0x128402380030c6a 0x39c24b863d0e9a)) (q (w 0x62023c49f035e 0x11c12f8207101a 0x11c0114019851e 0x6438f842a8047) (w 0x1852024c023008e 0x10ec10b82790066 0x64215828f0002 0xdc02480470046)))))) (q (q (q (q (w 0x40c00cc02300e6 0x40c98029008e 0x1c1401b40298032 0x6601480470032) (w 0x6424c80130045 0x183c304851c8027 0x6625080010026 0x18e2011c19700f9)) (q (w 0xfc31940298072 0x1284215802301da 0x662528019032e 0x185a011c0130c09) (w 0x6403980010106 0xaf415f800c8067 0x141410081b7038e 0x4c08786471196))) (q (q (w 0x3601988cf0942 0x634002823b0015 0x128421580190046 0xa002c4a5001a) (w 0x74001400d824a 0x6403984a50067 0x17aa002c49b000a 0x40118041003e)) (q (w 0x1c0c01a4019800a 0x7ec00480dd030e 0x1e002800701ba 0x4c3028005030d) (w 0x4c30280070e3e 0x18b429a8124800f 0x2a003c019000e 0x22fc20283ab0086)))) (q (q (q (w 0x9c31f40098e46 0x1854381867f0012 0x2600986050002 0x147c2db806306f1) (w 0x21c2eb401f8c42 0x77c41f8008804f 0x13f4282863d0c6a 0x181429a80dd01da)) (q (w 0x185410080190026 0x1bc00386390002 0x29400d40078a6a 0x23a427082050e9a) (w 0x1934474400982a6 0x374004401b82a6 0xd63a6835a8013 0x2401a803d0c69))) (q (w 0x6400280350076 0x2600380130c0a 0x57401ac7030101 0xc6c00f80378afa) (w 0x185400d862d0052 0x1431086390002 0x1c00986050032 0x6e31e80090c6a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193),(1,704545),(2,207),(3,16107069472),(4,131956830748704),(6,8188223521),(7,16980353052),(8,69519986811792373293408303),(9,55),(10,112713364906123),(11,2031774),(12,1294368),(13,1117024664419483680),(14,15436038231),(16,6789226065277897228334),(17,182),(18,2031731),(19,85766269435936),(20,8855121769048761032736),(21,62266764012065713738342442),(22,1121513417552896114),(23,1080977169930641450),(24,9335174024062515658866),(25,15436038177),(26,824246703410585734),(27,100615985504401),(34,138542827569184),(57,2039931),(64,824246703410593945),(80,1917046),(84,100615985537169),(89,101709188136992),(112,968374535870193809),(116,1892470),(118,999542),(125,15436038259),(130,824246153520504977),(141,100615985537177),(153,105563586428961),(168,105563586494497),(169,14430134386),(171,1121523313090437255),(186,87971601817735),(231,828762947488833683),(258,75263971167721363864731762),(274,118207835979890),(275,1139547609687883890),(278,292766964349526048),(283,55617339931267281823285362),(348,824246153520562329),(525,716158662213771398),(526,8523224525001301680266),(626,105563720712225),(653,864758206584201263),(703,105563317993505),(714,1117019164310954048),(735,9150620974244126269501),(756,105563720744993),(772,128655075270710),(775,136354878374007),(793,136354878636151),(858,16644751479),(861,824246703410520199),(863,1974499),(897,10671579270),(911,1892398),(1006,824246703410618515),(1038,1121523314298642585),(1100,824246703410585742),(1116,85221950218374),(1140,69521167673662056447795350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x18f400d80c90051 0x185400986050032 0x11200dc0090002 0x80400380050062) (w 0x430a86390012 0x428d401f8036 0x6c03980090c72 0x142c00f862c8013)) (q (w 0x1c7c004c6350012 0xbc07080268037 0x80424f8637036e 0x1ad4074401f8c72) (w 0x1854004801b003e 0x6400986050002 0x3c1134009800a 0xaec16182c10c7e))) (q (q (w 0x6c1008007045a 0x2400086150c72 0x26082841a800f 0x24000803502a1) (w 0x181400b81410d76 0x15fa004c013000e 0x181400081330236 0x2400b8013000e)) (q (w 0x2403980328013 0x6e38f800f800e 0x1c00480730019 0x7e24f800e801b) (w 0x20740168015062d 0xa6413a80c30016 0x3c2f4800d02ae 0x24009860509ca)))) (q (q (q (w 0x6dc01580070002 0x6c002801f0c6e 0x22e2005c0010c72 0xa640408899039e) (w 0x340548150801b 0x42006c1410d76 0x22640108237083a 0xae408382990192)) (q (w 0x34099857f0fba 0x4c30281410002 0x1e00380090016 0x126400e40098932) (w 0x5c03980190006 0xae42bf4003800e 0x50400081750e06 0xc00986050152))) (q (q (w 0x9403980fa8017 0x125c30440098012 0x4c307800701da 0x1c24b80a0801b) (w 0x18cc06e8224801f 0x240068109001e 0x2cc47440118006 0x18cc2df80dd02a6)) (q (w 0x4008800f0b2a 0xc0068009000a 0x2c006c0070932 0x4cc01b81508017) (w 0x181400180010016 0x23a2000c013001a 0x2e06e8153040a 0x18b4007850b0c69))))) (w 0x1424c86bf0016 0xc00380090046 0x2 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  intro h48 h93 h95 h109 h111 h112 h123 h125 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2398822 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1191,(R (R u109 Z2324 109) u111 111),Z4038⟩,⟨Z346,Z1402,Z2781,Z346⟩,⟨(R u29 Z624 29),Z1646,(R u63 Z3024 63),(R u29 Z624 29)⟩,⟨Z935,Z1997,Z3489,Z935⟩⟩,⟨⟨(R u65 Z130 65),Z1226,(R (R Z2404 u45 45) u48 48),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u65 Z447 65),Z1437,(R u127 (R u119 Z2846 119) 127),(R u65 Z447 65)⟩,⟨Z716,Z1777,Z3117,Z716⟩,⟨(R u82 Z998 82),Z2064,Z3842,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1282 u81 81) u93 93),(R u119 Z2627 119),Z4153⟩,⟨Z539,(R u29 Z1503 29),(R Z2911 u128 128),Z539⟩,⟨Z777,(R u98 Z1839 98),Z3221,Z777⟩,⟨(R (R Z1071 u81 81) u93 93),(R u98 Z2160 98),Z3916,(R (R Z1071 u81 81) u93 93)⟩⟩,⟨⟨Z309,Z1350,(R Z2696 u114 114),Z309⟩,⟨Z559,(R u63 Z1562 63),Z2971,Z559⟩,⟨Z811,(R u98 Z1936 98),(R u63 Z3243 63),Z811⟩,⟨Z1129,Z2223,Z3963,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1202,Z2348,Z4045⟩,⟨Z351,Z1413,Z2793,Z351⟩,⟨(R u109 Z648 109),(R (R Z1655 u95 95) u128 128),(R u63 Z3031 63),(R u109 Z648 109)⟩,⟨Z948,Z2011,Z3500,Z948⟩⟩,⟨⟨Z184,Z1235,Z2525,Z4111⟩,⟨Z455,Z1444,(R u127 (R u119 Z2852 119) 127),Z455⟩,⟨Z721,Z1790,(R (R Z3122 u123 123) u128 128),Z721⟩,⟨(R u82 Z1008 82),(R u109 Z2102 109),Z3868,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2647,Z4157⟩,⟨Z544,Z1538,(R Z2934 u185 185),Z544⟩,⟨Z782,Z1852,(R (R Z3225 u125 125) u128 128),Z782⟩,⟨(R u18 Z1077 18),(R Z2193 u171 171),Z3929,(R u18 Z1077 18)⟩⟩,⟨⟨Z320,(R Z1367 u155 155),(R (R Z2721 u55 55) u181 181),Z320⟩,⟨Z594,(R u63 (R u29 Z1569 29) 63),Z2994,Z594⟩,⟨Z820,(R u98 Z1943 98),(R u63 Z3266 63),Z820⟩,⟨(R (R Z1154 u55 55) u151 151),Z2257,Z3970,(R (R Z1154 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1213,(R u109 Z2364 109),Z4067⟩,⟨Z401,Z1426,(R Z2801 u114 114),Z401⟩,⟨(R u109 Z659 109),(R u98 Z1735 98),Z3071,(R u109 Z659 109)⟩,⟨Z961,Z2044,Z3561,Z961⟩⟩,⟨⟨(R Z191 u66 66),Z1245,Z2594,Z4120⟩,⟨(R Z507 u66 66),(R (R u29 Z1468 29) u157 157),Z2877,(R Z507 u66 66)⟩,⟨Z752,Z1799,(R u63 (R u29 Z3128 29) 63),Z752⟩,⟨Z1021,(R Z2114 u97 97),Z3900,Z1021⟩⟩,⟨⟨Z281,(R u82 Z1323 82),Z2678,Z4161⟩,⟨Z548,Z1542,Z2948,Z548⟩,⟨Z789,(R u109 Z1887 109),(R u63 Z3232 63),Z789⟩,⟨(R u82 Z1109 82),Z2200,Z3946,(R u82 Z1109 82)⟩⟩,⟨⟨Z331,(R (R Z1389 u95 95) u123 123),(R u119 Z2727 119),Z331⟩,⟨Z610,Z1606,Z3003,Z610⟩,⟨(R u82 Z906 82),Z1958,(R u63 Z3273 63),(R u82 Z906 82)⟩,⟨(R u119 Z1165 119),Z2269,Z3977,(R u119 Z1165 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1222,(R Z2381 u112 112),Z4074⟩,⟨(R u65 Z434 65),Z1430,(R u127 (R u119 Z2837 119) 127),(R u65 Z434 65)⟩,⟨Z703,Z1746,(R Z3096 u188 188),Z703⟩,⟨(R Z969 u81 81),(R Z2059 u112 112),Z3651,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1259 u17 17),(R (R Z2620 u55 55) u179 179),(R (R Z4137 u48 48) u112 112)⟩,⟨Z518,(R (R u29 Z1473 29) u157 157),(R (R Z2884 u55 55) u184 184),Z518⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1829 98),Z3177,(R (R Z773 u95 95) u111 111)⟩,⟨Z1039,(R u98 Z2151 98),Z3912,Z1039⟩⟩,⟨⟨Z293,(R u82 Z1331 82),Z2690,Z4165⟩,⟨Z555,(R Z1548 u93 93),(R (R Z2961 u123 123) u125 125),Z555⟩,⟨Z805,(R Z1901 u97 97),(R u63 Z3237 63),Z805⟩,⟨(R u82 Z1119 82),(R Z2218 u111 111),Z3955,(R u82 Z1119 82)⟩⟩,⟨⟨Z341,Z1394,Z2753,Z341⟩,⟨Z616,(R Z1629 u160 160),(R Z3016 u114 114),Z616⟩,⟨Z917,(R (R Z1983 u55 55) u167 167),Z3321,Z917⟩,⟨Z1182,(R u109 Z2309 109),Z4019,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1192,(R (R (R u109 Z2325 109) u111 111) u125 125),Z4039⟩,⟨Z347,Z1404,Z2787,Z347⟩,⟨(R u29 Z626 29),Z1649,(R u63 Z3025 63),(R u29 Z626 29)⟩,⟨Z936,(R u119 Z2000 119),Z3491,Z936⟩⟩,⟨⟨Z172,Z1228,Z2488,Z4108⟩,⟨(R u65 Z449 65),Z1438,(R u127 (R u119 Z2847 119) 127),(R u65 Z449 65)⟩,⟨Z718,Z1780,(R (R Z3118 u123 123) u128 128),Z718⟩,⟨(R u82 Z999 82),(R u109 Z2091 109),Z3849,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1283 u81 81) u93 93),(R u119 Z2632 119),Z4154⟩,⟨Z541,(R u29 Z1504 29),Z2912,Z541⟩,⟨Z778,(R u98 Z1840 98),Z3222,Z778⟩,⟨(R (R Z1074 u81 81) u93 93),(R u98 Z2161 98),Z3919,(R (R Z1074 u81 81) u93 93)⟩⟩,⟨⟨Z310,(R Z1363 u155 155),(R Z2697 u114 114),Z310⟩,⟨Z560,(R u63 Z1563 63),(R Z2989 u50 50),Z560⟩,⟨Z814,(R u98 Z1937 98),(R u63 Z3246 63),Z814⟩,⟨Z1130,Z2233,Z3964,Z1130⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1208,(R u109 Z2361 109),Z4046⟩,⟨Z353,Z1421,Z2794,Z353⟩,⟨(R u109 Z651 109),(R (R Z1656 u95 95) u128 128),(R u63 Z3035 63),(R u109 Z651 109)⟩,⟨Z951,Z2021,Z3521,Z951⟩⟩,⟨⟨Z185,(R u29 Z1236 29),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4112⟩,⟨Z486,Z1446,(R u119 Z2855 119),Z486⟩,⟨Z723,Z1792,(R Z3123 u128 128),Z723⟩,⟨(R u82 Z1009 82),(R u109 Z2103 109),Z3895,(R u82 Z1009 82)⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2652,Z4158⟩,⟨Z545,Z1539,(R Z2935 u185 185),Z545⟩,⟨Z783,Z1868,(R (R Z3226 u125 125) u128 128),Z783⟩,⟨(R u18 Z1094 18),(R Z2195 u171 171),(R (R Z3931 u48 48) u112 112),(R u18 Z1094 18)⟩⟩,⟨⟨Z328,Z1370,(R (R Z2722 u55 55) u181 181),Z328⟩,⟨Z595,(R u63 Z1571 63),Z2995,Z595⟩,⟨(R Z825 u112 112),(R u98 Z1944 98),(R u63 Z3268 63),(R Z825 u112 112)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2258,(R (R Z3972 u48 48) u112 112),(R (R Z1155 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1214,(R u109 Z2365 109),Z4068⟩,⟨Z402,Z1427,(R Z2802 u114 114),Z402⟩,⟨(R Z665 u93 93),(R u98 Z1736 98),Z3083,(R Z665 u93 93)⟩,⟨Z963,Z2047,Z3613,Z963⟩⟩,⟨⟨Z194,(R u29 Z1247 29),(R (R Z2615 u55 55) u179 179),Z4122⟩,⟨(R Z509 u66 66),(R (R u29 Z1469 29) u157 157),(R (R Z2880 u55 55) u184 184),(R Z509 u66 66)⟩,⟨Z755,(R u98 Z1826 98),(R u63 Z3135 63),Z755⟩,⟨Z1023,(R u34 Z2125 34),Z3903,Z1023⟩⟩,⟨⟨Z282,(R u82 Z1325 82),Z2681,Z4162⟩,⟨Z550,Z1545,Z2958,Z550⟩,⟨Z791,(R u109 Z1892 109),(R u63 Z3233 63),Z791⟩,⟨(R u82 Z1113 82),Z2205,Z3949,(R u82 Z1113 82)⟩⟩,⟨⟨Z333,(R (R Z1390 u95 95) u123 123),Z2732,Z333⟩,⟨Z612,Z1617,Z3004,Z612⟩,⟨(R u82 Z907 82),Z1976,Z3317,(R u82 Z907 82)⟩,⟨(R u119 Z1168 119),(R Z2271 u112 112),Z3979,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1223,(R u63 Z2399 63),Z4075⟩,⟨(R u65 Z437 65),Z1432,(R u127 (R u119 Z2840 119) 127),(R u65 Z437 65)⟩,⟨Z713,Z1763,Z3111,Z713⟩,⟨Z970,(R Z2061 u112 112),Z3757,Z970⟩⟩,⟨⟨(R u65 Z226 65),Z1264,(R u119 Z2621 119),(R (R Z4138 u48 48) u112 112)⟩,⟨Z519,Z1500,(R u119 Z2886 119),Z519⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),(R Z3199 u190 190),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1046 u17 17),(R u98 Z2154 98),Z3913,(R Z1046 u17 17)⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1332 82),Z2691,Z4166⟩,⟨Z556,(R Z1551 u93 93),(R (R Z2964 u123 123) u125 125),Z556⟩,⟨Z806,Z1905,(R u63 Z3239 63),Z806⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3957,(R u82 Z1120 82)⟩⟩,⟨⟨Z342,Z1397,Z2755,Z342⟩,⟨Z617,(R Z1630 u160 160),(R Z3017 u114 114),Z617⟩,⟨Z922,(R (R Z1984 u55 55) u167 167),Z3327,Z922⟩,⟨Z1186,(R u109 Z2311 109),Z4022,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1198,(R (R (R u109 Z2326 109) u111 111) u125 125),(R (R Z4041 u48 48) u112 112)⟩,⟨Z349,Z1407,Z2788,Z349⟩,⟨Z645,(R Z1653 u95 95),(R u63 Z3029 63),Z645⟩,⟨Z937,(R u119 Z2003 119),Z3496,Z937⟩⟩,⟨⟨Z175,Z1231,Z2499,Z4109⟩,⟨(R u65 Z450 65),Z1439,(R u127 (R u119 Z2849 119) 127),(R u65 Z450 65)⟩,⟨Z719,Z1781,(R (R Z3119 u123 123) u128 128),Z719⟩,⟨(R u82 Z1000 82),Z2093,Z3854,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1286 u81 81) u93 93),(R u119 Z2633 119),Z4155⟩,⟨Z542,(R u29 Z1506 29),Z2921,Z542⟩,⟨Z779,(R u98 Z1841 98),Z3223,Z779⟩,⟨(R (R Z1075 u81 81) u93 93),Z2170,Z3923,(R (R Z1075 u81 81) u93 93)⟩⟩,⟨⟨Z314,(R Z1364 u155 155),(R Z2699 u114 114),Z314⟩,⟨Z564,(R u63 (R u29 Z1566 29) 63),(R Z2991 u50 50),Z564⟩,⟨Z815,(R u98 Z1938 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z815⟩,⟨(R (R Z1151 u55 55) u151 151),Z2252,Z3966,(R (R Z1151 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1210,(R u109 Z2362 109),Z4047⟩,⟨Z385,Z1424,Z2795,Z385⟩,⟨(R u109 Z653 109),(R (R Z1657 u95 95) u128 128),(R u63 Z3036 63),(R u109 Z653 109)⟩,⟨Z952,Z2041,Z3547,Z952⟩⟩,⟨⟨Z186,(R u29 Z1241 29),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4115 u48 48) u112 112)⟩,⟨Z497,(R u29 Z1456 29),Z2859,Z497⟩,⟨Z724,(R Z1795 u97 97),(R u63 Z3125 63),Z724⟩,⟨(R u82 Z1011 82),Z2106,Z3896,(R u82 Z1011 82)⟩⟩,⟨⟨Z275,(R u82 Z1319 82),Z2653,Z4159⟩,⟨Z546,Z1540,(R Z2938 u185 185),Z546⟩,⟨Z785,(R u109 Z1880 109),(R (R Z3227 u125 125) u128 128),Z785⟩,⟨(R u82 Z1103 82),(R Z2196 u171 171),Z3934,(R u82 Z1103 82)⟩⟩,⟨⟨Z329,Z1375,(R (R Z2724 u55 55) u181 181),Z329⟩,⟨Z598,(R u63 Z1572 63),Z2997,Z598⟩,⟨(R Z829 u112 112),(R u98 Z1948 98),(R u63 Z3269 63),(R Z829 u112 112)⟩,⟨Z1161,Z2259,Z3975,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1216,Z2374,(R (R Z4070 u48 48) u112 112)⟩,⟨Z404,Z1428,(R Z2804 u114 114),Z404⟩,⟨Z671,(R u98 Z1739 98),(R Z3092 u188 188),Z671⟩,⟨(R Z966 u81 81),Z2053,Z3641,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R u29 Z1248 29),(R (R Z2616 u55 55) u179 179),(R (R Z4135 u48 48) u112 112)⟩,⟨(R Z510 u66 66),(R (R u29 Z1470 29) u157 157),(R (R Z2881 u55 55) u184 184),(R Z510 u66 66)⟩,⟨Z761,(R u98 Z1827 98),(R u63 (R u29 Z3137 29) 63),Z761⟩,⟨Z1027,(R u98 Z2145 98),Z3906,Z1027⟩⟩,⟨⟨Z287,(R u82 Z1328 82),Z2682,Z4163⟩,⟨Z551,Z1546,(R (R Z2959 u123 123) u125 125),Z551⟩,⟨Z794,(R u109 Z1893 109),(R u63 Z3235 63),Z794⟩,⟨(R u82 Z1114 82),Z2211,Z3950,(R u82 Z1114 82)⟩⟩,⟨⟨Z335,(R (R Z1392 u95 95) u123 123),(R u119 Z2738 119),Z335⟩,⟨Z613,Z1623,(R Z3013 u114 114),Z613⟩,⟨(R u82 Z910 82),(R (R Z1979 u55 55) u167 167),Z3318,(R u82 Z910 82)⟩,⟨(R u119 Z1174 119),(R Z2275 u112 112),Z3980,(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1224,(R u63 Z2401 63),Z4077⟩,⟨(R u65 Z443 65),Z1433,(R u127 (R u119 Z2841 119) 127),(R u65 Z443 65)⟩,⟨Z714,Z1765,Z3112,Z714⟩,⟨(R u18 Z972 18),(R Z2062 u112 112),Z3774,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1265,Z2623,(R (R Z4139 u48 48) u112 112)⟩,⟨Z522,(R u29 Z1501 29),(R u119 Z2888 119),Z522⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1837 98),(R Z3201 u190 190),(R (R Z775 u95 95) u111 111)⟩,⟨Z1052,(R u98 Z2157 98),Z3914,Z1052⟩⟩,⟨⟨Z300,Z1337,Z2692,Z300⟩,⟨Z557,(R u63 (R u29 Z1557 29) 63),Z2965,Z557⟩,⟨Z808,(R u34 Z1917 34),(R u63 Z3240 63),Z808⟩,⟨(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3959,(R u82 Z1121 82)⟩⟩,⟨⟨Z343,Z1400,Z2768,Z343⟩,⟨Z618,(R Z1631 u160 160),(R u63 Z3019 63),Z618⟩,⟨Z924,(R u119 Z1987 119),Z3328,Z924⟩,⟨Z1189,(R u109 Z2320 109),(R (R Z4025 u48 48) u112 112),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1201,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4044⟩,⟨Z350,Z1412,Z2789,Z350⟩,⟨Z646,(R (R Z1654 u95 95) u128 128),(R u63 Z3030 63),Z646⟩,⟨(R Z941 u17 17),(R Z2006 u111 111),Z3498,(R Z941 u17 17)⟩⟩,⟨⟨Z176,Z1233,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4110⟩,⟨(R u65 Z452 65),Z1441,(R u127 (R u119 Z2850 119) 127),(R u65 Z452 65)⟩,⟨Z720,Z1789,(R (R Z3120 u123 123) u128 128),Z720⟩,⟨(R u82 Z1007 82),(R u109 Z2096 109),Z3866,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),(R Z2644 u123 123),Z4156⟩,⟨Z543,(R u29 Z1510 29),(R Z2933 u185 185),Z543⟩,⟨Z780,Z1850,(R (R Z3224 u125 125) u128 128),Z780⟩,⟨Z1076,(R Z2191 u171 171),Z3928,Z1076⟩⟩,⟨⟨Z317,(R Z1366 u155 155),Z2700,Z317⟩,⟨Z593,(R u63 (R u29 Z1568 29) 63),Z2992,Z593⟩,⟨Z817,(R u98 Z1942 98),(R u63 Z3265 63),Z817⟩,⟨(R (R Z1153 u55 55) u151 151),Z2253,Z3969,(R (R Z1153 u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1211,(R u109 Z2363 109),Z4048⟩,⟨Z400,Z1425,Z2799,Z400⟩,⟨(R u109 Z657 109),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3037 63),(R u109 Z657 109)⟩,⟨Z960,Z2043,Z3553,Z960⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1242 29),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4118⟩,⟨Z498,(R u29 Z1465 29),Z2874,Z498⟩,⟨Z751,(R Z1796 u97 97),(R u63 Z3126 63),Z751⟩,⟨(R u82 Z1012 82),(R u109 Z2109 109),Z3897,(R u82 Z1012 82)⟩⟩,⟨⟨Z276,(R u82 Z1322 82),Z2654,Z4160⟩,⟨Z547,Z1541,Z2947,Z547⟩,⟨Z788,(R u109 Z1886 109),(R Z3229 u128 128),Z788⟩,⟨(R u82 Z1107 82),Z2198,Z3939,(R u82 Z1107 82)⟩⟩,⟨⟨Z330,Z1381,(R (R Z2726 u55 55) u181 181),Z330⟩,⟨Z599,(R u63 Z1573 63),Z2998,Z599⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1955,(R u63 Z3271 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u119 Z1162 119),Z2265,Z3976,(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1217,Z2375,Z4073⟩,⟨Z405,Z1429,(R u127 (R u119 Z2834 119) 127),Z405⟩,⟨Z702,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3093 u188 188),Z702⟩,⟨(R Z967 u81 81),Z2056,Z3644,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1254 29),(R (R Z2619 u55 55) u179 179),(R (R Z4136 u48 48) u112 112)⟩,⟨Z512,(R (R u29 Z1471 29) u157 157),(R (R Z2883 u55 55) u184 184),Z512⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),(R u63 (R u29 Z3139 29) 63),(R Z772 u111 111)⟩,⟨(R u29 Z1038 29),(R u98 Z2148 98),(R (R Z3909 u48 48) u112 112),(R u29 Z1038 29)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),Z2683,Z4164⟩,⟨Z554,(R Z1547 u93 93),(R (R Z2960 u123 123) u125 125),Z554⟩,⟨Z804,(R u109 Z1898 109),(R u63 Z3236 63),Z804⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),(R (R Z3952 u48 48) u112 112),(R u82 Z1115 82)⟩⟩,⟨⟨Z340,(R (R Z1393 u95 95) u123 123),(R Z2751 u125 125),Z340⟩,⟨Z614,(R Z1628 u160 160),(R Z3015 u114 114),Z614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1982 u55 55) u167 167),Z3319,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),(R u109 Z2307 109),Z4017,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1225,(R u63 Z2402 63),Z4078⟩,⟨(R u65 Z446 65),Z1436,(R u127 (R u119 Z2843 119) 127),(R u65 Z446 65)⟩,⟨Z715,(R Z1768 u33 33),Z3113,Z715⟩,⟨(R u82 Z997 82),(R Z2063 u112 112),Z3813,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1277,(R u119 Z2626 119),(R (R Z4140 u48 48) u112 112)⟩,⟨Z531,(R u29 Z1502 29),(R u119 Z2892 119),Z531⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1838 98),Z3220,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1070 u81 81) u93 93),(R u98 Z2158 98),Z3915,(R (R Z1070 u81 81) u93 93)⟩⟩,⟨⟨Z308,Z1341,Z2693,Z308⟩,⟨Z558,(R u63 Z1560 63),Z2966,Z558⟩,⟨Z809,(R u98 Z1932 98),(R u63 Z3242 63),Z809⟩,⟨Z1126,(R (R Z2222 u111 111) u123 123),Z3960,Z1126⟩⟩,⟨⟨Z344,Z1401,(R Z2778 u50 50),Z344⟩,⟨(R u29 Z621 29),Z1644,(R u63 Z3023 63),(R u29 Z621 29)⟩,⟨Z934,(R u119 Z1996 119),Z3488,Z934⟩,⟨Z1190,(R (R (R u109 Z2323 109) u111 111) u125 125),Z4030,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
