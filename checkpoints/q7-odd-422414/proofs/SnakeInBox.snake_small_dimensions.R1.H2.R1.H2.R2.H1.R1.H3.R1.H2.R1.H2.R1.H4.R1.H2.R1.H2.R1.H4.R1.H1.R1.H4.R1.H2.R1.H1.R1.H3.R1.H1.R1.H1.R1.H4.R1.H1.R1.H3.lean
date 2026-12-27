import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2451723 : Store4 := (node (node (node (node (node (lf 90119) (lf 1482925) (lf 16443416787) (lf 3375425)) (node (lf 113809185431687) (lf 7852236853) (lf 16980353237) (lf 3309941)) (node (lf 100615985504407) (lf 499769) (lf 129207784521898) (lf 10603487262)) (node (lf 103914654638221) (lf 7315497035) (lf 1024115) (lf 138550679928886))) (node (node (lf 4765048839) (lf 8486322021408760414342) (lf 972895731106496662) (lf 3244363)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 1585320401323098144) (lf 10201727000)) (node (lf 101715094462613) (lf 1630279) (lf 7718330451) (lf 1425443)) (node (lf 1288046537603203086) (lf 1504245711217672206) (lf 139104597410012) (lf 15435874371))) (node (node (lf 110511187435657) (lf 8633913991695816810658) (lf 123709622509769) (lf 3490135)) (node (lf 12013707411) (lf 1116994424628740264) (lf 860261) (lf 16912613500)) (node (lf 87421711769747) (lf 1035945575462789254) (lf 112434676543674628493180980) (lf 15704342563)) (node (lf 2214830105) (lf 114912858316945) (lf 3547567) (lf 15369683030))) (node (node (lf 11476885643) (lf 63225878470707) (lf 14832787611) (lf 3424615)) (node (lf 1237015) (lf 4094124085) (lf 1044962122311188646) (lf 138548666662936)) (node (lf 6862900449933387776138) (lf 1663051) (lf 1990871) (lf 15436464230)) (node (lf 1008894837821505680) (lf 14295916691) (lf 3309861) (lf 16241279077)))) (node (node (node (lf 1204359) (lf 1368103) (lf 16443482325) (lf 3522881)) (node (lf 96217938911371) (lf 16443154611) (lf 16980353181) (lf 3424633)) (node (lf 118209782161559) (lf 614467) (lf 139104127639757) (lf 102265185058846)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 942139) (lf 123157785346106))) (node (node (lf 11208351879) (lf 15637881001) (lf 53332287348809) (lf 3440975)) (node (lf 936836693155217544) (lf 3825655861) (lf 1013430876934635680) (lf 1425552)) (node (lf 7969714099905612644488) (lf 56630151012359) (lf 16443662515) (lf 12482723875)) (node (lf 720663361889681550) (lf 936862535504150670) (lf 1139544861982818492) (lf 16912449603))) (node (node (lf 900812294652502150) (lf 15906218155) (lf 119311441666201) (lf 3318163)) (node (lf 14161207443) (lf 3959840795) (lf 1908965) (lf 11678187544)) (node (lf 102814874558611) (lf 5973352521) (lf 139104933028053) (lf 16643981347)) (node (lf 88521357631641) (lf 123709085556881) (lf 3244315) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 14765670554) (lf 3342697)) (node (lf 47832447000599) (lf 8389107741) (lf 136904835915977) (lf 100066027552796)) (node (lf 51131384569877) (lf 13893214411) (lf 1761463) (lf 16912859260)) (node (lf 811043) (lf 1089988771796639890) (lf 3309863) (lf 16912449637)))) (node (node (node (lf 1335443) (lf 100617059377319) (lf 1540279456911474758) (lf 3227973)) (node (lf 113810124955783) (lf 12685058197) (lf 123709890863261) (lf 3539321)) (node (lf 100615985488007) (lf 11953940565911115726914) (lf 1135037413527748780) (lf 123155906297886)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 8389566573) (lf 128655343566906))) (node (node (lf 13356032135) (lf 96218878664843) (lf 66526426882073) (lf 3162451)) (node (lf 5570207763) (lf 8120639541) (lf 1013430876934635680) (lf 13825605710)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 16309313715) (lf 13825761358)) (node (lf 87421510402190) (lf 1712209) (lf 3227907) (lf 15369617486))) (node (node (lf 5033287691) (lf 96218677297294) (lf 136904298930377) (lf 3490145)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 57731273252903) (lf 113259898847256)) (node (lf 12550643867) (lf 14564270279) (lf 9150688575524852891828) (lf 12215238710)) (node (lf 123705863954585) (lf 1008921229187940496) (lf 3408159) (lf 126458870415456))) (node (node (lf 1171471) (lf 133603213631667) (lf 53332555767837) (lf 3375473)) (node (lf 30238650327047) (lf 103916399599773) (lf 7315742795) (lf 117658213859356)) (node (lf 103914654638235) (lf 15772278987) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 1859747) (lf 7852433491) (lf 3326259) (lf 136354877866086)))) (node (node (node (lf 1543626759) (lf 100617059360903) (lf 14564384979) (lf 3162439)) (node (lf 7600842263877932630150) (lf 1396146674501828646) (lf 1843297) (lf 3244411)) (node (lf 7896026205551422750854) (lf 1745101) (lf 7852679267) (lf 128653464518686)) (node (lf 17044242358287) (lf 1695823) (lf 139104664527069) (lf 13825065027))) (node (node (lf 92919001325703) (lf 129205167055019) (lf 103972048106303450790821912) (lf 3342675)) (node (lf 5570256915) (lf 136901614297241) (lf 1053968771944571042) (lf 15436218470)) (node (lf 32437673631771) (lf 127008023109831) (lf 68727597867123) (lf 15033720928)) (node (lf 53328528793629) (lf 6510223439) (lf 3350935) (lf 136353267253326))) (node (node (lf 13624254603) (lf 11745411214) (lf 9150593986187843240136) (lf 3228003)) (node (lf 99516339658901) (lf 103366643761306) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 10671579275) (lf 14027399305) (lf 2040039) (lf 14362722390)) (node (lf 123705863938193) (lf 12470512450370236071954) (lf 3522847) (lf 138553498501216))) (node (node (lf 96216999387275) (lf 1482805) (lf 15101305045) (lf 3506545)) (node (lf 87421443301523) (lf 139100905906333) (lf 129758144512202) (lf 128653330300956)) (node (lf 121506572230805) (lf 1053955576194228362) (lf 16712114393) (lf 126456051843126)) (node (lf 1482915) (lf 7852499029) (lf 3522871) (lf 138554169589866))))) (node (node (node (node (lf 155655) (lf 1876141) (lf 14295916693) (lf 3440961)) (node (lf 96217938927759) (lf 12416622771) (lf 14832803997) (lf 3342709)) (node (lf 118208171548823) (lf 466977) (lf 1941613) (lf 10940039198)) (node (lf 121508719763613) (lf 6241787981) (lf 1024107) (lf 12482797626))) (node (node (lf 9597689991) (lf 12416524455) (lf 1777753) (lf 3293515)) (node (lf 936828446616682632) (lf 12282388647) (lf 1585320401323032608) (lf 10470162460)) (node (lf 119309428007063) (lf 47834058006599) (lf 7718199347) (lf 1425571)) (node (lf 88521357615255) (lf 114912858300615) (lf 139104597409980) (lf 15704342595))) (node (node (lf 110512261177481) (lf 8633859947400709554314) (lf 136904298930391) (lf 3539287)) (node (lf 14161191059) (lf 1531963) (lf 893029) (lf 85772107743256)) (node (lf 87421711769739) (lf 1646665) (lf 139104933028083) (lf 15704809578)) (node (lf 53328528777241) (lf 123709085573321) (lf 3383707) (lf 126458199326806))) (node (node (lf 13624369291) (lf 63225610002451) (lf 14832722075) (lf 3457383)) (node (lf 17044108140563) (lf 4094124061) (lf 1908841) (lf 86871887822876)) (node (lf 1286173) (lf 58829174317131) (lf 1990839) (lf 15704899690)) (node (lf 1008894837687255184) (lf 16309215443) (lf 3326245) (lf 16242221170)))) (node (node (node (lf 1335431) (lf 56628540137479) (lf 14832803989) (lf 3547567)) (node (lf 113810124955787) (lf 12685090997) (lf 139103322218709) (lf 3449251)) (node (lf 100615985488019) (lf 680003) (lf 139104127639725) (lf 10603749406)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 876603) (lf 12483076154))) (node (node (lf 13355835527) (lf 1044936279962468488) (lf 66526963769431) (lf 3457359)) (node (lf 1204243) (lf 3825655833) (lf 123709823844512) (lf 12214992950)) (node (lf 7969822190145161576596) (lf 98531217785703672605851654) (lf 134706483716307) (lf 12483584058)) (node (lf 87971601793174) (lf 114363102478478) (lf 3162371) (lf 117661569302606))) (node (node (lf 1138699) (lf 12684992653) (lf 136904298930389) (lf 3375457)) (node (lf 12013756563) (lf 11584825526706189451290) (lf 1941733) (lf 100065759117336)) (node (lf 10537361555) (lf 7047094345) (lf 139104933028021) (lf 16644333688)) (node (lf 88521357631633) (lf 123709085524113) (lf 3391773) (lf 138552827412566))) (node (node (lf 112710479126669) (lf 102816485367955) (lf 14765605018) (lf 3244397)) (node (lf 30238650327059) (lf 11658900734477227950108) (lf 136904835670185) (lf 102265050841116)) (node (lf 85837127663781805736280084) (lf 129206509478091) (lf 1117025763931635894) (lf 102266795671606)) (node (lf 1368227) (lf 1744981) (lf 3162419) (lf 16913309820)))) (node (node (node (lf 89070240874630) (lf 96218610196615) (lf 1540279456911474710) (lf 3260741)) (node (lf 113811198697607) (lf 16443220149) (lf 139103322218653) (lf 3162491)) (node (lf 118208171532423) (lf 1679561) (lf 860241) (lf 10604027934)) (node (lf 1302559) (lf 14027432077) (lf 8389566557) (lf 133053390143546))) (node (node (lf 7305658333200028598407) (lf 129204361732267) (lf 66526963769429) (lf 3195219)) (node (lf 3422740499) (lf 8120639513) (lf 1859683) (lf 14362476630)) (node (lf 1269787) (lf 113812943986823) (lf 16309182643) (lf 14362001443)) (node (lf 1318945) (lf 5436465229) (lf 3285391) (lf 126457662455886))) (node (node (lf 5033385995) (lf 11745444006) (lf 123709622395033) (lf 3514795)) (node (lf 46731190542357) (lf 102816351084699) (lf 1612345848116297798) (lf 117657945423896)) (node (lf 102815008776339) (lf 15638012103) (lf 9298262528114529304756) (lf 12483674170)) (node (lf 123705863954577) (lf 1728595) (lf 3440927) (lf 128657893703776))) (node (node (lf 43432789794827) (lf 133603213598867) (lf 53332555702301) (lf 3441009)) (node (lf 47830836371463) (lf 139100906021037) (lf 7181459531) (lf 123155772080156)) (node (lf 121506840682651) (lf 13893197963) (lf 1693419988130136120) (lf 123157516910646)) (node (lf 160535408967714) (lf 6241853525) (lf 3359031) (lf 138553901154406)))) (node (node (node (lf 2617368583) (lf 127005875364007) (lf 14430134471) (lf 3293511)) (node (lf 114908697059469) (lf 1396146674501828630) (lf 53332555800657) (lf 3342715)) (node (lf 1253401) (lf 1876173) (lf 7852679251) (lf 133051511095326)) (node (lf 1288047087694594070) (lf 1504246261309063238) (lf 139104664527037) (lf 14362001475))) (node (node (lf 110511187370119) (lf 129204361715851) (lf 123709622509781) (lf 3359063)) (node (lf 5570453523) (lf 136901614280857) (lf 1089997568963535010) (lf 15704653930)) (node (lf 32437673615379) (lf 118211393151111) (lf 66528306159701) (lf 1876131)) (node (lf 2214846489) (lf 6510223437) (lf 3449251) (lf 138552290541646))) (node (node (lf 10403045515) (lf 96218677297294) (lf 8265118743802991411352) (lf 3309923)) (node (lf 117108525703317) (lf 846779546229620890) (lf 15504007367) (lf 128653061865496)) (node (lf 12550660251) (lf 14564270217) (lf 2040023) (lf 15033811040)) (node (lf 123705863905425) (lf 14430150867) (lf 3178789) (lf 15435874405))) (node (node (lf 113809185431691) (lf 4094074931) (lf 15101305037) (lf 3539313)) (node (lf 100615582834835) (lf 851282596235411612) (lf 129758144512170) (lf 133051376877596)) (node (lf 103914386186381) (lf 1679437) (lf 16712114361) (lf 128655075131446)) (node (lf 1417385) (lf 7852433429) (lf 3522875) (lf 136355683172466))))) (node (node (node (node (lf 9518817198302440800262) (lf 1876149) (lf 14832836821) (lf 3473729)) (node (lf 113810124972175) (lf 12685058227) (lf 16980353229) (lf 3252619)) (node (lf 100615582834823) (lf 175925887434784) (lf 8389501005) (lf 11678236702)) (node (lf 121508719730837) (lf 5436448781) (lf 1024059) (lf 113262180548666))) (node (node (lf 11208302727) (lf 11342766217) (lf 53332287348821) (lf 3342667)) (node (lf 936836693155233932) (lf 828762948696850582) (lf 1585320401054597152) (lf 10604380190)) (node (lf 119309428007061) (lf 56630687948871) (lf 16443662563) (lf 12214255651)) (node (lf 88521357615247) (lf 113813078204559) (lf 139104597278908) (lf 16241279043))) (node (node (lf 110512261243017) (lf 8633913990596238000266) (lf 123709622509721) (lf 3211609)) (node (lf 10403111059) (lf 4094124083) (lf 958565) (lf 86871619387416)) (node (lf 102815008792731) (lf 5436416071) (lf 139104664576213) (lf 16241279011)) (node (lf 6509830173) (lf 114912858284177) (lf 3490073) (lf 128657222615126))) (node (node (lf 13624500363) (lf 92487031301390908245950482) (lf 14161633435) (lf 3506535)) (node (lf 30238650343447) (lf 8389107771) (lf 8121032807) (lf 10940022812)) (node (lf 33537051025429) (lf 43435877294091) (lf 1892567) (lf 16241770610)) (node (lf 319523) (lf 14430134419) (lf 3162407) (lf 16643981413)))) (node (node (node (lf 1204363) (lf 1324087979878400006) (lf 16443416725) (lf 3178821)) (node (lf 113811198697611) (lf 12416622741) (lf 123709890928797) (lf 3473785)) (node (lf 118208171532435) (lf 811075) (lf 139104127393965) (lf 113260301500446)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 1702428836518248506) (lf 15369453626))) (node (node (lf 11208417415) (lf 1400875) (lf 53332287348761) (lf 3490127)) (node (lf 1812111379) (lf 8120639543) (lf 123709823778976) (lf 12483428410)) (node (lf 7969822186296669536392) (lf 98531217821732469624815622) (lf 134706483585203) (lf 1335363)) (node (lf 87971601793166) (lf 114363102445710) (lf 3187075) (lf 123159127523406))) (node (node (lf 1006739467) (lf 15906349229) (lf 123709622493337) (lf 3440993)) (node (lf 14161240211) (lf 103916399648939) (lf 2007269) (lf 102264782405656)) (node (lf 102814874558603) (lf 7047159881) (lf 139104664330421) (lf 16912449571)) (node (lf 123705863954589) (lf 1008921229322191048) (lf 3522845) (lf 15033213024))) (node (node (lf 918828891648401546) (lf 133603213615283) (lf 14094516378) (lf 3342701)) (node (lf 47830836371475) (lf 103916399665309) (lf 1049465172316979368) (lf 10469531676)) (node (lf 85837127663781805736280076) (lf 15772262603) (lf 2039929) (lf 12214362166)) (node (lf 1400995) (lf 5973385299) (lf 3277107) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 127005338443943) (lf 1540279456911376406) (lf 3293509)) (node (lf 113811198828687) (lf 16443154581) (lf 139103053717661) (lf 3187075)) (node (lf 118209782210711) (lf 1745097) (lf 202317388120144) (lf 15369224222)) (node (lf 18144022454295) (lf 15906611405) (lf 8389566525) (lf 136351925076026))) (node (node (lf 84122371432583) (lf 102815948431499) (lf 66526963769417) (lf 3277139)) (node (lf 5570224147) (lf 101717107875993) (lf 106994141370980030466244642) (lf 15033565280)) (node (lf 17044376608787) (lf 118210990497927) (lf 1099011914909499570) (lf 14362632278)) (node (lf 18144022470681) (lf 53331750412361) (lf 3293443) (lf 128656685744206))) (node (node (lf 9597722763) (lf 96218677297294) (lf 136904298930329) (lf 3539297)) (node (lf 86321931657363) (lf 103366643826858) (lf 1612345848116297766) (lf 123155503644696)) (node (lf 10671579283) (lf 14564335817) (lf 9298276040562678857908) (lf 1425475)) (node (lf 88521223381137) (lf 47834460741651) (lf 3473695) (lf 133055940280416))) (node (node (lf 43432789794823) (lf 6863008549520194945170) (lf 68725987057693) (lf 3457393)) (node (lf 47832447049751) (lf 139100906021021) (lf 130307900334283) (lf 15369207836)) (node (lf 86322065875085) (lf 129206509461643) (lf 1693419987324829752) (lf 12214640694)) (node (lf 1384611) (lf 7852466261) (lf 3424567) (lf 133056611369066)))) (node (node (node (lf 4764852231) (lf 127005338427527) (lf 118211661586583) (lf 3342663)) (node (lf 114909770817679) (lf 1396146674501730326) (lf 53332555800609) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 1876181) (lf 7852679219) (lf 136350046027806)) (node (lf 1288047087694594062) (lf 1504246261309063182) (lf 139104664395965) (lf 15033172035))) (node (node (lf 110512261111943) (lf 129205167022219) (lf 136903762043093) (lf 3424599)) (node (lf 10134659219) (lf 136901614182553) (lf 1089999767986790562) (lf 16241524850)) (node (lf 32437673615371) (lf 127007486173319) (lf 66528306159669) (lf 15435874339)) (node (lf 53328528793625) (lf 6510223433) (lf 3482023) (lf 123159664394326))) (node (node (lf 11476787339) (lf 1466419) (lf 9150562459341049888920) (lf 3342691)) (node (lf 954862087250813074) (lf 102816283967642) (lf 15504007335) (lf 133051108442136)) (node (lf 12550627475) (lf 15638012041) (lf 2039991) (lf 1425509)) (node (lf 725166411895472272) (lf 118211795902611) (lf 3195173) (lf 15704342629))) (node (node (lf 87420906365063) (lf 7852171315) (lf 16980386013) (lf 3195253)) (node (lf 118207768879251) (lf 1135011022429913260) (lf 129758144315562) (lf 136349911810076)) (node (lf 121506572230797) (lf 5436448843) (lf 136905641238713) (lf 133053121708086)) (node (lf 1482921) (lf 14564368595) (lf 3277117) (lf 138554706460786))))) (node (node (node (node (lf 1138823) (lf 1026919682631073954) (lf 16443449557) (lf 3506497)) (node (lf 113811198713999) (lf 12148170901) (lf 14832738461) (lf 3375481)) (node (lf 118207768879239) (lf 581699) (lf 13429788191944845590604) (lf 100066161770526)) (node (lf 6936696433977169445004) (lf 7315628109) (lf 942187) (lf 117660227125306))) (node (node (lf 10134610055) (lf 15637749927) (lf 66526426882133) (lf 3359055)) (node (lf 936836693155233928) (lf 1515577) (lf 123709823844560) (lf 1335440)) (node (lf 6789122479188201341064) (lf 47834057990151) (lf 16443662547) (lf 12215148598)) (node (lf 720663361889681550) (lf 114363102478534) (lf 139104060407996) (lf 16643981379))) (node (node (lf 900812294115631238) (lf 12684992683) (lf 136903762043081) (lf 3244381)) (node (lf 12013723795) (lf 4094124059) (lf 1876195) (lf 10939990040)) (node (lf 10671595675) (lf 7047028807) (lf 139104664576181) (lf 16241680498)) (node (lf 6509830169) (lf 123709085573265) (lf 3522841) (lf 133055269191766))) (node (node (lf 86321394720907) (lf 92487031319405306755432466) (lf 14765670602) (lf 3539303)) (node (lf 47830836387863) (lf 4094074909) (lf 13282196222757368004680) (lf 11678220316)) (node (lf 51131384569883) (lf 12175328511995280900106) (lf 1892535) (lf 16644423800)) (node (lf 417827) (lf 16309182611) (lf 3211559) (lf 16644874360)))) (node (node (node (lf 1335435) (lf 1324114368157466630) (lf 1761367) (lf 3195205)) (node (lf 96217938911367) (lf 16443187381) (lf 139103322218701) (lf 3506553)) (node (lf 118209782145171) (lf 696397) (lf 1067481769849749676) (lf 117658348077086)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 2072701) (lf 126456320278586))) (node (node (lf 13355901063) (lf 102816082665643) (lf 66526426882121) (lf 3539279)) (node (lf 3422724115) (lf 66524279136281) (lf 123709555343520) (lf 1179715)) (node (lf 7969822190145161576584) (lf 118211393167559) (lf 16309313747) (lf 13825064995)) (node (lf 87971601760398) (lf 113813011087502) (lf 3195139) (lf 13825253454))) (node (node (lf 1812062219) (lf 15906218125) (lf 136903762026649) (lf 3473761)) (node (lf 14161436819) (lf 103916399648923) (lf 1892455) (lf 10201096216)) (node (lf 10537361547) (lf 14027399367) (lf 9298276040563618513076) (lf 16912769148)) (node (lf 88521357598865) (lf 941365585509941392) (lf 3359007) (lf 15369764960))) (node (node (lf 918828892453707914) (lf 102816619585683) (lf 1810525) (lf 3285391)) (node (lf 47832446984211) (lf 139100906021045) (lf 1925227) (lf 113260167282716)) (node (lf 88521223397525) (lf 13758980235) (lf 1693419988130267224) (lf 113261912113206)) (node (lf 1466531) (lf 6241820755) (lf 3309875) (lf 133056342933606)))) (node (node (node (lf 1006706695) (lf 100616656707719) (lf 1540278906820018198) (lf 3342661)) (node (lf 7600770206283894702214) (lf 1499191) (lf 139103053652125) (lf 3219847)) (node (lf 7896026202252887867526) (lf 1876169) (lf 1990771) (lf 126454441230366)) (node (lf 18144022454287) (lf 15906480269) (lf 8389369917) (lf 138550948364346))) (node (node (lf 92918464454791) (lf 102816082649227) (lf 66526963769369) (lf 3293523)) (node (lf 3422773267) (lf 136901614297257) (lf 133606435250403) (lf 1876112)) (node (lf 17044376608779) (lf 127007083520135) (lf 2007157) (lf 15033172003)) (node (lf 2214846493) (lf 5436465225) (lf 3326211) (lf 133054732320846))) (node (node (lf 11476770955) (lf 11745443982) (lf 136903761928345) (lf 3162467)) (node (lf 117108257235091) (lf 103366643826842) (lf 1612345848116068390) (lf 15369175064)) (node (lf 102815008776331) (lf 15638077641) (lf 2040051) (lf 13825851470)) (node (lf 123705863938201) (lf 63227757748243) (lf 3490079) (lf 136354475212896))) (node (node (lf 87420906365067) (lf 8929043885775664726162) (lf 12839492372788570325020) (lf 3482023)) (node (lf 47832446984199) (lf 139100905971869) (lf 130307900137643) (lf 126454307012636)) (node (lf 103914386186389) (lf 15772246155) (lf 16712114409) (lf 15369420854)) (node (lf 1417379) (lf 5973385237) (lf 3506487) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 6715398561535624495238) (lf 14430134423) (lf 3162443)) (node (lf 720655664502898824) (lf 1396146124410372118) (lf 1585320401323098192) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 125358554317000) (lf 64329148424243) (lf 138549069316126)) (node (lf 1288047087694561294) (lf 1504246261309030414) (lf 139104127525053) (lf 1876035))) (node (node (lf 92919001391241) (lf 6862972516324592599178) (lf 119311441764505) (lf 3473751)) (node (lf 10403094675) (lf 833265998702641304) (lf 827491) (lf 16644178040)) (node (lf 10404224881745549475850) (lf 1035941177416278150) (lf 68727597867093) (lf 15436374118)) (node (lf 6509830175) (lf 123709085573325) (lf 3514795) (lf 14362124374))) (node (node (lf 13624270987) (lf 32439284424723) (lf 14832787659) (lf 3359079)) (node (lf 954862087519248530) (lf 1548349) (lf 15503777959) (lf 136349643374616)) (node (lf 12550627467) (lf 8560262142083443769480) (lf 1990887) (lf 1876142)) (node (lf 1008894837821505688) (lf 16309199059) (lf 3260709) (lf 15705350250))) (node (node (lf 96216999387271) (lf 3825639445) (lf 15101304989) (lf 3277173)) (node (lf 87421443301511) (lf 1135011022027194524) (lf 1062978719843958954) (lf 138548935098396)) (node (lf 103914654638229) (lf 6241755211) (lf 1121530463204868280) (lf 136351656640566)) (node (lf 1876137) (lf 14832804051) (lf 3350935) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe6a261c4c30a0d 0xc3426948018772 0x7a426a4803860e 0xd5418f480583ca) (w 0xebc1a783aa900f 0x202e34f865e9013 0x1804406c69f0b9d 0x1f5a408c19b101f)) (q (w 0x1802409c7d109ca 0xf041d548158d3e 0x20662e08608902f 0x206e330868b0ba5) (w 0x180c40ec68b0d11 0x19ce3458672903f 0x112418f48218d12 0x209640686869047))) (q (q (w 0x209e04980810d51 0x1a24414c68b0c99 0x15cc416c4a51057 0x20c60df84a4905f) (w 0x192a419c4e50add 0x1a7c3434835901a 0x16ec3448572906f 0x20ee34f864a9073)) (q (w 0x20cc269880b0d0d 0x16f4331483d89ca 0x20fe1b884668cc7 0xeb4420c389100d) (w 0x211634f86709087 0x211e1e083c5063d 0x190441985bf0d1d 0x17662e085d89093)))) (q (q (q (w 0x141c30886850cd5 0x8e412d45078622 0x212e19083ae8cd7 0x11a2426c0ff035d) (w 0x210c1d7484f82aa 0x21460df86b49087 0x214e0f782730025 0x17aa42ac1d3035d)) (q (w 0x9942ed85eb8d2a 0x4540d8426583e6 0x2166156829890af 0x197e28a88450cbd) (w 0x216e12382490b45 0x12ac25683fd1081 0x12ba42ec46b08d2 0x40c0d5485f88a6))) (q (q (w 0x218e382875910c3 0x4a432c0950359 0x21a604488678e6a 0x1d4439380890025) (w 0x21b615a812690d7 0x181c437c6530ca1 0x18ae33b862a90e3 0x17d2316c6530c59)) (q (w 0x20d425145bb8b76 0x52c0a780128beb 0x21ce0a8872b0cef 0x4a43ac4890fb1) (w 0x1ce400948778e9e 0x1cae39580128e73 0x185a43cc1410286 0x21ee2f183110b72))))) (q (q (q (q (w 0x123c24583c3063d 0x12b243ec4ab095e 0x113418f848f077e 0xc7a43fc87d08a6) (w 0x11aa440c48f0916 0x208a441c48506d2 0x86c1294823887e 0x221e23e885c910b)) (q (w 0x4a444c3bf063d 0x222e18f873b8e76 0x22360aa81590025 0x15ca447c69f0be5) (w 0x223c3004891903e 0x22562df85f69127 0x168244bc5d7053a 0x210444cc4cb099a))) (q (q (w 0x226e23e84ad08ce 0x174c44ec68b0c79 0x18ea450c415113f 0x229634388a38d3e) (w 0x174a2e7c8450b9d 0x225414f48a78b76 0x31408c48a98bae 0x105c2e086429157)) (q (w 0x1c9c00946098c12 0x22b644e86288e4f 0xab43e448af882a 0x121418f48b18ee2) (w 0x1dc4215877e9167 0x228c32548b58ee6 0x16fe2df85d6916f 0x1f5a2ebc8150c75)))) (q (q (q (w 0x17b240ac773055a 0x16ce2ef82670b66 0x1cd63e08735040d 0x168a45cc60d0621) (w 0x81a45dc4cb099a 0x178a3a7c7eb0e9e 0x185c2dcc1f30b72 0x6b213fc31104fe)) (q (w 0x3e40d545e38112 0xb5245fc153117b 0x6c2460c2d700c2 0x8e412948c382b6) (w 0x231e04481b0918b 0x8e427e48c982ae 0x233604a81b09197 0x6aa25bc4b709f5))) (q (q (w 0x55400948cf82aa 0x234e34f862691a3 0x235e1cf88d58c96 0xe7c46cc62b0ba9) (w 0x2376331863e91b7 0xa44205818501bd 0x1d5c46d819e830b 0x1a2c31448db8e0a)) (q (w 0x23861b9846691bf 0x1bfa471c21b04b5 0x1bda472c2e505c6 0x1e4a473c78f05c6) (w 0x1da2474c6fb05c6 0x4a475c6e705d2 0x5e406f48ed8e46 0x4a477c0bf0816)))))) (q (q (q (q (q (w 0x8dc12b47318e62 0x1162479c08d11e3 0x19d247ac317063a 0x10ac3b345bd8b7a) (w 0x93427e46758eb2 0xc641e848f7848e 0xcf41d648f9862a 0x15c02e809e91f7)) (q (w 0x7ec10082c080af 0x23fe411842091fb 0x3f42368369074a 0xcec1d743a587ca) (w 0x240e114835e9203 0x4a482c6870ae9 0xeb2483c113021a 0x15843f749098762))) (q (q (w 0x157c3e3490b8aca 0xb5a485c90b0f86 0x95a141c2830516 0x1a542d5490d845e) (w 0x7cc00285db121f 0x244e29d85729223 0xb5a48ac4370ae5 0x156c3e3491785be)) (q (w 0x15843e449198aae 0x1f1a48dc9190ff6 0x1df248ec7710ac6 0x247648e85690ac2) (w 0x16ae2d685ab0009 0xa6a2d6c34f0681 0xeb22e1c5c30be6 0x55439c491f805e)))) (q (q (q (w 0xebc2d683aa9243 0x248e0e786b28b5b 0x1804492c2df0609 0xab436f492785ae) (w 0xab43a849298556 0x24b60ad84689257 0x54433b8093047d 0x17042fd492f80ba)) (q (w 0x17ee15785728b83 0x2452498c2ad0f71 0x3840d84915855e 0x7c426384ba9267) (w 0x1840318500926b 0x24e61b883ae926f 0x24ee02e805f0a01 0x189a49ec4e50ae9))) (q (q (w 0x14dc2d04845908a 0x25060188258927f 0x250e29b82df0b49 0x25162ac85570975) (w 0x251e2b185670975 0xebc1d5832f07a1 0x22ce24088b29293 0xf94236494b88ce)) (q (w 0x3240d5494d82ba 0x2546449829a929f 0x3f42104953860a 0x140c49f49559046) (w 0x255e0ae8468927f 0xebc233832f1165 0x169c14985a092b3 0x2576123825692b7))))) (q (q (q (q (w 0x257e0d8841f08d9 0x258624083df08cd 0xe4423385270b41 0x258e4b0831f090a) (w 0x169429a828504e9 0x10041f449658ac6 0x25a61e281e292cf 0x169a4b5c21509c1)) (q (w 0x1a54318496d8812 0x25404286a88c63 0x187e34a861e92df 0x25c6048809511d9) (w 0xb5a426c0911099 0xf8c2364925924a 0x25d6345866092e7 0xc7a19cc339075d))) (q (q (w 0x101418f497788f6 0x189e41b862692f3 0x20de21d8441063d 0xc7a4bdc1cd0959) (w 0xd4418f497d88a2 0x260623c897692ff 0x15c24c1c4310ae5 0x8ec12d49858a6e)) (q (w 0x26261bb846c930f 0xeba444c3c31111 0x1b1c009498b812a 0x26362dd829a8d8f) (w 0xc44002890f0c19 0x16741498554921f 0x7d60fa80128aab 0x6b24c7c357063d)))) (q (q (q (w 0xe3c255499180ee 0xc4c18c845d095e 0x265613882dc9327 0x12aa43dc87b03e5) (w 0x16824cbc4ad06aa 0xaac3644999880e 0x74c0d6499b8ea2 0x131c25c499d80ee)) (q (w 0x7fc021831e8973 0x26863298678933f 0x11aa4d1c1d30d51 0x1d8a4d2c48506da) (w 0x22fa4c4c5871312 0xdc41d349a783a2 0x26ae23f84689353 0x16924d6c42d0941))) (q (q (w 0x16cc0f949af88fa 0x26c613e851d0b67 0x26ce0cd889f0825 0x26d6236838b08d1) (w 0x26de06582cf02c1 0x12ea4dcc0e70335 0xde225dc5610aca 0x26ee234846700c6)) (q (w 0x26f614d88a7033d 0x15424dfc2e90609 0xc124e0c2890a5a 0x7641e748919122) (w 0xc6418a84a70956 0x27160ad82d69387 0xe744e3c8d5093d 0x22dc25249c98772))))))) (q (q (q (q (q (q (w 0xc7a4e6c4151397 0x25f24e7c453089a 0x20d4252497d8896 0x10dc416857493a3) (w 0x8c024482d89ca 0xeaa011c0a9014a 0x15d2024c06300b6 0x142427c49d38566)) (q (w 0x275e0e781ae93ab 0x7ca4d0c9a10ca1 0x5140d645e18bc2 0x276e0a381ac93b3) (w 0x277603b81cf034d 0x277e25288d50735 0x225614d88950c81 0x24f24f0c1db0d51))) (q (q (w 0x229c14d49e38d0e 0x134a4f2c19b114f 0x20a425049e789ca 0x27440cd48298c7a) (w 0x27ae1dc851493d3 0x228607a88a10335 0x12924f6c23d1329 0x6e437349ef876a)) (q (w 0x27ce2c2875293e3 0x214c4f949f582ba 0x27e60df870493ef 0xc424fdc3b90945) (w 0x27c40cd46178c2e 0x12824fec13302a2 0x27c6237848313e2 0x20b24ffc4b30a01)))) (q (q (q (w 0x9244ff4a018566 0x17ce41d85f293ff 0x1aa232fc65f09a5 0xf1c354483b80f6) (w 0x3a40e389cc9407 0x13941dc865e940b 0x28263298640940f 0x12aa505c325140d)) (q (w 0x20d40cd4a0d93c2 0x1d4433a80f513e2 0x15843ac85630aae 0x11e4373875b0372) (w 0x119c09986770e0a 0x19de391846d111a 0x20cc410c8210a29 0x26fa41ac76109ca))) (q (q (w 0x24ac37386551032 0x6ac0d981c90942 0x283e4958574911b 0x14522fcc60b0bf1) (w 0x27dc29a4a118762 0x283436449f78812 0x19d4218875b1427 0x27d42344a158846)) (q (w 0x27d6391801313ee 0x151423480cb0a69 0x4c4fa87690902 0x1c8c33b84f506ee) (w 0xeac01583a68cef 0xebc190865e93eb 0x27d41d883d10102 0x282c3ab49f789ca))))) (q (q (q (q (w 0x20d24fbc75b13ee 0x1d9c28186750772 0x10c407488ae906b 0x28341d886c90736) (w 0xc9441a875b094e 0x119c1b083710eae 0x1d8429b84070812 0x15843ac85630ea2)) (q (w 0x127a41ac5570ece 0x2232457c5151342 0x27fc288488d81fe 0x1d84281875f13ee) (w 0xc64233896108f2 0x155c3b385610eb2 0x211428a49f78cee 0x12b24ffc3b91002))) (q (q (w 0x14540cd83b10366 0x1a7c34586710ba6 0x284a505c63b0c7a 0x1052509c4230862) (w 0x1442505c0f51416 0x56c13a89650402 0x4cc5098a0b0e0a 0x27fc3ad847908d2)) (q (w 0x140c3af872309ca 0x1d9c2b187510632 0x1d5c19285350aae 0x11a24b2c5610eb2) (w 0x192c2e989f113fa 0x18ec31e869f0d16 0x10524f8c0f5082a 0x1b2407481c31052)))) (q (q (q (w 0x11bc241888d0dce 0x27c4382815b08d2 0x1d6433a89f30ea2 0xdc44b248298ece) (w 0x20d44fb836109ea 0x157c3b086770012 0xe9c4fa83408cef 0x1aa404289f8906b)) (q (w 0xe541c68466911b 0x1d7c33b831f12cb 0x27c607a819a8cef 0x27de1ca8391094d) (w 0x11724e9c68713a5 0x76c3644a1793c2 0x195c34a860c9433 0xedc29f84b50622))) (q (q (w 0x199428a883309a6 0x1a7c32986710d0e 0x1394208863b0c82 0x2784364460d864a) (w 0x19061ef831e8c77 0x150430a86490d01 0x19cc28a46578622 0x183420883b30c7a)) (q (w 0x104a306c4e5064a 0xc4231ec64d113a 0x138c28a46118c22 0x1d5c50a860c8ce7) (w 0xe541c888350ed2 0x1c843aa838d0a12 0x1d8428184ef0eba 0x18ea306c7670eb2)))))) (q (q (q (q (q (w 0x1834320463b8862 0x19dc1e985170ebe 0x18362ab85610abe 0xc1233bc8eb0609) (w 0x150c2d0469f8c0e 0xdb423d846693c3 0x286e0ec86a8942b 0x287620a80e70d91)) (q (w 0x287e20a88b7093d 0x1b2230ac6150621 0x7041824a218566 0xdb44a54a238566) (w 0x289e415856e944b 0x4a514c92b0609 0x241c0d7814100fa 0x1c1437386a90286))) (q (q (w 0x6cc0df81c510c6 0x128a431c40f0e46 0x235c252490791aa 0x28ae0af846c91af) (w 0x27324e3c9c71001 0xa6a516c0e7037a 0x189c4194a2f81ea 0x164441e46279002)) (q (w 0x1d8427283b90cbe 0x1d8241ec3250cbf 0x207c1824a3193ce 0x237c3304a338aea) (w 0x1682330ca311002 0x164442448df8916 0xc9407a8a0b082a 0x56c4f9484989ca)))) (q (q (q (w 0x284c09988490e0a 0x158c3a8847908d2 0x237c3b485570ece 0x15843ac87570c1a) (w 0x101425748498ec2 0x11e441f4a0b895a 0xb3411f48499092 0x13e429a806510b6)) (q (w 0x271a509c5a309f6 0x11bc3ab83250772 0x11b4234836106e2 0x1da41b08960938f) (w 0x19d43b3865f0cc2 0x15843ac83250aae 0x20a4009465f8ec2 0x284c49b80cb0ed2))) (q (q (w 0xc9432f84b30a6a 0x155c33a89c70e46 0x158c3b085610eb2 0x1a3c2c888328cbf) (w 0x22bc24f86510ca6 0x120441a87690762 0x1d5c41f837108de 0x1d8430684e50cbe)) (q (w 0x21243ad86750ece 0x16822c8c5610aae 0x285418f46519102 0x1d5a32fc75f0b22) (w 0x12cc1c78835107a 0x289427c84670ed2 0x1d643b0875f06da 0xc7c32f875b0cea))))) (q (q (q (q (w 0x1584306875f0b22 0xe6a259c5570ece 0x18a45018757064a 0x24ac2b886890d16) (w 0x101c20484a70762 0x16463b084e50a6e 0x197e2568a17094d 0x164418f838b0712)) (q (w 0x1d9c3ac85630ebe 0x149427c83610aae 0x164630685610966 0x1d5a330c3251001) (w 0x1a2c314866106e2 0xd8429b88330d12 0x13e42c8875b0cea 0x1d8430684b30a4a))) (q (q (w 0x15842ab87670eb2 0x82426a44b38abe 0x164645284108a4b 0x87a25cc1f10971) (w 0x13342a8421f83d6 0x154e26685528aa3 0x9da25ec1f10979 0x7b411f427783de)) (q (w 0x9060f68240847f 0x90a122c1ed0489 0x7ac110424383da 0x153e266854e8443) (w 0x143a13ac1ef04e9 0x1324276450f8996 0x1446265851089db 0x2512344c08b12e1)))) (q (q (q (w 0x7c44a3468b83e2 0x20a626689c08e47 0x12ea2aac4090aa9 0x13142a044bb83e2) (w 0xcb6183832c8a83 0x139a1b3c30906cd 0x79c13344e78982 0x8360f2820c84cf)) (q (w 0x83a1ecc30b07b1 0xc1c195420f83ca 0x12d60f484b48657 0x234241ec089130d) (w 0x79c13248498e96 0x22be0f6892e84cb 0x26c2468c48d1385 0x10b4502492f898a))) (q (q (w 0x16d62da8004928b 0x122dbc5b70009 0x16c400245af8b5e 0x16c62ed81f2800b) (w 0x7ca2edc5dd03e5 0x183c18841f38bbe 0xc4630983108bbb 0x16322efc6990b19)) (q (w 0x1a4c2c6460f8d36 0x172e34e85ca8b1b 0x171a2e2c6530b89 0x182c2e645c78c16) (w 0x182e34a86188b9b 0x16322f2c6950bc9 0x1a5c319458d8d2a 0x186634b867c8c27)))))))) (q (q (q (q (q (q (q (w 0x176a2d7c6970b5d 0x1a5c2ee45db8d2e 0x18ce34286588bbb 0x1842002c6850009) (w 0x19bc0f946118d0a 0xc46337831083e7 0x188a30dc6490c35 0x192431b46238c92)) (q (w 0x16d632485b48c6f 0x17c230ac6490c29 0x17fc2db45f18bfe 0x7ae0f580128b6f) (w 0x4a0fcc1f90025 0x7b400941f183e2 0x7be0f7801283db 0x4a0fbc1f70025))) (q (q (w 0x1c0c00945ff8e5a 0x194e39f80128c93 0x4a32cc7470025 0x1d2c009466f8dca) (w 0x1a163a180128cfb 0x81a009c6a70025 0x3c103400b8016 0x460088206801f)) (q (w 0x81e25f830d0969 0x20a225ac4c70979 0x13342aa44bd8802 0x15560f3892e897f) (w 0x19063af86410965 0x1a4e21784270c29 0x13e22c8c5911065 0x1834320852f06da)))) (q (q (q (w 0xc042b8460d8966 0x1a562c187688603 0x1a5e007800b03dd 0xc1234cc9a30e09) (w 0x91c17f469b85c6 0xb5c12382428d3b 0x16d42f746a785ba 0x15cc45284128dcb)) (q (w 0x1cb61b488348e07 0x97414d888f13c5 0x101c364853501d2 0x129c4958423089a) (w 0x1d6425c87611406 0x26ec2ab87670ac2 0xc7c23c83df0c1a 0x1cfe2b187510ebe))) (q (q (w 0x1d7c1c489630d29 0x11ec32f860d0ec6 0x15842ab873f0632 0x197e46c819c8c1b) (w 0x143a34ac19d0e09 0x237c39fc5a5049a 0x18362af860c8e87 0x28ca3a3c5b90cb9)) (q (w 0x2304121474b8566 0xf240ec84ac9053 0x17412148a58922 0x4400588ec9183) (w 0x1c40ce48df801e 0x1c124a3c80d125f 0x7040dd86e7028e 0x258e1e9846892c3))))) (q (q (q (q (w 0x261e20989718266 0x1a224d8c0e71365 0x11e418f49c187ce 0x206433b49c38ebe) (w 0x278e07084168cef 0xc12381c0e90e05 0x21141cd4a05901e 0x140c27c48458a2a)) (q (w 0x285e20085a49427 0x1404512c2490a21 0x3a42094a3589f2 0x16842818514946f) (w 0x14e431f87690b7a 0x139419285910822 0x28e601481ea8a73 0x15ca381c2af0e05))) (q (q (w 0x1a1c51dc3051286 0x190c4518819147b 0x29060728750947f 0x6ba521c37108d5) (w 0x14742b84a4580fa 0x174c2dd881d0536 0x13943a880e50336 0x1c1436487610ad2)) (q (w 0x1d941e781d303b6 0x12ac0d984a70c1a 0x161c3b14a479386 0x291c525c83f1493) (w 0x4cc2b285691256 0x1d7c18f83db08d2 0x291e4e1860d0eca 0x26c42e9851b1071)))) (q (q (q (w 0x28fc33b48399372 0x11a41e984130c86 0x39c15988390266 0x74c0ed87050d92) (w 0x1d7c18f83cf11a2 0x18ec0d9860d0eca 0x12ac2538a470eb2 0x270c2538a031386)) (q (w 0x1244fa88ec8c77 0x16043b4467788ca 0x18ee31d8766948f 0x1c140ad85890ea5) (w 0x4cc15989611072 0x1d64364842308d2 0x18ec21d83fd089a 0x1d9c4e1875f063e))) (q (q (w 0x23b231dc60d0eca 0x23b24b0c955020e 0x12aa526c15902aa 0xc7c31d844b1386) (w 0xf3c2534a4f8ebe 0x1cfe39f85a094a3 0x4cc2344a538a92 0x295e2a485a094ab)) (q (w 0x29661e9836108cd 0x254c18285230c11 0x15242d282df1336 0x1b2407485810ed2) (w 0x112c3ab8325141a 0x15743a885590ec2 0x28d2304c55b0eb2 0x280c304499b86e2)))))) (q (q (q (q (q (w 0x1d9452781b3094e 0x18ec22589c30c1a 0x1542304c75f063e 0x97416b463b8526) (w 0x18ec2d349c38266 0x1d7c46f463b8b42 0x280e00e832c91bf 0x125e24a8497063d)) (q (w 0x28361dc88630945 0x28d618288190c5d 0x293e0df81af0e09 0x18ec4ccc4051331) (w 0x29760e386c894b7 0x1b2252fc1c70609 0x4b2431c1c710c6 0x280c1cd4a61852a))) (q (q (w 0xdfc1cd4a03873a 0x642db4a638706 0x661cf839b00a2 0x104420a80b507b1) (w 0xf6400c863894cb 0x2d62088415016a 0xc42533c38d06f1 0xf4c31a84b30686)) (q (w 0x1d543ae841114ca 0x32447643118eca 0x11ac0d5805f00fa 0x11da259c1ad08d2) (w 0xd9a23bc6110c8e 0x18461cf839b00a2 0x139428a83870a0d 0x1d543ae84ef070f)))) (q (q (q (w 0x16e433445078ece 0xc1443884a08c6b 0x19a64b084208c8f 0x16da4b0c04b1221) (w 0x176430b819d00e6 0x277c32a80ed0646 0x6e400a84a513d2 0x1c14476847108e6)) (q (w 0x5440ad815d0dce 0x11a41b083770266 0x1d543ae846f08ce 0x57c4c44a698e42) (w 0x11aa4c4c5890ea6 0x20ca535c15f06ee 0x228c40e84110a36 0x1892536c64b0c9a))) (q (q (w 0x23b2537c6110032 0x22fc0d681ab004e 0x20c40d9870502b6 0xd841ce4a71894a) (w 0x56c0d8846b00e2 0x38407a870514e7 0x56c4fe870494eb 0x29d420983d308d2)) (q (w 0x192c2ec88d31146 0x29c452e4a758caa 0x29765358a75094a 0x6c407f80f911d9) (w 0x11b41b089c900e2 0x17a41074a7182b6 0x148c19385b5053e 0x104c20a8137026a))))) (q (q (q (q (w 0x1d5407a81b913e2 0x262453843278e42 0x262538c5890ea6 0x32445f81b1039e) (w 0x29c41f48009001a 0x16243a9815b0732 0x146c20940998eca 0x1b24074891514e3)) (q (w 0x207419387050132 0x19342ec85f91146 0x127c37386550c96 0x297423784810912) (w 0x133c2b387510772 0x1da433a87590ece 0x1d8c2c487530b02 0x164204cc7650b0e))) (q (q (w 0x29a41e985390a6e 0x19d43b38a6d093e 0xee43ac8761064a 0x1d4c2c387630132) (w 0x127a193c7650b12 0xee4193846f14da 0x1d9404c8761064a 0x26633a87590ece)) (q (w 0xc9e1bb815908d5 0x90a29cc55f0131 0x66a2c8c2dd05e6 0x73c3544a5d8bb2) (w 0x169429682d694d3 0x18f631e84a094db 0x211253ac3b913bd 0xee42728627127e)))) (q (q (q (w 0x1da43b0846706c2 0x1d8419287530b0a 0x158c45087508c4f 0x56c37387050372) (w 0xc94234813302a2 0x26429c86270ec2 0x189e3b387590cea 0x20ca53bc3610cc1)) (q (w 0x207405a841107e2 0x192c32688d31146 0x29e619283b9093e 0x29e253dc15105ad) (w 0x1d543138a7d88de 0x145c33a87670e42 0x1d6429c87610132 0x29de53b846a8c4f))) (q (q (w 0x298c32d86230c21 0x28c41dc8a79040e 0x18ac28b87210eaa 0xf4c208863f0cc6) (w 0x29da311c761064a 0x243a53bc63f0c56 0x298c23883b500e6 0x3b425084a5033a)) (q (w 0x1c1400a89fd0372 0x5440ad88ed0dce 0x1d4c53b813302be 0x1d543ae86230b16) (w 0x190c2ec83e70e42 0x2274326863f0c56 0x1d8419283d30822 0x19d431380990ece))))))) (q (q (q (q (q (q (w 0x1d8453e87590a72 0x1d5404c85170a72 0x19d43ac87670e42 0x15a452086c88133) (w 0xc8407084211046 0x1c140dc89df13d2 0x56c1b0836d0dce 0x11a4233813302a2)) (q (w 0x179410645398ebe 0x14f415685b109aa 0x207441985750a32 0x1294325864d1016) (w 0x15943b084e510c6 0x14e41f288ed002a 0xee43b387210eba 0x1d8c2c4875314d6))) (q (q (w 0x14e604c87650b0e 0x193c33885070945 0xc841cd862b11a6 0x23b40dc81070842) (w 0xd843b086e70e0a 0x15940a8815b02ba 0x29ac1dc846908ce 0x189e14282768c47)) (q (w 0x13dc520c2dd05b2 0x243a53bc46b14c7 0x12740ce807308e6 0x12740dc84a2893b) (w 0x5444fe86e701d6 0x29cc3828a770266 0x234c43785690ea2 0x19ec33886790bb2)))) (q (q (q (w 0x1d543ae85030a2a 0x23b400a83b90e42 0x1d8c2c4875314d6 0x139431d87650b0e) (w 0x23b408385650ec2 0x1b2431183e507b6 0x108c21a8433086e 0x1d4c3b18a6b0a72)) (q (w 0x16042c485870ed2 0x158404c87670eca 0x17d40cd449d8132 0x16242b087648a73) (w 0x1794156820c8beb 0x28c426a83290b62 0x139428c853d0aea 0x1d742b287611066))) (q (q (w 0x1934405881d0e42 0x8361dc849f0c96 0x2832194c75f0cd1 0xd84400862b0c9e) (w 0xcd4476815d08da 0x10dc36483290642 0x8364c4820d0846 0x24d42728a130a29)) (q (w 0x193c2de85650ec2 0x117c23781c50946 0x122437383b9041a 0x1da43b188b3090a) (w 0x1d7c3b285810b0e 0x12742fa875308de 0x2642b087670132 0x8360a682d88133))))) (q (q (q (q (w 0xca623580cd07d1 0xc6423d836d142a 0x17961e586a8893b 0x114c50e45f5894e) (w 0xf4c20846238846 0x1b9c4758a228cd3 0x286c3548a190cf3 0x1a4440c867891d7)) (q (w 0x108c22985750d92 0x179425784531442 0x11fc2af876109ca 0x1d943068767132e) (w 0x2643ad87690b02 0xecc28285148cf3 0xc4429f88328a0b 0x81c32d85050d26))) (q (q (w 0x1d8419284e51462 0x202c40e85bd0abe 0x180430186051146 0x1d9c3aa875d11d6) (w 0x1d942c187630eb2 0x2643ad87690b02 0x16043b243118cf2 0xc4618885610ed2)) (q (w 0x18241c883190c75 0xc4423e8997095a 0x2922282c0990eb6 0x1d94188863b0a12) (w 0x2643ad86090632 0x2642fa875a8a7f 0xde4235465b8a7e 0xfa400680cd0cf3)))) (q (q (q (w 0x261c41c46939376 0xacc51f869901ce 0x114c36483110366 0x108c04c875b0a7e) (w 0x1d943b385050cb6 0x11042fa45058eb2 0x2643ad853f0a0a 0x2643ad831108fa)) (q (w 0x183423e89968a0b 0xc4404c875b0a0a 0x4c405e80de8a7f 0x250c18240bd825e) (w 0x14142fa860c8cb7 0x274a2fac0990eb6 0x139419286231146 0x14fc21189a30e0a))) (q (q (w 0x1b2422087590ece 0x141430685f508a6 0x1d8229fc0990eb6 0x1416282853f0abe) (w 0x244229fc5b90d05 0x11f428245f580e6 0x26618880990eb6 0x11a40d583d313c5)) (q (w 0x121c241831e8623 0x14041ca8a248907 0x187c45c448789f2 0x72c25945058c22) (w 0x10b436444b3828e 0x23b408680f90eb2 0x6ac0d6802700ee 0x1b2453483108c47)))))) (q (q (q (q (q (w 0x277c314842d113a 0xee423583610cc2 0x2642ac8761064a 0x18a444e83108d33) (w 0xc9434c839b0366 0xd841dc855b0eb2 0x15643b0815b08d6 0x19a44e343118132)) (q (w 0x3e41f44699864a 0x1c423686c90362 0x1a641cf8361085a 0x234c3ac83250cc2) (w 0x1d840ad855b1146 0x12042c487530ab2 0x1d8c2c087690772 0x1aa234cc7650b0e))) (q (q (w 0x128c24f81b30c46 0x11bc1dc86990c96 0x16243a9815b0622 0x1d6c3b280990e0a) (w 0xf5c07684168623 0x111c21e831e87af 0x113e227831e887b 0x29544f8462388ae)) (q (w 0xe3c403469987a6 0xca4233475d880a 0x142c47b85a68653 0xb961728304900f) (w 0x2752475c14b08d1 0xbcc2d348f786da 0xbbc2d2490f8a16 0x156404c49438a96)))) (q (q (q (w 0x1b244a28750930f 0x28a15bc2bd056e 0x16941e682f500de 0x105a2bbc57709d6) (w 0x176444e89fd12c6 0xd84330862f0c52 0x15dc2bf85490652 0x10b435486c9007e)) (q (w 0x3d446d89cd00e2 0x157453588f70ea2 0xee415b81930732 0x261c3b08325126a) (w 0x243c4a188df0eb2 0x6fc04c875b0ec6 0x15de3b487530eb6 0x14242d382d109fd))) (q (q (w 0x9da27fc36d134a 0x236e16a82d90196 0x161c04c855b0aed 0x15de3b285810b12) (w 0xadc4fe828311bd 0x166428580f50afe 0x19cc2ae84f90ea2 0x16dc31286110702)) (q (w 0xf5c1b0807300ea 0x1d54192839b073e 0x17644c387610e42 0x192c45188d30caa) (w 0x6e4251864f0b7a 0x1d8c1dc84890dce 0x1d62141c46f0132 0x24d42bb82830ab6))))) (q (q (q (q (w 0x1d4c188875b130e 0x16043b485870b12 0x113a141c0990eca 0x28b4364845709fe) (w 0x1d8449a83250772 0x2643af8759130e 0xade04c855b0846 0x28b419285590ec1)) (q (w 0x115c22386c90eb2 0x108c15b88b30772 0x1da43a987630506 0xc442c085890b0e) (w 0x1d9404c875f0eb6 0x1d42db86248507 0xf5c1cf861100e6 0x179430442b7864a))) (q (q (w 0x129c2c38763093a 0x1d942c0876908fa 0xc4604c855b0506 0x1d7c4be849d1491) (w 0xa0c04c83110886 0xd8450942838eca 0xa4e14985528623 0xf5e28582f90b4d)) (q (w 0x1822223c03f025d 0x128a227c3150632 0x115e43185151342 0xc7a27fc0e50335) (w 0x160c3b1438f871e 0x15de0ad82d88aa7 0x6fc37389d90e09 0xa0a2f2c1b3038a)))) (q (q (q (w 0x81a04cc0990aae 0x72c0d642838e8e 0xc641944609810a 0x20d2308c99b090e) (w 0x20fa327c3a706a2 0x1a2434a467387fa 0xda4194472180e2 0x4cc52686948e8f)) (q (w 0x1c420883d308da 0xe9c1d589f50642 0x218e124823e8d2b 0x237e040807b11d9) (w 0x258e2048401107d 0xc7a4c3c42d146d 0xc643a3498994a6 0x22cc52b831e8e8f))) (q (q (w 0x271e06382d69347 0x1792308c3710c21 0xf1435445e5911a 0x274e0998720911b) (w 0x33c16b859f1335 0xca411f815d08da 0xc4c18a805d11da 0x92441a83ab13ea)) (q (w 0x266e1b8850109f2 0x11ac2a482d10b49 0x1d4c44688b3063e 0x156c3b286110b12) (w 0xdc427c83910a02 0x1d7c34580990eae 0x2756241846a8c23 0x2643ab86111335))))))))) (q (q (q (q (q (q (q (q (w 0x1d7c345855b0ab2 0x266e52487648c23 0x7c19546118c22 0x18ea00fc4130822) (w 0xeaa4ecc31f0a12 0x278e1ba850100ba 0x212a339c4050ce5 0x33447c841111be)) (q (w 0x20fc23589d907a6 0x22341b8875f1166 0x23e625e85a8911b 0x20fc23583e513a5) (w 0x253447649d386e2 0x9244f189f5047e 0x25361b884f90a02 0x11ac33bc0cd0ced))) (q (q (w 0x212a4f1c371107e 0x4cc06684110e42 0xdc441f846b07a6 0x34606b80d09097) (w 0x115a06bc82b0941 0x253427c83b10a06 0x2643ab84e506e2 0x15943b0875f0976)) (q (w 0x292430887670eb6 0x147c14d44578eca 0x253607a819e8a3f 0x19d43ac888d0d29) (w 0x1da43ad861108ae 0x161c3b183710b02 0x176404c87570eca 0x179432588a30caa)))) (q (q (q (w 0x1d4c3ad80990eae 0x128234ac7650b12 0x2643ab86950bca 0x1d6c30884570cea) (w 0x115e3b285890ea6 0x21ea2f2c3910ced 0x1c82308c3bb077a 0x23aa34ac13302ba)) (q (w 0x1c140dc86e70912 0x6e646f808507ce 0x21ee0d980e1149d 0xeaa446c353074d) (w 0xccc46f88ed06ea 0x27f646f83c5075a 0x27f41d583c10c81 0x11b21e0c37111be))) (q (q (w 0x1aa2320c3e702ba 0x1d4c1b886410782 0x1d5c22b87690b0a 0xf063b485530132) (w 0xc7c1b5c36b102d 0x205e3af89fd11be 0x237e2d880b70b55 0x1166189831908b1)) (q (w 0x10524fec27305b9 0x6e41d6887b0642 0x1a3c451886f0942 0x1aa449585750d0e) (w 0x158c04c87570762 0x13942b086750eb2 0x155c3b3855f0ec2 0x193440e8a0e8373))))) (q (q (q (q (w 0x158c27281b9093e 0x158433a855f0ec2 0x28a20dcc5570ece 0x6e41e0487b85be) (w 0x12920dcc75b08ae 0x24221e0c5151342 0x105425280710642 0x1764451886f033e)) (q (w 0x115e34886870d1e 0x212a19ec33d075d 0x195432585d91146 0x278c1d8875b094a) (w 0x2643ab81b908de 0x24261f388ea9097 0x154a4f9c15113e5 0x1da4235855386e2))) (q (q (w 0x1b9c4f980990eae 0x11bc3ad876908ea 0x289c25244758372 0x212c2ac867493e7) (w 0x28362b287590eb6 0x1c840ce81550e09 0x2922390c0710266 0x292a506c765141a)) (q (w 0x2643ab81b908de 0x176434a4a0f8eca 0x106c32a823f075e 0x14043ac84a5126e) (w 0x212c40383b108d6 0x11bc3ad89e306e2 0x11d404c87570372 0x29245078a0d126a)))) (q (q (q (w 0x173c4e946958eca 0x156c1a189490a0e 0x258c4b3831f102e 0x33411f82d10b4a) (w 0x201c2358501126e 0x1d7c41f837111ee 0x2643ab858f08de 0x283449a876108ea)) (q (w 0x1a541f9875b0936 0xe4418f423f8372 0x1d9411f8a4887e7 0x126e18c850e847f) (w 0x2592283c561047d 0x93428788830bca 0x119a2e7c5a10b4a 0x17961b488830cee))) (q (q (w 0x179233bc55f047d 0x11bc2e745e58722 0x212c04c87570372 0x173e283875908ea) (w 0x1c1222bc0f508ad 0x143c12484570aee 0x21ec3a885a70bca 0x1a443a988190ac6)) (q (w 0x11bc3ad88330b16 0x1d8c04c87570372 0x1d6433b87611096 0x150c3b385370a0e) (w 0x115e23a823f0b9e 0x19d223ac3330759 0x8fc28384570aae 0x12cc4fc423f8eb6)))))) (q (q (q (q (q (w 0x1d6c11f81b908de 0x1d6c11f81c50dce 0x42c0d541b98d52 0xd442a983a6847f) (w 0x2643ab844f1112 0x1d9430687690ebe 0x105a22bc1b9148e 0x11b42e983d3113a)) (q (w 0x1243ac80f5129a 0xc8419780710e0a 0xeac3a8868911da 0x158c32089f5074e) (w 0x16143b1875306e2 0x115c25781b30b06 0x2643ab844f1112 0x1d9430687690ebe))) (q (q (w 0x276222bc1b9148e 0x278c4cd44b39102 0x113c444845708fa 0x2643ab81b90ebe) (w 0x21ec29b89ae8a0f 0x203440e86010ae6 0x270438245538ba6 0x154c390819f08d2)) (q (w 0x158c3a8892b01d2 0x1d9c25681b30846 0x1b2422884410eb2 0xd441d6807108a6) (w 0x11f425385070c1a 0x6e4227888908ae 0x2663af80990eae 0xfa20dcc0e51379)))) (q (q (q (w 0x113e18f80dd0892 0x115e01680c903d5 0x1dba283c0830ea1 0xfdc13f45538772) (w 0x5ae0b6816b070a 0x1daa13fc1410e4d 0x20c355438582b6 0x15de159877e87ef)) (q (w 0x9fa2e7c23905b9 0x74c355427f8286 0x183611e82dc8bcb 0x1daa2f2c5e50359) (w 0x160c3bd46758b0a 0x10dc15986468cef 0x4ec09e85b68d2b 0x1244246831e827b))) (q (q (w 0xb6414282dc8d53 0x4400787268e0b 0x54416c47218eee 0x1c8600587208ea7) (w 0xb623abc07f04b1 0x3e40d8475b8472 0x2341d7475f82aa 0x1d8e14285a48ec3)) (q (w 0x119a3b4c40512ed 0x6b2066c46b019a 0x11a2403c145039a 0x6c240bc40507fa) (w 0xfdc0d6484b87ee 0x56c425487b8366 0x12e429a856a91db 0x241645189049257))))) (q (q (q (q (w 0x11724a4c02d04b1 0x54c3934977932e 0x25412b499b82ae 0x274e46a839c9383) (w 0x12b2390c7770e41 0x213413f49d9878e 0x1ba438386cb0c12 0x6cc0e281bf038e)) (q (w 0x3140178726909b 0x6b40d783ad0092 0x1dcc1e381b3010a 0xe2c4bf49e3909a) (w 0x273a4bfc3ab075a 0x6ec37486cb114a 0x12bc4f18707036e 0x6cc4268773078e))) (q (q (w 0x21c12c484d8eee 0x27e626f822093c7 0x2836040807b0e4d 0xb52507c21504a5) (w 0x1b2509c2d90196 0x28660c4818b0496 0x1a0413385850a81 0x14522f7c27d0bde)) (q (w 0x18b41d9839b0702 0xe0640586710cca 0x11a250dc20904a9 0xa2413b4a1d9166) (w 0x31c01381ee9443 0x4340aa81b09447 0xbfe14282fe944b 0xe3a063c0c703dd)))) (q (q (q (w 0xe3e236846b07fe 0x4344674a27869e 0x28a611b8a40919f 0x96a518c23b04ad) (w 0x6ba51bc1ed03d6 0x5644904a478226 0x29261ca85109243 0x218e280886309f1)) (q (w 0x1b1a525c10d0355 0xeaa526c6d3021a 0x6b2513c3af144e 0xdc42804a4f82b2) (w 0xa4e2ce829294a7 0x6c252ac24d0a21 0x11aa52bc1550192 0xb5a534c1470912))) (q (q (w 0xffc23545918b22 0x45a539ca2b07d2 0xfa253bc007001a 0xf7c50e4a7987fe) (w 0x285c50e4a7d863e 0x140250bc3150902 0x1ac253fc4fb071a 0x8e404c4a818772)) (q (w 0xf061dc83c09507 0x274e1dc89d30949 0x11aa542c0f50825 0x96223dc36d08f6) (w 0x3d44de4a87843a 0x1c3451a86609513 0xe7251ac70f0e2e 0x295416c4a8b8772))))))) (q (q (q (q (q (q (w 0x196252aca7f09f6 0x2a363f1800f0016 0x1e34007800b0e55 0x2a460ad82dc951f) (w 0x2a4e07f808f035d 0x94a54ac1551179 0x3c00581ed03d6 0x94c02d8a38952f)) (q (w 0x445474a3984ae 0x2a660ab82d8951f 0x2a5a54dca131471 0x2a6c16c4a978022) (w 0x3e40a981b09537 0x22404781f8953b 0x35e06b8572953f 0x2912550c22304a5))) (q (q (w 0xbcc46d4a45839e 0x26d404a83789547 0x25b42a84aa588da 0x168c1ca850e92db) (w 0x9242874aa78b4a 0x8cc28584fa9553 0x8bc4ae82d89557 0x2240418012955b)) (q (w 0x25b42a74aaf811e 0x25b60a98a4a8a9f 0x26d623689b506f1 0x44c525c08f0361) (w 0xf945528a249563 0x8dc0ad8ab103da 0xffc5284a258472 0x294618a831907fa)))) (q (q (q (w 0x55c0d6805d05b1 0x6b451182d6954b 0x2ace192876e9447 0x1402511caa51445) (w 0x157c4954aa58472 0x287e2168a1e9257 0x253e006894f1369 0x94255ac2130ead)) (q (w 0x2ae61098ab780fe 0xf261e483cb063d 0x11aa55dc0271291 0x192255ec377029e) (w 0x260203dc07b0102 0x1741224abf8e2a 0x88c0fd8aa104b2 0x2b0602081289543))) (q (q (w 0x22b620888ad0735 0x169a3a9c2f50ea5 0x18c0b04ac39166 0x152c17785a280c7) (w 0x2b1e0a88468958b 0x1c0a564c21504b1 0xdc41d547038862 0xf1c04383aa9597)) (q (w 0x1c242c2871e959b 0x1e5421886cc959f 0x1b2c2b486d295a3 0x1dfc21886ca95a7) (w 0x25404183ce95ab 0x10ac21886d495af 0x1b7c21687d695b3 0x10dc3694ad995b2))))) (q (q (q (q (w 0xd5c2764adb8f7a 0xc5418c83ce95bb 0x5540ac81ea95bf 0x2b6456d87c895c3) (w 0x1f4c21686da95b3 0x1b7421687d495b7 0x2b9602e825295c7 0x962023c359008d)) (q (w 0x89c12c4ae595ca 0x6d60da84fe844f 0x273227fc08911e1 0x8dc0634ae7864a) (w 0x11a2574c2d705b2 0x21443524aeb88de 0x2bb623f885c90a3 0x1da2577c837095d))) (q (q (w 0x3fc39347698882 0x131c3454af181f2 0x1c8e26387228d17 0xa4a25dc4c70975) (w 0xc44fc42938812 0x1ee042807a8813 0x1a5a042c10115e1 0x14742f746978022)) (q (w 0x27e607f8a448bdf 0x25fa516c42d1459 0xc7450b4405880a 0x253e0aa894e92ff) (w 0x1012396c3130e59 0x3451444058eba 0x1a560e38694942f 0x582514c78d151d)))) (q (q (q (w 0x2b32522c0070012 0x11f40664a8f86e2 0x24ce0388932959b 0x912578c371144d) (w 0x13dc0328af38492 0x94c5728af295eb 0x1eec19287f295e7 0x2be60a0823e95ef)) (q (w 0x2b9a57dc0650b59 0x17c12b4ae78772 0x2bfe08081aa95fb 0x28da273c63509cd) (w 0x2152085c10b0222 0x24c48f46358106 0x13ec53f851090ab 0x1fbc27287fa8a23))) (q (q (w 0x1fb427287f6923f 0x2c0e0088a369603 0x2c00780110cf9 0xdd42d64b058fce) (w 0xe5c0374b07800e 0x2c2e04380a29613 0x1a5a410c8210ae1 0x440f54b0d84d2)) (q (w 0x17f60f985fc961f 0x25060498941075d 0x129a588c0cf05ad 0x1dc256ec57f15ba) (w 0xd5c4464b1395aa 0x13942b8488d89da 0xcf6049833c962b 0x16da58bc2391535)))))) (q (q (q (q (q (w 0x11aa58cc137026a 0xddc5154b1b82a2 0xb641788b0c9457 0x153c2d14b1d85ba) (w 0x153c24d85508a9f 0x24ec335449b954e 0x2bae1e98aea963f 0x1c32590c15d1471)) (q (w 0xc9405a4b23864a 0x20d61b88834816b 0xb5a592c2610535 0x1944b94b2785de) (w 0x44c5264b2980c2 0x2c3424a4d881e 0x2cae3ef8011001e 0x7b2596c22f1425))) (q (q (w 0x94a597c0110016 0x12843ea4b318426 0x33c4da4b338b0e 0x16242c38790966b) (w 0x3d407286d2966f 0x4400587389673 0x2c0094b3b801e 0x95a59ec00f0022)) (q (w 0x2cfe0038029048a 0x1b3438480e70f0d 0x1b2c07387709683 0x1f3c59d4b439672) (w 0x2a360088a8c9677 0x22a25a2c0f50539 0x96c04c48a981ea 0x2d2642386b4968f)))) (q (q (q (w 0x14662b8851909a9 0xc125a5c0270355 0x7b25a6c2ab0376 0x1a0a5a7c0fd020e) (w 0x101c22e45f18be2 0x2d4e192839e96a3 0x96242fc1d110bd 0xacc52f4b558426)) (q (w 0x6b40a1886696af 0x2d6e11c875296b3 0x128a511ca230355 0xa042dc4b5d870e) (w 0x14441268a9a96bf 0x16143c34b6189f6 0x27be21a89ee96c7 0x290a403c083100d))) (q (q (w 0x50445e4a4382a2 0x1acc0438aca917b 0x2d961d883b90f56 0x1f1a5b3c3e712ad) (w 0x20c0d64b698b02 0x2db649d8a3096d7 0x23c25b7c5890f8d 0xdc40664b7180f2)) (q (w 0x2dd6049825896e7 0x219a4c8c1431321 0x24c5134b77811e 0x12ac24683c896f3) (w 0x22944e78b7b895e 0x2dfe35986f116fb 0x1ef25c0c1db0d65 0x6cc0df81b716fe))))) (q (q (q (q (w 0x2dfe0dd86d30f82 0x219a5c1c0830d65 0x96412b802d00c2 0x5040d34b85818a) (w 0x2e140d641a781f2 0x2e0e5c18b85835e 0x96214fc209053d 0x192c4fd4b8780e2)) (q (w 0xefc3964b89901a 0x2e362ab88b09717 0x2d325c7c1d50d65 0x1b4c5a182ab12a2) (w 0x3c42d549518ee2 0x2e4e1df89ce9723 0x242a5cac9cf0955 0x20742b88b9789ca))) (q (q (w 0x1f2445883050c06 0x1f2c2d089e10a6e 0x14525ccc51716c6 0x16f43e28b65172e) (w 0x22c418286050b16 0x2e525cbc5170f92 0x2e562c587c50a12 0x140c2ab8b970f7a)) (q (w 0xb7c3c387c11732 0x12245c78b630f96 0x1f125cccb630f96 0x2e762858b9b8b16) (w 0x14525cfc5171215 0x15c434685bd16ca 0x1ef42818b9f09ca 0x634455812e9743)))) (q (q (q (w 0xe5c22c8b3f044a 0x2e842878aa115e6 0x150c3e48b9d0e6a 0x151c3c385a70a6e) (w 0xe5e5b187cb0b4a 0x12c427283b11041 0x1f0428489cf173e 0x1f241cb8b9b0a06)) (q (w 0x1e1c2d385370a86 0x22c45b187cb0b4a 0x2d8c3e585a50a86 0x1f2c5c78b990912) (w 0x155c5cb439796c6 0x1f2c2d084b18a06 0x1e1c37882e316c6 0x2d945ae87c29043))) (q (q (w 0x1f142de886f096e 0x10d421986050c0e 0x224418282470b16 0x166c3e488b105f6) (w 0x1e6c29b85430a8e 0xb8c5b187cb0f7e 0x12de3de87870de2 0x16ac0ce804d02d9)) (q (w 0x3ac07885d90b9a 0x2d9425185390caa 0x1ccc3df879b0b62 0x2e6c13c813905c6) (w 0x2e243d5404d8ee2 0x25740388087033a 0x2084237804d05f6 0x4e43de81e1096e)))))))) (q (q (q (q (q (q (q (w 0xe5c3c3870f0de2 0x2e843e2416d9702 0x150c3e488b10b16 0x17362d285a70a6e) (w 0xb8c3de84b10b45 0x2d9425144b18de2 0x162c30387c510de 0x12c42a188b1060a)) (q (w 0xb8c2e6846f0f7a 0x5b45c084b18de2 0x1e1c1cb8b630f96 0xa42af822082db) (w 0x7ec123895d04a6 0x2084237804d05f6 0x1e1c37887bd096e 0x12de3e08b94809b))) (q (q (w 0x1e1c5b187cb0b42 0x25744a386008b9b 0x151c45882fb060a 0xb8c5b187cb0a86) (w 0x20863c386f10272 0x1f2c410847d0b99 0x1c3c1cb804d16c6 0x12dc2d3404d82da)) (q (w 0x5b402684b108fa 0x2d8c3e58787072e 0x2034164819a809b 0xc14300895102db) (w 0x1b4c155870f1686 0xb144c643978ee2 0x12de0cd84b18ba6 0x1dc41558397058e)))) (q (q (q (w 0x134369870f1686 0x18045a6404d8f0e 0xe5e09c81b5101a 0x129a2e6c391139d) (w 0x2dbc3c348219112 0x1c3c5bf804d1157 0x2a4c02f8866809b 0x7245348a9513b6)) (q (w 0x251e5b187cb009a 0x242c48d8ad91279 0x1f224a8c7c70aae 0x155c21187c3127a) (w 0x25440e684ab0abe 0xaac1828603103a 0x9843e389470da6 0x254602687710f0e))) (q (q (w 0x6ac0d680f910d1 0x24245bb825890d3 0x8242c587c5107a 0x2dbc3b887870532) (w 0xaac1828601111e 0x1e1c4a889470da6 0x2d624a8c04d0ee2 0x276a0d3c1a71526)) (q (w 0x25760d986b30106 0x219a4a8c04d12a2 0x69c43480890282 0x12aa0d3c1c91526) (w 0x1f12434c1cd12ee 0x2b64417858b16ca 0x15143e488690f7a 0x1e1c2d285370a86))))) (q (q (q (q (w 0xaac5b78b630f96 0x1343b889470da6 0x25743c3895105be 0x11341e44869809a) (w 0x1324a3c4ab095a 0x20b448d49239246 0x1ef42c587c516ca 0x74c35949518a2e)) (q (w 0x1342af87c312a2 0x1dc449186d30556 0x248e3c38b6f0f0e 0x248e4918b830099) (w 0x1ef24a8c5430b49 0x71435986d3128e 0x1f0449181b30382 0x1f2a434c8690de2))) (q (q (w 0x248e4348b6308fa 0x1acc04a81cf1709 0x181c43789fb0f56 0x22c434a83050da6) (w 0x162448c495d8f92 0x25763de81c512ba 0x21a45b184890f95 0x11bc4ae804c92ef)) (q (w 0x25dc37882e310d2 0x20b2026c9230f0e 0x3ac5c848698772 0x12bc248897c9247) (w 0x1343ac495d895a 0x25de2a285a4809b 0x129a4c6cb430e1d 0x173452d4aa18846)))) (q (q (q (w 0x173623e84ad0956 0x289a579c8810955 0x2cfe280893b00c2 0x10e62ee86450871) (w 0x1916147828b0b45 0x2d663e2858b0f0d 0x15c42ba83f50a81 0x1342b18b6e87eb)) (q (w 0x13941804b5d8f0e 0x2d8e46883c88603 0x1bc25b2c97d0955 0x76c4a34b7783b2) (w 0x1fdc2c187fe928f 0x2e0e15683049703 0x99a5c2c2ad0dd1 0x8dc10646e58dca))) (q (q (w 0x270e4e1829a841b 0x1a7616b869d05b9 0x4fe00285c9027d 0x1fea2e4c22f0131) (w 0x16041334b898b02 0xc1c1858416971f 0x2e5612c80989723 0x2e660388b978412)) (q (w 0x1b960f380b70dc9 0x2a1a5cdc2570131 0x229c4f84a878126 0x17f417548a781ea) (w 0x17f6046825685d7 0x2625cecb210131 0x16043fa4b9f9472 0x161c3fc4ba18b06)))))) (q (q (q (q (q (w 0x2e9654182d89747 0x2e9e0398075027d 0x8e416c82ff05b9 0x2ea611c8ab685ff) (w 0x27325d5ca8305b9 0xed61918429076a 0xa7a5d6c09304b5 0x95a14fc5d30b76)) (q (w 0x160432c4baf8126 0x2ece2c187d29763 0x1e022f9c5f30535 0x2e8c3fe4bb58b06) (w 0x2e265c487fe9747 0x2ede15580e912a5 0x15de49485770d95 0x103c5a180e90d89))) (q (q (w 0x2eee10882589773 0x4b2597c00f165d 0x2efe01f8bbd857a 0x1eda5e0c27d0dc9) (w 0xb525e1c7b50b0e 0x1f8c54648299052 0x1aaa5e2c587151b 0x2f2635f8bc7855a)) (q (w 0x299e03284f714cd 0x27aa5e5c5870fbd 0x37a4d0c9fb1342 0x4b205fc0bf081a) (w 0x11c430b440d808a 0x203c4df4bcd88e6 0x1314260856e979f 0x164e2c98890898b)))) (q (q (q (w 0x1a40c645978b2e 0x3c5868b2697a3 0x57c0ae8730961b 0x2f4e03581888e63) (w 0x2f425eac5890f6d 0xbdc0c54bd185f2 0xad42234bd781b2 0x2f6617186a2888f)) (q (w 0x1c6a5edc27b0dc9 0x7143514bdd8b0e 0x2f8607d864897bf 0x2f8e46988a30169) (w 0x2f96156842b0ae9 0x6225f3c32509b1 0xbb439a4be98eba 0x2e165c286fc97d7))) (q (q (w 0x2c12498c9310edd 0x4c25f6c721055a 0xbdc5144bef81b6 0x50c4ee42f985f2) (w 0x28a42c58b2a93bb 0x1e4c2c587f497e3 0x161c3e24bf3966e 0x1ed25fbc7c717eb)) (q (w 0x1e525fcc7850b16 0x1fda5fdc78f162a 0x1c225fec7950b16 0x1e425ffc7190b16) (w 0x160c3cb47918b0a 0x162c3bd4c018b16 0x160c38f4c038ed6 0x162438d4c058e32))))) (q (q (q (q (w 0x28a42c2874e980f 0x16242c287fc9813 0x1e5c2c087929817 0x71c3624c0d9816) (w 0x2f7438c4c0f837e 0x304621b879497bb 0x1b3259ec6b71679 0x30043c84c119822)) (q (w 0x2e8e5d08ba28f23 0x300660087910ff1 0x304e3c7858b0fd9 0x30563ca85850ffd) (w 0x62a60bc38d08d5 0x16043a74c1985be 0x3c0058b0e9837 0x29ac53c8a2a961f))) (q (q (w 0x7b42804c1d9746 0x30862c087ca983f 0xc641b684870651 0x2b6e56d87c4890f) (w 0x308e366842d0f0d 0x2c22527c077149d 0xa5405f424f849e 0x1e462c78790817f)) (q (w 0x2ee2526c1031499 0xbd417c4b09852e 0x26460e5899085f3 0x1d0a5dcc00d1839) (w 0x130427347438916 0x2df60ea8b7c89cf 0x1d0a5dccbb91819 0x17c53947438a8a)))) (q (q (q (w 0xffc18c8678983b 0x2cba1ffc9b507d2 0x15442d246798492 0x309e0068c1c984b) (w 0x1e12591cb230e2d 0x24e2614c78f064a 0x16243564c2b8642 0x1eda617c6bd185b)) (q (w 0x16243664c31907e 0x1b3261ac6dd1867 0x117261bc6db0b16 0x1e1a61cc4af1416) (w 0x2e443cd4c3b95a2 0x1f1421886da987b 0x310623e84ac987f 0xa92621c26f03dd))) (q (q (w 0x10ac3c44c45820a 0x10c436c47878f0e 0x33432c4c478f86 0x2c1e0468b069893) (w 0x11e25780470261 0x1e12021c0430145 0x10ac59d4bd597aa 0x1c2259dc735160a)) (q (w 0x16245464c07980e 0x16243c74a299452 0x1f52626c7ef1897 0x1e52627c7890b12) (w 0x314e3fd8c518b12 0x314c2158b6f0f0d 0x2b9c3c24b6f989e 0x2b9c3e94c558f12))))))) (q (q (q (q (q (q (w 0x2b9e62a858b0f6a 0x30fa3c3c7870f29 0x315661d8bfd0b16 0x1e2462bc58b0fa5) (w 0x316e57081ac98b3 0x144262ec0791461 0x2ee45d84c5f83da 0x29c0c080a29763)) (q (w 0x31860a9823e8303 0x8dc16e82a104a1 0x31960e386c698c7 0x6cc55781ad02ae) (w 0x6cc6078c61181e 0x2ee45d8887698c3 0xb7411c8ba298cf 0x264633826f02ba))) (q (q (w 0x31a60e386cc98cf 0x15a42b18c671819 0x40455781ae98cf 0x73c45f4c6b8366) (w 0x6cc45f8c6a98db 0x275e04189d6917f 0x31be16c82f31619 0x31820f1c08303c5)) (q (w 0x57c16e4c71917e 0x8d45864c73846e 0x220c18f4b0d98de 0x5145114c6f865e) (w 0xb5c13781ec98eb 0x2f2c3f14c7785b2 0x2f860808be09797 0x11ac1e9846f0c79)))) (q (q (q (w 0x754093463d88da 0x218e1b8886298f3 0x1b1c3248be10355 0x301c24489088d8f) (w 0x15a45ae4be1847e 0x1b0a63ec42b18f7 0x1b8a63fc1430202 0x31fc0d74c81829e)) (q (w 0x304a63fcc8100b6 0x18f41bb837315ce 0x40456c8c6316ba 0x2240d8885701c2) (w 0x2f32631c0990932 0xef61de8c818b72 0x2c32641cc8113f5 0x2c7c27d82110996))) (q (q (w 0x8445724b1f846e 0x24d458f8bcb161a 0x9c611b82dd04e2 0xc14140853f07e9) (w 0xdcc573453f8ae2 0x2b9624c863d06ee 0x16c2573c563180d 0x13142ba85ab0562)) (q (w 0x202c40e8803100a 0x200e272864b0c9a 0x11ac1bb837317f1 0x129425083b908de) (w 0x3cc0768802900b 0x31ec402804b15ca 0x200e2b187ee81e7 0x3cc402c78f0b12))))) (q (q (q (q (w 0x318c1388c7d15ce 0x28e2079c09918ce 0x9c604c8061001a 0x7540c340f381e6) (w 0x2c3613782dc95cb 0x7b416e4b1f8472 0x158c32c4bf983de 0x2fe4631c72b0b12)) (q (w 0x1b6c2c386dc97f3 0x255c237869518f7 0x28ca642c0fb0192 0x9bc64282a5054e) (w 0x2f2c59782110856 0xb7c179856317ee 0x2c7c63b82dd164e 0x158c5f94c8584de))) (q (q (w 0x16b40438c2e990f 0xc444ef4c8986e2 0xc461dc83250782 0x2f52645c5890f09) (w 0x322649a8c890622 0x2d742158c870ac6 0x200a642c4e5190a 0x201458f87ed0b0e)) (q (w 0x319c5fc8569190a 0x1cc2401c0f30132 0x8e4188850106e2 0x158c32c85870d0a) (w 0x13940f888670856 0xc46329856918c6 0x15a45f98c8916b9 0x201463e84e50ac6)))) (q (q (q (w 0x3cc401831102ba 0x6fc37140f38132 0x6fc3634311838a 0x46c18882f5041a) (w 0x8360d98c61117e 0x1c5a363c48908d1 0xbd463b4731837e 0x7140e386c29007)) (q (w 0x20160068c6b0286 0x318a45fc1bf0c91 0x319211fc23f0bc6 0x8fc402815518d6) (w 0x2b9a11fc1b318e2 0x836006820d037e 0x2fe440181bf17c1 0x83618881b3041a))) (q (q (w 0x58c0d981bf18fd 0x200c0a588be9007 0x303c188811b041a 0x26463380f3047e) (w 0x161c1bb87f681e7 0x342b187fb14e6 0x1afc62e8766841b 0x1fea106c20d17fa)) (q (w 0x2c7c3fb85870ac6 0x3cc106867d0ece 0x27ec46a8660847f 0x11bc1b083710f72) (w 0x314c1f3846908da 0x83433e823f17fa 0x15a407987f10f92 0x5740af867c841b)))))) (q (q (q (q (q (w 0x314a106c20d01e6 0x836079820d0ac6 0x1c7457c89910cf9 0x7140df86fd0d7e) (w 0x3ce079820d0366 0x2c7c11c81ef05b9 0x3ee07d82a4841b 0xde211fc2890ec5)) (q (w 0x1f2a3b1c8c7119a 0x161c3f6476796d2 0x7d45f848038fde 0x1614614480583ee) (w 0xa2c17d48c795ee 0x1a142c5872a91ab 0x2be62c287ba95cf 0x19ba5b4c1c70d41))) (q (q (w 0x6fc38a4be1838a 0x30a61e184a697f3 0x26ba630c21916e9 0x6ec3684c6382e2) (w 0xc4c284865098cb 0x31ae04a8a3698cf 0x28c241dc08d1075 0x57c5394c718112)) (q (w 0x1adc4444a73801a 0xdbc23346b7878e 0xc641c6832898ef 0xdbc0af846a98fb) (w 0xdcc024846a86df 0x31fe1f289568093 0x119a63bcc771375 0x2852642c9bb06ee)))) (q (q (q (w 0x29ca643c8370832 0x2c244c64c8986e6 0xefc3a18888931b 0x1d0e0ad8a22877f) (w 0x12cc41b83e31429 0xb72511c43b1132 0x40c4eb4c8d944a 0x324621886d0991f)) (q (w 0x317a649c1c10d45 0x29dc0d84c5f83ee 0x213e1f3884e992b 0x317a64bc8190d35) (w 0x7ec2044c5f83e2 0x15fa64cc259048a 0x7fc26684c9057e 0xe444f042bf840a))) (q (q (w 0xf0e1e189888993 0x267264dc0c301b9 0x324c350499d82ae 0x1b340e086ea9927) (w 0x1a8e0db86a2993b 0x1f4a64fc1d90d59 0x6ec36a4ca1837e 0x329665087189947)) (q (w 0x1b6a653c1bb0d85 0x3944084ca9838e 0x2da435a4cab969a 0x329e0db8ca696d3) (w 0x32b61e581db095d 0x1c42654cca90fa5 0x32be18886f3036e 0x4a244bc8970335))))) (q (q (q (q (w 0x1c32658c0d501fa 0x94c04c4cb38772 0x32de2208880996b 0x329c36281c10dc5) (w 0x32e62bb8304994f 0x1a5a65dc1b70dfd 0xb6416b826d045e 0x1d5e10e87568d2f)) (q (w 0x7b265ec2bd0261 0xb7c54d4cbf846e 0xe2c4654cc1860a 0x12ba1c5c099072a) (w 0x16c2661c3cb03a6 0x6fc38e4cc585ce 0x6fc3834cc78fae 0x232c04c4cc98ee6))) (q (q (w 0x333603f80329997 0x328e6078ca30e21 0x78e0d581e30361 0x2812667ca9b0131) (w 0x1a8c3524a058566 0xa740388a1a8d47 0x286e2ec85f9033e 0x26365a1898d0e0d)) (q (w 0x105a44fc89f082d 0x21c35e4cd1864a 0x33564eb809899a7 0x1e4a66bc1d90d79) (w 0x21c42524cd985ca 0x33761e586bc99b7 0xeac47d83730cb1 0x337e2a58aa691f7)))) (q (q (q (w 0x1eda670c1390339 0x72c0d54ce38772 0x2b40cd4ce5828a 0x1962056c0e3023a) (w 0x27744fc81ab0282 0x1f403b865881c7 0x1bec07186bc93bb 0x1c6c0e386dd038a)) (q (w 0x1962071c1b3037e 0x38c07c80ff1322 0x1c6c36e86fb0d7a 0x38e0df81c7038a) (w 0x339e07f80f90cb1 0x33a60c4875d0261 0x33ae094875d0151 0x3032050c17d0141))) (q (q (w 0x23bc094417d958e 0x55c30648ef8956 0x6cc52786bc8c1b 0x339c4eb876499db) (w 0x1bea676c6bd19da 0x1c6c0db8cef88fe 0x33b607187d519da 0x251a678c49d1745)) (q (w 0x33b407187d50fc6 0x3244ee4ced8d7a 0x33ce55d865893bb 0x33d62558cc30d51) (w 0x33b436e81c119dd 0x1b1a677c0e30faa 0xf241fe817d028e 0x1bec67a8cef095a)))))))))) (q (q (q (q (w 0x6ec0e0871b0d7a 0x38c3ea8ced0dba 0x26e2071c7e30366 0x1fec3e382df140a) (w 0x112c21d89af0dba 0x2472203c407089a 0x38c4dc844b81ca 0x198410e87ee940b)) (q (w 0x208c01a87c70066 0x17644698a050dba 0x195432580e10642 0x26425289e913be) (w 0x1f544e983b900e2 0xdc43db86bd080e 0x51c5f986590e36 0x2b1c0a583610266))) (q (q (w 0x38c3f1894b0d8e 0x5f418c83150846 0x8e43b2440787fa 0x1b2676c2d9140b) (w 0x72c35e4cef8396 0x6b263acc7519eb 0x5140e58ce513ba 0xbd40be86bd028b)) (q (w 0x33bc0c549dd98ea 0x10641f44c75831e 0x33be1eb8c750186 0x113e3f180c3089d) (w 0x1fec5ab83b919b5 0x20dc21e86dd0faa 0x336e21187e31046 0x274c67bc0710361)))) (q (q (q (w 0xfa4064897b0faa 0x1edc67782df19b6 0xd841b688410d8e 0x2fcc534814706e2) (w 0x38c3f189dd181a 0x2a124bdc4070846 0x1fbc2b3877d0d32 0x192c19285d91146)) (q (w 0xee425289df0caa 0x38c5f983710f6e 0xfa24e9c3610846 0xbd456381511622) (w 0x1c6c20389d313bb 0x274e3ea87c712f6 0x11940678a0505b9 0x5f46068ba307d2))) (q (q (w 0x67a0bec40713a6 0x196c4c149d38bb2 0x174c406881d0c02 0x335c2564a058566) (w 0x101c3f1884102fa 0x4cc20c846882fb 0x28ea588c0e30336 0x174c406881d0c02)) (q (w 0x28f63008a3c9477 0xacc51d844b1621 0x25ec38d842301c6 0x208c36e87fb081e) (w 0x5f43f18a5b071a 0x12f7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(12,8296332496021207130562548075782162),(15,846849518089030855946956030024),(17,62871522074282909435568268),(33,7674750851106739437708),(35,4564077006535383658608659358941318),(36,120960239394955),(38,117660227911766),(43,770203506942501000),(49,7490215850328657715346),(61,932325396946477086),(66,716156463526002742),(76,174),(80,547232367410423296172934414472),(86,708186330525489717430808944659),(90,465561775529117575319551556915063255744546),(94,534854176828936409132123234440),(95,134700644655253),(99,98416425255046),(102,14765605011),(104,64383048328715367900954771),(107,36574286124867380446691360),(113,16241279009),(121,1117019163707097185),(125,6789226075724599992467),(133,6752296548333794738314),(158,123615100291544634567647238),(159,163425615864559321056148537350),(162,73147797454944722530476146),(181,25942769225122153660684405521167855158816384720922),(182,15237276345301798739990),(190,599229477941053667576955093106),(192,7674696801314141225096),(194,121508719665298),(211,7895994680904189681750),(218,10551785325185745502233),(220,16926990841650492131713038),(241,67706302975003145121497238),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,220458792681506),(250,92918531571846),(251,95117554827398),(252,99515601338502),(259,194621209395299),(262,71031291808897980798419078),(263,161635054706694),(271,819750800968704134),(272,1035927981128999046),(275,128104850071694),(287,139102986346675),(288,1053944579064430763),(289,1053937981860438154),(290,1053944578930204810),(295,130302598029450),(306,4206308038458818846738),(307,11289920815357093109778),(312,1269899),(314,837769598330101906),(315,1089971177462849682),(319,6715331001493094449206),(321,4206335085348504633378),(329,134706416558269),(335,1292624905967648790),(347,3813882065300745560857892824355396323750723615),(351,1121522215793639576),(370,1441220604195176480),(373,37480390031619712922959900),(380,1139514620849135674),(383,76170997447705630625464474),(384,1693419988130259005),(392,86871888371745),(403,129207381516427),(404,1089992070465749194),(405,12027736546106405347334),(406,12027736550504451858438),(412,1040449725315760270),(414,1040445326933483655),(435,1486246156249423882),(437,1058459725644046478),(439,120960037904523),(448,1616849446132883526),(450,819742553758187574),(451,500916249595990120877827675837286534676546),(453,129207449002171),(455,1026935627563204762),(459,2213875031461811429401),(466,68916704750315353595338895),(474,3579060206902842753046),(478,247617327739660935304478736413),(479,76473524262212790373720271),(480,3984965147614729855008),(481,5132066194594009912819849079939276),(484,1026944424327389329),(491,1139539913106366621),(492,1522279351851835410),(505,1067478470241165512),(506,931043344219167655751412285492),(507,819751350120341558),(511,73148646126795141430788234),(514,1026942225639661710),(515,73148129631475724937412722),(516,109413622153383),(518,65289410679062857111486612),(540,2434136767347830231678982132613144),(542,1121521666105204940),(547,65288746528717261354746001),(549,513457638600810519),(551,599228571062208005620395843698),(555,116009685147786),(556,1117015867454570701),(570,936862535436583047),(571,307039356319737415769300418588),(573,129207717437594),(577,125359158263965),(579,9298249013467222294733),(587,1139536064882999453),(589,76473708765685620539818156),(590,1090000317541171405),(600,10588705850325903794198),(601,626472622208501129055070486728),(602,16242262243),(603,151046518514938761147261861910),(604,15705358563),(605,1859799),(606,136355885244595),(607,136355885326525),(609,1639378441399517260),(610,206716307021912),(612,9335174031209676808397),(627,4427691511731091570722),(630,128108541313192),(639,102816082550923),(642,55497419007051623021921723318199173186),(643,819742553087795254),(647,130307833036972),(648,1135036313881641130),(652,931039112868091513011654033446),(655,93696068076206599713513494),(658,1612380482799722594),(668,29319845686869884500394006),(671,62480206480009918516158323807469453344),(672,13724936101522781667380),(679,9335169527061367193780),(680,1117027414004367540),(681,927841585306673206),(682,64325322956818),(699,136351656902713),(710,1751968432419323962),(712,76473192009122789901680778),(713,37783396393906147305127968),(715,4612231005115496464416),(725,14351864145614343323654),(726,8486466158039661658246),(727,14499438098204019736582),(728,213311967100962),(729,34458075469069042502090770),(730,14942159955973048975366),(731,15089733908562725388294),(732,224856839192610),(733,3449143),(734,3481969),(735,3514655),(736,3547451),(737,1860017436120989718),(738,3514649),(739,3547417),(740,12550774955),(741,3416349),(742,76473708765682324487798937),(743,1058448728716075162),(747,2810177),(748,3547423),(749,216060746170402),(750,14499591248083033849922),(751,1783493629810917434),(752,222108060123170),(753,788217906391629963),(754,8301854575722989994038),(757,3186995),(759,1819518576525467666),(760,3055923),(761,1589801458478759958),(762,2028436574840568770642637335158790),(764,3547447),(765,13872496542762075086873),(766,113811198918795),(767,80273610948675),(772,932332544577454225),(773,3187015),(774,1058448728715944075),(775,1837536825339363386),(776,30226724537062932370325538),(777,3219795),(778,14942313105852063088706),(779,15052993570294320398402),(780,3219829),(781,3318087),(783,3187019),(785,1121521666105114777),(787,1089975025887764626),(789,3481935),(790,3514703),(792,3187027),(793,3252579),(794,1013406134097330321),(795,3318099),(797,9335169527061367455956),(798,61056435924611024069853206),(800,133604220297363),(802,139104060121269),(803,3579082729847909711904),(804,711649014735487006),(807,8486479672687237652682),(808,9335151509363786260680),(809,1035908187906162790),(811,2515308503280075497729613917339700),(812,1089951383434608754),(813,11807055738833969020960),(815,1508723469435748366),(816,12322888965331752706122),(817,3481959),(820,1540347076943732806),(821,1058448728514674830),(823,702641815480746012),(825,129207180632271),(826,102266796220470),(827,128655075287094),(828,1067478468093370536),(830,1116972981198831736),(834,1053922586415644778),(836,113810124980367),(837,2040035),(841,73148646153821141134328012),(842,544988887400284185),(843,73450656103665879947215002),(844,86446313061697219199238175),(845,1441184320109936669),(846,9298001285247925452954),(847,235299515334688),(849,86871888756769),(851,8633918497494601515146),(852,1026944424931295389),(859,123709286916303),(867,139102315061402),(882,282270278373146871828672757766),(897,4464634531228745654297),(898,102816485294234),(912,819754099772031030),(913,1859767),(915,819735405792378934),(917,837749804301860922),(918,1035945575999725773),(920,1035914782559707169),(922,963869287847886934),(924,1008886590141939808),(925,125903880405126),(927,1139544861848600780),(929,103366643679391),(931,1089992070465708237),(933,4464580488581496438809),(935,1135006073687965820),(937,139100771664029),(939,127005338247303),(941,1058449279075868826),(942,125359158403281),(943,87421443268750),(944,932356186829086859),(945,70729687633364822512582806),(947,138554707198038),(948,1026944424931434711),(963,9150593984536695742522),(968,15704998013),(1024,1504255607157899334),(1025,133056612319334),(1026,8633913994992606593158),(1027,8301877102517555536017),(1028,113813011112078),(1029,3383655),(1030,3383583),(1031,2629919),(1032,1445673074652561430),(1033,1117019166458323040),(1034,1117015865104793657),(1035,14564368538),(1036,3547457),(1037,2941215),(1038,3449209),(1039,3088705),(1040,8412728728488490205391),(1041,1026940026482163865),(1042,3088671),(1043,13892706439),(1044,8633923006042299809964),(1045,3088737),(1046,36573806509514864780902425),(1047,36574286124865180886564896),(1048,1585320401054597151),(1049,1693419988130259032),(1050,8671005660219488985288),(1051,1026944424662982860),(1052,2454456314850465775970684909076505),(1053,13892706443),(1054,1058442130840871051),(1055,129207381934287),(1056,1026940026280878283),(1057,8412692695292820635790),(1058,3984965138268276998214),(1059,1026937277300465809),(1060,9150301218122102784120),(1061,6715403060186577027126),(1062,932345188155047969),(1063,133605428027539),(1064,123155906691105),(1065,1094477525801844870),(1066,936862533691826311),(1067,968374535870169230),(1068,1396182408629731366),(1069,139104596893867),(1070,1026944424863858842),(1071,1013424278857834649),(1072,968361891486449817),(1073,8670987641971212140682),(1074,932341340871843994),(1075,963850593868234838),(1076,36573806509514315025088537),(1077,6715330995444975190070),(1078,55314591967526261657600136),(1079,3514721),(1080,2892097),(1081,86322065752122),(1082,1008927823102967904),(1083,1134987379708313724),(1084,6862904954082770862138),(1085,6715403060186576240673),(1086,9335079445721628926112),(1087,9335079445721024561305),(1088,1139536065151606984),(1089,139102114128026),(1090,127005875364010),(1091,1139536065151107226),(1092,1026944424327389391),(1093,7822338331537795268742),(1094,1049465170907709608),(1095,3383607),(1096,4464634531777025081376),(1097,2629943),(1098,1544765462205054998),(1099,16926990787607296603275286),(1100,16980418780),(1101,9335065930524431892640),(1102,3449175),(1103,1292580927314640918),(1104,26599578080272879938953242),(1105,3383639),(1106,123708816728209),(1107,26296202859679909463449626),(1108,10588822941716789379103),(1109,133055269781590),(1110,26599578134329822517215302),(1111,7637726759670443630735),(1112,1117010367546572857),(1113,139103523545288),(1114,9150593984536427307062),(1115,2892119),(1116,14315123807345938333762),(1117,16980418748),(1118,720663362091032723),(1119,5829828728713110102049),(1120,1053937981860438159),(1121,102815008735374),(1122,129205167055014),(1123,9298194954326089850951),(1124,842269348257251467),(1125,1062978718233223343),(1126,932341340804694166),(1127,118208238706835),(1128,1013428677710037149),(1129,3383631),(1130,851282596570955932),(1131,29319698112943135964528654),(1132,2744607),(1133,8929070911221921120426),(1134,2941271),(1135,247607957051790782301506453510),(1136,120960373612683),(1137,1040432130981970062),(1138,138548934582331),(1139,1035930179346415677),(1140,1089973374874959933),(1141,120960373203091),(1142,6899902034917492703286),(1143,557138306314228841378277933192),(1144,102816082411659),(1145,113812004266123),(1146,1117018616703426774),(1147,139103993348301),(1148,76473708738656327737770163),(1149,73148535419309650628165746),(1150,136351858475181),(1151,68916704763853643288092822),(1152,968387732895285383),(1153,65289669010057027776749704),(1154,1544801199621603384),(1155,1508759207657734176),(1156,133605428011155),(1157,7651246166),(1158,102816082665614),(1159,1139539913106481325),(1160,30225580694789332557447174),(1161,13872496542212319518776),(1162,13872496542762679066649),(1163,102816283836477),(1164,16711041110),(1165,8053997654),(1166,7651115062),(1167,1117025763930816617),(1168,1008893738108371040),(1169,117570471175457090184601610),(1170,11806758478171301412896),(1171,15200959387733858910240),(1172,136349642858551),(1173,614092012926716688527107997874),(1174,120960373448863),(1175,1288108110657085466),(1176,1117005969499996217),(1177,87421509361679),(1178,16242229475),(1179,129207784136843),(1180,129206509420686),(1181,129207784038539),(1182,1693419987257720888),(1183,139102985822317),(1184,113813010899079),(1185,1139547609687875765),(1186,3579060207452397428761),(1187,1026944424863801489),(1188,96217402032263),(1189,1139536064144818376),(1190,10551929453568162258958),(1191,1053955573241077907),(1192,1139547611231649980),(1193,2213861520664204410902),(1194,68916704763853643288092819),(1195,120960373448851),(1196,76472970774312289354465422),(1197,139104060407989),(1198,9187505493131415257245),(1199,968384981230633102),(1200,42013861877689270721986566),(1201,134705946730703),(1202,15906521293),(1203,1103514963975757970),(1204,67707557569797678966210712),(1205,8560329705973257461929),(1206,968376734960574611),(1207,13892837519),(1208,14764630043),(1209,133605092835482),(1210,3449191),(1211,1139544311153205436),(1212,1026942225639637192),(1213,5132063721131487797345231920250994),(1214,1121521666642092236),(1215,139102516641946),(1216,125359426871496),(1217,13872496542762007986201),(1218,1693488158186733624),(1219,12618009843415447429145),(1220,76473745623141674552754376),(1221,932356186829086879),(1222,963870386419859479),(1223,1049464071731683532),(1224,87421711687819),(1225,9150598488137598763160),(1226,1094477526070542490),(1227,123709823721632),(1228,139104060383445),(1229,6899902026121131114550),(1230,1013412731167056011),(1231,954875282531164297),(1232,3984965147614998290464),(1233,9335174027361922941128),(1234,139103993176218),(1235,1013412731167121555),(1236,129206576603334),(1237,123709152272538),(1238,12986944727638752886809),(1239,139104597319868),(1240,26599578134303431016529945),(1241,26599578134303431016529942),(1242,1053957775351300234),(1243,6973675491067398676618),(1244,10551929440923711389721),(1245,1053963273178300620),(1246,16926990841650492131688462),(1247,1441220603993653277),(1248,113811198918815),(1249,93698687838109396166205462),(1250,103366643826847),(1251,846779544618852499),(1252,3579082729849184927758),(1253,1544788004408262688),(1254,29319698144468883111936022),(1255,1026944424662892697),(1256,1292586425275514912),(1257,1950076232918024206),(1258,1026931779137937562),(1259,788217356233130129),(1260,1013430876330262673),(1261,87971601817742),(1262,76473487305666550717440157),(1263,29319698112943136233275424),(1264,1139547611231781084),(1265,113811198886033),(1266,16926990841650492131721238),(1267,1612355193965133894),(1268,29319698112917294823981078),(1269,1657384043480358991),(1270,8966176068551893532811),(1271,12987052816778052313120),(1272,10551929453568162258970),(1273,36574286156395326617550880),(1274,114363102478471),(1275,130307229155533),(1276,87421443252359),(1277,1585320401323024416),(1278,1094477525197996179),(1279,3984965147614125834310),(1280,4464575989931013570585),(1281,827042477460455760500823244872),(1282,86749762600709384632008729),(1283,36573991003987097997140038),(1284,3514711),(1285,123709354016928),(1286,7637771781922016583734),(1287,127005338452137),(1288,202324166148200),(1289,103366643761299),(1290,129207717478605),(1291,8929066404873044705419),(1292,544755278406032920444406988938),(1293,1072108970797892674968132771862),(1294,1139536064144801946),(1295,29319845718421472788291606),(1296,1103514961828012178),(1297,626472621950201671628279701704),(1298,968376735967305887),(1299,1026934528051200142),(1300,1089973376486047912),(1301,129206710657163),(1302,3579060207452397232153),(1303,11437373169657520209951),(1304,129204361478283),(1305,4464580488581496635424),(1306,38219645824550565137908278466860810270),(1307,788210208669253766),(1308,96218677207186),(1309,86749762600709384699314208),(1310,124528694463666546408882208),(1311,103674724075314193145200672),(1312,8929066404872709161106),(1313,1058466872604188829),(1314,837756402579759239),(1315,968361891486351495),(1316,138554371711148),(1317,788217356300238983),(1318,968361341193633816),(1319,87971601719435),(1320,1013427028308377744),(1321,129207784562858),(1322,9298217483319410770074),(1323,116009148244110),(1324,14764630091),(1325,9335169527061367455961),(1326,1950076232918056982),(1327,1441205211099496473),(1328,74054676273597726984421512),(1329,599234616539820268014175207570),(1330,103375628089503363965288518),(1331,130305953980587),(1332,139101778206877),(1333,129207381745803),(1334,76473524199153047258488986),(1335,55497418957532510145617503549334413330),(1336,12618099930801560543254),(1337,1089988771125354635),(1338,3579064710502537543712),(1339,963870386017198219),(1340,1089992620221554834),(1341,103366643826845),(1342,9335147001364501561498),(1343,129207784546474),(1344,113259362132049),(1345,15772115115),(1346,12617969311018801094687),(1347,127007485976711),(1348,26296202859679909463449614),(1349,1504255607157899278),(1350,1089970077414260850),(1351,1058469621383159953),(1352,102816283967647),(1353,788217906391621767),(1354,87971601784979),(1355,1026919682832433320),(1356,846779545692659851),(1357,103366643802282),(1358,842260551761551502),(1359,815247750492995727),(1360,123709823778905),(1361,76473487157030168680571050),(1362,1058470170803527855),(1363,1139544861848338604),(1364,130307833036971),(1365,1139539913509036205),(1366,842269349196808334),(1367,96217938935951),(1368,968370137823658119),(1369,7600878270131204579382),(1370,96218610016391),(1371,788223404419457159),(1372,788223404620783751),(1373,11745288327),(1374,129207381500043),(1375,1013431425616298014),(1376,65289410570967669760229521),(1377,1139540463399272636),(1378,1139547610761617589),(1379,120960373448861),(1380,127005338443918),(1381,129206576603278),(1382,139103322062995),(1383,138550948642846),(1384,9150422813659485626426),(1385,83568655515672),(1386,9150404799260976144438),(1387,7711657867097484288143),(1388,1117015867252736089),(1389,8634085150470546735193),(1390,616567892525631574062749122728),(1391,117112015798416),(1392,91819892498566),(1393,8929233021562488823895),(1394,56825306493165181198278796),(1395,1053944577185104006),(1396,6936818041062713122950),(1397,10335526995),(1398,1026944420837302426),(1399,8412728725739174199456),(1400,1058471270650429582),(1401,9335079445721628868768),(1402,130305752514731),(1403,9298194954321929101383),(1404,138552290164795),(1405,69521130766643865874161798),(1406,111612175663243),(1407,824246703410593945),(1408,1117021365884239977),(1409,564555066033151200969620537478),(1410,1116991675178483832),(1411,8671005660219421614219),(1412,711652309847171095),(1413,7674777876003038527624),(1414,842273747041992851),(1415,1026919682631073959),(1417,9150548930945954291766),(1418,1693419988130259000),(1419,129205234262191),(1420,123615100178952994481725446),(1421,120959836577949),(1422,68915671624569631903293594),(1423,8670811988390866796691),(1424,102816082641051),(1425,8486430102296889712670),(1426,11437499272096421175318),(1427,1139513522210095258),(1428,133605092581515),(1429,1053941280395296874),(1430,846779546028318867),(1431,1026919682631098536),(1432,96218677321863),(1433,106394401359084189374939168),(1434,8634004066435935133834),(1435,15704998003),(1436,963853886832238615),(1437,74961665921321318558793817),(1438,98967590600848),(1439,8670996659617236861067),(1440,7896044219949998620695),(1441,963870386016215063),(1442,11437373169657520111647),(1443,11409866894),(1444,8412724220490346520672),(1445,720663361889624199),(1446,1441184869798633497),(1447,968367938397724810),(1448,9150688561780017922200),(1449,12322888959833724805134),(1450,96218609991815),(1451,1441218407722090521),(1452,128657223270486),(1453,1139539910891790493),(1454,14362820694),(1455,1842036575736143906),(1456,9298217483319410811050),(1457,68917073725759464559321233),(1458,9187505493132220924064),(1459,133605428256915),(1460,123155504037921),(1461,788217906391629969),(1462,129207784300683),(1463,9150675054829426393177),(1464,102816082436235),(1465,129207381909651),(1466,113811198886023),(1467,8301998692009973039132),(1468,8412647653796840947847),(1469,8412728726285708402833),(1470,1026944420635943057),(1471,117653515804703),(1472,138555110015096),(1473,1441218405239021600),(1474,1116992773615460380),(1475,11745411087),(1476,138555110080632),(1477,1035951623716331725),(1478,1094492369409720377),(1479,11289970354952994185234),(1480,188022327369750),(1481,8412728726838752960665),(1482,1360014),(1483,1163303),(1484,319503),(1485,1392782),(1486,12550750363),(1487,11409776786),(1488,16242262141),(1489,16913416426),(1490,129205234262170),(1491,1602473784304346536324238242103311),(1492,8670811983992216232071),(1493,129205167079578),(1494,932341341542989959),(1495,113811198918791),(1496,9298249001916980838525),(1497,128657893859424),(1498,138550679789622),(1499,3210003715043029680153),(1500,138554707198091),(1501,100617059377294),(1502,75263602025642968384438408),(1503,75263602025642968384438417),(1504,289712426013869455805281026054),(1505,133056612122702),(1506,1089970077414260843),(1507,100065222795321),(1508,136351656837177),(1509,16242262245),(1510,123314123386407213708361757),(1511,1292601816290426909),(1512,76472675437228434505547921),(1513,66498483964537087903039633),(1514,133054732910670),(1515,76472675473257231524511897),(1516,85771571142715),(1517,282270278483854357868694290438),(1518,133056611729438),(1519,85771571437601),(1520,5756041752418271895585),(1521,68623707732133345900019043124610875426),(1522,13872496536165609562167),(1523,13208332681419566997542),(1524,564566249851307184059699069068),(1525,64684505060910222651138134),(1526,9150404814659709632569),(1527,65289853400915678606860424),(1528,1053944579467083944),(1529,16242262202),(1530,128657222688854),(1531,133056612188246),(1532,125904685375521),(1533,113648177664765879021682744),(1534,136355146842232),(1535,128655343992862),(1536,16913350842),(1537,128655344189494),(1538,138554169868318),(1539,133053390503966),(1540,1135009372759752872),(1541,16913416251),(1542,16913416378),(1543,86871619936289),(1544,9150422813660022513722),(1545,128658297012326),(1546,138555109621880),(1547,130306893521050),(1548,8117288054694580748349),(1549,1135006073687965811),(1550,73147908135406415270502539),(1551,8670987639219748421766),(1552,138552827338838),(1553,7896044216647773003834),(1554,76473708765677925569102004),(1555,8929188004810353401995),(1556,1013430876934627529),(1557,129206508961863),(1558,12483428467),(1559,16241868944),(1560,8929282598548227899470),(1561,102264782872600),(1562,133053390454808),(1563,128655343943704),(1564,74961702814824861019668632),(1565,9150548933144977547322),(1566,188030850195478),(1567,8634040080387332194393),(1568,139103322112160),(1569,842273747645841542),(1570,6789226075724599992455),(1571,8486466127797655748697),(1572,8929215034653381017714),(1573,126456320385126),(1574,133056343523430),(1575,133055940870240),(1576,136351925076083),(1577,136355683713144),(1578,9150639020532969963609),(1579,128657893621819),(1580,128657894359136),(1581,752189109372567686),(1582,129204361502859),(1583,1135036308512653446),(1584,113811735830663),(1585,9335151503311975456923),(1586,927825091356794911),(1587,9335151508814030446797),(1588,837753100084658209),(1589,7637740263871517638790),(1590,842260551761551505),(1591,76472970774313388866068634),(1592,129204361617547),(1593,102816284008587),(1594,4462635249165255846428144173219978),(1595,1053963273178300555),(1596,55616380669045303128760456),(1597,133056611680280),(1598,1090001416717254861),(1599,120960708993171),(1600,247617327739620402907832401949),(1601,58488060295680910137739480413260480541),(1602,990907380568522891),(1603,1058471271858905303),(1604,1089988771460898955),(1605,113262180851790),(1606,7932942222693705703578),(1607,968370137823649937),(1608,7600743172038122463310),(1609,85772108693537),(1610,64684246680382504472526987),(1611,1950091078002802717),(1612,579416089308092343225110610058),(1613,954879131560116373),(1614,837755302798901281),(1615,1013412181545558074),(1616,1053965465220816927),(1617,123155906756641),(1618,1053965468711075873),(1619,86871888822305),(1620,1053965468308422689),(1621,2213857004418918203417),(1622,1013428676904296593),(1623,123155906789409),(1624,65289927079803932852248712),(1625,927828391167139870),(1626,1392806),(1627,9335079445721964552407),(1628,11807033199947460083744),(1629,1134992876326101023),(1630,75263602025646816876462216),(1631,842269349062525062),(1632,11806758476523107713056),(1633,1013428676904345745),(1634,1747451635095060509),(1635,1117015863494377505),(1636,1008906382692761633),(1637,129758144315579),(1638,59848285179029953738506375),(1639,12617998506),(1640,12618036865013211848726),(1641,1089984921022357618),(1642,87421443293329),(1644,96722994631040267217993760),(1645,599228571172856895380459585568),(1646,1089994818909184114),(1647,9335174026259726770348),(1648,10551803340134145040398),(1649,1089984367172526161),(1650,842260552030011537),(1651,8928940288138948984946),(1652,37887237359087562859652910133361606792),(1653,4624936607492623158634518515122312),(1654,8929282580954498678898),(1656,1135040162105573581),(1657,8929012344633139740786),(1658,1089959631181291634),(1659,87421510402063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451723,get4 s2451723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c17a836d17e5 0x1f8c4bd843d071a 0x164c34a497b82fa 0x1fec67682df0566) (w 0x20dc21e86dd0faa 0x2e8c0a8836d1046 0x5f44bd87fd181a 0x5f621180e30fc6)) (q (w 0x5f423384190651 0xa1c227417d880e 0x164032818f05b6 0xdbc5638b1b07fa) (w 0x2e8c5f9814d05ea 0xc7a0bec17d157a 0x22cc23383db11ee 0x129c3ea42878fc6))) (q (q (w 0x38c4008cdb080f 0xd84459839b0762 0x24d4606828706da 0x32e220cc7e317e6) (w 0x15a42ad881913f2 0x106435e8a450c5e 0xc844748565067e 0x20fc3db8a1d01c6)) (q (w 0xf6c60688b317e6 0x1d9220cc7e3063e 0x1964015803104b2 0x20fc6428a1d0296) (w 0xf6c60688b317e6 0x1d92227c7e3063e 0x164e1cc89bb0cd6 0xac2c9844f0831)))) (q (q (q (w 0x10661cc833f0062 0x101e1d883b9080d 0x99a227c3b911ad 0x26a22c9c5410be2) (w 0x1d922f8c35506a2 0xee425248d784ae 0x2c46451841292f7 0x32160ae80c91369)) (q (w 0xa8611b82a104a5 0x9bc0f782a31759 0x149629282a49973 0x26d266bc4630751) (w 0x227c0d04cdb919a 0x33be09c88a699db 0xfa2125c24b0151 0x23644f84cf994ae))) (q (q (w 0x11a41b081330736 0x2c58148d988ce 0x8dc0f54b03801e 0x1c0468afa99f7) (w 0x15fa046c241048a 0x26340cd42418576 0x14d4391892a95f7 0x24ae23e86928e47)) (q (w 0x33f60e983c90959 0x33fe24981d90955 0x2bce0e98cc315e5 0x26ba661c66b0131) (w 0x4a2680c54b0516 0x7342554d0381be 0x15f41af4d058926 0x197e32f839c8afb))))) (q (q (q (q (w 0x119c50e83610266 0x105c52c83a09a0f 0x174c2ea889d0c56 0x1692684c94d01ea) (w 0x2f145954d0b9166 0x20c42168c7b057a 0x2fdc182860710de 0x6ec6554bc5854e)) (q (w 0x10c407384129957 0x26e60dd89b89a1b 0x2e32687cb2d0131 0xdc42364d118ac6) (w 0x27e44ce88669a27 0x1b4c3de870f134e 0x2d740e081c5036e 0x2d744038758933b))) (q (q (w 0x2f4a403c99d0de2 0x2dfc38744918922 0x2aec04c4807900e 0x2f4e03580a896ff) (w 0x26268ac3c90151 0x1b4c38781a7834e 0x201c3de81c7037e 0x201e359899d0de2)) (q (w 0x21b601c810510d9 0x1aca4cec15116b9 0x1d6268bc7ab13c6 0x9c0944d1980fe) (w 0xd405480a702ea 0x2fae1788bea9a37 0x13268ec7c116f9 0x26c5f44d1f82a2)))) (q (q (q (w 0x16c42f58b8e97d3 0x1804182827b05d6 0x26f408c880d0156 0xa9c0708027033e) (w 0x1ccc3df81310252 0x58c1618771100e 0xbae038870f009a 0x3540fa80790eb1)) (q (w 0x75401f82eb137b 0x144c25242eb9a32 0x203440e864b0aea 0x8e45fb45138ba6) (w 0x1f0c3ac855f141e 0x62a5c7c57509ca 0xc1425082df08de 0x1a44347881910de))) (q (q (w 0x3543e488b1171e 0x15403581f50c46 0x1ef40ea88070f82 0x108c68f804d1a3a) (w 0x2fa202ac2eb1a32 0x1f0402a80a9137a 0x346468f803f03aa 0x3540c4405585d6)) (q (w 0xcc090822a85d7 0x7d41ab834f0426 0x26f606d80d5063e 0x6c140851d0dc9) (w 0x20bc14d829d009e 0xc143e489e9033e 0x4a415382bd01c2 0x1e6c04c89bd0262)))))) (q (q (q (q (q (w 0xb0c3b888070f82 0x19542fc85d91032 0xa0602683b11062 0x22c406d8c190609) (w 0x1d741aa8623063e 0x20c432a88190502 0x27c1d8806700d6 0x75440387c1014e)) (q (w 0x347c01f8d1d0f7a 0x237a140c0550e1e 0xa7400d804f04f6 0x17642fc819f0536) (w 0x11bc25185390caa 0x237e18282df0316 0x6c02780b7027d 0x67c0cd829b053a))) (q (q (w 0x237c300880d111e 0xa9c07080a70762 0x1ccc3df81310252 0xb0c3b888070f36) (w 0x34743de81d502c6 0x1c3c68f804d007e 0x237e140842300aa 0x7d418f834f0065)) (q (w 0x88c04f806700d6 0x36c01f81d50242 0x1ac4c749bd81aa 0x464016809f0456) (w 0x7543e089bd025e 0xa042118055007e 0x29c46f80d501b6 0x69c01f81d500aa)))) (q (q (q (w 0x1f0434b8bf680ab 0x2fac3ad804d17d6 0x1d644ce804d00aa 0x37e20580de80ab) (w 0x69e18a83551a05 0xa0612188c11929 0x21fa205cb210b9d 0x56c443469783a2)) (q (w 0x11f44fd87bc910f 0x9da46fc80708de 0x11f43b3498f819e 0x26f62298cac933b) (w 0x16ca5c7c9471102 0x1a4440c830504f6 0x1f2427285550ae2 0x1ccc3df80b30aae))) (q (q (w 0x2a9a059c7c7100e 0x1f0a2d9c4e5130a 0xb0c14c829d0166 0x261611c8cc08167) (w 0x330448d822f0b65 0x16ce4c2830505be 0x26143e285830f96 0x2cc44786010d0e)) (q (w 0x157c68887c3100e 0x1343ac87710f8e 0x14241b688ca8167 0x306634584fa97d7) (w 0x13464ac23904ad 0xec44ce84a6995b 0x1c4545839d0f7a 0x1a2c2808361195a))))) (q (q (q (q (w 0x2fdc11c8beb0c46 0x22c428b87590f82 0x234c3b882ab0da6 0x1a2c529499d809a) (w 0x1eac02687590472 0x145c5fb88b1133a 0x2ca3b3c5170ece 0x24c656499d9842)) (q (w 0x33418a88671312 0x32243ac87c10652 0x2fda433c04d0e8e 0x219e28b886706e2) (w 0x16e433685870985 0x129421c834d13d6 0x11cc43387ab0772 0x1ccc3df846f08e2))) (q (q (w 0xaa415688070f36 0x192c4ce858f0ce2 0x1dc415580b30ece 0x2b2c5fa434d9162) (w 0x1eac1d886b3010e 0x1ef41a689fb0946 0x1d9c3258759100e 0x1aca1a6c6f10166)) (q (w 0x26743e0834d171e 0xd363b882ab0da6 0x1b4c1a680550d65 0x2fda02ac7710556) (w 0x1544038601130a 0x1343ac80b30a2e 0x8e412e840a869b 0xd344478bf70532)))) (q (q (q (w 0x145c02687590ee2 0x2eb202ac0550166 0x80466f40b3843a 0x102e3e08b8e869b) (w 0x8243ac808304b1 0x270c0da443980aa 0x1dc421c870f131a 0x102e20586d3009a)) (q (w 0x16ca180c5370601 0x1f2c2af87c3171a 0x1a1c2c1858717ee 0x1343ac88070c02) (w 0x2ddc256443989de 0x1f2c447880d0816 0xc1416f84390b06 0xec43de88070d66))) (q (q (w 0x169c281851513d6 0x1acc4f187ab11be 0xb7c3ac80550412 0x160c3e58807060a) (w 0x14dc2b8868d0b7a 0x278c3d588df0b4a 0x201c18282df0d66 0x160c3e580550412)) (q (w 0x2fdc2af87c309ca 0x1ef2205c75909de 0x1cfc28189f713d6 0x1cb221cc8df0b42) (w 0x11c62d0873f0722 0x14dc21184391a2d 0x20742de85710aea 0x82420586030c0a))))))) (q (q (q (q (q (q (w 0x13942c187cb00aa 0x13bc5fb855f0f86 0x207429f440b8eb2 0x102c32a864d1032) (w 0x201c39987bf09ca 0x157c3e185870b06 0x305a205c4ef17ee 0x25444f0873f059e)) (q (w 0x102c48d44398a86 0x13bc5fb8b8d0b0e 0x102c46287c48817 0x1343ac80550412) (w 0x156322854e809b 0x25fa205c4df075d 0x290a261c2f502a2 0xd401944df8906))) (q (q (w 0x67c0788b188a7f 0xbcc54b40f1833a 0x12aa2a1cac305de 0x213435545b39302) (w 0x2a6c3a846458942 0x14dc55385a30492 0x1394326881d0ade 0x127c32285528adf)) (q (w 0x10a430b456f8ade 0x24f43bc4425884a 0x146c53246458efe 0x19b631c841107e2) (w 0xece1db83b30c2d 0x157c3be85870ef5 0x173c01680c6876f 0x285c393468d8cd6)))) (q (q (q (w 0x1ace2b08113021a 0x1b4e39184bf1259 0x161c3be46f18aae 0x31c39380c90de2) (w 0x1a343bd86b315d2 0x266c466809511e2 0x1cb655d88cc8de3 0x24e2399c09504b1)) (q (w 0x300c04a87330062 0x3262018c72d02b6 0xeb41d589c100ca 0x1841c7472d812a) (w 0xd3c4e083a31932 0x1bc439680950eee 0xedc110438f8062 0x194122825903f6))) (q (q (w 0x1bc404a838f075e 0x91604a82570062 0x270411d81550e4d 0x1ddc5788031048a) (w 0x1792018c245012a 0x1944af424582aa 0x6c40e8825714ee 0x9143938159035a)) (q (w 0x18d435542459576 0xffa122c3f7048a 0x230c50b868d190a 0x16243b5438f82b6) (w 0x1aac041838f0747 0xe3e20785170062 0x21ac3938c5b1079 0x291a1dbca951526))))) (q (q (q (q (w 0x16241c243f7811e 0xe3c02681130362 0x1acc4254385811e 0xe142c4876b1336) (w 0x154a1c2c38f009a 0xe3e12287730062 0x23b4070887b1399 0x22d43b9838f02b6)) (q (w 0xc9412285610aae 0x1dbc3be855f0ef2 0x17961c2891d0062 0xedc37481c30d95) (w 0x2d4c0d9807113b6 0x17943b98c03139a 0x22d420a863f0c56 0xc9412285610aae))) (q (q (w 0x1dbc3be855f0ef2 0xee41c2891d0062 0x9143b980310ede 0x1ba464b86548063) (w 0x6cc0e584a50aee 0x1dcc04189d7035e 0x1df42b08557116a 0x17943b58245070a)) (q (w 0xc61c7803101c2 0x104418783d514dd 0x162c46988a317c6 0x70e19284a50c96) (w 0x288a018c0310d55 0x18c23442458882 0xa8c16e406388ce 0xe1640883048547)))) (q (q (q (w 0x1e521c7c1b70df1 0x6dc37e43b7855a 0x1c6c071894c87ab 0x12fc23445e58efa) (w 0x14a429384bf85ae 0x2ebc0f745298aae 0x1382346cafd06f2 0x224c17244e1866e)) (q (w 0xfb41ec42e5964a 0x3032359c415082e 0x27ec3ea46f188fa 0xac06681f48e5b) (w 0x26a456583710092 0x28c02081de8057 0x1224459806f014a 0x12c4655473388fa))) (q (q (w 0x1d661b88b3e8963 0x30923b3c0c5138d 0x4bc0948177051a 0x1dc6083803b0ab6) (w 0x246a225c40f0895 0x1eae07189e9086e 0xec41dc89a90f6d 0x1dc436e844b0f56)) (q (w 0x103c1ed831f066a 0x1f5409985090fc6 0x2fca225c17d0956 0x120c18f89a513ba) (w 0x137c67147ab8fc6 0x1efe3f18c0d1746 0x4a422b8ba90ec9 0x2e8c35e81d5006a)))))) (q (q (q (q (q (w 0x272c20947c1981a 0x1b7457180e70f97 0x12641e987c11023 0xe7449984128f83) (w 0x129432588d31146 0x51450c81c915c6 0x12643df87c10e36 0x5f45dc87c701c6)) (q (w 0x137c3db83d306c2 0xc7c1f08bb10806 0x2b1c5d189d506da 0x1ff43f18483181a) (w 0x1af40ec885c828b 0x1f8c24181450faa 0x1af226fc7ab028b 0xbdc51487651572))) (q (q (w 0x169426183d709ee 0x1eae20084c38b42 0xbd42d48aa90ea5 0xf8432c87ab17e6) (w 0x125c200831913aa 0x100c0c747ab8fc6 0xddc02c8bf305ea 0x125c26f89d50f56)) (q (w 0x11a202cc7e3028a 0x16602c87e3092e 0x26ca0a2c4891635 0x137e3e38b6f01ea) (w 0x259c2b289350a01 0x2fcc2448467019a 0x159c26f877c8f57 0x112c28089350ab2)))) (q (q (q (w 0x1eac2d281710956 0x5f40718bf309fa 0x11ac0998a690e36 0x119c1e980cd0cb2) (w 0x12ac26f47ab8912 0x16942b381710efa 0x12240be80e30ab2 0x26c436e44df8266)) (q (w 0x1f1c2b58b6f10da 0x1b7401c8cbc8f7f 0x1efc2ae877d1956 0xbdc0b886790956) (w 0x1f8c2d285a105be 0x1eac099817d01c6 0x259c26f83e90806 0x1c6c32c846707a6))) (q (q (w 0x122423580cd14d2 0xbde45783ae8073 0x297226fc03b0259 0x145436e867b01ca) (w 0xbdc3db840709be 0x16942a8891f051e 0x5bc20f855b123a 0xcd4281844b02e2)) (q (w 0x38c49a828709f2 0x4cc534871b02fa 0x103c066865908d6 0x119c01c83db07ae) (w 0x15945f987ab0912 0x12c40cd40398072 0x10620b7c0e5055e 0x1b740838421066a))))) (q (q (q (q (w 0x159448d891d02de 0x4cc0a384650e36 0x103c244817d01c6 0xe7403888d682df) (w 0x247c28a867111a6 0x18ec28184f7080e 0x12240be85650ab6 0x2fcc1b887b706c2)) (q (w 0x1e4c0b786c707b6 0xe41b887b706da 0xf94363416f97e6 0x5be0b786590296) (w 0xfa40648cf50355 0xbde3638059062a 0x204420cc1d51581 0x1af40718cff0faa))) (q (q (w 0xf4c3e3848902fa 0xc541f480c30192 0xbdc38d86c700b2 0x12240be840702de) (w 0x2fcc01c83710f6e 0xbde244840680b3 0x1fbc3be832511b1 0x107e07185590aba)) (q (w 0x96c3f7821b0ef9 0x27a427b832501ea 0x107c5b7863b13be 0x1af43b28cff0faa) (w 0x38c17b865f00e2 0x1edc1b0848902fa 0xc543e38bf306e2 0x1d945aa8a2884b7)))) (q (q (q (w 0x341c26180710a9a 0xf5c1b887b701c6 0xdb424487e3063e 0x196412d840717e6) (w 0x51c0a584650e36 0x1edc0b780590266 0x2fcc0be803906e2 0x76450540398912)) (q (w 0x1641dc8c4e80b3 0x1e3418f8c2f0762 0x23dc25d832880b3 0x16920b7c31906da) (w 0x1e144b1802b05f2 0x5bc18f83b100b2 0xae244878d17e6 0xf440408037013d))) (q (q (w 0x5ec17c89f50956 0x11ac2d2887302e2 0xc7c1b889630ce6 0x166244878d02de) (w 0x6ec040ca051371 0x51c4558c53180e 0x20dc4be8c350266 0x764468894710ba)) (q (w 0x5bc18f83cd15be 0x2fcc02c84890f1a 0x3044159882e82fb 0x13dc5cf425b986a) (w 0xff40a5c14b1296 0x5bc18f8999102e 0xbde244878d17e6 0x84c12c807f185d)))))))) (q (q (q (q (q (q (q (w 0x2621e6c8730132 0x13dc50c872b1572 0x1b1c235840307c2 0x2fcc17c8489079a) (w 0x30ba1e6c0390b12 0x6fc6838071014a 0x11a40a3817b180e 0x1e141e685a10802)) (q (w 0x5bc18f802b00b2 0x129c627878d17e6 0xe42c4817d05ee 0x2cc404c402b8912) (w 0xf842d0872b09ee 0x5c4363846b0802 0x5bc18f82f90056 0x16245f984890f1a))) (q (q (w 0x10040a5402b8072 0xac2d285a712fe 0x12245f9816f063e 0xae01c85890f1a) (w 0x30d202cc1291869 0x1574098876b1956 0x168431d857b0af2 0x5dc0b8803d180e)) (q (w 0xc540998873028e 0xbe416f84890056 0x1daa01ec0390b12 0x156c1f4414b9956) (w 0x5ee18a800902df 0x1dac1aa8cab00b1 0x197c0388bbb0302 0x30c50c899f0772)))) (q (q (q (w 0x2640bd81f50192 0xb7c18a83130c76 0x1e141b086c705f2 0x2fcc01e846b06e2) (w 0xac4cb8c4f037e 0x16601c85890912 0x1daa0a5cbbb0295 0x606655817d8aba)) (q (w 0x30d402286231779 0x5ec0fa80c90302 0x1e3402c817f0c76 0xb7c01583150626) (w 0x122401e86c705f2 0x4b202cc0390b12 0x156c1f480c90186 0xc4c0228623057a))) (q (q (w 0x2e9c0cf417b862a 0x18044a9880d04c6 0x16245a680e50556 0x5ec61a817d0376) (w 0x1ca43c1878d0c76 0x20c20bfc3150b12 0x30d46088b5710e2 0x5fc02c418198a6)) (q (w 0xbe416f802b02c6 0x11ac1b887850d8e 0x16245f98489007a 0x5ec31d40598072) (w 0x5ba0bfc3150f1a 0x2a044a2416f862a 0x1dac0e58c4f064a 0x15740d58d050f1e))))) (q (q (q (q (w 0x32445585790ab2 0x168431d816f07ca 0x11ac1b88785062a 0x301c0bf8c3517e6) (w 0xbe401e86c700b2 0x122401c85890056 0x1660a38c74807b 0x1e140ea83b904b5)) (q (w 0x63c0c5837100da 0x6fc6298bf308d6 0x1e12036c059180e 0x96c629416f8772) (w 0x122401e85a682ff 0x30bc0708c78807b 0x41c096418b93d2 0x62a0c7c42316de))) (q (q (w 0xdc44fa418b8076 0xec41dc878504b7 0x21cc01d818f0316 0x12640df806d0266) (w 0xc4c02c8c0717e6 0x63e0eb89968317 0xf5c0c7818b189d 0xe42c48bf30912)) (q (w 0xa3c01e859b0a6e 0xac18a8551052a 0x98e1b888088317 0xee40ce878500e2) (w 0x4cc159817f0a26 0x30446298bf300da 0x1646038c35037a 0x14dc01c85890626)))) (q (q (q (w 0xf42cd8551052a 0xac5f9831507ae 0x30ba036c18b0912 0x5fe627899703b2) (w 0x1b6244802b00da 0x62e2448c9f132d 0x28b419285590f1d 0xca217bc55b1156)) (q (w 0xd5618a83710ab6 0x30d42c483b905ed 0x62c62783550f0a 0x2fcc015806d0912) (w 0x1b1a17bc0390b12 0x301c0a380591936 0xc541eb831305ee 0x166c2448bf30056))) (q (q (w 0x166036854b007a 0x301c19281bf11b1 0x51c3c7876b1156 0x11a42ac855d0ab6) (w 0x1e141dc805902f6 0x28a40c58c4f06aa 0xf5c3c6806d0a96 0x16245f984890056)) (q (w 0x12242d240598072 0x208c3b8406d80b2 0x139a0c5c3150626 0x27ac18282ad0552) (w 0x16f431586010cc2 0xdc42ea880d0f0a 0x22ac19489f106c2 0x5c4436876b0316)))))) (q (q (q (q (q (w 0x2fcc099887302ee 0xd0c18a87290f1a 0x313c0df82f905be 0x1e3a0bbc489031e) (w 0x138c272832112d6 0x62e1dc83c113be 0x2dbc1f28b310e55 0x314c3c280990316)) (q (w 0xd841b884f709ea 0x5dc363846b02f6 0xbe40c78c4f037e 0xac3c6848900da) (w 0x16245f9803d0a06 0xe0c23b406d8072 0x304434a81811226 0x20742c487830f16))) (q (q (w 0x314c15983050c06 0x156c0bf8c350376 0x52a0bbc34302c6 0x1ca43c18071174e) (w 0x314c5a6817c8297 0x67c4068a050c02 0x2ae40fa80ab0296 0x13dc3c28c2f0132)) (q (w 0x22ac1948b4106e2 0xb7c17c81bb02ee 0xc54244858f02c6 0x16245f9803d0056) (w 0x1b461a81930072 0xae02c84890b4a 0x26412b8083185d 0xac6038a6909ee)))) (q (q (q (w 0x284a015cbf3007a 0x2542f240398b3e 0x124c0eb84ac807b 0x1b60388c9480b3) (w 0x2daa0a5c0ab0b6d 0x6ec0dc417782b6 0xd6c4bc417d8556 0x61a0bfc1270256)) (q (w 0x114c25941818292 0x8f454c418b889a 0x147429187028373 0x2860b980a085ef) (w 0x5ce07282ab0539 0xbe626684cb0b51 0xd5633386910a31 0xf3607a889f1299))) (q (q (w 0xf4637085810db9 0x1aa445281d916c9 0x10060a68b1c87af 0x1f3a20fcc1d04a1) (w 0x2a0435a444b97f2 0x12c611c84fa88cb 0x130e3c785850fe5 0x10b4273c0e90829)) (q (w 0x2c1c11d88e289eb 0x144e04a81150216 0x1c3228cc2190131 0x8dc04c454d98ca) (w 0x1c6457f86da8b6f 0x19ee0d981b70382 0xae615c862309bd 0x11f44be8c291255))))) (q (q (q (q (w 0x12143a344df863e 0x6d651d81b48e33 0x32323b8c2d11641 0x28ec4f8478d82b6) (w 0x1efe11f82768f57 0x1eaa3e0c2011545 0x2cca3d5c2ad0856 0x1794215880d0c96)) (q (w 0x1f523f9c7d501c6 0x11bc23e8b330856 0x205e0af86589023 0x2f0a425c42b1065) (w 0xec41dc807f075a 0x20b6071882d0d7a 0x2884554859b05a9 0xc54189873f0c76))) (q (q (w 0x2aa43e0850e8b37 0x20b6157882c909b 0x1542a78a610b45 0x84c66681e080ab) (w 0xbcc0c28a8d0252 0x208c083805505de 0x1f5441686dd0076 0x246c2cd847d0912)) (q (w 0x64c0048bcb1232 0x2fcc1898099109a 0xa5c02683351746 0x4cc29c41859216) (w 0x1c1cc83b907fe 0x2f142bf482d8012 0xb5c55682df0526 0xebc1d8835708c6)))) (q (q (q (w 0x24c19983ad1086 0x38c237882d1786 0xc5426f87d501ea 0x9dc5e58185081e) (w 0xc4c04c884d158a 0xa5c0048ba317e6 0x24c168825690cf 0x219c34985a708d2)) (q (w 0xc4c14b8099109a 0x103c1f48ba317e6 0x219e18a8009030a 0x1c441688fb1785) (w 0x13843f987d506ae 0x15ac237847d043a 0x3d443387fb0b36 0xa5c04c8185081e))) (q (q (w 0x1fd45f98ba3096a 0x6160c9800901c6 0x277c40184f313cd 0xec0198321066e) (w 0x67436e821900e2 0x4cc07080e70132 0x2f0c1ff83b9105a 0x10ac2378009000e)) (q (w 0x19542ec847d0faa 0x2fdc408864b1016 0x6143be855d0ff6 0xce5d187f501c6) (w 0xcc19bcc610131 0x1a4a019c1850efa 0xc541898033066e 0x1df42b481850efa))))))) (q (q (q (q (q (q (w 0x15a41ff4033830a 0x1c08881b10122 0x9da048c15b0012 0x1c2c882430402) (w 0x22244b441858012 0xffc67388550d8e 0x28940d881ad19f2 0x2445208185011e)) (q (w 0xc54019871b02b6 0x1c5f98bcb1746 0x259c2d040338012 0xcc4598009143a) (w 0x169a048cba31796 0x2034300830505be 0x4cc0ad8bdd13e2 0x21343fd82ad0122))) (q (q (w 0xcc45980e31312 0x2fdc3be8ba31796 0x22cc31d409197e6 0x6165d18bcb0066) (w 0xbcc1688ab91519 0x2b14270c5a7096b 0x31f41ff86bd030a 0x2fcc04883190e8e)) (q (w 0xcc4598009000e 0x24604c8ba31796 0x2884593855b0aa1 0xe342d080090632) (w 0x2f2c01988b308d6 0x6165f980911746 0x66c0ce80eb0be9 0x14dc2b886910bb2)))) (q (q (q (w 0xab42b285a5123e 0x9e417789430ff6 0x38c3f087a50e8a 0x2f2c01988b3002a) (w 0x4cc048877d1746 0x2f0c5f9815b17ba 0x169425a86bc81d7 0x2f2c01988b30aa2)) (q (w 0x2fcc18c80991746 0x2442ad818501d6 0xcec1b483ae81d7 0x26404880eb0126) (w 0x24c5aa854281d7 0xc7c42683db1376 0x2fcc048809901d6 0x2e8c5e580331166))) (q (q (w 0x242075cc610123 0x256c27040918ad2 0x2441ff8c7d0d7a 0xcc4598009000e) (w 0x3ac5f98ba31796 0xf6c4b3873e8123 0x22cc004831f1376 0x3ac5d18bcb0066)) (q (w 0x205a019c0990122 0xbcc546409182ba 0x159c2ae80f281d7 0x11aa0c2c47d0faa) (w 0xb740c2836f0d1a 0x2e8c0068a17046e 0x2fcc04c80330122 0x2b8c5df86bc830b))))) (q (q (q (q (w 0x101c2538325115a 0xe242ac85791006 0x3241e98bc306f2 0x2fdc23583610186) (w 0xb5c1798a8d18fe 0x33c59383e10aa2 0x2e8c0c2865908d2 0x101e5f980330122)) (q (w 0x31ec4c385d71699 0x137c5ee817b0faa 0x101c44188cd063e 0x2f2c2a8855d0efa) (w 0x2fdc06483e107a6 0x2c9c54682df18fe 0x11a406782d705e6 0x24404c81850cb2))) (q (q (w 0x101e5f98ba30066 0x101c39f8c7d0b41 0x19645f98c7f1746 0x200a203c033030a) (w 0x6421244b5864a 0xe6c208841706c6 0xc9432588d31146 0x16b21b1c3b913f6)) (q (w 0x117c1b18bc319a6 0x1f843d2874507a6 0x2ac04c80e30fea 0x11bc01981850cb2) (w 0x2fdc5d1847d0faa 0x10a1b1c803080e 0x1bc35e8087078a 0xb5c59382f3151a)))) (q (q (q (w 0x21c48687328087 0x2b8c1d886bd18da 0x1fd45e58b330946 0x11bc32c809901c6) (w 0x2e8c23e87d5090a 0xd8c4da840717ee 0x2fcc0198091030a 0x2a3420686dc89c3)) (q (w 0x2ab420282a70556 0x17945ee8071145e 0x9ac06087630efa 0x10c12e80c704de) (w 0x138432a85d90bf2 0x2441b189b508da 0x121401981850cb2 0x2e8c2448bcb1166))) (q (q (w 0x2fcc04c840717ee 0xc1416f85a28087 0x195406b88190a6e 0x1fec408842b055a) (w 0x159c2ac877d109a 0x38c3fa8bf70086 0x1f54242846f17e6 0x10e2038ba308fa)) (q (w 0x10dc2ba882b1665 0x247463d8929123e 0xcbc4aa89191236 0x103c1f28565136a) (w 0x22cc23e87d50086 0x2e8c203846f090a 0x24407187f51796 0xcc0c2865917e6)))))) (q (q (q (q (q (w 0x169c63e84de8067 0x10e4d7854908fa 0x61618a85491a15 0x12821b1c46f13f5) (w 0x10ac4bd44078856 0x138621584a489bf 0x2f72279c8a314e1 0x1be433d81b702b6)) (q (w 0xcc2c38ba305ea 0xf6c50e454397e6 0x1a543e94579862a 0x3ea2c8c46f08fa) (w 0x32e41ff40fb84de 0x41415282cf059a 0x84415a80fb03ea 0x8dc0af841e8b37))) (q (q (w 0x84415a80fb0b36 0x161c1798b2b0132 0x2fcc5d182ef0066 0x12d45e140fb8ad2) (w 0x2f740ad88cd0ace 0x10442098d0d01c2 0xc1428d86011146 0x31ec61f82b31122)) (q (w 0x150c2b48bf701f6 0x15743fb8bf305be 0x3ee04c80330b0e 0x129c3da87470785) (w 0x1564401421188fa 0x108c56d8211064a 0xbdc20984170fee 0x2fdc5db80e90a46)))) (q (q (q (w 0x1804451811b1796 0x3ec3bd82ab060a 0x161c17a86f90382 0x2fcc5d182df0066) (w 0x83a1e1c55b0423 0x14742f3857109ca 0x4d44a9801b0b5e 0x32ac072819f026e)) (q (w 0x9dc3c68bdd02e6 0xf0c3fb859118fe 0xbbc3d187410422 0x2074300888f101a) (w 0x1dec15583050c06 0xbd437c81c101f6 0x2e8c16f80330b0e 0x191a0b9c09917e6))) (q (q (w 0x11bc23e87d3038a 0x2fcc17a86f905be 0x84601985871746 0x254c07089d70d75) (w 0x1b6c16f88910a3a 0x1dec156809902e6 0xf0e019858701f6 0x6cc0e285cd0fa5)) (q (w 0x16844fb850e883f 0x320225ac2f3088a 0x1f4c41884a10696 0x3d42ba804d096a) (w 0x2f744a9881d10de 0x147429e86030c0e 0x224418283c30a6e 0x1fdc1568211083e))))) (q (q (q (q (w 0x1e8c3a087dd1796 0x2e8c17a86f905be 0x1b6c07d877b17e6 0x846019858702e6) (w 0x2f0c4da83250cd1 0x268c1e28b0a8787 0xf0c38c850f00de 0x1dc435d8a17007e)) (q (w 0x2cac17a864b1146 0x2fdc07d82ef05e6 0x5cc36d82110ab6 0x161c5d18bcb17e6) (w 0x1bc58543c38066 0x1ed43a3803f1912 0x25ec23783b10d76 0x2cac1e184a1094a))) (q (q (w 0x1be40e282ef05e6 0x5cc36d855b05ea 0x2e8c5f980330b0e 0x26410885591006) (w 0xf0e5c786ba8423 0x2f2c10883c58fa6 0x161c0b986db1746 0xc9468442118066)) (q (w 0x16e41dd8424883f 0x12d63d187410fba 0xaa425a8c810945 0x2034300864b060a) (w 0x156c5fb8429129a 0xb7c3d187410fba 0x2e8c5f982f50df2 0x1f4c10880fb0ef6)))) (q (q (q (w 0x128a154c0330b0e 0x3c45e686170776 0x1804303880d10de 0xab421a8433060a) (w 0x1f743e982a90fee 0x1be416f87a30e82 0x84407d877b05ea 0x2fcc5d180330b0e)) (q (w 0x1b6c5e58ba3171e 0x1aec019858702e6 0x2fda154c0330b0e 0x15642b287f70856) (w 0xeee10880330b0e 0x1cfc214c45f0841 0x2d3c2bc855118de 0x11a22a1c8830ad6))) (q (q (w 0x143c14989a302f6 0xeec2a182bd0afe 0xb4411b8883144e 0x2f2c3da8257044e) (w 0x2e8c17782f31656 0x161c0b986db01f6 0x2fcc10884230066 0x115c0618bbe844f)) (q (w 0x1dc42348a1707d2 0x8ac2bf82930a92 0x1092061c2bd007e 0xc641bd83e90296) (w 0x22cc4c483b911b2 0x2fdc19280c309d6 0x1d043ee8bcb0ab6 0xbbc1798b2b0f46))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c07d877b1746 0x2fcc108842302e6 0x89c35d807300ea 0xcc2c382a900e2) (w 0xee41c389fa8187 0x181430385bd10de 0xab421a8433060a 0x2e8440180c30fee)) (q (w 0x1dec16f87a30fba 0x1c4113821101f6 0x2b2401985870552 0xcc2c382f31656) (w 0x1c45f98ba305de 0x2e8c5e583c50552 0xcc2c381730db6 0x2a7407f81f48187))) (q (q (w 0x20c35d414b8362 0x2f740ad8a170296 0xbbc1798b2b0186 0x5cc36d80fb1746) (w 0x30e5f980330b0e 0x3ee37c81c50789 0x1b6c07d80c30131 0x2f2c5d182f502e6)) (q (w 0x30e019858717e6 0x174c159881d1305 0x384082819b18f6 0x1fdc29b828f054a) (w 0x4cc5d1834d154e 0x2fdc10c815b17ba 0x1a1410088290ad2 0x30c16b815f02ba)))) (q (q (q (w 0x3ee019858717e6 0x31ec61f82b31071 0x2f7409980330b0e 0x52e5fb8bf302b6) (w 0x41410b82b50549 0x121415c88b282e7 0x216c2d3854f017e 0x4140b98b2b0cf2)) (q (w 0x574342815105aa 0x1fda082c2d702be 0xb5c2ae85690296 0x161c06180fb020a) (w 0x2e8c5e58bf30066 0x4740b4830481f7 0xb64124849a820b 0x30c5f982690a9e))) (q (q (w 0x2fca0b4c55d1746 0x5a416980c3199e 0x1be207dcbf301f6 0x6dc23e885d02a2) (w 0x6cc3a18bdd1942 0x2fcc5e58ba301f6 0x3ee06180330b0e 0x31ec2bb81b50fed)) (q (w 0x2e8c21184450886 0x6dc09980fb0ef6 0xcc2c381510df2 0x5a65f9815b17ba) (w 0x3ec0b489f71099 0x2e8c0618bf30b4e 0x1fdc1e1814a82d3 0x6dc5e581690086))))) (q (q (q (q (w 0xcc2c381510df2 0x30c5f9815b17ba 0x3ec42640439746 0x2e8c06185a70297) (w 0xd40ef416997e6 0x1aec03f80a50146 0x5a428683911052 0x16941278a210086)) (q (w 0x3ec0618ba30b4e 0x5440ae815f0d0a 0x2fcc0ad80330b0e 0x12140a58bf28087) (w 0x23fa052cba30086 0x3d436d804d066a 0x52e3bd80e101ca 0xec02a857d0259))) (q (q (w 0x108c2d1842115b6 0x335c1dc8bc28077 0x168c05f803b004e 0x14e41d880c3014a) (w 0x66c406864b0942 0x121445984610296 0x3ec0ae815f0d0a 0x1be40db81331796)) (q (w 0x2fcc0ad8bdd02a2 0x10c23e87d308de 0xee01985871746 0xec19983631785) (w 0x52c0cd880d0c96 0x22cc23e84610fa6 0x1a140db8043090a 0x5440af8bdd0df2)))) (q (q (q (w 0x2e8c099815d02b6 0xcc2c38bf31796 0x2884553403b81f6 0x2416c82d7045e) (w 0x2fcc06180fb0076 0x168a021c0991746 0x15616b884d1442 0x128a052c7670361)) (q (w 0xb9c43784a1096a 0x71451789530bee 0x103436d414b81ea 0x2cac0a582a70556) (w 0x974060826b080a 0x2645748b2d05ae 0x322434280a517ba 0x1dec0618bf317ee))) (q (q (w 0x22cc237803b01f6 0x1be423e87d31796 0xcc2c38ba30912 0x210c21440a58086) (w 0x22cc4bf832f1012 0x52c3b380548297 0xec07d8bf3014a 0x2e8c5e584850186)) (q (w 0xe940be8c7a80ab 0xb5c3428bdd04ba 0x2f2c04c8a17012a 0x3ec3bd80c317e6) (w 0x10c01d80330b0e 0x1b6a052c05500e2 0x2a240be82a702fe 0x2f740f0825d0182)))))) (q (q (q (q (q (w 0x21c574809505ae 0x12140618bf31796 0x1be423e87d3038a 0xcc2c38ba30912) (w 0x3224342809900e2 0x2fcc02a80a517ee 0x161c01d80fb0ef6 0x1a1202ac0430066)) (q (w 0x26450b82d7166a 0x3ec01d804300aa 0x2fcc01985870186 0xb5c06787be8067) (w 0x2e8c01d803308d2 0xce07d80c317e6 0xee3e28c3f0825 0x1802021ca350e21))) (q (q (w 0x315c3c340559622 0x74423e84aa814b 0x2d7421580a48183 0x1e0c09f40a58ada) (w 0x13c00b81650e52 0x2b408f811d058e 0x17642e38305033e 0x26cc20986431032)) (q (w 0x32ba00bc0e70376 0x162c3c440ad8d8e 0x1aea061cca1037e 0x25ea073c6ad0b16) (w 0x1f2a07dc8a30c96 0x47e5ac8c59014a 0xca0a5c3c901cd 0x10ec39141658ac6)))) (q (q (q (w 0x3004019854507be 0x11f444c84ab0296 0x13244be414b9802 0x11f425588990296) (w 0x1c8a0a5cc010066 0xcc2a283df0ac2 0x293c57341699802 0x39c42789f902e7)) (q (w 0x30c0e38bff186e 0x6cc0a58c590066 0x1bac2c586f882fb 0x5fc244817c82ff) (w 0x52c62c8c01038a 0x18241bc417d8366 0xfc054806b00ce 0x29a45e88bd717e2))) (q (q (w 0x6cc0618bff028e 0x7140bf84890932 0x30da061c0e71802 0x3162061c0c3038e) (w 0x30040be80c31882 0xbd453d40c38366 0x1dc041824282fb 0x56c0d682dd0d6a)) (q (w 0x6d60d982f3195e 0x5f40da8743195d 0x253a0dac1b31882 0x9c46081ed10ca) (w 0xb740d581ad00ba 0x6cc1798caf02b6 0xb5c0ad8cae83bf 0x12640be81df03c3))))) (q (q (q (q (w 0x1a8a0dac0c3036a 0x22644438ca7128e 0x5f40d981df08fa 0x169c2a283f283bf) (w 0x78423e8997135e 0xcc0be81df1176 0x6d606181b50366 0x56c0bb8a4f0d4d)) (q (w 0x6cc0db871f0d82 0x9c4a781f483bf 0x6ac460809500ba 0x2bb43ec41e193b6) (w 0x1d3c0f08c05037e 0x54417682f105ba 0x6cc3f581df0dfe 0x32820efc1b50186))) (q (q (w 0x2cac0f08c0515da 0x54417682f105ba 0x1f7c0da80c30366 0x1a120f0c1df0b06) (w 0x2a544fc8211949e 0x70460286db0d76 0x160c0f086f9036e 0x77e0da81b303be)) (q (w 0x786342858310ed 0x32842c181bf0fb1 0x89e0ec8490842f 0x319a0c2c31d0309) (w 0xe5463e422b8636 0x90e4708c76845f 0x15e20bbc1cf02ed 0x23dc2434249863a)))) (q (q (q (w 0x7560ea8d1a849f 0x5ea0d3c359034d 0x11540c5417b83fe 0x4160e081048317) (w 0x3ca134c1bf0f55 0x57c61342938ada 0x9162218244854b 0xb5a154c23914a9)) (q (w 0xe3a15ac0c303be 0xad40a88cbb0b06 0x6d40ef89c5180a 0x158402640c38186) (w 0x59401989f1036b 0x155c3fb41df8186 0x20343008305055a 0x1be43bd82e903be))) (q (q (w 0x30c0b280330ff2 0xad660081510266 0x83a15cc5570065 0xfd405d841709a2) (w 0x17b433f85e704ce 0x2d1445381f30bb6 0xb9c2b0804d01ea 0xae43ff82ad060a)) (q (w 0x20742dd889d0c02 0x1fa40ef85d3101a 0x160c37f87810e9a 0xcc28b8165056a) (w 0x54409982c30186 0x57c0ae81e1002a 0x2ed43bd41df9802 0xcc25f872283e7))))))) (q (q (q (q (q (q (w 0x9e434e42b59802 0x7409f86e502c6 0x27c44a680b7009e 0xc144a98601101a) (w 0xb0c15682d705be 0x105c3a687a901ea 0xab4492413f81ea 0xf4c09f86431032)) (q (w 0x77c3ff840f056a 0x7cc01985171802 0x2f0209fc0c302ca 0x2d1451785730036) (w 0x155c09f42b5809e 0x20344f8413f8066 0x26fc4a986010dca 0xbb43fb86f9055a))) (q (q (w 0xcc28b82790aae 0x160c3d180f50586 0x157c019434d85be 0xde6294853486c7) (w 0xde41f38ab503c1 0x300416e82370066 0x27c41568bce871f 0x155c37c81370fee)) (q (w 0xe3c59582ed069a 0xde41f381e1002a 0xcc35d83630972 0x91c09f85830186) (w 0x77c16e823705ae 0x264600816503e6 0x77e0498b54827f 0xcc0b2813f0369)))) (q (q (q (w 0x289459486a6827f 0x30140ad82dd0066 0xc121a6cc01027e 0x1b8407482ab00aa) (w 0xd8e07f8a4a80ab 0x30040ad823703c2 0xe3e5d987d883c3 0x1b8402a84310ffd)) (q (w 0xc142eb803a80ab 0x160c36d87f701d2 0xca01dc92900aa 0x301460089c50da6) (w 0x15615c834d027e 0x1a9c01dc1e10075 0x56c16e81f30186 0x4fc60289c505be))) (q (q (w 0x5941a6804d1802 0x1541f383d30572 0x7440d641e18066 0x78411b805d0502) (w 0xb744e2824702ca 0x300409f8c0502b6 0x38431e405d869a 0x1a9c46080650362)) (q (w 0xb744e282470186 0x300409f8c0502b6 0x13415c8b810856 0x1741c78165069a) (w 0x1541e983e70076 0xb7c1a6804d0572 0x30140ad89c505ba 0xcc60081f3027e))))) (q (q (q (q (w 0x6c201dc0c302ca 0x59420781171292 0x167423440558362 0x6c402a80c90e46) (w 0xb5c0198557081e 0xf9c0f640558076 0x15404a808f136a 0x15616e82370066)) (q (w 0x9f41fd80af0b25 0xabc2fd811d0536 0x17e42e3843101d2 0x17645186870c86) (w 0x15604c815b00a9 0x7b407c83e719b5 0xb7404c823706c6 0x15602a803302b6))) (q (q (w 0x39a057ca930131 0x4fe02a80af039e 0x12e20d8c1d11881 0x33f407341e18abe) (w 0x5a401d847d1132 0x5fa0b4c0550572 0x171c2348105028e 0x1a441e9846f1032)) (q (w 0x3a44c1870301ae 0xb1414d41058556 0x17440c85f9060a 0x1c8c1e984130c86) (w 0x5a462c81050a6e 0xaac15c8bfd18aa 0x145c09f8c3701d2 0xec2c780c30066)))) (q (q (q (w 0x59402a8c03081e 0x17843c1861480bb 0x9ec1c183f90696 0x15cc2ba81e5058a) (w 0xa7414d84a1098a 0x228c2fc864b0d0e 0x103c08f84130c86 0x1caa082c42b0932)) (q (w 0x1a1208fc72912c2 0x47c2c5874112c2 0x29a402f81a8823f 0x1cac0bf814f0392) (w 0x1e2a09fc2e105ce 0xc120b4c7dd0b16 0x104c3218819020a 0x1e0a082c42b055a))) (q (q (w 0x195a140c7a30b16 0x12941a2838307f2 0x21bc20885730942 0x180c30388a3103a) (w 0x47a170c42b0c02 0x304a08fc28102d2 0x10442ba84d10abe 0x223c451881d0532)) (q (w 0x2244300860304fa 0x30dc08f813f060a 0x38407480ef01ee 0xcc1e983e7020a) (w 0x1caa07bc42b055a 0x51c0aa817f05c6 0x35c237824308d2 0x3dc39185371122)))))) (q (q (q (q (q (w 0xec06180330856 0x2ff4156805d081e 0x3de0b280551806 0x90c2a381551009) (w 0x11f4019872308d2 0x52c0d8411f8076 0x104a09fc03b03a2 0x315407481b1947e)) (q (w 0x47c1e9813f186e 0xab407b8c5908fa 0x103c01d80c317fa 0x17402a81651806) (w 0x310202ac0330aae 0x35a02ec03b0296 0x10c400b40f78856 0x30dc0ed80e6802f))) (q (q (w 0x41462c805d002e 0x2ffc07a80c307a6 0x59460182ad00aa 0xe2444489ba80bb) (w 0x29423e8467094e 0x1c8c2a284cd0846 0xec2b6840f00ba 0x9ec48841058066)) (q (w 0x2e4027801d03ca 0xa7414d8a85082a 0x17e445189f1129a 0x15cc34886870bb2) (w 0x1c8c29b81051122 0xcc2b682ad00ba 0xa040b4840f0186 0x300c02a8bff01ea)))) (q (q (q (w 0x155c5fe405d82ca 0xf3202ec03300ba 0x1ee205cc325170e 0x7b410980b916f2) (w 0xbcc5828099046e 0x117c16b8b2705ba 0x1f9c1e980c308c2 0x5943bf80550e3a)) (q (w 0xec2af87f107ce 0x95a082c05d0066 0x2e4038821319f6 0x103c23887b9083e) (w 0x1fc401983e707a6 0x169417982ef160a 0x30c2af81050132 0x15438e805d0076))) (q (q (w 0xcc15c81650efe 0x249205cc0330a4e 0x190c4d988190266 0x262082ca8501ea) (w 0xec429c411f8ee2 0x118c19987d7074e 0x1f9c23788b308fa 0x211c35f413f8266)) (q (w 0x209c1d6414b8fce 0xda418f83330296 0x1c743f3813f08ce 0x11f44fd87d6827f) (w 0x30c18989bb08de 0xcc01d85570f72 0xb4455c8b048297 0x169c04c86bf05e6))))) (q (q (q (q (w 0x52c18f88b312ca 0x19f4406864b027e 0x4cc0af815d13e2 0x3d42a385450a52) (w 0x1f9c38e877f0e46 0x59401980b90aae 0x154207803b0186 0x47c2d340b980ba)) (q (w 0x4fe18f848512ca 0x1de445a856f0ee5 0x205458a414b8ada 0x207432584070fa2) (w 0x52c4f885d3101a 0x26ec237859d08fa 0x30c0b2813f0626 0x151426685370732))) (q (q (w 0x14a4099855f0076 0x2e42b6840f0e46 0x1c4209fc05d0066 0x52e237847d01ee) (w 0xb7c4488aa10085 0x25941b083890b4e 0xab40a589bb08ce 0x5942af813f0e0e)) (q (w 0x14dc1cc80550186 0x2e42b6840f0e46 0x1c1a021c0330076 0x21c4203413f855a) (w 0x5a638883050297 0x1dcc3e880f519a1 0x181c451886f080e 0x11bc0b483050c02)))) (q (q (q (w 0x594019855f122e 0x2e402e80550186 0xec23e846107a6 0x157c3bc41698086) (w 0x228c2088281864a 0x101c31e864b01ea 0x5a440a813f0856 0x15406181650066)) (q (w 0x11bc1e980b90ada 0x117c01d847d08c2 0xad44a641698086 0x17a4192820e8533) (w 0x228c2da8b45082e 0x18040f380b7111e 0xb5c16f830512a6 0x27c402780750266))) (q (q (w 0xfd205bc0f5129a 0x179c30c85dd0982 0xbe418f837b041e 0x8419282df04f6) (w 0x2d145178417060a 0x20742dd889d0c02 0x163c05b85d3101a 0x414217842701ea)) (q (w 0x1e744a386ae8043 0x10ac010879f0d9e 0x30c28b81050862 0xf4c05c805d0076) (w 0x5a4019804307be 0x2b544a386aa8043 0x2de3bb840f116a 0x15b405b8a3f0821)))))))) (q (q (q (q (w 0x20bc40c865a816f 0x79e4bd83b90caa 0x2da15acb8f0d55 0x30c0b280210502) (w 0x10c1e980b90076 0x1cfa010c1690066 0x10c01d80330a4e 0x86010831302d2)) (q (w 0x2de3888b8f0d49 0x6c4584871503ce 0x2dc36241e787a6 0x1c540f384310856) (w 0x30c0b280210e0e 0x10c05c80550076 0x1fc29f402182d2 0x2646398727043a))) (q (q (w 0xc8419280e10ef2 0x192c45184110826 0x2e3c3b983e712f6 0x30c02e83d3178e) (w 0x15b42bb87770066 0x84156803b0086 0x2e3c45a81650172 0xec1568777178e)) (q (w 0x842b68577081e 0x129a010c1650172 0x2d2423a4043877e 0x10ac061894d00e2) (w 0x2e42b68165116a 0x203449340b7881e 0xf7c1b98739016e 0x220c234846b14fa)))) (q (q (q (w 0x205402e8b670186 0xcc01d84230086 0x2e42b681650856 0x5a6268832a816f) (w 0x2ee0b480bb082d 0x1a0c2f583f504ce 0x17842dc85b10c36 0x2274300830504f6)) (q (w 0x174c4068015103a 0x27c445388970e72 0x3d405b813302be 0x1f3439b88b5102a) (w 0x30c28b81650086 0xb0c207803b0b1e 0x10ac21180210ada 0x1745b380b9085e))) (w 0xb78066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(11,56219515116004345651650585),(12,8296332496021207130562548075782162),(15,846849518089030855946956030024),(16,128654806540367),(17,62871522074282909435568268),(21,1139543759115231370),(24,100067303481398),(25,1982698),(28,9335119975917305544851),(29,16913350834),(30,5801368372192018433410412634103822),(33,626471110756047178742254731471),(35,4564077006535383658608659358941318),(36,120960239394955),(38,14362787926),(42,128654807130199),(43,770203506942501000),(44,1139534414742790297),(46,128655344156759),(49,8117513250619136376978),(54,129205167054863),(61,932325396946477086),(64,626464155262985120303125053465),(66,716156463526002742),(70,70730646913613845308473515),(72,1089973924563828850),(76,174),(80,66800826086393288456257672),(82,8634085150472828559449),(86,9335061423072889487393),(87,87971601784967),(89,1040445325121503367),(90,465561775529117575319551556915063255744546),(91,579424855274775737933325066271),(92,128654806810711),(93,465560446118540486866688387123565201350662),(94,534854176828936409132123234440),(95,134700644655253),(96,1139534415279677593),(97,15704932385),(99,98416425255046),(102,14765605011),(104,64383048328715367900954771),(107,36574286124867380446691360),(111,995394484165582994),(113,16241279009),(115,15704998032),(117,76473487166040116714340466),(120,8296213649545309759541139105619982),(121,1117019163707097185),(123,36574286124867380379582496),(125,1544788004408254496),(130,3793251329136426098972626845433887),(133,6752296548333794738314),(143,12685107355),(158,123615100291544634567647238),(159,819742001720664094),(162,139101778436253),(165,11843354684208932642848),(178,1917111),(181,25942769225122153660684405521167855158816384720922),(182,15237276345301798739990),(183,927843784329928762),(185,70729023356914588026282118),(187,842269348257276049),(189,9187568535829147361433),(190,139100771729565),(191,128655343976476),(192,56826413324833400558870668),(194,139104932765884),(197,76473487373228242582053017),(199,1013430875927584921),(211,517519691585273118271856623762),(216,5131994359914411246737366922297366),(218,16308944982),(220,1058449279075737739),(225,1271282688770091462077457424766480533688680471),(234,65289668811875002524770439),(239,113811198910599),(240,16309371107),(241,67706302975003145121497238),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,138554170064950),(250,92918531571846),(251,95117554827398),(252,99515601338502),(259,194621209395299),(262,71031291808897980798419078),(263,161635054706694),(264,70728064121712008609448042),(267,1135035763990470687),(271,819750800968704134),(272,1035927981128999046),(275,8301958157414907936913),(277,1139544861915750605),(279,133056813514957),(287,139102986346675),(288,9187577554574280925337),(289,128657626120331),(290,9335110970919289037015),(292,139102651064474),(293,7674696810111240904840),(295,1090000317608280269),(301,129206576603271),(305,129206509445262),(306,4206308038458818846738),(307,11289920815357093109778),(308,626464155263030186537579175962),(312,1269899),(314,837769598330101906),(315,1089971177462849682),(319,6715331001493094449206),(321,4206335085348504633378),(323,626470808561476750534359187570),(329,1035928528602734689),(332,281384922989241347832020821767123728593132939672543259),(335,1292624905967648790),(336,6899906540717217079435),(337,842273747042099354),(338,1089988770118361227),(340,9298217483319410811034),(346,9335079445719346782262),(347,3813882065300745560857892824355396323750723615),(348,2040042),(351,1121522215793639576),(368,3579438404525043678253357002968269971989626912),(370,37783174879837282938126358),(373,66496823744058005826723980),(379,4464630027627306311705),(383,76170997447705630625464474),(384,1693488158186725437),(392,86871888371745),(403,129207381516427),(404,1089992070465749194),(406,12027736550504451858438),(411,13893034119),(412,1040449725315760270),(414,1040445326933483655),(426,130568453148416927244681254),(433,788217356300263559),(435,1486246156249423882),(437,1058459725644046478),(439,120960037904523),(444,8966135548799899549850),(448,1616849446132883526),(450,2213861508018545573910),(451,500916249595990120877827675837286534676546),(453,129207449002171),(455,138554170409056),(459,2213875031461811429401),(465,102266796138550),(473,15052993570294656000066),(474,3579060206902842753046),(475,1116994966062047287),(478,247617327739660935304478736413),(480,3984965147614729855008),(484,1026944424327389329),(486,26297162157928485549760526),(488,138554706690072),(490,1116978477548183583),(491,9187505493130878361745),(492,1522279351851835410),(505,1067478470241165512),(506,931043344219167655751412285492),(507,968370137890807943),(511,73148646126795141430788234),(512,68915671624569631903293579),(515,12987052816778924843040),(516,109413622153383),(517,1040445326933418126),(524,65289410557456870878118033),(540,76473745663677369733832883),(542,1121521666105204940),(547,65288746528717261354746001),(549,125909115060257),(551,3579064710502268796942),(556,1117015867454570701),(562,123159127916625),(568,76473561155702036968947919),(570,936862535436583047),(571,307039356319737415769300418588),(573,129207717437594),(577,125359158263965),(587,1139536064882999453),(590,1090000317541171405),(600,1062978719843836079),(601,626472622208501129055070486728),(603,151046518514938761147261861910),(604,15705358563),(605,1859799),(606,136355885244595),(609,138553901662310),(623,12987052816778589233184),(624,12987052816778589241376),(627,12617969311017995788313),(630,128108541313192),(633,15237537589268316872726),(634,12618009843414642122777),(639,102816082550923),(642,55497419007051623021921723318199173186),(643,819742553087795254),(648,1135036313881641130),(649,8670902060383414247575),(652,12282290311),(655,93696068076206599713513494),(658,886420685468344603951529517154),(668,29319845686869884500394006),(672,13724936101522781667380),(678,927828394858102817),(680,1117027414004367540),(681,927841585306673206),(682,64325322956818),(699,136351656902713),(710,1751968432419323962),(715,4612231005115496464416),(725,14351864145614343323654),(726,8486466158039661658246),(728,213311967100962),(729,1026944424595751072),(731,12550758539),(732,224856839192610),(733,3449143),(734,3481969),(735,3514655),(736,3547451),(737,1860017436120989718),(738,3514649),(739,3547417),(740,12550774955),(741,3416349),(743,1058448728716075162),(748,3547423),(751,1783493629810917434),(752,222108060123170),(753,788217906391629963),(754,86447125146319662665621518),(757,3186995),(759,1819518576525467666),(760,129207180583113),(761,1589801458478759958),(764,3547447),(766,113811198918795),(767,80273610948675),(773,3187015),(774,1058448728715944075),(775,1837536825339363386),(776,30226724537062932370325538),(777,3219795),(778,14942313105852063088706),(779,15052993570294320398402),(781,3318087),(783,3187019),(785,1121521666105114777),(787,1089975025887764626),(789,3481935),(790,3514703),(792,3187027),(793,3252579),(794,1013406134097330321),(795,3318099),(797,9335169527061367455956),(798,61056435924611024069853206),(800,133604220297363),(802,113648177664763678119362614),(804,711649014735487006),(807,8486479672687237652682),(808,9335151509363786260680),(809,1035908187906162790),(812,1089951383434608754),(815,24181431311140196295327758),(816,12322888965331752706122),(817,3481959),(821,1058448728514674830),(822,15054083459546891345990),(823,702641815480746012),(825,129207180632271),(826,102266796220470),(827,128655075287094),(830,1116972981198831736),(834,1053922586415644778),(836,113810124980367),(837,2040035),(842,544988887400284185),(843,9335079445721024553113),(844,86446313061697219199238175),(845,1441184320109936669),(847,235299515334688),(849,86871888756769),(852,1026944424931295389),(857,103375628089502813068115986),(859,123709286916303),(867,139102315061402),(882,282270278373146871828672757766),(888,133056008265914),(898,102816485294234),(912,819754099772031030),(913,74962403921718345767469234),(915,819735405792378934),(917,837749804301860922),(918,106394401359088037665562656),(920,1035914782559707169),(922,963869287847886934),(924,1008886590141939808),(925,125903880405126),(927,1139544861848600780),(931,1089992070465708237),(933,4464580488581496438809),(935,1135006073687965820),(937,139100771664029),(939,127005338247303),(940,1058471271925932171),(941,1058449279075868826),(942,125359158403281),(943,87421443268750),(944,932356186829086859),(948,1026944424931434711),(963,9150593984536695742522),(968,15704998013),(992,9335142475223409205418),(1024,1504255607157899334),(1027,14362001441),(1028,113813011112078),(1029,3383655),(1030,3383583),(1031,2629919),(1033,1117019166458323040),(1034,1117015865104793657),(1036,3547457),(1037,2941215),(1038,3449209),(1039,3088705),(1040,8412728728488490205391),(1041,1026940026482163865),(1042,3088671),(1043,13892706439),(1047,36574286124865180886564896),(1049,1693419988130259032),(1050,8671005660219488985288),(1051,1026944424662982860),(1053,13892706443),(1054,1058442130840871051),(1055,129207381934287),(1056,1026940026280878283),(1057,8412692695292820635790),(1058,3984965138268276998214),(1059,1026937277300465809),(1060,9150301218122102784120),(1061,13872496542763082063959),(1064,123155906691105),(1065,1094477525801844870),(1067,968374535870169230),(1068,1396182408629731366),(1070,1026944424863858842),(1071,1013424278857834649),(1072,968361891486449817),(1073,8670987641971212140682),(1074,932341340871843994),(1076,36573806509514315025088537),(1079,3514721),(1081,86322065752122),(1082,1008927823102967904),(1083,1134987379708313724),(1084,6862904954082770862138),(1086,9335079445721628926112),(1087,9335079445721024561305),(1088,1139536065151606984),(1089,139102114128026),(1090,127005875364010),(1092,1026944424327389391),(1093,7822338331537795268742),(1094,1049465170907709608),(1095,3383607),(1096,4464634531777025081376),(1097,2629943),(1098,1544765462205054998),(1099,16926990787607296603275286),(1100,16980418780),(1101,9335065930524431892640),(1102,3449175),(1103,1292580927314640918),(1104,26599578080272879938953242),(1105,3383639),(1106,123708816728209),(1107,26296202859679909463449626),(1108,10588822941716789379103),(1109,133055269781590),(1113,139103523545288),(1114,9150593984536427307062),(1115,2892119),(1116,14315123807345938333762),(1118,720663362091032723),(1119,5829828728713110102049),(1120,1053937981860438159),(1121,102815008735374),(1122,129205167055014),(1123,9298194954326089850951),(1124,842269348257251467),(1125,1062978718233223343),(1126,932341340804694166),(1127,118208238706835),(1129,3383631),(1130,851282596570955932),(1131,133052316631154),(1133,8929070911221921120426),(1134,2941271),(1137,1040432130981970062),(1138,138548934582331),(1139,1035930179346415677),(1140,1089973374874959933),(1141,120960373203091),(1142,6899902034917492703286),(1143,557138306314228841378277933192),(1145,113812004266123),(1146,1117018616703426774),(1147,139103993348301),(1148,76473708738656327737770163),(1150,136351858475181),(1152,968387732895285383),(1153,65289669010057027776749704),(1154,1544801199621603384),(1155,1508759207657734176),(1156,133605428011155),(1157,7651246166),(1158,102816082665614),(1159,1139539913106481325),(1162,13872496542762679066649),(1165,8053997654),(1166,7651115062),(1167,1117025763930816617),(1168,1008893738108371040),(1169,117570471175457090184601610),(1172,136349642858551),(1174,120960373448863),(1175,1288108110657085466),(1176,1117005969499996217),(1178,16242229475),(1179,129207784136843),(1180,129206509420686),(1181,129207784038539),(1182,1693419987257720888),(1183,139102985822317),(1184,113813010899079),(1185,1139547609687875765),(1186,3579060207452397428761),(1187,1026944424863801489),(1189,1139536064144818376),(1190,10551929453568162258958),(1191,1053955573241077907),(1193,2213861520664204410902),(1195,120960373448851),(1196,76472970774312289354465422),(1197,139104060407989),(1198,9187505493131415257245),(1201,134705946730703),(1202,15906521293),(1203,1103514963975757970),(1206,968376734960574611),(1207,13892837519),(1208,14764630043),(1209,133605092835482),(1210,3449191),(1211,1139544311153205436),(1213,1585320401054588960),(1214,1121521666642092236),(1215,139102516641946),(1216,125359426871496),(1218,11806974655902626807840),(1219,12618009843415447429145),(1221,932356186829086879),(1222,963870386419859479),(1223,1089987120515678387),(1224,87421711687819),(1225,9150598488137598763160),(1226,1094477526070542490),(1227,123709823721632),(1232,3984965147614998290464),(1233,9335174027361922941128),(1234,139103993176218),(1235,1013412731167121555),(1236,129206576603334),(1237,123709152272538),(1238,12986944727638752886809),(1239,139104597319868),(1241,26599578134303431016529942),(1242,1053957775351300234),(1243,6973675491067398676618),(1244,1288077324264357913),(1245,1053963273178300620),(1246,123708548259985),(1248,113811198918815),(1252,3579082729849184927758),(1254,29319698144468883111936022),(1255,1026944424662892697),(1256,1292586425275514912),(1257,1950076232918024206),(1259,788217356233130129),(1260,1013430876330262673),(1261,87971601817742),(1263,29319698112943136233275424),(1265,113811198886033),(1266,16926990841650492131721238),(1267,1612355193965133894),(1268,29319698112917294823981078),(1269,1657384043480358991),(1270,8966176068551893532811),(1271,12987052816778052313120),(1272,10551929453568162258970),(1273,36574286156395326617550880),(1274,114363102478471),(1276,87421443252359),(1277,1585320401323024416),(1278,1094477525197996179),(1279,3984965147614125834310),(1280,4464575989931013570585),(1281,827042477460455760500823244872),(1282,86749762600709384632008729),(1283,36573991003987097997140038),(1284,3514711),(1286,7637771781922016583734),(1287,127005338452137),(1288,202324166148200),(1289,103366643761299),(1290,129207717478605),(1291,8929066404873044705419),(1293,1072108970797892674968132771862),(1295,29319845718421472788291606),(1299,1026934528051200142),(1300,1089973376486047912),(1301,129206710657163),(1303,11437373169657520209951),(1304,129204361478283),(1305,4464580488581496635424),(1307,788210208669253766),(1308,96218677207186),(1309,86749762600709384699314208),(1310,124528694463666546408882208),(1311,103674724075314193145200672),(1312,8929066404872709161106),(1314,837756402579759239),(1316,138554371711148),(1318,968361341193633816),(1319,87971601719435),(1320,1013427028308377744),(1321,129207784562858),(1323,116009148244110),(1324,14764630091),(1325,9335169527061367455961),(1327,1441205211099496473),(1329,599234616539820268014175207570),(1330,103375628089503363965288518),(1331,130305953980587),(1333,129207381745803),(1334,76473524199153047258488986),(1337,1089988771125354635),(1338,3579064710502537543712),(1340,1089992620221554834),(1342,9335147001364501561498),(1343,129207784546474),(1345,15772115115),(1346,12617969311018801094687),(1347,127007485976711),(1349,1504255607157899278),(1351,1058469621383159953),(1352,102816283967647),(1353,788217906391621767),(1354,87971601784979),(1359,815247750492995727),(1362,1058470170803527855),(1363,1139544861848338604),(1364,130307833036971),(1365,1139539913509036205),(1367,96217938935951),(1368,968370137823658119),(1369,7600878270131204579382),(1370,96218610016391),(1371,788223404419457159),(1374,129207381500043),(1375,1013431425616298014),(1379,120960373448861),(1381,129206576603278),(1382,139103322062995),(1383,138550948642846),(1384,9150422813659485626426),(1385,83568655515672),(1387,7711657867097484288143),(1388,1117015867252736089),(1390,616567892525631574062749122728),(1391,117112015798416),(1392,91819892498566),(1394,56825306493165181198278796),(1396,6936818041062713122950),(1397,10335526995),(1398,1026944420837302426),(1399,8412728725739174199456),(1400,1058471270650429582),(1401,9335079445721628532881),(1402,130305752514731),(1403,9298194954321929101383),(1404,138552290164795),(1405,708166386717913395039578611738),(1407,824246703410593945),(1408,1117021365884239977),(1409,8412526041763293757582),(1410,1116991675178483832),(1414,842273747041992851),(1415,1026919682631073959),(1417,9150548930945954291766),(1418,1693419988130259000),(1419,129205234262191),(1420,123615100178952994481725446),(1421,120959836577949),(1423,8670811988390866796691),(1424,102816082641051),(1425,8486430102296889712670),(1431,1026919682631098536),(1435,15704998003),(1436,963853886832238615),(1437,74961665921321318558793817),(1438,98967590600848),(1441,963870386016215063),(1442,11437373169657520111647),(1443,11409866894),(1445,720663361889624199),(1448,9150688561780017922200),(1449,12322888959833724805134),(1450,96218609991815),(1451,1441218407722090521),(1453,1139539910891790493),(1454,14362820694),(1455,1842036575736143906),(1456,9298217483319410811050),(1457,68917073725759464559321233),(1459,133605428256915),(1460,123155504037921),(1461,788217906391629969),(1462,129207784300683),(1463,9150675054829426393177),(1464,102816082436235),(1465,129207381909651),(1466,113811198886023),(1469,8412728726285708402833),(1470,1026944420635943057),(1471,1237127),(1472,138555110015096),(1473,1441218405239021600),(1474,1116992773615460380),(1476,138555110080632),(1477,1035951623716331725),(1479,1139536065151049873),(1480,188022327369750),(1481,8412728726838752960665),(1482,1360014),(1483,1163303),(1484,319503),(1485,1392782),(1486,12550750363),(1487,11409776786),(1490,129205234262170),(1493,129205167079578),(1499,3210003715043029680153),(1508,136351656837177),(1510,123314123386407213708361757),(1512,76472675437228434505547921),(1513,7674768860558251925640),(1514,133054732910670),(1515,76472675473257231524511897),(1516,85771571142715),(1517,282270278483854357868694290438),(1519,85771571437601),(1520,5756041752418271895585),(1521,68623707732133345900019043124610875426),(1522,13872496536165609562167),(1523,13208332681419566997542),(1524,4624926718781908451817054773846159),(1525,1139539912099848367),(1526,9150404814659709632569),(1527,65289853400915678606860424),(1533,113648177664765879021682744),(1534,136355146842232),(1535,128655343992862),(1536,16913350842),(1537,128655344189494),(1538,138554169868318),(1539,133053390503966),(1540,1135009372759752872),(1541,16913416251),(1542,16913416378),(1543,86871619936289),(1544,9150422813660022513722),(1545,128658297012326),(1546,138555109621880),(1548,136905037275306),(1549,1135006073687965811),(1551,8670987639219748421766),(1553,7896044216647773003834),(1557,129206508961863),(1558,12483428467),(1559,16241868944),(1560,8929282598548227899470),(1561,102264782872600),(1562,133053390454808),(1564,74961702814824861019668632),(1565,9150548933144977547322),(1566,188030850195478),(1568,139103322112160),(1569,842273747645841542),(1570,6789226075724599992455),(1571,8486466127797655748697),(1572,8929215034653381017714),(1573,126456320385126),(1574,133056343523430),(1575,133055940870240),(1576,136351925076083),(1577,136355683713144),(1580,128657894359136),(1582,129204361502859),(1583,1135036308512653446),(1585,9335151503311975456923),(1588,837753100084658209),(1589,7637740263871517638790),(1592,129204361617547),(1599,120960708993171),(1601,58488060295680910137739480413260480541),(1603,1058471271858905303),(1604,1089988771460898955),(1605,113262180851790),(1607,968370137823649937),(1608,7600743172038122463310),(1609,85772108693537),(1610,129205167054990),(1611,1950091078002802717),(1614,837755302798901281),(1617,123155906756641),(1618,1053965468711075873),(1619,86871888822305),(1620,1053965468308422689),(1621,270246216292581401),(1623,123155906789409),(1624,65289927079803932852248712),(1625,927828391167139870),(1626,1392806),(1627,9335079445721964552407),(1631,842269349062525062),(1633,129205166981262),(1634,1747451635095060509),(1635,1117015863494377505),(1636,1008906382692761633),(1637,129758144315579),(1641,1089984921022357618),(1642,87421443293329),(1644,96722994631040267217993760),(1646,1089994818909184114),(1648,10551803340134145040398),(1650,842260552030011537),(1652,37887237359087562859652910133361606792),(1653,4624936607492623158634518515122312),(1654,26297162157915291007500302),(1655,215419400557778545337688121373),(1656,1135040162105573581),(1657,8929012344633139740786),(1658,1089959631181291634),(1659,87421510402063),(1662,8412728728488221335697),(1664,1139547610023403701),(1669,1139544861445783740),(1670,12618117929806504124441),(1671,103366643785875),(1673,129206710821018),(1674,68917073707718123921178760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451723 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb43688b8f0d61 0x10c42158899016e 0x2de01080b90076 0x3d40d88a3b0d31) (w 0x1b9413d889082d3 0x74391804f0a6e 0x10541e9894d145e 0x28fc0d88a3b111e)) (q (w 0xcc28b8269147a 0xb0c207803b0186 0x3d405c856d00ba 0x1dbc498816883cf) (w 0x15b401d80c302ca 0x5a605b80210172 0x4cc2b9882513e1 0xf4c39184690a6e))) (q (q (w 0x103c0618033020a 0x2dc05c856d00ba 0x3dc17383bc820b 0x1292140c891105e) (w 0x11c2168c407077a 0x193440e88330a6e 0x103c061877905a2 0x1740be8b850562)) (q (w 0x1c943b6856d0076 0x2e415681650eea 0xcc0b480b70abe 0x15141ef872285af) (w 0x15b4207803b0066 0xe444fa42f98172 0xa02195c03b0b42 0x1db405b80c305ae)))) (q (q (q (w 0x5f437487750e4a 0x9a4393832b0a6e 0xec05c88830266 0xcc02e8b6706de) (w 0x9a60b4836902ca 0xb5c39f85370501 0x1db439287750dd2 0x2dc05c80c302ca)) (q (w 0xec134805d02fa 0x6c418581e684d3 0x30c13480f5055a 0x79e05b80b90076) (w 0x41605c82ad0209 0xda409989cf15f5 0x24ba134c46708d2 0xda444183a90266))) (q (q (w 0x104c1908b43139e 0x28ec13483d30822 0x1c9a134c40f147e 0x273c1b4836f13ea) (w 0x10c44482690aee 0x79c44c81050ee6 0xcc05b816916ce 0x15401d80c302ca)) (q (w 0xbe405c856d00ba 0x4160f08378816f 0x174019845f08c6 0x28343554169816e) (w 0x22cc0b488090c82 0x59401987770ede 0xec05b802100ba 0x17642fc829882d3))))) (q (q (q (q (w 0x26cc31e86430f3a 0xf4c230845f150a 0x145c2b985370e46 0xb0c20780c30066) (w 0x2dc23e856d00ba 0x5a415680f50076 0x745ed41e18172 0x28bc61e8415009e)) (q (w 0x228c182894d13e2 0x1a1c40c85d90bf2 0xcc28b81e10d22 0x174161840f0186) (w 0x2e40b482ad01ea 0x13c00d86e4803b 0x27c45a28a2f05ce 0x17642fc8305129a))) (q (q (w 0x117c082401b9032 0x27c403881331012 0x1740618033129a 0x10ac3e788b302d2) (w 0xec23e80b9003a 0xc05d404f816e 0x1a0c2f583f504ce 0x17842dc85b10c36)) (q (w 0x2d14517830504f6 0x174c40685bb0c02 0x1a4402782ad01ea 0x1cdc379801b0c86) (w 0x10ac21787cd0f3a 0x30c0198517003a 0x8402e82c30b1e 0xec05b848908fa)))) (q (q (q (w 0xe05c8169055a 0x1bbc203801b0ca9 0xab400187990f5a 0x11bc23e848902d2) (w 0x30c0198517016e 0x2e402e82c30076 0x224c42c40038042 0xb9c13e84d1060a)) (q (w 0xf4c5328541003e 0x1c8c30586310d02 0x14dc45c861508ee 0x15cc1c183f90696) (w 0x1a4420384a50aea 0xcc28b86430caa 0x103c01d858f0186 0x1c2c38380210ada))) (q (q (w 0x154001813f0e26 0x7605c842b02ca 0x1c4c385870105a1 0x155442c404f8856) (w 0x104c00f80ef09a2 0x187433683d3068e 0x15cc29b85b90e46 0x1934451881d0aea)) (q (w 0xcc173804f0c96 0x15b402e82c3081e 0x8438987010e0e 0x206418285f90856) (w 0x2e4001813f003a 0x76061816500aa 0x7741a8807b1085 0x1c545c589cf063e)))))) (q (q (q (q (q (w 0x22245b38c410abe 0x74388847d0086 0x1c54386817d0dc6 0xcc01082f90006) (w 0x17402a840f0076 0x20241f983aa8007 0x59400181b4803b 0x16143c440038066)) (q (w 0x31a43c4401f8fb2 0xee11482c08043 0x10e36682b30f29 0x262027c2330131) (w 0x160c36d4055941e 0x4fc38e405d8dc2 0x2e61db876a816f 0x32c205dc9d10339))) (q (q (w 0x1b404c40c39046 0x416157886881df 0x1e5a09fc9850131 0x5a647286eb05d2) (w 0x254a0dac3250821 0x29e423641dd855a 0x3d438b41e188d6 0x3a461a41e78ef2)) (q (w 0x8a62118623082a 0x8ce3b585890ef9 0x18fc627862b1001 0x1a2c127822912fa) (w 0x2f5419283610466 0x156c026803306e2 0x99e2ac8c4d0aba 0x8140ff82031451)))) (q (q (q (w 0x3a463489cc84d3 0x188c6278c350772 0x8cc127842312fa 0xc94019868b04d2) (w 0x31342ae855b009a 0x3ec627427d8ab2 0x1624071897d0452 0xca207dc32504fa)) (q (w 0xcc339864f0eba 0x9a4133855b0ab2 0x8a407d8bd48453 0x93c6268233009a) (w 0x15642ae868b0ab6 0x3ee21182690066 0x184123802b05f5 0x269427e85a712b6))) (q (q (w 0xcc1b68509090a 0x2af40154229981a 0xae60680330912 0x38c2c481c50dd5) (w 0x26a45ea42478056 0x138c1ab83531342 0x148c209424f8066 0x99e45587931846)) (q (w 0xa6c13382c514bd 0x192c40c85f91146 0x30d407489ad0caa 0x93c2bf82a70576) (w 0x342c2d1846f0a06 0x8cc2a582690b4a 0x156c45580fb0aba 0x2232127cc0d048e))))) (q (q (q (q (w 0x7f40198bd506e2 0xa0c26942678ab2 0x320a13ec3251016 0x1bec13e82818c96) (w 0x13bc3d287450fc2 0x1484269427d8066 0xa04451880b082e 0x251461a812d01c2)) (q (w 0x1ca43c1878b0dd6 0xd0c1ae827d0b12 0x99c19284ed0772 0xa44145857f09c6) (w 0x7f40158247049e 0x1574119854b04f2 0x156462680fb181a 0x2b72123c55b1156))) (q (q (w 0x91c62786f11a02 0x30340fe854b0ab2 0x142c17d424781f6 0xcc18f89a3030a) (w 0xac1148269181a 0x2aac04c4185848e 0x13a427589351452 0x91c6068033030a)) (q (w 0x93e0748a1e830b 0xcc123804f1451 0xec437884a6809f 0xd84330839b189e) (w 0xcc1b88bd5064a 0x142c0278c1884cf 0x91c60680331452 0x129c1e58c2e809f)))) (q (q (q (w 0x162464e427d989e 0x1692140c02b01c6 0xac0fd88d50af6 0x23a2141c04f181a) (w 0x297c14d84130a46 0x192c40c85f91146 0x3a421689ad0caa 0x11f4627855b1156)) (q (w 0x30d4140828308de 0x8cc01582a7057a 0xa06606804f0aba 0x30d40d980450179) (w 0xc94325824f13f6 0x99c5ea88d30772 0x166462784f906e2 0x3034019846f08fa))) (q (q (w 0x68c603424f8056 0x2fc0d989f1025a 0x11423480bd0266 0x18bc2ec802b02f6) (w 0xc7c127832904ce 0x8cc34582690452 0x1524123804f0aba 0x22ac2ac8c4d0afe)) (q (w 0x3ec0c282810ab6 0x13d413e40bf981a 0xc9444e80bf186a 0xdc41338bd50c52) (w 0x22ac18f824f0652 0x1a2c2ad8549189a 0x8cc140857f0ab2 0xcc0c2804f0aba))))))) (q (q (q (q (q (q (w 0x8a407d8269181a 0x19d43c0404f848e 0x1de407486d8817f 0xbea07dc1b50826) (w 0x2f7c35a412d8912 0x1b842c286cc82f7 0x68e57c8784830b 0x1ab2119cb6b0131)) (q (w 0x155c0274247810e 0x1b042c286ac809f 0xdfc1848504849f 0xb8418242678736) (w 0x2a1455981e684fb 0x104459184130822 0x25ec45b81b483cf 0xa0e0e489da8503))) (q (q (w 0xf5a0b5c34902d5 0x12b214cc95d0796 0x60215dc9bd1302 0xf1c5b1418181aa) (w 0xb464528aef106e 0x1bd216bc4b10131 0x29a170c715036e 0xa3409442e980e2)) (q (w 0x1bd4440428d825e 0xbe655f81b70926 0x772195c5031421 0x5ac250433381ea) (w 0x180432583050946 0xb8c2e8880d0b96 0x1afc5c787d682d7 0x1f9c0e081c50dbe)))) (q (q (q (w 0x11f464384a68687 0xd1e4e780c0868b 0xd26019826d0005 0x1b521a5c49512ed) (w 0x1bca1a6c6c3038a 0xd461a681c70382 0xd4e3b988a70e21 0xd7633985f1063d)) (q (w 0x26021b4c8530b9d 0xdd43b0436f937a 0x2c3c55a885286eb 0x96400180330692) (w 0xdee5b88c95121a 0xe0e03e80ff0351 0x19c06e82910319 0x2d2c4ed40dd801a))) (q (q (w 0x120c41f4389828e 0xc5457883df148a 0x1fc427087d0872b 0x6ec38e43a58f86) (w 0x92c17e43a78dbe 0xea65ba80988497 0x2c321d5c5691911 0x2a0c28081f102ba)) (q (w 0x158c01983710756 0x211c61743ab866e 0x313c14983311352 0x33424086f11166) (w 0x9a4629837103da 0x13c19b8033181a 0x1a12198c5630756 0x7c4395858b14a6))))) (q (q (q (q (w 0x14042b38934866f 0xcc42b1803306e2 0x16c2b281e08663 0x7861b9800d04c6) (w 0x2621d6c8a30821 0x11ac030805b11c6 0x1d6449a81e11166 0xeac0198c0d04d2)) (q (w 0x1862b1833106e6 0x16ca0f0c1ed066d 0x4445224269937a 0xcde04180988663) (w 0x1b9a1d5c8f30131 0x2e4c25543b78106 0x23c39543bb895a 0x1af21dec1ad0bc6))) (q (q (w 0x74c5b543bf8c6a 0xb460ec82d08787 0xf621e2c07f0d7d 0x2d821e3c5ef0c6e) (w 0x344c01943cb8472 0xfd63ac886287e7 0x96c02483711891 0x25ec23783b10f6e)) (q (w 0x62c6784049894a 0x62e01989cf088a 0xfe6192842b0829 0xd8423789070739) (w 0x23a21fdc46d08d2 0x6e447444058056 0x31467982df1322 0x1d940418b6b035e)))) (q (q (q (w 0x33d447441b98d7a 0x1d6c0d288d6881b 0xb7c3b2840d0472 0x2e3c35e41b98372) (w 0x163466286fa881b 0x101416182390ea6 0x13bc3b287e10e8a 0x2c5c202441f8b1e)) (q (w 0x178a212c76505be 0xa8452041438286 0x1d9411b800d0b9e 0xb4013866a8543) (w 0x31c06285ce884f 0xa843b284270cb2 0xcc3b284270122 0xa8630985e68123))) (q (q (w 0x109e0488c0b0f25 0x11bc23e86950fa9 0x32406281b908d2 0x11bc23e872c8373) (w 0x5b4325842988d2 0xa6c01981b90e36 0x2443c980e101c6 0x1fec36e82af084e)) (q (w 0x5b606480c50f6e 0x5b42fb886f0851 0x109c07180c50192 0x1094182416d8f6e) (w 0x38c44786010066 0xa8410741b9855e 0x47420980d307b2 0x1f1c2b58431099e)))))) (q (q (q (q (q (w 0x20f432c80150226 0x16fc504819b0e36 0x1fec07087650b8a 0xb2437d869f0412) (w 0x38c019802b084a 0xa5c36e80910f26 0xa6c12f829d02da 0x1b7415780e10372)) (q (w 0x34e04887930ff6 0x3aa0b6c43109cd 0x14943be40eb85de 0x247c32e82ad040e) (w 0xc1402785b90ff6 0x174c40689750c02 0x1c6c0b08ce1018a 0x1f843a28071034a))) (q (q (w 0x5c437d82df0366 0x19620d2c7ef0f26 0x1df413282190156 0x170418282cb055a) (w 0x81c26a86671032 0x1f843a285b90cba 0x1fec48f82090eca 0x95c12c822d009e)) (q (w 0x13bc13c8285034a 0x1e4c16f81330366 0x2aac49b88d50fde 0x5c46068765126a) (w 0x1d9449a8aab05f6 0x98a0b8c171181a 0xdc42b5828719a6 0x24d43b28033009e)))) (q (q (q (w 0x97414f819e834b 0x8e42e7807104a6 0x67e07a803306f6 0x173a0dcc2c9176d) (w 0x261466c420f84ba 0x97e15680e30eca 0xa4a132c5670525 0xf213cc2190436)) (q (w 0x96201ec76500e2 0x176401e856b0816 0x1f1c5b784a50caa 0xdc43b2849901c6) (w 0x69201ec04f0066 0x30341d8803d0aca 0x280c0008366807b 0x1414305861f065a))) (q (q (w 0x10cc23983871172 0x21bc25284a313de 0x181430388d30b7a 0x2472000c3b90c02) (w 0x103c071869b055a 0x26a41978286834b 0x1841b8803d0976 0x1fec0d280010f6e)) (q (w 0x303402785850df6 0x1f843d287930056 0x103c01984ef01c6 0x1844c78d12807b) (w 0x15a44c741a58066 0x6943db83b907f6 0x2c8403885cf050a 0xf458b8c950472))))) (q (q (q (q (w 0xf63b2803301c6 0x159c3db82810fdd 0x9f4156877d00c2 0x69607187e10f4a) (w 0x1df413c8c4504c9 0x1a6c5ab82ad0dba 0x30c2132c0e30eca 0x38c203897b08de)) (q (w 0x8b451c42858066 0x99412e80cb0596 0xa1432a88190b82 0x1d9409981a507a6) (w 0x1bec3c98585080a 0x8b602787fb0056 0x96415682790ef9 0x272440c80710d36))) (q (q (w 0x1edc23783610caa 0xfcc234846d050a 0x1d9407181a507a6 0x10143c9822d0b0a) (w 0x13c3fd802b0df6 0xf4c4378284834b 0xa9c182827d0c0e 0x38c3f087a5034a)) (q (w 0x1fec3c98585080a 0x12420341a5809e 0xac4182860710de 0x13c3fd8b6f034a) (w 0xcc24c80e3080a 0x1c6a024c03d0f8e 0x1df435e8083033e 0x94c0148659163e)))) (q (q (q (w 0x325411c82a51642 0x1f8c01e87c70092 0xf63b2803301c6 0xdc419d8093075d) (w 0x696267890a8093 0x1f5418c84b31819 0x15643f18313007a 0xd1c06983be845b)) (q (w 0xf43ea87650fc6 0x38c0dc8caa81a7 0x6e420686dc8373 0x1c6c01e87d50fc6) (w 0x1d82069c79301a6 0x2b3432c875909b6 0x1df40698a8706e2 0x13c6068567083e))) (q (q (w 0x1f543b287e3045a 0x3aa069c1a5007a 0x1d940698239141e 0x236c14489ae81d7) (w 0x1d9411c80eb05aa 0x34c01e87d50ace 0x20341df85e481d7 0x97c335860100e2)) (q (w 0x1f542ac87fb09ba 0x1ff404881a5007a 0x34c3b280eb0796 0x34c11c88850efa) (w 0x3032069c0330eca 0x33743ea40eb8796 0x4cc10741a5807a 0xaac0728cab12a6)))))))) (q (q (q (q (q (q (q (w 0x26f431a86dd0e36 0x1d9404884250d7a 0xf43ea803301c6 0x1c6c1cb86fa8123) (w 0x26f40e981d90dba 0x109435e803d0faa 0x24604887930066 0x24d40198c4101d5)) (q (w 0x694048876501a6 0x26ba048c03d0faa 0x27429b837b02e2 0x20fc40e83cf162a) (w 0xf6c1a286030956 0x15ac182843b0492 0x38c21284b311ee 0x1d9406989350fde))) (q (q (w 0x1f543f189810ada 0x24d43b280eb007a 0xcc14b82ad01a6 0x76c35e409d8122) (w 0x20644c282ab0dba 0xc941d8839b0c5e 0x25f43db84a70956 0x246c53f8a5306c2)) (q (w 0x13c4c08239154a 0x24d43f780e30fc6 0x2443b2803301a6 0xf43ea809d0ff6) (w 0x244030877c8123 0x10c45f18a3c813b 0xfac5c786dd0566 0x1e943a2831f079e)))) (q (q (q (w 0x34c3f780e30fc6 0x24741d8809d0f6e 0x127423e855d0ff6 0x15a4019803d0faa) (w 0x21120b8c0910efa 0x18ec194850306c2 0x1f5423e8171062a 0xc942b483b1007a)) (q (w 0x2743db87ef123a 0x1df42ae80d3123e 0x13943a5409d8122 0x1fec21186dd084a) (w 0x23dc2ae84a7139e 0x1f8c04e803308fa 0x1fbc01e87d501c6 0x2443be80d3126a))) (q (q (w 0x1d940758032807b 0xf601e80d3126a 0x1a82048c47f0955 0xf0c350409d85a2) (w 0x1b22069c1590132 0x34c52686a10c6a 0x27636b809c81a7 0x2034300813f0065)) (q (w 0x20645cc835481c7 0x38c0ce8033027e 0x1624366809d194e 0xf406986c50266) (w 0x103c56989290ac2 0x1b642ad86df09ca 0x298c31d409d8aca 0x11f41248c7f08d6))))) (q (q (q (q (w 0x15842b4803307a2 0x158461a809d0ab6 0x34e24984aa813b 0xf2071c3030ae1) (w 0x2dac36440eb8abe 0x6962ab803c82e3 0x303c1a6814702e1 0x5c636a81b316d2)) (q (w 0x69a0dcc5610079 0x33c23441a781fe 0x11f411f82750196 0x39404e40cb8006) (w 0x83e23e846883b7 0x178a0edc1db1671 0x21c35f422d82b2 0x2dc435f408784ae))) (q (q (w 0x9461e2825084bf 0x2c1464a82f31701 0x1c1412882130052 0xb7412f885305b2) (w 0x189c10c82508427 0x94616c80090426 0x97e1288a130cf9 0x1c7404b819f0f91)) (q (w 0x24b463f81c5192a 0x83c2cf86fd0fae 0xcc5c484fb0ea6 0x84c49a80870fce) (w 0x19f4137877f019e 0xca043c25f04a2 0x84c49a808716da 0x22a44a6408785ba)))) (q (q (q (w 0x1c742b283d50f92 0x82410d80830efe 0x2c1417882530d7e 0x97438282d9010e) (w 0x3254038823905ba 0x25e11c8087141e 0x1afc03f815d0cf9 0xca04bc09700b6)) (q (w 0x34004800310a6 0x84e4fe803c833f 0x1a8c6538269195d 0xaea128c1b305c2) (w 0x1a8c17081b30792 0x32bc128c251089a 0x206c26c425f994e 0x1eec2c187b484cb))) (q (q (w 0x2bdc2c187ec84d3 0x1a82137c269064a 0xf213cc6a50376 0x158c01e427d87c6) (w 0x9b6136803c850b 0xf2143c5170aa1 0x14bc01e428990a6 0xa7e298803c853b)) (q (w 0x9da150c52b0079 0x151401e42778a2e 0xa9e1ef803c854b 0xf2159c51707d1) (w 0x14cc01e42bb87ce 0xb86296803c8597 0xf2181c5170ad5 0x25cc01e427384e6)))))) (q (q (q (q (q (w 0xcb628b89668627 0xf2197c5171269 0x145c31d433b93da 0xca628b8328868b) (w 0xf21a6c6410079 0x145c24e435594da 0xe1e28b8a5a86f7 0xf21cbc9090079)) (q (w 0x145c50b43bf94fa 0xf4628b8c0c878b 0x8ba1eac517189d 0x145c603422f8a2e) (w 0xf8e28b8b6e87bf 0x32221f3c51714e5 0x265401e43e98a2e 0xfce28b83fe87d7))) (q (q (w 0x1bc21ffc4390079 0x145c3a344058a2e 0x103628b8a408817 0xf2019c5170065) (w 0x145c3e0437986f2 0x8a628b8228883f 0xf2015c5170055 0x145c0c5434b8696)) (q (w 0xda61b4803c8317 0xf2212c517131d 0xdbc4a3403d872a 0xe560a0817a86df) (w 0x26d2213c15b1561 0x10341b4442984fa 0x15a4393442d8472 0x2c7c08688ec885f)))) (q (q (q (w 0x56c213842f033e 0x167c12682fe885f 0x15940c1832f0962 0x67c1b4875b18fe) (w 0x60e0ad842712da 0x31ac21680330851 0x109c21782970306 0x19da0c1c4ff02b6)) (q (w 0x1ddc21e87810716 0x9363bb843d090a 0x22cc2248577027d 0x128432a80331032) (w 0x32dc3b9842308de 0x32dc3b981c50eee 0x16043c042ff8eee 0x1ba412682ff0717))) (q (q (w 0x208c5f58032849b 0xbfe2c087810eee 0x1dcc1ae80010edd 0x161c1228beb130a) (w 0x1ddc3b687750066 0x1e043bf824d081e 0x60c38381b70b02 0x93617f85770dd2)) (q (w 0x16040198beb0f01 0x2643bb824d087a 0xd74019424d8746 0x1ddc4bd876f0816) (w 0xbfe237824d0846 0x16e422783231799 0x8e412b82b100e2 0xd743b78099130a))))) (q (q (q (q (w 0x1c943ba877f08b2 0x13421187770eda 0x2d4c3bc42b18932 0x8e412b8a0f00e2) (w 0x109e1dc83238132 0x1dba205c40b06b9 0x243c390840b084e 0x1dac01982b11286)) (q (w 0x192c40c88d30b12 0x1343bb82ff0caa 0x714374846f049a 0xbbc39042b18dd2) (w 0x8e420f8323162e 0x192c46983b90132 0x71401983a30942 0xac4211824d009a))) (q (q (w 0x121419442b18dd2 0x1dba177c31906da 0xcc177835d0562 0xca2158c777049a) (w 0x2a4217fc46707fa 0xff415980cf09ee 0x26344be892d070e 0xcc1d1818b06f6)) (q (w 0x1dcc23e82ff0eee 0x1c1a0c5c24d0562 0x11a449681330336 0x70450281b107a6) (w 0x11f402683a30aee 0x8bc4e786cb0efe 0x1ba42118777070e 0x934158877308fa)))) (q (q (q (w 0xbbc019418b8316 0xac43b9818b12fa 0x62e1c5824d0eee 0x1aaa117c1d10aed) (w 0x62c3bb845107ae 0xacc06782da849b 0x91456384f712fe 0xe1c17a81511636)) (q (w 0x934249802b0066 0x9360c585810f02 0x7360e6814715d9 0xcc3c08b5b0131) (w 0x62e0c5802b0b02 0x124c158c1c10dd1 0xbfe36581c70ee6 0x1ddc0e282b50ee5))) (q (q (w 0x1d42191c2ff056b 0x1062194c27f16d6 0xca41c180ff02f2 0x2820bcc777092e) (w 0x1d74194838300fa 0x1ddc24b804102f2 0x1ba424986ab1992 0x1060d982ff0646)) (q (w 0x2863bb8b8f1991 0x1f413f82eb0e4d 0x27c04dc09b00ee 0x19c04281ae82f3) (w 0x141c053809b02f2 0x2f445eb87208137 0x26c01a803f04fe 0x10602081b30142))))))) (q (q (q (q (q (q (w 0x10602082b50dd1 0x26e02082b10d95 0x1ddc0e381cd0ee5 0x26e04d80410d96) (w 0x1b2c04d81bb0e0d 0xdba020c6ab0082 0x1aac0e086cb0eee 0x26e37481c50ee6)) (q (w 0x29a050c9d70ea1 0xe0c66441798366 0x6cc0ba80d50e4e 0x3322158c09b00ce) (w 0x6cc1588127010a 0xf22158c09b00ce 0xe4c15889cf17de 0xac604d81b30eee))) (q (q (w 0x5e60d98179013e 0x1f603b807d0e4d 0x2df40bc80d51992 0x1c9a15ac7770136) (w 0x16c06282eb804e 0xac415a8ce9024e 0x5e404d81b30eee 0x332411389ce8563)) (q (w 0x1ddc0428727018a 0x49c01381310136 0xc4a113c1790366 0x17c02d81190316) (w 0x9c113800d00ee 0x5e40d98131024e 0xac403380a880b7 0x1d42093c1b30136)))) (q (q (q (w 0x354093872700fe 0x16e04d817900b6 0x2b945f4828b0495 0x48c67281410352) (w 0x2df46644125824a 0x6cc3bb8125024f 0x4c602d809b0082 0xc640d987771a29)) (q (w 0x5e603e809e8283 0x6cc09881411992 0x332409281788263 0x6cc3bb8131139e) (w 0x49602d809b0082 0x1ac4e780a11991 0x48c04d8777024a 0xe0c39340a180b6))) (q (q (w 0x21409480d502ea 0x26c03380a10366 0x48e04d8777024e 0xbf40a682eb013d) (w 0x6240c880c50516 0x1ddc14c848d11fa 0x10604d80410366 0x33240428077013d)) (q (w 0x48409181b30082 0x3454664404180b6 0x6cc3bb808500b7 0x1d42020c1230082) (w 0x6cc04f804100f2 0x48c04f40418246 0x1f402d40798366 0x36c091877700f2))))) (q (q (q (q (w 0x6cc020812901aa 0x3322020c09b0142 0x26c3bb8b7d0a0e 0x1e614582c080b7) (w 0x1f63bb8b7d0135 0x6cc664827f0359 0x16c02080350136 0x1c1a020c6ab00fa)) (q (w 0x10436581bb039a 0x1dca02dc09b0eee 0x104365805b038e 0x16e0ec8b7a8083) (w 0xf241fe875d158d 0x191203ec77700b6 0x3ac2bb8305103e 0x1f405f834b05be))) (q (q (w 0x2df458980410792 0x93416881d90532 0x12b202dc77700b6 0x1aac0ec805b08fe) (w 0x1641c885a680b7 0xd0c37e405985ea 0x216247831e80fb 0x26e37581c50f11)) (q (w 0x26204fc2310bf9 0x70437a40a18286 0x70436441218dae 0x6cc0538083076e) (w 0x484579835b0792 0x22046498351194e 0x12241a8848b0242 0x103446081ac814f)))) (q (q (q (w 0x4860ab83c50c1a 0x21442f81a703e9 0x48e24581b303fe 0x55c57f82770241) (w 0x29c0d989a70246 0x262090cb3d02f6 0xbec092caa7107a 0x3e447781aa824f)) (q (w 0xa1c09381230263 0x2f40908223057a 0x7fc0428453008a 0x122c05381b3167a) (w 0x2a7c518404582f6 0x2a9c09280bd843e 0x1e60fc81fd00f2 0x4940fc81fd0179))) (q (q (w 0x1e40238291154e 0x11a03cc1f903fa 0x11e0fe828f052a 0x11c08080f900f1) (w 0x217c1ac828d01fe 0x122c102808508a6 0x6cc053817b008a 0xa3407f80470482)) (q (w 0x217c1ab81b306b2 0x122c102808508a6 0x116053817b008a 0x11e100813103ed) (w 0x95a03cc009034d 0x11c04c80890462 0x114c42f835900f2 0x1141008203010a)))))) (q (q (q (q (q (w 0x5ec24580a70366 0x26f417c40458d46 0x1166578045014e 0x1aaa023c20f0159) (w 0x22d203cc77706de 0x22d41d64085809e 0xf644fd81a50c96 0x18e41b3830f06fe)) (q (w 0xe7c00c80510c4a 0x1043b687251002 0x126427781b9009a 0x2144bd40518772) (w 0x10402888d30c96 0x13407684990372 0x1e43b940418372 0x6e40c9898d0082))) (q (q (w 0xc9407587788083 0x10602081b9009a 0x2c3a028c1570789 0x7ac26581530e0a) (w 0x137401982390962 0x159c0288215043a 0x14604c8033118a 0x1e612982390065)) (q (w 0x2160aa81590e55 0x2262056cc1b0349 0xb5c3ef40bd88fa 0x131c604858301db) (w 0x80c0ff874f0996 0x306c0dc4101840a 0x48e0c180988243 0x4b205ec0bd0201)))) (q (q (q (w 0x13342d18203040a 0x2e0a080c8990996 0x1cd43bb81258296 0x6940dc82850fce) (w 0x71444c846f05be 0x13342d182f50dea 0x40405e87cf0996 0x161c101820503fe)) (q (w 0x132c263810101da 0x7fc10180ad01db 0x3b460d40ad840a 0x40610181ff040a) (w 0x6e441a85830fbd 0x3b43a783170202 0x1ec4102820303fe 0x2f43e783b10772))) (q (q (w 0x4962ca8124824f 0x1ddc5f68597105e 0x6e414287351676 0x3b43a780bd0f9e) (w 0x8140ff80ad0fce 0x7fc0768c1b0406 0x49a056c203040a 0x2b6056810101d6)) (q (w 0x7fc0768c1b01d5 0x4aa080c2050406 0x1cec16080d501f2 0x2cf44c889f90526) (w 0x7140e386f50dae 0x7fc10288f50896 0x6cc05e87cf0406 0x48408087e7015a))))) (q (q (q (q (w 0x81410181ff01da 0x264445e888a81db 0x71437a8b3d13f2 0x7fc18b82050896) (w 0x1f3c18e831b0406 0x2b605681b3017a 0x1574056845b057d 0xc7418b80ed0ab6)) (q (w 0x2abc4ed40ad817a 0x3b60708634817b 0x242080c0ad171d 0x22fc39c412183b2) (w 0x4ae1f48284824f 0x262096c9050825 0xb41d44131946e 0x1840648119005b))) (q (q (w 0x5061ba80988233 0x5040f681f10a01 0x32449c8371004e 0x9f2013c119083a) (w 0x9e08c80270066 0x32408ccc6b0131 0x27c10d808c8283 0x4ac04a89c104b2)) (q (w 0x32404a8a370a26 0x26401381150222 0x9c0898140811b 0x27c0458b9a813f) (w 0x19604f8065004e 0x194064802d022d 0xb7c0ee402d811a 0x3fc1b9811880cb)))) (q (q (q (w 0xb601380c9005a 0x32434480ad144e 0x8fc13a408b804e 0x262046c0031802) (w 0xb6013802d1316 0x564016802f03c1 0x9c064808b02b6 0xb60e48142804f)) (q (w 0xc7a017c8650131 0x2b4420408b815a 0x326056887e813f 0x208a07fc0ad10f9) (w 0x2b442e4111815a 0x45e05688b2822b 0x20da095c0ad12b1 0x2b40084141815a))) (q (q (w 0x3e056800e8023 0x1942005c0ad0015 0x2b43ae4143815a 0x55e05684828297) (w 0xefa0bac0ad144d 0x2b44a54179815a 0x62e05683c88307 0x2df20c8c0ad128d)) (q (w 0x2b459741a7815a 0x7d605686a883c3 0x2c0a0fbc0ad19d5 0x2b467e41f9815a) (w 0x7fe056869683fb 0x211a101c0ad15d9 0x2b42004205815a 0x76056801c842b))))))))) (q (q (q (q (q (q (q (q (w 0x2bc210dc0ad068d 0x2b4168421f815a 0x89e05688208447 0xfd2118c0ad0775) (w 0x2b401e4241815a 0x92e056835c807b 0x732126c0ad06dd 0x2b406141cd815a)) (q (w 0x2b605687688187 0x9d63cd80f51879 0x1e8413fc9e70f4d 0xc3418380eb034a) (w 0x1e7408086ce850f 0x6fc0dd828b8d5e 0x1b3c060879c851f 0x5b4211842b0e16))) (q (q (w 0xc2c183841104ea 0x98c0c140c18f36 0x198c0d2827e8307 0x23340708b910c7e) (w 0x1e6c3d0830d060e 0x30213fc7550372 0x1ea4060c9e711ba 0xc1c02785850f4e)) (q (w 0x56c148c783061a 0x9fe0dc87a104fe 0x9d431f8663050d 0x9fe0dc827f0e16) (w 0xa1e01983711549 0x16243c142938eaa 0x9fe13f832f0526 0x9d461e80ed0e15)))) (q (q (q (w 0x6e414840ed8eaa 0xa463d087830b12 0x1e9c1d884e51089 0x140c0a0855b094e) (w 0xf2c2588beb08fa 0xc1c0dc832f0066 0x1d543cc87a10612 0x279c2ad87a68527)) (q (w 0x1e74400862912ea 0xc3418483070526 0xa4413f87990f42 0xee40e289068527) (w 0x12243ce86ed1002 0xc24183846f08fa 0xa661ff8002852b 0xa5414c80c10f4d))) (q (q (w 0xc1c3d185830f52 0x3b435740c1861a 0x18b450488010f3a 0x9fc3cc8309060e) (w 0x54c1b440ed8526 0x1c2c638808f0bfe 0xe84314889d04ea 0x1d54184866b00e2)) (q (w 0xa4c148827f0f32 0x3b433284d90412 0x3043d08307061a 0xa4c13f87990f42) (w 0x136410480790522 0x1e8414880ed0cca 0x1e63aa830d060e 0x18ac15588010515))))) (q (q (q (q (w 0xa3c321863f1436 0x144385827501ea 0x1e418483070f36 0x15943aa8297083e) (w 0x8e42c087a900f2 0x1d542c487830066 0x17fc01c8b7280a3 0xdc42b288cb07ce)) (q (w 0x8e402887990166 0x160401987830f52 0x3ac03c87550b12 0xa143b6403980f2) (w 0x2c8415140518072 0xcc3c18239118a 0x1db402887550b12 0x5740f540398072))) (q (q (w 0x14610c8b6d041a 0xee4366810107a9 0x2b841ef82b71372 0xf442c487290266) (w 0x18b433385d90702 0x135c61686651412 0x31442728209064a 0xf7a03cc039009e)) (q (w 0xf0c36683d31a1a 0xf442c48101041e 0x19b2059c04f18a2 0xee442583f90032) (w 0x1e405983d507c6 0x18b45048687185a 0xc9426b86651016 0x15a46288b5d09ca)))) (q (q (q (w 0x1cac0278c8b0156 0x82410c80510e52 0xcbc5b6858909de 0x27ca00cc039099e) (w 0xf5203cc2810a36 0x2ae02784cf01e6 0xf841a28af504a5 0x2ac23e820f019a)) (q (w 0xf4402785890e56 0x294457a8ab68167 0x15a419682b30b42 0x2423e820f08d6) (w 0xee427280788183 0x26c05e83de80f3 0xf8c03c81b3037e 0x13c628858907aa))) (q (q (w 0x18d4616407996ba 0x3040158331148a 0x322c00c800900f2 0x1b3203cc3d10ad2) (w 0x6dc35681010102 0x55423e86eb07be 0x2cc055813310e6 0x15a45ae80790e56)) (q (w 0x162402783d118a2 0x64267832f16da 0x12b200cc019118a 0x4040648059079e) (w 0x26202cc493132e 0x1444624079992a 0x6401940818066 0x204030cc4b00c2)))))) (q (q (q (q (q (w 0x20604c8567065e 0xf2a055c3cb0131 0xcc1e88565065e 0x14742f940b38132) (w 0x6f405ec0d70942 0x30ca060c2af01ca 0x8746478c4b020a 0x15a41d182590d5a)) (q (w 0x322c0278c510b12 0x30b2024c0330092 0x1624024878903a6 0x2640d781b31186) (w 0x16244618cf7010a 0xcfc210404980e2 0x3261a28387062a 0x45c0a5834f0841))) (q (q (w 0x8941f280a30192 0x162455a82590e56 0x2aac0378565009e 0x13e41b882290056) (w 0x32601980b30976 0x44412c84090841 0x1141ea81050d9a 0x7e44ad840508be)) (q (w 0xdc464586ad0192 0x8a4015807109f2 0x12ec55585690746 0xcc2b28c4b0166) (w 0x1624024804f18a2 0x1144d083d48193 0x28c0c5804588de 0x94645824908d6)))) (q (q (q (w 0x2bd41108901148a 0xac059825704b2 0x13c6288c4b09ca 0x106c09540258a06) (w 0x112051c371075e 0x1cac57a80cd159a 0x1ab40128ab504ae 0x32428180a31916)) (q (w 0x312c55584e500de 0x15a42b282290976 0x13c62880710166 0x162402480330056) (w 0x11ac0668160804b 0x3bc0128098808b 0x7ac66140258066 0x5745d5406f80e2))) (q (q (w 0x9401980c700de 0xf5421b80c080df 0xe8c3848c3308de 0x43407e8469041e) (w 0x1cac1f280c5021e 0x2cc2c4804f18a2 0x62a037c02500de 0x8fc13b40c187b6)) (q (w 0x945bf806e818f 0x129c0608062804b 0x18e006847d048a 0x16ac1048135112d) (w 0xb9c2d882551246 0x18c1ea80011706 0x322c0db80750d5a 0x238c19c80b90746))))) (q (q (q (q (w 0x26411d8b6d065e 0x103c2c385810e12 0xddc02580710166 0x13c6288033004a) (w 0xac375878b0e52 0x2f2025c0390b12 0xe8c15783d51822 0x30cc2378405014e)) (q (w 0x40c193885701c2 0x314402581590092 0x2cc2c48033009e 0x2e92024c02500e2) (w 0x57c53584fd0b3e 0x941bb8049047a 0x9e2012c0b30066 0x328c024cca70446))) (q (q (w 0x18e1ee80d08097 0x7940f48be70e79 0x1b6036894c80df 0x2daa053c45303e9) (w 0x203c4a640bd8396 0x29c11840c19706 0x12ac24686b6814f 0x29e0eb80a7095e)) (q (w 0x185a002c0390009 0xe42d540c98072 0x3b601c813c81a3 0x2d2086c0391631) (w 0xe449140b58072 0x45e01c8bcc821f 0xeca078c03901e1 0xe40e1412b8072)))) (q (q (q (w 0x6e01c801a827b 0x5aa0a9c0390c21 0xe400041618072 0xe655582a88003) (w 0x9c441d837302e9 0x5d65e4830482d7 0x6f607a889f13e1 0x7c40b58b73183d)) (q (w 0x1c7a066c0cd02d6 0x11a20e1c7d9037e 0x147c2b941cb84fa 0x159c03041d7855a) (w 0x26410c88c5050a 0x104c57584a083cb 0x180430388a310de 0x1ee415786d083d3))) (q (q (w 0x96c1b880cc83d7 0x20c04a86b083f3 0x83607c89d68107 0x279210cc1bf0e11) (w 0xa32072c2af01ca 0x6ba10ec107006a 0x23c04c42218366 0x44e0898221011f)) (q (w 0x4bc1af855b0075 0x11242b48335043a 0x21440838157006a 0x44c0d98ca3195e) (w 0xec05684ae8077 0x2f4c0a0403b8366 0x12a42228ca704f2 0x55e08981b30076))))))) (q (q (q (q (q (q (w 0x1ac0ab80370045 0x11040a08ca704f2 0x44c0d984a9088a 0x2f4c08840238076) (w 0x214401a8caf0366 0xde08980231946 0x22c00583351205 0x36c054806b00d2)) (q (w 0xdc10e8129025e 0x32bc4288107006a 0x44c0d980231946 0x8e39887d08017) (w 0x12aa01bc2190f11 0x2144351844503ea 0xd6408981b304f2 0x88c653403b8016))) (q (q (w 0x44c01d80351946 0x12608980488077 0x6cc02484450121 0x24406f84aa8123) (w 0x41c222828d0252 0xec00481b30092 0xb0455a80988093 0x4bc10e85690ab6)) (q (w 0x328c01d81b3020e 0xee089804910a2 0x246657802b0371 0x32bc58d81130092) (w 0xec21f809f0296 0x44c00580491946 0x27422281208017 0x2c32481bb0026)))) (q (q (q (w 0x6cc22284aa8077 0x90a024c09108fe 0x19c0c480dd0806 0x53c55e804904f2) (w 0x2440d9847f0076 0x944653403b84be 0x12423f88ea8093 0xee048803b07ca)) (q (w 0x12bc23c818b1925 0x324a024c1b30956 0x12421d80ad03fa 0x6cc0d581031356) (w 0x2465268cd48093 0x19bc0e08013013a 0x2c0248159028e 0x212024c1b3119e))) (q (q (w 0x12413e800b0b12 0x70452681aa8093 0x6cc467800b0cde 0x21845278c92813b) (w 0x12410181b3013a 0x2440b840498366 0x2c39c81c70026 0xec02481b3119e)) (q (w 0x4c0d980a08027 0x2f8439c40138076 0x5ec08181a900ee 0x233c005801306a2) (w 0x4e01d80490366 0x5640a38be11241 0xec46780490026 0x262009c00b0366))))) (q (q (q (q (w 0x18d404c403b955e 0x1bac0db87088093 0x61a03bc02b0b12 0xb6a048c0d905da) (w 0x8d410a809d84ee 0xbc40c08127029a 0x6cc10081fb00d2 0x32bc65180130016)) (q (w 0x2a2034c1b910a2 0x27408484470296 0x6cc0098091031a 0x16040dc409d807e) (w 0x32bc00982f50386 0x340dc8851013a 0x32bc0a68091001e 0x1a40d980131946))) (q (q (w 0x244007803f00ae 0x328c00981b3029a 0x360348851195e 0x624008803f03ed) (w 0x52407e80d50122 0x2c0d9800d024e 0x21446578ca30026 0x9ac031400d80d2)) (q (w 0x106401f808b0022 0x30c0a480fd01aa 0x19c03581270222 0x32bc4288069001a) (w 0x4c00581b31946 0x16408086a28017 0x2c00981b30096 0x2c05981b88017)))) (q (q (q (w 0x361e280988017 0x2e00981230015 0x3e54a838902e5 0x3c13983890421) (w 0x32a435d81c50df2 0x12640018033194a 0x9c0d7400f8366 0x18841b34013812a)) (q (w 0xc840b64005800a 0x3dc279864a807f 0x18044c2404b935a 0x273202bc06d101a) (w 0x12243794059827a 0x19e036809880c7 0x104a034c5c31479 0x20742dd889d03ae))) (q (q (w 0x1b600c809880d7 0x21a048caa50131 0x27633e823702be 0x10607a80410edd) (w 0x27e4fd84070f71 0x2d72050c4330191 0x1ab2054c0f50372 0x21bc27040ad8202)) (q (w 0x61dc86070002 0x34432a807513a5 0x4dc09a89fb021e 0x10d408b407582ce) (w 0x282059c53913d2 0x197c05d8365086a 0x1d4059810f00e6 0x2e0c17385b90b62)))))) (q (q (q (q (q (w 0xac375800100e7 0x13bc2c785670ed6 0xee43ca87290f16 0x16241e887850f12) (w 0x3d4035407581d6 0x10ac203864d0746 0x1ae237856516ba 0x1ac066833d0131)) (q (w 0x21d4379406b86e2 0x2d7407a8cef05ca 0x26419e80cd0aca 0x1e243b9881504c2) (w 0xdc42b38c5100d6 0x1e5a035c0eb00ea 0x39203ac47d0b02 0x1b340d882f712e2))) (q (q (w 0xf4407a810115a2 0x1dac05c80750d5a 0x31442b28b5d0b12 0x1ae075806b0102) (w 0x11ac022896318c5 0xdc423e80ff044e 0x16140e1407582d6 0x1da040ccaf0912)) (q (w 0x1ae075806b0326 0x9e2050c0eb0066 0x29e0d980a713b2 0x1daa030c0610131) (w 0x1bac000806100e6 0x163c3c283b90056 0x1ca43c58c5109de 0x91c00e40738142)))) (q (q (q (w 0x13e401580450902 0x1cc120816b06e2 0x16240508193065e 0x761e8803307aa) (w 0x1ae2039c3010b49 0x92c03a40b38202 0x76c5338a1a80eb 0x645b683a3008a)) (q (w 0x10c5fd86910132 0x1d40158589065e 0x312c0c980330452 0x10142d285370b4e) (w 0xf4416f80ad07a2 0xcac25340198b12 0x15d429b84230b42 0x181440e85bd162a))) (q (q (w 0x10e27283050c06 0x6402180610171 0x1624625840507a2 0x6600e80a118a2) (w 0x7640c589971871 0x7624981010446 0x11610786c70de5 0x2732031c47d00c5)) (q (w 0x10ac1dc844f0332 0x2ee1c6873e815b 0x1baa061c0190509 0x1a441e9801b0d8e) (w 0x3d42158be5025a 0x1b344de86ac8193 0xf4c4d2801702f2 0x3243c4820f0196))))) (q (q (q (q (w 0x30c3b580b909ca 0x1e5c3c781b916ba 0x4cc00c80a10f2a 0x34605489528193) (w 0x34206acb850dd2 0x2fe3ff80bf055a 0x18fc3eb862b0cc1 0xc9435f84170202)) (q (w 0x2edc07a87b90dbe 0x1fc45fe877f06e2 0x154c27040d186c2 0x228c40c864b1706) (w 0x36621581e70c86 0x1dec58082ad1465 0x36621580d906e2 0x1040ee805b0ee5))) (q (q (w 0x34406c808d06e2 0x72c1cb83d316ba 0x2fc24486c708d6 0xb2416380c301aa) (w 0x4cc064858b0272 0x16e00c80a10326 0x1b62039c2df00e5 0xe12046c7d10166)) (q (w 0x13c453a40b3896e 0x58437e40bf8782 0xed41dc82668193 0xfb408087d7013e) (w 0x6f445089291792 0x1e543bf83250166 0x30c05087e50fe2 0x192c2ea862b0732)))) (q (q (q (w 0x34602d819b101a 0x1e243b988150165 0x1cc0c8817481ab 0x16e2039c7790d96) (w 0x229c3c5860f04f6 0x1cc1568b830166 0x137c06a847d140a 0x1804325806f01a2)) (q (w 0x174c406881d12ea 0x6e45ae80410336 0x30c02d80a10732 0x322039c4ef0032) (w 0x1d243f2846f0912 0x24c6158cec8193 0xf4c1b880cd0132 0x1c46154093907e))) (q (q (w 0x20fc1e98093082e 0x11f406487d68127 0x27c42e9889d0126 0x1ee40dc8b5d01ea) (w 0x2ca064c7950efe 0x1dbc3c289310082 0x2d7c5c140cd8032 0x1dac05c860f17f6)) (q (w 0x174c40e878b0e52 0x1dca068c80d0c02 0x24c237847d080e 0x203432585d3113a) (w 0xab405940938336 0x2840cd80d10126 0x7e2049c4ef0032 0x101c270846f0762)))))))) (q (q (q (q (q (q (w 0x1d65c5807481a3 0x16b4355803d0409 0x17640ce80711596 0x1d43b980d10caa) (w 0x3341b8809301ea 0x1cc06481b916ba 0x64061805b0142 0x229c5ae40738326)) (q (w 0x300c0dc825d055a 0x2ca049cbfd0006 0x1ffc3c082ad0152 0x30c04980730f2e) (w 0x26202dc01900b6 0x14c002407380fe 0x165a983a106fa 0x35a029c0190371))) (q (q (w 0x1e243c38597024a 0x61203fcb5d0f2a 0xa9c00b808b031e 0x11ec23f846907a6) (w 0x1acc0868638802f 0x87c5a288c70416 0x18040388643111e 0x2e0c06081350036)) (q (w 0x1e4400b81690dd6 0x14c5ae80f500fe 0x6402d858f0266 0x2843c787950e52) (w 0x5e06180b90ed6 0x174c2ca881d17f5 0x2d7407a89f1070a 0x1dac05c801700a6)))) (q (q (q (w 0x161405080c300b6 0x4043cb401780b6 0x1aca00cc6ad0d9a 0x1431c8629113a) (w 0x6540cb813b01da 0x160058807064a 0x108c1e981d5008d 0x21446518415082e)) (q (w 0x201c0c98023064a 0xba40d0401b8016 0x6cc00d86430bb2 0x64c4288ca3006a) (w 0x201c14280408037 0x14dc07140358016 0x18a4281881d0b42 0x38a020c39b108a))) (q (q (w 0x16f43438515127e 0xf4c20b863f1146 0xec4020836108ce 0xc9400280350036) (w 0x8c00588070f5a 0x1e242c58737198e 0xe5c55e8127002a 0x97c0db80631026)) (q (w 0x64c03b801f18b2 0x160508017037e 0x20fc0fc82a70409 0x31644288063000a) (w 0x1dc0df81b7003e 0x130a002c0170326 0xa8447b4015811a 0x22c44d801b8456))))) (q (q (q (q (w 0x31044cb80d315be 0x11fc0d980e7049e 0x102011c07704be 0x1394192846706c2) (w 0xec41d3854d054e 0x6cc6208101003a 0x97c23f800b100e 0xd40d38184806b)) (q (w 0x5403b825f0046 0x6ec0df8193000a 0x11fc05380a1002e 0x5c0c9825f000a) (w 0x5600d8a14800b 0x1ee200bc04f0009 0x3c3e9401b9922 0x22c01e8340801f))) (q (q (w 0x5b2011c2631272 0x30ec157803d920a 0x1065ae87950d9a 0x1ee40f5801b1279) (w 0x2540c1401b8f66 0x212009c3710026 0x11e46783bd07ee 0x47414d80b1078d)) (q (w 0x254051405387e2 0x16e19783030482 0x245202cc32500b1 0x1fc415780e900a6) (w 0x1bc02c80fb0db2 0x228c405881d0036 0x192c32685c70bf2 0x2d7456c84a50caa)))) (q (q (q (w 0x261c07d86d08037 0x2a545498c5e80a7 0x22404c4059845a 0x1be574809880c7) (w 0x26203fc8cd0131 0x250404c40898216 0x24e5aa8098811b 0x26204aca8f0131)) (q (w 0x2db404c40a195ae 0x29e62e80988147 0x262054c8c90131 0x1d5c04c40b183c6) (w 0xe601c80988167 0x262060c1770131 0x278c04c40318062 0x3261b180988187))) (q (q (w 0x262066c1df0131 0xf0c04c40d386d2 0x21e043809881ab 0x26204bc0970131) (w 0xb404c40d7997e 0x3666388098805b 0x26206dc2870131 0x2f404c405180a2)) (q (w 0x27604e8098817b 0x262041c0830131 0x83404c405780ae 0x4e009809881bb) (w 0x262023c0470131 0x2c403405980b2 0x1ec1b580228133 0xc444288081072e)))))) (q (q (q (q (w 0x2f94347886f01a2 0x1c2414b81b9009a 0xf7c38b84e50e22 0x6d2011c0050e3a) (w 0x127c04c80b507de 0x234c451886f12f6 0x13942ba86870d1e 0x10ac0dc870e80f7)) (q (w 0x8c3868cb300f6 0x1c74388870107be 0xa5c00280b70e2e 0x8c14b805a8047) (w 0x73c042823280b7 0x4146198c2d13f2 0x1e3c3c2802b0136 0x16c01185890f12))) (q (q (w 0x2342d6405b98a2 0x25bc040c1b906e2 0x4c2046c02300b6 0xcdc66a89f901f2) (w 0x5bc50086cd0d5a 0x2e5c42c40b58f1e 0x28cc34882c50bf2 0x6e4026842b17ca)) (q (w 0xfea068c2ad052e 0x119406fc1550576 0x1c419b803b0106 0x1bda041c4e501a2) (w 0xe941418655192e 0xa5c02d81b90036 0x2343d983b90046 0x23c06f865281a3)))) (w 0x1ecc1dc80d100e2 0x16c15680b50106 0x20e011808d01b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510960528475846183894695958282269),(1,1917106),(2,16644522015),(5,1761313),(6,842273196212314227),(7,128657893703713),(8,98967590600851),(9,1139539912233844895),(10,1139539913442173042),(11,1523743),(12,1013412179061719064),(13,185596643485740138844188248769158769763021243801853984),(14,9335169517713907490961),(15,138553499009120),(16,1008908581313396769),(17,74962071821772724402110519),(18,14429347855),(19,14161666199),(21,12483534963),(22,87421711753355),(23,113810192195738),(24,12215115830),(25,1917043),(26,5132063715993036289404727322271777),(27,1008908581716049953),(28,1058470169796780186),(29,10671505551),(30,299612924825390815511258259481),(31,12618469229269472436249),(32,614082943879771398753428652087),(33,626465670072868126606024441888),(34,1139526164781203484),(35,968376185204760634),(36,123705729663121),(37,20106906153539448682002546451022028822),(38,14362787926),(39,2039994),(40,1058470169796862119),(41,56829162284100301369451494536578220087),(42,15503540393),(43,71031291376486988984352799),(44,1135036309452349593),(45,626472621950224191823358615607),(46,138554169819160),(48,126456320942195),(49,10671480971),(50,6973414225657047810070),(51,86446866914381592246091807),(52,5131994359914411107110934664183830),(53,1117021915707818015),(54,1058459174411591783),(55,846779544618852486),(57,9731956871),(58,626468692756820480047160180894),(59,102265185525793),(60,15772115086),(61,2454453843504228107788048283402274),(62,1139547055636545569),(63,113810125045910),(64,1058472370161959026),(65,42041865986181010058583688659352346656),(66,837756952268292154),(67,9150620991289979781240),(68,824246153117810826),(69,14228750536),(70,626472621950224191824768483383),(71,10671480967),(72,129207784521915),(73,11342561415),(74,129207717453969),(75,1117021912754675832),(76,704545),(77,1008908581581832225),(78,9150620991288369004664),(79,106394622638942783038742560),(80,941364485729542287),(81,15772434571),(82,8634085150472828559449),(83,15771771019),(84,102815008735371),(85,138554237534395),(86,299610809168276972964153647131),(87,87971601784967),(88,8264857503134874009750),(89,15503335559),(91,1116992773749678110),(92,1116994974383554617),(93,9335151509913944686795),(94,87421711761553),(95,32342603034356209678860320),(96,102815008759953),(97,13892894865),(99,9335043393282626437235),(100,87421510426759),(101,1139539363686203574),(102,13892919431),(105,8670811972445465002098),(106,123705729695889),(107,102815814008966),(108,15771885707),(109,124258707005555),(110,87421443268753),(114,36572035410388216220696601),(117,1892466),(119,15772114959),(120,1012721392360838498943123038222),(121,1117019163707097185),(125,846820506821127387566534443087),(138,123709823385754),(140,932332543839125638),(143,12685107355),(145,14429937823),(149,1837523629186359375),(152,80273879416966),(159,1441281085924638752),(161,1139544861982859464),(162,139101778436253),(169,3689785710090689871906),(178,1917111),(181,1695883),(182,12618117929805699014681),(183,927843784329928762),(184,123155503128600),(190,139100771729565),(191,128655343976476),(194,138550948593688),(207,15705006227),(209,138552291049550),(210,2039922),(220,1761394),(222,26297162157928485549760538),(225,1135030262003892257),(230,15100797085),(238,4464382312055279190038),(240,98967590625448),(242,15772082311),(244,97021979058146242017361942),(246,94018043199622),(247,98416089710726),(248,124804368777350),(249,138554170064950),(255,1139534414675697817),(257,123705796829338),(259,194621209395299),(263,139103322128538),(265,842266599142613106),(267,1135035763990470687),(269,1139534414474371225),(271,129206509060238),(279,9150598470542459920441),(294,15100747921),(295,16912957584),(303,10604478497),(306,1292589724481404966),(308,138554170261582),(310,102816485367922),(311,9298212981920081043527),(312,1269899),(321,87421711753358),(322,1499250),(324,842271545871089778),(334,15235440754),(335,15235178610),(338,139104664330354),(339,14295916658),(348,2040042),(349,14161174642),(357,14161436786),(363,129758144512187),(368,134704335839346),(375,1139539912703975539),(379,4464630027627306311705),(385,1117019165787865203),(407,15436898419),(409,36573216047057575564541983),(411,10671497359),(413,8670811988389457387634),(420,15705006261),(422,111063224967282),(425,4543710409148386094868209466605594),(426,76472675608380615521681522),(444,8338874180054748971122),(455,138554170409056),(458,8264857502584648368161),(465,102266796138550),(469,13893066891),(486,26297162157928485549760526),(488,16912957555),(495,102265185525790),(501,842273747041992818),(505,70730056581745549841088627),(509,63474287563835883835883534),(514,123709890707571),(518,6899902032168378056819),(530,950359589014364275),(570,936862535436583047),(604,15705358563),(606,136355885244595),(609,138553901662310),(623,12987052816778589233184),(624,12987052816778589241376),(648,1135036313881641130),(652,12282290311),(699,136351656902713),(731,12550758539),(734,3481969),(740,12550774955),(751,1783493629810917434),(764,3547447),(775,1837536825339363386),(789,3481935),(793,3252579),(809,1035908187906162790),(816,12322888965331752706122),(830,1116972981198831736),(859,123709286916303),(867,139102315061402),(898,102816485294234),(924,1008886590141939808),(937,139100771664029),(943,87421443268750),(1030,3383583),(1033,1117019166458323040),(1034,1117015865104793657),(1038,3449209),(1043,13892706439),(1060,9150301218122102784120),(1068,1396182408629731366),(1076,36573806509514315025088537),(1079,3514721),(1083,1134987379708313724),(1084,6862904954082770862138),(1089,139102114128026),(1098,1544765462205054998),(1104,26599578080272879938953242),(1105,3383639),(1107,26296202859679909463449626),(1114,9150593984536427307062),(1118,720663362091032723),(1121,102815008735374),(1129,3383631),(1139,1035930179346415677),(1147,139103993348301),(1148,76473708738656327737770163),(1154,1544801199621603384),(1168,1008893738108371040),(1176,1117005969499996217),(1180,129206509420686),(1181,129207784038539),(1191,1053955573241077907),(1195,120960373448851),(1202,15906521293),(1207,13892837519),(1225,9150598488137598763160),(1227,123709823721632),(1239,139104597319868),(1242,1053957775351300234),(1243,6973675491067398676618),(1245,1053963273178300620),(1263,29319698112943136233275424),(1269,1657384043480358991),(1272,10551929453568162258970),(1276,87421443252359),(1279,3984965147614125834310),(1283,36573991003987097997140038),(1289,103366643761299),(1301,129206710657163),(1305,4464580488581496635424),(1311,103674724075314193145200672),(1316,138554371711148),(1323,116009148244110),(1324,14764630091),(1331,130305953980587),(1345,15772115115),(1349,1504255607157899278),(1354,87971601784979),(1363,1139544861848338604),(1364,130307833036971),(1383,138550948642846),(1388,1117015867252736089),(1408,1117021365884239977),(1418,1693419988130259000),(1435,15704998003),(1443,11409866894),(1448,9150688561780017922200),(1471,1237127),(1472,138555110015096),(1473,1441218405239021600),(1477,1035951623716331725),(1482,1360014),(1485,1392782),(1486,12550750363),(1487,11409776786),(1490,129205234262170),(1493,129205167079578),(1508,136351656837177),(1516,85771571142715),(1522,13872496536165609562167),(1534,136355146842232),(1535,128655343992862),(1536,16913350842),(1538,138554169868318),(1545,128658297012326),(1546,138555109621880),(1558,12483428467),(1561,102264782872600),(1565,9150548933144977547322),(1568,139103322112160),(1569,842273747645841542),(1571,8486466127797655748697),(1599,120960708993171),(1609,85772108693537),(1614,837755302798901281),(1617,123155906756641),(1623,123155906789409),(1625,927828391167139870),(1626,1392806),(1637,129758144315579),(1642,87421443293329),(1671,103366643785875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451723 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2b6402282e31465 0x4c4490875f0576 0x1b5456c803c808b 0x27e4022403d8f7a) (w 0xc9435a803d066e 0x1eb440981b90f7a 0xab404187890fa2 0x8c02d808d01b2)) (q (w 0x2a5401d8130808b 0x6cc0e38171015e 0x6ac66a83948107 0xf4057873901f2) (w 0x1f443d68813064a 0x2c04c82ad0106 0x36404680450366 0x6e400d40458046))) (q (q (w 0xaec1fd80710ebe 0x1ee41dc88490cfa 0x16c04680d90fae 0x1143ca82970046) (w 0x6c4fc86be816b 0x1ee41dc80b50372 0x8c02d808d0fae 0x6e0228795052e)) (q (w 0x71c19b828302e1 0x1f5c00d86bf00fa 0x20200dc023008a 0x8c00d896f07a2) (w 0x93c0e78058808b 0x68c2618869030a 0x8c02282ad003e 0x36404140458036)))) (q (q (q (w 0x6c0118045003e 0x87a00dc01b182a 0x1a9200fc96f028e 0x26bc37182a5003a) (w 0x11f402182df05c6 0x1c2400d8acf07be 0xa5c00280b70e2e 0xd400a83ce803b)) (q (w 0x11f46208075132e 0x6cc0058077159e 0x1438b801b003a 0x760e88058802b) (w 0x8e0b684311209 0xd65ec847d0085 0x11f449c8a3f007d 0x13401a86d9188e))) (q (q (w 0x74c35685890372 0xa5c0ff896f0026 0xab400d8015039a 0xfe02383028027) (w 0xc94020811b0031 0x139401f81b9009a 0x163c14b878f0f0a 0x86c0f888f68033)) (q (w 0xb7c021403f815e 0x55401f8b510b4a 0x11f44cb81150956 0x16240dc82ad01b2) (w 0x5400d80130032 0x10e27b84668083 0x2d441e98b9b0286 0x194c01f80fb011e))))) (q (q (q (q (w 0x18040aa84231146 0x2e0c4cb81150956 0x1043d988e708fa 0x642c481b9009a) (w 0x540e6829701b2 0xd2009c0130036 0x74c35c86ad055a 0x6c00a81cd0026)) (q (w 0x6604a824e8027 0x132011c3250045 0x68c01180358372 0x7427281850032) (w 0x130c15683d1052e 0x4e00a801b0026 0x16841fe80431735 0x264c5a8845d0142))) (q (q (w 0x12ac4cb8155007e 0x36423e8c41022a 0x5400981b30016 0x254649400b8036) (w 0x8c0d14019803e 0xab427281850032 0x6cc00d84c300b2 0x5400580130132)) (q (w 0x3145bf867c8017 0x36435f804901aa 0x2c002871d0036 0x21e405e400b809e) (w 0x8404d80af0d5a 0x11bc02540138366 0x30cc026846901c2 0x159452b80b115b2)))) (q (q (q (w 0x2cc098808501ba 0xac6168337014e 0x1e243ca80b90e12 0x2c14b858900d6) (w 0x2c03583de802b 0x6e2b2800a8033 0x30ec17b80e900d1 0x1014177821b1866)) (q (w 0x543ca80b907a2 0x6414b801b009a 0x162400940158b12 0x35200dc0150032) (w 0x327405786ad010a 0x540d980190056 0x21da00ac5890036 0x72401680af117a))) (q (q (w 0x54075800a8033 0x55403f400b809e 0x4e0098036802b 0x69400dc00b166d) (w 0x824061816e803b 0x17e4437885909c2 0x1ab45f286910d1e 0x304c27281b9009a)) (q (w 0xc12e8bfd0036 0x3ac02782970016 0x32a00fc01b0f12 0x7c010c00b052e) (w 0x4a00fc00b1802 0x2c600801f0042 0x5fc0a380bc8027 0x29435d8a3305c6)))))) (q (q (q (q (q (w 0xab4580800f0372 0x2c5fe858b17fe 0x4e002801b0026 0x74009801b01d5) (w 0x70c00c86fe8027 0x300401080128033 0x141ef400b8016 0x22400a81308027)) (q (w 0x1c1a00ac96f02d6 0x4c2ae8017802e 0xa1438340138016 0x16009800b000a) (w 0x4e142800b002d 0x2e5200bc00b0745 0xc200dc519011e 0x18400b400b8016))) (q (q (w 0x2a009c013002f 0x159c0098017050a 0x1602780050016 0x118c063400b8586) (w 0x14f429d81528027 0x20742de8b150a2a 0x4fc27286030c0a 0x1ee439787af0f5a)) (q (w 0xcbc16b85031262 0x945454017800a 0x19c419288d3009a 0x7627289eb13fe) (w 0xe7458a853b0255 0x2034469881d01e2 0x1343008603004a 0x1bcc40a8057027e)))) (q (q (q (w 0x1dcc38887cd0e6e 0x760028caf003a 0x5c00e8b9d010d 0x140c280836106e2) (w 0x2ac3a98caf05ae 0x5e0028a83065e 0x1bdc1568001027d 0x1f6c3d987d10003)) (q (w 0x32bc00b87790fe2 0x14042c7875306e2 0x2a0c277832f0156 0x47c16e4017800a) (w 0x209c0f8401d85aa 0xdc45cd834d0122 0x7e0028a830756 0x180440680ef01e1))) (q (q (w 0x1c3439786ef027e 0x1400f89310ede 0x281c19280348043 0x10ac19289de8047) (w 0x332c1b081b9009a 0x1401183b90a06 0x6e402b804c8047 0x143b98711102a)) (q (w 0xc941328066804b 0x2d1c0dc8209009a 0x8c3bf871d012e 0x2011c0051506) (w 0x8c3bc87f10fb6 0x18cc1038021004a 0x1d4c2ef860f195e 0x5c54184ef0b1e))))) (q (q (q (q (w 0x72000c00b000a 0x5c00080ab053e 0x32d2000c0051506 0x4541832f00a2) (w 0x60008285000a 0xdc4048832f003d 0x4c206400b800a 0x167c4ab4013800a)) (q (w 0x140098a13019e 0x2ac280801d0027 0x14541832f05ae 0x760148cb4802f) (w 0x157400b81a50001 0x299c47c40018002 0x5140be84890d8e 0x5e002815105ea))) (q (q (w 0xb7400684251369 0x1200fc0050e0a 0x2a0c002402184da 0x9614480048047) (w 0x12014c15d0009 0x56c002402b82a2 0xc61698004805b 0x1201ac2cf0009)) (q (w 0xb64002403785aa 0x10617a8004807f 0x12021c2dd0009 0x16dc00240458b92) (w 0x1261668004808f 0x12025c2f30009 0xd54002404f8676 0x15e109800480a3)))) (q (q (q (w 0x12006c00d0009 0x1bc00240598ea6 0x186515800480b7 0x12033cd0f0009) (w 0x2a40024069973a 0x1be1f5800480d7 0x1203acba50009 0xe400240779756)) (q (w 0x1f606080048073 0x12040c2d70009 0x31fc002407980f2 0x2160be80048107) (w 0x12044c40d0009 0xd24002408d86f2 0x25606980048123 0x1204bc0ab0009))) (q (q (w 0x21c0024099833e 0x26e3828004810f 0x12050c0d70009 0x36c00240a58246) (w 0x2a66218004814f 0x12055c8c30009 0x40194005813a 0x2aa417085a8813b)) (q (w 0x21424488830d8e 0x782020c02b0082 0x26404881ed019a 0x9415d808c810b) (w 0x404240918142 0x2a9a042c047008a 0xc402489b505c2 0x11c04280450006))))))) (q (q (q (q (q (q (w 0x2282057c001013a 0x2e04137842b015a 0x7cc1c78269180a 0x2140dc804d015e) (w 0x2740d28001013a 0x2b64138b9a810b 0x2740008003004a 0x6e2057c16b010a)) (q (w 0x29640de40b1813a 0x11bc3f883250cc2 0x18ac325809f09be 0x229c2ea880d1262) (w 0xc9405f409f93e2 0x1dbc3bd88b509ca 0x2ce026877f0ef2 0x32cc05b842b00f5))) (q (q (w 0x1c0438687170e3a 0x21c032803e80f7 0x1ec04f80f50266 0x134001825d0166) (w 0xb7c099803e80cb 0x205407a81dd06a6 0x1943b987110fae 0x196026800304ba)) (q (w 0x19203dc0bb08d5 0x27400080b1034a 0x162032c0af010a 0x3012020c25f0082) (w 0x2740008041042e 0x5c12f404180ca 0x5c2c181c2802f 0x1040328001001e)))) (q (q (q (w 0x1642c18018802f 0x5c12f8ca302c6 0x6940328001001e 0x60008165013a) (w 0x15c02180ad03dd 0x5e0188002801f 0x19a00cc0350005 0xc0a008c0110096)) (q (w 0xd60008031814a 0x36404a808f00f1 0x2345bf80248083 0x12e40b5807f004e) (w 0x401a802d0082 0x2b640648004804f 0x12e01680a50856 0x15dc02980e11129))) (q (q (w 0xf4c04780c90156 0x29402689b5004a 0x14e12e802d0082 0x38416f81e91705) (w 0x1c035800500b6 0xc01380b300a6 0xb402080990096 0x4052804d006a)) (q (w 0x1ad403e803c800b 0x20543d683251026 0x143b987d10fae 0x4052804d004e) (w 0x6b44a7803a800b 0x140d9802f004f 0xd4000802d0082 0x1b40278094800b))))) (q (q (q (q (w 0x5407987d102ca 0x14000801b005a 0x5ac04c8118800b 0x1fc5bf80010016) (w 0x144200ac001005a 0xe404084690b3e 0x1d404d832f084a 0xb4011804100ee)) (q (w 0x2e6a017c0010037 0x26401280a100c6 0xbc00080030066 0x241f981a4804b) (w 0x940168007014a 0x40028015005e 0x560118b9e8003 0x6002855d0001))) (q (q (w 0x26d2002c32f014d 0x9601180a107ca 0xf94041820f1491 0x7c04480810072) (w 0xca006c00d004a 0x34181401f8046 0x16002832f0002 0x14004801f0111)) (q (w 0x1adc23a808a800b 0x11e415384688013 0x2e2c4138008801b 0x3c25c81b90122) (w 0x4006816b0016 0x18414e80a28013 0x3400e8094801b 0x242006c02300f2)))) (q (q (q (w 0xb2c021400f808e 0x1400684b9001e 0x9bc1e681f2803b 0x11b402f8b9a804b) (w 0x15c02181ef003a 0x1400684b9001e 0x1440248002801f 0xa00ec9b508fa)) (q (w 0x782017c005001a 0x11401780210126 0x1a92010c005001e 0x840388073004a) (w 0x1c00e89b507a6 0x6e4026800d001e 0x7600080050012 0x1682010c24d1791))) (q (q (w 0x7ca012c47d00f6 0xb7c0128c050666 0x10c01f825d097a 0x1c4da801d010e) (w 0x6e4026800d001e 0x1600080050012 0x14003c01f00d1 0x2c00b8004801f)) (q (w 0x7603480048017 0x8c00e400b8016 0xbe0028017003b 0x169c17089651375) (w 0x9c401589b7135e 0x17201ac00308fa 0x7cc07288a70042 0xdc12e804d1702)))))) (q (q (q (q (w 0xbc01a81330032 0x3c005801d0372 0xd46028001000a 0x14007800b003a) (w 0xac12f40058002 0x6cc10180008017 0x14005800504be 0x2040098096800b)) (q (w 0xcc01180770a02 0xa400a400b865e 0x694003800a801f 0x1e0188005800a) (w 0x92005c02d004d 0x2252009c20f05c2 0x9bc02e816d01d2 0x9740098b8103e6))) (q (q (w 0x2c0e8822f0006 0x24052804d0002 0x140168007001a 0xe00d80048003) (w 0x600182b90001 0x1bc054832f1275 0x40f2807900ee 0x2001c00f0046)) (q (w 0x3aa000c00302ca 0x42001c001003e 0x22404d800100aa 0x137465a40058006) (w 0x40018005012e 0x3ac00040038066 0x8c00b80038006 0x140348002800b)))) (w 0x10ace 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h95 h97 h109 h111 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2451723 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z910 82),(R u98 Z2151 98),Z3614⟩,⟨Z333,(R u18 Z1306 18),(R u109 Z2361 109),Z3848⟩,⟨Z544,(R u32 (R u24 Z1617 24) 32),(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨Z711,(R u34 Z1911 34),(R u63 (R u61 Z3125 61) 63),Z4049⟩⟩,⟨⟨(R u1 Z104 1),Z967,(R Z2218 u111 111),Z3665⟩,⟨Z401,Z1381,(R (R Z2458 u47 47) u64 64),(R Z3895 u8 8)⟩,⟨Z594,Z1746,(R u61 Z2929 61),(R Z3981 u23 23)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1984 u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z4091⟩⟩,⟨⟨Z185,Z1071,Z2254,Z3722⟩,⟨(R u65 Z440 65),(R Z1442 u96 96),(R u34 (R u18 Z2557 18) 34),(R Z3917 u8 8)⟩,⟨Z645,(R Z1796 u97 97),Z2990,Z4007⟩,⟨(R u32 Z789 32),Z2041,Z3339,Z4117⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u109 Z2309 109),Z3787⟩,⟨Z512,(R u32 Z1501 32),(R Z2643 u119 119),Z3939⟩,⟨Z665,Z1852,(R u127 (R u123 Z3056 123) 127),(R Z4028 u23 23)⟩,⟨(R Z827 u96 96),(R u109 Z2097 109),Z3495,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z917,(R u98 Z2160 98),Z3619⟩,⟨Z340,(R u82 Z1323 82),(R u109 Z2365 109),Z3860⟩,⟨Z548,(R u34 (R u1 Z1666 1) 34),Z2787,Z3965⟩,⟨Z719,(R u98 Z1932 98),(R u63 (R u61 Z3137 61) 63),Z4056⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1011 82),Z2228,Z3683⟩,⟨(R Z405 u88 88),(R u32 Z1395 32),(R Z2483 u111 111),(R (R Z3900 u8 8) u23 23)⟩,⟨Z613,Z1765,(R u123 Z2942 123),Z3985⟩,⟨(R Z772 u111 111),(R Z2006 u111 111),(R Z3228 u125 125),Z4101⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1109 82),Z2258,Z3756⟩,⟨(R u65 Z447 65),(R u61 Z1466 61),(R u98 (R u82 Z2583 82) 98),(R Z3922 u23 23)⟩,⟨Z650,(R u34 Z1810 34),Z3003,Z4013⟩,⟨Z804,Z2052,Z3445,Z4122⟩⟩,⟨⟨Z287,Z1262,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3800⟩,⟨Z522,(R u32 Z1516 32),Z2681,Z3944⟩,⟨Z690,(R u109 Z1880 109),(R u127 (R u123 Z3063 123) 127),(R Z4033 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2114 u97 97),Z3505,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z948,(R (R Z2191 u47 47) u59 59),Z3635⟩,⟨Z344,(R u82 Z1331 82),Z2370,Z3864⟩,⟨Z555,(R u34 (R Z1729 u2 2) 34),(R Z2805 u120 120),Z3972⟩,⟨Z723,(R u98 Z1943 98),(R u61 Z3182 61),Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1052,Z2233,Z3697⟩,⟨(R u1 Z415 1),(R u32 Z1407 32),(R Z2487 u128 128),(R Z3906 u8 8)⟩,⟨Z617,Z1778,(R u123 Z2953 123),Z3994⟩,⟨(R (R Z776 u95 95) u111 111),Z2011,Z3321,Z4107⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1176 u88 88) u95 95),Z2266,Z3762⟩,⟨Z455,Z1481,Z2604,Z3928⟩,⟨(R u109 Z654 109),(R u98 Z1827 98),Z3015,(R Z4017 u23 23)⟩,⟨Z810,(R Z2063 u120 120),Z3462,Z4135⟩⟩,⟨⟨Z300,Z1274,Z2342,Z3826⟩,⟨Z529,Z1534,(R u61 Z2708 61),Z3950⟩,⟨Z700,(R u109 Z1892 109),(R (R Z3093 u59 59) u64 64),Z4039⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2125 34),Z3561,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z960,(R u123 Z2199 123),Z3642⟩,⟨Z349,(R (R Z1363 u31 31) u59 59),Z2435,Z3869⟩,⟨Z564,(R u98 Z1739 98),(R u61 Z2917 61),Z3976⟩,⟨Z735,Z1958,Z3220,Z4079⟩⟩,⟨⟨Z175,Z1064,Z2247,Z3706⟩,⟨(R u1 Z424 1),Z1430,(R Z2537 u97 97),(R Z3912 u8 8)⟩,⟨Z621,Z1789,Z2966,Z4000⟩,⟨Z781,(R u56 Z2019 56),Z3328,Z4112⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2270,Z3769⟩,⟨Z497,(R (R Z1497 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨(R u109 Z659 109),(R u98 Z1838 98),(R u127 (R u123 Z3049 123) 127),(R Z4023 u23 23)⟩,⟨Z818,(R Z2089 u45 45),Z3467,Z4140⟩⟩,⟨⟨Z329,Z1288,(R u109 Z2356 109),Z3831⟩,⟨Z539,Z1546,(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨Z704,(R Z1901 u97 97),(R u123 Z3100 123),Z4044⟩,⟨(R u82 Z903 82),(R u34 Z2134 34),Z3579,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z912 82),(R u98 Z2152 98),Z3616⟩,⟨Z334,(R u82 Z1316 82),(R u109 Z2362 109),Z3849⟩,⟨Z545,(R u32 (R u24 Z1623 24) 32),Z2753,Z3962⟩,⟨Z713,(R u34 Z1916 34),(R u63 (R u61 Z3126 61) 63),Z4051⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z998 82),Z2223,Z3668⟩,⟨(R Z402 u88 88),(R u123 Z1382 123),(R (R Z2459 u47 47) u64 64),(R Z3896 u8 8)⟩,⟨Z601,Z1751,(R u61 Z2931 61),(R Z3982 u23 23)⟩,⟨Z751,Z1985,(R (R Z3225 u125 125) u128 128),Z4093⟩⟩,⟨⟨Z186,Z1072,Z2255,Z3724⟩,⟨(R u65 Z441 65),Z1447,(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨Z646,Z1799,Z2992,Z4008⟩,⟨Z790,Z2042,Z3341,Z4118⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R u109 Z2311 109),Z3789⟩,⟨Z513,(R u32 Z1503 32),Z2647,Z3940⟩,⟨Z671,Z1855,(R u127 (R u123 Z3057 123) 127),(R Z4029 u23 23)⟩,⟨(R Z829 u96 96),(R u109 Z2102 109),Z3496,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z937,(R u98 Z2161 98),Z3620⟩,⟨Z341,(R u82 Z1325 82),Z2367,Z3861⟩,⟨Z550,(R u34 (R u1 Z1668 1) 34),Z2788,Z3967⟩,⟨Z720,(R u98 Z1936 98),(R u63 (R u61 Z3139 61) 63),Z4057⟩⟩,⟨⟨(R u65 Z127 65),(R Z1021 u88 88),Z2229,Z3684⟩,⟨Z406,(R u32 Z1400 32),(R (R Z2484 u111 111) u128 128),(R Z3901 u8 8)⟩,⟨Z614,Z1769,Z2946,Z3986⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2008 u111 111) u119 119),Z3317,Z4103⟩⟩,⟨⟨Z194,(R u82 Z1119 82),Z2261,Z3758⟩,⟨(R u65 Z449 65),(R Z1468 u31 31),(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨(R u109 Z651 109),(R u34 Z1811 34),Z3004,Z4014⟩,⟨Z805,Z2055,Z3452,Z4123⟩⟩,⟨⟨Z288,Z1267,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3813⟩,⟨Z524,(R Z1525 u22 22),Z2693,Z3945⟩,⟨Z694,Z1881,(R u123 Z3068 123),Z4034⟩,⟨(R u82 (R u65 Z859 65) 82),Z2117,Z3553,Z4152⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z949,(R (R Z2193 u47 47) u59 59),Z3637⟩,⟨Z345,(R u82 Z1332 82),Z2371,Z3865⟩,⟨Z556,(R u98 Z1735 98),(R u56 (R u24 Z2878 24) 56),Z3973⟩,⟨Z724,(R u98 Z1944 98),(R u61 Z3183 61),Z4062⟩⟩,⟨⟨Z139,Z1053,Z2235,Z3699⟩,⟨(R u1 Z420 1),(R u32 Z1413 32),Z2488,(R Z3907 u8 8)⟩,⟨Z618,Z1779,(R u123 Z2954 123),Z3995⟩,⟨Z777,(R u56 Z2014 56),Z3324,Z4108⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2267,Z3763⟩,⟨Z472,Z1490,(R (R Z2615 u55 55) u59 59),Z3929⟩,⟨Z656,(R u98 Z1828 98),Z3016,(R Z4018 u23 23)⟩,⟨Z812,Z2064,Z3463,Z4136⟩⟩,⟨⟨Z315,Z1280,Z2344,Z3828⟩,⟨Z530,Z1535,(R u61 Z2717 61),Z3952⟩,⟨Z701,(R u109 Z1893 109),(R (R Z3094 u59 59) u64 64),Z4041⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u34 Z2128 34),Z3572,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z961,(R u123 Z2210 123),Z3649⟩,⟨Z383,(R (R Z1364 u31 31) u59 59),Z2446,Z3872⟩,⟨Z565,(R u98 Z1740 98),(R u61 Z2918 61),Z3978⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3221,Z4081⟩⟩,⟨⟨Z176,Z1065,Z2250,Z3716⟩,⟨(R u1 Z426 1),Z1436,(R Z2538 u97 97),(R Z3913 u8 8)⟩,⟨Z630,Z1790,Z2968,Z4004⟩,⟨(R u32 Z783 32),(R u56 Z2025 56),Z3333,Z4113⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),Z2271,Z3773⟩,⟨Z498,(R Z1498 u125 125),(R u123 Z2634 123),Z3935⟩,⟨(R u109 Z660 109),(R u98 Z1840 98),(R u127 (R u123 Z3050 123) 127),(R Z4025 u23 23)⟩,⟨Z821,(R u109 Z2091 109),Z3488,Z4141⟩⟩,⟨⟨Z330,(R u18 Z1293 18),(R u109 Z2357 109),Z3832⟩,⟨Z541,(R Z1547 u96 96),(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨Z705,Z1905,(R u123 Z3101 123),Z4045⟩,⟨(R u82 Z906 82),(R u34 Z2137 34),Z3596,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z914 82),(R u98 Z2154 98),Z3617⟩,⟨Z335,(R u82 Z1319 82),(R u109 Z2363 109),Z3854⟩,⟨Z546,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u56 Z2767 56),(R Z3963 u23 23)⟩,⟨Z716,(R u34 Z1918 34),(R u63 (R u61 Z3128 61) 63),Z4053⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z999 82),Z2224,Z3670⟩,⟨(R Z403 u88 88),(R Z1388 u95 95),(R (R Z2460 u47 47) u64 64),(R Z3897 u8 8)⟩,⟨Z607,Z1763,(R u123 Z2940 123),Z3983⟩,⟨Z752,Z1997,(R (R Z3226 u125 125) u128 128),Z4097⟩⟩,⟨⟨Z187,Z1074,Z2256,Z3726⟩,⟨(R u65 Z443 65),(R u61 Z1454 61),(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨Z647,(R u34 Z1800 34),Z2997,Z4011⟩,⟨(R u32 Z793 32),Z2044,Z3437,Z4119⟩⟩,⟨⟨(R u65 Z239 65),Z1259,(R u109 Z2320 109),Z3791⟩,⟨Z518,(R u32 Z1504 32),(R u56 Z2652 56),Z3942⟩,⟨Z677,Z1856,(R u127 (R u123 Z3061 123) 127),(R Z4031 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2103 109),Z3498,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z938 u20 20) u23 23),(R u98 Z2163 98),Z3632⟩,⟨Z342,(R u82 Z1328 82),Z2368,Z3862⟩,⟨Z551,(R u34 (R u1 Z1669 1) 34),Z2799,Z3969⟩,⟨Z721,(R u98 Z1937 98),(R u61 (R Z3149 u45 45) 61),Z4058⟩⟩,⟨⟨(R u65 Z128 65),Z1023,Z2230,Z3686⟩,⟨(R u1 Z411 1),(R u32 Z1401 32),(R (R Z2485 u111 111) u128 128),(R Z3902 u8 8)⟩,⟨Z615,Z1770,Z2948,Z3991⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3318,Z4105⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1120 82),Z2262,Z3760⟩,⟨(R u65 Z450 65),Z1478,(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨Z652,(R u34 Z1813 34),Z3010,Z4015⟩,⟨Z807,(R Z2058 u120 120),Z3458,Z4133⟩⟩,⟨⟨(R Z296 u66 66),Z1268,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3817⟩,⟨Z525,Z1532,(R Z2696 u120 120),Z3947⟩,⟨Z695,(R u109 Z1886 109),Z3071,Z4036⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2119 34),Z3559,Z4153⟩⟩⟩,⟨⟨⟨Z88,Z950,(R (R Z2195 u47 47) u59 59),Z3639⟩,⟨Z346,(R u82 Z1334 82),Z2374,Z3866⟩,⟨Z557,(R u98 Z1736 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3974⟩,⟨Z725,(R u98 Z1948 98),(R u61 Z3184 61),Z4063⟩⟩,⟨⟨Z172,Z1057,Z2240,Z3703⟩,⟨(R u1 Z421 1),Z1428,Z2513,(R Z3909 u8 8)⟩,⟨Z619,Z1781,(R Z2963 u125 125),Z3996⟩,⟨Z778,Z2016,Z3325,Z4109⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1178 u88 88) u119 119),Z2268,Z3764⟩,⟨Z486,(R (R Z1495 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3931⟩,⟨(R u109 Z657 109),(R u98 Z1836 98),Z3017,(R Z4020 u23 23)⟩,⟨Z814,Z2068,Z3464,Z4138⟩⟩,⟨⟨Z318,Z1282,Z2345,Z3829⟩,⟨Z531,Z1536,Z2732,Z3954⟩,⟨Z702,Z1894,(R (R Z3096 u59 59) u64 64),Z4042⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),Z3575,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z962,Z2211,Z3651⟩,⟨Z388,(R (R Z1366 u31 31) u59 59),Z2448,Z3875⟩,⟨Z588,(R u98 Z1742 98),(R u61 Z2919 61),Z3979⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1982 u47 47) u55 55),Z3222,Z4085⟩⟩,⟨⟨Z177,Z1069,Z2252,Z3719⟩,⟨(R u65 Z434 65),Z1440,(R Z2539 u97 97),(R Z3915 u8 8)⟩,⟨Z632,Z1791,Z2969,Z4005⟩,⟨Z784,(R u56 Z2028 56),Z3335,Z4115⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2273,Z3774⟩,⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),(R u123 Z2635 123),Z3937⟩,⟨(R u109 Z663 109),(R u98 Z1841 98),(R u127 (R u123 Z3051 123) 127),(R Z4026 u23 23)⟩,⟨(R Z824 u96 96),Z2094,Z3489,Z4143⟩⟩,⟨⟨Z331,(R u18 Z1297 18),(R u109 Z2358 109),Z3843⟩,⟨Z542,(R Z1548 u96 96),(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z706,(R u34 Z1906 34),Z3112,Z4047⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3602,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 (R Z916 u66 66) 82),(R u98 Z2157 98),Z3618⟩,⟨Z336,(R u82 Z1322 82),(R u109 Z2364 109),Z3858⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),(R Z2778 u22 22),Z3964⟩,⟨Z718,(R u34 Z1922 34),(R u63 (R u61 Z3135 61) 63),Z4054⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1000 82),Z2226,Z3680⟩,⟨(R Z404 u88 88),Z1394,(R (R Z2482 u111 111) u128 128),(R Z3899 u8 8)⟩,⟨Z612,Z1764,(R u123 Z2941 123),Z3984⟩,⟨(R Z771 u95 95),(R (R Z2005 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4099⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1107 82),Z2257,Z3745⟩,⟨(R u65 Z446 65),(R u61 Z1457 61),(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨(R u109 Z648 109),(R u34 Z1802 34),Z2998,Z4012⟩,⟨(R u32 Z796 32),Z2046,Z3439,Z4121⟩⟩,⟨⟨Z275,Z1260,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3792⟩,⟨Z519,(R u32 Z1512 32),(R Z2671 u20 20),(R Z3943 u23 23)⟩,⟨Z681,(R Z1877 u45 45),(R u127 (R u123 Z3062 123) 127),(R Z4032 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2109 109),Z3500,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z940 u20 20) u23 23),Z2170,Z3633⟩,⟨Z343,(R u82 Z1329 82),Z2369,Z3863⟩,⟨Z554,(R u34 Z1723 34),(R Z2802 u120 120),Z3970⟩,⟨Z722,(R u98 Z1942 98),Z3177,Z4059⟩⟩,⟨⟨(R u65 Z129 65),Z1051,Z2231,Z3688⟩,⟨(R u1 Z414 1),Z1404,(R (R Z2486 u111 111) u128 128),(R Z3904 u8 8)⟩,⟨Z616,Z1777,(R u123 Z2952 123),Z3993⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3319,Z4106⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),Z2265,Z3761⟩,⟨(R u65 Z452 65),Z1479,Z2594,Z3926⟩,⟨(R u109 Z653 109),(R u98 Z1826 98),Z3013,Z4016⟩,⟨Z808,(R Z2060 u120 120),Z3460,Z4134⟩⟩,⟨⟨(R Z298 u66 66),Z1273,Z2329,Z3823⟩,⟨Z528,Z1533,Z2700,Z3949⟩,⟨Z698,(R u109 Z1887 109),(R (R Z3092 u59 59) u64 64),Z4038⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2122 34),Z3560,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z951,(R (R Z2196 u47 47) u59 59),Z3641⟩,⟨Z348,Z1341,Z2375,Z3868⟩,⟨Z562,(R u98 Z1737 98),Z2912,Z3975⟩,⟨Z726,(R u98 Z1950 98),(R u61 Z3187 61),Z4064⟩⟩,⟨⟨Z173,Z1063,Z2242,Z3704⟩,⟨(R u1 Z423 1),Z1429,Z2525,(R Z3911 u8 8)⟩,⟨Z620,Z1782,Z2965,Z3999⟩,⟨(R u32 Z780 32),(R u56 Z2017 56),Z3327,Z4111⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2269,Z3765⟩,⟨Z489,(R (R Z1496 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3933⟩,⟨Z658,(R u98 Z1837 98),(R u127 (R u123 Z3045 123) 127),(R Z4022 u23 23)⟩,⟨Z816,Z2080,Z3465,Z4139⟩⟩,⟨⟨Z328,Z1285,(R Z2354 u45 45),Z3830⟩,⟨Z532,Z1545,Z2736,Z3955⟩,⟨Z703,(R u109 Z1898 109),(R u123 Z3099 123),Z4043⟩,⟨(R u82 Z902 82),(R u34 Z2132 34),Z3578,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z964,(R u123 Z2212 123),Z3661⟩,⟨(R Z400 u88 88),(R (R Z1367 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3881⟩,⟨Z590,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z3980⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1983 u47 47) u55 55),Z3223,Z4088⟩⟩,⟨⟨Z184,Z1070,Z2253,Z3721⟩,⟨(R u65 Z437 65),(R Z1441 u96 96),(R u34 (R u18 Z2551 18) 34),(R Z3916 u8 8)⟩,⟨(R Z643 u45 45),(R Z1795 u97 97),Z2977,Z4006⟩,⟨(R u32 Z787 32),Z2039,Z3337,Z4116⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u109 Z2307 109),Z3784⟩,⟨(R Z510 u66 66),Z1500,(R u123 Z2640 123),Z3938⟩,⟨(R u109 Z664 109),Z1850,(R u127 (R u123 Z3055 123) 127),(R Z4027 u23 23)⟩,⟨(R Z826 u96 96),(R u109 Z2096 109),Z3493,Z4144⟩⟩,⟨⟨Z332,(R u18 Z1302 18),(R u109 Z2359 109),Z3847⟩,⟨Z543,(R Z1552 u96 96),(R Z2751 u125 125),Z3960⟩,⟨Z709,(R u34 Z1910 34),(R Z3123 u128 128),Z4048⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3613,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
