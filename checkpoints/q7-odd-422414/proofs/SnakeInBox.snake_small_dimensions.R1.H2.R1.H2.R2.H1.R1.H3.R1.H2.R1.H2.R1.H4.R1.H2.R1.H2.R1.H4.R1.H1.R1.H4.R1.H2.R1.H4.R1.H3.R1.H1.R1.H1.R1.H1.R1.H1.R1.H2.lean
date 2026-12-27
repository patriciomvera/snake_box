import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1864341 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136903762043081) (lf 141838208024582) (lf 141838208024582)) (node (lf 1286173) (lf 129758144315562) (lf 1286173) (lf 1286173)) (node (lf 16174686381) (lf 16980541676) (lf 16174686381) (lf 16174686381)) (node (lf 128656686538890) (lf 3424633) (lf 128656686538890) (lf 128656686538890))) (node (node (lf 10403045515) (lf 1135028616360984732) (lf 10403045515) (lf 10403045515)) (node (lf 10805780625) (lf 132507057856721) (lf 10805780625) (lf 10805780625)) (node (lf 1098979476296319124) (lf 3522845) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999912930287337614) (lf 131951059927056) (lf 999912930287337614) (lf 999912930287337614))) (node (node (lf 927820697673220230) (lf 1013431976714764448) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416524455) (lf 1099011914909499570) (lf 12416524455) (lf 12416524455)) (node (lf 1507504) (lf 3342661) (lf 1507504) (lf 1507504)) (node (lf 132505178546321) (lf 126458199326806) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 15944596496403) (lf 1108012517094375590) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315234829) (lf 16577880279) (lf 7315234829) (lf 7315234829)) (node (lf 7047094345) (lf 3490145) (lf 7047094345) (lf 7047094345)) (lf 1540279456911474710))) (node (node (node (lf 9799024774) (lf 190221686226970) (lf 9799024774) (lf 9799024774)) (node (lf 720662262378037388) (lf 68727060930605) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1974449) (lf 2015454) (lf 1974449) (lf 1974449)) (node (lf 14832771277) (lf 3219847) (lf 14832771277) (lf 14832771277))) (node (node (lf 13624369291) (lf 123160269340878) (lf 13624369291) (lf 13624369291)) (node (lf 160532187676712) (lf 132506722107568) (lf 160532187676712) (lf 160532187676712)) (node (lf 16711622837) (lf 3473695) (lf 16711622837) (lf 16711622837)) (node (lf 62127843434513) (lf 1277980) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 82209907429036952849072140) (lf 133606435250403) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 15637881001) (lf 13724918087124272185396) (lf 15637881001) (lf 15637881001)) (node (lf 1679561) (lf 3457359) (lf 1679561) (lf 1679561)) (node (lf 7718232147) (lf 131956428636256) (lf 7718232147) (lf 7718232147))) (node (node (lf 5838675991) (lf 132506789404873) (lf 5838675991) (lf 5838675991)) (node (lf 11879669927) (lf 1693419988130267192) (lf 11879669927) (lf 11879669927)) (node (lf 14564335817) (lf 3506539) (lf 14564335817) (lf 14564335817)) (lf 8191327264458147414166))) (node (node (node (lf 10134610055) (lf 8389369885) (lf 10134610055) (lf 10134610055)) (node (lf 1318945) (lf 1135039063399415980) (lf 1318945) (lf 1318945)) (node (lf 16308920467) (lf 3326211) (lf 16308920467) (lf 16308920467)) (node (lf 15906480269) (lf 3441021) (lf 15906480269) (lf 15906480269))) (node (node (lf 1171471) (lf 1585320401054597152) (lf 1171471) (lf 1171471)) (node (lf 12081004712) (lf 135806129692883) (lf 12081004712) (lf 12081004712)) (node (lf 12013887643) (lf 3309867) (lf 12013887643) (lf 12013887643)) (node (lf 123709085573325) (lf 1884262) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 10403094675) (lf 57731273482311) (lf 10403094675) (lf 10403094675)) (node (lf 15772000427) (lf 139104933028053) (lf 15772000427) (lf 15772000427)) (node (lf 47834058006599) (lf 3359067) (lf 47834058006599) (lf 47834058006599)) (node (lf 133055135768722) (lf 136355683172466) (lf 133055135768722) (lf 133055135768722))) (node (node (lf 84628054252200188107210760) (lf 1630362445917470794) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11812552870) (lf 1121531562716496056) (lf 11812552870) (lf 11812552870)) (node (lf 1663051) (lf 3457393) (lf 1663051) (lf 1663051)) (lf 1777753))) (node (node (node (lf 13356032135) (lf 139103322218653) (lf 13356032135) (lf 13356032135)) (node (lf 53328528744465) (lf 1657386792527921232) (lf 53328528744465) (lf 53328528744465)) (node (lf 12416622771) (lf 3244303) (lf 12416622771) (lf 12416622771)) (node (lf 999913480378728646) (lf 3383707) (lf 999913480378728646) (lf 999913480378728646))) (node (node (lf 113809185431687) (lf 123709890961569) (lf 113809185431687) (lf 113809185431687)) (node (lf 126455112851590) (lf 135805995344051) (lf 126455112851590) (lf 126455112851590)) (node (lf 68723570810909) (lf 3350935) (lf 68723570810909) (lf 68723570810909)) (node (lf 132505178595473) (lf 2031736) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 14161207443) (lf 127008828350631) (lf 14161207443) (lf 14161207443)) (node (lf 15771984011) (lf 16712130803) (lf 15771984011) (lf 15771984011)) (node (lf 127007486173319) (lf 3375457) (lf 127007486173319) (lf 127007486173319)) (lf 14295916693)) (node (node (lf 1946378251) (lf 130307900334283) (lf 1946378251) (lf 1946378251)) (node (lf 1450033) (lf 68727329366077) (lf 1450033) (lf 1450033)) (node (lf 7181262859) (lf 3424627) (lf 7181262859) (lf 7181262859)) (lf 66526963769369)))) (node (node (node (node (lf 1138823) (lf 9150562459341049888920) (lf 1138823) (lf 1138823)) (node (lf 85837127663781805736280084) (lf 129207784521898) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1450153) (lf 16980541660) (lf 1450153) (lf 1450153)) (node (lf 14027432139) (lf 3449251) (lf 14027432139) (lf 14027432139))) (node (node (lf 11476787339) (lf 15101321431) (lf 11476787339) (lf 11476787339)) (node (lf 15100813465) (lf 132507057660081) (lf 15100813465) (lf 15100813465)) (node (lf 1515577) (lf 3359007) (lf 1515577) (lf 1515577)) (node (lf 1712209) (lf 1245208) (lf 1712209) (lf 1712209))) (node (node (lf 1187857) (lf 1013431976446263456) (lf 1187857) (lf 1187857)) (node (lf 15637749927) (lf 1108019114164240562) (lf 15637749927) (lf 15637749927)) (node (lf 1507488) (lf 3359055) (lf 1507488) (lf 1507488)) (node (lf 8265082710607389065360) (lf 133055269191766) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 46731190542357) (lf 1908841) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 16577781975) (lf 11879686315) (lf 11879686315)) (node (lf 14027399367) (lf 3514795) (lf 14027399367) (lf 14027399367)) (lf 1540279456911376406))) (node (node (node (lf 1105927) (lf 1810525) (lf 1105927) (lf 1105927)) (node (lf 990879889489084564) (lf 139104127639757) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1466419) (lf 3162371) (lf 1466419) (lf 1466419)) (node (lf 15906513101) (lf 3375485) (lf 15906513101) (lf 15906513101))) (node (node (lf 15944059559947) (lf 1843297) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417385) (lf 1990771) (lf 1417385) (lf 1417385)) (node (lf 12416524441) (lf 3522847) (lf 12416524441) (lf 12416524441)) (node (lf 62127843418129) (lf 1687630) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 114909770817679) (lf 15705358563) (lf 114909770817679) (lf 114909770817679)) (node (lf 1400875) (lf 139104933028083) (lf 1400875) (lf 1400875)) (node (lf 1745097) (lf 3490127) (lf 1745097) (lf 1745097)) (node (lf 133605092925651) (lf 133056342933606) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 83573018345606) (lf 1080992019110232232) (lf 83573018345606) (lf 83573018345606)) (node (lf 11879669903) (lf 1693419988130136120) (lf 11879669903) (lf 11879669903)) (node (lf 15638077641) (lf 3375473) (lf 15638077641) (lf 15638077641)) (lf 9076770979996205891734))) (node (node (node (lf 11208351879) (lf 68725987057693) (lf 11208351879) (lf 11208351879)) (node (lf 2214797329) (lf 1080994218401956012) (lf 2214797329) (lf 2214797329)) (node (lf 133052988022930) (lf 3482023) (lf 133052988022930) (lf 133052988022930)) (node (lf 1504246261309063238) (lf 3473789) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 5301739535) (lf 123710025212065) (lf 5301739535) (lf 5301739535)) (node (lf 11342766215) (lf 135806129692851) (lf 11342766215) (lf 11342766215)) (node (lf 1458346) (lf 3211569) (lf 1458346) (lf 1458346)) (node (lf 132505178595533) (lf 1917034) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 12013707411) (lf 135805324288167) (lf 12013707411) (lf 12013707411)) (node (lf 1400971) (lf 139104933028021) (lf 1400971) (lf 1400971)) (node (lf 56630687948871) (lf 3391835) (lf 56630687948871) (lf 56630687948871)) (lf 7852466261)) (node (node (lf 1269787) (lf 1630362445917470762) (lf 1269787) (lf 1269787)) (node (lf 11812552846) (lf 1121530463204868280) (lf 11812552846) (lf 11812552846)) (node (lf 58829174317131) (lf 3482023) (lf 58829174317131) (lf 58829174317131)) (lf 66526963769431))) (node (node (node (lf 13745036271623) (lf 139103053717661) (lf 13745036271623) (lf 13745036271623)) (node (lf 10805813401) (lf 1657386792527921200) (lf 10805813401) (lf 10805813401)) (node (lf 16443154611) (lf 3457297) (lf 16443154611) (lf 16443154611)) (node (lf 936862535504150670) (lf 1179664) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 13892722831) (lf 123709890896033) (lf 13892722831) (lf 13892722831)) (node (lf 7046832169) (lf 1108019665061036242) (lf 7046832169) (lf 7046832169)) (node (lf 68723570745373) (lf 3547567) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506252353741) (lf 2064508) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 12013756563) (lf 1108013067185963206) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 16712130791) (lf 3288703019) (lf 3288703019)) (node (lf 127008023044231) (lf 3408225) (lf 127008023044231) (lf 127008023044231)) (lf 14832836821)) (node (node (lf 10537361555) (lf 130307900334251) (lf 10537361555) (lf 10537361555)) (node (lf 62125695639569) (lf 1711436585663037532) (lf 62125695639569) (lf 62125695639569)) (node (lf 129206509461643) (lf 3309941) (lf 129206509461643) (lf 129206509461643)) (lf 123709622509781)))) (node (node (node (node (lf 1204359) (lf 9150593986187708924056) (lf 1204359) (lf 1204359)) (node (lf 85837127663781805736280076) (lf 1941613) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16174686377) (lf 16980476124) (lf 16174686377) (lf 16174686377)) (node (lf 14832738507) (lf 3539321) (lf 14832738507) (lf 14832738507))) (node (node (lf 13624270987) (lf 15101321423) (lf 13624270987) (lf 13624270987)) (node (lf 15100813457) (lf 132506990739632) (lf 15100813457) (lf 15100813457)) (node (lf 1405154423310975000) (lf 3408159) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 62128917192783) (lf 126454038577176) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 26939175854093) (lf 1859683) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416589993) (lf 2007157) (lf 12416589993) (lf 12416589993)) (node (lf 1441952) (lf 3408207) (lf 1441952) (lf 1441952)) (node (lf 8855446076609772716176) (lf 136353804124246) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 954848893111279762) (lf 66528037642343) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218155) (lf 1117028513516142806) (lf 15906218155) (lf 15906218155)) (node (lf 14564270279) (lf 3359083) (lf 14564270279) (lf 14564270279)) (lf 122609976631495))) (node (node (node (lf 4764852231) (lf 8389402717) (lf 4764852231) (lf 4764852231)) (node (lf 990878240020267148) (lf 139104127639725) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12148170899) (lf 3227907) (lf 12148170899) (lf 12148170899)) (node (lf 15906611405) (lf 3391869) (lf 15906611405) (lf 15906611405))) (node (node (lf 918828891648401546) (lf 1585320401323098144) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482921) (lf 1666395641519816754) (lf 1482921) (lf 1482921)) (node (lf 16711622825) (lf 3195173) (lf 16711622825) (lf 16711622825)) (node (lf 62127843385361) (lf 1753174) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 7674638247921714299016) (lf 16242229475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 163830185680906) (lf 139104664576213) (lf 163830185680906) (lf 163830185680906)) (node (lf 1745101) (lf 3359063) (lf 1745101) (lf 1745101)) (node (lf 133605092909203) (lf 136354877866086) (lf 133605092909203) (lf 133605092909203))) (node (node (lf 1253401) (lf 1117020816129196200) (lf 1253401) (lf 1253401)) (node (lf 11879637135) (lf 1693419987324829752) (lf 11879637135) (lf 11879637135)) (node (lf 15638143177) (lf 3408241) (lf 15638143177) (lf 15638143177)) (lf 9076798002144061472918))) (node (node (node (lf 13355835527) (lf 139103322218709) (lf 13355835527) (lf 13355835527)) (node (lf 6509830161) (lf 1135037413930401964) (lf 6509830161) (lf 6509830161)) (node (lf 1482805) (lf 3547567) (lf 1482805) (lf 1482805)) (node (lf 1504246261309063182) (lf 3506557) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 9961593089371192508422) (lf 123710025179297) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15503532199) (lf 134706483716275) (lf 15503532199) (lf 15503532199)) (node (lf 1458330) (lf 3211577) (lf 1458330) (lf 1458330)) (node (lf 132505178595529) (lf 1966192) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 10403111059) (lf 128108608413863) (lf 10403111059) (lf 10403111059)) (node (lf 1925291) (lf 136905641074869) (lf 1925291) (lf 1925291)) (node (lf 127008023109831) (lf 3490139) (lf 127008023109831) (lf 127008023109831)) (lf 14832804051)) (node (node (lf 237595) (lf 1630362445917274154) (lf 237595) (lf 237595)) (node (lf 11812520078) (lf 2072701) (lf 11812520078) (lf 11812520078)) (node (lf 7181295691) (lf 3506545) (lf 7181295691) (lf 7181295691)) (lf 53332287348761))) (node (node (node (lf 40133852274697) (lf 139103053652125) (lf 40133852274697) (lf 40133852274697)) (node (lf 10805813393) (lf 1657386792527724592) (lf 10805813393) (lf 10805813393)) (node (lf 12416622741) (lf 3522833) (lf 12416622741) (lf 12416622741)) (node (lf 999913480378728590) (lf 113259361976336) (lf 999913480378728590) (lf 999913480378728590))) (node (node (lf 13892706443) (lf 123709622460577) (lf 13892706443) (lf 13892706443)) (node (lf 7046897705) (lf 1108019665061036210) (lf 7046897705) (lf 7046897705)) (node (lf 1423171020843745308) (lf 3178821) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 132505178579089) (lf 123159127523406) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 14161240211) (lf 1108013067185963174) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 16712130775) (lf 4094042157) (lf 4094042157)) (node (lf 1035941177416278150) (lf 3440993) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16443482325)) (node (node (lf 10537361547) (lf 129758144512202) (lf 10537361547) (lf 10537361547)) (node (lf 1369121227708629008) (lf 1711436585663037500) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 113263389532298) (lf 3252619) (lf 113263389532298) (lf 113263389532298)) (lf 136903762043093)))) (node (node (node (node (lf 1204363) (lf 190221686292506) (lf 1204363) (lf 1204363)) (node (lf 121506840682651) (lf 68727060930667) (lf 121506840682651) (lf 121506840682651)) (node (lf 1450129) (lf 2023647) (lf 1450129) (lf 1450129)) (node (lf 15906480331) (lf 3187075) (lf 15906480331) (lf 15906480331))) (node (node (lf 11476885643) (lf 14967038159) (lf 11476885643) (lf 11476885643)) (node (lf 1008894837687255184) (lf 132506990543024) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12416622745) (lf 3440927) (lf 12416622745) (lf 12416622745)) (node (lf 53331750412305) (lf 131951596797976) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 44531361898509) (lf 63229100089443) (lf 44531361898509) (lf 44531361898509)) (node (lf 15637815465) (lf 68727597867123) (lf 15637815465) (lf 15637815465)) (node (lf 178126521466952) (lf 3440975) (lf 178126521466952) (lf 178126521466952)) (node (lf 1728595) (lf 126458870415456) (lf 1728595) (lf 1728595))) (node (node (lf 1677910023) (lf 136905372803303) (lf 1677910023) (lf 1677910023)) (node (lf 15906250925) (lf 2039929) (lf 15906250925) (lf 15906250925)) (node (lf 15638012103) (lf 3457387) (lf 15638012103) (lf 15638012103)) (lf 9076798002144061571270))) (node (node (node (lf 11208302727) (lf 6510321693) (lf 11208302727) (lf 11208302727)) (node (lf 1288047087359016974) (lf 139104396091597) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 16308936883) (lf 3293443) (lf 16308936883) (lf 16308936883)) (node (lf 14832738445) (lf 3416479) (lf 14832738445) (lf 14832738445))) (node (node (lf 918828892453707914) (lf 1585320401323032608) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482925) (lf 135806129692899) (lf 1482925) (lf 1482925)) (node (lf 1116994424494424216) (lf 3227941) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62128917192721) (lf 1835104) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1204243) (lf 16242262243) (lf 1204243) (lf 1204243)) (node (lf 1417387) (lf 139104664576181) (lf 1417387) (lf 1417387)) (node (lf 14228750536) (lf 3408215) (lf 14228750536) (lf 14228750536)) (node (lf 117661972979858) (lf 136355548954736) (lf 117661972979858) (lf 117661972979858))) (node (node (lf 84628054252200188107210772) (lf 1117024664621220008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11476983951) (lf 1121531563521802424) (lf 11476983951) (lf 11476983951)) (node (lf 15638012041) (lf 3441009) (lf 15638012041) (lf 15638012041)) (lf 9076798001593970114710))) (node (node (node (lf 11208417415) (lf 139103322218701) (lf 11208417415) (lf 11208417415)) (node (lf 18143888220177) (lf 1135039063399170220) (lf 18143888220177) (lf 18143888220177)) (node (lf 7852236853) (lf 3383707) (lf 7852236853) (lf 7852236853)) (node (lf 1504246261309030414) (lf 3539325) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 9731956871) (lf 123710025113761) (lf 9731956871) (lf 9731956871)) (node (lf 15503515783) (lf 134706483585203) (lf 15503515783) (lf 15503515783)) (node (lf 1392794) (lf 3244349) (lf 1392794) (lf 1392794)) (node (lf 132506252353743) (lf 1982578) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 12013723795) (lf 135805190037671) (lf 12013723795) (lf 12013723795)) (node (lf 15771984011) (lf 1117027414004367540) (lf 15771984011) (lf 15771984011)) (node (lf 118211393151111) (lf 3318163) (lf 118211393151111) (lf 118211393151111)) (lf 16443416787)) (node (node (lf 1946378259) (lf 1630361895557480490) (lf 1946378259) (lf 1946378259)) (node (lf 11409866894) (lf 68727329366109) (lf 11409866894) (lf 11409866894)) (node (lf 58829174300683) (lf 3539313) (lf 58829174300683) (lf 58829174300683)) (lf 66526426882073))) (node (node (node (lf 900812294652502150) (lf 1008927826794610844) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15100813469) (lf 1657386792259289136) (lf 15100813469) (lf 15100813469)) (node (lf 16443187381) (lf 3424537) (lf 16443187381) (lf 16443187381)) (node (lf 999913480378695822) (lf 123154966773776) (lf 999913480378695822) (lf 999913480378695822))) (node (node (lf 13892706439) (lf 1013431976714764496) (lf 13892706439) (lf 13892706439)) (node (lf 11879653543) (lf 1108019665060905138) (lf 11879653543) (lf 11879653543)) (node (lf 12416589985) (lf 3293509) (lf 12416589985) (lf 12416589985)) (node (lf 132506252353737) (lf 131955220676686) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 7748434236364146507923) (lf 1044962122311188646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009357) (lf 16577880295) (lf 4094009357) (lf 4094009357)) (node (lf 1035945575462789254) (lf 3473761) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1761367)) (node (node (lf 85772310036618) (lf 129758144512170) (lf 85772310036618) (lf 85772310036618)) (node (lf 1450157) (lf 1711436585126035516) (lf 1450157) (lf 1450157)) (node (lf 128656552321162) (lf 3375481) (lf 128656552321162) (lf 128656552321162)) (lf 123709622509769)))))
set_option maxRecDepth 65536 in
private def p1864341 : Prog := (q (q (q (q (q (q (q (q (w 0xf4e0d081630339 0xec2191c3990645 0x7e41d243d584ca 0xe9a1ebc265074b) (w 0xe9e1e783c903f2 0xe961e683a5078d 0xdba1e3c3830701 0xdfa1ecc3810706)) (q (w 0xe0c1ae43db8646 0xe06118835d8702 0xe641b543dd85d6 0xc5618a832a87bf) (w 0x22195c0d501ed 0x95413643e18222 0xf6414d425582ce 0xf8e143826505da))) (q (q (w 0x2c21f2c0e50601 0x4ac07f83e7824e 0xfae171830887d3 0xd221f6c36306c1) (w 0xd8c1a5434986e6 0xd461cc83508697 0xd441c543ef86b2 0x85c10a814e87e3)) (q (w 0xf9e09583e6842f 0xd321f9c1b1029d 0x7cc1dc43f58732 0xe321fbc3af075a) (w 0x40c058438d871e 0xfee07f80b087f3 0x78a1fec02101ed 0x40c1fd434d869a)))) (q (q (q (w 0xcb619680a887f7 0xffe09a80270265 0x502200c0d50501 0x89418444038212) (w 0xd0e1cc8342880b 0x10260cb840786b2 0xd3c1a9c38f06a5 0xe3e1a48328869f)) (q (w 0xff606983fd026d 0x102e01e80d301e5 0xa9c152816b04d9 0x5a40b682a8881b) (w 0x5b6189837082d3 0xc4e0148281049d 0xd921b8c18b052d 0x5640cf440f8732))) (q (q (w 0x4dc02d811282b3 0xe0c1bc44118266 0xf7e1ef836486f3 0xaa4152818b0529) (w 0xa741ef82748827 0x105608c813487bf 0x2c220bc2dd0759 0xe1c18540e381c6)) (q (w 0xf3417183c48617 0xb6c16e83c0870f 0xb741e14387870e 0xb841e243c185b2) (w 0xeda1e0c3c107a2 0x57a1e1c3ad05c2 0xd9413943c582c6 0xe341b64317862e))))) (q (q (q (q (w 0x6841e2819c86cb 0xf360da814e878b 0x8e01180250505 0xee2012c01901e9) (w 0xb641264417882e 0xdcc1b3441985b6 0xa8e151829286cf 0xe1e1c382470781)) (q (w 0xa721e0c28705fd 0x7fc0a7441b850e 0xb920fdc1e903f6 0x7dc17541ff84be) (w 0x35e06b80f684bf 0x51c000830b0679 0x18400e801b0617 0x25c037807100c6))) (q (q (w 0x50c062812e8037 0x6fc0a7401d828a 0x1c60d7823080df 0x2204bc36306e9) (w 0x9320dfc0210026 0xaea19ec2e105c6 0x7241d642498492 0x107e04d8142883b)) (q (w 0x822037c1bb00dd 0x10860ba81bb80ea 0xbb2211c11b0265 0x7ba1c0c1f90702) (w 0x8220f7c22702aa 0x840ce4425841a 0xfbc11644278052 0x25c1b04429840e)))) (q (q (q (w 0xd860d28298812f 0x51a1a6c3990699 0xf6414c43418682 0x67400a81988733) (w 0x10ae0cc815f07b3 0xbea1f7c3ef045d 0x51a216c29906ca 0xdec1644147867e)) (q (w 0x654203822e8593 0x1024118433f8066 0xd561b1835486f7 0x7ba0f3c15503cd) (w 0xc3c00041ef85c6 0xc461888000861f 0x2a2000c30d0001 0xe0c18f40a9865e))) (q (q (w 0xc6e1b9831a861b 0xc8218ec33b0639 0xe24196431f8676 0x61be80008643) (w 0xc3a054c37d0151 0xd5c0a3430f86ae 0xc4619c8310828f 0xa8a12ac0c304a9)) (q (w 0x9c18942a38316 0xcb61a983448627 0xbf2197c3f10411 0xce614e82fd86ca) (w 0xab40ca8379068d 0x81c1a781e0855b 0x7240fb80690677 0x4a409680b0868b)))))) (q (q (q (q (q (w 0x1d41088206868f 0x86c10e814e840f 0xb340e582ba843b 0x59c12e41cb85c2) (w 0x1f409b42bb84c2 0xc221a7c0d900fb 0x34414b435385be 0x652068c28304fa)) (q (w 0x7c4118427d871e 0x8040fe814e86af 0x806146830483fb 0x10aa146c02f0099) (w 0xcca0b2c19902ca 0x25c14e43338642 0x8b21b2c22f06c7 0x52c10f435d86ba))) (q (q (w 0x74c0a382c886e7 0x59c0cc4147822e 0xbfc0a382fa83a7 0x6ce0d983cc828f) (w 0x79a10dc21b0605 0xb8c11381ed00b2 0x1540f7405982aa 0x47c05841e780ba)) (q (w 0xb260a6829283db 0x1c404bc097053d 0xb4c17742ff835e 0xd2e1a5836886f3) (w 0x1c21bec0f90281 0xeb2038c1af06c6 0xdc07a436383ea 0xe2606a81368707)))) (q (q (q (w 0xea21c7c0b50161 0x89c18443cd8422 0x101e18283ba87e3 0x4ca204c3030775) (w 0x844204442b821e 0x61c0be442f8416 0x4d20bec28304fe 0x7d420b44318222)) (q (w 0x16c099441783f2 0x1cc212405b826e 0x8ba212c35102e2 0x10941ac8433841a) (w 0x3cc00980f0884b 0x6541d5443581f2 0xe6a21bc031007e 0xb5a21cc3b50352))) (q (q (w 0x67a158c2b103ae 0xa7201cc1570072 0x63410f4157850a 0xa6a21dc3030602) (w 0xbbc13182c505fa 0x73412742f185e2 0x5560aa81ef04c2 0x9ca0f7c1a30539)) (q (w 0x61c14142fd848e 0x6940ca443d84fe 0x83c1f78208887f 0x3341878330841f) (w 0x8241968194819b 0x7ce0f984288413 0x84187c05b0011 0x4dc07980f10026))))) (q (q (q (q (w 0x3c2198c0cf065b 0x2c20dfc0f3037e 0x49e09581270662 0x49a198c175041d) (w 0x844203412787d2 0x7540e843e98416 0xc040ee82d683a3 0xcbc1e043ef860a)) (q (w 0x33c058432f82ea 0x40608081be880f 0xbaa0dfc20d065d 0x5c4156435d86ba) (w 0xa0613f8281048a 0x73a0e4c1c903e5 0x46409941f383aa 0x69c0d783be855b))) (q (q (w 0x1be03782a8877f 0xd621bdc1a706f5 0xb741844317862e 0x110617083088853) (w 0xa4a071c0c501c5 0xc0406a818d831a 0x111615684438606 0x49c0a14447823e)) (q (w 0x63c01644498746 0x5f2044c0890116 0xfec07a408b81aa 0x112e06a8282831f) (w 0xf7e0ba81a907bd 0x8820ffc24f03fd 0xc220a5c1490296 0xb7c12542218446)))) (q (q (q (w 0x16c16082bf01aa 0x222226c43100ba 0xc0a003c00700f6 0x47c044c301031a) (w 0x16c0a180d5031b 0xbf617e83b0889f 0xeac1c581e7081e 0xd141ef82fb075a)) (q (w 0xecc148828707d2 0x4d406580d500e6 0xea41dd82c700b6 0xee42268007076e) (w 0x1124094811f023a 0xe6c08683b501f2 0x42408180b1089e 0x50c0a2810701fe))) (q (q (w 0x79e0fc8070800f 0x6a41d5822502b1 0xb7c1db41598346 0x91413182c704ba) (w 0xf1c13982ed05d6 0xa741b5836f081e 0xa1c1f183b102b2 0xb1c132842c82b3)) (q (w 0xf0c0d1820b0762 0xc24121824105c6 0x7c40fb83ad0446 0xa1c0f383af02b2) (w 0x3ac00480e90766 0xab406580d501a6 0xee409180070892 0x41c1cd80f90252))))))) (q (q (q (q (q (q (w 0xeea003c109076a 0xe6c0498007088a 0x2bc22481070212 0x1e0a28143023e) (w 0x24e07880d50825 0x1e00383fb0289 0x7ca0a1c4470285 0x56615e82c105c2)) (q (w 0x3d20f3c0b30705 0x87a008c011002e 0x77410e8189042e 0x6260d2822e802f) (w 0x5e18080170609 0x29a0eec2d30601 0x113403f41f38372 0x43c0998135004e))) (q (q (w 0x46608c8402804f 0xe8a0e0c1c1029d 0x5020fbc3b903ee 0x30c07a421781fe) (w 0xe3c12540c7818e 0x30420a80b0843f 0x90e06a84228483 0x742148c0e70545)) (q (w 0x89c01c41d180ba 0x50e05781428073 0x552151c1110899 0x394149415585c6) (w 0x418c8034857b 0x10c0f1808f001a 0xe8c05381f500d2 0xfd4191822b0122)))) (q (q (q (w 0x2c408f81408003 0x2d402d80cf01d2 0x95c15c824c806b 0x8ae014817e816b) (w 0x95e08381090871 0x9ba18cc2630825 0x49212ec25d0576 0xef2092c321066a)) (q (w 0x22137c39f0352 0x10f414b42bb807a 0x9941e8429784fe 0xd341b543218796) (w 0x9de0ba82768647 0x4da19ac0d50659 0x40600280cf0202 0x29c0da821d0119))) (q (q (w 0xa3c0258041005a 0x14c15282a901ea 0x4bc00480c90182 0x4dc20a813501a6) (w 0x7a4172402d824e 0x7440a7826902ce 0x85411980270612 0x47c20a83030472)) (q (w 0x9e04f80c90162 0x12e047817504f9 0x4d2029c0750766 0xcc202ac05700aa) (w 0x49c201405780ea 0x7e0b7801e811b 0x1ac0a7c1270281 0x156084801100aa))))) (q (q (q (q (w 0x7fa035c3510841 0xc2415882cd03f6 0x1bc11d82370606 0x1be15282a90316) (w 0xd641a18175086d 0x1bc1d781f90462 0xee415480930346 0xeac20183470192)) (q (w 0x35401f80150766 0x2ac05980f101ea 0x1c0488109015a 0x1be04683a300aa) (w 0x105411d8087014d 0x47c15480930606 0x2ce0d383808127 0x14001807f0829))) (q (q (w 0x5d41d94167825e 0xebc04f816682df 0xe6c04982630166 0x1c04880f5006e) (w 0x4bc1dc81230746 0x2340848101068e 0xa5201bc06f0806 0x10341368149004e)) (q (w 0x8ec18140278212 0x42401382a90826 0x68c02b40938806 0xa320b3c3b30552) (w 0x59c13682a10292 0x103404883a9014e 0x94418b4167875e 0x7e40d3837b0462)))) (q (q (q (w 0x2741cd80330166 0xecc04983af02ce 0x3cc14280cb01aa 0x4c00783b1081a) (w 0x1c0488037016e 0x48c00183a300aa 0xd1c097811f0772 0x100c04681090202)) (q (w 0x86c0d9400f80de 0x66a01bc2a90826 0x9b4150814902fe 0xdc0f941678006) (w 0x103404981670552 0x3cc05b801901aa 0x3c1d5803f01ea 0x4041a3812f023e))) (q (q (w 0x1c084806f0806 0x29a007c08d00aa 0xba01bc1b9036e 0xec026402f8322) (w 0x3d412a819e809b 0x1cc0e3805e80df 0xc541fa808f03c2 0x1a4176838506fe)) (q (w 0x3bc0aa83ad03ee 0x9c112806f0062 0x7c017804d014e 0xdc15482a704c6) (w 0xe8c02a80070122 0x48c08e8119011a 0x42405881290772 0x33c00780d30012)))))) (q (q (q (q (q (w 0x1ec09a401f8806 0x33c0588119003e 0x7e00780d30012 0x324096802d0825) (w 0x42404f807b0806 0x34c00480cf000e 0x3242014027801e 0x7c01380370552)) (q (w 0x7e04680070212 0x88c1d6842f0689 0xedc20a830900e6 0x100c08f83b90546) (w 0x2e412980b104ce 0x29402080f5018e 0x2341d180070212 0x1082017c00f0012))) (q (q (w 0xbb41bf8351085e 0x47c09483b903f2 0x98c09180c90162 0xe8c01783af0806) (w 0xbe1d483ab011a 0xecc0488057075d 0xde15481a30752 0x3d406080350171)) (q (w 0x29411d80410606 0xaa42098141006e 0xecc0038109005e 0x3c0698009019e) (w 0x2ca017c01f0756 0x4a41dc802d0632 0xe6c1d780b10246 0x27c03d80270806)))) (q (q (q (w 0x7c1d5802f013a 0x42406980cf0012 0x2341d180070122 0x8409b401f801e) (w 0x3cc007830f004f 0x9c079402d8212 0x7e00f802c804f 0x7c06a8109004d)) (q (w 0x3c00f80d5061e 0x7e0728132801f 0x6a40ba80330411 0x2a419b813c804f) (w 0xcc1f883aa805b 0xddc1d6831d0092 0x1c414e841703ea 0xebc1cd83a3035e))) (q (q (w 0xea404e809b013e 0x374144813b01be 0x3c1da80070122 0x1c0488432805f) (w 0x45c0164035835e 0xa1c20d82fb01f6 0x10d40ab8400805b 0x16c09b8009084a)) (q (w 0xb41d980d5069e 0x5b40d78091041a 0xd41ad838d06be 0x27c1d7809d0736) (w 0xed401783a9000e 0x75c090402d801e 0x940d0403583b2 0x6a41404025807e))))) (q (q (q (q (w 0xde1cd83b70756 0xed2020c2110059 0xee201bc00f006e 0xeaa026c3b7058e) (w 0xfec196405584ae 0x17e081814080af 0x134058806f825a 0x1ee16282a3021a)) (q (w 0x484069805100fd 0x6ea028c133026a 0xecc13a836906aa 0x2360b880cb01aa) (w 0x4dc049c02900fd 0x4a4028807b011a 0x10401680810162 0x14603782f9058a))) (q (q (w 0x1ee09b805b0125 0x144026408d819e 0x24e0168081011a 0x14404982e10405) (w 0xd9c1c9830905f6 0xa1c13a8225047e 0x5240a68183030a 0x3540bf83b30302)) (q (w 0x23403d80cb01a6 0xb4040800f076a 0x5c400380a30082 0x3e40f7819c80a3) (w 0xeb2046c40b007a 0x3c21c409383ee 0xcc034808e8153 0x2ce1cd83a3075a)))) (q (q (q (w 0xa1414384010765 0x8d421182ee818f 0xcb4184813f07f6 0x37606a82830832) (w 0x3e414e806b06d5 0x31c020802d0282 0x3741d9800f076a 0x1c05280a900a2)) (q (w 0x5440a3801a80d7 0x6540cb817702e6 0x1a41c6830d0692 0xc9419383290066) (w 0x2cc1cd83a3075a 0x16c03981130556 0x2c406781370266 0x24403581230252))) (q (q (w 0x31c0518041005a 0x1bc173800f076a 0x2a402880dd0766 0x10a200dc007014a) (w 0x6e1d5801b0446 0x1ae05880cf0821 0x37e135816b03a5 0x396112823d02c9)) (q (w 0x3ac1e983f30339 0x394179842305aa 0x1ac094814101be 0xc2416c82dd05b6) (w 0x1c037801b044a 0x19200dc051001e 0xa8c1608121006a 0x43c1c682fb058a)))))))) (q (q (q (q (q (q (q (w 0xa74058824b06da 0xdc407c81030802 0x20417a82170282 0x1c0518041005a) (w 0x3c1da8051018e 0xc1c01240358346 0xe8c03483c2804b 0xbec1cb8315011e)) (q (w 0x10c401882c500e6 0x9400483c50546 0xaac01a813f0816 0x28c020809105ca) (w 0xed402880c7000e 0xd6183801b001e 0x2402d80cb05f9 0x23414e80f9004a))) (q (q (w 0xe4c190840f02da 0xbec21683b30716 0xb8419e804d01a2 0xbd40d181b1006a) (w 0xed402880c70082 0x96183801b001e 0xba201ac14b02bd 0x9cc1c3806584ca)) (q (w 0xe2c1c8840f078e 0x77c170804d05f6 0x8fa046c00f076a 0xec40468165006a) (w 0x3ac1d981410246 0x2402d80cb01aa 0xf640ce8199007a 0xb404082f5004a)))) (q (q (q (w 0xed402880c70082 0x96183801b001e 0xb4103841d076d 0x13417d838b06a2) (w 0xed402880c70036 0xb7c1718041001e 0xb8c0494025804a 0xee413282eb0762)) (q (w 0xa7407c81410246 0xe4c1c8816d078e 0x28c02082fb085a 0x3c1da8051018e) (w 0x941d580a90036 0xa6201ac007014a 0x99403481530646 0xe8c1dc83c30126))) (q (q (w 0xaac17083530762 0xeac0548035009a 0x28c0528307004a 0xed402880c7000e) (w 0xeaa012c01b001e 0xc240a98035844a 0xeb4049806903c6 0x88400380a30746)) (q (w 0x99414c836b07ea 0x2361dc800f076a 0x9c0e382490765 0xeac03480750676) (w 0x88c11283ad0126 0xe6c00783b506a6 0x1c05183a3014a 0x24e0878056804f))))) (q (q (q (q (w 0x134013808d0761 0x31c020802d058a 0x6c00783b500a2 0x9420283ab0152) (w 0x2ca00dc007014a 0x294048822300ea 0xc5418480070146 0xeac00d82fb072e)) (q (w 0x1440638025080a 0x104016800f076a 0x31c1be829c8037 0x49c019843f02e2) (w 0xb404080a70736 0x5b41ac8343034a 0x1c048818906be 0xebc00783b50082))) (q (q (w 0xccc07e40258036 0xd8414e80278176 0xcd41d94051834a 0x10c0838051050e) (w 0xb409c802f004a 0x2440c4835f02da 0x3c1da8041000e 0xd92012c01b075e)) (q (w 0x3e4083839b035e 0x2040a780a680a3 0x6c1d78051005a 0x1c048800f076a) (w 0x9c14c408d8082 0x13c0004027853a 0xeb4004807502f2 0x6740cd82270032)))) (q (q (q (w 0x9d40b880270346 0x3d406580d50766 0x10c01d80a101e6 0xd7c207816d011a) (w 0x4e4040802f06b2 0xebc028840b005a 0x3c1da80410036 0x941d580070122)) (q (w 0x2402c80b88003 0xeb41dc803900de 0x3d41d181f503f2 0x6bc1cd803b0142) (w 0x8b411781f10346 0x244028840b0002 0x10400783b5000e 0x941d5801b075e))) (q (q (w 0x35403d84008003 0x414282870766 0x3c1da802d0102 0x6605b824c8003) (w 0xfec01f810f01ee 0x4cc02d832d0012 0x9fc200817b0037 0xa1c1d9828501aa)) (q (w 0x822012c00f076a 0x3dc018803705ee 0x24087824d016e 0xa4083805507f6) (w 0x4dc196810b00e6 0x941d5813300b6 0x354200827f02e2 0xed414282870766)))))) (q (q (q (q (q (w 0xd5c1784025801e 0xa0c06e8419075e 0xfb400080070122 0xed4012829d06ea) (w 0x640044027801e 0xc407b82970052 0xd0c0138171032a 0xa74087804d06d6)) (q (w 0x40c02a80b10672 0xbd407c813f01fe 0x400783b5000e 0x16c09983ab004a) (w 0x2941d74019826e 0x65421f80278152 0xa600783b5000e 0xed400381a5004d))) (q (q (w 0x641964027801e 0xdc412c819a8033 0xf4189824d01ee 0x4dc00d810f02f6) (w 0x40c14b80b10266 0x64196800f01fe 0xfc187401985ea 0xee200dc40b01e6)) (q (w 0x7e40f8841705e2 0xebc1cd83a300e2 0xed4048809b013e 0x3e40128001001e) (w 0xb6003813f020e 0xc2a017c21300a1 0xac03080630016 0x109c04280830012)))) (q (q (q (w 0x6ac02d813700e6 0xa7414d81a302c2 0xe5c1c9831f02da 0x641d980010782) (w 0x894083839b01f2 0xbc1d780a30746 0x9400d802d0752 0x1c048800f076a)) (q (w 0x6c01683a90422 0x3406d80cc8017 0xa40c98275053a 0x1dc1a1840f02da) (w 0xcbc1c5839300f2 0x3c1da82110782 0x5d401380250002 0x641d9800b0756))) (q (q (w 0xebc03981be801b 0xed4003809f026e 0x641d98001001e 0xea2005c00b0756) (w 0xd8a005c00b001a 0x2840ce83a3044e 0x68c0d7839b0076 0x8bc11681710756)) (q (w 0x103c1f682750312 0x2441e0838b072a 0x400783b5000e 0x3541d980cb004a) (w 0xc42006c20d0016 0x18c047834100ce 0x20c023802b00c2 0xe5c18a831f010a))))) (q (q (q (q (w 0x660d581ad0782 0xebc003809f0799 0x1d400c401b801a 0x3c1da80910036) (w 0x2c06a83b30002 0x2941cd809f0752 0x341d780a30746 0x1140474019800e)) (q (w 0xeb40348075010a 0xe6c04f83a90122 0x1c05183a3014a 0x10140ba83aa8037) (w 0xfac1d882470786 0xecc00d81df0446 0x5b41398275053a 0xe4c18a831f081e))) (q (q (w 0xed41e083970716 0x32c0128001001e 0xebc00580d50766 0xea41088019001a) (w 0x1c00683af013e 0x2e057818c8003 0x2241f782c905ad 0x7e40d783dc801b)) (q (w 0x6e08f800c8033 0x9616881db05dd 0xeb2014c2e107e1 0x512015c3a300d2) (w 0xc0a016c0a5020e 0x1740ac402f8596 0x6f40e040378582 0xf6069807c8073)))) (q (q (q (w 0x3da020c03f01e9 0x6941d04043807e 0xeea022c3bf073a 0x25c0c440478002) (w 0x1403f404d834a 0x9ec09940058006 0x2bc1678088809f 0x4d41ff807e80a3)) (q (w 0x1660c2822a80ab 0x12a00cc0990031 0x46c181404b80ea 0x3d407180f680c3) (w 0x19e03d828280c7 0x1a61d580330735 0x101a03bc14906e5 0x69c19f4079821e))) (q (q (w 0x4dc03c813480fb 0x56c05b826080f3 0x1f604a807c80ff 0x20606a80930265) (w 0x4cc196810f07f1 0x5bc107408381aa 0xebc03a8081004e 0x110411183a90756)) (q (w 0x1f203ac0070122 0x3541d9839b02ea 0x2741d583af026e 0x1c03a8219010e) (w 0x2e203ac0470416 0x4a420840138026 0xd1c0a0407d8282 0x19a03ec07d019e))))))) (q (q (q (q (q (q (w 0x10c15d406781aa 0xf601e80668103 0xeca033c2ad0821 0x1042042c3b1048e) (w 0x80406a84230106 0xac02940838606 0x28c01983a90106 0x9c0488233013e)) (q (w 0x88c01680070736 0x107a016c047006a 0x3fc19640338256 0x1740e74053819e) (w 0x3cc00980f080bb 0x2bc16980888027 0x23621183008107 0xd7a02ec1d500b9))) (q (q (w 0x12602482310636 0xc02049c3e50111 0xabc15c824b009e 0x2fc195409585be) (w 0x104204bc0d501e6 0xf2204cc3030846 0x1d204dc04504de 0x21c03d40298052)) (q (w 0x1d6099813700c2 0xd1c00580c1025d 0x3a406a8141024e 0x1d4141808880f7) (w 0xcb41fd811b016a 0x14c007807b0266 0x16c15d407b808e 0x5a021c04301ee)))) (q (q (q (w 0x5e1e9819d0522 0x16418281870579 0xfec08d8135002e 0x14c06a808901ea) (w 0x97c1ed808e802f 0x10c41e1802b00e6 0xee400682ab05c2 0x49c1a3800b0746)) (q (w 0x3ac00481410246 0xb1400b8031007e 0x10c06980d50112 0x244007830900f6) (w 0x2e0238053000e 0xd1c1d180190771 0xe6c0a08123024e 0xbfa00cc03b01d6))) (q (q (w 0xee41fb825d07aa 0x144041839b049e 0x63c07c81070206 0xee1d7830701ea) (w 0x3a40a080c103d9 0x24c16280190076 0x24400783b501aa 0x89c0238053000e)) (q (w 0x941dc4019875e 0x82c043843b0392 0x1cc09f8423076e 0xcb41fd810f00c2) (w 0xeb400c8133026e 0xc1c01a8227075e 0xeac00380910016 0x2bc208400b808e))))) (q (q (q (q (w 0x9600783b48033 0x1fa013c0270015 0xec1da403585c6 0x17404a82be8077) (w 0xde09a8303006e 0x25a01fc303008d 0x5f2011c08b0046 0x72c023403d807a)) (q (w 0xf8406980568087 0x7c1824035806a 0x30c058801f808e 0xb0c0f2825b04c2) (w 0xd601482e1006a 0xb840e681110585 0x11c014802e80a3 0x11c0148302805f))) (q (q (w 0x144019805480af 0x152019c057056e 0xe64032405580a2 0xee41ee83a507ae) (w 0xf3c1d383dc80b3 0xa141d7804500b2 0x40c0a08123001e 0xc1400e8091013a)) (q (w 0xa4111803300aa 0xbc1138047006a 0x7602b82b7058a 0xa3c01c81630385) (w 0xf2019c2a50552 0x5740a4829301b2 0x5403140038006 0x88c019800307c2)))) (q (q (q (w 0xb0c11380350086 0x7aa001c2e1008e 0x2417080030022 0x32418283fd00a2) (w 0x11c01480c50182 0x502001c01d0156 0x17a001c00307f6 0x5a2008c0ab07ce)) (q (w 0x8140a48293020a 0x88c11380230022 0xc055802f0086 0xe0148047060a) (w 0x33c18280e70025 0xd402380030162 0xad401f40038052 0xa400f80290006))) (q (q (w 0xd2c0ca40118162 0xad4027401384e2 0xc0148303060a 0xecc0ba8012802b) (w 0x3d4018800b004e 0xc141428103043e 0x4405582450052 0xe0238003002a)) (q (w 0xeea008c0290811 0x40018011059e 0xe04080f68003 0x1102002c005026d) (w 0x1d40a140018002 0x4606a844b0822 0x222009c0cf0031 0x97c1dc40158036)))))) (q (q (q (q (q (w 0x48c0478327078e 0x1cc01881450122 0xcd40078089058a 0x5040298347075a) (w 0x6600083a30056 0xc241ee802d075d 0xed416282b30352 0x2440a081230112)) (q (w 0xee41cd800f028a 0x41d6834703ee 0x79c02083ab0282 0x6409a807907c2) (w 0xcb4069833501de 0xb3c01b401980a6 0x90406081310162 0x6c00c80f48037))) (q (q (w 0x504029832d0002 0x660a0805307ce 0x2c421582cf0885 0x64084810301fe) (w 0x101403b81c48033 0x3b405a82590336 0xe12680d50006 0x2d4184802d0451)) (q (w 0x4cc1c4802101ae 0x1c41cd401b81aa 0x6c0028008803b 0x16c00882790006) (w 0xe2406a80870266 0xc0418180890516 0x2c40a181070032 0x492001c1090206)))) (q (q (q (w 0x2f4024807101c2 0xee41cd806906ba 0x2c01283af009a 0x244053806d07ee) (w 0xeba002c20b010e 0xa141fb8025003a 0x3e404d8005060a 0x50c0488115020e)) (q (w 0x46c09a82d3058a 0x40c05880030212 0xea4034804a800b 0xac00583b3004e) (w 0x41c002809f0146 0x90c08481430122 0x1608180b10006 0x1400b802d0075))) (q (q (w 0x90c21180eb01d2 0x2c40a180910006 0x52001c1090206 0x1f403380d5001e) (w 0x4c00c80030282 0x7f41bc40038032 0x774001828b05ba 0x93a002c1290106)) (q (w 0xaac12640098556 0x5e155806a8027 0x1042006c2ab0019 0xaac03340198556) (w 0x7615580988037 0x42000c001076d 0xaac00a40118556 0x5e0378016802b))))) (q (q (q (w 0x5a00fc003008d 0x33c0448015023e 0x56023800f0036 0x11c0078005002d) (w 0xdac2078276800b 0x3e4211829f0196 0x85c0a0800d0112 0x99400a83b3010a)) (q (w 0x2c00983b10022 0x9c0128047001e 0x972005c0050772 0x504056842301d2) (w 0x2400a800d0112 0x14c1718005001e 0xeba002c0470016 0xdd41f68221045e))) (q (w 0x74142820b053a 0x35407c8019011a 0x2c1718005066a 0x2440238025004e) (w 0xe0238003000e 0x18001003d 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1864341 : (runProg 5 (evenMask 217) (s1864341,get4 s1864341 0) p1864341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h31 h55 h79 h91 h94 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u87 := (R (R (R Z4017 u23 23) u27 27) u91 91)
  have u93 := (R (R (R Z4034 u27 27) u29 29) u91 91)
  have u96 := (R (R (R Z4035 u27 27) u32 32) u91 91)
  have good : Claims4 f s1864341 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2257,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z671,(R (R Z2750 u119 119) u125 125),Z671,Z671⟩,⟨(R u87 Z1212 87),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z1904 u97 97) u109 109),Z3860,(R (R Z1904 u97 97) u109 109),(R (R Z1904 u97 97) u109 109)⟩⟩,⟨⟨(R u65 Z231 65),(R Z2380 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z820 96),Z2897,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R Z1337 u94 94),Z3458,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2010 u119 119),Z3914,(R Z2010 u119 119),(R Z2010 u119 119)⟩⟩,⟨⟨(R Z348 u79 79),(R Z2484 u128 128),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u82 Z998 82),(R Z2963 u125 125),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z3641,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨Z2056,Z4118,Z2056,Z2056⟩⟩,⟨⟨Z460,(R Z2646 u119 119),Z460,Z460⟩,⟨(R u18 Z1095 18),(R u127 Z3056 127),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u34 Z1811 34),Z3762,(R u34 Z1811 34),(R u34 Z1811 34)⟩,(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u45 Z2300 45) u47 47) u61 61),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z718 u94 94),Z2768,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R u98 Z1942 98),Z3868,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2430 u79 79) u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2910 u119 119) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1433 96),Z3464,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2021,(R (R Z3944 u27 27) u91 91),Z2021,Z2021⟩⟩,⟨⟨Z377,Z2525,Z377,Z377⟩,⟨(R u82 Z1011 82),(R Z2989 u50 50),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u98 Z1735 98),Z3684,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u45 Z2076 45),Z4137,(R u45 Z2076 45),(R u45 Z2076 45)⟩⟩,⟨⟨(R u15 Z519 15),Z2679,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u87 Z1156 87),(R (R Z3093 u59 59) u64 64),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u98 Z1836 98),Z3808,(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2218⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 Z2339 45),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z777,(R Z2801 u114 114),Z777,Z777⟩,⟨(R u93 Z1280 93),Z3327,(R u93 Z1280 93),(R u93 Z1280 93)⟩,⟨(R u98 Z1950 98),Z3876,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z300,(R (R Z2460 u47 47) u64 64),Z300,Z300⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2941,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u93 Z1490 93),Z3524,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2039,(R (R Z4044 u27 27) u91 91),Z2039,Z2039⟩⟩,⟨⟨(R u65 Z437 65),Z2597,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1058 93),Z3003,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1751,Z3733,Z1751,Z1751⟩,⟨(R (R Z2115 u97 97) u109 109),Z4165,(R (R Z2115 u97 97) u109 109),(R (R Z2115 u97 97) u109 109)⟩⟩,⟨⟨Z590,(R (R Z2721 u55 55) u61 61),Z590,Z590⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z3122 u128 128),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1852,Z3829,Z1852,Z1852⟩,Z2223⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2371,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z795,(R (R Z2880 u55 55) u64 64),Z795,Z795⟩,⟨(R u82 Z1316 82),Z3385,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2005 u119 119),Z3881,(R Z2005 u119 119),(R Z2005 u119 119)⟩⟩,⟨⟨Z333,Z2474,Z333,Z333⟩,⟨(R (R Z967 u81 81) u91 91),Z2953,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨Z1519,Z3613,Z1519,Z1519⟩,⟨Z2047,(R (R Z4048 u27 27) u91 91),Z2047,Z2047⟩⟩,⟨⟨(R u65 Z447 65),Z2636,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1069 93),(R u127 Z3045 127),(R u93 Z1069 93),(R u93 Z1069 93)⟩,⟨Z1791,Z3758,Z1791,Z1791⟩,(R u98 Z2152 98)⟩,⟨⟨(R u45 Z627 45),Z2732,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1182,Z3195,Z1182,Z1182⟩,⟨(R u45 Z1872 45),Z3837,(R u45 Z1872 45),(R u45 Z1872 45)⟩,Z2242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2273,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z694,(R (R Z2752 u119 119) u125 125),Z694,Z694⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u98 Z1932 98),Z3861,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u127 Z2414 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z822 96),Z2901,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1394,Z3460,Z1394,Z1394⟩,⟨Z2011,(R (R Z3923 u27 27) u91 91),Z2011,Z2011⟩⟩,⟨⟨Z353,(R Z2486 u128 128),Z353,Z353⟩,⟨(R u82 Z1000 82),(R Z2964 u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z3680,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨Z2059,Z4121,Z2059,Z2059⟩⟩,⟨⟨Z472,Z2647,Z472,Z472⟩,⟨(R u82 Z1103 82),(R u127 Z3061 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u98 Z1826 98),Z3763,(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨⟨Z88,Z2329,Z88,Z88⟩,⟨(R Z720 u94 94),Z2787,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1235,Z3317,Z1235,Z1235⟩,⟨(R u98 Z1943 98),Z3873,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z249,Z2435,Z249,Z249⟩,⟨(R u82 Z906 82),Z2912,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u96 Z1437 96),Z3467,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2027,(R (R Z4038 u27 27) u91 91),Z2027,Z2027⟩⟩,⟨⟨Z388,(R (R (R Z2537 u81 81) u97 97) u114 114),Z388,Z388⟩,⟨Z1023,Z2992,Z1023,Z1023⟩,⟨(R u98 Z1736 98),Z3686,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2093,Z4155,Z2093,Z2093⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z2696 u114 114),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u87 Z1158 87),(R (R Z3094 u59 59) u64 64),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u98 Z1837 98),Z3826,(R u98 Z1837 98),(R u98 Z1837 98)⟩,Z2220⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2345,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u15 Z782 15),(R Z2802 u114 114),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R (R Z1285 u81 81) u91 91),Z3335,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3877,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R u15 Z309 15),Z2465,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u87 Z949 87),Z2942,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z3546,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2040,(R (R Z4045 u27 27) u91 91),Z2040,Z2040⟩⟩,⟨⟨(R u65 Z440 65),Z2629,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R u87 Z1063 87) 93),Z3004,(R u93 (R u87 Z1063 87) 93),(R u93 (R u87 Z1063 87) 93)⟩,⟨Z1763,Z3735,Z1763,Z1763⟩,(R u34 Z2131 34)⟩,⟨⟨Z618,(R (R Z2722 u55 55) u61 61),Z618,Z618⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z3123 u128 128),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1855,Z3830,Z1855,Z1855⟩,Z2229⟩⟩,⟨⟨⟨Z146,Z2374,Z146,Z146⟩,⟨(R u96 Z815 96),(R (R Z2881 u55 55) u64 64),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u82 Z1323 82),Z3395,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2007 u119 119),(R (R Z3901 u27 27) u91 91),(R Z2007 u119 119),(R Z2007 u119 119)⟩⟩,⟨⟨(R u87 Z336 87),Z2476,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u18 Z983 18),(R Z2959 u125 125),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1520,Z3620,Z1520,Z1520⟩,⟨Z2051,(R (R Z4049 u27 27) u91 91),Z2051,Z2051⟩⟩,⟨⟨(R u65 Z449 65),(R Z2641 u119 119),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1077 18),(R u127 Z3049 127),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1792,Z3759,Z1792,Z1792⟩,(R u98 Z2154 98)⟩,⟨⟨(R u93 Z650 93),Z2733,(R u93 Z650 93),(R u93 Z650 93)⟩,⟨Z1201,(R (R Z3198 u61 61) u64 64),Z1201,Z1201⟩,⟨Z1894,Z3848,Z1894,Z1894⟩,Z2250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2275,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z695,Z2753,Z695,Z695⟩,⟨(R u87 Z1215 87),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u98 Z1936 98),Z3864,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u65 Z233 65),(R u127 Z2416 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z823 96),(R (R Z2907 u119 119) u128 128),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R (R Z1415 u27 27) u32 32),Z3462,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2019,Z3934,Z2019,Z2019⟩⟩,⟨⟨Z356,Z2488,Z356,Z356⟩,⟨(R u82 Z1007 82),Z2965,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z3682,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨Z2063,Z4122,Z2063,Z2063⟩⟩,⟨⟨(R Z507 u66 66),Z2652,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u82 Z1109 82),(R Z3068 u91 91),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 Z1827 98),Z3801,(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2207⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u45 Z2332 45),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z722 u94 94),Z2788,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1267 93),Z3321,(R u93 Z1267 93),(R u93 Z1267 93)⟩,⟨(R u98 Z1948 98),Z3874,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z2458 u47 47) u64 64),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z907 82),(R (R Z2934 u59 59) u61 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 Z1438 96),Z3489,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2030,(R (R Z4039 u27 27) u91 91),Z2030,Z2030⟩⟩,⟨⟨Z402,(R (R (R Z2538 u81 81) u97 97) u114 114),Z402,Z402⟩,⟨(R (R (R Z1044 u17 17) u23 23) u29 29),Z2997,(R (R (R Z1044 u17 17) u23 23) u29 29),(R (R (R Z1044 u17 17) u23 23) u29 29)⟩,⟨(R u98 Z1739 98),Z3716,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2106,Z4156,Z2106,Z2106⟩⟩,⟨⟨Z565,(R Z2697 u114 114),Z565,Z565⟩,⟨(R u87 Z1161 87),(R (R Z3096 u59 59) u64 64),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u98 Z1839 98),Z3827,(R u98 Z1839 98),(R u98 Z1839 98)⟩,Z2221⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2367,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z786 15),(R Z2804 u114 114),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1288,Z3339,Z1288,Z1288⟩,⟨(R (R Z1982 u47 47) u55 55),Z3878,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨(R Z323 u23 23),Z2468,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z950 87),Z2947,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z3582,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2043,(R (R Z4046 u27 27) u91 91),Z2043,Z2043⟩⟩,⟨⟨(R u65 Z443 65),Z2630,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u93 (R u87 Z1064 87) 93),Z3007,(R u93 (R u87 Z1064 87) 93),(R u93 (R u87 Z1064 87) 93)⟩,⟨Z1789,Z3739,Z1789,Z1789⟩,(R u98 Z2148 98)⟩,⟨⟨(R u45 (R u15 Z622 15) 45),(R (R Z2724 u55 55) u61 61),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z3177,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R u45 Z1866 45),Z3831,(R u45 Z1866 45),(R u45 Z1866 45)⟩,Z2230⟩⟩,⟨⟨⟨Z159,Z2375,Z159,Z159⟩,⟨(R u96 Z817 96),(R (R Z2883 u55 55) u64 64),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u82 Z1328 82),Z3399,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2008 u119 119),Z3906,(R Z2008 u119 119),(R Z2008 u119 119)⟩⟩,⟨⟨(R u87 Z342 87),Z2479,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u18 Z985 18),(R Z2960 u125 125),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1521 u29 29) u32 32),Z3632,(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩,⟨Z2053,Z4105,Z2053,Z2053⟩⟩,⟨⟨(R u65 Z450 65),(R Z2642 u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1087 18),(R u127 Z3050 127),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1795 u97 97),Z3760,(R Z1795 u97 97),(R Z1795 u97 97)⟩,(R u98 Z2160 98)⟩,⟨⟨(R u93 Z652 93),(R (R Z2747 u119 119) u125 125),(R u93 Z652 93),(R u93 Z652 93)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z3199 u61 61) u64 64),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R Z1900 u97 97) u109 109),Z3854,(R (R Z1900 u97 97) u109 109),(R (R Z1900 u97 97) u109 109)⟩,Z2252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z701,Z2755,Z701,Z701⟩,⟨(R u96 (R u87 Z1216 87) 96),(R u127 Z3258 127),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R u98 Z1937 98),Z3866,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u65 Z237 65),(R u127 Z2425 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z825 u79 79),(R (R Z2909 u119 119) u128 128),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u96 Z1432 96),Z3463,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2020,Z3936,Z2020,Z2020⟩⟩,⟨⟨Z357,Z2499,Z357,Z357⟩,⟨(R u82 Z1009 82),Z2966,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3683,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2064,Z4135,Z2064,Z2064⟩⟩,⟨⟨(R u15 Z517 15),Z2678,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u82 Z1115 82),Z3071,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 Z1828 98),Z3806,(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2217⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z2333 45),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u15 Z746 15) u47 47),Z2793,(R (R u15 Z746 15) u47 47),(R (R u15 Z746 15) u47 47)⟩,⟨(R u93 Z1268 93),Z3325,(R u93 Z1268 93),(R u93 Z1268 93)⟩,⟨(R u98 Z1949 98),Z3875,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z2459 u47 47) u64 64),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z910 82),Z2940,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1444 u91 91),Z3491,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2031,(R (R Z4041 u27 27) u91 91),Z2031,Z2031⟩⟩,⟨⟨Z406,(R (R (R Z2539 u81 81) u97 97) u114 114),Z406,Z406⟩,⟨(R u93 (R u87 Z1051 87) 93),Z2998,(R u93 (R u87 Z1051 87) 93),(R u93 (R u87 Z1051 87) 93)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z2112 u97 97) u109 109),Z4163,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩⟩,⟨⟨Z588,(R Z2699 u114 114),Z588,Z588⟩,⟨(R u87 Z1167 87),(R Z3120 u128 128),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u98 Z1841 98),Z3828,(R u98 Z1841 98),(R u98 Z1841 98)⟩,Z2222⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2369,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z788,(R Z2805 u114 114),Z788,Z788⟩,⟨(R u18 Z1306 18),Z3341,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3879,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨(R u87 Z332 87),Z2470,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z962 87),Z2948,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z3601,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2045,(R (R Z4047 u27 27) u91 91),Z2045,Z2045⟩⟩,⟨⟨(R u65 Z446 65),Z2635,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1065 87),(R Z3015 u114 114),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1790,Z3756,Z1790,Z1790⟩,(R u98 Z2151 98)⟩,⟨⟨(R u45 Z625 45),(R (R Z2726 u55 55) u61 61),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z3194,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1868,Z3832,Z1868,Z1868⟩,Z2233⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z2377 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z819 96),(R (R Z2884 u55 55) u64 64),(R u96 Z819 96),(R u96 Z819 96)⟩,⟨(R u82 Z1329 82),Z3434,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2009 u119 119),Z3909,(R Z2009 u119 119),(R Z2009 u119 119)⟩⟩,⟨⟨(R u87 Z345 87),(R Z2482 u128 128),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u82 Z997 82),(R Z2961 u125 125),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u96 Z1649 96),Z3639,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2054,Z4110,Z2054,Z2054⟩⟩,⟨⟨Z455,(R Z2643 u119 119),Z455,Z455⟩,⟨(R u18 Z1093 18),(R u127 Z3055 127),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z1796 u97 97),Z3761,(R Z1796 u97 97),(R Z1796 u97 97)⟩,Z2170⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R (R Z2748 u119 119) u125 125),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z3201 u61 61) u64 64),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R (R Z1903 u97 97) u109 109),Z3858,(R (R Z1903 u97 97) u109 109),(R (R Z1903 u97 97) u109 109)⟩,Z2254⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1864341 ok1864341)
