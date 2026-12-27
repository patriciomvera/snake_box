import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524493969) (lf 123709890961617) (lf 123157785346106)) (node (lf 1187857) (lf 35738222026781) (lf 549502933931933778) (lf 16107044970)) (node (lf 103914386137229) (lf 47834058006599) (lf 3227941) (lf 103914386137229)) (node (lf 1368103) (lf 1728595) (lf 138548935098396) (lf 1368103))) (node (node (lf 10134610055) (lf 63225878470707) (lf 61029808365607) (lf 138551351017536)) (node (lf 12013756563) (lf 139101174472877) (lf 16443580633) (lf 12013756563)) (node (lf 35736342749213) (lf 13758980235) (lf 85771570872336) (lf 35736342749213)) (node (lf 11879653513) (lf 53332287348821) (lf 16107044894) (lf 11879653513))) (node (node (lf 13624254603) (lf 279253966913945638) (lf 4501501008774590709802) (lf 15369617486)) (node (lf 30238650327047) (lf 35738222010417) (lf 139104664395965) (lf 30238650327047)) (node (lf 53330676293649) (lf 114912858300559) (lf 138548129792016) (lf 53330676293649)) (node (lf 3288703019) (lf 14765605018) (lf 1335410) (lf 3288703019))) (node (node (lf 25840603766799) (lf 1531963) (lf 7449927759) (lf 15033253984)) (node (lf 17044376608779) (lf 680003) (lf 576527829895462974) (lf 17044376608779)) (node (lf 319523) (lf 114912858316945) (lf 10201481240) (lf 319523)) (node (lf 97318524510351) (lf 139103322218701) (lf 12885426230) (lf 97318524510351)))) (node (node (node (lf 1597575) (lf 132503030849681) (lf 123709823844560) (lf 131953878499386)) (node (lf 6493974569610265067656) (lf 68723570745373) (lf 2007157) (lf 138554572243056)) (node (lf 8117414157133615939724) (lf 109964519030918) (lf 3309863) (lf 8117414157133615939724)) (node (lf 88859811084653856798556166) (lf 14832804051) (lf 442398) (lf 88859811084653856798556166))) (node (node (lf 13355901063) (lf 3825639475) (lf 1908841) (lf 15033172035)) (node (lf 10182981059645284720658) (lf 9298010295745849426076) (lf 8389615723) (lf 10182981059645284720658)) (node (lf 53328528793625) (lf 14027432139) (lf 9664118800) (lf 53328528793625)) (node (lf 1400875) (lf 123709622493337) (lf 1335350) (lf 1400875))) (node (node (lf 11476885643) (lf 1515577) (lf 139104396091565) (lf 13825359950)) (node (lf 10134634630) (lf 4722659250934311682080) (lf 139104597278908) (lf 10134634630)) (node (lf 106113677893777) (lf 114363102445710) (lf 95667712540696) (lf 106113677893777)) (node (lf 12685025453) (lf 68725987057693) (lf 105564793733166) (lf 12685025453))) (node (node (lf 43432789794827) (lf 4501284809600976371738) (lf 70926084153393) (lf 835685)) (node (lf 10537361547) (lf 1728707) (lf 8657969249) (lf 10537361547)) (node (lf 1400995) (lf 132506252353743) (lf 95667980976156) (lf 1400995)) (node (lf 96768768655502) (lf 139103053652125) (lf 704566) (lf 96768768655502)))) (node (node (node (lf 1335443) (lf 106114751733905) (lf 123709555343520) (lf 113262583201856)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 139104664330421) (lf 7674638256168252833928)) (node (lf 2287540397372235497486) (lf 15638012103) (lf 3342661) (lf 2287540397372235497486)) (node (lf 1384489) (lf 16443449557) (lf 1597470) (lf 1384489))) (node (node (lf 92919001391241) (lf 16443154611) (lf 16175145161) (lf 868419)) (node (lf 810733705035423890) (lf 4362592287) (lf 8255266875) (lf 810733705035423890)) (node (lf 18143888220177) (lf 14832771277) (lf 113259361976336) (lf 18143888220177)) (node (lf 90068884478223274941366282) (lf 15101272217) (lf 13825761358) (lf 90068884478223274941366282))) (node (node (lf 24740957921293) (lf 31339772715033) (lf 1135037413527748780) (lf 835670)) (node (lf 101715094462613) (lf 106115557105825) (lf 1056863) (lf 101715094462613)) (node (lf 123705863905425) (lf 53331750412305) (lf 13087473688) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 15101305037) (lf 123156980039726) (lf 8707709976289488486540))) (node (node (lf 113809185431691) (lf 103366643826858) (lf 132507057856689) (lf 16108003440)) (node (lf 837755303000948874) (lf 1679561) (lf 3187075) (lf 837755303000948874)) (node (lf 1482915) (lf 123709085556881) (lf 113260167282716) (lf 1482915)) (node (lf 62126769446959) (lf 6376054863) (lf 868406) (lf 62126769446959)))) (node (node (node (lf 9597689991) (lf 7084346957107568115856) (lf 860261) (lf 12885737536)) (node (lf 14161191059) (lf 139100906021021) (lf 2007225) (lf 14161191059)) (node (lf 3468267126078467915790) (lf 14564270217) (lf 3252619) (lf 3468267126078467915790)) (node (lf 11879653543) (lf 423386749323591702) (lf 827422) (lf 11879653543))) (node (node (lf 900812294115631238) (lf 12685058197) (lf 1080992018976014504) (lf 16912449603)) (node (lf 30238650343447) (lf 4228309039) (lf 68726792364093) (lf 30238650343447)) (node (lf 53328528777233) (lf 1695823) (lf 9664512016) (lf 53328528777233)) (node (lf 837765199746654370) (lf 14832722075) (lf 1335398) (lf 837765199746654370))) (node (node (lf 918828892453707914) (lf 106115288604825) (lf 7584210991) (lf 16912449622)) (node (lf 7969822190145161576584) (lf 106115490054304) (lf 1007679) (lf 7969822190145161576584)) (node (lf 1008894837687255184) (lf 62127843385361) (lf 15369175064) (lf 1008894837687255184)) (node (lf 4058562945784431853582) (lf 16980353229) (lf 131953073193006) (lf 4058562945784431853582))) (node (node (lf 113811198697607) (lf 102816283967642) (lf 132506990739632) (lf 868454)) (node (lf 3394471143134332092428) (lf 1876173) (lf 3350935) (lf 3394471143134332092428)) (node (lf 1482925) (lf 132505178546321) (lf 10469818396) (lf 1482925)) (node (lf 106114751783085) (lf 3579091739248066953248) (lf 105565599039546) (lf 106114751783085))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 123709890961569) (lf 15369453626)) (node (lf 97316511015053) (lf 68723839311931) (lf 549502933931933746) (lf 933994)) (node (lf 121508719730837) (lf 56630687948871) (lf 3309861) (lf 121508719730837)) (node (lf 30239724216359) (lf 14295916691) (lf 286750) (lf 30239724216359))) (node (node (lf 11208351879) (lf 63225610002451) (lf 495453140528414790) (lf 13826023502)) (node (lf 14161240211) (lf 139101174472861) (lf 15638143161) (lf 14161240211)) (node (lf 53328528793629) (lf 13893197963) (lf 9663922192) (lf 53328528793629)) (node (lf 15637815465) (lf 53332287348809) (lf 933918) (lf 15637815465))) (node (node (lf 10403045515) (lf 279253966913945622) (lf 1941613) (lf 13825261646)) (node (lf 47832447049751) (lf 70922862567481) (lf 139104127525053) (lf 47832447049751)) (node (lf 88521223381137) (lf 113813078204559) (lf 85772107743256) (lf 88521223381137)) (node (lf 11879686315) (lf 120960373571738) (lf 16912769148) (lf 11879686315))) (node (node (lf 43432789811215) (lf 4501284810151336230954) (lf 7449927727) (lf 131956428636256)) (node (lf 32437673631771) (lf 811075) (lf 8658067569) (lf 32437673631771)) (node (lf 352291) (lf 123709085573321) (lf 138548666662936) (lf 352291)) (node (lf 96218744414351) (lf 123709890863261) (lf 548918) (lf 96218744414351)))) (node (node (node (lf 1204363) (lf 106114751766673) (lf 1013430876934635680) (lf 12483182650)) (node (lf 7674566190327676371080) (lf 106115557187765) (lf 16980549845) (lf 16912449650)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 3244331) (lf 8117414155484147122316)) (node (lf 96218610196615) (lf 16443416787) (lf 12482723870) (lf 96218610196615))) (node (node (lf 13356032135) (lf 12416622771) (lf 62129454243881) (lf 15033983072)) (node (lf 86321931657363) (lf 4362592315) (lf 8389615675) (lf 86321931657363)) (node (lf 35736342749201) (lf 14832738507) (lf 102264245534736) (lf 35736342749201)) (node (lf 58827026571307) (lf 14564368537) (lf 12483584058) (lf 58827026571307))) (node (node (lf 13624369291) (lf 35737953558581) (lf 132507057627309) (lf 138552290541646)) (node (lf 1253401) (lf 4722659250934043246624) (lf 139104060407996) (lf 1253401)) (node (lf 123705863938193) (lf 113813011087502) (lf 10200989720) (lf 123705863938193)) (node (lf 15906250925) (lf 68725718556701) (lf 13087653934) (lf 15906250925))) (node (node (lf 25840603750407) (lf 103916399583387) (lf 4722875450107926216784) (lf 1876070)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 8657969217) (lf 12550643867)) (node (lf 1466531) (lf 123709085573265) (lf 10469425180) (lf 1466531)) (node (lf 96218677297294) (lf 6510338135) (lf 15033172022) (lf 96218677297294)))) (node (node (node (lf 1597587) (lf 132504104607913) (lf 1013430876934635680) (lf 12885606464)) (node (lf 1204243) (lf 103916399665309) (lf 1135041811574325428) (lf 1204243)) (node (lf 3468267126628559306774) (lf 14564335817) (lf 3318163) (lf 3468267126628559306774)) (node (lf 3825541159) (lf 16443482325) (lf 13825064990) (lf 3825541159))) (node (node (lf 110511187435657) (lf 12685090997) (lf 16175145129) (lf 1597546)) (node (lf 954862087250813074) (lf 4228341815) (lf 2072701) (lf 954862087250813074)) (node (lf 35736342732825) (lf 15906513101) (lf 9664380944) (lf 35736342732825)) (node (lf 102816082665643) (lf 14564270233) (lf 1335382) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 106115288703129) (lf 7584211051) (lf 868438)) (node (lf 6789122479188201341064) (lf 106115288670369) (lf 1056831) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 62127843434513) (lf 113259898847256) (lf 123708011454617)) (node (lf 1433647) (lf 16980386013) (lf 15369355310) (lf 1433647))) (node (node (lf 113809185431687) (lf 103366643826842) (lf 132507057660081) (lf 1876082)) (node (lf 1286173) (lf 1745097) (lf 3195139) (lf 1286173)) (node (lf 1417385) (lf 132505178579089) (lf 10469687324) (lf 1417385)) (node (lf 62125695688721) (lf 6376054815) (lf 16107044918) (lf 62125695688721)))) (node (node (node (lf 10134560903) (lf 8855234388183685070992) (lf 1908965) (lf 12885770304)) (node (lf 10403111059) (lf 106115557138589) (lf 1908953) (lf 10403111059)) (node (lf 1318945) (lf 8560262142083443769480) (lf 3187075) (lf 1318945)) (node (lf 12416524455) (lf 423386749323493398) (lf 1875998) (lf 12416524455))) (node (node (lf 900812294652559497) (lf 16443220149) (lf 4501501009324950700106) (lf 16913031292)) (node (lf 47830836387863) (lf 4228309023) (lf 4722929499900524331068) (lf 47830836387863)) (node (lf 53330676293661) (lf 4058707078566841499718) (lf 9664544784) (lf 53330676293661)) (node (lf 783720904639398026) (lf 14161633435) (lf 868387) (lf 783720904639398026))) (node (node (lf 918828892453732493) (lf 12953526441) (lf 7449960551) (lf 15033213024)) (node (lf 7969822190145161560200) (lf 106115489988768) (lf 909407) (lf 7969822190145161560200)) (node (lf 1008911880453062808) (lf 62128917192721) (lf 10201382936) (lf 1008911880453062808)) (node (lf 4058562945784431820814) (lf 16980353181) (lf 11677876270) (lf 4058562945784431820814))) (node (node (lf 927820697673220230) (lf 1548349) (lf 132506990543024) (lf 16107044966)) (node (lf 103914386186389) (lf 1876181) (lf 3326229) (lf 103914386186389)) (node (lf 1876141) (lf 132506252353681) (lf 10469851164) (lf 1876141)) (node (lf 97318524526737) (lf 4722803383716721393696) (lf 13087752250) (lf 97318524526737))))) (node (node (node (node (lf 1204359) (lf 106114751783057) (lf 123709890896033) (lf 12483084346)) (node (lf 114909770817679) (lf 68723570860061) (lf 549502933931802674) (lf 16912449642)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 3326245) (lf 6936696433977169445004)) (node (lf 30239724199943) (lf 116562394103954) (lf 1335326) (lf 30239724199943))) (node (node (lf 13355835527) (lf 102816485367955) (lf 495453140528414758) (lf 704579)) (node (lf 14161436819) (lf 139100905971869) (lf 134155989614776) (lf 14161436819)) (node (lf 18144022437905) (lf 927853687049044106) (lf 10939924496) (lf 18144022437905)) (node (lf 15637881001) (lf 53332287348761) (lf 16912449566) (lf 15637881001))) (node (node (lf 11476787339) (lf 279253966913847318) (lf 68727060930667) (lf 13825294414)) (node (lf 10201784466) (lf 2398355985748246003744) (lf 139104597410012) (lf 10201784466)) (node (lf 106113677893785) (lf 114363102478534) (lf 10200793112) (lf 106113677893785)) (node (lf 12684992683) (lf 14094516378) (lf 11677384750) (lf 12684992683))) (node (node (lf 43433863553039) (lf 4501284810151336230938) (lf 7449731119) (lf 15033319520)) (node (lf 32437673615379) (lf 1630403) (lf 8658067553) (lf 32437673615379)) (node (lf 811043) (lf 132505178595529) (lf 10469228572) (lf 811043)) (node (lf 96768768688294) (lf 139103322218653) (lf 1597494) (lf 96768768688294)))) (node (node (node (lf 1335435) (lf 132504104607917) (lf 123709823844512) (lf 138550948364346)) (node (lf 7674638247921714299016) (lf 106115557187757) (lf 16980549813) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 3350935) (lf 8117414157133615890572)) (node (lf 95668787273890) (lf 14295916693) (lf 12885426206) (lf 95668787273890))) (node (node (lf 7305658333200028598407) (lf 12685058227) (lf 13282128667113555558440) (lf 1876163)) (node (lf 99516339658901) (lf 4362592311) (lf 8255332459) (lf 99516339658901)) (node (lf 53328528793617) (lf 15906480331) (lf 105562780467216) (lf 53328528793617)) (node (lf 58827831894059) (lf 15101272265) (lf 12886237248) (lf 58827831894059))) (node (node (lf 13624500363) (lf 35737953558569) (lf 139104127393965) (lf 15033172054)) (node (lf 3246879176145877762056) (lf 106115557171377) (lf 1056891) (lf 3246879176145877762056)) (node (lf 123708011454621) (lf 1712209) (lf 102264782405656) (lf 123708011454621)) (node (lf 15906349229) (lf 68725718491165) (lf 113261375242286) (lf 15906349229))) (node (node (lf 43432789794823) (lf 102816351084699) (lf 4722875450107926020144) (lf 868453)) (node (lf 12550627475) (lf 1646787) (lf 8657838145) (lf 12550627475)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 105563585773596) (lf 10773348927599370633250)) (node (lf 1450033) (lf 6510338127) (lf 1876022) (lf 1450033)))) (node (node (node (lf 873787397950750854) (lf 132503030800529) (lf 63229100089443) (lf 123158187999296)) (node (lf 10134659219) (lf 139100906021045) (lf 2007273) (lf 10134659219)) (node (lf 3468267126628559306766) (lf 15638077641) (lf 3211625) (lf 3468267126628559306766)) (node (lf 3825606697) (lf 14832803989) (lf 704542) (lf 3825606697))) (node (node (lf 110512261243017) (lf 12416622741) (lf 132506789159081) (lf 16107724912)) (node (lf 954862087519248530) (lf 4228341807) (lf 70926889558125) (lf 954862087519248530)) (node (lf 53328528777241) (lf 15906611405) (lf 123154966773776) (lf 53328528777241)) (node (lf 102815948431499) (lf 1008925627771322520) (lf 15033720928) (lf 102815948431499))) (node (node (lf 112710479126669) (lf 12953526453) (lf 7584211047) (lf 16107044950)) (node (lf 7969822190145161576596) (lf 869298094524989600) (lf 1007727) (lf 7969822190145161576596)) (node (lf 123708011454609) (lf 62128917192781) (lf 10201251864) (lf 123708011454609)) (node (lf 61026049777679) (lf 15101304989) (lf 11677777966) (lf 61026049777679))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 132506789224625) (lf 16912449637)) (node (lf 51131384602653) (lf 1876169) (lf 3293443) (lf 51131384602653)) (node (lf 1482921) (lf 132506252353737) (lf 123155772080156) (lf 1482921)) (node (lf 35737416605713) (lf 6375989279) (lf 933942) (lf 35737416605713)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 1941733) (lf 131954281152576)) (node (lf 12013723795) (lf 139101174472885) (lf 1908921) (lf 12013723795)) (node (lf 18144022470681) (lf 1663051) (lf 3219847) (lf 18144022470681)) (node (lf 15637749927) (lf 423386199232135190) (lf 835614) (lf 15637749927))) (node (node (lf 2885804043) (lf 9002857885867424759956) (lf 4501501009324950700074) (lf 13825130574)) (node (lf 47832447000599) (lf 4228243487) (lf 139104664527069) (lf 47832447000599)) (node (lf 53328528744465) (lf 4058707078566841499662) (lf 131951059927056) (lf 53328528744465)) (node (lf 837764100167843978) (lf 14765670602) (lf 1335402) (lf 837764100167843978))) (node (node (lf 1171471) (lf 12953526425) (lf 7449960527) (lf 15369764960)) (node (lf 1269787) (lf 106115221553312) (lf 909375) (lf 1269787)) (node (lf 1008911880453062800) (lf 123709085573325) (lf 10201415704) (lf 1008911880453062800)) (node (lf 4058562945234340462606) (lf 139103322218709) (lf 138550143057966) (lf 4058562945234340462606))) (node (node (lf 927837190414786698) (lf 35738222026805) (lf 132506722107568) (lf 933990)) (node (lf 103914386186381) (lf 1026937276964864194) (lf 3178789) (lf 103914386186381)) (node (lf 1876149) (lf 8265082710607389065360) (lf 131951865233436) (lf 1876149)) (node (lf 132503030849709) (lf 4722803383716721328160) (lf 113262180548666) (lf 132503030849709))))) (node (node (node (node (lf 1335431) (lf 132504104607919) (lf 123709622460577) (lf 12483117114)) (node (lf 97316510998665) (lf 68723570810909) (lf 549502383035138098) (lf 16107061360)) (node (lf 8117414157133615939732) (lf 113263121064130) (lf 3211559) (lf 8117414157133615939732)) (node (lf 56628540203047) (lf 14564368595) (lf 11677319198) (lf 56628540203047))) (node (node (lf 11208417415) (lf 98968060313746) (lf 495452590436827174) (lf 1597526)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 8389615731) (lf 7748434236364146507923)) (node (lf 35736342749209) (lf 1679437) (lf 95667175669776) (lf 35736342749209)) (node (lf 8560118009301034123400) (lf 15101272277) (lf 11678277678) (lf 8560118009301034123400))) (node (node (lf 13624270987) (lf 279253416822489110) (lf 139104396091597) (lf 131955220676686)) (node (lf 10201784454) (lf 4722659250934311747616) (lf 139104597409980) (lf 10201784454)) (node (lf 123705863938201) (lf 114363102478478) (lf 10939990040) (lf 123705863938201)) (node (lf 15906218155) (lf 1810525) (lf 102266258800686) (lf 15906218155))) (node (node (lf 25840603750411) (lf 4501284810151336165402) (lf 1974385) (lf 138553498501216)) (node (lf 32437673615371) (lf 1663171) (lf 8658067521) (lf 32437673615371)) (node (lf 1368227) (lf 114912858284177) (lf 10940022812) (lf 1368227)) (node (lf 96768768688270) (lf 139103053717661) (lf 13825065014) (lf 96768768688270)))) (node (node (node (lf 1597579) (lf 132503030833297) (lf 123709823778976) (lf 13087801408)) (node (lf 7674638256168252850316) (lf 106115557187741) (lf 16443416757) (lf 7674638256168252850316)) (node (lf 52228882915351) (lf 14564270279) (lf 3293509) (lf 52228882915351)) (node (lf 92370185240710) (lf 14832836821) (lf 548894) (lf 92370185240710))) (node (node (lf 22541666230281) (lf 12148170901) (lf 13282160193960214593576) (lf 1597542)) (node (lf 117108525703317) (lf 4362592303) (lf 8255332411) (lf 117108525703317)) (node (lf 53330676293663) (lf 13758980237) (lf 13087408144) (lf 53330676293663)) (node (lf 58827026554891) (lf 123709622395033) (lf 1597603) (lf 58827026554891))) (node (node (lf 7453250302387237781643) (lf 35737953558553) (lf 1080994217999302828) (lf 1876054)) (node (lf 84122774184073) (lf 106115557171361) (lf 1056879) (lf 84122774184073)) (node (lf 106113677861009) (lf 62128917192783) (lf 105563317338136) (lf 106113677861009)) (node (lf 15906218125) (lf 15101305045) (lf 11677646894) (lf 15906218125))) (node (node (lf 43433863667727) (lf 846779546229620890) (lf 132507057856721) (lf 1876074)) (node (lf 12550627467) (lf 1679555) (lf 3162371) (lf 12550627467)) (node (lf 1384611) (lf 132506252353741) (lf 13087506460) (lf 1384611)) (node (lf 35737416622097) (lf 6510338079) (lf 835638) (lf 35737416622097)))) (node (node (node (lf 2617368583) (lf 132504104607889) (lf 827491) (lf 15369502784)) (node (lf 12013707411) (lf 139100906021037) (lf 2007257) (lf 12013707411)) (node (lf 3468267126628559273998) (lf 15638143177) (lf 3309929) (lf 3468267126628559273998)) (node (lf 7046897705) (lf 9003002018649834406036) (lf 15033171998) (lf 7046897705))) (node (node (lf 756688309946753158) (lf 16443187381) (lf 15638012073) (lf 1597554)) (node (lf 1237015) (lf 4228341791) (lf 68727329235005) (lf 1237015)) (node (lf 35736342732817) (lf 15906480269) (lf 15369109520) (lf 35736342732817)) (node (lf 102816082649227) (lf 14832787659) (lf 835619) (lf 102816082649227))) (node (node (lf 918828891648401546) (lf 12416622745) (lf 7584211023) (lf 933974)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 1007711) (lf 7969822186296669536392)) (node (lf 864779649611399312) (lf 53331750395921) (lf 123155503644696) (lf 864779649611399312)) (node (lf 4058562945784431853606) (lf 16980353237) (lf 11677810734) (lf 4058562945784431853606))) (node (node (lf 113811198697611) (lf 846779546229620890) (lf 132506990739664) (lf 16913309820)) (node (lf 51131384569877) (lf 1745101) (lf 3326211) (lf 51131384569877)) (node (lf 1876137) (lf 123709085524113) (lf 15369207836) (lf 1876137)) (node (lf 62126769446929) (lf 1843297) (lf 16912449590) (lf 62126769446929)))) (node (node (node (lf 13355786375) (lf 63225610018867) (lf 2007269) (lf 12885835840)) (node (lf 14161207443) (lf 106115557073053) (lf 1777849) (lf 14161207443)) (node (lf 18144022470673) (lf 13893214411) (lf 83572547584016) (lf 18144022470673)) (node (lf 12416589993) (lf 1777753) (lf 868382) (lf 12416589993))) (node (node (lf 2885902347) (lf 31339772698647) (lf 4501501009324950503466) (lf 123159127523406)) (node (lf 30238650327059) (lf 1581121) (lf 139104664527037) (lf 30238650327059)) (node (lf 53330676293657) (lf 4058707078566841466894) (lf 9664610320) (lf 53330676293657)) (node (lf 1417261) (lf 14765670554) (lf 16107462768) (lf 1417261))) (node (node (lf 17043571204103) (lf 12416524441) (lf 7449960495) (lf 15033221216)) (node (lf 17044376608787) (lf 581699) (lf 778303) (lf 17044376608787)) (node (lf 1008911880453030032) (lf 132505178595533) (lf 131951596797976) (lf 1008911880453030032)) (node (lf 97318524510375) (lf 123709890928797) (lf 12482723894) (lf 97318524510375))) (node (node (lf 927837190414786694) (lf 35738222026797) (lf 1085497268139327664) (lf 16912449638)) (node (lf 121508719730843) (lf 1630279) (lf 3195173) (lf 121508719730843)) (node (lf 1026919682631073954) (lf 8855378520966094717072) (lf 10469916700) (lf 1026919682631073954)) (node (lf 106114751783081) (lf 4722803383716452892704) (lf 12482953274) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a346c31305f9 0x1752347c34b061a 0x1762348c67b08b2 0x1a46348845508c6) (w 0x109a349c06103b1 0xac408b4695830e 0x16841ad85228d2f 0x1a6e03085388d33)) (q (w 0x1a3234ec45509c1 0x1a861a4869f8652 0xd9e1b0836705f9 0xb2a0ebc18703ad) (w 0x4f41ff46a383e2 0xaec2c646a586b6 0x116c33d46a78bc2 0x1a841a546a988a6))) (q (q (w 0x1aae0d681d88d43 0x1ab6097812b0a69 0x4a4357c0b9022d 0x71c26346b18576) (w 0xf4c31046b3838a 0xe1c34f46b58c2a 0xf041df840d081e 0x1ae615882c88d6f)) (q (w 0x104235dc25302fd 0x16cc00a46bd86d2 0xaac16446bf8c4e 0x163415185a48d83) (w 0x1b161ba84108d87 0x1b1e2cb84ed0b19 0x1b262a784ed0aad 0x1802365c2b30b15)))) (q (q (q (w 0x199a366c5f909da 0x16b400a46cf89ce 0x18ac00a45ad8c1e 0x16ac00a45b58b6a) (w 0xd8c17e45ab8bf6 0x10441f083dd0da3 0xf4436846d3881a 0xf841ae840e8da3)) (q (w 0x1b4c1d783a905fa 0xf841ee82fc8dab 0x1aee12c86ba8daf 0x1b661ec831f0781) (w 0x196236dc35d05f9 0x18f236ec5a507e6 0x3c236fc59307e6 0x184a078c00f0026))) (q (q (w 0x1652370c58d07e6 0x1b7e36f83f507e2 0x1b8e17382e90779 0x1b9620e841f0989) (w 0x1b9e15582b70b19 0x1ba62f285a90029 0xa84375c1f905b5 0x1bbe1ec82fc8ddb)) (q (w 0x171414581ff02fd 0x7242ef85ed0b52 0x193c2d9817e8b53 0x5a40b582708b67) (w 0x107420f84c68de3 0x1aee37886bb0de7 0x170e33b85c302fd 0x13e60b684f90a09))))) (q (q (q (q (w 0x165a282c2ad0b11 0x9c2378c3f307d6 0x1bd614682d70386 0xb5a37bc29104e5) (w 0xdd436b46f9840e 0x1bee2cd85a50b42 0x1bf62b184e30abd 0x8e41ca81030169)) (q (w 0xe5608b85868207 0x1bfe2c383f30b9d 0x193a380c2e50611 0x40a381c59b07e6) (w 0xadc2e34103812a 0xad42c545c78b0e 0x164a382c5c7057a 0xfd42c34707867e))) (q (q (w 0xfcc31347098b9a 0x11842c9470b8b22 0x129c270470d8b3a 0x163415785868e1f) (w 0xac415e85c88e23 0x45c38347118e22 0x169c2e580148e0f 0x188c2d880148b4f)) (q (w 0x19341f785948b63 0x10542cf46f18de2 0x8bc05a47138b46 0x1dc0db81e68e2b) (w 0x1c6615e81da8e2f 0x115622d84550d01 0x1c6e189831708f9 0x1c762e8845f0cc1)))) (q (q (q (w 0x1c7e14281ad04cd 0x1c8618e83810789 0x862391c22104c9 0x66c0c64725833e) (w 0xf141c08480831b 0x1ca620e84508e4f 0x1cae115823304e5 0x6ea396c2850975)) (q (w 0x1cbe1398279038a 0x427e851b09dd 0x6ac0d7851b82da 0x1cc60f781da835f) (w 0x13be27884ef0001 0x195a278c30d0e01 0x1cd612387338442 0x12ea39bc35b08d9))) (q (q (w 0x13c41a34739888a 0x70c0de44f18696 0x90a39dc1eb03d2 0x5a40f5473d843a) (w 0x110239dc73b02ce 0xaa416b473f882a 0x1d060b981750426 0xbf23a1c1870489)) (q (w 0xb1c30a474586ca 0x1d2601581e88e8f 0x121a3a5c2210481 0xf5c377474d8442) (w 0x76a3a7c3bd0ddf 0x2e41214751830e 0x1d5611082428ea7 0xf123abc0ed077d)))))) (q (q (q (q (q (w 0x8ec26247598646 0x72c0f3475b8996 0x7240f3475d838e 0x1d74265875f838a) (w 0x6660cc81e68ebb 0xe123b0c381090d 0x84404447638716 0x1d9e1b283488ecb)) (q (w 0xf123b4c473089d 0x1b423b5c2e705d2 0xda420446d1879e 0x9e40b4872e8edb) (w 0x1dbe14884c88e5f 0x10fa3b8c1ed08d9 0x111423647738352 0x1dde1e882fc8eeb))) (q (q (w 0xbf23bcc38f05f9 0xc3c17e477b875a 0x1dfe19583be8efb 0x10923bbc3cf0eed) (w 0x9241214781830e 0x1e161b186da8f07 0x151e2a885470029 0x154616e823305b5)) (q (w 0xbf20b7c16f0029 0x7cc0ed478786ea 0xa3413a41db8a66 0xb740e482d88f13) (w 0x1e361a9846c8f17 0x18823c7c3910989 0xffa3c8c4e509da 0xf4c264479386b6)))) (q (q (q (w 0x171403085288f2b 0x1dfe3bf83c48f2f 0x1e661f980bb0225 0x1e6e15b828304c9) (w 0x1e760aa8371081d 0x1e623cfc4e509c1 0x12c19247a181c6 0x11423d1c3bf077a)) (q (w 0x84c23c4451866a 0x114c222843a8f4b 0xea417e47a78952 0xe9c3bd47a9875e) (w 0x1e1e1b787868ef7 0x11f423b81cb08a1 0x8c411d827088a3 0x1eb603181148f57))) (q (q (w 0x1ebe15b80e30225 0xd1a0ccc19903d5 0xe6a3d8c04b0086 0x18c08b47b3817a) (w 0xaec06181128f6b 0x1ee610882dc8f6f 0x1e623ddc4290845 0x144417547bd81ba)) (q (w 0x1efe25584e08a23 0x44a3e0c2bb0b89 0xaec3a947c38236 0x1f161a683fc8ea7) (w 0xd123e3c1530da9 0xb623e4c347004a 0x84c16b47cb82a6 0xd143e483088f9b))))) (q (q (q (q (w 0x1f3e09f83fe8613 0xbaa3e8c0b90225 0x4cc16342eb8a1e 0x1f4e031833c8a1f) (w 0xf123ddc7bb08ed 0xc0c21147d581de 0x1f063e085868847 0xb2a3ebc28f04e5)) (q (w 0x25c38a47d9849e 0x124e20f84928e2b 0x89a183c2e5060d 0x5a40dc422782d6) (w 0x6f60b481bc8373 0xe120ddc1690375 0x59c0c7438585d2 0x113e20e844e831f))) (q (q (w 0x1a7a192c2e70649 0x106c21c469f85ce 0x6360b3818c8873 0x6c23b1c2e90ec5) (w 0x106421641b182c6 0x10be20c842e885b 0x1ac20c4c1610311 0x10743b446b187de)) (q (w 0x1a9627486a48ed3 0x1e4a37dc5910df5 0x12ac38f479389d2 0xace15982468e3f) (w 0x90a0d7c163035d 0xadc3d047db8576 0x1f7627683fa8f43 0xffa3cdc4ab0f35)))) (q (q (q (w 0xfd43d647df87da 0x1f861f781128f5b 0xe523d9c3a50f65 0x1bfc1ca47098e12) (w 0x1c1e36f8706872b 0x227ac4f50001 0x13cc00044f789ee 0x13ce27e816c8003)) (q (w 0x5b227ec4ff02d9 0x140c0b644ff8a02 0x628e800082db 0x13fa27ec51d09f9) (w 0x144c27a44ff8a32 0xbae28982ea89eb 0x13da27dc50d09f5 0x59c00a44f78a1a))) (q (q (w 0x5c60b8801482cf 0x520b4c1690029 0x161400a416b82d6 0x140e2dc80148a03) (w 0x52286c5c10029 0x159c00a45138b7e 0x14762de80148a33 0x5fa00ac5250029)) (q (w 0x340bf4007800e 0x46008817e801b 0x5fe31685af02fd 0x1402292c3330ed1) (w 0x18bc28145018b22 0x143631b850c8a07 0x1462289c6350a25 0x18cc28e45198ade))))))) (q (q (q (q (q (q (w 0x5629780148a3b 0x1eda2b3c2910d75 0xad438f456f87e6 0x161608e87a0856b) (w 0x5aa2d7c45b09c1 0x6ea2dcc00d000e 0x28c39745bd8092 0xa0c36045bf8016)) (q (w 0x1aee05e83988b83 0x1f6a38fc31f0611 0x72c39447698186 0x113a3d0c47708fa) (w 0xb6a3dbc4c9039a 0xd4c3e947e3853e 0xdc40a5840e8fa7 0x1140dd47e587c6))) (q (q (w 0x4400385a68fcf 0xa4426545a7801a 0x1fae06181168fd3 0x12023f6c369081d) (w 0x96c2d34481882a 0x108a3f7c5d304aa 0x1c041a4442388b6 0x1322023c0470006)) (q (w 0x115c27047f18716 0x1fce011816688af 0x10ea175c2eb0a2d 0x12b42704517882a) (w 0x1fde25784e08feb 0xb7416c81c90435 0x83414682da8ff3 0x1ff605d81168ff7)))) (q (q (q (w 0x122c3dbc7b70989 0x200624584c48fff 0x169a401c0dd0add 0xd441fc45a78ba6) (w 0xf9c1f482fc86a3 0xfa61c7878e87cf 0xa8c1fcc21705b5 0x4d42e485270ad2)) (q (w 0x15a608d813f027a 0x1e3e188830d08ed 0x201623d831508f1 0xc92403c21708f9) (w 0x4bc1634809865a 0x9e414b81ba9017 0x203e1488274901b 0x89a408c249058d))) (q (q (w 0x9e413a8813845a 0xf040518384902b 0x20663c3840e902f 0x16f22dfc0a50b7d) (w 0x40c06d481b8386 0xf02081c2d901b2 0x2c051881d864a 0x2d240fc7a3070a)) (q (w 0x25606c80db012a 0xb72410c3c907f9 0x142c0d84823842e 0xd3c1fe41b189fe) (w 0xbae175842c89ff 0xbf2216c4470989 0xeac17e450b8862 0x97416e48258766))))) (q (q (q (q (w 0xe3c198868c904f 0x99e07182668d1b 0x132240bc8170779 0x89a414c48d052a) (w 0x20ae13882750142 0x169a249c23b0925 0x2f42e2482d891a 0x1f72417c25f0a92)) (q (w 0x7342644831827e 0x1e9e18e87a69067 0x1f3a41ac33105f9 0xa3416b4837874a) (w 0x20ee1e984089073 0x20f61a2830f0611 0xbf241fc31f102d 0xe9435d48418916))) (q (q (w 0x1ffe3ff82fc8d77 0xbf2421c2f7107d 0x16ba400c6ef1002 0x176c2ea85d7095a) (w 0x211e0228346908b 0x2126150829d0b4d 0x1322425c29104e1 0xcac3bc484d9092)) (q (w 0x21461888344909f 0x1d12429c32d08ed 0x10c43d0474586be 0x161a3d0c2fd06ca) (w 0x2ec1ca48558ffa 0x215e2c385cf072b 0x152242cc29b0209 0x103c08d83b110ae)))) (q (q (q (w 0xc7c1a3805d07a2 0x216e1e8883e90af 0x205a42ac11b10a9 0x173a42ec77b07a2) (w 0x212416c485590aa 0x10cc250884c90bf 0x218624684c8909b 0x112410985a71092)) (q (w 0x2136426847708fa 0xbf44248335098d 0x172c18b84330942 0x2102431c38f0ba6) (w 0x212426584c9088e 0x174c2e584310866 0x169c24684a49083 0x11f422482130fde))) (q (q (w 0x834416486588ee 0x20b6424847b098e 0x112423887ef05ad 0x21942198849105a) (w 0x132c3d28848905b 0x131c1c982fc90cb 0x10cc42088490662 0x174c2e5831508de)) (q (w 0x169c24684c68663 0x11e43d2820d1092 0x103c1d686d69083 0x1fbc25248678822) (w 0x96c4244869897a 0x212619884c9094a 0x149a435c2210565 0x17241cf880706a2)))))) (q (q (q (q (q (w 0xecc2a4856909da 0x13a42ec84e50bba 0x21341e386ef10c6 0x13b42e485d30b96) (w 0x13942ee84e90bb2 0xbf41c387a286a3 0xcc442084470ad3 0x17741a883130d1a)) (q (w 0x13a427285c90bb2 0x21142e985cb09da 0x18c1ca43518b9a 0x149c08d83958b0e) (w 0x1e742e785491032 0x1dec1d883a707a2 0x138c27385d90b92 0x1762436c5d30b96))) (q (q (w 0x21342c385270fa6 0x21be42284cf02aa 0xe121cac3950b9d 0xe542934871814a) (w 0x11fc0e485a7042a 0x21bc2e484eb0bb2 0x132c262848d0942 0x205c2a4831d065a)) (q (w 0x172c3bd83b1074e 0xf4c207811b0ba6 0x21142e6886d0bba 0x205a1cac3510ba2) (w 0xe543bd83a70652 0x174443685dd07a6 0x174c2e585cd06a2 0x215c3bd4351908a)))) (q (q (q (w 0x174c2e584e50ba2 0x176c28b85d4872b 0xd14221847f863a 0x1bbc431830f08ee) (w 0x17242ec884d0bae 0x174c2e584ed09d2 0x21362ee84cf099a 0x1dec1d383d3107d)) (q (w 0xe542ee884d0ba2 0xd4442285d30b96 0x20fe1ae877a872b 0x175c1c3847f0779) (w 0xd7c40082fd0886 0x13a427285d90bba 0xc4c346883f0ba2 0x13342e985cb072a))) (q (q (w 0xd461a88845099e 0x17242ec882d0bb9 0xe5627684e909ca 0x18c0a988550a91) (w 0x55429385cd0b0e 0x17442ee84e70b92 0x10441e98845072a 0x21141ca85d10812)) (q (w 0x2ec384447f86a2 0x175e03185cf0b0e 0x46c0a985870a92 0xdec1e78527081a) (w 0x17442ec85c90f0e 0x177427284e309ce 0xd4442285d30b96 0x207a384c47f0b9a))))) (q (q (q (q (w 0x21242458865088e 0x21a2416c3310b96 0xcc441688410892 0x13b427485c90bb2) (w 0x11fc1a888450ba2 0x175c29343318e12 0x54c0aa85870a92 0x17342ec84eb0b92)) (q (w 0x1c241e9840d0236 0x149e198884506a2 0x8cc2d3882f0739 0x1e8c25283030702) (w 0x173c224846f0baa 0xdd424588010f2a 0xf4c293878706de 0x174c2e587090662))) (q (q (w 0xcc623f85cd06a2 0x1bbc17e848b1091 0x17642ee835f06ca 0x13a427283950b92) (w 0xe562e985cb09da 0x177427187a10bb1 0x10241e983cf07a2 0xe542e885d30b96)) (q (w 0x138c3ff85dc88ff 0xd8c1b483cf0bb2 0x174423f835d0f0a 0xe562e985cb072a) (w 0xcc223fc3d30ed9 0xcc64228351072a 0x111c26284a108ed 0xe560e584c686a3)))) (q (q (q (w 0x11b2293c35b1041 0x10f22a4c4dd09a6 0xcbc02b45cd8352 0x9c04f81668ba3) (w 0x17561e487dc8ba7 0x1ce22ebc4530ee9 0x7c416445d98952 0x1c2603a81e68bbb)) (q (w 0x1ce61f183df05f9 0x1dd613a822d04f1 0x17b4008800d0dd1 0x20b61ee84ca8fbb) (w 0x792417c0eb04e9 0x1c3ee4841840e 0x6640c781ea8fbb 0x8b611684c8908b))) (q (q (w 0x28e1e080a30779 0x21261c78387077d 0x21363bf83250789 0x103a3eec5ed0fb9) (w 0x96416e485586d6 0x94c16c48578422 0x82c3f148638536 0xd24195877c8fc7)) (q (w 0xa6c16c432b868e 0x219627684e08efb 0xe942f448698562 0x21be0ce818e90db) (w 0x21ce146828b0fb9 0x21d613a80a104e1 0x159243bc1c908f5 0x6b421e48798272)))))))) (q (q (q (q (q (q (q (w 0x21f637783be90f7 0xdf243fc231044d 0x2740b548818652 0xf041c488349107) (w 0xc361868835878a 0x2052442c415084d 0x7dc2e04887836e 0x5a40b381ea9113)) (q (w 0x18040d686609117 0x9e41458226911b 0xf6c2b9488f84ea 0xd2c18683469123) (w 0x224e0f9852a861b 0x22561138231098d 0xb8e17184170a35 0x109220bc20d1071))) (q (q (w 0x1304249451b882a 0x225e0d682628927 0x121a44cc445087d 0x35a243c4410e42) (w 0x7c40ec47218342 0x227625084c49137 0xf02406c80d04e5 0x1f563ea83850712)) (q (w 0xe1221fc31d087d 0xc143b3489f8712 0xf5c3f8887c8ecf 0x219a3f8c76b05e6) (w 0xc4438048a1907e 0x228e18787008623 0x11da452c4150905 0x138c3df48a78862)))) (q (q (q (w 0x19403785229153 0x164c03085309157 0xae42c448ab9156 0x1bc08b48ad857a) (w 0x14b2458c0b9115f 0x22ce30a858d025a 0x17f42c980e30ae1 0x1684071857c916b)) (q (w 0x15bc2d048b78c12 0x22ee27586889173 0x22f629f82050c3d 0x19cc00680070a19) (w 0x7fc0fc8006917f 0x7fc0fc85b89183 0x23162cd80109187 0x180c00680070b55))) (q (q (w 0x340038500918f 0xaec462c8c50b36 0x1b2c2c448c98fba 0x5a40b381e48d97) (w 0x232e0bf800d000e 0x233626f84d307f9 0x79c0f280430fe5 0xaec15b85de8fe7)) (q (w 0x231a467c6cb056f 0x22b43e048c78022 0x234643a87f28f83 0x9d2465c0111195) (w 0x234e0d988d191a2 0x23562c8859b1196 0x1a9c282c2b10a09 0x235e07682788d4f))))) (q (q (q (q (w 0x1c00680110b59 0x7f43f948d98c2e 0x1fce07687f291b7 0x1ca246ec25d0d4d) (w 0x237e23c847d0666 0x184a470c0a50789 0x9c2471c6190606 0x66c0f248e58466)) (q (w 0xa5c41548e7833e 0x20ce41984c491d3 0x23ae0d9875f04e9 0xcfa472c22b11c9) (w 0x11f2476c4df09ba 0x8cc3ca48ef8f0e 0x23ce052884c91e3 0x23d612a825b000d))) (q (q (w 0x173a47bc22704f1 0x113a47cc5e90572 0x23ee26484c7066a 0x16a416e48fd846e) (w 0x89413745a985b2 0x23fe0cd81e884df 0x240637482bb0a01 0x240e14588e505b1)) (q (w 0x24162cb82bb0bd5 0x241e2f982bb0b41 0x1d5a484c25b05b9 0x9842d4490b878e) (w 0xaec35387c103a6 0x16a412a86a68b53 0xb6c48488728b53 0x2322486c2bb0d4e)))) (q (q (q (w 0x16a448681f903fe 0x164a2d4c6a70f82 0x1f261a683530f92 0xa2c486c25505b1) (w 0x7e40ff88c9121f 0x2312488c7c10d4e 0xb6c146828b1212 0x244635385a91222)) (q (w 0xdc61b8837705f9 0x244e10181fd1189 0x132a416c82d0f0d 0x12142d149158dde) (w 0x7a402281bc890b 0x66c0b988e7122f 0x8544624919833e 0xa4416b491b841e))) (q (q (w 0x50427683fc923b 0xf6c0ac491f8b1a 0x13141c587a29243 0xdb41b982fd07ae) (w 0x123414a84c69247 0x16343538864924b 0x11f421886ee924f 0x24a6414859b0b22)) (q (w 0x16342a284ed106d 0x165c12a82570b2a 0x1a3437d84a50de2 0x166c2c8834d08de) (w 0x954493483788ce 0x20c2495c3f70de2 0x2482418c3f70de2 0x20c42c682d9100e)))))) (q (q (q (q (q (w 0x12941cf88250a8a 0x1674256845b1256 0x12342cd85910b46 0x6ea403c3f7078e) (w 0x23940ab80490412 0x95412b872b0d8a 0x1b5c1d683e5094a 0x24a423888070b2e)) (q (w 0x249419a859f106e 0x16442468829052a 0x1292024c4b30b36 0x11dc23e84bd033e) (w 0x1bec1d688378866 0x12cc2cd85910dae 0x13b41ff46fb88ce 0x163441885449253))) (q (q (w 0x11f42238213104a 0x16441cf868d08ee 0x165c1e384330b36 0x247c291492b8df6) (w 0x247e1a6891b0426 0x16342a283a51061 0x12f4252825b04be 0x24ac41b891f08f2)) (q (w 0x1bec37885970b2a 0x249a418c433078e 0x167c22d85a3095a 0x20de2ca83eb0b3a) (w 0x55a48fc25b1239 0x1294264825f0532 0x1e1c1bd840d0916 0x11f448f88370b2e)))) (q (q (q (w 0x20de219859b0b22 0x167a493c7870811 0x165c27685a30fea 0x118c24589270de2) (w 0x161c3e0858d094a 0x20dc4898213033e 0x20c4219859b0b22 0x13b416347f58b3a)) (q (w 0x15142cb813b049e 0x1dec2b2858d0d4e 0x9ec14c8291104a 0x125c26284c9088e) (w 0x166c2c885890fea 0x1c4c24147f59062 0x1243fa88c4906f 0x167411088368093))) (q (q (w 0x168c25784890b12 0x167a3fac0490b16 0x163425784ed0b5e 0x12942ce825b0b46) (w 0x10cc365858b0fea 0x1fd61fb86f10092 0x148c45581870e61 0x1c3448c837b0b0e)) (q (w 0x67c2c6847d0b3a 0x10cc365858904b6 0x249a2c3c6fb0eda 0x1bec2c384a50916) (w 0x164421987f50b2e 0x1d522c3c0490b36 0x16542d18545017a 0x92412b85890d96))))) (q (q (q (q (w 0x1bee246858b094a 0x1bba386c761072d 0xbf2398c59b0b22 0x1c4c11c84470e1a) (w 0x164439884c9098a 0x1c362d184af0b36 0x1c32398c46f0989 0x10c42c485a30442)) (q (w 0x2314246859d0df6 0x161e024858b0b0e 0x16443bd86d70859 0x21942c646fb8b36) (w 0x165c37884c9053a 0x116c25884310df6 0x1bee2ce84a10b3e 0x1c14373829d0df1))) (q (q (w 0x1b9c37786fa8dcf 0x10cc21884a3118a 0x1242c5859b0b22 0x130c23b46fb8b0e) (w 0x201c3bd85968e0b 0x12342cf84c7088e 0x16442cd868d0e0a 0x1c1441888c48e0b)) (q (w 0x1f62382c6fb0b0e 0x148c2c6814109da 0x1b2c0f6891b0426 0x15142cb847d0b12) (w 0x131422388250ef6 0x1b2e24b859b0b22 0x1b7c2cb81411251 0x16441f487450f0e)))) (q (q (q (w 0x16341a6839f0b36 0x246c10984730a46 0x13b43e743e98d96 0x5641b687a28e1b) (w 0x1c342c686c31212 0x165c24583870992 0x1dec17e85450de2 0xfa423c8447104a)) (q (w 0xe7c259859b0b22 0x23143658313069a 0x1c1437d85870092 0x167427685ae87d3) (w 0x8cc14e86e70b1a 0x1dec2cb86f10992 0x167c258875b088e 0x161c38283e9091a))) (q (q (w 0x166c2c880490b16 0xfa61bc82fc8093 0x13222c3c0eb077d 0x9442c445af854a) (w 0x3dc07a802f019a 0xd642eb859e805f 0x151401784f90a22 0xf2c14482870762)) (q (w 0x16642c78583079a 0xbe1cf85a109c6 0x3363c886cf0c29 0x233a07ac1f903cd) (w 0x11d40f340f784c2 0xdfa128c3150872 0x207a143c2f305ee 0xa2620288170652))))))) (q (q (q (q (q (q (w 0xd6633083a50ab9 0xdfe2b083a50cc9 0x160e0fc82a105ad 0x1592022c04503c9) (w 0x53c0a285230a4e 0x1140f445278236 0xbc43d486c4808b 0xda41bd88aa8b33)) (q (w 0x96c12a88c48d87 0x68c0ce81e88d97 0x1b9e21988de8d9f 0x1f4237dc2bb0b3d) (w 0x9743e54705823a 0x1d8618188848e1b 0x9cc13a81b71105 0x17a415686128f23))) (q (q (w 0xb7c18082ea8f9f 0xa3c16c42eb8832 0x5042cb430184ba 0x1f720a0c6ad0a46) (w 0x99220cc213041a 0x1f4614286ad81c6 0x1aaa3fac0ad01b5 0x95c3fa46ab88be)) (q (w 0x72c29247f5904a 0x149617485d28397 0xada1c9c3930925 0x1042e842b78b52) (w 0x5060a088b28927 0x215a2d4c14510c5 0xac0c745d1829e 0x201e173884e8ba7)))) (q (q (q (w 0x1702180c1450601 0x138c2eb45c189ce 0x16e600885b88baf 0x1762418c365114d) (w 0xfcc3f545d989c6 0x20de1f788688fd7 0x13fa0b2c16505c5 0x12c443d42e389d2)) (q (w 0x1e8e37187a289ff 0x22223d9c3eb0f65 0xe3c195484f89d6 0x20d63b588348657) (w 0x1fc242bc2af1135 0x4ec2ea47f185f6 0x218e0b986e68bab 0x1fd2175c30305d5))) (q (q (w 0xbc438f47f582fa 0x115e27484568e3f 0x1efa3ecc2ad0fb1 0xfcc3fe42ab8556) (w 0x1ff6371881e8f7f 0x1a8a40fc3a710b9 0x13a429346a3855e 0x1f4001807e8a4f)) (q (w 0x31400280c680fb 0x3160bf85b880ff 0x1faa063c3eb0d75 0xfb417143eb8576) (w 0x13fe22f84fe85c7 0x221a195c68d0655 0xfb422b45b98016 0x115e272882087db))))) (q (q (q (q (w 0x1a8a155c4e70555 0x71c22746a389d6 0x208630188c68d77 0x2176302845b0c0d) (w 0x21ba251c4a308f1 0xc7421d48658056 0x1140e381bc90d3 0x107423c487b83ca)) (q (w 0xc0c33f48838836 0x245c0f248858c96 0x222602684f0910f 0x148a3efc34f0fbd) (w 0xd3c1a9859702aa 0xb3616684c69137 0x22ce03c80770a01 0x222a463c3e50991))) (q (q (w 0x2304006888b8022 0x244e0fc81ff02fe 0x230400680110a05 0x214a48bc1ff03f2) (w 0x2474373491b8652 0x1be414588391196 0x81c44180f70b16 0x24ae0ce88de9253)) (q (w 0x162c43a81b30d95 0x6dc468492d81ee 0x81c4968501001e 0x24b616780f70b16) (w 0x140d988db04e9 0x24b436588db8012 0x24a407b858b059e 0x24a607b858b1222)))) (q (q (q (w 0x21ca496c87b08f5 0x11e2497c6f90866 0x12ec22189318866 0x15ac1e484d909a6) (w 0x21cc48e85f7028a 0x17ac46e86f904f6 0xaec15b88cf02a6 0x218a25dc2071252)) (q (w 0x24ce10388cf0522 0x5cc49988f50df1 0x1322499c2071106 0x237c1bc89358dde) (w 0x23d249bc88308fa 0x24cc43986f911b6 0x24a415d82071106 0xda40ac48db919e))) (q (q (w 0xcdc02c493386da 0x24ee03a808c9273 0x24f600882550df1 0xaec103888310e6) (w 0x6dc48081b31252 0x1be249fc8db119e 0x2506467828f04b6 0x24cc23e81a5125d)) (q (w 0xadc103893f1282 0x233c49482bb0976 0x69412a8010927f 0x233c1038883125e) (w 0x24a415d88db1202 0x3b41c183c2925f 0x24dc1bc84bd05fa 0xccc009888302b2)))))) (q (q (q (q (q (w 0x233c46f847908fa 0x7a40cd818e8787 0xc941e1815500f6 0x237c199891d0522) (w 0x81c497847908fa 0x24040d984bb056e 0x24fc46d88cf036e 0x250449e43c39252)) (q (w 0x6cc48083c3051e 0x233c1038883036e 0x10c13a43c391b6 0x21d448048df919e) (w 0x236c467828f11be 0x11f2497c20703ce 0x81c499893790de 0x21cc146892a927b))) (q (q (w 0xaec02188df101e 0x79c0f288cf1252 0x24da439c2070786 0x24f4439807b010a) (w 0xf0c0f281e7125e 0x12ec49482b7040e 0xa2c465407b91b6 0x1ec3e04085851a)) (q (w 0xf0e2de8272856f 0x20e225dc4490995 0xd4c32445bd83f2 0x1bec2f848738a7e) (w 0x159415d856a8df7 0x134c39b852291b7 0x52415b890709ba 0x2444353814d120a)))) (q (q (q (w 0x21b43524737919e 0x241c294854b09be 0x24140a28149056e 0x244435388db029a) (w 0x46c46646a5919e 0x1a9415d852306b6 0x236c0a689050292 0xadc48388cf1222)) (q (w 0x22cc0f448cd8d4e 0x5a417b818b064a 0x8bc04b80b3118a 0xf0417384930216) (w 0x6dc0d9873703da 0x12e4075827504e6 0x1a9415d88cd078e 0x1a9c46d8149028a))) (q (q (w 0x9ec46789110f82 0xf040d4843e8167 0x233c26e84d904ea 0x136410e84848217) (w 0x11b2242c381096e 0x137426981ed0f92 0x55429182b7120e 0x11b635388cf1222)) (q (w 0x124e353859b11e9 0x6cc249846d05ad 0x1f041dd848504e2 0x3bc07689010d4e) (w 0xf2448286fb0216 0x233c13d83c70972 0x13643b9446d8166 0xc92242c4b909ba))))) (q (q (q (q (w 0x10241cb83290f0a 0x230c0178231045e 0x23442cd83c703da 0xef418e848504e2) (w 0xadc3e0852308da 0x3b437186a702aa 0x244437d810b01de 0xf1c25c83c9120a)) (q (w 0xbe05988cf04f6 0xcb419781d111e9 0x10542f741d1864a 0x9c410e85f50906) (w 0xcbe15d86fb09b2 0x10fe26e84d9087d 0x205c1c6838b0479 0xb4c460843f077a))) (q (q (w 0x8f60d482bb0bda 0xe3603c87490695 0x9b411e88f505ad 0xaec2f6832f0366) (w 0x3bc0768901005e 0xf1c13d87c10216 0x1bec35384b9096e 0x164a017c8cf1222)) (q (w 0x111426e84d30f1a 0x102412884a48217 0x22cc11ec31f0ef6 0x241c3e085230216) (w 0xb9c3538155056e 0x42e46789110df6 0x8f617380790479 0x14a411e87d30bcd)))) (q (q (q (w 0x137c26e810b0576 0x240418e81550f82 0xadc48388cf1222 0x8c416b81ed0d4e) (w 0xee40ba817d11ca 0x9c443a827501de 0x42e35388cf04f6 0x1e407a81991191)) (q (w 0xb5a07ac7c10d4e 0xc9417c88c303a2 0x3bc480810b01ea 0x233c138887504ea) (w 0xb9c353827b0f82 0x96c0ff82d681eb 0x6a444c86fa8217 0x241c26e84d901ea))) (q (q (w 0x3d618e86a7056e 0x7462f382bb0b25 0x226c1a982bb0a51 0xadc48388cf1222) (w 0x111437d423d8d4e 0x134c3b882d684a3 0xadc483825109ba 0x24440aa823d04f6)) (q (w 0x20aa197c6a7119e 0x9541a9c8c90366 0x1f0413d810b065e 0xcbe0e886a7119e) (w 0xd4e3e08353119d 0x10fe21c831510a1 0x11b641e82e50689 0xb9436d4485880e))))))))) (q (q (q (q (q (q (q (q (w 0x7841a5868f068e 0x121425287ab091e 0x5f412a82d7087e 0x1f04085832f06a6) (w 0x9ec15b88cf1222 0x17ba07ac0f50d4e 0x9ca197c59d0576 0xb8a1a9c0ed11c2)) (q (w 0x241c46789110236 0x241401786a7056e 0x6cc384443f81ea 0xb5c46e86cb02b2) (w 0x1f0446789110d4e 0x3cc07a843f03a2 0x56221fc27b0166 0x137c21f82050a4e))) (q (q (w 0x241c46789110f82 0x2cc07986a7056e 0x152a059c0f5120a 0xd6c294814f10da) (w 0x2cc15d83fb07fa 0x244408d84df09a6 0x1a9c15b8907119e 0xbe07a8905005e)) (q (w 0x1a9c15b8251120d 0x8f40aa89048167 0x241c4678911069e 0x17d2079c6a7056e) (w 0x1bec38984150576 0x8f607688ce81eb 0x2942ec890b119d 0xadc483823d04f2)))) (q (q (q (w 0x1e448086fb005e 0x233c353871703ce 0xbc2ec423d8f82 0x1a9c15b89070df6) (w 0xd241a68548805f 0x240403c81eb0056 0x241c43a827501de 0xb440f680b3056e)) (q (w 0x1f0435388cf1222 0xa3c417402b847a 0x223a11ec6a7119e 0x94613c83bf014a) (w 0x241c26e84d308d5 0x3cc05986a7056e 0xe6a21fc02b03a2 0x10ac2ca80bd05d6))) (q (q (w 0xadc48384df087e 0xf342c4802b03a2 0x24140a985450796 0x8f446d802f0792) (w 0x167446789110d4e 0xf244828409073e 0x8f446d802f078e 0xf1c371828885d7)) (q (w 0x24140aa82eb050e 0x8f446d802f0792 0xadc01588cf1222 0x18c476402f8d4e) (w 0x17ba144c2bb0a52 0x3cc2f482890606 0x1a9c467891102aa 0xbc15d802b03a2))))) (q (q (q (q (w 0x38406f84f6805f 0x24141e482e281c3 0x74411e88db005e 0x233c488811b0056) (w 0xae35382b7120e 0x10f2017c31f0ef5 0x137426c832f01ea 0xac37d81a90166)) (q (w 0xa2c10888c48057 0x148c16c82dd051a 0x4ec2c6811b0272 0x3ce2ec859e8167) (w 0x235207ac17911f9 0xb3c2d280f5123e 0x2444015807b05a6 0x3dc2c586a70f82))) (q (q (w 0x4e624688fa81eb 0x24742c181ff1192 0xac03d85a50522 0x3dc2c586a70f82) (w 0x7cc291407b81ea 0x74600581ba81eb 0x11f211ec5d70b3d 0x9642a242899266)) (q (w 0xa3c2b281350166 0x2ce146828b118a 0xbae2ce845b0b3d 0x1f12197c3030b25) (w 0x16941e484e50de2 0x2cc14785650522 0x10cc23e40b38b2e 0x231410980b30797)))) (q (q (q (w 0x3ca059c28d0516 0x165c05985a10792 0x1694147856504f6 0x68408140b38522) (w 0x3ce0a982dd081a 0x40e12c815305b9 0xf361c984030949 0x151a215c29504e5)) (q (w 0x1c2ac800d0022 0x1c28e443f8ab2 0x11ae3378011001a 0x5a2242c1b310e9) (w 0x16c2249c011000e 0x1904008800d000e 0x117c20a8780896f 0x61c3b085b08973))) (q (q (w 0x140c1a2850d0d7e 0x72c319845f0dd2 0x4c00782e50012 0x137e26385cb05ce) (w 0x151e231845f0cf1 0x108a2a4c5c70661 0x3dc3554423882a 0x12b41fd86648ab3)) (q (w 0x13222cdc6f1099a 0x1294412877b1242 0x131c20e844708e2 0x85c37c82d909be) (w 0x105427f44df85ae 0x140c11088a48b63 0x12b413885ab0fba 0x1c45f816908d6)))))) (q (q (q (q (q (w 0x3140bf8011001a 0x137c244841f091a 0x137e16b820d0f9a 0x11ac42088970b4d) (w 0x5fc13d816702d2 0x208411084af01ee 0x169e14e82910542 0x61c02480610e31)) (q (w 0x81c29b885f08c6 0x19ac0f6821705a2 0x1f7400385ab9106 0x171e26f82a1053a) (w 0xe41da80c901a5 0x11dc10b82d10802 0x220c37280b5094a 0x107c17d841b083a))) (q (q (w 0x22fc2d3800d05ea 0xa8414e87dd0546 0x4201cc5c709be 0xa843ee80390b56) (w 0x1e9201cc4df053a 0x1a7c40b42fb897e 0x130c25283ab0b57 0x56423e8479097e)) (q (w 0x137c48481770546 0x171e01c84330426 0x137a2e5c4af0e45 0xbee01c843305f6) (w 0xed434fc3870f45 0x1c6c14484470986 0x53c15184a508f2 0x84c21989090b8e)))) (q (q (q (w 0xa2617d84df0072 0x11f425f84070949 0x10cc484828908f2 0xe626f80390426) (w 0x9c43f784ff1041 0x5a42d38841082a 0x5fc45f81670a06 0x44003846b0fba)) (q (w 0x110c224800d018a 0xe412d8255083a 0x59c166847882cf 0xe601c849d0932) (w 0x59e15c81870e95 0x17a20b4c291098d 0x1922144c5550ea6 0x12b430342cd80ca))) (q (q (w 0x2e42aa42fb895e 0x6b42f843b58186 0x1c2da44df8bbe 0x79a27fc00d0022) (w 0x169e0018023037a 0xed42a580bb0bd1 0x49409485348b8f 0x1aae00680148d4b)) (q (w 0x140a27fc65d09fd 0x19ac0068011000e 0x1bee00888be8db7 0x184384c1870e31) (w 0x1c5e1b6847c8e27 0x912391c0f71151 0x38c38247378186 0x1d2e07b82648e93))))) (q (q (q (q (w 0x13823b0c48d0199 0x18434b477188c6 0x1e0610282da8ee7 0xcfa3c6c20b05b5) (w 0x15ca19fc30308c2 0xa0c1408659118e 0x194c22986548f4b 0x62e0c581e88f8b)) (q (w 0x195a3e4c0610b29 0x1bc4391470f8e1e 0x1f363d383448e47 0xb1a277c0e709dd) (w 0x1f4e14184e701ee 0x12ac3f7c0f709c1 0x1d540878264905f 0x139c25580f70e1e))) (q (q (w 0x43e32b82210506 0x104420683df06e1 0x213a1efc7e50f52 0x1c3e1b585330256) (w 0x20f629983df0ae5 0x1db438f83cf0f41 0x213e313864f06d2 0x1c3c20483c70bb1)) (q (w 0x1b7c1d8884f0caa 0x93c2aa82ab0de2 0x12cc328845b021e 0x17a42ca86130506) (w 0x1932087c5ff0ca6 0x4bc0958121107a 0x1554313864f0236 0xa7c2d94283824e)))) (q (q (q (w 0xa7c12c85b28e1f 0x1ada41ec2db05ba 0x38c2b983d5029a 0x2146313864f01ba) (w 0x20f242fc6b10aa9 0x1c3a41ec1450b52 0x53416d85511212 0x21b610387c48e1f)) (q (w 0x1740f481810e69 0x3dc2aa85c70d62 0x1ab42b946b18bd2 0x1ac425580f7107a) (w 0x992358c5e90442 0x1ac4326873590a2 0x88425580f710da 0x1ac632b85ff0bd2))) (q (q (w 0xb5c41e82490511 0x17fc2f486570442 0x9ec142857310da 0x216a144c5ff0d62) (w 0x1e7c32646b185ee 0x12ac07b883d8de2 0x88425580f70e6a 0x195c2f485950512)) (q (w 0x53448647358bfe 0x7e432a85b30e46 0x15cc13d820703fe 0x53441e4723850a) (w 0xa142b9872305b6 0x3dc144873504f6 0xa162ff85950956 0x43a144c14d05b1))))))) (q (q (q (q (q (q (w 0x1174329410f850a 0xaae1558612850b 0x1c8e25580f70fa1 0x1cd615282a70b65) (w 0x1124265880507cd 0x194c22d865087cf 0x20f63d4840c8fa3 0x194a42dc19d10f5)) (q (w 0x2ac064486d8962 0x3263a2847c8157 0x3dc32684ed0591 0x225e40286ee8593) (w 0x21ba44cc86d0fdd 0x216c2d9489b8046 0x189c32783e711de 0x10221f3c3e50996))) (q (q (w 0xb24309485b8f0a 0x1b0430942c983da 0x1cd4239882c8d83 0x19541d882030826) (w 0xb240a386c109d6 0x7b430986270c9e 0x108621086508593 0x39c134803d0229)) (q (w 0x91c05f80c102ca 0x12bc07b84830842 0x132424486570442 0x17a407b82cb049a) (w 0x9fc13d81ed0cb2 0x193427686f104fa 0x12bc32688370c26 0x1e1a01ec6130cae)))) (q (q (q (w 0x104c2d987a50922 0x19541d881fd0406 0x1b7c142889909d6 0xf40a386d50c7a) (w 0x1964313864f04f6 0x1b5201ec5950c26 0x193c37886df028e 0xf416440bf8c4e)) (q (w 0x12fc498403d8cb2 0x10cc25241658e6a 0x19541d8827d84be 0x226427684eb0c9a) (w 0x9fc39a84c884ff 0x122c0b283e684ff 0x13ac3268655091a 0x2fc13f889909da))) (q (q (w 0x43c32c8613007a 0x99201ec7d10bfe 0x1ab42ca40bf895e 0x195c11084af01ee) (w 0x59630982810bd2 0xf42b982810d59 0x12bc2ca861301ee 0x17fc2f486570442)) (q (w 0x5960b28572807b 0x9962f487330bfd 0x171c12787550cad 0x17fc07b803d0aaa) (w 0xf62ca86130bd2 0x195a13fc3d30de1 0x2fe07180f7017e 0x15ca142c43111dd))))) (q (q (q (q (w 0x2fe2ca83db017e 0x184c05f82811121 0x19642ff8265007a 0x184c2ca8283021e) (w 0x20641d3840c807b 0x99607b85ca817f 0x103420783a906e1 0xb26110874a8503)) (q (w 0x1f2a1b8c45b0fed 0x3dc38243e784a6 0x1d242aa442181c6 0x16cc14e88608923) (w 0x1f122e5c1ff03f2 0x195427488990072 0xf4378864d0072 0x1ab62ff810f0cb2))) (q (q (w 0x17a42ff82650cad 0x1c3c2b980e304f6 0x19642e585950d5a 0x1b0601e85ff021e) (w 0x1b0416b84990f29 0x43c32c85cb0d5a 0x10dc25245cb807a 0xa8426085b304b6)) (q (w 0x189c36b83ad053a 0x1c3424844c18c9e 0x1ab41f285730982 0x17fc07b859504fe) (w 0xf408786590bd2 0x3dc3b8403d8b96 0x9fe22f8652821f 0x1bc4087c10f0ca1)))) (q (q (q (w 0x184c27384ab0b9e 0x9fc2e744918cb2 0x17fc32c82ab0983 0xa0c2e042ab807a) (w 0x1c7c3bd884e8b97 0x7bc32a853306f6 0xaac36f85cb03e2 0x189c32785950922)) (q (w 0x196401e85cf0bfe 0xc2c21742ab8c26 0xbf2185c425084e 0x109623d871b066a) (w 0x1f6a133c0f704cd 0x3dc13144278b8e 0x1c5a217c22104c7 0xf42604491842e))) (q (q (w 0x139441785fe8983 0x39427745cb8cb2 0x1ab60d6865289df 0x130432686f10b95) (w 0x172e1e8877a8983 0x12ac07b885104d1 0x17a411085950cb2 0x17fc26086ad0cae)) (q (w 0xaae155803d0b9e 0x1dea260c77b0d89 0xf8e207841107c6 0x17fa360c48b0e89) (w 0x1bc401e85cf021e 0x21b432684ed021f 0x13d2382c6130bfe 0x43a033c06b00ce)))))) (q (q (q (q (q (w 0xaac01c865509d2 0x17fc436864d0e0a 0x43e2e3859480d7 0x1092382c15510a9) (w 0x1ab41344425871e 0xda423e46ad81ee 0x1b7c23287ee8e1f 0x51c35b47178c7a)) (q (w 0x374071857307ca 0x1ada38dc6270c9e 0x88421346b787ca 0x1c6c35644278bd2) (w 0x17a41108595084e 0x1b540a38164884f 0x596313864f0e2e 0x1c6c0b282c304c9))) (q (q (w 0x195c213824f0aaa 0x173c2f485ff0b2a 0x184c03582ab007a 0xb0e36b840c82cb) (w 0x165442882c90bd1 0x18409281108593 0xdac433411181ee 0x444299842782aa)) (q (w 0x1c342aa85c70e2e 0x189c32782c904f6 0x17a2088c59510a2 0xb262ca885104ca) (w 0x92416c80f70f85 0x9ec38685c70eaa 0x214408884d10592 0x4462f480f70b2a)))) (q (q (q (w 0x195a164c27b04c9 0x173c2ff81650222 0x21b403582ab007a 0x13b4405403d8bfe) (w 0x446104847a80d7 0x11ec23e844b0a15 0xaae1b983e882cb 0x8cc263416582ca)) (q (w 0x3dc1b843e9846e 0x112e434846c86e3 0x1042285c77b0819 0x1b5a2e5c40f0b96) (w 0x54414046ad86ee 0x184c14185948503 0x1aa422a86788507 0xb7c170839c8d53))) (q (q (w 0xb860f786b885bf 0x1ae625484a70d05 0x7aa34ac3030d29 0xaec2fb46d580f2) (w 0x5fa015c02b00f6 0x12a433047178516 0x1c6e27186628953 0xdb4219821508f9)) (q (w 0x6cc0fd81e68e67 0x1cd602e87be83f7 0x1d262e380bd0a89 0x124e0bf800d0925) (w 0x35a3b8c56f0bc1 0x17aa3d2c03104be 0x118c3a847c38ade 0x191425686488ea3))))) (q (q (q (q (w 0xf0e1e182708f8b 0x19ba37dc6730df5 0x129c32b47cb895a 0x1fbe01a80d68fb7) (w 0x184a3fbc1bb04e9 0x2042405c64d09da 0x38c2b7481184f6 0xa9e15384ba905b)) (q (w 0x1aaa25dc0310111 0x34a355c0070022 0x12b42d1482f8062 0x3c0098502906f) (w 0x1c0088518909f 0x442894519801a 0x1a52289c00d000e 0x15b234ac465082a))) (q (q (w 0x73423c48518246 0x21860e1849290ab 0xbec30584b10d05 0x195c256865290d3) (w 0x2246256868490db 0x226634280390d01 0x22962cf84b10b15 0x22a6091812d0a41)) (q (w 0x22ce0bc829d11f5 0x1a2207ac0f50b41 0x1a0245fc4e909ca 0x86a460c609035a) (w 0x208a10dc17502f2 0x21e429148c7829e 0x224c30448799152 0x22a609187ae9127)))) (q (q (q (w 0x12be25784ab0d15 0x12bc30684a70c15 0x12be08f8574894f 0x1e32466c35f08f5) (w 0x4a42a7478d851a 0x4fc2a248db825e 0x48c2a1413f825e 0x4d42b245438252)) (q (w 0x144a09ac5430a8a 0x20dc2cf45138ce2 0x20de249884a8a87 0x1e62355c5370d55) (w 0x19622a9c553116a 0x242246ec563074a 0x151246fc2110292 0x147a09ec12d027a))) (q (q (w 0x4f609e85230252 0xb522a2c3a50ab5 0x23b60a488e18416 0x208a477c29b0df5) (w 0x3743f048fd8292 0x1ae4448868a8fc3 0x1ef63de82728d73 0x161c13987f110e1)) (q (w 0x23b22c3c0eb07b6 0x5243f14871853e 0x18340d686849123 0xe561ca88fa91db) (w 0x1ee2463c8c70a75 0x15dc28c4901829e 0x15de14582d68a33 0x2416147814505a9)))))))) (q (q (q (q (q (q (q (w 0x194a470c28d11c1 0x215416d490b86b2 0xb3429f4855841a 0x24460e78938859b) (w 0x245a134c0f704d1 0xfc419f49178cd6 0xfbe1f788a8867f 0x1662177c2ef0e3d)) (q (w 0x96407943f185da 0x12ae255872c81e7 0xf7a142c2f30509 0xae43a841438286) (w 0xb8609582e087bf 0x5922ccc12b0ee5 0xfd4457416582f6 0x161e14c858687eb))) (q (q (w 0x1a9a38fc45b0e7d 0xbd41f8472d856e 0x1cde15d873687e3 0xa1239fc0f70ea9) (w 0xac4035428585da 0xac6441842480d7 0xfd20b2c20f02c9 0x12b438f4425857a)) (q (w 0xe2417b881c8e3f 0x124a1c4c84d070a 0x31441b4751838e 0x1dce0e181ba8eab) (w 0x199a3ebc0eb0fad 0xcbc2ce44a98952 0x2076032833e865f 0x20de146828b0df5)))) (q (q (q (w 0x1eba454c5ab081d 0xa6c16a47af823a 0x10341d48818915f 0x3c6078876a9033) (w 0x103a16fc2df0c49 0x116c33e492987a6 0x116c33f492b8d06 0x18c3df492f8d0a)) (q (w 0x16942a085630c96 0x12bc2cb49318cb2 0x1baa257c8790a6a 0x116c2bd46eb853e) (w 0x4742ba48798af2 0xa2614d82889267 0x15fa49bc1f30d25 0x190a49cc561023a))) (q (q (w 0x81416b493d88ba 0x154e2a98592927f 0x19824a0c1ff05b9 0x132a4a1c6010962) (w 0xa8c20782db0396 0x84416a494587ca 0x236c09f858c928f 0x1f2e3e58672827f)) (q (w 0x187a428c8510b19 0x15924a4c61b095a 0x2146428813b025e 0x16724a5c12f0a01) (w 0x16b24a6c619025e 0x116c30d45ad9296 0x134423494b8c32 0x140c22d851c908f))))) (q (q (q (q (w 0x225e26188968a07 0x1842116c2310459 0x24f433c48e391c6 0x253e3ed8658927b) (w 0x25462ae84ad0ac1 0x254e33e84ad0cf1 0x25562d182e10a7d 0x1aa4abc7450689)) (q (w 0x118432249598492 0x13c249ec93d08b6 0x1312021c04b0086 0x16c430f404b8396) (w 0x16c630d86190bf2 0x194a2fcc3630811 0x25124adc59f07e6 0x1b5c2044945829a))) (q (q (w 0x1afc1f9850092bb 0x19441f9859c8d7f 0x19541f985a092bf 0x2c07787d492c3) (w 0xb9417383448fab 0x135c26d843a868b 0xbdc19688168877 0xca619487fc89b7)) (q (w 0x106e20d841d08ed 0xc8619080ef0781 0x15c42fe88b50569 0xc8c3d883c08ae3) (w 0xbe173802e916b 0x7cc07a83f30a65 0xfcc2c5496392c2 0xfcc2f445ff8bfe)))) (q (q (q (w 0xfcc2d149658b12 0x1c0c371877a92cf 0x102437886df0d62 0x105421d49698de2) (w 0xc8c3ea443b888a 0x14cc1f9852292d7 0x259e4b3865692db 0x25841de831d0876)) (q (w 0x1b7c4b486dd06d2 0x10ee4af895b0de2 0x259426b874d0bfd 0x258c1c686fe89af) (w 0x10e4252438d83da 0xeec475818b11ea 0xe3437f86e10682 0x175c0f6896303ee))) (q (q (w 0x105426b896b0d7e 0xe041c1876312ce 0xd344ad895f0876 0x1e141b4896106c6) (w 0x20fc36e836b12da 0x1c0c36f86e312d2 0xd7438187ff0de2 0x1b8c4b4836906c6)) (q (w 0x43a0fbc6f10dbe 0xfcc2b2410f8e92 0x7dc37883d50ae6 0xf3c1e987a0871b) (w 0x1b7c38581f707a2 0x1afa1f9c6f10e06 0x17fc13d896b06a6 0xf1c26884ab0bb2)))))) (q (q (q (q (q (w 0x1b7c4ad8445071a 0xf4c36e83f312c2 0xc143d381f70de2 0xfcc4b0895b082a) (w 0xf4417e896712be 0x1b743858703079e 0x7dc36f86f107a6 0x25844ad84150f9a)) (q (w 0x1b744b3895f07e6 0x1c0c36f86d107a6 0x7de38586f103ee 0xda1c6c20d0925) (w 0xde23e831b0342 0xf3e338863505f9 0x12921f9c0bd0e7d 0xd8c3ff443b8492))) (q (q (w 0xdbc3bb883c888b 0x7dc27044ab86ea 0x4ac090852089a3 0x155c352859689af) (w 0x4bc30d413d827a 0x49c2ab44e18cc2 0x13842cf45d98c2a 0xfee0fb83fa89c3)) (q (w 0x1e7a2ffc2131211 0xddc20846a583ee 0x138c273861c8d7f 0x1b7612c89408da3) (w 0x1b7e1bb81510821 0x18542ba81210b2d 0x7dc08946e190a2 0x13a4276861c8227)))) (q (q (q (w 0x1afe0aa86be8c3b 0x1e02378c0b90225 0xabc2ee46ff8292 0x1bc608e86f08bbb) (w 0x452381c0dd0f59 0x1394325411583ee 0x7dc1fe470b8c7e 0x1684458855e87fb)) (q (w 0x4523a4c1f70be6 0x964482474d81ba 0x1b4445d86208ec7 0x22fc38d86668da3) (w 0x1c6e06881048ccf 0xfd2357c1f70d5d 0x4dc29147818172 0x84c1c645238aca))) (q (q (w 0x135e26b8522871b 0xffa08bc1f7022d 0x7dc08c43ff83ee 0xe6e0fb839a8233) (w 0xe621cec1f70739 0x7dc19e439983ee 0xcee0fb833a867b 0x1e4a291c1f70d2d)) (q (w 0x7dc22b456583ee 0xcc60fb833088af 0x149a2eac1f70ba9 0x7dc2a4452783ee) (w 0x10860fb84208a93 0x16621b8c1f706e1 0x7dc3da459983ee 0x1a760fb869c8d2f))))) (q (q (q (q (w 0xb7a3c2c1f70f5d 0xe434541f783ee 0xb7e27484e50d0e 0x176a3c9c3510ef5) (w 0x81c29f85a30e26 0x1a2c273861f042e 0xa143b681ed07a6 0x17d433984cf075a)) (q (w 0x19cc3bb47138cfa 0x126c429479f8c6e 0x1db23d3c3690ef6 0x1c4c18487a70f3e) (w 0x1c4e1b486370ce6 0x25723cfc3ad1075 0x1b5c3c986730c6e 0x1e4e31b86730f3e))) (q (q (w 0x54c2b084d30f7d 0x19240aa853f00c6 0x139c30f85a30e26 0x195c08d87930d16) (w 0x18dc33985ca8f27 0xcfc33e45cb8f26 0xd3438986490cae 0x38c08a47938b96)) (q (w 0x1e4c03185a2822b 0x19242e5837b0a7e 0x43c2c445cb8e26 0x139c309410f8b8e) (w 0x106c01747138cb2 0x1782236c36908da 0x158a3c9c5f709ce 0x18623d3c54f09ce)))) (q (q (q (w 0x185a3d6c67f09ce 0x183a3d7c67709ce 0xe6a3dac63b09ce 0xe041cc47cd817a) (w 0xe6e087839a8733 0x184241dc10f022d 0x163241ec64b09ce 0x1a12428c5a509ce)) (q (w 0xc7419d485389ce 0x22ee181839c9163 0x6601280190635 0x19442ce87690bdd) (w 0xcbe197839c804b 0xcba2b8c5710c89 0x1b8c05f432f822e 0x12dc19f85b2917f))) (q (q (w 0x123c455834d0db6 0x1b8c493876d0812 0x114247ac20d0426 0xe425288f5080a) (w 0x1be419882d702aa 0x1c2247ac2d909a6 0x164442786e91156 0x240078013068a)) (q (w 0x10c423a84090eee 0x5540f6833111ea 0x133c16c82d70df2 0x73438b484f89a6) (w 0x1ddc219847b01e2 0xa140a683cd080a 0x133c19e471785a2 0xcf408b8592867b))))))) (q (q (q (q (q (q (w 0xc7408788ab09a6 0x10cc252838b077a 0x54381888e867b 0x2314249800d096e) (w 0x105c19e80070022 0x15c4325433d89a6 0x16742c286048717 0xe2c45d855b0af2)) (q (w 0xf43d1838b8702 0xbdc0878039067a 0x1b8c4938409069a 0x5340a981550e2e) (w 0xf219ec84f0236 0x8e414583970716 0x53401c833d091e 0x1b8c4938153021e))) (q (q (w 0x167219ec84f0e2e 0x134c32185390d2e 0xe5c1c088ba8717 0x1d7c249848f0472) (w 0x1d0419f805d03ce 0x249c0a68039007a 0xcc41c5834d0dc6 0x1c5c20484d3067a)) (q (w 0x5541688153021e 0x2121c5c84f0236 0x154a2b8c03910c6 0xcc42b8803d0716) (w 0x53408d84d3067a 0x1db442782d102a6 0x129219ec84f0e2e 0x22fc208839308ea)))) (q (q (q (w 0xcf6427833d05ba 0xe445f840108a1 0x1b8c26d877a8717 0xe2c203840308ee) (w 0x12da19ec33d0936 0x96c26986cb07ea 0xe2e12e810f04aa 0x1b0c3d18381065d)) (q (w 0x974087811b09a6 0x11f4202836f0e1e 0xcbe01e849d05a6 0x79c011c023031d) (w 0x3bc0b544039082 0xb43c4887504e2 0x1f40c6838b065e 0xc1c37184030662))) (q (q (w 0x1c3c01d84050ea2 0x1fc142847d08f2 0x46c0aa82cf05a6 0x95412e825b09a6) (w 0x1dda016c33d093a 0x22fc362885502fe 0x96c12a849d005a 0x1902016c33d093e)) (q (w 0xda429b8331103a 0x193c10b8207069a 0xb433588830836 0xc0c3e6402d89a6) (w 0x1f63bb84088077 0x17bc30282210049 0x96c12a88ca804b 0x79444d81e682d7))))) (q (q (q (q (w 0xa160308116831b 0x170a169c7c90a65 0x954183c51309c6 0x8c0f2432f84b6) (w 0x954415402383ce 0x9420f3c91d0522 0x6741e686e30fe6 0xb419782d70046)) (q (w 0x20aa128c1e703ca 0x94419ec179051a 0xa44379816a84a3 0xbc42d438b923a) (w 0x5bc27883bf0706 0x1b3c0c5864b079a 0x19dc3b5805d00c6 0x15042d285c3022e))) (q (q (w 0x1c9a0b7c11b09a6 0x110421e831d096a 0x19ec20a84cf099a 0x9ac0b784e30d02) (w 0xe2c19782d70516 0x9440d481b70366 0x54c087802d02aa 0x79c0d9838a82df)) (q (w 0x1a1c271868b0317 0xcfa0b7c02d02de 0x192433e887300c6 0x168c29f86570d0e) (w 0x9540d985b2836f 0x196448e891f03ce 0x133c266848683cf 0x200c13a81a904a3)))) (q (q (q (w 0x17dc345811b043a 0x46c26984150f7a 0x1964342867f0d16 0xb440a985630b4a) (w 0x1234249882a8717 0xb441c586f30f2a 0xe2e0b781ff03f2 0x942201c80304e9)) (q (w 0x1ef40d4821d04da 0x19ec2018681082a 0x16842f9855f0caa 0x134c1c584e30d0e) (w 0xb440a9802d0236 0x2e4291416f82de 0x50e0a1857e84a3 0x2002136c3d50819))) (q (q (w 0x44a1c5c37506de 0x17408b440381ba 0xf561ea857e880b 0xff2038c0710691) (w 0x4bc2d14407869a 0x110622486fa825f 0x1bea243c44910ed 0x116426841a5834a)) (q (w 0x1342291c687096b 0x1d9437d455388ca 0x3f614f829b01fa 0x1bea2b8c4e909a1) (w 0x22443885938422 0x33e06780d1015a 0x36c068c2530df5 0x434346820b0422)))))) (q (q (q (q (q (w 0x19cc067808b0112 0xfb432440898c6e 0x4363fa86fa8117 0x15402986370422) (w 0x96406843ed8afe 0x14c1f682d501a3 0x8400d80fd0112 0x187c04d80e90a1a)) (q (w 0x6e2bf853f0ac2 0x14c010c0d105b9 0x844043810c8113 0x18dc02980550112) (w 0x84425d40558afe 0x41414f829b0df6 0x1562bf8055019e 0x84437d80ad10b1))) (q (q (w 0x21c2010c0210106 0x84029829f0e36 0x14fc2bf801b00aa 0x4a409681230ac2) (w 0x4bc30f811b0b46 0x1a1c1b0808a8037 0xc4c15584a705fa 0x36404882a301ee)) (q (w 0x1d8c01882d50c16 0x2bc05686fb0422 0x1f8c06886370ce6 0x41401888ee8043) (w 0x1f8c068802101a6 0x14e4a386fa8043 0x15606880ad0202 0xc404388af0df5)))) (q (q (q (w 0x344010805501a6 0x48c29f857f0fc6 0x187c08d85a3025a 0x1bea010c01b025e) (w 0x34406980310b52 0x3ec056805280ab 0x14e44880d100aa 0x15fa02ac82f0df5)) (q (w 0x4b4091853f00a6 0x6c097861f0236 0x168a00dc5a30042 0x6c2b080218252) (w 0x14e2c982dc8037 0x20e20686bf0e71 0x20a043c4b50bb5 0x18dc33987e50ef6))) (q (q (w 0x20e00d86650236 0x168a043c0f7010d 0x1584041853f024a 0x20c49c85a28107) (w 0x19cc3bb840e8107 0x199408d83f10c6e 0x19cc25580830036 0x6c332811b0c6e)) (q (w 0x114c26840898106 0x2461d880f28117 0x26e00d86650106 0x47c27188bd010d) (w 0x182c2bf868b094e 0x1bec41b829b053a 0xb7416c81c90136 0x22434382bf0236))))) (q (q (q (q (w 0x20e041825d0b46 0x6c332813707a9 0x21e29f80830c3e 0x187c2d181210285) (w 0x19cc04386370106 0xa02043c01b0cca 0x6c33286370ce6 0x4ac2d1401b810e)) (q (w 0x20c30f801b0a7e 0x158409385a28037 0x6e041861f0036 0xd341a784090cc9) (w 0x182c3b7861e8107 0x1ffa043c0f7055e 0xbdc17986370ce6 0x168a044c38f08ce))) (q (q (w 0x19cc43e80dd0f32 0x195c2b0801b0c6e 0x21c1c382f30752 0x255204dc38f0722) (w 0xa5437d87a30e66 0x13140e6838710d2 0x22434384c904f6 0xbdc2768391071e)) (q (w 0x13b4268809b0cca 0x1a0c22f809b0cca 0x21e1c78391010e 0x2264568459126d) (w 0x248a04dc1250a9d 0x8cc26440ad86f2 0xf441485b2815f 0xec42698930819f)))) (q (q (q (w 0x3ee39a834681d3 0x1694074802f805e 0x134c1f187e50236 0xdbc1d887a70e26) (w 0x1b443d787b50ef6 0x134c01740e9819a 0x1ed43bd836f0e26 0x160409986d10f5e)) (q (w 0x3341d887a701d2 0x207a017c8510c42 0x3a606687af0f6a 0x133c34284150f75) (w 0xcb4442867f0b96 0x1ed43bd836f01d2 0x33438986d10f5e 0xc7c07d402f805e))) (q (q (w 0x44429640e986de 0x1efc03780630b92 0x3a441e802f09ce 0xeb43bb840f0236) (w 0x1c4c1d887a706de 0x1b443d787b50ef6 0x1ddc26d84d3019a 0x1ebc3da877b075a)) (w 0x17c851019a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,8560262142083443318919),(13,933921),(16,62678672613401),(17,96768768688296),(18,102262299738168),(21,2064447),(22,132506252222593),(23,138553029296257),(27,4888635183947949998675866315522182),(28,16980517057),(29,3800425643785434095641),(30,1523798),(33,113809856487558),(34,96768768655499),(35,936862535571275915),(36,139104395558942),(37,1139544860908986545),(41,58337460008967484459851890),(42,3732409077475763985571115783299186),(51,122406174417886809864421391),(53,436884902009831455),(56,936862535235281035),(61,516126),(62,8412728726288929980610),(63,1245335),(65,8117540232631461486671),(66,68915893012529460567990440),(67,9335029899521811816495),(68,508932599234945041),(69,576527830096896062),(72,123708011520153),(74,534854176828936409132123234440),(77,7084234306634415071249),(81,14765605011),(85,707149264271351942),(86,76473450484243693716390033),(87,1139544860908789941),(89,1008912432088178718),(95,8892357587952868016288),(98,1026919683100868776),(99,436896998114123801),(100,72846340947968886174138544),(102,138553499058305),(103,1139531663547891798),(104,869296444452053106),(112,123615100178952994481725446),(120,13087752348),(121,1013428676367556761),(122,1080943078694838302),(123,516155),(129,1013416030842986649),(133,106115489980585),(135,1245207),(137,279240771163602966),(138,2287661995112265916430),(139,279240771163570190),(140,279240221072211982),(154,85772108308513),(156,1139542659738017964),(158,123155504037921),(159,105563317608481),(160,123158188392481),(178,1085484071449370769),(179,4243215040154167599151),(180,1139544861982597307),(181,8412584594056276205740),(182,14905419600110310195234),(183,8301904130713463300225),(184,873797843311214726),(191,107214464712872),(196,10847144907794660253702),(197,1139516821147615407),(198,128104917229738),(199,11275657350),(204,96218677321870),(210,1049440430083899506),(215,2170465435547780508135207559380998),(216,2150183021712667094620374800023562),(219,131955220938866),(220,102266259734699),(221,95669055742090),(222,102266125508746),(229,15906513073),(232,95669055742099),(235,33249260347934903160397866),(237,356560887527264672317203333134),(243,7121285482350973517910),(251,548886),(253,842269349196734606),(269,1080963428250927248),(275,12081062034),(278,139102986346675),(286,563012081197383710),(296,2398324445156013711374),(305,549472143847866410),(306,517946946456313882),(307,4501275802401184669725),(308,549471593488007194),(310,123709554950301),(311,6936818044362321772691),(318,1099010814726447257),(319,7449788463),(320,8412728728487013326993),(321,12885606433),(322,2287607951916737413137),(323,1080981022584717456),(324,1013416031379955869),(339,1139543211641249949),(341,8892357580805304238225),(344,8892326058356624605360),(345,265742617940377622),(346,4612167936026263920666),(347,16174817343),(353,76472970819351583693226144),(356,851243555451494426),(358,927820695726317583),(361,79170608947215),(367,106111530057825),(368,4722659249833927499793),(369,508960090381475872),(373,909342),(375,13960339661),(381,12483256435),(384,106115422724249),(387,9298239976027773534337),(388,936862535504167106),(389,108807456331441727099699238),(390,8412647653798116016270),(392,15637995654),(400,120960037904523),(402,113263389532298),(404,990908480281493707),(405,8412710712440109154446),(407,9298239983175471562881),(408,11677450286),(413,495439944778072134),(414,106115422855338),(415,463918595744325646),(418,13960339651),(424,9335137989768072790221),(425,111063292403859),(428,1008889886528970839),(435,8412670175645416308881),(440,576523981403512891),(447,1008889887065841751),(450,14228807826),(452,113260033622154),(453,76473450484243694790254786),(454,8892357570357997478059),(457,16443482301),(458,1139544862250991793),(460,116004383023126),(461,83568790003782),(462,47834259308566),(474,83566574952471),(481,846779546229653676),(485,132505111232681),(486,8560302681626110263457),(487,1080980472493310064),(495,463901001410535438),(497,8412728721889943617693),(499,1013416031648391321),(500,139104060121269),(501,391843406298734606),(503,436881601528569878),(504,1085491218744606873),(505,4243142982560129671193),(506,2914864812663677116438),(508,1085473625686147217),(509,576514084792107040),(510,576514084792041504),(511,576514084523606048),(513,698092029250625558),(514,644048833722179606),(515,941322697374924832),(523,1085473625619234989),(524,1085473625149415478),(525,16175112400),(528,265742616665235481),(529,4243233079294843084879),(530,355810211233259542),(531,76472970819346635488239761),(533,1139513522210095258),(534,1139544862318362829),(535,4501523500931586908202),(540,131957033337000),(541,134155989614649),(543,810742502202212376),(544,9335137999111438270578),(546,5132043909859803343564469291286722),(549,537328848829976546173986365538),(551,131957301805228),(552,9298244508218461757648),(554,16107036775),(555,563003285104230429),(565,98967590600810),(566,132506252419279),(575,1139543211977146575),(576,4501528034771005661266),(578,846779546028318867),(579,1139543210836074669),(584,1085495067438227601),(585,1026919682631098536),(593,1085497267132506288),(595,16912957563),(596,138553498493024),(599,123155772473377),(603,927840490828922958),(604,4243233079294842822703),(608,72846193360501099166449824),(616,70376932360254),(619,85771571175457),(621,15906603213),(623,102258205646891),(624,123158188081185),(631,117570471193471488694116358),(632,113813010628742),(633,14315123789751604543522),(634,14942159955973048975366),(635,15089733908562725388294),(636,15089887040847405711394),(637,3350805),(638,14499591230488700059682),(639,1008905284121591904),(640,80273610948638),(641,80273610948719),(642,532543),(645,8412728728487684751520),(646,80273610948722),(647,38688024583653881836445721),(648,15052993570294320398402),(649,1080962878159519856),(651,36876480744838482845556810),(652,810742502202245148),(653,4243246591743059877926),(654,80273610948714),(657,8855013683210748411951),(658,116009685147786),(659,58336611337117062203711518),(673,1007646),(674,684603224963620951),(675,909359),(676,12483674158),(680,106115020226720),(681,576527827814826031),(684,481917598943272974),(690,508960090112655377),(691,9334921798841869369497),(692,68916889262820677689868482),(695,391843406298734618),(696,549501284328939582),(699,869297544769216688),(705,1139516820946280621),(706,391845605254864921),(707,16980074653),(716,292759816382890001),(717,8264695346606092517408),(723,6862981525173181931655),(724,106115020071065),(725,1026941675883888849),(726,7084207325725359611937),(727,1139544860908757149),(728,864793390284800047),(729,98967590600790),(730,1008886590141939808),(732,102816082509963),(734,869297544769167533),(735,116011027513491),(736,562985691509030944),(737,1135006073687965820),(739,10200801303),(741,132506251698290),(742,6309335972843594014818),(744,106114214731921),(745,13356040359),(746,563003285641371677),(747,563012083009585200),(748,8265006119719660691487),(750,4722875425365692899360),(764,1013430876934627529),(767,132504104542368),(782,131954281291873),(819,138554573062273),(838,1026942225639678146),(839,113813011112078),(840,16107552879),(841,33247747651866065744683025),(842,34760565381070958293868591),(843,2914864804417272725521),(844,1080943081916342302),(845,648574424588738575),(846,576527830096863294),(847,990911229328998604),(848,68916778559838786648817806),(849,508942495779250208),(850,563017031013376062),(851,1572927),(852,1966191),(853,810742502202146832),(854,76472970819354333076275345),(855,2287643980713756401678),(856,15101190349),(857,139104596893867),(858,995401079087431744),(859,76472970819339486380662938),(860,2064507),(861,131957301805227),(862,1085491219751624864),(864,76473598080714281529761986),(865,1085491219280551951),(866,1085491219751575712),(867,123158188269598),(868,1008911879848861720),(869,106115288629278),(870,1008911882130563130),(871,128104850071694),(872,138554572800129),(873,76472970819351584162988192),(874,932341341542989959),(875,9335079445721964413122),(876,139102114128026),(877,98967590600806),(878,869290946692645017),(879,1013428676904296593),(880,123158188490785),(881,1802435),(882,16980418780),(883,1135039609061081257),(884,80273610948662),(885,869290946961080477),(886,1139516820342284448),(887,1139536064882999490),(888,2287643980163866378265),(889,16980418748),(890,869297544769192109),(891,1139516821147631770),(892,1085473625686343855),(893,98967590600818),(894,1135039057694302232),(895,869298093920854161),(896,13423403142),(898,1013430876330533009),(899,510064544597410413415195918350),(900,33249260316405857410867214),(901,1135030265225158734),(902,123708011675801),(903,1085495068646301872),(904,12886327359),(905,138551351058518),(906,116560246309013),(908,4058499894839288782862),(910,123156980162656),(911,517972787932512298),(912,65288783458239153595138196),(913,562982392370028573),(914,7084382987553988771984),(916,138554371571884),(917,102816753819802),(918,1974335),(919,842270998531358858),(920,9335151512112900833489),(921,132505044066449),(923,391843957598109727),(924,8412728729037172129949),(925,837765749099577482),(926,806178421918326806),(927,517946396499173398),(929,3800308533151081553942),(930,8892357580805304344770),(931,554655170761990727877953781792),(932,72541157491522751321989152),(933,549472143847866394),(934,698092029250625550),(935,9335079437474352136386),(936,1067478468093370536),(937,252231819058208793),(938,76472970675220451356410024),(939,120960373448851),(940,115462613713035),(941,139104060407989),(942,1139531663749259406),(944,1103505066894467201),(947,1085481323139809415),(948,391843957598208031),(949,1597594),(950,1085491220020134095),(951,1139544860908855483),(952,7083941572658568880154),(953,97318457401482),(954,102816485294234),(955,1026944424931295426),(956,8412710712439907877058),(957,1026944424662892738),(958,869295895300276381),(959,14094540954),(960,23878572581377886361215001),(961,833200019615399958),(962,265729422391451670),(963,8892357587952331268290),(965,106115221528736),(966,869297544030847121),(967,132506990485703),(968,58639839069350577686372486),(969,138551351058486),(971,783705503623798799),(972,3210012709596625584153),(973,4611978784842115702810),(974,1013430876196315281),(975,139103322112201),(976,76171218993302443176591554),(977,120960373604556),(978,7969754632302258978961),(980,8412728726838417309849),(981,134702725243050),(982,138551351058534),(983,138553834602625),(984,114363102093451),(985,436896997308817433),(986,138551552901249),(987,1139544862251253964),(988,869295894494970001),(992,1425471),(993,8264573738417010237466),(994,13825433678),(995,76472970819346635488239769),(997,1876091),(999,12885606463),(1000,909398),(1001,562985691509096480),(1002,13557522571),(1003,106115422896285),(1004,4722659247085215547417),(1005,8389615702),(1006,98967590600758),(1007,4722875442959758254112),(1008,5718927546100824137750),(1010,123708816728209),(1011,95669055742095),(1012,1139540462862344379),(1013,3210012722241076453390),(1014,1085491220020060320),(1015,65289410679062857111486612),(1016,139102516641946),(1017,7158178970498392998043),(1019,6936818040514165293194),(1020,72542670448848202592682128),(1021,1085473625619144864),(1022,120960507822284),(1023,76473413554722350896316610),(1024,9335115476167109968066),(1026,132506990485680),(1027,1026942225639629000),(1028,130305953980554),(1029,123158188269654),(1030,9334894772295564476554),(1031,1139516821147566234),(1032,6973702496166380814368),(1033,12685041810),(1034,102815746965650),(1035,14765686986),(1036,72846193360509894789431449),(1037,97318457401499),(1040,837768498281513018),(1041,1085473625417711761),(1042,1026940025743884441),(1043,106114684551321),(1044,139102986395829),(1045,103366643843242),(1046,3209999211442194341917),(1048,132506990534857),(1049,139104597278893),(1050,1026935627563204762),(1051,869298644482064498),(1052,869297544769175725),(1053,684581230368514062),(1054,1135020368680984654),(1055,8412728726838752960706),(1057,14765646029),(1058,96218677100678),(1059,114363102224523),(1060,14564368538),(1061,1139516821147631786),(1062,115462546604170),(1064,138551351058462),(1065,138547123011649),(1067,4169459592354651783182),(1069,68917073743777711762563266),(1070,12483158074),(1071,5608247094854249865230),(1072,1026919682966642856),(1073,138554639777961),(1074,15637995687),(1075,9335079445721091948704),(1076,1523835),(1077,517946396431925270),(1078,1007702),(1079,15637733510),(1082,103366643761299),(1084,10469892124),(1085,1067455378080784550),(1086,9335079437474217869466),(1087,16443138194),(1088,8265082710607321956496),(1091,837766299459616934),(1092,932339140640465030),(1093,4624869764775942602002249773301894),(1094,1008908577555210283),(1096,106114483200145),(1097,8855274904080005603375),(1098,1139540460714746002),(1099,76473450448211047400054960),(1100,106111194497130),(1102,1139540463734980825),(1103,14832787602),(1104,76472970819352133918802080),(1105,14564253830),(1106,12483256350),(1107,132506990543049),(1108,8412728728488557314208),(1109,113259361722383),(1112,914291202865094726),(1113,1139544862251032757),(1114,120960239394955),(1115,1080966175620202523),(1116,8854941606371297329178),(1120,1080966172666880043),(1121,564559297937638673671957897362),(1122,98967590600734),(1123,8892199939421424664592),(1124,98967590600767),(1125,8412526042313250930856),(1126,1085497266461581488),(1127,1523775),(1128,7158183480145401471146),(1129,7158183480145401471149),(1130,56826413414915840278855710),(1131,102816283967635),(1132,864790096045736000),(1133,864774697848676383),(1134,1134990677303369817),(1135,106114214764689),(1136,7121285486748886106257),(1137,113262583144512),(1138,102816753819818),(1139,101716571013289),(1140,1139513522142945450),(1141,842269349196808334),(1142,1135009369000632363),(1144,1139544861244334261),(1145,927839939864977546),(1147,842272097774551186),(1148,11677646911),(1149,1139544862250991788),(1150,1085473625417687185),(1151,833262699832221838),(1152,869295894494912657),(1153,869297544567799968),(1155,16107044927),(1156,106114684625056),(1157,123155503726681),(1158,106115490029728),(1159,106115422920864),(1160,130302598029450),(1161,8412584591307564245134),(1162,9335115476166841483452),(1163,869293696008708198),(1164,102266997956777),(1165,132506722083019),(1166,1139516821147680944),(1167,1139516821147615401),(1168,9335061429120404750480),(1170,139104060137653),(1171,72846193360509896266252482),(1172,139103322112160),(1173,933999),(1174,8892267494516890919078),(1175,16912449647),(1177,8264843959342521901081),(1178,9335151504963860447420),(1181,62871780364736984255660168),(1182,1687663),(1183,869298094524981393),(1185,123157785567328),(1186,139103321989277),(1188,12885909568),(1189,12885811264),(1190,105559962165281),(1191,16912441430),(1192,10201554968),(1193,1007718),(1195,72846193301955953345216706),(1196,833219261740056607),(1205,13893066891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda43d784510ed9 0x3a606686d1005e 0x1db407484310eed 0x33436887af0f6a) (w 0x30c42840e9805e 0xc6a07dc793073a 0x3f60c7801d0ba6 0x10a421188530c35)) (q (w 0x3a441e871308a2 0x172c3d784090f5a 0xbe368802f019a 0x222a080c8b10779) (w 0x3ea086c00d000e 0x1c4c3bb87a30702 0x1ed41ba836f01d2 0x334368802f0f5e))) (q (q (w 0xbc18187ac805f 0xbe074883d0e26 0x2442066c4d30d2d 0x1061a3808d0082) (w 0x3a646c84ed09fd 0x187433184eb0c29 0x187c0b385e081f7 0x59c2f541118c32)) (q (w 0x442097c65f0cca 0xcc4088c12f09da 0x5dc0bd80e8825f 0x13b4307413382fa) (w 0x1dc44441438c56 0xabe0dc81bd0006 0x6ec3f380031111 0x197c276861885ab)))) (q (q (q (w 0xea6087840486c3 0xf5620d83690265 0xfb633084ed0c35 0x108e3b884ed0f85) (w 0x1b34214c8e51055 0x11f2088c2490222 0x3a2255c433033e 0x12d601784870466)) (q (w 0x199225dc2210ed1 0x10f42d8841509da 0x6b41b084cf099a 0x178221ec6cd07da) (w 0xcc2273c5eb09da 0x121c074443d887a 0x121e01784cb0eb6 0x1ac437186e50889))) (q (q (w 0xbc07d83d30812 0x1b1c08781128b27 0x16c606e84d30282 0x134c3668919025d) (w 0x16c441a412f8492 0xeec05883968b93 0xe0c40940b181da 0x7a4058887d0e5e)) (q (w 0x161c4b585c90682 0x3a412f819b025e 0x11bc23984a50466 0xbcc40088330992) (w 0x122c1ea814305ee 0x2c6017859308fe 0x4be21984ab0949 0xd2417f810f0739))))) (q (q (q (q (w 0x50441d86c685ff 0xabc0c6843c873b 0x3a4252882908e2 0x110c058812f096a) (w 0x122c40084c91066 0xf5426982f305ee 0xbc2c9847f0286 0x1d8412b84a48163)) (q (w 0x3a425587208777 0xbfa21ec47d0776 0x27c21e80370686 0xe041c28099000a) (w 0x10c43a2880b077e 0xc7c17e88310892 0x50c05883d5102e 0x2c62c9802f08fe))) (q (q (w 0x3740a084230d8d 0x1994276861e85ff 0x6600c87668847 0x11fc40582ff0161) (w 0x13a058c02f0b26 0xc8c3d8884700ee 0x5041d486c6809f 0x129412b84d30d1e)) (q (w 0x112425e812f01d2 0x1bbc1b284311062 0xbc23f81430162 0x1cea17fc59307aa) (w 0xbfc1dc83430e56 0x86412b8037009e 0x4bc25280e901fa 0x12f423e801900b6)))) (q (q (q (w 0x20c41b284310892 0x2c437783d907b6 0x164c1ea847f0286 0xeb407d4037805e) (w 0x16e1d68036809f 0x1334211851706c1 0xc5c23b8443099e 0xc4c1f6831d009e)) (q (w 0xe7202dc03700b6 0x12ac25a40b189a6 0x13c02d895681fb 0xbb417982f5061e) (w 0x16c443e405b806e 0xbc1c38825074e 0x16c18f83d505fa 0xcc2176c03705ce))) (q (q (w 0x1b943bd42f583d6 0xbb407d83d305ff 0xbc01b82e7063e 0xf4c1d3881685db) (w 0xbc01b80fb062f 0xe1c1c2434385da 0x50c377874f0146 0xbc02d8037062e)) (q (w 0xde1a183d505da 0x13ac30b860f05f9 0x13ac2c6405b879e 0x13ac2a740a38b42) (w 0x37436c42ed8abe 0x13ac32a4317805e 0xd143bd43438c26 0xc5c3cc439d86a2)))))) (q (q (q (q (q (w 0x16c05182ed0686 0x5441d683a7073a 0x134c204840f0236 0xc5e01786e5006e) (w 0x110c26784cd0895 0xd841f68423082a 0xdc07d8733090e 0x7c1a4439d862e)) (q (w 0xe0c0b880730082 0xbf41848397008e 0xe74252843108e2 0x132407e82a50472) (w 0x112422380e90ec2 0x3ec0a18733090e 0xbc3728037062e 0xdb41b580fa8083))) (q (q (w 0xb540884047806e 0x12f410484a50662 0x20c40b2847d0986 0x134c37783d70862) (w 0x4cc0238037005e 0x11c02080fb0286 0x156413786cc81fb 0x17403987e702e2)) (q (w 0x255c35080710772 0x130c17e83ed061e 0x7b4099802f088e 0x1ccc1c7816501d2) (w 0x3f415882090662 0xdc02380410286 0x11da01bc4d301f6 0x3ec07e80370936)))) (q (q (q (w 0xbc02083d3008e 0x13b431f4037808e 0x15a2020c0370c22 0xe6a023c6ef06a2) (w 0x1041b083030766 0xbc023839f1016 0x50c09980fb006e 0x6ec02687d4808f)) (q (w 0x1ce25e87fc80e3 0x1a7a07ec38f0d3d 0x3ec01b82ab06e6 0x4cc0a180470d1a) (w 0xe04244848082cb 0x13341de84c507da 0x108c1be83331102 0x5941b0802f006e))) (q (q (w 0xc4c09981430d1a 0x188c3bd4047808e 0x1dea0b2c047006e 0xba137c0470c5e) (w 0x11e40238401113a 0x1d6c0bf82fe854b 0xbc15281fd0406 0xa96023836f0802)) (q (w 0xdc3bd82e90f45 0xdbc152841d0802 0xdc3d142a5808e 0xac6023836f0802) (w 0x54032833f04dd 0x2400780130c4e 0xdec1a681650f0e 0xdbc26982a50662))))) (q (q (q (q (w 0x1b940174165808e 0x5941c382b084df 0x596023840104de 0x3f601b82f701f9) (w 0xbc137c3d30ff9 0x3f602380fd006e 0xbc07e83e106a1 0x19ea07ec04702ca)) (q (w 0xe620b2c61909d6 0x28c1d882ed0176 0x2ee023839f0686 0x1dfc06e87990145) (w 0xec4176834309a6 0xbe41f088a90236 0xbc1d3804f00b6 0x3f405d804701fa))) (q (q (w 0x18442758646808f 0x238c19d404f806e 0xdc26783c1063a 0x187435a8409069a) (w 0x11c07d802f0966 0x17842b7834280b7 0x187435a840d0236 0x3ec023802f0966)) (q (w 0x16e051805b01ba 0x23c2051c3030675 0xbdc3ff40bb891a 0xbc338863505e6) (w 0x33202dc05b09d6 0x22c440b40cd8186 0x5941a1830300b6 0x11c2678409069a)))) (q (q (q (w 0xbc07d83d301f6 0x3ee36282c280b7 0x129207ec4470f45 0x11c017876107d2) (w 0x2c02688f682cb 0xac60e48478854b 0x14b2161c3d30989 0x232a174c53509da)) (q (w 0x1324252823311fe 0x122c224846f08e6 0x1b0c3c388010662 0x1b8c372836f06ea) (w 0xbb602e83d30812 0x11bc245843b0e6d 0x169a056c0ad0556 0x10cc43788cb1052))) (q (q (w 0x202c0c080ad08fa 0x1743ae81e909ce 0xba410481430266 0x1b1c037833100c6) (w 0x134c017804705da 0x10c423e40ad80b6 0xf5c37782ab05f3 0xcc41748209015a)) (q (w 0x50c363806f00c6 0xbc26982ed0266 0x6e2056c05b008e 0x130c088807180e2) (w 0x3a43b08165094a 0x82410782150662 0xbf4218847d09a6 0x50c09983d907ae))))))) (q (q (q (q (q (q (w 0xbc023805b07a6 0xc6c039878e8223 0x86439281a1094a 0xbf4218847d006e) (w 0x50c09983d907ae 0xbc023805b07a6 0x2b42ac40738222 0x1b343a6827482cb)) (q (w 0x112415881c302ca 0x2b4269833100e6 0xfb41ed86e10d8e 0xbf4218847d03da) (w 0x50c09983d907ae 0x1ce01783d300b6 0x7f407483bb0161 0x11f408880730406))) (q (q (w 0xf5c17e8431015a 0x16c0a1813307b2 0x1ce01783d3008e 0x1b1c27380cd1015) (w 0xbf4039837905d2 0xf5c09981430dc2 0x16c1e983d907b6 0xfac2734073805e)) (q (w 0x2c640586c7015a 0x1b2409f81270c29 0x9c05540cd8d8e 0xc40d380db01b2) (w 0x2ae219821504be 0x2ac07487610b5d 0x50437082a7019a 0x16c02380b10236)))) (q (q (q (w 0x33a055c073005e 0xd3405686db067e 0x11bc25280bb1066 0x10241b783751002) (w 0x16c02389270916 0x2ac03986e30dca 0xcfc01240b1805e 0x97c0ab8299007a)) (q (w 0x11bc25282490162 0xdec24588010992 0x249c1a6836f06ea 0x2ac2e58409081a) (w 0xbc03986e30dca 0x96056805b008e 0x11ac24680af0949 0x1cc4252405b88de))) (q (q (w 0x1024264823300e7 0xe2c20440ab891a 0x11c01786410c46 0x9402780370082) (w 0x2be0f782c4815b 0x2bc19885cd11cd 0x11bc25b84a50492 0x105405684430892)) (q (w 0x1324321864504f6 0x2ac1bd848b0a62 0x133c2668409124e 0x46c2e5861109a6) (w 0xdc311864101f6 0x11c012804f0082 0xf4c0204037805e 0x960178025006e))))) (q (q (q (q (w 0x1672017c86909a1 0x20ac01740378d36 0x1342017c3310a8e 0x1060c685490a8e) (w 0x1762023c02509a1 0x13e08d813f0da6 0x102055c8311001 0x6f443484a508e2)) (q (w 0x9400388290466 0x4bc26486a70836 0xe5a020c4490916 0x2b611c81710706) (w 0x13fc06185ad022d 0x17405687dd0022 0x33c02087010692 0xc8c24584c9025e))) (q (q (w 0x11fc18482fd0dde 0x2ac22480490d4e 0x13fa020c41b05de 0x4bc25288d912b2) (w 0x2b6224827b097e 0x1474057c4ad09a1 0x1a9c01285030a1a 0x80c16a802e8163)) (q (w 0x22d405680b10022 0x1a9c23f841b004a 0xbe23e84490092 0x442358503015d) (w 0x12f4097800d0df6 0x112420d8025005e 0xee4053402f8d4e 0x10141a340a7876e)))) (q (q (q (w 0x1ec43ac40a7814e 0x13c0538171070a 0x95c264810f00fe 0x129411582350466) (w 0x10c400c802f091a 0x1a9c024804105e6 0x106c17780ab0892 0x1d3441a4019868a)) (q (w 0xb941b2834b00ba 0x164428282e70c5a 0xdb41b481410c1e 0x116c057850c805f) (w 0x1c00680110db6 0x107422484c300b6 0xdb40a084068083 0x2002027c02506d2))) (q (q (w 0x94020804f0cba 0xbc1b4835f06ca 0x2452020c6a70032 0xbc1b2817b0892) (w 0x13c1fe84fe809f 0xda40a0834d004a 0x10600c804106da 0x1d1424583651269)) (q (w 0x252a027c02f02ee 0x252202dc025058e 0x9ec02d8047058e 0x122c2528249009e) (w 0x1040bb84330e8a 0xdb41b48141004a 0x1063538019005e 0x8cc252846f1001)))))) (q (q (q (q (q (w 0x5f4017835f06ca 0x5f42468935091a 0x6401783650082 0x13e20f86c08083) (w 0x184c1d2825f0a9d 0x9403583ff11b2 0x1243a3805b8492 0x5041a680251066)) (q (w 0x9ec353836d06d2 0x132403982330492 0x1041e3802f009e 0x116c33040198032) (w 0x1063888330805f 0x1312035c1fd11a5 0xab4268407f81fa 0x9400c85e70c22))) (q (q (w 0x643e28019127a 0x2ae09387d8814f 0x2b6261826b0781 0x11ea057c4e30c95) (w 0x4742ca40bb86da 0x3362b982590aaa 0x4742b980eb0e55 0xb6412985550b2a)) (q (w 0x33e08d803d0516 0xb6c16e828f0199 0x1e3406785b30422 0x336141811b007a) (w 0x14cc326812d0b29 0x9b41d880cf819a 0x1652067c0cf0236 0x14cc0678573023e)))) (q (q (q (w 0x4942ca40cf819a 0x33429980cf0aaa 0x954430882a819b 0x33e0cf803d0c9e) (w 0x3661f887391031 0xff206dc0290635 0x7e446840e986b6 0x16ca07dc1b3051a)) (q (w 0x2aa07ec28b051a 0x3f416c411183e2 0x334351411d8422 0x4ce43684d0825f) (w 0x4ca08ec11d05b9 0x173c47c84e908b2 0x4fe0aa811c8267 0x10420a1c5cf05a6))) (q (q (w 0x15541b581510762 0x165403781110c7a 0x50c012861305a6 0x17a401e81330c9a) (w 0x7c41ef41118b9e 0x4ce2e785e90c26 0x19340a7885f0b29 0xf4099813f023a)) (q (w 0x4440ed81110bd2 0x116447c85e9030e 0x29411341118b9e 0x4460888650823b) (w 0xa0436b83af0dbd 0x92409785ce8267 0x15c4326412f8222 0x23e40668116827f))))) (q (q (q (q (w 0x4fa066c5cf05a6 0x218416d815510da 0x43c066825b04aa 0x173c22c88f90c9e) (w 0x184c14881110852 0x44412e803d025e 0x3362ca812f0c26 0x1164088c8f909a1)) (q (w 0x33432c84e30b9e 0x33606686590fb6 0x22e329886d0115 0x79c0b780cf05b1) (w 0x13a432c864d0522 0x33601e80cd09c6 0x33e2f482bb0b29 0x124a066c0cd0115))) (q (q (w 0x6cc47d82310216 0x33606780cc825f 0x22a067c1790271 0x22e06680250f9e) (w 0x1f3c01287d109a1 0x22c32a8039019b 0x51c06c413990da 0x4fe431802281b3)) (q (w 0x33609c894f0199 0x218c0b580fd05ad 0x4fc103864f0366 0x195401e80cd040e) (w 0x1ca066c1390116 0x3f624584c91022 0x173c13f80cd0221 0x1932066c86d019a)))) (q (q (q (w 0x44601284e5005a 0x195408880390cb1 0x22e06680250116 0x6a4066c46303ad) (w 0xe841d185108223 0xb640cf88608273 0xe42fb414385b6 0x54615f8046828f)) (q (w 0x201a0abc46109a1 0x5961a38349061e 0x920b8c6350eed 0x6c1f5419f8f16) (w 0x18520d0c5f50b46 0x138c34e41b991b6 0x138c2e5868683af 0x79e15d807a83b7))) (q (q (w 0x23c046803302b5 0xf4c1ed86ef00b2 0x3b42df884c8067 0x84c37d408d8016) (w 0x26406b408f841a 0x209412f8385013e 0x27e17982f1006a 0x14fa0adc87f02d1)) (q (w 0x24c27b416982aa 0x836074853e83df 0x1de2107c24f0ea5 0x34e06980d50632) (w 0x45a10ac4cd0595 0xaf408b421989b2 0x3160fe80c48467 0x8d62d084e90b2d)))))))) (q (q (q (q (q (q (q (w 0x94e2cb84250c7d 0x1ce43f2814b0a15 0x9b645086d28297 0xa0601286a709a1) (w 0x14aa141c4e50b49 0x5ac16b42a7850a 0x10e0018042855b 0xab203bc0770dd1)) (q (w 0x23ea0efc29103be 0x21d446888c30462 0xa4415b81df1096 0x77e353802b01f6) (w 0x1b540f5887500ed 0xd1c0e5891480ef 0xcb435d41eb8d1e 0x9cc0f583b90fd2))) (q (q (w 0x23ec0f489130462 0xab20f5c29101f6 0x77c03b81eb03c2 0x3ec14885ed056e) (w 0xaf42e286a70056 0xaec2f280f70bbe 0x1de03d82bb0bce 0x22ca03dc0af0c8d)) (q (w 0x76c34540af891a 0x77e1b4892883b7 0xf4c3bd85f904dd 0xf6442141eb85fa) (w 0xab610186fa84df 0xe4c25e806b100a 0x1ff2035c6370dde 0xce403588171236)))) (q (q (q (w 0x1254245848d014e 0x1ae43e58039092e 0x2024056406b90d2 0x1cc0cd88e7008a) (w 0x132403f87fd070e 0x80c23e842d098a 0x9ac3f940458866 0x1d14053884900e7)) (q (w 0x10cc23e80450672 0x132441986fb0406 0x1fe01c86371052 0x229c23e84490559) (w 0xf1c26684070862 0x4ec31b87cb0dde 0xf4c33283db0afe 0x2b635c80391292))) (q (q (w 0x95c18187b312a1 0x29c252865712a6 0x12341e986650072 0x1f2c37784310bea) (w 0x166a0cdc6370d72 0xf1c341819b073e 0x19941ed857f0276 0x1ae401c894907a6)) (q (w 0x1f2c03f40ad815a 0x1ac43486b9015a 0x1fe1a6833e80d7 0x23a2056c22d044d) (w 0x1334203419b82f2 0x10c4332847d0036 0x18dc1e386ef07a6 0x27c1288950845b))))) (q (q (q (q (w 0x13c15587a31156 0x6c2fa843308fa 0x122c17e80391292 0x8b426584470992) (w 0x1ac19886370a86 0x110435c87cb09b2 0x1f2c11688290996 0x1ff2027c8690d72)) (q (w 0x3f2128c2f306ca 0xccc12882fd010e 0x1bec219847d08f2 0x8b4414804f052e) (w 0x133400d80391292 0x1ae431b88690f96 0x13e26c806b0662 0x6c26c86af0be9))) (q (q (w 0x252405585f4810f 0x21c030853f042e 0x7b426c8331099a 0x29a043c06b009e) (w 0x85c1a3831f104a 0x1843e2853f06da 0x18dc3e5805d00de 0x13c26c83310d72)) (q (w 0x21e043856100d6 0x1f14053826f1049 0x2ae35c80390f96 0x13540d087090ca1) (w 0x13c0f684d90662 0x13e2fa808700d6 0x234192804d1029 0x13e02785a280d7)))) (q (q (q (w 0x22a043c0ef0a19 0x6c10c40fd8186 0xd9c1a4421981fa 0x1843e2853f060a) (w 0x1f2c10c805d00de 0x113a10cc2f30c6e 0xe22116c6bb0336 0xc26c83390fc2)) (q (w 0x16c2524251800a 0x23ac13d82910726 0xd3418a83b904e6 0xc141a486a10696) (w 0x6c12887c500f2 0xbcc0f586650186 0x89c3e5808b0c6e 0x864198822d124a))) (q (q (w 0x21a402782f109b2 0x1bea02dc0050d72 0x1e414b826b0332 0x16c3fe84cb077e) (w 0x864198822d124a 0x21a402782f109b2 0xbcc00283850d72 0x150a02dc5a30bea)) (q (w 0x1ffa10cc0dd0ade 0x1f2c02d86ef009e 0xe22128c6370d72 0x6c12888430432) (w 0x16c37780050006 0x17d431b86b90f96 0x3b4043405b90da 0x131c14b86fa810f)))))) (q (q (q (q (q (w 0x21d2076c495086e 0x136425283930222 0x20942b0411183e2 0x1a8c124824f0222) (w 0x21f44a9822d01da 0x16fc11286d90eae 0x18dc3e5880d011a 0x74c00d804f0d0e)) (q (w 0x21a404386b90bea 0x1ffa076c05b0a1a 0x9da088c6ef0642 0x1f52128c297036a) (w 0x21c2278925054a 0x3b408882f100b6 0x1f2c4348637009e 0x89c12841118d72))) (q (q (w 0x3b4005811102f2 0x21a402d80870d72 0x20e424c86b281db 0x203c0e981bb0ee6) (w 0x21c35c80ed0c3e 0x56a088c86900b6 0x6d41e088fb097a 0x9cc088800b009a)) (q (w 0x3b430f8291101e 0x16c043804f0d72 0x21c2dc404d90d2 0x1364026833100b6) (w 0x20c05140ed90d2 0x13543e2849712a6 0xf0418e804f0d0e 0x21a402d808710da)))) (q (q (q (w 0x199406389508107 0x1b6417e81eb013e 0x18dc3e585f50106 0x1bec43683830702) (w 0x29413982970856 0x21c076850d077e 0x20e43486b900b6 0x20c3db84db0989)) (q (w 0x832041c04f0d72 0xb8c3e284f100ea 0x13c34384cd076e 0x136402683310036) (w 0xf4c33283c700b6 0x2182051c0830d72 0x211401989250402 0x14fc03a81fb045a))) (q (q (w 0x13341fe80e9069a 0x13c34386370f96 0x136402683310036 0xf4c33283d9078e) (w 0x28c42680830d72 0x21a402d808701da 0x203c09782728107 0xcc404180a38522)) (q (w 0x136402d8087009a 0x13c43487cb0d72 0x13e4218444809b 0x10243198645014e) (w 0x93c287405b87a6 0x252413d84d9099a 0x21a414c857b0522 0x13425685f10d72))))) (q (q (q (q (w 0x25ac02c893a8107 0x191442182010062 0x1f7c1e3834d0a76 0x1a041fd83ff0aca) (w 0xa5414b846b099a 0x252414c857b0276 0x12b4041855d0522 0x16635c8869009a)) (q (w 0x11e419c84bf0089 0x10cc10180ab112e 0x11ac31987cb00b2 0x15744348295052e) (w 0x1ae402684ad0106 0x23410c8814808b 0x2ac19c886d00e2 0x4ec14b85f10c66))) (q (q (w 0xa444a482990af6 0x157402288690d72 0x16602684ad0106 0xcc402c85dd0d01) (w 0x1364266813b008a 0x15ec148894904f6 0x12b435c88690532 0x18c3834045809a)) (q (w 0x16c06183390606 0x46c1a6854310da 0x1034204853b12a6 0x19841e983b10266) (w 0x1f2c26a84d9008a 0x21a435c82910c66 0x12b4041855d0be2 0xfac4364045809a)))) (q (q (q (w 0x16602684ad0be2 0xe4c400809f077d 0x97c05384a5089e 0x664367826b0db2) (w 0xa4431987cb0c8a 0x1ae414a829708d6 0x13425680830aba 0x16e4348045073e)) (q (w 0xe1429280990f49 0x122c03983bf0b72 0x8040d384a50726 0x4e2018c25f0062) (w 0xbdc193838503de 0x1bbc3ff834f0202 0xc421984370d02 0x1f2c26a886d0606))) (q (q (w 0x18cc31885bb0cda 0x1ae414a829708d6 0x1141cf80830aba 0x14ec034806d10d2) (w 0x16402e805b00c6 0xc64a9804d095a 0x18c322847f009d 0xf4c20481330a76)) (q (w 0x1f2c02c80310cc2 0x20c2ae86b90c66 0x1141cf804d095a 0x4cc29d40318a86) (w 0x18cc09d81370cc2 0xb842a1404f8af6 0x18cc26681330a76 0x13c018833104f6))))))) (q (q (q (q (q (q (w 0xa444a480830aba 0x13425688690532 0x16626c86b90f96 0x16e05a871511ad) (w 0xf5c245827d0ffd 0x352031c2f305ee 0x1a612f87a502ba 0x9bc2a183f50f89)) (q (w 0x2dc26c833105fa 0x1c4031805b00d2 0x2524027803100b2 0x20c2ae8045073e) (w 0xa6414a829708d6 0x13425686330522 0x1b635c87cb10d2 0xc8c1b380db0161))) (q (q (w 0x205c3fe875702ba 0xd425280950726 0x1b41788437013e 0x1c4031805b00d2) (w 0xc4319805904be 0x1574022839f009e 0xa5414b846b0106 0x21a414c82911292)) (q (w 0x1ae43e5804d095a 0x10341c888a88063 0x17c42b7886c808b 0x15ec090804f81ba) (w 0x150c02684ad01d6 0xc1c4805990d2 0x8b444a4003800a 0x18e3b3805b84e6)))) (q (q (q (w 0x136402e87eb0a85 0x15ec1e986610276 0x13425686b907b6 0x14001886d00c6) (w 0xc402c85f110d2 0x18cc3e586ef07b2 0xe02684ad0d72 0x19c0b681bf0fed)) (q (w 0x254c0f881870e32 0x209400c85430d02 0x93c126824b0aba 0x18c42dd866d09aa) (w 0xc402c82bf0be2 0x1ae431987cb07b2 0x21a44b5851d0126 0xcc402684ad0006))) (q (q (w 0x4ec10a400589b2 0xf6c2bd83d30cc2 0x136402684ad0d72 0x1a0422480ba80c7) (w 0x18c0f681f10066 0x30c2cc853b06ce 0x17c431987cb0a86 0xc402c87f1057e)) (q (w 0x25ac43686b907b2 0xcc402684ad10d2 0x1572002c00509b2 0x1da4124824f0fde) (w 0x25c112832b08d6 0x1e442428273043a 0x25ac28e8543000a 0x17c4018886910da))))) (q (q (q (q (w 0x18cc3e586ef00b2 0xc02684ad0d72 0x924069855c800b 0x87404b8769041e) (w 0x1e44139854302ba 0x18cc43487cb00ea 0xf4c1ec82bf0062 0x13425686b907b6)) (q (w 0x201442b86808067 0x6a43b981bb038e 0x1bbc01884d504ea 0x17435c86330f96) (w 0x25ac28e80330662 0xc002886d10d2 0x13425685f100b2 0x23cc28e400589b2))) (q (q (w 0x234019c5b904e6 0xc402c8003000a 0x18e434804d095a 0x18c28e806b0fa9) (w 0xf6400180050066 0x13425688690d72 0x2b2001c0590062 0xc1df8273014a)) (q (w 0xc443486b900b2 0x9cc08e83be8007 0x3bc08581ba800b 0x20ac0e38751000a) (w 0x136c11640058fd2 0x8c411b83c30df2 0x1fa43b7800502f2 0x186c01887cb0d72)))) (q (q (q (w 0x21a402684ad0006 0x150c091804e800b 0xf4c33083db0af6 0x13425686b9000a) (w 0x89401c805a8067 0x186c018803304e6 0x141ec88690006 0x13e02684ad0d72)) (q (w 0x1d441c684350191 0x9241204059845a 0x6ec3b981871072 0x20c405189530662) (w 0x2c1a9832500b2 0x1364139821d044e 0x18cc37783d90be2 0x20ac35c800507ae))) (q (q (w 0x186c018804f0f96 0x21a402684ad0006 0x10743a840038066 0x163408f852c800b) (w 0x241a018c4d70ada 0xb7c01240338e5a 0x13e01c80a6809b 0x92016c02d0049)) (q (w 0xae40664059865e 0x18e004850280b7 0x136a033c0f70229 0x106c2284069866a) (w 0x1b6379891480d7 0x44a039c2bd03b1 0xaf414240838576 0x2360bf810c810f)))))) (q (q (q (q (q (w 0x6c2049c16f0049 0xcc3a4409982c6 0x18e00780628067 0x1d5204fc06100e5) (w 0x15f2051c2910de6 0x2372053c58109c6 0x208a055c3ff0d4a 0xc26840ad82aa)) (q (w 0x1dac07f86e28163 0x24cc2ab40b581e2 0x51437540b7826a 0x1ce0f98072818f) (w 0x312064c2830b2d 0x227c1e240c58406 0x16a425740cd8782 0xda442340d3827a))) (q (q (w 0x6040c382f481ab 0xd601a809481b7 0x98c01f81c10131 0xddc0a5403f8e96) (w 0x11b403e409587c6 0x1ea401a86d680fb 0xf940ba817704b2 0x10e201ac3e107ba)) (q (w 0x29a04cc31508ea 0x1d1417c40e9805a 0x1fc20540eb85fa 0x14b406c809a80ff) (w 0x36204dc6170c1e 0x4ac28f852f0a6e 0x168204dc09b024e 0x226206cc53d00c2)))) (q (q (q (w 0x197a076c02509ca 0x17c27740ef8a8a 0x3c607b81170226 0x17d207bc1db09a1) (w 0xdfc32b40ff83ce 0x406332804d07f6 0x1a0a086c0ff09a1 0x432088c5db08be)) (q (w 0x44608881138006 0x21a08ac3df0cf9 0x4542fa41218172 0x2c208ac1f300c2) (w 0x195a093c0ff009a 0x4ae2fa80ff0fd6 0x4aa097c0ff022d 0x168c29f80610236))) (q (q (w 0x1d4c2b0412b8bb6 0x1fec16e824901a2 0x17d408a8687011e 0x8742ed853f0256) (w 0x152047c2250b46 0x1560a7825d11c2 0x3fc3c188e100a5 0x14e2fa85610172)) (q (w 0x5541df83c70201 0x23c02a80530236 0x27411280a5012e 0x14e2d1821d0142) (w 0x18429f82170a45 0x46c05c80ff022e 0x176c2d182d905ae 0x89c11588130bea))))) (q (q (q (q (w 0x5a4332405580a6 0x15408b804d00c2 0x2e416c811b0006 0x168c2fa85db01fe) (w 0x14c113822b1026 0x23e00d812e80ab 0x23c061827f09a1 0x18402685f501fe)) (q (w 0x53c00185a30a7e 0x15841f3866505b2 0x8ac40985db00aa 0x20da029c053044e) (w 0x1e3406882d91202 0x68432b4055829e 0x15429f85a300c2 0x116408940558bb6))) (q (q (w 0x10343ce877a811f 0x176c0478686813b 0x2864868142811f 0x5542d181210a7d) (w 0x1a2c42582910142 0x23c02684e30cca 0x158402985f50ce6 0x6c2ed868700aa)) (q (w 0x1994136868a811f 0x18dc339804d09c6 0x4060aa866481a3 0x19941fe834d0795) (w 0x4ae03086ae822b 0x17d407f87810b45 0x176c02a801b0ac2 0xf2408a412f8c92)))) (q (q (q (w 0x1542b086650042 0x1bdc34587d70afe 0x14c13988370426 0x3543974021811e) (w 0x14c13c8021025e 0x1bc42d14021811e 0x1f5c2bf802101ba 0x158402985f501fe)) (q (w 0x172c332402180aa 0x860478021009a 0x1342ed80ff0aa5 0x19c2bf40538006) (w 0x1314034877a80ab 0x19cc1e98045081a 0xc23280f70c6e 0x3fc2ed80530cca))) (q (q (w 0xf442608776808b 0x1542d14069817e 0x1140aa814d059a 0xce402986650036) (w 0x116010860b0bb6 0x17d42ed80ff0255 0x34200dc5a30036 0x1a1c268804d0202)) (q (w 0x1a0c22f800301fe 0x23f414d81a480a7 0x224402983f90922 0x17d4210857f0292) (w 0x176c00d853f0b46 0x11432480210c16 0x19943e381da8037 0x6c2b08111009a))))))))) (q (q (q (q (q (q (q (q (w 0x11432486370ce6 0x6c01281108037 0x1340ed86648037 0x19a022c10d0043) (w 0x594208404d80ba 0x5cc0ce888680a7 0x23e0d9819a80ab 0x113c35d81730045)) (q (w 0x3460a286dc817f 0x11f40f488650691 0x3de495812681ab 0x542010c02109a1) (w 0xa74036410181fe 0x1a1c37d85d70d16 0x187c10381ff03f2 0x18dc0f681cb0202))) (q (q (w 0xd3434180030036 0x4060c5801a80db 0x168c2b087850c15 0x44c0ed81010afe) (w 0x54c2d185610172 0x1b407b8665029a 0x1bb448486fa8203 0x404010801b0aa2)) (q (w 0x11c036800301fe 0x44a00dc00301fe 0x1b607b86650b96 0x102436b81d70d15) (w 0x199407f86370ce6 0x6c001867d01ee 0x82080c06d0d0e 0x3fc31b86730dae)))) (q (q (q (w 0x8600180f70cca 0x6da022c0030089 0x554022877b04de 0x40403686370ce6) (w 0x199400d8021081e 0xc07f804701ee 0x19943cf81da8037 0xd8c0db402181ee)) (q (w 0x6c010837506ee 0x24ac07b86650226 0xe42af401b8bea 0x86272856309d2) (w 0x1234103829111f5 0x23c0c581ff0146 0x17cc27485ea808b 0x1a442688243008f))) (q (q (w 0x1f0437b821d0006 0x97401c810f008a 0x66c0e182d70492 0x842ab406d8522) (w 0x23e27488b88043 0x3de3e082530661 0x3dc268808f008d 0x1a4404587c1021e)) (q (w 0x46c00180450072 0x5e412e86f30286 0x37414881c305ae 0x165a07bc19b00da) (w 0x1344023808f0106 0xce403b808b021e 0x1a4403680dd01ee 0x46c00180450072))))) (q (q (q (q (w 0x5e412e86f30286 0xa440cd81c305ae 0x66c0e387e907a6 0x8441e9892080db) (w 0x50c03680a3123e 0x123414886f31056 0xe4148806d11f6 0x20e0e8887e80ef)) (q (w 0x1b414880450785 0x1dbc414882b0106 0x1b4022829100ee 0x157c05e85f280ef) (w 0x86c40d882a8107 0x159c16c814f123a 0x1dc022829100da 0x1c440740778072))) (q (q (w 0x116022806d00ee 0xe446084e91119 0x1adc2bd406d8a92 0x45c06e80e30236) (w 0x1c633786330232 0x18432284270a75 0x1de337863300de 0x1982047c4e901d9)) (q (w 0x3b6340808f005a 0x15ec2cf807700cd 0x114303811b029a 0x198407684e30d0a) (w 0x1c2033c025011e 0x17c426980770172 0x138c34280450c0e 0x94047866101da)))) (q (q (q (w 0x1fe2038c55d0b3e 0xec4099840d006a 0x1a14033807104ba 0x1984076846709c6) (w 0x94319866f011e 0x1394476403583a6 0x74c012806d0c02 0x16aa033c035035a)) (q (w 0xf4c04e840d050e 0x180c01c826d10ce 0xd40d680250bf6 0xa4421482d880db) (w 0x1b60d4802500da 0x5c2038c9030049 0x1dda03bc3ad09c6 0xc1c0bb80770c76))) (q (q (w 0x1b41d6819f005a 0x1de012890f093e 0x1f7405e87430db5 0x9426987fb087e) (w 0x138c31d408f8762 0x103c1ae883f079e 0x3b61d383ad00f6 0x20c07bc73d04e1)) (q (w 0x3fe12484d30be6 0x17dc2b180bd01ed 0xc1c14680ff09c6 0x9241d8825b011e) (w 0x94045807109a6 0x1692047c1a900da 0x150405e8131084a 0x3fe27185f70ac6)))))) (q (q (q (q (q (w 0x157c29e81310065 0x5dc10880ed01fe 0x940458307014e 0x1fb425b40338762) (w 0x106421f86db0076 0xe7c1d880330bfe 0x1b4045807700e2 0xa3c16e819f0352)) (q (w 0xce012808f05b2 0x1b6a01dc5ff0049 0x9412a87dd0d2a 0x129404c841080e3) (w 0x9416c82dd0726 0x1b6c032807f00ef 0xb64056828b0d56 0x172c01287fb00e2))) (q (q (w 0x19448784b680cb 0x943fd80350076 0xee04580330d7a 0x1dc1c981a30949) (w 0xcf402c82dd05b2 0x138c29e4065804a 0x87c0d740718a82 0x90c0c181850446)) (q (w 0x17ca03fc4d3048a 0x1032047c5f709c6 0xcc01d81a900ca 0x1a4304403380da) (w 0x17ec30188ed09c6 0xd40d6806d0066 0x13fc27285c28067 0xe42ff890f0077)))) (q (q (q (w 0x20aa032c0250ff6 0x1943338291019e 0x6a4012803300ce 0x9402286668067) (w 0x1a6022802480cb 0x1b631d84e30c69 0x157c2d080d90d5d 0x158a056c4d309c6)) (q (w 0x134c05685a50256 0xa12056c071011e 0x138c2d040d989a6 0x1a405640ed8b4a) (w 0x1940aa81530236 0x162a07fc033004a 0x5542a6852b0256 0x3fc26f806702a6))) (q (q (w 0xd40d6802509a6 0xa9a07fc0330236 0x94269806702aa 0xcc08d8035035a) (w 0x197c272867e80cf 0x18e427286288203 0x4360128039005a 0x44633a84e50cb5)) (q (w 0xc2c28a822909f9 0x12e420a8247032e 0x6c03f867f030e 0x6ac0b184d3099e) (w 0xb40888467006a 0xd601280ff0072 0x1fe019811b01b1 0x942698403101d))))) (q (q (q (q (w 0x139429a40d98236 0xb5c01a82170223 0x3fc08680250516 0xec10986e6806b) (w 0x3640128417006a 0xcc07f806700fe 0xb3c07b40358352 0x9426980350492)) (q (w 0xce01981a900ce 0xea01ac1110a81 0xb401940678516 0x13940a3403381fe) (w 0x1fe012802d0bd6 0x3fc03f80fd0065 0x1fe01680fe8067 0x19e012828d00cd))) (q (q (w 0xcc07f80390191 0x92019c07f004a 0x13942fb40218042 0x138c2b1407f8bd6) (w 0x19fc271867a81b3 0x2ec0e6803a81ef 0x1c2c01a82170e66 0x94064806f00c2)) (q (w 0x1804272860c806b 0x3fe217801a8177 0x20aa086c4cd085d 0x59c23c80bb000a) (w 0x6c1248255093a 0x1fc012886305ae 0x160427285748223 0x4440f6805a8227)))) (q (q (q (w 0x44a088c07f0066 0xa2c14d80bb04ce 0x444012827b099a 0x32601980c90202) (w 0x444064803503b9 0x133c03f8101030e 0xd6016803309a6 0xd2064c0b90a99)) (q (w 0x146a01ac0250072 0x1cc2944101899e 0xd401984cf0be6 0x1824274860080e7) (w 0x15f427485748223 0x162c38680c88227 0x1a02064c0250bbe 0xc1a08ac68509c6))) (q (q (w 0xa3414580590f72 0x45e333802502aa 0x23c04180bd01b1 0x144c27484fe8107) (w 0x1c403080ec817b 0x197c274867a80c3 0xd40f6803300b6 0xcc02d803681b3)) (q (w 0x134c26781d903da 0x1b6a01bc1ed0066 0x84416c825500b6 0x36401b81550416) (w 0xde019802503da 0xcc2ce80f500b5 0x38c13440d9806a 0x7cc02d40f5899a))))))) (q (q (q (q (q (q (w 0x3d42be85790a42 0xd4019822101b2 0xdc16d814d02aa 0x32404340f5804a) (w 0x46c07a852b0b16 0x9401b82db02aa 0x21e01280450036 0x44404583f30035)) (q (w 0x974043802100d2 0x9401b82d70492 0x1ab404e4037806a 0x1ca034c15510ce) (w 0x222039c1d30f2e 0x1a429485f30066 0x17b42f28035008e 0xdc2c48037004a))) (q (q (w 0x1a40398588806f 0xd42f685e5008e 0x21e06c8073804a 0x1cc13d80330219) (w 0x27a044c0370036 0xcc267852b1126 0x9401b8291006a 0x442043c0870112)) (q (w 0xd401984cd01fe 0x9401b829104f6 0x11a4080403780e6 0x18bc02dc18700b6) (w 0xd401986350c66 0x19c402d866a8113 0xcc04480690cde 0x21c0398025006a)))) (q (q (q (w 0x1c1201bc01b006e 0x2b2029c36b00a6 0x9408d815302aa 0x16e01a80370cce) (w 0x1a2445b82b50c11 0x158c210860c80d3 0xa34053806909c6 0x209c16d8307053e)) (q (w 0x23c01285511212 0x16c01a8037022a 0x1bc029807a80d3 0x1a4c038855900ba) (w 0xcc01284d3099e 0xd401b81150cce 0xce03481ed00b6 0x82c08b805905b1))) (q (q (w 0x3f41194053804a 0x14c0388061023e 0x19dc019860d00a7 0x16c01a8037011e) (w 0x14c304406180d2 0x18427186710066 0x16c01a8037011e 0x494090403380d2)) (q (w 0x97407987f880a7 0x14c2af80618762 0x23c0e980250102 0x16c01a80370cce) (w 0x1bc04a807080df 0x16c333806d0ce2 0xdc01a8033014e 0x1643be830680db))))) (q (q (q (q (w 0x1be01288df0416 0x1c402980610ac5 0x29c03684e300de 0x74c01280690066) (w 0xd401b8667011e 0xd401b80ed00b6 0x5dc0bd83068067 0x138c306403582fa)) (q (w 0xb0c01a40378c12 0x92029c41f083a 0x95401d405b8aee 0x2fa01dc02504b6) (w 0x131c47d8395089a 0x134c01983310932 0x2082030c0250072 0x10fc3ee85190842))) (q (q (w 0x251403085830146 0x1c3401c810b015e 0x9426980330662 0x44439f801a80d3) (w 0x97401080b900ca 0x2bc05e85830492 0xcc40858069008e 0x9401c84d30066)) (q (w 0xcc403085828043 0x18601284d30066 0xe408580cf1189 0x134c01983310042) (w 0x43a010c061004a 0x22c06182350122 0xf4c0254061804a 0x105424184891252)))) (q (q (q (w 0x11ac16884cd122e 0x81c0ff80bd0036 0xa8426980330662 0x8840128021053a) (w 0xe4029404b8036 0x8414e82a11196 0x9426980330662 0x60415940538096)) (q (w 0xcc19884c510f6 0x94010829109a6 0x19600d82210096 0x2d440b885b0651) (w 0x19424584970812 0xa4402a83cd00c2 0x96c0bb80390042 0xcc402580531212))) (q (q (w 0x12e01284d30066 0x14e01082c90035 0x44c02980e30469 0x84151804b0072) (w 0xe4023404b804a 0x16142a54047804a 0x11c08185890116 0x12c3ee856b03fe)) (q (w 0xa8426980330662 0x94010829d0546 0x1741578198808f 0x46c34b83eb0bfa) (w 0x162c1da81550a56 0xcc40ff890902a6 0xa8441084d30066 0x177c01c8111053a)))))) (q (q (q (q (q (w 0x940108291008e 0x81c07640218116 0x12e03b840c808f 0x134c01980470661) (w 0x3b2023c021004a 0xcc4023813f0042 0x11e01084d30066 0xcc41038021027d)) (q (w 0x14e01284d30066 0x29c02ac421006d 0x16437e86eb051a 0xcc416e82db104e) (w 0x11c01284d30066 0x1760108053011e 0xcc198825b0045 0xaa2030c02509a6))) (q (q (w 0x5d40b980658126 0xcc403082d70046 0x1740a684d30066 0x840298667004a) (w 0x3a43c2803680bb 0xcc198814d0126 0x9402385c709a6 0x14c33383b10dfa)) (q (w 0x21ac01b40618042 0x23c03082d90516 0x7fc0fc830700b2 0x134c019833100ba) (w 0x14c33383b10b8e 0x18601280470042 0xc1c02c82890ccd 0x7fc029802103f2)))) (q (q (q (w 0xcc198802500ba 0x13401b406989a6 0xc1c047828b01b6 0x1a4053811f03f2) (w 0x3dc023820500e2 0x7fc010801b00c2 0xcc198802500ba 0x152026c05309a6)) (q (w 0x1bf402682d90126 0x16404786670762 0x17403480a703f2 0x134c0198331004a) (w 0x136023802100a6 0xdc06187850df9 0x8ec3d5808b0e1a 0x23c3338047094a))) (q (q (w 0x7fc0fc830700b2 0xcc198802500ba 0x14c03480a709a6 0x29a030c04d0042) (w 0xed437e80690f0a 0x84029808f008e 0x1a60498036808f 0x199c38682d9008e)) (q (w 0x17401081f900b2 0x134c0198331004a 0x1dc209404780a6 0x18404c804705a2) (w 0x7fc0fc8059009a 0xcc4029866700ba 0x8401284d30066 0x23c02d8054808f))))) (q (q (q (q (w 0x1bf407680650042 0xb440a9814d01d2 0x9426980330662 0x11c0e280590cce) (w 0x7fc025404d8042 0x71402c804d05ba 0x9426980330662 0x12e0108667008e)) (q (w 0x3a437e878500d1 0x28407683b5029a 0x12c3868047006a 0x134c01983310cce) (w 0x12e010808f004a 0x81c010886300cd 0x134c0198331004a 0x43405d404d805a))) (q (q (w 0x6a413d801b009a 0xb4010807f008e 0x127423c40538096 0x42c12a800500ab) (w 0x12c10380530df2 0x134c0198331004a 0x128c37c4005808e 0xcc401281c5038e)) (q (w 0x1402384d30066 0x29c2c280368097 0xcc416e814d0126 0x9404584d30066) (w 0x1433383b10dfa 0x14e01080ed0042 0x9ec026842f0175 0xb401d807f05ae)))) (q (q (q (w 0x8401284cd0096 0xb600d80470352 0x534076882d014d 0x6cc0a180370236) (w 0x14c02c8255038a 0x199c04780350116 0x134c0198331005a 0xb60238021004a)) (q (w 0x534053878501d9 0x22c1d880830dfa 0xb410380050cce 0x9426980330662) (w 0x1614076403b8042 0xec16c829b014e 0x11c0ff8493006e 0x22c01a81f900b2))) (q (q (w 0x1433383b10dfa 0xcc198802d040e 0x16010802509a6 0x1414580930141) (w 0x7e433380350926 0x11c016820703fe 0x9401983310042 0x86268800589a6)) (q (w 0x46c0dc86eb016d 0x884125803e804b 0x14165402d832a 0xd600283fe8067) (w 0xff201bc00507f5 0x141b8403b800a 0x11e0028156807f 0x2c2025c0050155)))))))) (q (q (q (q (q (q (w 0xbc32f4005800a 0x137422f8330805f 0x15ec091859e809b 0xac02286a680a7) (w 0x95449f81588057 0xac4674059921e 0x16e22d85f08057 0x18cc03184ad0041)) (q (w 0xe4140405d8026 0x119402740618006 0x11dc0fe868d0082 0x1bbc2188061100a) (w 0x1a9c224817b00ba 0x13a020c01b0072 0x24f423c83390942 0x20cc0e480030042))) (q (q (w 0x1a9c22480410996 0x6cc01140418072 0x253432f405d82e6 0x18615f811b03be) (w 0x11f2031c4471199 0x197c01a834d0936 0x18bc33580630ef6 0x13c1cf893d00c2)) (q (w 0x17ba01ac67908ba 0x1aa401c8619049e 0x24f403084dd0066 0xe430c803503da) (w 0x1d1417740338d52 0xcc2ad83ab104a 0x24f4317866b009e 0xce33c845d0d52)))) (q (q (q (w 0x5201ac0d30281 0x89a00ac5b5025a 0x9cc083822f012e 0x18e08e884c80c3) (w 0x1b6c032c45b0041 0x12b40bd817d02ee 0x2322033c66f0036 0x19c0bd817702fa)) (q (w 0x5600a850080cf 0x1a603380c71195 0x42036c06705f9 0x19c006401180ce) (w 0x1e0338006801b 0x2092037c0670f41 0x19c41a407180ce 0x1de033830c80e7))) (q (q (w 0x232a03dc0670e89 0x19c042407f80ce 0x20e03384928103 0x5aa042c0670119) (w 0x19c430408780ce 0x1f6033807c8113 0x312046c06701d5 0x19432f406780ce)) (q (w 0x1962f581e70cc2 0x12047c0390952 0x198c22985eb03ce 0xb62047c661011e) (w 0x164407d80b30d96 0x2bc29385a48123 0x42c37c88c50b42 0x9742de80b30122))))) (q (q (q (q (w 0x2352048c5970b16 0x42c10286ff00b2 0x8f42d240598166 0x2bc0f685a10d32) (w 0x1b2c46282d70df2 0x42c2cb859101f6 0x162c04880590166 0x163c06181f680b3)) (q (w 0x16a403440918c4a 0x178a034c20701a2 0xac02340918122 0x860158020808f) (w 0x80c23e4093927a 0x25e3548020812b 0x90204cc4550311 0xac123409d8056))) (q (q (w 0x28604884f4813f 0xcc2000c0910001 0x24407040a38056 0x2ae04884ee814f) (w 0x12a056c0910271 0xac002404b8056 0xae04880f0800b 0xc2048c45b0041)) (q (w 0x82018c1410136 0x2be051809b8a8e 0x2e191800b0199 0x1be03d82ef00dd) (w 0x12005c0430015 0x60404e40438a06 0x6a416b81e50492 0x884132826904f6)))) (q (q (q (w 0x14e0298660813b 0x1e003800d0029 0x11aa006c2090145 0x157444885a90ba2) (w 0x14c09681290a76 0xfdc27083f70b3e 0x167c329856f002b 0xe422740538be2)) (q (w 0x42426581cf066e 0x38c2bd81450546 0x181c2cf805301ba 0xf6c1f7857a8163) (w 0x167c32980c30162 0x181a058c5f10c0e 0x194c2cf85f10976 0x1a428380988167))) (q (q (w 0x75400b80a30002 0x39c010809f0326 0x30c00a856f01ca 0x1c8c2bd80030ca6) (w 0x181c11085bb0b3e 0x2cc05886850be2 0x17c4329801507d6 0x231c34040018b3e)) (q (w 0x3e204cc35506ae 0x240427c853b00a2 0x9ec145846b0322 0x87c37a82730152) (w 0x17c433685bb043a 0xc042bd84fb0196 0xfac00b809e80a3 0x37c05380510186)))))) (w 0x16ec1d083010af6 0x194c2cf85f1002a 0x97402980dd0002 0xbc015006e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7121280966102935748705),(1,123),(2,110),(3,67706487500997273905659937),(5,1695883),(6,132503030603822),(8,98967590600851),(10,7114334241),(11,123619786187922257021247580),(12,1139543211373093056),(13,114),(16,999534),(17,96768768688296),(18,67706303038051334840655903),(21,117570212826463366564462609),(22,166076904860040403977992385416869901115438),(23,15033294944),(24,1085473072976502815),(25,16979452006),(26,123157450194977),(27,53332488683552),(28,16980517057),(29,53332488618016),(30,1523798),(31,63229100089403),(32,16980517037),(33,9799024774),(34,16980123835),(35,8188125263),(36,139104395558942),(37,76167934995419679899123744),(38,11677851755),(39,139104395919438),(41,7114334234),(42,132506990354608),(44,1008912431147597854),(45,7449927734),(46,102816149790893),(48,8117414171977224265882),(49,927840491298570378),(50,15033385056),(51,1085466478256726191),(52,1085473624813707417),(53,1135039612819579088),(54,116561924391106),(55,1135039611477287106),(56,119310703411353),(57,114912522731674),(59,932356186560479374),(61,1085484072456282306),(62,8892344067807264702658),(63,810744701695393960),(64,7121294495597609738408),(65,98967590625448),(66,810744151738220686),(67,869296444720668844),(68,98967926169768),(69,86),(70,8892285520462151696560),(71,15033966688),(72,8188158055),(73,1687674),(74,1085495067505189033),(75,1966202),(76,58337459887334006408749133),(77,999471),(78,477898054357129757973509759002),(79,30239925518358),(80,1823976541990764550),(81,1425454),(85,14351832620417824284678),(86,15052993577442018517068),(87,1425530),(106,8892267506061763010702),(119,1008889886260535383),(125,873804443132747949),(135,1245207),(160,123158188392481),(196,10847144907794660253702),(198,128104917229738),(199,11275657350),(204,96218677321870),(222,102266125508746),(311,16980238541),(373,909342),(375,13960339661),(381,12483256435),(392,15637995654),(428,1008889886528970839),(501,391843406298734606),(543,810742502202212376),(555,563003285104230429),(566,132506252419279),(575,1139543211977146575),(595,16912957563),(633,14315123789751604543522),(675,909359),(680,106115020226720),(690,508960090112655377),(695,391843406298734618),(732,102816082509963),(736,562985691509030944),(746,563003285641371677),(852,1966191),(876,139102114128026),(892,1085473625686343855),(903,1085495068646301872),(910,123156980162656),(911,517972787932512298),(916,138554371571884),(917,102816753819802),(927,517946396499173398),(947,1085481323139809415),(948,391843957598208031),(954,102816485294234),(973,4611978784842115702810),(1001,562985691509096480),(1034,102815746965650),(1060,14564368538),(1070,12483158074),(1073,138554639777961),(1084,10469892124),(1105,14564253830),(1106,12483256350),(1157,123155503726681),(1164,102266997956777),(1174,8892267494516890919078),(1175,16912449647),(1182,1687663),(1185,123157785567328),(1189,12885811264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xea01bc015006d 0x97401b80ad0132 0x194c00a866d002e 0x5141478060802f) (w 0x5c1e383c90af6 0x114342805301ba 0x242a000c01b0002 0x19e2000c00107ee)) (q (w 0xc0058645008e 0x1a042b2853a802f 0xde00a8207040a 0x3ec040808705ad) (w 0x71c02a86f88077 0xec01181bd038a 0x14354803910c6 0x5c0008633006e))) (q (q (w 0x28c001809a8003 0x5e33080018002 0xde0c480a10a11 0x172016c2c10059) (w 0x44003403b83fa 0x1160e2807e800f 0x11e2f780910be1 0x12028c05b0bdd)) (q (w 0x58401b40538d52 0x44a140378326 0x39401b809e8003 0x1a01bc2210e7e) (w 0x7fc10281f9006a 0x1c72003c11b05ba 0x200ac04d002a 0xd604b80018962)))) (q (q (q (w 0x96c12a8025087d 0x9600382bf04ba 0x39c0e9805f006d 0x156c01e83eb0172) (w 0x116c43c853900d2 0xd400b80e30042 0x11c01a8207013a 0x1d406a40378036)) (q (w 0xdc049803d86da 0x8201bc035040e 0x5e00b8037009a 0x154448c80450045) (w 0x46c103800705b6 0x1c00a8020800f 0x60008017006a 0xc000885d0041))) (q (q (w 0x3540f1818c8003 0xda4103892d0e1e 0xc02980af0002 0x1e49e80048003) (w 0x5645280018002 0x400a82eb0041 0x1024218806a8003 0x561b4846d00fa)) (q (w 0x28a00bc0790145 0x80c051402383d2 0xde10380a2806b 0x28a022c1e10145) (w 0x16e405140478332 0x1560c680a2809b 0x28a02dc0850145 0xec051405d80ce))))) (q (q (q (q (w 0x16602c80a28077 0x28a02fc0950145 0x94051403d807a 0x36006803c804b) (w 0x25a016c02d0b81 0x22a01ec01b05f6 0x6c42e82210ed2 0x10601e80410092)) (q (w 0x93c2ae826f00e1 0x116c02786330082 0x252c019893d08c2 0xce002803d0002) (w 0x252c01987d3125d 0xb2020c85d0002 0x13ca016c5470cda 0x7d42e0402b8056))) (q (q (w 0xae11f802a8093 0x27c06080ab0f35 0x14e402484f30056 0xb422d85b70cd2) (w 0xbac126824b0442 0x217449e800d0082 0x14497894b0a8e 0xcc253803d0002)) (q (w 0xac01882ea8057 0x142a3893d001a 0x600d803d0002 0x17bc2f8803f0bbd) (w 0x21e2000c01b0002 0x2015c92f08ae 0x4a4012402d84c2 0x9e40268062804b)))) (q (q (q (w 0x2018c0010eea 0x9cc00040338526 0xfe13c8000807b 0x2020c72b0001) (w 0x1dd40004049902a 0x601d8000809b 0x16a016c02d00b1 0x94047403b808e)) (q (w 0xbbc0364025805a 0x5e00b807b0ece 0x17a016c00300c9 0xec1e280550682) (w 0xfc052805d0022 0x40248031009a 0x11445183488023 0x2124046801700f6))) (q (q (w 0x5e01c86d90032 0xcc002802b005d 0x12c04f80508033 0x8bc01680d7021e) (w 0x7400c803d043a 0x8c0c0818f004e 0xd34039849d0682 0x218c23d84790106)) (q (w 0x6600880030002 0x17541ac871f01dd 0x764a58879125e 0x8e406b8005005e) (w 0x7401040058066 0xb406b815f020a 0x7c002803d045e 0x11d41a483110052)))))) (q (q (q (w 0x104247831d094a 0xd4022808900ee 0x1ca402b8019006e 0x1bc17982f71092) (w 0x400881a9002e 0x2c00d80030116 0x142000c053001a 0x22c01082eb0ade)) (q (w 0x600080dd0006 0x3400080250281 0x11fa000c00700a6 0xc049801508da) (w 0xc04d800100a6 0x2001c0090003 0x4c0004005801e 0x280030086))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h79 h95 h109 h111 h117 h123 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1214,Z2472,Z4056⟩,⟨Z353,Z1503,(R (R Z2933 u59 59) u185 185),(R Z4158 u117 117)⟩,⟨Z714,Z1751,Z3491,Z714⟩,⟨Z917,Z2064,Z3960,Z917⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2607,Z4078⟩,⟨(R u65 Z449 65),Z1541,(R u124 Z3111 124),(R u65 Z449 65)⟩,⟨Z780,(R u109 Z1887 109),Z3896,Z780⟩,⟨(R u82 Z1008 82),Z2224,(R Z3977 u79 79),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u59 59) u155 155),(R Z2726 u181 181),Z4107⟩,⟨Z529,Z1617,Z3222,Z529⟩,⟨Z797,Z1988,Z3917,Z797⟩,⟨(R u18 Z1077 18),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4012 u121 121),(R u18 Z1077 18)⟩⟩,⟨⟨Z308,Z1447,(R u63 Z2823 63),(R Z4136 u117 117)⟩,⟨Z620,(R u34 (R u1 Z1668 1) 34),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z620⟩,⟨(R u18 (R u1 Z833 1) 18),Z2041,(R Z3937 u121 121),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,Z2369,(R Z4035 u91 91),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1218,(R (R Z2482 u111 111) u128 128),Z4061⟩,⟨Z400,Z1520,Z2965,Z4164⟩,⟨Z721,(R (R Z1796 u107 107) u115 115),Z3505,Z721⟩,⟨Z940,(R u98 Z2148 98),(R (R Z3964 u79 79) u91 91),Z940⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1290 18),Z2647,Z4085⟩,⟨(R Z483 u2 2),Z1551,(R u63 Z3126 63),(R Z483 u2 2)⟩,⟨Z784,(R u98 Z1932 98),(R Z3901 u91 91),Z784⟩,⟨Z1023,Z2262,(R Z3984 u91 91),Z1023⟩⟩,⟨⟨(R u65 Z237 65),Z1394,Z2794,(R Z4111 u121 121)⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R Z1630 u160 160),(R (R Z3226 u125 125) u128 128),(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨Z817,(R (R Z2009 u111 111) u119 119),Z3922,Z817⟩,⟨(R u82 Z1113 82),Z2345,Z4019,(R u82 Z1113 82)⟩⟩,⟨⟨Z315,(R Z1473 u157 157),Z2877,(R Z4141 u115 115)⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1694 65) 98),(R u63 Z3272 63),(R u109 Z653 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2045,Z3943,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2375,(R (R Z4039 u91 91) u107 107),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1225,(R (R Z2486 u111 111) u128 128),Z4067⟩,⟨Z405,Z1530,Z3010,Z405⟩,⟨(R Z745 u143 143),(R u98 Z1828 98),Z3641,(R Z745 u143 143)⟩,⟨Z970,(R u98 Z2157 98),(R Z3968 u79 79),Z970⟩⟩,⟨⟨Z184,(R u82 Z1323 82),(R u124 Z2690 124),(R Z4093 u117 117)⟩,⟨(R Z506 u66 66),(R u63 Z1563 63),(R u63 Z3139 63),(R Z506 u66 66)⟩,⟨Z788,(R u98 Z1942 98),Z3906,Z788⟩,⟨Z1046,(R u124 Z2268 124),Z3994,Z1046⟩⟩,⟨⟨Z261,Z1402,(R Z2804 u117 117),(R (R Z4118 u107 107) u115 115)⟩,⟨Z594,Z1646,(R u63 Z3235 63),Z594⟩,⟨Z821,Z2020,Z3927,Z821⟩,⟨Z1126,(R u109 Z2357 109),Z4025,Z1126⟩⟩,⟨⟨Z330,(R (R Z1495 u95 95) u125 125),Z2898,Z4146⟩,⟨(R Z665 u79 79),(R u98 Z1735 98),Z3318,(R Z665 u79 79)⟩,⟨(R u82 Z903 82),Z2052,Z3949,(R u82 Z903 82)⟩,⟨Z1191,(R u63 Z2399 63),(R (R Z4045 u91 91) u117 117),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1229,(R u34 (R u18 Z2557 18) 34),(R Z4073 u115 115)⟩,⟨(R u65 Z441 65),Z1536,(R u124 (R u123 Z3101 123) 124),(R u65 Z441 65)⟩,⟨(R Z750 u143 143),(R u98 Z1840 98),Z3854,(R Z750 u143 143)⟩,⟨(R u82 Z997 82),(R (R Z2193 u59 59) u171 171),(R Z3973 u79 79),(R u82 Z997 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1331 82),(R Z2696 u115 115),Z4101⟩,⟨Z518,(R u63 Z1571 63),Z3197,Z518⟩,⟨Z792,Z1958,(R Z3912 u115 115),Z792⟩,⟨(R Z1071 u117 117),(R u109 Z2311 109),(R Z4006 u115 115),(R Z1071 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1437,(R u63 Z2815 63),(R Z4123 u107 107)⟩,⟨Z616,(R (R Z1655 u95 95) u128 128),(R u63 Z3240 63),Z616⟩,⟨(R Z825 u79 79),Z2030,Z3933,(R Z825 u79 79)⟩,⟨(R Z1153 u151 151),(R u109 Z2363 109),Z4030,(R Z1153 u151 151)⟩⟩,⟨⟨Z345,(R (R Z1499 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),(R (R Z4153 u115 115) u117 117)⟩,⟨(R Z697 u142 142),(R u98 Z1740 98),Z3328,(R Z697 u142 142)⟩,⟨(R u82 Z910 82),Z2056,(R Z3955 u115 115),(R u82 Z910 82)⟩,⟨Z1210,(R Z2457 u176 176),Z4050,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,Z2474,Z4058⟩,⟨Z382,Z1504,(R (R Z2934 u59 59) u185 185),(R (R Z4159 u117 117) u121 121)⟩,⟨Z716,Z1763,Z3495,Z716⟩,⟨Z922,(R u109 Z2097 109),(R Z3961 u79 79),Z922⟩⟩,⟨⟨(R u65 Z126 65),Z1251,(R (R Z2615 u59 59) u179 179),Z4080⟩,⟨(R u65 Z450 65),Z1542,(R u124 Z3117 124),(R u65 Z450 65)⟩,⟨Z781,(R u109 Z1893 109),(R Z3897 u79 79),Z781⟩,⟨(R u82 Z1009 82),Z2228,(R (R Z3978 u79 79) u121 121),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u59 59) u155 155),Z2753,(R Z4108 u115 115)⟩,⟨Z531,Z1619,Z3223,Z531⟩,⟨Z814,Z1997,Z3918,Z814⟩,⟨(R u82 Z1103 82),(R (R u109 Z2327 109) u125 125),Z4016,(R u82 Z1103 82)⟩⟩,⟨⟨Z309,(R Z1469 u157 157),(R u63 Z2824 63),Z4137⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R u63 Z3266 63),Z621⟩,⟨(R u18 (R u1 Z836 1) 18),Z2042,Z3939,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,Z2370,(R Z4036 u91 91),Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1222,(R Z2483 u111 111),(R Z4062 u121 121)⟩,⟨Z401,Z1527,(R u124 Z3003 124),(R Z4166 u121 121)⟩,⟨Z722,(R u34 Z1802 34),Z3521,Z722⟩,⟨Z949,(R u98 Z2151 98),(R Z3965 u79 79),Z949⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2654,Z4086⟩,⟨Z486,(R u63 Z1557 63),(R u63 Z3128 63),Z486⟩,⟨Z785,(R u98 Z1936 98),Z3902,Z785⟩,⟨Z1027,(R u124 Z2265 124),Z3986,Z1027⟩⟩,⟨⟨(R u65 Z238 65),Z1395,Z2795,Z4113⟩,⟨Z565,(R Z1631 u160 160),(R (R Z3227 u125 125) u128 128),Z565⟩,⟨Z818,(R (R Z2010 u111 111) u119 119),(R Z3923 u91 91),Z818⟩,⟨(R u82 Z1115 82),Z2348,Z4021,(R u82 Z1115 82)⟩⟩,⟨⟨Z317,Z1481,(R Z2880 u184 184),(R Z4142 u115 115)⟩,⟨(R u109 Z654 109),(R u34 (R Z1729 u2 2) 34),(R u63 Z3273 63),(R u109 Z654 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2046,(R Z3944 u91 91),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2388 63),(R Z4041 u91 91),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1226,(R Z2487 u128 128),(R Z4068 u107 107)⟩,⟨Z406,Z1532,(R Z3016 u121 121),Z406⟩,⟨(R Z747 u143 143),(R u98 Z1836 98),Z3756,(R Z747 u143 143)⟩,⟨(R u18 Z972 18),(R u98 Z2160 98),(R Z3969 u79 79),(R u18 Z972 18)⟩⟩,⟨⟨Z185,(R u82 Z1325 82),(R u124 Z2691 124),(R Z4094 u117 117)⟩,⟨(R Z509 u66 66),(R u63 Z1566 63),Z3177,(R Z509 u66 66)⟩,⟨Z789,(R u98 Z1943 98),(R Z3907 u107 107),Z789⟩,⟨Z1051,(R u124 Z2269 124),(R Z3996 u107 107),Z1051⟩⟩,⟨⟨Z287,Z1432,(R u63 Z2808 63),(R (R Z4119 u107 107) u117 117)⟩,⟨Z612,Z1649,(R u63 Z3236 63),Z612⟩,⟨Z822,Z2021,Z3928,Z822⟩,⟨Z1129,(R u109 Z2358 109),Z4027,Z1129⟩⟩,⟨⟨Z333,(R (R Z1496 u95 95) u125 125),Z2901,(R Z4148 u121 121)⟩,⟨Z671,(R u98 Z1736 98),Z3319,Z671⟩,⟨(R u82 Z906 82),Z2053,(R Z3950 u107 107),(R u82 Z906 82)⟩,⟨Z1192,(R u63 Z2401 63),(R Z4046 u91 91),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1231,(R u98 (R u82 Z2583 82) 98),(R Z4074 u117 117)⟩,⟨(R u65 Z443 65),Z1538,(R u124 (R u123 Z3105 123) 124),(R u65 Z443 65)⟩,⟨Z777,Z1850,Z3866,Z777⟩,⟨(R u82 Z998 82),(R (R Z2195 u59 59) u171 171),(R Z3974 u79 79),(R u82 Z998 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1332 82),(R Z2721 u181 181),Z4102⟩,⟨Z519,(R u63 Z1572 63),(R Z3201 u190 190),Z519⟩,⟨Z793,(R Z1979 u167 167),(R Z3913 u117 117),Z793⟩,⟨(R Z1072 u117 117),(R u109 Z2320 109),(R Z4007 u117 117),(R Z1072 u117 117)⟩⟩,⟨⟨(R Z299 u66 66),(R u124 Z1438 124),(R u63 Z2817 63),Z4133⟩,⟨Z617,(R (R Z1656 u95 95) u128 128),(R u63 Z3244 63),Z617⟩,⟨(R Z826 u79 79),Z2031,(R Z3934 u115 115),(R Z826 u79 79)⟩,⟨(R Z1154 u151 151),(R u109 Z2365 109),(R Z4031 u121 121),(R Z1154 u151 151)⟩⟩,⟨⟨(R Z348 u79 79),Z1500,(R (R Z2909 u119 119) u128 128),(R Z4154 u115 115)⟩,⟨Z703,(R u98 Z1742 98),Z3420,Z703⟩,⟨(R u82 Z912 82),Z2057,(R Z3956 u117 117),(R u82 Z912 82)⟩,⟨Z1211,(R Z2458 u176 176),Z4052,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1216,Z2476,(R Z4059 u115 115)⟩,⟨Z388,Z1510,(R (R Z2935 u59 59) u185 185),(R Z4161 u117 117)⟩,⟨Z718,Z1779,Z3496,Z718⟩,⟨Z934,(R (R Z2114 u107 107) u121 121),(R Z3962 u79 79),Z934⟩⟩,⟨⟨(R u65 Z127 65),Z1267,(R (R Z2616 u59 59) u179 179),(R Z4081 u107 107)⟩,⟨(R u65 Z452 65),Z1545,(R (R u124 Z3123 124) u128 128),(R u65 Z452 65)⟩,⟨Z782,(R Z1901 u117 117),Z3899,Z782⟩,⟨(R u82 Z1011 82),Z2230,(R Z3980 u79 79),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u59 59) u155 155),Z2755,(R Z4109 u117 117)⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R Z1627 u160 160),(R (R Z3224 u125 125) u128 128),(R (R (R Z561 u79 79) u91 91) u107 107)⟩,⟨Z815,(R (R Z2005 u111 111) u119 119),(R Z3919 u79 79),Z815⟩,⟨(R u82 Z1107 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4017 u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨Z310,(R Z1470 u157 157),(R u63 Z2826 63),(R Z4138 u121 121)⟩,⟨Z630,(R u98 (R u65 Z1689 65) 98),(R u63 Z3267 63),Z630⟩,⟨(R u18 (R u1 Z840 1) 18),Z2043,(R Z3940 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2371,(R Z4037 u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1223,(R (R Z2484 u111 111) u128 128),Z4064⟩,⟨Z402,Z1528,(R u124 Z3004 124),Z402⟩,⟨Z723,(R u98 Z1826 98),Z3613,Z723⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z2152 98),(R Z3966 u79 79),(R (R Z965 u91 91) u115 115)⟩⟩,⟨⟨Z139,(R u82 Z1319 82),(R Z2671 u60 60),Z4090⟩,⟨Z497,(R u63 Z1560 63),(R u63 Z3135 63),Z497⟩,⟨Z786,(R u98 Z1937 98),Z3903,Z786⟩,⟨Z1038,(R u124 Z2266 124),Z3988,Z1038⟩⟩,⟨⟨(R u65 Z239 65),Z1399,Z2799,(R Z4115 u107 107)⟩,⟨(R Z591 u140 140),Z1643,(R u63 Z3232 63),(R Z591 u140 140)⟩,⟨Z819,Z2011,Z3924,Z819⟩,⟨(R u82 Z1120 82),Z2349,Z4022,(R u82 Z1120 82)⟩⟩,⟨⟨Z318,Z1490,(R Z2883 u184 184),(R Z4143 u117 117)⟩,⟨(R u109 Z663 109),(R u98 Z1730 98),(R u63 Z3274 63),(R u109 Z663 109)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,Z3946,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R u63 Z2390 63),(R Z4043 u91 91),Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1227,Z2499,Z4070⟩,⟨(R u65 Z434 65),Z1533,(R u124 (R u123 Z3099 123) 124),(R u65 Z434 65)⟩,⟨(R Z748 u143 143),(R u98 Z1837 98),Z3794,(R Z748 u143 143)⟩,⟨(R u18 Z981 18),(R u98 Z2161 98),(R (R Z3970 u79 79) u107 107),(R u18 Z981 18)⟩⟩,⟨⟨Z187,(R u82 Z1328 82),Z2692,Z4096⟩,⟨(R Z510 u66 66),(R u63 Z1568 63),Z3188,(R Z510 u66 66)⟩,⟨Z790,(R u98 Z1948 98),Z3909,Z790⟩,⟨Z1057,(R Z2271 u107 107),Z4000,Z1057⟩⟩,⟨⟨Z288,(R u124 Z1433 124),(R u63 Z2811 63),(R Z4120 u107 107)⟩,⟨Z614,(R Z1653 u95 95),(R u63 Z3238 63),Z614⟩,⟨Z823,Z2025,(R Z3929 u107 107),Z823⟩,⟨Z1148,(R u109 Z2359 109),(R Z4028 u115 115),Z1148⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),Z2904,Z4151⟩,⟨Z687,(R u98 Z1737 98),Z3325,Z687⟩,⟨(R u82 Z907 82),Z2054,Z3952,(R u82 Z907 82)⟩,⟨Z1196,(R u63 Z2402 63),(R (R Z4047 u91 91) u121 121),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R u98 (R u82 Z2586 82) 98),Z4075⟩,⟨(R u65 Z446 65),Z1539,(R u124 (R u123 Z3106 123) 124),(R u65 Z446 65)⟩,⟨Z778,Z1852,Z3868,Z778⟩,⟨(R u82 Z1000 82),(R (R Z2196 u59 59) u171 171),(R (R Z3975 u79 79) u115 115),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1337,(R Z2722 u181 181),(R Z4103 u107 107)⟩,⟨Z522,(R u63 Z1573 63),Z3220,Z522⟩,⟨Z795,(R Z1982 u167 167),Z3914,Z795⟩,⟨(R Z1074 u117 117),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z4008 u117 117),(R Z1074 u117 117)⟩⟩,⟨⟨Z300,(R u124 Z1439 124),(R u63 Z2820 63),Z4134⟩,⟨Z618,(R (R Z1657 u95 95) u128 128),(R u63 Z3245 63),Z618⟩,⟨(R Z827 u79 79),Z2039,(R Z3935 u117 117),(R Z827 u79 79)⟩,⟨(R Z1155 u151 151),Z2367,Z4033,(R Z1155 u151 151)⟩⟩,⟨⟨(R Z350 u79 79),Z1501,(R (R Z2910 u119 119) u128 128),(R (R Z4155 u115 115) u121 121)⟩,⟨Z705,(R u98 (R Z1745 u66 66) 98),Z3488,Z705⟩,⟨(R u82 Z914 82),Z2059,Z3957,(R u82 Z914 82)⟩,⟨Z1212,(R Z2459 u176 176),Z4053,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1217,Z2479,(R Z4060 u117 117)⟩,⟨Z391,Z1519,(R (R Z2938 u59 59) u185 185),(R Z4162 u121 121)⟩,⟨Z720,(R (R Z1793 u107 107) u115 115),Z3500,Z720⟩,⟨Z935,(R u98 Z2145 98),(R Z3963 u79 79),Z935⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1285 u91 91) u121 121),(R (R Z2620 u59 59) u179 179),(R Z4082 u107 107)⟩,⟨Z455,Z1546,(R u63 Z3125 63),Z455⟩,⟨Z783,Z1905,Z3900,Z783⟩,⟨Z1021,(R u124 Z2261 124),Z3982,Z1021⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u59 59) u155 155),Z2793,Z4110⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R Z1629 u160 160),(R (R Z3225 u125 125) u128 128),(R (R (R Z563 u79 79) u91 91) u107 107)⟩,⟨Z816,(R (R Z2008 u111 111) u119 119),Z3921,Z816⟩,⟨(R u82 Z1109 82),Z2329,Z4018,(R u82 Z1109 82)⟩⟩,⟨⟨Z314,(R Z1471 u157 157),Z2859,Z4140⟩,⟨Z632,(R u98 (R u65 Z1692 65) 98),(R u63 Z3268 63),Z632⟩,⟨(R u82 (R u65 Z859 65) 82),Z2044,Z3942,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2374,(R Z4038 u91 91),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1224,(R (R Z2485 u111 111) u128 128),Z4066⟩,⟨Z403,Z1529,(R u124 Z3007 124),Z403⟩,⟨Z737,(R u98 Z1827 98),Z3639,Z737⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z2154 98),(R Z3967 u79 79),(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨Z158,(R u82 Z1322 82),(R Z2673 u60 60),(R Z4092 u115 115)⟩,⟨Z498,(R u63 Z1562 63),(R u63 Z3137 63),Z498⟩,⟨Z787,(R u98 Z1938 98),Z3905,Z787⟩,⟨Z1039,Z2267,Z3992,Z1039⟩⟩,⟨⟨Z244,Z1400,(R Z2802 u117 117),(R Z4117 u107 107)⟩,⟨Z593,Z1644,(R u63 Z3234 63),Z593⟩,⟨Z820,Z2019,Z3925,Z820⟩,⟨(R u82 Z1121 82),(R u109 Z2356 109),(R Z4023 u107 107),(R u82 Z1121 82)⟩⟩,⟨⟨Z320,(R Z1494 u95 95),Z2897,(R Z4144 u117 117)⟩,⟨(R u109 Z664 109),(R u98 Z1731 98),Z3317,(R u109 Z664 109)⟩,⟨(R u82 Z901 82),Z2051,Z3948,(R u82 Z901 82)⟩,⟨Z1190,(R u63 Z2392 63),(R (R Z4044 u91 91) u115 115),Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1228,(R u34 (R u18 Z2551 18) 34),Z4072⟩,⟨(R u65 Z440 65),Z1535,(R u124 (R u123 Z3100 123) 124),(R u65 Z440 65)⟩,⟨(R Z749 u143 143),(R u98 Z1839 98),Z3799,(R Z749 u143 143)⟩,⟨(R u18 Z985 18),Z2166,(R Z3972 u79 79),(R u18 Z985 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1329 82),(R u124 Z2693 124),(R Z4098 u121 121)⟩,⟨Z512,(R u63 Z1569 63),Z3196,Z512⟩,⟨Z791,(R u98 Z1950 98),Z3911,Z791⟩,⟨Z1063,(R u109 Z2307 109),(R Z4005 u115 115),Z1063⟩⟩,⟨⟨(R Z296 u66 66),(R u124 Z1436 124),(R u63 Z2814 63),(R (R Z4121 u107 107) u121 121)⟩,⟨Z615,(R (R Z1654 u95 95) u128 128),(R u63 Z3239 63),Z615⟩,⟨(R Z824 u79 79),Z2026,Z3931,(R Z824 u79 79)⟩,⟨(R Z1151 u151 151),(R u109 Z2361 109),(R Z4029 u117 117),(R Z1151 u151 151)⟩⟩,⟨⟨Z342,(R Z1498 u125 125),(R (R Z2906 u119 119) u128 128),Z4152⟩,⟨Z690,(R u98 Z1739 98),Z3327,Z690⟩,⟨(R u82 Z909 82),Z2055,Z3954,(R u82 Z909 82)⟩,⟨Z1202,Z2435,(R Z4049 u91 91),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1239,(R u98 (R u82 Z2587 82) 98),(R Z4076 u121 121)⟩,⟨(R u65 Z447 65),Z1540,(R u124 (R u123 Z3107 123) 124),(R u65 Z447 65)⟩,⟨Z779,(R u109 Z1880 109),Z3895,Z779⟩,⟨(R u82 Z1007 82),Z2223,(R (R Z3976 u79 79) u117 117),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1349,(R Z2724 u181 181),Z4105⟩,⟨Z524,Z1606,Z3221,Z524⟩,⟨Z796,(R Z1983 u167 167),(R Z3915 u121 121),Z796⟩,⟨Z1076,(R (R (R u109 Z2325 109) u111 111) u125 125),Z4010,Z1076⟩⟩,⟨⟨Z305,(R u124 Z1440 124),(R u63 Z2821 63),(R Z4135 u115 115)⟩,⟨Z619,(R u34 (R u1 Z1663 1) 34),(R u63 Z3246 63),Z619⟩,⟨(R Z828 u79 79),Z2040,Z3936,(R Z828 u79 79)⟩,⟨Z1156,Z2368,(R Z4034 u91 91),Z1156⟩⟩,⟨⟨(R Z351 u79 79),Z1502,(R Z2911 u128 128),(R Z4157 u115 115)⟩,⟨Z707,Z1746,Z3489,Z707⟩,⟨(R u82 (R Z916 u66 66) 82),Z2060,(R Z3958 u121 121),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1213,(R Z2460 u176 176),(R Z4054 u107 107),Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
