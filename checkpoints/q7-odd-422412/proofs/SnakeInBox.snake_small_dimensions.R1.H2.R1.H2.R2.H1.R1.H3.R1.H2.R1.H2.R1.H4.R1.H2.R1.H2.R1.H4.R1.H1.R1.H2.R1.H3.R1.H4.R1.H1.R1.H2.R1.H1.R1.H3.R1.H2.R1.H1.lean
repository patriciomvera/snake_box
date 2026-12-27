import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568555 : Store4 := (node (node (node (node (node (lf 1138823) (lf 4362575931) (lf 1949918) (lf 1138823)) (node (lf 117108525703317) (lf 13758980237) (lf 1245208) (lf 117108525703317)) (node (lf 12081004712) (lf 14564384969) (lf 12081004712) (lf 12081004712)) (node (lf 1071952929991475342) (lf 1630362445917470762) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 13490135177) (lf 851282596235411612) (lf 3391803) (lf 13490135177)) (node (lf 119307280507017) (lf 131955422757064) (lf 1572928) (lf 119307280507017)) (node (lf 11879653543) (lf 8191345281055680184474) (lf 11879653543) (lf 11879653543)) (node (lf 132504104607913) (lf 130307833036972) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 95118293049483) (lf 1745097) (lf 3391835) (lf 95118293049483)) (node (lf 120409073885339) (lf 14564368595) (lf 117660629778496) (lf 120409073885339)) (node (lf 102816082649227) (lf 121510666272924) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089973376486105234) (lf 1085498367919587504) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 936845490254889096) (lf 15638077641) (lf 3539307) (lf 936845490254889096)) (node (lf 8117414157133615939724) (lf 122610110881991) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11879686285) (lf 15637995687) (lf 11879686285) (lf 11879686285)) (node (lf 35737953558553) (lf 134706483601589) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 4362575925) (lf 3547567) (lf 2617368583)) (node (lf 100615582834823) (lf 15906611405) (lf 117657945423896) (lf 100615582834823)) (node (lf 96218610196615) (lf 14564270233) (lf 96218610196615) (lf 96218610196615)) (node (lf 62126769446957) (lf 1071986469458690218) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 10403029131) (lf 1441187618913452080) (lf 3350935) (lf 10403029131)) (node (lf 972865490711134356) (lf 133605092925651) (lf 1966192) (lf 972865490711134356)) (node (lf 15637815465) (lf 999919527894007962) (lf 15637815465) (lf 15637815465)) (node (lf 1466419) (lf 16175194287) (lf 1466419) (lf 1466419))) (node (node (lf 13758734477) (lf 14430052551) (lf 3375457) (lf 13758734477)) (node (lf 981886983818403986) (lf 14832836821) (lf 128657222615126) (lf 981886983818403986)) (node (lf 837765199746654346) (lf 193520221225040) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16443154611) (lf 134706483716307) (lf 16443154611) (lf 16443154611))) (node (node (lf 12013707411) (lf 1663051) (lf 3482023) (lf 12013707411)) (node (lf 2214830105) (lf 118211661586583) (lf 2214830105) (lf 2214830105)) (node (lf 15906218125) (lf 127558517047462) (lf 15906218125) (lf 15906218125)) (node (lf 1414163272303001642) (lf 712759) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 10134610055) (lf 106115557187765) (lf 3326245) (lf 10134610055)) (node (lf 118209782145159) (lf 183623811153934) (lf 100066027552796) (lf 118209782145159)) (node (lf 100617059360903) (lf 1558296054712647754) (lf 100617059360903) (lf 100617059360903)) (node (lf 132503030849709) (lf 7584194667) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 11476787339) (lf 106115489988768) (lf 3506497) (lf 11476787339)) (node (lf 1269787) (lf 133605361377491) (lf 105565330604086) (lf 1269787)) (node (lf 10994520702001000833034) (lf 6241869853) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 102816485367955) (lf 1974385) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 11745222791) (lf 7047028807) (lf 3514795) (lf 11745222791)) (node (lf 121506840682651) (lf 14832803989) (lf 121506840682651) (lf 121506840682651)) (node (lf 1417261) (lf 1585317652275527712) (lf 1417261) (lf 1417261)) (node (lf 3825655859) (lf 134156727894226) (lf 3825655859) (lf 3825655859))) (node (node (lf 12013756563) (lf 129207314768011) (lf 3187075) (lf 12013756563)) (node (lf 106113677893785) (lf 972895731106496662) (lf 106113677893785) (lf 106113677893785)) (node (lf 25841409253391) (lf 197919140020264) (lf 25841409253391) (lf 25841409253391)) (node (lf 103916399648923) (lf 1999064) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 13355901063) (lf 103916399599773) (lf 3359023) (lf 13355901063)) (node (lf 1253401) (lf 663629) (lf 133051376877596) (lf 1253401)) (node (lf 819750800968704134) (lf 121510733439179) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12953460909) (lf 130307900154029) (lf 12953460909) (lf 12953460909))) (node (node (lf 13624500363) (lf 12953452704) (lf 3408207) (lf 13624500363)) (node (lf 102814874558611) (lf 981902380739747986) (lf 133053121708086) (lf 102814874558611)) (node (lf 129204361732267) (lf 121510733455517) (lf 129204361732267) (lf 129204361732267)) (node (lf 133603213631667) (lf 1657386792259289136) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 792721504878035080) (lf 14564270279) (lf 3359083) (lf 792721504878035080)) (node (lf 121508719730829) (lf 5973401683) (lf 121508719730829) (lf 121508719730829)) (node (lf 12684992683) (lf 16242262243) (lf 12684992683) (lf 12684992683)) (node (lf 12282380454) (lf 2007157) (lf 12282380454) (lf 12282380454))) (node (node (lf 1220629) (lf 128657491845258) (lf 3473789) (lf 1220629)) (node (lf 160532187676712) (lf 5973401625) (lf 160532187676712) (lf 160532187676712)) (node (lf 96218744414351) (lf 1908905) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366643761306) (lf 208914994790460) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1204359) (lf 4094124085) (lf 3350935) (lf 1204359)) (node (lf 954862087250813074) (lf 14832771277) (lf 100065759117336) (lf 954862087250813074)) (node (lf 1368103) (lf 119311441666201) (lf 1368103) (lf 1368103)) (node (lf 1450033) (lf 1630362445917274154) (lf 1450033) (lf 1450033))) (node (node (lf 900812294652502150) (lf 864795044384964764) (lf 3473723) (lf 900812294652502150)) (node (lf 119307817394325) (lf 1728595) (lf 1753174) (lf 119307817394325)) (node (lf 11342766217) (lf 999920078253867162) (lf 11342766217) (lf 11342766217)) (node (lf 16174686377) (lf 131957301805228) (lf 16174686377) (lf 16174686377))) (node (node (lf 112710479093899) (lf 1745101) (lf 3473755) (lf 112710479093899)) (node (lf 120409073868947) (lf 14832804051) (lf 128655746220096) (lf 120409073868947)) (node (lf 129205167055019) (lf 14967070935) (lf 129205167055019) (lf 129205167055019)) (node (lf 4094107701) (lf 1085498367919390896) (lf 4094107701) (lf 4094107701))) (node (node (lf 936845490254872712) (lf 15638143177) (lf 3375473) (lf 936845490254872712)) (node (lf 8117414155484147122316) (lf 122610110881943) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 15235342503) (lf 15906250925) (lf 15906250925)) (node (lf 35737953443865) (lf 134706416484532) (lf 35737953443865) (lf 35737953443865)))) (node (node (node (lf 10134560903) (lf 4362575917) (lf 3383707) (lf 10134560903)) (node (lf 118207768879239) (lf 14832738445) (lf 128653061865496) (lf 118207768879239)) (node (lf 11745435815) (lf 977398781112287384) (lf 11745435815) (lf 11745435815)) (node (lf 62126769446953) (lf 1071986469458493610) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 11476770955) (lf 1441187618913452064) (lf 3375425) (lf 11476770955)) (node (lf 972861642219094152) (lf 118211795902611) (lf 1982578) (lf 972861642219094152)) (node (lf 15637749897) (lf 1810525) (lf 15637749897) (lf 15637749897)) (node (lf 102816619602099) (lf 1958123) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 112711552966797) (lf 13490512007) (lf 3408225) (lf 112711552966797)) (node (lf 981886983818403978) (lf 16443449557) (lf 131955757547606) (lf 981886983818403978)) (node (lf 1053944579064430763) (lf 193520221224992) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443220149) (lf 134706483716275) (lf 16443220149) (lf 16443220149))) (node (node (lf 10403111059) (lf 7181393995) (lf 3506545) (lf 10403111059)) (node (lf 4362346525) (lf 122609976533143) (lf 4362346525) (lf 4362346525)) (node (lf 8707709976289488486540) (lf 130857454583974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1414163272303001626) (lf 16443580633) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 11208351879) (lf 106115557187757) (lf 3162407) (lf 11208351879)) (node (lf 819738705199775878) (lf 183623811121166) (lf 117658213859356) (lf 819738705199775878)) (node (lf 12282355879) (lf 1558296054712647706) (lf 12282355879) (lf 12282355879)) (node (lf 11879702697) (lf 7315742797) (lf 11879702697) (lf 11879702697))) (node (node (lf 13624270987) (lf 12953551024) (lf 3522881) (lf 13624270987)) (node (lf 50029725442067) (lf 120410953375891) (lf 119858981978166) (lf 50029725442067)) (node (lf 10994736881380184383498) (lf 6241869853) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 133603213615283) (lf 1657386792527921232) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 95667109314694) (lf 5973352521) (lf 3539297) (lf 95667109314694)) (node (lf 103914386186389) (lf 16443416725) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094042157) (lf 1859683) (lf 4094042157) (lf 4094042157)) (node (lf 3825655847) (lf 134156727894194) (lf 3825655847) (lf 3825655847))) (node (node (lf 14161240211) (lf 128657491853515) (lf 3375485) (lf 14161240211)) (node (lf 12953329821) (lf 999917878962077846) (lf 12953329821) (lf 12953329821)) (node (lf 1360113478899417126) (lf 1974505) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 103916399583387) (lf 16376463576) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13356032135) (lf 106115557138589) (lf 3408175) (lf 13356032135)) (node (lf 84122774184073) (lf 925777) (lf 1425454) (lf 84122774184073)) (node (lf 1384489) (lf 122610245066955) (lf 1384489) (lf 1384489)) (node (lf 132504104607917) (lf 132507057627309) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7453250302387237781643) (lf 696393) (lf 3539279) (lf 7453250302387237781643)) (node (lf 120407060603027) (lf 1089988771796639890) (lf 105565599039546) (lf 120407060603027)) (node (lf 102815948431499) (lf 121510733389981) (lf 102815948431499) (lf 102815948431499)) (node (lf 133602945163411) (lf 132507057856721) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 936836692953890952) (lf 15638012103) (lf 3391851) (lf 936836692953890952)) (node (lf 6936696433977169445004) (lf 122610110882003) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11611234445) (lf 15638225095) (lf 11611234445) (lf 11611234445)) (node (lf 12282380438) (lf 1675403390463148084) (lf 12282380438) (lf 12282380438))) (node (node (lf 86321931657363) (lf 14027432139) (lf 3506557) (lf 86321931657363)) (node (lf 1417385) (lf 5973286937) (lf 1417385) (lf 1417385)) (node (lf 1071953480082866342) (lf 16175145161) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 846779546229620890) (lf 208914994659388) (lf 846779546229620890) (lf 846779546229620890))))) (node (node (node (node (lf 1204363) (lf 4094124077) (lf 3482023) (lf 1204363)) (node (lf 100615582834835) (lf 15906513101) (lf 102264782405656) (lf 100615582834835)) (node (lf 1324087979945549830) (lf 14564384921) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 62125695688745) (lf 1630361895557480490) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 2885804043) (lf 1581121) (lf 3506491) (lf 2885804043)) (node (lf 720660063086346376) (lf 12470512451469814947858) (lf 1785946) (lf 720660063086346376)) (node (lf 15637749927) (lf 999920078253801626) (lf 15637749927) (lf 15637749927)) (node (lf 16174817457) (lf 16175194347) (lf 16174817457) (lf 16174817457))) (node (node (lf 11611119757) (lf 14228750536) (lf 3490139) (lf 11611119757)) (node (lf 120409073868939) (lf 16443416787) (lf 131954281152576) (lf 120409073868939)) (node (lf 129204361715851) (lf 14967062742) (lf 129204361715851) (lf 129204361715851)) (node (lf 12685058227) (lf 1085498367650955440) (lf 12685058227) (lf 12685058227))) (node (node (lf 5570256915) (lf 15638012041) (lf 3408241) (lf 5570256915)) (node (lf 8117414157133615890572) (lf 119311441649815) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 130857454813382) (lf 12684992653) (lf 12684992653)) (node (lf 1531963) (lf 942167) (lf 1531963) (lf 1531963)))) (node (node (node (lf 11208302727) (lf 4362575901) (lf 3391773) (lf 11208302727)) (node (lf 118209782161559) (lf 8707854109071898132620) (lf 131951596797976) (lf 118209782161559)) (node (lf 12282306727) (lf 1794139) (lf 12282306727) (lf 12282306727)) (node (lf 106114751783085) (lf 1071985919098699946) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 13624254603) (lf 1441187618913386528) (lf 3408193) (lf 13624254603)) (node (lf 972865490711134344) (lf 133605361361107) (lf 105564793733166) (lf 972865490711134344)) (node (lf 1400875) (lf 6241869901) (lf 1400875) (lf 1400875)) (node (lf 100617462112403) (lf 16040943791) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 1171471) (lf 14430036103) (lf 3473761) (lf 1171471)) (node (lf 981886983751221386) (lf 14564368533) (lf 131957099724906) (lf 981886983751221386)) (node (lf 1053937981860438154) (lf 193520221159456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1098981675319574676) (lf 134706483585203) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 12013723795) (lf 129207314784459) (lf 3539313) (lf 12013723795)) (node (lf 4362346521) (lf 999917878962176198) (lf 4362346521) (lf 4362346521)) (node (lf 1433647) (lf 130857051930790) (lf 1433647) (lf 1433647)) (node (lf 1414163272302936090) (lf 16376463576) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 13355835527) (lf 106115557187741) (lf 3162411) (lf 13355835527)) (node (lf 963853893275631750) (lf 183623408467982) (lf 119857237147676) (lf 963853893275631750)) (node (lf 11745419399) (lf 1558296054712582170) (lf 11745419399) (lf 11745419399)) (node (lf 12953460911) (lf 132507057873101) (lf 12953460911) (lf 12953460911))) (node (node (lf 11476885643) (lf 12953551008) (lf 3178821) (lf 11476885643)) (node (lf 50031738724379) (lf 133605092909203) (lf 128655075131446) (lf 50031738724379)) (node (lf 102816082665643) (lf 761933) (lf 102816082665643) (lf 102816082665643)) (node (lf 133602810945683) (lf 1657386792527921200) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 10805698697) (lf 7047159881) (lf 3342691) (lf 10805698697)) (node (lf 121508719730843) (lf 9003002018649834406036) (lf 121508719730843) (lf 121508719730843)) (node (lf 7315365933) (lf 23757471843) (lf 7315365933) (lf 7315365933)) (node (lf 3691405351) (lf 134156727763122) (lf 3691405351) (lf 3691405351))) (node (node (lf 14161436819) (lf 119860459298954) (lf 3391869) (lf 14161436819)) (node (lf 12953329817) (lf 999917328870719638) (lf 12953329817) (lf 12953329817)) (node (lf 1360113478899417102) (lf 16175145161) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 103366643826858) (lf 1900760) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 10268778631) (lf 106115557073053) (lf 3522863) (lf 10268778631)) (node (lf 119307280507029) (lf 16174948557) (lf 1490998) (lf 119307280507029)) (node (lf 3825541159) (lf 122610245066907) (lf 3825541159) (lf 3825541159)) (node (lf 16174686381) (lf 131957302051020) (lf 16174686381) (lf 16174686381))) (node (node (lf 10537246859) (lf 178126521466952) (lf 3162451) (lf 10537246859)) (node (lf 102814874558603) (lf 1089990970819895442) (lf 128655343566906) (lf 102814874558603)) (node (lf 129205167038635) (lf 121510666338508) (lf 129205167038635) (lf 129205167038635)) (node (lf 133603213598867) (lf 132506789224625) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 936845489046913160) (lf 13490512009) (lf 3457387) (lf 936845489046913160)) (node (lf 8117288054694580748428) (lf 119311441748167) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 15638225063) (lf 15906218155) (lf 15906218155)) (node (lf 12282282134) (lf 16443662549) (lf 12282282134) (lf 12282282134))) (node (node (lf 117108257235091) (lf 14832738507) (lf 3539325) (lf 117108257235091)) (node (lf 1482921) (lf 14564384981) (lf 1482921) (lf 1482921)) (node (lf 1071953480082866318) (lf 16175145129) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 102816283967642) (lf 208914457788476) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 9799024774) (lf 4094124061) (lf 3514795) (lf 9799024774)) (node (lf 118207768879251) (lf 14027432077) (lf 105563317338136) (lf 118207768879251)) (node (lf 100617059377319) (lf 14564368537) (lf 100617059377319) (lf 100617059377319)) (node (lf 62126769446959) (lf 1071986469458690250) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 2885902347) (lf 35738221944865) (lf 3522875) (lf 2885902347)) (node (lf 7969714099905612644488) (lf 120410953392339) (lf 1917034) (lf 7969714099905612644488)) (node (lf 11879653513) (lf 990912328639266970) (lf 11879653513) (lf 11879653513)) (node (lf 8855301943827497320616) (lf 1974511) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 13758603405) (lf 1630279) (lf 3539291) (lf 13758603405)) (node (lf 981870491076804746) (lf 14295916693) (lf 133053792796736) (lf 981870491076804746)) (node (lf 129205167022219) (lf 6241787937) (lf 129205167022219) (lf 129205167022219)) (node (lf 12148170901) (lf 1990771) (lf 12148170901) (lf 12148170901))) (node (node (lf 10403094675) (lf 8560262142083443769480) (lf 3457393) (lf 10403094675)) (node (lf 1318945) (lf 122609976631495) (lf 1318945) (lf 1318945)) (node (lf 15906349229) (lf 130857454813350) (lf 15906349229) (lf 15906349229)) (node (lf 33539064422427) (lf 942135) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 13355786375) (lf 4094074909) (lf 3178789) (lf 13355786375)) (node (lf 118209782145171) (lf 183623811153990) (lf 1277980) (lf 118209782145171)) (node (lf 11342766215) (lf 51133398278171) (lf 11342766215) (lf 11342766215)) (node (lf 11879702701) (lf 1941613) (lf 11879702701) (lf 11879702701))) (node (node (lf 10403045515) (lf 1441187618644951072) (lf 3473729) (lf 10403045515)) (node (lf 972865490711117960) (lf 133604958691475) (lf 102266795671606) (lf 972865490711117960)) (node (lf 58827831894059) (lf 761947) (lf 58827831894059) (lf 58827831894059)) (node (lf 133602945179827) (lf 1958063) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 11745222795) (lf 117661167575174) (lf 3490145) (lf 11745222795)) (node (lf 85837127663781805736280084) (lf 16443482325) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053944578930204810) (lf 193519952724000) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1499191) (lf 133605898215603) (lf 1499191) (lf 1499191))) (node (node (lf 14161207443) (lf 120410282221707) (lf 3342709) (lf 14161207443)) (node (lf 10805813401) (lf 999917878962176150) (lf 10805813401) (lf 10805813401)) (node (lf 26941189349391) (lf 1908841) (lf 26941189349391) (lf 26941189349391)) (node (lf 103916399648939) (lf 1999080) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 11208417415) (lf 103916399665309) (lf 3326251) (lf 11208417415)) (node (lf 963870385950048390) (lf 1712209) (lf 131951865233436) (lf 963870385950048390)) (node (lf 12282290311) (lf 1558295504352788506) (lf 12282290311) (lf 12282290311)) (node (lf 16174686383) (lf 132507057873069) (lf 16174686383) (lf 16174686383))) (node (node (lf 13624369291) (lf 106115489988768) (lf 3359055) (lf 13624369291)) (node (lf 50031738707987) (lf 133605361344659) (lf 131953610063926) (lf 50031738707987)) (node (lf 96218878664843) (lf 761885) (lf 96218878664843) (lf 96218878664843)) (node (lf 102816619585683) (lf 1657386792527724592) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 14027071631) (lf 14027399367) (lf 3342697) (lf 14027071631)) (node (lf 121508719763613) (lf 1761367) (lf 121508719763613) (lf 121508719763613)) (node (lf 11879686315) (lf 16309379299) (lf 11879686315) (lf 11879686315)) (node (lf 100617327796375) (lf 133605831098546) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 7748434236364146507923) (lf 128656552321162) (lf 3416479) (lf 7748434236364146507923)) (node (lf 105563922071704) (lf 1777753) (lf 105563922071704) (lf 105563922071704)) (node (lf 1360113478899384334) (lf 1908937) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 103366643826842) (lf 208914994790492) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 11342651529) (lf 864795044787683500) (lf 3359035) (lf 11342651529)) (node (lf 119307817394327) (lf 16174948553) (lf 1523770) (lf 119307817394327)) (node (lf 7046832169) (lf 999920078253867210) (lf 7046832169) (lf 7046832169)) (node (lf 12953460905) (lf 131957302050988) (lf 12953460905) (lf 12953460905))) (node (node (lf 13758472331) (lf 1679561) (lf 3359067) (lf 13758472331)) (node (lf 120407060603019) (lf 5973385299) (lf 131953878499386) (lf 120407060603019)) (node (lf 129204227498123) (lf 121510666338460) (lf 129204227498123) (lf 129204227498123)) (node (lf 837769598330101906) (lf 1085498367919587536) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 936845490254889100) (lf 14564335817) (lf 3506539) (lf 936845490254889100)) (node (lf 8117414157133615939732) (lf 119311441748119) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 16040927399) (lf 12685025453) (lf 12685025453)) (node (lf 100617260679318) (lf 16443662517) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 99516339658901) (lf 15906480331) (lf 3383707) (lf 99516339658901)) (node (lf 1482925) (lf 119311441764505) (lf 1482925) (lf 1482925)) (node (lf 1071953480082833550) (lf 1630362445917470794) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1548349) (lf 1958111) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x912267c29b051d 0x11fc21544d184be 0x10ce204843289a7 0x91226ac35706c9) (w 0x11fc20c43038606 0x107e23f841e89af 0x91220cc4d30831 0x50c0c044d3851a)) (q (w 0x136609681f88287 0x136e044811103b9 0x1a26ec187045d 0x80411444df837a) (w 0x138618283f48453 0x138e23a84770895 0x114422744e5869a 0xd34274c43109cf))) (q (q (w 0x11d423b842c89d7 0x13be23f843e89db 0x101c21244f18892 0x109623b8420880f) (w 0x11ca203c4070889 0x57c11044f389de 0xc0a27ac2350472 0xac4176430385fe)) (q (w 0x32c00280c889ef 0x13041f484b08193 0x13e61f484a28197 0x102420e44fb893a) (w 0x13f608981de883b 0xfc223ac47708e9 0x49408044ff860a 0x3e420184108a03)))) (q (q (q (w 0x104601781808807 0x84c119815703e9 0xfd41ef85008a07 0xd40fa450187e2) (w 0x13a4116450583ee 0x142615982ee8a0f 0x130626083e5098d 0x10da263c3570711)) (q (w 0x11dc220443788fe 0x142e1b984ca8883 0xdaa286c1c503b1 0x602287c113075e) (w 0x10440fc45118226 0x372208c3ff0282 0xaac17745138676 0x7d217fc2ff0a2b))) (q (q (w 0x76a28bc2110356 0xf1228cc085036e 0x119a28dc25f04c6 0x59c1c5451d880a) (w 0xa141d1451f82b2 0x116623f84588a43 0x11fe103812f03d9 0x148e015803100b1)) (q (w 0x1192292c4ed0455 0x55c0a7446588ea 0x108423b841a8a4f 0x102620484268843) (w 0xfda213c41f08e5 0xdc1c64529866e 0xcc1c6452b806a 0x1014217452d8062))))) (q (q (q (q (w 0x11a422e440588ce 0x57c0be44238846 0x4bc1c1446782b2 0xe0c21181ec8a5f) (w 0x116e23b845a8847 0x10d621a84710879 0xca221ec39107f9 0xe441db45318562)) (q (w 0x14d616482448a67 0x14de1b783d907d9 0x102e205847307f9 0x7f229cc1b903bd) (w 0x84c0fc453b8372 0x14fe12c824e8a7b 0xd02283c5070695 0x11aa19fc33f0486))) (q (q (w 0xb3c1e8434188a2 0xa0c145805c88d7 0x131e1d584c68a83 0x150e194827d0645) (w 0x76a2a2c1b907ad 0xa241d04547835a 0xc44205843e8a93 0xba417282d48817)) (q (w 0x10fe1c8837e85ab 0xffc2a5c3730789 0x153e07882348a9b 0xf141df81630a91) (w 0x117423484428a93 0x117613583850622 0x146c1e0839b0489 0x7240e581f488d3)))) (q (q (q (w 0x154e19783148aa3 0xfc21a0c341089d 0xf42227c3dd05fa 0x90c13a455587ba) (w 0x13b627683fc8aaf 0x156610080ed0456 0x137a2adc2970699 0x3d411c455d828e)) (q (w 0xbb400c82ee8abf 0x158e10381ea8ac3 0x15961d983410691 0xd2a2b3c29b076d) (w 0x1bc0ed456985ee 0x15b61d584008ad7 0xd9a2b7c37907e9 0xf4a2b8c379021a))) (q (q (w 0x4042b9c3df035e 0xecc23283f68aeb 0xd9c00d824e8aef 0xdcc1f6457986ca) (w 0xf7c0d783d48af7 0x15fe1d284008afb 0xfc211ec4350479 0x11442224435860e)) (q (w 0x11460628328888b 0xe241c3803904e9 0x160e1b983be8b03 0x7622c2c1e1045d) (w 0x14c22c3c1db002e 0x21c17f45318686 0x3e620780f885ff 0x104a206c4770819)))))) (q (q (q (q (q (w 0x11c420a440f88e2 0x105621484168827 0x10e220bc117037d 0x2d42b144298882) (w 0x11de01a814c88e3 0x7f40fb81590299 0x162600280730ac7 0xeda0f3c1e70705)) (q (w 0xb0c235458b880a 0xf4c16283d688d7 0x163e1d384008b1b 0xefc1e281630741) (w 0xff427983148b23 0x164e1038333016a 0x8b22cac3dd0af5 0x8b22cbc201080a))) (q (q (w 0x1bc15c44ed89da 0x166e03a82b88b33 0xfe22c5c58b0459 0xa8c1ea459d88ca) (w 0xd740ec459f8352 0xdcc2a445a187de 0xe3c0c184ec8a93 0xefe1b983bf078a)) (q (w 0x13b60c181ff046d 0x102e1c8826b0815 0x168e1c6815d0745 0xfe22d2c013000d) (w 0xe441d945a788ea 0x11c620484708b53 0xbd22d5c3d907e1 0x8f415245ad802a)))) (q (q (q (w 0xa962738348847b 0xbb22d7c39107ed 0x133c18882470546 0xbb403782bc8b63) (w 0xdd41b245b385e6 0xd922dac249074e 0xeac26a45b78492 0x16e61ab838689ab)) (q (w 0x23417945bb8756 0xe5413683868b7b 0x170610d81008b7f 0xd2a22bc40308ad) (w 0x17161fd85c389c6 0x96e1b6825b06cd 0xd5c2dc827d0b01 0x171e12682f28b03))) (q (q (w 0xae22e4c0bd03f1 0x16222e5c275000a 0x6e40ec458980ea 0xcec19c82448b9b) (w 0x17460d282388b9f 0xfec2e9c3d907dd 0xa5c1a6844b08ea 0xff21dfc373077e)) (q (w 0xcdc103834d09c6 0xd9400d811889c7 0xe9c2a445d586ce 0x92418082f28a93) (w 0xdee1bd82448baf 0xc0618082fd0489 0x15e22dbc3770b6d 0x9122ecc36504b2))))) (q (q (q (q (w 0xfd22edc309060e 0xa0c26845dd86e6 0xddc1fa44d18592 0x178607982348bbf) (w 0xbcc2f1c36103b9 0x8b22f2c08d07ea 0xdbc1b245e78402 0x17ae1b082f08bd3)) (q (w 0xfd41f881dd058a 0x14dc1d945ed811a 0x11d4226851d07ee 0x72c1f145378896) (w 0x17c600f80ac8bdf 0x14fa2cbc5970771 0xb841b245f38032 0x17de1ef83f08beb))) (q (q (w 0x1752292c52507f5 0xadc1eb45f98ade 0x17f61ef83ee8bf7 0x16c22ffc201077d) (w 0x7722d8c43709de 0x1a300c089022e 0x6e40fb46038b0e 0x16a614d85a88c0b)) (q (w 0x181e1ef81b307a9 0xf4a304c04500b1 0x8ca2cdc3d10b36 0xeac2db460b8426) (w 0x4049460d86ae 0x18461ca82448c1f 0x36a309c15d0291 0x173c1924615808a)))) (q (q (q (w 0x1f603e80768c2f 0x6260c4818b0805 0x8cc1b781830769 0xaa42aa418b87de) (w 0xecc1a0834e8c33 0x186e1a083b88767 0x7b230ec4df03ed 0x6a40ec4407880e)) (q (w 0x17be16785ee8c3f 0xfbc310c2cb07c5 0x18960cc82368c47 0x189e00b806f000d) (w 0x18a610683370a0d 0x179a315c035000d 0xe32275c32f09d6 0xd4c2f4462d86ae))) (q (q (w 0x18be0cb83c28bd3 0x18c616582c107a1 0x18c2319c05102fd 0xef40bf463586ae) (w 0x6440be463786ba 0x18ee16082b88c73 0x149e0bf85270301 0x18f61928073063d)) (q (w 0x166231fc10b06cd 0x13c418845998582 0x9fc13a46418696 0x8e2321c38d0712) (w 0x6f40fb4645833e 0x192610e85c08c8f 0x19e070806701c9 0x168a325c3370921))))))) (q (q (q (q (q (q (w 0x9122d1c5b906ae 0xf7c1e9464d84c6 0x844080464f8366 0x1c40fa46518426) (w 0x109c21e465383f2 0xc8a213c20708fe 0x88a23fc2450592 0x1a111c15f038a)) (q (w 0x7240df465580da 0xf5a32bc3d707a2 0x7241eb46598562 0xf5a32dc2b107a2) (w 0x196e158865b037e 0x77223fc54308fd 0x5741e0465d8226 0xdb409281188cbf))) (q (q (w 0x10840f4411986ca 0xe3430983868843 0x198612482448c27 0xd46299834106a1) (w 0xdbc1ec859d0769 0x16122cec3f507e2 0x10640b94585830e 0x198e0b383a28833)) (q (w 0x1996009801506d9 0xbd4177824908fd 0xaec161832488ff 0x40c30f42bb88a2) (w 0x1074204817303d2 0x184628d86108c3f 0xe32326c64d07dd 0xeca333c38904fe)))) (q (q (q (w 0x14fc08c43b38536 0x142a334c1490002 0x19ae1b783b307d2 0x39c33583b3096d) (w 0xdb400c800f014a 0x19a40a28007022a 0xc2c08081b3038e 0xe6411f836f06f2)) (q (w 0x168c1c685d9071e 0xb6c2cd831b0b76 0xf4403a856d0756 0x3e31882f707a6) (w 0xb6c2cd85bf0c99 0x18c4007857f074a 0xe5c1c4400f87a2 0x93c08c4397874a))) (q (q (w 0xfc21ccc2750002 0xa6c148400f801e 0xe2433181f8874b 0x10a4148457f8cce) (w 0x5ec01785a48853 0x7e4329859b82fa 0xa141d045a5826a 0x16fe1e083c50743)) (q (w 0x18c60fe815903ed 0xd9a12dc25b049d 0x4e4293464d86ae 0x9ac14746638302) (w 0xa461358290851f 0xca6194854304ed 0xdaa334c11103bd 0xcdc24a466b8756))))) (q (q (q (q (w 0xe4c1fb4495865e 0x19b610882348727 0x129a0a1c3ad0285 0x1584049466f8722) (w 0x424319467185de 0x19ce02780068213 0xeec150467580a2 0x5fa1ddc28504c2)) (q (w 0x40233bc011002e 0xeb42d2467982ba 0xc9233dc16702c6 0x19fe138867d817e) (w 0x5ea340c03503ed 0x1a0e1ff815d02c6 0x53a342c29b0699 0x29a0a7c17f0062))) (q (q (w 0xe9c1e046878042 0x9ac252468986e6 0x1a3613583148d17 0xc8a347c29f0489) (w 0xc0431d46918182 0xe0609783808c77 0x1352349c32f0949 0x184a34ac26304b2)) (q (w 0x43408581bf000a 0xf5c1ef855d0202 0x1a5e1ab83ab07a2 0x123a34cc37906cd) (w 0x164c0b4816701c6 0xae234dc38f0746 0x1a34ec24f0006 0x1a7234fc24d056a)))) (q (q (q (w 0x1a34ec24504da 0xade2e582b704e2 0x172e0b9818300b9 0x574350c56f0201) (w 0x92c15b85bb071a 0xd5c1d5823f04b2 0x19e2351c3df07ba 0x15e433385bb06f2)) (q (w 0x1a7c35182450d3a 0xf7c1ee83570756 0xd9c00d86968d47 0x16ec0ae810106f2) (w 0x52234bc3570756 0xd9c00d810b0aba 0xd5c1d5810106f2 0x6c0dd80068d4b))) (q (q (w 0x10ea353c3670baa 0x38c267848f08e2 0x91c003807100d2 0x7740df443b8352) (w 0xd8421d80030032 0x4f409c849f0d4e 0x12a435280fb02b2 0x9fc14084a50b06)) (q (w 0x9a4136827b04fa 0xeac12286670d2e 0xd5c1eb83df07ba 0xa061f4849c84ff) (w 0x92c25180070376 0x1a8c1eb827f0492 0x6bc140427f86ae 0x155a21dc35707a6)))))) (q (q (q (q (q (w 0x15b4309869d0636 0xd5c1e883ab0cc6 0x11c40dc800e88e3 0x15e41bc843b0202) (w 0x1c12586650036 0xf4c34f80750946 0xd5c1d5827f07a2 0xb9c1bb824e8037)) (q (w 0xf4431d856d07da 0x9c433380050002 0x6c09f83ab071a 0x97402e424b86ae) (w 0x92c1ee824504ae 0xe24333802d02c6 0x15c4080813f071a 0xeac00d852d035e))) (q (q (w 0x19ec080424b86ae 0x9641bb856f0bf2 0x15741c48667048a 0xeac1ee83df037e) (w 0x6c002800106ae 0xd5c125800f0496 0x484091805c8497 0x57401581010a42)) (q (w 0x91412482b68247 0x41d5838d0cce 0x92c2c683d70036 0x14b4091425d86ae) (w 0xde41b380390b76 0x6c12e813f0202 0xd5c12583d307be 0x146c2b741238756)))) (q (q (q (w 0x4840918395048a 0x16ec080837906ce 0xf7c12e8039027e 0x6c12583d30b1a) (w 0xdea00dc3570756 0x15d408c4123872a 0x4940008145027e 0x13541ab83ab06da)) (q (w 0x454003413f8036 0xf441e9814900ea 0x404125c3df0c9e 0xeac1b6812502ba) (w 0x4fc00d84d506ae 0xdb407f824a84bb 0xeac09f801b06ae 0xc0ed81188497))) (q (q (w 0x4e416283cd0572 0x1354092824b0202 0xeac00d836d0c4e 0x1a138c13f06ae) (w 0xade03a827f882e 0xc442e5841d088d 0x1c1978665001a 0x9b42528271056a)) (q (w 0x16341bb824504f6 0x40c15182b707a6 0x16e4134813f025a 0x4e424d815b04ba) (w 0x4941258101027a 0x13541ab83ab06da 0x6ec08c415b8036 0x4661b6827f0006))))) (q (q (q (q (w 0x4f408c815b07ad 0x4fc12581010272 0xd5c1d5836d024a 0x6fa09ec01b09aa) (w 0x4fe07f81130cf6 0xddc122861909f5 0x4f4333801b09aa 0x1a6a0adc3570756)) (q (w 0x6e424f8119006e 0xab416384a502b6 0x11ac2c683d1027e 0x3fc1bb824507ba) (w 0x6c1b684d50746 0xe3413486670712 0x4661ab83ab027a 0x1c016803701c5))) (q (q (w 0x164c2478399022a 0x127c15482ad094a 0x6cc0e281c707a2 0x11ac2c683e1035e) (w 0xdd41cb81230202 0x13541b681250232 0xe3413486670036 0xd5c09e8389071e)) (q (w 0xddc12241198756 0x1d41e883dd0247 0x4f4333801b09aa 0x46608c83570756) (w 0x199c08c858d0245 0xd5c00d84d5027a 0xdc066401b8756 0xf3403a81c08233)))) (q (q (q (w 0xc40bd40758392 0x76403681c08247 0x65411c413d83ba 0x56e04580ac827f) (w 0x402091c12302fd 0x6fe0d0819b8336 0x18420e0c01b0955 0xfd42df83ef0596)) (q (w 0x92e1be85be838f 0x40212ec3af0801 0x9fe0cc8271833e 0x1e40d483d90399) (w 0x11d406781eb07f6 0x1e6103840d084a 0x1662067c29b069d 0xd0c27b41cd85be))) (q (q (w 0xade1d38582855b 0x18da163c0910cd1 0x3ac3144375874e 0xe5e07d824a872b) (w 0xefa1ccc2fd0bd9 0xeac2d143bf874e 0x10361d5858087c3 0x144220bc0110b59)) (q (w 0x3cc2474425875e 0x111e0e281da8877 0x11c622584750879 0x522267c0350b35) (w 0xe261c483870072 0x16ec01c81570291 0x115c1b84149898e 0xfbc0e481da86e3)))))))) (q (q (q (q (q (q (q (w 0x13560d7835888af 0xdb227bc11303b1 0x9ac1c2425b84b6 0x144603580c6870b) (w 0x7da132c2650045 0x11dc0fb452180d6 0x84407f851708ef 0x6960d282328a5b)) (q (w 0x10022abc08d03b5 0x6ac080455d8686 0xb1616283e28ae3 0x9c2238c4710d09) (w 0x8d411c82130422 0x39c07584a10aeb 0x160607a82348af3 0x119621e84650a65))) (q (q (w 0x7f40fc82190ae1 0x16661d5838a8b07 0x166e0cc819f0ae1 0x76a2d1c1b903e9) (w 0x16b60dc85cd002e 0x8ca2dcc57103b5 0x96429a45cb833e 0x5f212cc2ef05ea)) (q (w 0x9341b5417d831e 0x440ee4535875e 0x13c0c045ed8026 0x6e40d583e28bf3) (w 0x7f401784668c23 0x57c091461383ea 0x18a603580068c4f 0x15c231bc08f03b5)))) (q (q (q (w 0x15c60ed81dd021a 0x84c108810d0201 0x188c1fa463b83b2 0xde4311856e8ccf) (w 0x84c10881010c47 0x123a31dc63b0372 0xff2334c2150af2 0x6840ff83c1071e)) (q (w 0x11d410982110202 0x19a414b834d0896 0xdcc10a848f066e 0x84408081a10a96) (w 0x129a334c3a70426 0x1a5e255867b8036 0xde42bc856907e9 0x129c21e847b09ce))) (q (q (w 0x12aa2b4c3370036 0x19a4254856907ce 0x40410a848f03fe 0x18ec24e82130422) (w 0x15e631083f48ad3 0x194a310c10703b9 0xdcc2ea463b826a 0x108e09784228bab)) (q (w 0xd9a329c0b5091d 0xac423f4669874e 0x97c156447f8686 0x61c116425f84ae) (w 0x1a761c883808d37 0x17c02d8127034d 0x8de0ca8236824f 0xc5234fc1b907a9))))) (q (q (q (q (w 0x44c3414407880e 0x5a40b1805e8d47 0x5dc012813282d3 0x10840b9402582e6) (w 0x5d400481048267 0x6c40fb400982e6 0x50430941058172 0x5de14d853282eb)) (q (w 0x1086116842f0a3a 0x7da217c03d01b5 0x103c00446138172 0xdcc1f7400981f2) (w 0x1a660858698881f 0xae21edc46f07b5 0x40215cc3d70b1a 0x86c2a7446f843a))) (q (q (w 0x1a9607882388b1b 0xa7c2ed85950489 0x8e214fc54d053a 0xb34072454d81e6) (w 0x156e2ad83c28d4f 0x7560b981d503d1 0xada234c2cb08d1 0x107c0ea42b7853a)) (q (w 0x74c09941d589ae 0x754215822903a2 0x17642b741338402 0x8a61c883b483ab) (w 0x96a1dac32f07f5 0x58c1c5441f86ae 0x61c210438b82ae 0xe6c1bd44218402)))) (q (q (q (w 0x1a3a1bdc3c3078a 0xdee1bd829d853a 0x19520f4c12f03d1 0x19740ec81230cee) (w 0x214003439b8226 0xddc18483f489af 0x14be135852e8bb3 0xf02083c1070279)) (q (w 0x67c32441c7838e 0x40233bc2350472 0x1722347c2170432 0x2f42c145c98282) (w 0xfa41f284b88d53 0x1aae19b848e8973 0x1ab60b3815f0d11 0x12aa24cc3e50931))) (q (q (w 0xdcc25b46af87ca 0x1ace1bc836a8d63 0x1ad606b80d103ed 0xc2a35bc2cf0c21) (w 0xfc41f782c904c6 0x5f609a817c8d73 0x1a241c3e90905 0xb2c30846bb80a2)) (q (w 0x1af61b9840f07ea 0x159a23bc47703e9 0xd043424567830e 0x61c25043418ace) (w 0x113428e83b90d7f 0x1b06254829b0d0a 0x186e14d861b0d09 0x128a2a9c26b0aa5)))))) (q (q (q (q (q (w 0x13a426e46c38686 0x61c23244e98d0a 0x6c25484a70536 0x8341f384ab077e) (w 0x4f2362c49d091e 0x1d42f5413d821a 0x155c0ee84e107e2 0x1b1619886c48bd7)) (q (w 0x7e2363c10d0b99 0xc06346c98276 0x86436440c78002 0xa3403381188d97) (w 0xce404080dc8233 0x2fc05d80068d9b 0xdec18385dc8d9f 0xdcc0e3430787fe))) (q (q (w 0x19aa183c307038f 0xc142f5466b849a 0x141430145eb811a 0x1b4601e805a8c07) (w 0xfc2183c3ff060d 0x18442ab46d38c22 0xe66182839907e2 0x190a08cc11901c1)) (q (w 0xa2c02d464387fe 0x1b5e0dc84aa8dab 0x146425183e50c06 0x135e04484d68db3) (w 0x1b6627d86d9093d 0x1b6e1c8829b0aed 0xdcc1ec86dd8952 0xc1427083f106de)))) (q (q (q (w 0xdcc2d484a88dbf 0x1a4c36f46e186de 0x70236fc4a70686 0x127436f86e387ce) (w 0x1b7c1cc849e8dbf 0x119425a46d98db2 0xfa425b84c70536 0x3ac36246df8972)) (q (w 0xc142b7868f091e 0x13ec1a1849f094a 0x1672362c6d90936 0x61c1c8850705ee) (w 0x3ac1df84a90a0f 0x434347848f0d56 0x12ac00d85cd094e 0x16760ff84a307ca))) (q (q (w 0x1672249c4990925 0x1b1436c849b0732 0x59406e4399893e 0xc1c2544165843e) (w 0xc1e24d8183030e 0x2842ed803f00b1 0x12661ef840e807f 0x176c1fc838f056d)) (q (w 0xdcc20783f507b2 0x10841a38532856f 0x11f415b84a9087a 0x4bc100861f08da) (w 0x13ec255801b094e 0x126c25183e5060e 0xa7c25442b78732 0x4bc0998183030e))))) (q (q (q (q (w 0x1b8c1f384a70956 0x79415b85eb093a 0x4ce250849b0732 0x40214fc3cb07dd) (w 0xf9c24e42b782ae 0xd1e1098100860f 0x1ac21ccc3430965 0xcbc1ec836f0db6)) (q (w 0x128c25a84ff09c2 0x9c2259c4b907ce 0x16342a7823902be 0xf9c1cc84a284e3) (w 0xe6625584b30972 0x12ce0e281cb07a5 0x4cc07a85d10265 0x9fe13f82388b3b))) (q (q (w 0x1b7a138c2710265 0x13fc25183e90c96 0xe64138822107be 0xe7c0a581ff0306) (w 0x4cc11a823902be 0x15d409980f50b3a 0x1b84253414b8266 0x4cc07a814a84e3)) (q (w 0xe6610986248297 0x187c23681770951 0x60c253849f025e 0x3d411a823903fe) (w 0x1674099814b0936 0x19b41a382348297 0xd1e07a857482ef 0x52a2bac08d0945)))) (q (q (q (w 0x12ca0a5c133068e 0xd1e25184b906ae 0xd1c259c6450201 0x8e411a815f0296) (w 0x72c27f43478266 0xd1c25982350973 0x4cc11c823502be 0x12ce371849c868f)) (q (w 0xd1e09980f5068d 0x1aba2cec0f50c89 0x52e0a584a30036 0x52c2ab81c50201) (w 0x4cc2af834702be 0x1a0a5c1330b02 0x16740a543478a0a 0x192411a41338266))) (q (q (w 0x157e07684808297 0x16061ff85f50add 0x3a624080e9091d 0x166c0ed85210c05) (w 0x5742dd45eb8466 0x1b0c252415d8c5a 0x12a435586848b77 0x129c0a484aa8beb)) (q (w 0xedc1a883e5071e 0x12a435582f90536 0x60c0b681330902 0x17d4226851d0b76) (w 0x123c03c81008293 0x112c197849f0ca6 0x6940cc81490bea 0x8d411980e70bc2))))))) (q (q (q (q (q (q (w 0x8d203cc5eb0b96 0xe2413b414981ce 0x1403583a3064e 0x25435c82430582) (w 0xddc171830b068a 0xfc41f7835d081e 0x72c28681db0b0e 0x6961ff80ff038a)) (q (w 0xffc2fa86ab0ab5 0x12a421e84a684ef 0xf9425586ad098e 0x112c23a85bb0d56) (w 0x57c10e81ff04ee 0x9de03c815902ce 0xd3414b83c30be9 0x129a160c32f07fe))) (q (q (w 0xc5409782690a3e 0x13bc24f865303da 0xb0422984490812 0x57c0b38277065e) (w 0xffc0d28101043a 0x1e40ff816d0266 0x3a20d2c0790ca2 0x5b409981a50c92)) (q (w 0x67c2a641a580f2 0x15a411041ed834a 0x69407d80fd03da 0x20a03cc4a100f2) (w 0x69606d80e105a2 0x17420f6c0f30c49 0x584071427781e6 0x7b20b0c21d0466)))) (q (q (q (w 0x24400341ed843a 0xb461af84008583 0xd7e11280790b1d 0x14b209ec0fd0279) (w 0x166c30543898356 0x84434080068747 0x123a108c1ab0a2e 0x14cc27181830a9a)) (q (w 0x129a28bc4a90722 0x89403c85170ada 0x1474254829b093e 0xa6c1a78517889a) (w 0x3a21afc35f0952 0xd7c28fc0e70cee 0x145c342435f8132 0xbdc1fa83730952))) (q (q (w 0x3cc33b435f86be 0xd7c19b848f0a2f 0x92a1afc0990a3e 0x18aa0d0c0fb0342) (w 0x7dc0fa81db00d6 0x1ae0dc85ad0ad2 0x10f41ec81ff0315 0x112c28e847507ee)) (q (w 0x123c19b834b089a 0x163c25483910a2e 0x89403c856d094e 0xe2415383e28317) (w 0xcac349848f0d22 0x92e1ec83f70a52 0x92c23c851d0b51 0xdbc1b984a90722))))) (q (q (q (q (w 0xbe425183f507e2 0x15b4253818b05ee 0x1ac112807902da 0x45c003406b86be) (w 0x4040ec8505020a 0x8c40cc819f0b36 0x1ac07380e9042a 0x11ba035c35f0132)) (q (w 0xb441f740998b1a 0x14fa082c3df0a1a 0xf2c1b4801905ca 0xde40ee81d907de) (w 0x153a00cc10d0ade 0x2142a340998132 0x6660cc82208317 0x1ac24080190131))) (q (q (w 0x8e408281988033 0x1e400c80f5046a 0x660358481044a 0x128a04cc3050bc9) (w 0x12ac04c810587ca 0x120411280790032 0x8542f0401980d6 0x40430082108133)) (q (w 0x15a428c8231033e 0x6424080f50732 0xa140b4401980d6 0x992035c39f073a) (w 0xeac316412b8256 0x66605e86ca82d3 0x16020aec3ab02b9 0x1b4290421186f2)))) (q (q (q (w 0x8861d7839a842b 0xdea112c3a70ba9 0x27c01f424b833a 0x27e1d385fe807f) (w 0x109a132c6af0945 0x6dc00342a7816a 0xd7e1d6840085a3 0x41a1bdc32f0695)) (q (w 0x63411940fd81fa 0xc7e158831e820f 0x123c2528333054d 0xa9e254849f094e) (w 0x1a320a7c14f02f5 0x2d4198868509e2 0xe6e0db86368713 0x14220cac1950441))) (q (q (w 0x157c250439d811e 0x109e35f817287c7 0x11be25d80ed0909 0xed2284c4e7019d) (w 0x10f21dac32f0b86 0xb440fb450d865e 0x106620c822c8a2f 0x292290c40509b9)) (q (w 0x36a294c07b01de 0x3ac247452d81de 0x2e400340eb8942 0x17ea2a3c0eb0a7f) (w 0xb4c071454d8376 0xe400282ba85a7 0xf5a01cc51703f2 0x129a28bc07100e6)))))) (q (q (q (q (q (w 0x2f42a3455b8d1a 0x11ac19e454781d6 0x7f60a081fc8ad3 0xaee00280c50575) (w 0x160613780c50649 0xe5a2c3c6610559 0x8941b986690242 0x163605881ea844b)) (q (w 0xbca2ddc27d04e5 0x10f200ac0150022 0x13bc34644ed89da 0x9ac32984068b87) (w 0x10f4152847a880f 0x128410084a90536 0x79c34642a5894e 0x79e22c84ef04d6))) (q (q (w 0x101a23dc4ed0a65 0x90419e4407825e 0x165419e423f847e 0x15a2120c5490506) (w 0x103620683570512 0x91c14744ed8482 0x11cc17684370ad3 0xa6c205843d0546)) (q (w 0x47c12a83708b97 0x118c29983490b52 0xe440f3829b0892 0x80c10284c50986) (w 0x172c254411f8402 0x16a412385e88407 0x116428e828f06fe 0xa6c2398479086e)))) (q (q (q (w 0x816135843d0722 0x129c10183ff0952 0x13b4195840d023e 0x10f4279868c823f) (w 0xfb41ad83d08407 0xdfe33784a884ab 0x15bc19f80f30295 0xa9208fc4a5023e)) (q (w 0xbdc195840d0a92 0x47c164833d0506 0xa961c8852e8297 0xd242248459094e) (w 0x97424d84a90536 0xcfc17b832b04ee 0x10340a5811f094a 0x9de135843e8297))) (q (q (w 0x129c1bf81e70409 0x12a414d83490892 0x197424d41e787fe 0x15240f384a48693) (w 0x52c19582f709a2 0x29a08fc40d023e 0x12a20a5c07b010e 0x95417841e78536)) (q (w 0x11e6097845c84ab 0x7aa11bc0e7046d 0x167c18941eb8ca6 0x114c204865303d6) (w 0x129a0f5c44909de 0x402262c31104d6 0xe9c1cb44ed826a 0x13ce2e4861c872f))))) (q (q (q (q (w 0x158a297c1150c65 0x24429c459f89be 0xd429f4539822e 0x15222e5c5a30c0a) (w 0x904164833d0506 0x172429f84f28483 0x152614d84cc89e7 0x118c34282270a65)) (q (w 0xa6c22f845909ce 0x9c2e18462844f 0x10540c481310a66 0x10fc1c1835508aa) (w 0xa6c1058209044e 0x12fc13582050722 0xebc0b684bd0976 0x4c600f80ae804f))) (q (q (w 0x441bc84ed0301 0x93408a82f106d6 0x8643504189875e 0x626303818909e6) (w 0x6241aac3c907e1 0x4d40c7816a8313 0x45429a83790202 0x42c359441589e6)) (q (w 0x86420a4455875e 0xa2c30384550202 0xc0416d82e10512 0xf1c013825d0312) (w 0x4541b641898656 0x1a6208ac3af049a 0x13cc10c8101075e 0x9c0c4864f022a)))) (q (q (q (w 0x90408f83c70656 0x89c2324027867e 0x126c13b81870536 0x45625e84bb097e) (w 0x7d40fc80bd09bd 0x14141e583f28313 0x184c0034227829a 0x624113813b09be)) (q (w 0x454176835b0ac2 0x90419f802706a6 0x122a0c4c32b023e 0x130c25a84cd0b0a) (w 0x10cc22c8227870a 0x39c1a584530892 0x2f40fc81a5025a 0x105617b8353000e))) (q (q (w 0x1522276c0bd0a7d 0xa5614a829304d6 0x12a4279c37f0681 0x14d60d280e70942) (w 0x55c07d80230a81 0x6f402981fb029a 0x126c2768535000a 0xa2c18286070656)) (q (w 0x34402d414d8602 0x129c13b84a881a3 0x39c1a5844908b2 0xbd400580d1034a) (w 0x534001824d082e 0xc1418084d10516 0x8fc303818905ee 0xcfc0138353022a))))))))) (q (q (q (q (q (q (q (q (w 0x536195811f0482 0x7da0c4c45d094d 0x171c00a800b01a2 0x11241f1834a847f) (w 0xc4e058831309de 0xc4c0fd812d0311 0xd1c11f82f7060a 0xf3c19e82830516)) (q (w 0x53415182b50586 0xcfc0138353022a 0x536195811f0482 0xf2c015841504a9) (w 0x1c04981b3079e 0x13b432381f703f2 0xa0c36a41898b96 0xb3c1e5833d0d6a))) (q (q (w 0xbc4005801107e2 0x47c1a98115049a 0x89a008c3550656 0x156c05881f9025a) (w 0x112421984ef08b2 0xbdc1f1834b08a6 0x126c0c485390022 0xd4c08a814d0266)) (q (w 0x47c120833f004e 0xf642e240118656 0x91c14a414d87aa 0x24c01d82f5009a) (w 0x5340de84df03de 0xd2c224843703fe 0x130c34d84cc8313 0x624151864104d6)))) (q (q (q (w 0xf8c1a584530866 0xa7c0a6418983fe 0xc140c482db07c6 0x7fc2dd856f05ee) (w 0x126c1bc80d901aa 0x86410b81010d8e 0xcfc1a981150022 0x9c195811f0482)) (q (w 0x105c2688126829b 0xffc2b183cf0ac2 0x4126810f06d6 0x35c0808379029a) (w 0x35410b80d90432 0xcac1a981150022 0x9c19f8241023e 0x4cc18285b08023))) (q (q (w 0x14cc1a0846308de 0x9ac0c3829b0722 0x12f425d84bf0936 0x35e1e683f081ab) (w 0x7e426f813b0d41 0x35432784ed03ee 0x35c0fb40d98656 0x171c00a800b01a2)) (q (w 0xa2c14180d90ac2 0x1a82005c32b01aa 0x35400582190c9e 0x664080400b8656) (w 0x366276859e802b 0xbc41e680d10ac5 0xdb41f88017001a 0xcac06a824d0cca))))) (q (q (q (q (w 0xffc108801501b2 0x193c14582830016 0x22005c32b01aa 0x1a6c0e1815503a6) (w 0x360c384e90682 0x341b485690985 0x12a414d84270206 0x1124219841d086e)) (q (w 0x46c1bc834b08a6 0x4b409d80e70202 0x13b400281f9034a 0xbdc24d864f01b2) (w 0x13c42ad400d860a 0xbdc05883e30696 0x40c138836881a3 0x36426c842681b3))) (q (q (w 0x113420e851d0952 0x694073834b08a6 0xc126849b01a2 0x193c145832b001a) (w 0x130a006c30505ee 0x11d4254869b087a 0xd2c229844b0866 0xc1417b849b07c6)) (q (w 0x354005800d03fe 0x9c008846b067a 0x90419f811f0656 0x26424f400b894a) (w 0x2e19f811f0016 0x13a2006c2db07e1 0x2a008c0ed03c2 0x48c26f400b881a)))) (q (q (q (w 0x26634584a6804f 0x34630280350b45 0x77c163808f000d 0x103c1b9857881ab) (w 0x3b631085b881b3 0x43e1ff86270821 0x12942538407093d 0xedc0aa8370822b)) (q (w 0x8341fd411b8772 0x49e09a816a823f 0x126a0a6c03d01b9 0x6260c181558442) (w 0x14520d2c22d0d36 0x11407b408f811e 0xb6411e405d80ba 0xcb41a641d3857e))) (q (q (w 0x11409341df8532 0x72416241278432 0xa820fdc1db05de 0xb941fa422784f6) (w 0x8fe1d48638847b 0x5ca120c0c10b05 0xe9c2a5411d823a 0x17602e806082e7)) (q (w 0xfca004c11d0011 0x1344057411d83f6 0x134403141fb81ba 0x1426740a7814e) (w 0x9c6106869a84ab 0xca214ac04f02f9 0x8fa037c0c300de 0xf520c8c1910cbe)))))) (q (q (q (q (q (w 0xfd211fc1cb038a 0x5ea14fc1dd0be6 0x18215fc3bd06ba 0x372030c051003a) (w 0xe2425342c780f6 0x123c24f84a9094a 0x13241f484b4859f 0xb96099830a85b3)) (q (w 0xc5217ac32f0d09 0x190a05ac0b50662 0x44c2e6431386ae 0xd1e2028566865b) (w 0x1406185890651 0xd1e1a3869a8187 0x2a21a5c0ef0d0d 0x36a02ac0ab00aa))) (q (q (w 0x3d403140ab8172 0xb9617182e486ab 0x39c1f1859b0471 0x2440dc82648473) (w 0x61c299409185a2 0xc042ed809484cb 0x1adc169861085a3 0xe26106850685a7)) (q (w 0x13c04881410849 0x1b4a0a0c49b0122 0xf406d8081013a 0x8d411c80eb017a) (w 0x12a211cc09101ce 0xb7c22843a98c36 0x4062803905bf 0x4a415b85828073)))) (q (q (q (w 0x2f40d581b90cce 0x4ec0b543b78122 0xef61bc81008773 0xe419f83b70772) (w 0x9f4145828905ca 0xfc416882630592 0x24400081b70d6e 0x6ac333814102da)) (q (w 0xb3404140398372 0x38c07083f10146 0x20e0d581b705a6 0x28e0dc81ab0c45) (w 0x8cc1dc80f700d5 0xa424a83a90306 0x2340fc802f018a 0x15d2071c13b06de))) (q (q (w 0x199c07180950d5e 0x10404140e38002 0x28c08080e3017a 0x6ac0db81b90072) (w 0xe611c86bd0122 0x172020c1e70aed 0x4cc1c5812b0466 0xde42b683ab0202)) (q (w 0xdc2cc83bb02da 0xe40a381f9005e 0x40d581b90cce 0xaea01cc1410122) (w 0xde4354833f05be 0xb24131827d05ca 0x17bc1f883ef05a2 0xd0c04a40838002))))) (q (q (q (q (w 0xb141f840958266 0x2542c0832305a2 0x3ac36040958002 0x7bc0418095092a) (w 0x5040b6803903e2 0xdbc0db80910d7a 0x20e0d581b90cce 0x199c041853d0779)) (q (w 0x6ac01c81f103de 0x1a4c36040838372 0x20c31185828123 0xe40f781f10356) (w 0x2f40a640398372 0x89a041c0e701d6 0x1a4c279409584c2 0x162051c4a90942))) (q (q (w 0x61c11440e381ce 0x15fa07bc4cb0992 0x4ae1ff81470a56 0xe40768113021d) (w 0x43e01c81dc81db 0x9c20a0c0390ae1 0x124c28580f7080a 0x24207bc6af06de)) (q (w 0xdbc03c80f70686 0x6e433380eb0936 0xd7409583a30356 0x6640d581b90cce) (w 0x77435e80ed0282 0x157400540398072 0x6424d409187fe 0x6c1bf4019832a)))) (q (q (q (w 0x1abc216847507fa 0x128410683bf0666 0x11a42df40ed8666 0xe9c1b9840f0bba) (w 0x13ec00d81a50952 0x8b40c186af05ae 0x6e07684a1041a 0x34405c85ad000d)) (q (w 0x123c35782190c0a 0x63c24d40ed8036 0x92c1ee840e81ef 0x3b424e412b874e) (w 0x15ac15c40ed87d2 0x1aba0a0c1b90a8a 0xd5c3574195865a 0x72c20784968333))) (q (q (w 0x10640808187042e 0x4b40ff8103021a 0x11dc24d853b0b9a 0xfca0d5c6af0372) (w 0x1544223857d039a 0x1734086835d0202 0x66423b81ab03e6 0x50435781b9032a)) (q (w 0x3b414082d70d5e 0x6e250801b061a 0x96c00086650cc5 0x127a076c113075e) (w 0x146c185401b8036 0xe9c20785dd0596 0x43e08781d88283 0x4ca0cac215000d))))))) (q (q (q (q (q (q (w 0x67c118419989ee 0x6e61a1839c8357 0x19320e6c343063d 0x3d40d541f18756) (w 0x6861d381a08357 0x6520f9c3af0a5d 0xebc31f40d181a2 0x1be002806e832b)) (q (w 0x3620fcc3a7057d 0xe9c11240d981fe 0x816197820481ff 0x1a240b9812b0741) (w 0x7f606281fc842b 0xc52112c3c905d9 0x72c1f842278852 0x8c61c884e28453))) (q (q (w 0x9ec13942398536 0xe3c317849a84c3 0x89c2c98115052e 0x127c329826b040e) (w 0x125425284a7091e 0xb6c34f849e822b 0xed41ec83f103d6 0xd0c252833106f6)) (q (w 0x123c00c84a1041a 0x11d42d5811e83d7 0xefc25442078896 0x7ac17b82070d0a) (w 0xcc400c84a1041a 0xd0c252848f01d2 0xf642bd84a883d7 0x78410385250d0a)))) (q (q (q (w 0x5ca103c49d041a 0xd342548297037e 0x81c25085f70d0a 0x123c074833103d6) (w 0x81e2408343094a 0xfb40e983d90725 0x156c26286e10166 0x147423a84b3094e)) (q (w 0x1124226844b09de 0xf1c17b82fb040e 0xd0c252848f0662 0xf02059c1eb0902) (w 0xe3c1bf84a1037e 0x181c2e983f7023e 0x131405a82a3093e 0x147423a826b0dc2))) (q (q (w 0x113422584a709de 0x2cc1bd84b30892 0x123c074833103d6 0x2ce1a183ff094a) (w 0x392011c02300b9 0xa606680c90052 0x9a02ec16501bd 0x9e08581950252)) (q (w 0x2d61e883eb05e1 0xd9405a82db01ad 0x5405940c987fe 0x137a00ac21109be) (w 0x4041ff8133052a 0x540998027002a 0x5c064401587fe 0x541ff824d06da))))) (q (q (q (q (w 0x110c28e86e0802b 0x129433d826b062e 0xb9c1b286310162 0xd0c1eb82a307fe) (w 0xd941b681250202 0xffc00a83d705ce 0x19ec34986dc802b 0xf4c1ec836f06e6)) (q (w 0xd0c1eb82e706ca 0x1d4006401787fe 0x772013c015002e 0x1d61ff836d05d6) (w 0x326170836107e9 0x32405ac0b506c9 0x5c1ff807503ae 0xffc05a4075804e))) (q (q (w 0x35e10e80b2816b 0x2ca074c1390625 0x154146805701ba 0xffc34185270092) (w 0x1261a182790122 0x28a02ac343054d 0x12c06e816101ce 0xd0c024849b00aa)) (q (w 0x8cc01140498122 0x55c0ac813300a6 0x57418980e9012a 0x3241b383730092) (w 0x40412280b505c2 0x1a403682110b6e 0x195c00180050a2e 0x5400b802700ea)))) (q (q (q (w 0x5630c834307fe 0x33200bc26709a5 0x4dc0c04023805e 0xffc0c840278a4e) (w 0x9e1ff80268093 0x6340bd81590465 0x3aa025c3ff0266 0x1692029c0e701c2)) (q (w 0x15608083ff031e 0x2ca034c3570029 0x1d61a180a303da 0x1d4073839907c5) (w 0x4cc24d8069081e 0x541e5810100aa 0x4c14a800680ab 0x2cc099846702f6))) (q (q (w 0x88c0f781bd07fe 0x40402a82130432 0x15609980b28027 0xd8c17883050165) (w 0x14440af82b502f6 0x4d40ba81f5000e 0xd0c06383ff00aa 0x5408080130c62)) (q (w 0x126c1a180a280ab 0x15410c81f5026a 0x1a408080130256 0x15608080130a06) (w 0xf8c099805102f9 0xffc07383990a8e 0x40400980550c62 0x40406b81068027)))))) (q (q (q (q (q (w 0x12c1ae83f480ab 0x540808055060a 0x15609783848097 0x77c05b825303a5) (w 0x156c1bd8479069a 0x117c22284e70d26 0xf1c24f84a700aa 0x126c1ab8353094a)) (q (w 0x4c00a83430096 0x7b400984f48097 0x12e080804b01ce 0x19c0708255000d) (w 0xb3a02ac0ef008a 0x63c0f980550256 0x3ac0f9805480eb 0x63c04883ff00ea))) (q (q (w 0x404009804b0266 0xd7427040558686 0x63c02a815902f6 0x4cc00a810107fe) (w 0x156202ac01506ae 0x127c250848103c2 0xe3c03ac49d0d26 0xd0c02a804b0026)) (q (w 0x1c02b8066812b 0x7e41ba812302b2 0xf041e1804506ba 0x15e0c781f3022a) (w 0x15c03ac37f00e9 0x4c04883ff012a 0x4041ab80550096 0x1d202bc343002a)))) (q (q (q (w 0x1340bf835d0092 0x15402583ff00ae 0x4040c783570026 0x12a2024c0150686) (w 0x128424080110256 0x12424d849d0d26 0x12c02a81010686 0x81404f84a88023)) (q (w 0x127c250867b0402 0xd0c1f184a50d26 0x48c35d404987fe 0x13f401381bb031e) (w 0x4cc1ff83570226 0x12c0088049011a 0x4600a81010026 0x4e0c983ff0211))) (q (q (w 0x52a013c0870a51 0x68c00840498606 0x12c14e83c48097 0x44227837d07fe) (w 0x115417083f48097 0x28a02ac01106f2 0x126c034834307c6 0xe5a02ac0550266)) (q (w 0x4403480550346 0xd34073847a8023 0x1164273846308e6 0x12a4349827708be) (w 0xd0c252867b03ce 0x54025801106a6 0x5600c84b28023 0x42006c00d07a9))))) (q (q (q (q (w 0x3cc059404b87be 0x17dc16d823f046a 0x12e02584ff0022 0x37a02ac08700ed) (w 0x12cc03a40298052 0x6cc27f83ef06e6 0x4402583430392 0x15e16d85f68097)) (q (w 0x441ef804b0019 0x15f402b8010801b 0xe32006c011001a 0x1a008c3870cf2) (w 0x3a025c18b09b6 0x17e2007c3df0ae6 0x18a41774057828a 0x64c08040698ac2))) (q (q (w 0x1ec0554075831e 0x14400e860880ef 0x246019828c80a3 0x5ca04ac5310015) (w 0x66a04fc689050a 0x1a5412240a38342 0x8942da40b38c6a 0x342c8824504ae)) (q (w 0x15ec122860d074e 0xdcc04f83010b2a 0x12ac006858e813f 0x2d61f484a307ce) (w 0x50c0db85ed0ce5 0x130205bc4f70226 0x58c26340c78032 0x88409482b70202)))) (q (q (q (w 0x13dc08981f1035e 0x17b402b86548193 0x13dc1d7811303ba 0xb040ee40d7884a) (w 0x35c0a282b7035a 0x13dc05b811301fa 0x32406382210192 0x128205bc019095a)) (q (w 0xeac20f40c78032 0xce418085868193 0x196425540d78676 0x3fc2fe835881d3) (w 0x32a079c01906e6 0x121a065c00d018e 0x4cc28f40fd8abe 0xf8a07fc13307c6))) (q (q (w 0x3427d41078a3e 0x8840d780748213 0x3fe07f810909ee 0x12aa007c357001d) (w 0x6bc25541098562 0x47e0da84aa822b 0x12aa091c3df0955 0xd5c255412587aa)) (q (w 0x4d626f84aa8257 0x12aa09bc3c706b1 0xf1c15e4139879e 0x52e15484aa8287) (w 0x12aa0abc2af0955 0xf742554161856a 0x5d60dd84aa82cb 0x12aa0bdc5010955)))))))) (q (q (q (q (q (q (q (w 0xf1c2d9417d8a62 0x62e2ca84aa82ff 0x12aa0c6c2ad0955 0x196c25541918bee) (w 0x66e1f084aa832b 0x12aa0d0c3c70bdd 0x195c25541ad8b5a 0x6ce12f84aa835f)) (q (w 0x12aa0dac47f0955 0x5a425541b78ae6 0x5760ae84aa82d3 0x12aa09ec3c70279) (w 0x145c25541bb8a9a 0x2e00584aa837b 0x12aa0dfc1cd0955 0xf1c06c41c98b0e))) (q (q (w 0x73629d84aa81b3 0x12aa08ec3c70239 0x8fc25541d78bfa 0x7ae24c84aa83bf) (w 0x199a0f7c2150955 0x34425541f1878e 0x7d62aa84aa81a3 0x12aa04ac0950955)) (q (w 0x2cc255400d801a 0x27e04f84aa8167 0x12aa064c0c90955 0x32c25540d781ae) (w 0x3fe07f84aa8197 0x144a007c00f0955 0x42419441f981de 0x81e1d986b0840b)))) (q (q (q (w 0x19e03380cd01c1 0x3361068337077d 0x87a0bbc59d02ed 0x169c216421182be) (w 0x6f403681b48427 0x4da036c19501d2 0x3a6003825b028a 0x4f209bc19d0281)) (q (w 0x4860d38121021e 0xb6016803701b9 0x3aa09ec0ef0299 0xa2016c0e7005a) (w 0x164141819f0b82 0xbc02181ed00b6 0xc0c07880bd017e 0x4040cf8354805f))) (q (q (w 0x36c0fd821b043a 0x2841818043005e 0x24c0788097013a 0x24a017c0190002) (w 0x10e00c8001003e 0x3c40218649085d 0x2bc00c80010126 0x64000809301e2)) (q (w 0x6ac0804043805e 0x24c021807f03da 0x1a92021c0190002 0x24c0218649033e) (w 0x4c2021c0190002 0x153c078864901a6 0x4049802f0086 0x63c09340018032))))) (q (q (q (q (w 0x1a2407980a2805f 0x24e13683008087 0xae01a802b0a59 0x12c204bc3e70195) (w 0x15b204bc097018e 0xd1203cc0b700f2 0xaac03e409d801a 0xcf4161825880fb)) (q (w 0x28e09581d48143 0xffc086829f06d5 0x342b640af86f2 0x2de2ef8244801b) (w 0xd3a065c1650249 0xdc2bf40d385f2 0x51c1d581690256 0x3c61a18204806f))) (q (q (w 0x152079c08704b1 0x14000412582c2 0x15e1d680568003 0x452093c23d08ad) (w 0x66404282b701d2 0x2bc300865d0442 0xd0c1ff84250226 0xe40fe40e98266)) (q (w 0x4cc26d8519000e 0x50608483228263 0x185a0a2c30505dd 0x3440ed414d817e) (w 0x19fa0b0c6d7035a 0x4ac0d741958686 0xc1426b80a8833f 0xf9c1f2849d0946)))) (q (q (q (w 0x80c253819b01ce 0xec407583e30102 0xc340028275065e 0x1854080419b8486) (w 0x32a08fc11f00e2 0x204073811f02ae 0xbfa065c0eb07c6 0x32c1f284a3012e)) (q (w 0x127c0cd81ff0402 0xf4003409787c6 0xf8c073805f00c2 0x1272030c67501d6) (w 0x6740f340cb81aa 0x49c310810081ab 0x64090850f05d6 0x12a430d836f060e))) (q (q (w 0x47e0c18343013a 0xdcc0f882e308ad 0xc1c1a1809d0bba 0x47e1a1809d023e) (w 0xa4c14781710049 0x104c08d82510bce 0x4cc24081e301f2 0x8b40e1816d0012)) (q (w 0xdbc1fa82e30692 0x27406c84a90c36 0x10cc0a88343094a 0x112421b8453083a) (w 0x73c1a6844d0a3a 0x31a012c0190942 0x10cc1838025045e 0x47c06a834d08a6)))))) (q (q (q (q (q (w 0x1a4c0c18343013a 0x13941fb40258686 0x15ec1c7829707b2 0x92c17e868902e6) (w 0x1a4c01283ff038e 0x61c0aa40d58686 0x6425080d50952 0xd0c04e8307004a)) (q (w 0x7fc01c850481ab 0x43c1168117000e 0x114c24f84330736 0x354252834d09d6) (w 0x27418380c70d26 0x5cc0f340398686 0x960128039052e 0xc1a01cc1970935))) (q (q (w 0x151c0fb40c78032 0xc073866d0362 0x2ac02380488007 0x404075801f00f6) (w 0x39c31d8003046a 0x402001c133004a 0x1c03a801300a2 0x14609980e701d6)) (q (w 0x292055c0e7046a 0x1c03f808b003a 0x39c055866d01d6 0x3aa001c003004a) (w 0x39c00185c902ee 0xc1a001c133004a 0xd0c04e804b8096 0x1272052c13300ea)))) (q (q (q (w 0x13c0c083e70226 0x2741ff80a50056 0x3ac03a807f0686 0xae0128133046e) (w 0xd0c04e804b0265 0x40400f80488097 0x3ac0738045008e 0x4cc11b804b00a2)) (q (w 0x177425440a5804a 0x1294181833d012e 0x29c00f852d0162 0x19c03d802b010e) (w 0xd0c0738003014a 0x8dc075804b00a2 0x32a04bc0250266 0x5ac02f817907ce))) (q (q (w 0x40404b82890506 0x19c0538071003e 0x21c03d80a50a5a 0xd0c04e804b00a2) (w 0x4cc11b80eb01ce 0xe01580250006 0xa0c01080810489 0x18407180db00a6)) (q (w 0x1401e804f04aa 0x8dc075802b0006 0x4cc01280e707fe 0xc0d083f08007) (w 0x161828343013a 0x37400f807f0201 0x13c073825501c6 0x1d2015c0eb007a))))) (q (q (q (q (w 0x119c182802b0452 0x4cc01283ff009e 0x39c09f80050006 0xa002c133004a) (w 0xc1405440038972 0xc028808700f6 0x31c075800501ce 0xe0128343013a)) (q (w 0xe00181070049 0x60458001000d 0x9c00083050159 0x6073851f003e) (w 0x600086490291 0xfc41b783d90081 0xc141fa84a906fe 0x127419b84b3016a))) (q (q (w 0x4247851f0032 0x1613786168003 0x96000830507c5 0x56c000801d07c5) (w 0xc14073800107c6 0xc8200ec00107c6 0xae00182b30176 0xc015867d000d)) (q (w 0xae00080eb003a 0xf9c24e808d0bad 0x1c2e780bf012a 0x3ac1f1801d0006) (w 0xd2a020c02b0002 0x21c03d85cf0606 0xf8c015833b0082 0x842015c00101d6)))) (q (q (q (w 0xf409e80e100fe 0x10418c82ec8083 0x8402d805904ae 0x9bc3668303048a) (w 0x39c001803d0066 0x12e00080eb07c6 0xcec2e780210091 0x37c0e2805c809f)) (q (w 0x1ec1598055009e 0x74073804b000e 0x1b3c00080eb07c6 0x7400080eb0056) (w 0x110434983108057 0x12e147826b0872 0xa0c14382c70285 0x4f4003404f8486))) (q (q (w 0x914050808f0102 0x740738003009e 0x41f1808d01d6 0x90c2ee82a080a3) (w 0x3402880730286 0x129414b804b094e 0xa8c12b82470056 0xc046814505ba)) (q (w 0x67a028c00107c6 0x127404382e907ce 0x15600083e300a2 0x90c02780730285) (w 0xbbc00685dd0542 0xf8c073800300aa 0xac012825701d6 0x10f4254400d8002))))))) (q (q (q (q (q (q (w 0x110423a8553061e 0xa3c0258439016a 0xa5c100800d094e 0x91c01584a5093e) (w 0xbb2006c051093a 0x16f2025c0030296 0xf9c025404f8006 0x13c05a849c80a3)) (q (w 0x1a5a02ac00107c6 0x80425486930816 0x15401584a502fe 0x9417682a3093e) (w 0x1274028800d0006 0xf8c0068025009e 0x3600084a10002 0x18c02d80230081))) (q (q (w 0x39c0544041807a 0x3ac182807b010e 0x178c08e40518002 0xf9c24e808d009e) (w 0x13e001802b0016 0xbbc0a180810151 0xac0738003011a 0xc1c000805101d6)) (q (w 0x10604d804080ab 0xe2025c2d50095 0xa341c7806b0846 0x72c054804b048a) (w 0x57c253810104d6 0x17c0b4801f0042 0x8c01a81ff00b6 0x37401680290162)))) (q (q (q (w 0x129424f800d01ce 0x144003803d0056 0x13c00080eb003a 0x39c020402980aa) (w 0x144003802b001a 0x3ac014804f003a 0x24402f402d8002 0x17c4080821102ce)) (q (w 0xb41798249048a 0xf4001800d01ce 0x13c00e8051000e 0x3ac014808100fe) (w 0x58c08c402d8002 0x7c0108101048a 0x14c011805b00be 0xa403f8081005a))) (q (q (w 0x3ac003803d009e 0xac00e800101ce 0xf8c1828051001a 0xcc368400d8002) (w 0x173c00380210366 0x5040be854301e6 0x39c00180c10212 0x407583e3003a)) (q (w 0x2c0704021801a 0x39c05e803d0047 0x1ec0924029801a 0x7400381350172) (w 0x407583e3001a 0x16c14e80368057 0x40400f81690066 0x39c0148219042e))))) (q (q (q (q (w 0x51c01e802107c6 0x3400080eb0056 0x20400580828053 0x3401083e30052) (w 0xa600080eb0056 0xc0c1228249002d 0x39c031828d0252 0x40400f80830102)) (q (w 0x2c0298219042e 0xac01e80bd0042 0x41f1800d01d6 0x10e423a850c802f) (w 0xe7c00b82970522 0xa425384a50952 0x14c10c81ff009a 0x2f4010803b0016))) (q (q (w 0x3ac006802b007a 0x68c03140178002 0x40400f8017053a 0x20c10c82170102) (w 0xf8c073800b00a6 0xf400680bd0042 0x5e00080eb0056 0xb603f821701b5)) (q (w 0x14c0ff869308c9 0x68c14b84a90016 0x7c291805b0306 0x8409d80310202) (w 0xf40168029094e 0xf8c075802b017a 0x2e073800d0002 0xd600f826100b5)))) (q (q (q (w 0xd408082190045 0xb400580170066 0xac05e803d0052 0xf8c00680e70042) (w 0x1b22005c00101d6 0x86403b8007017a 0x3400e80e7008a 0x5e00080eb07c6)) (q (w 0x94183808d0be1 0x2f401681010016 0x3400083e301d6 0x9a005c01701ce) (w 0x2e40168101003e 0x74073800b000e 0x407583e3001a 0x6c403e400b802e))) (q (q (w 0xd2c00f82450202 0x12405c808700f6 0xf402380070606 0xf8c07580170016) (w 0x3400e800101ce 0x2e00183448003 0x3600183e50911 0xc24082f90945)) (q (w 0x6dc08a85a0802f 0x2da00ec1010246 0x9b418d80b303ea 0x86095815d003f) (w 0x28a011c003026d 0x9600183ff06f2 0x94095801f0021 0xc082401187fe)))))) (q (q (q (w 0x127c351802e803f 0x834100849b091e 0x10cc28e81a504ca 0x12a40698453089a) (w 0x2bc00e802303ce 0x13ec00184a30d2e 0xf8c00f80030942 0x62c16486a6804b)) (q (w 0x9e022824b0d5a 0xa600c800309f5 0x360068025804a 0x8c00e402b813a) (w 0x8e0068003015e 0x60c24d85a50909 0x14cc13281ff0402 0x1134219851d034a))) (q (w 0x123414d80cf08a6 0x74010848b0046 0x5c00183ff015e 0xac00680fd090e) (w 0xc2448483004a 0x64241400d804a 0xc0128489001a 0x1b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761313),(1,1827031),(2,67103463585864089290883211),(4,747733012913781768037498978346),(5,1827034),(6,1826968),(7,15772065906),(8,1058468522676879474),(9,122607291932807),(10,1925313),(12,1581239),(13,864741162073145376),(15,1826931),(19,8892402595357812564082),(20,1827009),(31,8006679645647136735371),(33,1085497268273422510),(43,129204361674891),(52,8191327264458147061898),(54,8338914727845095194738),(55,8634076146022420242579),(60,15772082240),(73,1058466323519693003),(76,15705260107),(79,132505580994674),(90,1974327),(97,8634076146022420430995),(100,1058463571317407858),(102,132495513485341),(103,193521630511136),(104,6936818045460558168178),(107,995415928601813106),(116,1004423125709037710),(117,12886179873),(118,8338892193903838355629),(120,8634062633022300176498),(123,11879686190),(127,14966210593),(130,1753203),(132,120410953375858),(135,12550856870),(138,100617462112370),(145,16443154546),(152,1004423125977718937),(153,14966702233),(156,124808731189362),(160,8191345281056015335538),(166,8191340768109532520587),(167,71939720181063231424790694),(170,12282363950),(176,103366643867762),(178,16443416690),(186,100617327632498),(189,118758799892594),(196,12281323566),(198,986407080079966322),(200,14496997490),(202,8670960626972463702155),(204,122607828877465),(218,986406526230118514),(220,986407080079843475),(221,1017933924591100018),(223,990912328974811250),(224,1925234),(228,8080646800016024371314),(230,842273747041992818),(233,4206258514807447158802),(235,15570739314),(239,115461405974642),(243,1966161),(244,11585037196439035723823),(245,16174719090),(247,132506856063090),(249,11812593799),(252,66196252496120982392701068),(259,70426644093840919970103328),(265,176479401771068),(272,12282364079),(280,4169446089802912104477),(284,508965585724637213),(288,8080516178031825715357),(301,1071980970490773638),(302,1818799),(306,13577312603837364183087),(319,12953485472),(320,1491031),(338,13355951674953587712047),(364,128657223237738),(378,193521630535712),(387,1491059),(416,4169450600000012017696),(419,4169450585156269498400),(420,12282150958),(424,34156102421724597628305440),(431,15772401839),(440,472917546782523432),(445,193520154116128),(447,16108044397),(448,13355929156955920621615),(452,34156102421711951029862429),(458,48382874091549),(466,183626025746446),(493,1837532977048485940),(497,12886147105),(513,224853617901608),(516,3547451),(524,19647258394225192691089440),(526,3547439),(528,4169446081556575019040),(531,11142698173774585741350),(537,3547457),(538,16376307865),(539,3383631),(541,12953329692),(543,1630365194696540234),(556,3383659),(557,3416427),(563,1071960626908471438),(568,508965587939459104),(570,3416445),(618,1053967119656853683),(619,100615582834826),(622,11806425149669892284448),(627,3514721),(629,3357667745123415752736),(631,3383643),(635,12282380463),(636,1753143),(637,1753270),(644,235852828180512),(654,3481969),(656,13614206068893428342816),(665,1657386792460615728),(667,13024374155688110948432),(673,999919527894032538),(683,118209782366361),(685,1558374120105402394),(690,4169450606598894059600),(691,1657386792527601711),(694,1925342),(709,34156139261156903793066016),(710,1414215499172503602),(711,1974494),(715,34155991687204314049544224),(724,202317723689064),(727,1711431637659377756),(743,121510733349021),(748,1646745),(749,14564294809),(755,1441187618846277664),(768,12282175623),(775,819738705199775883),(798,999920078253801619),(821,1058473470210654343),(822,106115422920864),(824,67103352950441142543122578),(825,96217066496134),(827,12953321629),(834,193521630543904),(841,1785949),(843,933994),(846,13355951674954057474095),(871,120407060603014),(875,102816619585650),(881,1925175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568555,get4 s2568555 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568555 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x7c089811503b1 0x7600f81ea802f 0xdfc1b783e9040d 0x48c00e82f707de) (w 0x4cc00b800f0322 0x3ac00680030946 0x7c0f7400f803e 0x5e0068133031e)) (q (w 0x124425a8239096d 0x88400b83e9095e 0x3c080818f0022 0x3400184a30266) (w 0x3e005801f01d6 0x64c00980c9029d 0xc1ff80fb0216 0x4e0068133003e))) (q (q (w 0xc740ef400f801e 0x3bc02381f901ca 0x64418485db0b9e 0x34007807f0016) (w 0xcc193401d803e 0x5d400381390d9e 0x3b407481990b9e 0x7c00186010bb2)) (q (w 0x86005800d0266 0xcec1a685db0a6d 0x19ca011c00d0656 0x38406e846700f6) (w 0x1b3c1c8829b0046 0xffc1f482d9096e 0x3407781330006 0x7cc00b800b008a)))) (q (q (q (w 0xc25180ff031e 0x8400681330022 0x74080800f003e 0x32007c0130016) (w 0xc27d800b0262 0xd32001c029001e 0x126a005c299066a 0xc12e400d875e)) (q (w 0x46109822a801f 0xd7a009c0030b1d 0x100200bc49b0006 0x45c335401d8006) (w 0x86001856c803f 0x18f2007c00f0935 0x8e00181b90126 0x1600180bf0009))) (q (q (w 0x7442a184090b19 0xfe400881c908fa 0xd6c1f983d902ca 0xc1008109031a) (w 0x960b284348023 0x425180190501 0xae00084f88053 0x10c1bf402d893a)) (q (w 0x19dc247402f871e 0x127c25481e70462 0xce05a8015094e 0x127201ac50908bd) (w 0x8c2019c0190066 0xf6a01bc4a903ce 0xdc21d40398476 0x542538033093e))))) (q (q (q (q (w 0xce0018324802b 0x1ba01bc0030ce1 0xc061403b8006 0x1060018068807b) (w 0x502021c0030299 0x2d400a40038006 0x116088849a802b 0x126a023c1130935)) (q (w 0x5b401e40498326 0x12e27b849a807b 0xba026c0570935 0x4251402f82da) (w 0x12740158014809f 0xf9402740158032 0x14600a84a0809f 0x9a417b8035087d))) (q (q (w 0x1b40df83530022 0xdfc238832b0d26 0xf9c37182010d2e 0xfa4251849f00a2) (w 0x2d401584a9039e 0xae17b83948023 0x1e401ac0110939 0x123c0ca800680a7)) (q (w 0x1a1419583370046 0x12941b784e7003e 0x179c27585970862 0x12a414d8187020a) (w 0x5c24f803500a6 0x6242c540178382 0xa6c24f837f0402 0xd400b80510952)))) (q (q (q (w 0x14425484a70842 0x77200bc017093e 0x135200fc089008a 0x2140038101009a) (w 0x7c12d80f70092 0x11c0aa83490096 0x541f18001001a 0x360088017093a)) (q (w 0x128200fc04f002d 0x118420481e90402 0x127c25383530702 0x16a2011c1a9002a) (w 0x1294152845908c6 0x9141b4800506de 0x8c2ec8025049e 0x7740ec8085000e))) (q (q (w 0x1804006849f0002 0x7c01084a70722 0x12741f184a901d6 0x600b80150022) (w 0xcac1f983d90b5d 0x10c01983770612 0x9a40dd8007017e 0xa941c18353094a)) (q (w 0x106c22d84750d3a 0xe440008103084e 0x180401084a7025e 0x3ac00f800d093e) (w 0x4424e83e30952 0x60098017002a 0x85c000400583ca 0x360628000800f)))))) (q (q (q (q (q (w 0x2008c0c10001 0x86400040158dae 0x7e0e68000802f 0x2011c03b0001) (w 0xf400040258482 0x16002801a8067 0x200dc10f0001 0x19b4000403581a2)) (q (w 0x60b080008077 0x1e00b80070201 0x162a00bc0990749 0x6a01ec187041a) (w 0x4b40044043821a 0x10cc20e802509ba 0x1a4c104820b091e 0xd041a3803d08da))) (q (q (w 0x79c021839104ca 0x61c01084a7039e 0x12a418380190942 0x260278013001e) (w 0x183a012c3370711 0x8e0da80f10046 0xdfc25485210acd 0xac247403d801e)) (q (w 0x8c00680110082 0x1940e9402b8212 0xdec2ad831105f6 0xac25286930132) (w 0x10c427784e70016 0x27c0c1822f0856 0xf8c0108009007a 0x1204250849d03c2)))) (q (q (q (w 0x7fc000400b89f6 0x3c1bf84a9068e 0xf8c25080130012 0x14ca005c00b0042) (w 0x16ba009c38302de 0x11d41b884030072 0x112c0a9820f030a 0x33c2b2847106a2)) (q (w 0xdc24782f7066e 0xcc01181090022 0x24007800b0032 0x8e14d8021094e) (w 0x116428e8013002d 0xbd4224844d086e 0x3c01184a50132 0x13ec14d8021094e))) (q (q (w 0xbc254800b0032 0x741d38021001e 0x2e00580290016 0x4400480d70005) (w 0x9c0d181008007 0x75c1d381ef01de 0x46005800906e6 0x123c00186930681)) (q (w 0x12a41bf802509f6 0x8425384a1001e 0x334008848e8007 0xe01084a10006) (w 0x10640c1803f02f5 0x24096803102b2 0x7fc081800f0016 0x3400284a4801f))))) (q (q (w 0x4251800f003e 0x76c00d855709ae 0x128400480150016 0xe01680018006) (w 0x1c01a40058086 0x3ac00581db0c02 0x2400180150002 0xec13f4001800a)) (w 0x5800101ea 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h15 h59 h72 h79 h92 h95 h97 h103 h112 h115 h124 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2568555 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z1504 62),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z24 65)⟩,⟨Z498,(R u98 Z1938 98),(R (R Z3919 u15 15) u79 79),Z498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u124 Z2257 124),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1181 u95 95),(R (R Z2722 u55 55) u61 61),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R u72 Z185 72),(R Z1551 u126 126),Z3591,(R u72 Z185 72)⟩,⟨Z600,(R (R Z2058 u103 103) u112 112),(R (R Z3966 u15 15) u79 79),Z600⟩,⟨(R u82 Z997 82),Z2324,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1226,(R (R Z2804 u114 114) u126 126),Z1226,Z1226⟩⟩,⟨⟨Z281,(R u98 Z1736 98),Z3735,Z281⟩,⟨Z654,(R u98 Z2145 98),Z4068,Z654⟩,⟨Z1063,(R (R Z2379 u112 112) u126 126),Z1063,Z1063⟩,⟨(R Z1286 u81 81),(R Z2907 u128 128),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u72 Z404 72),(R u98 Z1837 98),Z3809,(R u72 Z404 72)⟩,⟨Z721,Z2201,Z721,Z721⟩,⟨(R u82 Z1114 82),(R u115 Z2630 115),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1400,Z3001,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 Z1513 62),Z3339,(R u1 Z100 1)⟩,⟨Z546,(R u98 Z1948 98),Z3929,Z546⟩,⟨Z949,(R u124 Z2269 124),Z949,Z949⟩,⟨Z1197,(R Z2748 u125 125),Z1197,Z1197⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1628 u31 31) u64 64),Z3613,(R u65 Z225 65)⟩,⟨(R Z614 u92 92),Z2093,(R (R Z3977 u15 15) u79 79),(R Z614 u92 92)⟩,⟨(R u82 Z1009 82),(R Z2328 u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1235,(R u127 Z2841 127),Z1235,Z1235⟩⟩,⟨⟨(R u72 Z289 72),(R u115 Z1780 115),Z3758,(R u72 Z289 72)⟩,⟨(R Z667 u79 79),(R u98 Z2154 98),Z4119,(R Z667 u79 79)⟩,⟨(R Z1070 u81 81),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1323 82),Z2946,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1852,Z3830,(R u65 Z440 65)⟩,⟨(R u48 Z790 48),Z2211,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u82 Z1121 82),(R (R u115 Z2644 115) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u63 (R u59 Z3037 59) 63),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1527,Z3496,(R u65 Z125 65)⟩,⟨Z558,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3944,Z558⟩,⟨Z960,(R (R Z2297 u47 47) u61 61),Z960,Z960⟩,⟨Z1212,(R u62 Z2755 62),Z1212,Z1212⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1653 u92 92) u95 95),Z3618,(R u65 Z232 65)⟩,⟨Z618,Z2102,Z4035,Z618⟩,⟨(R Z1044 u17 17),(R u48 Z2333 48),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1267,Z2859,Z1267,Z1267⟩⟩,⟨⟨(R u72 Z332 72),(R u34 Z1802 34),Z3763,(R u72 Z332 72)⟩,⟨Z701,(R u98 Z2161 98),Z701,Z701⟩,⟨Z1076,(R (R u48 Z2461 48) u64 64),Z1076,Z1076⟩,⟨(R u59 Z1345 59),(R (R Z2959 u123 123) u125 125),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨(R u65 Z449 65),Z1898,Z3866,(R u65 Z449 65)⟩,⟨Z815,(R Z2220 u123 123),Z815,Z815⟩,⟨Z1141,(R (R (R Z2671 u50 50) u51 51) u60 60),Z1141,Z1141⟩,⟨Z1479,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1534,Z3536,(R u65 Z129 65)⟩,⟨Z565,(R u48 (R u39 Z2013 39) 48),Z3958,Z565⟩,⟨(R Z964 u81 81),Z2307,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u72 Z1222 72),Z2789,(R u72 Z1222 72),(R u72 Z1222 72)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1657 u92 92) u95 95) u128 128),Z3682,(R u65 Z239 65)⟩,⟨Z650,(R Z2112 u97 97),Z4047,Z650⟩,⟨Z1053,Z2362,Z1053,Z1053⟩,⟨Z1274,(R (R Z2884 u55 55) u64 64),Z1274,Z1274⟩⟩,⟨⟨(R u72 Z400 72),(R u98 Z1827 98),Z3801,(R u72 Z400 72)⟩,⟨Z717,(R u59 Z2173 59),Z717,Z717⟩,⟨(R u82 Z1107 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2965,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z459,(R (R Z1904 u97 97) u103 103),Z3877,Z459⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2230 48),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,(R u124 (R u115 Z2682 115) 124),Z1167,Z1167⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z1507 62),Z3328,(R u65 Z25 65)⟩,⟨(R Z509 u66 66),(R u98 Z1942 98),Z3923,(R Z509 u66 66)⟩,⟨Z917,Z2258,Z917,Z917⟩,⟨Z1182,(R (R Z2724 u55 55) u61 61),Z1182,Z1182⟩⟩,⟨⟨(R Z191 u66 66),(R Z1552 u126 126),Z3594,(R Z191 u66 66)⟩,⟨Z604,Z2064,(R (R Z3970 u15 15) u79 79),Z604⟩,⟨(R u82 Z999 82),(R Z2325 u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u72 Z1227 72),(R (R Z2805 u114 114) u126 126),(R u72 Z1227 72),(R u72 Z1227 72)⟩⟩,⟨⟨Z282,(R u98 Z1739 98),Z3738,Z282⟩,⟨Z663,(R u98 Z2148 98),Z4074,Z663⟩,⟨Z1064,(R u127 Z2420 127),Z1064,Z1064⟩,⟨(R u18 Z1299 18),(R Z2909 u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u72 Z405 72),(R u98 Z1839 98),Z3826,(R u72 Z405 72)⟩,⟨Z722,Z2203,Z722,Z722⟩,⟨(R u82 Z1115 82),(R u115 Z2636 115),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1411,(R (R Z3016 u114 114) u126 126),Z1411,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u62 Z1515 62),Z3341,(R u65 Z116 65)⟩,⟨Z547,(R u98 Z1949 98),Z3935,Z547⟩,⟨(R u115 Z950 115),(R Z2271 u112 112),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1200,(R Z2750 u125 125),Z1200,Z1200⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1629 u31 31) u64 64),Z3614,(R u65 Z226 65)⟩,⟨(R Z615 u92 92),Z2094,(R (R Z3978 u15 15) u79 79),(R Z615 u92 92)⟩,⟨(R u82 Z1012 82),Z2329,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1262,(R u127 (R u115 Z2843 115) 127),Z1262,Z1262⟩⟩,⟨⟨Z293,(R u115 Z1782 115),Z3759,Z293⟩,⟨(R Z668 u79 79),(R u98 Z2157 98),Z4120,(R Z668 u79 79)⟩,⟨(R Z1071 u81 81),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u82 Z1332 82),Z2947,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z1866 39),Z3831,(R u65 Z443 65)⟩,⟨(R u48 Z793 48),Z2214,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1126,(R (R u115 Z2645 115) u123 123),Z1126,Z1126⟩,⟨(R (R Z1470 u31 31) u61 61),(R u124 Z3111 124),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1528,Z3498,(R u65 Z126 65)⟩,⟨(R Z559 u79 79),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3950,(R Z559 u79 79)⟩,⟨(R u115 Z961 115),(R (R Z2299 u47 47) u61 61),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u72 Z1214 72),(R u62 Z2761 62),(R u72 Z1214 72),(R u72 Z1214 72)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3619,(R u65 Z233 65)⟩,⟨Z625,Z2103,Z4040,Z625⟩,⟨(R Z1048 u17 17),(R u62 Z2339 62),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1268,(R (R Z2880 u55 55) u64 64),Z1268,Z1268⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u34 Z1810 34),Z3764,(R (R Z352 u79 79) u103 103)⟩,⟨Z703,(R u98 Z2163 98),Z703,Z703⟩,⟨(R u18 Z1087 18),Z2488,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u59 Z1350 59),(R (R Z2960 u123 123) u125 125),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1899 u97 97) u103 103),Z3873,(R u65 Z450 65)⟩,⟨(R u72 Z817 72),(R Z2221 u123 123),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u124 (R u115 Z2678 115) 124),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1481,(R u124 (R (R Z3121 u92 92) u123 123) 124),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1538,Z3538,(R u65 Z130 65)⟩,⟨Z593,(R u48 (R u39 Z2019 39) 48),(R (R Z3963 u15 15) u79 79),Z593⟩,⟨Z970,Z2313,Z970,Z970⟩,⟨Z1223,Z2795,Z1223,Z1223⟩⟩,⟨⟨Z244,(R u34 Z1720 34),Z3688,Z244⟩,⟨Z651,(R Z2114 u97 97),Z4050,Z651⟩,⟨Z1057,Z2364,Z1057,Z1057⟩,⟨Z1277,Z2897,Z1277,Z1277⟩⟩,⟨⟨(R u72 Z401 72),(R u98 Z1828 98),Z3803,(R u72 Z401 72)⟩,⟨Z718,Z2197,Z718,Z718⟩,⟨(R u82 Z1108 82),(R u115 Z2623 115),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2989 u50 50) u60 60),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z486,(R u98 Z1932 98),Z3878,Z486⟩,⟨(R u82 Z906 82),(R u48 Z2241 48),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1177 u95 95),(R u124 Z2690 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z1498 u125 125),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 Z1509 62),Z3335,(R u65 Z28 65)⟩,⟨Z541,(R u98 Z1943 98),Z3924,Z541⟩,⟨(R (R Z941 u17 17) u51 51),(R u124 Z2259 124),(R (R Z941 u17 17) u51 51),(R (R Z941 u17 17) u51 51)⟩,⟨Z1189,(R (R Z2726 u55 55) u61 61),Z1189,Z1189⟩⟩,⟨⟨(R u1 Z206 1),Z1606,Z3595,(R u1 Z206 1)⟩,⟨(R Z612 u92 92),(R Z2088 u33 33),(R (R Z3971 u15 15) u79 79),(R Z612 u92 92)⟩,⟨(R u82 Z1000 82),(R Z2326 u125 125),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u72 Z1228 72),(R u127 Z2834 127),(R u72 Z1228 72),(R u72 Z1228 72)⟩⟩,⟨⟨(R u72 Z287 72),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3739,(R u72 Z287 72)⟩,⟨Z664,(R u98 Z2151 98),Z4075,Z664⟩,⟨Z1065,(R (R (R Z2430 u79 79) u103 103) u112 112),Z1065,Z1065⟩,⟨(R u82 Z1319 82),(R Z2910 u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1841 98),Z3827,(R u1 Z424 1)⟩,⟨Z723,Z2205,Z723,Z723⟩,⟨(R u82 Z1119 82),(R (R u115 Z2641 115) u123 123),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1447,(R u63 (R u59 Z3030 59) 63),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u62 Z1516 62),Z3452,(R u65 Z117 65)⟩,⟨Z548,Z1955,Z3936,Z548⟩,⟨(R u115 Z952 115),Z2276,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1210,(R Z2752 u125 125),Z1210,Z1210⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1630 u31 31) u64 64),Z3615,(R u65 Z227 65)⟩,⟨(R Z616 u92 92),Z2096,Z4019,(R Z616 u92 92)⟩,⟨Z1023,(R u48 Z2331 48),Z1023,Z1023⟩,⟨Z1264,(R u127 Z2847 127),Z1264,Z1264⟩⟩,⟨⟨Z300,(R u115 Z1792 115),Z3761,Z300⟩,⟨(R Z670 u79 79),(R u98 Z2158 98),Z4158,(R Z670 u79 79)⟩,⟨(R Z1072 u81 81),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z1337 u92 92),Z2948,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),Z1886,Z3832,(R u65 Z446 65)⟩,⟨(R u48 Z796 48),(R Z2217 u123 123),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1129,(R (R u115 Z2646 115) u123 123),Z1129,Z1129⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1529,Z3517,(R u65 Z127 65)⟩,⟨(R Z560 u79 79),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3951,(R Z560 u79 79)⟩,⟨(R u115 Z962 115),(R (R Z2300 u47 47) u61 61),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R u72 Z1216 72),Z2782,(R u72 Z1216 72),(R u72 Z1216 72)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1655 u92 92) u95 95) u128 128),Z3632,(R u65 Z237 65)⟩,⟨Z628,Z2106,Z4045,Z628⟩,⟨Z1051,(R u62 (R u48 Z2343 48) 62),Z1051,Z1051⟩,⟨Z1271,(R (R Z2881 u55 55) u64 64),Z1271,Z1271⟩⟩,⟨⟨(R u72 Z384 72),(R u34 Z1813 34),Z3774,(R u72 Z384 72)⟩,⟨Z707,Z2166,Z707,Z707⟩,⟨(R u18 Z1094 18),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u59 Z1356 59),(R (R Z2961 u123 123) u125 125),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1900 u97 97) u103 103),Z3874,(R u65 Z452 65)⟩,⟨(R u72 Z820 72),(R Z2222 u123 123),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u115 Z2679 115),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z1540,Z3543,(R u72 Z172 72)⟩,⟨Z595,(R u72 Z2053 72),(R (R Z3964 u15 15) u79 79),Z595⟩,⟨(R u18 Z972 18),Z2315,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u72 Z1224 72),(R (R Z2800 u114 114) u126 126),(R u72 Z1224 72),(R u72 Z1224 72)⟩⟩,⟨⟨(R u72 Z275 72),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3697,(R u72 Z275 72)⟩,⟨Z652,(R Z2115 u97 97),Z4060,Z652⟩,⟨Z1058,(R (R Z2376 u112 112) u126 126),Z1058,Z1058⟩,⟨Z1280,Z2904,Z1280,Z1280⟩⟩,⟨⟨(R u72 Z402 72),(R u98 Z1829 98),Z3806,(R u72 Z402 72)⟩,⟨Z719,Z2198,Z719,Z719⟩,⟨(R u82 Z1109 82),(R u115 Z2624 115),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R u124 Z2994 124),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z489,(R u98 Z1936 98),Z3879,Z489⟩,⟨(R u82 Z907 82),(R u124 Z2252 124),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1179 u95 95),(R u124 Z2691 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u62 Z1510 62),Z3337,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z542,(R u98 Z1944 98),Z3925,Z542⟩,⟨Z948,(R u124 Z2265 124),Z948,Z948⟩,⟨Z1191,(R Z2747 u125 125),Z1191,Z1191⟩⟩,⟨⟨(R u1 Z211 1),Z1620,Z3596,(R u1 Z211 1)⟩,⟨Z613,Z2091,(R (R Z3976 u15 15) u79 79),Z613⟩,⟨(R u82 Z1008 82),(R Z2327 u125 125),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1230,(R u127 (R u115 Z2837 115) 127),Z1230,Z1230⟩⟩,⟨⟨(R u72 Z288 72),Z1746,Z3741,(R u72 Z288 72)⟩,⟨(R Z666 u79 79),(R u98 Z2152 98),Z4076,(R Z666 u79 79)⟩,⟨Z1069,(R u48 Z2450 48),Z1069,Z1069⟩,⟨(R u82 Z1322 82),Z2912,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1850,Z3829,(R u65 Z437 65)⟩,⟨Z777,Z2207,Z777,Z777⟩,⟨(R u82 Z1120 82),(R (R u115 Z2642 115) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1455,(R u63 (R u59 Z3031 59) 63),Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u62 Z1519 62),Z3488,(R u65 Z118 65)⟩,⟨Z554,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3940 u15 15) u79 79),Z554⟩,⟨(R u115 Z953 115),Z2283,(R u115 Z953 115),(R u115 Z953 115)⟩,⟨(R u72 Z1211 72),Z2753,(R u72 Z1211 72),(R u72 Z1211 72)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1631 u31 31) u64 64),Z3617,(R u65 Z231 65)⟩,⟨(R Z617 u92 92),Z2100,Z4034,(R Z617 u92 92)⟩,⟨Z1038,(R u62 (R u48 Z2332 48) 62),Z1038,Z1038⟩,⟨Z1265,(R u127 (R u115 Z2850 115) 127),Z1265,Z1265⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z1794 u97 97) u103 103),Z3762,(R u72 Z329 72)⟩,⟨Z694,(R u98 Z2160 98),Z694,Z694⟩,⟨(R Z1074 u81 81),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1341,Z2958,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z447 65),Z1887,Z3849,(R u65 Z447 65)⟩,⟨(R u72 Z814 72),(R Z2219 u123 123),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1132,Z2647,Z1132,Z1132⟩,⟨Z1478,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1532,Z3525,(R u65 Z128 65)⟩,⟨(R Z564 u79 79),Z2011,Z3957,(R Z564 u79 79)⟩,⟨(R u115 Z963 115),(R (R Z2302 u47 47) u61 61),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨(R u72 Z1218 72),Z2783,(R u72 Z1218 72),(R u72 Z1218 72)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1656 u95 95) u128 128),Z3680,(R u65 Z238 65)⟩,⟨Z637,Z2109,Z4046,Z637⟩,⟨Z1052,(R u62 (R u48 Z2345 48) 62),Z1052,Z1052⟩,⟨Z1273,(R (R Z2883 u55 55) u64 64),Z1273,Z1273⟩⟩,⟨⟨(R u72 Z388 72),(R u98 Z1826 98),Z3800,(R u72 Z388 72)⟩,⟨Z713,Z2170,Z713,Z713⟩,⟨(R u82 Z1103 82),(R u115 Z2525 115),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1381,(R (R Z2964 u123 123) u125 125),Z1381,Z1381⟩⟩,⟨⟨Z455,(R (R Z1901 u97 97) u103 103),Z3875,Z455⟩,⟨(R (R Z826 u79 79) u112 112),Z2223,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u124 (R u115 Z2681 115) 124),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z1548 u126 126),Z3589,(R u72 Z184 72)⟩,⟨Z598,(R u72 Z2056 72),(R (R Z3965 u15 15) u79 79),Z598⟩,⟨(R u18 Z983 18),(R Z2323 u125 125),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u72 Z1225 72),(R (R Z2801 u114 114) u126 126),(R u72 Z1225 72),(R u72 Z1225 72)⟩⟩,⟨⟨(R u72 Z277 72),(R u98 Z1735 98),Z3733,(R u72 Z277 72)⟩,⟨Z653,(R u34 Z2119 34),Z4061,Z653⟩,⟨Z1059,(R (R Z2378 u112 112) u126 126),Z1059,Z1059⟩,⟨(R Z1282 u81 81),(R Z2906 u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u72 Z403 72),(R u98 Z1836 98),Z3808,(R u72 Z403 72)⟩,⟨Z720,Z2200,Z720,Z720⟩,⟨(R u82 Z1113 82),(R u115 Z2627 115),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u124 Z2995 124),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z497,(R u98 Z1937 98),Z3881,Z497⟩,⟨(R u82 Z910 82),Z2253,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1180 u95 95),(R (R Z2721 u55 55) u61 61),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1500,(R u127 Z3260 127),Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
