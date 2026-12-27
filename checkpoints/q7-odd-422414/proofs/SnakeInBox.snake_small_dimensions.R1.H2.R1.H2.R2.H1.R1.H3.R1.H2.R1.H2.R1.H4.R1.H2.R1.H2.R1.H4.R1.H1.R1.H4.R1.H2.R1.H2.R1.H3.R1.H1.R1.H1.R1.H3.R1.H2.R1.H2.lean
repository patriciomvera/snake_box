import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677319203) (lf 90119) (lf 90119)) (lf 1876141) (lf 7315497035) (lf 991335)) (node (node (lf 1171471) (lf 128655746220096) (lf 1171471) (lf 1171471)) (lf 1360113478899417102) (lf 7852466261) (lf 3391773)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 1581209) (lf 8389369885) (lf 3211609)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 13087408144))) (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 1504246261309063238) (lf 2072811)) (node (node (lf 96216999387271) (lf 15704342595) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 5973401623) (lf 3309863)) (node (lf 48929945346057) (lf 1414162721943142426) (lf 1859683) (lf 3162467)) (node (lf 1318945) (lf 118211393167559) (lf 68727060930667) (lf 105563317338136))) (node (node (node (lf 900812294652559497) (lf 117659421818926) (lf 900812294652559497) (lf 900812294652559497)) (lf 58827831894059) (lf 7583965263) (lf 16980549853)) (node (node (lf 44531361898509) (lf 131955220676686) (lf 44531361898509) (lf 44531361898509)) (lf 132504104607917) (lf 5973385241) (lf 3522875)) (node (lf 50029859659795) (lf 106115557187757) (lf 7047274595) (lf 3285391)) (node (lf 4362346521) (lf 7047159881) (lf 1974385) (lf 102265050841116))) (node (node (node (lf 13624270987) (lf 12483076154) (lf 13624270987) (lf 13624270987)) (lf 4094042157) (lf 1080978823225868432) (lf 3547567)) (node (node (lf 1543675923) (lf 128657491050586) (lf 1543675923) (lf 1543675923)) (lf 8929061900174174208146) (lf 1558296054712647706) (lf 3211591)) (node (lf 120407194820755) (lf 12953559201) (lf 1908841) (lf 3187075)) (node (lf 352291) (lf 99739700883462732043010058) (lf 16309313747) (lf 95668115193886)))) (node (node (node (node (lf 1138823) (lf 12885426211) (lf 1138823) (lf 1138823)) (lf 56628003282983) (lf 7315496973) (lf 2039929)) (node (node (lf 43432789811215) (lf 138551351017536) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688294) (lf 14832804051) (lf 3408159)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 2039961) (lf 139103053652125) (lf 3473755)) (node (lf 8117414157133615890572) (lf 1679561) (lf 59930565173291) (lf 15369109520))) (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 114912858300615) (lf 1990875)) (node (node (lf 113811198713999) (lf 1982531) (lf 113811198713999) (lf 113811198713999)) (lf 62125695639569) (lf 12617969311018801217558) (lf 3408175)) (node (lf 119307280490633) (lf 1548349) (lf 8929260084949279064226) (lf 3359079)) (node (lf 18144022437905) (lf 127008023109831) (lf 110016382146554406048989228) (lf 119856968712216))) (node (node (node (lf 1812062219) (lf 126455514972206) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 7583965257) (lf 139104664527037)) (node (node (lf 114909770817679) (lf 119861129461846) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607889) (lf 103972048106303450790821912) (lf 3408193)) (node (lf 50031738707987) (lf 139101174472877) (lf 6913024039) (lf 3482023)) (node (lf 106113677910173) (lf 13490512009) (lf 1657386792259289136) (lf 113260167282716))) (node (node (node (lf 7453250302387237781643) (lf 131953878499386) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992683) (lf 120410953392339) (lf 3244301)) (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 4094074901) (lf 14698569883) (lf 3195211)) (node (lf 8043618172539944263826) (lf 581699) (lf 66528037642313) (lf 3416479)) (node (lf 1400995) (lf 129206509478091) (lf 1099011914909499570) (lf 13087522846)))) (node (node (node (node (lf 1204363) (lf 13825064995) (lf 1204363) (lf 1204363)) (lf 15503532199) (lf 14832771277) (lf 66528306077785)) (node (node (lf 25840603750407) (lf 14362894422) (lf 25840603750407) (lf 25840603750407)) (lf 1450033) (lf 16443449557) (lf 3522847)) (node (node (lf 47830433718291) (lf 16242311280) (lf 47830433718291) (lf 47830433718291)) (lf 16711688345) (lf 6241853521) (lf 3318163)) (node (lf 1288047087694594062) (lf 1876173) (lf 1630362445917274154) (lf 16241524752))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 1450153) (lf 114363102478534) (lf 1794235)) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 14497276102) (lf 3162419)) (node (lf 972865490711117960) (lf 68723839311931) (lf 860261) (lf 3342697)) (node (lf 2214846481) (lf 7896134315035445444742) (lf 139104396091597) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 136351119769646) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 114912858316945) (lf 3195139)) (node (node (lf 114910844690577) (lf 128657222615126) (lf 114910844690577) (lf 114910844690577)) (lf 1466419) (lf 119311441666201) (lf 3522881)) (node (lf 87421711769747) (lf 9298010295745849426076) (lf 128108608643239) (lf 3342709)) (node (lf 88521223381137) (lf 14564270217) (lf 1085497268139327664) (lf 126454307012636))) (node (node (node (lf 112709673787531) (lf 12885450816) (lf 112709673787531) (lf 112709673787531)) (lf 11879686285) (lf 133605361377491) (lf 3277077)) (node (node (lf 5570453523) (lf 16108003440) (lf 5570453523) (lf 5570453523)) (lf 1482901) (lf 6241869901) (lf 3490127)) (node (lf 1286173) (lf 1630403) (lf 108807751456828358694338600) (lf 83572547584016)) (node (lf 434217) (lf 129206509461643) (lf 13724918087123332661300) (lf 10604027934)))) (node (node (node (node (lf 1597587) (lf 14630469667) (lf 1597587) (lf 1597587)) (lf 15503515783) (lf 14832738445) (lf 16712114393)) (node (node (lf 87420906365067) (lf 1597541) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622097) (lf 16443416725) (lf 3309861)) (node (node (lf 47830836371475) (lf 16913416316) (lf 47830836371475) (lf 47830836371475)) (lf 33539064422427) (lf 193520221224992) (lf 3473761)) (node (lf 10738720922) (lf 56630151028807) (lf 15772442827) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 105564793733166) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 113813011087502) (lf 1711436585663037532)) (node (node (lf 6420178585566483398790) (lf 13825253454) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783057) (lf 5973401673) (lf 3359035)) (node (lf 32437673631771) (lf 68723839311925) (lf 1908965) (lf 3506539)) (node (lf 35736342732817) (lf 5973286983) (lf 9298240007368016167116) (lf 138548666662936))) (node (node (node (lf 11476770955) (lf 13087752250) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 132505178579089) (lf 3326211)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16308936883) (lf 977398781112287384) (lf 3227973)) (node (lf 102814874558611) (lf 175926223011872) (lf 127558852821158) (lf 3309943)) (node (lf 864779649745649816) (lf 58829979623499) (lf 16443662563) (lf 136349911810076))) (node (node (node (lf 112710479126669) (lf 119859653066816) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 8929206032956583854226) (lf 3424537)) (node (node (lf 12013756563) (lf 16644874360) (lf 12013756563) (lf 12013756563)) (lf 1581237) (lf 8389369941) (lf 3277139)) (node (lf 85837127663781805736230924) (lf 598083) (lf 136904835915977) (lf 95667175669776)) (node (lf 1417385) (lf 8634058124478159274122) (lf 139104933028053) (lf 131951999451166))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (lf 1876149) (lf 7315529805) (lf 991319)) (node (node (lf 43431850270731) (lf 131954281152576) (lf 43431850270731) (lf 43431850270731)) (lf 1360113478899384334) (lf 6241820693) (lf 3490077)) (node (node (lf 46732801155093) (lf 16242229350) (lf 46732801155093) (lf 46732801155093)) (lf 2040001) (lf 105181121517887267174711324) (lf 3277145)) (node (lf 8117414157133615939732) (lf 1646787) (lf 9150634525732254580904) (lf 113259361976336))) (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 1504246261309063182) (lf 2072795)) (node (node (lf 113809185431687) (lf 15705071722) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672337) (lf 5839151175) (lf 3162411)) (node (lf 10330573015638421454868) (lf 102816351084699) (lf 13060754226330580041762) (lf 3195235)) (node (lf 18144022470673) (lf 127007486189767) (lf 62129722712141) (lf 13087473688))) (node (node (node (lf 1138699) (lf 119858445107246) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 5436465169) (lf 16980549821)) (node (node (lf 44533509398541) (lf 16242032718) (lf 44533509398541) (lf 44533509398541)) (lf 132503030833297) (lf 8120901705) (lf 3277117)) (node (lf 32437673615371) (lf 103916399599773) (lf 7047274567) (lf 3375473)) (node (lf 4362346513) (lf 14027399367) (lf 1657386792527921232) (lf 105563585773596))) (node (node (node (lf 11476885643) (lf 15369453626) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 1728595) (lf 3383707)) (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 1558296054712582170) (lf 3260743)) (node (lf 102815008776331) (lf 12953460897) (lf 66528037642343) (lf 3219847)) (node (lf 417827) (lf 99740291179273090748661770) (lf 16309313715) (lf 102265185058846)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 14027432139) (lf 8121131113)) (node (node (lf 43433863553039) (lf 13825065027) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688270) (lf 16443416787) (lf 3440927)) (node (node (lf 117108525703317) (lf 16242262122) (lf 117108525703317) (lf 117108525703317)) (lf 12953493657) (lf 1135028616763703500) (lf 3490139)) (node (lf 1302559) (lf 1745097) (lf 59930564976683) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 1982499) (lf 11208302727) (lf 11208302727)) (lf 1384615) (lf 114912858300559) (lf 1990843)) (node (node (lf 96217938911371) (lf 1982659) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446929) (lf 119311441748167) (lf 3457327)) (node (lf 14563877013) (lf 35738222026805) (lf 8929278099347788546210) (lf 3178857)) (node (lf 35736342749209) (lf 118211393151111) (lf 110016824868412175078228012) (lf 10201374744))) (node (node (node (lf 2885804043) (lf 128654538260526) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 7583965201) (lf 1139544861982818492)) (node (node (lf 114908697043081) (lf 14362124374) (lf 114908697043081) (lf 114908697043081)) (lf 7084346957107568115856) (lf 136903762043093) (lf 3440961)) (node (lf 50031738707979) (lf 139100905971869) (lf 6912794663) (lf 3506545)) (node (lf 88521357598865) (lf 14564335817) (lf 132507057856721) (lf 117658213859356))) (node (node (node (lf 9887797121270329483274) (lf 16241868858) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11611234445) (lf 133605092925651) (lf 3326221)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 990912328639266970) (lf 3359055)) (node (lf 8043618172539944263818) (lf 614467) (lf 66528037642281) (lf 3506557)) (node (lf 1466531) (lf 113813212455051) (lf 2007157) (lf 113260301500446)))) (node (node (node (node (lf 1335435) (lf 13825761358) (lf 1335435) (lf 1335435)) (lf 11745419399) (lf 15906513101) (lf 1693419988130267224)) (node (node (lf 43432789794823) (lf 14630469699) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622125) (lf 14564368533) (lf 3178789)) (node (node (lf 17044108140551) (lf 136355548954736) (lf 17044108140551) (lf 17044108140551)) (lf 16711491737) (lf 5973352481) (lf 3375457)) (node (lf 1288047087694561294) (lf 1876181) (lf 1630361895557480490) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 936862535504150670) (lf 1135040162709586106)) (node (node (lf 113810124955783) (lf 16913031292) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783081) (lf 14430126278) (lf 3277107)) (node (lf 1269787) (lf 68723570860085) (lf 893029) (lf 3359083)) (node (lf 4362346527) (lf 8486430125394151096454) (lf 139104396091565) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 138550143057966) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 132505178595529) (lf 3227907)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1378130076700524562) (lf 136903762043033) (lf 3547567)) (node (lf 87421711769739) (lf 1581121) (lf 128108608413863) (lf 3211639)) (node (lf 106113677893785) (lf 15638012041) (lf 132506990543024) (lf 128653330300956))) (node (node (node (lf 95118293049483) (lf 13087801408) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 120410953375891) (lf 3162391)) (node (node (lf 10403094675) (lf 1982565) (lf 10403094675) (lf 10403094675)) (lf 2007221) (lf 8389369947) (lf 3539279)) (node (lf 51131384569883) (lf 1663171) (lf 136905372803303) (lf 85771570872336)) (node (lf 434221) (lf 8043708269824413548682) (lf 139104933028083) (lf 15369224222)))) (node (node (node (node (lf 873787397950750854) (lf 14631067738) (lf 873787397950750854) (lf 873787397950750854)) (lf 8486285992611741450374) (lf 15906480269) (lf 16712016089)) (node (node (lf 96216999387275) (lf 1876163) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446959) (lf 1761367) (lf 3326245)) (node (node (lf 47830836371463) (lf 138555109113976) (lf 47830836371463) (lf 47830836371463)) (lf 1414163272303001642) (lf 193520221159456) (lf 3490145)) (node (lf 87971601793166) (lf 56630151012359) (lf 15772442795) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 11677491246) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 1712209) (lf 1711436585663037500)) (node (node (lf 7600770206283894702214) (lf 15369617486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132504104607919) (lf 8120901719) (lf 3391803)) (node (lf 50029859676187) (lf 68723839311917) (lf 1941733) (lf 3539307)) (node (lf 2214830097) (lf 7047028807) (lf 9298240007368016167084) (lf 86871887822876))) (node (node (node (lf 13624254603) (lf 113262180548666) (lf 13624254603) (lf 13624254603)) (lf 3288703019) (lf 132505178546321) (lf 3350935)) (node (node (lf 7674638256168252850312) (lf 14630559834) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 1117012018828214424) (lf 3260741)) (node (lf 120407060603027) (lf 1441187618913386528) (lf 1044962122311188646) (lf 3342711)) (node (lf 864779649745617040) (lf 58829979639883) (lf 16443662547) (lf 138548935098396))) (node (node (node (lf 112711552868493) (lf 12885729344) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488486540) (lf 1744981) (lf 3522841)) (node (node (lf 14161240211) (lf 16912449637) (lf 14161240211) (lf 14161240211)) (lf 1482905) (lf 6241820701) (lf 3293523)) (node (lf 121506840682651) (lf 630851) (lf 136904835915945) (lf 102264245534736)) (node (lf 1482921) (lf 1679437) (lf 9150688575524852891828) (lf 16241639454))))) (node (node (node (node (node (lf 548871) (lf 12482723875) (lf 548871) (lf 548871)) (lf 1026919682631073954) (lf 5436448781) (lf 843863)) (node (node (lf 43431850270727) (lf 16241918016) (lf 43431850270727) (lf 43431850270727)) (lf 1360112928808026126) (lf 7852433429) (lf 3522845)) (node (node (lf 10182981059645553156114) (lf 136354877866086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1384601) (lf 121510733389981) (lf 3359067)) (node (lf 8117414157133615939724) (lf 1679555) (lf 9150666052578913616040) (lf 117657408552976))) (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 1504246261309030414) (lf 2072763)) (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (lf 35737416572945) (lf 5839151127) (lf 3195179)) (node (lf 10330573015638421454856) (lf 12550824091) (lf 133606435250403) (lf 3309923)) (node (lf 35736342749213) (lf 127008023060679) (lf 62129722712109) (lf 113259898847256))) (node (node (node (lf 1006739467) (lf 11677769774) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 62127843434513) (lf 16980484317)) (node (node (lf 82209907429036952849072136) (lf 136353267253326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607913) (lf 5973286937) (lf 3350935)) (node (lf 50029859659787) (lf 106115557138589) (lf 7047274535) (lf 3408241)) (node (lf 88521357631641) (lf 14564270279) (lf 1657386792527921200) (lf 10469531676))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 50033483997203) (lf 3178761)) (node (node (lf 5570207763) (lf 16242131034) (lf 5570207763) (lf 5570207763)) (lf 4094074931) (lf 1558295504352788506) (lf 3342663)) (node (lf 120407194820747) (lf 106115489988768) (lf 62129454243913) (lf 3375485)) (node (lf 811043) (lf 99740291233316286277107722) (lf 16309182643) (lf 105563719991326)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 10847144904496058220550) (lf 14832738507) (lf 8121131097)) (node (node (lf 25840603750411) (lf 13826023502) (lf 25840603750411) (lf 25840603750411)) (lf 96768768655502) (lf 14295916693) (lf 3473695)) (node (node (lf 954862087250813074) (lf 136355146301546) (lf 954862087250813074) (lf 954862087250813074)) (lf 16711590041) (lf 1135028616763703452) (lf 3539291)) (node (lf 17044242358287) (lf 1876169) (lf 1630362445917470794) (lf 128652524994576))) (node (node (node (lf 13355786375) (lf 1982627) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 114912858267791) (lf 1925339)) (node (node (lf 113810124955787) (lf 16643981379) (lf 113810124955787) (lf 113810124955787)) (lf 106114751783085) (lf 118761685926086) (lf 3506479)) (node (lf 14563942553) (lf 35738222026797) (lf 1876069) (lf 3211625)) (node (lf 2214846489) (lf 127007486173319) (lf 139104396091627) (lf 15369175064))) (node (node (node (lf 5033287691) (lf 131953073193006) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 101553901283135817486237712) (lf 3162371)) (node (node (lf 114910844559501) (lf 15369683030) (lf 114910844559501) (lf 114910844559501)) (lf 8855301943827497320616) (lf 119311441764505) (lf 3473729)) (node (lf 85231410240267290920763402) (lf 139100905906333) (lf 13208337187768711561254) (lf 3539313)) (node (lf 106113677910169) (lf 15638077641) (lf 132506990739664) (lf 119857237147676))) (node (node (node (lf 86321394720907) (lf 136351925076026) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 118211795902611) (lf 3457297)) (node (node (lf 3422773267) (lf 15436914790) (lf 3422773267) (lf 3422773267)) (lf 1482931) (lf 1810525) (lf 3408207)) (node (lf 8043618171440365453450) (lf 680003) (lf 62129453998121) (lf 3539325)) (node (lf 1859747) (lf 129207314800843) (lf 68727597867093) (lf 117658348077086)))) (node (node (node (node (lf 1597579) (lf 14362001443) (lf 1597579) (lf 1597579)) (lf 15503581351) (lf 14027432077) (lf 136905641238745)) (node (node (lf 43433863536647) (lf 14631329882) (lf 43433863536647) (lf 43433863536647)) (lf 35737416622121) (lf 16443482325) (lf 3195173)) (node (node (lf 47830836387863) (lf 138554572243056) (lf 47830836387863) (lf 47830836387863)) (lf 1116998272785121432) (lf 193520221225040) (lf 3408225)) (node (lf 88521357615247) (lf 1026937276964864194) (lf 130307900334251) (lf 138548129792016))) (node (node (node (lf 891803995215036551) (lf 16912769148) (lf 891803995215036551) (lf 891803995215036551)) (lf 1384585) (lf 114363102478478) (lf 2072701)) (node (node (lf 113811198697607) (lf 117661569302606) (lf 113811198697607) (lf 113811198697607)) (lf 97318524493969) (lf 1777753) (lf 3309875)) (node (lf 17044376608787) (lf 68723570860077) (lf 958565) (lf 3391851)) (node (lf 35736342732825) (lf 8486466154191170060422) (lf 132507057627309) (lf 16241590296))) (node (node (node (lf 9597722763) (lf 105565599039546) (lf 9597722763) (lf 9597722763)) (lf 8633913991695816810658) (lf 114912858284177) (lf 3260675)) (node (node (lf 7674566190327676371080) (lf 16242098262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 136903762026649) (lf 3178821)) (node (lf 102815008792731) (lf 35738221944865) (lf 127008828350631) (lf 3252619)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 132506722107568) (lf 131951865233436))) (node (node (node (lf 112711552835723) (lf 113262583201856) (lf 112711552835723) (lf 112711552835723)) (lf 12684992653) (lf 133605092909203) (lf 3211543)) (node (node (lf 12013707411) (lf 1982693) (lf 12013707411) (lf 12013707411)) (lf 1466535) (lf 6241869853) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 1728707) (lf 132506789404873) (lf 86871082516496)) (node (lf 10773348927599370633250) (lf 8634004080183119200394) (lf 136905641320661) (lf 126454441230366)))) (node (node (node (node (lf 1105927) (lf 1335397) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 8707854109071898132620) (lf 136905574121688)) (node (node (lf 113809185431691) (lf 15435874371) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 5973401683) (lf 3162407)) (node (lf 10256777027746147745798) (lf 1414163272303001626) (lf 193519952724000) (lf 3514795)) (node (lf 10738720910) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 95667712540696))) (node (node (node (lf 110511187435657) (lf 13087653934) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 5436465229) (lf 1711436585662906428)) (node (node (lf 7600842263877932630150) (lf 126457662455886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 5973401625) (lf 3473723)) (node (lf 50031738724379) (lf 68723839311901) (lf 2007269) (lf 3244397)) (node (lf 4362346525) (lf 4899528713) (lf 8855504637150434525356) (lf 10940022812))) (node (node (node (lf 10403045515) (lf 117660227125306) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 1080978823360118984) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 15369715802) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16308986035) (lf 50033349713947) (lf 3293509)) (node (lf 120407060603019) (lf 175926222913568) (lf 127558852591782) (lf 3424633)) (node (lf 864779649611399312) (lf 58829174300683) (lf 134706483716307) (lf 10603487262))) (node (node (node (lf 112711552966797) (lf 15369502784) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 5973385299) (lf 3244315)) (node (node (lf 14161436819) (lf 16913309820) (lf 14161436819) (lf 14161436819)) (lf 2039989) (lf 8389369933) (lf 3342675)) (node (lf 103914654638221) (lf 696387) (lf 136905372803273) (lf 105562780467216)) (node (lf 1876137) (lf 5436448843) (lf 9298262528114529304756) (lf 136350046027806))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 7315628109) (lf 205616728293462)) (node (node (lf 25840603766799) (lf 136352327729216) (lf 25840603766799) (lf 25840603766799)) (lf 96218744414351) (lf 14564368595) (lf 3359007)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 2039977) (lf 139103053717661) (lf 3391835)) (node (lf 8117414155484147122316) (lf 1745091) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 7046766601) (lf 1504245711217672206) (lf 1990891)) (node (node (lf 113810124972175) (lf 16107724912) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446953) (lf 5839052823) (lf 3359023)) (node (lf 10330573015638421438472) (lf 846779546229620890) (lf 8634112179769926238370) (lf 3342691)) (node (lf 2214846493) (lf 118210990497927) (lf 68726792478797) (lf 117657945423896))) (node (node (node (lf 2885787659) (lf 15369355310) (lf 2885787659) (lf 2885787659)) (lf 90068884532266470469812234) (lf 7583965261) (lf 16980484285)) (node (node (lf 88520417992845) (lf 138552290541646) (lf 88520417992845) (lf 88520417992845)) (lf 132503030800529) (lf 8120901657) (lf 3375425)) (node (lf 50031738740763) (lf 106115557073053) (lf 6913024071) (lf 3457393)) (node (lf 88521357631633) (lf 15638012103) (lf 1657386792527724592) (lf 13087506460))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 12470386349580669698066) (lf 3211529)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 14698569931) (lf 3162443)) (node (lf 120409073901723) (lf 1597507) (lf 62129454243881) (lf 3391869)) (node (lf 1368227) (lf 120410416455883) (lf 133605898215603) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 15906480331) (lf 8121032793)) (node (node (lf 43432789794827) (lf 14362001475) (lf 43432789794827) (lf 43432789794827)) (lf 96218677297294) (lf 14832836821) (lf 3490079)) (node (node (lf 17044108140563) (lf 138554169589866) (lf 17044108140563) (lf 17044108140563)) (lf 12953395353) (lf 1135028616763637916) (lf 3244381)) (node (lf 1288047087694594070) (lf 1745101) (lf 1630362445917470762) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 113813078204559) (lf 1925307)) (node (node (lf 113811198697611) (lf 16644595832) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 14497276114) (lf 3522863)) (node (lf 14563877001) (lf 35738222026781) (lf 827491) (lf 3309929)) (node (lf 35736342749201) (lf 127008023044231) (lf 132507057873069) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 16241770542) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 132505178595533) (lf 3187075)) (node (node (lf 114910844559497) (lf 126458199326806) (lf 114910844559497) (lf 114910844559497)) (lf 8855301943827363070096) (lf 136903762043081) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 9298023808194401697964) (lf 128108608643271) (lf 3309941)) (node (lf 106113677910161) (lf 15638143177) (lf 132506990739632) (lf 15369207836))) (node (node (node (lf 95117487743115) (lf 138550948364346) (lf 95117487743115) (lf 95117487743115)) (lf 12685025453) (lf 133604958691475) (lf 3522833)) (node (node (lf 5570256915) (lf 15705350250) (lf 5570256915) (lf 5570256915)) (lf 1548469) (lf 6241869909) (lf 3457359)) (node (lf 8043618172539877081226) (lf 811075) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 434211) (lf 120410416439435) (lf 68727597867061) (lf 119857371365406)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 15906611405) (lf 16712114409)) (node (node (lf 43433863667727) (lf 1876035) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688745) (lf 14832803989) (lf 3260709)) (node (node (lf 47830433718279) (lf 16644980856) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 1585317652275527712) (lf 3440993)) (node (lf 87971601793166) (lf 1630279) (lf 15906726059) (lf 85772107743256))) (node (node (node (lf 9740205152083120300038) (lf 102266258800686) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1908905) (lf 114363102445710) (lf 68726792364093)) (node (node (lf 113811198828687) (lf 119860592590926) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 5973401685) (lf 3326259)) (node (lf 17044376608779) (lf 68723570860061) (lf 1876195) (lf 3457387)) (node (lf 2214830105) (lf 1646665) (lf 139104127393965) (lf 136349643374616))) (node (node (node (lf 10403029131) (lf 12482797626) (lf 10403029131) (lf 10403029131)) (lf 8633913990596238000266) (lf 132505178595473) (lf 3293443)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 136903761928345) (lf 3195205)) (node (lf 120407194837147) (lf 175926223011888) (lf 127558852821190) (lf 3277175)) (node (lf 725166411895472272) (lf 1663051) (lf 1085497268139327664) (lf 16241623068))) (node (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 8043744303020015894674) (lf 3277079)) (node (node (lf 14161191059) (lf 16643981413) (lf 14161191059) (lf 14161191059)) (lf 1458342) (lf 68725718605853) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 1859779) (lf 132506789404841) (lf 10939924496)) (node (lf 1417379) (lf 8634058123378647646346) (lf 136905641320629) (lf 128653464518686)))) (node (node (node (node (lf 1006706695) (lf 1876131) (lf 1006706695) (lf 1006706695)) (lf 2751782921) (lf 1695823) (lf 2072819)) (node (node (lf 87420906365063) (lf 15436636262) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 5973401671) (lf 3211559)) (node (lf 1253401) (lf 1414163272302936090) (lf 1585317652275527712) (lf 3539297)) (node (lf 10671571086) (lf 98531217821732469624815622) (lf 1941613) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 113261375242286) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747488267) (lf 5436465225) (lf 1711436585126035516)) (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 8120901717) (lf 3506491)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 1892455) (lf 3309933)) (node (lf 2214797329) (lf 5973352521) (lf 9298226494919463764140) (lf 95667980976156))) (node (node (node (lf 11476787339) (lf 119859250413626) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 941365585509941392) (lf 3514795)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 16308920467) (lf 1558296054712647754) (lf 3342661)) (node (lf 102815008776339) (lf 12953559217) (lf 127008761233574) (lf 3449251)) (node (lf 319523) (lf 58829979607051) (lf 134706483716275) (lf 10940039198))) (node (node (node (lf 918820095555379338) (lf 126456722931776) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360113478899417126) (lf 7852433491) (lf 3277083)) (node (node (lf 945853788618653843) (lf 128658296356966) (lf 945853788618653843) (lf 945853788618653843)) (lf 1581225) (lf 6241755165) (lf 3359063)) (node (lf 6936696433977169445004) (lf 696393) (lf 136905372803241) (lf 9664225296)) (node (lf 1482925) (lf 6241755211) (lf 9298276040562678857908) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x247614e82ab1071 0x24743bc829b0ef9 0x247e2208420923b 0x10d2490c3cb0729) (w 0x1ca2491c4390786 0x1dbc34347298ede 0x1eba492c6c70d0f 0x1dbc3634927898e)) (q (w 0x24ae492835a9253 0x24b648984c70f65 0x6cc497c147031d 0x24c647387fd10da) (w 0x1b42499c4510869 0x24d61ae86d18cc2 0x1b3a493c9271209 0x24de347835d0cbe))) (q (q (w 0x136a3aec75f0eb9 0x13441ca49398796 0x24f63b786a69277 0x1c4a49fc1b30a39) (w 0x250e0c989418d0e 0x1e2a35cc76f0d71 0x1dd24a2c9010896 0x1a9a4a3c7f90896)) (q (w 0x8bc2c246a79252 0x252e20589209293 0x1dbc3a1494d886e 0x114422a8394929f) (w 0x1156330869088a3 0x16ac36c87550e79 0x94414745ab8702 0x1a4649e874284a3)))) (q (q (q (w 0x1f5239ec29b06b9 0x1a324a8c8e309ea 0x1f524a9c6ab0e92 0xcbc3e64955865e) (w 0x6fc28e495786b2 0x180c46749598896 0x181446b495b8c02 0x6424adc95b120a)) (q (w 0x257e0d9895d828e 0x21444b0c6031081 0x25364a6843892c7 0x1f8c4b2c2410501) (w 0x1d8435849678fc2 0x1ac60fa82d30d26 0x25a61e385530b05 0x25ae22783eb0861))) (q (q (w 0x17fa4b6c33106ad 0xccc31d45ff85e6 0x104c2e7496f8bde 0x15ac2e249718baa) (w 0xac01f4973852e 0xf0c1e584b08057 0xecc227839492eb 0x254c0c849778786)) (q (w 0x25ee35c86c692f3 0x6cc19883590636 0x25fe2b985ce92fb 0x1b6a4c0c2150ab1) (w 0x19c61c086710e82 0x260e3b387690e29 0x66a4c2c1990fc1 0x205c00d4987816e))))) (q (q (q (q (w 0x2ac00d49899122 0x262e41a88b310a6 0x1b3c4c6c71d0e35 0x1bba4c8c51b131f) (w 0x1c7437846ef8e92 0x146a4c9c6ad0de3 0x1da436449959282 0x1dbc38249978ece)) (q (w 0x1afa4cdc7131333 0x1da435d499d8cbe 0x1c2a4d0c689133f 0x206c00d499d933a) (w 0x26441ad481b912a 0x20d4459801a9347 0x21cc405801a934b 0x2164403801a9017))) (q (q (w 0xe0432d86de900f 0xea421849a78d36 0x24ee266893a9353 0xa0c355c65d0d55) (w 0x440b449ab8d9a 0x207c00d416982d6 0x1bfa40fc39502d7 0x180c48d46ff8ede)) (q (w 0x198435749ad91b2 0x26be10a82f68d5f 0x1d9a37fc6ff0e25 0x197c34747678ed2) (w 0x1a3e056819a8cbf 0x205e46688170409 0x8124d8c6d50701 0x21b241ac8fd106a)))) (q (q (q (w 0x1ff247ec85d0c06 0x1a6a4d9c7ed0c06 0x66a32dc1f50cb6 0x57c0cc469b8156) (w 0x26de49e8712936b 0x263c1ad49b98506 0x26f623984ae9377 0xbda4dfc0ad1015)) (q (w 0x67a4e0c1e703d6 0x26fc43a49c38156 0xdc41ba84b2937f 0x271e05b819e938b) (w 0x1baa4e4c1610331 0x273638989cb8ede 0x1da438349cf884a 0x241c2b9891493a3))) (q (q (w 0x27561d4843693a7 0x1a322f9c5f30c39 0x276621289d78dde 0xd244edc2c106c9) (w 0x10c403080b893bb 0xdc41da49df886e 0x23e430188cc93c3 0x278e10a855c919b)) (q (w 0x19c4f2c215051d 0x2bc21b8435076a 0xcc419787da93cf 0x219419787d093d3) (w 0x1f5c197886a93d7 0x27be31587fa93db 0x27c61b883770abd 0x64a4f9c6271109)))))) (q (q (q (q (q (w 0x20f400d49f5926e 0x270400d49f79006 0x6a4fcc9c51383 0x61a409c88d1026) (w 0x17324fdc509069a 0xe544bb89fd8b6a 0x280623684ae93ff 0x79c10d4a03899a)) (q (w 0x173c1e685828437 0x181446a4a058ba6 0x1fd409c87d0940f 0xf3c2ea4a0990ca) (w 0x102c2304a0b8796 0x283621b84390796 0x2142507c65d0e8d 0x1182508c8410976))) (q (q (w 0x1cca509c38b071e 0xeb421b476f8ede 0xcdc120831e942b 0x286614c835c942f) (w 0x34a4d5c9ab06b9 0x1cca50dc05900be 0x28762c785c5129e 0xb2a50fc1c50331)) (q (w 0x265c1ac4a218462 0x28960a881989447 0xd421eac23707a9 0x14ec2df435185de) (w 0xd644bd831c944f 0x28ae3b0864c9453 0x28b60fa80070d26 0xa12517c2910ba5)))) (q (q (q (w 0x1a9c1ad4a318482 0x19340034a338502 0xf0c4f0464d8c9e 0x1cce39985908c9f) (w 0x1cca51ac7670e89 0x193c21a47338cc6 0x99c12b464f8872 0x28e63b486a8946f)) (q (w 0x25ec18f46bb8d76 0x21b4120885092f7 0x28f622983949477 0x14a2330c6610d81) (w 0x1d92294c1ed0a6e 0x2cc0ce46c18d72 0x174c1e6845e947f 0x253c3754a418b9e))) (q (q (w 0x1d1c32e86cc8dd7 0x1d1e24885fa8cbb 0x1af44a7c7490e6d 0x9a4137828a8d7b) (w 0x2916114828a9487 0xc7a523c2410b21 0x1cd235ec5910d7a 0x1a441404a498ed2)) (q (w 0x1cd651c87348d23 0x1bde36a87610ded 0x1b54373c7610dcd 0x1e3a1f0c38107c2) (w 0xa6c51cc84d0532 0x247451c4a4b84fa 0x29362d0863e9473 0x293e43c86291109))))) (q (q (q (q (w 0x171a528c3a10961 0x8ac10d4a538b42 0x295e1d4843894ab 0x1f0a52cc05d0869) (w 0xcc2594a5b866e 0x297e247839494bb 0x10ca530c0b70869 0x26fa531c02f0066)) (q (w 0xb3a4dfc8750166 0x8cc2c14a6583fe 0x2212533c5cd0ba6 0xeac2594a698c3e) (w 0x29b6120885494d7 0x29be30e82f30bf9 0x67a534ca691111 0x17ac30e4a71885a))) (q (q (w 0x8dc2c04a738ac2 0x2dc21c4a758c3a 0x29e652a82f694ef 0x1e6e3d1879b0035) (w 0x18fa53dc2ef06c9 0x1b52331c6630eca 0x1b561c080071456 0xbda515c0990335)) (q (w 0x269c0fa42dd85ba 0x149e29b8526934f 0x146253ec3c50761 0xe3c28749bb9376) (w 0x112c28e450d8a1a 0x29fe38e874a8a1f 0x1462540c93b0961 0x4540c74a839282)))) (q (q (q (w 0x2a1e3b48688950b 0xd624d0c9a1063d 0x105c2df4a89867a 0x137c33187048b7f) (w 0x2a2e16285ce8cc7 0x110421189cd0a29 0x2a3e2d0858c951b 0xf2601683c9007d)) (q (w 0x15cc2ea4a91846a 0x1c1e54387069527 0x2a1e1ed813b09c5 0x17542e682730b7d) (w 0x1cdc3a48708952b 0xf6c39bc59309be 0x173c2da8394952f 0x189c23c4a999416))) (q (q (w 0x250428e4a9b8c5a 0x110c54fc191153b 0x4e40c74aa18112 0x2a961d484b29547) (w 0xa3a553c4f309c5 0xbc4ef4a45948a 0x19452c4aa9886e 0x13844cd851894b3)) (q (w 0x2ab60e5819c9557 0x170a38dca7f0e35 0x66a53fc5650892 0x72c0cb4aaf82ae) (w 0x273421041978132 0x2a740c74ab18a3a 0x2ace22085c2953b 0x2ad610885770ab1))))))) (q (q (q (q (q (q (w 0x146255bc43f0a39 0x1b7c1c04ab9898e 0x2aee4cb863e8dbf 0x2af619881c106b2) (w 0x1c4c55fc43b0a35 0x172c30e4ac1886a 0x2b0e19888368b97 0x2a22562c941031d)) (q (w 0x2b2638f8ac78da2 0x10c2565c43b0861 0xc72566c4350062 0x1c6c28a4acf866e) (w 0x2b341da4ad18b86 0x25040c843b58862 0x2b5622085c695a7 0x156256bc99b0a35))) (q (q (w 0x2b6e2bd8ad98422 0x18e236cc6d90701 0x183451ac5c3146a 0xcc1d84add8c1e) (w 0x157a56fc5570ab2 0x25242af4ae1875a 0x15cc30e49498aae 0x2b96017843695c7)) (q (w 0xc82573c7130a35 0xc0c41c4ae9828e 0x2bb630f885295d7 0xe02577c14709c5) (w 0x27c00d46dd8dba 0x1de40a9819d02a2 0x70c4c287e10f7e 0x200c0d081b3037a)))) (q (q (q (w 0x273428d4803907a 0x2bce044842315e3 0x1de237bc6f70701 0x6cc0d888390592) (w 0x1c2e38e870a95eb 0x1462382c9290e09 0x15cc2e649299592 0x2bde04481909593)) (q (w 0x64257cc3970849 0x14a24ecc08913b2 0x8b4015452986ee 0x8b60f685268057) (w 0x11da170c1eb05c1 0x14f42fd447786ea 0x17ee29e85fc8a4f 0xec2295c1ed0a55))) (q (q (w 0xdd423c43b186e2 0x9560f4825488f3 0xfca12bc1e904ad 0x14e44b443f386e6) (w 0xece1b883b28bfb 0xfda2ffc53d0bfd 0x14ec2de43f786e6 0xfd61b983f48b7b)) (q (w 0x252a1fcc37307f1 0x14e42c0494b86e6 0x161629c85848b03 0x16ea2dcc53b0b71) (w 0x14e42c145bb8a76 0x25a61a98a388b07 0x28da3a3c53d0e8d 0xdc453e4a3783d2))))) (q (q (q (q (w 0x29f61ba8a9a9473 0xe7a2b7c5310add 0xdac1f2439f86d2 0xf8e1b583e287cb) (w 0x15c20f0c1e1048d 0x14d42f842478a62 0xb4e0f182d28ae3 0x119a2d4c5330b51)) (q (w 0x77c106446786da 0xe761b4839c841b 0x27ea0f2c1e50a45 0xdc44bb407d80fa) (w 0x17c60f186b08a47 0x27fa358c01513cd 0x195c00349778402 0x196632c80068caf))) (q (q (w 0x1a328c651000d 0x195400346538ca6 0x195634981f4800f 0x7d2349c69503e9) (w 0x1a640fa46958d2e 0x1a5e36b838083eb 0x181a1c0c6db0701 0x1d4c30346998eae)) (q (w 0x1b6e3ac86068daf 0x1a02303c75b0c0d 0x1d7c33c46818ed2 0x19b63a4866c8cf3) (w 0x19ba341c71d0d05 0x1b4c33d466f8da6 0x1a1636986848cf7 0x19ca369c7610e41)))) (q (q (q (w 0x1d8434e46738ec2 0x1a8e3b086a28d3b 0x1a9238ec7630e45 0x1d8c37446a58ec6) (w 0x19463b186508dd3 0x1a5a349c7630d25 0x1d5432946978ec6 0x1b663aa86d88ca7)) (q (w 0x1a371c7410dc5 0x1d0434a40078e82 0xe063a083808d2b 0x195a37dc7110df5) (w 0x1c4436e46578e22 0x19ae362866a8dbb 0x196235bc6c50d6d 0x79c00d46598d8a))) (q (q (w 0x7b60f6801a83cf 0x6a0f4c1e90035 0x7dc00d41eb83d6 0x1b16406801a83ef) (w 0x6a388c81d0035 0x208c00d47218fbe 0x1d06416801a8e47 0x6a3a4c8290035)) (q (w 0x20c400d47538f7a 0x1d5e412801a8eab 0x81200dc7770035 0x4c102400d801a) (w 0x5e00b82048027 0x792102c80f0409 0x5aa0f2c52f06de 0xddc116416b9136)))))) (q (q (q (q (q (w 0x14ae29b852a8eb3 0x7b22fec22f0bf9 0xd9c36241ed86ee 0x1c4644c87108d8b) (w 0x1c82102c89b0409 0x227c39147218fd2 0x1d0645587408e47 0x1d4a3a4c8a70e91)) (q (w 0x22bc3aa47538f8e 0x1d5e45187568eab 0x1ac200dc7810035 0x6c455046b18012) (w 0x1d7e1b889768eb7 0x17523b0c9d10dd9 0x289c13981f90b06 0x4f4567476394ce))) (q (q (w 0x1dde01782f68ed3 0x1ef6009800d03d5 0x1ad23e3c32f06b1 0x1f7e16984670df6) (w 0x1642406c00b14f1 0x1c1c0c8480f8632 0xb4c32b86b4903b 0x20960aa81829047)) (q (w 0x109c414c9d70321 0x204099819a905b 0x226603083f69063 0x289a451c4370862) (w 0x25de2e685d504e6 0x2b8a4f3c33b0cb5 0xd1c1b249fb8bea 0x299e55d835a93ff)))) (q (q (q (w 0x1c9a54dc521151d 0x2a6a550c1e50cb2 0x18ac5614a9b929e 0xf6c4d4883e9587) (w 0x4cc0c24acf87ae 0x5c00689f695f7 0x20a42114afd8026 0x2bfe005816c9053)) (q (w 0x299a580c5731529 0x17342ea859f0522 0x18a44214a678ae6 0x2c161d784b29607) (w 0x2c1e148832906c9 0x216042839b0849 0x198e2d083db0cc5 0x174a584c70709c1))) (q (q (w 0x1bbc2134b0b8b3e 0x244f08436961b 0x1bac2104b0f80c2 0xbc0f346eb8b86) (w 0x16a436e873e9623 0x2c5604f819c9627 0xd06160834106c9 0x12ba58bc5a10b85)) (q (w 0x19742e44b1988c6 0x3f44064b1b86ba 0x614079810c901b 0xe5c2594b1d8312) (w 0x2c8601884b2963f 0x1bf41cf837f08cd 0x12407786590dca 0x247c26f84e3004a))))) (q (q (q (q (w 0x2bf64238afc8dcb 0x119a591c1bd1375 0x941cf46f78dee 0x2c964c68514873f) (w 0x141e28385090729 0x213a284c1c106b1 0x2ca64298b278c3e 0x137c1cb84630959)) (q (w 0xe942ba85569657 0x2cbe23184e0965b 0x155a598c2c906c9 0x189c4254b33874a) (w 0x21445948add0b42 0x2b764268441109e 0x173a59ac0ef08cd 0x1c921e6c5d3079a))) (q (q (w 0x3bc0f284670df6 0x1dbc55384df0b1a 0x1bee31c87651332 0x189c42583db15da) (w 0x20e259bc84f0b3e 0x2ce614882c906ba 0x2cd65538b3509bd 0xe7e211839f0841)) (q (w 0x110c2e98b390ef1 0x1bbc1cf843b0a26 0x2cd438687090da2 0x1a5c1c086e10df2) (w 0x20ec42286fb0b4e 0x189c4258b2907b6 0x130c300860d166e 0x214442784bf0976)))) (q (q (q (w 0x1b9454645a795ba 0x2664313884b07b6 0x180430187131396 0x200441d84410a2a) (w 0x1b962d3884f10a2 0x213a37dc2c90ba9 0x16c44294add8c4e 0x11ec23f83950c72)) (q (w 0x2cd62cf8847107a 0x12401280ef1541 0x108c27184df0b1a 0x272c4cc876f0842) (w 0x2a861ed85150e26 0x18ac41b81471309 0x1dac4c685190342 0x4cc07786f7166a))) (q (q (w 0x20ec42284e309be 0x17b431c4b35909e 0x7943928b290dba 0x26644a787650b1a) (w 0x20ec4228b350e12 0x213c313884b10a2 0x187c4bb4b298b3e 0x10f459483890aea)) (q (w 0x167c550843b087e 0x180c2d388011076 0x2124313884b07b6 0x1b9442688510c02) (w 0xdfc1cf4b29909e 0x194437c86e108ce 0x12401280ef000e 0x108421184e309be)))))))) (q (q (q (q (q (q (q (w 0x145438989cb1332 0x174c57a8984804b 0x184a1bfc5190342 0x1d7442885cd0ac2) (w 0x1bdc23f837f0e2e 0x138c26f813301de 0x212c1ed883b108a 0x20e21bfc84f0c4e)) (q (w 0x1be62e982c91006 0x1464389899906fd 0x10f422187790df2 0x2ca4012843b087e) (w 0x180c313884b07b6 0x169c372884d0c02 0x213c42888011076 0xdfc2798aec86ff))) (q (q (w 0x18a4427437f909e 0xdfe1bf85a79086 0x140e36c870f0a05 0x1094210804d07c9) (w 0xf9632d8730809b 0x146236cc9830a31 0x1be61ac86e5931e 0x1c3e2af83c70ab1)) (q (w 0x12c2398c32f1645 0x26540c74985875e 0x2bd640784e295db 0x25da591c3a50961) (w 0x108a594c3890aea 0x2c240c74b3593ae 0x2cde36883589613 0x10ec28d8b398e3e)))) (q (q (q (w 0x29ba533ca671677 0xe9c2584b3d878e 0x2d064c1863e967f 0x2d0e28083370a36) (w 0x2d1617b82ed05c1 0x20457c4b478432 0x252a5a4c19f0962 0x15f41ca494b890e)) (q (w 0x133c26583949697 0x2d3e2bc8556969b 0x2b7a2bcc5791665 0xe52599c557078a) (w 0x2a7226bc4d709aa 0x12545374b51822a 0x24825a9c57315c6 0x29ba490c48f0822))) (q (q (w 0x64a5aac38b0afa 0xd625abc0c50242 0xcc41ad4b598662 0x2d7632b86a096b7) (w 0x2d7e2568397123d 0xbda26ec46309ba 0x29cc2e14b6185b6 0x1d9c38c8a0f0c72)) (q (w 0x1dbc5474a738e2a 0x2d9619889ba96c7 0x1de25b3c99b09c5 0x10ec22185d30586) (w 0x2dae511863c96d3 0x2db622085a115a1 0x1c7a5b7c61b06fd 0x2dce28c8b71926a))))) (q (q (q (q (w 0x175441c82910382 0x110c42687790df6 0x20ec012843b0882 0x2d8c38940259002) (w 0x11045b685150a82 0x2bac0e08b6496c7 0x18ac4b888370522 0x20f44238b4d109e)) (q (w 0x13cc1bf84d30f3a 0x945b1884d096a 0x126c1bf84d30f3a 0x212c1ed84b509e6) (w 0x1684550402596de 0x299a550c4f30882 0x1e740e08b638662 0x2db618183091072))) (q (q (w 0xdfc427862b106e 0x2ca61e58b2896df 0x2a8442684f316dd 0x20ec400884b096a) (w 0x9442086051092 0x137a012cadd10a6 0x272c4cc891f0946 0x128e22085150e26)) (q (w 0x96427861f0049 0x266426f84dd09c5 0x16842e187431396 0x137627983db0882) (w 0x20e45b481c10a35 0xc0c2da87150f3a 0x137c1ca89d10612 0x20f4257846308d6)))) (q (q (q (w 0x15f417e8afd108e 0x213c26e884d0afe 0x13cc42583db06fe 0x2b0c5b544dd8ac2) (w 0xc0c3ce88390382 0x213c30e85eb0612 0x13742f5c4f306fe 0x127c37544dd90a6)) (q (w 0x213422085a10946 0x13cc1ed85610ae6 0x21042f586051092 0x212c1bf885309ba) (w 0x2b7442780250c3e 0xdfe4c68738804b 0x2c0a251c2710311 0x2c5a012c84f004a))) (q (q (w 0x1dc06944dd8882 0x15e629285788bd7 0x66a375c18d09c1 0x1efc400c0a7038e) (w 0x4cc0a3813d0fc2 0x2a861eb84308f7f 0x672561c3a90aad 0x1f843bc8b03814e)) (q (w 0x2da60d081ad037e 0x29d25b7c3ab0961 0x12c25bac38b0bf2 0x1b9c1f14b778752) (w 0x1c6c2e343e39362 0x2de602f84348dcf 0x137c5bdc4630965 0x196a5bec43107ae)))))) (q (q (q (q (q (w 0x2baa150c2a1054e 0xa9e31588370662 0x1c543b3863f10a2 0x2bae429884b0b42) (w 0x1d3e36e874f0ae1 0x200c3ce83111071 0x9441f831196d2 0x2b74575851910a2)) (q (w 0x297a401c84d109e 0x187c4014add881a 0x10ec5674803909e 0x18fc3058af515a2) (w 0x26643b787670c72 0x2bae2d087130e2a 0x13443848a9b1291 0x1e745bb8acf16fa))) (q (q (w 0x146428a8b690876 0x20fc42383a915d6 0x2a6e304884d004a 0x2a6c567c6011091) (w 0x20dc421884b12c2 0x214c31586290c4e 0x213c30f8803109e 0x12f4184879c9007)) (q (w 0x20fc25a8b771082 0x20421a4a9b804a 0x2a6e54d885095d7 0x1c543b382a70c7d) (w 0x2bd6313884b0b42 0x1d944cc8b1909c1 0x1de415387bf0c7e 0x2104188851b0896)))) (q (q (q (w 0x20dc012883f0c0a 0x168431488430c56 0x213457a86271096 0x21244298851096a) (w 0x12043a742a79536 0xfc421a42eb85d6 0x1efe23a84ae8623 0xbae31f82eb0c71)) (q (w 0x187c40182a7109d 0x2ddc42442a7909e 0x2136012883f0c02 0x200c3048a11096a) (w 0xfa449942a7854e 0x24ce20785cc9007 0x284622785731352 0x204056895d0fc1))) (q (q (w 0x17a254dc3eb086a 0x27dc57ac2df0c32 0x137a5bec4b30756 0x2df423184ab1542) (w 0x189c421822d1536 0x20f44238b4d0c52 0x2664508862b106e 0x146438f871308aa)) (q (w 0x2d343ce844f16d2 0x20fc423883d09a6 0x2db4424422d804a 0x210431588370c0a) (w 0xa9c4278853045a 0xfa61f48430845b 0x12ba3cec44f1479 0x15f44bb4a3d88d6))))) (q (q (q (q (w 0x257254dc39508a6 0x1de43f081b11506 0x210c040809d015a 0x27dc1f58629086a) (w 0x28f454d844f16de 0x1efc31588370c4e 0xa9c1168847107a 0x2a86012883f109e)) (q (w 0x2a6c57e844f13f9 0x27ec18382fd0c4e 0x20f430288490ae6 0x2a84424c841108e) (w 0x213c012883f045a 0x162c190422d854e 0xefc37b82eb01e2 0x1384271851b08fa))) (q (q (w 0x267c4e887670e26 0x51c4ae86890d0e 0x2b43bc87e10362 0x10d44218081013a) (w 0x2a6c1f583fb0c52 0x18ac51e89f7106e 0x20ec42288470f7e 0x189c425883d0936)) (q (w 0x12d45b7885310a2 0x2a6a3bcc025107e 0x189c3bc844f147a 0x9441f8847107a) (w 0x12d442484b510a2 0x9441f884f045a 0x1752116c2a710a2 0x187c11647798462)))) (q (q (q (w 0xbc2af422d909e 0x2a9423a85e113ee 0x20f41d4894d12d6 0xa9c567838f108e) (w 0x213c1168025107e 0x26a444c84368fc3 0x1f8456788378752 0x20fc42786290c4e)) (q (w 0x2b3a3f0c22d004a 0x11ac012883f154a 0x1f842278453072a 0xa9c4278847107a) (w 0x258c1168025107e 0x228a012c22d0c12 0x24cc4bb42a78742 0x228c1e389768fc3))) (q (q (w 0x114c1c486290c4e 0x94426896088a7 0x1c6c28e4025845a 0x12cc21784ea845b) (w 0x9161228592885f 0x157241ec21915c1 0xeb42ae483f8432 0x13cc2d348438432)) (q (w 0x11e2012c02510a6 0x3ec55245a7890e 0x155c1e78948908b 0x21261d18b4e908f) (w 0x143c425c71b0b91 0x2c9c012484d8896 0x214e4ce831e804b 0x155a378c6f10e71))))))) (q (q (q (q (q (q (w 0x2d0428c48998ae6 0x112c373850e9147 0x24ce09e84e08dcf 0x2d924b0c5251291) (w 0x1404494496389e6 0x25ae4e785149253 0x27de279899116b5 0x25324fec3370c7d)) (q (w 0x29ac1d584b1090e 0x2b3e55d8b5a9543 0x184a570c65d14a5 0x131c37c456f8ade) (w 0x4fc0a18658964f 0x2d9619c8358969f 0x2da614982950ca9 0x2db6198897b16b5))) (q (q (w 0x195a5bec1130991 0x1cc20a0c141028a 0xcac1ac473189ea 0xa4c14a81f496ff) (w 0x2e0e27a8aaa9703 0xa2a5c2c0a10519 0xa644fb4b87857a 0x2d9c28a4b898386)) (q (w 0xac41454b67828e 0x2e3607885f09717 0x28de1468a37051d 0x95a5c7c2570511) (w 0xaf41464b918c4a 0x2e5620583f69727 0x2e5e28c899b09bd 0x27fa5ccc9cd0845)))) (q (q (q (w 0x2a414649ff857e 0x61407981889737 0x1846308863881e7 0x6745cec0310961) (w 0x2e8613785d2973f 0x6425d1c13d142d 0x122c2934ba58276 0x4bc11a8040974f)) (q (w 0x285c3608a4c8083 0x28c219412f866e 0x28c21b44338756 0xac45024ba98756) (w 0x9043484bab83f2 0x2d3430e469194a6 0x25ee4bd835a975b 0x10da2d3c5a70961))) (q (q (w 0x2ebe53b8b95972a 0x2ec61478063146d 0x252e21b894b0961 0x12bc5d9c3c50765) (w 0x2ede2398bb58966 0x2ee61558ae116b5 0x2eee0f481e7051d 0x29de1b8837314ed)) (q (w 0x12c235dc6bb063d 0x2ef61d58a6b090e 0x16425dfc0b31429 0xf3c2ae47358e6a) (w 0x2f0e1d4855e9783 0x28b25e2ca551689 0x147a5e3c20b0412 0x4ba28fca530e36))))) (q (q (q (q (w 0x14a42ce4bc98a02 0x10442304bcb8c4e 0x14e456188ec979b 0x252c5524bcf8a6e) (w 0x25324a5c3a914ae 0x9fa4a6c4870956 0xf1c25846a78d4e 0x19a403543c7879e)) (q (w 0x9e403446698ca6 0xc45d94a5784da 0x2d125d9c4b3095e 0x157a5e8cbc5005e) (w 0x12ba5e9c02f0062 0x136c2574bd581fa 0xe244ba82a697af 0x2f6616f8a78854f))) (q (q (w 0x6725edc5730ab1 0xe8c5e04bdd8102 0x2f7e13d80129783 0x2f86328869f0419) (w 0x1dd25f1c1530335 0x1e0a5f2c08b012e 0x2f965f287eb010e 0x14725f3c4450b91)) (q (w 0x2fae2208be99732 0x2fb63f281b10ef9 0x108a5f7c5010a31 0x25c3f24bf18882) (w 0x343a04bf390ea 0x325fac8f50026 0xa225fbc2b3055a 0x814009800d03d2)))) (q (q (q (w 0x2fe6009800d03ce 0x218c009800d100d 0x2fe61028bf897f7 0x2c425fec0b10339) (w 0x2c46145828900ba 0x2fe25fdc01717f5 0x4c3904bf9802e 0x1fcc00b87f3001a)) (q (w 0x4c00b880a97ff 0x202a600c87d001a 0x104c5134c038162 0x300a602c5cf0baa) (w 0x2c40f44c038156 0xac4144828d0496 0x302638783b0980f 0x302e17b80f90331))) (q (q (w 0x2202606c5250abd 0x8ac14449f393e6 0x72c58a4c0f8462 0xa3c1268a369823) (w 0x3056058819e9827 0x230260bc63108f1 0x1f6a60cc4430896 0x2eca60dc4f309ea)) (q (w 0x121c26d4c1d960a 0x1f642638796983f 0x239c26387a89843 0x30961e385829847) (w 0xfd61fa84eb0c65 0x12c401a84cf0081 0x309e27a87c08083 0x792614c9cb0845)))))) (q (q (q (q (q (w 0x1082393c65b0e4e 0xf6c211442187b6 0x30b623a8bb49857 0x2c405280ab0035) (w 0x297401985a6985f 0xe5c58687089863 0x84c17b4b0d89be 0x26404f89f89867)) (q (w 0xc42d38c1c986b 0x58c0b389f90166 0x30de31584788b4f 0x67a61cc031033d) (w 0x121c61b4c3b817a 0x2f5a61bc4b30962 0x2f5e1c4838f08f2 0x306c3e6850111d1))) (q (q (w 0x30f626387b49837 0x1b9a61fc62b0f69 0xa32620c4c7037e 0x1562621cbd3042e) (w 0x3116317862b0a56 0x146a623c38f08bd 0x17c12b4c498882 0x8ac0fc8c0f051a)) (q (w 0xb1c5ff422b8462 0xf40984c0f8586 0x1de62bf87789897 0x138a626c3db0fdd) (w 0x116c1ca4c4f87b6 0x314e148893498a3 0x186c11b83cf0b09 0x8340f882d298ab)))) (q (q (q (w 0x3b432b86a10d6a 0xa0418d831f0046 0x1b1c49e86b904fe 0xc7a62bc24106ae) (w 0x24f435c82810092 0xd5c62b86c718b3 0x90462c4c578482 0x316e120858e98b3)) (q (w 0x5ba62ec4f30fdd 0xfb421a4c5f80ca 0x290e0548a4287db 0x3186283834d0c95) (w 0x2812631c0330961 0x1eda632c20104ee 0x1e9a633c4bb097a 0x5940f34c69898e))) (q (q (w 0x31a446b4c6b82c2 0xf6c4874c6798ce 0x31b64fc898898d3 0x1ec2637c0fb095d) (w 0x12f43da4c71897a 0x31d600981e698e7 0x31de146805f0511 0x31e616282c117fd)) (q (w 0x67c0b1815f18d9 0xe241fb892298f7 0x31fe0de89f698fb 0x1872640c57f1809) (w 0x14f41c9853909b2 0x141064c83871a 0x1cac396869d0d2e 0x162988221048e))))) (q (q (q (q (w 0x1cb60d981c30ee9 0x268e19781bd1345 0x13661c4838f09b1 0x16fa295c3770a55) (w 0x1cb45f645bf8a76 0x2b761b98adc8e5b 0x2d523dec0170f79 0x3c5404b55871a)) (q (w 0x1bde1b686f69503 0x2d1a5bac39316e9 0x14d43a74b478016 0xf8e1b583e28e9f) (w 0x31824a6c3751299 0x7e46404bed8402 0x2a661008a9898c3 0x2f1a550c00f1541))) (q (q (w 0x8143de4bc783be 0x30de3188c368f7b 0x2c9a5d5c2011755 0x2dc5d74b278382) (w 0x16f613685bc975f 0x21925fdc86317f5 0xcf45b54c818c0a 0x2bfe0048afe990b)) (q (w 0x1e52643c98d0a31 0x95a644c8c70886 0x322e1448c7704da 0x202a646c389144d) (w 0x2bf2647c0150032 0x2ed257ec2ff05f2 0x14ec2e74c9188c6 0x191c2e74c938a72)))) (q (q (q (w 0x32561d984b08c8f 0x160a64bc5e317a5 0x1d9c5264c8d991a 0x18a443c4c998e2a) (w 0x327616f82f69937 0x92c0fb4c9f9806 0x323c16c82df1802 0x328663e89e0991f)) (q (w 0x8140f34baf975e 0x32960db87c29947 0x14aa588c0631621 0x1c3c2c24ca78b36) (w 0x158c48d4ca98ab2 0x18a44734563920e 0xf961f282469957 0x32b605a80af0e41))) (q (q (w 0x1c8a657c0171775 0xab45fb8013002e 0x5c3aa4bf78566 0x32c647c800d0026) (w 0x8c415682f90606 0x32d652988889967 0x32d2604cc090abd 0x1b9a65ac7430c3e)) (q (w 0x27144c446e78b42 0x189c3ac4cb7801e 0x32ee1ed84e49973 0x25da65ec3db0b25) (w 0x222220dc5cd0836 0x122c2574cbf89e6 0x2cd61ed8b349983 0x35a1e9c3d3007d))))))))) (q (q (q (q (q (q (q (q (w 0x18bc2954cc38152 0x2fd600b8bf4998b 0x1fc13d4cc791ea 0x5c0f6407f8b72) (w 0x332629b800d0026 0x79a665c2151951 0x122c2fd4ccd802e 0x1e4422288c28bf7)) (q (w 0x1f6427b88e6999f 0x1a5634a86c299a3 0x1962361c033086d 0x312209ac137026a) (w 0x283c2e44c999932 0x5660ac832699a7 0x157a66ac2a10dbd 0xf1452f4cd7998a))) (q (q (w 0x297e25784b3138a 0x1dd266cc05704f5 0x32346024cdb853a 0x1fec31387f6991b) (w 0xbf41838cc899bb 0x33862d087b099bf 0x338e3d886270f69 0x1eb400980170f35)) (q (w 0x64a3d6c7ad001a 0x343ab44a7894e 0x339647780170026 0x339e00b800d03d1) (w 0x5c009800d1025 0x2e6428b4ce99176 0x1f3228bc08b07b6 0x6444ae8b998272)))) (q (q (q (w 0x90439a896499d7 0x1af612086bc8e6b 0x1dec42d84f50a2d 0x145e43387c110be) (w 0x230a5ccc1471731 0x281c4814ced8116 0x14f41798bf4940f 0x2a2c2e7864b0582)) (q (w 0xbe45fa4cef8c3e 0x6ec0db877099e3 0x33d6263891699e7 0x33c629d82ff19e1) (w 0x33de09e81470f75 0x1e7c3f1811510b9 0x33bc2d98cf099f3 0xd7c3234cef8c3e))) (q (q (w 0xa044a9895c86bf 0x21c3c48bf48c8f 0x31e40d688e50c8e 0xb24148861f0c46) (w 0x188467282410f5a 0x254e160862517f6 0xa025fac0130035 0x131c5ee8515136e)) (q (w 0x254c658843b09da 0x33945fd87ad0482 0xc0c18082f915fa 0xa4454586210c4a) (w 0x173c16082bb06c6 0xd7c67786450b9a 0x5c006872286bf 0x108a322c8ed0026))))) (q (q (q (q (w 0x191a4a9c2811326 0x110c28b4993810e 0x1f043bd81bb10b6 0x26de22b85d48a2f) (w 0x17fa545c1cf06c9 0xa6c1ad45ff8922 0x1514110824695fb 0x5fc03c850a99df)) (q (w 0x21c4fa4cf18306 0x1adc3a84cfb8532 0x15c617382d30ae2 0x14f629e85390c39) (w 0x1ade02f805517bd 0x1d46525891d1105 0x316a55dcabb12d9 0xafc1b24bdf8b42))) (q (q (w 0x33fe42984e299fb 0x3406300832b18ad 0x642681c4ed0309 0x264a682c147010e) (w 0x13e436e49938482 0x279e19c89e69a0f 0x1b7a684c1531311 0x2ada685c4fd09f2)) (q (w 0x13f46834ab78986 0x1c9e2f787269a0f 0x9fc14080230419 0x170c1e0851c9a1b) (w 0x184428a4d0f8892 0x344668386388c23 0x13f427c844107c1 0x29345298d0f09e6)))) (q (q (q (w 0x1b3c3b38a0f131a 0x16841ad86c90d9a 0x344e34e8d0c87c3 0x12d449f4d158caa) (w 0x3466052819a9a2f 0xa2a2d5c4070b55 0x18a44644d1b84a6 0x13cc28d4d1d89e6)) (q (w 0x3486057828a9a3f 0x28da691c6591a15 0x84c1464d25816a 0x54c5154d27816a) (w 0x34a6306863c9457 0x34ae5b5860d0df1 0x34b604e83ef0869 0x2f9a697c1430c99))) (q (q (w 0x28943e54d318556 0x2ac3c289890372 0x6e60d080a50162 0x262631f858b09c5) (w 0x34ce23e83bf0ded 0xd161a28347102d 0x347a69ac62711a1 0x293469a4d378896)) (q (w 0x841df86d49a73 0x1014022848501c2 0x63c28c851b0c7a 0x1d940bb81750322) (w 0x1ae4341865f131a 0x4e4280831d0d7e 0x9c40bf4045866e 0x10163838a8681c3)))))) (q (q (q (q (q (w 0x2352242c4f51265 0x124c0c4465f8c3e 0x34f622585c69a77 0x2f364918bcd0869) (w 0x342255fcabf0ba5 0x1e144008c1102a2 0x7040e187cb0f4e 0x105c1ca4d09837a)) (q (w 0x26da20bc5d31416 0x4fc6974d3f8592 0x34be279863c827f 0x195a6a0c29d14a5) (w 0x174a6a1c091011a 0x123c20b4d458b5a 0x347668e8d2a882f 0x235c42e83310366))) (q (q (w 0x6840dc819c9a8f 0x18a446484f31a56 0x1fb446b885d0662 0x347446b41b99a8e) (w 0x217446c83310366 0x351e1ed8cfe9a3b 0x34240cc88b50266 0x23242798d2b0342)) (q (w 0x189c46882410c52 0x210446b885d0662 0x236468e87ed0372 0x341c5c041b991aa) (w 0x26264c4831e9a13 0x205a68ec3db15dd 0x1a626a4c2fd060e 0x1c042644d4b8702)))) (q (q (q (w 0xf842c84d4d8d2e 0x1dbc12085a118b2 0xcc414d835b0d8e 0x17542da8b4a87c3) (w 0x11646284b4b8ba6 0x2afa62ccb4b18a3 0x2af44c68abf8b3e 0xd643d382b10d9e)) (q (w 0x236419883091a92 0x232427981b910ba 0xc6a6a4c8d90c52 0xb9c5898d4f8482) (w 0x100c240874f03e6 0x1ae43b3863f0c7a 0x258c36386c9077e 0x13cc198835b13ee))) (q (q (w 0x263455f863e85cf 0xd6436486cf0ece 0x352442082e70522 0x223c31488c909e6) (w 0x217446c83311196 0x12062e081b90c12 0x21060e083090f4d 0x34e2240c1b90902)) (q (w 0xcc41ac86c90ece 0x13cc24088d310ba 0x210446c86291192 0x15844c041b98372) (w 0x21dc0dc88d48903 0x210663b8b8e8373 0x2b620dcc65f0371 0x116c2ea465f846e))))) (q (q (q (q (w 0x2f744b248cb8aea 0x178c17b4abf8d5e 0x2e3e04b895c95b3 0x1712523c3db148d) (w 0x1aec4b24bdd8a82 0x2a0c68246bb8482 0x9943344d3989e6 0x43c0898409008e)) (q (w 0x2a8c0bb831f0c7e 0x115434286610ece 0x4e419b871f0e2a 0xd1467e8816808f) (w 0x5de0dc82f905fe 0x239a132c603122d 0x1472204c91b09e6 0x15dc4db46699286))) (q (q (w 0x2a8e223874e8d0b 0x2aac28c84a51589 0x12742508b08894b 0x1a5419f44a5894a) (w 0x1a562258914867f 0x61a522c0af1489 0x9bc4bf4ac580b2 0x2d41474b0984ee)) (q (w 0x1e0c220878e99fb 0x2440a04c199832 0x13cc22188b69a93 0x17526a8c5190a3a) (w 0x354e22b857f058e 0x9246aac2af0515 0x356604b81929aaf 0x83c1464d5b822a)))) (q (q (q (w 0x4c6734d5d856a 0x16cc2e94ce7840a 0xb0c16387bc9abf 0x358e0a08b809ac3) (w 0x359614c808b1465 0x1df256ac29b15a9 0x31226b3c8750116 0x2aca6b4cad50e36)) (q (w 0x31226b5cc490e36 0x2a9a6b6c4411096 0x13cc3c34d6f87b6 0x31743ff4d718f2a) (w 0x1f5419e891498bb 0x1f5409d88e29ae7 0x35de4c7873c9aeb 0x13d42024d799892))) (q (q (w 0x238c48480970322 0x35ee3ea87f91aea 0x13d4202c4051749 0x13fc27d86de9afb) (w 0x8ec103828489f7 0x12960a384a49aff 0x155a6c0c4431711 0x6126c1c37706e2)) (q (w 0x1cf46b94d8580ee 0x5c5fa4d7386b2 0x14043eb4bf5801a 0x24005816e9b0f) (w 0x36161a68d849b13 0x362e20e80f318bd 0x12926c6c2991325 0x239c48d8d8f89e6))))))) (q (q (q (q (q (q (w 0x364e51d890c9b23 0x1a1233ac6750239 0xb8c5c04685858e 0x362e6c581849b2b) (w 0x536329867d0299 0x194e0de81c30ee5 0x230233ec26511a9 0x1fd26cbc8bf0b42)) (q (w 0x366e3fe8d998c02 0x1d220cbc153032d 0x3676009800d002e 0x269a6cfc1bd0f91) (w 0x368646d88191126 0x368e2e782771809 0x369648784f311c1 0x9d61a782750301))) (q (q (w 0x369e4bf861f140d 0x2ba26d4c1a70f85 0x13d43e14ae98482 0x19ce33989b09b57) (w 0x173a543c4f5150d 0xf7c2724dad84ee 0x99c67343df828a 0x69c09c81909b5f)) (q (w 0x36ce33083209b63 0x219c3fb8d050f19 0x1fac68287829b6b 0x1f4c04b8db09b6f) (w 0x36c643388bf0fee 0x1f3404b81a719d5 0x36e642f88b70fde 0x36ee43682411219)))) (q (q (q (w 0x36f627a89951749 0xa0c0c88cdb0ff1 0x239a66dc6af08aa 0x243448d87d91746) (w 0x2e946dc4dbf90da 0x21a412089089b83 0x21bc4ae87fe9b87 0x216c04b87e29b8b)) (q (w 0x230414e87829b8f 0x37066e087c09b93 0x180c4624dcb99d6 0x36d66da88e09b9b) (w 0x34e26e7c7651499 0x7044414d398362 0x6b43d04dd18f66 0x7043cc4dd38366))) (q (q (w 0x2e3c3cc4dd58366 0x375e3d287a90f3e 0x5c009800d1035 0x6b40d387969bb3) (w 0x1e640db87ba9bb7 0x23c46ce4ddd9bb6 0x1e9426388c49b3b 0x36e41ed8db09bbf)) (q (w 0x2fac28e871f08aa 0x25c6bdcd7b0882 0x1dec5c787869b63 0x15ac0ef8be09bc3) (w 0x77e14e85c90506 0x15ae4348b8f11c5 0x37620efc60103bd 0x131c4364be191ba))))) (q (q (q (q (w 0x377c6eb8b8f1bb3 0x131c3b84dd79846 0x146c6ef84430f26 0x19bc5ab4de38a32) (w 0xafc545466f88aa 0x1e9c0df87849517 0x37963c48bf496af 0x33cc3cb81bf0ee5)) (q (w 0x2a2e1a48a8a8ee7 0x126c3018d9111f9 0x1ee4263891a99e7 0x1f8c6e38dc09bcf) (w 0x37666ec879e9b83 0x180c4d98d5b0f6d 0x356e38f84550936 0x231a6f4c5010fb1))) (q (q (w 0x32226f5c7c90a02 0x37b628e851909e6 0x1f244638811008d 0x37be38f8455171e) (w 0x37c66f184f31bcd 0x37ce3dc84bd11b1 0x37b26f4cde91235 0x9e406b4ded9be2)) (q (w 0x377c220892c9be3 0x1e626fac5190a36 0x1dc26fbc1b1037e 0x37e66fb8775035a) (w 0x24326e6cdcd1169 0x237a6fdc9130a3e 0x241a6fec8c90c0a 0x1eba6ffc8d90c0a)))) (q (q (q (w 0x180c4644e01897a 0x2e8c4684e0391ce 0x23f46df86030f96 0x1f22702ce03135a) (w 0x1e4a703c7a5036e 0x2d5c30187b7037e 0x234c30189129c13 0x263428a84411c17)) (q (w 0x306c3138e050d7e 0x1ecc0db87d49c1b 0x231430088bc9c1f 0x231c6cb863e9c23) (w 0x385610e820c9c27 0x5fc0c284970219 0x13cc541892e82ff 0xafc1608c18892f))) (q (q (w 0x126c314867c9507 0xc0c6794e178606 0x22da679c1ad1c2e 0x19a224bc85b092e) (w 0x1b9a70ccbe51832 0x35c46d288e3053a 0x19f2373c63509e6 0x33cc70dc3030c3e)) (q (w 0x18ac33e4cf38936 0x33cc24d8e1d8606 0x387e24884ae99e7 0x21c225829d0d21) (w 0x5de0ea81769c43 0x1a244e88c4f1a69 0x22d40a384f3171e 0x34d646488d910ba)))))) (q (q (q (q (q (w 0x11546e0892f1b71 0x388e60d8df50e3e 0x38966f0829d0ad5 0x26646e586eb1b71) (w 0x37d438f871308aa 0x308a375cc1b1c46 0x1a1c389851d1bda 0x7545f28c190322)) (q (w 0x388e0c381890266 0x11546e08def1b71 0x1bac6fa836d0e3e 0x18044764e279836) (w 0x3542714c7bd1962 0x37b46b888e91846 0x2ae46df4d519bc6 0x1a24343899f0e26))) (q (q (w 0x51c5554ab99836 0x2ae46eb8dc11b72 0x37b60d6811f1836 0x13cc0a384c71555) (w 0x2f8441a8bfb1962 0x37144744e2b835a 0xd1c1b180e09b8b 0x38b62128dc881c3)) (q (w 0x38be5f289431aa1 0x125e4638ddf092d 0x2f9460c8e2d0505 0x1440ef8dfa9c5b) (w 0x108c373829d06d2 0x37142b58de1084a 0x272c5078dd70322 0x43c08986af08aa)))) (q (q (q (w 0x384438f87130e32 0x2f9460c8d511c5e 0x388a2b5c1ad023e 0x37ba6e2c34700e6) (w 0x372c6e08db9010e 0x154c4b84de186da 0xb0426d83950962 0x3726fdc201165a)) (q (w 0xe5c71682bf03aa 0x252401586af1396 0x37d41c4871f0e26 0x3714276850b0822) (w 0x8640f380731bf6 0x43410082f7040e 0x11ac2f08ded1c56 0x47c1ba846308ea))) (q (q (w 0x6b467986291a6a 0x371618182f90c4e 0x155426d84910bd1 0x12cc2578491874a) (w 0x34d408f8dc505ee 0x18a418181ad19e6 0x2f945698d509b8b 0xd940c381d50266)) (q (w 0x1462569c34700e6 0x306c55c8ded1bc2 0x123c3de82c115a6 0x14e44fc84b50926) (w 0x156458284af09b6 0x179417a8ca90e1e 0xc0c6e282df0bc6 0x18a469a811f05f2))))) (q (q (q (q (w 0x2b4e31381ad19e6 0x282c1b281d50ad5 0x43426d834701c2 0x118c2358ded1c56) (w 0x2c6318d8914ba 0x47c13e82f714f2 0x2b4c0d68cf31a6a 0x18a4313830305f2)) (q (w 0x36e41b68dee81c3 0x306c6f68a0b9b82 0x9dc38f818708aa 0x281428e80bf04f2) (w 0x1d8c160843b08be 0x282c6fa4763835a 0x75460d86eb1572 0x117405f82bf01b6))) (q (q (w 0x123c3de87630ad6 0x136c1c9838f0926 0xf241d384b51b12 0x12cc2578bb51766) (w 0xc0c17c80e10bca 0x34d408f862715a6 0x3860d68cf30c52 0x11541418e251b91)) (q (w 0x2f946a8871f0d5e 0x38617f80e08793 0x14646b886e70d29 0x2ba43c6456b8a3a) (w 0x1a5604387870ef6 0x1c7c22a86610326 0x51c47446e78ad6 0x38843c946eb90de)))) (q (q (q (w 0x379c263892d121a 0x47c37387639bb2 0x103c2e946e7835a 0x20de41b89a91417) (w 0x244a55cc4570592 0x147428789450c02 0x24b469b879295a7 0x47c6f384c71846)) (q (w 0x36e62f28aa49a6b 0x1e726e2c8470961 0x118c2358e2b0402 0x10442854de186ea) (w 0x37be03981869bdb 0x7544ff4e23868e 0x1e1402387cb13ff 0x319c2798d390a32))) (q (q (w 0x2054447885d102e 0x6b408f88c911b2 0x378455482f6902f 0x2a946dc83a91572) (w 0x378455448c98c4e 0xbdc53c8a6b0756 0x198434a81909b73 0x295c38f813308aa)) (q (w 0x10b42148a050a3a 0x1ef44bb82c10876 0x27e426d8393071e 0x12cc2578a6b096a) (w 0x36e416882df0bca 0x114c4648c251a7e 0x189c0d6811f04fa 0xbe4181881701c2)))))))) (q (q (q (q (q (q (q (w 0x252234accf30c52 0xea45e782a70bc2 0x1786313853f154a 0x2ef463189391551) (w 0x232617b8a790756 0xa04471829d0f0d 0x1984190818d028e 0x34d42b54a578d5e)) (q (w 0x295e1208a569a6b 0x34fe432860110d9 0x1c7c22a8db514ae 0x232416886e71a6a) (w 0x38431481ad023e 0x31f426d46e784fa 0x245de80a318c6 0x1f42464c2f714f2))) (q (q (w 0x241c47f8a09025e 0x36fc300890110ca 0x306c28c871f0cc2 0x136c1c987bd13fe) (w 0xa9c2f284af096a 0xf4425842a78c4e 0x35a01fc03f1522 0x27e401f809d00de)) (q (w 0x1b9c15388c89413 0x189c40b86950bc2 0x33cc0d6811f04fa 0xc0c17c80e10c52) (w 0xa9e040894281c3 0x136a070c2ff01c1 0x18ac0704695871e 0xa9e153851881c3)))) (q (q (q (w 0x331a373ccf50a31 0x306c37348c993fe 0x64c34387131192 0x47c7178497012e) (w 0x18044814497835a 0x23266c389188dcf 0x1e423b1c11f0ec5 0x22da4a1c8c30886)) (q (w 0xc8252bc85b1b6e 0x19846e58dc1031a 0x167438f823b08aa 0x125c1f9851d13fe) (w 0x2a9421d845f0a9e 0x16bc50285d30b9e 0xe4c1c787bd0582 0x12bc1e284b509b6))) (q (q (w 0x4407e82d10966 0x18b440b8b4505ee 0x6b4070830305f2 0x117a0c6ccf3023e) (w 0xf342e9827b082a 0xb042d783470476 0x11546e58cc7050a 0x35445f2871f0d5e)) (q (w 0x12c4243879c892f 0x2a941d48bcf1552 0x11e22a7c9c50a7e 0x86c0058a5d177a) (w 0x81c13e84970a9e 0x34c030859c892f 0x9ec2e783610aa2 0x4c037824f0b5e))))) (q (q (q (q (w 0x12ca037c2c91926 0x11642fe839508da 0x5c2d785d30b9e 0x232c01f806f03ce) (w 0x324c4e282f90432 0x16bc006406f8592 0x324c037821b140a 0x205c0c684970592)) (q (w 0x384181827d0c5a 0xbe408f81ad19e6 0x14ac5e183f4831b 0x18cc21484ea849f) (w 0x93c5da8c250baa 0xe4c1c787bd0582 0x12bc1e284db091e 0x4407c80fd0966))) (q (q (w 0x93e5a282f70016 0x117c25985530ba9 0xb046fd838f08d2 0x47c13e854f198e) (w 0xfd62958b2d138a 0x21ac48c8b430fad 0x1bec2e7843b0b3e 0x27fc23484b30aa6)) (q (w 0x14ac08f8cc71bf6 0x18cc1fa82c9138a 0xfd608f82f9049e 0xb0425884871531) (w 0x3094663803314ba 0x93c4e283f50436 0x9f417c818d11aa 0x6b467980e10606)))) (q (q (q (w 0x109452b418d823e 0x1c7c38984551396 0xfd65f28c191aa2 0x2fc214c9ff1c4d) (w 0x12cc552839707ea 0x32a4664862d102e 0x1f621fac1ad023e 0x20bc47b891b008a)) (q (w 0x116373886d115a 0x246c4738d390f25 0x1144ff86e710da 0x235425784b50c5a) (w 0x3f416883f5198e 0xc0c5a282f705ae 0x6340d68cf301c2 0xbe42148cc6808b))) (q (q (w 0x63410383c9017e 0x47c0d680e10606 0x166449c89a885af 0x2f3c2588847090e) (w 0x19f416b8aa50752 0x384181853f0c5a 0xb5e022818d023e 0x146428e84411bd5)) (q (w 0x25c5f543c99222 0x12c42438a7c87eb 0x2c01988d514ba 0x9f402282d70436) (w 0x1e42022ccf301c2 0x13c6c9836903be 0x81c1428e2d1b86 0x272c50781911952)))))) (q (q (q (q (q (w 0x1c4c38c86af08aa 0x147408781130e3e 0x1d8c5f28c191c32 0x63413e80450a56) (w 0x77e0d680e10606 0x24643eb8501008d 0x6b4454886b1056 0xf242638de8808f)) (q (w 0x331c4ff80471bea 0x6b418180bf05f2 0x77c0c680e1023e 0xea45e78dc483bf) (w 0x14ac29f81df05af 0xc0c0c680450cfa 0x388448941df81c2 0x21b448d8793121a))) (q (q (w 0x11407083030dce 0x243a214c1df031a 0x37a222cc86f0482 0x243224bc5190dce) (w 0x308409c8de9025e 0x37646f384c7125a 0x331c4ff8047092e 0x77c21480bf05f2)) (q (w 0x47c181818d008a 0x230a022c0e1035a 0x31b2023c9110882 0xb5a0c6cb450432) (w 0x1b0c5e241df8a7e 0x2f1216bcb4517a2 0x10a64068b450066 0x12ba24bc6e7122d)))) (q (q (q (w 0x1122a9cbc5101a 0x250c615404585fe 0x272c461890b11ca 0x1b0e5f28d510e26) (w 0x23943eb80971af9 0x1b0c4ff88c31216 0x18c40d682f9198e 0x114070862f0606)) (q (w 0x2ae446a46fb823e 0x153c5e147638c62 0x9f437d876311aa 0x384317852b19e6) (w 0xc0c24b46fb808a 0x1bee07086fb0ec7 0x22d404b84410cd1 0x18c4361466991a6))) (q (q (w 0x23941ed890a8d87 0x18c46ba8c1b151a 0x115446180970322 0x1b0c4ff83c90e3e) (w 0xc0c31782f9198e 0x47c0d680e1008a 0x14e42ab43c98df6 0x205e0ef867c8d87)) (q (w 0xf2453ec62f0a56 0x1bec02280e10606 0x11617f80e10ec6 0xf2638984431851) (w 0x131c0708303122d 0x346664045808a 0x20b2070c013040a 0x239404b83db028e))))) (q (q (q (q (w 0x1bee43588c31216 0x271466384871bf5 0x19f42af84b10966 0x1bee29586fb072e) (w 0x19f45e18ab90a9d 0xbfc31182f90df6 0x1884295830304fa 0x187c18184970c3e)) (q (w 0x189408f81ad008a 0xf6c1fa454f808a 0x371c0a388b68df7 0x2aa60c9818f012e) (w 0x1a841428e150501 0xf7438f86570d5e 0x25c22083f50a3a 0x22d408781130482))) (q (q (w 0x234c334885d11a2 0xfd60d68815111e 0x19a638f813319b5 0x75c5f2851d1c46) (w 0xf1426d46a19832 0x11240ac4af0966 0x31542ab48b58c3e 0x35ec4614ab98956)) (q (w 0x30a64ff80d70102 0x9e413983650d42 0x122400983490c96 0x11e422e8393091a) (w 0x1a86310818d17ae 0x2f846ce86fb19c9 0x36c446146fb99d2 0x3ec07b839500fa)))) (q (q (q (w 0x8044e286a108da 0x2c8c5d386210df6 0x81c31182f91572 0xc0c6548219007e) (w 0x11b617f86210a56 0x2f9428e8669030d 0xd946148c1903ae 0x1174325827904e6)) (q (w 0x1d1c1c78493091e 0x12bc2598815078a 0xfc37d834908da 0x188c65482070432) (w 0xc0c17c86210a56 0x6b408f83f505fe 0x14fc45a854f19e6 0x205a0ebc0450c42))) (q (q (w 0x22d429581d70606 0x75e2a780450c42 0x25c6118b351bad 0x243422086231bbe) (w 0x47c181892d1bbe 0xd262638621035a 0xd2418181df18cd 0x47c310852b03ae)) (q (w 0x75e45a854f008a 0x75e0eb88b50ec5 0x217a1a4cc870d7d 0x330429343c5984e) (w 0x18940eb43f58e8e 0x385c62e4045808a 0x11408f8d5b0a32 0x25458f842683af))))))) (q (q (q (q (q (q (w 0x118c0f287250cae 0x137c2c9814b0292 0x272c4cc876f189e 0x31741ed85190e26) (w 0x1f9c29f86290fde 0x366412087ed0fba 0x1ff43f186270fee 0x1143f5830303ae)) (q (w 0x2ffa04ac0450ff6 0x52617c82ff13fe 0x37746fb8775008a 0x256022811f012a) (w 0x25426383030ff9 0x11ac5524095808a 0xbe463c88370f3a 0x1fcc31386291366))) (q (q (w 0x25402283030fd2 0x1ff46cc80450ff6 0x1c9a0a5c0450606 0x25cc5268639066a) (w 0x1dbc507876717be 0x146438987190e2a 0x11c455241d78b42 0x1fdc0eb8c5d1366)) (q (w 0x1ffc3f887dd0c4e 0x366429f87f90ffa 0x75e3fe84c70ff6 0x37746fb81490ee9) (w 0x254181814b03ae 0x25602287e3023e 0x25430f80450ff5 0x1ea2022c04513de)))) (q (q (q (w 0xc2c5fa40958c52 0x331a0a4c1b10f12 0x4ec42f414b868e 0x75e0c88ceb0f82) (w 0x1ecc3d88e210ee1 0x125a22ec79f0f72 0xcc10d446d8c4e 0x153e2258a528a4f)) (q (w 0x1bda334c6050fd9 0x2a9c27083d901e2 0x1a244cf89d115d2 0x341425284bf0986) (w 0x2542798d39028e 0x1ec41b287710342 0x1eac31382c113fe 0x1ee418187b70f32))) (q (q (w 0xbe43d683470f3e 0x256022830105fe 0x1e6431389ff08b9 0x25417f82f90f5a) (w 0xc043da80450602 0x34a428c4095808a 0x1afc35c898d0eca 0x338c19b8501142e)) (q (w 0x2546ed87970272 0x1e643cf87b90f6e 0x25602283010606 0x254022861f0f69) (w 0x117614e884c812b 0x11461f83010129 0x110c21240458602 0x1a864bc8280812b))))) (q (q (q (q (w 0x1bee3c98d3d1225 0x306c7028c670691 0x2342393c7730693 0x31023a3c8ff0c0a) (w 0x12f446947638b42 0x293447147ad8f66 0x1fa663888d08fbb 0x189c31485e10691)) (q (w 0x1a3e0a9868e8bc3 0x1fb6480860511a5 0x205e3e886050f95 0x21363cf84bd10b9) (w 0x1d8a45ac601120d 0x219c434886d053a 0x1d8e437879f0ef6 0x25ce3ca845d1229))) (q (q (w 0x244c4868a0f1a81 0x26b430187190f26 0x158c4b949798a3a 0x19847024563922a) (w 0x25ce21d85150e3e 0x2c545128a2b0e81 0x285e61a819c93df 0xc0c3aa860318d9)) (q (w 0x2ae602281c9144a 0x724591c1530331 0x25e455f88d0966b 0xb0428a8e090e3e) (w 0xd1c1b282911506 0x380c313800d09e6 0xbe44d688fd119a 0x6640ab8a3f05fe)))) (q (q (q (w 0x1140e48b351572 0x2336181830118ce 0x341a384a306c9 0x4341c4838d0a16) (w 0x12c4590846b09b6 0xc0c18082f9119a 0x6640ab8a2505fe 0x2ae40e4819d0062)) (q (w 0xd22251c045166a 0xc0c25187730c52 0x1f4a466c6270602 0x2346433890f1686) (w 0xbdc248c4910965 0x27e416f84750f7e 0xc0c18086290e4e 0x256a393c6270946))) (q (q (w 0xbdc16f897993f2 0xc0c13e87270436 0x291c3e4472785fe 0x231a541c7cd0fa6) (w 0x27f448788e9148e 0x1d9c389876f1506 0xe3c6fd4a478e2a 0xf342e7845f0aa2)) (q (w 0x306c523859f0ba6 0x2a0e056894a8aa3 0x179422f838f1029 0x167c17b85d3079a) (w 0xc0c1808a470aa2 0x18a460d862706c6 0x1dcc28c85170aa3 0x306c31380150602)))))) (q (q (q (q (q (w 0xbfc00984a30c52 0xd8c6498a8305f2 0x145e0228727119a 0x145c6a885511bb1) (w 0x18a464980131506 0xbfc18182f9008a 0xd8c18084a30ee6 0x145e4668727002a)) (q (w 0x80429189390961 0x11ac2cf8e290bae 0x1dcc5da8d51148e 0x36ca2a8cc1b184a) (w 0x146c468871f0482 0x281421d81330b3e 0x2b42ea819f1926 0xc043b982f90aa2))) (q (q (w 0x3094022862706c6 0x9f453c82d105fe 0x233428b86291836 0x34fc25183030e4e) (w 0x1f3a28bc3030a2e 0x20d45f08ce51746 0x18c66c45518026 0x154410086b7033e)) (q (w 0x1c7c52386610b3e 0x17843148c1b1aa2 0xbe402286270ec6 0x128c3b982ff0606) (w 0x1c9c1b183610602 0x17945da45518a2e 0x180419b87d08baf 0x1c7c3308dbf063a)))) (q (q (q (w 0x24322b1c5630ad6 0x3084496812f0c02 0x4cc2b189271bce 0x189c2eb80ad033e) (w 0x34fc4ad86291836 0x154410d82f705a2 0x11413e87270a2e 0x128c3b982ff0606)) (q (w 0x1794582412f8602 0x4bc10c82f7119a 0xbc2f282f68a2f 0x5b461c819f0966) (w 0x2c28b895b0c52 0xc0c022812f0012 0x36b41b2412f8946 0x2c05e45178582))) (q (q (w 0x67402e816d108a 0x189c31483490332 0x1dcc181804504fa 0x154609783010946) (w 0x17405e884513f1 0x2c10d8c0a8ac7 0x67402e816c8ad7 0x15ac25186290332)) (q (w 0x11417f812f0aa2 0x11c4590412f84fa 0xd143018cb08947 0x25cc2e9434593fe) (w 0xd141a88c1b04ee 0xd161648b3118ce 0x5c25985fd0a2d 0xd1450b84751816))))) (q (q (q (q (w 0xb243138c930c52 0xbfc181830105f2 0xd16022812f039e 0x7b44ff8ca31951) (w 0xc0c17c8a251456 0x145e0e78b1505fe 0x319c1a48e0d1c0d 0x18a40e7819d014e)) (q (w 0x189c022812f0a2e 0xd161818301068a 0x11d43df84911815 0xc041a28a1705be) (w 0x11409781cf0606 0x15ac50b895a868b 0x9f409781cf068a 0x4be17f8303008a))) (q (q (w 0x2f21a2c3030cfa 0x297c55284eb00c2 0x31d21a4c38f08d2 0xd2440a8dfb08e6) (w 0x14ac1278c6b033e 0xd264e28b470c5a 0x17bc24287df0ed1 0x239448c886b0bda)) (q (w 0x1c5c3ae86130fae 0x19843898999122e 0x30f460d851b0e3e 0x173c21d8561122e) (w 0x37c00b85af0ba6 0x16bc52044919926 0x79c5eb80131506 0xd243198491168a)))) (q (q (q (w 0x324c1a2849b138a 0xc0c18082f904fa 0x7241b181a105fe 0xd26022812f168e) (w 0x378c14e808b1371 0x244446487911186 0x14ac65481df040e 0xd2433e82ff0c5a)) (q (w 0xc0c09781a10392 0x1f5a248c0450602 0x246431e886b066e 0x11743b389170c16) (w 0x146448887910e2a 0x3ec61d44eb9836 0x126c5a3818d16ee 0x1c4c6a84517895e))) (q (q (w 0x118c49983a91332 0x376461184af0962 0x306c27584b51842 0x7241a4867d0922) (w 0xc0c09781a1008a 0x4bc18184970602 0x12461a389da8693 0x13ae0cc85630339)) (q (w 0x66c02a814b02fd 0x52e512874102a6 0x9f45a384eb0cf9 0xd240978303008a) (w 0x15ac5e8819c8337 0xc0c0cd84968693 0x1bc319419b825e 0x19f450b89c91816)))))))))) (q (q (w 0x4bc17f83030602 0x1be0cd8045039e 0x1bc4f78c6506a1 0xbfc1818b310592) (w 0x1140cd81cf025e 0x73c58a814a80df 0x230c023896a8297 0x12cc2578397096a)) (q (w 0x306c1a480fb108a 0x6640ce89c90102 0x1bc0a58345142e 0xbfc097819b039e) (w 0x11413e82f90602 0x8f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(18,1425454),(21,109962371203209),(31,968366289063059590),(32,75263565262766356581957767),(34,12953305135),(35,138551418634287),(38,827043686533867342118183862342),(62,9334975834338937225364),(63,343044507442768502263795587876567878074506),(66,12322888955985366491143),(74,1504245710948802574),(112,1026919682631073959),(121,8117414157133615882380),(154,123615100178952994481725446),(159,117570471193471488694116358),(160,122407096840658888262115334),(164,58337017233056073467043871),(166,1338782645162543749576811622776838),(172,6936818042713054355603),(180,981886983952629915),(181,125903880405126),(187,7896075760540889260118),(191,465519862336850895076083253388),(198,8929264565453725974614),(203,716158662683533451),(220,117660630597718),(235,86446239720617418101612558),(239,9150666051479267893455),(240,10994736881380184383498),(242,23757373539),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(250,14905419600110310195234),(251,873793445264703622),(258,107214464712872),(262,1324114368224616454),(269,1035923583082487942),(277,128655344132265),(278,202865801560096),(290,13355924648406880313355),(291,13282196222757367775272),(295,2810231495336879599418366647519836645690228888),(296,1058448728514674830),(298,1053944579064430763),(299,1053944578930204810),(306,16644980823),(314,41875144472763757057525538908229812372),(336,123616834470152191827386402),(339,5276183184627309207574),(361,168228769128466),(363,73148498525821505893679250),(366,16308986022),(368,1089973376486105234),(371,170161124152283496592122683575818258866208),(373,63140865398122214537117884574230708290),(392,1058460275534053515),(415,2515266397298923014271456770277404),(416,1085473625619144864),(420,73148498426724170941595807),(431,139104396050625),(447,2974049),(448,14794739153262386675778),(462,12027664488512367419398),(463,827042477460455760500823244872),(472,963883583378350214),(473,1035941177416278150),(474,69521130771167260737863874),(482,981886983817895994),(483,15638126793),(484,1589814104137277454),(486,132506990485680),(489,1049431082355728518),(490,7969930299079226892424),(495,12765628834200420605963),(496,2535581007247792619714919440703520),(497,262473514573395310948597170186),(498,2434149150677748454006948261855266),(500,1058460275534569670),(502,1058466322915647630),(505,981897982156300426),(506,1117027414004392116),(507,1053962173263995018),(508,1053962173398212746),(514,264946977058585738679398146062),(516,1135043460169924701),(523,72846193342493847952310448),(525,9298244509318241714317),(528,12322906976431257542726),(532,8929260075601551114414),(535,66499000721098271890817167),(537,7933036814230610911367),(552,8412670175645416308881),(553,1135040712935071945),(554,3547423),(556,9298212957725321977899),(558,4169432583401271197713),(563,1522263958689046546),(566,16644923622),(571,981902380739747986),(572,1089990970819895442),(576,127008761045097),(578,1558295504352665629),(584,1085473624679514269),(587,16644980966),(593,1094495120403849351),(594,3394610784961363705887),(595,10551929462364255281166),(619,9187505488733100589209),(620,119311374590104),(622,13577366650333239771215),(637,15052993575241854238749),(641,2515266406971510306941989988876316),(643,9335079443521531822237),(644,175926223011865),(646,138553297944732),(647,1585329197147226129),(651,4908915117671781285189107621953674),(655,309519165923766793322409361440),(657,72846267160992591470190726),(659,1035937327380496551),(660,16242229475),(661,16242262243),(670,16711983320),(679,13577366650333239312401),(681,73148498561854700959154310),(689,69823398966408086924943494),(695,7627077364375599745628966268502056),(696,540496282352246802),(700,9187573052624927908041),(704,1080992019110232232),(705,1117020816129196200),(706,1117024664621220008),(723,73147945028897312072679567),(724,13429734148749316948012),(725,2515288693821595332952751874785324),(732,1135039063399416012),(733,1135039063399415980),(734,1080994218401956011),(735,1135037413930541228),(741,9187577559523492823249),(757,53199119357155448965939336),(760,3689583029963033214994),(761,1139547611231748312),(765,1135041812513841332),(766,136355079839911),(767,138555110105305),(771,224308425965654),(776,940940819941246109653683372112),(802,1035926881885814886),(803,225322920576877649162462814222),(806,14351864145614343323654),(807,8486466158039661658246),(808,14499438098204019736582),(809,85771571175457),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,3023169),(815,15503999145),(816,3547451),(817,309519165923766794971811274812),(820,117658348216350),(821,3350797),(822,3481873),(823,8782503735888453515113983645982734),(824,10219946622982417875010),(825,10293733599277256081474),(826,14462634676551925514246),(828,3449113),(829,3547417),(830,16644980950),(832,3416349),(833,3514653),(834,1085494517682217105),(835,3383583),(839,932333094467510411),(840,309519165923712734181814820878),(841,14499591230488700059682),(842,1117012018358452376),(843,14499591248083033849922),(844,219910379454550),(845,788217906391629963),(846,3186983),(848,14508844018487257410519054),(849,3186987),(850,3219755),(851,1445681871819456550),(853,3481903),(855,3547439),(856,7896143326083057836171),(860,3383611),(861,32340979549718945017839630),(862,32644945066126123295170586),(864,3121467),(865,127008962789574),(866,80273610948675),(872,3547457),(873,3187043),(874,2028448957264014187361744988487686),(875,215512332943446),(876,209463139827744),(877,222109402710102),(878,14942313105852063088706),(879,15052993570294320398402),(881,3285319),(882,176477790994464),(883,16242229369),(884,3219787),(885,9298140900131283918875),(887,3481935),(888,2974031),(891,30226318708694410943070226),(892,414379548592275488),(893,111230326070549527470637104),(895,2892119),(898,2842945),(899,2842911),(901,3514715),(903,127008761258150),(904,80273610948709),(909,3023201),(910,3219811),(912,711649014735487006),(913,1035908187906162790),(916,3383655),(918,105563720646689),(920,3357703773920434716701),(921,1860046026913169450),(922,32644945066125572801159182),(923,32342381650910976496189482),(926,1441214007527989280),(928,133050705985670),(931,128658297241706),(932,1080944184179867760),(935,36272091504896278249619508),(936,8855301942176215605295),(937,702641815480746012),(938,1116972981198831736),(939,1053922586415644778),(940,15705358563),(941,396360199998488593),(942,3449209),(943,596757225119548087985425981574),(944,2842959),(947,3416445),(951,3383659),(955,11946549383),(956,136905372598441),(973,684627416971264024),(974,8892357580805304344770),(982,1080981568514555993),(990,1026919683100868776),(991,133605160050835),(995,1441187618846146589),(1006,940906973449409311594649436220),(1008,9298244509318241714379),(1012,1053959970750283865),(1014,131956832125040),(1024,932332544577454225),(1025,1058459725644046478),(1027,837749804301860922),(1029,864771402066083904),(1030,126457998590099),(1031,109411771653769707727052827),(1033,927821796849270862),(1034,1117010919316668568),(1035,126458199769116),(1037,981864992377716826),(1038,1562766664964194318),(1039,64080595611984007657504902),(1041,19949194714727321077628934),(1042,66497856896837421320347796),(1044,24181431311140196295327758),(1046,23879015370781403396653070),(1048,87971600752655),(1050,1135006073687965820),(1051,596757829619378413292138127536),(1054,127008761307271),(1055,127558852591751),(1056,8633913992795529773222),(1057,127558852665479),(1058,1040449725315375251),(1059,74962256293719262833090758),(1060,1121523315976560841),(1061,1589832797848731696),(1062,963872585039945786),(1065,1562782060006162458),(1100,1121528813870399686),(1105,4612172457770584866848),(1114,138553901154425),(1125,1085494517279621265),(1150,136353804664890),(1166,864786795631353905),(1167,1504264403250921542),(1168,1026942225639678146),(1169,113813011112078),(1170,2629919),(1171,1117019161626460249),(1172,562998336295272477),(1173,1292568831210160160),(1175,10551947470165694996502),(1176,708176663915671796788658446358),(1178,238048629882912),(1179,157784281055264),(1180,1117012018828288152),(1181,8412692696941886718105),(1182,3383599),(1183,1585315452715278367),(1184,2892063),(1185,133054732566609),(1186,1080990364070625361),(1187,1080950781651853342),(1188,74962256293719262832951494),(1189,1040456872678252686),(1190,8412692696942356586638),(1191,3481963),(1192,1080983767806247005),(1193,24181431311148993462222862),(1194,8855139778499468304443),(1195,96722109052197495596605472),(1196,1585329197147168785),(1197,16644882646),(1198,10551947470165694996494),(1199,10551947473466041819150),(1200,614091710584585833374241325254),(1201,37782289566731082144284704),(1202,11142315338119512449038),(1203,747772005199160331514836926478),(1204,1080959577744744497),(1206,1441220604597854256),(1207,14020088512500382261301),(1208,132506722082992),(1210,14430118089),(1211,9298244509318241714380),(1212,1117019161224102022),(1213,19647258443765338347929626),(1214,4611978784842115792927),(1215,1121528814205984944),(1216,127558852821167),(1217,3121505),(1218,127008090284167),(1219,932341340871843994),(1220,63145348290970494991996903881989120026),(1221,76168193357941247314985006),(1222,3514721),(1223,2892097),(1224,176477790928928),(1225,264946673646399610962649014289),(1226,157786093256736),(1227,3121473),(1228,3383643),(1229,2892123),(1230,2842939),(1231,3416379),(1232,1292566082363932698),(1233,3394561233270834855965),(1234,1134987379708313724),(1235,2028448957264014187371642338213922),(1236,1040449725382910154),(1237,2398292928205429145614),(1238,138555109851260),(1239,15503605935),(1240,14315123807345938333762),(1241,136353804435486),(1242,102815075917971),(1243,1085495067438088337),(1244,1589797059895279630),(1245,3394597262067920928800),(1246,120411020517523),(1247,7084265876919165763648),(1248,106662426919046),(1249,96217939001483),(1250,1761475),(1251,113811198828698),(1252,120407261962387),(1253,3383631),(1254,2892111),(1255,1589814654229069838),(1256,3416411),(1257,9298280537558256320614),(1258,1040449725382910094),(1259,2744607),(1260,24181431293125797785845777),(1262,1139543209829310624),(1263,62871780463815627174445190),(1264,1035945575462789254),(1265,127558852591791),(1266,127005338452110),(1267,123617277192009961460531234),(1268,1134992872366907451),(1269,8486340029205837258813),(1270,1089973374874558525),(1272,15503745190),(1273,12885770304),(1274,2398292919958622093326),(1275,37782289530702285125320736),(1276,118207299010694),(1277,9187573055923462799573),(1278,14020088505352482938909),(1279,106114483200145),(1280,118761685950611),(1281,118211795427475),(1282,74962293209726508034556072),(1283,16242229462),(1284,35727221640477549015278611078812147846),(1285,1085481873164558512),(1286,8855414550312466382990),(1287,3481969),(1288,9187564043225576104141),(1289,131955691233424),(1290,1040445877024571527),(1291,968361891486384273),(1292,1441187618040840209),(1293,6494024117452704669832),(1294,34156139382775536758947882),(1295,87421711761561),(1296,864788446912544912),(1297,209461327659040),(1298,87971601817747),(1299,1135037413930401964),(1300,2398346977998832664602),(1301,720663362090967179),(1302,2028404384168011861222355525255174),(1303,132506990542897),(1304,11142315338119445266446),(1305,19647258394225192691040270),(1306,37783212016548400826384464),(1307,8633913992245169733770),(1308,977398780709625990),(1309,9150422825756194070571),(1310,133605160050901),(1311,113810192195719),(1313,932349038459986065),(1314,932341341543014539),(1316,3416427),(1317,1080943079768596527),(1318,14020088508102268911676),(1319,12885639232),(1320,118761685901513),(1321,13577366650333239574576),(1322,126455515504774),(1323,5801308950768048777645503533146144),(1324,114363102093451),(1325,7084252354570109820987),(1326,118211594215559),(1328,936862535503962271),(1329,936862535503896711),(1330,8855301946026721869968),(1331,616566985867709920896671514656),(1332,12885917760),(1333,118211594543239),(1334,7084387452663326171179),(1335,76171514204269013838266580),(1336,941366134929875098),(1337,874060931337305936670510252112),(1338,75264635363109006095352008),(1339,113812541137055),(1340,126455783997574),(1341,106115020226720),(1342,9150675063626660438203),(1343,1657386792527913033),(1344,8412683683694915035271),(1345,8523422700980246143115),(1346,10551929440923711389721),(1347,12765628834200219279389),(1348,1441220604597633053),(1349,1139516820207952017),(1350,4169378540207890579470),(1351,13356005721448725102666),(1352,13355909257),(1353,1121528813870252208),(1354,76171219020335037466517712),(1355,32342381650910976496230442),(1356,72846340898429289400500397),(1357,5111783787106199801156788100366530),(1358,3246987262537337356310),(1359,3246987262537337356302),(1360,1026938926433157255),(1361,297140974678057501441261060148),(1362,127008023134415),(1363,1558314196654440474),(1364,5801308950768048777592174132060182),(1365,3394610785512663023642),(1366,87421443252366),(1367,986376289995956366),(1368,3246987288378746650656),(1369,1657386792527921231),(1370,132506655146153),(1371,1585333594590093344),(1373,37782916774043986845720624),(1374,4612172457769041354777),(1376,15201049472919740842016),(1377,1044962122311327951),(1378,66497856824778177679360139),(1379,1950127362490499101),(1380,1121528814205984976),(1381,113813011087441),(1382,114363102478471),(1383,309517654212968340240143351840),(1384,4169450606598894059600),(1385,871584749913196883003438268433),(1386,13577312604387052888111),(1387,190771442090016),(1388,16309313702),(1389,136904701657257),(1390,1026942225639629000),(1391,70126220951341723301773506),(1392,11843372707404541722672),(1393,1121530463808970968),(1394,936862535235461255),(1395,226505569992736),(1396,94904624852840169098043423),(1397,114363102478351),(1398,3394561215127013769238),(1399,12765561280205473407007),(1400,184174372323360),(1401,27808245686013319186735121),(1402,9187573047676186017939),(1403,10551893412126692425745),(1404,1504311682318065678),(1405,8117414157133615824923),(1406,11806425149670160719904),(1407,981886983818403975),(1408,623997044324487282064988283088),(1409,113810192195729),(1410,127008023134343),(1411,106113609998385),(1412,1121528813870096557),(1413,132505111232621),(1414,60147454136610015368790030),(1415,69521130771167260804972683),(1416,7158129430351393734795),(1417,2271899778577775247328590166507564),(1418,87971601719431),(1419,13577366650333239771216),(1420,14497275987),(1421,4169432579004432777248),(1422,544757697290793403921059741836),(1423,14430126151),(1424,118211594018951),(1425,87971601817739),(1426,235851418894416),(1427,544986136809275417),(1428,9298244509318174679241),(1429,104580053358429769665429575),(1430,1085494518957662409),(1431,1558361475721682970),(1433,70126220951343373106135234),(1435,238048629981216),(1436,194068164870176),(1437,941302904017879072),(1438,623997044361353740367232049351),(1439,118761685852295),(1440,1589839395187032124),(1441,4612172451171568713757),(1442,133053390569618),(1443,133056410632327),(1444,100953275899622720008749135),(1445,616566985757421333402327842989),(1446,9187505488733838868674),(1447,123615100291544634567647238),(1448,26599578125296231761788953),(1449,623997044361412295409798979800),(1450,9298280542513911234761),(1451,963853892805378081),(1452,1441220604597854240),(1453,11806479192865622065184),(1454,10883876259756947619846),(1455,100953275899650754803785802),(1456,12550717587),(1457,616566985867709920896671506464),(1458,1441220604597805088),(1459,27808651554918638796890143),(1460,117269494144196338226946082),(1461,4612208486566060326944),(1462,37781330205425513064038426),(1463,118761685901447),(1464,194068164771872),(1465,414379548592177184),(1466,9335174029561080512725),(1467,127008090284239),(1468,936862535503929483),(1469,14430027859),(1470,6977446036167375821851960610578439),(1471,1441187618846318624),(1472,122105197422654854925770786),(1473,3357703783264471457818),(1474,792729752825897095),(1475,1085463728873414798),(1476,37782289530702285125312529),(1477,1085463729074946190),(1478,3689722642101707309096),(1479,86441553765684210439553055),(1480,1139539360129310858),(1481,1085463728604979342),(1482,70730204160228680669446282),(1483,3394610785512663367712),(1484,981870484633411611),(1485,932341891634348177),(1486,118761685377159),(1487,972895727750733959),(1488,1085497266528559277),(1489,94905289007702009469853725),(1490,10551947455322220896270),(1492,968388282986668167),(1493,9150670557827942441133),(1494,75264635327079108692246722),(1495,38884584370724171464149310769110007942),(1496,8633913992245169840270),(1497,1035946125889749135),(1498,1035946125889749126),(1499,8486488680436113498246),(1500,309519165923712737481087778833),(1501,7158124910807975280774),(1502,118211795869831),(1503,1040445877024710791),(1504,1040450824827379878),(1505,1040455773166624934),(1506,8929260061855977717894),(1507,2089335797133173826439968242941962),(1508,37783101309035418944249882),(1509,1062978720112394410),(1510,8855432564711244300430),(1511,125908511481958),(1512,8929260061855977717903),(1513,127008760782983),(1514,118761685672083),(1515,74962330022141614280081554),(1516,1094501164966371462),(1517,1121528813870399654),(1518,13577312604388663779376),(1520,981883686357368922),(1521,720663362090942603),(1523,13577312602188029493265),(1524,3246987288378746339342),(1525,4169360520861242884110),(1526,76473561164692741804105885),(1527,1585335794216992797),(1528,1504264403250921486),(1529,7600923336362504347663),(1531,69521647212432485109850214),(1532,8412526042313250930856),(1533,837768498281513018),(1534,96218006151303),(1536,864790096045736000),(1537,7084337941660231131200),(1538,9298244509318241452204),(1539,72844938756707060769087634),(1540,8523413693231168536710),(1541,91270203826323),(1542,1094503917571063974),(1543,8892141388778314014750),(1544,87421443252359),(1545,6862977020473640075402),(1546,96217939001479),(1547,1089987672217706642),(1548,131955220938833),(1549,138553096110173),(1550,968389382431170695),(1551,1117012018761105560),(1552,1116978479696125980),(1553,1117012564556595289),(1554,1117020816129319080),(1557,12322906976431257542670),(1558,8966153565948462915718),(1559,788217355763310608),(1560,8929206034602898112647),(1561,11946811527),(1562,968361340858146959),(1563,118210789073042),(1564,109412078534791),(1565,62266099893248066233385094),(1568,4464621031972453687313),(1569,1040455770549117063),(1570,1044962120163614886),(1571,959381633421082768),(1572,1585329197416046624),(1573,7969898751338826858641),(1574,8043492043707663343646),(1575,12765628834750780792858),(1576,8892357580805304238225),(1577,238056146214944),(1578,16108036313),(1579,2170470387308417323557815390167074),(1580,616566985757421325704538464401),(1581,13355929156955920621615),(1582,1135026963468754974),(1583,8043694749126906568850),(1584,9298280541963685331113),(1585,118761685573767),(1587,136353804386393),(1588,9298212923638247186507),(1590,80273610948694),(1591,118761685475475),(1592,1053925882802675799),(1593,133051108237399),(1595,96768768655499),(1596,8892199937224012447774),(1597,842260551023247446),(1598,8634058125027780444298),(1599,37782289530702285125320733),(1600,126456320155706),(1601,136904567341208),(1602,4612208486566060097565),(1604,1135020365459718225),(1605,8744810635517526139046),(1606,5111781311226231937892171847663784),(1607,601696894136758918143689146432),(1608,1035946125620723795),(1609,16175112368),(1610,8486475169637231820934),(1611,1094501715057696903),(1612,37783101309053563033845792),(1613,133603548414016),(1614,16308813971),(1615,73449327879534231757643840),(1616,4746653365566915461945481910894726),(1618,864776894657339417),(1619,16242204843),(1620,9150666051479267508390),(1621,136355750281306),(1622,7637740263321761865758),(1623,4624869764775942602002249773301894),(1624,1116991675178483832),(1625,106114751783032),(1626,1020136041698753625130843766832),(1627,107212182732886),(1628,16309338339),(1629,12765628834200420999194),(1630,13355924648408021327914),(1631,1135012665455501376),(1633,62871780364736984255660168),(1634,16242204859),(1635,133052987965608),(1636,124806650757288),(1637,9150666051479267565736),(1639,1089984369185923153),(1640,9150566931049000927325),(1641,1914091971019407408),(1642,18777373889419200718953653516160606242),(1643,1089998116705755302),(1646,10604068894),(1647,16711966892),(1648,8633760842366491402264),(1650,1053941280395296874),(1651,1026919682631098536),(1652,927840490828922958),(1654,1089984362675576847),(1655,1621361843598065703),(1656,5111707026057354508643886771110033),(1659,711654509138894875),(1660,7896044219949998620695),(1661,2398288416358994722833),(1662,932341341542989959),(1663,27808651491857247890653210),(1664,2454436501159933558788927737159714),(1665,6936696433977169379421),(1667,14942425704639981224002),(1668,20771215905378286088261154794421739554),(1669,15053106169082238533698),(1670,91284746525813397331984424),(1671,13578388967448719728672),(1672,1002846284386229907804389965890),(1673,117579178250336761234669608),(1674,50180425894263872336332128754988285986),(1675,1585386371215269919),(1676,788217906391629969),(1677,1058442681200525451),(1678,104576031414278396255363103),(1679,1585335794418712608),(1680,932341891634380939),(1681,2535548816574497813491397035114502),(1682,70729798237268071574225031),(1683,113811266068615),(1685,4612231004564197179424),(1686,986402681496150155),(1687,1711436585662898236),(1688,13577312602188029632529),(1689,30226429398166052790698002),(1691,12987070839973459787793),(1692,37782289566727782803955729),(1693,66498926925102680015872140),(1695,136354878406714),(1697,122406174417886809864421391),(1698,1139543212648169648),(1699,264946977058585754074440089626),(1700,1002758937318736161087940681743),(1701,297136440726627609514198237250),(1702,2434136767347830231678982132613144),(1703,11585037196439035723823),(1704,871585959134110393705593700384),(1705,1121528812259319953),(1706,788225053955334286),(1707,842269349196734606),(1708,10551893420373096783894),(1710,96218610016398),(1711,1139543210835968173),(1712,8892357563211104788625),(1713,136128068075627420567365118791552516448262),(1714,23878683284360327426474001),(1715,7600923328665922953231),(1716,34156139315207796238442528),(1717,4169450606598893985824),(1718,4169432585602442068000),(1719,12765709907790410670106),(1720,1135026962529230864),(1721,96723363809133160428855328),(1723,1589832795231215648),(1724,4169378535259148509216),(1727,1360181106917629966),(1728,37782289526198685497942033),(1729,15571148995),(1730,76472675437228434505547921),(1732,981886983952621703),(1733,321263112565330333312722423503567937839244),(1734,264946673867810079443064709137),(1735,4612095893826194112543),(1736,623996741243968661483354849311),(1737,9150639005139001606187),(1738,122108185952827929656680482),(1739,8855491110951476633678),(1741,136354878177310),(1743,927827290380312609),(1744,539769061058762446553242501160),(1745,9298244509318241558704),(1746,1135035763588415581),(1747,9335174030111238963376),(1748,864776894657339423),(1749,864776896603971648),(1751,1026919682966642856),(1754,5801348568476083368658189708288032),(1757,9150639005135377129515),(1758,3357667726979594690574),(1759,6369300612288459218998474782474287),(1761,8855491099955487432747),(1763,7600896314764337471503),(1764,8855364976073895190575),(1766,136353804828750),(1767,15200680128819680215100),(1768,1080969473886650401),(1769,105563317084191),(1770,86871619674145),(1772,1116994972370542650),(1775,1117005967486820430),(1778,810742502202146832),(1780,1135043456009175133),(1782,1135028616763703505),(1783,66497856833785376934101131),(1784,71636529450430093679771784),(1785,1135024764043100249),(1786,106394622792125097779626016),(1788,86871620321313),(1790,126458468679770),(1791,138553901891708),(1792,1035911484024758359),(1793,136354073329754),(1797,136355549724784),(1799,1080949682677350433),(1800,136354878570574),(1801,940910601039015841510602686524),(1805,16980295873),(1806,14362878139),(1807,134704604553426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67a037cced0f21 0xc940cf412f815a 0x52e10c8bd305ee 0x230a0cdce1d008d) (w 0x30dc5418397012a 0x126c63d808113f2 0x2d846bf8326864b 0x2043c8832505b6)) (q (w 0x11c022849b18f6 0x1c7c38986af1396 0x272c04a43258a32 0x35446ef87130f22) (w 0x12d425883970752 0xd841b18c93064a 0x52c63d8081032a 0x18c460d819b0936))) (q (q (w 0x7240d0862f0a56 0x11431581cd0606 0x8e41e94095808e 0x8e630f84528297) (w 0x1d42192c0b71959 0x5dc0dc434584fa 0xd4600a8cb682ef 0x31ea1e9c8ed17ed)) (q (w 0x71c51544538936 0x15466498a0489d7 0x2c4a1f2c53107c9 0x14cc2d545318a66) (w 0x16ae0d78cfa8ad7 0x2d2a0f7c1ef1a01 0x80462c45d78402 0x6a60d4866e8bc3)))) (q (q (q (w 0x2aea1a8c01906a1 0x324c20b45ed8662 0x178616185e0882f 0x36f2309c1bd1251) (w 0x73c04a41a7834e 0xbe46634095808a 0x254315834105fe 0x110c2114095808e)) (q (w 0x18ce1c58c468683 0x125a31ec0ad0e81 0x11c3158303012a 0x6642d3819c812b) (w 0x30c422945a7936a 0x331a337c19502ce 0x31b402a805f04f6 0x2f5c61b85b91872))) (q (q (w 0x29e22dcc19f0936 0x4416d80bd14fa 0x16e205ec27d0016 0xbfc0cf80bd0c62) (w 0x331a05ec30305f2 0x2f5c17b832300fe 0x59c0b1815f0cde 0x7340e781c9017a)) (q (w 0xc0c1b182f905fe 0x11c022862f06c2 0x11c2d3819b012a 0x11c31580450336) (w 0x1fe1368ce6808f 0xa0a04ac13d1705 0x386c02340bd80de 0x3f45528c3a82cf))))) (q (q (q (q (w 0x66e170801101f2 0x1abc5618ced0505 0x143c22e871f0ac2 0x81c4888791053a) (w 0x125c5a3819b05ee 0x14ac0e782f90342 0x11402381670c4a 0x266c6fa432384fa)) (q (w 0x188c61184f5090a 0x12bc23184290752 0x12d46108dd90962 0x7340e481a10646) (w 0x11402381670c4a 0xc8e023861f04fa 0xd863c986010f15 0xc8e02386210645))) (q (q (w 0xc8c1af82ff1849 0x145a2d3c04702ce 0x16e65418aa5183e 0x17f42588c1f0965) (w 0xf1c17c819b05ee 0x169c30f835f168e 0x11c13e83230c4a 0x1140e681cf02ce)) (q (w 0xbfc1a4419b8606 0x20541c98016839b 0x3ec54582ff0602 0x7345a3818d0ac6) (w 0x17417c849b0c4a 0xc0c30f8199033a 0x11402381670336 0x68c5d2404584fa)))) (q (q (q (w 0x1e4447287d7010e 0xafc65840478ff6 0x59e17f836505f2 0x30220c6c4450d21) (w 0x34009801703ce 0x4f446f419b840a 0x12ec42e41a38fa2 0x73e6468550839b)) (q (w 0xafe48d8de91145 0xacc66582f91991 0x13cc28c42b3855a 0xbfc56c8cca8647) (w 0x114012895b042a 0x18a466843498cfa 0x8bc420455193fa 0x301a117cc05039e))) (q (q (w 0x325c17b4563993a 0xaec2d3c215051a 0x19bc64e81e88cdf 0x85414489f118ee) (w 0x1144ad80250576 0x213a1a4c67d0692 0xe5c25846b7808a 0x1c9e31584968e2f)) (q (w 0x1d462b38565134d 0x1d8e31484f311bd 0x27f427b862911bd 0x1ebc620878a8ed3) (w 0x920e9c1d303aa 0x18044804773808a 0x18041e987728fbf 0x260c5f743d385f2)))))) (q (q (q (q (q (w 0x34440fa47698ed2 0x170c4b7860b0ad2 0x1c6438a8a0f0ece 0x251456982a30552) (w 0x1f440e981d50f16 0x227441089270ed2 0x21940d0860111d6 0x1da20e9c5a10c02)) (q (w 0x1f443d78927036e 0x74c1b28645068e 0x241c43288ff0b42 0x125c39383d30c02) (w 0x1f7c17f830105f2 0xa8e2a887d883a7 0x246c0d08d371955 0xbfc65889ff0f26))) (q (q (w 0x2ea450443d385f2 0x37d421d87930f7e 0x37a45a1844b096a 0x1f6419b8913057e) (w 0xbfc65883011236 0x16841b181a105f2 0x21b448d8913121a 0x1e4c5218166857f)) (q (w 0x2d0c22588511bea 0x246c0228de9036e 0xafc3db87d91226 0xbe418082ff1962) (w 0xd24151876b131a 0x244c48685a110da 0x13cc65541679236 0x11fc36e42a3949a)))) (q (q (q (w 0x51c1ec863909c2 0x239c54781f509e6 0x18a415485410666 0x1bec53f85c30546) (w 0x26643b78a0f0ece 0x1c4c38c87150896 0x20bc0e483d30ffa 0x24342d088f7115a)) (q (w 0x1e4c12c891b1226 0xbe417f8cb113fe 0xd9465987728547 0xbfc65883470546) (w 0x2414436816705f2 0x11b4393849703a6 0x74e31888e482cf 0x632151c2ff1995))) (q (q (w 0x54c636418d853a 0x126c5a38a250332 0x166c15982888553 0x85417f8ccb0a56) (w 0x332c56c877302ce 0x59c3b9821505fe 0xace25a8b1882cf 0x17c434f80030419)) (q (w 0x316a001c1e30d26 0x874001852f0a66 0xc7c142826105ca 0xe120896515d2) (w 0x1a344cf8a490d56 0x17a20f1c1470d12 0x25d41ca846b1c3e 0xbd44e28c250baa))))) (q (q (q (q (w 0xbfc5d585b51916 0x189c3158759045e 0xaec6498349092e 0x2a9210ec1670ee6) (w 0x7a405d822f88ea 0x324127866f0ac6 0x93413485d306ca 0xc045fc807f0492)) (q (w 0xa3463b82ff05f2 0x87410a828913e2 0x59c3b982bb1926 0x2e421c41678692) (w 0x3c1b8801506e6 0x7a64b387f68173 0x1ada03ac0750839 0x125a10ec1670c3e))) (q (q (w 0xafe0b3824f8c3e 0x13d4624899b189d 0x188c0234347827a 0x25c0f18b8e808f) (w 0xd8e1ed89528693 0x87430f852b0545 0xa8e0b382bf0c42 0xbdc07e86331029)) (q (w 0xc04064842d0762 0x27746af803103ee 0x27c42af8c77051a 0xaec10a82f917f2) (w 0x14ac29c8575043a 0xa8c30f835f05fe 0x3260b382bf0c42 0x59e69b894112b9)))) (q (q (q (w 0x346a0fbc20f18ed 0x37543f2421d8136 0x6fc3be42a39ba6 0x36c0be80d6837f) (w 0x300c0e18c2e82fb 0x21540e0879e8577 0xd7e0e38198857f 0x29e21b2ca551815)) (q (w 0x1d8c59343d385b6 0x241c43f87af0662 0x125c0648d3f0c02 0xaec0ce446d8e4e) (w 0xca4193452f8342 0x154602e8740864f 0x34ba2b1c0a51559 0x2d122b4c4f30db2))) (q (q (w 0x21fa2bac2f701fa 0x18b446f459b8c02 0x241c1f0896311fe 0x34fc300889d11d6) (w 0x170e064859b0536 0x1fd41b284eb0e45 0x6cc30087d10f16 0x170c0d081bd0386)) (q (w 0x1c9c01280c90b36 0x18043b18d2a8b87 0x1fd22f8cd3f0662 0x6cc300878b0ac6) (w 0x17c445a46458386 0x125c2e1859b0c8a 0x11b6064846d0e4e 0x1f7a2e1c4eb0e91))))))) (q (q (q (q (q (q (w 0x144c51a446d88da 0x23fc27985a11a56 0x1834307833111be 0x166c45a8d3f0c02) (w 0x6e425784710c4e 0x125c23684b50976 0x11b63ef80c90e4e 0x2eea289c0c91109)) (q (w 0x2940ee45f194ee 0x19be353835a8c8b 0xc42116c22d0b91 0x35dc28e4311813a) (w 0x172432e873c8d27 0x1e8234fc29b0c1e 0x187c37341bf837e 0xd2c00b446d88da))) (q (q (w 0xf42838d850306 0x6e2353c1070076 0x12ee25a84bb095e 0x1ade02e81a10339) (w 0x27e236ccda90fc9 0x11fc1f146e782c2 0x205237dc4e309c2 0x119c08e847b023e)) (q (w 0x196400386fd0cee 0x24bc4ae802101d6 0x2aac38f846308aa 0x21e2233c1470a32) (w 0x6cc3dd46fd9b56 0x221236cc6d9037a 0x1faa3b1c7fb0366 0x1fd23b4c8750366)))) (q (q (q (w 0x18043b9c87f0366 0x21e465d88748f77 0x6cc39047d19102 0x18ac48b47df9016) (w 0x2326313890c9147 0x22b448d83e1092e 0x364c18f48cd91ee 0x1e4c46286b90622)) (q (w 0x10ec22584410d8e 0x13d409e89a306b6 0x21b4428829b065e 0x21b412788cc8623) (w 0x244c42880c9110e 0x23361688a78849f 0x93e23688a3049d 0x228a468cbd9092d))) (q (q (w 0x20bc23348a388da 0x1ff4473886d115a 0x26641f58ac088cf 0x11ac1d084e1072a) (w 0x12d425784b108c6 0x10c45788f908ce 0x239c43687fd028e 0xcb4195875088cf)) (q (w 0x246a2e4c35b0b92 0x119c27987518c3e 0x93c057819f11db 0x181424b895b1146) (w 0x240623688e7120a 0x1c4c4cc8b2f1769 0x94c48649299892 0x13941eb83db00d2))))) (q (q (q (q (w 0x26645da806d08c6 0x14743ad87130f26 0x283c2e44253918a 0x172634386c70d1a) (w 0x24b62628b7f19a9 0x12c406c83c30765 0x1b449687b703a2 0x172414882ab0f26)) (q (w 0x22b441786870d8e 0x2314220890511ee 0x43c26447b7896a 0x1a5c36f87010cb2) (w 0x24c25883b3076e 0x12d43db893112ba 0x23dc456882f04a6 0x181402180c9110e))) (q (q (w 0x13bc2788441120a 0x51c49484f50fb2 0x270c3fe8901118a 0x228c436895b049e) (w 0x94e23688e71226 0x25743c982ab0b91 0x13bc12980810136 0x11040a3892909e2)) (q (w 0x20bc4738901118a 0x241448988f7115a 0x228c43680c9110e 0x93c4ad89c30ffa) (w 0x94e24b862908da 0x83c178812b0629 0x11d43df82f701fe 0x32448b84c985be)))) (q (q (q (w 0x93c129875512b6 0x24a4462424f88da 0xa2c14889a284a7 0xd1c4628a610876) (w 0x221c0a987d90622 0x18c02e80650192 0x126c233431190da 0x174486831104a6)) (q (w 0x1c9c4ad88e7092e 0x11b4489824f0266 0x245a129c4970c4e 0x1d84210431188da) (w 0x246c30f83108b93 0x11b4473825309e6 0xc46314849684a7 0x187c2ff425384a6))) (q (q (w 0x125c65c85ff8bd2 0x3ec07c895b095e 0x11b412782530eaa 0x28942758754849f) (w 0x6cc3ec87930ffa 0x93c0d081bd0386 0x93e064846d110e 0x94e11d859f0b21)) (q (w 0x2de2236c6251231 0x26c5c3470180ce 0x1ede30f89068ec3 0x13cc451c3311a55) (w 0x180443f87b71203 0x125c39380c91a7e 0x7de15b81f68e4f 0x27e23dbc3d71595)))))) (q (q (q (q (q (w 0x125c4ad84c98992 0x24b630088de9253 0x2d9468447278e4e 0x10d4234879c9267) (w 0x2bc4a0c3750c9e 0x25ae4068bc492cf 0x1c9a4b7c32f063d 0x314c38f43118622)) (q (w 0x193a4b9c28b0e4f 0x1b9a4cdc06500ba 0x10ac1f946e782ca 0x70c0e0877087e7) (w 0x6840cc87628857 0x6623b8c0c90622 0x6cc60049a78342 0x29624dac72d181e))) (q (q (w 0x269c3dd49db88ae 0x25e24eec3110192 0xd960d086b706ca 0xc424bcc5ad1795) (w 0x27741b280c90f76 0x6f43a943658622 0x269c35b880b02ae 0x1f7a35bc1a11392)) (q (w 0x30120adc15d02b6 0xf42c187630c3e 0x1d8410e8a1b0496 0xaf415181a103ee) (w 0x174210ec0c90e5a 0x142c1c484110b06 0xd3c03b82770302 0x11bc10782fb19e2)))) (q (q (q (w 0x18ac16f80ff05ee 0x1f7c08387710c3e 0x1cb436c82bd043a 0x68406489a70546) (w 0x87612783650622 0x194c3e181bb0ef9 0x5440ce80a50377 0x8743dd81a10a5e)) (q (w 0x8761b283110192 0xd963f981b310f9 0x1adc36c815b13b9 0x56e0648311043a) (w 0xb9c3a8421d922e 0xa6410e862b10da 0x22b412785c10f26 0x214447389a711ee))) (q (q (w 0xc46064815b110e 0x1d541888099033d 0x56c3aa89c302b6 0x4449488d10623) (w 0x872188c0c90622 0x34b2188c3110c52 0xfc44bc452f88ae 0xb9c486823b1236)) (q (w 0x21c14c89930d42 0x6cc47b88ad0b82 0x23b2173c7fd028e 0x6cc1738793013a) (w 0xb9e43688e70ffa 0x98414a82e51719 0x259418f8ae909ca 0x23dc4868d9307b6))))) (q (q (q (q (w 0x214404b886d028e 0x267c4e886ab0c4e 0x23145c786890d1a 0x1814315886d05ce) (w 0x241412788e712b6 0x221c18887fd0366 0x56c42887550192 0xb9610e8629043a)) (q (w 0x1ff40d980af08cd 0x2bdc3b0879285cf 0x1c3467f84550476 0x23240a38c4f07b6) (w 0x36444ad82e7118a 0x1ff40d988e709e6 0x21b430f891b0662 0x93c0ad80c9110e))) (q (q (w 0xb9410e862b0c52 0xb96188815b0eaa 0x1b3c1ac42e791a2 0x21b46c888d687e3) (w 0x87431584c90c3e 0x221c18887fd0366 0xb9400880c902b6 0x18b4295421d85ce)) (q (w 0xb9e1098d2485cb 0x235205ec0bd109d 0x31542ae43118c56 0x132605b85f088cf) (w 0x10c22c1c6231231 0x12b2218c37106e6 0x17321bac37506e2 0x174a2f8c5390a76)))) (q (q (q (w 0x18c45e846538b7e 0x1b0e36188468d6f 0x27041c183711291 0x1cca0b5c1ed02d6) (w 0x162413f43838476 0x1cce2b98b328b13 0x17a2114c22918c1 0x1e4224ac489092a)) (q (w 0x58c3a447538556 0xaac3bd415f82be 0x1d8e059819e8ec3 0x23a422c808b06c5) (w 0x1dc64878795118e 0x23a22e4c5c9189d 0x1eee48788c7189e 0x13843eec7dd11c1))) (q (q (w 0x1eee3b389d10f76 0xbda3f9cc8b0ba5 0x12bc25885e50bfa 0x179463182f68bfb) (w 0x1efc24d84af18da 0x23260a384e0908f 0x17b2468c92f0e0e 0x23043c188750556)) (q (w 0x110c4fb48d79b2e 0xeca476c8810f1a 0x24160cf84b1173a 0x194a494c6331bd9) (w 0x12ba329c4910592 0x2526208850b0912 0x272c4cc8b2b0841 0x1efc4d2497987b6)))))))) (q (q (q (q (q (q (q (w 0x32524c9c4eb173e 0x242fe8b010afa 0x24a42f88a95108e 0x31e2494c6270c3e) (w 0xb146fc830b0292 0xb160d988808293 0x17224d3c1b310f1 0x12242f045c9828e)) (q (w 0x15fc17e84af0026 0x17c454a88470bfa 0x252449486270c3e 0x125440f45fd8c3e) (w 0x4c1e687bd0822 0x194c00b800d1992 0x29ec2df8c05046e 0xb244ff81d51926))) (q (q (w 0x2b9a24ac6270c3e 0x211e60c865392f2 0x24243c682ab11d9 0x2ee2423c8471102) (w 0x1e1c47188791832 0x1e0a423c84711c2 0x1e3a476c8750386 0x24a619881c3149a)) (q (w 0x294c0a9869b1239 0x1d9449488831016 0x21e248ec1a10e86 0x2472494c7870386) (w 0x24760d08b9f12f2 0x247444081c30f19 0x24764768c191252 0xcc4494c9791b9d)))) (q (q (q (w 0x1d2440587570882 0x247427588131036 0x235a48ec1a1173e 0x318c0f384eb108e) (w 0x247425785e505ee 0x143431384ed0f7e 0x384a423c61f0bfa 0x235e43a83311446)) (q (w 0xcc448ec70b07e1 0x11043fc888315de 0x2d024a4c3db0ca6 0x21e462485a10662) (w 0x1eea4a4c94911c6 0xcc462487151632 0x23844408909028e 0x187c46b89490fee))) (q (q (w 0x110449447bb8c4e 0x24a619881b30ff2 0xeec199854307c9 0x1844526825b044a) (w 0x1d9452984dd0b22 0x1724507894f0e26 0x11042d087091332 0x1f94441880915de)) (q (w 0x1fba112c3db1252 0xb143fb425b934e 0x1da412d8225058b 0x189c27688470f76) (w 0x264c3ff42258bfa 0x6840e181b30f2a 0x245444484410ca6 0x89448788c711d2))))) (q (q (q (q (w 0x187c286862709da 0x372434842258bfa 0x2f8c60c80250102 0x204c0a984eb0d36) (w 0x6321ddc8bf1182 0x30620c6c0250102 0x32226ec4410b86 0x194c47185a114e6)) (q (w 0x2c8c3ab46118a36 0xeec26e86110d23 0x189c3df81c9173e 0x266423188c88f77) (w 0x204e28d8713095e 0x27fc17c82ff19d1 0x1fac45b88131832 0x106415c80d885f3))) (q (q (w 0x2e3c2858081004a 0x12bc22a848912ba 0x1fe40ea8aef0e1a 0xf6c21d84411832) (w 0xbfe28684ed0ca6 0xbfc47184410c21 0x110440942ff89da 0xbfc3fb88e11212)) (q (w 0x189c27687bb05f2 0xeea17cc61f0a1a 0xbfe31387bf173e 0xc2c4ff830f19d1) (w 0x6b40d887a50f06 0xbfe0d082ff0fd6 0x18460d08b230e91 0x1d942e38b071499)))) (q (q (q (w 0x1e1a3ddc5a10e86 0x13ac5f1869b031a 0x1eec4bc881b02a6 0x13743088691173e) (w 0x189c0d087bf173e 0x6b418087b2831b 0x25e43dd44dd8ff2 0x13760d084dd0882)) (q (w 0x1fbc0d683010f51 0xc3c67244dd89ba 0x1ec43c6830b13fe 0x13743fb81ad0362) (w 0x13b417c82ff031a 0x63630f850d0c4e 0x1e544c5829d0ee1 0x2e7c4d284eb17c6))) (q (q (w 0x18ac313861f0f7e 0x6b418087b885f3 0x194c0d082f90ffe 0x231c47489150882) (w 0x17f4112818d121e 0x187c286862709da 0x29341aa8854831b 0x1d0c3b287bb14a6)) (q (w 0x110432989790342 0x219c43785fd10d2 0x13b40c6885f10b6 0x63631586270c3e) (w 0x26642118831189d 0x1f320d6c3db1396 0x33fa112c7ef034a 0xf6c17cc13d066e)))))) (q (q (q (q (q (w 0xc3e30d84da85ff 0x52420b430b8616 0x142c24a84910822 0x684247861f0a1a) (w 0x1e9417d8ce88293 0x258c47681c10586 0x12d446388b710ea 0x136a1aac2910c3e)) (q (w 0x4cc30d8491943e 0x2d6c43c8881189e 0x1c7c38986d11332 0x143425a84ed0a32) (w 0x10441c88a950712 0x21e224ac48f0a16 0x1aa419889d1189e 0x1e3226ec9650d76))) (q (q (w 0x22043ab81c31822 0x54415d802509ba 0x664040813302a6 0xc3c26ec1a1033a) (w 0xe2428684ed092a 0x142c2088391152a 0x12d45b9430f891e 0x304451289a4892b)) (q (w 0x7043ca87b909d6 0x222424a81a10386 0xa441198355061e 0x189c2768a95082e) (w 0x142c20883910a1a 0xc3e30f818d091e 0x30440cc81510775 0x68447681c10f4a)))) (q (q (q (w 0x384c3b5898d0a32 0xd5646388750662 0x220c52685a1101d 0x1b4462783db16b2) (w 0x1c4c3b789990e3e 0xeee28c87150ece 0x17f643c83310fb9 0x362329c4b50775)) (q (w 0x943c680a5038e 0x258c14d82ab0522 0x17f432988811212 0x12d428c87150ece) (w 0x220c60889688ca7 0x54454686110576 0x13740ce81990102 0x6b438944dd8342))) (q (q (w 0x13746e884410a2a 0x1daa26ec1a107b6 0x17f42208611964a 0x28943ab469191c6) (w 0x1e343d884eb1822 0x137444081c30382 0x12d432981a10d22 0x6b40bd819e89bb)) (q (w 0x2a3428a80810e26 0x23a448a83db0882 0xc3c1aa84dd121e 0x143425a862709da) (w 0x123c28584190822 0x258a0bdc61f031a 0x231c45b88750ed2 0x220468e87e4861f))))) (q (q (q (q (w 0x1b444cc8b5b10f2 0xd5628c871f0e26 0xa8c16182fb1369 0x8cc31383550e5a) (w 0x187c25a8291061e 0x1ffc0d98494861f 0x105c148830f1112 0xe4431384ed152a)) (q (w 0x634247850b0822 0x235a187c17b0c3e 0x22021aac8c70ed2 0x1c7c36883bb16b2) (w 0x184452643bb8a32 0xcc40d987f90882 0x13762208b66892b 0xf6c24a88830fca))) (q (q (w 0xeee34883bb058a 0x24543ff83db09b9 0xd541dd890f11d2 0x187c276817b061e) (w 0x5ee0c684b50c4e 0x266462781330331 0x32618180c8861f 0x34743fc417b82f6)) (q (w 0x75406c435591c6 0x20c0a641d58572 0x20e2218341010a 0x2194041835f0ef5) (w 0x4cc07784911602 0x1c4c4e5899909c6 0x12d42768519172e 0xf6c42b8805091e)))) (q (q (q (w 0x187c0b888670316 0x18ac43189210c4e 0x30440a888068107 0x70c3bd8199032e) (w 0x21642a81a1057e 0x110428f81c70ec1 0x20c3898869061e 0x142c1c480850a32)) (q (w 0x123c25a84ed0a1a 0x189c433885f031a 0x5ec437885510b6 0x92041c62b0c3e) (w 0x6cc5b940858562 0x12d427684170522 0x21540c688631242 0x18ac041817b0fc6))) (q (q (w 0xa441c1828a81df 0x147c01280810e26 0x11046b48a8d1892 0x3bc43485a10366) (w 0x13b442a80830fc6 0x187c437818d096a 0x189c433885f07b6 0x20e315817b10b6)) (q (w 0x8cc160830b17f5 0x187c54a8417079e 0x218c490848f0c4e 0x6b43dd40ef8c56) (w 0x21a428681c90882 0x21bc42f84ed01de 0x189c31588670c3e 0xd044e6851881df))))))) (q (q (q (q (q (q (w 0x105c164877b0112 0x248425a84ed0292 0x219c42f83db10c6 0x20c07787e30c4e) (w 0x5ec315818d10b6 0x940ea877a8293 0x2a340408dc70112 0x21a4286850b0832)) (q (w 0x20c07787e30292 0x216c433892107b6 0x123c0bd886310be 0x187c276818d096a) (w 0x142a041c62b0c4e 0x187c0418387070a 0x3be1e4851a8107 0x2b8a0a4c4430116))) (q (q (w 0xa643b8414d8bee 0x5c618b8c890f2a 0x2bda0bdc707189d 0x23220c6c443132a) (w 0x221a0d6c14710a6 0x14f453a41c98b36 0x6cc56b8aee83ab 0x22dc22088e28467)) (q (w 0xb061aa89088573 0x1f62164c3db151d 0xc2e4f5832f0c02 0x1f22187c3a71501) (w 0x4c21a0c8b7090a 0xc5c1854355820e 0x21e40de87cc8617 0x6fe21581be8707)))) (q (q (q (w 0x21d21c2c241152d 0x255444143879b3e 0xf264cb8afc8777 0x2e121e7c44315e5) (w 0x5ec0c84217842e 0xb0c1638bfa82f7 0x12c42318b0c8833 0x76c0bf4491895e)) (q (w 0x1376275879a892b 0x10941ed84411211 0xf24526451f884e 0xf3e0d883ce8793) (w 0x12ba29ec155033d 0x142a244c489091e 0xa02285c3910726 0x22022cdc29b1b8e))) (q (q (w 0x1ff22fbc7c3080a 0xf6c24846118366 0x1a4662687f68ca7 0x19160cc8645033d) (w 0x85417b82d11451 0x239454388c28e2b 0xaf412985d28ec3 0x312421d8911170e)) (q (w 0x941ed84f50a36 0x2bdc04080970f22 0x11544a78713174a 0x1d8438687091332) (w 0x230c472813b034a 0x94e1188cc6834b 0x1aea3b0c28b0049 0x1f5c43589ed027a))))) (q (q (q (q (w 0x22641b887328d77 0xbe627b82f88ed7 0xbe239ac3db0e69 0x9217cc3db0482) (w 0x4f467f4771851a 0x219c20287c08f37 0x64a202c85f10b6 0xa4414547b18112)) (q (w 0x160e2c188e48f77 0x9ea3e6c4f50a02 0x1c5c212427b8492 0x1f762b180248e2f) (w 0x203e57182f30bf5 0x1542409c06d0301 0x15460ce819901f6 0x20c626084c50dbd))) (q (q (w 0x211e48c862510d5 0x2aba429c7cd0fad 0x13cc3eb88e5038e 0x2be42ae48d78a02) (w 0xf6c120895291db 0x18bc1148c449253 0x263c28e42298ae6 0x24964928b589293)) (q (w 0x11b44f6495392ba 0x20b402986a092ab 0x12c409a8659072e 0x25c4fa8113021e) (w 0x1d045ea82f680a7 0x934295497998ee 0xabc10b82891812 0x264e1838cc69317)))) (q (q (q (w 0x2f24c5c2151316 0x23b205ec207042a 0x158405e88c300de 0x24f44e58a0f1a62) (w 0x333c46186c70d9a 0x239205ec7910556 0xeb466b48ed8c5a 0x18b448549a78432)) (q (w 0x272604e8436936b 0x1f5c1ac8a8912a9 0x27764e5871692ab 0x20404b89d51185) (w 0x2a446f88cc693ab 0x27ae25882fd0612 0x174c45588f5169a 0x331a4f7c5d50afe))) (q (q (w 0x27bc2da89ff85fa 0x27be2ea857f0ba6 0x1752502c18703b1 0xc245024a098c36) (w 0x17424484af091a 0xc0c5008c350e82 0xbf466385d704ee 0x27bc0638a09173a)) (q (w 0x22ac2e985d50afe 0x11414d88848913 0x190c3208186940b 0x69c30e8a6f0fae) (w 0x23941e380fb01ee 0x26f450083b3095e 0x1d0410a84b10882 0x26c4bc87fb1186)))))) (q (q (q (q (q (w 0x31c5ce80a50152 0x35a063c8f50102 0xc245488cc704d6 0x357414584b105fa) (w 0x31e2448911018e 0xac06b807b13fd 0x242a015cd5d051a 0xa1c1ed859f0b3a)) (q (w 0xbdc47285291566 0x3f4239853f0a86 0xe5c32c84b30c0e 0x64c21280510226) (w 0x11544e58a0f0322 0xf5c38f87130e32 0x11045f580df0a3a 0x2843fd88c30e82))) (q (q (w 0x20405280a90136 0x2d3426787b50056 0x9406384b509a6 0x23d42448911140a) (w 0x126c41588a91156 0x762015c6090342 0x1bda03dc0d700ee 0x235207ec47d093a)) (q (w 0x12d4231849d095e 0xa1e52c812e83b3 0x31ca23ecb6f0e82 0x235433e84898612) (w 0x10ec4a1847d0a53 0x13844cc87130a36 0x167605f84b503b2 0x1d0c28d84070b8d)))) (q (q (q (w 0x99238cc4470e26 0x39c08e42658912 0x64c1418191004e 0x18942fd81d492f3) (w 0x9f453c82d503ab 0x23d4040894b16de 0x230c25883a1095e 0x252c4b587fb012e)) (q (w 0x20413e88f5095e 0x1fec04b88c316de 0x25ae310890a85ab 0xb5646a85c105a9) (w 0x2214504c6c70e79 0x111c6694a1b808a 0x1cac4d886cd19de 0x44c027864d06ba))) (q (q (w 0xa0c0c88281021e 0x1a1c49e82d50326 0x182418487b51436 0x12d441588a911e6) (w 0x11444281b304ca 0x2ddc46142d58ff6 0x245c34f8a238882 0x235425a82d5092e)) (q (w 0x11444281b304ca 0xff433942d58ff6 0x25c213897913ba 0x272c1cb83a91186) (w 0x1b1c2588687127a 0x125c48b84c706ba 0x235425a88a911e6 0x11444281b304ca))))) (q (q (q (q (w 0xff428d46738ff6 0x27721fec4f109be 0xe844618097087a 0xff44728469072a) (w 0x1b1c3678999131a 0x22ac47a83fb06ba 0x12c402288850366 0x140a4bcc4af08c6)) (q (w 0xe8431a88c300a6 0x22140d9882b16aa 0x25e436f84b1008a 0x1092281c8a911e6) (w 0x16d403a4a29812e 0xf9c35b894080eb 0x22ac13e8503072a 0x2dbc47a84af08d2))) (q (q (w 0x1c7a281c8e5137a 0x1e4428d80870352 0x26f43a0852f0a06 0x11444281b311ca) (w 0x1b6c29f83090f6a 0xb5448889790dba 0x182445488f30ff6 0x99446a8b6f0ce6)) (q (w 0x2dc428d41a9896a 0x185c3af45038366 0x16cc1a6864b0916 0x1f5c48c82fd198e) (w 0x140c27684f509e6 0x230c5b783a10352 0x11444289cb1452 0x12c41cb84af060e)))) (q (q (q (w 0x25e436e86db0a7e 0x1fec46a82d51222 0x99445488f3096a 0x17320d4c6730c12) (w 0x10ec30b85fb0b66 0x113405f80468917 0x16cc5f687d700a6 0x1a1c41588a91156)) (q (w 0x1fec0d9835d0d8e 0x18742be8045110a 0x90c32640479222 0x16ac140810f0226) (w 0x162c1404053810e 0x14c2268097084e 0x11c48c82eb0b52 0xbf466382590916))) (q (q (w 0x272c0d487670a22 0xd7436386c9127a 0x1a5c36f873f0dea 0xe5c4bc86dd1362) (w 0x6cc41584af0962 0x18243fd8045110a 0xc243da84b5060e 0x235416a89110ce6)) (q (w 0x11647988a904ca 0x11e21e84f10a35 0x26c43818b7d0c99 0x23941ef83fd0702) (w 0x23cc31786311216 0x118c3fd882b1152 0x12d413288d5095e 0xea44b3874080a7))))))))) (q (q (q (q (q (q (q (q (w 0x6a64de88f516de 0x8541098b550765 0x239431184e70352 0x14c435857512be) (w 0x235425a84af0962 0x64c073860904ca 0x14e3fd81b30322 0x1b3c3438999131a)) (q (w 0x1fec0d9835d0d8e 0x22120d4c045004a 0x6a60d482d58606 0xa2412485750975) (w 0xc041768cc70562 0x85426387b505ee 0x940d48497122e 0xabc3c841a9808a))) (q (q (w 0x2c6c126844b0512 0xbb44428cc70366 0x14ac3da82f70602 0x332c10a84c70c1e) (w 0x24443fd8497122e 0x31622580c48607 0x1f5c1a1807704f5 0x1b7c09f813510d6)) (q (w 0x171c2cf84071362 0x20ac45488f30a36 0x355c4354135855e 0x230c4d880a9027e) (w 0x1e4409a8441088e 0x19b44c68191018a 0x44c0908687141e 0x1ed436386cd0d9e)))) (q (q (q (w 0xc241ae89f5198e 0x20ac45488f305fa 0xc0c48887fb0366 0x31602280250352) (w 0x1e42090c2d50a25 0x1474287843b1986 0x23d45a684ae826b 0x6a617a85751156)) (q (w 0x281c17e80a91315 0xb565b8850e84f7 0x304c13d87910556 0x331c0d488d518e6) (w 0x1ed40e0830705fa 0x6a617a81210612 0x173c6d3861b095d 0x1fea181c2b10b66))) (q (q (w 0x1ae418e81390c8a 0x1f5c4f685090d8e 0xc0c48881a900fa 0xb842ba80f901ea) (w 0x4841a982d105ea 0x1ed418382fd198e 0x148a09cc86b0612 0x173c30d84b11402)) (q (w 0x6a615885b30ba6 0x1212181c3c70b01 0x1f43eb89ed123a 0x331c45588f5072a) (w 0x1ed40e0830705fa 0x1f643581210612 0x1b44063875306b9 0x10843eb86f30306))))) (q (q (q (q (w 0xe844618441068e 0x1874320807d12ea 0xe5c23180fb01ee 0x7042588b75095e) (w 0x21ac09083090f6a 0x2394310890b1222 0x84c0d483030c46 0x281c47a82fd198e)) (q (w 0x1b9203ec307042a 0x2fb4325895509da 0x1f425a84cf0c32 0xc1c17e8cc71156) (w 0x48418487b50382 0x1f2063c215140e 0x281c06385b7169a 0xc1c17e8cc7042a))) (q (q (w 0x61a03ec8f51156 0x12bc3eb80fb01ee 0x146c25a84ed0f9a 0x1b3c225898d0a3a) (w 0xabc138835d0f22 0x1ed40e0807d0522 0x6a448881210612 0x331c10a8213140e)) (q (w 0x79c47a830705fa 0x22ac09c82f70426 0x18742e9830280fb 0x146c32184b50876) (w 0x9bc0e087cd0a32 0x331c1a687d704ee 0x1b3c4c6830705fa 0xc243da83290a12)))) (q (q (q (w 0x1f410a8a070242 0x1f413782690512 0x189418382fd198e 0x69c0bf87d680fb) (w 0x26c02a894303b6 0xbf409083530102 0x31e3fd80110612 0x12d42578b7508f1)) (q (w 0x1b3c225898d0a3a 0xabc1ae89110f22 0xa2c50382910562 0xc1c17e8cc713ca) (w 0x48418487b50382 0x2ac06340f78c46 0x239407b80af00ba 0x1f412580110c46))) (q (q (w 0x31e18382fd198e 0x2bc05581a50ff5 0x188431180f71216 0x331c12580110242) (w 0xd343eb830705fa 0xbf4663807d018e 0x67c062407d860e 0x4cc03580c30182)) (q (w 0x19ac080817502f2 0x146c20188310e9e 0x1a043b3898d0c7e 0x13045b586c90d9e) (w 0x184c2808a89098a 0x70445488f3067a 0x2e2c488406b8242 0x35543c840c18896)))))) (q (q (q (q (q (w 0xbf4663824b0182 0xe2c59e40c3860e 0x1a41f784b10766 0x12d427988e502ba) (w 0x70447a851d0a36 0x1f5c03980090242 0x92c4f28a0700d6 0x96403e89190086)) (q (w 0x331c30483090f6a 0x1ae061830705fa 0x1aa039c7bb06b9 0xc243da81c112e6) (w 0xbf4663824b0242 0xca40bf406b860e 0x70454483590fae 0x348a061c1210f6a))) (q (q (w 0x146c0878113098a 0x1a1c4c687b10a3a 0x1fec06186c70d9e 0x1e440ed88c31286) (w 0x2bc02e80550156 0x44021806b0136 0xd4c41588a911e6 0xc243da81c105fa)) (q (w 0x1ae03e89190242 0x342c061c10f0cb1 0x6440c98051098a 0x1fec211851d0a36) (w 0x2c405088c31286 0x22a4479801d016a 0x20409081c11056 0x263436389cb0d0e)))) (q (q (q (w 0xaac48840c78d9e 0x131426080c500a6 0xc243da83070242 0x263436389990d0e) (w 0x132c50040538d9e 0x10ec48882b10bae 0x2354029893f0a1e 0x22ac3fd8193022a)) (q (w 0x70418382fd198e 0x20409083090f6a 0x1b3c4c686c70d0e 0x2352029c7910e82) (w 0x147425a8c731692 0x14c4e388c31286 0x48418487b50382 0x1b3c4c686c71396))) (q (q (w 0x342c0288658818b 0xbaa07bc51b0846 0x110421e89111616 0x131407b843b0a22) (w 0x182441588a911e6 0x48418487b50382 0x2eda07bc07d1232 0x13cc36d88e50a7e)) (q (w 0x24fc28c843f1a0e 0x6440c9811301ee 0x9ec46187fb0936 0x23cc05480a5055e) (w 0xbf466386091152 0x20409081c1060e 0x1d9c36389cb0d0e 0x37c367898d0d92))))) (q (q (q (q (w 0x1f448c80c70e82 0x3de03583090f6a 0x5844a18c1b0a35 0x14c06280b702a2) (w 0x2634063874101ee 0xc243da81c10d9e 0x1ac03e89190242 0x31616d815880a7)) (q (w 0x3143a0802f0511 0x1f5c43583290492 0x2a245ac83590522 0xbf4663805306ba) (w 0xc243da81c1060e 0x1ac03e89190242 0x24444a18ae080a7 0xa4415882af06ba))) (q (q (w 0x9441458cfd1216 0xc1c17e8cc70492 0x48418487b50382 0x84c029807d1232) (w 0xbf417082f6818b 0x1d0406287410426 0x26d4472406b80d6 0x1e440608d3714a6)) (q (w 0x331c1458291055e 0x1ed40e0830705fa 0x1f448c81210612 0x26343668a0f00a6) (w 0x2e2c48880730d9e 0x70418382fd198e 0x14c09083090f6a 0x4d454c891080e7)))) (q (q (q (w 0xfc25a84cb0c36 0x51c4728bb7137a 0x854503819f0ff6 0xc7c168813305ee) (w 0x1b3c35c898d0636 0x21ac1988b590d8e 0x8ec133824904d6 0x14c035800b00e6)) (q (w 0x331c455807d1232 0x1ed40e0830705fa 0x1472029c1210612 0x1b3c307806b931a) (w 0x70c225835d1636 0xac415789110f22 0xbdc11882ed198e 0x245c09082890522))) (q (q (w 0x1ce0298497042a 0x246203ec26704a5 0xcc4060c1870a0e 0x3d407c870f13da) (w 0x21ac5a2852b0636 0x924126826b04d2 0x8ec09088ab11ea 0x85417b82d100e6)) (q (w 0x2442062c053092e 0x230c21d84410ba2 0x131c2ca83a90a3a 0x8dc3da852b13c6) (w 0x31466383050cbe 0x1b1c36786b9131a 0xbb403e89170cfa 0x14c24b821505ee))))))) (q (q (q (q (q (q (w 0x329c32f40c580e6 0x31e029849700e6 0x3d407c870f0181 0x2d144f6852b16b2) (w 0x924126826b10d6 0xd6419480c7198e 0x48445588f5018a 0x85417b82ed00e6)) (q (w 0x1e42060c053092e 0x6cc0e187fb014a 0xbb403e828d0182 0x125c10a812105ee) (w 0x112029c07300a6 0x14c42784c50982 0x16945ee858e80e7 0x13046a5407d847a))) (q (q (w 0x13bc2c140c1898e 0x31e1ae8120818b 0x3d628e871f0da2 0xf4c3a0809d13dd) (w 0xa4450384971752 0x213c14c879108ae 0xc9a07bc12100a6 0x81c14283590476)) (q (w 0x1d0409982db16c2 0x204051809d0322 0x406029884f0242 0x4d633e8573136d) (w 0x3dc08081399296 0xa643c8829111ea 0x4060908053109e 0x103c0a584d713d5)))) (q (q (q (w 0xac4db85d301b6 0x125c5d48d53086a 0x22ac47a8139140e 0xa643c884570522) (w 0x4e60908053109e 0x11cc4de8417085d 0x11cc552414b940e 0x23940a5813502b3)) (q (w 0x6444af87410266 0x4e404080a3013a 0x22ac22b810110d6 0x213c14c87910522) (w 0xda080c12100a6 0xd641748127077a 0x19945b48677023a 0xa4028864d000e))) (q (q (w 0x108c0c880e7094e 0x230c04b8d591452 0x3d414c82950202 0x1abc22a867b1396) (w 0x147438f87130da2 0x48441588a911e6 0x211a014c053109e 0x4d6090832b0672)) (q (w 0x152c28c89cd084d 0xa1419f820d1a16 0x195c027813700a2 0x39c3578097027e) (w 0x1a7432d84551ab2 0x13bc095849080a3 0x7444728cf107b6 0x21ac4aa86310c4a))))) (q (q (q (q (w 0x1ed4142831903c2 0x46c089802711aa 0x1a8c23d80510002 0x4d45c08b690dba) (w 0x22a447983590652 0x10fc04b89431056 0xa4c14a8029087a 0x356435781330242)) (q (w 0x230c029884f08aa 0xb401880d68003 0x331c03b84b10766 0x5cc3eb82fd0c36) (w 0x4842be857f06b2 0x17541488a93140e 0x1b746ca40518522 0xe542bb847b198e))) (q (q (w 0x232c2ea85b30b62 0x24cc48c811b8ba6 0x1c7c28c8051092e 0x23cc45588f50002) (w 0x213c090882b1152 0x10fc4a1843b00a6 0xa4401488c3087a 0x22ac47a811a8003)) (q (w 0x48441588a911e6 0x1461488053109e 0x196c39785ef0add 0x14448c8d0b1a0e) (w 0x23cc24b89170a7e 0xa542e0882b1152 0x484029884f0526 0x9e413b81848237)))) (q (q (q (w 0x281c2bf8cc70056 0x28bc2ea82911526 0x2fbc32d87d705c6 0x20ac45488f31a16) (w 0x14c4278293052a 0xa4428c84ed0242 0x4ae2d989fe8057 0x24642ea857f0ba6)) (q (w 0x263428c811b0056 0x436586cf0eba 0x10fc4a1843b0266 0xa4401488c3087a) (w 0xae2bf812a8003 0x246468589e706b1 0x20ac45488f30056 0x213c14a85d30242))) (q (q (w 0xa4428c812100a6 0x1c4c28c811b0baa 0x1a2c343875d0d8e 0x10ec14880010322) (w 0x14c42780971286 0xa4461843d087e 0x13ec277814e8003 0x1c32c867f0dbe)) (q (w 0x9c02786588237 0x644141828101ce 0x25c343893d1ab2 0x1b7c68580c4809f) (w 0x23cc06386c7009e 0x14c427882b1152 0xa4461843d087e 0x4840008b730002)))))) (q (q (q (q (q (w 0x1154080835c8003 0x146438f86d10d5e 0x154a027c0010242 0x192c30a862516de) (w 0x23346a740c58b9a 0x18b416b890b0016 0x2394318886b0662 0x14c427812109e6)) (q (w 0x16cc66340e78d72 0x14c06282fd060e 0x2e82062c497140e 0xbbc66341018b66) (w 0x40608085cd0afe 0xac2d886491759 0x39c48c80c50202 0x22ac47a8a07092e))) (q (q (w 0x2b6c663402b89da 0x16b42d982fd0a56 0x166429540c59592 0x26a414182071786) (w 0x39e029884f13aa 0x2a4c13982fd1325 0xac073867d1592 0x10ec06386c7127a)) (q (w 0x1fec02780010052 0x24646a2883681cf 0x19f40ac88e509e6 0x154a080c7411526) (w 0x125c07b85d50c36 0x2740518101140e 0xa4414c81390f22 0x10ec000804f01ce)))) (q (q (q (w 0x14c42781210052 0x3dc21440018ff6 0x125c18487b500e6 0x14c25884af0752) (w 0x413288d5096a 0x13e03d80da8053 0x2e741d9857d0ba9 0xc246638a91009e)) (q (w 0xc1c1a984b105fa 0xa643c88291092e 0x23540908053109e 0x425a802904ca) (w 0x1cc18487b4809f 0x13e0008497009e 0x11203dc0c5101d 0x1ec48b84c3097e))) (q (q (w 0x12d4029884f095e 0x194a022c26511aa 0x242c23488e509e6 0x23d42da85af072a) (w 0x331a03dc4af1156 0x1ec2e940e785f6 0x1fec01488c3012e 0xa4425883a5109e)) (q (w 0x13c25a8053008a 0x1ee000826511aa 0x131c3da830501cd 0x1141488a93122e) (w 0x2462073c04f0002 0xa44073807b1abe 0x116000804f008a 0x1c4c5f688530a35))))) (q (q (q (q (w 0x25fc1e689dd07ea 0x99446a84b51156 0xa446180970002 0x10ec3fd8053109e) (w 0x13e2d981ff008a 0x277403dc6c706b9 0x99446a84b50242 0x1fec029884f012e)) (q (w 0x1c4c68f88e481cf 0x25c25789dd08d2 0x1fec07bc053109e 0x314413288d5096a) (w 0x10ec07382990f22 0x213c00080291186 0x22ac022812100a6 0x17e4571410191ea))) (q (q (w 0x2e0402386dc8257 0x11a438982e311ca 0xc1425789dd198e 0x245c26384c30f6a) (w 0x40448c804f0256 0x12d441588a911e6 0x1fec04b826511aa 0x1e44628847b0522)) (q (w 0x230c21d80e70532 0x14c42780010052 0x23d445580450242 0x2fb40d387d6809f) (w 0xbf43118cc711ca 0x10ec45585f90b96 0x3dc48c4101860e 0x314402784970202)))) (q (q (q (w 0x39c14c879108b6 0x230c04b80450876 0x12d413288d50052 0x22ac47a87fb0002) (w 0x6029884f0242 0x1f5c27087051511 0x285c0cf81c70266 0xa62798121186a)) (q (w 0x67c482842d08f9 0x1e442ce8133008b 0x11a447284f30052 0x281c25884af1402) (w 0xe2c00081d9096a 0x250c5788424809f 0xe5c1d480811186 0x21ac4c284b108a6))) (q (q (w 0x4843c889431712 0x12c41d48053109e 0x11a4472802909e6 0x13c29484af1402) (w 0xa600081d9096a 0x7143eb85011909 0x245c263860d0f6a 0x26142578551101e)) (q (w 0x12d400081210a52 0x203460b404f8c6a 0x281c25884af0852 0x12d40298029009e) (w 0x12bc31284288053 0x13e0298a070962 0x314423c80110a2d 0x22ac47a80c50256)))))))) (q (q (q (q (q (w 0x189431184af00a6 0xa6435d40f7809e 0x72c0e2879100de 0x3dc48b84c70f6a) (w 0xea4485862511ca 0x12bc31086230aa2 0x13c29489850962 0x48425a80291232)) (q (w 0xa60008053109e 0x2ac43eb81c71285 0x230c43583db012a 0x118c485862511ca) (w 0x188c2a883970752 0x261425884af0c42 0x3de000804f0052 0x1c7c080c6d11431))) (q (q (w 0x314428e8791026b 0x19f4062812b0876 0x22ac47a804f01ee 0xa4029884f0242) (w 0x2b241398a92809f 0x21ac0e3882481ef 0x1b4450c8b590f22 0x3dc21d851d0e3e)) (q (w 0x331c3098b090fae 0x2d4c17e8a6f0932 0x23d42b9830715c6 0x4029884f0242) (w 0x4ae02789190052 0x1b9c46b84e111c9 0x2d24040806f0266 0x1c4c4e58999084a)))) (q (q (q (w 0xa4029884f0a3a 0xe5c4c2804f1232 0xea446184af08c6 0x4ac33e80010962) (w 0x4e630987d6826f 0xea409b8943038e 0x261425884af0aa2 0x4090812b0cfa)) (q (w 0x4ae02789190052 0x184c3eb81550089 0x12c42578429101a 0x4ac503849716aa) (w 0x14c090804f1232 0xb5a022c0290002 0x13e255880d186e 0x1b3c4c6802b0a31))) (q (q (w 0x1e744358b590d8e 0x23d424b84cb1156 0xa40908a07008a 0xf4c31e84528057) (w 0xac095ca0700a6 0x23d43ce804f14d6 0x132c00080531156 0xae24b8045140e)) (q (w 0x13e005880d1769 0x55c4c68bef0fad 0x67c52e847907e2 0xcc45e28bd1168a) (w 0x132c014812110d6 0xac0278497008a 0x4de0298001140e 0x1e444a189491431))))) (q (q (w 0x14c4278121186a 0x4e20a5c0290002 0xa4090814b0a7a 0xac02781370002) (w 0x2f12015ca0700a6 0x11b209bc0530c4a 0x188c23c41398056 0x4dc09c8b4514ba)) (q (w 0x281c02284970996 0x173209bc02b1232 0x13c3ce81398c36 0xac48c85b1026e) (w 0x281c24b84cb169a 0x11402988ab11ea 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133057081491488),(1,492781045625906103345155418731892386775054),(2,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(18,1425454),(20,133057080926240),(21,133057082081312),(31,968366289063059590),(32,75263565262766356581957767),(34,133057081966624),(35,1585317101915709472),(38,827043686533867342118183862342),(39,1035946125621051539),(40,5132048865549190705683609527320625),(41,1982639),(53,235851150393376),(55,1089984369185382415),(57,1089957977215336473),(58,72845898136035275971076235),(61,226503757791264),(62,911233280870161108712624087085),(63,1067478468093370536),(65,1094496220117393614),(66,132503030833198),(74,3357703783266283421725),(92,932352336927637648),(94,794830653756624404299779678255),(96,252569994443615738283317280793),(97,1012654900665982928595003195398),(98,9335174030661330460880),(99,175938101182496),(100,193),(112,1026919682631073959),(115,73145841658676709891112992),(119,27808245686013319186620430),(121,8117414157133615882380),(122,1089919493704384544),(123,1121528813870252205),(126,3689749680743579713554),(128,1950094375933706257),(141,136128400585467798224972395800523251466246),(144,1982528),(149,8929260073401722331270),(151,113810125045899),(154,1589806405744066577),(156,1121528814205870288),(159,117570471193471488694116358),(160,122407096840658888262115334),(164,3394556734618204373009),(166,9187573055923462799541),(173,136354877980793),(175,8855279415932480438384),(179,309519165333322333386386317326),(180,981886983952629915),(181,9150666051473898553478),(184,5111746641952664380945538895798319),(187,963872585375948886),(189,264946977058585738679398121486),(190,62871116281940435107168392),(198,3394556711527386398737),(203,716158662683533451),(205,571997215260455925765106925736),(209,8486484144393913065499),(214,27808651527886044909617183),(220,117660630597718),(221,105563586428961),(223,105563317993505),(228,136354878455872),(230,963872582959571002),(231,623996742093032377854448730280),(233,16241877082),(234,5050919226832315711661105034518708),(235,86446239720617418101612558),(239,9150666051479267893455),(240,10994736881380184383498),(241,710609925079028620164107329550),(242,23757373539),(243,873790146729820294),(244,747786512751789650465547075598),(245,873796743799586950),(246,124804368777350),(247,299613830707999702000601530415),(250,14905419600110310195234),(251,132502896582795),(258,107214464712872),(267,1040428282691068039),(269,1035923583082487942),(270,1117019166056071302),(274,8043492070646436339745),(276,76171514199764862173143209),(277,128655344132265),(278,4169432583403485921312),(279,1094501717474140307),(281,27808651518886542639063071),(284,133606837706953),(290,13355924648406880313355),(291,13282196222757367775272),(295,136355549855878),(298,1053944579064430763),(299,1053944578930204810),(301,981890282486972449),(306,16241074263),(314,41875144472763757057525538908229812372),(323,114363102126219),(336,123616834470152191827386402),(337,105563720712225),(339,5276183184627309207574),(340,73148535450823304087330973),(345,14429134931),(348,1080983771161509969),(349,7084337941660231131169),(351,864793393237540897),(352,7018308004812538888719964559761467),(354,1053947876525031457),(356,109412398870107956041179215),(361,168228769128466),(362,4169360513162916659217),(366,16308986022),(370,16242204891),(371,8634008573885262413959),(373,63140865398122214537117884574230708290),(380,37782879876059936313434141),(383,309517351981630540618521722909),(389,9150620974240502358075),(391,8412683683695116361863),(392,14362828886),(401,1585335794418778144),(402,932341339932188702),(416,104580127104908851625443387),(418,1080969473349263407),(420,264949999373134790096815652895),(424,1597526),(426,7969714102104837218440),(431,87421711761553),(432,136354878062608),(433,264946674421302474197661204494),(434,125906967576609),(442,14497276099),(447,2974049),(449,981890282352754721),(450,264948790484262719457119920175),(451,927847086824210465),(462,12027664488512367419398),(463,827042477460455760500823244872),(472,963883583378350214),(473,1035941177416278150),(474,69521130771167260737863874),(477,8855301932278463569979),(482,981886983817895994),(484,309519165923766780676683456544),(487,414374601393692689),(489,1035930730310557830),(490,7969930299079226892424),(496,2535581007247792619714919440703520),(497,262473514573395310948597170186),(498,297137347494716228791800496162),(500,1058460275534569670),(502,1058466322915647630),(504,235299850911776),(505,8043721780623295242378),(507,1053962173263995018),(508,1053962173398212746),(514,38884340952089902338576044580126580750),(516,1135043460169924701),(524,8892168412026620747834),(525,9298244509318241714317),(528,12322906976431257542726),(532,8929260075601551114414),(533,83572547919905),(535,66499000721098271890817167),(536,13960339651),(537,7933036814230610911367),(552,8412670175645416308881),(554,3547423),(556,9298212957725321977899),(558,4169432583401271197713),(563,1080990918726172838),(566,16241877116),(571,981902380739747986),(576,127008761045097),(578,1558295504352665629),(580,136905438732375),(584,65289926773522869340684302),(586,31905285437549639969314025406152704140),(587,16644980966),(593,1094495120403849351),(594,3394610784961363705887),(605,945861487347310681),(612,7637740263871517638790),(619,9187505488733100589209),(620,119311374590104),(622,48060594291948071934803992),(629,87421711687819),(645,138553834840282),(646,138553297944732),(647,1585329197147226129),(655,100954161428869262558674958),(657,72846267160992591470190726),(659,1035937327380496551),(661,16242262243),(664,277331515939597768003812868140),(679,13577366650333239312401),(680,1089987119039111302),(689,96217938993297),(692,4612208486017848016928),(693,307042076882487431396084695084),(696,540496282352246802),(700,9187573052624927908041),(706,1117024664621220008),(708,91277921253052160548397094),(717,6125797787819870336855373083172906),(723,1094501714856632455),(732,2765621836335060038038926206796449566367613072),(733,1135039063399415980),(734,1080994218401956011),(735,1135037413930541228),(737,72541415948638605697663088),(740,264946977058590268120166260767),(741,9187577559523492823249),(747,75264524556531677361733805),(752,9187564032778806075537),(757,53199119357155448965939336),(758,4612172457769041354800),(760,16175112400),(761,1139547611231748312),(763,38883813485617791311710777597212483598),(766,7707909931336695836263705259753531),(767,9150679559528766914738),(771,224308425965654),(776,1116979577060073505),(793,117112015798416),(803,225322920576877649162462814222),(806,14351864145614343323654),(807,8486466158039661658246),(808,14499438098204019736582),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,3023169),(816,3547451),(817,309519165923766794971811274812),(820,117658348216350),(823,19647258394225192691089440),(824,10219946622982417875010),(826,14462634676551925514246),(828,3449113),(829,3547417),(830,16644980950),(833,3514653),(834,1085494517682217105),(835,3383583),(839,932333094467510411),(840,8634058098081557733406),(841,4169360521410394841120),(842,1117012018358452376),(843,14499591248083033849922),(844,219910379454550),(845,788217906391629963),(847,36574175408367542557073440),(848,14508844018487257410519054),(850,3219755),(851,42041460236456695129922967692427534473),(853,3481903),(855,3547439),(856,7896143326083057836171),(860,3383611),(862,32644945066126123295170586),(864,3121467),(865,9150666051479267909830),(866,80273610948675),(872,3547457),(873,3187043),(874,2028448957264014187361744988487686),(875,215512332943446),(876,105563720744993),(877,222109402710102),(878,14942313105852063088706),(879,15052993570294320398402),(881,3285319),(883,986406526565703814),(884,3219787),(885,9298140900131283918875),(887,3481935),(888,2974031),(891,30226318708694410943070226),(892,414379548592275488),(893,470970237928200221631537325737655631298570),(894,981890282352779328),(895,2892119),(896,114363102224523),(898,2842945),(899,2842911),(901,3514715),(904,80273610948709),(906,69821922735937598269947930),(907,12323397936960361848846),(908,1855545174051389472),(909,3023201),(910,3219811),(912,711649014735487006),(913,1035908187906162790),(915,194075681103904),(916,3383655),(918,105563720646689),(920,3357703773920434716701),(921,616566985868164853188513087682),(922,267427390608980068933149515790),(923,32342381650910976496189482),(926,1441214007527989280),(928,133050705985670),(931,128658297241706),(932,1080944184179867760),(935,36272091504896278249619508),(936,136355750314104),(938,1116972981198831736),(939,1053922586415644778),(940,15705358563),(941,396360199998488593),(944,96768432914478),(945,113810125045895),(947,3416445),(948,927847086958428193),(949,75264524642109967430238414),(951,3383659),(952,96768164479022),(953,1035933478015516705),(955,11946549383),(956,136905372598441),(973,27808651491857247890653213),(974,8892357580805304344770),(982,1080981568514555993),(987,113812741693515),(990,1026919683100868776),(991,133605160050835),(995,1441187618846146589),(1000,856725237389638869256136818714),(1006,87421443252270),(1007,7084261373319203307553),(1008,9298244509318241714379),(1012,1053959970750283865),(1014,131956832125040),(1017,72846414644858892733243558),(1024,932332544577454225),(1025,1058459725644046478),(1027,837749804301860922),(1029,864771402066083904),(1030,126457998590099),(1033,66496823744058005491163275),(1034,1117010919316668568),(1035,126458199769116),(1037,981864992377716826),(1038,1562766664964194318),(1039,64080595611984007657504902),(1041,19949194714727321077628934),(1044,24181431311140196295327758),(1046,23879015370781403396653070),(1048,15052993573043099418649),(1050,1135006073687965820),(1054,127008761307271),(1055,127558852591751),(1056,8633913992795529773222),(1057,127558852665479),(1058,1040449725315375251),(1060,1121523315976560841),(1061,1589832797848731696),(1062,963872585039945786),(1100,1121528813870399686),(1105,4612231004564197171232),(1114,138553901154425),(1124,12765561280206010277919),(1128,27808651527885493341773846),(1131,8928940283740298387549),(1142,16242270298),(1150,136353804664890),(1152,4612231004014441357344),(1166,190769629986848),(1167,1504264403250921542),(1168,1026942225639678146),(1169,113813011112078),(1170,1292601816894627872),(1171,1117019161626460249),(1172,264946674421302480245042307086),(1173,1292568831210160160),(1174,126458467917914),(1175,10551947470165694996502),(1176,708176663915671796788658446358),(1178,238048629882912),(1179,157784281055264),(1180,1117012018828288152),(1181,8412692696941886718105),(1182,3383599),(1183,1585315452715278367),(1185,133054732566609),(1186,1080990364070625361),(1187,1080950781651853342),(1189,1040456872678252686),(1190,8412692696942356586638),(1191,3481963),(1192,1080983767806247005),(1193,37782289463144990367801358),(1195,96722109052197495596605472),(1196,1585329197147168785),(1197,16644882646),(1198,10551947470165694996494),(1199,10551947473466041819150),(1200,614091710584585833374241325254),(1201,37782289566731082144284704),(1202,11142315338119512449038),(1204,1080959577744744497),(1205,16980525162),(1206,1441220604597854256),(1207,11584848044703789326362),(1208,132506722082992),(1211,9298244509318241714380),(1213,19647258443765338347929626),(1214,4611978784842115792927),(1215,1121528814205984944),(1216,127558852821167),(1217,3121505),(1218,127008090284167),(1219,932341340871843994),(1220,63145348290970494991996903881989120026),(1222,3514721),(1223,2892097),(1224,176477790928928),(1226,157786093256736),(1227,3121473),(1228,3383643),(1229,8486466158036507517062),(1230,2842939),(1231,3416379),(1232,1292566082363932698),(1233,3394561233270834855965),(1234,1134987379708313724),(1235,1089998117309735047),(1236,1040449725382910154),(1237,2398292928205429145614),(1238,138555109851260),(1239,15503605935),(1240,14315123807345938333762),(1241,136353804435486),(1242,16242139242),(1243,1085495067438088337),(1244,1589797059895279630),(1245,3394597262067920928800),(1247,7084265876919165763648),(1248,106662426919046),(1249,96217939001483),(1250,1761475),(1251,113811198828698),(1252,936862535235281035),(1253,3383631),(1255,1589814654229069838),(1256,3416411),(1257,9298280537558256320614),(1259,2744607),(1260,24181431293125797785845777),(1261,1085481320052826251),(1262,15237983500606471004174),(1263,62871780463815627174445190),(1264,1035945575462789254),(1265,127558852591791),(1266,127005338452110),(1268,1134992872366907451),(1272,15503745190),(1273,12885770304),(1275,37782289530702285125320736),(1276,118207299010694),(1277,9187573055923462799573),(1278,14020088505352482938909),(1281,118211795427475),(1282,133048490663983),(1283,16242229462),(1284,1855545173246074912),(1285,1085481873164558512),(1286,8855414550312466382990),(1287,3481969),(1288,9187564043225576104141),(1289,131955691233424),(1290,1040445877024571527),(1291,968361891486384273),(1292,1441187618040840209),(1293,1855616094967291936),(1294,34156139382775536758947882),(1295,87421711761561),(1296,864788446912544912),(1297,8929264581951030698065),(1298,87971601817747),(1299,1135037413930401964),(1300,12322785372643577421855),(1302,2028404384168011861222355525255174),(1304,11142315338119445266446),(1305,19647258394225192691040270),(1307,8633913992245169733770),(1308,977398780709625990),(1309,9150422825756194070571),(1310,133605160050901),(1311,113810192195719),(1314,932341341543014539),(1316,3416427),(1317,1080943079768596527),(1318,14020088508102268911676),(1319,12885639232),(1320,118761685901513),(1321,13577366650333239574576),(1323,5801308950768048777645503533146144),(1324,114363102093451),(1325,7084252354570109820987),(1329,936862535503896711),(1330,8855301946026721869968),(1331,616566985867709920896671514656),(1332,12885917760),(1333,118211594543239),(1334,7084387452663326171179),(1336,941366134929875098),(1340,126455783997574),(1343,1657386792527913033),(1345,8523422700980246143115),(1346,10551929440923711389721),(1351,13356005721448725102666),(1353,1121528813870252208),(1357,5111783787106199801156788100366530),(1358,3246987262537337356310),(1359,3246987262537337356302),(1360,1026938926433157255),(1361,297140974678057501441261060148),(1362,127008023134415),(1363,1558314196654440474),(1364,5801308950768048777592174132060182),(1365,3394610785512663023642),(1368,3246987288378746650656),(1370,132506655146153),(1371,1585333594590093344),(1374,4612172457769041354777),(1378,66497856824778177679360139),(1379,1950127362490499101),(1380,1121528814205984976),(1382,114363102478471),(1383,309517654212968340240143351840),(1384,4169450606598894059600),(1386,13577312604387052888111),(1387,190771442090016),(1388,16309313702),(1389,136904701657257),(1390,1026942225639629000),(1391,70126220951341723301773506),(1393,1121530463808970968),(1394,936862535235461255),(1396,94904624852840169098043423),(1397,114363102478351),(1398,3394561215127013769238),(1402,9187573047676186017939),(1403,10551893412126692425745),(1405,8117414157133615824923),(1406,11806425149670160719904),(1407,981886983818403975),(1408,623997044324487282064988283088),(1409,113810192195729),(1410,127008023134343),(1412,1121528813870096557),(1415,69521130771167260804972683),(1416,7158129430351393734795),(1418,87971601719431),(1419,13577366650333239771216),(1421,4169432579004432777248),(1422,544757697290793403921059741836),(1423,14430126151),(1424,118211594018951),(1425,87971601817739),(1428,9298244509318174679241),(1430,1085494518957662409),(1435,238048629981216),(1436,194068164870176),(1437,941302904017879072),(1439,118761685852295),(1441,4612172451171568713757),(1442,133053390569618),(1443,133056410632327),(1446,9187505488733838868674),(1447,123615100291544634567647238),(1448,26599578125296231761788953),(1451,963853892805378081),(1452,1441220604597854240),(1453,11806479192865622065184),(1454,10883876259756947619846),(1455,100953275899650754803785802),(1456,12550717587),(1457,616566985867709920896671506464),(1458,1441220604597805088),(1461,4612208486566060326944),(1462,37781330205425513064038426),(1463,118761685901447),(1464,194068164771872),(1465,414379548592177184),(1467,127008090284239),(1469,14430027859),(1471,1441187618846318624),(1472,122105197422654854925770786),(1476,37782289530702285125312529),(1477,1085463729074946190),(1479,86441553765684210439553055),(1480,1139539360129310858),(1481,1085463728604979342),(1482,70730204160228680669446282),(1483,3394610785512663367712),(1484,981870484633411611),(1485,932341891634348177),(1486,118761685377159),(1489,94905289007702009469853725),(1492,968388282986668167),(1495,38884584370724171464149310769110007942),(1496,8633913992245169840270),(1497,1035946125889749135),(1498,1035946125889749126),(1500,309519165923712737481087778833),(1501,7158124910807975280774),(1502,118211795869831),(1503,1040445877024710791),(1504,1040450824827379878),(1507,2089335797133173826439968242941962),(1508,37783101309035418944249882),(1509,1062978720112394410),(1510,8855432564711244300430),(1511,125908511481958),(1513,127008760782983),(1517,1121528813870399654),(1520,981883686357368922),(1523,13577312602188029493265),(1524,3246987288378746339342),(1527,1585335794216992797),(1528,1504264403250921486),(1529,7600923336362504347663),(1532,8412526042313250930856),(1533,837768498281513018),(1534,96218006151303),(1536,864790096045736000),(1537,7084337941660231131200),(1538,9298244509318241452204),(1539,72844938756707060769087634),(1540,8523413693231168536710),(1541,91270203826323),(1542,1094503917571063974),(1544,87421443252359),(1545,6862977020473640075402),(1546,96217939001479),(1548,131955220938833),(1549,138553096110173),(1550,968389382431170695),(1557,12322906976431257542670),(1558,8966153565948462915718),(1559,788217355763310608),(1561,11946811527),(1562,968361340858146959),(1565,62266099893248066233385094),(1569,1040455770549117063),(1572,1585329197416046624),(1573,7969898751338826858641),(1575,12765628834750780792858),(1576,8892357580805304238225),(1579,2170470387308417323557815390167074),(1582,1135026963468754974),(1583,8043694749126906568850),(1587,136353804386393),(1588,9298212923638247186507),(1590,80273610948694),(1591,118761685475475),(1592,1053925882802675799),(1595,96768768655499),(1598,8634058125027780444298),(1599,37782289530702285125320733),(1600,126456320155706),(1601,136904567341208),(1604,1135020365459718225),(1605,8744810635517526139046),(1607,601696894136758918143689146432),(1608,1035946125620723795),(1609,16175112368),(1612,37783101309053563033845792),(1613,133603548414016),(1614,16308813971),(1615,73449327879534231757643840),(1616,4746653365566915461945481910894726),(1618,864776894657339417),(1620,9150666051479267508390),(1621,136355750281306),(1623,4624869764775942602002249773301894),(1626,1020136041698753625130843766832),(1629,12765628834200420999194),(1630,13355924648408021327914),(1631,1135012665455501376),(1634,16242204859),(1635,133052987965608),(1636,124806650757288),(1646,10604068894),(1647,16711966892),(1648,8633760842366491402264),(1652,927840490828922958),(1659,711654509138894875),(1660,7896044219949998620695),(1663,27808651491857247890653210),(1665,6936696433977169379421),(1667,14942425704639981224002),(1669,15053106169082238533698),(1670,91284746525813397331984424),(1671,13578388967448719728672),(1673,117579178250336761234669608),(1674,50180425894263872336332128754988285986),(1675,1585386371215269919),(1676,788217906391629969),(1680,932341891634380939),(1683,113811266068615),(1685,4612231004564197179424),(1687,1711436585662898236),(1689,30226429398166052790698002),(1691,12987070839973459787793),(1692,37782289566727782803955729),(1693,66498926925102680015872140),(1695,136354878406714),(1697,122406174417886809864421391),(1699,264946977058585754074440089626),(1700,1002758937318736161087940681743),(1702,2434136767347830231678982132613144),(1703,11585037196439035723823),(1706,788225053955334286),(1710,96218610016398),(1712,8892357563211104788625),(1713,136128068075627420567365118791552516448262),(1714,23878683284360327426474001),(1715,7600923328665922953231),(1716,34156139315207796238442528),(1717,4169450606598893985824),(1718,4169432585602442068000),(1719,12765709907790410670106),(1720,1135026962529230864),(1721,96723363809133160428855328),(1724,4169378535259148509216),(1728,37782289526198685497942033),(1729,15571148995),(1732,981886983952621703),(1733,321263112565330333312722423503567937839244),(1734,264946673867810079443064709137),(1735,4612095893826194112543),(1737,9150639005139001606187),(1741,136354878177310),(1744,539769061058762446553242501160),(1745,9298244509318241558704),(1746,1135035763588415581),(1751,1026919682966642856),(1754,5801348568476083368658189708288032),(1757,9150639005135377129515),(1759,6369300612288459218998474782474287),(1761,8855491099955487432747),(1763,7600896314764337471503),(1766,136353804828750),(1770,86871619674145),(1772,1116994972370542650),(1778,810742502202146832),(1783,66497856833785376934101131),(1785,1135024764043100249),(1790,126458468679770),(1791,138553901891708),(1792,1035911484024758359),(1793,136354073329754),(1797,136355549724784),(1799,1080949682677350433),(1800,136354878570574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c472806f1251 0x1884311843b18a2 0x213c45588f5018a 0x1aa062c8c300a6) (w 0x2d6c68386cf087e 0x230c062891916c6 0x1b6c4b88a110522 0x18242b98b4d0996)) (q (w 0x22a447988ab11ea 0x14fc02280290242 0x26d2062c49b0056 0x71c3c8829918ae) (w 0x140437387d70332 0xcc44808d2b11ca 0x213c090882b1152 0xac5a3853f00a6))) (q (q (w 0x21ac06289170002 0x250c0378362826f 0x71c0e285b91186 0x23d439887d70552) (w 0x14c42782410242 0x10f4028414b90d6 0xf6c558843b087e 0x2a9425988c3072e)) (q (w 0x2cb40a582990f22 0x242c31188e50a56 0x31409b89190c42 0x4014802b10d6) (w 0x1460908053109e 0x121c2a881cb09b5 0x52c14c879100a2 0x14ac48588e5165a)))) (q (q (q (w 0x4dc48c86210c46 0x4844358b47018a 0x1140148053109e 0xd7a028c0010056) (w 0x299c48b40c582aa 0x48419e85011a56 0x2a0c4e041378056 0x147421d8943177e)) (q (w 0x1b3c103898d16c2 0x22ac47a835d1356 0x5540cf80810052 0x1f5c06287910532) (w 0xac3128919026e 0x14c427800100a2 0x2dc428e40518242 0x3dc0aa8a70818b))) (q (q (w 0x226409b8cc70fae 0x189429589190452 0xac17e88ab0c5e 0x6028867d0002) (w 0x22ac0008cc50e65 0xac028867d008a 0x4de2d7897e8003 0x15741088cc70586)) (q (w 0x22ac3998a390a56 0x331a0a5c67d0ae6 0x52c34289b70586 0x3120a5c67d0ae6) (w 0x3dc510414f8876 0x1e4414c814f1526 0xbf40008b470296 0x11401580510cfa))))) (q (q (q (q (w 0x213c09083530052 0xb54090400180a6 0x213c0008911140a 0x2ddc46a402980a6) (w 0xa425a802b84ca 0x1a7c34940298f22 0xa405e835c808b 0x213c0008911140a)) (q (w 0x3d2014c12100a6 0x213c0008911140a 0x120c36a405180a6 0x4940938111022e) (w 0x252c46a83090f6a 0xa0c13f80810096 0x23cc47a82270442 0x245c502882b1152))) (q (q (w 0x110446184470892 0x1464365867900a2 0x244439e86cf131a 0x484029884f0002) (w 0xf9419c846c817b 0x144224882b017a 0x48400089110a7e 0x45e31b846c81eb)) (q (w 0x91c12e8d130e55 0x45c2e280bd01ea 0x1cf4367898d0a32 0x14c4278a050242) (w 0x244429f80510892 0x24d43a640bd8002 0x281409080bd01eb 0x44888053109e)))) (q (q (q (w 0x52e49e807a817b 0x213c5028121017a 0x2f6000891100a6 0x2444502814b0241) (w 0x52e029884f0002 0x44424186710209 0x252c092812711aa 0x345413f8081043e)) (q (w 0x19e4485824112ca 0x1cf43da86cb0c42 0x23cc47a814b0612 0x213c502882b1152) (w 0x230c223844900a6 0x244429f80510882 0xcac196832f0002 0x2f443583311232))) (q (q (w 0x4845b989170242 0x2444029884f140a 0x258c47640518002 0x2814090896b1232) (w 0x90448580011222 0x208a05ec053109e 0x28cc02480ed0046 0x2f418f831b0cde)) (q (w 0x1ae4502882b1152 0x24440908afd0d8e 0x416029884f0002 0x124076802316b9) (w 0xc6c3378a331a1a 0x4140f880bd063e 0x24f4502882b1152 0x48457e86c70d72)))))) (q (q (q (q (q (w 0x14c42780011222 0x246427981d28047 0x26ec011886b0c4a 0x2444502812100a2) (w 0x14fc029884f0002 0x2f0410389aa8047 0x2041f48487072a 0x2a941d48b770a56)) (q (w 0x110446181df1296 0x1824349867d0876 0x48445588f50046 0x213c0008911140a) (w 0x288c33e402380a6 0x213c09086090d3e 0x12d4000891100a6 0x10041cf40498046))) (q (q (w 0x286c27f89cb1ad2 0x1f5c3da84c50182 0x1b8c2a881c70396 0x126c4c28699095e) (w 0x14fc09088a911e6 0x39c02484b50052 0x8c029884f140a 0xa600089110882)) (q (w 0x8c014848911a9 0x230a014c049122e 0x8c25a80290056 0x1cc09584288047) (w 0x12c425783090f6a 0x244450284b516de 0x125c029884f0002 0x10a2014c023140e)))) (q (q (q (w 0xe8417e84af03aa 0x8c50384970962 0x26e2015c00100a6 0x256422e80870a8a) (w 0x244450280c68093 0x146029884f0002 0x1b7c01b8103024d 0x194432c81f50cce)) (q (w 0xde04680911a86 0x43c09180e3031d 0x15342c485c480e7 0x1b842b38209073a) (w 0x11240398651006e 0x283c4c6807d0a3a 0x24f4394876f0cf2 0x1b2c36686cf0d0e))) (q (q (w 0x200c48580510d8e 0x124048808d0f22 0x281441588a911e6 0x14c42780011222) (w 0xa420f89030c0a 0xac5a683fb0f6a 0x125c4558a0711ea 0x10ca01bc0810046)) (q (w 0x13d447286e707ce 0x10ec3c881c70fae 0x244428e85190a1e 0xa40118a070002) (w 0x67c0ce8b710093 0x48404080370ff6 0x213c0008911140a 0x23d40158b4d00a6))))) (q (q (q (q (w 0x8c24b88ab140e 0x67c024819c806f 0x23d40158b4d014e 0x8c24b88ab140e) (w 0x24d438f850f0f22 0x484029884f140a 0x12600089110052 0xd6c08b85450b89)) (q (w 0x1aac363886b0506 0x1a8434686870482 0x244450281210322 0x240c029884f0002) (w 0x90c08d407d8046 0xa044b28113021e 0x1b1c343893d0326 0x200c485807d00a2))) (q (q (w 0x1ed441588a911e6 0x23d40158b4d07f6 0x8c24b88ab140e 0x147422485190e9a) (w 0x24d438f850f0f22 0x14c4278a05006e 0x448880290242 0x1392028c0490ff6)) (q (w 0x1f411f86f707c6 0x23940a3864709de 0xf4c07c842f10d6 0x29e43a080df101a) (w 0x1fec028809d0146 0x112427687910092 0x1d3428e85190a1e 0xdc49a870d0e3e)))) (q (q (q (w 0x23d40158b4d07f6 0x281409088f31156 0x14c42780011222 0x240c3028497140e) (w 0xc24014841f0046 0x15aa014c023092e 0x1fec2c584c111ae 0x2b5428e808100de)) (q (w 0x26ac13f891f1452 0x24f44e58a0f131a 0x1b3c2b2854504b2 0x2c6c66386c70d9a) (w 0xbf4183873d1af2 0x48445484b1072e 0x1104481884f140a 0x1ed448880291186))) (q (q (w 0x8c50384970612 0x312011c0530002 0x230c2208023096a 0x44888a050052) (w 0x6029884f0242 0x287c0a88c110e81 0x1ed43eb8791032e 0x7040de81c30ff6)) (q (w 0x609080010366 0x2e2a011c0cd0311 0x4458840298156 0x60409480dc8057) (w 0x273c28e403780f2 0x102c1f940498882 0x14e27984de80a3 0x10e2037c77714f1))))))) (q (q (q (q (q (q (w 0x110c077407d972a 0x30610a855e817b 0x1392063c37f0591 0x3465740e38e0e) (w 0x9345c540e78026 0x1c045c840ef81ce 0x41609984e08207 0x360a088c133138d)) (q (w 0x97c18f41178ae6 0xdd4448411b84c6 0x108c4eb8af6824f 0x52e6c18ade8257) (w 0x5560a380e312b9 0x155a0acc00b1689 0x35520aecadf0786 0x6ac5424173849a))) (q (q (w 0x1e9c18081b882f3 0xc440bb87cb036e 0x2d5c180887682ef 0x5de0bb87850386) (w 0x17520bfc3db079d 0xf1420241978aee 0x7ec0ff82cc834b 0x6a6220851c834f)) (q (w 0x153a0d5c4f509c5 0x255c43c41b78556 0x12dc25c86de83a7 0x4ae044812a83ab) (w 0x28b20d5c13d0355 0x88c00f826105d2 0x4941ae80730246 0x189c488401f8326)))) (q (q (q (w 0xf6c09540739212 0x1e3c48488c11832 0x49631589108247 0x33fa00fc01f06b1) (w 0x89443c412b8662 0x21a20e9c85f03a6 0x9fa0ecc8e3028e 0x197456a41f18536)) (q (w 0x744625420d95fa 0x14603080508423 0x109a011c0d10045 0x2fc4463421f812e) (w 0x88e15887bc8443 0x8961ad89971a5d 0x1cb2113c29b14a5 0x320a114c1a101a6))) (q (q (w 0x127c212423d8612 0x90e1ed8828847f 0x22320bfc4f302fd 0x129442a42478862) (w 0x1f9400084f30c56 0x94631380008493 0x78e0a381e30321 0x2822129c4450849)) (q (w 0x212cc1930d0e 0x12c2c7425d8c56 0x19ec3b78193003e 0x1c7c38986d108aa) (w 0x2014279884d0a32 0x16843cf886110ae 0x97e2b988690097 0x219c1848cf90095))))) (q (q (q (q (w 0x21b429080010a4a 0x181443287e30c06 0x12e24d824904ba 0x1b4422a867b003d) (w 0x146c576871f028a 0x3dc21d84f3109a 0x218442b88050936 0x12c434401f8f3e)) (q (w 0x9241848cf9003e 0x180c4368cdf0fc6 0x126c12e860510ca 0xbf407b8bfa803f) (w 0x2ad42b9885902ba 0x213414c814e8097 0x113c3bd89fb09ae 0x2fec07b84570f3a))) (q (q (w 0x2604012804b05fa 0x218c42c8573156a 0x53e31388668097 0x9414d84f316e5) (w 0x21b402588691302 0x430288650c06 0xc2442642618936 0x180c436849b04c2)) (q (w 0xfac06f880684c3 0x23450a84350cb2 0x75412c80810122 0x218442b88050942) (w 0x2dcc1fd860510ca 0xa9c60942598536 0x1ac45fd8cf9109a 0x9417e8309042a)))) (q (q (q (w 0x1f8c42c839504b2 0x4025886910c6 0x21b456d88490936 0x13cc30288650c06) (w 0x96423d86dc84b3 0x2b4421d84470892 0x218442b84f3109a 0x180c436804b10d2)) (q (w 0x126c000860510ca 0x97c0f287250ac2 0x33e431388670b42 0x12c43487e30612) (w 0x180c436849b0002 0x96630288651302 0x171212fc2fd17f5 0x2a8a07ac29b01ea))) (q (q (w 0x146c31c84b70972 0xd6419c84f30646 0x1d14368898d0ece 0x180c2e2874d0e96) (w 0x98e434829b10ae 0x920a7c5a1029d 0x21a40a7826304b2 0x9842b0849b0096)) (q (w 0x180c436860510ca 0x2f4c60942598002 0x98e10a8c090012 0x98c012814f01e9) (w 0x15842bd8bfb04b2 0x12c43482fd04c2 0x974432886d003e 0x180c30280010936)))))) (q (q (q (q (q (w 0x363c3fa401f8492 0x45c453404b8c0a 0x53e05b819c81eb 0x2962124c0091335) (w 0x2102015c02b01a2 0x241a107cbf9041e 0x12e3028dfd0096 0x9661b883730871)) (q (w 0x98621c840b086d 0x2b92131c6290001 0x1cb210dc21b0a4e 0xb72132c1a1147e) (w 0x15fc2ea4269805e 0xe545a68b3e84d7 0x1fe29d807e84f7 0x370a153c9c913bd))) (q (q (w 0x5441af42a98536 0xa61258028859b 0xc3a16ac4f705fd 0x10c41da42d78712) (w 0x8d401f42db961e 0x8d60c58aa8807f 0x5720c6c1b10319 0x814073415d9b06)) (q (w 0xae00a802a81cf 0x2eba0d8c009054d 0x74401b4205816e 0xa9e29a86fa806f) (w 0xb5a0adc60902b5 0xea423342d7871a 0xe0a3800285c3 0x21c14c892b0321)))) (q (q (q (w 0xbfe04b802485d3 0x2ea2180c40f07ed 0x1774256430388a2 0xc4608a87a8861f) (w 0x139426f81331a05 0xc6e045878e8633 0xc9e432860510b9 0x320219fc6690fe9)) (q (w 0x181439143438096 0x37cc27987a8868f 0x126c28e851b097a 0x21d437e85f686bf) (w 0x2074270436390f2 0x5a402b818886e7 0x9d40c1416982de 0x23a41a4886e84eb))) (q (q (w 0xdd646387ff121e 0x1df43ca89f70f0d 0x27dc3f243818ef6 0xe2e3f787e30ffe) (w 0x5ba1cec1471975 0xf6c0aa405d80ba 0x23a4437890f073f 0x2ea1d0c8c70ffe)) (q (w 0x23a21dac00b0022 0x245411083bd98d2 0x61436c4221918e 0x184444343c58342) (w 0x1a245248cbc878f 0xe0660c8380879b 0xf3e2c686f10845 0x44c0c88d631269))))) (q (q (q (q (w 0xce422a8235012e 0x13cc1918d2b0e3e 0x215c430879f1bb2 0x182442f885b100a) (w 0x1fe4155877487a7 0x231a1c5c38b0fca 0x25c46043df89e6 0xcf443743e58ff2)) (q (w 0x60a19ec9e90f82 0xf7c45b416982d2 0xf7e65f88788307 0x1e1a111c2b70445) (w 0x1e40c243e78532 0x71c58a43e983a2 0xfce1988ace87df 0x5860b281611015))) (q (q (w 0x21d20b2c0c90371 0x21a20dcc8830882 0xadc13543f58882 0x147421f8d0a84d7) (w 0x1b0418f43fd8a32 0x2bd43df44038c7e 0x11d411787590bfe 0x4c2202c7bf05be)) (q (w 0x33dc3e0440785e2 0x4ee5cc885f0276 0x1072205c241117d 0x6bc49a441780c2) (w 0x108e44183450f1e 0xd62214c4b50645 0xcbc217c6870d8e 0x114e3148082889b)))) (q (q (q (w 0x30b222ec1c30f25 0x71c3c944678016 0x104c54944698fb2 0xb7c4d7446d92fe) (w 0x11ac26684ae88e7 0xd744b682be88f3 0x1e5c0de87a0857f 0x5543db8a9e88f7)) (q (w 0x187c1ef447d828e 0x2b642af43df8c52 0x181443f83ad0432 0x202c43b88850192) (w 0x28fc15144838192 0x1392243c0c90342 0xd145294489828e 0x269c503448b9106))) (q (q (w 0x32413244978c56 0x174c2da83f684cb 0x9224cc009159a 0x4043c544a79a4e) (w 0x130e0d987f8897f 0x125c609823d0019 0x8c405a82130012 0xbf405a8213051a)) (q (w 0x35843968342847b 0x241a263c1650ba6 0x2274475886507c2 0x5943f687470c0a) (w 0x135e2b98842899f 0x2271c43b1429 0xa8c6c744e78c3e 0x62c27389150612)))))))) (q (q (q (q (q (q (q (w 0x125c43481650192 0x1f227dc4d711c6 0x2427d87f90166 0x8641d68c0d09ae) (w 0x18a417244fb8002 0xb844c242e5907a 0x158458d42e18432 0xa6c18484871086)) (q (w 0x94004800b0906 0x13fe26b82e1047a 0x90467c44e389c6 0xa040f481931b6a) (w 0x24f427180810146 0x2efc39e86c70d0e 0x125c14d84ff0876 0x3034004800b0906))) (q (q (w 0x8f401283ad0432 0xb941708309090e 0xb9417084fb09ae 0x315a0f4c00109ae) (w 0x227441089070662 0xa44302874710ca 0x187c313800d0932 0xcc0ac82fd060e)) (q (w 0x17c40f480b3086e 0x594004800b0906 0x98c11e8025092e 0x189c18084c682b3) (w 0x86c5a282f70c3e 0x7a406482fd060e 0x125c004800b0be2 0x2b340ac8263047a)))) (q (q (q (w 0xb861a1816482b3 0x2b345a6840f0271 0x3c2f8815916de 0x121c393851c8273) (w 0x2d34269887d1926 0x3240078b6f096a 0x56609c844f0876 0x1b4450c86050f15)) (q (w 0x4e422b81e90e3e 0x594004800b0906 0x121c11e8025092e 0x1eba172c1590612) (w 0xb9428e84bd0c0a 0x59409c843b03d2 0x5641848487092e 0x9f44b480c48273))) (q (q (w 0x3160f48139128a 0x2dbc0b283091c01 0x3140acc1e9096a 0x147425f871e818b) (w 0x31424b8b6f096a 0x3160f48139128a 0x108c14185450459 0xb9628e871f0d5e)) (q (w 0x32417280811419 0x187c1c542e5896a 0xd0e0598a0c8603 0x25a406482e50602) (w 0x2dbc1d5827d0272 0x18ac0b28a6b08e2 0xb9606280010c0a 0x2dbc1d581390685))))) (q (q (q (q (w 0x75c30f82748603 0x13b410d80410102 0x1b3c343898d0a32 0xc1c1ae810d0d8e) (w 0x25a40f4800b05fa 0x12d45de83ab0272 0x3245b784d303b6 0x29ac23883011b12)) (q (w 0x10ec18089470c56 0x4315816505ca 0x31413e81390c0a 0xc8c1f68dfc818b) (w 0x10ec30f8907099e 0x1b3c0ac898d0a3a 0x1fb40b2873d0c0a 0x28c0f48139092e))) (q (q (w 0x1aa0acc001018a 0x1cf421986cf0876 0x241c888f107ee 0x12d423886270606) (w 0x5645b78a6b177a 0x31409c800f0002 0xd4067843680d7 0x8f45b783ab141a)) (q (w 0x4e405a8213051a 0x3140358024818b 0x2cc23e87e480d7 0xeac43e8aa10102) (w 0x215443c8a6b08c6 0x324000862b08e2 0x120c5358b6f096a 0x1ae004800b00d6)))) (q (q (q (w 0x1ae0358309090d 0x42c098848f0045 0x1dc13780d508a2 0xc1400640238bd6) (w 0x1b641b282fb0046 0x9940518039147e 0x8e064800f0342 0x3166cd808706c1)) (q (w 0x8b2067c00905cd 0x8c24341398536 0x1c438080688047 0x1a604e8a5907d6) (w 0x32a2038c1fb14c9 0x6a20acc559046e 0x351a0f4c73d131e 0x7ee436890d1b26))) (q (q (w 0x86e0a981510ea9 0x2cb211ec98f16b1 0x25dc1ca83c3061e 0x2b8c2f983950af2) (w 0x324c2368b4d13f6 0x2f6a132c573022e 0xe52172c0e11992 0x132c51e426184c2)) (q (w 0x1d5c1f0880a85cf 0x26943a487110d8a 0xea45e782608603 0xc0e425851a84c3) (w 0xc3e20280af0ea9 0x1ff41e3840902f5 0x21b4473814711ce 0x1ff4315861f0c52)))))) (q (q (q (q (q (w 0x2314040890d0192 0x1d521a1c917061e 0xc3c1a180ab08ce 0x6bc1cf430f922e) (w 0x21b4462846311ce 0x307425187fd0f26 0x2c40508269016a 0x3244438081061e)) (q (w 0x28da187c90d122e 0xb76004821305ba 0x28ec148830f0515 0x1b1c18f835b0476) (w 0x24343448687133e 0xa2e18b80c9110e 0x118c238839d11cd 0xb741f88bb50e16))) (q (q (w 0x221c4628097004a 0x20448680c90ffa 0x3144ed891285bb 0x18c690885115fa) (w 0x324443835b0522 0x28ec5228314818b 0x1b1c35c831f0476 0xb4c08f82e316fe)) (q (w 0x1c33b86b3023a 0x126c456882f01d2 0x10c18b80c9110e 0x314314821c800f) (w 0x1c18e86b90d8e 0x101455080210eaa 0x6440c7808105ba 0x24343fe88f90516)))) (q (q (q (w 0x51c6554007922e 0x1c1988750818b 0x32444387fd018a 0x3160a9869a800f) (w 0x47607b857302b9 0x1f208fc2ed135d 0x31f210ec43900ce 0xa2e4f0864f00ce)) (q (w 0x2a9a061c0c31061 0xec216ecb5b0e0a 0x85c4f182151736 0x310c11b8c8e85c7) (w 0x8de10a80c90512 0x2bc187c4731015 0x32441c8121016a 0xd0e0648c9e862b))) (q (q (w 0xbb411185e3046d 0x20e4090887d135e 0xb644d742378192 0x31dc158801305db) (w 0x278c01880bb03ee 0x4841a1887d046e 0x32418a8839042a 0x31dc2d3880a8177)) (q (w 0x3240908839042a 0x272c6158c9a846f 0x11142b08be70e86 0x32d21adc77d1106) (w 0x278c1cb82531396 0x944440829106b6 0x220c22288390242 0x1df418a88750176))))) (q (q (q (q (w 0xd0c1da82370192 0xc5441c82150242 0x8c416740bb8192 0x2ec14689e504ce) (w 0x8de0648839042a 0xadc129c2ed1801 0xa344f28267046e 0x20e409082150176)) (q (w 0x8c414640bb8192 0x99c12982150102 0x2ec04089e5051a 0x4840648839042a) (w 0x300417681208177 0x32441c82af056a 0xc3c09042378176 0x8dc10b821518ee))) (q (q (w 0x2ee06488390176 0x1f0a090cb09069d 0xd144b24237827a 0x20e041800084a7) (w 0x2133c0890e2d 0x13cc09542cf88d6 0x13bc27889b08257 0x2c5451284dc85db)) (q (w 0x37541a9847b0342 0x224462430f8856 0x1bcc21243158f26 0xd4e2f980008687) (w 0x21adc5f50001 0x119c00043618a4a 0x3dc0a682e4873f 0xeae18787a0829b)))) (q (q (q (w 0xeb6138826f1639 0x231a18dc31b1181 0x11c400043b189ce 0xb6616c8000876b) (w 0x21e1c5e90001 0x179c00043ed8bbe 0x108e2f18000881f 0x2219c5d90001)) (q (w 0x11d4000444588de 0x11ae2f2800088cf 0x2237c5db0001 0x27ec00042df85be) (w 0x11d63df800088e3 0x223dc9610001 0x17fc00042398472 0x9a6134800088fb))) (q (q (w 0x2117c22f0001 0x1014000445388a6 0xf7e1ef8000880b 0x2003c0070001) (w 0x11cc000447988f2 0x996132800088e7 0x2173c2e70001 0x5340004483993a)) (q (w 0x5361dd88688003 0x238c470824103e1 0x2ba444043bb90be 0x121e43c87e510aa) (w 0x136c25583d10069 0xcdc4c44035902a 0x4a19bc13d09ee 0x270a15ac2b5055e))))))) (q (q (q (q (q (q (w 0x18c56243d182a6 0x1cec36c8ac6892f 0x16440cf80c90176 0x216c3e083db1a7e) (w 0x306c2f6449990ce 0x85405d8c8b0522 0x722251c27d0b3e 0x67c36c8cf716da)) (q (w 0x16ec25181cf0522 0x16fc17884970932 0x139c115807f05de 0x18c02f825504fa) (w 0x974131826d04ae 0x73e2cf823b0b2e 0x220443a82d50f85 0x73e06481ce85ab))) (q (q (w 0x1b4436c87c71111 0x164439d819f0192 0x243c46383bd0fb6 0x8ec2cf81cf10de) (w 0x125c131805f00c6 0x95c27385bf05e2 0x954115807f05de 0x17e12e859704da)) (q (w 0x217c47484a31259 0x16fc178849700be 0x1fc177825709ce 0x165c13682550456) (w 0x239a031c26304ba 0x17e131806300be 0x17c13582fd00fd 0x95451385bb0826)))) (q (q (q (w 0x9b42cb825d09ce 0x18e3b3863e80bf 0x113c380825d04ad 0x17c1368597144e) (w 0x104c081407f89ce 0x17c03f85bd0b76 0x61202fc59704da 0x1f6203fc0f302de)) (q (w 0xeec01240f3890a 0x81c064821510f2 0x73e0e0830e8207 0xe2434a42559802) (w 0x9b609480d484af 0xd3a187c7130a29 0x22c49443bb84de 0x125e4e582668827))) (q (q (w 0x126644381bd0fb1 0x348222ec45d110d 0x8dc43c44a38496 0x1f6409e88e6846f) (w 0x201c4af8324827b 0xc96040880b1036 0x12fe00780150fbd 0x131e161807701b9)) (q (w 0x133e1d581c11949 0x52e1c685390295 0x135e00d81c31015 0xb920a5c5370295) (w 0xadc1588ae305e6 0xbf466f819a856f 0x22220a5c14b060e 0x207a0cdc33d14b6))))) (q (q (q (q (w 0x33c0ad42f389d6 0x27dc13188dc89b7 0xa4415e87890386 0x14e42e68c930876) (w 0x7f441a8c010a76 0x97443182030402 0x33fc57d87ce89bb 0x13cc63f83db0482)) (q (w 0x94446e850b11de 0x20d4600833104c6 0x22ec101820103fa 0xb2c22b80d1019a) (w 0x1734649843b0522 0x218c1a7853b0a72 0x80c10081fd04ba 0x33627384dd004a))) (q (q (w 0xd9412a85631bc9 0x80c0fe8c010386 0x1b445ac42558402 0x95426eca4d0eda) (w 0x23c413188dd09e6 0x139c41a8331019a 0x80410181fd1802 0x95612888ef10c6)) (q (w 0x37945128b1505e5 0x6f40e183650f9e 0x95401283e10342 0x139c41a825111de) (w 0xe4c1c8838d10c6 0x300444d88970a5a 0x23c4100820303fa 0x336064825d019a)))) (q (q (q (w 0x7f6396809d0fbd 0x38e497814701c5 0x19602d80650301 0x2152100c1d11025) (w 0x221a0cdc19b067a 0x35c428d42039262 0xbce27387fe84ab 0x38e47480e310dd)) (q (w 0x1960d080650db1 0xe5c28e86ff0951 0x294c38d8d36867b 0xe360e280c486cb) (w 0xf0a1b2c44b06c9 0x20a1c8c2510eb2 0x3341ca43938a0a 0x12a60668522872b))) (q (q (w 0x2c02271c0cd1275 0x33400b44f7819a 0x4e0668012802f 0x2a6a006c0cd0019) (w 0x3345a644fb819a 0x140e066892089ff 0x2a8223dc0cd08f5 0x3344a54505819a)) (q (w 0x142606687bc8a0f 0x1e72285c0cd1299 0x33456e450f819a 0x144e0668bf88a23) (w 0x358228ac0cd1505 0x3340774517819a 0x148e0668c5081df 0x36ba073c0cd01cd)))))) (q (q (q (q (q (w 0x3342284525819a 0x83e066820e88a3 0x9ea070c0cd01c1 0x334111427b819a) (w 0xb9606682e48447 0xad2000c0cd0001 0x33435342b5819a 0x33606682b68a4f)) (q (w 0x284415bc4ff16ed 0x14ae12888a08a53 0x12261b6836b0911 0x14e1b6836b00a5) (w 0x122427281110fcd 0x1f9a088c36d06d6 0x22c2296c8710366 0xdac547852f89ce))) (q (q (w 0x2b5a29bc8a106de 0x10ec0df805309e6 0xc2417280010bc2 0x11c41a983071162) (w 0x3241b3857305fa 0x34aa1a9c2631126 0x30bc3f3436789e6 0x6cc0e1847513ca)) (q (w 0x34ac447823b1076 0x13cc3018737070a 0x224c1b6836f06d6 0x324438833104c6) (w 0x94445084e71162 0x22b4445825d10ae 0x180c45641c386a6 0x70c5bb888f06a6)))) (q (q (q (w 0xdac27987368387 0x224c458836d06de 0x90412888a104c6 0x215c12888a11076) (w 0x2664029423b84ba 0x1fcc14883570d8e 0x215c198823b042a 0x22c4064887104ba)) (q (w 0x8ee12882631126 0x14c2798999061d 0x224c458823b0876 0x139c0e184b504c6) (w 0x8ee300889c8387 0xc2442b81cf16b1 0x1b4411d88ad04ba 0x139c45880530e1a))) (q (q (w 0x98c44980c910e2 0x14b40aa41c38386 0x120c36241cf8fce 0x4a187c06b0477) (w 0xc3c05789e50496 0xc3e10a8adb05fa 0x2bc4f2824b19bd 0x1dfa1a9c605113a)) (q (w 0x6be3f38155035e 0x85418783530475 0x223c302889d00d6 0x17142d0852e8477) (w 0x1abc3a1827f000a 0x9042c9873b0ede 0xde41bd836f06d6 0xa6c12e885706fa))))) (q (q (q (q (w 0x70c45280c910e2 0x181411d883b0a56 0x222c4478603115a 0x20405681ce800b) (w 0x224c064836d06d6 0x222c12e885704c6 0x4cc0cf87e6839f 0x1ce438584e50912)) (q (w 0x9043628593039e 0xdac12888a1080a 0x97442b836d06de 0x1ac00282631126) (w 0xcbc1f841cf9116 0xf440d0870b0f8a 0x324438819d0222 0x98c449825d10ae))) (q (q (w 0x14dc45241119116 0x1c244a782510386 0x215c08887e70912 0x20ec131889304ba) (w 0x9442024111839e 0x1b1405781108477 0x1ac0e7883b0476 0x2272088c0051116)) (q (w 0x222c0e7c6010a0e 0xc3e08888ad000a 0x204056809d035d 0x21c41b6836b061e) (w 0x215c13188930192 0x5520d7c88b04ba 0x21c41b6836b0366 0x215c13188930192)))) (q (q (q (w 0x8bc53c430f84ba 0x2dc05986c505be 0x222c040830f0fce 0x22b40e781af000a) (w 0x1644580050222 0x122438486ef123d 0x98c449836b06d2 0x2294002825d10ae)) (q (w 0x4cc0cf41118386 0x247c37689d109ca 0x224c1b6836b06d2 0x70c452800504c6) (w 0x14ba088c1110fce 0x2744131889300a6 0x44404084270dda 0x161b58369000a))) (q (q (w 0x14e5bb85031351 0x44604781450321 0x2046b381c70339 0x87c2a38cbc828b) (w 0xf6c38486ef129e 0x139c5538888835f 0x21fc3f28147035e 0x202a0d7c3db0482)) (q (w 0x6fa0e1c3ef09d6 0x13cc0a4849109a6 0x13c0a281c30efa 0x107c0e4860502ca) (w 0x70a027c87f04fa 0x13c16a4145859a 0x107c18b84e71112 0x6bc1ed82410b0e))))))))) (q (q (q (q (q (q (q (q (w 0x90416a8a68809f 0x63a0d7c41f0b0e 0x24dc0c841c3885e 0x4960928868839f) (w 0x2ea204fc09f033d 0x289450b421f88ae 0x6425f42d5838e 0xd4e4a3838a861f)) (q (w 0x4400582cd1875 0x6d43e3435782a2 0xfbc27589a486d3 0x35240c7436b859a) (w 0x175a1b6c0050326 0x3804467436f8562 0x1bcc11f851c86f3 0xdee25e851c847f))) (q (q (w 0x1c4c27383231229 0x130c441437d8d0e 0x4b60968474870b 0x66409683091c15) (w 0x6f425d86f8825b 0x53444187d512a2 0x54418489130192 0x98c09680fb02be)) (q (w 0x383c28c412d8016 0x71c68c415f92a2 0x13cc4c88b58837b 0x263421484ae8717) (w 0x10a60d08a24884f 0x258a244c23b0fd9 0xb340d089690f5a 0x4b413188e3144a)))) (q (q (q (w 0x242225dc0c91106 0x1ae43b38251066e 0xfc436386c90e16 0x12ec3ea81b506d2) (w 0x139c23989150662 0x4b43d980c91106 0x122411d826311c6 0xda63d6815e866f)) (q (w 0xcdc1ab8473073d 0x1b444b4835c8913 0x1fb41bd871f08e6 0x71c60c848911a6) (w 0xcdc09687b30342 0xcde51280c91106 0xda40af82b30909 0x1c2c4c687d511c6))) (q (q (w 0x220c0a681b507e2 0xc5c09687b30192 0x49413183370faa 0x220c1988124825b) (w 0x141c70541258192 0x93c4d7802507ca 0x1b1c34381910102 0x6cc16f800b06b2)) (q (w 0x4b43fc80c91106 0x57e0d98d8e829b 0x139c092c1251229 0xc720a6c309029a) (w 0x1c7c23f86610ae2 0x13cc19185691556 0x21a42738915024a 0x238c06f860904ba))))) (q (q (q (q (w 0x32444181b304c6 0x11d425a812d0ff2 0x24540928366836b 0x238c0da891309ce) (w 0x32444181b304c6 0x5e2092c12d0ff2 0x49446987ad06fa 0x220c0d9814d0f66)) (q (w 0x1fe413188e30192 0x1432b4125825a 0x5e60028658829b 0x1b7a0dac0051361) (w 0x1434b42b3800a 0xd9e002864c866f 0xbaa1b4c0050ca1 0x143a742eb800a))) (q (q (w 0x506002814086fb 0x2f1a1f2c005169d 0x1462b447f800a 0x12ee00285308913) (w 0x342a0f7c00503dd 0x141f044bf800a 0x130e0028d4287c3 0x20c209fc005027d)) (q (w 0x146a644e5800a 0x75600281d48a57 0xbb21fec00507f9 0x1406142ed800a) (w 0x30e0578748800b 0x4ea18bc31702c9 0x3240a2413b8316 0x7fe0ff83ac828b)))) (q (q (q (w 0x219a025c04b062d 0x2154434886f0792 0x1e341748880862f 0x32444442e98fee) (w 0x2c121d6c7ff0366 0x28da1e4c759081e 0x84c23580091642 0x552207c2511866)) (q (w 0xed41d0415588c6 0x1bac41643a188c6 0x22c5f4452d877a 0x9443ca8c89077a) (w 0xe821b5c8c706d6 0xdac3ff809704a2 0x23a40e080950fb6 0x118c1da80250f72))) (q (q (w 0x21bc20784b509a6 0x222412e84b10966 0x25603588c70192 0x181448389d3107d) (w 0x2562e0809511b2 0x2ac21b5ca370049 0x173425a842b0876 0x20d41618273095e)) (q (w 0xc1c1de897108d6 0x98c17e82f70612 0x9ec46380c91112 0xe5c459806b05ce) (w 0x11ac257427b8066 0xcc13d82f70c36 0xa02019c251012a 0x2f2a04ac2990116)))))) (q (q (q (q (q (w 0x16bc09b85d300a2 0xac431680ef049a 0x12c416784a880a3 0x185c1e1860511b2) (w 0x241c2e985cf0c36 0xbc45980510eb2 0xac414482f51716 0x14617e8307106a)) (q (w 0x11bc16785cb0bad 0x1442da84ff095e 0x246c30288d91166 0x14615889070c02) (w 0x173c4d2861b08e9 0xac4028805f0496 0x23640198307106a 0x241c300891b0c0a))) (q (q (w 0x241c300891b05fa 0x58c0a9819a8067 0x17e11d839e80a3 0x3be146823101cd) (w 0x18fa09bc3dd0489 0x220208dc3350236 0x6cc3f1416394da 0x6cc444424590aa)) (q (w 0x16846b5424b8ffe 0x13cc4ca895c849b 0x65e163819684f7 0x1092140c9e30049) (w 0x2152144c51f0572 0x19d2158c879028e 0xa6c01242f586d2 0xabc156872c86d3)))) (q (q (q (w 0xabe01c8406855b 0xbda1dac26318b9 0xf760178b2108d6 0x34e06d841501a5) (w 0x36e0d083dd0339 0x614118826f0019 0xe9c1ea43dd81ba 0x1e403b8395001a)) (q (w 0x2e7406a43a7801e 0x32439681a10072 0x36c06482a301b6 0x36c06482a287ab) (w 0x4c408583a6880f 0x101c3968039055e 0x36c06481a107aa 0xe9e06d80c90db2))) (q (q (w 0x131c16382fb0019 0x1e40d0803901ba 0x1cb436c800f09c6 0xb1e06480db074e) (w 0x24134816f07b9 0x28406e81a70016 0x1b6403c81a101aa 0x98c1c982c70e5a)) (q (w 0x68401c80d50146 0x1b6400784e300f2 0x36c1d380c90e5a 0x28606d80c90546) (w 0x36c0d3c0c90e59 0x9a401c82a284d3 0x149201cc0db0192 0x9a6146828f0462))))) (q (q (q (q (w 0xf14274825d00fd 0x9bc20a84af0012 0x34c1578231001a 0x42c5ce82d7072a) (w 0x1b6415180390262 0x32439680a1001e 0xe541c980db0342 0x4c4085845105ae)) (q (w 0x1b6415180390342 0x3c06480db0e5a 0x8c400641318142 0xc4069826f05de) (w 0x4c427180390342 0x36c007872d0546 0x18041e3400d8192 0xa8c09884d30063))) (q (q (w 0x96a146c0c901b6 0x156c29083cf07b6 0x7e4040802f0b0a 0x16841dd834f01a6) (w 0x9440c082c50212 0xe421d81a102de 0x105426983cb0db2 0x148c1c284510ed2)) (q (w 0x241d6872d099a 0x140c273828d0ee6 0x138c006800b0142 0x36c151800f0262) (w 0x3612e82630192 0x3412e826300fd 0x4c428184e3082a 0x36c05082a30db2)))) (q (q (q (w 0x3240d08009001e 0x302c2aa847c801b 0x12bc269839f0966 0x133c0dd81a1014e) (w 0x3240b680fb01f2 0x6bc440402f84c6 0x684017819c8073 0x10d2017c1a10332)) (q (w 0x2640ce407f88a2 0x3240d081bb005e 0x135a04cc2d5005f 0x2c8c064800d0852) (w 0xbe01780990342 0x27441ce8c5d09bd 0x26621083db0dda 0x264050c2510589))) (q (q (w 0x96c122843b0c6a 0xbc1cb876904c6 0x149a04cc4630192 0x4a069c35501f6) (w 0xc6406dc34d0696 0x10841ed86ed13a2 0x1f7c0368251058a 0xc1404c824b01a6)) (q (w 0x10ec0d084630956 0x98c12d872d0db2 0x341b883970ed2 0x266064802f0546) (w 0x168458b860b0c75 0xf1c1258331070a 0x272c3b3874309ce 0x91421d84210dda))))))) (q (q (q (q (q (q (w 0xe5c3b4826304b6 0xdc439684cd0a46 0xa8c04c84af09a6 0x324050802f0192) (w 0x42c1004099805e 0x85415a8c7681a7 0x51c35e8025023e 0xf6c2d0866318ba)) (q (w 0x94423382c50fbe 0x118c12d872d001a 0x18043b980c90496 0xf1c1258331070a) (w 0x139c06482a309a6 0x133439685230966 0x91413180c90546 0x32401780990ed2))) (q (q (w 0x148c16784ac81f3 0x4c6064872d061e 0x1fe462e866319b9 0x139c12583310366) (w 0x4c43b4826304b6 0x3e42568463048a 0x264064802f061e 0x104463781808133)) (q (w 0xd5410880cb072a 0x1722065c1070342 0xe5c12882c507be 0x1da412d82450876) (w 0x32404c87e504c6 0x3ec25980f9805e 0x138c28184150302 0xa8c0d081070196)))) (q (q (q (w 0x324187872d0db2 0x24a405040cb805e 0xa4415a802517e6 0x424094805d0452) (w 0xa8c0d08169078a 0x1b43b4825b048a 0x2ea050c72d0db2 0x3ee330831f0482)) (q (w 0x11ec16287d10e1a 0x284194824f16f6 0x98c15882450876 0x1f7c04c85230fca) (w 0x1344396800d0196 0xc3c15184d30a06 0x1bca098c0c9005e 0xca4162842101f6))) (q (q (w 0x96c12280a104a2 0xecc3f282b10ed2 0x13442818131072e 0xc3c13182a30876) (w 0xbc06587df0132 0x3e425880c9001a 0xbc06482a308f2 0xa8c23c84508133)) (q (w 0x264017872d061e 0xd6c1c840998192 0x92065c2cf0143 0xc43b940f98152) (w 0xa8a018c0c9005e 0x4c606480fb8612 0x20a018c031005e 0xe54206805380a6))))) (q (q (q (q (w 0xc4501801904c6 0x7e6268821082df 0x1af4108c4730049 0xfe41ed841d0b3e) (w 0x4cc0088251058a 0xca4122876904b6 0x1e40c08189108a 0x6840fc839502de)) (q (w 0x26401782630192 0x41c0188a030032 0x1b6401780c90e5a 0x114a008c02f0192) (w 0x92083c03116ee 0x4a0b7c6bd057a 0x36401d826f05de 0x6040b4805d01aa))) (q (q (w 0x1b413180990342 0x1b6400680110fbe 0x41c064802f0e5a 0xec11880dc8303) (w 0x9dc20b80d881bb 0x37406d80130776 0x68425883a5072a 0xc424d81270132)) (q (w 0x3400887df00da 0x42c08481070e5a 0xbc06486d90302 0xe541398d8a81bb) (w 0x36401d803d0026 0x3741e2805d01aa 0x41c0c081090216 0x1b6439687df00da)))) (q (q (q (w 0x3240d0849b024e 0x2640178263001a 0x174136403d8022 0x1b640d083c50312) (w 0x144402940dd8e5a 0x1344018809901ba 0x1f7c036830f04c6 0x1cb436c800d0022)) (q (w 0x14e064802f007a 0xb142cf82910e69 0x20c128841d006e 0x26c02e8769004a) (w 0x26404081fd00c2 0xe54131825b048a 0x1b418784cd09a2 0x1b6400680110fbe))) (q (q (w 0x324017803d0e5a 0x167c0b785ba806f 0xb14099841d07b6 0x20c128820100ca) (w 0x1cb436c806d04b6 0x9bc06d80c90ed2 0x35406c803b0252 0x14c194803704c2)) (q (w 0xc3c3ef839500da 0x134436c872d048a 0x684008803d099a 0xbc131800d0192) (w 0xa8c018853f0132 0x3612e80c9005e 0x46258850b0965 0xc8a017c1411701)))))) (q (q (q (q (q (w 0x363c00f4031847a 0x123c69d40378316 0x1dc2f08b0908e2 0xf613580248077) (w 0x14e4708da50949 0x17643c8b8f10e9 0x18614282a90505 0x19610a811f04d1)) (q (w 0x19438a80810349 0x9f409d80bb04a2 0x139c0c586d90336 0x11343e94077883e) (w 0x267c0d283630006 0x1a3435586891492 0x9440c586d903ae 0x1b1c0e980250a7e))) (q (q (w 0x9404b81d70d0e 0x62c36c841f00ee 0x2045c983148007 0x266040806480ef) (w 0x85c63b848318d9 0x219c0bf877b057a 0x1bac10a801f04a2 0x2e4a06ac18b028e)) (q (w 0x219c3bd817b0102 0x8542798251031a 0x1dc0bd40d990de 0x1de20f890d0812) (w 0x254c1d08b1f0a59 0x59404c841f0316 0x2ec12880770c06 0x139c06a80d9042a)))) (q (q (q (w 0xfa4271407784fa 0xf6c0bf84910ef6 0x20c194825110ce 0x23f42798d2b07a6) (w 0x51c375885910da 0x25c20f81330562 0x3666b7886681ab 0x22044868da51145)) (q (w 0x9441ba80d90692 0x3540c8868913a2 0x1dc012809709ce 0xc20f853f0316) (w 0x5dc30183c68007 0xe0c58003001a 0xb7c1118c7703d5 0x85400e89af023e))) (q (q (w 0xc7407481c2803b 0x4dc00e83e506ce 0x6d425f86d303ca 0x1ae43b7898d156e) (w 0x23841ac86c70d9e 0x236c40c853f04a2 0x217c19888e7112a 0x7647484fd09f2)) (q (w 0x28c4013813f063d 0x1a1c49e86b9046a 0x6d46d08b650d8e 0xa4c59b871f156e) (w 0x23841208a33052a 0x74012809704a2 0xcc469584f909fa 0x206420f84e711d2))))) (q (q (q (q (w 0x21e4473885f11b6 0xe0c5800304b6 0x760a383310e29 0x9e21884570171) (w 0x231446381831a55 0x21d403bc8c70662 0x2e6273800310b6 0x356057821d13c9)) (q (w 0x201a06cc0cf100e 0x36e22b821f1392 0x1dec080871f0645 0x12d406c802501b6) (w 0x21545bb83a9045e 0x139c05c825110de 0x3540f640d991fa 0x12ca06ac0cf0182))) (q (q (w 0x10dc1eb808102aa 0x2a9206dc3a91352 0x2e406d850f059e 0x57c4d640dd81b2) (w 0x4046c788888203 0x139c06c80dd02ca 0xdc4060802681b3 0x2e40c580d906ee)) (q (w 0xea411780d48173 0x22dc1288e030183 0x28cc10f83e681ab 0x10dc0d880811036) (w 0x4d43c340d9804a 0x36421d84570a3a 0x2ddc1d4822f096a 0x380c01288790316)))) (q (q (q (w 0x238406a80250482 0x139c474833104a2 0x21e442f8003116e 0x2e60d980038172) (w 0x2e406ac603110d 0xe001800d02ee 0x73a05cc081153d 0x48a06cc1470132)) (q (w 0x26c0f640dd84a2 0x26bc03281590792 0x24241a48025042a 0x14fc70580dd04a2) (w 0x49447188691182 0x56204dc00303b2 0x9410a89af0846 0x21b422080dd808a))) (q (q (w 0x264012410190b6 0x14fc1ed83491052 0x1940124099828e 0x264128890c820f) (w 0x31da084c8c50882 0xf240f5864b04e6 0x8ac16f83ed0a12 0x26bc487832902b2)) (q (w 0x85400e8715023e 0x11040228099004a 0x59412889c5028e 0x180c0b280830c06) (w 0xec208fc1010212 0x48e36383590662 0x3a4169814d0d69 0xa6c0468ae903de)))))))) (q (q (q (q (q (q (w 0x94445f8065004a 0x257449780810042 0x204409186870d72 0x4060808109023e) (w 0x40447382b901b9 0x4204dc09b0006 0x30401281e30102 0xea436183611212)) (q (w 0x14fc4348e0b16ee 0x1dec05188068023 0x10ec22584370362 0xd840608025008a) (w 0x2ddc1d4822f0d86 0x246a06ec86d11fa 0xaac06c410189ce 0x2a6054806481b3))) (q (q (w 0x9206cc0d90f26 0x1a1c36380d90e7a 0x11242b6813881b3 0xcac17686550213) (w 0x2344bd8367065a 0x128425281190536 0x1940b280251b26 0x257c04080210a0e)) (q (w 0x23dc41780d90406 0x26c00880dd028e 0x86128818b0006 0x36c012843b0089) (w 0x8430181650182 0x62c00880dd04a2 0x206a008c09b0006 0x6c421b87870146)))) (q (q (q (w 0x94022843b0896 0x8bc36183610182 0x238c7018b770752 0xc0c5801111ce) (w 0x2d406140118136 0x2ec1a489f28043 0x21d442a88790a7e 0x20428340458022)) (q (w 0x77c1b0888103c6 0x592032c0bb0a7e 0x215443c80650c06 0x1140018011110e) (w 0x5dc06a81b30007 0x146a001c003001a 0xff2008c43d09fa 0x10ec05c4045800a))) (q (q (w 0x27940338a3680cb 0xe131800280cf 0x26e27a832f0f35 0x9a2051c4db0049) (w 0x2d61098c3305b2 0xc08084e71169 0x30e06780248173 0x34fa067c6c716b1)) (q (w 0x62c00340d58006 0x36648088de800f 0xc06a80070c02 0xc4ad82510172) (w 0x14cc31d400784c6 0x29441ca40b98a6a 0x1c0e440d589c6 0xc4ad40078006))))) (q (q (q (q (w 0x1d6a001c007001a 0x1e46387950dd6 0x1dac54980cd1441 0x36e2b9815d023a) (w 0x37660d819b1375 0x40646380970a59 0x18a000c7790001 0x6243648c1b0336)) (q (w 0x18e17782f1057e 0x18c0908b1d01b9 0xa4420d84f703b6 0xe3c564859f1526) (w 0x15cc273825112ee 0xb92031c001096a 0x18c18680dd8626 0x3dc00084b5000e))) (q (q (w 0x600184e70316 0x263452b826704a9 0x1b1c36786871396 0xa44066835d004a) (w 0x572031c18b04ca 0x15cc57180630866 0xc000843b09ce 0x216c0bf886680c7)) (q (w 0xa445ad877b10be 0xe5438f846d0da2 0x12d45948007127e 0x421d863300c6) (w 0xc128811709ce 0x65c17e82e48003 0x1e000800301ee 0x299a031c2c30295)))) (q (q (q (w 0xc42066cc1b0336 0x61c0998a9d006e 0x9e40128375019a 0x25fc6028da305c6) (w 0x12d40b284e700c6 0x132c24784d50926 0x10ec291845b08e2 0x45c1288001000e)) (q (w 0x14fc001818b0ae6 0x9ec00e82fe8003 0x18e1fa885a800f 0x74012834900e5) (w 0x1ce29f88c1122a 0x941f08251117d 0x110445c88c7003a 0x46615c806300e6))) (q (q (w 0xd846b684810049 0x78443382a10b36 0x4441648b650676 0x1abc22a876f06b2) (w 0x1c7c38981e50da2 0x181c28d871d0d4a 0x21a4279801f0dae 0x2184402886f10b6)) (q (w 0x14fc00186090316 0x264003890e8223 0xda44fb400784a2 0x1c463401d803a) (w 0x1e0888073003a 0xee41e08b170099 0x63a00ec6e9066e 0x128404981b5027e)))))) (q (q (q (q (w 0x7436b823f0972 0x24fc28d801109f2 0x1a1c4e58a0f131a 0x1b1c36686cf0da2) (w 0x23a4471833106b2 0x217c40c88db116e 0x14fc3048119000e 0x6001800109ce)) (q (w 0x1e28d89830bf9 0x144a00ec30704bd 0x5f2026c26b0bc2 0x2ed45d984b3005a) (w 0x43403c8463030e 0x12d426984ff172e 0x5ec099839f0922 0x1340128dc7034a))) (q (q (w 0xbf4433841907b6 0x10ec221877b04a2 0x21bc279885b10b2 0x139c17082e70106) (w 0xe6c017402d8316 0x371c51489350322 0x216c40288610316 0xaf4026402f88aa)) (q (w 0x219c0bf877b0a46 0xbc012825105fa 0x1c4c36889cb16ca 0xb9c016851b0e3e) (w 0x219442c818b05c2 0x139c43784f310b6 0x2e3c2a383cc805b 0xcc01284590202)))) (w 0x94448388c7121e 0x1e041b7402f89ce 0x39c26b1bca 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,571994192207938036049151000607),(1,136352328269855),(2,2028461336663004930983957629059078),(3,39881586497194620857861116598113755168),(6,1761313),(8,1585335793613381664),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(14,136901681315898),(15,58034269075629479643529248),(16,8855369496720516964464),(17,13892640801),(18,1425454),(19,1085481322737418398),(20,1085463729074856075),(21,7637740264971633303691),(22,338961285112121743163747268309582459699231),(23,40047658867033554226307940622742585375),(24,4612095894376352800800),(25,1135039612684984444),(26,614083851644317516068469981319),(27,7084112724291506929695),(28,579413972580693492851651600431),(29,616566985868020713807557140625),(30,1121528812326428718),(31,118207701655686),(32,75263565262766356581957767),(34,37272216853250766216781952552283343681005744635910),(35,1585317101915709472),(36,4169360520860974448654),(37,76170813119897921514856480),(38,5050916742488944647762671949963409),(39,569510450458629531428922548271),(40,9298023791699646570557),(41,623992510003536959886460190751),(46,5801308950768269715189291750260767),(47,15436800147),(48,747788327911460495553596801038),(49,1080977172749492282),(50,7711383085937965916186),(51,70730683757550851216162958),(52,936862535705043083),(53,16711803015),(55,126455783997583),(56,1080969475833340048),(57,616566985167107493250674589712),(58,72845898136035275971076235),(59,623996741244355966103909261344),(61,226503757791264),(62,8634058125027579117706),(63,7822351843439410290830),(65,121510666363086),(66,132503030833198),(74,11142189240628413808657),(77,3357640723525651480605),(79,87421510361223),(80,1121522765348356274),(81,8634112168222302085166),(84,127007485976721),(90,11745214599),(92,208915598712892),(93,15502671918),(94,3394556734617197617166),(96,70730683825120790692970671),(97,1053956124741525550),(98,788217906391654539),(99,106692315775975040398090319),(100,193),(101,1121522765482598578),(102,343046002966307485349369709621160014520352),(103,1855551770315939872),(105,66498779098929819039178891),(106,7933054828629255012505),(108,569518309140674933805373939744),(109,616566985868164851538708660368),(110,9187564043223227007129),(112,98967590600871),(113,5111707018196975146580953457221654),(115,810744151738220686),(119,810744151738204302),(121,104581233684353502224728123),(122,136904701403248),(123,1121528813870252205),(124,113809185431598),(125,136902083854369),(126,3689749680743579713554),(129,747788327911663241658797187162),(130,1558330689396105298),(131,15503310894),(132,34155401359868757146935328),(139,136905372786883),(141,114859537981668596111482906),(144,623997044324473749823011897524),(146,131951261253658),(149,37782289503680687361048602),(150,131952066846832),(151,113810125045899),(152,16711401505),(154,1589806405744066577),(157,981886983817388059),(158,9150566931048664883227),(159,14351832620417824284678),(160,14942272545964605792262),(162,87421711687744),(164,3394556734618204373009),(165,1121523315171246252),(167,113811198836895),(173,15436136569),(175,4612095893826596986911),(176,8080538682834816122944),(177,8633941019883402027051),(178,14362820694),(179,309519165333322333386386317326),(180,4462669911486872350414054800654482),(181,9150666051473898553478),(184,5111746641952664380945538895798319),(185,1058442131310518414),(187,14362001441),(188,1841990940500246534),(193,1135026966689980494),(198,414374598507970577),(205,1135012671697158205),(209,8486484144393913065499),(211,10604380193),(212,1585329197147611168),(213,1558295503815794717),(214,27808651527886044909617183),(215,475416127140564098874016751663),(216,7674777888649368551563),(218,1747451636638908488),(219,13577366650333239451665),(220,1080977173152145472),(221,105563586428961),(222,788217356501598353),(223,105563317993505),(225,2398346963154150572054),(228,136354878455872),(230,963872582959571002),(234,1837523629521952844),(236,8855419042361449373723),(241,264949999373044711506191835150),(243,873790146729820294),(244,4169360520860639027232),(245,873796743799586950),(246,124804368777350),(248,11142342363015744405542),(250,14905419600110310195234),(251,132502896582795),(253,41210814413745933865844880046157168666),(255,66498742295524109997809816),(258,4746653365566915461932288912212102),(262,34156139256653304165687328),(263,8633913994994620162220),(264,15503351854),(269,9150301219222755262584),(272,827020117424760862824603811854),(274,37783211917445566571085856),(275,111225787599529898595065903),(278,4169432583403485921312),(279,127008023109779),(281,27808651518886542639063071),(282,708167596529302768272017711126),(283,8043645193032022056987),(284,16174932169),(285,14430101651),(286,1589839392301080608),(287,130576975418064995740811278),(289,264946674421302465400494309390),(291,13960241230),(292,1035945575932190859),(294,37783101309060160976183328),(295,136355549855878),(296,235),(297,747788326361744865268194467854),(299,136354006147224),(300,13893132430),(302,187),(304,571993285735001815661434486886),(305,219),(306,1121528813870309552),(308,98967791911054),(309,1121528812326477993),(314,5111711971772808855189187672096916),(317,37782289530698984778358798),(320,127558852591662),(323,114363102126219),(324,827016490425869025852934111246),(325,4746653365566915461945483857084550),(337,105563720712225),(339,57491484122092335728539755907505143818),(342,797233352923136033),(344,8043645209524696244251),(345,1837523629186318408),(346,810745251450986635),(347,9187518998432672481474),(348,1080983771161509969),(349,7084337941660231131169),(352,7018308004812538888719964559761467),(358,87421711704209),(359,14430150867),(362,118208171581585),(365,8486466158589753491595),(366,309512515614152190862112849946),(367,1466515),(368,76170813119897923394715680),(371,16711868629),(372,4746559263987459479714847820873754),(373,7707625170669215641738023019315272),(377,10604216350),(378,25993159608410576154345478),(380,37782879876059936313434141),(384,41875550224943698609341980535320600608),(385,4169432585602509176864),(389,9150620974240502358075),(395,41875550224943700084874300167228350496),(397,8855364976076176875535),(401,1585335794418778144),(402,47524322927169550086929464543115559046),(403,126458200014906),(414,60147306544643027249659926),(415,126458199785502),(416,104580127104908851625443387),(417,1945599024791339022),(418,1080969473349263407),(419,1035908187906162775),(420,264949999373134790096815652895),(424,1597526),(425,5111761497232619485844655166455838),(427,927837191421534355),(429,16712114389),(431,106394770266968804477763616),(434,37783101309053011197427729),(437,8633913987295756763182),(438,1002817873374779577945752330262),(439,75264524556531677361725613),(441,27808651527870649867649038),(444,1035945572240769113),(445,1585314902959194137),(446,4427745545031283966004),(447,2974049),(448,41875550185333850289895096000872448016),(449,981890282352754721),(451,927847086824210465),(453,4612095889978306289696),(454,788217356501590155),(458,116561924391106),(462,104576031409769848825667615),(463,126458267287699),(469,105563317084184),(472,13825441870),(473,1035941177416278150),(474,138549069062174),(477,9298023808194401697969),(478,9298212975317508284491),(481,134155586912434),(488,96217939026059),(495,12885663808),(496,309519165923802809473635311648),(497,262473514573395310948597170186),(498,15089702383366206349318),(503,87421711687815),(504,235299850911776),(505,37782916774043986778521632),(507,1053962173263995018),(513,37782916774041237999403034),(514,128657290551443),(517,8634004010904221769771),(519,118209983668359),(521,264946674421302480245042307089),(524,8892168412026620747834),(531,15828274804619790213152),(535,157784281153568),(537,2007267),(546,14295916691),(552,954878033860771985),(556,9298212957725321977899),(558,1116998270368808993),(564,9150310227519171952656),(566,1121528813870227632),(568,1121528813870317781),(571,981902380739747986),(572,14430150809),(575,255045873156951779398740230154),(577,1360019),(578,1558295504352665629),(579,6369256037378551627566080588136495),(580,264949998413818529871066161186),(581,7464521003396424265348751452274735),(586,31905285437549639969314025406152704140),(587,124829560836968210466332689),(588,1116998271174115361),(593,932341891634405515),(594,3394610784961363705887),(595,113811265740846),(605,33853944816845430664527916),(609,14942074387581001416719),(612,7637740263871517638790),(615,105563586494497),(619,7084207329024163233825),(620,119311374590104),(622,309519165923766780676683554848),(626,1837523629521862681),(627,253),(629,87421711687819),(637,623997044324487271618218393794),(639,1121515618656944322),(642,118211392684167),(643,127008023109774),(646,138553297944732),(647,1085484072456282306),(650,1040449725315408011),(651,1085466478256726161),(655,100954161428869262558674958),(657,1085484072456175761),(660,9187564043225576104130),(661,297135835857889432578000748568),(696,540496282352246802),(737,72541415948638605697663088),(740,264946977058590268120166260767),(747,75264524556531677361733805),(793,117112015798416),(813,15089887040847405711394),(816,3547451),(833,3514653),(835,3383583),(839,932333094467510411),(840,8634058098081557733406),(848,14508844018487257410519054),(853,3481903),(860,3383611),(872,3547457),(876,105563720744993),(885,9298140900131283918875),(887,3481935),(894,981890282352779328),(896,114363102224523),(901,3514715),(908,1855545174051389472),(912,711649014735487006),(913,1035908187906162790),(918,105563720646689),(926,1441214007527989280),(931,128658297241706),(932,1080944184179867760),(939,1053922586415644778),(944,96768432914478),(945,113810125045895),(947,3416445),(952,96768164479022),(953,1035933478015516705),(1006,87421443252270),(1007,7084261373319203307553),(1008,9298244509318241714379),(1012,1053959970750283865),(1014,131956832125040),(1024,932332544577454225),(1027,837749804301860922),(1029,864771402066083904),(1035,126458199769116),(1037,981864992377716826),(1044,24181431311140196295327758),(1062,963872585039945786),(1105,4612231004564197171232),(1124,12765561280206010277919),(1128,27808651527885493341773846),(1150,136353804664890),(1166,190769629986848),(1169,113813011112078),(1170,1292601816894627872),(1171,1117019161626460249),(1172,264946674421302480245042307086),(1175,10551947470165694996502),(1178,238048629882912),(1180,1117012018828288152),(1182,3383599),(1193,37782289463144990367801358),(1197,16644882646),(1201,37782289566731082144284704),(1202,11142315338119512449038),(1207,11584848044703789326362),(1211,9298244509318241714380),(1213,19647258443765338347929626),(1214,4611978784842115792927),(1219,932341340871843994),(1222,3514721),(1228,3383643),(1230,2842939),(1231,3416379),(1232,1292566082363932698),(1233,3394561233270834855965),(1234,1134987379708313724),(1238,138555109851260),(1239,15503605935),(1241,136353804435486),(1245,3394597262067920928800),(1247,7084265876919165763648),(1248,106662426919046),(1249,96217939001483),(1250,1761475),(1251,113811198828698),(1253,3383631),(1256,3416411),(1260,24181431293125797785845777),(1262,15237983500606471004174),(1272,15503745190),(1273,12885770304),(1275,37782289530702285125320736),(1276,118207299010694),(1278,14020088505352482938909),(1284,1855545173246074912),(1285,1085481873164558512),(1287,3481969),(1289,131955691233424),(1294,34156139382775536758947882),(1295,87421711761561),(1298,87971601817747),(1304,11142315338119445266446),(1305,19647258394225192691040270),(1311,113810192195719),(1317,1080943079768596527),(1318,14020088508102268911676),(1319,12885639232),(1324,114363102093451),(1329,936862535503896711),(1331,616566985867709920896671514656),(1332,12885917760),(1340,126455783997574),(1343,1657386792527913033),(1359,3246987262537337356302),(1363,1558314196654440474),(1374,4612172457769041354777),(1387,190771442090016),(1393,1121530463808970968),(1397,114363102478351),(1406,11806425149670160719904),(1407,981886983818403975),(1409,113810192195729),(1418,87971601719431),(1422,544757697290793403921059741836),(1428,9298244509318174679241),(1435,238048629981216),(1436,194068164870176),(1437,941302904017879072),(1441,4612172451171568713757),(1448,26599578125296231761788953),(1452,1441220604597854240),(1453,11806479192865622065184),(1455,100953275899650754803785802),(1457,616566985867709920896671506464),(1461,4612208486566060326944),(1462,37781330205425513064038426),(1463,118761685901447),(1467,127008090284239),(1471,1441187618846318624),(1476,37782289530702285125312529),(1479,86441553765684210439553055),(1489,94905289007702009469853725),(1496,8633913992245169840270),(1498,1035946125889749126),(1500,309519165923712737481087778833),(1501,7158124910807975280774),(1502,118211795869831),(1508,37783101309035418944249882),(1510,8855432564711244300430),(1517,1121528813870399654),(1520,981883686357368922),(1527,1585335794216992797),(1529,7600923336362504347663),(1534,96218006151303),(1537,7084337941660231131200),(1539,72844938756707060769087634),(1545,6862977020473640075402),(1546,96217939001479),(1548,131955220938833),(1549,138553096110173),(1562,968361340858146959),(1572,1585329197416046624),(1575,12765628834750780792858),(1582,1135026963468754974),(1583,8043694749126906568850),(1587,136353804386393),(1590,80273610948694),(1592,1053925882802675799),(1604,1135020365459718225),(1608,1035946125620723795),(1612,37783101309053563033845792),(1616,4746653365566915461945481910894726),(1647,16711966892),(1648,8633760842366491402264),(1652,927840490828922958),(1663,27808651491857247890653210),(1671,13578388967448719728672),(1675,1585386371215269919),(1685,4612231004564197179424),(1689,30226429398166052790698002),(1691,12987070839973459787793),(1692,37782289566727782803955729),(1695,136354878406714),(1703,11585037196439035723823),(1710,96218610016398),(1714,23878683284360327426474001),(1715,7600923328665922953231),(1716,34156139315207796238442528),(1720,1135026962529230864),(1721,96723363809133160428855328),(1728,37782289526198685497942033),(1734,264946673867810079443064709137),(1735,4612095893826194112543),(1741,136354878177310),(1744,539769061058762446553242501160),(1746,1135035763588415581),(1757,9150639005135377129515),(1759,6369300612288459218998474782474287),(1761,8855491099955487432747),(1766,136353804828750),(1783,66497856833785376934101131),(1785,1135024764043100249),(1790,126458468679770),(1791,138553901891708),(1793,136354073329754),(1800,136354878570574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cc15e89c50099 0x254a026c2fd02ca 0x6340268025012e 0x33a2039c4f3028e) (w 0x1e6446826b06de 0x6b435f8463084d 0x1e40128241063e 0xcc40a38073117e)) (q (w 0x59412882fd09e6 0x13cc0b282e71676 0xb401783311b1e 0x132016c0030002) (w 0x132017c43b0886 0x1ce44a87870a46 0x1b1c38f8d17092d 0x4ea03ccb5b126a))) (q (q (w 0x368204cc13304ea 0x13041ff86c716fe 0x20a40c686870732 0x2640c889d9153e) (w 0x1e414f82a5021a 0x1cc05f808903b6 0x62c18487a9005e 0xc17e88e910be)) (q (w 0xf9402240738936 0x3a40a1820b05ea 0x24f411a81911462 0x2d644be86c70d0e) (w 0x90459b871f0022 0xe7c0398025012e 0x237c24d808305ce 0xcc445b88db1032)))) (q (q (q (w 0x238442f84e711d2 0xb4001800104a2 0x40c584e705c2 0x14ac1db83b28023) (w 0x3122016c0050962 0x32441ce40459672 0x277438940739332 0x2fe6c78dfe80f3)) (q (w 0x93428d8541018d 0x219c273886f09e6 0x219442d886900c6 0x118c3778b5e80c7) (w 0xb449780e30d1a 0x1cc38981a9096a 0x103c41988fb0936 0x13bc278808f0126))) (q (q (w 0x245422082331052 0xb60a3890f077a 0x1140c5891d0581 0x139c016833109e6) (w 0x23fa016c0630c12 0x18428f854b0692 0x25c34686ab0dde 0x18c0168025171e)) (q (w 0x60c19884dc805b 0x139c45f88c1118e 0x2fa016c063005a 0x18c016816509ce) (w 0x44001800104a2 0x5cc6ae80e6805b 0x18e4928192808b 0x6d453f8b370e99))))) (q (q (q (q (w 0x343c2954073827e 0x18c03c87430226 0xa2402484b51396 0x12624d80930736) (w 0x1ea2031c3310385 0x23c0d480050612 0x10bc1f88191131a 0x13e4024807300c6)) (q (w 0xcc400385a109fa 0x217c30484e711d2 0x236c15c88b711c6 0x94447088df1032) (w 0x440168dfd0006 0x8fa000c2630002 0x26840c840058e3e 0x2ddc2658260800f))) (q (q (w 0x14a2008c2590a7e 0x7cc25d402d822e 0x34dc434404986fa 0x18e42f877b10de) (w 0x1dec039c29d06c9 0x2ddc493407990be 0x14044fe408f896a 0x23c63340938b42)) (q (w 0x68c62788fe811f 0x84c012409791be 0x2c60588024817f 0x92063c27d0595) (w 0x85401240e3851e 0x2ae05580248203 0x92052c0a50049 0x2dc01240af815e)))) (q (q (q (w 0x44613e8a78816f 0x92089cbbb0049 0x304c012411997fa 0x47e6018024823b) (w 0x92091cc070049 0x8140124127938e 0x4de6ae80248253 0x9209cc9c30049)) (q (w 0x9f4037413b83ee 0x39e073802480df 0x92014c0290049 0x26bc012413f930e) (w 0xae01580248287 0x6c20a6c20f0049 0x9f40fd415584fa 0x316062802482b3))) (q (q (w 0x920aecc150049 0xad4012416f871a 0x5ee251802482e7 0x920bec3250049) (w 0xf44012417f8992 0x60e15d80248303 0xd5a0c4cbb10049 0x6f4012418b84fa)) (q (w 0xce01980248323 0x920c9c40f0049 0x9a401240ef81de 0x68e1568024832f) (w 0x9a017c02f0049 0x84012402784fa 0x11602280248043 0x92026c04d0049)))))) (q (q (q (q (q (w 0x53c012406780ce 0x3060608024829f 0x92054c0a90049 0x340bb4025816a) (w 0x5de56b8c4e816b 0x3520d2c1830225 0x28940dd41a988f2 0x33e35c80ce835b)) (q (w 0x1c8a0d8c4bb05d5 0x6ce0e28119144a 0x6d60dd87dd099d 0x6f643481e910b5) (w 0x2d8a0e1c0c906a5 0x6b40c141cf89e6 0x122a052c0a50342 0x60e441877d0896))) (q (q (w 0x20c8c1570321 0xed464c41ad8192 0x2dc0c4812683a7 0x77e1d1839483af) (w 0x175a0b7c16f0365 0x135423841b3810a 0x3d421d850f06be 0x79c5ed40f58b82)) (q (w 0x1c407741e183da 0x5fc05f84a7023a 0x67406481c702a2 0x1ff2077c127016e) (w 0x28e06480030146 0x93a077c18101dd 0x26ca08ec2510186 0x47412882630182)))) (q (q (q (w 0x41a0e3c0c90006 0x71e08e81c7016e 0xa440b983650ef5 0x5360bd814c83cb) (w 0x21a443781e510bd 0x268c3ed41e590ce 0x42c06a41e79836 0x13b40c2818703b6)) (q (w 0x317c02d83eb0466 0x2c7202dc0c907ae 0x118420a830903b6 0x248c21a8bcd1426) (w 0x1e5422581e700b6 0x964064888911d2 0x1df41b2887880b7 0x6dc3c340d59102))) (q (q (w 0xefc153410b91c2 0x8941f98a4d0802 0x51c16e896313ee 0x1d9c507810b09e6) (w 0x1b1c36486cd1332 0x16c06a8b5b0662 0x70c021841f0192 0x2db42c583f280b7)) (q (w 0x24540ec84f305ba 0x16c441890911c6 0x5cc0f281c30192 0x44c0a682910776) (w 0x96427380c9080a 0x944035826305fa 0x139c13182e1038e 0x35620282e080b7))))) (q (q (q (q (w 0x59c00d4173900e 0x204010881b134a 0x35400dc0af01f2 0x98c0e1825102e6) (w 0x139c02d80f9015e 0x772010c1c700d6 0x674077802b0612 0x32411d819f02fe)) (q (w 0x49a02dc06b016e 0x94402d81290492 0x71c010806b04c6 0xadc1c480108043) (w 0x21bc00f885e8023 0x41c010401f8192 0x70c108801a80b7 0x1ac00f805b01f2))) (q (q (w 0x94413180c102ca 0x6e01081c709ce 0x77408683bb030d 0x3445098071179a) (w 0x19c09f870100b2 0x624071877106d6 0x6c05b83090422 0x8408084e704a2)) (q (w 0x11200dc0c9038e 0x1cb415180f905f6 0x84052819c8043 0x6c0d080c90043) (w 0x1660d0814e808b 0x5ec3b0828b00f9 0x98c17e80e70346 0x16439680f9026e)))) (q (q (q (w 0x340648045023a 0x82022c01b0046 0x2a439640218342 0x62409f40598192) (w 0x8402c80a500b7 0x6c0d080450202 0x328403e401b8192 0x11605b805a8043)) (q (w 0x53202dc2510145 0x6c09d8013010a 0x84202811280cf 0x24944d2402184b2) (w 0x3240be88071016 0x1114050407189ce 0x6cc01e801680fb 0x6416f807d0a1e))) (q (q (w 0x84038801785fa 0x94413182fd00ce 0xf600d805b00d6 0x6740c0802b03b9) (w 0x19c05b819f05f6 0x94406182630042 0x8601e80b70192 0x41a015c2110e41)) (q (w 0x944061802b015e 0x75c01080c90006 0xae010810104a2 0xa040cb842d01ed) (w 0x15cc17e8bdb19be 0x6c01081010056 0x1ff4011815a8043 0xc01081a1029e))))))) (q (q (q (q (q (q (w 0x8402c80238192 0x8c1288101008a 0x1f7a011c0210342 0x19c0a78059002e) (w 0x8c035825105fa 0x32400d80210342 0x27c1f78afe802f 0x8616f81108037)) (q (w 0x8e06480031b35 0x94a015c0c902c5 0x298a01ec081014e 0x95c49c803507ee) (w 0x2ef4131816d038a 0x1d8c51f895b16de 0x93c004800b0166 0x772004c2510046))) (q (q (w 0x67422b844f0352 0x4bc056828702a6 0x256c11d89c513f2 0x2601180090192) (w 0x24059850512b5 0x317445140098046 0x1ff413184e70ffe 0x32400187e30fca)) (q (w 0x3600689b28017 0x2e06480030016 0x27e2011c21b143d 0x101428a85070166) (w 0x8c0e28a3e806b 0x36fc4ce80f28047 0x5c24e808f0046 0x180c00580090a7e)))) (q (q (q (w 0x8c59c83228047 0x98c4d68e030662 0x23f4301888709ce 0x324128803502ca) (w 0x6ea011c00b0012 0x91a022c1a11606 0x135c0b589c108ae 0x107c0228a250d1e)) (q (w 0x2c01181a1147e 0xc7a004c0c90012 0xf844834023819e 0x130c14b81f480b3) (w 0x16e23f8a3104fe 0x3a4464899d090d 0x32443c885501d6 0x3c44cf848680cf))) (q (q (w 0x19c0c788d10d12 0x32443c82b110aa 0x29fc1ec80fc80cf 0x1d0c2708aa70a32) (w 0x1ab449e89d1131a 0xccc033805b0d52 0x16842798403066a 0x202c02184e71112)) (q (w 0x21e43028165080a 0x21fc440802b0562 0x2154404887b1106 0x5c004806b0192) (w 0x2872038c25104c6 0xa6c0f885450a92 0x216175851880fb 0x1124223898d0ece))))) (q (q (q (q (w 0x1714181874b0e8a 0xdb407584e0811f 0x50426186871332 0x1c64042409f8122) (w 0x182042c7130eca 0x7d4042893d013e 0x23c2a285670aca 0x13cc18b833b0672)) (q (w 0xa6c273886f0b42 0x219c434886510be 0x1824064880510c2 0xa9a030c0170012) (w 0x89422484471332 0x27dc02181470d8e 0x36944708b5b0662 0x1fa042c90f0eae))) (q (q (w 0x5423c81a907d6 0x13bc23288c880ff 0x112434482b313a2 0x1394087822d031e) (w 0x82432d807f0f72 0x7c402d85a30a8a 0x23ec419804300fa 0xa6c12086a10102)) (q (w 0x282202dcd8d0f2a 0xcac196805b127a 0xa6c37588e912f6 0x236a02dc0170482) (w 0xf841988535044a 0x1ac064830100b6 0x101400b829b0012 0x16c475805880b7)))) (q (q (q (w 0x139c1708405010a 0x1ac00b841f0536 0x98c03880610012 0xcc4011405984a2) (w 0x370c0ec84e7122a 0x98c038806100b2 0xbca011c251002e 0x1f943fc87f707c2)) (q (w 0x8c02cc7e30fe2 0x8e00b82510192 0x440b2803714d1 0x98c43c81e30102) (w 0x32442a88731102 0x14fc00b82510012 0x274403405b8046 0x59403c822f0022))) (q (q (w 0x98c273801f10de 0x24035885910ce 0x7e00b802304a2 0x440aa84b500c9) (w 0xf82030c3a916ee 0x1960a386eb11b6 0x10e421d81150679 0x317c52c8df30f72)) (q (w 0x12340b4818703a2 0x1b40b2846308ee 0x10dc03481de80db 0xd7a038c01508a2) (w 0x10ec2c980d306fe 0x10e421b83d718be 0x1f42aa82f680fb 0xd6c0b283c30a42)))))) (q (q (q (q (q (w 0x2822038c00900e2 0x1c416883210d72 0x12943ca84ed00da 0x20404383290336) (w 0x1a844bd88e902ca 0x540328b6d00c2 0x32404283010482 0xa6c004806b083e)) (q (w 0x7c2738263002e 0x1b6128802300b6 0x13bc0ea81090565 0x12940bc81f509e2) (w 0x234261832b065a 0x20cc47d88e90122 0x1945b686a112f6 0x8bc0b280530482))) (q (q (w 0x139c131806d01be 0x5c128829b003e 0x59200fc05b0046 0x764471806102be) (w 0x229c004801704c6 0x764092406190d2 0x2454030874904c6 0x1ac02d801f09ce)) (q (w 0x32402c80230012 0x1dca00fc01704a2 0x3ec00f40238c0a 0x100a00fc0c90012) (w 0x16e12085a109e6 0x13ec27f82cf095d 0x1434184849480c3 0x742eb80750776)))) (q (q (q (w 0xfac52c843500aa 0x1841c7844f00d2 0x3241708405100e 0x139c13182fd00d6) (w 0x241288017004e 0x1a43ca401d803e 0x23a44d2890f1b1a 0x34cc1b940559112)) (q (w 0x1df40438d3904f6 0x202c279806900ce 0x126c43d82b110f2 0x184227805507f6) (w 0x98c00e804b080a 0x7c2738251004e 0x32400b800900d6 0xa440438a3280cb))) (q (q (w 0x90403485d70f0e 0xe3c470881b17c2 0x1a41744067889e 0x282c21a406d8eae) (w 0x1c5b680810522 0xcc4227806d0482 0x51c1838066800f 0x1540328331000e)) (q (w 0x12c2028061089e 0x94413182fd003a 0x2403580c909ce 0x1e00f8017004e) (w 0x324437803710bd 0xde3f08434803b 0x36340408d7108ae 0x222447481e3094a))))) (q (q (q (q (w 0x7402980170192 0x1566c788788097 0x1ea40ed809916a1 0x124c21d8457096a) (w 0x13ec4bb847109aa 0x1545b184ed05fa 0x139c00e853f0096 0x9c12882630192)) (q (w 0x15cc0168165002e 0x196003801f0012 0xa443f08aeb1465 0x19e2b9846d089e) (w 0xcc403381cf00c9 0x14c120804b00aa 0x94413184e7003a 0x14fc2b9802d02ca))) (q (q (w 0x7c00b80c9000e 0x20451940078012 0xfac3ba84350532 0x184287872100d2) (w 0xb4419f80cb080a 0x1ffc19880cf1a9e 0x9443fb824109ce 0x7c00b802700d6)) (q (w 0x3243f287e30012 0x73c3ff401d800e 0x9e13184e70fde 0x1c3f187e5003a) (w 0x1e00f80090192 0x1e00381310011 0x24c0c181450f85 0x215444188811112)))) (q (q (q (w 0x7600380170192 0x5140998bc90f85 0x8ec4fc877d025e 0x181443c816500e6) (w 0x220443f888904c6 0x5c06488551106 0x139c004806b000e 0x13cc18b401f84a2)) (q (w 0x98c0cf885f00a2 0x3244378807015a 0x240358007002e 0x35ca025c25109ce) (w 0xb4418e86b90d8e 0x444099815300a2 0x1c056801f033e 0x944273804b0602))) (q (q (w 0x32400b800900d6 0x2400b806b0042 0x3241808806803f 0x66c11b805a8097) (w 0x21e4039877d028a 0x215444188811112 0x139c00382630192 0xc5a029c01704a2)) (q (w 0x13cc27580558336 0x21bc433885f00f2 0x98c00380170192 0x4cc028897a80b7) (w 0xa6c0648459025e 0x196003805b002e 0x127425b83e309bd 0x27dc4b18449088e)))))))) (q (q (q (q (q (q (q (w 0x2e41f088e11b4a 0x1b1c36489990ece 0x16c032833116b6 0x10c00b841f0536) (w 0x2fba021c16504c6 0x1c3438f8485093a 0x292c2758b370faa 0x242419884890662)) (q (w 0x209c43488e3122a 0x98c00380170086 0x2b4008805302ca 0x1c273804b002a) (w 0x5c128801f0a7e 0x72008c00900d6 0xc7a00ec7430eca 0x67c09981510336))) (q (q (w 0x7449e86b9007a 0x32442a88810056 0x15200ec007002e 0x1e442f82cd09e6) (w 0x324437886704c6 0x139c003812d002e 0xc8a015c2510022 0x40c12084590fd2)) (q (w 0x1b3c49e898d03e2 0xc24103873d0d8e 0x7401582630906 0xd4273812d002e) (w 0x1c00f82510022 0x113c14340118012 0x8ec1a889f900c2 0x21fa00ec06b0936)))) (q (q (q (w 0x2e243c5401f8c0a 0x1c8c16d843b08ae 0x18146fe8dff10ca 0x98c03580c9003e) (w 0x740b280170472 0x1c008825109ce 0x1ac00b80210012 0x54c6f7401d8012)) (q (w 0x19840098ba30f86 0x124c38f8307091e 0x45c28780f508e2 0xdc13188791112) (w 0x2154440880b137e 0x15cc0358017083e 0xbf427380c90242 0xb40b28251000e))) (q (q (w 0x7e0048011003a 0x1dec42681350a31 0x66c0288801143e 0x217c40384f314ce) (w 0x1ac00b80c910de 0xb4003826309ce 0x7c0048011003a 0xae08b81e08043)) (q (w 0x115c07a81350f29 0x2b401b80f5047a 0x5c00f80210056 0x98c273825100d6) (w 0xb40b28573000e 0x7e0048011003a 0x222443c8ba30f85 0x66c1ac88551102))))) (q (q (q (q (w 0x3fc368866102a2 0x111423884930e3e 0x38407b850f01ea 0x7c24182df060e) (w 0x7408b802d02ca 0x324273826305fa 0x240038011002e 0x2c0c26b400984a2)) (q (w 0x28fc0228a250d1e 0x32400380090342 0xac41218878800f 0x26064800710ea) (w 0x13cc12685430b91 0x139c444826310f2 0x22040dc80bb10fe 0x442a888310ea))) (q (q (w 0x4600382510192 0x139c3ff833103a5 0x1f943f587f90fee 0x94406480110fc6) (w 0x98c0044011800e 0x444081b917e6 0x4400382510192 0x324128801100b2)) (q (w 0x1c205885a8003 0x5e49a83428023 0x3124231834110b5 0x12d44cc898d095e) (w 0x2bf44dd86c70d9e 0x1c0648c1b0336 0x944fc401d8536 0x2ec1cf811f0302)))) (q (q (q (w 0x58200fc0c9000e 0xe7c08f819f004a 0x406480070176 0x1c4c4cc84848043) (w 0x1bf45da8c4908c6 0x1f0c010887915fe 0xe7c08f819f003e 0x1c43a88550002)) (q (w 0x59200fc0c90176 0x2ec43f801f0c0a 0x2c4012401f8192 0x118c08281388043) (w 0x9624d8bb518da 0x26340128c49116d 0x14460d83f10e16 0x32463681390302))) (q (q (w 0x139c0c9849b000e 0x400f805f04c6 0x2c40558c6c804b 0x126c0128211020e) (w 0x6443c540258002 0x11045a18bb9102e 0x37fc43288bd0b42 0x7c00386050e8e)) (q (w 0x401284e702ca 0x13cc64c402d84a2 0x37f443288bd0662 0xb430287471bfe) (w 0x59400f800704a2 0x7aa00fc02509ce 0x41c0a180b10156 0x40410889f1004b)))))) (q (q (q (q (q (w 0x24a200fc001003e 0x6bc0a283451ace 0x22041318879005b 0x215443a81b904a2) (w 0xec201ac0070192 0x216c45c88bf07c2 0x27dc0854037800e 0x1c7c3a6822100c6)) (q (w 0xe0404589350de6 0x1104273801d05aa 0xa6c1318251006e 0x7c00080c9006a) (w 0xb442a401d800e 0x27cc064800710ea 0x32400381b9003e 0xb60648a4f0002))) (q (q (w 0x6f201ac0071b99 0xb4003886d039a 0x25ba01ec01f003a 0x6740cf84690266) (w 0x1ae44b280950102 0x36ec486807b127a 0x594128829b0c06 0x7401680350002)) (q (w 0xda01ac03d003e 0xde00f802d04a2 0x217c0ab8a1f0f3d 0x2634279819b06f6) (w 0x16843a58d69041a 0x21bc1288867044e 0xf627384410192 0xc241068ce10f71)))) (q (q (q (w 0x2040cf81570336 0x32425e849f002e 0x94427384410536 0xb401a80370002) (w 0x7a400f801d02ca 0xd600f802d006e 0x37cc63887ab07c1 0x72c1c04043897a)) (q (w 0x5c040808b033a 0xa6c064849f0086 0xf412884e70882 0x59401680370002) (w 0xd400f8007003a 0x7c016803703d2 0x1f5448e81aa802f 0xcc41c58c1905aa))) (q (q (w 0x238c27383db122a 0x220c3f688c104c6 0x1c00088690192 0x9400b82511212) (w 0x5c000812d114e 0xd1418d8928803b 0x26c3ea82d51832 0x238c4848dc307b6)) (q (w 0x324441826304a2 0x7e00388c110d2 0xd1418d89350009 0x230406488831832) (w 0x7400f8165000e 0x170a002c001002e 0xf6c04d87d507de 0x238c12889091b86))))) (q (q (q (q (w 0x324441800504c6 0x1c460812d10d2 0x600e8001002e 0x1df444080890011) (w 0x1c06487e510ea 0x260ae89f8800b 0x32442a805d0fc9 0x94401c4017800e)) (q (w 0x78c440401d90f2 0x21543f28bf310f2 0x200fc0070192 0xe0648003001a) (w 0x3616684eb1381 0x2d406486030931 0xc0d08b15001a 0x180c22e40038002))) (q (q (w 0x405a80c9005b 0x4c400040038006 0x7040a240358006 0xde18483ab099e) (w 0x32401b8309037d 0x40018035006f 0x3c0b5824e8007 0xd60018019002a)) (q (w 0xd418481c10f45 0xc00080c910e6 0xe00381ac8003 0x13201ac3090015) (w 0xac40c680050a46 0xb9c13183df005e 0x21fc302816504a2 0x2c00380c910ea)))) (q (q (q (w 0x6c2002c0030002 0x46c21e843f0982 0x267c3b387130a32 0x1a1c02784f304f6) (w 0x5c15888790d12 0x1704273888904c6 0x21ec42a86090002 0xd43d08bf310ea)) (q (w 0x2c00380050006 0xe2c3f740058192 0xb9c1318033005e 0x3243f287e309ce) (w 0x424d80070fd6 0x1e6200bc0050016 0x10f402440338612 0x2af45b584c50982))) (q (q (w 0x161c19880310716 0x13042b840358b82 0xcc40188b6b007b 0x9046a78cff01da) (w 0x33c01a87f70d22 0xcc413187ef18ba 0x1f8c30484e70ffe 0x1c3f580c90fca)) (q (w 0x2c00280170066 0x16002833f0002 0x7a00bc0030175 0xc131853f04a2) (w 0x1f92001c005002e 0x1400187e3004e 0xe00580010192 0x8c17e803b01b9))))))) (q (q (q (q (q (q (w 0x2d40d386d90546 0x32400580030342 0x9046b240038002 0x289406281a4800b) (w 0x68400181190192 0xc06481b48017 0x6c006400b8016 0x844e0400d8006)) (q (w 0x241a00bc0030302 0x239a00fc60101b2 0x7c3c9891b1b02 0x7240038e1109ce) (w 0x5c16a8d3f0192 0xc131895b00be 0x39421f80fc8043 0x1214023851b0646))) (q (q (w 0x1a0c385898d02ea 0x1f64473813d07e2 0x306c00f88f71236 0x34fc010830b09ce) (w 0x3241318e110392 0xa64209401f800e 0x7c10880168043 0x2f41ed89f2802f)) (q (w 0x22243be8d6709e6 0x1c064887510f2 0x5c131800d09ce 0x1c03b885a8047) (w 0xf6c2798148804f 0x217c433886f0ef6 0x1e5464480208067 0x35c2010c8e9121e)))) (q (q (q (w 0x1e4a002cda5000a 0x1469588e71b02 0x9c01980210662 0x5c0118251000e) (w 0x1613184e7001a 0x5e00182110049 0x32442a801d10e9 0x34ac437401d800e)) (q (w 0x116404d402190da 0x8e3ed88e9077a 0x34ac473813d02b1 0x94401380210046) (w 0x66c60d8017003a 0x3242738263000a 0x340164005803e 0x1413180b50192))) (q (q (w 0xe0c3018158801b 0x139c128819b1836 0x341c381990266 0x68400380c90016) (w 0x140018263016a 0x21d401c8878800b 0x2e00380c910aa 0x67c017813302ed)) (q (w 0x59402f82e7023e 0xf7c43f88790c0a 0x1c43a80bb04c6 0x1400182511102) (w 0x522006c0c90002 0xf6c0a2877d07be 0x3413188790016 0x1c06488751102))))) (q (q (q (q (w 0x14001803704a2 0xfbc27583468017 0x2c405f8188801b 0xc12889f90012) (w 0x24108839e8013 0x5e00180070302 0x84408081230295 0x139c16a8032803b)) (q (w 0xc131803704a2 0xc9c003885b000a 0x6c275802a803f 0x8600180050002) (w 0xc00280070039 0xde4018401d8002 0x21946fe8dff02de 0x139c0b28605003a))) (q (q (w 0x98c0058037002e 0xca00bc0050006 0x216c00f84e70042 0x98c002803704a2) (w 0xc00380170316 0x894076803c803f 0xa646a7831f12c6 0x443c187a5019e)) (q (w 0xdc30488b7117e 0x5c27381710662 0x14001825104c6 0x46005801f000e) (w 0x4cc168806f033d 0xf6c067812b1a9e 0xcc46b2878d0f0e 0x23846c0878c804b)))) (q (q (q (w 0x44012c0250482 0x2c01b825102e2 0x98c00384e7003e 0x5c001830905aa) (w 0x343c54011800a 0x90419888bd1aca 0x5943a38dff0c0a 0x1401b82510022)) (q (w 0x62c273801f0016 0x360018007002e 0x27e41d782190081 0x7fc0c3819502a6) (w 0x9c407b8633021a 0x9941848231018e 0x139c06481210106 0x84000800505fa))) (q (q (w 0x1c00b818b001a 0x3da008c2630006 0xc240a584d908be 0x36c2198ae31652) (w 0x139c00680210022 0x1c06480170316 0x4002800304a2 0x4ec009400d84c6)) (q (w 0x17c00440118052 0x219448e80968027 0x4c0b28605117a 0x306c0058037000e) (w 0x32400684e70336 0x94413182fd0022 0x4e0008003000a 0x4c10880090039)))))) (q (q (q (q (w 0x1400182fd0022 0xfc06b40098002 0x31b40cf80570023 0x6c61a84190a46) (w 0xbf401b885b0066 0x126c128826309ce 0xc2402f800705ce 0x400280090006)) (q (w 0x22fc0678ba28027 0x5e3e488c7116e 0x67c02b85170021 0x30d42918c6d0222) (w 0x5c01180250036 0xb9c02f83090026 0xbf400580370936 0x98c27380070012))) (q (q (w 0x140018251001a 0xbe443240118002 0x37fc40b8605117a 0x440b28dfd0e8e) (w 0x342738251000e 0x231a008c00904c6 0x44066886f0046 0x98c00684e70012)) (q (w 0x1c06480370016 0x4002800304a2 0x594302889e8007 0x5400c800f13f2) (w 0x180c45740058006 0x27e40b28005022e 0x6400a800f0002 0x25d0006)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h48 h55 h57 h59 h75 h91 h92 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3981,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z912 82),(R u34 Z1911 34),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z300,Z4074,Z300,Z300⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3452⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,(R u92 (R u91 Z1426 91) 92),(R u48 Z2345 48),Z3726⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),Z2696,Z3905⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z332,Z4093,Z332,Z332⟩,Z1197,(R u59 Z2180 59),Z3505⟩,⟨Z574,(R (R Z1473 u31 31) u61 61),Z2488,Z3765⟩,⟨Z777,Z1777,Z2755,Z3925⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4023,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1038,(R u48 Z2019 48),(R u125 Z3209 125)⟩,⟨⟨Z357,Z4110,Z357,Z357⟩,Z1223,(R u48 Z2236 48),Z3596⟩,⟨Z631,Z1528,(R u59 Z2596 59),Z3823⟩,⟨(R u48 Z796 48),(R u34 Z1813 34),Z2859,Z3945⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4057,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1087 18),(R Z2063 u112 112),Z3339⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1286,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨Z657,(R u92 Z1644 92),Z2647,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1874,(R u125 Z2955 125),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3987,(R u65 Z24 65),(R u65 Z24 65)⟩,Z924,(R u34 Z1924 34),Z3071⟩,⟨⟨Z309,Z4078,Z309,Z309⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3462⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,(R u92 (R u91 Z1430 91) 92),Z2375,Z3738⟩,⟨Z723,(R u98 Z1735 98),Z2707,Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),Z1985,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z336,(R Z4097 u57 57),Z336,Z336⟩,Z1201,(R Z2192 u47 47),Z3538⟩,⟨Z606,Z1500,Z2538,Z3784⟩,⟨Z782,Z1789,Z2776,Z3930⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4028,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u48 Z2028 48),Z3221⟩,⟨⟨Z388,Z4114,Z388,Z388⟩,Z1228,Z2247,Z3615⟩,⟨Z637,Z1541,(R u59 Z2609 59),Z3830⟩,⟨Z806,(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨Z244,Z4061,Z244,Z244⟩,(R u82 Z1107 82),Z2091,Z3375⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1305 18),(R u125 Z2321 125),Z3663⟩,⟨Z667,(R u34 (R u1 Z1663 1) 34),Z2664,Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),Z1881,(R Z2962 u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3993,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z952 91),(R u98 Z1942 98),Z3085⟩,⟨⟨Z317,Z4082,Z317,Z317⟩,Z1182,(R u98 Z2157 98),Z3467⟩,⟨⟨Z516,(R Z4162 u57 57),Z516,Z516⟩,(R u92 Z1439 92),(R u48 Z2446 48),Z3756⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),(R Z3915 u57 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 (R u82 Z1007 82) 92),(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z343,Z4101,Z343,Z343⟩,Z1212,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3553⟩,⟨(R Z613 u75 75),Z1504,(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨(R u48 Z786 48),Z1794,Z2793,Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4032,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,Z2041,Z3319⟩,⟨⟨Z399,Z4119,Z399,Z399⟩,Z1235,Z2258,Z3619⟩,⟨Z645,Z1551,Z2624,Z3849⟩,⟨Z814,(R u98 Z1840 98),(R Z2908 u119 119),Z3955⟩⟩,⟨⟨⟨Z277,Z4065,Z277,Z277⟩,(R u82 Z1114 82),Z2102,Z3417⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u92 (R u82 Z1328 82) 92),(R u48 Z2331 48),Z3686⟩,⟨Z671,(R u98 (R u65 Z1689 65) 98),Z2671,Z3895⟩,⟨(R u18 Z891 18),Z1894,(R Z2989 u57 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z963 91),(R u98 Z1949 98),(R u92 Z3113 92)⟩,⟨⟨Z328,Z4089,Z328,Z328⟩,Z1190,(R u98 Z2163 98),Z3495⟩,⟨⟨Z525,(R Z4166 u57 57),Z525,Z525⟩,Z1455,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3761⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1752,(R u125 Z2743 125),Z3919⟩⟩,⟨⟨⟨Z172,Z4019,Z172,Z172⟩,(R u82 Z1012 82),(R (R Z2010 u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z347,Z4106,Z347,Z347⟩,Z1216,(R u48 Z2228 48),Z3589⟩,⟨Z621,Z1513,(R u98 (R u82 Z2583 82) 98),Z3808⟩,⟨Z791,(R u34 Z1801 34),Z2800,Z3939⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4052,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,Z2053,Z3327⟩,⟨⟨Z403,Z4123,Z403,Z403⟩,(R u91 Z1265 91),(R Z2271 u112 112),Z3635⟩,⟨Z650,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3856⟩,⟨(R Z826 u112 112),Z1860,(R u125 Z2943 125),Z3959⟩⟩,⟨⟨⟨Z288,Z4069,Z288,Z288⟩,(R u82 Z1121 82),Z2115,Z3434⟩,⟨⟨(R u65 Z449 65),Z4150,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R u91 Z1421 91) 92),(R u48 Z2341 48),Z3703⟩,⟨Z697,(R u34 Z1714 34),Z2681,Z3900⟩,⟨(R u82 Z906 82),Z1904,Z3003,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z914 82),(R u34 Z1917 34),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z304,Z4075,Z304,Z304⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),Z3456⟩,⟨⟨Z475,(R Z4155 u57 57),Z475,Z475⟩,(R u92 (R u91 Z1427 91) 92),Z2354,Z3729⟩,⟨Z720,(R u98 Z1730 98),Z2697,Z3906⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),(R (R Z1982 u47 47) u55 55),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z333,Z4094,Z333,Z333⟩,Z1198,(R u59 Z2184 59),Z3517⟩,⟨(R Z588 u28 28),Z1490,(R Z2512 u57 57),Z3767⟩,⟨Z779,Z1778,Z2756,Z3927⟩⟩,⟨⟨⟨Z194,Z4024,Z194,Z194⟩,Z1039,(R u48 Z2020 48),(R u125 Z3210 125)⟩,⟨⟨Z369,(R Z4111 u57 57),Z369,Z369⟩,Z1224,(R u48 Z2240 48),Z3602⟩,⟨Z632,Z1534,(R u59 Z2602 59),Z3826⟩,⟨(R u48 Z797 48),(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64),Z3946⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),Z2064,Z3341⟩,⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R (R Z2300 u47 47) u61 61),Z3647⟩,⟨Z658,(R u92 Z1649 92),Z2652,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1875,(R u125 Z2956 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u98 Z1932 98),(R u59 Z3073 59)⟩,⟨⟨Z310,Z4079,Z310,Z310⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3463⟩,⟨⟨Z498,(R Z4159 u57 57),Z498,Z498⟩,(R u92 Z1432 92),(R Z2376 u112 112),Z3739⟩,⟨Z724,(R u98 Z1736 98),Z2710,Z3912⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4011 u57 57),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 (R u82 Z998 82) 92),Z1988,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z340,(R Z4098 u57 57),Z340,Z340⟩,Z1202,Z2198,Z3540⟩,⟨(R u92 Z607 92),Z1501,Z2539,Z3793⟩,⟨Z783,Z1790,Z2778,Z3932⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4029,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,(R u48 Z2031 48),(R Z3229 u128 128)⟩,⟨⟨Z392,Z4116,Z392,Z392⟩,Z1229,Z2252,Z3616⟩,⟨Z638,Z1545,(R u59 Z2614 59),Z3831⟩,⟨Z808,(R u98 Z1836 98),Z2897,Z3950⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4062 u57 57),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1108 82),Z2093,Z3380⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),(R Z2324 u111 111),Z3680⟩,⟨Z668,(R u34 (R u1 Z1666 1) 34),Z2665,Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,Z2965,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z960 91),(R u98 Z1943 98),(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z318,Z4083,Z318,Z318⟩,Z1184,(R u98 Z2158 98),Z3488⟩,⟨⟨Z517,Z4163,Z517,Z517⟩,(R u92 Z1440 92),(R u48 Z2453 48),Z3758⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R Z2006 u111 111),(R u125 Z3175 125)⟩,⟨⟨Z344,Z4102,Z344,Z344⟩,Z1213,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3559⟩,⟨Z618,Z1507,(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨(R u48 Z787 48),Z1795,Z2794,Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4033,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,Z2043,Z3321⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,(R (R Z1259 u27 27) u57 57),Z2259,Z3620⟩,⟨Z646,Z1606,Z2630,Z3852⟩,⟨Z815,(R u98 Z1841 98),(R (R Z2909 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨Z281,Z4066,Z281,Z281⟩,(R u82 Z1115 82),Z2103,Z3422⟩,⟨⟨(R u65 Z437 65),(R Z4147 u57 57),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u82 Z1329 82) 92),(R u48 Z2332 48),Z3688⟩,⟨Z681,(R u98 (R u65 Z1692 65) 98),Z2678,Z3896⟩,⟨(R u18 Z894 18),Z1900,Z2992,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3998,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z966,(R u98 Z1950 98),(R u92 Z3117 92)⟩,⟨⟨Z329,Z4090,Z329,Z329⟩,Z1191,Z2170,Z3496⟩,⟨⟨Z530,Z4167,Z530,Z530⟩,(R (R Z1469 u31 31) u61 61),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3762⟩,⟨(R (R Z774 u95 95) u111 111),Z1765,(R u125 Z2744 125),Z3921⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,Z1023,Z2011,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z348,Z4107,Z348,Z348⟩,Z1217,(R u48 Z2229 48),Z3591⟩,⟨Z622,Z1515,(R u98 (R u82 Z2586 82) 98),Z3809⟩,⟨(R u48 Z792 48),(R u34 Z1802 34),Z2801,Z3940⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4053,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1077 18),Z2056,Z3328⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u91 Z1273 91),(R Z2275 u112 112),Z3637⟩,⟨Z651,(R (R Z1630 u31 31) u64 64),(R Z2644 u123 123),Z3857⟩,⟨(R Z828 u112 112),Z1866,(R u125 Z2944 125),Z3960⟩⟩,⟨⟨⟨Z289,Z4071,Z289,Z289⟩,Z1126,Z2117,Z3439⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u91 Z1423 91) 92),(R u48 Z2342 48),Z3704⟩,⟨Z701,(R u34 Z1715 34),Z2682,Z3902⟩,⟨(R u82 Z907 82),Z1905,Z3015,(R Z3978 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3985,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z307,(R Z4076 u57 57),Z307,Z307⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3458⟩,⟨⟨(R Z484 u2 2),Z4156,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u92 (R u91 Z1428 91) 92),Z2364,Z3733⟩,⟨Z721,(R u98 Z1731 98),Z2699,Z3907⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),(R (R Z1983 u47 47) u55 55),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1199,(R u59 Z2186 59),Z3519⟩,⟨(R Z590 u28 28),(R u125 Z1492 125),Z2525,Z3773⟩,⟨Z780,Z1780,Z2757,Z3928⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4026,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,Z2021,(R u125 Z3211 125)⟩,⟨⟨Z378,Z4112,Z378,Z378⟩,Z1226,(R u48 Z2241 48),Z3613⟩,⟨Z633,Z1538,(R u59 Z2603 59),Z3827⟩,⟨Z804,(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),Z2071,Z3351⟩,⟨⟨(R u1 Z415 1),(R Z4130 u57 57),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3651⟩,⟨Z659,(R (R Z1656 u95 95) u128 128),Z2653,Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),Z1877,(R u125 Z2957 125),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z941 u27 27),(R u98 Z1936 98),(R u59 Z3074 59)⟩,⟨⟨Z314,Z4080,Z314,Z314⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3464⟩,⟨⟨(R Z509 u66 66),Z4160,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u92 Z1436 92),(R Z2378 u112 112),Z3741⟩,⟨Z735,(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u57 57),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),Z1991,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z341,Z4099,Z341,Z341⟩,Z1210,(R (R Z2217 u111 111) u123 123),Z3542⟩,⟨(R u92 Z610 92),Z1502,Z2541,Z3794⟩,⟨(R u48 Z784 48),Z1791,Z2781,Z3933⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4030,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,Z2034,Z3317⟩,⟨⟨Z395,Z4117,Z395,Z395⟩,Z1230,Z2253,Z3617⟩,⟨Z639,Z1546,(R Z2617 u55 55),Z3832⟩,⟨Z809,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨Z275,Z4063,Z275,Z275⟩,(R u82 Z1109 82),Z2094,Z3395⟩,⟨⟨(R u1 Z423 1),Z4142,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u92 (R u82 Z1316 82) 92),Z2329,Z3682⟩,⟨Z669,(R u34 (R u1 Z1668 1) 34),Z2666,Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,Z2977,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3995,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u91 Z961 91),(R u98 Z1944 98),Z3111⟩,⟨⟨Z319,Z4084,Z319,Z319⟩,Z1187,(R u98 Z2160 98),Z3489⟩,⟨⟨Z519,Z4164,Z519,Z519⟩,(R u92 Z1446 92),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3759⟩,⟨Z752,(R u98 (R Z1745 u66 66) 98),Z2733,Z3917⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4016,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u92 (R u82 Z1010 82) 92),(R (R Z2008 u111 111) u119 119),Z3177⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,Z1214,Z2223,Z3560⟩,⟨Z619,Z1509,(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z789,Z1796,Z2795,(R Z3937 u57 57)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1071,Z2044,Z3323⟩,⟨⟨Z401,(R Z4121 u57 57),Z401,Z401⟩,(R u91 Z1262 91),Z2265,Z3632⟩,⟨Z647,Z1620,Z2636,Z3854⟩,⟨Z817,Z1850,(R (R Z2910 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨Z283,Z4067,Z283,Z283⟩,(R u82 Z1119 82),Z2106,Z3424⟩,⟨⟨(R u65 Z440 65),(R Z4148 u57 57),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u91 Z1369 91) 92),(R u48 Z2333 48),Z3690⟩,⟨Z694,(R u98 (R u65 Z1694 65) 98),Z2679,Z3897⟩,⟨(R u18 (R Z900 u2 2) 18),Z1901,Z2994,Z3975⟩⟩⟩,⟨⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u18 Z971 18),Z1955,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z330,Z4091,Z330,Z330⟩,Z1192,(R u59 Z2173 59),Z3498⟩,⟨(R Z536 u27 27),(R (R Z1470 u31 31) u61 61),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3763⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1768,(R Z2749 u119 119),Z3922⟩⟩,⟨⟨⟨Z185,Z4021,Z185,Z185⟩,Z1027,(R u48 Z2013 48),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z349,Z4108,Z349,Z349⟩,Z1218,(R u48 Z2230 48),Z3594⟩,⟨Z628,Z1516,(R u98 (R u82 Z2587 82) 98),Z3813⟩,⟨(R u48 Z793 48),(R u34 Z1803 34),Z2802,Z3942⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),(R Z2058 u112 112),Z3335⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u91 Z1274 91),Z2294,Z3639⟩,⟨Z653,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨(R Z829 u112 112),Z1868,Z2946,Z3961⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,Z1129,(R u34 Z2119 34),Z3445⟩,⟨⟨(R u65 Z452 65),Z4152,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u92 (R u91 Z1424 91) 92),(R u48 Z2343 48),Z3706⟩,⟨Z711,(R u34 Z1716 34),Z2690,Z3903⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),Z3016,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u34 Z1922 34),(R u59 (R (R Z3042 u27 27) u57 57) 59)⟩,⟨⟨Z308,Z4077,Z308,Z308⟩,Z1167,(R u98 Z2145 98),Z3460⟩,⟨⟨Z486,Z4157,Z486,Z486⟩,(R u92 (R u91 Z1429 91) 92),Z2374,Z3735⟩,⟨Z722,(R u98 Z1732 98),Z2700,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z986 18),(R (R Z1984 u47 47) u55 55),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z335,Z4096,Z335,Z335⟩,Z1200,(R u59 Z2190 59),Z3536⟩,⟨(R Z591 u28 28),(R Z1494 u95 95),Z2537,Z3774⟩,⟨(R u48 Z781 48),Z1781,Z2761,Z3929⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4027,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1048,(R u48 Z2025 48),(R u125 Z3212 125)⟩,⟨⟨Z381,Z4113,Z381,Z381⟩,Z1227,(R u48 Z2242 48),Z3614⟩,⟨Z634,Z1540,(R u59 Z2608 59),Z3829⟩,⟨Z805,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),(R Z2088 u57 57),Z3352⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),(R u125 Z2319 125),Z3661⟩,⟨Z660,Z1659,Z2654,Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,Z2958,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z948 91),(R u98 Z1937 98),(R u59 Z3079 59)⟩,⟨⟨Z315,Z4081,Z315,Z315⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3465⟩,⟨⟨Z513,Z4161,Z513,Z513⟩,(R u92 Z1437 92),(R Z2379 u112 112),Z3745⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),Z1997,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z342,Z4100,Z342,Z342⟩,Z1211,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3543⟩,⟨(R u92 Z611 92),Z1503,(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨Z785,Z1792,Z2783,Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4031 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,Z2040,Z3318⟩,⟨⟨Z398,Z4118,Z398,Z398⟩,Z1234,Z2257,Z3618⟩,⟨Z643,Z1548,Z2623,Z3848⟩,⟨Z811,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨Z276,Z4064,Z276,Z276⟩,(R u82 Z1113 82),Z2100,Z3399⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u92 (R u82 Z1325 82) 92),(R u48 Z2330 48),Z3684⟩,⟨Z670,(R u34 (R u1 Z1669 1) 34),Z2670,Z3881⟩,⟨(R u18 Z887 18),Z1893,Z2978,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u98 Z1948 98),(R u92 Z3112 92)⟩,⟨⟨Z320,Z4088,Z320,Z320⟩,Z1189,(R u98 Z2161 98),Z3493⟩,⟨⟨Z521,(R Z4165 u57 57),Z521,Z521⟩,Z1447,(R u48 (R Z2457 u47 47) 48),Z3760⟩,⟨(R (R Z771 u75 75) u95 95),Z1746,(R u125 Z2735 125),Z3918⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4018,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u92 (R u82 Z1011 82) 92),(R (R Z2009 u111 111) u119 119),Z3197⟩,⟨⟨Z346,Z4104,Z346,Z346⟩,Z1215,(R u48 Z2224 48),Z3561⟩,⟨Z620,Z1510,(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨(R u48 Z790 48),Z1799,Z2799,Z3938⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4051,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1074,Z2047,Z3325⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,(R u91 Z1264 91),Z2269,Z3633⟩,⟨Z648,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3855⟩,⟨(R Z825 u112 112),Z1852,(R Z2911 u128 128),(R Z3958 u57 57)⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,(R u82 Z1120 82),Z2112,Z3427⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2339,Z3697⟩,⟨Z695,(R u98 (R u65 Z1695 65) 98),Z2680,Z3899⟩,⟨(R u82 Z902 82),Z1903,Z2995,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4004,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z973 18),Z1958,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z331,Z4092,Z331,Z331⟩,Z1196,(R u59 Z2178 59),Z3500⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),(R (R u48 Z2461 48) u64 64),Z3764⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1770,Z2753,Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4022,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1037,(R u48 Z2016 48),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,Z1222,(R u48 Z2235 48),Z3595⟩,⟨Z630,Z1525,Z2594,Z3816⟩,⟨(R u48 Z795 48),(R u34 Z1810 34),Z2804,Z3943⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),(R Z2059 u112 112),Z3337⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u91 Z1277 91),(R (R Z2297 u47 47) u61 61),Z3641⟩,⟨Z656,(R u92 Z1643 92),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,Z2947,Z3962⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4073,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3446⟩,⟨⟨(R Z455 u75 75),Z4153,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u92 (R u91 Z1425 91) 92),(R u48 Z2344 48),Z3716⟩,⟨Z718,(R u34 Z1720 34),Z2691,Z3904⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3017,Z3980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
