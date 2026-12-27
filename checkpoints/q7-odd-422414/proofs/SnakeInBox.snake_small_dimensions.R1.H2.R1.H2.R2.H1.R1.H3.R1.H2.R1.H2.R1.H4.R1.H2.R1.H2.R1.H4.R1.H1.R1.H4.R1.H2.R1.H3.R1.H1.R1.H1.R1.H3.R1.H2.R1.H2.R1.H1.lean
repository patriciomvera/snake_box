import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2457481 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 113260167282716) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 11879653513) (lf 6241755211) (lf 925799)) (node (node (lf 7674638247921714299016) (lf 15369420854) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610018867) (lf 133605361361107) (lf 1711436585663037532)) (node (node (lf 1269787) (lf 128657491050586) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 136903762026649) (lf 3359031)) (node (lf 35736342732817) (lf 12953559217) (lf 15101206689) (lf 3391859))) (node (node (node (lf 1171597) (lf 113260301500446) (lf 1171597) (lf 1171597)) (lf 1053944579064430763) (lf 1695823) (lf 64329148424243)) (node (node (lf 10182981059645284720658) (lf 128655343566906) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825639475) (lf 14832804051) (lf 138555109933248)) (node (node (lf 14698373275) (lf 917605) (lf 14698373275) (lf 14698373275)) (lf 1414163272302936090) (lf 120960977617050) (lf 3473729)) (node (lf 123708011454623) (lf 1745101) (lf 2007269) (lf 3375485))) (node (node (node (lf 11611119757) (lf 14362001443) (lf 11611119757) (lf 11611119757)) (lf 12684992653) (lf 1712209) (lf 66528306159669)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759956) (lf 119311441748167) (lf 3244303)) (node (node (lf 121508719730837) (lf 138554169589866) (lf 121508719730837) (lf 121508719730837)) (lf 68723839311925) (lf 123709890977997) (lf 3359055)) (node (lf 368681) (lf 1646665) (lf 136904835915977) (lf 119856431841296))) (node (node (node (lf 11745353871) (lf 1425509) (lf 11745353871) (lf 11745353871)) (lf 62125695672337) (lf 123709085556881) (lf 2039929)) (node (node (lf 119307280507029) (lf 136353267253326) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 66526963769429) (lf 3195173)) (node (lf 87971601760398) (lf 139101174472861) (lf 8265136760400524181660) (lf 3440993)) (node (lf 127005875364007) (lf 15638012041) (lf 1062978719843958954) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 15369207836) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 7315628109) (lf 843855)) (node (node (lf 1543675923) (lf 133053121708086) (lf 1543675923) (lf 1543675923)) (lf 63225878437907) (lf 133055538430163) (lf 16980549869)) (node (node (lf 32437673615379) (lf 138553095848026) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297241) (lf 8265118743802991411352) (lf 3522871)) (node (lf 53328528744465) (lf 12953460897) (lf 106994141370980030466244642) (lf 3277173))) (node (node (node (lf 1269903) (lf 15369224222) (lf 1269903) (lf 1269903)) (lf 3020251149) (lf 5436465167) (lf 1666395090623021106)) (node (node (lf 117110136316053) (lf 138550948364346) (lf 117110136316053) (lf 117110136316053)) (lf 7852204085) (lf 16443449557) (lf 3227907)) (node (node (lf 33537319477261) (lf 16643981413) (lf 33537319477261) (lf 33537319477261)) (lf 103366643826858) (lf 53332555817045) (lf 3178821)) (node (lf 106113677893777) (lf 1630279) (lf 128108608643271) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 917539) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 53331750412305) (lf 68727597867061)) (node (node (lf 100066162573463) (lf 15704342595) (lf 100066162573463) (lf 100066162573463)) (lf 1396146674501730326) (lf 118761685926086) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 136355683172466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 121510733455517) (lf 3424599)) (node (lf 1482921) (lf 7047094345) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 1187857) (lf 1425520) (lf 1187857) (lf 1187857)) (lf 11216124826914660876304) (lf 1008921229322190992) (lf 1693419988130267224)) (node (node (lf 119309428007063) (lf 14362124374) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 66526963769369) (lf 3326245)) (node (lf 18144022470673) (lf 9298023808194401697948) (lf 53332555800657) (lf 3539297)) (node (lf 126456052433063) (lf 120410416455883) (lf 68726792478765) (lf 126454038577176)))) (node (node (node (node (lf 4765048839) (lf 133051376877596) (lf 4765048839) (lf 4765048839)) (lf 11745468587) (lf 14832738507) (lf 7584194609)) (node (node (lf 1812127763) (lf 12482797626) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 7852433491) (lf 16980484285)) (node (node (lf 102815008792731) (lf 15033303136) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 1558296054712647754) (lf 3391803)) (node (lf 88521357631633) (lf 680003) (lf 133056612303075) (lf 3375481))) (node (node (node (lf 1663131) (lf 133051511095326) (lf 1663131) (lf 1663131)) (lf 7315267629) (lf 12322785372643846045710) (lf 133605898215603)) (node (node (lf 17044108140563) (lf 123158187999296) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 9003002018649834406036) (lf 3318163)) (node (node (lf 86322065875085) (lf 128658296356966) (lf 86322065875085) (lf 86322065875085)) (lf 1548349) (lf 68725718605909) (lf 3162439)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 127558852821190) (lf 85771570872336))) (node (node (node (lf 43432789794823) (lf 12215238710) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688294) (lf 62128917192777) (lf 136905641320661)) (node (node (lf 1253401) (lf 119860592590926) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 1777753) (lf 3490077)) (node (lf 1302559) (lf 103916399665309) (lf 139103322218709) (lf 3359067)) (node (lf 1876149) (lf 14564270279) (lf 7181262891) (lf 138548129792016))) (node (node (node (lf 114908697059465) (lf 102266795671606) (lf 114908697059465) (lf 114908697059465)) (lf 97318524493969) (lf 50033618231379) (lf 16712114409)) (node (node (lf 119309428007061) (lf 14362214486) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023593) (lf 119311441764505) (lf 3326247)) (node (lf 35736342749209) (lf 1581121) (lf 1585320401323032608) (lf 3342691)) (node (lf 3825606697) (lf 14698520779) (lf 110016382146554406048989228) (lf 136349643374616)))) (node (node (node (node (lf 110511187435657) (lf 100066161770526) (lf 110511187435657) (lf 110511187435657)) (lf 12550791339) (lf 15906611405) (lf 62129722695729)) (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (lf 133053122248883) (lf 7852499029) (lf 2072769)) (node (node (lf 120409073885339) (lf 15435874405) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 121510733439179) (lf 3350935)) (node (lf 106113677910169) (lf 11953940565911115726914) (lf 958565) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 12214255651) (lf 42333143965709) (lf 42333143965709)) (lf 11611234445) (lf 936862535504150670) (lf 133605831098546)) (node (node (lf 30238650327059) (lf 128655746220096) (lf 30238650327059) (lf 30238650327059)) (lf 16443187381) (lf 12617969311018801217558) (lf 3482023)) (node (node (lf 103914654638221) (lf 138553901154406) (lf 103914654638221) (lf 103914654638221)) (lf 68723839311931) (lf 68725987057749) (lf 3424585)) (node (lf 319523) (lf 127008023109831) (lf 1908841) (lf 102264245534736))) (node (node (node (lf 13892722831) (lf 13825851470) (lf 13892722831) (lf 13892722831)) (lf 96218677297294) (lf 114912858316945) (lf 9298276040563618513108)) (node (node (lf 84628054252200188107210772) (lf 126457662455886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352037526) (lf 66526963769431) (lf 3440927)) (node (lf 88521357615255) (lf 139100906021021) (lf 139103322218653) (lf 3539291)) (node (lf 10847144904496058220550) (lf 15638077641) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 114910844559497) (lf 117659958689846) (lf 114910844559497) (lf 114910844559497)) (lf 864788446912544936) (lf 63227757748243) (lf 16712016057)) (node (node (lf 7969822190145161576596) (lf 123159932829786) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 136903762043081) (lf 3211569)) (node (lf 53330676293663) (lf 1441187618913386528) (lf 15101305041) (lf 3285391)) (node (lf 12416524455) (lf 15772278987) (lf 130307900154029) (lf 11678220316))))) (node (node (node (node (node (lf 1006706695) (lf 117658213859356) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 6241787981) (lf 925775)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878454323) (lf 133605361377491) (lf 1711436585663037500)) (node (node (lf 32437673631771) (lf 14630649946) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184567) (lf 123709622395033) (lf 3408183)) (node (lf 53328528777233) (lf 12953559201) (lf 1013430876934635680) (lf 3424627))) (node (node (node (lf 1269901) (lf 117658348077086) (lf 1269901) (lf 1269901)) (lf 1417261) (lf 5436465227) (lf 1666395641519816786)) (node (node (lf 10182981059645553156114) (lf 12483166266) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852171315) (lf 16443416787) (lf 3162371)) (node (node (lf 981886983952629915) (lf 1876080) (lf 981886983952629915) (lf 981886983952629915)) (lf 1414162721943142426) (lf 120960977551514) (lf 3506497)) (node (lf 88521223381137) (lf 1876173) (lf 1892455) (lf 3391869))) (node (node (node (lf 13758603405) (lf 14630469667) (lf 13758603405) (lf 13758603405)) (lf 15906349229) (lf 53331750412365) (lf 68727329415253)) (node (node (lf 118208171548823) (lf 13825065027) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 119311441748119) (lf 3457297)) (node (node (lf 121508719730829) (lf 16241279088) (lf 121508719730829) (lf 121508719730829)) (lf 35738221912093) (lf 139103322218715) (lf 3277139)) (node (lf 434221) (lf 5436416071) (lf 136904835915945) (lf 123154966773776))) (node (node (node (lf 13892837519) (lf 1876142) (lf 13892837519) (lf 13892837519)) (lf 35737416572945) (lf 123709085524113) (lf 66528306077785)) (node (node (lf 119307817394327) (lf 138552290541646) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 53332287332377) (lf 3227941)) (node (lf 87421510402190) (lf 139100905971869) (lf 9298154428528259072156) (lf 3473761)) (node (lf 100067236446375) (lf 1663051) (lf 129207784521898) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 7315496973) (lf 1648379043383132238)) (node (node (lf 1812111379) (lf 136351656640566) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 133055538446547) (lf 16980549853)) (node (node (lf 50029859659795) (lf 15369764960) (lf 50029859659795) (lf 50029859659795)) (lf 106115288703129) (lf 9150593986187708924056) (lf 3211577)) (node (lf 53330676293657) (lf 869298094524989600) (lf 133606435250403) (lf 3309941))) (node (node (node (lf 1400975) (lf 126454441230366) (lf 1400975) (lf 1400975)) (lf 7315234859) (lf 5302214727) (lf 134706483716307)) (node (node (lf 116560313385109) (lf 113262583201856) (lf 116560313385109) (lf 116560313385109)) (lf 7852236853) (lf 14564368533) (lf 3260675)) (node (node (lf 51131384569877) (lf 16644874360) (lf 51131384569877) (lf 51131384569877)) (lf 103366643826842) (lf 53332555817037) (lf 3260741)) (node (lf 123705863938193) (lf 47834058006599) (lf 128108608643239) (lf 3539325))) (node (node (node (lf 1171471) (lf 16241279011) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 62127843434513) (lf 112434528969722038816768052)) (node (node (lf 117658348617879) (lf 917571) (lf 117658348617879) (lf 117658348617879)) (lf 1396146124410372118) (lf 118761685926038) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 138554706460786) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187757) (lf 139103053766861) (lf 3490135)) (node (lf 1876137) (lf 5436416009) (lf 7315742795) (lf 9664593936))) (node (node (node (lf 82209907429036952849072140) (lf 16241770610) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783085) (lf 1008921229322158224) (lf 1693419988130267192)) (node (node (lf 119307817394325) (lf 15369683030) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136281) (lf 103971162662587912732344344) (lf 3162407)) (node (lf 35736342749213) (lf 9298023808194401632412) (lf 53332555800609) (lf 3162467)) (node (lf 1384489) (lf 129206509478091) (lf 68727060930637) (lf 128653061865496)))) (node (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 129204361732267) (lf 15906480331) (lf 7584161873)) (node (node (lf 3422740499) (lf 113262180548666) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 6241853525) (lf 1139544861982818492)) (node (node (lf 120407194837147) (lf 133055940280416) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 1558296054712647706) (lf 3440955)) (node (lf 106113677910173) (lf 811075) (lf 827491) (lf 3408249))) (node (node (node (lf 1663147) (lf 136350046027806) (lf 1663147) (lf 1663147)) (lf 7315365933) (lf 114912858300615) (lf 134156727894226)) (node (node (lf 30238650343447) (lf 12885729344) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 1761367) (lf 3326211)) (node (node (lf 103914386186389) (lf 15435956326) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026805) (lf 68725718605901) (lf 3211591)) (node (lf 8265006124671624773784) (lf 118211393167559) (lf 127558852821158) (lf 86871082516496))) (node (node (node (lf 1216014781417381894) (lf 12483674170) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 792729753094504590) (lf 53331750363153) (lf 136905641320629)) (node (node (lf 48930482233367) (lf 123159127523406) (lf 48930482233367) (lf 48930482233367)) (lf 100617327796375) (lf 53332287348821) (lf 3522845)) (node (lf 1288047087694594070) (lf 139100906021045) (lf 123709890928797) (lf 3391835)) (node (lf 125356406571176) (lf 15638012103) (lf 130307900334251) (lf 85772107743256))) (node (node (node (lf 97316510998665) (lf 105565330604086) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783057) (lf 63227757764691) (lf 16712114393)) (node (node (lf 119309428007049) (lf 133055269191766) (lf 119309428007049) (lf 119309428007049)) (lf 66524816023577) (lf 123709622509769) (lf 3244331)) (node (lf 53328528793625) (lf 35738222010417) (lf 1585320401054597152) (lf 3244397)) (node (lf 7046897705) (lf 15772262603) (lf 110016824868412175078228012) (lf 138548666662936)))) (node (node (node (node (lf 110512261243017) (lf 102265185058846) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 5570453523) (lf 12483076154) (lf 5570453523) (lf 5570453523)) (lf 133053390684339) (lf 6241820693) (lf 2040033)) (node (node (lf 12550660251) (lf 15436914790) (lf 12550660251) (lf 12550660251)) (lf 33539064487963) (lf 121510733439131) (lf 3375425)) (node (lf 123705863954585) (lf 1679561) (lf 1876195) (lf 3539321))) (node (node (node (lf 10537279629) (lf 12482723875) (lf 10537279629) (lf 10537279629)) (lf 15906218155) (lf 114363102478478) (lf 2007157)) (node (node (lf 47830836371475) (lf 12885819456) (lf 47830836371475) (lf 47830836371475)) (lf 12685058197) (lf 1540279456911474710) (lf 3514795)) (node (node (lf 121506840682637) (lf 15704391786) (lf 121506840682637) (lf 121506840682637)) (lf 68723570860085) (lf 68725987057741) (lf 3162443)) (node (lf 352291) (lf 117661570236615) (lf 66528037642343) (lf 105562780467216))) (node (node (node (lf 96217938927759) (lf 14362722390) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 123709085573321) (lf 9150688575524852891828)) (node (node (lf 84628054252200188107210760) (lf 128656685744206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 100617260679318) (lf 53332287348761) (lf 3490079)) (node (lf 720663361889681550) (lf 106115557138589) (lf 139103053717661) (lf 3318163)) (node (lf 100617059377319) (lf 14027399305) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 114910844690577) (lf 119858981978166) (lf 114910844690577) (lf 114910844690577)) (lf 864788446778294416) (lf 102158438020455122562727954) (lf 1121530463204868280)) (node (node (lf 7969822186296669536392) (lf 14630559834) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 119311441666201) (lf 3277107)) (node (lf 18143888220177) (lf 1441187618644951072) (lf 15101304993) (lf 3375473)) (node (lf 11342766217) (lf 15772377291) (lf 1135037413930598572) (lf 100066027552796))))) (node (node (node (node (node (lf 2617319431) (lf 119857237147676) (lf 2617319431) (lf 2617319431)) (lf 12416524425) (lf 7315529805) (lf 876647)) (node (node (lf 7674638256168252850312) (lf 128655075131446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878470707) (lf 119861130461395) (lf 1711436585662906428)) (node (node (lf 50029859676187) (lf 133055537627226) (lf 50029859676187) (lf 50029859676187)) (lf 101717107875993) (lf 136903761928345) (lf 3424567)) (node (lf 53330676293661) (lf 106115288670369) (lf 1859683) (lf 3506547))) (node (node (node (lf 1400973) (lf 119857371365406) (lf 1400973) (lf 1400973)) (lf 3288703019) (lf 5436465223) (lf 1666395641519816754)) (node (node (lf 99516339658901) (lf 133053390143546) (lf 99516339658901) (lf 99516339658901)) (lf 4094107701) (lf 14295916693) (lf 3187075)) (node (node (lf 1286173) (lf 16241279077) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 120410617757850) (lf 3522881)) (node (lf 106113677893785) (lf 1876181) (lf 7047274535) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 53331750412361) (lf 68727329415221)) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501828646) (lf 119311441649815) (lf 3178773)) (node (node (lf 6936696433977169445004) (lf 16643981424) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311917) (lf 123709890977949) (lf 3359063)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 1049465172316979368) (lf 15369109520))) (node (node (node (lf 13892968591) (lf 15436464230) (lf 13892968591) (lf 13892968591)) (lf 62126769446953) (lf 1008921229322191048) (lf 66528306077753)) (node (node (lf 101715094462601) (lf 119861129461846) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 66526963769417) (lf 3260709)) (node (lf 1318945) (lf 139100905906333) (lf 9298167940976408625308) (lf 3490145)) (node (lf 126455515512999) (lf 58829979639883) (lf 1941613) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 128653330300956) (lf 2617434119) (lf 2617434119)) (lf 1342130966025822242) (lf 100344827939109294114947084) (lf 7584194665)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 92487031319405306755432466) (lf 1744981) (lf 16980549821)) (node (node (lf 50031738740763) (lf 126458870415456) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 1794139) (lf 3277113)) (node (lf 53330676293649) (lf 581699) (lf 128658297356515) (lf 3342709))) (node (node (node (lf 1663119) (lf 128653464518686) (lf 1663119) (lf 1663119)) (lf 4094042157) (lf 5302214671) (lf 134706483716275)) (node (node (lf 116560313417877) (lf 117660629778496) (lf 116560313417877) (lf 116560313417877)) (lf 12416622771) (lf 16443482325) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 16912449637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103366643761306) (lf 68725987057755) (lf 3293509)) (node (lf 123708011454621) (lf 43435608825863) (lf 128108608413863) (lf 3383707))) (node (node (node (lf 17043571204103) (lf 16643981347) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 62128917192781) (lf 112434676543674628493180980)) (node (node (lf 117659959230615) (lf 16241279043) (lf 117659959230615) (lf 117659959230615)) (lf 101717107957927) (lf 118761685827734) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 138555109113976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 121510733389981) (lf 3539287)) (node (lf 1482925) (lf 99135754527527676485877768) (lf 59930564976683) (lf 133050571571216))) (node (node (node (lf 79724190736521) (lf 16644423800) (lf 79724190736521) (lf 79724190736521)) (lf 97318524526737) (lf 1008921229187940496) (lf 1693419988130136120)) (node (node (lf 101715094446217) (lf 126458199326806) (lf 101715094446217) (lf 101715094446217)) (lf 35737953542169) (lf 123709622509781) (lf 3211559)) (node (lf 53328528793629) (lf 9298010295745849426076) (lf 1585320401323098192) (lf 3260771)) (node (lf 3288670247) (lf 13893214411) (lf 68727060930605) (lf 10201464856)))) (node (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 12550774955) (lf 14832771277) (lf 7584161841)) (node (node (lf 5570224147) (lf 117660227125306) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 7852466261) (lf 2072825)) (node (node (lf 12550643867) (lf 136354475212896) (lf 12550643867) (lf 12550643867)) (lf 7084382990303170461848) (lf 1558296054712582170) (lf 3506491)) (node (lf 123705863954589) (lf 630857) (lf 860261) (lf 3424633))) (node (node (node (lf 909820593553129612) (lf 138549069316126) (lf 909820593553129612) (lf 909820593553129612)) (lf 11879686315) (lf 114912858300559) (lf 134156727894194)) (node (node (lf 47830836387863) (lf 15369502784) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 48934106587159) (lf 3350935)) (node (node (lf 103914386186381) (lf 133056342933606) (lf 103914386186381) (lf 103914386186381)) (lf 35738222026797) (lf 51133398229021) (lf 3293511)) (node (lf 8265006124671624773776) (lf 127007486189767) (lf 127558852591782) (lf 11678122000))) (node (node (node (lf 10671497359) (lf 12886327360) (lf 10671497359) (lf 10671497359)) (lf 96768768688270) (lf 62128917192721) (lf 139104664576213)) (node (node (lf 48932092846101) (lf 13825253454) (lf 48932092846101) (lf 48932092846101)) (lf 101167352135846) (lf 66526426882133) (lf 3359007)) (node (lf 1288047087694594062) (lf 103916399599773) (lf 139103322218701) (lf 3440987)) (node (lf 1368103) (lf 13490512009) (lf 130307900137643) (lf 86871619387416))) (node (node (node (lf 114908697043081) (lf 12214362166) (lf 114908697043081) (lf 114908697043081)) (lf 106114751766673) (lf 63228026200147) (lf 16712114361)) (node (node (lf 6789122479188201341064) (lf 136353804124246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 136904298930391) (lf 3309867)) (node (lf 35736342749201) (lf 1441187618913452080) (lf 12986944727638820388896) (lf 3309933)) (node (lf 7046766601) (lf 129207314800843) (lf 139104127639757) (lf 86871887822876)))) (node (node (node (node (lf 109962438246537) (lf 105563719991326) (lf 109962438246537) (lf 109962438246537)) (lf 15772016811) (lf 15906480269) (lf 1990771)) (node (node (lf 1220629) (lf 15369453626) (lf 1220629) (lf 1220629)) (lf 133053390700723) (lf 7852433429) (lf 2040001)) (node (node (lf 14698143899) (lf 15704342629) (lf 14698143899) (lf 14698143899)) (lf 1414163272303001642) (lf 120410684874907) (lf 3408193)) (node (lf 106113677910161) (lf 1745097) (lf 1908965) (lf 3187075))) (node (node (node (lf 11611021453) (lf 12885426211) (lf 11611021453) (lf 11611021453)) (lf 12685025453) (lf 114363102445710) (lf 68727597867123)) (node (node (lf 30238650327047) (lf 133053792796736) (lf 30238650327047) (lf 30238650327047)) (lf 16443220149) (lf 1540279456911376406) (lf 3547567)) (node (node (lf 103914386137229) (lf 133056611369066) (lf 103914386137229) (lf 103914386137229)) (lf 68723570860077) (lf 68725987057693) (lf 3342667)) (node (lf 417827) (lf 126457663258823) (lf 66528037642313) (lf 113259361976336))) (node (node (node (lf 113810124972175) (lf 14631157850) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 114912858284177) (lf 9298262528114529304756)) (node (node (lf 84122774184073) (lf 13825343566) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 66526426882121) (lf 3522847)) (node (lf 87971601793174) (lf 106115557073053) (lf 139103053652125) (lf 3375457)) (node (lf 127005338443943) (lf 15638143177) (lf 1062978719843958954) (lf 105563317338136))) (node (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 120410953392339) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 15369715802) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 136903762043033) (lf 3309875)) (node (lf 35736342732825) (lf 12953559225) (lf 15101272273) (lf 3457393)) (node (lf 15637749927) (lf 1053962173398221003) (lf 1135037413527748780) (lf 102265050841116))))) (node (node (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 5436448781) (lf 876623)) (node (node (lf 7674638256168252833928) (lf 12214730806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610002451) (lf 133055269994707) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 9150593986187843240136) (lf 3506487)) (node (lf 35736342700049) (lf 12953526449) (lf 106993846205060452603936802) (lf 3539315))) (node (node (node (lf 1663117) (lf 123155906297886) (lf 1663117) (lf 1663117)) (lf 4094009387) (lf 44535523106831) (lf 1666395641519685682)) (node (node (lf 117108525703317) (lf 136351925076026) (lf 117108525703317) (lf 117108525703317)) (lf 3825639445) (lf 14832836821) (lf 3195139)) (node (node (lf 51129237069845) (lf 16242221170) (lf 51129237069845) (lf 51129237069845)) (lf 103916399583387) (lf 1810525) (lf 3547567)) (node (lf 123705863938201) (lf 125358554317000) (lf 6913024071) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 62128917192783) (lf 68727597867093)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828630) (lf 118211661586583) (lf 3277077)) (node (node (lf 8117288054694580748428) (lf 16912449648) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 139103053766869) (lf 3408215)) (node (lf 1417385) (lf 5973352521) (lf 1117020815994978472) (lf 126453501706256))) (node (node (node (lf 113811198828687) (lf 15704899690) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446929) (lf 941365585509941392) (lf 66528305946681)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023607) (lf 53332287234073) (lf 3309861)) (node (lf 18144022470681) (lf 9298023808194401697964) (lf 1843297) (lf 3514795)) (node (lf 126456052383911) (lf 12175328513094859710530) (lf 68727060930667) (lf 15369175064)))) (node (node (node (node (lf 4764917767) (lf 10469900316) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 14027432139) (lf 7584194641)) (node (node (lf 5570207763) (lf 105565599039546) (lf 5570207763) (lf 5570207763)) (lf 102816619602099) (lf 6241820755) (lf 16980484317)) (node (node (lf 10671595675) (lf 128657893703776) (lf 10671595675) (lf 10671595675)) (lf 106115288604825) (lf 51133398278171) (lf 3359035)) (node (lf 88521357631641) (lf 614467) (lf 133056343867619) (lf 3252619))) (node (node (node (lf 1400987) (lf 10604118046) (lf 1400987) (lf 1400987)) (lf 3288702989) (lf 5302181903) (lf 134706483585203)) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 14832803989) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 16913309820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 102816283967642) (lf 53332555816989) (lf 3342661)) (node (lf 106113677861009) (lf 56629748359175) (lf 127008828350631) (lf 83572547584016))) (node (node (node (lf 43432789811215) (lf 16912449571) (lf 43432789811215) (lf 43432789811215)) (lf 96218744414351) (lf 53331750395921) (lf 112434676557187076642734132)) (node (node (lf 117659959279767) (lf 117661569302606) (lf 117659959279767) (lf 117659959279767)) (lf 101717107957911) (lf 118211594469526) (lf 3391773)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 139103053766813) (lf 3342681)) (node (lf 1876141) (lf 14027399367) (lf 7181459531) (lf 136349106503696))) (node (node (node (lf 97316511015049) (lf 16912859260) (lf 97316511015049) (lf 97316511015049)) (lf 106114751783081) (lf 1728595) (lf 1693419987324829752)) (node (node (lf 119307280490633) (lf 128657222615126) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023605) (lf 136903762043093) (lf 3309863)) (node (lf 18144022437905) (lf 9298023808193998979228) (lf 1585320401323098144) (lf 3309923)) (node (lf 3825541159) (lf 129207314784459) (lf 68726792233005) (lf 133051108442136)))) (node (node (node (node (lf 92919001391241) (lf 11678236702) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 15906513101) (lf 7583965233)) (node (node (lf 3422773267) (lf 119859250413626) (lf 3422773267) (lf 3422773267)) (lf 102266796671155) (lf 5973385237) (lf 2072801)) (node (node (lf 14698127515) (lf 138553498501216) (lf 14698127515) (lf 14698127515)) (lf 9150449853405433594024) (lf 1558295504352788506) (lf 3522875)) (node (lf 88521357598865) (lf 696393) (lf 893029) (lf 3449251))) (node (node (node (lf 1155085) (lf 1425443) (lf 1155085) (lf 1155085)) (lf 12684992683) (lf 114363102478534) (lf 134156727763122)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 12416622741) (lf 1540279456911474758) (lf 3449251)) (node (node (lf 121508719730843) (lf 136354877866086) (lf 121508719730843) (lf 121508719730843)) (lf 35738222026781) (lf 68725718605853) (lf 3342663)) (node (lf 8265006124671490523280) (lf 127008023060679) (lf 127008761233574) (lf 100065222246416))) (node (node (node (lf 11745239183) (lf 1425475) (lf 11745239183) (lf 11745239183)) (lf 96768768655502) (lf 123709085573325) (lf 139104664576181)) (node (node (lf 84628054144109948558278664) (lf 15369617486) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101167352135830) (lf 53332287348809) (lf 3408159)) (node (lf 1288047087694561294) (lf 139100906021037) (lf 123709890863261) (lf 3490139)) (node (lf 56628540153895) (lf 14564335817) (lf 129207851638955) (lf 11678187544))) (node (node (node (lf 114910844559501) (lf 113261912113206) (lf 114910844559501) (lf 114910844559501)) (lf 106114751733905) (lf 63228026216531) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94300641436780481642561560) (lf 123709622509721) (lf 3326251)) (node (lf 53328528793617) (lf 1441187618913452064) (lf 15101305049) (lf 3244399)) (node (lf 11879653543) (lf 14698537163) (lf 139104127639725) (lf 10469269532)))) (node (node (node (node (lf 109962438312073) (lf 10603749406) (lf 109962438312073) (lf 109962438312073)) (lf 15772115115) (lf 8707854109071898132620) (lf 64329148555315)) (node (node (lf 15944596496403) (lf 126456320278586) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 14564368595) (lf 1843393)) (node (node (lf 120409073901723) (lf 15705350250) (lf 120409073901723) (lf 120409073901723)) (lf 1414163272303001626) (lf 120960977617098) (lf 3440961)) (node (lf 123705863954577) (lf 1876169) (lf 1941733) (lf 3219847))) (node (node (node (lf 13758505101) (lf 13825064995) (lf 13758505101) (lf 13758505101)) (lf 15906250925) (lf 113813011087502) (lf 66528306159701)) (node (node (lf 47832447049751) (lf 136352327729216) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 1540278906820018198) (lf 3383707)) (node (node (lf 121506572181645) (lf 136355146301546) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860061) (lf 123709890978005) (lf 3375437)) (node (lf 811043) (lf 126458200129735) (lf 66528037642281) (lf 117657408552976))) (node (node (node (lf 113811198713999) (lf 15033811040) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 123709085573265) (lf 9298276040562678857908)) (node (node (lf 101715094462613) (lf 133054732320846) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 66526426882073) (lf 3178789)) (node (lf 87971601793166) (lf 139101174472877) (lf 9298167940976811344076) (lf 3408225)) (node (lf 127005875314855) (lf 14564270217) (lf 129758144315562) (lf 113259898847256))) (node (node (node (lf 7674566190327676371080) (lf 12214640694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 133605092925651) (lf 68727329366109)) (node (node (lf 7969822190145161560200) (lf 126458467762266) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 123709622493337) (lf 3326259)) (node (lf 53328528777241) (lf 106115557105825) (lf 123709622460577) (lf 3359091)) (node (lf 12416589993) (lf 1679437) (lf 925803) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ca4a7c4830991 0x99c42a45f38b2e 0x180c46c49518f6a 0xf5c1d349538c02) (w 0x10fc21e83eb12ab 0x10fc1e7843a92af 0x2194300886892b3 0x25763d686d492b7)) (q (w 0x25860a9895f8e36 0x177c1dc821d12b5 0x259627487e892c7 0xde24b3c7ad0e35) (w 0x1fb24b4c15312be 0x25ae4a2891109d2 0x10ea4b6c10d02a5 0x25c602f896f88b2))) (q (q (w 0xdec392c6bd0e49 0x24dc4b2890c92e7 0xdec35d872292cb 0x1e5c3ca49758db6) (w 0x17624bcc71f12ef 0x22624bdc62b07f2 0xf5c285497d821a 0x176421b862b0992)) (q (w 0x195434486970d2a 0x26062c585b092ff 0x177a4bfc3f912fd 0xe9c1f589838056) (w 0x255e26484fb12ae 0x255a4c2c4fb074d 0x195434485a112f6 0x25ee3cb876092af)))) (q (q (q (w 0x19b42b989878f2a 0x262e0bc85729313 0x19a24c6c6011055 0x43444f45bb8b76) (w 0x25743ae498f91fe 0x264e4c581571323 0x1e424cac601105d 0x255c4bf49978f5a)) (q (w 0x25fe3d6875c92af 0x1d74387c7ad0e1d 0x1f1a4cdc3211333 0x1eca4cec93308aa) (w 0x1b9a4cfc82f08aa 0x26860e2872d0eb6 0x1e5c38f49a38732 0x19b44bc837a934b))) (q (q (w 0x26a63008864934f 0xe9c1f5868912c5 0x24324b1c5a10766 0x255a4d5c9110c02) (w 0x216a4abc65512c6 0x16c40fe81d30426 0x258e2d083b50b6e 0x258c4d6c60111d9)) (q (w 0xe9c2ed88f10cae 0x17642d0865507d6 0x1c024b1c68912ae 0xfd428f4997932e) (w 0x258c2c589ac935f 0x171a4abc95711e2 0x10dc1ec896383fa 0x1a541dc85b70b62))))) (q (q (q (q (w 0x26ce30089309363 0x24ec2d088ef1362 0x120c28f49b192ae 0x26de2078954936b) (w 0x132401689b9887a 0x26f61f683a69377 0x16c44d949bf8766 0xe9c016843d07b2)) (q (w 0x16844d889bf07da 0x255c477893b0caa 0x26ce016843c9363 0x1f24416818d1325) (w 0xe9c28584590186 0x10dc025844107ae 0x134405789bb087e 0x18ac1dc84c9099e))) (q (q (w 0x243c47789b10b1a 0x1a5c34a85a112ae 0x78443349938caa 0x16e44d8c8850b6a) (w 0x19b4334893105ce 0x1d8435b87950b76 0xe9a4ddc18d0ae6 0x1f244dfc45908ba)) (q (w 0x168421b84411376 0x88c0e249bb8c76 0x1ac40ef86e703a6 0xe64442872d05b2) (w 0xb7417382ef0b7a 0x11c4057893103e6 0x12f42dd866d0cd2 0x1adc3a28795096e)))) (q (q (q (w 0x15cc3ae87610d7e 0xffc22c87c9031a 0x168422083cf074e 0x247446488470c76) (w 0xe9a0f9c3a909b2 0x24c401b83b5083e 0x1e5436185bb00d6 0x1d843b186b70d72)) (q (w 0x16840c682670ae6 0x17c43340378c76 0x136401b806b8f92 0x115403540378096) (w 0x26ec0f9843b006e 0x1a2c344851f1202 0x136449d86570caa 0x1a5c4878695127e))) (q (q (w 0xed44de40379326 0x19542d086011262 0x57a035c0371276 0xb9c4d841f38062) (w 0x1e542dd866d1262 0x6342b987610d6e 0x110422e83d90f92 0xb41f6843d074e)) (q (w 0x19b2238c63b0b42 0x1ac23846b1930e 0x136449d8655006e 0x1a5c4878695127e) (w 0x1d742b940379326 0x1d140bc84410d7e 0xa425b882d0876 0x26ec29183a9023a)))))) (q (q (q (q (q (w 0xdc237848507ee 0x24ec49f890f09b2 0x195434586970d2a 0xefa01bc9930966) (w 0x162c035c43f12b2 0xfe42ef85d90056 0x1a2e300893688e3 0x12cc23846c3928a)) (q (w 0x1b7635e86dc88e3 0xca23b1c21b04b1 0x18043e34795852a 0x1a242388992930f) (w 0x14bc4074037806e 0x185c2b944719206 0xea421f499386f6 0x26ee05f896c9363))) (q (q (w 0xcdc40749bd82f2 0x270e30089109383 0x271640b821b1035 0x271e44f86011145) (w 0x22ec4e4c601116d 0x273634c80371397 0x7f40e9821310a9 0x27341da85b10b6e)) (q (w 0xfac1d385db0cae 0xdc45c86890bb2 0x27362d086550d32 0x22ec4e6858b1391) (w 0xde34c80371172 0x27262ff86051265 0x5e44e6c10d02a9 0x26e64dc843e939f)))) (q (q (q (w 0x274621f80290a45 0x81c16a49d387ee 0x5e40ba87c293ab 0x276622f843c93af) (w 0x58a4edc19f02c1 0xb9c16249dd818e 0x278619c837493bf 0x1a0a15cc2b90cbd)) (q (w 0x13324f1c6490676 0x177a4f2c3cf07ae 0x55a4f3c255005a 0xa5a4f4c1730166) (w 0x1c3c38d49eb855a 0xce41bb831d13db 0x127c4db49ef82f2 0x27ce0f085b293e3))) (q (q (w 0x27d61bc895f02ad 0x1d7a4fbc30b03a5 0x5824fcc7a30f4a 0x30c0ae49fb8186) (w 0x27fe40b885b13fb 0x2142500c06702bd 0x1afc3d04a0380c2 0x281e3b38764940b)) (q (w 0x282e2b88a098e46 0x1b5235bc6b70e09 0x26442b846d5940a 0x1e8c3d2871c941b) (w 0x1d42508c379141f 0x28563ae8a138f5a 0x1c4250bc6bb0e29 0x286636b87118f4a))))) (q (q (q (q (w 0x1e8250bca170ead 0x282c1bc4a1b9426 0x1b1c3bc86e4943b 0x10da050c0a1038a) (w 0x15441d346c78772 0xc3c4fb45558aaa 0x152c1f4852293ef 0x26162788984943f)) (q (w 0xe9a510c06311a5 0x1eb43804a2388ae 0x289e4bc866c944b 0xb24514ca250e35) (w 0x28b613e831e9457 0xb24517c6bb0e0d 0x1e5c3a44a318db6 0x12f451ac6d91467))) (q (q (w 0x28e63d68744946f 0x95251dc6b70db1 0xb9c47a4a3d8422 0xb6a51fc8ad10f2) (w 0x152c1d34a4183c2 0x21e426c888a8a97 0x28e43ae4a4390fa 0x1e8e3d287a2948b)) (q (w 0x1d1235dc6bb0db5 0xb9c48a4a4792ce 0x1b82524c87d1162 0x1c2e0e2870b0f3e) (w 0x2232525c06302bd 0x19c12a4a4d8d2e 0xa3435686fa949f 0x23ac0e946ad8dca)))) (q (q (q (w 0x294639483988dcb 0x2082529c92f03a5 0x22aa52ac82f0c06 0x296645d8a578c06) (w 0x1ad60e286b50dd1 0x1ba61cc82a71341 0x9624d0c06504b1 0xfdc2914a5b8052)) (q (w 0x297e030815e94bb 0x166c530c5a10c69 0x2996017832894c7 0x28241bc4a678656) (w 0x29ae10d825094d3 0x46c536c06102c5 0x29c610d85de94df 0x1c0a539c06702c5))) (q (q (w 0xb2c18f8a758e22 0x29e62c585da94ef 0x1d4a3a0c7ad0e81 0x29f63a38a7b8f4a) (w 0x10f453fc02d086d 0x2a0e1fb851e9503 0x20bc542c5ff1059 0x2a260f085b4950f)) (q (w 0xcc545c1e104b1 0x10f421d83bf151b 0x18244104a8f80ca 0x181c4164a919056) (w 0xcdc40a4a939042 0xcdc4054a958672 0xcdc452489f913e 0x86412c4a979022))))))) (q (q (q (q (q (q (w 0x1fe41a3886e9533 0x2a764ba81569537 0x23e254fc2b10159 0x18ca550c807020a) (w 0x952551c59b0b42 0x2a9e0328aa58432 0xfac10985f90bb9 0x1814300893a8bbb)) (q (w 0xf5c207846c9553 0x1df2555c43d087e 0x17fc43346b98d72 0x177c2c8477d90d2) (w 0x13644364aad8062 0x14dc47c4aaf90b6 0x177a558c807122e 0x17f2559c2370486))) (q (q (w 0x11b255ac59f082e 0x1e0a55bc39d0742 0x2ae638987838f2e 0x1c6c55dc7ad0efd) (w 0x30c0c7815c957b 0x71c0e68316957f 0x1a1450783769583 0x1c0a562c3471587)) (q (w 0x1dfa563c7810f4a 0x110421e4a05940a 0xab415a832a9593 0x1e4e3d187929597) (w 0x2b361bb89ed063d 0x1b7c567c79d0d45 0x19b2568c1c50002 0x13a43364ad38c7e)))) (q (q (q (w 0x2b5e31e883295ab 0x2b23c0c7a50f01 0xf7c00e4ad98956 0x2b5e56b883495b7) (w 0x1a8e35286a30001 0x19ba352c63d0c4d 0x1fc24cbc2c9132e 0xc8256ec2e505ce)) (q (w 0xb9c42a4adf93da 0x1af438b4ae190a2 0x1c5e1758ad48d7b 0x1e822c7c59b0b1d) (w 0xc42f14ad58e1e 0xfd421f4ae3805e 0xac01685e295cb 0x754105825895cf))) (q (q (w 0x2bae10d825495d3 0x2072576ca750589 0xa143144aef85ce 0x151e2a3854a95e3) (w 0x8f412a454b8a3e 0x7dc12a4af3846e 0x2bde142831e95eb 0x1c1638289a506ed)) (q (w 0x238a39dc79d0e75 0x254443449a58c7a 0x2bee0ea82c895f3 0x22fa57ec5e70d0d) (w 0xf441de4aff85d6 0x1332580c4cf0996 0x2c162798b038766 0x10fa583c4830a49))))) (q (q (q (q (w 0xa421d4b098772 0x2c362a083a69617 0x57a587c33f0ffd 0xe9a588c255005e) (w 0x19c21d4b13894e 0x2c5e2088520962b 0x133258cc1cd04f5 0x13cc1d349f193e2)) (q (w 0x1dfc3114b1b89da 0x12841d3477f8d7e 0x2c3629f8b0c963b 0x10ea58fc57b02bd) (w 0x96258fcb1f0062 0x116c5114b21843a 0x2c8e033843e9447 0x1a1a0f2c1f903c9))) (q (q (w 0x1ca235fc6bf0f42 0x2b3e1cc8001159e 0x2c96020835d0289 0xb6a593c05502bd) (w 0xa541974b29852a 0x16362cd858c9657 0x15ba596c3d10775 0x11542b94a6994d2)) (q (w 0x2cc6018843e965f 0x10da599c4ad0c65 0x1ab40e24b3587ea 0x2cde13982548d5b) (w 0x54c59cc9910add 0x2c5e58b85249677 0x18e259ec0b502a5 0x16bc2c74b3f852a)))) (q (q (q (w 0x2d0e3d286d69683 0x4e00982f501b5 0xbd61ec83cf0b69 0x132a5a2ca190641) (w 0xc428f44f589ea 0x28ec0ab4b478a42 0xd1c1bb4b49858e 0xacc317865a9697)) (q (w 0x289e51383768c5f 0x1afe28886bf0ea1 0x15ca5a6c3d5003d 0x2d4625e8b4f948a) (w 0x25b45a1cb430ea5 0x145a5a9c10d0a2a 0x1e143a986230b9e 0x1b6c36b87670f4a))) (q (q (w 0x140c27f83a696ab 0xacc15e83288a07 0x2d664c8857296af 0x13c2248b5b82aa) (w 0x2d7e081815296bb 0x14525b0c3b9099d 0xdc31b4b638a5a 0x2bd657a825896cb)) (q (w 0x2d9e34f869706dd 0x15ba585c0311615 0x178a50ac513142a 0x145c2c283e3005e) (w 0x219c3c287530c46 0x1b5c5aa87670f4a 0x19aa36dc1010db6 0xb5c16e837b0c2a)))))) (q (q (q (q (q (w 0x1e443c2862704fa 0x1d5c3d687670e36 0x81400e4b558ea2 0x160405380f701f2) (w 0x1fe4511857d08be 0xf8c29b843b12b2 0x21445aa85170a26 0x12c3eb80af017e)) (q (w 0x1b6c0aa8b3d02a6 0x21a4437886d0c7a 0x218c42f86970d36 0x1cf236dc10108ee) (w 0x41f386b30e32 0xfac2fa85d896ab 0x2dae02e843c96d3 0x18d25b6c19702c1))) (q (q (w 0x19442e34b6f852a 0x28be517874a96e3 0xb1a5b9c32b10a5 0x25ec2b74b759476) (w 0x28d40ab47498e92 0x2d640a9497b8976 0x28de51b815296b3 0x43c3fc4b77817e)) (q (w 0xec01a4b79902e 0x2df610f8b2a96f7 0x1fe25bfc4450ae5 0x1cbc1cc4b8186b2) (w 0x2e0e07c87d68e5f 0x1c025c2c0c50fad 0x18c0b1470192fe 0x2e1e507868692ff)))) (q (q (q (w 0x217a5c4c063087d 0x1d9c3a54b8b8d36 0x2e360cd80cc8e97 0x1c225c7c16502bd) (w 0x6c42c147098e4e 0x2e4e34a8aae9723 0x1d943b387a90d0d 0x2e5619f831e8ecb)) (q (w 0x78a5cbc60310d1 0x162c5b885b305a6 0x2e640e385fc9733 0x12a443183a10996) (w 0x162c31986550c72 0xfe41dd4b9992b6 0x2dc45cdc5e30b62 0x17f42c581c70476))) (q (q (w 0x195443183a11732 0x2dc64ad858b0c66 0x205a5ccc3bd0991 0x10da5cec7b500ba) (w 0x26440aa4b9f877e 0x11540bb8ba18ae2 0x16440b87b5021a 0x214c21d804b00c6)) (q (w 0x77c10f82969747 0x197c2e18ba58b66 0x18e42f182b303a6 0x17e44ad858b0c66) (w 0x2dc41d384130bea 0x5e440b4b7190c6 0x2ea605f8152974f 0x1ca25d5c1b10fad))))) (q (q (q (q (w 0x1ca61cc876b0f3a 0x1e2a5d6c3e30d7d 0x19343968baf8eb6 0x7fc16c4bb18732) (w 0x2ed60ef85b29767 0xa4431a4bb78b86 0xbc2914bb98ca6 0x2ef630188589777)) (q (w 0x121420984170d8e 0x256c4318bbf874e 0x2ebc39a4bc196e2 0xaac00783b10c96) (w 0x12dc25d844708a2 0x1e843a3856d0d02 0x1d4c3d687a50eba 0xf8c28886bf0ea2))) (q (q (w 0x17f442d823b0bc6 0x2f041d0848d08fe 0x218442b850d0a5a 0x11bc2f2861d10c6) (w 0x256c2c585a316e2 0x1cd633e866110d2 0x10643a9cbbb0bc5 0x2ebe24083a70826)) (q (w 0x1cd45ddc85d0b16 0x2dc434a886f12b6 0x256a39acb8b10c6 0x2dc4431850d177e) (w 0x5940a787f8977f 0x113420685710252 0x1e243bc872b0732 0x1e8434082ab0c96)))) (q (q (q (w 0x1d443d6873f0eba 0x178c1f185110d7e 0x8ec121824509ae 0x129425085fd10b6) (w 0x2efc1d0848d08fe 0x187443088570a5a 0x256c2c5846f0bca 0x21bc39a866110d2)) (q (w 0x2e2c4318b710d2a 0x10365d7885c8253 0x162c5b888630252 0xa440f1412992b6) (w 0x12362e381d30b66 0x1afe0e4858b1749 0x2e6a39acbbf10d1 0x1cfe0e3823b0b8e))) (q (q (w 0x1eb4220875d0ad9 0x12dc10f87451746 0x1afc0fe85b70752 0x178c4348863091a) (w 0xeec2d84b8b8b16 0x2ef41fc8b8a9737 0x2abc42d886908de 0x11fc39f84a30c6a)) (q (w 0x162c0948b710e6a 0x15ca5c5c86312b6 0x11040a3875d02ca 0x10ec01780250f5a) (w 0xea425b802b0e8a 0x178c35f81fd0b6e 0x162c24683f90b16 0x2e2c29787f9177a)))))))) (q (q (q (q (q (q (q (w 0x216c55786350e7e 0x11fc25284a30942 0x2dc423788630e6a 0x4a4434895b0b16) (w 0x16c44b185b6891b 0x2dc42468bba8d7f 0x2ef2246c86312b6 0xaf419547458772)) (q (w 0x1cfc34b85fc8f5b 0x217c3a287350742 0x218c2c586bf091a 0x1034094895b10d2) (w 0x256c2c58b7110c6 0x1036015843a8253 0x1712246c3f90bc6 0x1cb41cc45c583fa))) (q (q (w 0x18e4159865e8e5b 0x1a6442a47358c66 0xbcc0be83768e7f 0x5e40c68b9c8e8b) (w 0x6145bc89fe92c7 0x27fe259816502f2 0x4340828b8110a5 0x1d5e3b3875696e3)) (q (w 0x1d425bcc1210a49 0x2fc163475192ce 0x2e0610f885292cf 0xcb2258c0a70961) (w 0xcc2ec4b8b843e 0x2e125d1c5db173b 0x2e1642a8ae105e6 0x26ba5d2c97906ed)))) (q (q (q (w 0xd341954baf8a7e 0x29e42c58b9c9777 0x2efe094895b173b 0x13225e0cbbd10d1) (w 0x2b543424bc38772 0x2f1e0148160978b 0xbcc5134bc982ba 0x19662d08658944f)) (q (w 0x197232dc5a10cb5 0x168415c465d8b42 0x197e2d0865e8573 0x17f22e3c59d0b8d) (w 0x167c2fd45fd8b3e 0x2be61b88af88bf7 0x832317c5a10c5d 0x1664326420d8376))) (q (q (w 0xf9e1c783e68c9b 0x192a327c5990c9d 0x6f4146464b8b32 0xa2e0de828a851b) (w 0x11ea2f8c5970be1 0x6e40ec447b8722 0xec61c683b083b3 0x16222c3c1bf0b0d)) (q (w 0x18459041bf837e 0x2c7e0318b1e8b13 0x25aac38f16a9 0x1acc00046af8d5e) (w 0x1a9e35380008d67 0x2354c6a90001 0x1b7c0e240018d56 0x1b7e37081c48d57))))) (q (q (q (q (w 0x712370c6e30389 0x1cac1cc41c58dce 0xf3639c83cc8733 0x1b3a305c7770c15) (w 0x1e5c1e646cf8f4a 0x1b2e3b386ca879b 0x1b32368c7670da1 0x1c9c36946cd8e4e)) (q (w 0x1b8e3ce876a8da7 0x1baa373c79d0e61 0x1e7c35346eb8f3a 0x1b7e3cf86de8d4f) (w 0x1b82354c78f0d51 0x1de43b646e18f1e 0x63bc80008e4f 0x1aba1ccc7790731))) (q (q (w 0x1d6c39646af8eb6 0x1bc638c86f08e57 0x1bfa37bc7190ded 0x1c6435946ff8e32) (w 0x161e1c985868d67 0x161a0dfc393037d 0x164c0df45878b26 0x16462cd8590837f)) (q (w 0x2ab2317c4a30c5d 0x5dc5ae4719805e 0x137426a872a8e5b 0x10da398c4b709ab) (w 0x41c5ca47398752 0x1d9e16789ea8eb7 0x1f5c40b810d1679 0x1dae0b281a7032a)))) (q (q (q (w 0x2d2a3b6c33706ed 0xbcc1bd477785e6 0x1e3e39283788ef3 0x219237ec6af0df9) (w 0x4440a447978c0a 0x1e7e0828ba88f3b 0x18e23d2c4a11665 0x205a556c6350946)) (q (w 0x2d0c28b4b3382aa 0x2e561a286b496bb 0x2f2e4a88a9b06f1 0x14525e6cbbf0ef9) (w 0x14dc08386871436 0xea435f4bcf867e 0x2f4e1dc8a8097a3 0x2aa5eacb8706f1))) (q (q (w 0x1dc25ebc14b0576 0x25e43374bd98d66 0x11bc31b497986f6 0x16e40ea85b497b7) (w 0x4644294bdd8752 0xddc3fc8bdf8672 0x30407c4be19696 0x286e50d851297c7)) (q (w 0x2d42898a7d0975 0x19aa5f2c47709be 0x2bc25f4be78c1a 0x205c35f815d0752) (w 0x188c08081050b0a 0x2fa643184770a26 0x2fa442d8bc31779 0x1e8451c8a131576)))))) (q (q (q (q (q (w 0x15ec42a8a9b0d0a 0x18f43fc85270d3e 0x21bc5e6886b10da 0x154c25084a710d2) (w 0xe9c2a8853f10ba 0x154634d895b10c6 0xcfc0838a1b0d09 0x284c55d8be89437)) (q (w 0x144a5dec7a11472 0x2fa6342875b0c42 0x2d425d8a4706f5 0x1f5c40b84df05e6) (w 0x69c0ca895110aa 0x291e0b281ab035a 0x1afc3b783a90e61 0x2f92398c5850b0e))) (q (q (w 0x6c440b87d7020a 0x2ef43424be5833e 0x21b431e8537068e 0x26a642a88691352) (w 0x2ef621f83a9097d 0x2a7438d804b1472 0x214457080bf06f6 0x29c0a44a9d90aa)) (q (w 0xde417983310fae 0x17942ec4beb86f6 0x188c34083e30b0a 0x284c55d87a30a22) (w 0x2faa5f6c71b0e3a 0x214a36dc1750db6 0xde45f583390222 0x2fbe0888a4a97d7)))) (q (q (q (w 0x278416e8be315c1 0x1f5c0538bef10a6 0x1b6c40b8beb030e 0x1a5c43788550ace) (w 0x1a7c2c1845f0f6a 0x1804398895a8db7 0x28e455d85330c46 0x1fe436d871b17da)) (q (w 0x2f0422f89511352 0xe9c42b88610b06 0x1724434855110c6 0x21bc31e869f08ee) (w 0x21b45e6886b0d2e 0x2fb44a883788db7 0x1fe454d853717ca 0x18f436d8165148e))) (q (q (w 0x1a7c34b885510de 0x2f34435886d08ee 0x284434246db90d2 0x1cc631e8537068e) (w 0x8ec2fe49a98302 0x17645f1c5e31423 0x2f0c219858f17cb 0xbcc5c14beb8992)) (q (w 0x2e0e42a82dd170a 0xcc4429879d102d 0xdec1ba89e102ea 0x16141dc86be8f3b) (w 0x1c6c55d862312b6 0x11bc2528b830f3a 0x25444d487f917d6 0x160c5e0845f0f6a))))) (q (q (q (q (w 0x21a42a88863074e 0x1a7c42a86db10b6 0x21ac34b886f0c7a 0x1f5a3cec86d179a) (w 0x1eac0d887250eee 0xd1c398868512a2 0x59431e88550a6e 0x2f045e9895a8eef)) (q (w 0x1b6c42d879d0b02 0x2dc25d46db8efa 0x25440c3837a8f3b 0x2164392845f0f6a) (w 0x18f433686030f36 0x7924d4c85505e6 0x214416b82db0d7e 0x2dc1d4827d0b0a))) (q (q (w 0x12dc3138623015e 0x1e4451c8abb0976 0x21bc179863d0cda 0x21b434f869710aa) (w 0x11dc27f87d709a2 0xe9c36d84ed10b6 0x13fe5e6886b10c6 0x1b6e2f8872b0ee9)) (q (w 0x188a5c1cbd90b0d 0xfd429145a78b4e 0x2fae4d7877c97b3 0x4845f6c29b05a9) (w 0x3fc00e81c903f6 0x1c0498b8297df 0x54c0aa86270c46 0xdec38d895d1576)))) (q (q (q (w 0x215c54e8bef05ba 0x40442a886b106e 0x5d430080938bfe 0x215428e811d102e) (w 0x21ac34b886f0c7a 0x117c4a887b5179a 0x11bc34f85510b06 0x1f5c43183a7094a)) (q (w 0xfd43be451d89be 0x168c04987d6953b 0x205c4ad89a902ea 0x2a74291811d0a3a) (w 0x25445f5846f094a 0xe9c5e0845f0f6a 0x1a7c42a886910c6 0x21ac34b886f0c7a))) (q (q (w 0x15442c1886d179a 0x2d1a049c4ff10ba 0x2a74291451d88fa 0x2e5c42c89a99616) (w 0x147442d80930b02 0x21742a88863074e 0x5bc59e409389fe 0x127c5f58bc0953b)) (q (w 0xe9c27f885d0126 0x27ea049c55110c6 0x14dc50d44ff8336 0x17b42f589a28aa3) (w 0x2e0e1fa8be49437 0x2f0629b810717d1 0x144a049c69b0125 0x1f5a5f2c1050a6e))))))) (q (q (q (q (q (q (w 0x69c42a89510ef2 0x1de60d58165035a 0x1caa5f4c7830ea9 0x74a298c76f0a62) (w 0x6145344bef90c6 0x9f416b8ae097e3 0xa144284bf385ba 0x15741d34bf590a6)) (q (w 0x1614314455d8ab6 0x11bc2884bf78bb2 0x195423f84b097f3 0x2ff60c5837697f7) (w 0x13224ffc9ff0fad 0x1dcc2f84bff8912 0x1dce0c589fe8be3 0x21524ffc3b70b61))) (q (q (w 0x162c39a4c018ee6 0x30162c585d89807 0x3002603c3b70999 0x11fc3194c018d32) (w 0x195c31a4c098caa 0xfec2914c0b8522 0x148a607c117181b 0x1cfa608c15f005a)) (q (w 0x45c2914c13830a 0x305e1ad81d2982b 0x27e634289f90add 0x30661bb8a090add) (w 0x218c601839d177d 0x307637781d89837 0x4a411d839b0bf9 0x307e2c58c050bc6)))) (q (q (q (w 0x30862db83d30b65 0xcb2611c1c703c5 0xcdc5f84c25869e 0xaf615e865e97e3) (w 0xcbc19682af0531 0x30a65068152984f 0xa5442882eb058d 0xa4c31a4c2b84fa)) (q (w 0x4541964c2d8cae 0x4045164c2f843e 0x99417889e09863 0x30d630c866a9867) (w 0x307c60d83e317f1 0x2f2e5e5885497f3 0x1d163fc8a9b0e89 0x2f2a60dc3310d09))) (q (q (w 0x1ed43fc88550302 0x2f2c3a28baa9797 0x300a3a2c77910aa 0x2eae4318c1f0a32) (w 0x2ffa61bc5850c45 0x299a61cc39d076e 0xa5416a4c3b852a 0x2b605680fe987b)) (q (w 0x30fe2a68549074d 0x17642f184191421 0x1b84379820c9423 0x44c0c88c108de7) (w 0x1d963b285709883 0x16ca621c53d067e 0xab414d4c4583c6 0x1ed2623c2db05b2))))) (q (q (q (q (w 0x2f7c54d4c49964e 0x13bc1d34bdf86f2 0x17042d84c4b89f2 0x27fe2e089fe989b) (w 0x313e2828501074d 0x2556253841512a9 0xdda628c4870a3d 0xfc460a4c538672)) (q (w 0x315619c8378982b 0x315262bc2990651 0x205a62cc85512a2 0x5c07e4c499892) (w 0xe741d0809298b7 0xcc418d8b7298bb 0xa5410b83288637 0x317e059815296e7))) (q (q (w 0x318620c84130a3d 0x18da631c415074d 0x2c9a632c6530526 0x5e43fc88170226) (w 0x1a7442a8951030a 0x4646244c6782ca 0x2a6c0c6817910a6 0xb7442a837513c2)) (q (w 0x21bc33d869d18ce 0x1ca40df4c4982ca 0x85c559832c8e53 0xc4c42a8bef17c2) (w 0x312434e82dd061a 0x1f2559c86f0cf6 0x12143194bef808a 0x27fe2c589fe9893)))) (q (q (q (w 0x319e0df86e30d55 0x2f0239cc3e30e71 0x6440af4bc1867e 0x205c3fc8c6980ba) (w 0x31ae080810d020e 0x284c25b87390a21 0xe8462847399472 0x16a4636cb831422)) (q (w 0x2e7e1fa8b9f086e 0x25544d7849f18a1 0x31c61dc85b098df 0x1ed4089805d02bd) (w 0x5fc0c488170ff2 0x26ba02ec16502e6 0x18c5994c73893e 0xfa46284c758096))) (q (q (w 0x31645c085de98ef 0x1c9421b8459082e 0x1df43b483b907d6 0x312c3b9856f12b6) (w 0x13445cb885910c6 0xe9a5c0c85510d2 0x10ec282850107d6 0x15bc0c589630fae)) (q (w 0x134443187390eba 0x1cdc1ca83b098b3 0x3c04886b316aa 0x12dc28885130123) (w 0x28e450983958976 0x3164220856d0eba 0x11dc2ff86010efa 0x20dc42b8b8110b6)))))) (q (q (q (q (q (w 0x21a42688b9710b2 0x2f2a39bc86b10aa 0x1b1c4aa8459182a 0x15bc3b4895b0e4a) (w 0x218c625877307d2 0x1a542688b9710b2 0x2e0634e885510d2 0x1ed42828c3f1881)) (q (w 0x6343eb87f9102e 0x218c02e818502f2 0x40408e8b3280bb 0x12c25b846f0a4a) (w 0x141621b843b0752 0x1b7451c83f518de 0x15bc3b4875d0efa 0x21745c0885b00ba))) (q (q (w 0x1a7443788550e6e 0x216443184d10d2a 0x1be202ec85f172e 0x10fa134c2690dbe) (w 0x2adc02c86df87f2 0x1be628683b917fe 0x1cde528873b07cd 0x193a39dc58f0bb1)) (q (w 0x161c31186290546 0xe6439587890ede 0x12dc04884ba9667 0x1e7626d879c8123) (w 0x31da5c0c0590875 0x26cc3634bcb8742 0x2f4c37c877c9367 0x2e5c42c895b10ba)))) (q (q (q (w 0x134c39b46f980ba 0x284c39c851109ae 0x16a401585e2982b 0xfe442c84370876) (w 0x19ea62ccb9710b2 0x31e61bd8c6f85ba 0x15c434086170c76 0x305438d875d0f42)) (q (w 0x179411d85fd07fe 0x31ee2e485d90bc6 0x1a1c080827d0635 0x1e8c28986290bd6) (w 0x1d7c5098abb182a 0x216442b88610eba 0x1643da431b88ee 0x161418d857108aa))) (q (q (w 0x218421d896318f6 0x11dc5cb885910ae 0xfe4434886f0b92 0x21545cb885918b2) (w 0xc6e3be86950d3a 0x205c60ac10f02bd 0x258c0c281790ff2 0x17f45fb496382ca)) (q (w 0xcb4195821704fa 0x1a1c198833910a6 0x134c39b83ff0bd6 0x144c080809109ae) (w 0x284c55d87a30a22 0x15c43ae875f1472 0x20dc42b886112c6 0x11dc437886910b2))))) (q (q (q (q (w 0x21641fc85c90b46 0x2e5c18d877d0882 0x256c34a869d10aa 0x217c42e86f910b6) (w 0x205a048c86b00ba 0x2c24025806302ae 0x1da436e877d07ea 0x133422080af0ae2)) (q (w 0x1dcc4ad83b917a6 0x1a7442a8b9710b2 0x55c08e88168637 0x1be623784b50a4a) (w 0x2fd23b9c3f518d9 0x18ec13e8ab305b6 0x12fc05786230c52 0x141426d87d70df2))) (q (q (w 0x1c9436e8a391576 0x10dc1d487690eba 0x21641fa843b0096 0x2e043da4505972e) (w 0x14142b886f988aa 0x2e7c3b985850b5e 0xfd421b8963076a 0x21544348b9710b2)) (q (w 0x216c43586950d3a 0x2f7c43745058636 0x18441b986869567 0x2ace4378be11566) (w 0x11742e0895118f1 0x105431183a70c76 0x1494291846f0942 0x1c9455d87a31566)))) (q (q (q (w 0x15c43b4875d0ebe 0x163c4b185050882 0x1df41fa87730b0a 0x21a442a80910636) (w 0x216443186950d3a 0x174435885f172e 0x2460808c7480bb 0x1b1a18dcc3f0a45)) (q (w 0x3c1d8450587f2 0x1a02007c4bb096e 0x2ace31e86690c1a 0x2ffa1cac4770729) (w 0x1cea5c0c39d0766 0x1dfa39dc3e30b46 0x1afc237875d0b0a 0xf5c4aa8beb0ada))) (q (q (w 0x256c1dc86c70882 0x2e5c42c886309a2 0x1dfe436886b0c7a 0x2aca5cfc4a718e5) (w 0x1d7c3b087a312ee 0x2f4c42c4bdf8ada 0x16455b4be1972e 0x55a5f5c3b917fe)) (q (w 0x18bc3494bf5815e 0x2b8419882d7099e 0xdec53482dd170a 0x16423689510bea) (w 0x1c9434c8c0110aa 0x15b45ef876910de 0x2fac268895507ae 0x21a402e886d10c6))))))))) (q (q (q (q (q (q (q (q (w 0x11045cb88590772 0x18be42f886b17c2 0x2546337861506f5 0x18bc5c2c3f91611) (w 0x18be4ad8b9710b2 0x177c17a8c230bf9 0xac062841508da 0x13a43eb89d300b2)) (q (w 0x19f43bf8bdf099a 0x174436886b10be 0x1b1c2208b090772 0x2e5c42c862f07ea) (w 0x244291477f90d2 0x1a3c4c1409187ea 0x15c43b486dd0122 0x1b1c2208b091802))) (q (q (w 0x2465cb885907ea 0x217c048877f10dd 0x2152048c95b0c5e 0x2acc437869912c6) (w 0x1e443d0856f10d2 0x216423b87390eba 0x1be45ef462f972e 0x1be65cb885910d6)) (q (w 0x1dfe1fa8b0b0a45 0x151c43786f910d1 0xfd421b83b50efe 0x21ac431862f10ba) (w 0x18be42d8b9710b2 0x40425b8c751361 0xfd44d7852308de 0x1a3c4c189588df3)))) (q (q (q (w 0x21544b186f90a8e 0x218c5ef886f0d32 0x21741fa87690dba 0x1d7451c8a13072a) (w 0x17242d184410ada 0x2e5c42c8857106e 0x216c435862f10d2 0x217c0488aaf12b6)) (q (w 0x1b1a02ec05d10da 0x18f4342409187ee 0x18be1ec86be8a8f 0x158202ec05d0ef9) (w 0x99435a4837873a 0x1e4c334496384be 0x2f7c30786130d02 0x188416349838c7a))) (q (q (w 0x2f7e05f815693a7 0x144239cc4770e71 0x172423b83950e76 0x260239dca131472) (w 0x256c5df85c1076a 0x2fde02e8b9710b2 0x2152600c3e30875 0x1e2c3254ba7974e)) (q (w 0x2fdc3be464b8e56 0xfac6024bf790da 0x27fc6048129074e 0x2c4a611c58b10c6) (w 0x18bc5f04c598822 0xee4431858b1302 0x1df45cb88590c5f 0x2f8602e8bf70cc2))))) (q (q (q (q (w 0x2e5c42c83f9183d 0x307e4ad805d0efa 0x12da636c62f0ef9 0x3124237839d17a2) (w 0x1d7451c80370c66 0x216c5cb885910c6 0x162c2e4850d0cc2 0x1236220848c97a3)) (q (w 0x21642c58bd10ada 0x10da5e8c77d172e 0x2efc1da898107b2 0x21745dfc77d07ea) (w 0x2e5c42c8be117a2 0x17460f8bf710be 0x12543254bd192b6 0xfe421d42ab8556))) (q (q (w 0x1a1c15586808c97 0x19846368aae8557 0x2f444ad8b9710b2 0x1765fb885f00ba) (w 0x306a4b7c3eb12dd 0xfac21b4bd18c76 0x25ce4b9876897c3 0x219a53fca7f1371)) (q (w 0x7cc21f4bf78c0a 0x307e1d98a809837 0x57a636c2af052d 0x104458e4c739616) (w 0x28e45098394963b 0x18da1cac56f0eba 0x256a5e8c32b17a2 0x1a1a5fcca1317f2)))) (q (q (q (w 0x1cec3ae4c798c1e 0x9f4314473b8ade 0x31f613e863498f7 0x2d4615896d10a5) (w 0x31fe26c85729857 0x1be2640c3a91591 0x1da43ae86dd1472 0x1dfc220885f0ae6)) (q (w 0x2e5c42c805d0a4e 0x216408b8a5c8df3 0x217429e87f9172e 0x149c42f886f0a5a) (w 0x1be45fb4c8380ba 0x321624f848897ef 0x5340a580eb0a15 0x841eb8b71156e))) (q (q (w 0x10fc5f58c7500b2 0x2f4c1dc885d07f2 0x1fe43b486dd0d2a 0x217402e85270a5e) (w 0x2e5c42c8c8310be 0x205c03186de81d7 0x2e5c42c83b901d6 0x11045e940eb90b6)) (q (w 0x216442d80eb0ae6 0x1afa075c85f172e 0x3ac3be450b8d2a 0x1b7463a8b3081d7) (w 0x2f4c22085730ed2 0x217c1dc80eb0202 0x256c5cb885910b6 0x2f4c5f586de81d7)))))) (q (q (q (q (q (w 0x21644ad84d10772 0x30e42854b71972e 0x1e5c26888630772 0x3ac5b888670b22) (w 0x320c5cb885910b6 0x16c41ee86be81d7 0xa2c63587b48a17 0x2cbc17782e7012e)) (q (w 0x1d844c985170c52 0x28cc3928a7b0f02 0x161c007874d0e8e 0x294437f86e30dce) (w 0x216442b88610e5e 0x2fca37fc477172e 0x12ec314866f015e 0x1d8451c8abb12ee))) (q (q (w 0x1afc2b985850eba 0x1bfc1e084510b7a 0x14ac431869910aa 0x21a42d185c90a52) (w 0x10dc34a886d07c6 0x3ac23b8b9710b2 0x174641886b10ba 0x1a54641479790be)) (q (w 0x2944373800e9327 0x161463d82d6801f 0xb7434c86bf15c2 0x3c1e085bd0cde) (w 0x12ec057899310da 0x1d8451c8abb12ee 0x1e5c22085730eba 0x320c42b886110c6)))) (q (q (q (w 0x217c02e85290a56 0x217443580eb08ee 0x3e43485a3172e 0xf8c34c86ff10a9) (w 0x1ed459980590876 0x15cc597844108a2 0x1d1c51987810ec2 0x218400783a9096e)) (q (w 0x14a4295867d10ae 0x3ac23b885f00ba 0x21642e4885d10d6 0x21a42d18c83172e) (w 0x1b9e3a58784801f 0x3e3be800f12b5 0x12cc0078993155d 0x10fa007c85f01d6))) (q (q (w 0xfd44e840eb8052 0x21641dc805d0a4e 0x3ac50f46ff972e 0xf6428e83a707d2) (w 0x1bfc2c88c7117a6 0x17429388630772 0x2e5c42c8c83001e 0x217c5c986f881d7)) (q (w 0x3ac42d8c83001e 0x3ae1da8c4c801f 0x3e4ad800f0ef9 0x18ba28ec417074d) (w 0x2e5c42c877d1846 0x3012317cc83001e 0x31241ce812907f2 0x1df42e4858b006e))))) (q (q (q (q (w 0x3c5cb88590c5e 0x2a0a094c95b1906 0x3c02e85270906 0x18be5cb88590252) (w 0x21640948bbf001d 0x2fdc094400f972e 0x18bc42d800f10ca 0x217c641862f1726)) (q (w 0x4a623b84ba801f 0x18be3da818d0e7d 0x31a237cc477096d 0x21540bc8817021e) (w 0x17429787f90d32 0x216442f800f1906 0x320c007862f172e 0x2e9a37fc85f10ba))) (q (q (w 0x304c3fc86991882 0x149c0078c830dfe 0x217c317885f00ba 0x1df2007cc83001e) (w 0xf44049805d87d6 0x317451189d90876 0x3c4318b9710b2 0x3174511858300b2)) (q (w 0x2e5c42c81ab10c6 0xea437c462f801e 0xed44ad46ff886e 0x3c5cb885913b2) (w 0x24c5cb885900b2 0x18be007862f0aae 0x1cfe2888a7d097d 0x288c58d805d0d8d)))) (q (q (q (w 0x218c5cb885918ba 0xfac2c8405d801e 0x1e5e1cd86bf086e 0x2acc2c385bd0a61) (w 0x1e4431185ff0cd2 0x1d1c51c87810f46 0xffc3cb83a90df2 0x11dc2d1863d0c3a)) (q (w 0x61c17989a68a63 0x216c29885030fae 0x2184268895b00ba 0x216462e8a2310ae) (w 0x1a7c42a8863172e 0x1a6c436863d10d2 0x288c5404531801e 0x2e5c42c800f18ba))) (q (q (w 0x1e5e4ad83b510c6 0x14c42c185570126 0x2e5c42c8c5d1446 0x215457c87b510c6) (w 0x14c642e800f0d3e 0x14c443587971799 0x21bc3178b9710b2 0x137c5e9885a8a63)) (q (w 0x288c31e866d12b6 0x218c5cb885918ba 0x215434d886d05e6 0x2f423cbc00f0d3e) (w 0x11bc42981010a1e 0x291c3b58a9d1856 0x21ac5e68c1f10b6 0x28943d189770f2e))))))) (q (q (q (q (q (q (w 0x1c6c38e871f12ba 0x69c3bc88170fae 0x21742988165032a 0x2e5c42c8c5d1446) (w 0x18bc3da886f10c6 0x3c34d886d10d2 0x14c42a289a88a63 0x21640078c5d1446)) (q (w 0xc82298c863172e 0x1ce442d462f942e 0x317451184d100ba 0x256c4318b9710b2) (w 0x30dc508405d801e 0x158c42d841108ee 0x256c02e858317a6 0x1a143be87a11576))) (q (q (w 0x288c42e85370eee 0x218c5cb885918ba 0x215454d88690ff2 0x21b431e85310d3e) (w 0x176437800f0d36 0x284404983b50b1d 0x1dfc1fa8541086e 0x288c30e805d0efa)) (q (w 0x2e5c42c800f18ba 0x2eac4ad405d90c6 0x256c4c0877c8127 0x21ac5e683dd07a2) (w 0x2fe4433473980ba 0x1c743d186870bce 0x14dc2c187450e36 0x3174511885d0ac6)))) (q (q (q (w 0x21bc4318b9710b2 0x21ac5e6839b0ff2 0x1a6c436886900ba 0x3c34f88551536) (w 0x1dfa298c7390a62 0x218c62e8a230126 0x21ac00785310d36 0x1df45cb885900ba)) (q (w 0x24e13e82d480bb 0x3e007869700b9 0xb2202ec0b31691 0x60c4fc45318e12) (w 0x80c2e347398a7a 0x191c50d474587ba 0x41c289476b8c92 0x1de62c586be8eef))) (q (q (w 0x1a2432f81cd0bf9 0x1dfe63c85708d13 0x21423cbc603110d 0x280c12a47b580b6) (w 0x21da429c25b10a2 0x131c21f88598f2e 0x1d7451c84bb10f2 0x148c23785270ade)) (q (w 0x21da42ec0af0a4a 0xfec1fb88850c0e 0x47442e816290bf 0x17fc443485d90be) (w 0xfe4430c88510bf 0x21963cb887710c7 0x221a433c21d0bbd 0xee4434c8830c02))))) (q (q (q (q (w 0x11041d48b5110f2 0x2bc432843b087e 0x21963cb887702c6 0x14bc19b825b14d1) (w 0xbc3fd887104aa 0x21ec432810f0236 0x2176501885110ba 0x282432c2190659)) (q (w 0x35424b82a7011e 0x4b428981f1045e 0x284c1bb8379025e 0x1da43ae87250da6) (w 0x111c443408f866e 0x15c42208b0b10ee 0x21ec297885d011e 0x46c08e87fb10e2))) (q (q (w 0x21fc41c8101021e 0x101c24b86e88143 0x4bc09681f1045e 0x8be02a8c1481ab) (w 0x5e43db87fb1032 0xa9e0b2818d030a 0x17942f385df1109 0x1ba638d8c54892f)) (q (w 0x21b61a3853d14d1 0x1f62437c2f31115 0x86c19749938186 0x14b45058c54934f) (w 0x1fec089887a9353 0x21cc59b88508227 0x264a4e8ca0317e2 0x159c4458a4309d2)))) (q (q (q (w 0x21cc15380a09327 0x14bc4e889930d3a 0x47443d810f0ff6 0x274608d802f10e2) (w 0x220c50fc58b0bc5 0x11dc30088851112 0x21e45e785130ba2 0xc840be87d90186)) (q (w 0x1c9435e8a1318aa 0x125c34387ab0f42 0x223454a88870a6e 0x21f434f869710e6) (w 0x21c43fd887b13a2 0x43c0178031023a 0x21da2e8c1010236 0x17443db49d18c06))) (q (q (w 0x14dc526887c8ba3 0xbc4294a478a5e 0x2a0e19f868690a7 0x9522e8c8530ba1) (w 0x21ca429c3210416 0x276c43e819d0142 0x17440b081650f6e 0x14b408945d19406)) (q (w 0x16fc50d41138a7a 0x1cec4444a9b8b7a 0x105c43c8a431806 0x25645848ab708da) (w 0x180443b88830876 0x22042ff88850c06 0x1a4501883910ea 0x14541f1869d0ace)))))) (q (q (q (q (q (w 0x47443d851308de 0x15c43ae8a130202 0x44c2e8888708aa 0x2844398699111a) (w 0x44e5c38c548143 0xbc0188871092e 0x174444382670236 0xd1c08e887b148e)) (q (w 0x1a5c446869f10e6 0x43c3fd80a110fa 0x125e34f887c8143 0x1fec0c0818310e6) (w 0x2862e880a1021e 0x1de435783af1105 0xf3406b83a9013e 0x22140e283c1002a))) (q (q (w 0x17b43b588891536 0x191c31e86490bce 0x21d444087390d0e 0x1e8c3b0887f1072) (w 0x1da436680130ebe 0x14f444384550aea 0x1a6444681930ff6 0x1edc05781990fb2)) (q (w 0x21f44c9888b033a 0x59434e81630d3e 0x4e50180a102be 0x56196821910a1) (w 0x54438833f0025 0x22340c987fb0706 0x280c050815f0d32 0x27e10f832e8027)))) (q (q (q (w 0x17fc442864b13a1 0x2840af88870b02 0x192c44240d79406 0x21721d7ca0310be) (w 0x280c050815f02ca 0x35c43e801310e6 0x99c29e8a1c8783 0x65c0c787b70ff6)) (q (w 0x286c34343cd82ca 0xddc1bc81f105da 0x1da43af87250f46 0x21fc41c88750ae2) (w 0x21f41e687d902ca 0x57c009887301ae 0x21ea2baca030142 0x284293852d14ba))) (q (q (w 0x15d22e8c0d710fa 0xf343ec84e709c6 0x35c43e888702be 0x4c43980a11406) (w 0xce400a8870879b 0xf042e883cd0662 0x110400988730142 0x264c42e4015875e)) (q (w 0x58c00a888d0d2a 0x280c050815f02ca 0x35c43e801310e6 0xbcc60c401390b2) (w 0x424359401589d2 0x35e15486848143 0x31521d7c34106ee 0x1aba1e0c33915be))))) (q (q (q (q (w 0x154c1d343cd8216 0xbb41bb44e38aae 0xfac4b842ed8666 0x1746157832e8aeb) (w 0x22040e94647865a 0xe744408a7e8e73 0x1e5c43b83d707a2 0x10de1fc84368e77)) (q (w 0x22143038a8110ed 0x21762978a148ed7 0x217e254849f0c65 0x10de42c84370ed5) (w 0xcb23b5c10d0e59 0x15f421b487f8436 0x217e2c5885e92e3 0x21c44e6804b1371))) (q (q (w 0x21443b48a710dba 0x221c3db8177165e 0xe9c4db841708b2 0x10dc39d84d11102) (w 0x4c40c879710ee 0x214402f846c9327 0x264c1d083f9087e 0x10dc39d897110fa)) (q (w 0x26e239dc79710ee 0x2e7c1fa85230052 0x21dc440843712aa 0x1cec43d44378f2e) (w 0x10fa21bc861086e 0x16bc12c473b80ca 0x221410e85e3086e 0x221c30085ff1106)))) (q (q (q (w 0x79c12c443780ca 0x264e10e897195ea 0x10de4288863086d 0x2d02431ca451315) (w 0x14b44c149b78c3a 0x280e0ee85b293a3 0x2162523c0131031 0x6540af4437886e)) (q (w 0x29f425b4a7f8222 0xa4c19444b78a2e 0x1840188162955f 0x2b7e13988509567) (w 0x1fc04182011699 0xd741ad873895c3 0x30142c58be295f3 0xa4c32986349667))) (q (q (w 0x2e4e331868096e3 0x1ce25cbc1dd04a1 0xe9a5cfc30b061e 0x60c3fa4ba7876a) (w 0x16e40ea89969757 0xdba4cbc5b10b6e 0xdea5dfc23d055e 0x12846314a2b9456)) (q (w 0x2f361e785250a46 0x18e431982b3052d 0x2f8e017825897a3 0x2aaa4f8c9f10879) (w 0x120c31c4beb8772 0x18cc159863897e3 0xa5c31c4bf38906 0x309a5f9c48317e6)))))))) (q (q (q (q (q (q (q (w 0x78416c4bf78432 0xee4019897097f3 0x28aa609c43d0876 0x18c60d4a2b85ca) (w 0x16dc0fe81e29833 0xe1c03e4c1b8b62 0xcdc0c08378983f 0x2bb6576831e9847)) (q (w 0xcb419783490531 0x159620c85649857 0x16da61bc4190bf9 0x2f3421d4c418772) (w 0x4740af4bcd887e 0x31761dc8c1a989b 0x189a631c3f50bc5 0x17942ef4c69850a))) (q (q (w 0x10542364c6b87c6 0x31ee14282c498eb 0x166c2ce8c711235 0x2c244f88b609907) (w 0x13044dc49f18772 0x4ec01a44c1893e 0x1c6c51282c48277 0x8ec1228034990f)) (q (w 0x322e12185fc9913 0x148a646c4551285 0x2de65bc84870942 0x1a0a600c4411801) (w 0x128424347938f26 0x9fc19d831c890f 0x176c20985e2991f 0x324e05f84ba9923)))) (q (q (q (w 0x21a64ac347100d 0x5dc3dd4c97808e 0x203a64cc8b1103a 0x326e451882f0206) (w 0x2d2264ec53d0add 0x322c1964c9f817e 0x19ea645cc910bb6 0x22f2650c3d707b2)) (q (w 0x74a651c7cd04e6 0x9ac0e94ca5924e 0x22740e94ca784de 0x32ae50387849953) (w 0xcb2656c02904a9 0x32b41964caf8236 0x74c659c20f1963 0x12842444cb59052))) (q (q (w 0x20a40e94cb78a36 0x1e4e3c9866a9973 0xae265dc8b503a5 0x154215cc635155a) (w 0x30841dd4cbd8c7a 0x33062c585b6997f 0xca2661c58b0b65 0x7e41284cc5856a)) (q (w 0xd5c62b4cc783fe 0x332e25084849993 0x84c666c5f70bb5 0x83c579832c999f) (w 0x33161568cc499a3 0x334e224845511b9 0x3356296852f1029 0x217266bc19b02c1))))) (q (q (q (q (w 0x14bc3fe485d820e 0x1a7c44c4cd99132 0x47e08f832c99b7 0x3354402853d1211) (w 0x26964d288de99ab 0x3d23a4c7490251 0x178a56cc0fd15b2 0x18ec5ed4cdd8436)) (q (w 0xe6c1ce856297b7 0x2ac666a8ab099bf 0x132a670c6991119 0x15c12a4ce38192) (w 0x118c1d34ce58432 0xe6c2354ce788c2 0x111c2b8446988d2 0x33a600c80f688d7))) (q (q (w 0x14821f2c3e50a29 0x14b44124ceb8232 0xf741e8898099db 0x33c60ef829699df) (w 0x16ca679c3f90bc5 0x87440b4cf58b86 0x33de2c583f90bc6 0xa5a67cc5c71889)) (q (w 0x33dc52a4cfb85b2 0x33f61fa843a99ef 0x33fe22f805f0875 0xda61b481cd06d5) (w 0x171a1b5c4770e7d 0x137c3f2473f87b2 0x136c48a4d0189b2 0x1f82681cd010fe2)))) (q (q (q (w 0x1f52682c8e709d2 0x341447a4d0789d2 0x28143414d099a06 0x13241e98b989a17) (w 0x243c26d87ea9a1b 0x344601582509a1f 0x344e1ae835b1971 0x279a609c0651825)) (q (w 0x344412b49e7843a 0x345667b88309a23 0x11dc09486e70c51 0x80c0fe82569a2f) (w 0x317e0b38c5e9a33 0x74a552c0611549 0x346e2cd858d03ba 0x7239ec6f70e79))) (q (q (w 0x6344134d1d87aa 0x1ce24ebc9d70f66 0x3fa68fc27504ee 0x18ec1604d21814a) (w 0xc7c342809d04fa 0x1b3c38887a3025a 0x61450e409d867e 0xe842844a1d866e)) (q (w 0x16742e245098736 0xc061808b9e8b8b 0x34124ebc9d71931 0x15e458f4b9f9a02) (w 0x1c662cd8718963f 0x1cd25fdc4f117f5 0xe3c39b47359546 0x1cde0c2886c871f)))))) (q (q (q (q (q (w 0x2a6a436c5971435 0x156c5fd4a1b8b2a 0x13e627c8b808ab7 0x23a00ac18b0029) (w 0x1b04029408f820e 0x5b440a4a9b8d52 0x197c31a4b81922e 0x149c2904bfb955a)) (q (w 0x34061dd89809933 0x74a682c3f51799 0xb02691c2ff05f2 0x167c5d1436986d2) (w 0x349e1de84cc9a4b 0x12da694c03300d5 0x12de21d83a907c6 0x32b2695c17f0ffd))) (q (q (w 0x30842e34d2d805e 0x1a7c4134c218b66 0x34c60308c149a5f 0x10f2588c0611621) (w 0x3040ae4d3380be 0x1f0c22588d29a6b 0x34de02d89da8897 0x151a69cc2910b21)) (q (w 0x32442fe4d3b867e 0x24ac0e94d3d8bb6 0x16de65f85b69a7f 0x2f3265fc3f900d5) (w 0x4a44734d4187ee 0x35164898d4391f2 0x23da6a3c1a11225 0x32c26a4c8f30c7a)))) (q (q (q (w 0xf8400f4d4b8436 0xd2c1a481d287c3 0x353e06282d69a9b 0x188a6a8c2950571) (w 0x155c58d4d5388ee 0x348e2cd8d229aab 0x24ac493863d125d 0x166c0e94d5783a6)) (q (w 0x356e14781d29ab3 0x35764a3863d1285 0x357e40885371209 0x358625284a30581) (w 0xcb26b1c63d1115 0xe246584d658062 0x2ad42d784389acf 0x35ae585832e9ad3))) (q (q (w 0x356a6b6cc370bbd 0x35be197832d06aa 0x132c26783d11625 0x35ce37386269ae3) (w 0x35d614a828f0cb9 0xca4197802915e5 0x35e611e82509aef 0x35ee69e823f0bb5)) (q (w 0x32626bec1e105a9 0x28142a34c9988de 0x144c5ed86849aff 0x20ac5cb881697b7) (w 0x20bc5438601138a 0x9bc5cb4d818702 0x32e418c8d809b07 0x20b26c0c34b0692))))) (q (q (q (q (w 0x361e4188d8599ee 0xb1a6c4c21b1b05 0x342c3124d8b850a 0x33146638d589a17) (w 0xbf41838d589b1b 0x1eb63d68b6e9b1f 0x74a6c8c7e703a5 0x35645fd4d93923e)) (q (w 0xbfe18182ff1b2b 0x2012181c8d703a5 0x34426cbc10d0206 0x82c1284d9983ce) (w 0x2cc3f04d9b83aa 0x5fc3d747e1817e 0x4343fa4d9d8306 0x4143fe4d9f820e))) (q (q (w 0x1f6405a88789b43 0x5cc3e14da38fc2 0x242c0e94da582de 0x36a648d81d29b4f) (w 0xf761e983dd129d 0x36ae1e783d7129d 0x253c2d483f71a19 0xf741d38c590f4a)) (q (w 0x120c2908b17160e 0x2c5e05f82c887bb 0x3332686c10318bd 0x19d45b74217842e) (w 0x35e46c64ccd9aa2 0xb940b883769af3 0x1ad42f686829b5b 0x6fc31a87710c76)))) (q (q (q (w 0x83418e41bf8b0a 0x107620e85fc9b5f 0x5240a280470abd 0x31a623b8c689b63) (w 0xc7c313850f0d09 0x143e38887810f46 0x97c3418ad51b5d 0x36ce19c85ff0c22)) (q (w 0x36d64a089e11171 0x9e25c3cb8713c1 0xb34128427983fe 0xa5431b42cd8652) (w 0x18be31785149b6f 0x192631e864918cd 0x319e34286870462 0x2ff26dcc5390e55))) (q (q (w 0x17bc3434bfd85e6 0x36ee1fa88e48bdf 0x32c25cac3411729 0xce444a821b1af6) (w 0x30526dec67d0662 0x1efc4018dbf80b6 0x5e40c681851046 0x18044784dc182ca)) (q (w 0x139431e87289b87 0x1ca6337866b09c2 0x34f46bd82431961 0x216c6e2c21b0bb6) (w 0x37266e0885a9b8f 0x372e4018111164d 0x1cba6e6cdc918a9 0x19aa6e7c53b0a72))))))) (q (q (q (q (q (q (w 0x18342f686b505e2 0x143c4bb86830506 0xce438e871f0f46 0x72461042838c7a) (w 0xb7451f81e117da 0x1dcc472828313c2 0x161442088e90c3a 0x23bc33e837111da)) (q (w 0x23d46e185870ee2 0x180c46788950d36 0x18ec63e428391e2 0x18342f6866b1b5e) (w 0x1c7c4bb871b0e1e 0x88c1058d3c8a1f 0x143a63ecdaf063a 0xa7c34181bf05e2))) (q (q (w 0x9f431a8bfb0c76 0x1c7438787a318fa 0xce433e85850e36 0x143e10e8d3c837f) (w 0xbbc6e8c6b50446 0x210447489e11866 0x1dc4477867d0b0a 0x23d44788dc30b0e)) (q (w 0x6fc4794dd38d36 0x23bc42088e90506 0x370c2c387710dee 0x374c34d88f511e2) (w 0x178a0dfc85b112a 0x371c0df428387f6 0x6fe477867d0b0a 0x1dcc342852d11c9)))) (q (q (q (w 0x19f42c2861d0c3e 0x17740ee86e48c3f 0x19c432983a70b66 0x187c4798635155a) (w 0x216c63e80eb04fa 0x23ac4788603119e 0x23bc33e88ed0b0a 0x370c2c387710dee)) (q (w 0x187e2728b7e8bbb 0x1a825bfc53b1b71 0x1c7438787a30bba 0x239c33e83710e36) (w 0x239c6e685dd8672 0x73469e41bf837e 0x9f418e82970416 0x6fc44a4db98c6a))) (q (q (w 0x19f42c28dc4837f 0x6fe42d81bf11de 0x6144118dcb0f7d 0x372e0b28179031a) (w 0xcc41a38c2f1005 0x372e6e58dcd86f2 0x19241778c3513c5 0x23d412f826512c6)) (q (w 0x23a42ee869b11e2 0x370c2c387711082 0x25dc38e87a3037e 0x371c44a45dd8e3e) (w 0x19f42c285dd186b 0xa846d945dd91de 0x216c6e083770552 0x1a6c47388f112c6))))) (q (q (q (q (w 0xce437b884111d2 0x9f44ea88788543 0x77463e8c8f0b66 0x84c3cd86e50d7a) (w 0x18642ed866b0416 0x19f447685850bca 0x161c3b886f711de 0xa7c478885b1b86)) (q (w 0x31f413f88788553 0x1eac2dc86bd13e6 0xbbc15489e30f26 0x30cc12f89630c92) (w 0x161442088e911e2 0x1bdc477867d11da 0x177415088f50672 0x370c2c38771037e))) (q (q (w 0x78468841bf90b6 0x16140df8c348543 0x2fb20dfc8ef0cfa 0x17fc47842a98c3a) (w 0x13aa0dfc1bf0bbb 0x80c15040d381a6 0x13ae4f981e11842 0x1a546e188ed0b0a)) (q (w 0x1394204872a8c93 0x183c2b9857109c2 0x36bc0e081d88f27 0x362c1428c7b001a) (w 0x33ca0e0c70f144a 0x18d413e831d0416 0x70447989570f37 0x23c42c28603119e)))) (q (q (q (w 0xdc43248a3f10f2 0x23bc0df88f70d2a 0x161c3b886f70de2 0xdec38d870f1b86) (w 0x1a541b88649147e 0x23dc34b88e71b82 0x31ec32646f7837e 0x19bc33581d509c2)) (q (w 0x1ad40f585bf1842 0x25dc37b83350666 0xdec38d871f144a 0x23b42c2884111d2) (w 0x239c6e088f511e2 0x192451f88790d2e 0x6fc47b869506e2 0x161c39387890ee2))) (q (q (w 0x340ec46f79b86 0x28944ef82c70f13 0xccc13f83770e36 0x1bc437b826512c6) (w 0x210447485870ee2 0x370447a88f11b86 0x28fc43c869711ce 0x23dc34a83710c92)) (q (w 0x225447885ff037e 0x1a446b2427f90b6 0x161410d85e30bb6 0x9fc42d81bf11ee) (w 0x6fe47885ff11de 0x9fe394844d0c35 0x19262d98d191841 0x23b437bcae70d3a)))))) (q (q (q (q (w 0x143a4abc5851b86 0x9f45fd850f839a 0x21e463d82c511e6 0x1a744ab81d503c2) (w 0x216c2ff88ef144a 0x6fc45688f10d32 0x27562c28dc311da 0x21e417482e11ba1)) (q (w 0x1dc44ea895703c2 0x17fc477858710b6 0x23b42c2884111d2 0x1a7447a88f11b86) (w 0x255e0df88ad0d32 0x9fe13f85eb0e51 0x18345bf8b930ad9 0x1dbc13f85bd0c26))) (q (q (w 0x1e443d085ff0b0e 0x23d44ab875d0ef6 0x23a46e188e70d3a 0x23dc34f88f1118a) (w 0x9fe0df88ad0d32 0x2dfc33284510c35 0xcf42f686870d06 0xba417086b48bd7)) (q (w 0x216c0f086f68ccb 0x1dc42f5866510f2 0x231447785870ede 0x23b42c2884111d2) (w 0x23dc34f88e71b86 0x1a7447a88f10d32 0x1e843bd81bf115a 0x23c42ff827f12ae)))) (q (w 0x16146e388ee84ff 0x22540df88ad0d32 0x2cca13fc5dd04fe 0x1ca46a483ff07f2) (w 0x23b447488c50cd6 0x23dc34f88e71b86 0x23bc34e88f50d32 0x7ff)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(7,174),(9,12215115830),(10,4464548965583463874585),(27,1139545412208287850),(46,16926990841650492131713038),(53,1035945575932575886),(71,58654213782778251633642296189116481565),(72,1040451924875935951),(73,101167352037427),(78,69289822828910869351608530264234631194),(79,129205167079578),(80,123615100291544634567647238),(86,534854176828936409132123234440),(105,851731764531920181103364939799),(106,212523165492200682788326650029407069528578917757329434),(107,14020088496554242416693),(117,1121523315976560841),(137,309517654212968340240143351840),(143,986391685037899935),(148,12618090910408166268950),(157,66800604784014498437742734),(223,117654388654145),(224,68627440168401673764732041775039316023),(226,14905419600110310195234),(236,1324114368224616454),(242,126456253759655),(249,111611168940174),(262,163834346438699),(267,1139539913509134509),(279,87971601817745),(308,277328793864097631546246447120),(316,864792845160399020),(319,117654388654128),(321,129207784661162),(325,11289668611578937106450),(326,11289920815357093109778),(336,127005875372207),(339,819708462857895969),(340,6863017558368784269427),(341,517249969341432039186687935647780430217282),(348,9298276039463032791218),(350,1135043461982617789),(358,56826413437437686773571754),(374,11806208973589042167833),(378,127007620407462),(383,623995229164649726271867469996),(384,869296444452053046),(385,927840490828922958),(397,8412701696994047139994),(436,5111771392894694571468327620935828),(437,34760011924705551143452694),(455,32040223946947669793529928),(458,1282437145588709876344517400990511179273355296),(460,14794739153262386675778),(471,114859759342597481028821024),(472,12027736546106405347334),(480,37781330205425513064038426),(486,122407096840658888262115334),(494,8966167083895043580058),(496,128104380170377),(498,12765628834750780792858),(499,1486246156383649867),(511,7626715911878874307870076737077304),(518,114363102478507),(526,138554371309709),(539,14564114486),(549,8265069165717538734161),(564,123159329751184),(565,12987016787981905813536),(568,981870488190722141),(573,12470512453668838203410),(579,133055739773139),(582,129207784562769),(587,106115086680118),(600,73752592536779443454320793),(603,4219253764885110406635521900691482),(608,8412692696942356586638),(618,122408203798455938494070850),(625,1026944424931295389),(629,1117019716348993711),(634,1121520016703504534),(636,9187568539678377894089),(639,1013428124329910414),(641,1026944424662892697),(642,1058472920455184591),(644,1008925627905581208),(645,9150625517433354133702),(647,1135036313881714863),(654,1067478470241165512),(664,1950089428668301334),(675,14020088512500852293692),(677,9335079442422691348680),(680,4612208486017445355549),(682,1139536065151606984),(685,9335146994218279608473),(686,1139536064882999453),(690,9298226489421435928732),(698,1058459725644292241),(707,194620672491619),(708,129204361674911),(710,15705358563),(711,16242229475),(712,16242262243),(723,13651113095330674655303),(731,1040455773099507878),(733,13872496542763753201752),(738,128108541313191),(739,136355079848104),(744,851283146058317978),(759,14020088496555383291949),(760,14610325769466728251436),(761,13429788191944845393964),(765,138554371817644),(766,138554371571884),(773,1783487032204247118),(783,12987052816778052313120),(791,27808651491857247890653210),(803,102816485294234),(804,9150625516330419536014),(805,129206576603278),(806,13724936101522781667380),(807,13724936103172250435636),(812,1135043461982863572),(813,1117027414004367540),(814,1135041812513849524),(815,1135043461982617780),(818,123617129618052973334986786),(836,1117027413668823244),(837,136354877866097),(849,1751936541212688390),(850,13651153631026661179442),(851,1769950939722170374),(852,1787965338231652358),(853,14315123789751604543522),(854,2312442300355490579888528234397714),(855,1823994135250616326),(856,1589837196700614712),(857,1842008533760098310),(858,15089887040847405711394),(859,3449143),(860,3481969),(861,3514655),(862,3547451),(863,9150625517433353994438),(865,16644882552),(867,1040449725382910154),(869,3514649),(870,3547417),(871,3416349),(872,3514653),(873,3547421),(874,3121439),(877,2271899778577775247328590166507564),(878,3547423),(879,129206509420686),(880,14647165183078376472610),(881,3187043),(882,963869287847886934),(883,3039575),(884,15200680102428179562528),(885,3186983),(888,3350823),(889,32040223802813787805122594),(892,12618090910408166268998),(894,1382641371768307718),(895,846813858651681905616595124311),(896,2892087),(898,1400655222267117600),(900,3547447),(901,11548112178695171801122),(903,3383611),(904,3416379),(907,13872496542762679066649),(908,133056746512539),(914,3547457),(915,3285347),(917,14942313105852063088706),(918,3579064710499651502097),(919,15052993570294320398402),(920,309521584070549411513952895005),(922,9298276039463033012434),(923,4612122915974116933661),(924,819754099772031030),(925,113813011087535),(926,2711851),(927,136355079921832),(928,3383631),(930,136355079987377),(932,284755528881373903497283764246),(933,3514711),(936,2842945),(937,1058470172011749578),(939,3514715),(941,11585118278274758623261),(945,1058448728514674830),(946,37782916796576829731733536),(947,102266997989527),(949,29319808829436374502596625),(950,11806208973589243494429),(953,76171255918323485374070991),(955,12765561280206010277917),(956,74962366992199753001402566),(958,1917102),(959,940940819941210074808477777952),(960,3416435),(961,3449203),(964,1324114368224616471),(967,1950094376806252576),(969,8215247435840758927862698122690592),(970,1094478076094898346),(971,12214460470),(973,777500098112391395010287206459),(974,12618009843415447429145),(975,86441553801710807428620317),(977,3416445),(978,133605831188693),(982,73450582312183786861117594),(986,819742553087795254),(1008,963853886832238615),(1051,8265136760399987286172),(1065,94907170881870340119027738),(1068,13825916982),(1070,29319808829438023770046493),(1071,1094503917571219669),(1072,15704965174),(1073,12654903332112488210463),(1074,103366643802266),(1075,129758144315567),(1076,15436529718),(1078,2535581007851665260734022372622370),(1079,9150404751430072582169),(1087,1058449279075868826),(1103,8486340029205837258813),(1191,1094495120471548102),(1192,931027628072796158036596424736),(1193,15436726385),(1194,125359158403281),(1195,1860104300492668987),(1196,113813011112078),(1197,1884334),(1198,3383583),(1199,2629919),(1200,1445673074652561430),(1201,123616834470152191827386402),(1202,9150621011629736509529),(1203,11437373169657520209951),(1204,19647258394216945615585302),(1205,1117015863091658841),(1206,10551947470165694996502),(1207,1058459725644046478),(1208,1035927981598785678),(1209,1589806406348177440),(1210,1292568830941724704),(1211,3449209),(1212,36573843362462369216593952),(1213,26599578134303431016497166),(1214,8264979067335235330075),(1215,113810125045910),(1216,1094503917638443206),(1217,37783396492999085485949016),(1218,1026940026482163865),(1219,126453501796368),(1220,36574286124865180886564896),(1221,12986944725439260139551),(1222,126454441320478),(1223,8486484160886587252763),(1224,2892063),(1225,1058472368484507790),(1226,10604044318),(1227,571996609764109550677930729494),(1228,2892091),(1229,1589803657770385434),(1230,1035907085978312785),(1231,711647912471961630),(1232,113811198918822),(1233,2028448957264014187371642338213922),(1234,9298248997517256466510),(1235,1058448728716075162),(1236,309514329630138468605683433504),(1237,15436873824),(1238,126458199416918),(1239,1058466873409683663),(1240,113813010628679),(1241,1040449725382910150),(1242,1094495670428688586),(1243,124807925784691),(1244,8412692695292820635790),(1245,86441553801713007995387935),(1246,708131022280062442320593084447),(1247,1026937277300465809),(1248,702623118883528763),(1249,15033229408),(1250,1058439931279917086),(1251,15436562490),(1252,1884267),(1253,15436611648),(1254,10551947470165694996494),(1255,86441775180659589822799886),(1256,37783396492999085485940824),(1257,93696068076206599713513494),(1259,1008911880251637793),(1260,1013423728900579470),(1261,1013397337400287374),(1262,968374535870169230),(1263,11437526296992653131814),(1264,11806479192865622130736),(1265,14020088512500382261301),(1266,118211527385238),(1267,129758144102575),(1268,10551974489564368805902),(1269,102266998014131),(1270,2629947),(1271,309514328670813196232205615135),(1272,8523422700980246069390),(1273,1044962122311065775),(1274,19647258394216945615552526),(1275,1026926830329102489),(1276,37783211944482009621430304),(1277,968361891486441614),(1278,968361891486449817),(1279,9187573052624927908041),(1280,932341340871843994),(1281,1044962122311000233),(1282,3121523),(1283,3514721),(1284,2892097),(1285,1445708812874547232),(1286,1292586425543950368),(1287,3121473),(1288,1135036313882042570),(1289,3383643),(1290,29319845736440270149648410),(1291,2842939),(1292,2580767),(1293,2535600816102142132265419658395682),(1294,29319845686888028321480733),(1295,1094503917571096746),(1296,1008893737302753358),(1297,1026944424327389391),(1298,3383607),(1299,36574286084320138514137113),(1300,2629943),(1301,19647073926779507122053142),(1302,1414228693312036890),(1303,2810167),(1304,1292563883072208918),(1305,3449175),(1306,2810143),(1307,26599578080260235488083990),(1308,3383639),(1309,2547999),(1310,96768768712846),(1311,9150548936445525671993),(1312,1040432131183337622),(1313,9150593984536427307062),(1314,2892119),(1315,12214255646),(1316,9150593972441799458873),(1317,113810192195738),(1318,123707272953910),(1319,932341891634380959),(1320,14315123807345938333762),(1321,1135006073687965820),(1322,13825720350),(1323,113262583488576),(1324,13825998912),(1325,96218677297307),(1326,120960977592474),(1327,96218006151322),(1328,133606032556210),(1329,16309330098),(1330,103366643826843),(1331,12617998514),(1332,29319845722916825407553568),(1333,1058448728581857446),(1334,96217939001494),(1335,102816082550934),(1336,1062978718233223343),(1337,932341340804694166),(1338,2580791),(1339,18136064257745605194104854),(1340,1094504467595583658),(1341,3416411),(1342,2842967),(1343,1013412731167154318),(1344,13960339654),(1345,14020088505352482938909),(1346,128653464576030),(1347,15704768542),(1348,1044962120432017583),(1349,1040432130981970062),(1350,1040443126635159694),(1351,7896143326083057901743),(1352,126457662914590),(1353,128656686170142),(1354,1134992872366907451),(1355,8929061886975671803965),(1356,102816082608270),(1357,23576488605835282576695302),(1358,10551929440373620023313),(1359,116560246309013),(1360,8265123215508995563547),(1361,16309330130),(1362,102816149790879),(1363,113812004274351),(1364,1917031),(1365,8265118739953760731278),(1366,133605831123122),(1367,1094478076094881962),(1368,1135030266030686301),(1369,111612175573142),(1370,138554371612844),(1371,123159598211216),(1372,3039547),(1373,3383667),(1374,3039553),(1375,968361341596418201),(1376,1116998273120780461),(1377,37783211921949166198521888),(1378,37783211921949165929889821),(1379,3039543),(1380,113812742193233),(1381,102816753819802),(1382,19647258443769736931311642),(1383,247613398103517356855681761286),(1384,247607957051759260403119570950),(1385,13872496542212319518776),(1386,3121467),(1387,9298275992726473170974),(1388,55617229250801190030196872),(1389,119308287082633),(1390,1116976274834137143),(1391,869294795520090166),(1392,62871485144761566481203340),(1393,15772434587),(1394,1058466322848465038),(1395,15772434575),(1396,96216797241383),(1397,1058448728581857422),(1398,18136064262251954405949466),(1399,7084261359569871495198),(1400,13651108582383788974135),(1401,103915594293390),(1402,96218677321870),(1403,11585073225236054728730),(1404,7121294492848293650486),(1405,1396207697464320022),(1406,14020088508102268911676),(1407,9150449786876590481433),(1408,1035946125889749142),(1409,972895730905194646),(1410,1013428127551529110),(1411,1094495120404332698),(1412,1040449725315760270),(1413,13960339611),(1414,1026944424931451080),(1415,7084252354570109820987),(1416,96768768606367),(1417,1026942225639637192),(1418,936862535503962271),(1419,11437373169657520111647),(1420,864790646137094288),(1421,1026944424662982860),(1422,1026942225236975816),(1423,123709890879647),(1424,129204361674894),(1425,932356186829086879),(1426,7121222423158889595028),(1427,87971601793169),(1428,1094477526070509718),(1429,1094477526070542490),(1430,119311374598343),(1431,12987016787981636993041),(1432,113812742299790),(1433,9298253517067185127626),(1434,1058466322915647686),(1435,869290946759630990),(1436,1292586425544015904),(1437,29319845722898681519357974),(1438,10551929440923711389721),(1439,1094498968359362743),(1440,133056142303399),(1441,2842911),(1442,1292566082363932698),(1443,14765744338),(1444,16926990841650492131688462),(1445,11806479192865420607517),(1446,109412682498185),(1447,1544788004408262688),(1448,29319698144468883111936022),(1449,27808651491856696322809878),(1450,32039412254177977467813894),(1451,134702725243050),(1452,29319698112917294823981078),(1453,29319698112917294823981070),(1454,1292583126337929242),(1455,10551803340134145040406),(1456,1040449725517127830),(1457,12765709902292852490266),(1458,9335146991469098057834),(1459,1013413832088191132),(1460,1139539913509298381),(1461,936862535235395729),(1462,716156463458951310),(1463,1099011914909311159),(1464,1121529913046163637),(1465,8966176069101918019757),(1466,1292563883072307222),(1467,26599578080272879938953242),(1468,8929210537655118815386),(1469,7453250304037310570638),(1470,1094503914618151066),(1471,122408351372412926619615298),(1472,9298167905236373741599),(1473,9298217483321558556876),(1474,1058472920455176334),(1475,309517654212968340240143417392),(1476,113813011087519),(1477,129205234262170),(1478,8301998703555919470743),(1479,87421510336545),(1480,8302025743848535433361),(1482,123617277192009961460531234),(1483,1040428282691272873),(1484,8486475169637500305608),(1485,8560329705974331457736),(1486,133606502392039),(1487,1008923974476701785),(1488,29319845686869884500393998),(1489,15839617250),(1490,1697892797673570336),(1491,8523422699330979070151),(1492,10551929453568162258970),(1493,5829873742162616893457),(1494,61357597517900201402712124),(1495,8670983144970466771151),(1496,2515308503280075497729613917339700),(1497,824256049930616982),(1498,1044962122311065769),(1499,1121523315976364201),(1500,1121529913046130869),(1501,869297544366366874),(1502,103370795438902506085302294),(1503,9298023808193931911324),(1504,940939013525403965817992208413),(1505,1040450275608510671),(1506,1418702609883824188),(1507,87971601801366),(1508,10738720918),(1509,8929215044004330725581),(1510,8412701699742960402574),(1511,4612172457219889520669),(1512,1094498968359354550),(1513,127008023118031),(1514,37782916774043986845630496),(1515,544757696257672149703024877708),(1516,1058466873409659034),(1517,7708172377343631389729685710012442),(1518,127000640020519),(1519,10551929453568162258958),(1520,1058460275534569670),(1521,96218408771726),(1522,12765709898993713274909),(1523,13872496542763753250872),(1524,3039579),(1525,69823731201489187250503822),(1526,8929061902373466046630),(1527,53199119357155448965939336),(1528,1094498968963571890),(1529,8966135553749580988598),(1530,1288112508703596558),(1531,1089973926376104090),(1532,1040432681274695830),(1533,9298276039463032750258),(1534,11806461196059701379097),(1535,8929206035155875692742),(1536,113808983597131),(1537,623996742166823858302160109778),(1538,1094504467595583690),(1539,1040450275608436886),(1540,1139544311555875029),(1541,1139544311555612853),(1542,129207382007962),(1543,129207382007965),(1544,990912325283471514),(1545,968388282986971311),(1546,87971601817742),(1547,8412584596255030968477),(1548,113812742340767),(1549,1040455772025569454),(1550,1819510327235371014),(1551,58337496812368794716569736),(1552,1117019716348870822),(1553,11806208973588706598929),(1554,1139516821147566234),(1555,1089973926376063130),(1556,29319845686869884500394006),(1557,8929093429220057890970),(1558,1139544311555645621),(1559,129205234262173),(1560,1414228699687387195),(1563,138554371711148),(1564,8929264583050610270409),(1565,133603280773303),(1566,1094477526137757862),(1567,1026942225773822109),(1568,1040455773166624934),(1569,37782916796570231252451357),(1570,8560329705972183711912),(1571,1089973376687325334),(1572,9003105606939157643476),(1573,1121521666105204940),(1574,120407261962382),(1575,1121521666105114777),(1576,8929215044004330766538),(1577,11806479192865622130720),(1578,11806479192865622065184),(1579,8929070911221921120426),(1580,1026942225639629000),(1581,65288783422205408773849233),(1582,8523413693780991590574),(1583,10551785325185745502233),(1584,130306826453197),(1585,1058470171944542378),(1586,1121529911972421813),(1587,517249969361694639331822507253978796195874),(1588,111829918476942290041921591),(1589,129204025663563),(1590,103916332564659),(1591,1121530463204868153),(1592,1044962122311327951),(1593,936862532685258894),(1594,1008927826593251472),(1595,73148129640483477639520461),(1596,14020088508101262188604),(1597,11437499272096421175334),(1599,12987052816778589241376),(1600,113808983597127),(1601,125908511481958),(1602,133055538471123),(1603,1445686270402904102),(1604,1067464173972308110),(1605,9298217483319410770074),(1606,1089933788496666641),(1607,11585118260682304167978),(1608,129207784546474),(1609,12617969311018801094687),(1610,8264843975289668640829),(1611,62871706577752443885592712),(1612,120406858768467),(1613,837756402579406875),(1614,12987070831177165439005),(1615,26296202859679909463449614),(1616,1121530461661241528),(1617,8929021365024385925136),(1618,1089970077414260850),(1619,1026926829993599151),(1620,837768498281513018),(1621,3039585),(1622,96768768688283),(1623,103366643761311),(1624,846779546095444138),(1625,846779546095444141),(1626,465521978694990563564387024926),(1627,133055739748507),(1628,810742502202261534),(1629,864790096045736000),(1630,37783396492986989851140125),(1631,1058472370632253582),(1632,1094503917571063974),(1633,1094503917638443174),(1634,102816753819818),(1635,101716571013289),(1636,76473487157030168680571050),(1637,121510666354899),(1638,9298253512116429856951),(1639,1139539913509036205),(1640,842269349196808334),(1641,113256207884305),(1642,1135026963334570077),(1643,1013397337601654926),(1644,8264979100320718872634),(1645,106115355115578),(1646,1058470170803527855),(1647,1135028616763613340),(1648,106115086909494),(1649,7969961829223346978968),(1650,102816149790865),(1651,1026944424327389329),(1652,65289410570967669760229521),(1653,990912328639144093),(1654,8043492053604476100638),(1655,1094503917571219657),(1656,8523233530552564129959),(1657,129207784562858),(1658,1121523315976249510),(1659,1094503917570736158),(1660,74961924229792541808378024),(1661,6863017556719449718934),(1662,1058466322915647630),(1663,1013423729169260689),(1664,73450914556265487358607560),(1665,1117015863091470423),(1666,8670996655768945770638),(1667,5829855740962542395422),(1668,1117015867252736089),(1669,37783212025555599678210098),(1670,10551803352778528759833),(1671,8634085116382599127127),(1672,11812593830),(1673,7121294485151041167390),(1674,1058472916629209118),(1675,34760233285634986286137366),(1676,128104850071694),(1677,8634098642579275219111),(1678,109412682432649),(1679,7121262966551994310710),(1680,65288783476248604570755208),(1681,1022423230701822124),(1682,15772459234),(1683,8486475169637231820950),(1684,1035945575932321934),(1685,7084252339176946802713),(1686,11812593819),(1687,106113476067358),(1688,96218006151325),(1689,936862535235526801),(1690,824246703410593945),(1691,1013406134097330321),(1692,1053967119656853683),(1693,114852565094406981989916701),(1694,1135036313881641130),(1695,1116991675178483832),(1696,1026941125456511118),(1697,846818694760842776950768074774),(1698,846824135148410040490903928854),(1699,8929093414924862767200),(1700,9298249001915302977622),(1701,1058449279075877039),(1702,1026926830597660840),(1703,968375087236792473),(1704,76171477315281164759933111),(1705,13651113095330339184727),(1706,8412728729038313152669),(1707,76171477310752275358351477),(1708,124806650757288),(1709,8412557571359201657000),(1710,1135040155125457008),(1711,8929206002164486258781),(1712,7859263338288086687922),(1713,9150404784419448447030),(1714,111613048217770),(1715,7121289991997915218081),(1716,5111754073522684053995493568864398),(1717,936862534497353898),(1718,9298217480571638349994),(1719,68915671624569631903293594),(1720,8412710711340798935190),(1721,1544798451580682290),(1722,9298262511619103187123),(1723,842270998598623402),(1724,68613513974664914764382374),(1725,1135036313881682090),(1726,1040432681274720431),(1727,13688047119174080364604),(1728,869298644481982494),(1729,1040437628540108969),(1730,1094501713648107550),(1731,1040418382992457758),(1732,8671010152272834715817),(1733,11437499272096421175318),(1734,8375664084311025746090),(1735,1121521114201645228),(1736,810742502202212376),(1737,1053941280395296874),(1738,76171477315255875388407976),(1739,981870484633411611),(1740,1035927981665935528),(1741,96768767647783),(1742,684626314707345437),(1743,711654509138894875),(1744,6862891406993494630427),(1745,963870386016215063),(1746,1008885483583037465),(1747,1008905284121591904),(1748,1035926881885814886),(1749,1094495120404390089),(1750,11806208974138932191257),(1752,41875225666782005104206695762565955729),(1754,792357796103220073476047437872),(1755,1099011913835569335),(1756,52177310605966258318216055122534301755),(1757,8670933598776823857238),(1758,581900130668931617958685843517),(1759,788217906391654545),(1760,7895994646814563770401),(1761,14362140758),(1762,1135036313881764015),(1764,963823652343128097),(1765,6490952969671429659061836726149168),(1766,6490952969671429659055788002770976),(1767,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457481,get4 s2457481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b42ba8b8311c9 0x8b41308c670f7e 0x278c1ff81f10d6a 0x22544ab87910f42) (w 0x216c46787711b8a 0x185430188ef0b0e 0x210447485ff0c22 0x1a7c4738dc30b0a)) (q (w 0x23d4478869911ee 0x9fc0df88ad0d3a 0x1e6c2878bec837f 0x27cc0f086710cf2) (w 0x180430188ed119e 0x1c3c34a8dc5112a 0x23dc6de83790e36 0x1a6c4738dc10d2a))) (q (q (w 0x98610c8d76845b 0x8b413fc5ff11dd 0x8b427589ac845b 0x26a46dd422d915a) (w 0x233c2f2860f0bb2 0x1dcc47243ff8c06 0x1a1c31d852d1b72 0x180c46783ff0d06)) (q (w 0x1c6c38788f7112a 0x36f41bc871d0f46 0x370434a88f71b8a 0xffe13f869b11ce) (w 0x225431d8db91a91 0x176c1058c8e8a1f 0x16fc2f2849310da 0x1a0c342866d0b7a)))) (q (q (q (w 0x1e8c4bb850f0cd6 0x1c6c38e871f0e1e 0x37146de889506ea 0x23d443c8841118a) (w 0x143e13f867d07fe 0xcc40e181c10c99 0x149c20486930be6 0x1dd43c5863b0932)) (q (w 0x19ac2b886ef0dea 0x1804306860f0f26 0x86c44a81c18bca 0x23a446285e50bb6) (w 0x281c38f89770e36 0x239c6e0837b0e46 0x70e47788f70d2e 0xe9c479827d1559))) (q (q (w 0x233c246861a8813 0x1024162448d8c06 0x16c40ea83b518f6 0x23ac24685b90b66) (w 0x1c8435c871b144a 0x233c4778dc106f6 0x102630088ed0c06 0x102444a821b19e5)) (q (w 0x239c30188cf16d2 0x23dc0e188ef0d2e 0x23d451f850f0bfe 0x22b4116887907fe) (w 0x8b601d81448387 0x216a1ffc11917b1 0x11bc31141c38386 0x2394293867f135e))))) (q (q (q (q (w 0x6fc30789a90ae2 0x1c8c5038603119e 0x1943b1440998aa 0x25dc5f38682891b) (w 0xdd438e871f0f46 0x143e10e89a08933 0x177646785b983c2 0x23bc300860311da)) (q (w 0x19ac2478a1a8bd7 0x17ac42d45f38d06 0x14b44d788e48bd7 0x1c743d186870a4e) (w 0x239c6e0840918aa 0x11bc6a488f50d36 0xce414286290c4a 0x23cc30188cf037e))) (q (q (w 0x143c467440991ee 0xffc40146718c06 0x149c296853d11ca 0x10f402f87be87ff) (w 0x373233fc44108aa 0x19fc2b887690e4a 0x37043388b4107fe 0x162c30188cf115a)) (q (w 0xffe0e1860111da 0x9f419483310931 0x23d451f8d490c4a 0x86c1ff88e70d36) (w 0x6fc47b8409112a 0x23cc43c8abb115a 0x70c30088ed0b16 0x15cc331861a87ff)))) (q (q (q (w 0x11342288ace8813 0x3404a863f0812 0x31ec0e086290c4a 0x23a446282851b16) (w 0x2aec51281bf1082 0x23d434b88e70cfa 0xd4c372400d8d2a 0x277c13e832906ae)) (q (w 0x86c33881d503ba 0x1ae4503800d112a 0x1c7c390872312ee 0x23d451f8dc106f6) (w 0xffc34b869511ce 0x1804476858b11e6 0x21e442d88ef144a 0x3645681c30bd6))) (q (q (w 0x1e8c4bb85f30d09 0xcc41ba871d0e3e 0x189413e82810652 0x23144798d490c46) (w 0x25647b81bf1082 0x216a006c5ff0019 0x180430188ed0bba 0x278434d81bf947e)) (q (w 0x23dc006871b115a 0x7046e488e68383 0x3438d88ad18aa 0x78424641c191ee) (w 0x124c06982c68503 0x1ad4340827d0e9e 0x18342de87090652 0xcc41a083450b7e)))))) (q (q (q (q (q (w 0xdec335866d0f0e 0x21e451f809506ea 0x1a6c47a8d490502 0x162c10d8dcb11ce) (w 0x180c476885b119e 0x22b442088e90c02 0x1e843c8871b0386 0x70444a88f7001a)) (q (w 0x6fc1bd409591de 0x1c6c456885b1b82 0x1a5434b88e7001a 0x34e02c864a801b) (w 0x17fc477800d0129 0x25610e8254801b 0x96c30188cf00be 0x3442d82670f7e))) (q (q (w 0x2e0a006c8ef115a 0x1bac0ec41bf8aea 0x70e57380948383 0x28f2006c5ff0019) (w 0x180c467428180ae 0xffe29685708683 0x10262ff81c311dd 0x30841248d7b04fd)) (q (w 0x1804476840904de 0x3600686990d3a 0x874204c06504a9 0xd0613f8341091b) (w 0x1b7a24cccab0c49 0x233c33885af049a 0x9fc1a0800d0c06 0x36478885b135a)))) (q (q (q (w 0x21920e1cd7b0385 0xb74049427f822a 0xfdc21d409383c2 0x16f61c18d668683) (w 0x17c22dfc1dd19e9 0xfac2ef45dd8dc2 0x17c60ea82ca8bd7 0x173634385cd0a29)) (q (w 0x17ce3d18a7b17b5 0x15061d0854118ed 0x29da30dc45507fd 0x1a8a31fc1d5015e) (w 0x642714663817a 0x1c1e38ace8ce3 0x1a14203849d0112 0x5540a9856f0ae2))) (q (q (w 0x281c3d0812f025a 0x1c5438786d10d76 0xcfc081853d063e 0x4342968c288113) (w 0x3e456d80f4825b 0x19fe2978776880f 0x1aaa327c4910c9d 0x1dc42c346818dd6)) (q (w 0x1c6c3878af68d73 0x256463a843a8deb 0x1c8608486a28def 0x161a331c0b90cc5) (w 0x193c31447298dc6 0x193e3c685870c4a 0x1d3e35586b50dc6 0x208a327c7710c9d))))) (q (q (q (q (w 0x4342f947759b46 0xae416b477b8a5a 0x2b9c0178bcc8f17 0x28b43bd47938bc6) (w 0x8fc2ef477b821a 0x82c545479b846a 0x81c5da47bf8096 0x19bc24a864c9083)) (q (w 0xad416a464d8cd6 0x76c5f6485b855e 0x22b6016879a90f3 0x2724473caa91261) (w 0x255e17387fa91db 0x189a146c6fd0519 0xe4425f462788ee 0x95c007438d871a))) (q (q (w 0x96c02581d50dfb 0x6f404b828c935b 0xa36131837a837b 0x33dc4c649d585c6) (w 0x2ea24f1ca87105e 0x2bd250dc0bf16ea 0x14b43424a2d80ca 0x17e62fc85de947b)) (q (w 0x28fe5498cf71521 0xeac26b844516a1 0x2b6e2ff89028757 0x2da630385ff11b9) (w 0x334c3de84470f95 0x2e6c304891a96eb 0x166c1cf859d11ae 0x2cee0828b3a9727)))) (q (q (q (w 0x9525cdc5c30b69 0x2f6e1078bb584da 0x21be56e886f0fb1 0x2bfe56e8aff0fb9) (w 0x12cc6d180b70fa9 0x30ce30387ea97cf 0x17d42f54c358fbe 0x1e7c2978b388bd7)) (q (w 0xd5c1a98da68f3f 0x31d639983b098cf 0x249a59dc52f1675 0x28d45ef4aa39546) (w 0x1f3c17387b698ef 0x323e1fd85de98fb 0x251a655cced1069 0x2fb2669c80f068e))) (q (q (w 0x16543344bed83be 0x2fc43d45958b32 0x1140a548e591ca 0x33d600b807c99db) (w 0x1df2159c2b303a5 0x21c267bc95b0b16 0x11c0a34d49821a 0x316e1828c5a9acf)) (q (w 0x1ec26bbc03b00fd 0x32e26d7c185031a 0x204a6d9c35506a2 0xb9c470495792ae) (w 0xb9c69f4db990ee 0x29c07f4dbb8e72 0x37060c288009b7b 0x370e14284770c51))))))) (q (q (q (q (q (q (w 0x212449088cb1345 0x250429689009347 0xd9c12081469b8f 0x75405782c88483) (w 0x1c2e38582f69b93 0x1ffa6e5c16d0ffd 0x8d40e94dcd8a5e 0x37460b687fc846b)) (q (w 0x374e0b681770f61 0x1eca5c0cb811069 0x201a5d5cdd31756 0x5b43cf4dd382d2) (w 0x1fb40c588ba8f3f 0x5e40b987dc9bab 0x5e40c587d49baf 0x5cc0b687d29bb3))) (q (q (w 0x1f540bf87f49bb7 0x248c0e94ddb9bb6 0x1f7c27488e09bbb 0x378647e81d29bbf) (w 0x74a6f1c4e9114d 0x6243d847c58f8a 0x1f6a6cecd9d0fa6 0x14f44074de39bc6)) (q (w 0x136c47b4de5928e 0x6243ea48f78fe6 0x5cc3d74de782ee 0x25b26f3cde70f66) (w 0x34fa59cc52d1672 0x9d41c54de98d3a 0xd6c6524deb8352 0xd741ad8de09bdb)))) (q (q (q (w 0x224c59c88d09bdf 0x4a451a896c9673 0x37ce20880349be3 0x2ce64718ddf1671) (w 0x13326f5c35d1bd5 0xee464186310a16 0xbfa6fac5a316c2 0xd7460b42ff85f2)) (q (w 0x1cfc0488c389bef 0x320c638850b0d7e 0x2fb2048c5a30772 0x16742d846bf8392) (w 0x2fb6300891a8e7f 0x13326fccab50bbd 0x87c2f14dfb8772 0x336666c88969bfb))) (q (q (w 0x2dce5b9858d1aa1 0xe2a6a8c4c51659 0x20126ffc1a51bee 0x74a700cb5f12da) (w 0x6941c54e039012 0x136c4784e05869a 0x2bf44814e078fda 0x343e68788ee95fb)) (q (w 0x200a704c10f1495 0x192a401c7d309b6 0x1546264e0b80c6 0x7ce02a81f29c1b) (w 0x383e02a80c702c1 0x7a708c06313e1 0xf6e03e808307b6 0x1072104c20907c1))))) (q (q (q (q (w 0x16741ee4245848a 0xa06136828087bb 0x329a1f0c2c317cd 0x644117441d9236) (w 0x1eb614787ac845f 0x177236dc5970db5 0x5b404445978b2e 0x17760e38d988113)) (q (w 0x2cea5c3c339170d 0x14bc3d84b3b82da 0x8ec0e94be78f82 0x384e115831c9b33) (w 0x1ff270ac1071029 0x34fa70bc8970a6e 0x329270cc34b0692 0x369a70dc34b0692))) (q (q (w 0xd6c1c54e1d86b6 0xe361c688c49c3f 0x1faa710c2431a79 0x29aa711c8ef09be) (w 0x7846104a6b83b6 0x225426c88989c4b 0x24cc30488dc912b 0x86c69e495392a6)) (q (w 0x181449c4e278696 0x181449a4e299282 0x18046ee4e2b927a 0x1f0c6e988269c5b) (w 0x18046d44dd39756 0x38c60328cbe9c5f 0x15ba719c4550f91 0x59c4034e358a5a)))) (q (q (q (w 0x21e60e488789c6f 0x31c462081fd0121 0x38e6081831e8123 0x9bc1504e3b867e) (w 0x2ce63018b389c7b 0x2ce471fc60311a5 0x2dd40868b589673 0x228c488896b1206)) (q (w 0x34ea59cca551672 0x181c46c4d3b8a6e 0x26364c6882e91b3 0x1b9469f84d91b4d) (w 0x23c426c89109c83 0x225445348f1928a 0x390e0bb8b2e912b 0x16f2722c2770715))) (q (q (w 0x35ec1c54e478432 0x391c4768e270436 0x389e34c800f0b1e 0xe1c1be8d4b11d9) (w 0x3652713c00f1c4e 0x76c53383490696 0x365634c8295187a 0x36541be8b7305fd)) (q (w 0x3c7138699052a 0xa841478ca685ff 0xb325b9c1e105aa 0xe1c1be8d23041e) (w 0xbfc275859b16e6 0x8746bd42cd801e 0x163c34c800f11da 0xa44716841c85ff)))))) (q (q (q (q (q (w 0x254a20ec26f04d6 0x37e43254b73997e 0x9244a98d2387f2 0x23b420e82d5049a) (w 0x3c34c826b05fe 0xbfe02c843c8493 0x1076476848d12a5 0x3a124c00f0492)) (q (w 0x15c04a441d883a 0x36562ff893e9af7 0x2a241dd80c51671 0xe6c20c85c70a46) (w 0x5142ef8dd30bfa 0x143c0108029005a 0x1a645908589043a 0x38f405782cd0d3e))) (q (q (w 0xe04139826b0712 0x329c14885910562 0xb541508bf90b36 0x92400781e109d6) (w 0x92630189448043 0xb3601083870839 0xe0612a823907b5 0x3c16683870541)) (q (w 0x36544a240218042 0x2a262ff890e859b 0x2ce66eb8dd91039 0x2026fcc1890f75) (w 0x2ad209cc0850272 0x9542ef843b047e 0x389e10e83f900ca 0x21b2716c06102c1)))) (q (q (q (w 0x2db2436c8471192 0x843504b6d80b6 0x68c1164e3d8ace 0x46c08a87f4845b) (w 0x37e66fc87dc9c8f 0x23b26e5cdcb1039 0x33cc4a94b7396e6 0x1dc2364cf391da)) (q (w 0x10ec4ac80350bea 0xfe42ef806504aa 0x39264768953043a 0x3922141c21d0505) (w 0x39260078e3d0ace 0x18da725c25b1959 0x195c1488e4d88fe 0x17d42c78d59074e))) (q (q (w 0x178c3cd8a2d1236 0x2dcc65689590bbe 0xc447689530c02 0x38f4724802f0052) (w 0x68c0a24657801e 0x1c944bb89509c9f 0x25e24a8c7690ec2 0x25442b986170c26)) (q (w 0x25e66e688ae92a3 0x372c0c281790fe9 0x22ac0bc88209b97 0x22dc0bc882a9b9b) (w 0x394e3cd827a9ca3 0x1af44294e5595ea 0x395e00c807e90a7 0x74c148847f16c9))))) (q (q (q (q (w 0x17d42fb858f074e 0x177c2f18a2d12b2 0x23b44e4895316e6 0x38f40188029005e) (w 0x392432b8923001e 0x277603089dc8caf 0x20b25b2c18f1a69 0x20ac30288171c62)) (q (w 0xe7424f8d26902f 0x20b2580cb010912 0x181445c4b738c0a 0x13640064d27916e) (w 0x38f61ac827e9a6b 0x3a206c0330819 0x8640074e4984aa 0xa36178828c9cb3))) (q (q (w 0x27320e1c21d0385 0x18f44fc42f196ba 0x39760d180f89cb7 0x396a46cc8d91261) (w 0x182446d4931867e 0x20aa46cc8d90c0a 0xa40354b7396e6 0x62c3d74e5f8062)) (q (w 0x5e465d4e61831a 0x399608a8dca9cc7 0x1eea733c7a50abd 0x36be6d787ff0306) (w 0x39a641481791169 0x25fa735c1710fbd 0x8641974e6d823a 0x195632a8e4c9cdf)))) (q (q (q (w 0x29725bcc12116f1 0x104c6284a5d823a 0x1cfc2854c518742 0x1afe42086be8a17) (w 0x2bda39fcabd0c45 0x40457b48419572 0x2de61fb8b789c9b 0x2ae657b8ab90c51)) (q (w 0x21b21f0c3e10ee9 0x6043d747758bce 0x5f40c387b090db 0x21b643687d29ce3) (w 0x39ce1a3863d1585 0x25c2606c11d1819 0xf3c2644e758432 0x39e649183a69cef))) (q (q (w 0x177a573cae702bd 0x39c44364e7b848a 0x39c657f887290db 0x250447183e51211) (w 0x385670a890887cb 0x2da473ec6031275 0x144c57e89009cff 0xf963d18a7b07ca)) (q (w 0x1ec60ba816b0f61 0x2d0c57ec10d0a25 0x36944134b4392da 0x234a6d2cde70fca) (w 0x5e445c4dcd9b9a 0x5e44574de7921e 0x3a0e0c687c89d03 0x20b2740ce811049)))))))) (q (q (q (q (q (q (q (w 0x5ac4024de79bce 0x59c40e4e85904a 0x1f4a0b3c7ff0fba 0x1e942b14e8782e2) (w 0x158e5ce858b0832 0x36b66d680b312c1 0x157a692c59b1a49 0x243a744c39b073a)) (q (w 0x61c3e14e839d06 0x22e2730ce610fca 0x182445b4e8b8c0e 0x3a3674588aa916f) (w 0x3a3e480860711a1 0x399a748ce8111f1 0x399e5ce858b0832 0x250245bc8b71155))) (q (q (w 0x236a749c8e30c0e 0x3a5e5b48e959cfe 0x1cd4508846f1759 0x2e742c585e50f4a) (w 0xce439ac52712a6 0xce445d4bad9156 0x3a5c5d687350c06 0x2eb673389528e6b)) (q (w 0x3a5c5d6869f0e69 0x240c30188d08e6b 0x138a39ac735175b 0x27fc2b18e670b3e) (w 0x254c39a8e97173a 0x1dee388877a8e6b 0x180c47149ff8dae 0x1cd639a8e99928e)))) (q (q (q (w 0x3a1a74dc603128d 0x8740074e8782d6 0x1ef274fc5df1d3b 0x3a86455882102ea) (w 0x166c0e5859d1889 0x201c0b588269d47 0x243a752cdcb1162 0x54a753c8d30c0e)) (q (w 0x1a3c5ce4a319462 0x106460485609d53 0x20da5cecb9d0b16 0x3aa44a948378736) (w 0x22c239ac7351d2e 0x22aa6fcce611bf2 0x181c48f4dc19b82 0x27064e088ba9cc3))) (q (q (w 0x1fd271fce3f1221 0x59c74387d502fa 0x3a5c2b1895282cf 0x20045f288208ac7) (w 0x3aa60888a5e97cb 0x2e6a088c111157d 0x4dc7374abf83ba 0x228a5cdc2951876)) (q (w 0x1cd4755c8930c06 0x96c1988cb08e6b 0x6c07f4ead86ee 0x36345cd863119c6) (w 0xd54645832f1ab2 0x9fc09b83510282 0x2c6c1d3857b1d52 0x158c2a985571a4a))))) (q (q (q (q (w 0x29c200dce970436 0x2e6209bc4190822 0x157c0a0c4a1094e 0x6c7448e67026e) (w 0x6e00787351d2e 0x6a09bc137001d 0x1a5c5ce45638d2e 0x6043d94a718036)) (q (w 0x3ab41bd4b9b8fea 0x322e6e088d2973b 0x349640781851221 0x1cd40a081370ac1) (w 0x158c41b8e9714e2 0x24540bc8832826f 0x21f40bc88188283 0x20de13f800e8ac7))) (q (q (w 0x4dc39a801b06b2 0x4de3d88b9a8037 0x24fa1acc9a511c1 0x1d6a39ac8e10c0e) (w 0x30e24d2cd3b15aa 0x151a538c4e31aaa 0x2e8256ac31f15aa 0x15c2211c42d0846)) (q (w 0x1b743ae81550852 0x108c28a87591426 0xb7413e8acc8847 0x2b360f08bf905b6) (w 0x20625cdc6dd02a5 0x1ffa1f0cda307c2 0xcfc53b4ba1832a 0x312432981d29a77)))) (q (q (q (w 0x28d651a84be9b83 0x1dda129c253001d 0x29ec2894e67942e 0x11dc5f24ea98dae) (w 0x233e46788e311a2 0x2f960a9896d1b41 0x178a6d0c04f02ad 0x1b1a756c21b1aca)) (q (w 0x2db40074eaf87d2 0x3ac601d814696db 0x29c2759c69b1225 0xa840074a718a8a) (w 0xde475bc25b1d6b 0x16dc10985909d73 0x55275dc26d04a2 0x3af60818c2312be))) (q (q (w 0x55275fc2670f99 0x7fc43c4ec18206 0x3b1621c88de9d87 0x123e2478099159d) (w 0x22e24d808b159d 0x20c4408822f0f99 0x126e0bc8185031a 0x3054567c06110d5)) (q (w 0x9cc4354ec782ca 0x3b2e12a886a9d93 0x1540af802f1d92 0x3b1c40881830f9a) (w 0x3b1e24d88bd02ca 0x2cde3e68b371179 0x1f46f582771949 0x3b2606e80df014a)))))) (q (q (q (q (q (w 0xa40178b3710d5 0x3b361858ca4966f 0x3b32767c60311bd 0xec4084ecd861e) (w 0x329413b8cf49da3 0x3b240a2835d06b6 0x3fa67ac8111da2 0x21aa764c14712aa)) (q (w 0x1f3459b8cf500ae 0x5cc0bb816d0fde 0x22f40b28ec71062 0x11747674b378936) (w 0x21c20a83a71286 0x52c0a284af01da 0x9d4022835d1bd6 0x1164767445d924e))) (q (q (w 0x21c1eb83a71286 0x329413b801701fa 0x3b3449380a7014a 0x5c6f64cf588ba) (w 0x3b3467a80f5028a 0x39146524cf588ba 0x3b34052813d1bdb 0x1cc70f8ca49c8b)) (q (w 0x33d472280f5002e 0x1f34408845d1d9a 0x574418817702da 0x2cdc24d88bd02ca) (w 0xe2c03980f488bb 0x3b3a098c1350262 0x1e462c8cf58876 0xd6c1c5814f00de)))) (q (q (q (w 0x3e400b8019194a 0x3b344a1892701ea 0x4cc0528dec9c3f 0x4c676681311c3e) (w 0x37b6076802900f9 0x387e07b8955010d 0x17fc00782131279 0x391613a80711d96)) (q (w 0x20c763c05f10d5 0x387c30188df1c8a 0x37ac4a18ded029e 0x4c413a804506ba) (w 0x5b43e68811124e 0x126c45e816502ee 0x20c2098c45d166e 0x59422e8131178e))) (q (q (w 0x1540b04131966e 0x5cc0c488310f9a 0x59459b81310fde 0x1de03b814e8263) (w 0x4c422ec69f1225 0x2cde08d809e8937 0x244a20bc4170bbd 0x2c7c7674bc78d2e)) (q (w 0x5d44188943163f 0x22f409889130f9a 0x2c7c4894ded8936 0x1646bb4b1f8262) (w 0xed430089349c3f 0x244c49384e3087a 0x20442bc8ec70262 0x22f458f883102d6))))) (q (q (q (q (w 0x4c44898ded0936 0x3b3a58fc9431d9e 0x250c2ff893d07d6 0x37b620f89270a06) (w 0x244c493803f0a05 0x160c2818ded0262 0x244c4938b1f02ca 0x39c0b04ded8262)) (q (w 0x163a722c05500fe 0x34f410181f70b6a 0x90c65280870bf6 0x52c59680a501de) (w 0xa402c802b028e 0x5ac4088cf5048a 0x9142098e451062 0x160c27b85031bda))) (q (q (w 0x1a5c24d88bd02ca 0x244c4938b1f1286 0x17fc49e44138262 0x34f6767894299eb) (w 0x17f41228243029d 0x104c22f8d3c848b 0x3b3a098c1311226 0x96c696441380be)) (q (w 0x3bc0434ded801e 0x160c2818047028e 0x594567815e9c8b 0x4c43e681751062) (w 0x2044087849b117a 0x1f340ba81811062 0x4c624d88bd0262 0x1f340be822f1021)))) (q (q (q (w 0x1fbc0b88831030e 0x4c624d88bd0262 0x126e01d810f028d 0x2bd2567c2fb1949) (w 0x6640ae4ec78436 0x1b6435b8b169d97 0x94445682589da3 0x22b610c82d31ab6)) (q (w 0x2e82769c5731161 0x2e8629688b10a6e 0x86457a8cd103a5 0x11b603d846c9dab) (w 0x12f276bcbbf04a9 0x9440074ed9945e 0x3b7623b85169db7 0x31a2373c6e7097d))) (q (q (w 0x19c00748419082 0x8840328d289dbf 0x34a66628c568443 0x3a770c2851145) (w 0x7840074ee39516 0x103403280349dcb 0x3a773c3f71616 0x1940074ee984b2)) (q (w 0x1f7405b88729dd7 0x8cc11583209ddb 0x39c64378e708467 0x3a576c28515d9) (w 0x1d8c0074eef93e6 0xbc608682f09de3 0x225a779c4770a25 0x3a1b5c8a506d6))))))) (q (q (q (q (q (q (w 0x18c1a04ef592e2 0x3bde579800e8683 0x2f967008be5112d 0x21f43f28aa11b59) (w 0x5c46d64aa19162 0x2e7610d8b9c9b5b 0x22aa700c26706f1 0x1cf41064db99b72)) (q (w 0x89c200820d87ce 0xc8c18f8afd0a2e 0x1e1c3c286bd0eae 0x254a113c10d0c52) (w 0x17ca1f3ce970b16 0x84c5da45f38a6e 0x2cf60b88b3c8e7b 0x317a5dac16b1001))) (q (q (w 0x2fe40074c5f820a 0x3bee5ce800e9df3 0x5522abc5571acd 0xd34196497592ea) (w 0xd2c1358cb09acf 0xfa45d34efd841e 0x2e9e4df843b087a 0x2cd61d383b51669)) (q (w 0x145277fc4550ae1 0x146c2424f018a5e 0x1c9c37d4f038942 0x1a1c2e585148df7) (w 0x362c3338c688b97 0x1d6438480bf1926 0x11dc3aa87831466 0x134c26b872e8e4f)))) (q (q (q (w 0x15cc52281288eab 0x41c7804f0589b6 0x113c2298a509e03 0x10f41e88c58889f) (w 0x195c48843d18876 0x114e0f086950d2e 0x356c6ee82b505ad 0x2bca62cc1db1246)) (q (w 0x1c6c4ae81550096 0x5ac16b82dd1696 0x404192811b105e 0xd2c45d8453128e) (w 0x114e62c8355101e 0x2cac2c785db11d9 0x3164121823708a6 0x3166432845383c2))) (q (q (w 0x1e540f0858f19e5 0x29923cac20f08a6 0x76c49187951ab6 0xb64229cc5908a6) (w 0x331c11e8ddc8f2b 0x114c532c2b504a2 0x21923cac7950432 0x8643ca82590052)) (q (w 0x1a74010445388a6 0x1e5608d8e6e8043 0xb4462cc1ff1a21 0x9ea783cddd08a6) (w 0x3c26688825900ae 0x114c1688f0b8432 0xbe678382f90392 0xca24b0c96106ed))))) (q (q (q (q (w 0xb3c17c820f14ca 0x83e16a845305a2 0xd2445d816b12d1 0x2bcc65681d304b6) (w 0x40441783311246 0x76c08a8029101e 0x2bc3ca832f041e 0x5d44fa420f88a6)) (q (w 0x1843e588bb105e 0x12c02b825b194e 0xa3c169825904a2 0x2bc4918331041e) (w 0xb4c52d420f88a6 0x114c1078329065a 0x19c4042420f8432 0xce4317428f9c8a))) (q (q (w 0x138c00c8e1e85f3 0x2942ab85030b06 0x9c41368ddd08a7 0x203c22f805f051e) (w 0x5c40b587cb0fda 0x22ec491816502ea 0x23fa147ca01105e 0x114c0e9462f8c02)) (q (w 0xfdc66f445388be 0xda619783688ce3 0xda41698c13019d 0x3a14457436981f2) (w 0x17fc6da88a08f2b 0x11dc28887590e4a 0x18dc0068b1f0f2a 0x2b2c17d82ad1826)))) (q (q (q (w 0xfe412c836905ba 0x12b425781d30066 0x19c45868b1d074e 0x1a5c293841107a2) (w 0x117c02f8cff07c6 0xa3e14784531402 0x140a1e8c5ff1019 0xa3c2c1845387da)) (q (w 0x2032147c45f19fe 0x22e247fc9410a6e 0x160a4b4c80d02d6 0xb9c4474a5b8a06) (w 0x2c2c1474a65914e 0x117c585428f88be 0x114e2298cfe963f 0x2fc1b58d971461))) (q (q (w 0x21c42f38b8686d7 0x221c5268873110a 0x3431b8a8706d6 0x2b2c17d82ad1826) (w 0x12b4257836905ba 0x642718b1d074e 0x9c12c807f03aa 0xea41f18697081a)) (q (w 0x149c58f828f087a 0x33fc22f85830822 0x96c139845303a6 0x192c138805f04da) (w 0x2c32147c45f00be 0x140c2c185450ce2 0xbee34b845f07d2 0x33fc17d81f3051d)))))) (q (q (q (q (q (w 0x5ac409428f801e 0x4c45ef42fb917e 0x228a1b4c8891062 0x22c21b5c903021a) (w 0x286471d44539bae 0x12f45178d8a8c97 0x362c5148c528ce3 0x229405b8f04963f)) (q (w 0x2e1e44b88990fb6 0x23ca66fc42f0979 0x2bc0258db593e2 0x2bc05f8db49baf) (w 0x8742f14db5924e 0xfd43c94ddd87f2 0x24d430089428f27 0x2d3e5a784ba9c3f))) (q (q (w 0x33a271dc54f181d 0x19c1b44ce98346 0xb940b8805c9c8b 0x3e41ef8b129d0b) (w 0x87c65743df81ea 0x1de03d80769627 0x17f2657c06512a5 0x19ec2ef8d750742)) (q (w 0x2afc2e185911aa2 0xa540e38caf0b7e 0x1940168219059e 0x344411e8f0a859f) (w 0xa416782d310ca 0x35cc25d42cf8042 0x24340b987e8995f 0x5c42294d739056)))) (q (q (q (w 0x114e59c87e5104e 0x2aaa20bc40f082d 0x2a622bfc43d0afe 0x381c4884a9980c6) (w 0x22ec66983789673 0xfce1f985de9aeb 0x209a232c41708c9 0x4547584f079956)) (q (w 0x3c2e0b28ea513ae 0xb4c10c82cf04b1 0x325445842cf8d2a 0x39a6734890a992b) (w 0x112e5ba844b1221 0x2ac2167c2cf001d 0x16425bac121022a 0x3c366208b0907f2))) (q (q (w 0x176a01ec03d07b5 0x1d2448143db8436 0x7e456581d29e1f 0x3c46520800e9597) (w 0x12f2789c1e10b6d 0x8745454f15816e 0x19c0638e311e2f 0x9cc6968a009e33)) (q (w 0x2a2c72f4f1b833a 0x1ec5854f1d805e 0x103c21e4f1f9a5a 0x192c5af4f21887e) (w 0x3c8e139800e8c97 0x188657e86211479 0xb622d6c5ad0b89 0x10346b542cf859e))))) (q (q (q (q (w 0x1716553800e85b3 0x18d4666868d14cd 0x3c444a94a3d852a 0x3a553c29505a2) (w 0x257438d83791c96 0x2004410816b02a6 0xcbc08081150236 0x2bc01088ab052a)) (q (w 0x392e73588209ad7 0xb5c1988e591ad5 0xa545338295154e 0xc0c62c800e954f) (w 0xcc415a8d6b046e 0x2a9c5948c3d14ce 0x3ae47694303852a 0x1d3451c87250eba))) (q (q (w 0x1a346db846f0972 0x2a9e1988d030d42 0x2ca633a8d8f16dd 0x32c5538a7f16cd) (w 0x28f42c68b09001a 0x2ca461d885b015e 0x16cc1df4aa7987a 0xc140628d590b8e)) (q (w 0x2a9c5c780ca96df 0x2dbc51e858d1612 0x10fc4ac83a91652 0x8dc10f802b0066) (w 0xa5416c8441064e 0xc9e61d885b187a 0x28f645d87b1105d 0x30a2553c5ff1b09)))) (q (q (q (w 0x230434b88b10a5e 0x1ffc0a986d70be6 0x3ba2594c81d115e 0xa54193832f0052) (w 0x2dbe696800e864f 0x1c6c61ecded06f1 0x1ec455383be98b3 0x59c22f8d4f147a)) (q (w 0x14bc2b847b19d4a 0x281c41a8697104e 0x30f438e87230be6 0x25740a98e47104a) (w 0xcc414a87b118b2 0x45408084411876 0xc44ac81210236 0x117c3dd45f38052))) (q (q (w 0x1ffc59481691d4a 0xa421f85f3103a 0x45408d81210062 0x110461d83310202) (w 0xb44057829505b2 0x131c59f42d1864e 0xb6621f806b0b1a 0x18d43d685a103a5)) (q (w 0x10fc16c81df0b5e 0x2df411b802b0066 0xa5419382d11656 0x356453041df9876) (w 0xa5459582371596 0x3332168c2b503f2 0xb6614a86350d1a 0x16bc6ac826103c9))))))))) (q (q (q (q (q (q (q (q (w 0xc4014843f05b2 0xb5c0fc82b505a2 0xa5461d81df05b6 0x33220efc0210606) (w 0x38043e641e5839a 0xb4626c856e852b 0x3662167c2cf05a9 0xc3c1c542d58b3e)) (q (w 0x5a43dd42d784ee 0x5a609b87ff103a 0xb5a16cc4211cfd 0x64424d42d7835e) (w 0xb6e0d585568323 0xa3a181c41918a1 0x71c01e428f8362 0x6ee0dd86f2807b))) (q (q (w 0x3c72193c16b1d79 0xe44247449b8052 0x155e08d8ed4891f 0x195a1c0c1c70701) (w 0x1842ab45f38cc2 0xe0613683808aaf 0x1364346c69d127d 0x3a3d6cc9d0de7)) (q (w 0x9bc00747b1949e 0xd5c1a98d58947b 0x2a9e0908e6e94c3 0xb42565caef1031) (w 0x1a5c4854aef9412 0x2cfe51489de9653 0x10ea5bec9ad162d 0x201a28ec9590a3a)))) (q (q (q (w 0x11dc3bb4c3b820e 0x314623b86a4987b 0x16b262cc8251066 0x179c62143d387a6) (w 0xff620783fc8b5b 0x18da2f3c0290079 0x38dc3f247678ece 0x4142114cc99bb6)) (q (w 0x277c5148b9c999b 0x27fc4e74d4f85ce 0x2cc43d49cf8672 0x8c0a749ff8fc6) (w 0x522091c1231ad7 0x6bc00e42418482 0x2e5a07dc0fb01f2 0x3a0d7ca030406))) (q (q (w 0x26a440e4a0397b6 0x2f6e412881b106a 0x2084468810d1125 0x5629780149043) (w 0x3a925d9c1f71765 0x22fa6c2c1650296 0x2b2c41941418282 0x299653288709b33)) (q (w 0x221c45d82e71289 0x12a6254865e9b6f 0x36b26f6c2e718a5 0x99c3d94dad8672) (w 0x2f6c700c81d105e 0x2b660da8ad897b7 0x22a271bc52d11c5 0x391e54a87fd068e))))) (q (q (q (q (w 0x2342091c1230291 0x121c29248d19c6e 0xce408944878a46 0x176416a85e28227) (w 0x2040d18b4c85ab 0x266c2b840818106 0x145c50b83229337 0x178a71bc477050a)) (q (w 0xbc2c489710b5e 0x57c78c8c190062 0x12fa735c06702c2 0x2902517c2cb145e) (w 0x19c72a4e6f84fa 0x84c5d9827a9cab 0x19c0b0807b1caa 0x180449c4e558042))) (q (q (w 0x395275ec9471cff 0xfe47188971018e 0x23b4696802f1c16 0x382e4ad895300ce) (w 0x395653980e31401 0x1f0a6afcd5f1295 0x36bc40388b10302 0x3b4e10e8f089b5f)) (q (w 0x15bc2b984451b9d 0xc7411281ba9dab 0x3561e380d49e13 0xf1e13682711971) (w 0x3392788c05f1525 0x360416b4ce5878e 0x2dce0ee8b729e3b 0x209c229834d1bb5)))) (q (q (q (w 0x17c5cb8a909e4b 0x271618c8aeb138a 0x36cc1a883c716e6 0x2a4478882569523) (w 0xd446d983c7138a 0x2716792869f02ce 0x2a1a548c1c919c9 0x34ba4e2c9c5185e)) (q (w 0x27164e281671bb6 0x2dce1c5830b1969 0x2dcc1a4834b1971 0x20a5b9c2731e3a) (w 0x33fc02f8c2f804e 0x3a9452a8cb588be 0x33960b289c516e6 0x3a94672828f14a9))) (q (q (w 0x5944e28b731052 0x2a446d9827e938b 0x59c5a54a91938a 0x1f54179881d0fea) (w 0x31477c42f3903a 0x161c37d828a96e7 0x144431180970b9e 0x11dc62c8cbd0a26)) (q (w 0x208a04bc833104a 0xb74177809716e6 0x2aec50982c30b46 0xd1c41985470f42) (w 0x20ba04bc021103a 0x25c33583750c2a 0x1e9c392897705e6 0xd1c56b85470f56)))))) (q (q (q (q (q (w 0x20d43fa8021103a 0x278c41840979066 0x138c34d80970517 0x149c4148b0d0aaa) (w 0xbbe50b8af6812f 0x3a179c2851349 0x2b1440d8137138a 0x2b5c40e8d9905e6)) (q (w 0x149c34d869f1066 0x155441a8b0d104a 0x206441484e30fea 0x26344f18831012e) (w 0x1bee1ed800e812f 0x22824d2c30b0715 0x3da4e2c8a30bfe 0xcb2562c0fd056e))) (q (q (w 0x5ac1bd4b738052 0x339602b800e98b3 0x34be0828d9f0ff9 0x15562ac88090aa9) (w 0x15666cb8d2f112d 0x22aa697cea902a5 0x1eda6cbc801066e 0x1f026cfc87302ea)) (q (w 0x21ea6d9c8af02ea 0x5ac4074d499a92 0x392c4554ea9905e 0x3be612488e09c97) (w 0x28cc25e84251315 0x262e4ae875d0db2 0x11dc0948a7d0eed 0x1dde583801a8253)))) (q (q (q (w 0x29f623f84f10995 0x1f4c3f281850fb9 0x3c760be88069e23 0x3c9643e8a1b104d) (w 0x25c2793c5271dfd 0xf2c0454f2980ce 0x2f165e283209e57 0x3a796c05b001d)) (q (w 0xd245574f2f80be 0x1f2c0ba882e955f 0x367c40c4f319176 0x11dc3938afc9b3f) (w 0x3cd61fc873a9e67 0x18f46344f378772 0x217c67783a69e73 0x2f5e01d8bd690bf))) (q (q (w 0x22ea677c5ff1171 0x127c07b4f3b8bfe 0x20b459e87ea9e7b 0x19e41674b3d91de) (w 0x24946a988e88cf3 0x23a62cc859311f6 0x1f043e78c510fa1 0x354e6d9882498a3)) (q (w 0x36ce4188b591225 0x3cfe629895f12d9 0x12412384190295 0x3cf62528f3c8093) (w 0x3b8a513cb9f144d 0x126c0074b9f8052 0x3a7a1c5231e83 0x37740074f458e76))))) (q (q (q (q (w 0x219e1fc88669e8f 0x39d27a4ce31001d 0x5ac4044e7580ca 0xd27a5c8b51052) (w 0x2c2c1f6803f081a 0x32d4007403f80b2 0x4dc14781651002 0xdc47528e871012)) (q (w 0x3a09bc8010fea 0x1840074cb599fe 0x3346668800e9d0f 0x155a58cc1c91631) (w 0x3d3610c811b0c8e 0x20027a7ce75001d 0x37727a8c6031dd6 0x2034405850f0b5e))) (q (q (w 0x20042ff86010ff2 0x180c400843f0c06 0xfe41e8450f9ea2 0x143e30188010a1e) (w 0x20023fcc02f173d 0x143c4074b9f8c0e 0x16cc1038c208a1f 0xdec5be8bde840f)) (q (w 0x2df639286dd0e12 0x1a0a0e0c5a50381 0x2cd22d2c3750c32 0x188c2378baf1446) (w 0x18742a087730b0a 0x186671085da8a83 0x1d9630886170ec9 0x314a59ac5ff105d)))) (q (q (q (w 0x8642e84a099412 0x3b2a2e8c8650aae 0x99c45c4baf8186 0x3c841d34e218f92) (w 0x39de73b8b989d97 0x3b2e1dc8c831d95 0x19ea7a8cbc308fe 0x162c57147678ece)) (q (w 0x3d56274868c9ea7 0x55c0a9804d0e41 0x6ac75f88bc8e43 0x5ac5ea41ad835a) (w 0x1c641a388310bca 0x4844088d5f0236 0x86c196894b022a 0x2d043018ec497ab))) (q (q (w 0xc438c8b21156a 0x362470d832d0052 0x163c10d89431dfa 0x353c4a44e1b9b8a) (w 0x2f540ea88890d2a 0x96c13e82591516 0x86c658832916e6 0x204445e883102d6)) (q (w 0x29046da88889a9f 0x54c0aa80af0096 0x180c38d88df12ba 0x1f3275fc8bd06f2) (w 0x96c1338aeb0826 0x353c19883251d7e 0x40445e883102d6 0xc9608a811b1022))))))) (q (q (q (q (q (q (w 0x2522209c4d91939 0x16e446f4d4f8d2a 0x250c30089350c06 0x3cdc4794ec590d6) (w 0x25427abc86b09b2 0x3d5c34c88bd05ce 0x237c0988ec51112 0x24d434a89490c06)) (q (w 0x2f1c762c9430c02 0x3d6e0c78d309eb3 0x3d344354f5d90d6 0x96c4fa4f5f924e) (w 0x3b1c53588bd0096 0x309c19888ad0042 0x2bc493887f134e 0x237a456c86b0432))) (q (q (w 0x2d04297873b199a 0x45448287631022 0x2b8c01881210052 0x20c4098886b115a) (w 0x17fc4a14a6b9ebe 0x29ae5358f61927a 0x249c2e888ad1061 0xc944a148ad90d6)) (q (w 0x22b4571858f0d3e 0x29ac489813110d6 0xbac16443259ec2 0x3b3c5c28970915b) (w 0x3240668061043a 0x14f42b84a6b90d6 0x13c3e681b11226 0x36d43f788df0852)))) (q (q (q (w 0x281c5af8ec11a1a 0xc8444487150d76 0x95412b820b03c2 0x40c19f816510d6) (w 0x95410e8e2a8363 0x204441881b110d6 0x250a0d8c8a51296 0x1c3c18f827d1d7e)) (q (w 0x21ac1b883790e36 0x2e1612d8103067e 0x33f44898d611445 0x149c6af853d135e) (w 0x192c36b827d013a 0x24f446f8db516be 0x22244a185ff0c06 0x84653838506fe))) (q (q (w 0x6c470f8b85117a 0x252c0b2886b124e 0x229440888310206 0x6c6032886a813b) (w 0x34f21bfc6031285 0x22f204ec09d0362 0x6c61bc85711a8e 0x1d6450987250eba)) (q (w 0x41c5e785150c1e 0xf8c67e89051abe 0x19c19f81650876 0x17fc49e825b10d6) (w 0x24121c2c94b1022 0x249c08081071a0a 0x8a401c820c8c97 0x29ec09783210a2a))))) (q (q (q (q (w 0x6c201cc6cf0e22 0x6c60b2871d0ebe 0x2414106c11d1a09 0x59449381b10072) (w 0x19c49e864b0842 0x8346af422990d6 0x110403d87cd0452 0x96c2ff893d070a)) (q (w 0x252c408833f124e 0x24f2106c86b00ce 0xf04114c5ff0c96 0x67c45e87cd04ce) (w 0x21ac03381650342 0x1e8463c81b0833f 0xc843b2870f0e22 0x244c29e822902ca))) (q (q (w 0x83412a820b033e 0xcfc43580671286 0x2744a588a51022 0x67e26f8f14813b) (w 0xb0204ec09d1a79 0x29ac0b041b1861a 0x19c0aa8830841b 0x39c2114c86b0096)) (q (w 0x3ae434d85830a06 0x24d422f85750a4e 0x180449e87cd0d0e 0x249c2ff82670c22) (w 0x250c45e837710d6 0x1c0588ad0861b 0x5540a982ed04ba 0x6ac41887ef0f9a)))) (q (q (q (w 0x212c04e8195034e 0x2c618c8925119a 0x7c4058830d1a79 0x1aec38d87a106ee) (w 0xce419087150e1e 0x19f434f88bd0782 0x14b460789048163 0x36d40a942ed8a4e)) (q (w 0x3d74106430d8452 0x8a418688310326 0xbb42b887690dba 0xc364a180211112) (w 0x204419f853d1335 0x24f43008935061a 0x328c4a184550bfe 0x34f4058891310d6))) (q (q (w 0x1e843bf430d86e2 0xc8438a870f140e 0x8147668b4c870b 0xe2c12a843d0472) (w 0x6a402f8083010a 0x21ac22084550f9a 0x1b741148094840b 0x15c42ff8769127a)) (q (w 0xcc419f8811040a 0xc340588913070a 0x24f2102c86b1a7a 0x241408b85ff17b2) (w 0x149c29e852d1022 0x2c448982050473 0x2042102c9431a7a 0x8e43b242ed85da)))))) (q (q (q (q (q (w 0x22f41e083391286 0x2c44898d3d040a 0x6c605281b0840b 0x33d41028f591295) (w 0xc1456742399286 0x21ac6468ca2860b 0x22241828bf8861b 0x2bc05a80bf0fde)) (q (w 0x2c445240b590d6 0x2c6435820b0436 0x12c44482131515 0x36cc5ad80bf016a) (w 0xc16489815110d6 0x2fe21c2c2ad1481 0x13a46a743c18182 0x212e019843e8a07))) (q (q (w 0x2292281c5030fdd 0x4c44358b9d18a6 0x34cc3e6493d85ce 0x21ac223845511be) (w 0xd3c6a544478882 0x39121a7c86b1c36 0x1c124cdc86b0096 0x2d042f1470585ce)) (q (w 0x2a5c1bc49af9646 0x1c943ae8571061a 0x3c0429787591426 0x26bc1f183f5120a) (w 0x4c4435806704b2 0x34f4092831904b6 0x1d445b141259ec2 0x21bc4a8430d98aa)))) (q (q (q (w 0x2a2c34a89431292 0xc344a58e1f0a06 0xc3643580670262 0x840c9820d1285) (w 0xfd4482830d117a 0x19c12c89af07c6 0x3d747b0825b10d6 0x8e410581251022)) (q (w 0x2042106cd3d0262 0x3d847ae821d024a 0x4964358f5f114a 0x22f451581d50b11) (w 0x192c44488110326 0x1fbc1bf88df1e32 0x58c0af80af024a 0x8340808f6100c2))) (q (q (w 0x21ac12d8f5f114a 0x87452741258262 0x34f47b0886b024a 0x58e696886a824b) (w 0x34f2106cb7d0e99 0x229408689051a0a 0x2ea41b4804b15d6 0x20c4098886b124e)) (q (w 0x8e64448f61024a 0x3d844358f371a79 0x8e611c830d91e6 0x82c1028ec51295) (w 0x816098886b04aa 0x186c7ab8d4f1295 0x81402f87cd165e 0x20c4098886b021a))))) (q (q (q (q (w 0x1f32102c943024a 0xfd402f85231e4e 0x4c443589271a0a 0x17c14a88bc86d3) (w 0x352c575834f0662 0xda44828205114a 0x3d84098886b1286 0x8e44ae875d0e36)) (q (w 0x387c43582a11a7a 0xc146eb416382c6 0x4c44938b5b1b66 0x237c09288310ace) (w 0x250c30089350c06 0x9b405a8a36840b 0xea41dc87cd11e6 0x21ac102844708aa))) (q (q (w 0x58c09288310262 0x180449a860311be 0x2d45cd42059286 0x1f3447987ab04da) (w 0x11542b485050556 0x1104307844d08a2 0x20c40988925119a 0x1a544a58163024a)) (q (w 0x237c1028f571292 0x180449a886b0c06 0x14f417642399286 0x49441881311852) (w 0x3d5c4a486951296 0x24d430188df040a 0x8e611c89430c02 0x23cc05f85b91111)))) (q (q (q (w 0x134411c80af1bf6 0x180446f8935040a 0x20c443589430c06 0xfd43cd4205824a) (w 0x21fc452810d120a 0x494418886b047a 0x8e6102810102c6 0x9342da86770e89)) (q (w 0x23cc4f88dfb0772 0x249c3008935016a 0x58c092883110d6 0x2d64a180af0472) (w 0x3b1c45e804b13e9 0xcc41578ca504de 0x21ac10d887f065e 0x96c09288310262))) (q (q (w 0x8e4102810102c6 0x17f42ef40b5816a 0x148c125854d0a9e 0x204448283f51a0a) (w 0x2d44528103021a 0x20c443589270472 0x8140808163024a 0x32042b940b59a7a)) (q (w 0x2574519875d097a 0x113c2b941258db2 0x1c8c5348a070a72 0x3d820b1cc550672) (w 0x7dc2da40b5816a 0x115c5f041f78406 0x8e605a8bc6840b 0x1172125c0b51d65)))))))) (q (q (q (q (q (q (q (w 0x257454e424d816a 0x1fbc418871b021a 0x69c0ca8c550f9a 0x4c404e81ad0356) (w 0x252c45280b51226 0x4040588258813b 0x249c5728d051682 0x2d4489813110d6)) (q (w 0x12cc435877300ca 0x180c46f894b061a 0x280441841ab9286 0x6b64358101021a) (w 0x1c6c4ae822904b1 0x21ac09881e11d72 0x9646e48160852b 0x28944dd82291062))) (q (q (w 0x24f4173871b12ba 0x6b405882951112 0x237c0d58905013a 0x93445e83390c06) (w 0x2d448981311296 0x2524452830d10d6 0x244c34b89430496 0x266c767409d816a)) (q (w 0x2c5c69b88308163 0x3b1c57981d504f6 0x28940588aeb0ec6 0x24f4173871b12ba) (w 0x244c444869b1292 0xc944a1830d016a 0x8e470d88bd1296 0x3632058c09d10d6)))) (q (q (q (w 0x35e45fc40b5847a 0x86c19280b103c2 0x21ac04e82391b8a 0x352c12d8bd48163) (w 0x386c6e288bd0162 0x3d84435809d0472 0x2c603385b6813b 0xca204ec09d1c3d)) (q (w 0x7841288d7d016a 0x7844d08a56816b 0x4c6010821b1176 0x78412880211ca5) (w 0xb402b8d7d198e 0x89a0d5c21d1516 0x73476941ad88ee 0x32ec11f8a788453))) (q (q (w 0xa441508203046a 0x78401088b51986 0x78476942398356 0x73414d424b8042) (w 0x8e476181ab0496 0x8442a82a10262 0x6ae79d88b88263 0x272c11cc0210262)) (q (w 0x1f7c30187ec8497 0x3c79b87de849b 0x180430187eb0fd2 0x1f5a14ac7ed0bfe) (w 0x330404e42a19a62 0x144a176c3a90557 0xbe2182c56b096a 0x14ac52842f98a5a))))) (q (q (q (q (w 0xecc5b5430d8a52 0x3c42192c9bf074e 0x1f946ec83710542 0x2fc404e434f82ca) (w 0x1f413987d686d3 0x119461942098412 0x1f7c2da83b715c2 0xcfc34c87f286ff)) (q (w 0x2c241bf81d514ee 0x843ec809d050a 0x1f7c78d87d686ff 0x7cc1bf87e90c12) (w 0x584057802f0202 0x8c104811b0fb6 0x1f5a104c05502be 0x57c017802112e2))) (q (q (w 0x2c2450f8c3486ff 0xbc0f9820906fe 0x1f4c6ed805502be 0x1f941a787dd02ca) (w 0xdfe3bd809c8413 0x20cc3e781771229 0x1fb405b8886888f 0x2cbc5f3856e88a3)) (q (w 0x1f9405b8d4488bb 0x11442388f0e88cb 0x168415944519222 0x12d605982948567) (w 0x1f82281c6390139 0x47452f44b5896a 0x9f42f889a08a0b 0x222c6c48e190652)))) (q (q (q (w 0x1b6435b82cd0042 0xee4018873a8a73 0x14e410d82cc8ad7 0x5b434f89148a73) (w 0x1ab217dc81305f6 0xb7c23b809b0686 0xb2c25f837905c6 0x1adc519871b117e)) (q (w 0x28c436c895d0a72 0x7541d480bf1752 0x204c12c843f1116 0x126c47a82fb120e) (w 0x48408a80650062 0x24a408d856b1066 0x96c18c8101109a 0x337449f409b995a))) (q (q (w 0x39d40ef858f0c0a 0x26c49b84210062 0x34fc11e84088137 0x26c5168647065a) (w 0x1cd410d8ef90137 0xd0e34b894c8633 0x30ba18cc0650631 0x17c67f845f051e)) (q (w 0x22ac0b28f4b02d2 0x3a940b38603001e 0x1a6c75245399176 0x16d65da88aa8ad7) (w 0x17c6287816b0a71 0x337c5ef463993c6 0x1da43ae86dd1472 0x1e8c2e5464b817e)))))) (q (q (q (q (q (w 0xd3c3ee45cb94f6 0x9c473183c6869f 0x278440d43c784da 0x24ea33bc81d106a) (w 0x5c43d746078c0e 0x5d43ea46ad8f66 0xc7a0c3c6ad030e 0x3c22356c10d0672)) (q (w 0x1d160f8828505be 0x55c217842916a1 0x28346d047519316 0x15c5bd477b8892) (w 0x1ece53c809c8f5f 0x20ca3e6ca750645 0x120c04e47d39a0e 0xa6e30e829a8907))) (q (q (w 0x272148c2910139 0x194c04e42938526 0x18d631a809c8ca7 0x272319c6330139) (w 0x162c04e46378c6e 0x196630e86588b17 0x197232dc61d0cb5 0x18742c8465d8c3a)) (q (w 0x18b6316809c8b23 0x272318c6310139 0x187414c462b8c56 0x122630e84888533) (w 0x27201bc0370139 0x120404e447f88fe 0x122e30e848a8903 0x27214ec61d0539)))) (q (q (q (w 0x187438c46518ca2 0x1f56583809c8e33 0x2722c7c61d0b1d 0x18745ff47d79806) (w 0x1fbe604809c8fc3 0x272408c9810139 0x1e9404e455b8ab6 0x20c6556809c8f4b)) (q (w 0x30e242acc050139 0x253c04e486b8c3a 0x2296624809c9113 0x13e23bcc7790139) (w 0x18743b944f98c3a 0x22f65f9809c8ee7 0x272466c61d188d 0x2dc404e48df9666))) (q (q (w 0x23d630e8c2a91e7 0x32da482c61d17ed 0xae404e49138c3a 0x24965fd809c8573) (w 0x3572493cd010139 0x18746ab49358c3a 0x24f6632809c926f 0x2724a1cbd10139)) (q (w 0x36ac04e43dd87ba 0x252e616809c9293 0x2724a7cbb90139 0x287c04e49819816) (w 0x1e2e3c5809c9317 0x2724cdca3f0139 0x187404849e199ee 0x278e6fa809c8123))))) (q (q (q (q (w 0x27243cc61d10f1 0x187418146558caa 0x287e30e8b008607 0x2de235fc61d0d7d) (w 0x6c04e4a3f8c3a 0x26d64da809c8037 0x2721acc61d06b1 0x18747614a419656)) (q (w 0x29d630e8d2894d7 0x27253cc61d18ad 0x187475d4a979b82 0x2ab630e8b86953b) (w 0x2f2a567ccc30139 0x77c04e4ad18c3a 0x2b9630e8c2683bf 0x3c32580c61d1909))) (q (q (w 0x298c04e4b078c3a 0x79630e81e494c7 0x272243c61d090d 0x273c04e47778eee) (w 0x2abe557809c939f 0x27242fc85f0139 0x18744744b2b9ea6 0x1d9e3b3809c91d3)) (q (w 0x272599cf510139 0x18744d74a7d94fa 0x29c630e8a70935f 0x272232c61d08c9) (w 0xf9c04e461d8c72 0xf9e63e87ba813b 0xe9a31cc9c11145 0xb541f58e7917da)))) (q (q (q (w 0x24425a0c8ed12a6 0x64c6984b4d8c06 0x191c2cd855696bf 0x30946e2821b0236) (w 0x21922abc21b0236 0x280474b43838706 0xe0e08d85570706 0x17422abc2e71ce5)) (q (w 0x277448284831546 0x2bd413d48658236 0xd541178383154a 0x864030811b065a) (w 0xcbc03083831dae 0x277608d8219065a 0x32ec6f080151b21 0x2bd42e8892b18ce))) (q (q (w 0xd5c34a8b670a1e 0x219419889dd1c7a 0x8641c1832d0c8e 0x29bc061811b00c2) (w 0xcfc2e68320802b 0x74a1abc1070a6e 0x1d6a1c1c27104da 0x384452c45cd9cce)) (q (w 0x15ec2b24865916a 0x148c29285df0942 0x1ffc3ad88af07f6 0x87400a888f1182) (w 0xfec09d85228acb 0x112479b88aa8277 0x4ec4578ba10ae2 0x8bc0ca87bb1162))))))) (q (q (q (q (q (q (w 0x18446081590aca 0x34ec3ff413b843a 0x4ec52f8d310202 0x1c1c3818a070e22) (w 0xa1443280af0596 0x75400a888f1182 0x162c0e1413b8b12 0x4ee0d5813b02b3)) (q (w 0x22da224c0611325 0x4ec22445659cd6 0x21960878a6c8af7 0x15ee09d857b1a4d) (w 0x29622b2c5651a4d 0x18452f80311612 0x15962bd81650aca 0xa542bdc17d0a1d))) (q (q (w 0x38b40b28d310186 0x214c3b448b582ca 0x214e534856f04b6 0x19c5848033149d) (w 0x1c6c5128d8a9327 0x23e426c890693bb 0x217404785709547 0x245445f88130a5e)) (q (w 0x2dae4538929109a 0x204a56dcadb1201 0x224a5b8c9150cfe 0x5b44164b798c06) (w 0x1a744394b7b901a 0x2e1634f887296fb 0x39c25c3c69910e5 0x1fa0d0c1a10336)))) (q (q (q (w 0x5e45be4b9b81de 0x2e760b98a4696fb 0x2e8643e8177148d 0x4c34b8563170d) (w 0x21f40b68818970f 0x2ed63fd869f0026 0x12be1d084af07bd 0x2ed4439816b148d)) (q (w 0x5946bb4bb58ff6 0xec5da4bb9976a 0x339c2be8dbc978f 0x2f3e1ad8d1e9797) (w 0x2f3c43981910ac5 0x220407f895500ee 0x2e3a0c8cbb502ca 0x347c4398563021e))) (q (q (w 0x1f45e58191014a 0x5944408bb9178e 0x26fc42c4191976a 0x2ee602b8850971f) (w 0x9e403e41918322 0x2f2e673858284f3 0x53c15a811506cd 0x1a6c2a98ac1028e)) (q (w 0x2f3e5da8b8702ca 0x158a5e8c23d06cd 0x2ed41b88bcf045e 0x2f3e0c880df178e) (w 0x2be403e80290289 0x594185830f1a3e 0x9e25eac0df176a 0x43c6988e4f047a))))) (q (q (q (q (w 0x1f403f8ce70ac6 0x2f544398bcf1772 0x2ed40b2888101be 0x158a13ccbc70322) (w 0x220403f8ce702c2 0x9e407b80a7178e 0x2ee65da843702ca 0x339c18b81ff010d)) (q (w 0x2ee402a85630d36 0x2f1c0c8888106e2 0x9e407b80a7158a 0x6465da843702ca) (w 0x21cc68f8b8f010d 0x3dc56280a70322 0x220421b8bc704f2 0x1220c8cbb502ca))) (q (q (w 0x51405383a70056 0x9e65da81651102 0x9e457c82a710e5 0x158a13cc87d176a) (w 0x393c1ad88730f6a 0x2ed413c8739014a 0x1bc00b80190052 0x160a036c19100da)) (q (w 0x1b4271806f886e 0x2ed40b2888100e2 0x2142036c1910032 0x1e403740719a5a) (w 0x64271816500e2 0x1be4408bb50322 0x138c05380ef1795 0x1d452d40718032)))) (q (q (q (w 0x1d600c84e3008e 0x1c403a806f028d 0x2ed40b2888109c6 0x158a037c1910032) (w 0x59457c8873182a 0x1b40c88017176a 0x374116407180de 0x2ed40b2810f02b6)) (q (w 0x3be038806d0322 0x21cc0728adf0715 0x59403780ef0ac6 0x15b2116c19100e2) (w 0x132c2208a430d62 0xb7418082750106 0x10dc4898d6301f2 0x21cc0368b87111a))) (q (q (w 0x20645be888b0ac6 0x149c037887d01de 0x1c45da8145045a 0x4544f540f982ca) (w 0x10541d384ad0c6e 0x220418082750106 0x141a13ccbb502ca 0x3c0c13c80fb095e)) (q (w 0x5945da81451102 0x26fc208843a81f7 0x3ec00d8a7d074e 0x2df4036801701f2) (w 0x21cc038887d1032 0x30fc03780ef0ac6 0x64400c8881176a 0xc041ef406d845a)))))) (q (q (q (q (w 0x22040368047008a 0x158c4398bb502ca 0x1b6116806f01de 0x2940768d1f0715) (w 0xe2a07ccbb502ca 0x53c02280730602 0x158c43980f900da 0x644037807101de)) (q (w 0x2e82036cbb502ca 0x1be03687b70d3e 0x1b403780131b3d 0x20640b88b8480db) (w 0x1be03687d90026 0x1f640378b9d10f9 0x1c357406d80da 0x21c44e6896d0512))) (q (q (w 0x16142c38dc50ede 0x21ec31384770c46 0x358c79b8541001a 0x2aec34b869b111a) (w 0x220443a883912ba 0x168c009881900da 0x17fc430885910d2 0x1a0a037c88710a2)) (q (w 0xce462a80718c22 0x86c08a8ae480e7 0x21cc6b1807310e2 0x1a5c34f869b111a) (w 0x221c428886100da 0x1be03787a10e36 0x220c2c581c310a1 0x221c34b860110c2)))) (q (q (q (w 0xf8c46f407380de 0x3e66e28c4481df 0x1a4a07dc58b1b89 0x61444c41918aaa) (w 0x241a116c88f0ffa 0x844204427996e2 0xa9e61d88f88513 0x19aa180c107120d)) (q (w 0x204a1efc2e7174a 0x1e2416243018602 0x34c400742c5858e 0x62e0c58f1c8823) (w 0xd3c0c58d2b1161 0x12be6ed88268317 0x7240f180610129 0x20140b688f88a83))) (q (q (w 0x1a5c34c8ea48aab 0x184668c81d28ac7 0xcac0a482b10531 0x189e70384508657) (w 0x3ce2358c0b71b15 0x46c48247399afe 0x228c42e880e8f13 0x3a9c26c87348f6b)) (w 0xfb3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(6,1753174),(7,174),(9,12215115830),(10,118210050777247),(13,995415378846400626),(16,1581239),(27,1139545409791606890),(28,567608602161276519391595796357003050434577),(30,6494033124652429222030),(31,114363102503057),(36,507612242114560930430376452250),(46,16926990841650492131713038),(53,1035945575932575886),(54,12214255649),(55,1013409982253522998),(56,14020088509751938744369),(57,123707273224246),(58,564568665895151981096003018889),(59,66498631664601462463430801),(64,515043206896254627164032450700),(68,2535548817783202240660741470543901),(69,2028471240184721324206693776793606),(71,58654213782778251633642296189116481565),(72,9150625516333104226419),(73,1040432130981044275),(74,129204428857486),(75,1013431425616298014),(77,9150517408498885935224),(78,15235399794),(79,129205167079578),(80,123615100291544634567647238),(86,534854176828936409132123234440),(88,69823804974932690222702735),(90,69823841746828046554751146),(105,129206576603281),(106,25942769225122153660669548427196984680334556897306),(107,14020088496554242416693),(117,1121523315976560841),(119,9298217486069330231371),(124,623992812752063723985691918504),(125,9298217486068189880434),(136,968376734893449369),(137,37782916774043986778521632),(143,986391685037899935),(145,544759510679549847462653173908),(146,710640149700285549333606301718),(148,284754017687192385712879280150),(150,309514329630138465305336471574),(152,129208119910464),(155,5829873731719403937820),(156,62871116281940435107168392),(157,5111739213405217934749683587407904),(160,9150593972440189042721),(172,1135036314217209970),(177,528139004677211781937263213393462801203217),(179,864778000343957537),(180,864778000343892001),(195,711652313672458273),(197,1008911880117485601),(200,76473561164706486102229020),(207,12618117929805699014681),(208,9150598470542459920441),(213,15705047104),(214,2332739577330310879208094925471775),(215,1040455770481967273),(216,75264635128894884081279129),(221,3911160132179417456680),(222,34456821090472030252523526),(223,76170997623370207697690769),(224,1751957982092255238),(225,138554237534383),(226,14905419600110310195234),(236,1324114368224616454),(239,102816619053134),(242,9334894774494520754291),(249,111611168940177),(251,127006882013353),(258,1058469621383405766),(259,1117019716349010086),(260,67707778701016043375304728),(262,103668599058188042988945439),(263,102816619552880),(267,1139539913509134509),(272,70730646913613845308473515),(275,2332739577330310856690096788619295),(276,8670834505289492136102),(278,8265006138415385100321),(279,10671595665),(281,1414190210337841178),(282,1026919682966642856),(284,15503646784),(288,5111711971772808855189187672096916),(290,76171071383316655280201876),(292,16643981391),(293,12886401088),(294,13825671192),(297,96768433111182),(304,102816284008621),(308,277328793864097631546246447120),(316,856729468851422472749632340027),(319,103366643802269),(320,11745468561),(321,129207784661167),(324,113811266068653),(325,10604134430),(326,11806461178465904492561),(327,8412728721339046895761),(328,100617462112370),(329,102816485367922),(330,14429650968),(332,100067639189619),(333,102266662445171),(334,102266796662899),(336,720663362091024408),(339,8265123215508995792923),(340,6863017558368784269427),(341,1058472919313989746),(345,134702188298408),(348,9298276030114432434290),(350,1135043461982617789),(354,93702598165047054264844328),(358,16644915320),(359,1121499123901980838),(360,12987052816778924843040),(362,1058470170803470504),(363,869298093518168209),(364,1917007),(365,8301958157414907936913),(374,1058472917166080071),(375,12802558334100885135386),(376,27506087995559712257204238),(377,37783396492986988307603485),(378,127007620407462),(380,309514329630111447007919161370),(381,1116978477548183583),(383,114363102445713),(384,9150566931048664883227),(385,1067473522573025395),(386,856683826994317094600625569815),(390,117269494288334069109948482),(396,1116995523670302840),(397,8412701696994047139994),(402,68916704772862492212977809),(403,19647221500728248306376718),(405,544750443698991235197847158899),(416,120410483581087),(417,136354542354552),(423,1008911879848075288),(427,940939013525403961419945697309),(428,9298276019114752237646),(436,1017933926738837618),(437,981886980864598043),(447,1032479775902164654429017956383),(448,6457139636505010118798),(449,1026919682966675601),(450,8523229028602338467990),(454,188030850195478),(455,32040223946947669793529928),(458,1282437145588709876344517400990511179273355296),(460,14794739153262386675778),(469,3579060206902842753046),(471,114859759342597481028821024),(472,12027736546106405347334),(480,8523224525002308313241),(483,475423383278404302773246763041),(486,122407096840658888262115334),(488,128653330358300),(489,15637995687),(493,1062978719843836079),(494,1049459124130234482),(495,36574286156377732552253472),(496,963870386419859479),(498,8458388797232750554108603306311706),(499,9150449851753615007760),(505,129758144340138),(510,1053962173599563979),(511,12987070831177367158816),(515,55616786528941771532173456),(516,113811266068650),(518,13960339627),(520,10738720925),(521,106390084357094681826557981),(523,129206643695786),(526,1884336),(529,29319845736435318991872026),(539,14564114486),(547,9150593953747551846433),(548,1058472368484507807),(549,123159127916625),(551,117269494288329120636485649),(552,37222805897928568520630582733133504544),(553,1008911880251703329),(558,871575679870109442291643645984),(562,56829040619362911808916063675453464631),(564,123159329751184),(565,12987016787981905813536),(566,8265082709507608813729),(568,981870488190722141),(573,12470512453668838203410),(575,118211795902578),(576,120410819158130),(577,120410953375858),(579,986405979695562867),(580,119860996235379),(581,119861130453107),(582,129206509240495),(583,247616118444883924500303011846),(587,106115086680118),(588,1589834447854518322),(589,963884131993116827),(596,1135043461982658740),(599,8264852999535111446558),(600,73752592536779443454320793),(602,83566574952471),(603,4219253764885110406635521900691482),(608,8412692696942356586638),(618,122408203798455938494070850),(625,1026944424931295389),(629,1117019716348993711),(634,1121520016703504534),(636,9187460451637516640371),(639,1013428124329910414),(641,124258908258418),(642,120408268603551),(644,1008925627905581208),(645,1117019716349272262),(647,1277980),(654,8744783628215493673102),(664,1950089428668301334),(668,864778000343236641),(672,8670789469293285531807),(675,14020088512500852293692),(677,9335079442422691348680),(680,4612208486017445355549),(682,8265123215508592926751),(683,309521584070553915114050027549),(684,8043618172539943247899),(685,9335020892325443477618),(686,1139536064882999453),(689,139098825392161),(690,623986766647005420521886580791),(693,1121501870935998497),(698,1058459725644292241),(701,85766269313049),(703,8006819281975267950734),(707,194620672491619),(708,129204361674911),(709,129208120270962),(710,15705358563),(711,15436898419),(712,15705333875),(714,206716307021912),(715,277331515939561726010775109666),(722,7708107968795989421022639869624376),(723,13651113095330674655303),(726,309519165923789306921090285597),(730,7600923335263932129311),(731,1040455773099507878),(732,1058472919918108847),(733,13872496542763753201752),(734,869297544165146785),(735,1121523315976298665),(738,13893066928),(739,136355079848104),(741,126035128862779262621941786),(742,37782326473739374294351901),(744,1026923531123024026),(750,1035927981665935533),(755,6494033124652630605969),(757,1139539912234213546),(759,14020088496555383291949),(760,864778000342982687),(761,126456119107681),(764,1058458625931321514),(765,138554371817644),(766,138554371571884),(771,15704391759),(773,1783487032204247118),(776,8597209658031483486350),(780,1135036313881780394),(781,106390084321065885076029457),(782,864778000343646241),(783,12987052816778052313120),(784,517286689366230118061172669833153459150879),(787,304929226564932314730192919290513839546400),(789,134705409843314),(790,134705409581170),(791,126458467852378),(792,124808731189362),(793,134155586912370),(794,134155586650226),(795,134154512908402),(796,864793393506418749),(799,50478224155869445255217178),(803,102816485294234),(804,9150625516330419536014),(805,106690950599804599530684447),(806,931043344219167655751412285492),(807,8276139231400080858977336694308914),(808,136905641074802),(809,136905640812658),(810,1139528917520367730),(811,136354878382177),(812,1135043461982617715),(813,1117027411990839411),(814,1135041810500321395),(815,1135043461982617780),(817,14351864157160289329175),(818,123617129618052973334986786),(824,284752808613717738307371589654),(827,792357794553666578273781809182),(828,1121524412870746278),(831,12765583798204147130397),(832,10884029392041627942946),(836,1117027413668823244),(837,136354877866097),(838,128655813443690),(849,1751936541212688390),(850,13651153631026661179442),(851,1769950939722170374),(852,1787965338231652358),(853,14315123789751604543522),(854,94905288935630121780789279),(855,1823994135250616326),(856,93695994163116321169399833),(857,1842008533760098310),(858,15089887040847405711394),(859,3449143),(860,224307486441571),(861,3514655),(862,3547451),(863,8523413677836462268531),(865,16644882552),(867,1040449725382910154),(869,3514649),(870,3547417),(871,3416349),(872,3514653),(873,3547421),(874,3121439),(877,277331515939597768003812868140),(878,3547423),(879,129206509420686),(880,14647165183078376472610),(881,3187043),(882,963869287847886934),(883,1670883296013762582),(884,15200680102428179562528),(885,3186983),(888,3350823),(889,8633945479504779223127),(890,11843327642267988451354),(891,8265136754352538648718),(892,12618090910408166268998),(893,129758144512187),(894,11812520078),(895,846813858651681905616595124311),(896,2892087),(898,11474419785140407820320),(900,3547447),(901,2434136759790973803798492227059736),(903,3383611),(904,3416379),(907,13872496542762679066649),(908,129757607059571),(912,7890565457472423925014783756255249),(914,3547457),(915,859166961513258265664530341919),(916,213862125977699),(917,14942313105852063088706),(918,3579064710499651502097),(919,15052993570294320398402),(920,309521584070549411513952895005),(922,136355147006072),(923,4612122915974116933661),(924,2535600816705977789725482202652727),(925,113813011087535),(926,1058442131310518414),(927,1445719259778662482),(928,3383631),(930,52174531574135881825911143057186021425),(932,284755528881373903497283764246),(933,3514711),(935,4125806661722910743014263376384913609589063714),(936,240186967199484584104573526038),(937,1058470172011749578),(938,123314123386405015691821122),(939,3514715),(941,11585118278274758623261),(945,1058448728514674830),(946,37783101264017565484982304),(947,616567892599378012461369319538),(949,29319808829436374502596625),(950,11806208973589243494429),(953,76170997623370208167714931),(954,579393721486876025016562384936),(955,8154429267762761384050),(956,74962071826278523992588402),(957,29319845682366284872990737),(958,1917102),(959,940940819941210074808477777952),(960,3416435),(961,3449203),(964,842273197621764211),(965,76171477238696330990370930),(967,1950094376806252576),(969,1058471271926030543),(970,8043645194137707954209),(971,12214460470),(973,129206173704365),(974,12618009843415447429145),(975,29319808829440772280672285),(977,3416445),(978,124259646742642),(982,7139987594759056507057262964244509),(983,7453272829182474403985),(984,113811266027679),(985,1062978720179241074),(986,460560846853634004508767567904),(991,1040432130980929551),(994,810742502202146832),(998,1400651923061030938),(1001,9150296712870456139806),(1002,986406529451376754),(1003,623996741871657937073956601970),(1004,9150639026031869763671),(1008,8043753311868605218931),(1015,1139534964968824946),(1020,15503646875),(1025,7895909108658951888924),(1032,1058473471284658290),(1035,1035945575932215326),(1040,8043708259925788049435),(1048,124259109585010),(1051,12617998493),(1056,287236849089221411937397956634),(1061,113812742430862),(1065,29079742750146929419105613692732178458),(1066,1062978720179503218),(1068,13825916982),(1069,103916131229862),(1070,29319808829438023770046493),(1071,8671010171516301705330),(1072,15704965174),(1073,12654903332112488210463),(1074,96217939026070),(1075,129758144356527),(1076,15436529718),(1077,8523377665534265466995),(1078,702645114417717281),(1079,1116992773347090489),(1084,6863017558368448749683),(1087,1058449279075868826),(1092,986407080079966322),(1098,9150593984536695742522),(1103,8486340029205837258813),(1106,9003029041347177382002),(1110,11437526291493953937430),(1114,968370137822928929),(1115,126457663193152),(1118,8338914727845095194738),(1126,837770147146154099),(1127,7018337710537631101633530939990094),(1128,9298140911124588765262),(1132,15705358542),(1135,9298217486069330952306),(1138,8043744286519219970071),(1139,15705358442),(1140,1666451723256750181),(1142,1917158),(1144,1117015867252408409),(1145,1121520564580032626),(1146,7121285485649173102707),(1147,9298122867041077305433),(1151,9298212941231439978587),(1154,842273197621723251),(1170,9298276030114096889970),(1171,71032952232058840738758770),(1176,2535600816706162261670368614023197),(1178,1134973634403524720),(1179,76171477031524700146016371),(1182,1121511768487010418),(1185,1017928976990388338),(1188,986406529921523826),(1189,1139534963089514610),(1191,1121520564311597170),(1192,36574175444400737622622240),(1193,1884366),(1194,125359158403281),(1195,9150404801458388541468),(1196,113813011112078),(1197,1884334),(1198,3383583),(1199,2629919),(1200,19647258430245742634549270),(1201,123616834470152191827386402),(1202,9150621011629736509529),(1203,11437373169657520209951),(1204,8633941003393546067999),(1205,1117015863091658841),(1206,10551947470165694996502),(1207,1058459725644046478),(1208,1035927981598785678),(1209,1589806406348177440),(1210,19647110820264355939172366),(1211,3449209),(1212,8043645193034236928064),(1213,26599578134303431016497166),(1214,8264979067335235330075),(1215,113810125045910),(1216,1139534962821079154),(1217,37783396492999085485949016),(1218,1026940026482163865),(1219,126453501796368),(1220,36574286124865180886564896),(1221,1058472919582457970),(1222,15436333086),(1223,8486484160886587252763),(1224,2892063),(1225,8523364149784963571871),(1226,10604044318),(1227,571996609764109550677930729494),(1228,2892091),(1229,113260301795358),(1230,1035907085978312785),(1231,711647912471961630),(1232,113811198918822),(1233,33853022344527157685223464),(1234,7121289988699447361689),(1235,1058448728716075162),(1236,309514329630138468605683433504),(1237,15436873824),(1238,3288653839),(1239,581894387828566615445524963443),(1240,113813010628679),(1241,1040449725382910150),(1242,990912328974811250),(1243,124807925784691),(1244,8412692695292820635790),(1245,86441553801713007995387935),(1246,708131022280062442320593084447),(1247,1026937277300465809),(1248,864776897878794299),(1249,15033229408),(1250,15704997946),(1251,15436562490),(1252,1884267),(1253,15436611648),(1254,10551947470165694996494),(1255,309519467786282299260091490318),(1256,37783396492999085485940824),(1257,93696068076206599713513494),(1258,11806208971389213605905),(1259,1008911880251637793),(1260,1013423728900579470),(1261,1013397337400287374),(1262,11843327641718031310870),(1263,11437526296992653131814),(1264,15235137650),(1265,74961924180256793996476530),(1266,118211527385238),(1267,129758144102575),(1268,10551974489564368805902),(1269,102266998014131),(1270,2629947),(1271,309514328670813196232205615135),(1272,8523422700980246069390),(1273,1044962122311065775),(1274,19647258394216945615552526),(1275,1026926830329102489),(1276,37783211944482009621430304),(1277,968361891486441614),(1278,968361891486449817),(1279,8043600154838469697559),(1280,932341340871843994),(1281,102815948218510),(1282,3121523),(1283,3514721),(1284,13023964301730452537376),(1285,1445708812874547232),(1286,1292586425543950368),(1287,3121473),(1288,1135036313882042570),(1289,3383643),(1290,29319845736440270149648410),(1291,2842939),(1292,2580767),(1293,26296202859679909463449626),(1294,29319845686888028321480733),(1295,8486484176836486152307),(1296,1008893737302753358),(1297,1026944424327389391),(1298,3383607),(1299,4543789635498434097596882393235481),(1300,2629943),(1301,19647073926779507122053142),(1302,113811198918825),(1303,26297162157928486757777430),(1304,16926990787607296603275286),(1305,3449175),(1306,1292580927314640918),(1307,26599578080260235488083990),(1308,3383639),(1309,2547999),(1310,12953460905),(1311,986405980031377523),(1312,842273747041992818),(1313,9150593984536427307062),(1314,2892119),(1315,12214255646),(1316,9150593972441799458873),(1317,113810192195738),(1318,123707272953910),(1319,932341891634380959),(1320,14315123807345938333762),(1321,1135006073687965820),(1322,13825720350),(1323,113262583488576),(1324,13825998912),(1326,120960977592479),(1327,96218006151322),(1328,1139535512979595432),(1329,15369388146),(1330,9150449853955188408377),(1331,12617998514),(1332,29319845722916825407553568),(1333,6863013051470286495859),(1334,96217939001494),(1335,102816082550934),(1336,69823878811473873017741427),(1337,932341340804694166),(1338,6936818046562150465651),(1339,18136064257745605194104854),(1340,6936818044912748806259),(1341,3416411),(1342,968391028141899890),(1343,1013412731167154318),(1344,13960339654),(1345,14020088505352482938909),(1346,128653464576030),(1347,15704768542),(1348,128657893761120),(1349,1040432130981970062),(1350,1040443126635159694),(1351,7896143326083057901743),(1352,6899870500373311791134),(1353,128656686170142),(1354,1134992872366907451),(1355,5050884560279532621497785340199026),(1356,932347938948300959),(1357,23576488605835282576695302),(1358,571992983282041853086264336499),(1359,116560246309013),(1360,37222805922695227471906260298668179487),(1361,9150593986729276547159),(1362,102816149790879),(1363,120409074057391),(1364,1917031),(1365,8265118739953760731278),(1366,37222805907830878543908830464879026208),(1367,869297544567799922),(1368,1135030266030686301),(1369,111612175573142),(1370,138554371612844),(1371,123159598211216),(1372,284755830743754298146871984154),(1373,3383667),(1374,3039553),(1375,1121523314097250473),(1376,1116998273120780461),(1377,37783211921949166198521888),(1378,7969808679346279465096),(1379,3039543),(1380,113812742193233),(1381,7084369466306188484638),(1382,4685689757393953241241532473016346),(1383,1058473471284396146),(1384,8117553798412234236019),(1385,13872496542212319518776),(1386,309521584070553912365539541018),(1387,9298275992726473170974),(1388,37222278560237887510804367992631197832),(1389,15705260122),(1390,1116976274834137143),(1392,62871485144761566481203340),(1393,15772434587),(1394,842273197286178931),(1395,1058470167984726170),(1396,96216797241383),(1397,1058448728581857422),(1398,34758831188952601950732314),(1399,11843354684208932642848),(1400,13651108582383788974135),(1401,103915594293390),(1402,96218677321870),(1403,11585073225236054728730),(1405,1396207697464320022),(1406,12765561280206010277919),(1407,1116998270905163831),(1408,119861331779699),(1409,972895730905194646),(1410,1013428127551529110),(1411,8523364149784292212851),(1412,1040449725315760270),(1413,13960339611),(1414,1026944424931451080),(1415,7084252354570109820987),(1416,96768768606367),(1417,129205234262175),(1418,936862535503962271),(1419,11437373169657520111647),(1420,105565264421008),(1421,1026944424662982860),(1422,1026942225236975816),(1423,309519768837001462063827255318),(1424,129204361674894),(1425,932356186829086879),(1426,7121222423158889595028),(1427,87971601793169),(1428,16980418656),(1429,129208119681138),(1430,119311374598343),(1431,12987016787981636993041),(1432,113812742299790),(1433,571993588077137183757495582822),(1434,10604077086),(1435,129205167079583),(1436,1008923974476628057),(1437,3579078226246335963158),(1438,708172432527603088907829780506),(1439,11843354666614263267366),(1440,8486520203983835267240),(1441,27808651527885493341773846),(1442,1292566082363932698),(1443,14765744338),(1444,16926990841650492131688462),(1445,11806479192865420607517),(1446,15033172047),(1447,29319698144469983294652438),(1448,29319698144468883111936022),(1449,27808651491856696322809878),(1450,32039412254177977467813894),(1451,134702725243050),(1452,29319698112917294823981078),(1453,29319698112917294823981070),(1454,1292583126337929242),(1455,106114617434269),(1456,1040449725517127830),(1457,12765709902292852490266),(1458,824246153520562329),(1459,1013413832088191132),(1460,1687659),(1461,41210611604508805926315721856813498400),(1462,87421443293329),(1463,1441947),(1465,103366643761295),(1466,1135030263950303325),(1467,26599578080272879938953242),(1468,113262180835386),(1469,8633787881006215995425),(1471,122408351372412926619615298),(1472,9298167906338033598497),(1473,9298217483321558556876),(1476,113813011087519),(1477,129205234262170),(1478,8301998703555919470743),(1480,8302025743848535433361),(1481,15369683150),(1482,123617277192009961460531234),(1483,1040428282691272873),(1484,8486475169637500305608),(1485,537328847096122236276697055372),(1487,113260167520284),(1489,15839617250),(1491,69823878784447326914224270),(1492,10551929453568162258970),(1493,711654512695975969),(1494,14631419994),(1495,968380033428308121),(1496,2515308503280075497729613917339700),(1497,100617193595030),(1499,1121523315976364201),(1501,869297544366366874),(1502,103370795438902506085302294),(1503,9298023808193931911324),(1504,940939013525403965817992208413),(1505,1040450275608510671),(1506,37783211921946417352228890),(1508,10738720918),(1510,8412701699742960402574),(1512,9298023808194401697969),(1513,127008023118031),(1515,544757696257672149703024877713),(1517,41875103907943642026640147687741325342),(1518,127000640020519),(1519,10551929453568162258958),(1520,1058460275534569670),(1521,96218408771726),(1522,86446239720617418101612566),(1524,3039579),(1525,69823731201489187250503822),(1527,53199119357155448965939336),(1530,1288112508703596558),(1532,1040432681274695830),(1534,11806461196059701379097),(1536,113808983597131),(1539,1040450275608436886),(1542,129207382007967),(1543,129207382007965),(1544,990912325283471514),(1545,968388282986971311),(1547,8412584596255030968477),(1548,113812742340767),(1549,1040455772025569454),(1550,1819510327235371014),(1551,58337496812368794716569736),(1552,1117019716348870822),(1553,11806208973588706598929),(1556,29319845686869884500394006),(1560,1414228699687387195),(1563,138554371711148),(1566,104576326562183576145059869),(1567,1026942225773822109),(1568,1040455773166624934),(1569,37782916796570231252451357),(1570,8560329705972183711912),(1573,1121521666105204940),(1574,120407261962382),(1575,1121521666105114777),(1576,7505115550092362133623752429551632),(1577,11806479192865622130720),(1578,11806479192865622065184),(1580,11806208971939439173661),(1581,65288746528717261354746001),(1582,8523413693780991590574),(1583,10551947467966604615705),(1584,130306826453197),(1585,1058470171944542378),(1588,111829918476942290041921591),(1589,129204025663563),(1590,103916332564659),(1591,1121530463204868153),(1592,1044962122311327951),(1593,936862532685258894),(1594,14462706763836066160646),(1595,12654858277971051143182),(1597,11437499272096421175334),(1599,12987052816778589241376),(1601,125908511481958),(1603,1445686270402904102),(1604,1067464173972308110),(1605,8265069192108703334433),(1607,129758144454826),(1608,129207784546474),(1609,12617969311018801094687),(1610,8265006121920630620221),(1611,62871706577752443885592712),(1612,120406858768467),(1613,837756402579406875),(1614,12987070831177165439005),(1615,26296202859679909463449614),(1616,1121530461661241528),(1619,1026926829993599151),(1620,837768498281513018),(1621,9298140884736309698590),(1622,96768768688283),(1623,35063091916325800731099158),(1624,846779546095444138),(1625,846779546095444141),(1626,123708951314577),(1628,810742502202261534),(1629,864790096045736000),(1630,37783396492986989851140125),(1631,1058472370632253582),(1634,102816753819818),(1636,8264852999535111446559),(1637,121510666354899),(1638,29319845736435318991872029),(1639,1139539913509036205),(1640,102815948292238),(1641,1134992875521056829),(1642,1135026963334570077),(1643,1013397337601654926),(1644,8265123232005697019962),(1645,106115355115578),(1648,106115086909494),(1649,7969961829223346978968),(1650,1187983),(1651,1026944424327389329),(1652,65289410557456870878118033),(1653,990912328639144093),(1654,66497856833787026402918545),(1655,128655746277440),(1656,8523233530552564129959),(1657,15436890282),(1660,74961924229792541808378024),(1661,6863017556719449718934),(1663,1013423729169260689),(1665,1117015863091470423),(1666,8670996655768945770638),(1668,1117015867252736089),(1669,37783212025555599678210098),(1671,8634085150470546735193),(1672,11812593830),(1673,7121294485151041167390),(1674,1058472916629209118),(1675,34760233285634986286137366),(1677,8634098642579275219111),(1678,109412682432649),(1680,65288783476248604570755208),(1681,9298217472873043673230),(1682,1008892085954682913),(1686,11812593819),(1687,27808651527870649867649046),(1688,96218006151325),(1690,117655865139289),(1692,1053967119656853683),(1693,309502843506551433487194472470),(1695,1116991675178483832),(1696,1026941125456511118),(1697,846818694760842776950768074774),(1700,8043618185727237677083),(1701,1058449279075877039),(1702,1026926830597660840),(1704,119310837670039),(1705,8043645194136902647841),(1706,8412728729038313152669),(1708,124806650757288),(1709,8412557571359201657000),(1714,111613048217770),(1715,869297543829495962),(1716,5111754073522684053995493568864398),(1717,8117414157133615947924),(1718,9298217480571638349994),(1719,68915671624569631903293594),(1720,8412710711340798935190),(1721,8486511167094544711713),(1722,96723363592960381469196320),(1723,7674566196924947480712),(1725,129204428857489),(1726,1040432681274720431),(1728,869298644481982494),(1729,1040437628540108969),(1730,554663635604325655665584472097),(1731,1040418382992457758),(1732,8671010152272834715817),(1733,11437499272096421175318),(1734,8375664084311025746090),(1735,1121521114201645228),(1737,1053941280395296874),(1738,136355146301553),(1739,7600923335263932358715),(1740,9150449851754554531870),(1741,96768767647783),(1742,702645114417979425),(1745,963870386016215063),(1746,1008893188151312417),(1747,1008905284121591904),(1748,1035926881885814886),(1750,37781330205429360616488985),(1751,1008911880117420065),(1752,41875225666782005104206695762565955729),(1755,1116998272918880313),(1756,9150512907648506642489),(1757,74960116241692341310070841),(1759,788217906391654545),(1761,111829881506892948957519927),(1762,1135036313881764015),(1763,9298212975316300472413),(1765,864778000343506977),(1766,8265069192108837552161),(1767,123315045737123898500644930),(1768,6862891410292029530143),(1769,1008893188419747873),(1770,864774698855833633),(1774,129207784562863),(1775,9150512885652569923662),(1776,981883686357368922),(1777,9150422813660022513722),(1778,1134992875521319005),(1779,8634085138376321482785),(1780,869293695673106552),(1781,869295894763380881),(1782,96718677800160054364004384),(1783,8043649714780571410522),(1784,284753715345052498618726211606),(1785,8154384211972057055372),(1787,1026926830597505181),(1788,1008911879848984609),(1789,1040450275608486038),(1790,129207784521915),(1791,68915892990005414580166809),(1792,864777999537807390),(1793,810742502202245148),(1794,7121285486749087408281),(1796,113810192195741),(1797,15436341403),(1798,120407261962385),(1799,968374535937319057),(1801,11585046203638290464813),(1802,9298140883638609731611),(1803,8043618171438351753274),(1806,67706967192906584519057504),(1808,8633940996796946661425),(1809,8634040080387332194393),(1810,9150625516330956480680),(1811,138554237378735),(1812,138554170458236),(1815,1035926881885814897),(1816,1058472370632253615),(1817,8633724806971932811345),(1818,12987070831177367224352),(1819,284753715308100463677694885914),(1820,11584825526706189361181),(1821,139103993290909),(1823,15034073184),(1824,74961665921321318558793817),(1825,12987016787981636984849),(1827,1135009371148263485),(1828,11812552846),(1829,7600923336368410181665),(1830,11585253399457786454071),(1831,56825306493165181198278796),(1832,8486367051903113371681),(1834,8006819269330750095513),(1835,62871558931738411075223692),(1836,1532075),(1837,309521584070576447957808676896),(1838,65288783368158364753363089),(1839,126458200187035),(1840,15705350223),(1842,7084391984306607366177),(1844,1031447472856350753),(1845,1058459723630903455),(1846,120410416078998),(1847,1040432130981806131),(1848,1116998272919207993),(1851,8486475169637500330190),(1852,116561924391024),(1853,1135036312271011981),(1854,15704342607),(1855,138553901154417),(1856,8043645194133748531233),(1857,8634085111984552419361),(1858,2398324455051618361358),(1859,1302671),(1860,1135030266232520905),(1861,128655745998912),(1862,128656686448704),(1863,128657491869786),(1864,8265123235304366096417),(1865,138554170261628),(1866,15705161834),(1867,1917134),(1868,16913121404),(1869,16912449615),(1870,1925291),(1871,15839617226),(1872,7600923336367873310753),(1873,127008962429102),(1874,1008911880251736097),(1875,128657894522976),(1876,711654510548230177),(1877,13825949754),(1878,1058470169864003759),(1879,8523382168583667310797),(1880,8117288054694580748433),(1882,15503646896),(1883,15503646769),(1884,11806956639297712128032),(1886,16913318012),(1891,1058448728514699406),(1892,37887237359087562859652910133361606792),(1893,69823399137573463825432678),(1896,10588822942266880737311),(1897,8670834501990755926182),(1898,8276094665860160089353458796740640),(1900,1400667868462891030),(1901,11812552870),(1902,12765664862997775466522),(1903,13892837519),(1904,837732760126152755),(1905,127005875323022),(1906,15503646887),(1907,986402681496395916),(1908,11409866894),(1909,1695887),(1910,7084369463005371957271),(1911,127558852821175),(1912,129205166981262),(1913,12765664863547799822362),(1914,126456052400270),(1915,12684992654),(1916,16644685944),(1917,11806974655895244832800),(1918,106115422871725),(1919,12987016787981905428497),(1920,12765583798203610259485),(1921,121510397894811),(1922,284755528844462396549617623062),(1923,9298167939323516395550),(1925,67707963330605609383002145),(1929,8523413693231168676015),(1931,1058472918307430542),(1932,8670902060383414247575),(1933,932351237483126929),(1935,932341340938920081),(1936,113813212414094),(1937,12953460881),(1938,4543710409148386094868209466605594),(1940,8486434619096563007647),(1941,16617236411973846406574652797659193350),(1942,10671497359),(1943,13892722831),(1944,864777999538323489),(1945,299616249518986732075724759071),(1946,129206509420719),(1947,1058472920455176367),(1948,916113412467674390415538610231),(1950,7859263322892843270280),(1951,309512515282083774287235506198),(1952,117661637206171),(1953,8117553798412234211511),(1954,13893189830),(1955,15772434639),(1956,129208053055695),(1958,125356876357791),(1959,126457730261174),(1962,8633945479504779223065),(1965,96217939026073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1192428c2ef0cfd 0x11963a58a070ade 0x16423cec4770f39 0x78434a84eb0b12) (w 0x2c605886489107 0x192600788830f11 0x2ce2441c2e706ed 0x28e425e8d0f0bfe)) (q (w 0x1faa489c3790e36 0x2a6252dc7ed0bfe 0x297a3c4c78903c2 0x29bc08d80cd0332) (w 0x1d3429888609533 0x8454c4531897a 0x23fc29b8b9e9533 0x2cdc74648ff9d26))) (q (q (w 0x23fc5538e8e95bf 0xde438e87a30a8e 0x2b7c4d387351d26 0xd441578aa504b6) (w 0x46c0af81650662 0x289c3f342af8f12 0x32ec49b8d3f03a6 0x1cd47638e968e6b)) (q (w 0xabc1b78a7f031e 0xcc408d815f02ca 0x1f643a442af8f12 0x66c5588e8f1d4e) (w 0x47c0578165031e 0x29bc08d8a5f019a 0xabc589800d0432 0x192454c80610f12)))) (q (q (q (w 0x8661398d7a823f 0xabe7238b0f1181 0x39821b7c5371de5 0x166c324c8d71746) (w 0x159c59447358b3e 0x1bee37d891e8f13 0x24ba3eccaef1105 0xcc419c83370322)) (q (w 0x6462cf85a1073e 0xe942d0859b1149 0x23fe30089228fcf 0x36a2497c27d0c69) (w 0x7440e581cf11fe 0x16742cd8eef126f 0x29dc14288a4934f 0xf6c44e8191021a))) (q (q (w 0x167c1d285a10b36 0x73c37280bf11fa 0x248a2d0c1cb03a2 0x168448f8a278bfe) (w 0x7440e58cbb18e2 0x7544d38881039e 0x16862cd859d0b66 0x72c0e8869b1b75)) (q (w 0x16847514a6f839e 0x269c5c988ff1236 0x23fc64187348b43 0x246a2d0c5a10e6b) (w 0x16742cd88ff0b66 0x74445a8cba94ff 0x23fc48d8c45039e 0x72c4d3859b0b3a))))) (q (q (q (q (w 0x2bb245ac5a11052 0x280444e81010322 0x22d43f38b93023e 0x74465d8a6f02ca) (w 0x20a4440869b039e 0x311453f81d50b42 0x166c2ce88ff1236 0x31ea45ac1cb134e)) (q (w 0x47c44e81910e0a 0x32ec53788810fce 0x1a6c49581cf03a2 0x29fc0ea85a11052) (w 0x167447f891b188a 0x22d40e589a70b36 0x47c6418648823f 0x47e2cf859b11fe))) (q (q (w 0x247a0c8c54519d5 0x180c2ff88d71706 0x16861d1859b1246 0x298a08fc11f0f12) (w 0x269c324c1d1052e 0x7444f98e2e8e0b 0x16740e781cb0b36 0x13644a847899246)) (q (w 0x180c46b47e785ce 0x1cd639a88ea916b 0x32ec3f386951255 0x242c0e781d10396) (w 0x1f12475c923023e 0x63473488091b7e 0x22044758165030a 0x7440e58cbb0f12)))) (q (q (q (w 0x1cd408f890b039e 0x43c5394735801e 0x2bc05f88091052 0x1b9423b8a2f0b9a) (w 0x23f446b852d1906 0x220414285a10c06 0x7541d4800f13e6 0x16742cd85b30b62)) (q (w 0x2274491811f1216 0x73c0e5873514a6 0x47e49b85a303a2 0x1c122d0c5ff123d) (w 0xf6c2d0411f823e 0x248c08f859f0b36 0x17fc37d411f801e 0xf6e491859f0b36))) (q (q (w 0x47a2cfc699023d 0x31c45a045a18d3a 0x166c2ce83a5073e 0x260a1cfc1d10396) (w 0x23f4296839f1c82 0x159c1d1859b1706 0x7440e7892314a6 0x24ac513891f0396)) (q (w 0xf6c324859f0b42 0x248c45a811f0042 0x242c34f811e8397 0x28fc245411f8396) (w 0x2a1a0e5c42103be 0x3c0328a8b043a 0xfe454241cf902e 0x131c4178eeb087e)))))) (q (q (q (q (q (w 0x26fc21c41cf839e 0x4345ae41d180b2 0x2c1c17a8b32873f 0xe7c4b642f58b46) (w 0xcc54588ec873f 0xb47a2800f07f2 0xc40a343a39e8a 0xe7c44c43a5804e)) (q (w 0x69c1d243db91f2 0x74608f81d08873 0x146c1fb8eeb1799 0x131c1fb8f43023e) (w 0x68c758451b8746 0x166c0ef8be48b37 0x167621081530202 0x3b8a2cfc45f1721))) (q (q (w 0x167430e859b005e 0x8425f874d0dba 0x11bc1d484a500b2 0x12141ce83bf001a) (w 0x22ea2cecccb0916 0x17fc3e445a182f2 0x19240ba82388c93 0x3cc41d2869711be)) (q (w 0x192601081650c3a 0x69c0a380251515 0x2f94080804b001e 0x192451a815302ae) (w 0x332c23781cb001a 0x121425283a10916 0x1926547800e834f 0x16740d3839d156e)))) (q (q (q (w 0x146c242839d077e 0x32c1d481cf015e 0x223a0d3c3a3098e 0x2d3a0e7c2af1c8e) (w 0xabe49f890f09b2 0x12ea1d1c62f1205 0x69c067451b90c6 0x18be34486348b3b)) (q (w 0x131c344ceeb0dbd 0x156461446df8b3a 0x6940a343db87b6 0x20940b987e28dcb) (w 0x16742638f448df7 0x212c12c470587ee 0x1e2636f8a868e6b 0xf6c66c839f15b5))) (q (q (w 0x7a662e81e887b7 0x9cc2044809920a 0x7a440483db1d4a 0xf8c01980310b36) (w 0x110455b8059087e 0x11bc05780c91502 0x1b7c2c88789034e 0x131c3f084a1094a)) (q (w 0x7a6382859d0986 0x131c00780650e69 0xcba0f4c59d03d2 0xf6463883db8c62) (w 0x168c21f8b330066 0xf6c62e47359366 0xf6e39a80650056 0x3d3c1ed80291661))))) (q (q (q (q (w 0x167426381e90986 0x395c58e43db834e 0x1640e8803b0346 0x271239ac11f137e) (w 0x1cec1f18adb073e 0x2bc1ed800f08de 0x131c3c486df0e0a 0x29465343db8b3a)) (q (w 0x1cec42583a50812 0x374c007811f00ca 0x11fc4df840993ae 0x3242ce84c703d2) (w 0x47c0d383db02ca 0x10260b284088dbf 0xfb40138e57074d 0x10243c4c05903a2))) (q (q (w 0x131c0f4847f0dbe 0xf6c0b280c90b3a 0x1582204c11f034e 0x7460e8873507da) (w 0x275c1f686990abd 0x1c1420481d11e8a 0x167426381e908fe 0x7461ed81a70192)) (q (w 0x7a608f89bf0f11 0x164434d809112e1 0x10f40198a2308fe 0x3c79a80650e76) (w 0x69c2ce84c703a2 0x160460c41a7823e 0x122a0e8c1a7098e 0x288c25081d114ba)))) (q (q (q (w 0x24920e8c11f034e 0x2c6412c82970b5e 0x3064588802f1cbe 0x1a6c2c08a010236) (w 0x19c22f869f0d2e 0x288c0e8847f034e 0x2e320e8c00f023e 0x2c2c21e815f098e)) (q (w 0x7460e881a700c6 0xd04242839d0c91 0xd060d381d1018e 0x16040318f4102bd) (w 0xa240f0822087b7 0xf6c1a0422184ae 0x7460d381d1018e 0x8860338221149d))) (q (q (w 0xd0608f8d410909 0xe741d0846d151d 0x126c0af82210682 0x7440338f190396) (w 0x23020e5c1a7018e 0x22e445d888f0b5a 0x291425c42219162 0x72c00743418ae6)) (q (w 0xf6e28c8cca8397 0x102648785ff1221 0x33224dc1d107f2 0x72c77a44b98396) (w 0x297a28cc1a700c6 0x31741ec899308da 0x1c042b8446d98e2 0x53457f85270592))))))) (q (q (q (q (q (q (w 0xc540558af31942 0x2c6413d81b70026 0x18c4c98af514be 0xc94007847f0882) (w 0x1644315847f1666 0x2f4c17a81d508da 0x74405785190b46 0x69c03184c30396)) (q (w 0xfb40138033023e 0x33424d83f90062 0x9e445342f58396 0xe2452789e084f3) (w 0x57c77a8bd308da 0x18c01883ed0066 0x131c3f081cb03a2 0xbd425c83f70986))) (q (q (w 0x11b45e942f5834e 0x3bd40d381cb03a2 0x164403180310066 0x72c17a83a108fe) (w 0xbd61fc84b9034e 0xc5601980631de9 0xea42d7892f145d 0x2adc540432583aa)) (q (w 0x11bc12c8013064a 0x3c01980630946 0x2bc0af8197062a 0x122c0e5800d03a2) (w 0x30c0188063090a 0xbd61fb81a705ea 0x69c031811f179a 0x131c25f800c862b)))) (q (q (q (w 0xfb623780af0752 0xc560d3811d0629 0xabc2b886951b8d 0xffc48842af921e) (w 0xffe34a894715b6 0x9e448884d916a1 0x17fc1ff8f5b1e9a 0x3c58a8441055e)) (q (w 0x7440d3846f015e 0x33400683a905ea 0x1d1c53d84c7062a 0x72c1f68a390eba) (w 0x1a5446f41d1823e 0xa5c0e481e31842 0x162c10e88311bfa 0x74413cc3a11316))) (q (q (w 0x122c242839d077e 0xc5417a81cb098e 0x7460d382f51712 0x72c06684c71831) (w 0xabe0d381d102ca 0x96217ac1651831 0x57c017877d064a 0xefc219827900c6)) (q (w 0x12141ce84a305ea 0x59423780af0916 0x69c15780c3001a 0x57e0e581d100da) (w 0x18c0e881651899 0x57c63941cb834e 0x5940d380630396 0x2f0c476406383a2))))) (q (q (q (q (w 0x7ec6ff415f80c6 0x6941398d1100fa 0x47c10889f7004a 0x25c410e815e834f) (w 0x19403180211786 0x131427889b882bf 0x1940af81cb823e 0x7460128e7a82bf)) (q (w 0x324067815f001d 0xaf431b42798042 0x6c091836118da 0x305c09142af8042) (w 0x1fc03e841504ee 0x45c01480431bd6 0x17ea15ec11f022a 0x48c20f836106ba))) (q (q (w 0xfcc2c8850a85eb 0x2c8218ac02f0832 0x18646ac800f03ba 0xbd41ad836106ba) (w 0xabc4a983150246 0x45c01880290086 0xaf42348115005e 0x13c427b84fd034a)) (q (w 0x3a5a157c11f130a 0x1064007826f13ce 0xd6c1ae81d30dca 0x261402181a5028a) (w 0x3a407382af023e 0x33c6a884c301c2 0x39e13c80210192 0x804074cd11001d)))) (q (q (q (w 0x47c6fb42af83f6 0x153c32c82c0857b 0x6a17ac889053a 0x23d417a43158912) (w 0x1a7c74442f58042 0x1a743bb82f50d32 0x741ce83d5004e 0xec0d28149028a)) (q (w 0x514020802503a6 0x33c07282af057a 0x9e401080c9034a 0x27da157c11f01ce) (w 0x69415780ff164a 0x47c07380210192 0xe2c135800e855f 0x37cc0a542f5834a))) (q (q (w 0x28f40e940438086 0x37c0d2838b05ea 0x8406482af014a 0x7744a940df823e) (w 0x9e4007826f1a22 0x94a06fc0df057a 0x27dc07f81fb0402 0x6941ae82bd0266)) (q (w 0x4ce08f802f0052 0x6941878a3d0715 0x747448122855f 0x1a7c34c8d21014a) (w 0x95413589f703a6 0xabc007811f034a 0x45c08a802f0266 0x32407380df0052)))))) (q (q (q (q (q (w 0x12b432c42f58042 0x48c00d829d0582 0x9d41c380dd03a6 0xa40d2808300fe) (w 0x45409982af0046 0x9e407380df022e 0x1a7401080cf0192 0x74a06ec11f0d32)) (q (w 0xe2c6f580791a42 0x307a13cc11f034a 0x69406e827901ca 0x4cc15780230052) (w 0x8406480e701be 0x47c1d340dd85ea 0x39608f898481bf 0x2c6a073c11f1445))) (q (q (w 0x47c4dc4133823e 0xa7608f87d684f3 0x312a0e9c11f03a5 0x47c4aa42af823e) (w 0xbd608f8c3e8583 0x1de2192c11f189d 0x47c2ae43a7823e 0xfb608f89f0877f)) (q (w 0x152a1f9c11f1799 0x47c26043ff823e 0x10ce08f8ce6883f 0x356a234c11f194d) (w 0x47c6b7446d823e 0x126e08f8d4c8917 0xc6a251c11f1ae1 0x47c586431b823e)))) (q (q (q (w 0x12e608f8d54895b 0x3b22260c11f09c5 0x47c54b44c3823e 0xa3e08f828e898b) (w 0x26fa11ac11f0469 0x47c3c944e3823e 0x147608f851c8a33 0x34122a5c11f174d)) (q (w 0x47c42f455d823e 0x158608f85d08abf 0xe0a2cec11f14e1 0x47c03a4383823e) (w 0x16b608f89f680eb 0x51208fc11f0c21 0x2dc45645d1814a 0x36479580da8bf7))) (q (q (w 0x169433546118806 0xcc440e87910b4b 0x188c43f8d671576 0x86c6e28585022a) (w 0x3c543863d0cfa 0x18ae3d3871f105e 0x207433b833900e1 0x206c3d3871f0cfa)) (q (w 0x18f423b862b0d3e 0x3cdc4114071905e 0x14dc78387f500e2 0x2a1c52a867d0a1a) (w 0x20bc00786011056 0x1dcc2d78b2080e3 0xfd4032843f1612 0x295433e8071104a))))) (q (q (q (q (w 0x3c300882b150e 0x2e5c6894071905e 0x57c067462b8716 0x9ac65c80a5080e) (w 0x694315826f04e6 0x38041bc415f8042 0x2fc1c6462b903a 0x18c6fd438d918a)) (q (w 0xabe15786499786 0x19661c8839315e1 0x19ae4658601118d 0x252c10b81af03a5) (w 0x3ee2c580fb0436 0x207a0d7c3f707e5 0x162c6ee4217871a 0x230c33bc857071b))) (q (q (w 0x17fc464866b0c06 0x19663c286591196 0x28b43b18a611ad1 0x9844338ddd07f2) (w 0x18a413e832900ca 0x1964448821b01f6 0x17fc30188c91186 0x232c1c883930f0a)) (q (w 0x232210dc8570cd6 0x26bc10b43918bfe 0x1941fc82591612 0x1d2c42b866b043a) (w 0x232c2ff88c90436 0x8161028132842f 0x85c10dc6031185 0x86c33586771196)))) (q (q (q (w 0x85e46583911196 0x13aa10dc3fb0ea5 0x212c54543918b16 0x196619b8e388727) (w 0xee432484ed04f1 0x19de0578e6e8cd7 0x232446185b9118d 0x232c2ff86030c02)) (q (w 0x85e42b821710ea 0x162c60d86970385 0xe9c1ce829c8dbf 0x140c15985f70d36) (w 0x20440fe858b0c66 0xe9a159c7b30556 0x18ba1d3c39d0d36 0x37c26685c105a6))) (q (q (w 0x157c15983a7090a 0xaac2c587b31922 0x237a159c6df1022 0x26042e383a78736) (w 0xacc01982d5129e 0xaac40881fd0b16 0x1a6c14e41fd8dbe 0x37c1db84850d2e)) (q (w 0xace0fe858b1922 0x71c2e383f9124d 0x1ecc23f84858bfa 0xacc1ce8c911316) (w 0x250a281c69b0b16 0x30842e382d301f2 0x17f424281c70996 0x32442af898b0f66)))))))) (q (q (q (q (q (q (q (w 0x162c1598831073a 0x3e634b85030d36 0xce07c803310a9 0x175434b83a111bd) (w 0x3112159c0f90066 0xe762c581c90522 0x2b3c1ce8cf105a9 0x72467d439d8b16)) (q (w 0xe741e985c7040e 0x72467c42078b16 0x87c10389250f16 0xa741dd84c70386) (w 0x1a5c0fe858b0d36 0xacc07c80330baa 0x175434b83a6840f 0x3a1cec0f90066))) (q (q (w 0x81c28e824f849e 0x3e401985d5073a 0x170c32f43a78566 0x131461043bb8392) (w 0xe9c45285b30776 0xacc1ce82070772 0x3e434b80330476 0x38d2019c58b03fa)) (q (w 0x1fbc06f40f99322 0x24320fec5f50ba6 0x180c30088d316c2 0x2d140a942079222) (w 0x1eec0b7881c8477 0xb6a0b7c1870fba 0x9fc64a418797ae 0x2f6a13fc331122e)))) (q (q (q (w 0x25cc77f42b3933e 0x24469a42db831a 0x16444768e971306 0x14ac2948bb0873b) (w 0x157c60343a7842e 0x11fc26543bb81be 0x32421ddc55f0776 0xeee2c583bb1d3a)) (q (w 0x202a1e9c695128d 0x2464422882b0112 0x121610b890d1272 0x2952262c53d1261) (w 0x54a281c5730c96 0x34a2afc2c71476 0xee428545b389c6 0x192427e80908a17))) (q (q (w 0x55436a86868b83 0x251c4178ea919a6 0xebc20585968b87 0x334c42485c3025e) (w 0x7c436b87a30d9e 0x35d440789471696 0x20bc0aa895d0e36 0x35d42e1823106e2)) (q (w 0xdc40aa895d0e36 0x1c8422741f1905e 0x3c8c1c54231842e 0x113e04f82d8875f) (w 0x110407385711221 0x170e49a89448b2f 0xb940598171163d 0x174e34b89468b8f))))) (q (q (q (q (w 0x10942148c770979 0x140e05f8503084b 0x256a2eac9dd0ed9 0x17322fbc77d0066) (w 0x2cac74b462f88ee 0xfac476463392a6 0x314a32fc43b07da 0x2f7a367c52d1416)) (q (w 0x20a36ac88312be 0x117c147808500ea 0x254c0198e9680eb 0x1b7e7978074810b) (w 0x1b96451836b1b59 0x7621e9c33907a5 0x1e0463447019552 0x1cd6142855e8e0b))) (q (q (w 0x1b5a3a3c8a306d6 0x2fc4b047538b96 0x1db645d88871b6e 0x15bc71a82a3074d) (w 0xf0c4bb875d0cda 0x2d6450d86d912ba 0x1dce05f8ba916ee 0x248445d8db702f2)) (q (w 0xe9a3bbc945110e 0x15bc71a82a30792 0x25dc3ae866d0cde 0x2d642af86d912ba) (w 0x85c26a43a782a6 0x1aa610b86a889ab 0x1aba000c2170001 0x85c35946af842e)))) (q (q (q (w 0xe6610b83988d67 0x2942395c2170e55 0x85c3974779842e 0x1a8e10b86a28e5f) (w 0xf32353c2170d4d 0x85c1ca43cd842e 0x28610b80a0872b 0x2dfa36dc2170db5)) (q (w 0x85c6e74789842e 0x22610b80888f17 0x6f2331c2170cc5 0x85c04541bd842e) (w 0x1d5610b87548117 0x3523c9c2171535 0x85c76a40d5842e 0x1c8610b87208f4f))) (q (q (w 0xc320b1c21702c5 0x85c308430d842e 0x158608d8560842f 0x18464a980fb1d2d) (w 0x203a3d9c015001d 0x44441747d78302 0x22ec6928dd502f2 0x3bac1f641119222)) (q (w 0x92e010824a8fdf 0x1562404c1511991 0x2024257455982a2 0x1dee0bb877a895f) (w 0x333218ac3151995 0x2024550481182da 0x119625984649013 0x12ce3248b0116c1)))))) (q (q (q (q (q (w 0x205e4ad8e3111d9 0x47473680630a49 0x120c7a0452587ee 0x6be77581ae903f) (w 0x6bc01483f712b1 0x1054773800e9047 0x6bc40f8b470046 0x1bdc3cd85e68047)) (q (w 0x128c06281b31a46 0x37c3d2858d197e 0xa401780210046 0x208c25683f707fe) (w 0x6bc40f8117168e 0xbc0148ee30a4a 0xc9c3e54023835e 0x6be45d88a3101e))) (q (q (w 0x6ce0108a6b04f5 0xbc545858f19e5 0x8c007806507e6 0xbc4b8402387ee) (w 0x8c03283f71612 0x128e03283f707e6 0x2b141f08d030681 0xe2423484090a0e)) (q (w 0x2cd21a0c00d0d3a 0x3f41f08b3d02a6 0x1c6c339867512ba 0x73c11086a106f2) (w 0xe260da8dd30a1e 0x2b646d18d03146d 0xe2434a8317150e 0xd0458c82970c6a)))) (q (q (q (w 0x7428f8ad108de 0x37c27184151ba6 0x10ec22083a912b2 0x48408b8101001a) (w 0x2bd4011811d019e 0x16bc28c8d2d04b6 0x1ac39d802f04b2 0xa5e1fb80650946)) (q (w 0xf846818e710a61 0x3435083ff1e7a 0x341f089128683 0xe241928ac48713) (w 0xd0434a81cf0442 0x1e41c182731d4a 0xa5c1d08ab71e3e 0x10ec22083a912b2))) (q (q (w 0x8c08e80cf0242 0x34b412d81170a1e 0x9642d7851903aa 0x128c035873b005e) (w 0x2582110c3f700ca 0x3cf40d58da31ce2 0x147c0e78169150e 0x1a5c34f8581003a)) (q (w 0x33fc34d84ad01ce 0x9642d785190442 0x10ec4ac873b15ea 0x4041fb806500d6) (w 0x33c0908117005e 0x8e2518023023a 0x1ae05f8a351751 0x88654380bf10c1))))) (q (q (q (q (w 0xfdc032802307e5 0x120c2904023801e 0xa1c3518778852f 0x163a143c2c715a6) (w 0x8746ee80651516 0xe26575800e8683 0xfce17389d30cd9 0xfde39786f103b1)) (q (w 0x177c11f8d230c65 0xc42f1858f1a5a 0x38a401780611516 0x8fe01780611516) (w 0x162459589af1d31 0x8fc018802f0892 0x25042ff8946847f 0x6ea11fc23f07ff))) (q (q (w 0x2bdc1918333066a 0xa140aa86d70e22 0x77410e825088d3 0x17f42a68c0e84a3) (w 0x177c02781af1c76 0x71c01183fb11ba 0x9620d7c7cb105e 0x6bc1b584690096)) (q (w 0x228c14d8d7d110e 0x22ec10e85c91242 0x96c41781eb0392 0x16241388f3103fe) (w 0x7741288203159e 0x83c0148ae4835f 0x80c56781af0ec6 0x6be10e81dd04a2)))) (q (q (q (w 0x1d1a0f5c6f506f1 0x32101c2e50166 0x286c107c0af07da 0xdac45182850e8e) (w 0x36dc1e988a284a3 0x1e4a14dc3710586 0x5540a980070172 0xa6c57b87150d76)) (q (w 0x10841b588a31092 0x170474b406980d2 0x80c3f6859111da 0xa141b58a1b001a) (w 0x13d4103429b9146 0x145c327846f05f2 0xa14304842d0d66 0x2e40578155000e))) (q (q (w 0x1a446e400782a6 0x89412e87cb000e 0x1e0c3ab89031092 0x2ea400688830e26) (w 0xb7c1b882c31b6e 0x1aec387871b06ee 0x228c0f58af70e2a 0x198c355400786d6)) (q (w 0xddc17182df000e 0x1c3c35d871b02a6 0x21244908af70e2a 0x36da003c36b1146) (w 0x251c1b882c30d2a 0x228c2e480070672 0xcf4119868680d3 0x12ec64c856e840f))))))) (q (q (q (q (q (q (w 0x1c6c3918a39140e 0xc295808a844b 0x3642b785730796 0x1c1c3658a0701b6) (w 0x5cc02e82c70abe 0xc10b405d8166 0x54c4f4856f0ae6 0x1b2c35d8a0701b6)) (q (w 0x1b12001c0b302e6 0x23424e80a30d46 0x5cc06d80d9000a 0xa1c0de408b8546) (w 0x15cc004852b0792 0x1da40a989e90ade 0x22c36486cd12ba 0x1c5c33782c90546))) (q (q (w 0x17400187990e0e 0x17627481730166 0x2540308d7b1b49 0x2362c582b88117) (w 0x149c038810f0291 0x1c5c287898312ee 0x1f4204ac4e90c7a 0x150441940a38432)) (q (w 0x79c04680a3012a 0xb7434c80210392 0x3c1be82ad056e 0x16c03387bc811b) (w 0x25670487bc80b7 0x367404a86030f95 0x2560c480d102ca 0x143c04a81651b7d)))) (q (q (q (w 0x39ac455409582fe 0x95c02f8a548147 0x23441741bd84e6 0x344c1c5869d150e) (w 0x3440ee838103a6 0x2361398a5500be 0x6f404689951ae5 0x3694257802100da)) (q (w 0x159c0b2809508a6 0x5cc0c4817f01a2 0x594704408d801e 0x5fe0b28410812b) (w 0x5dc3e586030f79 0x20ba0c4c17f14aa 0x101a0dec7cb02ee 0x29418581e781ba))) (q (q (w 0xa2210bcda502ca 0x8ce007818904d6 0x123210bc2170f89 0x1f24119821704de) (w 0x17fc0c4856702ee 0x85e0bf81bd001e 0x12320afc21d02bd 0x2a1c415815f070e)) (q (w 0x6f4300800f042e 0x159c0bf8da50312 0x2c844d7898a82bf 0x16c5008031005e) (w 0x3c3e387c90f7a 0x1f2c30085ff0c06 0x16e0af8bab02ca 0x57c02d81830a1d))))) (q (q (q (q (w 0x3c05188b880b7 0x28e45d85ff0c06 0x57e6d78f5b13ad 0x162c6e184770dcd) (w 0x57c00741898b0a 0x159c02d808d069e 0x34943018c8a82bf 0x85e2c58942837b)) (q (w 0x28c0078d310379 0x8ce2b381bd82ca 0x28c0c280950a1d 0x20ba04ac23302ca) (w 0xc1437c42338b42 0x370c3c2874b0eae 0x4042f185850312 0x3a0401a800d00da))) (q (q (w 0xfe41d483b91516 0x3cd410e803b0046 0x372c68a8a911036 0x9760af8095001e) (w 0x399444781890bc5 0xfe405f8e81006a 0x3410e803b0046 0x372c0af83a90772)) (q (w 0x1b479a8179012a 0x3c12e81790496 0x8ca01ac15f00b2 0xd46e680598c06) (w 0x206a01ac0950ace 0x23020c4c88f02f2 0x1da12ec83502f2 0x1de6e583c706c6)))) (q (q (q (w 0xa1e189832501fd 0xa261908a171de5 0x2732151c0af0595 0x33a156c52d141a) (w 0x29469080f509ee 0x87610e8c8e856f 0x184644868f186d 0x303410e83fb023a)) (q (w 0xd6430185c28573 0xbe677088868593 0xce408684231155 0xc4e059855e860b) (w 0x2eb42968e9b11a1 0xd3e1758312864b 0xc8a1c0c38517f1 0xd3a1c2c9df15d2))) (q (q (w 0x27b4441434f850a 0x198c18643c795ee 0x24b4503861f0793 0xc8a1e9c52d109e) (w 0x1c1c38a89df1b36 0x82c3e68c7a885b 0x22bc086888e88d3 0x9b413589d68907)) (q (w 0x12366e8881a84d7 0x1faa24ecf1b001d 0x3c13985ff0116 0x1fb404685671b4a) (w 0x8246ce408b811a 0x23404582a10ace 0x35ec204408b82ca 0xa86007820984e6)))))) (q (q (q (q (q (w 0x5fc403817b0f86 0x143a251c08b052a 0x1a7c25144ad85e6 0x1a7c1048da48947) (w 0x3872045c4a30116 0xaaa104c38b1bd6 0x3a251c3bb098e 0x339403e408b8116)) (q (w 0x12be00b80e5008e 0x5c18780dd01fa 0x13a60b2808b04ee 0x48c0768bef0b59) (w 0x11452944f58716 0x141e1c5814b0616 0x14661ad835d14a5 0x141c28fc02909e9))) (q (q (w 0x22c27486990a32 0x147c0a5450782ca 0xc2c6f0851f808a 0x147a292cdef0716) (w 0x8241858da706ba 0x1a7c28385250a5a 0x149c27481650116 0xec0a54209822e)) (q (w 0xaf429381650412 0x13a415e420989d2 0xc2c27481d2857b 0x22c0b282bd0716) (w 0x3b44f280868a0f 0x45c0a5814505ea 0x22c283804501ba 0xaf60b282bd0716)))) (q (q (q (w 0x11c6d880290101 0xc5406f83bf09c6 0x132c2668ce90942 0xb0464b40818246) (w 0x48c04080e501e6 0xc5427180868103 0x33b46ac40f3827e 0x1a6427a89250052)) (q (w 0x3b4265848901e6 0xc4404080a701e2 0x841c5830b13d6 0x594045869f01ba) (w 0x37a2040c2bd09d2 0x3ce086828515aa 0x3564079869d1249 0x37bc63685191952))) (q (q (w 0xd841ad835d1a26 0x82415e80810662 0x206274802100da 0x74c1a68cb3001d) (w 0x22c0408e050616 0x369a040cf2309d2 0x3ce7018cb902da 0x243c09fc05f0e79)) (q (w 0x180c2ff800f11a6 0x3cc0b682099222 0x1a7c045808105ae 0x3a15ec0810a1e) (w 0x2954543813f827e 0x22c16b80f3057a 0x189215ec69f0102 0x20cc56b8547140a))))) (q (q (q (q (w 0x16142ed882c8943 0x1a7441784a10bfe 0x123429e828b050a 0xd2c11b82431702) (w 0xcc4010806d06be 0x1fd434f8827057a 0x1a641b642378102 0xaf404082371b02)) (q (w 0x24346c4800e846f 0x24442ff890f0c02 0x1a641b6850f02da 0x20415e823701e6) (w 0x5b428740f38d3e 0x3cc10482370102 0x5b440740f38d3e 0x3a104c911105e))) (q (q (w 0x29544128585037e 0x20cc14284ad0942 0xcfc29e85ff105a 0x1b4413881b0516) (w 0x1a7428782090042 0x20434f86991702 0x6fc0b682a0837f 0x206040869f0a1e)) (q (w 0xc2c0408349075d 0x206045816501e6 0x3ce1f681cb0c91 0x29418581c903cd) (w 0x2046e9808b02ca 0x3746e941bf8d3e 0x34420e4c69f0102 0x101c07a826f03f6)))) (q (q (q (w 0x724040808b02ca 0xdf46b581488397 0x2046e981650396 0x13320f3c00f0d3e) (w 0x13ec0e480f707aa 0x374c045816505ea 0x7ee0f3869f0102 0x3a104c6991d11)) (q (w 0x82400e830f0396 0x79c34f80810116 0xb04585401d83f6 0x3dc072841b028a) (w 0x3d41be8dd303ce 0x1a7c04081c9003a 0x3a5a0e5c1650116 0x6fc0e982470426))) (q (q (w 0x106418781cb001e 0x79c07b80e50836 0x72400e80f506fa 0x3a07bc08b02ca) (w 0xe1c07b41cb84d6 0x5940e4801d01ea 0xedc06f401d8116 0x1f440bb883481ef)) (q (w 0xfc418d4177922e 0xd740e5838a83cf 0x374c0df816503a6 0x10720fdc69f0102) (w 0x3c1378d1103ba 0xe1c07441fb83f6 0x12406f420983f6 0x17746968211076e))))))))) (q (q (q (q (q (q (q (q (w 0xe1c266820903c6 0x724053802102ca 0xc3c0e980f106fa 0x374c045801d03f6) (w 0x7634f8081037e 0x27ea024c0c316d9 0x745d781650052 0x2fa4352401d8116)) (q (w 0x5ec3ff40818a26 0x2432045c86d0f76 0x62444c40f19ca2 0x9640ff82348313) (w 0x72600781bf84ae 0x3a0f1c271001d 0x2d346e641fb8f5e 0x373402c801d0413))) (q (q (w 0x8de0118059803a 0x3a121c25d122d 0x177400742478706 0x2f441b385b1018a) (w 0x52c1ec83cf13ca 0x9c21980a508ce 0x148c23e8439081e 0x13dc2c18697168e)) (q (w 0x45c14b8591003a 0x8c2a28c0f02ca 0x12945a34027846e 0x5bc01d814717ae) (w 0x5942a28117004e 0x2952013c237003a 0x14e4011850f02d6 0x21b2013c01d004e)))) (q (q (q (w 0x8de0b289fd1c1a 0xa540bd8e0d0f75 0x7411b87ff13fa 0x1514608417b82ca) (w 0x5ee0b2811d02f6 0x56a11bc17f004d 0x62c6d780c300aa 0x5ec0b2801d046e)) (q (w 0x9e013811d004e 0x36ba0adc4e30875 0x5ee00e818b0092 0x5ea11bc4d10c91) (w 0x80400f417b82fe 0xa5200fc07f0106 0x572045c01d0116 0x22c06184ff0052))) (q (q (w 0x22e0bd816502fe 0x1b400e857b0ac9 0x383c11782950d2e 0x5ec045800f02ca) (w 0x5fc06189da82ff 0x22e045805502f6 0x51c38c8ba31d2d 0x338c23f84a5048a)) (q (w 0x22c00e816702ca 0x6ac0b88a8682f7 0x129412287190bc2 0x740b3816508fe) (w 0x5fe017808b0062 0xbc0bf8ee31731 0xd9c5e8803c82ff 0x5fc0a581470576))))) (q (q (q (q (w 0x740b3803b02ca 0xec0bd8ce50116 0x59c14a86970aa6 0x10cc231808b003a) (w 0xef201ec4610266 0x5ee06284cd1dc6 0xd9c03c82b5056d 0x166c34b82811a5a)) (q (w 0x3c2198553014e 0x166c014802f02f6 0x5942a980a70246 0x118c0458027003a) (w 0xf423081330866 0x295430185b4807b 0x14e40bfcea902f7 0x22c00e803d0403))) (q (q (w 0x3a843018f30807b 0x74045803d04b3 0x361c0ba87c8807b 0xd941b181d284bb) (w 0x22c01e805884d7 0x16601a8e8c807b 0x8ca138c1ef0e15 0x7432480f10c02)) (q (w 0x39432480f11386 0x7422989d708b2 0x261a140c03d0116 0x13dc3248f3102ea) (w 0x117c045801d02de 0x20b2150c281007a 0xa842ff800f10ce 0x116c26082451e62)))) (q (q (q (w 0x59407380a70d2e 0x117c0b7816908ae 0xa0401e808b003a 0x5bc27b86491396) (w 0x7401e828108be 0x18c264403d8116 0xa0658283b3048b 0x13dc150c5830982)) (q (w 0x5940b789d702d2 0x13042f842b5803a 0x5942c18281012e 0xade045803d003a) (w 0xad430280d31bcd 0x22c15b80f1007a 0xfc06f40f1803a 0xf415a84fb09e2))) (q (q (w 0xa82078c08b01e2 0x114c0b3803f0266 0x740b282b501e2 0x51a01fc03d0116) (w 0x70c00740f197ae 0xfe01f89528543 0x1a82041c0290105 0x5ac04b42b7803a)) (q (w 0x16742f880968577 0x5942c1801b10d6 0xf40458027003a 0x822013c03f0c92) (w 0x74013803f0c92 0x2a4a04bc1790116 0x192404b8827006a 0x740458027007e)))))) (q (q (q (q (q (w 0x25c02c88b0812f 0xfc324801d004e 0x53c0148b9a807f 0x275c75281651b0a) (w 0x13ec1df82b680b3 0x7427b84fd1d4a 0x3a9401d803d00b2 0x22c01f84f713ae)) (q (w 0x33944eb4059803a 0x74045803f09ee 0x5c13582b6812f 0xec02c809700fe) (w 0x13dc27e8ea513ae 0x22c00e8165007e 0xa4078403f807a 0x13cc25c8047003e))) (q (q (w 0x5bc013813309da 0xf401f845302ce 0x7e00e81650116 0x644a4802d1aed) (w 0x46414b87d505ea 0x275c752845302ca 0x52a013c01f003a 0x4542d9803b0036)) (q (w 0x3a9201ec01f02ca 0x3a01fc9d703f6 0xfc01680599d8e 0xf41aa835103a6) (w 0x45410f89d7004e 0xf600f801d1d4a 0x6c1aa83f91ad9 0x29c2ad8f0b028a)))) (q (q (q (w 0x114c0b2821f007a 0xec00f8115004e 0xf600e89d71d4a 0x7c4eb811503f5) (w 0x51201fc01d1d4a 0x7a045c0a506a2 0x29c26140979cb2 0x1f41fe81ff09c6)) (q (w 0x37a0fdc01700fe 0x29c0f4821f8766 0x52c0a280430036 0xb40fd81d306aa) (w 0xf40458097007e 0x59401381150076 0x275c7528453003e 0x8541964027803a))) (q (q (w 0x3a9400f8355022a 0x2ecc257403d803a 0x3a944eb8165018a 0x373201fc01d08a6) (w 0x17fc6f385b3089e 0x13c401f82990222 0xf40e98115004e 0x3a9400f89d708a6)) (q (w 0x2b94013403f803a 0x7c00e8ea5022a 0x9c0628c5a804f 0x114c4eb803d03a6) (w 0x22c01f8165003a 0x7c2298ea5022a 0x7c72c801d02ca 0x7475289d70076))))) (q (q (q (q (w 0x13b425c80f0804f 0x1294219403d8076 0xc5201fc583028e 0x13042a285530502) (w 0x178c745403f807e 0xac725801b0b1e 0x2b8414083b7005a 0x64426485790982)) (q (w 0x45401d803d007e 0x59c0b7801f02ca 0x10e013801d01a2 0x160c22f82391ced) (w 0xf401f8ce30086 0x59c0b781150076 0x9c00f816501a2 0x29c219403d803a))) (q (q (w 0x2b92021c59b0b06 0xa0403f801b0056 0x10c2bc84c10032 0xfc0c884cb018a) (w 0x7c0b281150076 0x5ea00cc02709ee 0x22ec2ff896901a6 0xf414a8019103a)) (q (w 0x6e0138579003a 0x6c2cf817b1175 0xf414a84f70032 0x96400dc027003a) (w 0x74445c402b803a 0x29c1d281470bfe 0xac15a80e70af2 0x5a408a86971e62)))) (q (q (q (w 0x59401e82950036 0x6e013801f003a 0x74c015ca2d001d 0x51c1aa8351004a) (w 0x39c0b780a70292 0x594260858308be 0x143c15d859e807b 0xa0401e816702d2)) (q (w 0x9c00d801f003a 0x59c0c3816e807b 0x13dc27685770266 0x9c00e8165007a) (w 0x2c2c22f8168807b 0x7c00e803d022a 0x24140074027804e 0xf9c0ba8d98807b))) (q (q (w 0x9c00e8258807f 0x1fe548800e8087 0x10c00c829502e2 0x9c0bf801b003e) (w 0x7c3d9801d0036 0x133420f84ce8033 0x614117880c8037 0x159c45c8de71d06)) (q (w 0x7e02a80ce803b 0x3d405384e31d29 0x8403e8087003e 0xc3c13b80170032) (w 0x741ae835b1b26 0x371c39c402782ca 0x127c29086371202 0x7c09c83d701be))))))) (q (q (q (q (q (q (w 0x221400c800d18da 0xd3445083310042 0x364c13b83611282 0x12a400e835d06b6) (w 0x3fc07a8287127e 0x50c09e8135008e 0x364c1878017004e 0x5941b0835b06ba)) (q (w 0xc2c1d74017803a 0xb5c0b280451b26 0x1df200fc01d002e 0x180c46d402784e6) (w 0x594013838a8087 0x18da013c01d002e 0x22844f580bf1b16 0x22140878115105a))) (q (q (w 0x25dc336863b05ba 0x15b43b487610e12 0x149c78180830882 0x840b28e4f029e) (w 0x24fc26c82dd003e 0x9d400c800d0622 0xb5c013830b1b26 0x3a5a022c01d002e)) (q (w 0x29c076808709c6 0xc2c6c98275008a 0x5c16b8165004e 0x1faa00bc01f003a) (w 0x5e0af8017011a 0x236a00fc6991281 0x1f2449d8603093a 0x203400e8b7b0306)))) (q (q (q (w 0x3c6c74b4017802e 0x30c431b401d8efa 0x27e474b863b1402 0x2504262853d067e) (w 0x66434e8699127e 0x24ec59787690d7a 0x7600e87c9002e 0x744068e091d2d)) (q (w 0x23ba00ec77d0332 0x18c0b040278de6 0x1df474b804580ce 0x2eba00ec199003a) (w 0x9c0cc89fb0052 0x297c007401d803a 0x66400e88a10236 0x24ec2e08042803b))) (q (q (w 0x27202ac8e70b22 0x1f601088bd0046 0x17c4a08e330559 0x3a5c07986990096) (w 0x20b400b893b0efa 0x1f448088e7003a 0x10a03ec8a100aa 0x2032021c93b0046)) (q (w 0x285408081051776 0x5c5b089e308de 0x1b745fa864909a2 0x12c6e3856f0ed2) (w 0x1924079869909a2 0x1f402189011d2e 0x5c34e805511ce 0xcb202ac01d105a))))) (q (q (q (q (w 0x12c08083a91096 0x28e45ef8ba9097a 0x38d43b4875d0dba 0x5c34c834d1282) (w 0x2fc4808b3b101a 0x84442805511de 0x371a03ec01d105a 0x1d742b780838d32)) (q (w 0x1f445089bb12ba 0x221402a88ef002e 0x240400e882d0042 0x3a5c02a88ef0de6) (w 0xb4419d827080fb 0x1d7457b82070596 0x257438887a30d6e 0x2ea450d86d70db2))) (q (q (w 0xe62043c285017e 0x1c2c386833d0bde 0xa9406b408b85ee 0x7bc26984d70116) (w 0x362c16582d10ade 0x25743d186b70eba 0x22e14286d70db2 0x11cc32184d3195d)) (q (w 0x10a41188792811b 0x281c16585710012 0x25e3d587a90e12 0x71416580090d5d) (w 0x151c3b4833d0e12 0x1a3416882e905c2 0x4240458bdf012e 0x2341b880d1010e)))) (q (q (q (w 0x228414286991282 0x20b402a88ef017e 0x5c0108885003a 0x1a32043c847123a) (w 0x259c3838a0705a2 0x22841428017010e 0x744168021110a 0x19c2043c05511de)) (q (w 0x11042b4843d0752 0xf0c005848e8117 0x19c4649808d8ae6 0x1d2c50d8c9f017e) (w 0xa144b38707140e 0x5c48e88470de6 0x20b401088851142 0x14ec02a88ef003a))) (q (q (w 0x25e34c8941010e 0x236a013c055004d 0xea42138441087a 0x28cc3ae84bd0ae6) (w 0x12c00b86d912ba 0x1a9c376870081a3 0x1c1c16581ef0012 0x324c04684bc81a7)) (q (w 0x424069874b140e 0x5c01380d11752 0x20b402a88ef017e 0xa1448e8847003a) (w 0x14ec01088851142 0x25c34c8941010e 0x12f41e18572804f 0x23629d878b0eaa)))))) (q (q (q (q (q (w 0x2fc00886f30979 0x84442805511de 0x1ad2069c01d105a 0x28457b833d0676) (w 0xb2c0f7808d01a6 0x1c4435b8a330eba 0x2f7c36b86d912ba 0x25040438097004e)) (q (w 0x211c45082850d32 0x23bc05f8017123a 0x20b4010888500aa 0x149c1684027803a) (w 0xd3408c893f0656 0x8400b81a50d3a 0x1f4013805511de 0x21c3d6880c810f))) (q (q (w 0x5c5d4895d0eba 0x20b4010888511de 0x15434c8941003a 0x2f7c00482ca810f) (w 0x25e05f895d144a 0x2504330839d1275 0xcaa069c68d0d32 0x14f440681a5069a)) (q (w 0x21c08080d30a4e 0x8401386991282 0xcb4012814a804f 0x21e0d2834d0232) (w 0x34e187826f0715 0x69406980411b25 0x5240a580a5001e 0x149c29e880d034a)))) (q (q (q (w 0x346c63689248083 0x3c137869d1a22 0x1041ae835b1b26 0x14f440680870042) (w 0x19f403e80270a4e 0x1f429e880d022e 0x16ec49d401f803e 0xec2020c69d127e)) (q (w 0x1d844bb8041085e 0x12441cb86a70e66 0x211c000874308f6 0x9c25e8bdf0016) (w 0x1da436e8ba90132 0x28e425d807d0a1a 0x7c00b856f0eba 0x20b40108885017e))) (q (q (w 0x1bcc02a88ef003a 0x1faa000c05511de 0x20b200ec0011eaa 0x334559401f93d2) (w 0x70418640279646 0x19bc1e5800503ea 0x1e4406d85fb05a2 0x28e436687090eba)) (q (w 0x2dc0cf8b510e9a 0x4343b9400585d6 0xc02e87071b16 0xea4013882d0f3e) (w 0x211c34682eb000a 0x10c4808017123a 0x43f588ef016e 0x39f446d8021110a))))) (q (q (q (q (w 0x1602180828007 0x22140258067003d 0x7e00087eb0042 0x7c21e83b911d9) (w 0x142b787690dba 0x236c00180170882 0x12ac0d483a4800b 0x2c2413c8aab094e)) (q (w 0x7c47686490772 0x142b987690dba 0x236c00180170ace 0xf8c58488ec800b) (w 0x20b400a88a11e02 0x1b745098c5f003e 0x14bc2b787690eba 0x5c46d8005101a))) (q (q (w 0x43f58021110a 0x39f400180431202 0x1c241634001803a 0x6000800e8007) (w 0x364093812b15ed 0x1c1c38186cb0e22 0xa1416540059b16 0x242439b88f8802b)) (q (w 0x3a00ec805115e 0x10ac035401f9dfa 0x238423b810d073e 0x2afc0074027920e) (w 0x10e395876e8083 0x165202aca091c69 0x43436c83a712ee 0x1ddc145405d92da)))) (q (q (q (w 0x20e0ea82ec80fb 0x1be2043c1db001d 0x11dc31e83950b4e 0x1d7455d8a390a5a) (w 0xfcc25d40999c6a 0x2964bb86b71466 0x3a069c0fb001d 0x77400740d79afa)) (q (w 0x11dc2968b4281b3 0x39e789800e81b7 0x1bba000c001121d 0x23e2076c1d90d5e) (w 0xdcc3a240f192fa 0x28207dcd8b01eb 0x31540f5871b012e 0x41619c828512c6))) (q (q (w 0x44647884d91b29 0x34ba08cc6bf1c49 0x11dc0868929061a 0x2a8c26c84d7017e) (w 0x240a08dc00d1486 0x3ec62a41278fce 0x3ee39287090d7a 0x23c200ac0bf0029)) (q (w 0x20ba095c4d90d16 0x20744198d9912a2 0x4d605f8df08267 0x221445c89bd1141) (w 0x1a9c63a41399202 0x50e2608582827b 0x229a0a2c6dd02ad 0x1fea013c0bf004e)))))))) (q (q (q (q (q (q (w 0xce465e83c700e6 0x52619c8840828f 0x2fe20a5c3d1101d 0xc241e0416f837e) (w 0x5fe05f885882f7 0x2f7a0c1c6810589 0x165449441859da2 0x7841c0816e830f)) (q (w 0x64619b83c682df 0x6a6057804b02dd 0x222c4a6833915ed 0x2bc56641bf917e) (w 0x31606288cc8383 0x1c4479f80930d59 0x60a049c96d0dae 0x1c1c1bd8c7b03da))) (q (q (w 0xcd419983d30e46 0xa1417383c70abe 0x14b4427892d111a 0xf1a0c1c10d0846) (w 0x245c43e81d18672 0x24a0c1c10d0306 0x24e08683390382 0x320e0ce170aad)) (q (w 0x76605780bf0776 0x320edc093001d 0x37b447141e9846e 0x22ac44988e110ee) (w 0x7d60628dde83db 0x1bfa0fdc78f0f0d 0x1b641f184411466 0x4344e682f116b6)))) (q (q (q (w 0x2cc3f8420788ee 0x134448a8b5901ca 0xa141738f24842b 0x10f2118ca4309b2) (w 0x136409a4237896e 0x9ae79b800e84b3 0x83a137c16f001d 0x25b44dd820f8096)) (q (w 0x6fc38a86bb139a 0xe4a0dfc10d1116 0xee4007827180ca 0x9de1dc827084eb) (w 0x1f2c3b580c512d5 0x1daa062c1e10c06 0x9e630187cb11e2 0x31613c80c5001d))) (q (q (w 0x7d45ac81a916b5 0x19dc28d41a983c2 0x161423b84d9044e 0x3c0d484eb001a) (w 0x112c08680c511c2 0x31671f8e970b92 0x4642c880571e2d 0x3a6a02bc0c5001e)) (q (w 0x2eb2049c00f0126 0x268a02bceab00ae 0x1cb44ba84e504c6 0x1294091404f809e) (w 0x3160d184cb0912 0x1a4c0a782bf0cb5 0x39427885f5008e 0x13c3e581a3018a))))) (q (q (q (q (w 0x108c29385290a56 0xcd419980af001a 0x286c3f683311382 0x80c1e3829b0e8e) (w 0x5444438db705f2 0x60c3018249021a 0xb6a023c5a30492 0x3143de82670792)) (q (w 0x1394057886b077e 0x365c00688e309a2 0x25442af87df0662 0xd3c1e387e703a2) (w 0x238443b8db9050a 0x11c46e88d5107e 0x15c755810d02a2 0x24a023cbad1c7e))) (q (q (w 0x1a5c471404f8d2e 0x3aac02781db00af 0x7442e9404f808e 0x13c755810d110e) (w 0x24e1248603008e 0x238443b81d100ad 0x13c755810d0126 0x1a5c4844047808e)) (q (w 0x11e0238bac809f 0x15e26886491129 0x2a2a049c5b9001d 0x46402f85910bae) (w 0x2d6a062c00f19fe 0xd042c841238096 0x320a7c00f0232 0x134426c81838c92)))) (q (q (q (w 0x11a0d4c9510347 0x98c37041d1829e 0x17243e589750c16 0xcd4199805f0096) (w 0xf1c00782510536 0x24841b589451b6e 0x168c44388a31092 0x80e0e880470842)) (q (w 0x229c53289511131 0x198c4b6425180ae 0x1aac3a787870dba 0x83c4ba4263850a) (w 0x98c1718a1b0abe 0x99c0f583350666 0x83e142810d0b46 0x4d411387290235))) (q (q (w 0xa1448a800d08ee 0x2b2410a411b9116 0x25bc08d86490772 0x19f410787cf00be) (w 0x213444581bf127e 0x17fc21085a31252 0x80c128810d001e 0x3b7210ac04703a2)) (q (w 0x2ec2958a1316aa 0x37c41ca875d009a 0x345218c7f040e 0x20e421b84550c92) (w 0x168c1738a4907ce 0x81e128810d0842 0x1f9c0f4c1e912a1 0x21f2131c7b70f86)))))) (q (q (q (q (w 0x3411880bf1c86 0x281c4b680af07da 0x1c6c391804b12ba 0x98c133837b12ea) (w 0x9440868151040e 0x1fec0538e5c840f 0x8dc42e80af09c6 0x3452184771be2)) (q (w 0x21bc524843701e6 0x98e08682dd05ce 0xfb421b80af0e69 0x254443e42798c92) (w 0x9e40068231026a 0x854103805f04c6 0x17fc0078251021a 0x74402381510406))) (q (q (w 0x1f9c17381e8840f 0x241c48188f910f6 0x7a60e88047040e 0x6fa103c4b50abd) (w 0x8120dfc8a70d2e 0x4f2102c6490772 0x42c25f801109ba 0x2ea405f8b171926)) (q (w 0x28e4102800d08ee 0x271438d895d144a 0x10842d1826706f6 0x83425f410b9076) (w 0xea40068477017e 0x117c02f843d0cd6 0x2994007810b0f72 0x7a410181bf10e2)))) (q (w 0x2d52085c04703a2 0x25b476e85350176 0x1c744ae8a130072 0xc9c611804d0e36) (w 0x8143fd800d066e 0x20e4430806f04ce 0x6fc21082e707ce 0x9ec5ff021a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128657894416490),(1,1950089428668399638),(2,19109538921396585914690949577579896854),(3,36225235698085299616916780016313040927),(6,1753174),(7,174),(9,12215115830),(10,93695994163116321102151711),(11,128649974784033),(12,1761313),(13,968387732626915470),(14,623989487689375270816709279792),(15,12953542829),(16,1581239),(17,1794255),(19,41210489944713503788095732364421103647),(21,13892927657),(25,1058472921126355058),(26,1058472918910771233),(27,1139545409791606890),(28,567608602161276519391595796357003050434577),(30,102816552271987),(31,614076294640216609290952581153),(32,136904701427881),(33,1598832848935682120),(34,950373332574011551),(35,41210753645754959488409361003692949535),(36,118208171548817),(39,123709688873050),(42,309514329630174497402702463008),(43,74961924220789191112073274),(44,129205167005838),(45,106112536551457),(46,164715609056293214607369159134857245483030),(49,14161666199),(52,39050494402023955194540573574253772831),(53,26297162157928485549760538),(54,12214255649),(55,1013409982253522998),(56,1039917390181825225978125156382),(57,123707273224246),(58,68009715026031669142495374),(59,344402313333372839851149252068897962336289),(62,337592013149259565112153865855668610326554),(63,842260001467932702),(64,309521584070553929409513275418),(65,1058472913676066855),(66,123709689544818),(67,12282306727),(68,309515236545769524621889232925),(69,281777395940179522902717084389051325669398),(70,67797768039999964398932169738355474454),(71,58654213782778251633642296189116481565),(72,9150625516333104226419),(73,129208120107191),(74,105563787370529),(75,124824800856404757194203143),(76,170161290366645055612344402610657182367776),(77,9150517408498885935224),(78,15235399794),(79,129205167079578),(80,15089702383366206349318),(81,105563854987328),(82,1042382087327481035551121268758),(86,534854176828936409132123234440),(88,74961924229800237919944863),(90,69823841746828046554751146),(98,614088083253598541743832309875),(104,710648308621402374773447770127),(105,129208119943282),(106,3166841946426044148029137236295895989476368410),(107,127005942538418),(108,15503532199),(109,2535585955985303265378411156332566),(110,106113476567191),(111,14228750536),(114,119311441690777),(115,1040455773099507895),(116,1441958),(117,1121523315976560841),(118,3763315956464601939974),(119,9298217486069330231371),(120,8265123232001669980187),(121,1040449725315358862),(122,6368961373795884011951493940174897),(123,1040449725651321031),(124,10588994101595125514272),(125,71947000857817277339220382600986361878),(130,37361029557394780168056576227783341733437218488351),(133,337598493865989963991941219527755636670495),(136,74962034901257475687391319),(137,37782916774043986778521632),(140,74961924229784845294100595),(141,185596095355723900170979260676282363464136550586253343),(143,1049437680969285774),(145,43222677115934042470211610),(146,710640149700285549333606301718),(147,539778430713542864487787716640),(148,284754017687192385712879280150),(149,74961887327304886010978391),(150,309514329630138465305336471574),(152,129208119910464),(153,614076294640216583453972627486),(154,284753715345052498620269723679),(155,5829873731719403937820),(156,47524647472957889377966116950988480543),(157,5111739213405217934749683587407904),(158,12455186037270833655833053444652705611044009319291066706559007),(159,129206509215889),(160,9150593972440189042721),(161,8302007725051442626717),(162,1950076232918024206),(163,306284372701349540659086563992056210128922),(164,2535588437305548024408092587778074),(165,15704752156),(167,9150625505885797408883),(172,1135036314217209970),(173,954876934013198478),(175,9664471073),(177,64470093344386203849759068954793607185),(179,864778000343957537),(180,864778000343892001),(183,1040432130981806222),(187,9298167906337228292129),(189,9187518980838338584729),(191,927841584635174935),(193,127008090218582),(194,26296202859673312393682958),(195,206724829847640),(196,8265006138415519318049),(197,1008911880117485601),(200,299616248522718419313334919194),(207,12618117929805699014681),(208,9150598470542459920441),(209,1040445321497026649),(211,58337127927033514234617998),(212,571990864525631769989467275296),(213,15705047104),(214,2332739577330310879208094925471775),(215,8671010151722273546352),(216,75264635128894884081279129),(217,56221802917644587175641203),(221,3911160132179417456680),(222,1008919579114856481),(223,2765606862913568532354580896496438263444406303),(224,296757131670325759187838689644500419346461),(225,138554237534383),(226,14905419600110310195234),(228,101716906524814),(229,1008903634921177121),(231,1135012671697158205),(232,41210753645750728026666270118184747039),(233,12081004712),(236,8671010108833265868823),(237,571983611118188938019704406047),(239,102816619053134),(241,11879653521),(242,9334894774494520754291),(243,986401031759044762),(244,41210753660613866737292768190006558751),(245,284745856294081232413839851546),(246,6490995069909336106780441988153376),(248,41873886874213373051508871978371203086),(249,111611168940177),(250,41210429097484695157603912787048472654),(251,127006882013353),(253,1670871199909281824),(254,76473302905780356982857842),(256,927847086959067169),(257,41210753645750728026360023694256111647),(258,1058472921126330575),(259,45941247428417633552424986),(260,8265069192108837699617),(263,11601353006101201503134279967886823547722038141069315061047313),(267,8671010161618616500338),(268,129205569708177),(269,129207784669403),(270,129758144454831),(271,968390482010407111),(272,1053942378966736919),(274,794823699591872109683300106262),(275,2332739577330310856690096788619295),(276,8670834505289492136102),(278,8265006138415385100321),(279,10671595665),(281,864777997390716961),(282,98967926169768),(283,515045623493168444301780860954),(284,15503646784),(285,18136064199188913963876374),(287,1135003324036374652),(288,5111711971772808855189187672096916),(289,9298167925029865488417),(290,972895730905170071),(291,12081045649),(292,16643981391),(293,1499200),(294,13825671192),(295,11476983951),(296,337598493987721561631038380414051476258848),(297,96768433111182),(300,2454456317570696583682623694700575),(302,579425759681460421805465935905),(304,102816284008621),(308,277328793864097631546246447120),(309,129208120172751),(311,127005875159182),(312,1040445326665113775),(314,127008023109815),(315,1040449725315604655),(319,76170591641860604422783037),(321,129207784661167),(324,284754017687187867269845041178),(325,10604134430),(326,11806461178465904492561),(327,1013423727491358865),(328,100617462112370),(329,102816485367922),(334,76171477279255118197964914),(336,16913359074),(337,1396198901304148006),(339,8265123215508995792923),(340,6863017558368784269427),(341,1058472919313989746),(343,1121523315238363340),(345,5111707020012651614580096152895518),(348,129207314538655),(354,93702598165047054264844328),(356,1135043459364593779),(358,16644915320),(359,1121499123901980838),(362,1058470170803470504),(364,1917007),(365,34155733486830477442940945),(375,12802558334100885135386),(377,37783396492986988307603485),(380,837769593967476787),(381,1116978477548183583),(383,114363102445713),(384,9150566931048664883227),(385,1067473522573025395),(386,34231515423619814515075923824446013471),(390,14315123814493904920648),(393,16926990841650492131721241),(396,1116995523670302840),(397,986399382491603098),(402,1135026966690013277),(403,19647221500728248306376718),(417,136354542354552),(423,299616248301339463385859964953),(427,940939013525403961419945697309),(428,9298276019114752237646),(436,1017933926738837618),(437,981886980864598043),(439,104576695600647841765367834),(447,1032479775902164654429017956383),(449,98967926202513),(450,52178486814857015110190098567072727066),(452,129205167063182),(454,1058472919918043250),(455,32040223946947669793529928),(456,9150643533478245032050),(458,156547503123621811077211596800599508926496),(463,27506087995559712257204246),(465,15436824666),(469,3579060206902842753046),(477,1058472920454709362),(479,139103053611165),(483,299616248522722925113529073690),(486,14942272545964605792262),(493,121510397894859),(494,1049459124130234482),(495,36574286156377732552253472),(496,963870386419859479),(498,8458388797232750554108603306311706),(499,9150449851753615007760),(502,1040449725315334286),(507,252569994259103259348777099270),(511,16913350780),(515,55616786528941771532173456),(516,15705309280),(518,13960339627),(520,10738720925),(521,106390084357094681826557981),(523,129206643695786),(529,29319845736435318991872026),(530,217903744039531901117022855190),(534,8681307118151712408278467210526746),(539,14564114486),(547,9150593953747551846433),(548,1058472368484507807),(549,123159127916625),(552,37222805897928568520630582733133504544),(553,1008911880251703329),(558,871575679870109442291643645984),(562,71284395073505132211378290059744043040),(564,423410252229882007121058643994),(565,12987016787981905813536),(566,842273747646120104),(568,981870488190722141),(576,120410819158130),(577,8043645209524696244251),(578,623991301299312499258460430386),(579,986405979695562867),(580,119860996235379),(581,6899906535768945041562),(587,106115086680118),(588,1589834447854518322),(589,106115557187752),(593,8671010164369073160306),(598,47152719195987748139262007),(600,73752592536779443454320793),(601,8523377664983972364403),(610,309521584070576445756839034909),(618,14942407690241203429452),(625,116562259992721),(629,1117019716348993711),(636,9187460451637516640371),(641,4178567596724356431968334237663263),(642,120408268603551),(644,1008925627905581208),(645,9150625516333238509775),(647,1277980),(654,1067469673812541582),(668,864778000343236641),(672,8670789469293285531807),(677,8523382166934332252302),(680,4612208486017445355549),(682,8265123215508592926751),(684,981886983817388059),(686,1058466322848104590),(687,16926990841650492131721238),(688,12550791327),(689,139098825392161),(693,1121501870935998497),(698,1058459725644292241),(703,8006819281975267950734),(707,194620672491619),(708,129204361674911),(709,129208120270962),(711,15436898419),(712,15705333875),(715,106393294486940749314883616),(722,63145956778113885530151118148204986424),(731,1040455773099507878),(732,1058472919918108847),(734,869297544165146785),(735,1121523315976298665),(736,8523413693780991352947),(738,13893066928),(739,37783174906860529969782809),(741,126035128862779262621941786),(742,37782326473739374294351901),(744,56826191963904516446953612),(745,15100510320),(746,284745856257174233466464870422),(757,1139539912234213546),(761,126456119107681),(763,123709689282674),(764,1058458625931321514),(765,11437526309087280939033),(766,138554371571884),(771,15704391759),(776,113262248452210),(780,1135036313881780394),(781,106390084321065885076029457),(782,864778000343646241),(783,12987052816778052313120),(784,517286689366230118061172669833153459150879),(787,304929226564932314730192919290513839546400),(789,96721149830542548432846878),(790,134705409581170),(791,309519769833269774274917711901),(792,124808731189362),(794,134155586650226),(795,134154512908402),(796,864793393506418749),(799,50478224155869445255217178),(803,102816485294234),(804,127008090284239),(805,106690950599804599530684447),(806,931043344219167655751412285492),(808,136905641074802),(809,136905640812658),(810,1139528917520367730),(811,136354878382177),(812,11584848044704326213661),(814,1135041810500321395),(815,7933036814230812278926),(818,123617129618052973334986786),(821,1040455223410811022),(828,1121524412870746278),(831,12765583798204147130397),(832,10884029392041627942946),(836,15772278982),(852,218255339962374),(853,14315123789751604543522),(854,94905288935630121780789279),(855,222653386473478),(856,93695994163116321169399833),(857,224852409729030),(858,15089887040847405711394),(859,3449143),(860,224307486441571),(861,3514655),(862,3547451),(865,16644882552),(867,1040449725382910154),(871,309514329630138468605683499040),(872,3514653),(873,3547421),(874,299607786041985620508739362830),(877,33853944816845430664527916),(878,3547423),(879,8301967166263631487121),(881,3187043),(882,539798076791228337436114542617),(884,15200680102428179562528),(885,3186983),(891,8265136754352538648718),(893,8043492068447883051041),(894,11812520078),(898,126034796857414182844719159),(900,3547447),(903,3383611),(904,3416379),(908,129757607059571),(912,963203790936997240536834424849),(914,3547457),(915,859166961513258265664530341919),(919,1837523629186318408),(920,309521584070549411513952895005),(924,2535600816705977789725482202652727),(926,1058442131310518414),(927,1445719259778662482),(928,3383631),(932,284755528881373903497283764246),(933,3514711),(936,240186967199484584104573526038),(937,86745039725303814443991066),(938,15052993577442018517068),(939,3514715),(941,11585118278274758623261),(946,37783101264017565484982304),(947,616567892599378012461369319538),(950,5030513005690957106148773049131034),(954,579393721486876025016562384936),(955,337592013149150625783680413238704514261018),(957,3579082724898160951313),(958,1917102),(959,940940819941210074808477777952),(960,3416435),(961,3449203),(964,14942425704640249831496),(965,15053106169082507141192),(969,2877845207782699163654),(970,8043645194137707954209),(971,12214460470),(973,129206173704365),(974,103367400765086945107173401),(977,3416445),(979,1010265462141132823407404638240),(984,113811266027679),(986,460560846853634004508767567904),(991,1040432130980929551),(1001,9150296712870456139806),(1003,702623118883299345),(1004,299610809352780439751368302624),(1008,8043753311868605218931),(1011,36574175444400187866800160),(1015,127008023109782),(1020,15503646875),(1025,7895909108658951888924),(1028,4543799551110257259754182165364767),(1032,3579082731498452017181),(1035,15436792015),(1040,8043708259925788049435),(1051,12617998493),(1056,287236849089221411937397956634),(1064,2332717292293651395036583345496090),(1065,29079742750146929419105613692732178458),(1068,13825916982),(1069,103916131229862),(1070,29319808829438023770046493),(1072,15704965174),(1074,96217939026070),(1075,129758144356527),(1076,15436529718),(1084,6863017558368448749683),(1089,11806461178467179749408),(1098,9150593984536695742522),(1103,8486340029205837258813),(1106,9003029041347177382002),(1115,126457663193152),(1118,8338914727845095194738),(1126,837770147146154099),(1127,7018337710537631101633530939990094),(1132,15705358542),(1138,8043744286519219970071),(1140,1666451723256750181),(1142,1917158),(1144,1117015867252408409),(1145,1121520564580032626),(1147,9298122867041077305433),(1178,1134973634403524720),(1182,1121511768487010418),(1185,1017928976990388338),(1191,1121520564311597170),(1192,36574175444400737622622240),(1193,1884366),(1195,9150404801458388541468),(1197,1884334),(1198,3383583),(1200,19647258430245742634549270),(1201,123616834470152191827386402),(1202,9150621011629736509529),(1203,11437373169657520209951),(1205,1117015863091658841),(1206,10551947470165694996502),(1208,1035927981598785678),(1210,19647110820264355939172366),(1211,3449209),(1212,8043645193034236928064),(1213,26599578134303431016497166),(1215,113810125045910),(1217,37783396492999085485949016),(1220,36574286124865180886564896),(1222,15436333086),(1223,8486484160886587252763),(1225,8523364149784963571871),(1227,571996609764109550677930729494),(1228,2892091),(1229,113260301795358),(1230,1035907085978312785),(1232,113811198918822),(1233,33853022344527157685223464),(1234,7121289988699447361689),(1236,309514329630138468605683433504),(1237,15436873824),(1238,3288653839),(1239,581894387828566615445524963443),(1240,113813010628679),(1242,990912328974811250),(1243,124807925784691),(1245,86441553801713007995387935),(1248,864776897878794299),(1250,15704997946),(1251,15436562490),(1252,1884267),(1253,15436611648),(1254,10551947470165694996494),(1255,309519467786282299260091490318),(1256,37783396492999085485940824),(1258,11806208971389213605905),(1259,1008911880251637793),(1260,1013423728900579470),(1263,11437526296992653131814),(1264,15235137650),(1267,129758144102575),(1270,2629947),(1271,309514328670813196232205615135),(1274,19647258394216945615552526),(1279,8043600154838469697559),(1280,932341340871843994),(1281,102815948218510),(1283,3514721),(1287,3121473),(1288,1135036313882042570),(1289,3383643),(1290,29319845736440270149648410),(1292,2580767),(1293,26296202859679909463449626),(1294,29319845686888028321480733),(1295,8486484176836486152307),(1296,1008893737302753358),(1298,3383607),(1300,2629943),(1301,19647073926779507122053142),(1303,26297162157928486757777430),(1304,16926990787607296603275286),(1305,3449175),(1307,26599578080260235488083990),(1308,3383639),(1312,842273747041992818),(1313,9150593984536427307062),(1315,12214255646),(1316,9150593972441799458873),(1317,113810192195738),(1318,123707272953910),(1322,13825720350),(1323,113262583488576),(1324,13825998912),(1325,15704719384),(1327,96218006151322),(1328,1139535512979595432),(1331,12617998514),(1332,29319845722916825407553568),(1334,96217939001494),(1338,6936818046562150465651),(1339,18136064257745605194104854),(1340,6936818044912748806259),(1341,3416411),(1342,968391028141899890),(1345,14020088505352482938909),(1347,15704768542),(1348,128657893761120),(1349,1040432130981970062),(1350,1040443126635159694),(1354,1134992872366907451),(1358,571992983282041853086264336499),(1359,116560246309013),(1361,9150593986729276547159),(1365,8265118739953760731278),(1366,37222805907830878543908830464879026208),(1367,869297544567799922),(1368,1135030266030686301),(1370,138554371612844),(1371,123159598211216),(1372,284755830743754298146871984154),(1373,3383667),(1374,3039553),(1376,1116998273120780461),(1377,37783211921949166198521888),(1378,7969808679346279465096),(1379,3039543),(1381,7084369466306188484638),(1383,1058473471284396146),(1387,9298275992726473170974),(1389,15705260122),(1390,1116976274834137143),(1393,15772434587),(1395,1058470167984726170),(1402,96218677321870),(1403,11585073225236054728730),(1405,1396207697464320022),(1406,12765561280206010277919),(1409,972895730905194646),(1412,1040449725315760270),(1413,13960339611),(1416,96768768606367),(1418,936862535503962271),(1419,11437373169657520111647),(1420,105565264421008),(1423,309519768837001462063827255318),(1427,87971601793169),(1430,119311374598343),(1436,1008923974476628057),(1439,11843354666614263267366),(1441,27808651527885493341773846),(1444,16926990841650492131688462),(1446,15033172047),(1448,29319698144468883111936022),(1449,27808651491856696322809878),(1450,32039412254177977467813894),(1451,134702725243050),(1452,29319698112917294823981078),(1453,29319698112917294823981070),(1455,106114617434269),(1457,12765709902292852490266),(1458,824246153520562329),(1459,1013413832088191132),(1460,1687659),(1461,41210611604508805926315721856813498400),(1462,87421443293329),(1463,1441947),(1465,103366643761295),(1466,1135030263950303325),(1468,113262180835386),(1472,9298167906338033598497),(1476,113813011087519),(1477,129205234262170),(1482,123617277192009961460531234),(1489,15839617250),(1492,10551929453568162258970),(1493,711654512695975969),(1494,14631419994),(1497,100617193595030),(1499,1121523315976364201),(1502,103370795438902506085302294),(1503,9298023808193931911324),(1504,940939013525403965817992208413),(1506,37783211921946417352228890),(1508,10738720918),(1512,9298023808194401697969),(1518,127000640020519),(1519,10551929453568162258958),(1520,1058460275534569670),(1521,96218408771726),(1525,69823731201489187250503822),(1532,1040432681274695830),(1534,11806461196059701379097),(1536,113808983597131),(1543,129207382007965),(1545,968388282986971311),(1548,113812742340767),(1550,1819510327235371014),(1556,29319845686869884500394006),(1563,138554371711148),(1566,104576326562183576145059869),(1568,1040455773166624934),(1569,37782916796570231252451357),(1576,7505115550092362133623752429551632),(1577,11806479192865622130720),(1578,11806479192865622065184),(1580,11806208971939439173661),(1584,130306826453197),(1585,1058470171944542378),(1588,111829918476942290041921591),(1589,129204025663563),(1591,1121530463204868153),(1603,1445686270402904102),(1613,837756402579406875),(1614,12987070831177165439005),(1615,26296202859679909463449614),(1621,9298140884736309698590),(1622,96768768688283),(1624,846779546095444138),(1626,123708951314577),(1634,102816753819818),(1639,1139539913509036205),(1640,102815948292238),(1642,1135026963334570077),(1643,1013397337601654926),(1645,106115355115578),(1648,106115086909494),(1655,128655746277440),(1668,1117015867252736089),(1669,37783212025555599678210098),(1671,8634085150470546735193),(1674,1058472916629209118),(1675,34760233285634986286137366),(1678,109412682432649),(1681,9298217472873043673230),(1682,1008892085954682913),(1687,27808651527870649867649046),(1692,1053967119656853683),(1693,309502843506551433487194472470),(1697,846818694760842776950768074774),(1700,8043618185727237677083),(1701,1058449279075877039),(1704,119310837670039),(1705,8043645194136902647841),(1708,124806650757288),(1714,111613048217770),(1725,129204428857489),(1726,1040432681274720431),(1729,1040437628540108969),(1731,1040418382992457758),(1733,11437499272096421175318),(1734,8375664084311025746090),(1735,1121521114201645228),(1738,136355146301553),(1739,7600923335263932358715),(1740,9150449851754554531870),(1751,1008911880117420065),(1755,1116998272918880313),(1756,9150512907648506642489),(1761,111829881506892948957519927),(1763,9298212975316300472413),(1766,8265069192108837552161),(1769,1008893188419747873),(1770,864774698855833633),(1775,9150512885652569923662),(1777,9150422813660022513722),(1778,1134992875521319005),(1779,8634085138376321482785),(1782,96718677800160054364004384),(1783,8043649714780571410522),(1788,1008911879848984609),(1796,113810192195741),(1797,15436341403),(1801,11585046203638290464813),(1802,9298140883638609731611),(1808,8633940996796946661425),(1809,8634040080387332194393),(1811,138554237378735),(1818,12987070831177367224352),(1819,284753715308100463677694885914),(1821,139103993290909),(1823,15034073184),(1825,12987016787981636984849),(1828,11812552846),(1830,11585253399457786454071),(1834,8006819269330750095513),(1836,1532075),(1837,309521584070576447957808676896),(1845,1058459723630903455),(1848,1116998272919207993),(1852,116561924391024),(1855,138553901154417),(1858,2398324455051618361358),(1859,1302671),(1864,8265123235304366096417),(1867,1917134),(1868,16913121404),(1870,1925291),(1871,15839617226),(1874,1008911880251736097),(1877,13825949754),(1878,1058470169864003759),(1879,8523382168583667310797),(1882,15503646896),(1883,15503646769),(1884,11806956639297712128032),(1886,16913318012),(1893,69823399137573463825432678),(1897,8670834501990755926182),(1900,1400667868462891030),(1901,11812552870),(1902,12765664862997775466522),(1903,13892837519),(1905,127005875323022),(1906,15503646887),(1908,11409866894),(1909,1695887),(1910,7084369463005371957271),(1911,127558852821175),(1912,129205166981262),(1915,12684992654),(1916,16644685944),(1917,11806974655895244832800),(1919,12987016787981905428497),(1920,12765583798203610259485),(1922,284755528844462396549617623062),(1923,9298167939323516395550),(1931,1058472918307430542),(1932,8670902060383414247575),(1936,113813212414094),(1937,12953460881),(1940,8486434619096563007647),(1942,10671497359),(1943,13892722831),(1944,864777999538323489),(1945,299616249518986732075724759071),(1946,129206509420719),(1947,1058472920455176367),(1948,916113412467674390415538610231),(1951,309512515282083774287235506198),(1952,117661637206171),(1954,13893189830),(1955,15772434639),(1956,129208053055695),(1959,126457730261174),(1965,96217939026073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc27b8285040d 0x14d45aa42078c92 0x2ec50980391dba 0x2584026871b0e3a) (w 0x99c19b832718b2 0x20e403787b70ff6 0xa1450d4039821a 0x4f4103800d0072)) (q (w 0xe608684210bfe 0x11dc03581471499 0x19ac4ec800d0752 0x43401c800f00be) (w 0x11c10181bf0216 0x362a01cc1e903a2 0x1c6c1028a2511ca 0x240c133837b15b6))) (q (q (w 0x2c7c027406f90f6 0x1f0402f866b11ca 0x21ec173800f00de 0x7a401c8897120e) (w 0x3b4a01cc04703a2 0x3c0f08a9d035e 0x181c19c884100da 0x251434b8947126a)) (q (w 0x228c1b589031e62 0x340a8891111ba 0x11e01c801902f2 0xe40a886031b99) (w 0xb742d2404f808e 0x35f439287910f42 0xce413e87871576 0xd6447182270c46)))) (q (q (q (w 0x238408c86970b0a 0x2de43018b69001e 0xe400c800d08ee 0x1be5d6804f008e) (w 0x1a5c1ac814911c5 0x345bc810d0c06 0x1bc0368bad0032 0x11e01c8047009e)) (q (w 0x17fc00785b91bcd 0x13e0bc891102a2 0xf8c3a5805f1779 0x362c28b8707001e) (w 0x1b452480bf0e4e 0x275c0788477009e 0x5440c481411d22 0xe400c8179001a))) (q (q (w 0x53c023404f808e 0x1ee436f87da80df 0x362c5638c508177 0x64006803f0d2e) (w 0x50a01fc06d050a 0x8dc21e84d1076a 0x3c01f845f00be 0x2fc09b80bb021a)) (q (w 0x54423b806f00da 0x5ac0ba800d02ca 0x108401c801902e2 0x1f8a01fc04f008e) (w 0xfc3ca8d530dbe 0x5940b88047009e 0x48a01cc1510072 0xfe32480f309a2))))) (q (q (q (q (w 0xfc072844117c1 0x96400686490772 0xd3c3ee85ff1172 0x22bc458824b10e6) (w 0xfe52b888f0906 0x286c36b86670e09 0x11e00681351376 0xa142ff88b9040a)) (q (w 0x295c01f823910e6 0xfe4478483115e 0x22e2027c0390471 0x29c2ff80771af6) (w 0x14b421d815b0486 0x114c4eb88b100be 0x19943b8406f8a4e 0x89c384858712ce))) (q (q (w 0x21042ff8787067a 0x1a5c460863d1e72 0x3b7400783e300de 0x1b414287271e66) (w 0x11dc52b8421009e 0xfc00c800d0a72 0x120c44788bf1176 0xe441e88b3115e)) (q (w 0x13aa01cc5a302a2 0x128a01fc00f013a 0x17451888f103aa 0x36dc74b81d9042e) (w 0x228c488803f110e 0xe41b589451206 0x3a027c039010a 0x180c027406f8722)))) (q (q (q (w 0x131c0ea82aa80ef 0x7641dd89431462 0x1f9c0068e97013a 0x238446988771b72) (w 0xfc0a880771042 0x5ba027c039009e 0x2140274077815e 0x142c324404f8072)) (q (w 0x19403b8a36810b 0x9c400688f10752 0x1de007836b04ee 0x2bc13883a9146d) (w 0x4444a882dd17f2 0x9dc2ff800d121e 0x27140868d95001e 0x13c01c807700de))) (q (q (w 0x1dc01989c480ef 0x1a5c1ff40a78072 0x1dc01980a703b6 0x1bc56d40778072) (w 0x32203bc0770072 0x29e02f83ed01e6 0x1d5205dc2511145 0x3d1c02740f38d6a)) (q (w 0xf9a085c0390b16 0x2d64092845500be 0x2542091c10d12da 0x271209bc87d1486) (w 0x2bc3f7413d8216 0x251432484d100ba 0x1dda0a0c8871222 0x36dc0a0800d11e2)))))) (q (q (q (q (q (w 0x1dc02780391222 0x21820a0c13d021a 0x2544544414385ce 0x51e32484d10286) (w 0x4dc0a4c7e71511 0x36540a3800d0286 0x42c03b804f0282 0x1db419c85d2826f)) (q (w 0x3c032866b001a 0x4f40868077009e 0x29c7104141826e 0x12c4ba800f0bfe) (w 0x4340a8866b0286 0x3cfc34b8940828f 0x50c43080bf0bfe 0x5046ca8147001a))) (q (q (w 0x13c085813d026e 0x1f9c006410b80ee 0x162c47c8085026f 0x2b6c48389030066) (w 0x13c03b810b10f6 0x1de52c804f8072 0x172085c04f0471 0x3426c800f0246)) (q (w 0x162c0ec88b1010a 0x223c45780390066 0x21cc03b88bb117e 0x22ec677804f0216) (w 0x13ac007404f809e 0x32c42d85d080bb 0x5bc1c1802f0076 0xee0f082571516)))) (q (q (q (w 0xe40a880330411 0x13c0bc8e97009e 0x3c02f803a80ef 0xee00c816513ae) (w 0xe4085c58b1e8d 0x17fc6f3412380ee 0x4f60bc81511222 0x1fb403a805f0bed)) (q (w 0x54430e81651e62 0x17c03a414182e2 0x17fc2fb825d0fd6 0x1dc091813d0282) (w 0x13c30e816502e2 0x22c203ac03902a2 0x1d401c8033006a 0x1d445d8cef009e))) (q (q (w 0xe60f088cc8067 0x13e221853b0ae1 0x14422283ad0861 0x161c3b786af0f12) (w 0x148c23783e30c52 0x1d62e485270a42 0x125411584450db5 0x29a434281130ae2)) (q (w 0x281c18e804f00ea 0x1c3c3a08abb0f46 0x1c7439181010212 0x172462a81eb0e36) (w 0x326a03ac339050a 0xcc03bc1511c76 0x4f671d89c08247 0x54c4ae871b06f2))))) (q (q (q (q (w 0x3c0f088cd015e 0x3adc0198eab0246 0x4f41e341238c06 0x924019888700ee) (w 0x1de75581230c06 0x238426c81f50019 0xaa443c82288247 0x784091895105ba)) (q (w 0x2002091c8e111ba 0xa1438786591c76 0x11bc08b8520827b 0xb1438187810c52) (w 0x153c37186eb0b0e 0x9941998d970d56 0x1c6c1bd888304be 0x21dc6dc8285027a))) (q (q (w 0x20fc470800f0246 0x168c03b88dd11aa 0x1a8475580330b92 0x46608c800e80ef) (w 0x1d4203bc0771c7d 0x1dc037412389b2 0x5fc0918248827b 0xcc09e88bd001a)) (q (w 0x48e5a680770b16 0xb4c5678ae307b9 0x5062c583bb06d2 0x4f443b88bd026d) (w 0x48c47088d311ba 0x1de01980770b16 0x1da052c0bf0149 0x8c52c80330046)))) (q (q (q (w 0x1efc5e240778066 0x180c16481f1128e 0x143c0818151001e 0x3ae450786848247) (w 0x73c091835911c6 0xcc29385450a86 0x48c3fc85228247 0xcc03b85c91d56)) (q (w 0x2162091c03307f6 0x143c0e78103078e 0x4de01985450a86 0x73c08183c70f2d) (w 0x4f60198c0f0a1e 0x1e8c1ef860d0d05 0xd64471871d0672 0x4f446e887703da))) (q (q (w 0x1dc75581370d2e 0xa72091c1231df2 0x162c29f8a1107b6 0x50434b821b026f) (w 0x48c2c5803300ee 0x5062408216827b 0x73c3018c9b0ed9 0x1a5c09b8c0f02a2)) (q (w 0x4f42c588bd001a 0x4de03b80330246 0x28e458b8083097d 0x36e40f6871b144a) (w 0xa74237813710ee 0x340bf81410d2e 0x48c2c5813d117a 0xcc011803300ee))))))) (q (q (q (q (q (q (w 0x1de019802314b2 0x5446e681791699 0x20e019802300ee 0x303a091c283001d) (w 0x1dc0b5850f0a8a 0x8c52c80830066 0x164408c40778066 0x1cbc27087a68107)) (q (w 0x52027c04f0c3e 0x289404b86af183a 0x25e14283790e36 0x1a1c20285e901e5) (w 0x3ce3d587690ae2 0x3a5a01dc03b1d49 0xce019802300ee 0x152a01cc039001d))) (q (q (w 0xb9c6ca413780be 0x40c0a5413d9b6e 0x40e0e78961138a 0x1aec0a0c25b0859) (w 0x6ea0a1c9cd12ea 0x1c3c4ef832303ae 0xcc4e34147944a 0x4341738142829f)) (q (w 0x9520adc2850287 0xdec12d89ad08d2 0x56c02581470e36 0x256c2e489211266) (w 0xb9c1e383350666 0x51e14283a3021a 0x56e512870f0709 0x258c2b8852b0e5d)))) (q (q (q (w 0x1c6c3ae837b0c2e 0x13940a1804b02b6 0x254448c884509c2 0xf1c19981470c02) (w 0x17cc434828505ce 0x26ac1d1810d12b6 0x50e019814f0d86 0x254a0a3c26705b5)) (q (w 0xcc0a1815b8046 0x1ab20a1c03311da 0x1c3c50987a30c42 0x5ae19c871b0e3a) (w 0x50c01986971d79 0x254c33e8e268287 0x50c0b7c8ed12b6 0xcc4e541438066))) (q (q (w 0x19320a1c14302e3 0x17cc4d541758f1a 0x180444f417f8d2e 0x17ac10f41af9382) (w 0x9f4105801b0caa 0x55418f83210096 0x1c6c057895d0e1e 0x5d20dfc37712c2)) (q (w 0x211449989630c2a 0xecc73c41759232 0x74621d843d07d6 0x1f2c27289d51345) (w 0x138c2b985290a56 0x1940e884410b2e 0x1d741bd81750c02 0x1b644ae89770e36))))) (q (q (q (q (w 0xb9c476895b12a6 0xdec13e814082eb 0x1aec0ba871b0caa 0x506173895b12ba) (w 0xecc0fe83bf0d25 0x2bc025801b12e2 0xdc0a0815302aa 0xcc41998335035e)) (q (w 0x27244ad8953037e 0x21a4173810d11da 0x4ac3f3807c8037 0x5444d5801b001a) (w 0xcc43481430d86 0xe8c34b814f021a 0x3af401986c302fe 0x404112401b8066))) (q (q (w 0x6c019815a806f 0x39458180de8037 0x6c019816e80fb 0xde01b89608037) (w 0x2d4a095c04b0ab9 0x4b6296812d1802 0x254a00dc01b02e1 0x6c00c8033102e)) (q (w 0x145463586868037 0x50e34a801a8283 0x53e171826506f5 0x54e08082410ab1) (w 0x5be0258f17001d 0x5c65718a110a45 0x2edc4a783fb05a9 0x45c0f341758b16)))) (q (q (q (w 0x5fe1838878822f 0x3b20d7c5ff108d 0x3da076c1ef0372 0x3de26584cd08fa) (w 0x362c08480ed0595 0x27343ed40ed850a 0xfb427e804b13fe 0x2fc059800d0c92)) (q (w 0x13bc76541b9815e 0x23e20dfc5a30c92 0x100c1fb41d18d3e 0x15bc23983c30022) (w 0x25ec0c384bd0ae6 0x61e01084968023 0x420ebc02110b1 0x28cc3ae801503de))) (q (q (w 0x1b644ae89770d6e 0xa1405f8bdf1692 0x1c1c5038e428023 0x3b608480ed0f26) (w 0x240058ed90595 0x1a641ac86688013 0x2d6436c861312ee 0x20fc46e80ed1752)) (q (w 0x4400481510a06 0x3be405f82850b46 0x136477c400b8046 0x3401181d70016) (w 0x2fc21285728017 0x224c43888950c96 0x8c01085670016 0x1a7c71f400b801a)))))) (q (q (q (q (q (w 0x2e011800b03b3 0x78674b809d0245 0x260c2878527181d 0x3a5c46e88e3098a) (w 0x8c77c81e10d32 0x13c2c3849883cf 0x251c359804f8ee2 0x79c30188491242)) (q (w 0x2da42d180b9017a 0x216414286990592 0x8c77c81e10042 0xcf470986828173) (w 0x1b5c33287110f46 0x2d6205ec1571692 0x2f402884290142 0x21244908947009e))) (q (q (w 0x3be405c81e70c06 0x1a641648b690b46 0x7840108859050a 0xe6c08b404f8046) (w 0x22428780dd01ee 0x235441f88e300a3 0x2164142869902a2 0x251a05cc4d10042)) (q (w 0x180c424892100a2 0xa1402784d10172 0x5440f0800b0d32 0x3aac010802310b2) (w 0x2e01181d90046 0x21ec2e4809919c1 0x20e444588611486 0x2512027c5670042)))) (q (q (q (w 0x2ea2028c90304b2 0x24421812501da 0x108400881350096 0x46a004c285017e) (w 0x17fc0048aa309b2 0x84006804f00a2 0x1642004c4210ace 0x241dc80910d12)) (q (w 0x22a2004c00b0b46 0x228c008c69913a2 0x24453889700ae 0x3ba004c5670016) (w 0x284c14e8b630742 0x38d450a875d08de 0x352434c888d0a5a 0x844308a4310f6))) (q (q (w 0x26ea027c5670016 0x2b6c1ff811101f2 0x3c34c838d0ace 0x24005800d009e) (w 0x29c0328aaa809f 0x19241dc808513c2 0x159c0a88021009e 0x42c4e2404f8012)) (q (w 0x238a004c009009e 0xc9421188dd1306 0x2eb40868ef90d32 0x9a027c00b0012) (w 0x374256402789b2 0x238c040846f0996 0x1a64192842311c2 0x13c2688027001a))))) (q (q (q (q (w 0x75c0a8810d050a 0x3aac0058009175a 0x2740e140278012 0x9c34c800f1d2e) (w 0xa1402340098012 0x2714166810d0122 0x10a013cadb0b22 0x164c2c384010926)) (q (w 0x89c1cf8b43078a 0x43423b813500d6 0xa1421080bf03a2 0x10c79b800c8087) (w 0x9c2e4800f0b46 0x336c0058009030e 0xe34204400b8012 0x1a7c004800b001e))) (q (q (w 0x2c00481d88017 0x1da44ff81448013 0x2e5ad8573021a 0x52004c69d0011) (w 0x14dc2e640158e12 0x145c2e78d16804f 0x11dc00b81110e4e 0x2b6c20482cd021a)) (q (w 0xa1400c800d017e 0x2692021c02100da 0x95c0ee81d31bde 0x1bec139805f0e7a) (w 0x11e0b288f900b6 0x82c2ec83e31c6d 0x15d439e82550bfa 0x64006827300be)))) (q (q (q (w 0x13e34c802100da 0x1e1426a874b1a85 0x5dc7998f390a66 0x1a64027844702be) (w 0x164c08680bf02a2 0x10c2e48477044e 0xa1400c800d0842 0x161c3b7802100da)) (q (w 0x5440238477044e 0x108400c800d0b46 0x1724010806d050a 0x12b45c0404f8086) (w 0x13c2aa82fb0d32 0x13e010806d02a2 0x15c45180111131 0x1552008c8a7112e))) (q (q (w 0x16140d68151008e 0xa14021804f0b92 0x1b400c800d0022 0x3c21080210012) (w 0x4634f869d0046 0x38fc74b821900b5 0x1a7c00780110012 0x5e00b890e8023)) (q (w 0x9cc3f681a704a9 0x16c2ff814b00be 0x102400b816d02e6 0x24007869902b2) (w 0x86400740118022 0x4471f8e9700b6 0x14a004c69f0012 0x1b043c5846b1dfe)))))))) (q (q (q (q (q (q (q (w 0x23b2008c6a90d66 0x1a6471340438012 0x3c021800912a6 0x394122807c8013) (w 0x3ca2021c0df0766 0xbe0078a01005e 0x1ee4454861b1145 0x10544da4047912e)) (q (w 0x20aa027ceaf07d2 0x180426884d90306 0x20bc41a8f071306 0x1a7434c828b1066) (w 0x1460118009104e 0x172a029c3b91831 0x256a02bc75f067e 0x17e010805b8892))) (q (q (w 0x70c2c489b71e69 0x1160078045042e 0x1a64028802100be 0x23c40578b5080cb) (w 0x5841d48441001a 0x18460c8b0b00a6 0x1df447685ff14be 0x1a7403284090002)) (q (w 0x2b8c573405180a2 0x1860048a5480a7 0x3a032c2b9001d 0xfec243406b8a0a) (w 0x34ec11f407d823a 0x2bc0ea850f0202 0x2f242c48b5f14be 0x29547558285001e)))) (q (q (q (w 0x20600480510d32 0x20404cc0511d2d 0x204028899a8103 0x27402940a78012) (w 0x26404080a700a2 0x1460048021148e 0x12b44c181a50fa5 0x20d4655869d1066)) (q (w 0x20bc01188250d32 0x144004881b104e 0x229c29e89828103 0x1ac204cc8a31152) (w 0x27648387e305d6 0x259204ccde30131 0x24e2053c4d10c92 0x1da435e83a31782))) (q (q (w 0x1d7c3d1875d1426 0x2e45f586488173 0x180428780a708ba 0x2745098c3c814f) (w 0x119422e87070eba 0x19c053800d1a12 0x143c04c8cd5001e 0x251c1798902813b)) (q (w 0x143c04c809d128a 0x27627c81be8133 0x1ee422a8aad001a 0x2e42b840a7938e) (w 0x2e666a899d1016 0x136c47b862f0fc5 0xe5205eccd51006 0x6ea06ec8050fee))))) (q (q (q (q (w 0x362c165864503de 0x2dc18e86850bda 0x24243f1833f1506 0x23a406e8c3d050a) (w 0x1c543c287a91426 0x1174232875d0e0e 0x2e404e800d017a 0x3c03380a7050a)) (q (w 0x29e66a84210c02 0x2a0c20584e7071d 0x1e840978f01193a 0x1c3c3688757140e) (w 0x41c3ad84750e2a 0x251c481833f0b9a 0x248417c87ed101e 0x335404c80a71146))) (q (q (w 0x108401080230d32 0x64c0ce81990b92 0x27204cc0510102 0x11dc4d5800d1442) (w 0x2ac417985cd122a 0x8c47c8699122e 0x26444c8807050a 0x108402880810326)) (q (w 0x29e58a800e8133 0x25ac04884510019 0x274313800c8173 0x17fc03380230172) (w 0x842c8877d1392 0x64c0cc80990002 0x26420480510102 0x25aa030c06100cf)))) (q (q (q (w 0x1fca040cddf0c06 0x3be44c484c505d6 0x1a74164850f0102 0x64c0cc86991d56) (w 0x144030819d0896 0x1860338e3f00ce 0x16c033c58b0541 0x18400480210516)) (q (w 0x15c2b740998d32 0x25ac0a583ff020e 0x64c34c8cd515b6 0xa2c4e280230332) (w 0x14400485ff1d2e 0x1a7404c800100c2 0x2422028c0990812 0x1faa02bc7f30f3a))) (q (q (w 0x3a030c93f033e 0x9b400740998426 0x2f6108800e8173 0x3a06ec589001d) (w 0x15d400740df95ea 0x3b6609800e81cb 0x3a077ccb1001d 0x2c4400740f9995a)) (q (w 0x45e4f3800e8223 0x3a08dc261001d 0x16f400741259b1a 0x516713800e825f) (w 0x3a0a8ca6d001d 0x3ab400741598b7e 0x5de667800e82e7 0x3a0c1cd4b001d)))))) (q (q (q (q (q (w 0x395400741879e32 0x6664d0800e8327 0x3a0cece6b001d 0x219c007419f9da6) (w 0x69e2b0800e834b 0x3a05ac0b5001d 0xc6400741bb935e 0x26e04d800e8387)) (q (w 0x3a058c0b1001d 0x47c00741d19eb6 0x75e429800e823f 0x3a09dc13b001d) (w 0x2f8c00741d990ca 0x7864c9800e83bb 0x3a0f3c27f001d 0x184400741b38366))) (q (q (w 0x5ee0bd800e83d3 0x3a0f6cd83001d 0x5fc00741ef843a 0x7c6546800e82ff) (w 0x32007c137001d 0x244c641378032 0x7f656b8c6883eb 0x236202fc05f03e9)) (q (w 0x1440b28021005e 0x16da017c05f03ea 0x260c6c3405f9ab2 0x29540118f070bfe) (w 0x20bc419883509b2 0x14409b8009104e 0x7d634c869d005e 0x59401080450001)))) (q (q (q (w 0x1a640fa802f00a2 0x57c79181108003 0xbe0fa805102ca 0x600085c90812) (w 0x1162c28dc30b15 0x6000802f1c7d 0x40108009148d 0x2f742fd40018d3e)) (q (w 0xbe0ea8a768013 0x2b6c1d48477145d 0x2632028c0af03aa 0x272a088c0010036) (w 0x63c704415f8002 0x2bc080897e831f 0x80e161805a83eb 0x65c03542078222))) (q (q (w 0x10e53e80428413 0x2a542ea81f5078d 0x1aa0fac2e7102a 0x4ac4c7420d8336) (w 0x4ae50d8c9f0202 0xc6a108c695040d 0xecc1d1810107ea 0x1c3c26686ad15ee)) (q (w 0x1fa438d80af09fa 0x171c6298b1f001a 0x121449c812b0672 0x272c1428211040e) (w 0x4ae4c689530002 0x27bc003820b18c5 0x4ac30089470672 0xa142c782110b92))))) (q (q (q (q (w 0x44e589ab138e 0x7aa095c98d12a6 0x263c29682138eca 0x272c19c86010746) (w 0x8c0348e7f0002 0x272c4a9898d0256 0x271c10880011356 0x44c30789a880d3)) (q (w 0x24e419c852d0eca 0x39344bf412b8c02 0x2c7c38d80af0e1e 0x1a210ac33918a6) (w 0x2632034c2c300b6 0x44d589cb02f2 0x8bc3dc406980d2 0x2264447822d031a))) (q (q (w 0x80c034418d8002 0x81a034c2070d36 0x197c02142198d36 0x15c4057800d0882) (w 0x1d7c3f6812d1752 0xdfc372804b0dae 0x4ac296810d139e 0x3af419c815b0746)) (q (w 0x57c4d589530516 0x8640348211138e 0x1fb417280548087 0x80c02140559672) (w 0x1a60b2806a8087 0x272c0bc805b1319 0x10c16180011356 0xc4a021c2070d36)))) (q (q (q (w 0x36c457405b85ca 0x2864356406b9162 0x2fc03540db9376 0x2dc001406b903a) (w 0x15c3f9874d05ca 0x205470a88508007 0x11dc001818f039e 0x446089171212)) (q (w 0x136c3a44003850a 0x1ffc0c787dd1dda 0xe00188a880af 0x4ae17280b7163d) (w 0x4b61bb8a2912cd 0x2ee00080bb111d 0x20cc41384d90265 0x3bb40458f048267))) (q (q (w 0x25e40c78e710fba 0x22c445784d9072a 0x1084161883d117e 0x49c483408b9dbe) (w 0x63c06681d8824f 0x23e20afc2c302b7 0x185c0f54127824e 0x204c1808b6b066e)) (q (w 0x11dc00081a311e2 0x204a0d1c00d024e 0x68c3da885d0fce 0x49e006812708ee) (w 0x245440382a70321 0x22c0af8127824e 0x168c2e4800d0266 0x10c03b80bb0046))))))) (q (q (q (q (q (q (w 0x10c13580010586 0x2ee03b8a548117 0x38fa0afc0010086 0xcd434040818102) (w 0x1c241468bfd058a 0x21243e587ed0e4a 0x25442cc86410ed2 0x20477c89890ae6)) (q (w 0x8bc22581d11ce2 0x38fc14285a30586 0x68e08383c68323 0x64477c850f066e) (w 0x57c0328a59175a 0x10c000808b1d56 0x81400080ba8117 0x65420840bb8086))) (q (q (w 0x3be41798e9882bf 0x3aac0af850f175a 0x81405d80650d2e 0x37b205dc08b0086) (w 0x1a5c41a81fd157a 0x20cc0068023104a 0x1dc40d881d14aa 0x2ec04580010086)) (q (w 0x7660ca8e088323 0x22a2101c6970115 0x1ff401182030382 0x6440458eab03b2) (w 0x706000888f114e 0x137c45780050251 0x1f7477687ff0046 0x66c0ca81a11156)))) (q (q (q (w 0x22fc45d80a30c06 0x1f7a002c2c3001a 0x2bc05b815d0336 0x20041e385d50202) (w 0x7d205bc2e71b2e 0x8541a182150d2e 0x27040d1880e8253 0x3be45d680b70c06)) (q (w 0x253205bc15f0252 0x63c34b8957004e 0xb9c4838ef908ee 0x1403e80b715ba) (w 0x40c881c1050a 0xb0c05d800d0116 0xc744f68374800b 0x3ba437e820b04b6))) (q (q (w 0x1401a882680fb 0xd6000804300ee 0xce439c878300e1 0x1a5c419883503fa) (w 0x2b2c09b8023104a 0x295440e82c31066 0x10c03b881b006a 0x37201ac0050002)) (q (w 0x292c0188e9d0376 0x1c400081bc80e3 0x22e0028165006a 0x59401a80711d55) (w 0x5f412640b7800a 0x594038850f041a 0x3a642a8850e8177 0x2eb423b86970592))))) (q (q (q (q (w 0x2dc05184110176 0x401a80710116 0x16002813702ca 0x28742b8899901e9) (w 0x5440cb80cc806b 0x1504571805304f6 0x5dc05880d903a6 0x2044cb40538b16)) (q (w 0x39c4057858b010a 0x345410b84c70186 0xeec161800100ee 0x21477c8043000a) (w 0x1dc68a869700a6 0xb0c021858b0002 0x140218067000a 0x2b040fc81d2800b))) (q (q (w 0x38fa029c0fd158a 0x1402184fd0c92 0x22c4078805b0fca 0x16e44c82850002) (w 0x2e8a033c6950009 0x5c2038c0670bfa 0x1c6033807107de 0x1de03385fd03dd)) (q (w 0x296414283391571 0x148c0808e991d56 0x318420c8eaf08de 0x40f78303156a) (w 0x1c42c280670086 0xde2038c07707de 0x113430b872f172a 0xe542b884d709a6)))) (q (q (q (w 0x62203bc52d029e 0x1c943ae8077012a 0x11dc28887591426 0x226445488970a5a) (w 0x20ec44d888f1146 0x10c2d185c90002 0x1ac460407780ce 0x20d40d6890880d7)) (q (w 0x11e43b280968103 0x1e1c0828629011a 0xb7c171874d0ed2 0x210c472812d01f6) (w 0x3448188fb104a 0x21619c82850586 0x114417876503f5 0x172404280db0a5a))) (q (q (w 0x1614142800d0b46 0x36c47c40458672 0x1ac0408045104e 0x1614142800d0b92) (w 0x12fc02589b0808b 0x1d7436e8a3917be 0xe3c22685710ed2 0x622045c421017e)) (q (w 0x17f40d24097831a 0x43410940a380ce 0x29541928305000e 0x2eb471f8e9914b2) (w 0x19c75585c90002 0x30c515824c800f 0x5440ea825b015e 0x2e8c38c80dd022e)))))) (q (q (q (q (q (w 0x9340e8850e8163 0x11dc05bc12b004e 0x2eb414280b1001a 0x3aac0038e9914b2) (w 0x19c2fe80710002 0x25452a40b18146 0x2c471f8a5902f2 0xf32051c0010146)) (q (w 0x6e46148157009a 0xd140c781c51036 0x1b743ed8379039e 0xb7c17282e30e4a) (w 0x11540a382670ed2 0x225c3dc852d008e 0x223c45188991152 0xb0c000883b1136))) (q (q (w 0x209a023c0050086 0x2a058c0010566 0x134427e804b0882 0x192404e86c700b6) (w 0x2e00280430586 0x210c04281050d71 0x240c47d890911f2 0x83c3e8405b801a)) (q (w 0x36c427892d128e 0x5640e9829f00b6 0x2c006804500d6 0x168c2e480010162) (w 0x108400286610086 0x394023828507d6 0x11603380710146 0x73c55882890039)))) (q (q (q (w 0x14240c9818f0202 0x7fc32e867b09a2 0x1bf412d827b1632 0x176410585a90b5e) (w 0x2e240728001082e 0x3b7c28e809d014e 0x27400683eb0742 0x1402380451dbe)) (q (w 0x28c072807100ce 0x63c6d740458086 0x39402289d71bf2 0x321a022c0a30002) (w 0xb9403e837703aa 0x1260248f2d049a 0x1d9435e892101e9 0x15c436789a90ed2))) (q (q (w 0xc9419c80490896 0x4ec5d68e3f1d32 0x2dc74c4049850a 0x3452c8bad08ee) (w 0x3aac00382850092 0x19c02185c90002 0x1260008a58800f 0x12471f817914a9)) (q (w 0x114003807d837a 0x2c2022c0710002 0x3941f5800b8016 0x1402182af0276) (w 0x4447802300ce 0x11dc013805680e3 0x14b4038800d00d6 0x22c446088af050a))))) (q (q (q (q (w 0x19c1618001111e 0xf8c04540578046 0xe5403b84d709a6 0xabc40d800d08ee) (w 0x14b405c80e50f62 0x22644548897008e 0x172441d889b1146 0x19c00280430b46)) (q (w 0x8c02280990842 0x3cbc21a800a808f 0x2741578be11dbe 0x19c00280430772) (w 0xc32005c0470046 0x2fc3718d2f09ae 0x11dc2c3810d026a 0x24b44848081106a))) (q (q (w 0xb7c02d406b850a 0x3414280db025a 0x4fc159405b8672 0x1142d1806b00b6) (w 0x11c2e48057001a 0x19c011800b0842 0x209a035c0010086 0x1724035891700b6)) (q (w 0x8c03380430b46 0x16e005804700ae 0x40451282a312fd 0x75462a81eb0e36) (w 0x1ec4774833904b6 0x3402d8edf0006 0x15c02382850016 0x11403380990046)))) (q (q (q (w 0x2c7c2d58c6e8007 0x342c05780e90c76 0x1e6c2fc85e501ee 0x48c1fd81ef0b0a) (w 0x29542e3824d09fa 0xce4142809900ca 0xc7558e9914b2 0x10c0028067008a)) (q (w 0x2343bf400b8002 0x4143a687690f56 0x180c46a883f01f6 0xce409682df017e) (w 0x1e243bd4047850a 0x1d40e283ab04d2 0x11c424892111ba 0x2fc09682df05c6))) (q (q (w 0x11e19c82850b92 0x143c2f2844b1885 0x29540e881ef0412 0x4ac111824d008e) (w 0x38fc74c800b001a 0xc2d18eab14b2 0x40218067008a 0x122001c003000e)) (q (w 0x1a452a40078046 0xc0038e3f02f2 0x75400a40078046 0x3cbc57e82530eb2) (w 0x11dc4eb81cb103a 0x2304457819d0a5a 0x19c000888f1162 0x1c001813702ca))))))))) (q (q (q (q (q (q (q (q (w 0x25a005c0450132 0x3cbc72440158002 0x2644eb81cb008f 0xbc1294049812a) (w 0x209c79780bf01e2 0x4dc00089d70396 0x201c20880150132 0x23e419c8477004e)) (q (w 0x541428049122e 0x11403380010016 0x1c001813702ca 0xc000807c800f) (w 0xe002869b000e 0x142c586950541 0x6a001c0030086 0x6c56b40058d36))) (q (q (w 0xce431540078002 0xc476400b906a 0xc00081aa802b 0x8c0ad8126804f) (w 0x40198a87138a 0xc74b85910122 0x9c34b82c3002a 0x2a1c7428a5a805f)) (q (w 0x17040df804b1dbe 0xce2c88e9701d6 0x18e433f810705dd 0xc4e280010296) (w 0xbe34a802e8087 0x1160008143150d 0x77401180511831 0x11476f8a4b02c2)))) (q (q (q (w 0x4dc74b89c5050a 0xbe001802f02ca 0x2b6a022c0010009 0x3406d80498046) (w 0x54543801b0066 0xa1401783ff1d2e 0x400181ab138a 0xd4307811280a3)) (q (w 0x63c0a5853d0eca 0x17fc48e890f0fd6 0x3a5c10a82e50672 0x2b6c23b8042806b) (w 0x24443f68023031e 0xcc00682e5006a 0xffc0288215027a 0x40d5802f1d2e))) (q (q (w 0xc00a89c5050a 0x85409e869b0586 0xffc4e281ab00a2 0xc16180011d2e) (w 0x63c1194033805e 0x17fc4888d251baa 0xd60d58e97002e 0x401a8005150d)) (q (w 0x40431f81dc800b 0x1476f8a4b02c2 0x27140d58339050a 0xcc0b28e9707fe) (w 0xbe0018001005e 0xaba019c0031389 0x3b7c021c3b91e42 0x2bc57d81dc80a3))))) (q (q (q (q (w 0x3494208882e80af 0xb9c0d4890e80b7 0x9c74b82cd0bfe 0x15fa032c0150006) (w 0x7840768c1900f6 0x19e76f83b90c92 0x56c31c84710fb1 0x3a5c0118067001a)) (q (w 0x244445d80030586 0x400d882f128a 0x5a032c01500ca 0x5e00180650bfe) (w 0x59400b805b1175 0x5e000801b00ca 0x5a02dc4fd0c91 0x120425840658d2a))) (q (q (w 0x3c32885490a02 0xc03283fe801f 0x2cc79f8ada80cf 0x1fac027882d05ca) (w 0x3a5c02d82af00a2 0x2f7c0268010809f 0x3c4ae8a070f92 0x40c38d87230212)) (q (w 0xce40008c5312c2 0x247403281af1d2e 0x17fc027800d017e 0x5c013801500ce) (w 0x46001802f0066 0x143c31b827d0111 0x152c00786510902 0x2845d4400f9e5e)))) (q (q (q (w 0x1c6c026878b12ba 0x1f2462a89f50226 0xb8c3ba800f1c42 0x426b84d30022) (w 0x24740d78e970672 0x17fc027800d017e 0x5c013801500ce 0x136001802f0066)) (q (w 0xde19c803718a5 0x27d40b180d10e41 0xce40078e210f92 0xb7c008400f923a) (w 0x400784d7009a 0x3405f81af1d2e 0x5403385ff009e 0xbc0198017004e))) (q (q (w 0x1d94374400f8006 0x409c8dc712ba 0x17fc19c80030586 0x1fac17280368023) (w 0x2fc008800f1a1e 0x17fc027800d00ca 0x5c013801500ce 0x3e001802f0066)) (q (w 0x1d94089860f1439 0x52a008c3390a7a 0x3c6c3801102b6 0xbc16185ff009e) (w 0x5401380170066 0x3e0018e9700ce 0x1d4a008c0231d2d 0x2b6c1b589bb0a5a)))))) (q (q (q (q (q (w 0x5c02d800d0022 0xcc0338339002a 0x3c49d8e97004e 0x8c37240118006) (w 0x19c01380110fda 0x4600780031d2e 0xb8c06a86d301e5 0x15c46298c5505be)) (q (w 0x75c2e5808f0e3a 0xce44078de5020e 0x152017c9211092 0x8c56d802f031e) (w 0x20bc76f8051001a 0x3a5c007893b0022 0xc032803300ce 0x102400a8027002e))) (q (q (w 0xc00080350006 0x292a008c697001f 0x3b7c0cd8cd700ae 0x184004866e802f) (w 0x260068e230fd6 0x5c00483570091 0x1e8c4bb81d90296 0x28943878a391426)) (q (w 0x19ac38d871d0e3e 0xffc1668edf1bda 0x5409e8a871d2e 0xcc16180010036) (w 0xc0088027001e 0x2032004c00f0d36 0x22008c7c90302 0x32d200ac003000a)))) (q (q (q (w 0x764008801783e6 0x3c0018e970bfe 0x9c00a800902ca 0x1f2c20887d68023) (w 0x5c74b402f82ca 0xc0138011005e 0x540048165001e 0x4c32b89aa8007)) (q (w 0x4a004c0030222 0x24c40c400f8006 0x24000801b0006 0x560c3826e8023) (w 0x240088edf001e 0x164408c88608023 0x4600480030022 0x2a1c03780131a29))) (q (q (w 0x400d80090022 0x4e00780118006 0x281c18e85731131 0xde438d87230e1e) (w 0x35c0a6827d0662 0x2c6455b81c90156 0x110403d81b70dee 0x1034525825b1a12)) (q (w 0x31c060820b004a 0x3b8c0ee81f10dfa 0x4c772823904de 0x400480111dbe) (w 0x2434a81448013 0x4e34a80088023 0x3152008c01111d9 0xce4296876502d6))))) (q (q (q (q (w 0x8c43d8013111a 0x21c4443887d1032 0x4e001800110e6 0x3fa00bc0110126) (w 0x2a403c807b0a02 0x8d40d984e30612 0x1bf405e840d0196 0x31040bf826f1dc6)) (q (w 0x5c7758ee50b22 0x4e00480110026 0x1ec0d94017801e 0x1bf405e8a4b081a) (w 0x5c7728ee303ba 0x4e00880131dbe 0x44009810b10c1 0x73c11d40178006))) (q (q (w 0x3840718153029a 0x2c437b862d0ece 0x91c5e8811f02b2 0xc2406b829103a6) (w 0x2f47a080250196 0x7c405780630416 0x41378ee30dfa 0x42c0118275138a)) (q (w 0x4400b86951dca 0x4e77580090026 0x6dc0558bd10299 0x1ec55b8b190dee) (w 0x7c4525840d004a 0x5ec0ee8ee90dfa 0x3b9434a80131dbe 0x40048011002e)))) (q (q (q (w 0x2400c8f488013 0xec036401191da 0x292a009c0010006 0x4c00bce8703ba) (w 0x59403680111dca 0x114004c0030012 0x22008c003148e 0x25fa009c1110d36)) (q (w 0x4c00881871c16 0x11dc39f401391da 0x3142c288250016 0x46401180071036) (w 0x8e4000801b00de 0x24102800d0d2e 0x2434d80130022 0x1c76f8014800f))) (q (q (w 0x2a1a003c0110026 0x1a6c00380010036 0x160452540078012 0x3b7c77481dd081a) (w 0x240088ee5000e 0x24c03640078026 0x260098003000e 0x5c0048005000d)) (q (w 0x1c0b2806d1dca 0x2952002c0030026 0x1e00280010036 0xc42c40098d2a) (w 0x4c445b400b800a 0x4600580050002 0xe4057816f02ad 0xce475c871b12ba))))))) (q (q (q (q (q (q (w 0x144a98eab14aa 0x1400580111d32 0x5d45d640138012 0x3aac52a895303b6) (w 0x2c35080111d32 0x1400080090026 0x3c004c0051d2e 0x31c08e81508017)) (q (w 0x4e0608b6c8023 0x23347728011143d 0x254a008c005018e 0x3742c84015800a) (w 0x4400a8ee501ce 0x4600480050016 0x5400bce8704dd 0x6e004800b018e))) (q (q (w 0x2a011c6570015 0x140088023007e 0x1d9c59680408047 0x18c43168235023e) (w 0x2f46c780d70522 0x16dc74380e91dc6 0x8c00a8ee5002e 0x24002801b0016)) (q (w 0x1471f40098022 0x37404140098012 0x1c00780151dca 0x3c00a8005007e) (w 0x2434d8007800e 0x2c9c087818a8013 0x275a005c1650026 0x2400380010d36)))) (q (q (q (w 0x17c0cf8d38801f 0x35c2db81cb03c6 0x640028ee51d6a 0x114c184800f002a) (w 0xc004806d0002 0x16003869b000e 0x36bc6fc810f16c9 0xc03680010016)) (q (w 0x2400380050d36 0x1fa001cf4f0003 0x160008bab02da 0x2003c03d0001) (w 0xd2400040098526 0x3e1a980008017 0x2008c3510001 0x45400040138242))) (q (q (w 0x5e1948000802b 0x200cc32d0001 0x3964000401b865e 0x961aa80008047) (w 0x2013c5c50001 0x2d5c000402f94ce 0xde47980008067 0x201cc0ef0001)) (q (w 0x3344000403b9de2 0xfe6628000807b 0x2020c46d0001 0x359400040458916) (w 0x13624d80008093 0x2027c93d0001 0x49400040518236 0x15e097800080ab))))) (q (q (q (q (w 0x202dca030001 0x2904000405f906e 0x18e53a800080c3 0x2032ca790001) (w 0x2e2c000406782e6 0x1ae04f800080d3 0x2036c1830001 0x3bec000405980b2)) (q (w 0x7e00f800080df 0x2038c1df0001 0xe24000407594c2 0x1e6167800080ef) (w 0x203dcb750001 0x2dcc000407d83ca 0x206557800080ff 0x2041c1a70001))) (q (q (w 0x2d400040858cf2 0x22e32380008113 0x2046c1c30001 0x34c000408f8136) (w 0x2560f380008127 0x74a000c1e90001 0x22c01e809781be 0xc1c0438078807b)) (q (w 0x21cc5d4881c810f 0x22e39286dd06f2 0x374a001c00312a5 0x163c7a34099802a) (w 0x16e797805a8137 0x93c0e982fd00f1 0x1ba04ec087017a 0xd1c1bc406f85ce)))) (q (q (q (w 0x21cc03987fb111a 0x108404d807080e7 0xe47689530006 0x1060f180b90081) (w 0x1cc200dc0230035 0x223443d87b704ce 0x52443e409b90e6 0x204fc8b11222)) (q (w 0x8c00c823d004e 0x6640004027800e 0x2401381d301b2 0xc01180070036) (w 0x9e0f6804c8037 0x1ffc458875d0825 0x2f7c36a895d1182 0x21f429e8e5a809b))) (q (q (w 0x222c44687fb1486 0x1fd429b8ac28143 0x3664412883515ae 0xb9c0c240a3903a) (w 0x2940a488f0814f 0x21845d486d90356 0x29ec1b740a5801a 0x2ea436b83ff15b6)) (q (w 0x2a62878a8710c2 0x1a6434b80a50265 0x1022052c00d059a 0x16287869f000a) (w 0xa404b40ab8c3a 0x6c03e800f0163 0x9ac001407d8046 0x6644db843e8167)))))) (q (q (q (q (q (w 0x19e033807f0092 0x1a8203ec02300fa 0xa469140b5804e 0x2d9a05bc0f9047a) (w 0x3b6c797823d1632 0x276413d40b99dd2 0x22ba05dc0771dee 0x1b5453d88c106de)) (q (w 0x3cbc0aa809b0dae 0x3644db80bb0096 0x9c051876d0172 0x143c059800d016a) (w 0x19c198807d0c32 0xc0478013002a 0x1f6011801b0202 0x16204dc0130035))) (q (q (w 0x2cfc03740598052 0x1be42c8ef914b2 0x1fc13e803b03aa 0x2b8c34c8075002e) (w 0x6c011807d00b2 0x7c0058d5880eb 0x1cc4418a588017 0x96c0aa895d0e36)) (q (w 0x3ba476d804b011a 0x133c27b80c880e7 0x17f41d084890fc2 0x26dc07c823d0e32) (w 0x28c08086a100e6 0x1f457180590016 0xcc400d8023002a 0x282059c0750136)))) (q (q (q (w 0x1cc025808d009a 0x2962026c00d1dd2 0x12c0468859014e 0x180c4674073801a) (w 0x1dc12d808b0eb2 0x1db402681d500e6 0x2c05180b3001a 0x26c57181010662)) (q (w 0x8c03e8059002a 0x38fa026c0750036 0x101c1f040739852 0x295403980af099e) (w 0x1a7c02b844b1562 0xe84244806f1e46 0x3a7c0ea89b70bfa 0x734158827d0076))) (q (q (w 0x5c031807f0092 0x1d4026806d00ca 0x8c080801500b2 0x6c03e809b15c6) (w 0x164404880a48093 0xc00d81010092 0x24400680150152 0x164400d81010006)) (q (w 0x12474b809b0092 0x117c4db82fe8093 0x9c75281690172 0x542b180670542) (w 0x5400240278006 0x6c0248023004e 0x5a41478046800b 0x1400a8ea502ce))))) (q (q (q (q (w 0x1602480230036 0xe2c791869f0131 0x7c15080550016 0x594001869903da) (w 0x2c00a82008017 0x1402480230036 0x74a002c0051d2e 0xc0f68081003e)) (q (w 0x16bc4ec86a08017 0xcc00b8635001e 0x3cbc77480970012 0xf845ac400f80b6) (w 0x2a7c04f840709b2 0x2adc00680cf00a2 0x2c2404b83170882 0xc4014802b1616))) (q (q (w 0x6d4543808f0202 0x5434b80f91632 0x24c011800b001e 0x5e00d8003000a) (w 0x1c6c43088830355 0x12c198815512ba 0x2a1c0478e490072 0x2c049801b0202)) (q (w 0x7e0018023000a 0x21841108e710abd 0x33c028805304fa 0x16042be8d1d001a) (w 0x3d145848ee9012e 0xc4014802b1616 0x2c643508a870202 0x6c0078017003e)))) (q (q (q (w 0x1404980230016 0x2e00280010006 0x24c00580150155 0x1600280030036) (w 0x160c0b289f514a9 0x1a443508ab5186e 0x2bc6a8802d1d3e 0x8f46ac8bb303ee)) (q (w 0x12c11c80190662 0x3b6c0208b1904b6 0x3a7404481990042 0x3b9402e85910076) (w 0xec0148003000a 0x1402e8ee50b22 0xb64038400b8006 0x1402e800b0b16))) (q (q (w 0x170406440058006 0x2dc033400b8966 0x1c01180050d2a 0x2c054800c801f) (w 0x54009800f0b22 0x40400180050d2a 0x1e8c0a0400b800e 0xde438d871d1426)) (q (w 0x20441a388dd0eca 0x29545d68e991c7e 0x143c558810114b2 0x3a5c34a869d0d36) (w 0x1c0058013002a 0x25a005c023000a 0x15aa006c05b1e5e 0x14005869d002a)))))))) (q (q (q (q (w 0x3bac0004007800e 0x2e0038023007a 0x10a007c02500bd 0x25440440178052) (w 0x19d405683e11852 0x16bc68e88a50ce6 0x2a1c7a28441156e 0x4c0188b0b00f6)) (q (w 0x3c0da80170332 0x1a5400680b1038e 0x24c002869d0d36 0x2c0808003000e) (w 0xd400380010046 0x24c002869d0d36 0x22c2000c003000e 0x1c7400e8a1506f2))) (q (q (w 0x10fc33d83e509a2 0x96c19885af0b56 0xbc03d803f1dd2 0x4c018802916de) (w 0x1a6c34a80150046 0x2401b80030d3a 0x13c080846f0ca6 0x24c00280010016)) (q (w 0x6c2005c003000e 0x2c05584530022 0x24c00080090ca6 0xc003869b0d3a) (w 0x1145df4001800a 0x1e010806b00d2 0x1c2c880851ddd 0x18434a80871db6)))) (q (w 0x1e417e81c9013a 0x400180051dca 0x1e417e81c90052 0xc0008ee5000a) (w 0x106 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h23 h55 h59 h61 h67 h69 h95 h97 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457481 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3949,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1008 82),(R u34 Z1910 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z402,Z4043,Z402,Z402⟩,Z1239,Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1426,Z2265,Z3572⟩,⟨Z791,(R u128 Z1647 128),(R u128 Z2481 128),Z3835⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3969,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R Z1071 u81 81),Z1958,Z2922⟩,⟨⟨(R Z483 u2 2),Z4060,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1290 18),(R u98 Z2148 98),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R u69 Z664 69),(R Z4145 u120 120),(R u69 Z664 69),(R u69 Z664 69)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨Z813,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3873⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3995,(R u69 Z281 69),(R u69 Z281 69)⟩,(R u82 Z1119 82),Z2011,Z2969⟩,⟨⟨Z544,Z4078,Z544,Z544⟩,Z1337,Z2198,Z3385⟩,⟨⟨Z716,Z4161,Z716,Z716⟩,Z1513,Z2357,Z3680⟩,⟨(R u18 Z890 18),Z1799,Z2681,Z3908⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4026 u23 23),(R u69 Z340 69),(R u69 Z340 69)⟩,Z1198,Z2052,Z3071⟩,⟨⟨Z595,Z4112,Z595,Z595⟩,Z1398,Z2235,Z3489⟩,⟨(R (R Z775 u95 95) u111 111),Z1542,Z2377,Z3760⟩,⟨Z961,(R u98 Z1841 98),(R Z2751 u125 125),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3954,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),(R u34 Z1922 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u1 Z408 1),Z4047,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1254,(R (R Z2115 u73 73) u97 97),(R u128 Z3214 128)⟩,⟨⟨Z630,Z4132,Z630,Z630⟩,Z1430,Z2271,Z3579⟩,⟨Z795,(R u128 Z1652 128),Z2513,Z3847⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3974,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1082 18),(R u55 Z1968 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z501,Z4064,Z501,Z501⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3321⟩,⟨⟨Z685,Z4149,Z685,Z685⟩,(R (R Z1495 u95 95) u125 125),Z2330,Z3632⟩,⟨Z817,Z1746,Z2623,Z3878⟩⟩,⟨⟨⟨Z293,(R Z4009 u120 120),Z293,Z293⟩,Z1156,Z2020,Z2978⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4093,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3432⟩,⟨⟨Z720,Z4165,Z720,Z720⟩,Z1527,Z2362,Z3719⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2700,Z3913⟩⟩,⟨⟨⟨Z353,(R (R Z4030 u23 23) u120 120),Z353,Z353⟩,(R Z1205 u23 23),(R Z2061 u120 120),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z601,Z4116,Z601,Z601⟩,Z1403,Z2242,Z3496⟩,⟨Z779,Z1549,Z2446,Z3764⟩,⟨(R (R Z969 u67 67) u81 81),Z1880,Z2762,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u69 Z1052 69),(R u98 Z1936 98),(R u55 Z2863 55)⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R u34 Z2125 34),(R u128 Z3218 128)⟩,⟨⟨Z647,(R Z4137 u120 120),Z647,Z647⟩,Z1439,(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z805,(R u34 (R u1 Z1668 1) 34),(R (R Z2539 u81 81) u97 97),Z3858⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3978,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1089 18),(R Z1980 u47 47),Z2958⟩,⟨⟨Z513,Z4070,Z513,Z513⟩,(R u82 Z1322 82),Z2166,Z3326⟩,⟨⟨Z702,Z4153,Z702,Z702⟩,Z1500,Z2335,Z3642⟩,⟨Z821,Z1769,(R (R Z2641 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨Z318,(R Z4017 u23 23),Z318,Z318⟩,(R (R Z1177 u95 95) u119 119),Z2028,Z2994⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,Z1375,Z2223,Z3456⟩,⟨Z724,Z1532,Z2367,Z3733⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R u55 Z2716 55),Z3917⟩⟩,⟨⟨⟨Z386,Z4034,Z386,Z386⟩,Z1214,Z2065,(R u128 Z3108 128)⟩,⟨⟨Z607,(R Z4120 u120 120),Z607,Z607⟩,Z1412,Z2253,Z3506⟩,⟨Z783,Z1606,(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨(R u18 Z981 18),(R u69 Z1887 69),Z2776,Z3938⟩⟩⟩,⟨⟨⟨⟨Z185,Z3964,Z185,Z185⟩,(R u69 Z1063 69),(R u98 Z1948 98),Z2872⟩,⟨⟨(R u1 Z424 1),Z4056,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1285 u73 73) u81 81),(R u34 Z2134 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z654,Z4141,Z654,Z654⟩,Z1447,Z2307,Z3613⟩,⟨Z809,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3863⟩⟩,⟨⟨⟨Z262,Z3983,Z262,Z262⟩,(R u82 Z1108 82),(R Z2006 u111 111),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z524,Z4074,Z524,Z524⟩,(R u82 Z1329 82),(R Z2192 u47 47),Z3335⟩,⟨⟨Z711,Z4157,Z711,Z711⟩,Z1504,Z2341,Z3654⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,Z2647,Z3902⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z4022 u23 23),(R u69 Z330 69),(R u69 Z330 69)⟩,(R (R Z1181 u95 95) u119 119),Z2041,Z3012⟩,⟨⟨Z588,Z4108,Z588,Z588⟩,(R (R Z1392 u95 95) u123 123),Z2229,Z3463⟩,⟨Z751,Z1536,Z2371,Z3741⟩,⟨(R Z940 u23 23),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z398,Z4039,Z398,Z398⟩,(R Z1230 u120 120),Z2080,(R u128 Z3115 128)⟩,⟨⟨Z614,Z4124,Z614,Z614⟩,Z1421,Z2257,Z3546⟩,⟨Z787,(R (R Z1630 u31 31) u64 64),(R u128 Z2475 128),Z3823⟩,⟨(R u82 Z998 82),(R u69 Z1894 69),Z2789,(R Z3943 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z3950,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u34 Z1916 34),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,Z1242,Z2102,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z621,(R Z4129 u120 120),Z621,Z621⟩,Z1427,Z2267,Z3574⟩,⟨Z792,(R u128 Z1648 128),(R Z2483 u111 111),Z3837⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3970,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1076,(R u55 Z1961 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z484 u2 2),(R Z4061 u120 120),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1297 18),(R u98 Z2151 98),Z3317⟩,⟨⟨(R Z667 u73 73),(R Z4146 u120 120),(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨Z814,(R u98 Z1740 98),Z2594,Z3874⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3997,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1120 82),Z2013,Z2971⟩,⟨⟨Z545,Z4079,Z545,Z545⟩,Z1341,Z2200,Z3395⟩,⟨⟨Z717,(R Z4162 u120 120),Z717,Z717⟩,Z1514,Z2358,Z3703⟩,⟨(R u18 Z894 18),(R u34 Z1800 34),Z2682,Z3909⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4027 u23 23),(R u69 Z341 69),(R u69 Z341 69)⟩,Z1199,Z2055,Z3085⟩,⟨⟨Z598,Z4113,Z598,Z598⟩,Z1399,Z2236,Z3491⟩,⟨(R (R Z776 u95 95) u111 111),Z1545,Z2380,Z3761⟩,⟨(R (R Z964 u67 67) u81 81),Z1852,(R (R Z2752 u119 119) u125 125),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z1924 34),(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R (R Z2116 u73 73) u97 97),(R u128 Z3215 128)⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,Z1432,Z2275,Z3582⟩,⟨Z796,(R Z1653 u95 95),Z2525,Z3848⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3975,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1083 18),(R u55 Z1970 55),Z2946⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4067,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3323⟩,⟨⟨Z690,Z4150,Z690,Z690⟩,(R (R Z1496 u95 95) u125 125),Z2331,Z3637⟩,⟨Z818,Z1751,Z2624,Z3879⟩⟩,⟨⟨⟨Z300,Z4011,Z300,Z300⟩,Z1158,Z2021,Z2989⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z4095 u120 120),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3437⟩,⟨⟨Z721,Z4166,Z721,Z721⟩,Z1528,Z2363,Z3722⟩,⟨(R u82 Z909 82),(R u34 Z1812 34),(R u55 Z2703 55),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z377,(R Z4031 u23 23),Z377,Z377⟩,Z1210,(R Z2062 u120 120),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z604,Z4117,Z604,Z604⟩,Z1404,Z2245,Z3498⟩,⟨Z780,Z1550,Z2448,Z3765⟩,⟨Z970,Z1881,Z2767,Z3935⟩⟩⟩,⟨⟨⟨⟨Z158,Z3959,Z158,Z158⟩,Z1053,(R u98 Z1937 98),(R u55 Z2865 55)⟩,⟨⟨(R u1 Z420 1),Z4053,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,(R u34 Z2128 34),(R Z3228 u125 125)⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,Z1440,(R (R Z2299 u47 47) u61 61),Z3593⟩,⟨Z806,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3859⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z3979,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1094 18),Z1985,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,(R u82 Z1323 82),Z2170,Z3327⟩,⟨⟨Z703,(R Z4154 u120 120),Z703,Z703⟩,Z1501,Z2337,Z3644⟩,⟨Z826,Z1777,(R (R Z2642 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u23 23),(R Z4018 u23 23),(R (R Z323 u5 5) u23 23),(R (R Z323 u5 5) u23 23)⟩,(R Z1178 u119 119),Z2029,Z2995⟩,⟨⟨Z572,Z4105,Z572,Z572⟩,Z1381,Z2224,Z3458⟩,⟨(R (R Z747 u31 31) u47 47),Z1533,Z2368,Z3735⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1828 98),Z2733,Z3918⟩⟩,⟨⟨⟨Z391,Z4035,Z391,Z391⟩,Z1216,Z2067,(R u128 Z3109 128)⟩,⟨⟨Z611,Z4121,Z611,Z611⟩,Z1413,Z2254,Z3521⟩,⟨Z784,Z1617,(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨(R u18 Z985 18),(R u69 Z1888 69),Z2778,Z3939⟩⟩⟩,⟨⟨⟨⟨Z187,Z3965,Z187,Z187⟩,Z1064,(R u98 Z1949 98),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z426 1),Z4057,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1286 u73 73) u81 81),(R u34 Z2135 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u69 Z658 69),Z4142,(R u69 Z658 69),(R u69 Z658 69)⟩,Z1453,Z2309,Z3614⟩,⟨Z810,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3864⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3985,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z2965⟩,⟨⟨Z525,(R Z4075 u120 120),Z525,Z525⟩,(R u82 Z1331 82),(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨⟨Z712,(R Z4158 u120 120),Z712,Z712⟩,Z1507,Z2343,Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1794 u67 67) u97 97),Z2652,Z3903⟩⟩,⟨⟨⟨Z334,(R Z4023 u23 23),Z334,Z334⟩,Z1182,Z2042,Z3015⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R (R Z1393 u95 95) u123 123),Z2230,Z3465⟩,⟨(R Z772 u111 111),Z1538,Z2374,Z3756⟩,⟨Z948,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z399,Z4040,Z399,Z399⟩,(R Z1234 u120 120),Z2089,(R Z3121 u123 123)⟩,⟨⟨Z615,Z4125,Z615,Z615⟩,Z1423,Z2258,Z3559⟩,⟨Z788,(R (R Z1631 u31 31) u64 64),(R u128 Z2477 128),Z3826⟩,⟨(R u82 Z999 82),(R u69 Z1898 69),(R Z2801 u120 120),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1010 82),(R u34 Z1917 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z404,Z4045,Z404,Z404⟩,Z1248,(R (R Z2112 u73 73) u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1428,Z2269,Z3575⟩,⟨Z793,Z1649,Z2488,Z3840⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3971,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1077 18),(R u55 Z1964 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z497,Z4062,Z497,Z497⟩,(R u18 Z1299 18),(R u98 Z2152 98),Z3318⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,Z1479,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨Z815,(R u98 Z1742 98),(R u55 Z2601 55),Z3875⟩⟩,⟨⟨⟨Z287,Z4005,Z287,Z287⟩,(R u82 Z1121 82),Z2016,Z2972⟩,⟨⟨Z548,Z4081,Z548,Z548⟩,(R (R Z1363 u31 31) u59 59),Z2205,Z3412⟩,⟨⟨Z718,(R Z4163 u120 120),Z718,Z718⟩,Z1515,Z2359,Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R Z2696 u120 120),Z3911⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4028 u23 23),(R u69 Z342 69),(R u69 Z342 69)⟩,Z1200,(R Z2058 u120 120),Z3086⟩,⟨⟨Z599,Z4114,Z599,Z599⟩,Z1400,Z2240,Z3493⟩,⟨Z777,Z1546,Z2381,Z3762⟩,⟨(R (R Z966 u67 67) u81 81),Z1866,Z2753,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1046 u5 5) u23 23),Z1929,(R u55 Z2860 55)⟩,⟨⟨(R u1 Z414 1),Z4049,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1260,Z2117,(R u128 Z3216 128)⟩,⟨⟨Z634,Z4135,Z634,Z634⟩,Z1436,Z2276,Z3585⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),(R (R Z2537 u81 81) u97 97),Z3849⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3976,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1087 18),(R u55 Z1974 55),Z2947⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4068,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1316 82),(R u98 Z2160 98),Z3324⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,(R (R Z1497 u95 95) u125 125),Z2332,Z3639⟩,⟨Z819,Z1753,Z2630,Z3881⟩⟩,⟨⟨⟨Z305,Z4013,Z305,Z305⟩,Z1161,Z2025,Z2990⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4097,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1369,(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨⟨Z722,Z4167,Z722,Z722⟩,Z1529,Z2364,Z3724⟩,⟨(R u82 Z910 82),Z1824,Z2710,Z3915⟩⟩,⟨⟨⟨Z380,(R Z4032 u23 23),Z380,Z380⟩,Z1211,(R Z2063 u120 120),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z605,Z4118,Z605,Z605⟩,Z1406,Z2250,Z3500⟩,⟨Z781,Z1551,(R (R Z2456 u47 47) u64 64),Z3771⟩,⟨(R u18 Z971 18),(R u69 Z1882 69),Z2768,(R Z3936 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z159,Z3960,Z159,Z159⟩,(R u69 Z1057 69),(R u98 Z1942 98),(R u55 Z2866 55)⟩,⟨⟨(R u1 Z421 1),Z4054,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R u34 Z2131 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u69 Z652 69),Z4139,(R u69 Z652 69),(R u69 Z652 69)⟩,Z1441,(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z807,(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3860⟩⟩,⟨⟨⟨(R u69 Z244 69),Z3980,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1103 82),Z1988,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,(R u82 Z1325 82),Z2174,Z3328⟩,⟨⟨Z705,Z4155,Z705,Z705⟩,Z1502,Z2338,Z3649⟩,⟨Z827,Z1778,(R (R Z2645 u119 119) u123 123),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4019 u23 23),(R u69 Z328 69),(R u69 Z328 69)⟩,(R (R Z1179 u95 95) u119 119),Z2031,Z2997⟩,⟨⟨Z581,Z4106,Z581,Z581⟩,(R (R Z1389 u95 95) u123 123),Z2226,Z3460⟩,⟨(R (R Z748 u31 31) u47 47),Z1534,Z2369,Z3737⟩,⟨Z917,(R u98 Z1829 98),Z2736,Z3919⟩⟩,⟨⟨⟨Z392,Z4036,Z392,Z392⟩,Z1222,Z2070,(R u128 Z3110 128)⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,Z1414,Z2255,Z3524⟩,⟨Z785,(R (R Z1628 u31 31) u64 64),(R Z2461 u64 64),Z3816⟩,⟨(R u18 Z986 18),Z1892,Z2787,Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3966,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u69 Z1065 69),(R u98 Z1950 98),Z2912⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,(R (R Z1287 u73 73) u81 81),(R u34 Z2137 34),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u69 Z659 69),Z4143,(R u69 Z659 69),(R u69 Z659 69)⟩,(R (R Z1469 u31 31) u61 61),Z2320,Z3615⟩,⟨Z811,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3866⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3987,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z2966⟩,⟨⟨Z529,Z4076,Z529,Z529⟩,(R u82 Z1332 82),(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨⟨Z714,Z4159,Z714,Z714⟩,Z1509,Z2345,Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u67 67) u97 97),Z2664,Z3906⟩⟩,⟨⟨⟨Z335,(R Z4024 u23 23),Z335,Z335⟩,Z1196,Z2044,Z3016⟩,⟨⟨Z593,(R Z4110 u120 120),Z593,Z593⟩,Z1394,Z2231,Z3467⟩,⟨(R (R Z773 u95 95) u111 111),Z1540,Z2375,Z3758⟩,⟨Z950,(R u98 Z1839 98),(R Z2749 u119 119),Z3925⟩⟩,⟨⟨⟨Z400,Z4041,Z400,Z400⟩,Z1235,Z2091,Z3177⟩,⟨⟨Z616,Z4126,Z616,Z616⟩,Z1424,Z2259,Z3560⟩,⟨Z789,(R u128 Z1645 128),(R u128 Z2478 128),Z3829⟩,⟨(R u82 Z1000 82),(R Z1899 u97 97),(R Z2805 u120 120),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z3952,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),(R u34 Z1918 34),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z405,(R Z4046 u120 120),Z405,Z405⟩,Z1251,(R (R Z2114 u73 73) u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z628,Z4131,Z628,Z628⟩,Z1429,Z2270,Z3578⟩,⟨Z794,(R u128 Z1650 128),Z2511,Z3841⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3972,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u18 Z1081 18),Z1965,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z498,Z4063,Z498,Z498⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3319⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,Z1481,Z2329,Z3620⟩,⟨Z816,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2606 55),Z3876⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,Z1126,Z2019,Z2977⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,(R (R Z1364 u31 31) u59 59),Z2211,Z3417⟩,⟨⟨Z719,(R Z4164 u120 120),Z719,Z719⟩,Z1516,Z2361,Z3718⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R Z2699 u120 120),Z3912⟩⟩,⟨⟨⟨Z346,(R Z4029 u23 23),Z346,Z346⟩,Z1202,(R Z2060 u120 120),Z3087⟩,⟨⟨Z600,Z4115,Z600,Z600⟩,Z1401,Z2241,Z3495⟩,⟨Z778,Z1548,Z2435,Z3763⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1875 u5 5),Z2755,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3957 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,(R u98 Z1932 98),(R u55 Z2862 55)⟩,⟨⟨(R u1 Z415 1),Z4050,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1262,(R u34 Z2122 34),(R u128 Z3217 128)⟩,⟨⟨(R u69 Z646 69),Z4136,(R u69 Z646 69),(R u69 Z646 69)⟩,Z1437,Z2283,Z3589⟩,⟨Z804,(R u34 (R u1 Z1666 1) 34),(R (R Z2538 u81 81) u97 97),Z3854⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z3977 u120 120),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1088 18),(R u55 Z1977 55),Z2948⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R u82 Z1319 82),(R u98 Z2161 98),Z3325⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,(R (R Z1499 u95 95) u125 125),Z2333,Z3641⟩,⟨Z820,Z1756,Z2636,Z3895⟩⟩,⟨⟨⟨Z309,Z4015,Z309,Z309⟩,Z1167,Z2026,Z2991⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4103,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1370,(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨Z723,Z1530,Z2365,Z3732⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R u55 Z2712 55),Z3916⟩⟩,⟨⟨⟨Z385,(R Z4033 u23 23),Z385,Z385⟩,Z1213,Z2064,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z606,Z4119,Z606,Z606⟩,Z1407,Z2252,Z3505⟩,⟨Z782,Z1552,(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨(R u18 Z972 18),Z1886,Z2773,Z3937⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z3963 u23 23),Z184,Z184⟩,Z1058,(R u98 Z1943 98),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z423 1),Z4055,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1282 u73 73) u81 81),(R u34 Z2132 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u69 Z653 69),Z4140,(R u69 Z653 69),(R u69 Z653 69)⟩,Z1442,(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨Z808,(R u34 Z1720 34),(R u34 (R u18 Z2560 18) 34),Z3861⟩⟩,⟨⟨⟨Z247,(R Z3981 u23 23),Z247,Z247⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z522,Z4073,Z522,Z522⟩,(R u82 Z1328 82),(R (R Z2191 u47 47) u59 59),Z3333⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,Z1503,Z2339,Z3651⟩,⟨Z829,Z1780,(R (R Z2646 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨(R u69 Z329 69),(R Z4020 u23 23),(R u69 Z329 69),(R u69 Z329 69)⟩,(R (R Z1180 u95 95) u119 119),Z2039,Z2998⟩,⟨⟨Z587,Z4107,Z587,Z587⟩,(R (R Z1390 u95 95) u123 123),Z2228,Z3462⟩,⟨(R (R Z749 u31 31) u47 47),Z1535,Z2370,Z3739⟩,⟨Z926,(R u98 Z1836 98),Z2745,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z395,Z4038,Z395,Z395⟩,Z1225,Z2076,(R u128 Z3114 128)⟩,⟨⟨Z613,Z4123,Z613,Z613⟩,Z1420,Z2256,Z3525⟩,⟨Z786,(R (R Z1629 u31 31) u64 64),(R u128 Z2473 128),Z3821⟩,⟨(R u82 Z997 82),(R u69 Z1893 69),Z2788,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3967,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u69 Z1069 69),Z1955,Z2921⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,Z1288,(R u98 Z2145 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z660,Z4144,Z660,Z660⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨Z812,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3868⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3993,(R u69 Z277 69),(R u69 Z277 69)⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),Z2968⟩,⟨⟨Z531,Z4077,Z531,Z531⟩,(R u82 Z1334 82),(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨⟨Z715,Z4160,Z715,Z715⟩,Z1510,Z2356,Z3671⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1796 u67 67) u97 97),Z2665,Z3907⟩⟩,⟨⟨⟨Z336,(R Z4025 u23 23),Z336,Z336⟩,Z1197,Z2046,Z3017⟩,⟨⟨Z594,Z4111,Z594,Z594⟩,Z1395,Z2233,Z3488⟩,⟨(R (R Z774 u95 95) u111 111),Z1541,Z2376,Z3759⟩,⟨Z952,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z401,Z4042,Z401,Z401⟩,Z1236,Z2093,Z3194⟩,⟨⟨Z617,Z4127,Z617,Z617⟩,Z1425,Z2262,Z3561⟩,⟨Z790,Z1646,Z2479,Z3833⟩,⟨(R u82 Z1007 82),Z1905,(R u63 (R u55 Z2808 55) 63),Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
