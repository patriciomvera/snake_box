import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2048908 : Store4 := (node (node (node (node (node (lf 155655) (lf 132504104607889) (lf 105181121517887267174711324) (lf 9664462864)) (node (lf 1543675923) (lf 136901614297257) (lf 7584161841) (lf 12886237248)) (node (lf 1288047087694561294) (lf 680003) (lf 139104060407996) (lf 131954281152576)) (node (lf 15637881001) (lf 1080978823225868432) (lf 3260741) (lf 15637881001))) (node (node (lf 4764917767) (lf 133602945163411) (lf 958565) (lf 704536)) (node (lf 1220629) (lf 102816351084699) (lf 134156727894226) (lf 16912449571)) (node (lf 53328528744465) (lf 1646665) (lf 3244303) (lf 868438)) (node (lf 7315365933) (lf 7852433429) (lf 3490139) (lf 7315365933))) (node (node (lf 1812062219) (lf 12685058227) (lf 16712081641) (lf 10469687324)) (node (lf 48932092846103) (lf 95509714816837451367415836) (lf 139104664576181) (lf 102266795671606)) (node (lf 1482915) (lf 58829979623499) (lf 3490079) (lf 16107044960)) (node (lf 3154468879) (lf 48934106603545) (lf 3211631) (lf 3154468879))) (node (node (lf 17043571204103) (lf 101167352135830) (lf 1941613) (lf 704542)) (node (lf 85232590957988797898440714) (lf 139100905906333) (lf 136905574121688) (lf 12482986042)) (node (lf 12282355879) (lf 14027382927) (lf 3359035) (lf 16912449642)) (node (lf 35737416572945) (lf 1558296054712647706) (lf 3219847) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 63225878470707) (lf 121510263619740) (lf 133050571571216)) (node (lf 1812127763) (lf 1116998273120780468) (lf 132506789224625) (lf 737315)) (node (lf 53328528793629) (lf 1679561) (lf 3195139) (lf 704579)) (node (lf 96218878664843) (lf 50033618214931) (lf 3342663) (lf 96218878664843))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 2007269) (lf 1875992)) (node (lf 17044108140563) (lf 103366643761306) (lf 2007157) (lf 105564793733166)) (node (lf 10805805200) (lf 7047094345) (lf 3326229) (lf 16912449622)) (node (lf 11611234445) (lf 14295916693) (lf 3318163) (lf 11611234445))) (node (node (lf 10403029131) (lf 16443220149) (lf 16712016041) (lf 10469851164)) (node (lf 84628054252200188107194376) (lf 139101174472891) (lf 9298276040563618513076) (lf 12214550582)) (node (lf 1482925) (lf 5436448843) (lf 3309861) (lf 868453)) (node (lf 97318524477583) (lf 48934106505241) (lf 3391859) (lf 97318524477583))) (node (node (lf 96216999387275) (lf 1515577) (lf 132507057627309) (lf 1875998)) (node (lf 102264984453258) (lf 1441187618913452064) (lf 2072701) (lf 12483117114)) (node (lf 1384489) (lf 114362766901390) (lf 3522875) (lf 136355683172466)) (node (lf 106114751783081) (lf 53332555817045) (lf 3441021) (lf 106114751783081)))) (node (node (node (lf 89070240874630) (lf 102816619602099) (lf 1585320401323032608) (lf 245784)) (node (lf 5570453523) (lf 1531963) (lf 132506722107568) (lf 1876131)) (node (lf 35736342749201) (lf 1876173) (lf 3326211) (lf 16107044931)) (node (lf 783720904639398026) (lf 16242082003) (lf 3342675) (lf 783720904639398026))) (node (node (lf 1122313) (lf 3557187605) (lf 15235342503) (lf 16643981336)) (node (lf 47832447000599) (lf 35738222026797) (lf 68727597867093) (lf 11677728814)) (node (lf 417827) (lf 15638012103) (lf 3522841) (lf 868442)) (node (lf 12684992653) (lf 16443482325) (lf 3490145) (lf 12684992653))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 9150666052578913616040) (lf 138548935098396)) (node (lf 32437673631771) (lf 139100906021037) (lf 2039929) (lf 12214681654)) (node (lf 1368103) (lf 5436448781) (lf 3277107) (lf 16242221170)) (node (lf 96768768688270) (lf 136354006204616) (lf 3342709) (lf 96768768688270))) (node (node (lf 11745222795) (lf 35737953542169) (lf 925803) (lf 16643981342)) (node (lf 85837127663781805736230924) (lf 106115557171361) (lf 1711436585126035516) (lf 138550948364346)) (node (lf 7046832169) (lf 53331750363153) (lf 3408193) (lf 7046832169)) (node (lf 132504104607919) (lf 68725718605909) (lf 85771570872336) (lf 132504104607919)))) (node (node (node (lf 4764803079) (lf 133603213615283) (lf 133056209641634) (lf 12214255640)) (node (lf 12013756563) (lf 1414163272302936090) (lf 1666395641519816754) (lf 16107462768)) (node (lf 53328528777241) (lf 1468213065706651654) (lf 3547567) (lf 737366)) (node (lf 7315234859) (lf 7852433491) (lf 3490135) (lf 7315234859))) (node (node (lf 9740205152083120300038) (lf 4094074901) (lf 15570878630) (lf 100066027552796)) (node (lf 47832447049751) (lf 68723570860077) (lf 139104933028083) (lf 131953073193006)) (node (lf 1466531) (lf 15638143177) (lf 3522845) (lf 16912449626)) (node (lf 3288719403) (lf 1540279456911376406) (lf 3211625) (lf 3288719403))) (node (node (lf 918828891648401546) (lf 101717107957911) (lf 7181459531) (lf 12214255646)) (node (lf 50029859659795) (lf 106115557073053) (lf 1693419987324829752) (lf 138550679928886)) (node (lf 11745435815) (lf 15906513101) (lf 3408183) (lf 16913309820)) (node (lf 35737416622125) (lf 16644776136) (lf 3449251) (lf 35737416622125))) (node (node (lf 7674638247921714299016) (lf 106115288719541) (lf 1974385) (lf 12215148598)) (node (lf 8117414157133615890572) (lf 106115489988768) (lf 139104127525053) (lf 12885688384)) (node (lf 12416524455) (lf 16174948553) (lf 3547567) (lf 12416524455)) (node (lf 132503030833297) (lf 53332555767837) (lf 102264245534736) (lf 132503030833297))))) (node (node (node (node (lf 9518817198302440800262) (lf 8855234388183685070992) (lf 105181121531399715324264476) (lf 15369109520)) (node (lf 1812111379) (lf 136902151184565) (lf 7583965233) (lf 1335363)) (node (lf 1318945) (lf 811075) (lf 1139544861982818492) (lf 133053792796736)) (node (lf 15637749897) (lf 1728595) (lf 3293509) (lf 15637749897))) (node (node (lf 4765048839) (lf 133603213598867) (lf 1876195) (lf 737304)) (node (lf 10182981059645284720658) (lf 846779546229620890) (lf 134156727894194) (lf 16912769148)) (node (lf 53330676293657) (lf 5436416071) (lf 3178773) (lf 16107044950)) (node (lf 7315234829) (lf 14564368595) (lf 3539291) (lf 7315234829))) (node (node (lf 2885804043) (lf 16443154611) (lf 16175145161) (lf 10469720092)) (node (lf 84628054144109948558278664) (lf 106115557187765) (lf 139104933028053) (lf 105565330604086)) (node (lf 1417385) (lf 58829979607051) (lf 3522847) (lf 16241279072)) (node (lf 3154436111) (lf 53332287348809) (lf 3285391) (lf 3154436111))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 110016382146554406048989228) (lf 737310)) (node (lf 102814874558611) (lf 9298010295745849426076) (lf 136905574121656) (lf 12483035194)) (node (lf 11745419399) (lf 1712271) (lf 3391803) (lf 133057014022256)) (node (lf 106114751783085) (lf 1558296054712582170) (lf 3375485) (lf 106114751783085)))) (node (node (node (lf 1204363) (lf 63225610002451) (lf 53332555800609) (lf 136349106503696)) (node (lf 5570224147) (lf 1116994424628740264) (lf 132506990739664) (lf 1335386)) (node (lf 18144022437905) (lf 1745097) (lf 3227907) (lf 737347)) (node (lf 102815948431499) (lf 102157552558725185994768402) (lf 3342667) (lf 102815948431499))) (node (node (lf 13355901063) (lf 1482805) (lf 15638225095) (lf 868376)) (node (lf 17044108140551) (lf 102816283967642) (lf 68727597867123) (lf 11677491246)) (node (lf 12886220956) (lf 5436416009) (lf 3375385) (lf 786522)) (node (lf 15906218155) (lf 14832836821) (lf 3375457) (lf 15906218155))) (node (node (lf 10403045515) (lf 9002857885867424759956) (lf 136905372803273) (lf 131951865233436)) (node (lf 1269787) (lf 103916399665309) (lf 9150688575524852891828) (lf 12214599734)) (node (lf 1876141) (lf 6241755211) (lf 3326245) (lf 1876074)) (node (lf 96218744414351) (lf 66526426882073) (lf 3424627) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 1135039063399366828) (lf 868382)) (node (lf 1286173) (lf 1441187618913386528) (lf 1711436585663037532) (lf 131953878499386)) (node (lf 3288670247) (lf 1712209) (lf 3277117) (lf 138554706460786)) (node (lf 97318524493969) (lf 53332555817037) (lf 3506557) (lf 97318524493969)))) (node (node (node (lf 1105927) (lf 100617462112403) (lf 1585320401054597152) (lf 286744)) (node (lf 10403111059) (lf 33539064487963) (lf 1990771) (lf 868387)) (node (lf 53328528793617) (lf 1876181) (lf 3350935) (lf 16241279043)) (node (lf 837764100167843978) (lf 14228807826) (lf 3359063) (lf 837764100167843978))) (node (node (lf 13745036271623) (lf 7852171315) (lf 15571108038) (lf 16912449560)) (node (lf 30238650327059) (lf 35738222026781) (lf 68727597867061) (lf 11677769774)) (node (lf 811043) (lf 14564335817) (lf 3244315) (lf 16107044954)) (node (lf 15906349229) (lf 16443416725) (lf 3514795) (lf 15906349229))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 7315742795) (lf 286750)) (node (lf 50029859676187) (lf 139100906021021) (lf 1693419988130267224) (lf 131953610063926)) (node (lf 10846892702916925472774) (lf 7315496973) (lf 3309875) (lf 16643981413)) (node (lf 96768768655502) (lf 14564360392) (lf 3252619) (lf 96768768655502))) (node (node (lf 11745222791) (lf 35737953443865) (lf 925743) (lf 16912449566)) (node (lf 121506840682651) (lf 106115557105825) (lf 139104664527069) (lf 12885450816)) (node (lf 7046897705) (lf 62128917192721) (lf 3440961) (lf 7046897705)) (node (lf 132503030849681) (lf 68725718605901) (lf 9663922192) (lf 132503030849681)))) (node (node (node (lf 1543626759) (lf 133602810945683) (lf 827491) (lf 12482723864)) (node (lf 14161240211) (lf 1414162721943142426) (lf 1666395641519685682) (lf 16241680498)) (node (lf 35736342732817) (lf 1646791) (lf 3260681) (lf 786518)) (node (lf 4094042157) (lf 5704933397) (lf 3539287) (lf 4094042157))) (node (node (lf 109962438189190) (lf 7852236853) (lf 15168225446) (lf 102265050841116)) (node (lf 10134634630) (lf 68723570860061) (lf 136905641320661) (lf 133052584837166)) (node (lf 1859747) (lf 15638012041) (lf 3359007) (lf 827488)) (node (lf 26941189316623) (lf 1540278906820018198) (lf 3309929) (lf 26941189316623))) (node (node (lf 918828892453707914) (lf 101717107859607) (lf 7181459499) (lf 12482723870)) (node (lf 32437673615371) (lf 139101174472877) (lf 13872496542763149099064) (lf 105565599039546)) (node (lf 100616656707719) (lf 15906611405) (lf 3424567) (lf 16107044970)) (node (lf 35737416622121) (lf 51133398278171) (lf 3506553) (lf 35737416622121))) (node (node (lf 7674638256168252850316) (lf 136901614297269) (lf 7584194641) (lf 12482723875)) (node (lf 10551681742394114621454) (lf 106115221553312) (lf 139104597410012) (lf 12885729344)) (node (lf 15637749927) (lf 16174948497) (lf 3178821) (lf 15637749927)) (node (lf 106114751733905) (lf 68725987057741) (lf 105562780467216) (lf 106114751733905))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 139103053717661) (lf 9664544784)) (node (lf 3422724115) (lf 136902151184553) (lf 132507057856721) (lf 704547)) (node (lf 18144022470681) (lf 630857) (lf 3162371) (lf 136352327729216)) (node (lf 1400875) (lf 50033618231379) (lf 3342661) (lf 1400875))) (node (node (lf 10134610055) (lf 6863008549520194945170) (lf 1908965) (lf 786456)) (node (lf 10182981059645553156114) (lf 103366643826858) (lf 134156727763122) (lf 100067235512366)) (node (lf 53330676293649) (lf 7047028807) (lf 3277077) (lf 16241279062)) (node (lf 11879686315) (lf 14832804051) (lf 3244381) (lf 11879686315))) (node (node (lf 5033287691) (lf 12685090997) (lf 16175145129) (lf 10469769244)) (node (lf 84628054252200188107210772) (lf 106115557187757) (lf 139104933028021) (lf 12214362166)) (node (lf 1482921) (lf 12175328511995280900106) (lf 3178789) (lf 16643981408)) (node (lf 97318524510375) (lf 66526963769431) (lf 3309935) (lf 97318524510375))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 139104396091597) (lf 786462)) (node (lf 102814874558603) (lf 1581121) (lf 136905573990584) (lf 12483076154)) (node (lf 12282290311) (lf 1663119) (lf 3440955) (lf 136355548954736)) (node (lf 97318524526737) (lf 1558295504352788506) (lf 3391869) (lf 97318524526737)))) (node (node (node (lf 1335435) (lf 92487031301390908245950482) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 3422773267) (lf 1116998273120780456) (lf 132506990739632) (lf 786467)) (node (lf 35736342749209) (lf 1876169) (lf 3260675) (lf 786499)) (node (lf 102816082649227) (lf 102158438002440724053245970) (lf 3244369) (lf 102816082649227))) (node (node (lf 13356032135) (lf 3825639475) (lf 15638225063) (lf 16107044888)) (node (lf 30238650343447) (lf 1548349) (lf 66528306159701) (lf 11677646894)) (node (lf 12886220944) (lf 7047028745) (lf 3424537) (lf 827482)) (node (lf 12685025453) (lf 16443449557) (lf 3408225) (lf 12685025453))) (node (node (lf 11476787339) (lf 1499191) (lf 136905372803241) (lf 133051376877596)) (node (lf 17044376608787) (lf 139100906021045) (lf 9298262528114529304756) (lf 12214640694)) (node (lf 1876149) (lf 5167996941) (lf 3162407) (lf 16107044965)) (node (lf 96768768688294) (lf 53332287332377) (lf 3506547) (lf 96768768688294))) (node (node (lf 9731956871) (lf 66524816023607) (lf 1080994217999302828) (lf 16107044894)) (node (lf 85837127663781805736280084) (lf 1441187618644951072) (lf 1711436585663037500) (lf 133053390143546)) (node (lf 3825606697) (lf 62128917192781) (lf 3350935) (lf 138555109113976)) (node (lf 132503030849705) (lf 68725987057755) (lf 3383707) (lf 132503030849705)))) (node (node (node (lf 1006706695) (lf 133602945179827) (lf 1859683) (lf 1335320)) (node (lf 12013723795) (lf 1414163272303001642) (lf 64329148424243) (lf 1335402)) (node (lf 53330676293663) (lf 125358554317000) (lf 3449251) (lf 16643981379)) (node (lf 1417261) (lf 5973385299) (lf 3408215) (lf 1417261))) (node (node (lf 22541666230281) (lf 3825639445) (lf 15571108006) (lf 10469228572)) (node (lf 30238650327047) (lf 68723839311931) (lf 112434528969722038816768052) (lf 15369355310)) (node (lf 1368227) (lf 15638077641) (lf 3391773) (lf 16241279066)) (node (lf 15906218125) (lf 1540279456911474758) (lf 3539297) (lf 15906218125))) (node (node (lf 9887797121270329483274) (lf 1396146124410372118) (lf 7315742763) (lf 1335326)) (node (lf 50031738724379) (lf 106115557138589) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 100617059377319) (lf 15906480331) (lf 3326259) (lf 16644874360)) (node (lf 96218677297294) (lf 16644776148) (lf 3375481) (lf 96218677297294))) (node (node (lf 44533509398543) (lf 66524816023577) (lf 876591) (lf 11677319203)) (node (lf 8117414157133615939732) (lf 106115490054320) (lf 139104664527037) (lf 12885606464)) (node (lf 7046766601) (lf 12396716465226405969936) (lf 3506497) (lf 7046766601)) (node (lf 106114751766673) (lf 68725718605853) (lf 95667175669776) (lf 106114751766673)))) (node (node (node (lf 2617368583) (lf 102816619585683) (lf 860261) (lf 12885426200)) (node (lf 14161436819) (lf 103916399648939) (lf 1666395090623021106) (lf 16643981347)) (node (lf 53328528777233) (lf 13490512007) (lf 3244301) (lf 827478)) (node (lf 3288702989) (lf 7852466261) (lf 3359067) (lf 3288702989))) (node (node (lf 1006739467) (lf 7852171285) (lf 1908841) (lf 105563585773596)) (node (lf 12215050386) (lf 68723839311925) (lf 136905641320629) (lf 136351119769646)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 3408159) (lf 1876064)) (node (lf 3288719399) (lf 1777753) (lf 3391851) (lf 3288719399))) (node (node (lf 1171471) (lf 100617327796375) (lf 7181262891) (lf 12885426206)) (node (lf 50029859659787) (lf 139101174472861) (lf 136905641238745) (lf 12482797626)) (node (lf 12282306727) (lf 15906480269) (lf 3506487) (lf 16241279082)) (node (lf 35737416622097) (lf 51133398212635) (lf 3539321) (lf 35737416622097))) (node (node (lf 7674638256168252850312) (lf 106115288719529) (lf 7584194609) (lf 12483584058)) (node (lf 1288047087694594070) (lf 581699) (lf 139104597409980) (lf 15369502784)) (node (lf 12416589993) (lf 132505178579089) (lf 3195205) (lf 12416589993)) (node (lf 132504104607913) (lf 53332555702301) (lf 9664380944) (lf 132504104607913))))) (node (node (node (node (lf 1204359) (lf 32439284424723) (lf 139103053652125) (lf 131951059927056)) (node (lf 5570207763) (lf 864792845495992488) (lf 132507057856689) (lf 1335382)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 3187075) (lf 138551351017536)) (node (lf 102816082665643) (lf 63228026216531) (lf 3162439) (lf 102816082665643))) (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 1941733) (lf 827416)) (node (lf 1237015) (lf 103366643826842) (lf 133605831098546) (lf 102266258800686)) (node (lf 106113677893777) (lf 5973352521) (lf 3293461) (lf 16643981398)) (node (lf 12684992683) (lf 16443416787) (lf 3342685) (lf 12684992683))) (node (node (lf 5033385995) (lf 16443187381) (lf 16712016073) (lf 15369207836)) (node (lf 84628054252200188107210760) (lf 106115557187741) (lf 139104664330421) (lf 12214517814)) (node (lf 1876137) (lf 13691871370) (lf 3260709) (lf 16912449632)) (node (lf 97318524510351) (lf 53332287348761) (lf 3359091) (lf 97318524510351))) (node (node (lf 9961448974183116652550) (lf 100617260679318) (lf 139104396091565) (lf 827422)) (node (lf 85772310036618) (lf 1441187618913452080) (lf 136904768684216) (lf 15369453626)) (node (lf 6715398561535624495238) (lf 1630351) (lf 3506491) (lf 138554572243056)) (node (lf 132503030849709) (lf 1810525) (lf 3416479) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 92487031319405306755432466) (lf 1585320401323098144) (lf 10469212184)) (node (lf 5570256915) (lf 1116998273120764072) (lf 132506990543024) (lf 1335392)) (node (lf 53328528793625) (lf 1745101) (lf 3293443) (lf 868419)) (node (lf 837765199746654370) (lf 102158438020455122562727954) (lf 3162451) (lf 837765199746654370))) (node (node (lf 7305658333200028598407) (lf 4094074931) (lf 15637995687) (lf 16241279000)) (node (lf 47830836387863) (lf 35738222026805) (lf 68727329415253) (lf 11677679662)) (node (lf 319523) (lf 14564270279) (lf 3490073) (lf 1876058)) (node (lf 15906250925) (lf 14564368533) (lf 3440993) (lf 15906250925))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 132506789159081) (lf 136349911810076)) (node (lf 17044376608779) (lf 103916399599773) (lf 9298276040562678857908) (lf 15369420854)) (node (lf 1026919682631073954) (lf 6241787981) (lf 3162419) (lf 16108003440)) (node (lf 792729753094504590) (lf 66526963769369) (lf 3309941) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 66524279136281) (lf 1135037413527748780) (lf 16241279006)) (node (lf 85837127663781805736280076) (lf 106115557171377) (lf 1711436585662906428) (lf 136351925076026)) (node (lf 3288670217) (lf 53331750395921) (lf 3375425) (lf 3288670217)) (node (lf 106114751783057) (lf 53332555816989) (lf 9663873040) (lf 106114751783057)))) (node (node (node (lf 2617319431) (lf 102816485367955) (lf 13060772240729089523746) (lf 11677319192)) (node (lf 14161207443) (lf 1414163272303001626) (lf 1666395641519816786) (lf 16107044899)) (node (lf 35736342732825) (lf 1630279) (lf 3514795) (lf 16912449603)) (node (lf 3288703019) (lf 6241820755) (lf 3424599) (lf 3288703019))) (node (node (lf 40133852274697) (lf 7852204085) (lf 127558517047462) (lf 95667980976156)) (node (lf 47830836371463) (lf 68723570860085) (lf 112434676543674628493180980) (lf 11677810734)) (node (lf 1400995) (lf 14027399305) (lf 3490077) (lf 16643981402)) (node (lf 1433647) (lf 1540279456911474710) (lf 3195235) (lf 1433647))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 59930565173323) (lf 11677319198)) (node (lf 32437673615379) (lf 139101174472885) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 96218610196615) (lf 14832771277) (lf 3359031) (lf 16912449637)) (node (lf 1450033) (lf 136354006204616) (lf 3424633) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 66524279021593) (lf 201218144944174) (lf 11678277678)) (node (lf 8117414155484147122316) (lf 106115490054304) (lf 139104664395965) (lf 12885639232)) (node (lf 11879653543) (lf 16174948557) (lf 3522881) (lf 11879653543)) (node (lf 132504104607917) (lf 68725987057749) (lf 100065222246416) (lf 132504104607917)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 893029) (lf 548888)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 134706483716275) (lf 16644333688)) (node (lf 53330676293661) (lf 1630343) (lf 3211535) (lf 1876054)) (node (lf 7315267629) (lf 6241820693) (lf 3391835) (lf 7315267629))) (node (node (lf 2885787659) (lf 12416622771) (lf 13282160193960214593576) (lf 10469531676)) (node (lf 12215050374) (lf 68723839311901) (lf 139104664576213) (lf 138550143057966)) (node (lf 1417379) (lf 1663051) (lf 3440927) (lf 868448)) (node (lf 3288719375) (lf 53332287348821) (lf 3309933) (lf 3288719375))) (node (node (lf 17043571204107) (lf 101167352135846) (lf 13355929156955920744490) (lf 548894)) (node (lf 50031738740763) (lf 139100905971869) (lf 136905641238713) (lf 12482953274)) (node (lf 100617059360903) (lf 1712327) (lf 3522871) (lf 16643981418)) (node (lf 62126769446959) (lf 1558296054712647754) (lf 3187075) (lf 62126769446959))) (node (node (lf 1204243) (lf 136902151184567) (lf 7584161873) (lf 12885426211)) (node (lf 1288047087694594062) (lf 614467) (lf 139104597278908) (lf 12885770304)) (node (lf 15637815465) (lf 132505178546321) (lf 3227973) (lf 15637815465)) (node (lf 132503030800529) (lf 68725987057693) (lf 9664413712) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ea3b7c3330629 0x1dc62b7853b8bda 0x17b42b7477381fa 0x1d041e7862c8eeb) (w 0x37c07e47778eca 0x19c437781150ef3 0x14642bb477b8e6e 0x15d23bec2ed0aef)) (q (w 0x1dfe2a082ed0a2e 0x175a3c0c0cb054d 0x1e162b987838bb2 0x1e26176878789aa) (w 0x150c26b85190bb9 0x1e362ec85ae8f17 0x135c209878f8bae 0x1e4e08a84128f23))) (q (q (w 0x4043cac53b0b55 0x1e662f685d48f2f 0x15823cdc5ed0b55 0xdcc2f945618bda) (w 0x494209479d8cda 0x1e663cc85568f3f 0x9823d0c3cf0c41 0x14642a147a384d2)) (q (w 0x1e961e586248a87 0x192a3d3c1df05d9 0x1de23d4c73307de 0x37c07f47ab8172) (w 0x45408886008f5b 0x1ec623886ea8f5f 0x1ece09c82230021 0x15142a7c5df0a9d)))) (q (q (q (w 0x93a3dac13d041a 0xad4173424f84da 0x1ede12384ce85cf 0x1ee625982b709d9) (w 0x4023c0c2ad0f01 0x13f23ddc10f015a 0x15ba3dec1a70356 0x14fc08047bf8ac2)) (q (w 0x1f0e0b084348f83 0x1c0435486c30882 0x12e425247c58e0a 0xbac3b881008f8f) (w 0x17942f385ac8f93 0x1f3616982a68f97 0x16c23e7c6870021 0x1f4e2ba87d18b66))) (q (q (w 0x7f417d47d58822 0x1f6628a855a8faf 0x1e5420847db84a6 0x17942f385708fbb) (w 0x16762f6859c8fbf 0x179c2b147e18b56 0x423f1c53d0ac7 0x16742f1468b8d16)) (q (w 0x1f9e35180108fcb 0x42340c6810021 0x19f4008468f8d1e 0xc1c28985848cfb) (w 0x5840e647e98a96 0x1fb63e982ea8fd7 0x1a4618a86910021 0x135a3f7c5ed0aad))))) (q (q (q (q (w 0x1fbc2b747f18f0a 0x81414b47f384a6 0x1fde28b855c8feb 0x13ea3fcc54104a6) (w 0x165a3fdc4270852 0x1ffe29f87fd8bb2 0x17b42c948018772 0x14fa402c5d51007)) (q (w 0x19e400848078fb2 0x20260f182f88cf3 0x9b4393480b85b6 0x99a406c6f50d8e) (w 0x200c2d5480f82c2 0x17962f385e49023 0x164a28bc5170a81 0x1d122a0c2eb0eea))) (q (q (w 0x164e36586f904da 0x1a1e38f8687029d 0x13f23bac57b060d 0x53a409c4270852) (w 0x10fa351c7590d46 0x144c2a5481588e6 0x1c40ea4513827a 0x12c0ea454b831a)) (q (w 0x26412b8011102f 0x20660c382a9054a 0xa9240dc4b909c9 0x207616282f5034a) (w 0xa9a40fc4290945 0x13c15248218592 0x6343474823854e 0x7c417a48258d62)))) (q (q (q (w 0x18ac23a8616904f 0x15662b185589053 0x167a415c4b90945 0x20be2ca882d8bce) (w 0x20c635f81f10ecd 0x1c8a419c4b909c1 0x111421c48358882 0x17643e0483782b2)) (q (w 0x7dc17c455b8ab6 0x40241cc2db0f83 0x11c4335483b9002 0x58421c483d8cda) (w 0x21060b081d4907f 0x210e32d854b0021 0x79c24781ab0399 0x1dfe3bf8100908b))) (q (q (w 0x205e0c688170551 0x1caa33bc6770021 0x742423c64501a6 0x138a424c071031a) (w 0x1242425c4250852 0x1ae2426c3330672 0x1ada35cc75b08ea 0x1ae4427c47308e2)) (q (w 0x1ab41e286bc8d73 0x1ac423a873e90a3 0x1d1c1fa872a90a7 0x110c19e48558c8a) (w 0xc3c1c0433d86f2 0x51414443818616 0x5241454289851a 0x17642e5428d8286)))))) (q (q (q (q (q (w 0x17b42e345cb8aca 0x12341ac846e8b8f 0x17b60a381810922 0x1f7e27787df05d1) (w 0x175c27785150bd1 0x11be213846e8a2b 0x175e11f8245054d 0x14122f4c1230c41)) (q (w 0xc2a288578bbe 0x10f426a4859827a 0x12b625684d690b7 0x19c242ec3cf09ad) (w 0xab4153485f8956 0x17262f385c890c3 0x1bfa431c1d7091d 0x19ca432c75f04da))) (q (q (w 0x9ac310485f90be 0x141c282800290cf 0xa542ac82548a0b 0x94c3cc84d88a0f) (w 0x1e660d281928ab3 0x74a434c2750c41 0x752435c1d50f32 0x21ae4358135026e)) (q (w 0x21b6135826d0c61 0xc523dfc7bf0531 0x14642b4486f86f2 0x15a625584ee8a33) (w 0x178a42ec26f10b9 0x9b417648718ac2 0x12a415684fe90e7 0x6ac0d781d090eb)))) (q (q (q (w 0x69c0d681d090ef 0x21ee0bb81d090f3 0x16f243ec209052d 0x9f417a45bd8bce) (w 0x2206221848a90ff 0x1402441c4610915 0x177c2c748858762 0x12a426b458f8af6)) (q (w 0x222621e84d8910f 0xb2427f488b8922 0x223e0a88252911b 0xa3a448c26f0e09) (w 0xf2c26b48938286 0x139a44bc4ab112b 0x1854008489982fe 0xbec12282f88c2b))) (q (q (w 0xc42b857a9137 0x924267457b860e 0x5f414544f789ee 0xaaa42bc2f905ee) (w 0xb14154489d843e 0x1fa63f4813c913f 0x103a450c3ad09f5 0xdcc20947ed8fda)) (q (w 0x229610f82669147 0x1392453c3b10941 0x17da454c4e10302 0x103a455c6a500c6) (w 0x22be07e88ad8f2a 0xa62458c0af01f9 0x87c25348b38576 0x22de2f3853c916b))))) (q (q (q (q (w 0xd601a8277018d 0x94245cc7e30531 0xafc174455b8ab6 0x1fc63f882e89177) (w 0x124245ec1fd0919 0x204420948bf8882 0x22dc2cf48c18772 0x37c1f187790b3f)) (q (w 0x75c21e8490916f 0x230e13a82ed09b2 0x5640088189029d 0x11a418a48c582c6) (w 0xa92463c84d091a 0x104a464c2430492 0x34407e47958f2a 0x2bc1e388009197))) (q (q (w 0xfb41f148cd9162 0x21ee43d81d4919f 0x23461f087e1081d 0xd14288856d0b15) (w 0x87c35343458006 0x234e10f84a28b17 0x166246ac10f0c2d 0xa9c35347f78fee)) (q (w 0x2366102825091af 0x3f4403c80704a1 0x165c3c6840e91b7 0x1e363ff81008b2f) (w 0x1e5407e48dd876e 0x200640080fc8f2b 0x111421a48df8172 0xf3c20748e182ba)))) (q (q (q (w 0x2396169863691c7 0x155a2c2c585060d 0x43c128840f0f36 0x48c4604557815a) (w 0xf1c30b479b8162 0x16662d9859891cf 0x23a62da85771175 0xa5a2afc5790abd)) (q (w 0x17ac27848eb8576 0xbd22d8c5b10b66 0xa0427345eb83fa 0x23be3f0841091db) (w 0x173a478c0b901f9 0xc1c25b85830b52 0x23d60be826491e7 0x98247bc7fd076d))) (q (q (w 0x57421a48f9812e 0x15fe2bf830691f7 0x10ea47ec5ab0819 0x92415348ff863e) (w 0x240e22084e09203 0x17d2482c4b909f5 0x8542524907824a 0x37c1f14909897a)) (q (w 0x160e2c183069217 0x1a9a486c2650d49 0x239606f80d311ca 0x1aa22c7c58f060d) (w 0x16cc2d0490f85d6 0x24463bc86a68b43 0x103a489c0b904a1 0x1e1417448e991d2))))))) (q (q (q (q (q (q (w 0xfb427d86be922b 0xb1c153491787ce 0x246e21e848c9233 0x104a48ec43d09a5) (w 0x1104245491f86d6 0x984014825e9243 0x249613f84e49247 0x59a114c1390451)) (q (w 0x10a42654167826a 0x133621484cc8997 0x89a20cc13b0831 0x4dc0c742278272) (w 0x64e09b8192831f 0x13220c8c1370321 0x4e411244c98852 0x1ede21487b6844b))) (q (q (w 0x11b2267c429099d 0x1094228446d884e 0x11ae213846a88a3 0x13da3ccc1370f31) (w 0x107421f44f78762 0x12de21084b6887f 0x83a25ac4210969 0x4c4106420f8262)) (q (w 0x118e20f8462841b 0xe2a1c7c301071d 0xc041c6438b8602 0x4be0978152871b) (w 0x105a0a9c2fd0631 0x107440a41338266 0xcf618d833c8633 0x231220bc1310f69)))) (q (q (q (w 0xbfc1a247b5826e 0x205632a8842868b 0x1e6a40cc13f1031 0x42c3bc479b878e) (w 0x143e28780029087 0xa288c5110005 0x142c00145098a12 0xe28680028a17)) (q (w 0x4f2286c5450279 0x152409e45458a8e 0x151e2be8306827b 0x11da183c581060d) (w 0x171423b45498b82 0x14d62f3853488ef 0x14ba296c5d90a59 0x16cc29b452f8b66))) (q (q (w 0x14c62bc85308a6f 0x161a29cc5790a71 0x177c2a645798bbe 0x15f62f085b68a9b) (w 0x151a284c5e10a11 0x174c28545478bc2 0x15fe2e9857e8a17 0xa28dc5c30a35)) (q (w 0x170c2a240038b86 0xc1e2e183068a8b 0x143a293c5a90a4d 0x16a42c1450f8b52) (w 0x14a62b685288b03 0x14422aac56d0aa9 0x4d400845118ada 0x5060a08010826b))))) (q (q (q (q (w 0x4209dc13b0021 0x4e40084137826e 0x4fe09f80108273 0x422b6c6830021) (w 0x1a6c00845838caa 0x16a634c80108b0f 0x422d9c69f0021 0x240a740118d2a)) (q (w 0x36006814e8013 0x4ca007c00f029d 0x1062099c41b0606 0x10a427b414f8846) (w 0x106e08788cc8833 0x4e227bc0d511d5 0x22c22dbc00d0012 0xacc17445c181be))) (q (q (w 0x171602781908b87 0xaac15381a70321 0x17662cf80fe8ba7 0xeda287c50f0aa5) (w 0x23c22a9c4d7100a 0xe9445345df81a6 0x128c1d384a68bc3 0x12440d7846e874f)) (q (w 0x6cc23645e78916 0x12ec481465589fe 0x1a5616c82f88d07 0xe4a34cc0970725) (w 0xc3c1eb469b813a 0xbb43c284d887af 0x122c0eb843d0d3f 0x2433b48a7891e)))) (q (q (q (w 0x1292462c00d001e 0x23ae10288cd8706 0x1e8a493c0d31161 0x9cc20b47a3840a) (w 0x14fc1e588f69253 0x24ae2bb82e891ef 0xeda496c7e507c1 0xf2c05783e1105e)) (q (w 0x2c42a9492f870e 0xa0c14288c48aa7 0x167c1f049318d6a 0x24b649684ee9267) (w 0xf7c24b845709d5 0x12541f044578bca 0xba227bc4ef09ee 0x82446d47718ee2))) (q (q (w 0x24de16984fe926b 0xeda47bc0af11ed 0x9c09a49398162 0x154e13785529277) (w 0x237228ac51509ad 0x24f61e580af0216 0x135a49fc0af076d 0x15dc2ea82e910ea)) (q (w 0x16fa43ac59b1006 0x230a231c4630b02 0x14fc29d87830ade 0x250615684ee8b7f) (w 0x250e0fb82c505f1 0x13ea4a2c0cb01f9 0x251e26186558caa 0x13da4a4c4a909c9)))))) (q (q (q (q (q (w 0xf8227bc3f501aa 0x132a4a5c0d307ea 0x10f4245494d8492 0x13ec4a68500929f) (w 0xdf448382ea929b 0x241e246848b03ae 0x15d42fa87d10f3d 0x1e7e245890706fa)) (q (w 0x1e7a462c6b51189 0x2314222848b06d6 0xab416e82e10d52 0x119448b85010982) (w 0x1e7e1f7863707ce 0x10fa2c7c58f0719 0x101c18a417382e6 0xeac4504407880a))) (q (q (w 0x13aa483c94d1143 0x10f444149178bca 0xa9a4a8c4d309d6 0x80417c49538486) (w 0x17d431b82dd12ab 0x48c09081190d52 0xcd424645f58206 0x17d430b4957891e)) (q (w 0x136411b84b68beb 0x2bc32b44b789a6 0x5cc26b49598c2e 0x49c17c417389a6) (w 0x151c2dc817292b7 0x15fc2d2840082e7 0x49c10082fa92bb 0x13bc3e5840e92bf)))) (q (q (q (w 0xba43e9840e92c3 0x24ae49585b492c7 0xcc621d83310869 0x89a4b2c249099d) (w 0x259e15582a90482 0x9423eec7dd01f9 0x81410f86a504de 0x25ae07282a892d3)) (q (w 0x179a4b6c3170865 0x25424b7c3090886 0x125a4a8c5e50f06 0x20b44a541338266) (w 0x87c12f49718a7a 0x25d613f82f492e7 0x59a2d8c5b10821 0xb621a8433005a))) (q (q (w 0x99c132823f0451 0x25e61de84e492ef 0x10ca4bdc44b0629 0xd5c3b7497d888e) (w 0xad4174476f8756 0x260615a82ea92ff 0x260e262827b09c5 0x261626282cd09fd)) (q (w 0xa941548099044d 0x43c05788c0844f 0x262610e8266930f 0xa9a4c5c27b09c9) (w 0x14024c6c2cb0422 0xb84462498f85c2 0x294061499185be 0x262e25e898a8187))))) (q (q (q (q (w 0x18da4b7c33312dd 0xf9c1f784ff1322 0x26560d984fe9327 0x3f24cbc4691189) (w 0xc3c1e94999815a 0x87c153499b8612 0x12f410c84a4933b 0x13ac1b58882933f)) (q (w 0xfb42d585e3081a 0x220e23384fc881b 0x1a6e250869b0945 0x13da4d0c2c505e9) (w 0x110435c44f78576 0x162418281529347 0x11c0448511068a 0xed41ef83e10042))) (q (q (w 0x118448b4021876e 0xf1c49c40478b5a 0xc164a383148113 0x24022c4c095054d) (w 0xe1c01049018486 0x103648e840c8043 0x103c2d689510b5d 0x10362ea840c922f)) (q (w 0x15242e3857d0265 0xe1c23c84ab081a 0x136424082ec8267 0x15263c7840e8903) (w 0x9422bec30b0811 0x2e4080478f892a 0x8b61168416923b 0x105e2c085cf0969)))) (q (q (q (w 0x24e63bc858b0949 0x1de24a3c43d0871 0xe7420b49518a86 0x8ee27884eb0476) (w 0xc5c134888f0871 0x2c425d83b909c6 0x105e356861707a6 0x21ba447c4a91281)) (q (w 0x112c2f3486f86ee 0x265a4a0c31506f2 0x12442f384bd02fa 0x110448184e70916) (w 0xddc3418940932f 0x1df42da4997932e 0x26960be84908efb 0x8324d3c30907ad))) (q (q (w 0x114c2a8829b0f72 0x17c1f1800308ba 0xe3d680df016e 0x234202fc8f10d49) (w 0x37c3bc80030116 0x111445e40038f56 0x15462c586a48117 0x16ac401859d0041)) (q (w 0x25b41da4021881e 0x103c2d589a31006 0x1ac40a788e7070e 0x162e35686af0d76) (w 0x171c1ef8459092d 0x12ac20681330b3a 0x1ac42c586bd10a2 0x1abc35d83870d7e)))))))) (q (q (q (q (q (q (q (w 0x1ac446a86b90d5a 0x24e435241338cae 0xf4c20b80af0976 0xf4c1d186ad0c2e) (w 0x16d42af854312de 0x268c20785ab1006 0x195c35781330d72 0x1ae435a89970d62)) (q (w 0x1ad44cb440d8266 0x4cc35c840d077a 0xa9c44784a4881b 0x185c0578968882f) (w 0x32c06f86a7082e 0x87c00186a6882f 0x12a429084a500ce 0x1a9405b84eb0a16))) (q (q (w 0x3fc07e834308a6 0xe2420b83e311e2 0x124c33a86ab0706 0x16d428c855f0a86) (w 0x16b42f285ab0b3a 0x87c4304003881e 0x114c35386a509e2 0xf7c06580df0172)) (q (w 0x1adc00188d1076e 0x16b4401859d0bca 0x1af4428840f0b56 0x195c35686b1081a) (w 0x235409986af0d7e 0x1272001c6570d62 0xa9c22c80b7840a 0x16742e386a707be)))) (q (q (q (w 0x16ac06588e501be 0x173a099c40f11a2 0x239c09943438b02 0x1ab435d83870d6e) (w 0x1542099c6af0cae 0x81405785570ef2 0x103446683b6881b 0x138c1348617015e)) (q (w 0x16ac4d185431006 0x239c25c840f0b6a 0x2bc4b48910881b 0x37c46b44178c2e) (w 0x221a290c0cb11ca 0xe0c13084a504d2 0x3f41f086a5014e 0x1e0c20b852111e2))) (q (q (w 0x16bc2a1855f0b3a 0x214420785b50b56 0x1ac4099840d0d7a 0xc35786570d5a) (w 0xe358865711aa 0x104c269832902e5 0x23fa099c5ab0baa 0xc7c21c417382ca)) (q (w 0xfb4357440d82ca 0x105e00186b10d7e 0x243a290c1770871 0x17322a8c2ad05ba) (w 0x260c0b345578b32 0x122c0bb81af118a 0x16bc209836b0922 0xc5c18f83b50ffa))))) (q (q (q (q (w 0x162e2208433086a 0x173618784651299 0x16ac4018959076d 0x23122e7c36b0826) (w 0xc5428084c708ce 0x111422189911326 0xfbc31b83e70d6a 0x264c26388c48c2f)) (q (w 0xc6c0bb81af062a 0x10cc248848b086a 0x162c2e785cd0c2e 0x105c1f386b50d72) (w 0x1ab41c386b10006 0x239c0a786af0d76 0x25f22c5c6b10d5a 0x5dc0b345cd8636))) (q (q (w 0x23c4053890c8b9f 0x23940bb817d01fa 0x19d61f384ff1326 0xc54462831b0a41) (w 0x119c33a84bf0982 0x185c35a848b0922 0x23940ae805e8a43 0x10e425f84ff1326)) (q (w 0x14841bc835f062a 0x195c35683e70d6a 0x4cc35e405f8c2e 0x154427f84a90972) (w 0x104c1b5849103ae 0x17c29d856f0b56 0x1ae423c879f0c2e 0x162c1f386ab0d66)))) (q (q (q (w 0x18dc1f483eb082e 0x1abc358800307de 0x12e4454899280bf 0x1abc2c5841710a2) (w 0x17c1de86b10006 0x17e187846c8007 0xed2099c387076d 0x17d420b4521870e)) (q (w 0xe35886b90006 0xa9a20bc4ab0fe1 0xe1c46e45518f66 0x20bc1dd458b815e) (w 0x2bc08045f587be 0x18de26284e48c2f 0x156a33ac4c509fd 0x130427f46a7815a))) (q (q (w 0xc541ad848a8d63 0x1ade14284e68d67 0x133226ec4dd0915 0x25c09a46bd875a) (w 0xffc47446bf8052 0x1b5c1e586188f3f 0x214613a86d68f73 0x21861e7827512c5)) (q (w 0x223e06b80db0a21 0xaf4174823709dd 0x7640ed850c846f 0xad43df898083b3) (w 0xabc13882e883b7 0xaa412082aa84e3 0x3c0068678857b 0x179c36947bf8d9e)))))) (q (q (q (q (q (w 0xc2427486d108e2 0x129246ac3330672 0x13fc00582410726 0x1efc1b484c1068e) (w 0x10e40a781630392 0x7b424581af0866 0x1b4442684750d4a 0xcbc19c830b0612)) (q (w 0x11c436848d78666 0x1b6446b88e58da6 0x173a46ac3e711aa 0x1b022e7c0270392) (w 0x16ac154859d1216 0xcfc1a3840f00a2 0x13e43618369022a 0x235c0f881c9038a))) (q (q (w 0x124424586590d92 0xce418483bd0bce 0x1a9446a8333065e 0x1b4423886d308ea) (w 0x1b2c19783390872 0x12442e7843880a3 0x13e636884710da6 0xda246ac1f10399)) (q (w 0x110427c848b06aa 0x1b4423886d3134e 0x90427f85e686ab 0x7540f3800d085a) (w 0xd1c02981d110f6 0x21143df436586ca 0x19e4222842d0436 0xda4039807109f2)))) (q (q (q (w 0x1b3c25284a106ca 0x11c436984750d4a 0xfb448b43658da2 0xfbc46844f98956) (w 0x1b0431c80df108b 0x13fc3df82cd05be 0x44c27c86d908ce 0x1bc2e785f7091e)) (q (w 0x1ebc27c86d88b9f 0x7cc24386c3120e 0xd1c02981d103e2 0x58c36b85cf06d2) (w 0x10cc21d8441088a 0xd9436a814f070e 0xc541d583ad0746 0x1b2c36386c906aa))) (q (q (w 0x11c435286d30cb2 0xef436786d108ea 0x43c30c405380a2 0xeb41d184a086ab) (w 0x1ae03581d286cb 0x1a922e7c0af0c31 0x9043df48d788e6 0x10e40a78163094a)) (q (w 0x121423388370866 0x1a943b788a109fe 0xc541d183ad08ea 0x14c367805106ee) (w 0x228636884710da6 0x110436b84ab09a5 0x1b540a78433087a 0x239e36884710da6))))) (q (q (q (q (w 0x37c485845d0535 0x10b424481d291d3 0x24360f381d0920f 0x10e40b187b50f7e) (w 0x1ed641b86cf120e 0x1ed403880730cf1 0x23a436082190446 0x239c1b284a5040a)) (q (w 0xe8c1d684750d4a 0x1b3c0288377062a 0x228436c83ed0a32 0x16ac2ce85af0f06) (w 0x44c1b584130b6a 0x1b4c365837b0bee 0xef4368805308e2 0x241c21c40538cb2))) (q (q (w 0x1ed643b848c86ef 0xe4a029c0530d91 0xab42a048778746 0x179c36a84ff0a42) (w 0xc3c1d583ad06ca 0xf4c0298317077a 0x7c4218842f0d86 0x1440e881d503ae)) (q (w 0x1862218c6c700a6 0x63436080df0836 0x1b2418b83550862 0x14c363807106be) (w 0xd5647286cb0cb2 0x1b42218c24109fd 0xd561aa86a508ea 0x1e4a2a0c05107a5)))) (q (q (q (w 0x24841e848a19022 0xeac3b7831506b6 0x11c436980510d9e 0x1441eb48e78da2) (w 0x23a616f84fe87af 0x1b6431c84670f7e 0x1b52483c3ed07de 0x16ac401852106ca)) (q (w 0x11142158907081e 0xbac0eb83658922 0x11c43698317077a 0x14c36886c7063e) (w 0x10ae1d688e70d92 0x81411182970d81 0x103c36a83db094a 0x200c3e88521076a))) (q (q (w 0x241e2b785750ac2 0x241c175842b10c5 0x1b4c18b83bd0d96 0xc7c33c86c708e2) (w 0x1b241aa80530da2 0x14418a83a3075a 0xd9c0e9442b8d9e 0x218e0f88491085e)) (q (w 0x1b4c18b83bd06c9 0x1b44363831f08e2 0xeb447386c900a6 0x79c27f846e86cb) (w 0xc541d688e706ca 0x11c436986cf00a2 0xd9636884750d4a 0x92c27c821b0da9))))))) (q (q (q (q (q (q (w 0x79c13486d90f7e 0x123c4538503088a 0x1b2c15683650916 0xc7c33c83bd0856) (w 0xeb41d788e70d92 0x1b0c3678051062a 0x1a9423886d310c6 0x14c1aa86d108ea)) (q (w 0x144086861880a3 0xf5c32c88630d86 0x1b4c23a86a500a6 0x14636b86d108e2) (w 0xd921aac35f00a5 0x138c3658245024a 0x1efc4908465098a 0x79c029831f03da))) (q (q (w 0x7cc2fb81f10d86 0xd5402884410922 0x11c436984750d4a 0xc3c2a040538da2) (w 0x14422080530bce 0x1b4423886d306aa 0x14e057883a80a3 0x103a1aac1f303a5)) (q (w 0xe8c34c436587ce 0x10ae3f083de87af 0x20bc1da44f9881e 0xc2c1ec454187ca) (w 0xd0c25b430b87aa 0xf560fa86948687 0xa9a1ecc8d70da5 0xb5417b44b78446)))) (q (q (q (w 0x1a5603781d28bcf 0xa92352c1590399 0x123a3dfc2a90132 0x47431a47e1835a) (w 0x10f40a88558823b 0xbb2417c4330876 0x25409c47f38fe6 0x218e3c184d49077)) (q (w 0x992453c18d12cd 0x4d40ea48d782c2 0x9ac3f948e7826e 0x241e19c84388fe7) (w 0x13fc27e835b0811 0x2446104849a921f 0x268248bc84b0ea9 0x147402a493983ee))) (q (q (w 0x12ac26a40558a16 0x12943a1451d8f06 0x25662208434929b 0x145625583cf0a29) (w 0x122a483c31b120d 0x2e41db49638896 0x25a615f864492cf 0x1be432e81130bf5)) (q (w 0x25be1ff840e92db 0x1c0a4bec0b90ab5 0x161a4c8c60903de 0x264e3a8800d0012) (w 0x265e0f481e30011 0x26a60f481e30b6d 0x1b9c00680090cf9 0x4dc09a81cc8cfb))))) (q (q (q (q (w 0x24ea4d5c00d0012 0x24ee0e881cd0096 0x24ea33ec00f0cf9 0x3c4d549ad8f7e) (w 0x26b64d682a89357 0x342c149af830e 0x19a400786690012 0x26ce00786809363)) (q (w 0x1bf40c3818d0012 0x2400689b2936b 0xe9c3db49b38dfa 0xd6423749b78946) (w 0x135a1acc48d0922 0x69c15349b98a92 0x91415249bb8556 0x5f40bc81cc937b))) (q (q (w 0x27061688226937f 0x132a4e1c3a50725 0x21e41544885910a 0x8fc4de49c5830e) (w 0x132644284c8937b 0x22161f683ef0ca1 0x221432183ff0e71 0x272625c84fc938f)) (q (w 0xbda2cbc5970265 0xd6c23649cb8586 0xa8a4e6c4ff09fa 0x7a400782c3042e) (w 0x23324e7c1c703c6 0x271c42a48cd8952 0x271e14282fa90ab 0x12de25b809b0949)))) (q (q (q (w 0x74a4e8c16303a5 0x26c24e9c0250052 0x10224eac1ed03ce 0x275e1d8840706ae) (w 0x276623a81610005 0xa9a4edc17d0919 0x90c12488c9009e 0x6ac0d781cc93bb)) (q (w 0x74c026819293bf 0x5e40a189bf13c3 0xb2417a49e382fa 0x119c0bb89b093cb) (w 0x14024f3c48b0922 0x12324ebc4fd13ae 0x117433549e98882 0x14642ce829907c6))) (q (q (w 0x35420885b50b56 0x46c332866307de 0x18d4156836b0be6 0xb4432d865d05c2) (w 0x119c1bc89d705b6 0x175a08dc37b0cd2 0x1df420749eb8b8a 0xa0c308865d0246)) (q (w 0x138427183bd04d2 0x276a3bec3e7098a 0x113445484e709e6 0x1dbc22689a493b7) (w 0x13cc24549ed8cd2 0x276c3b789ed09c6 0x1842279c44d0cd2 0xa144f249db8246)))))) (q (q (q (q (q (w 0x27be437849093db 0x139c0a781790869 0x27c648184b9089a 0x27c44d884c51205) (w 0x12440eb877c93e7 0x1df6334876f0cca 0x27cc3be84f31361 0x269427144f38882)) (q (w 0x53c4f384348efb 0x19aa4f3c77d0972 0x27de32b89f588ea 0x9a427149d593aa) (w 0x104c2da857705d2 0xa1427149f98246 0x13fc15689f90cba 0xc5430886650986))) (q (q (w 0x19a44ea848d08ca 0x279c199836b077a 0x13cc22089f31362 0x13fc12284e293ab) (w 0x110427989d5098a 0x27561bd812889e7 0x20ea1bfc37f0629 0x97c132807100e6)) (q (w 0x275424749e783a6 0x27e61f6866293e7 0x27ee31a81190c21 0x19b24fec4490869) (w 0xf2c2a949ff88e6 0x28061f385008aa7 0x123a32bc9ff0cad 0xb84281411b8236)))) (q (q (q (w 0x9fc27349ff880e 0x1cf41e289169407 0x1e961e287a4940b 0x1e9431883c70e89) (w 0x1e863d0871a940f 0x28260f4827d05f5 0x282e50387a10e4d 0x18aa506c24304bd)) (q (w 0x1d0a507c73f078e 0xbd2508c62f078e 0x732509c1e305b6 0x254114404d809a) (w 0x26c2114c26504be 0x74a50ac2d905aa 0x7dc4d8404d809a 0xa0c4d84a1783fa))) (q (q (w 0x2c43084a19850a 0x4cc2ab849c9437 0x5ec0e94557870e 0x11341ac4a1d82fe) (w 0x28860828998943f 0x288e1de84e71415 0xc4c21283d309c1 0x20ea186c30d0852)) (q (w 0x289615382a9031a 0x1ebc2f981250cc9 0x814254824a824b 0x3b414b84ef0142) (w 0xaec29a85630bca 0x92e2e786c68143 0x25b22e7c4c70629 0x1e943d047af824a))))) (q (q (q (q (w 0x16de00785b68f43 0x249a1bcc37912c5 0xc042c747a5820a 0x249e1e389868b1f) (w 0x287a4b6c14b13fd 0x52c46349878286 0x2f400380be918f 0x2fe11184b6817b)) (q (w 0x2182111c00b114d 0x6ac23644b78246 0x19f6373867c88db 0x1b9e1d384cf0945) (w 0xbd2430c2bf0fbd 0xb5c17a48a7851a 0x64a513c27913ff 0x28a60e6804d0356))) (q (q (w 0x28ae4d5827905e9 0x2312516c15103a5 0x2222517c27d04f2 0x109c24648898f06) (w 0x62409f4a31884a 0x28ce10a82211366 0xcc621a833108a1 0x28d621e8317107d)) (q (w 0x184251bc24909c5 0x90c1304a398242 0x285417b4a3b89c6 0x239e00788e6947b) (w 0x78c0f48997001a 0x3400785b2932f 0x1c6a51fc7550012 0x1d0c520c72b0266)))) (q (q (q (w 0x291625587289487 0x1bc0944a478e4a 0x15262a484d89493 0x39a08dc4670235) (w 0x1f942774a4b8126 0xcec01d47e59296 0x16e1ae805a9297 0x26aa1aec06f00f1)) (q (w 0xa8a526c2c50586 0x293e00580930322 0x26da43fc1fd10fd 0x119c28049b7843e) (w 0x294e1e5861094a3 0x295623384c91105 0x1d6252bc02b0175 0x29663aa87510956))) (q (q (w 0x16cc3f384ab1325 0x2964004800d001e 0x34007813a8fcf 0x16da52cc4230012) (w 0x3c09a4a5b8422 0x297e0f189a094bb 0xbd22b5c5450ad5 0x2bc0994a6183d2)) (q (w 0x33c066851094c7 0x33e1b98410819b 0x29960fa81fb14b5 0x982533c21f0549) (w 0x29a610f89730052 0xa40ad8a5b04c1 0x29ae0c381cc82b7 0x4ca264c4c909f9))))))))) (q (q (q (q (q (q (q (q (w 0x17c2654a6d8796 0x91c02fc9cd0992 0x9c01282648997 0xcd419984e6804f) (w 0xc7618e836894df 0x29c6155804b10f1 0xa92539c15f03a9 0x6b40264a7194e2)) (q (w 0x29de0b0825e94eb 0x984132815d14b5 0xf8446684ee94f3 0x103c3e58568919b) (w 0x29ee35e84e68f97 0xa142248a7d89c6 0xf2c058855894ff 0x824128455984de))) (q (q (w 0x26f44df8a589503 0x9ec1408a589507 0x2a1e16682a6950b 0x18a4006800f0c29) (w 0x42544c6290012 0x1d2c007800d0012 0x3c00481368023 0x84e109825e9517)) (q (w 0x42546c0d10c85 0x121c2714a8f88ea 0xb2548c2f509fa 0x2a3c462402d8882) (w 0x17ac4138a91098a 0x23122f5c2f503ee 0x4dc008847511aa 0x3c0068009026a)))) (q (q (q (w 0xb5c16d84d1122e 0x13d445e4a8f8bd6 0x2a3c2f5844d09c6 0x22f625c84e28bd7) (w 0x24c2546c0df1519 0x4d409b88d508ea 0x3400780090022 0xa14141842708ce)) (q (w 0xb2415248d58bd6 0x9fc0db802c9263 0x17ac141828514b2 0x2a4651889aa951f) (w 0xa0c54788c503e2 0x27a2547c5eb050a 0x235646a8a8f03ee 0x2a3e31086a70d8d))) (q (q (w 0x2a4e05c80ad0c41 0x1a3a54ac4750e61 0x2a5e006800f0012 0x3e407a804900b1) (w 0x16606f89988093 0x3d606a80df0c69 0x1b7a4ccc0d30c75 0x2a6630d865b015e)) (q (w 0x1802125ca930495 0x2a5a300c10b021e 0xb5c17b4a938e7a 0x264e0078992952f) (w 0x124254dc4750eb9 0x1e2c5104a9d86f6 0x2a7e05c82528f17 0x1892550c0d11441))))) (q (q (q (q (w 0x4341744aa3821a 0x112435b4aa584d6 0x2a9e23887408d6f 0x293c09a4aa98e7e) (w 0xa4124814913ba 0x90c123825f04c2 0x774031877e8053 0x24461c3891093bb)) (q (w 0x83425a85550ba1 0x12a44bc44b58466 0x13822aac4ef081e 0xbe22e8c429084a) (w 0x95c0e6497983de 0xfd43f24aab854a 0x87c25247e5857e 0x2abe0fa82f8955b))) (q (q (w 0x2162449c1491125 0xee426c81710032 0x200c3c182ed018e 0x16ac2d785770a62) (w 0x12dc20782b10b6a 0x104c29685ae9563 0x1004052834f018a 0x223c28285a70a46)) (q (w 0x34406d80d701be 0x40429d852a8803 0x100400c801f018e 0x21d41db83b9072e) (w 0x2bc55883e70e72 0x37c396870b0d12 0x100608680d701b6 0x7c1c7888f0b21)))) (q (q (q (w 0x200c08083b70772 0x105c174856f0a76 0x2ac420083f7056a 0x1cb406d80d7021a) (w 0x2bc06f86890e16 0x8f429680c4871f 0xabc13887f10ae6 0x1c6439580af071e)) (q (w 0xe3e3d0810d01be 0x3f405387f504cd 0x15bc0bc853b0ac2 0x8ac1578271051e) (w 0xa261728289021a 0x148c19580a50191 0x10c28885050b0a 0x1f4407f82990826))) (q (q (w 0xfa429d85610a5a 0x15cc2ba83ef07d6 0x43417484b70ade 0x1fa2064c0ab0152) (w 0x136c147832902d2 0xfa427f84a9048e 0x103c20983e707d6 0x15cc2ba87830fa2)) (q (w 0xabe17284d104d2 0x9a41f3888709fd 0x147c0f080668803 0x1414284850d03b2) (w 0x242c05480ab008a 0x150c2ce80fd01fe 0x43420785b50b56 0x141403286ac80cf)))))) (q (q (q (q (q (w 0x2ac02e850d03a6 0x3fc0b481790152 0x91c2a1828f01fa 0xf9c20084ff0bba) (w 0xabc17681d700ce 0xab415a82b10e52 0x43417284d104d2 0x196342871d0e12)) (q (w 0x19417480c90ee5 0x1c74342871b0e32 0xa243d0810d0e12 0x1962688269071e) (w 0xe4346836f0f29 0x149428d8545060e 0xc0415982b1014a 0xe841968019010e))) (q (q (w 0xba4176841d02e2 0x31c06283b70772 0x1ff42b784d909ae 0x14fc29d87830a5a) (w 0xa2403280af1162 0x134413487a1071e 0x92c49a4039821a 0x11c439140658d8e)) (q (w 0x5844ef40678e42 0x3260ab81d2810f 0x37c0abc06301fd 0x5c60d989ac82d3) (w 0x7661fd83f70b09 0xa9a0f0c16311fd 0x92c3304289842e 0xe3e0c68a70855f)))) (q (q (q (w 0x18821fdc0e30f9d 0x15340974401821a 0x64e4498192825f 0x74226dc3ed0821) (w 0x1cc435450980e2 0x147e03887ce8a37 0xa642a2c0df0e31 0x1104271454d8ac2)) (q (w 0x1fc60ac89fc8b4f 0x1fd64f481ab06b1 0x1a1a443c723106a 0x153247fc1ed03ce) (w 0x1c6222ac2b508aa 0xad422a84f107da 0x45417485710bca 0x15bc38d86f5056a))) (q (q (w 0x1bd420082b505d2 0x11a40f6868688ab 0x250443789210922 0x169c41a84bd0976) (w 0x1c8c22a8269101a 0x1984274871f08e2 0x12bc1c544558e42 0x223c24c849d0b22)) (q (w 0x2cc05a845b01be 0x171c5408295052e 0xba42b787ef0ac2 0x10044338209056a) (w 0x1c9437a86850e12 0x1b7c39084550d8e 0xfc41c6438b8cc2 0x14441f183e50b22))))) (q (q (q (q (w 0x2cc05a804308ba 0x16743bc87ad0532 0x10e06f853b0ac2 0xe3625383a70725) (w 0x1de21f8c15104a9 0xc9c2c744558496 0xf84277839d08b7 0xfb4207841106de)) (q (w 0x1c74037871b0bfa 0x17942d58297040e 0x14f429d8563105a 0x37c249805d0f5a) (w 0x24b21b7c6610e32 0x129c25183830952 0xdac2168490873b 0x16ac0f8841103a6))) (q (q (w 0x1c8423880430e46 0x1a1438483ed073a 0xdbc38d80df0926 0x1b1c36f86610e32) (w 0x22b442140438716 0xe5422d436f87da 0xf8420784110692 0x1fc41685ab119e)) (q (w 0x1eb43e7853d0a76 0x1c7402e807100e6 0x11521cac3ed01be 0xe0c1f085a30a86) (w 0xd621cec0df094e 0x74c443842d051a 0x1c8c0f8882703a2 0xe541ce872108e2)))) (q (q (q (w 0x124c274871b07da 0x10c15686610e32 0x2332021c38b0dbe 0x1a1a1cac5e5105a) (w 0x1740e9439d85b2 0xd24229834488b7 0x13c405980b5008a 0x1de43d688cf0822)) (q (w 0x145c2d087d10bc6 0x37c14b85670ac2 0x11c4390404587da 0xd160f880668167) (w 0x74c0c281510a0d 0xb541ce445d83a2 0x1c9c4c38129073b 0x9a4137882705f6))) (q (q (w 0x117402e806f0ab6 0x198427486210496 0x11c439186c70412 0x1b7c39283450e42) (w 0x1c9c505803488bb 0x74428288870a1a 0x10403080d70a5e 0x1942fe855d00ba)) (q (w 0x9a40938a81151e 0x1c8c0f8882705f2 0x1884125872108e2 0xaec15c82b70c82) (w 0x1c74384845d055a 0x82433084e90d0a 0x18636f86c70e4a 0x1882021c38b0086))))))) (q (q (q (q (q (q (w 0x198438d8065821e 0x1392021c04301af 0x136a15bc4bd0506 0xc9c2bd445d86e6) (w 0xf41d080810036 0x103c20884ef06a2 0x3bc07680ff01fa 0x14dc28b87d10bc6)) (q (w 0xffc14b85670ac2 0x1c6200dc2bb01a2 0x1a1403286c7008a 0x16042298476807b) (w 0x1e842f283730476 0x1f741a48327079a 0xfb445b836f0a7a 0x1c2438c80df08aa))) (q (q (w 0x188403281b70e3a 0x256a022c6610496 0x1142fe808183de 0x6c320803d055a) (w 0x1c2438e868500ca 0x1f7200dc4930cc2 0x6a01ec0df07da 0xe2c36f8043040a)) (q (w 0x19841c5806500c2 0x8fc413401b8e36 0xb8434340438482 0x255c203404585be) (w 0x19c030c4670a02 0x56451443278e3e 0x74c1b3843a86a3 0x13ec25f886e86df)))) (q (q (q (w 0xd442478957080e 0x1c621c5c0670e3e 0x15bc29d84558ef2 0x1b1c0eb826b05da) (w 0xe2c02244778cc2 0x163a022c01b0e52 0x9442078207079a 0x20b43ec85ab07c2)) (q (w 0x14f429f853b0692 0x37c3bc88b70fba 0xf9c20387190642 0xc9c34384c109fe) (w 0x1b7c38f871d0716 0x1ca438d80450926 0x1884135824b0036 0x92c23b86c70dea))) (q (q (w 0x1b7c37a86210cc2 0x14ec2b78aa4808b 0x190415980d11442 0x1b1c36f8621008a) (w 0x20d2022c6610dea 0x119c34342078166 0x157428b84548643 0x9ac02287251502)) (q (w 0x1b1c36f86210496 0x198420086610dea 0xdac46140458dea 0xe2e25c84fe864f) (w 0x1a1a1e6c24709fd 0xbd414683cd13c6 0x11400d872905ba 0xc864f18320879b))))) (q (q (q (q (w 0x10062da851910f9 0x115223bc9e10399 0x282c20785b50a86 0x19438d83e70496) (w 0x94c0a88a2880cb 0x14fc25487d909f6 0x92c1378aa10f16 0x190406886211416)) (q (w 0x1141a286c7079a 0x1c9c36f801b0e52 0x1c6c36f80650cc2 0x235403340658cc2) (w 0x6c394804500ca 0x11623a87208037 0x1e4c230836b1241 0x139c25483bd09da))) (q (q (w 0x19639188350b4e 0x1e4c25483bd1205 0x1244230836b09da 0xd16391883513d2) (w 0xd6427383ad118d 0xf3639188350b4e 0x6c22ac0450d59 0x21341ad83148037)) (q (w 0x1e0c42d4499891e 0x136e1008a9c895f 0x892276c28305ed 0x12fc27f4225813a) (w 0x12661d584988a0f 0x1c641f680df0729 0x151414b45118dbe 0x15842b88511040a)))) (q (q (q (w 0xad408a82e90ade 0x1ca433086df0e36 0x282c09184168a23 0x1c94393871b0c42) (w 0x1b7c39482b50a22 0x1a1a288c72710d2 0x25ea29bc27b0502 0x11a6247849108d2)) (q (w 0x11a41bec37d06fd 0xa54046822c86ff 0x1f44032422d8532 0x14dc2b885750bca) (w 0x1c6c0eb81e705d6 0x144436f8729056a 0xd12032c4790036 0x15c42ba85e50fa2))) (q (q (w 0xf3214ac2b50e36 0x19414a82e904d2 0x144436f8729056a 0x19c33084790d5a) (w 0x19e0b089e680cb 0x17a437a804500c9 0x1882032c71b0dea 0xd8c0e940398072)) (q (w 0x1c9c01c86de852b 0x121c27e40398cc2 0x90c120814f0f86 0x79c0f68687042a) (w 0xe40b0806704be 0x91427e40398036 0xe9434c4345848e 0x85426084a504c2)))))) (q (q (q (q (q (w 0xe601c8722879b 0x11a6247895713ad 0xe603280390de9 0x144620883ef0e31) (w 0xacc17485750fa2 0x137c1b5896d0c82 0xc84246848f12ae 0x9a413d853711fe)) (q (w 0x260a190c01b0dbe 0x6c39188ff106a 0x1c8c190801b00ce 0x19437a871b0072) (w 0x101a01cc6ad0166 0x206c45e838b0672 0xc860c088fa80cb 0xe229bc33f06d1))) (q (q (w 0x1bd438d85e9008a 0x904122825e8073 0x153623a86ac8a8b 0x156e1f688ad02d1) (w 0xd4c01f81a300a9 0xa6427880a90156 0x14642f288cb01de 0x16d42d685430a72)) (q (w 0x18e201fc0d10576 0x143c107405584da 0x1db41f687368157 0xd4e0c383588347) (w 0x126a0eec1dd10e5 0x6344b5449b870e 0x14e623a86048a1f 0x24006813504cd)))) (q (q (q (w 0x7522c7ca5b001e 0x111454e459180e6 0x123c02d80788bc7 0x3822f4c37b00da) (w 0xaa2070c50b0a66 0x74a285c1b30356 0x17942aa453380e6 0x155629d85ab0a7a)) (q (w 0x1a6617e83010775 0x5440dd81d30005 0x2aa0ddc1d700ba 0x17fa046c131011a) (w 0x113424840ab80c6 0x1c7603989d08263 0x103c209837103b1 0x2e440388f083b3))) (q (q (w 0xb062b582c08f17 0x61c00184750ec1 0x1e4e038887a8ad7 0x201e0d981ad13d1) (w 0x1cca1f8c7d907e1 0x17448e484388e2 0x216e0fe8a1e909b 0x219e4d081a5113d)) (q (w 0x195a434c0d3115d 0x19a410889a9142e 0x21ce22484388caf 0xf4a443c3c70c39) (w 0x139427183ab0672 0x223e1f685968673 0xdec22681ff0921 0x61c0f281d0915f))))) (q (q (q (q (w 0x21b44288618918f 0x21b4448861c90a3 0x15261f6854890db 0x283a448c24b1435) (w 0x74a466c00308ea 0x2a2a47dc1eb02aa 0xfbc456490b801a 0x123c399492d8bbe)) (q (w 0x11cc220866c926b 0xb441668a929283 0x25ae23a86fe92b7 0x1c3c34983ef0041) (w 0x251a4b6c75d0c92 0xfbc4344947862e 0x25ee3a8899290d3 0x97a4c9c2d114a1))) (q (q (w 0x2686004800d026a 0xc4418984090ff5 0x1d9c1f687328623 0x18341f685fe8627) (w 0x27464fc86728c1b 0xaaa4a9c2cb12a5 0x25724efc5b71216 0xfe42c2495d8e5a)) (q (w 0x6e417543f987fa 0x14ec2b1856f0532 0x57411443fd8a7a 0x6fc0e081da93c3) (w 0xad406f83fd0f5a 0x108420e84d283b7 0x108622084e687fb 0x134e38c80b90d91)))) (q (q (q (w 0x1f6a4fcc95309c9 0xaa20dec53f037a 0x3941fd418b8316 0x1400380e687f7) (w 0x1cc41e2896c8fb7 0xb3c0c5496d8ebe 0xb3416889de8317 0x27f612185b693bf)) (q (w 0x3a6002800701d1 0xdd24d0c5b71341 0xc8c1f5857f0b1a 0xedc1dc840f072e) (w 0x1ff42d583fd0d32 0x1e5429f853b0f06 0xdd606f83c50ef2 0x4da0ffc1ff0bc5))) (q (q (w 0x163615288231246 0x178e07280e30d1d 0x286e13683c509b1 0x193a50fc2cb0d0d) (w 0x1124271405580aa 0x2400785a894a3 0x1c443f44a71801a 0xd623f4c6970e9a)) (q (w 0x1cc2545c48d0366 0x128a547c76107da 0x138a112c4a1044a 0x42431e4a9d897a) (w 0x2ac61f7863c9543 0x242a559c1b30919 0xb6c52a4ab5834a 0xaac162890a956f)))))))) (q (q (q (q (q (q (q (w 0x34407f4ab9854e 0x1d6c46a875e9577 0x7dc52c4abd8ec2 0x42408985f0957f) (w 0xb6c16b8a3e8be3 0x52416b89cc9583 0x2b162db838c9587 0x2b1e12082490945)) (q (w 0x2b2637887ad0ce5 0x13fa4d0c00f1341 0x80a1e6c4c1079a 0x17ca565c1450292) (w 0x232a08ec5f1023a 0x42449645f18212 0x2b3626089cc925b 0x208c0734acf8292))) (q (q (w 0x25b43904ad1854e 0x193c1e2855a92db 0x156a569c6510c76 0x7dc17a455b8226) (w 0x2b5e19c84fe95ab 0x43c30e4ad9898a 0x4544ed4adb822a 0x2b761408a5093b7)) (q (w 0x2b160078a591589 0xdc41a7839712b9 0x14ec2d58413081e 0x2ac2ff893d0202) (w 0x1a2a4aec70b015e 0x1a2e007800d0012 0x43c2f781f51511 0x22f41144adf8226)))) (q (q (q (w 0x193a114c15d0892 0x982570c73710d2 0x299415388231496 0x299617a82f70252) (w 0x27ec08781090c1d 0x2b8e0db86b893f7 0xbdc17a82010251 0x11d4434873095cb)) (q (w 0x2bc3904ae79416 0x19245738ae98c56 0x2b8a573c9f508ea 0x27ec573827f0bd6) (w 0x10e404a8a568bd7 0x5dc0bf826504be 0x18c2c5875c95cf 0x257439b4aeb8c0a))) (q (q (w 0x282c1e68aea92bb 0x18ac50584e912ba 0x2b8c0fb8011008a 0xbdc17a812715ce) (w 0xf3616e80eb08ea 0x1824aec74f14e1 0xb74008814b03ee 0xf3413c827d15c6)) (q (w 0x2af2008c5eb08ea 0x11cc23a84e909a2 0x184008866a80c3 0x285c336401188ea) (w 0xbe413c827d15be 0xb74008810305ee 0x464b584730bd6 0x1a2a030c127155d))))) (q (q (q (q (w 0xf3c37743cd8e5e 0x18de13d86368bd7 0x126a345c90b1261 0x1842f9449b8952) (w 0x5a42fe49319362 0xfb43944a7193ea 0x29c429d85ab081e 0x1a1c0308aaf8dbe)) (q (w 0x2a2403085ee95d7 0x2bb606f81691162 0x2bbe2078475151d 0x17e2578c53b0b56) (w 0x184579c10100c6 0x2bc4576867d1532 0x1db2575caeb13ea 0x2baa576c633079e))) (q (q (w 0x2bae13f82791416 0x1c243208169007d 0x1b7c31087290d0a 0x16d42a1885513ea) (w 0x1a1642a840f007f 0x18ca2f5c5eb0c35 0x22c40e0860f1166 0x18ea0e0c0f50f5a)) (q (w 0x704459c61b0f4a 0x16d42a1851913ea 0x2154505840f0d0a 0x17fa575c27f15d6) (w 0x144a57ac3cd00c2 0x135c01a81d90966 0x14ec3c1852d0b56 0x65403181010a7e)))) (q (q (q (w 0x1cdc57a8719015e 0x188c385872d079a 0x9a44fa87390d12 0x2bde575827f04f2) (w 0x1b8432180af0be1 0x16d42a186630c46 0x215420745f18e32 0x282c57b8af98be2)) (q (w 0x18d2575c27f15d6 0x184408c81211262 0x2bac08182f915be 0x22c42f7493184f2) (w 0x4020b4c0df02d2 0x2a645794aeb80c6 0x16e418c416982d2 0x151c5368343006a))) (q (q (w 0x1d5c3b68371015e 0xfb430686330e2e 0x104c207834f07d2 0x1e0c29687fd0b56) (w 0x27d40b4853f0a76 0x1b7a18cca0b155e 0x5a44fa454794e2 0x16d42a181698a8e)) (q (w 0x16e62208a028a8f 0x156c22e83bd0e46 0x1b7c33087290bfa 0x18cc22e85ee8ab7) (w 0xef41e385b90c5a 0xc642a3855b15de 0x1c64055861688bb 0x16d42a186630c46)))))) (q (q (q (q (q (w 0x401980c28a8f 0x15e411583b902a6 0x1dd429687fd1342 0xdc41fb853f03ee) (w 0x4043998529069e 0x228c0ec8413081e 0x1c6405583c7015e 0x188c385872d0bfe)) (q (w 0x151c33187390e5e 0x40c075812708ba 0x649882f505ee 0x24c40008ae515c5) (w 0x183445183128003 0xd1c18e4033881e 0x9f457382f48187 0x1632000c00103b3))) (q (q (w 0x8ae52d898d01c6 0x49c01981f7079a 0x188c38c8a65078e 0xc4e17a82f70e5e) (w 0x8ae3ac822b0d45 0x103c1de85b91415 0xbd40fb822b07da 0x18cc1e387288457)) (q (w 0x150c07e8940863b 0xcfc18e88cf0b46 0xc7c1328369014e 0xe0409c8165004e) (w 0x32c0728925099a 0x288c505821d043e 0xcc40e8867077a 0x4a41158acb0406)))) (q (q (q (w 0x418982f505ee 0x281438f422b836e 0x49c4428a65081e 0x417b83130456) (w 0x7dc44484908457 0x18c08080330a7e 0x1cdc38c80af00c2 0xdac31183cd15ea)) (q (w 0x282c20788550826 0xaa457889448627 0x1ca435180af0ad6 0x103c18983ed0c66) (w 0x9e413f89f51416 0x8ae000822b04d2 0x2bc09380ab0201 0x1cbc311871914ca))) (q (q (w 0x2ea189c2f70cc6 0x84407182611246 0x2bc575433f931a 0x268450b8a890c06) (w 0x17ba1b8c1f70d0e 0xe0607f88b100c6 0x55e2fe81570cc1 0x32c0ab83810cad)) (q (w 0x80c40e8867043a 0x6dc094833f06e2 0x191c3d2871e82af 0x49c53286690c52) (w 0xbdc17a831302ae 0x1f9c44a41578a86 0x296451f8687136e 0x2ba2101c2691512))))) (q (q (q (q (w 0x25b2189c10108ea 0xcfe153821f08ea 0x252c24781b500f1 0x1f6c57184db06f6) (w 0x14e403081f5067e 0x80c189805d00c6 0x55c13c827f13ea 0x16d42d785430f06)) (q (w 0x60ec80010456 0x26c409081f50be5 0x9e413e8adf0c22 0x408182f705f2) (w 0x6dc2d386b88003 0x2b4c1ba863a80c3 0x17c4239803f10d2 0x27d45058ae1081e))) (q (q (w 0x215413080a700c2 0x416a82410492 0xbec4f98ae2807f 0xb64030c1ad0366) (w 0xfc000884b1342 0xf3416c8af882af 0x2bc578877883b3 0xb641ce8a890cfa)) (q (w 0x18417141f59416 0x27d450581d903ea 0xfe000803f02ae 0xffc1e787cb0ea1) (w 0x10a4323891711a6 0x26843518a8914b2 0xfc16182c7058a 0x1ba201fc001055a)))) (q (q (q (w 0x2bc423a85190382 0x2214342840f0b6a 0x27d450581d903ea 0x25ec42a851480c3) (w 0x2a2452c8a3f136e 0x18416382c50d46 0xfc134827904fe 0x2a2201fc001055a)) (q (w 0xb5450a82d9021e 0xfe000803f13f6 0x271a030c1fd0261 0x1820abc1fb024e) (w 0x186209803306d6 0x7060fd812705f5 0xf1c05787970065 0x2ac311871910b6))) (q (q (w 0x1552019c1430cc6 0x16ac030831d07da 0xce01981690a76 0x70401983191529) (w 0x9f400082ad058e 0x142f44001807e 0x99412f80950176 0x4a426d817b0306)) (q (w 0x9f40a181fd05f6 0x601f800115c6 0x17ba019c1131471 0xce01985f3021e) (w 0x9f400089fb0382 0x9f43eb4001807e 0x44000896a807f 0x462db882a8003))))))) (q (q (q (q (q (q (w 0x2ada030c0630b15 0x1ffc3bc40ab8292 0x20e0c13302d3 0x2b2439c41d985ca) (w 0x80e09383d483eb 0xd62115c3bd123d 0x50c0fe82e3888a 0xc660a289e08627)) (q (w 0x297219fc2db15a9 0x296a1b8c00d0012 0x2794130826502ee 0x18b21bac2c91026) (w 0x1de4321438188e2 0x38c30a439d9196 0xfde0bf843487ab 0xf1c391445d82ba))) (q (q (w 0x283c39045158c5a 0x186c1e386de8a53 0x183c1e386408a73 0x156e22383d28a8f) (w 0x15ae0fb8ab305f1 0x1dc03d83370075 0x1ee1b5888a80ef 0x252a19bc2d90f81)) (q (w 0x6d402d41838306 0x1636126889080b7 0x2aa0c5c0e50315 0x9ec51d40ab91aa) (w 0x17a604a8a4e8b73 0x29522f8c14514fd 0x107c23145f38292 0x8a6140822888c7)))) (q (q (q (w 0x216a1bfc14b06fd 0xff41a1460391aa 0x8a60a282288687 0xdfa24cca310931) (w 0x424434437f83f2 0x191e08f879e8213 0x1a2a0d5c1ab1215 0x35442246578b6e)) (q (w 0x1a16437894e8cd3 0x2a5a345c1a50321 0x146414b472f84f2 0x1e5e23987408eb3) (w 0x115e41685c908ad 0x1e7e16282c3147d 0xcc23e0c21d0271 0xf1437147cb82c2))) (q (q (w 0x25405d47d78dbe 0x21164ec866a8fcf 0xc0f8889b1521 0xfb4207403f807e) (w 0x202616c88089097 0x191242dc0630c09 0xdcc3064867820a 0xb640f182f490d3)) (q (w 0xaec068829685b3 0x222606f8794910b 0x179a082c1050c61 0xfbc39b45e784f2) (w 0x3d454686629117 0x234e08988a29123 0x2ec48fc0931449 0xa92498c261124b))))) (q (q (q (q (w 0x251612f8941838a 0x242a492c9d31249 0x296c4a2494b830e 0x7440d48076928b) (w 0x2b6c4ed865c80ef 0x25b61f684b6929f 0x4da4ecc3ef0b2d 0x278615482a7043a)) (q (w 0x12024f9caa10cb9 0x16d42d785770f06 0x120c23f869e8903 0x1bda240c4810826) (w 0x45431a469f9562 0x278208fc9f3023e 0xacc25b49e185a6 0x1e0c2b7832693e7))) (q (q (w 0x37c29f853b0f2a 0x5540e643278ef2 0x23e2501c1ed13eb 0x90c218409d813a) (w 0x12609680488863 0xa5a47cc3a30629 0x15d42b382e90f46 0x28160af851a8f47)) (q (w 0x74c0ea817d1295 0x285e0c889bc942b 0x21f218cc3210631 0x163415745cb8b96) (w 0x10d40bb8986855f 0x1cc22c6c02d0882 0x21b436148439086 0x261e238870090db)))) (q (q (q (w 0xe043154a398dfe 0x28a6514848e8703 0x167c51dc0df07c1 0x11c43a54a4f8ef2) (w 0x1894300866494ab 0x11d400140338066 0x13b616a84ec8c03 0x18aa52ec10f0c59)) (q (w 0x1dca091c6ff0246 0x240a532caa5015a 0x25540194a71897a 0x29fe44d8a9292ab) (w 0x23b2546c4ed1525 0x22644e34a91889a 0x48c39f4899850a 0x191408386648247))) (q (q (w 0x199208fc11f0df2 0x253e4a786f91546 0x15f24e3c7f901f9 0x1d642da457d8612) (w 0xacc3b888ca8eb3 0x40c4bc80328567 0x232e07a82968ee3 0xf824bcc85105d9)) (q (w 0x146407a88cb11d6 0x232e2d5859d0b6a 0x28823d8c7b10dd1 0x9ac36948eb81a6) (w 0x61c2db4a978c5a 0x50c1714aa18432 0x1546287855085c7 0x2a861548aa1054d)))))) (q (q (q (q (q (w 0x24ea035c16300d5 0x2a8e07280e3026e 0x267402780e3026d 0x38c09d4aaf94ce) (w 0x2ace28785511563 0xa92439c15910e5 0x15443d980e3026e 0x39455845518a1e)) (q (w 0x62e0c5800c9563 0xba40eb82ad1359 0xe941d88aac956f 0x218e431853e9593) (w 0x4255bcab705d9 0x13c533401194b2 0x21c42b44acb933a 0x5440e74569852e))) (q (q (w 0x40412981d700ba 0x15dc2a1855f05da 0x11042338a7a839f 0x982438c9e90b4e) (w 0x29ee2c78a5b137a 0x97409c802503a9 0x945394ad3843a 0x205e53a881694e7)) (q (w 0x196253ac0af0c5d 0x14a157c24b055e 0x1ffc1dd4ad58216 0xa1414189aa8fff) (w 0x3f43bc899895b7 0xb2414182269333 0x204c4a54adf93ca 0xb244f68adf0506)))) (q (q (q (w 0x91c143494b93ca 0x2b7e139851293db 0x283613d8a0d09c9 0x15e03c80570255) (w 0x1e6002800b0175 0x23e1cb808f0af5 0x4ae1cf80830af5 0x1f21cbc4670fc1)) (q (w 0x130c481405780ae 0x24840d788be80fb 0x31404180fc835f 0x43c31740838152) (w 0xe7e1f683de8153 0x2ab22bdc2471429 0x1c409c47e18706 0x24c15541398b22))) (q (q (w 0x29cc05d4ae1843a 0x12ac402889495cb 0x12a43f04a6d94da 0x2b9e0b0843a8fc3) (w 0x1be2574c14f0875 0xe1c4a640018002 0x29bc1e9494d8706 0x1134246817d09ce)) (q (w 0x1df6226877c94df 0x2442577c24509fd 0x13cc33845cb8b96 0xe44c2868695e3) (w 0xf962cf83e495e7 0x167e006800911cd 0x89a3dac1e70f69 0x66414c48e7937a))))) (q (q (q (q (w 0x214443641998342 0x112e22584908343 0x1a42436c467131d 0x3400484650b9a) (w 0x6bc4908a59001e 0x27c421484c510de 0x191203ec90300fa 0x248637c86e30b86)) (q (w 0xe761ce89990dc1 0x1b2c312884714c9 0x49437c498f8df2 0x79c4d7411d823a) (w 0x2b408687f2824b 0x26660868a648fe7 0xa044f8c15513cd 0x24fe1e5893e94cb))) (q (q (w 0xe5257ac2050f15 0x265c0e943f587ea 0x2bde08688b0932f 0x15dc2a182e90f02) (w 0x9042524781821a 0x9f45304af98492 0x29844a282f494c3 0x534161894594be)) (q (w 0x2bf6163808095f7 0x218643083ff0e35 0x12441b584110e35 0x1f3c1fd828895ff) (w 0x287e1678a1e8513 0x28da580c4450921 0x8ac3be4a37848a 0x264c25c8af31066)))) (q (q (q (w 0x78c4d6422b81ae 0x2a72581c187058a 0xb143434a9d8506 0x27b42734b058586) (w 0x201c09249ed89c2 0x2c2604d8392960f 0x2b1c15384a7074e 0xfdc35244a78432)) (q (w 0x32c2eb43f782b2 0x2c2e0b18590958f 0x2732586c0ff0cc1 0x32c5864b0f898a) (w 0xd8421b4b0d81ae 0x564588c1d30922 0x2c4e34388ff088a 0x2c560e984870869))) (q (q (w 0x35c57f83ef0e35 0x1214217836895ff 0xd1c58a81c515fe 0x2c34320805d0e32) (w 0x85c54387bf0512 0xb3423280070016 0xa92543c4671626 0x93c3e78205031a)) (q (w 0x147a127c15102c6 0x74a28fc1d50b22 0xc7c0398437090e 0x93c28f818d0f9e) (w 0x119c58982cd150e 0x131c34284d4849f 0x2c4c16684fd0952 0x15cc3c1871f030e)))))))))) (q (q (q (q (w 0x1fbc2ba87d1049e 0x9b4176856f0a76 0x232427e44c781ae 0x2704589451f859a) (w 0x1c8c12784c70a3e 0x1fbc29d801b0166 0xbb42ba87d10ade 0x93e36380d704da)) (q (w 0x1982263c3450991 0x103c2da85431442 0x3cc320871b0f42 0x91c065888d07ce) (w 0xbd43108b130bae 0x2ac0f882c905f2 0x1b1c06b824f0dea 0x2ae00d80b30e46))) (q (q (w 0x93e217835f0921 0x275c0e8829f13bd 0x26b214fc48506c6 0x2c4c1b482cd0396) (w 0x123c2328467068e 0x93c2198443053e 0x212438f836f02b2 0x75c00d80b30e46)) (q (w 0xeac1e940ab8156 0x1a1c2628903065e 0x1104583843315e6 0x2ac39388d50fe2) (w 0x2ae05987230036 0x1bd40eb87f30cc1 0x5440a4828306b2 0x61c1b081d0853f)))) (q (q (w 0x10cc47f8b13117e 0x1882217c7270882 0x10d4271842f053e 0x10ba14fc7270882) (w 0x25041ac442f848e 0x1af40a482490486 0x6c14f842f0842 0x110421a80ab0d8e)) (q (w 0xa7e05987230e4e 0x5c6246817106b1 0xa2650f850f0511 0x10be14488610c81) (w 0x7c437a880d1616 0x1c8c06b88ff03da 0x1216268801b0166 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,105565397712943),(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,76473745663674068514472104),(13,12483739734),(16,19109802615014329022975860717146882080),(19,101167351849095),(20,1103484725325373614),(22,9187564040474582171816),(25,1179681),(26,693282995252667918627511648273),(28,12886425686),(30,309514329630138465305336471574),(31,8892199938872944361518),(33,1085473625216540847),(34,704559),(35,1589900968979234908),(36,544755279586764162646475440272),(38,96768768655499),(40,14564114486),(41,26599578080260235488075790),(42,9150404801458388541468),(43,62871226962413673457500296),(44,86441553675610017862246425),(45,130302598029450),(47,76473708765688919074701484),(48,2332702436106670014641409597054993),(50,76473745663674069051441309),(51,101167352119471),(53,96768768483463),(59,435807790716392139002450395270),(60,1237131),(61,113647919167118731203190840),(62,139104932995288),(64,869298093920854161),(65,708186330525489717430808944659),(67,130304410247341),(68,12618009843415447429145),(69,132506990420137),(70,282270278373146871828672757766),(71,16617236416925606785221221818539524102),(78,116010826260627),(80,69289822828910869351608530264234631194),(84,1089933788496273439),(85,9335142496663885963350),(89,925782),(91,1666430276136091730),(94,1491095),(95,1099011912359174291),(97,7674764379497606234247),(100,792729753027199111),(102,123615100178952994481725446),(103,12987016787981905428497),(107,704545),(112,1825580289944514897476308764278790),(116,12483518599),(122,85768014356507),(130,1116958680500396061),(132,3579078226246335963158),(141,1139543208688459806),(142,105563586428961),(143,12886179873),(145,12885770273),(146,1085470876840091821),(149,16617236399593237087901235419493253126),(151,1751925546499235846),(152,1121528812326486185),(153,12618090910408166268950),(154,91819019944070),(155,94018043199622),(156,6604722601792438943887),(157,124804368777350),(158,14905419600110310195234),(159,95117554827398),(160,99515601338502),(167,1982691),(169,179225227747334),(171,1121502421430018193),(173,68915671629080378624761991),(179,819750800968704134),(180,12654876294568583880726),(184,76171219011303095710113962),(185,15168102535),(193,15637487750),(197,8412557569709195894923),(199,102266259734699),(200,95669055742090),(201,9150449853955390660746),(204,1414190210337841178),(208,136352328237113),(209,1135043453593067613),(213,1067478468093370536),(215,136905372598445),(221,3288653839),(222,10588683330128273858582),(224,284753715345052498618726211606),(231,8782716688776668839248514517295126),(236,106115153797167),(237,37782289463144991374442527),(238,96718529974000387191210001),(240,15168036999),(250,10552672619530864033806),(255,16174620817),(257,106114483200145),(259,16712015958),(262,11289920813158069854226),(263,11289920815357093109778),(265,828762948898177171),(273,8929066404873044705419),(274,9003105606937009897652),(275,8929070911221921120426),(276,1139547607406141609),(277,479159614510969757535611572467770248142934),(278,52174511276858908223245567086349860904),(283,114859759342597481028821024),(285,517249969341432039186687935647780430217282),(293,12214067223),(295,132504507252903),(312,11806208973589042167833),(324,56523960576560901078958166),(326,136351858475181),(330,114910777696422),(335,8929242045258511876182),(343,1490967),(345,19647221536757595215470614),(347,1121529912375124149),(350,102816485294234),(352,2515266397298923014271456770277404),(364,869295894897729693),(369,138554639777961),(371,11806479192865622130736),(386,76473745650163272316977352),(387,14794739153262386675778),(389,2031833),(390,2040037),(392,16980418716),(393,138554639917225),(396,1089995367121346729),(398,138546787393625),(400,124257230577833),(403,328052308252839988871399135960322678136854),(408,1117024664151195814),(411,1085473624679514269),(412,136905574031544),(414,132505648308360),(415,1139543209829400749),(417,62476231120297846563851675032787419202),(418,139104060121269),(424,1067455378080784553),(425,76171219011303095710113963),(426,1085463728604979342),(428,1135039612819210412),(430,7674638264414590042248),(434,1585388571379564576),(439,124256626532518),(440,1026919682631073959),(442,76471679376112044857458838),(443,72846156394952057429475470),(444,136905372827849),(446,1085492868750647441),(447,1121528812594897041),(448,1966104),(453,1139547611231649980),(454,133605830836370),(455,842270998598623371),(458,1032515441575152628765896966170),(459,1139543210836074669),(462,10552375365456609140758),(463,12765709902292852555850),(467,133605831123122),(486,98967590600794),(490,6899789433930282745880),(491,14564352151),(492,131953610571830),(498,1292583126337929242),(504,1896107256035295254),(506,1032515441575152628214060523546),(507,124256559382697),(508,123314123386407213708361757),(509,842259452384034902),(510,206716307021912),(512,13023919262985399754778),(515,1139536064882999453),(518,15570755719),(523,309521584070535900715876286496),(524,136355885326525),(525,3579060201952221806617),(528,136905372663992),(533,1589821252104241226),(535,254561287790104273388098032530181423824928),(536,139102986346675),(543,1621357445551554600),(549,1121528812326690992),(552,1117024664621220008),(554,1425494),(555,1032479775976032704315389599826),(557,96768768655375),(558,124257096310953),(561,277331515939597768003812868140),(564,9335137998564903846064),(565,138554573168812),(566,131957301805227),(567,138554371571884),(571,837766299459616934),(576,36574175444400737622622240),(578,450663675724522473866855874646),(588,1085489020795486384),(589,13651694059681800183858),(595,133605830910133),(598,13872496542212319518776),(599,1896143544348737592),(602,36272091640008663909163026),(603,4464548965583463874585),(611,9335169527061367193785),(612,9335169527061367193780),(613,626472622319213125289305907372),(614,1135041812513849524),(615,1135043461982617780),(617,100061598179351),(621,132506721984657),(622,9187582063123053093072),(630,1121502422235349149),(633,1139547611097038878),(635,940939013525403965817992208413),(636,29319845736440270149992480),(642,14351864145614343323654),(643,1139544311153205436),(644,96768768688267),(645,130304678666394),(646,14315123789751604543522),(647,846779546028187787),(648,12986944724339748241437),(649,15089887040847405711394),(650,131948912320601),(651,3514655),(652,3547451),(653,837765749099544711),(654,15532721526545035624504),(656,12618090910408166268998),(659,3318037),(660,868441),(662,3449113),(663,3514649),(664,3547417),(665,96768768655495),(666,3416349),(667,114362498007115),(668,102261091672122),(669,3383583),(672,27506309415048039130251290),(673,3547423),(674,103916131229862),(675,85768417255452),(676,309521583664748077786442694688),(677,102816082608267),(678,11677818966),(679,3186995),(680,8965964399368870273158),(681,4464634531228745654297),(682,710652844971044110869247524896),(683,34760233285634986286137366),(684,4464580488031405129753),(685,136904835801300),(687,3547447),(688,3383611),(689,3416379),(692,309521584070553912365539541018),(693,1085495066498539680),(694,80273610948675),(699,3547457),(700,3187015),(701,74055119008968495395553422),(702,14832705692),(703,14647165200672710262850),(704,14942313105852063088706),(705,80273610948638),(706,15052993570294320398402),(707,1089951383434608754),(708,846779544618852499),(709,284753715345052483775252078606),(710,9298280541963148509358),(711,68915671624575129729958038),(712,96218677297287),(713,1116998272918749241),(715,284755528881373903497283764246),(716,3514711),(718,3383643),(719,8412526041763293757582),(720,3514715),(723,136905574195384),(724,1080944184179867760),(728,37782916796576829731733536),(729,1116972981198831736),(731,1026919683100868776),(732,1121523862846480534),(734,3416427),(735,710650428004830577800832614425),(736,86441553801713006451875865),(737,11806208973589243494429),(738,95669055742107),(739,3383667),(740,3416435),(741,287236849089221411937397956634),(742,16711958729),(743,9335156008563756302517),(744,16711983320),(745,842270998531358858),(747,102816753819802),(748,1562766664964194318),(751,86441553801710807428620317),(752,133605831188693),(753,842259452384034912),(754,3416445),(755,869295345544462493),(756,6936818040514165268627),(757,1116994968679555130),(758,9298244482376448442537),(760,1135044011536949417),(761,9335169527061702738093),(762,27808651550416138681237526),(768,1425515),(769,1121528811319820457),(774,1134986277444886544),(778,80273610948632),(779,10551929440923711381518),(795,1139547609419407541),(803,4612122915974116999197),(810,1139544862251253964),(811,76472970675220451356410024),(820,29319808829438023770046493),(826,1139547609687883957),(827,783706608773414958),(828,819735405792378934),(830,837768498281513018),(832,864771402066083904),(833,1121529914053034197),(835,98967590600790),(837,97318457401482),(839,80273610948704),(840,7822338331537795268742),(842,96768768655505),(844,188022327369750),(845,134156727894228),(847,864776896872423488),(849,1135006073687965820),(850,96768768688297),(851,16926990841650492131713038),(856,1139544311153000629),(857,72846340947973834312122568),(859,136903694753961),(860,1966254),(862,1135041812513890484),(863,116009685147786),(883,9298276039463032750258),(910,11812593799),(919,1139516820879220896),(940,1589803657770450970),(951,125359158403281),(952,106115489980449),(953,1445673074652561430),(954,14315123807345938333762),(955,136355548889177),(956,10551947470165694996502),(957,86447346525242053827764246),(958,1121530463808782505),(959,19647110820264355939139598),(960,1072112597870639041122626953241),(961,3449209),(962,3088705),(963,1445722008624889912),(964,36574286156377732283760672),(965,26296202859679909463449626),(966,1544752266454679566),(967,93696068076206599713513494),(968,36574286124865180886564896),(969,96218677321867),(970,29319698112917294823981078),(971,16106913839),(972,102266461053066),(973,29319661219450040407744537),(974,1080943081916342302),(975,9150454359204419666040),(976,991321),(977,1059731987518848873676346228762),(978,10551947485558790660121),(979,11806425149669892284448),(980,1080949679992873053),(981,86441553801713007995387935),(982,10551947470165694996494),(983,12886081569),(984,16107651130),(985,1094477525801844870),(986,1085495065290580110),(987,1135043461982617785),(988,1116992769119412278),(989,10551974489564368805902),(990,139104596893867),(991,103366643761299),(992,842273747645841542),(993,127558516924591),(994,68311392898444385069744174),(995,1139547611231568050),(996,19647258394216945615552526),(997,9150666048727602815144),(998,1139513522008596634),(999,80273610948694),(1000,3514721),(1001,2892097),(1002,1445708812874547232),(1003,102262702284858),(1004,3449143),(1005,10470252679),(1006,29319845686869884500394006),(1007,37783211921949166198521888),(1008,1094477526070108243),(1009,2580767),(1010,37783211917454912755327005),(1011,12013723782),(1012,594245071879327059109264850984),(1013,100617126535338),(1014,29319845722916825407553568),(1015,3383607),(1016,136904365695145),(1018,9298280541963551113387),(1019,2810167),(1020,1292563883072208918),(1021,16980418780),(1022,3449175),(1023,1292580927314640918),(1024,26599578080260235488083990),(1025,3383639),(1026,3088727),(1027,136905372442797),(1028,869290946961080477),(1029,1139516820342284448),(1030,1116998272918667321),(1031,100617260753046),(1032,2892119),(1033,16980418748),(1034,6457108103609828458526),(1035,842269349196906635),(1036,56826413437437686706446470),(1037,1139547611231617208),(1038,869297544769192109),(1039,133606032556210),(1040,1139516821147631770),(1041,103366643826827),(1042,6899852479376994861102),(1043,1085473625686343855),(1044,1425432),(1045,1139547611231699122),(1046,3416411),(1047,68311614263863674535338006),(1048,9298028305192797995054),(1049,1139547611231748312),(1050,136904834941014),(1051,132504440135849),(1052,1139543209829310624),(1053,98416425255046),(1054,1966110),(1055,127556637876399),(1056,100617059385486),(1057,1966170),(1058,12282290206),(1059,85768349671451),(1060,102816149790859),(1061,12987070831177367224352),(1062,10552181672741024563231),(1063,1425521),(1064,136351656190009),(1065,1425504),(1066,16912711773),(1067,9150454358654328406176),(1068,2028404384168011861222355525255174),(1069,648576623611994127),(1070,13872496542762679066649),(1071,1135043453391888414),(1073,1292599621294293048),(1074,1116998267818156087),(1075,702614320642777113),(1076,9297807593624872656977),(1077,837765749099577482),(1078,1139543211641249949),(1079,132506453704913),(1080,75264561580611018895524013),(1081,136902486646953),(1082,849303339624973870246088081440),(1083,14564352146),(1084,103915594293390),(1085,96218677321870),(1086,11585073225236054728730),(1087,1085473625686335657),(1088,132506990543049),(1089,1139544862318100653),(1090,11585118260681968443421),(1091,864744460742484032),(1092,240187873930747283524966146070),(1093,1116958684795871261),(1094,1139544860908855483),(1095,309519770017737215563647942678),(1096,10469466139),(1097,136352328261805),(1098,13872496542762007986201),(1099,113643639274792352479641625),(1100,1121515067424448672),(1101,106115020226720),(1102,1094477526070542490),(1103,869297544030929050),(1104,12654903332112488210463),(1105,12987016787981636993041),(1106,1094477526070509718),(1107,9150454358654328373421),(1108,136905573990569),(1109,6715398548333900587023),(1110,1292586425544015904),(1111,136905372278929),(1112,10551929440923711389721),(1113,86445058993852981432500255),(1114,1094498968359362743),(1115,27808651491856696322809878),(1116,1292566082363932698),(1117,11806479192865420607517),(1118,1139547611231748280),(1119,136905372598448),(1120,29319698144468883111936022),(1121,7626978365443625745080110658355225),(1122,810743601982406702),(1123,842269349196734606),(1124,134702725243050),(1125,874059421176295198406792937531),(1126,11677671511),(1127,12765709902292852490266),(1128,29319845736440270149648410),(1129,12987016787981636984849),(1130,139104932995265),(1131,101167352111254),(1132,1396214294534086678),(1133,16926990841650492131721238),(1134,26599578134303431016497166),(1135,26599578080272879938953242),(1136,132506319249577),(1137,12987052816778924392473),(1138,16107618358),(1139,8929070911222122463402),(1140,1139544860908757149),(1141,10551947467966604615705),(1142,1121523865061089449),(1143,1562802403186180128),(1144,10551929453568162258970),(1145,2515308503280075497729613917339700),(1146,824256049930616982),(1147,10588976081698453446681),(1148,1026940026213728456),(1149,824254950418817166),(1150,1855536378965327952),(1151,1085466478122491990),(1152,134702725243034),(1154,1139547611231781084),(1155,14564270246),(1156,1121529911972389045),(1157,1026919682631098536),(1158,1085463729074946190),(1159,1139544860371943580),(1160,111829918476942290041921591),(1161,11437373169657520209951),(1162,1697892797673570336),(1163,15369437304),(1164,869297544366366874),(1165,132506990280809),(1166,10551929453568162258958),(1167,6936818041062511763590),(1168,96721149956649937485103136),(1169,101167352135815),(1170,846779546095444119),(1171,3579060207452397232153),(1172,18943527341844850648433164718503567378),(1173,1589806406616678432),(1174,29319808829440772280672285),(1175,299616249518986732073845473305),(1176,56826413432934087280418950),(1177,1292583676697788442),(1178,1062963873080803418),(1179,1139544860908806301),(1180,1085473625619234989),(1181,792729753094414482),(1182,36573216146123571549315086),(1183,12618117929806504124441),(1185,1085473625619144864),(1186,68915893008025861477556399),(1187,11140931655),(1188,136903694680181),(1189,626472924439766858985140256943),(1190,9002812801486598889555),(1191,1572897),(1192,15975290227836303171606),(1193,1103484725190959258),(1194,1085473625686147105),(1195,132506990485680),(1196,136905372745894),(1197,1139514622124294240),(1198,1080962878159519856),(1199,1085473625417687185),(1200,37783211944482009621430304),(1201,1121528814205796553),(1202,1135043461982617789),(1203,12617969311018801094687),(1204,702630267789516861),(1205,12885426223),(1206,37783396411922195417628697),(1207,12987070831177165439005),(1208,10588994098295986184221),(1209,1094477526137757862),(1210,1121502422705299632),(1211,8929061901822569136274),(1212,11807033199941621514272),(1213,1089970077414260850),(1214,26296202859679909463449614),(1215,11806479192865622130720),(1216,11806479192865622065184),(1217,1139547610493149365),(1218,1139547609687875765),(1219,131954281111616),(1220,842273746773524627),(1221,1121529912375042229),(1222,842273747780214938),(1223,58035154658959353117409311),(1224,8929021365024385925136),(1225,1139543211641364653),(1226,1139544862049927341),(1227,8412584591307429953678),(1228,2398346975798534291481),(1229,1777869),(1230,1094478076094898330),(1231,1121529911972421813),(1232,8412544060560386654376),(1233,16712016046),(1234,1085495067505270953),(1235,16644776141),(1236,68915892971992665942253714),(1237,8412526042313250930856),(1238,846779546095444138),(1239,846779546095444141),(1240,98967590600734),(1241,864790096045736000),(1242,58035339234529919429312576),(1243,76171477315281164759933111),(1244,36574286124867380446691360),(1245,102816283992218),(1246,102816753819818),(1247,101716571013289),(1248,76473487157030168680571050),(1249,14832787602),(1250,842269349196808334),(1251,16926990787607296603275286),(1252,1139547611231781052),(1253,869297544769216672),(1254,1139544862250991788),(1255,564558995484809328130700501135),(1256,138544975421470),(1257,96768768532615),(1258,132505178218652),(1259,9335115476167445512380),(1260,284755528844466903997535723542),(1261,6510092321),(1262,19647110815760756311769105),(1264,76471457997153916479946886),(1265,102266997956777),(1266,1139516821147680944),(1267,828762948562706598),(1268,136905372827824),(1269,6899915549015916511403),(1270,9187523502581048852648),(1271,1085495068847669424),(1272,828762948562706601),(1273,36573585126059735993524249),(1274,824255500577489065),(1275,1425438),(1276,75263602106724806187786394),(1277,10469777441),(1278,1103507265045233832),(1279,1139516820946329776),(1280,139104060145757),(1281,1085468127255675049),(1282,837770147750035591),(1283,16643727447),(1284,869295345141883040),(1285,2031705),(1286,1121515066753458342),(1287,7114268759),(1288,133048558100567),(1289,1139516820946280621),(1290,68915671633582329186009230),(1291,6899915549015916511370),(1292,1121502422503882782),(1293,113643491624268673533354039),(1294,128104850071694),(1295,851283145185796182),(1296,10551785325185745502233),(1297,15570763865),(1298,6936818041062713122950),(1299,1139516820879220912),(1300,8892267494516890919078),(1301,564558995521729838427049132200),(1302,96768768458791),(1303,7121276478999942758446),(1304,16175112368),(1305,4929100957977402469016370397888576),(1306,100617058852935),(1307,136904768463029),(1308,16107700288),(1309,12765561280206010277919),(1310,7121271967153038532638),(1311,1116991675178483832),(1312,1540294300922478614),(1313,1540364119910842390),(1314,1134973634403524694),(1315,1135040155125456982),(1316,96218073235599),(1317,85772310077578),(1318,68915893012529460567990440),(1319,27808651527885493341773846),(1320,136905573728425),(1321,66526426882078),(1322,1876081),(1323,13355901074),(1324,124806650757288),(1325,8412557571359201657000),(1326,1080925489729904671),(1327,869297544769167533),(1328,869298094457872553),(1329,103367400738063698075312153),(1330,1121496924341788841),(1331,1094478076094898346),(1332,1094477526137757831),(1333,842269899086995622),(1334,309521584070549423609117614102),(1335,9187564045974153863337),(1336,1121529914053034165),(1337,824254950485975175),(1338,1089933787825168407),(1339,101167352135855),(1340,8412557571909225906326),(1341,68915671624570731549229206),(1342,9298280542513306992820),(1343,7121235940555579719776),(1344,11437499272096421175318),(1345,8375664084311025746090),(1346,1121521114201645228),(1348,98967590600728),(1349,1135039612819316912),(1350,75262753488934623635546208),(1351,138545579434077),(1352,1121528812863414441),(1353,98967590600800),(1354,737327),(1355,1080963973643771961),(1356,12482723863),(1357,16241279023),(1358,1121529913448865973),(1359,11437373169657520111647),(1360,73450656103665879947215002),(1361,6899875013319594303622),(1362,11806208974138932191257),(1363,16107004000),(1364,1966176),(1365,56826413437437686773571754),(1366,1099011913835569335),(1367,8965964399369407144070),(1368,1022419930287661190),(1369,73450619210177732528021638),(1370,1026919682966642856),(1371,96720965439677298989531168),(1372,68915893003518413156712602),(1373,10551803340134145040398),(1374,869262905857409130),(1375,8892353066758370107560),(1376,9335169500120178032760),(1377,1139544862251032757),(1378,1094500065857601704),(1379,102816753819675),(1380,1094496219781619895),(1381,1094478076094898315),(1382,9335147007960497430700),(1383,1139544312495177909),(1384,846779546229506194),(1385,56524034381555443589898378),(1386,26599578080259685329543182),(1387,1139547611298496696),(1388,1139547607540367541),(1389,75264044855604722401665196),(1390,136905573720233),(1391,1012665177679264893948108488729),(1392,842273747041968275),(1393,1966127),(1394,824254950485975186),(1395,124258102993071),(1396,16241967270),(1397,10551749296938616537105),(1398,1135043453861503065),(1399,1139544860908789941),(1400,1139543208419590174),(1402,54102640413455298880331802),(1403,10551929459065653248025),(1404,133604757184693),(1405,7121285486749557366959),(1406,869297544165040273),(1408,132505111232681),(1409,106115422871725),(1410,869298644482064470),(1411,1121528810917191853),(1412,14228807835),(1413,11745443975),(1414,157240565350414),(1415,9335174029558261653676),(1416,8892375602898180366502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048908,get4 s2048908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203426a8785156d 0x5c4582843d0dea 0x35c24289ad0d4a 0x134405987230036) (w 0xc7c21744858e52 0x1e0c26a843d086e 0x1bd440682ed0ae6 0x23fc0f681f1038a)) (q (w 0x1c8c06b801b03ae 0x22ea217c4d10166 0x35c37a880d0f0e 0x218c586443789a2) (w 0x2c1441382a704d2 0x2cc391805d086e 0x271a28fc7290036 0x2c144138269055e))) (q (q (w 0x1c6433080d3086e 0x190428f81d302a2 0x1ca436380d70512 0x1f3c10b843d05c6) (w 0x6c05987230e3a 0x147e1f689b88513 0x1a1c1ac818d0511 0x61c059872305c6)) (q (w 0x291c242842f0036 0x53c0558729053e 0x75c21e87888157 0x1082144c48f0916) (w 0x15ca14fc5a70d7a 0x2ac22a42e3895e 0x10864f589bc8157 0x16d42a187bb0cc1)))) (q (q (q (w 0x35c38d8a0b0826 0x12441b5805d0c42 0x5e40c088d503a6 0x153416481fd05ea) (w 0x6c36386870e42 0xcfa217c0b30e46 0x1c8c19fc8d5051a 0x2fc4e144858166)) (q (w 0x1304257c88d094a 0xb24242842f0432 0x1292217c01b0156 0x121605f82191386) (w 0x1f3c064c0730191 0x1a1c47f89ad031a 0x121627f80bf090a 0x1c6c1b58a0b0f21))) (q (q (w 0x119418a844f0922 0x12a4393871f01ae 0x11a426088ff097e 0x1214260868711fe) (w 0x6c055871f101a 0x113e0598723085e 0x11a6454876f0ef9 0x11a434389c3133d)) (q (w 0x113c25c838b017e 0x2ac05987230e3e 0x24ac115444f8036 0x22f423482690e36) (w 0x1bd438f80d7089a 0x40405a80cc8457 0x35c28840b581fe 0x1904580836b0e36))))) (q (q (q (q (w 0x6c16688ff05a6 0x15d43e880b30e46 0x35c156880d05d2 0x2ac115842f0dea) (w 0xab400d80b30e46 0xb8c174422b885e 0x13d4393880d091a 0x23fc11584a90972)) (q (w 0x113c15682cd0d0e 0x2cc39180d70036 0x8ae21786f50156 0x17f438d87d503b9) (w 0xa241f3836b06fa 0x77638f80d70a02 0xa92115c22b08a9 0x772171c2a70b8a))) (q (q (w 0x12fc3568727101a 0x220c09289c90952 0x1b1c11582d108ce 0x6c05580b30e46) (w 0x2c220eec42f0dea 0x1114582422b874a 0xdf600d80b30e46 0x10be05984450e45)) (q (w 0x34c278845307c5 0x179438c88550cc2 0x1ca42b785710b3a 0x169c406444f8c82) (w 0x287c22782e904d2 0x1c8c0ee80d7085e 0x1bd400d82ad0166 0x19021bec72106fa)))) (q (q (q (w 0x1c9c5828a1f086e 0x1c8c00d8835088a 0x10f40ee87290166 0x13621bec37d0952) (w 0x3f429f87831416 0xabc14585d70196 0x35c17a82690cc2 0x1c9c1be843d0036)) (q (w 0x190438e8550886f 0x3fc29d856f1176 0x10b40e9805d0cc2 0x2a8434380cb094e) (w 0x20340228003024a 0x1c7c06b84370dea 0x1c8c0ee87290156 0x10bc1be801b0166))) (q (q (w 0x3fe05987230882 0x1c6c38c83ed07c1 0x12a42ce84a50706 0x203417682890ade) (w 0x7c410c80cb0dea 0x11400188ff1542 0x121c24482070e4e 0xdf407f81d702fe)) (q (w 0x1ca4055871f01ae 0x6c059872303ba 0x190415f844e81ff 0x2034176831f1566) (w 0x1c8437a801b01ae 0x5fe0ee87290156 0x12f44cf80bf10ed 0x71421c817f14e2)))))) (q (q (q (q (q (w 0x7c40eb80ff054a 0x1c8c47f84a70432 0x2ae00d80ab0166 0xab4165844f05d5) (w 0x77406b87210156 0x1bd447f801b03ae 0x1534059872303e2 0xd4c0b840ab8e42)) (q (w 0x1c8c0ee80ff02e3 0x11435680ab0166 0xb2c4d5401b8036 0x175446140ab859e) (w 0xf1c20940b38ade 0x104c408813281ff 0x8e442c417f878e 0x3140b780150336))) (q (q (w 0x40406382ed0106 0xb34168895c83bb 0x38c07285a8840f 0xdf60b0854a81cb) (w 0x8443a780731429 0x235c1be821d0b52 0xba2217c80f02c2 0xf2c02941dd83ba)) (q (w 0x10e402e83170e46 0x1c04336810d142a 0x1d3c4ae827d0302 0x1d94316842f04b6) (w 0xee44a384d8886f 0x15bc2b988030f06 0xf2c49281d705da 0x4343b280a70e46)))) (q (q (q (w 0x96c134862d0cda 0x9e43808245085e 0xa044ae425b886e 0xba212dc25b04f6) (w 0x32c08684378ee6 0xa94155866d055a 0x10bc12c8269014e 0x9fc380825b030e)) (q (w 0xb14449444f8c5a 0x96c0c382a5089e 0x16a212cc42f04b2 0x10bc0ea8a730096) (w 0x41c3b982ea84b7 0x167c0eb82c30e02 0xab43a788791276 0x12c32580cb0cda))) (q (q (w 0x5540af85a901ca 0x2b8405382ab04b6 0x4443e440e5885e 0x26a430387010cda) (w 0x2b4c02e806903ae 0x84412e81d5039a 0x29c3a782ad01ca 0x2b4a034c42f15c2)) (q (w 0xaa412e81d50096 0x12e2178069054a 0x97a034c16112e5 0x9640e580251076) (w 0x296a072c42f031a 0x1d3c0e9825f08ba 0x964034814f030e 0x12e0b0804b01ca))))) (q (q (q (q (w 0x198a034c38711ed 0x39629083b909a6 0x966377826d0db5 0x96e39980df0dd5) (w 0x23aa217c18710a5 0x2934515444f92e2 0x121613c8afa88d3 0x78c0c382c51555)) (q (w 0x1fdc540448994be 0x1d72269c3b9094f 0x24c2c444f588e2 0x148640180888a23) (w 0x16da24cc76f0931 0x87c574454b83ce 0x9763e0802b04ba 0x199228ac5150e81))) (q (q (w 0x25a437c454d93a2 0x97400280ba8b13 0xdf435c425d843a 0x10e41af81ae86fb) (w 0x16dc14f82570882 0x29f214fc211043e 0xc3414f8281089a 0xa7e108821f06fa)) (q (w 0x8442db828114f1 0x764429437d84ba 0x12242e2c0030b53 0x9f412e83748bfb) (w 0x84416488130b6e 0x7643cb43758bfa 0x7a421187ca8c0f 0xbd43038003128a)))) (q (q (q (w 0x2a4c0ec88c48d0b 0xbd4342887f03e2 0x1c6a342c5fd0422 0x1cac42a8847125e) (w 0x189433287430e8a 0xb1c1ba821f03b2 0x28c452643758006 0xa741ba81f11406)) (q (w 0x1ab652c87ca86eb 0x84435681e913e9 0x1af430380028d7b 0x17f4342829d06ea) (w 0x2964212843486eb 0xdd412b827d0b6e 0xdf21bac5fd0422 0xdd4268827f122e))) (q (q (w 0x5544d043758bfa 0x76433b437d890a 0x207441185e90d1e 0x12161ba892304c2) (w 0x1214161815d1341 0xdd412f881d06fa 0x76453b86b486fb 0xdf61ba837d0e7a)) (q (w 0x28ba242c1f11461 0x109439e81d90f86 0x7661be84230296 0x11a448582ef0549) (w 0x11a613e82790912 0xdf41ba81d90b52 0xdf40ec84690006 0x90c53b41d986ea))))))) (q (q (q (q (q (q (w 0x26821a2c4fd068a 0x12a44dc43759426 0x282c3b8837504d2 0x13f428083e7068a) (w 0x1a6a1a2c81314c2 0x9f44f343758bc2 0x26820aac1e902aa 0xc4413ec9ab05de)) (q (w 0xb6c16e82d702aa 0x55413e42ef868a 0x9f621382db05ae 0x29640f881350661) (w 0x2400789ab001a 0x209c1218ac2826b 0x9e412f82ef04fa 0x109c530813502c2))) (q (q (w 0xbbc04382ef04fa 0x19c42e08736826b 0x9f620785b50a86 0x202c08181d90dde) (w 0x4d439383e70c62 0xb6c04385011416 0xbbe07e867085b7 0x150c46b8103014e)) (q (w 0x1d9430580cf0b6a 0x289c081882703de 0x298451f872f04f2 0x2b02067c2db026a) (w 0x10c453b431182aa 0x28fc13c80cf07ce 0x4d416d831114c2 0x33c06f8670819f)))) (q (q (q (w 0x1cdc09a81d90dde 0x202451f40cf826a 0x9f209ac5e71412 0x40c31887271416) (w 0x1bbc39b83ed026a 0x4d6067876d03b2 0x2441cc84950969 0xaec1f6866912c2)) (q (w 0x934505896f0eb2 0x193c06a876d0576 0x18c213ec1d90dde 0x4d4327827d0232) (w 0x26c209ac0cf0e6e 0x179c4048a89021e 0xc4fd81031412 0x202401f86ac84fb))) (q (q (w 0xfe0018a090bce 0x26c406f88b10d0d 0xf3c20785b50a86 0x19f435183ed1512) (w 0x170433942bb82aa 0x1ca420785b50a86 0x235a16dc63315da 0x150c13c8779014e)) (q (w 0x1984188c40f0b6a 0x19ba1a2c1350f42 0x28427b838315f2 0x146407a863511a2) (w 0x17942d5859d0b6a 0x20f2050c40f0b5a 0xc4405082d5104e 0x9e416d8345078a))))) (q (q (q (q (w 0x33c09a827d0576 0x1ca2050c1d90006 0x37c4348795015e 0x18cc57686731062) (w 0xfc16a812705ea 0x9e405083ed10aa 0x33c09a827d0576 0x29da01fc1d90006)) (q (w 0x24fc1c386ed042a 0xaec13c861b0dbe 0xfb420785ab1006 0x4d413e803f0de2) (w 0x196c0ec8003019e 0xfc2f581d9007e 0x7642f5403f83b2 0x4f429380a48143))) (q (q (w 0x31425884b30712 0x2a6444a893f006a 0x80c13485f90c36 0x1b940ca80eb05b2) (w 0x200c2da85310cf6 0x16ac36f85af0f06 0x9f437883ed081e 0x16d42a188b30006)) (q (w 0xfb4050840f0dbe 0x4d413e803f0de2 0xd60ec8003019e 0x52c0a48161132d) (w 0x76401a865a8143 0x1eb43d088ac806b 0x123a07ac05d107a 0x4d407a8363010e)))) (q (q (q (w 0x1d9a07ac0a103c6 0x16ac451841300f6 0x9a43068aed0f06 0xb64101853f0a76) (w 0x3d41f6885503ea 0x78c09a80cf03b2 0xfc01a80a100ba 0x24d201ac00304fa)) (q (w 0x265c398847106c6 0x52c0a4808702c2 0xfe0db803503c6 0x21e417d82d91491) (w 0xfc0f1897504fe 0x1c6430b8622807f 0xfc55440cf8cc6 0x78c1b1848e807f))) (q (q (w 0xfe043803f0142 0x2a4c13c824114ed 0x1caa043c03f02aa 0x61457240a18ef2) (w 0x158c39580df0536 0x29c33280a10a7a 0x29dc46b8213040a 0x21c17b810302c2)) (q (w 0xfc0aa8a9304f2 0x235a043c1d90dc6 0x9c43540a184f2 0x84c0ec80bb00f2) (w 0x9e13c81610142 0xfc13f830d1341 0x5541e640a1804e 0x21c01f81b7006a)))))) (q (q (q (q (q (w 0x5540504027804e 0x242a013c5c5004e 0x99a01ac1790bae 0x12f42d3403f893e) (w 0x2c41dc408784f6 0x99207ac3c70143 0x69c288412784ba 0x296440f413595c2)) (q (w 0x22740d38035027b 0x5561228179043e 0x7665338511026d 0x98413381551339) (w 0x5244e04155843e 0x84e3c18a1a83eb 0x97a12ec3c5081d 0x109c0d54127824e))) (q (q (w 0x4f609e890a8357 0x76213cc7a70005 0x28c424c41d99596 0x9fe40989d684fb) (w 0x23a15dc1490841 0x50c03b408f8602 0xb6e0a1860280ef 0x1da186c14910e1)) (q (w 0x23c400d407783ca 0xd1622083588623 0x12ba1bec875076d 0xf144dc43998592) (w 0xb441668a588843 0xb02244c4ff08d3 0x5ae117819b02d6 0x2232117c1d708b5)))) (q (q (q (w 0x35432242c18952 0x126616b86b088b7 0x12be16488130cad 0x188a1a2c8070689) (w 0x10441e3831d07da 0x5e401f44b18826 0x219c312403f8642 0x10c42db44b393f6)) (q (w 0x13de2ec83e0896b 0x1b62288c38307c1 0x1d1c3b6863310ba 0x16a616985508a4f) (w 0x23d22e0c99509f5 0xa3c4d0417782ee 0x96436045c5804e 0x1c04136876484b3))) (q (q (w 0xeb426745d98da6 0x179e1b581ae899f 0x24122f4c2030065 0x26622f5c38b0366) (w 0x1db22fec6f9056a 0x1442301c4bd0982 0x2fc56845118196 0x183610c82c30c0f)) (q (w 0x86412382450c0d 0x185e26088e88c0f 0x195e31980b30ecd 0x7522a5c1ed0a95) (w 0xa0c4ff41398272 0x1dbc359466983de 0x9c00d46778756 0x7b409840398072))))) (q (q (q (q (w 0x10c447c84a48263 0xe9c34844318982 0x16dc0048a59001e 0x14321d3c431001a) (w 0x5b42788237033e 0x19c211bc2eb05d2 0x3c2218c61104ea 0x149428980a3033a)) (q (w 0x1402051c3070b0a 0x3c6203831508ca 0x646565819114cd 0x154a0cec1ed13e1) (w 0x9b4144450d870e 0x1a1649980fc8513 0x12e4454468f870e 0x2ce1e580b28d23))) (q (q (w 0x99234dc1fd1601 0x1bda01fc15d007e 0x49a351c62304d6 0x60421c46ad82ba) (w 0x19c2358c15d12e6 0x15e429146b394a6 0x8c401b80a502a6 0x14b406280c70736)) (q (w 0x40449e853f0122 0x14b406340378796 0x40401b853f0032 0x9bc1e580ad0d4e) (w 0x6c40d48a668033 0x2461238aee806f 0xeda0d4c2831395 0x6c640187ef0f1e)))) (q (q (q (w 0x8c618a886f0895 0x1a442e882450021 0x141a18ac38b1036 0xc4c55f439b880a) (w 0x9140d98a92880b 0x1b2c3c586648367 0x141e195812a8897 0xce218ac5eb0629)) (q (w 0x11c437f45d18972 0x74c0f98a388d6b 0x9c000800302be 0x9c35a46bd80da) (w 0x9c35e86808d6b 0x1b1e013894e8d7b 0xa36fc02712d5 0x9c34086df140a))) (q (q (w 0x1c7e30086fe8dbf 0x53c0b9472f804e 0x151418780488eb3 0xe4c1d283a90c0e) (w 0x9c5348aad142a 0x57c2c8818700e6 0x57c0398a690af6 0x9c37e87590af7)) (q (w 0x1a0435e86df0e5e 0x2bdc3154607804e 0x12d235ec7210cd6 0xcd406146df8ff6) (w 0x3e2061c0050612 0x8ac1d48a4b059e 0xdc45289bb0726 0x53c5428aad043e)))))))) (q (q (q (q (q (q (q (w 0x10340b9812709be 0x1c013812d02ca 0x285c2e24037800a 0x53c53486b11126) (w 0xc7c2068173084a 0xdc07cc005004e 0x10942bd814e806f 0x1c01b840d02e6)) (q (w 0x99c0c08a5a806f 0x1d0a096c42504ca 0x19c2132c66f0f2a 0x1da439b863114c6) (w 0x43433842678e4e 0x30c22843098c62 0x57c47d8355081a 0x30e01b806d01f2))) (q (q (w 0x3e606189a30819 0x231c0938a8502e5 0x1b406180f902be 0x2bdc3164037806e) (w 0x1032036c66d04b6 0x146c35c40c38882 0x59400280c3006e 0x3e60028a048187)) (q (w 0xe3404d809702a9 0x18d204dc21f116a 0x604198415f91e2 0xcec21c4165886a) (w 0x11f424185b082e7 0xcee3e9897e866b 0xd561b88a5912b1 0xea622689a509cd)))) (q (q (q (w 0xa32179c2f31499 0x9c1ac8a5f160e 0x32c15780fc886b 0x19e4056825288a3) (w 0x11f60a881630c2a 0x178c30a88e30b65 0x11f40e9807301c6 0x14fc29d87d90b56)) (q (w 0x160a228c0e308a2 0x9a4228447d8e3a 0x2092228c0e308fa 0x38c22883ed0e3a) (w 0x6dc48c82a50a1e 0x604013828b0086 0x13a421a82c7104e 0x11461e785488087))) (q (q (w 0x18bc25584210035 0x4a223ec3ed08a2 0x10d422081030086 0x6044d5404389d2) (w 0x28c417d889b1286 0x14fc28e874289cf 0x211c4128a21017e 0x191436586250e8a)) (q (w 0x6a287c1b70cca 0x19c43b4844f070e 0x11f431886d70c9e 0x7340a889c688fb) (w 0x1894423850f015a 0x183423e86650d96 0x2b6c4d5824700d6 0x40c21e8a31004e))))) (q (q (q (q (w 0xbc4134804315fa 0x13a421a818109ce 0x1ac220828c80d7 0x1ae2748435004e) (w 0x209c179806f1439 0x10d4273804300d6 0x1d12021ca3109d2 0x1ae36586250ab2)) (q (w 0x16ca178c8410dad 0xc7c2c3443580e2 0x143e50888a288fb 0x1c0a28dca9b0d75) (w 0x7b4588451d85d6 0x10a2a4c44502b2 0x9bc129404383e2 0x11c42a487628ab3))) (q (q (w 0x61c0a7875d12f6 0x1f8c55d457b8a36 0x13d43b145b1910a 0x75c0f8851c89eb) (w 0x2861e580a08a3b 0x1c9228ec51d0a35 0x2ac37645c59422 0x1d4406980df0c9a)) (q (w 0x37c39a40ab8a36 0x6940d682a90dda 0x26bc376460d8196 0x183439a80df0156) (w 0x161a306c51b0286 0xa9c2bd871d042e 0x161e28d88490552 0x2ac165857b0d49)))) (q (q (q (w 0x1934065851b0b0e 0x1cd406f86ed01a6 0x53c23e843a8157 0xa9c11181c5042e) (w 0x1bb4165898d0552 0x146c06980df0c9a 0x25ec39a80ab0196 0x2ac306851b03da)) (q (w 0xc8c1a140ab89ea 0x1e5442583e907d6 0x10f41e2825d1002 0x1c4c45f84910ed2) (w 0x2844132447d8152 0x1e0c2d5847d06d6 0x2e4478853f0a76 0x11c40b087630daa))) (q (q (w 0x2a40a7875d06de 0x146c3a187350e4a 0x28043b542658156 0x212c2078487055a) (w 0x15bc2d584330a3a 0x3f4400853b062e 0x1cd43928a751422 0x1c0c088814f0e86)) (q (w 0x146c0f981f10c12 0x143a23ec2650156 0x29d407e853b0b56 0x1d0c0548725090f) (w 0x13d6055847d0ec6 0xd0c1f386750ed1 0x11fc1b683850ed6 0xedc425840f0646)))))) (q (q (q (q (q (w 0xab42e288010f2a 0x16ac27a899105d6 0x14ec3c187fd0ade 0x1c4c53a80fd0a7e) (w 0x9940eb80ab0a36 0x1d0c05487250e6a 0x25ea1b6c47d0ec6 0x7ae28d81e503d6)) (q (w 0xdb40f584870c11 0x1d8c3a187250152 0x2a6055826508fa 0x19ba055c23f101d) (w 0x11043fa40a98152 0x9960b0898883d7 0x4b21b6c0270515 0x11f60b087c314d6))) (q (q (w 0x1aa4033823f051d 0x11c43e24487804e 0x93424384f589a2 0x71c013814f0dfe) (w 0x9c354814f0632 0x1bfc12684f4890f 0x2002287c027029e 0x1be43d780df078a)) (q (w 0x7cc37a86f70cba 0x143c38283310a37 0x21ac0058977014e 0x1b6c18c848703a6) (w 0x53c573831702c2 0x274a18cc0270d52 0x296c0968a2508ba 0xc640c3829d0542)))) (q (q (q (w 0x53c3e181610dfa 0x247a096c0270d52 0x6344da81410a8a 0x9c0c94141804e) (w 0x64c28d804c8327 0x1b6c053870502ca 0x29dc01583210282 0x2b9c18b812d101e)) (q (w 0x9c3548161029e 0xf2c56a402b8a1e 0x17ec37a861d0cba 0xc5c382833103e6) (w 0xfdc0b081cd15ce 0xac420805d029e 0x93427a80270d52 0xae013814f0dfe))) (q (q (w 0xd540d78361107d 0x13604384410502 0xf2c26c8a350771 0x1ad4380804d0e0a) (w 0x40429f87830ffa 0x29c134861d0216 0x8844078a770dea 0x1cc038865d0d02)) (q (w 0xac01386a90dfa 0x152a026c0270bf6 0x4b653b8067042a 0x203a0a0c0271471) (w 0x7b44d9821500f2 0x74c42081a50282 0x1aa40158161009a 0xe0c49e4165804e))))) (q (q (q (q (w 0x21ac556865d0dea 0x91c382861d02ca 0x4b40f689b3010e 0x21040e981a50282) (w 0x1aa40b086fd009a 0x13601385fb0056 0x28542eb80930c0d 0x1bf44358973114a)) (q (w 0x1e40a0c05d004e 0x1aa402681610056 0x5dc5194165804e 0x74c420802b101e) (w 0x59401386a902c2 0x1740158141000a 0x9c3548161009a 0x1aa40f98986800b))) (q (q (w 0x1a5400280270dfe 0x9c3548161000a 0xae06a863c800b 0x7c454588a706b1) (w 0x584093404d804e 0xef44f68a068283 0xfa41f5877482cb 0x64e4ed862482ef)) (q (w 0x55c10184ed1511 0xa7626589cc83e7 0x27ba01dc03b06b9 0x91c25f828b0302) (w 0x2c0c56d80270732 0x26b415082f51026 0x228c3b243198592 0x282c44a87450c16)))) (q (q (q (w 0x14ec2d5853f0f06 0xc644e684a904d2 0x204c5818adb0036 0xbe408180fb05ea) (w 0xabc02e80cb0592 0xc6441e806f004e 0x1eca07dc3190702 0x72c07d88210a66)) (q (w 0x3ee16489ad031a 0xa8425784c10731 0xb24409803502f2 0xd407d81d2806b) (w 0xb2417a8b03135a 0x78c56684ae806b 0xb2401a81f103d2 0x7c416489cc806b))) (q (q (w 0x53c0e2833081f7 0x12bc07d88c9098a 0x3ee01a81f103d2 0x6040bc82950921) (w 0x1f6c4ea803a838b 0x3cc2be805b0252 0x71425785d70122 0x131c16482f505f2)) (q (w 0x252c473829d031a 0xd407d82f5004e 0x61c0fa403b8592 0xd601380350076) (w 0xa3449c403b8d72 0x16e013803b11aa 0x19c430581130e89 0xee46a803a8123))))))) (q (q (q (q (q (q (w 0x16c16484b91399 0x8641cc40f391aa 0xaec25740fb8982 0x80426d82f50302) (w 0x6402941138592 0xf9c160401980c6 0x1a6c25a82e280a7 0x104c36983e706d6)) (q (w 0x14ec2d588a3081e 0x48432c88ab0202 0xd416488130bee 0x186400d87b900b6) (w 0x27320c6c03b004e 0x17e171805f0486 0x16c0c6811307b1 0x9c3658027006a))) (q (q (w 0x10e2089c027055e 0x15742cc83b9062e 0x636171820504a2 0xbd413481790302) (w 0x17a0e2c2c903f6 0x71425780fb0592 0xec0898a0b055e 0x16c013801b006a)) (q (w 0x80415d82f480bf 0xabc0e284af00be 0xd4164801b1416 0x44c013803b00b6) (w 0x1434029859680bf 0x184457886650cc6 0x162c23a885a80a7 0x71400c85fe838b)))) (q (q (q (w 0x182c03087368033 0x18c3c640198032 0x6431185ef0266 0x4a400180eb00a6) (w 0x9c02d80350036 0x282c02f81030226 0x6607d80a90076 0xbd413481790319)) (q (w 0x6425781fd088a 0x16c01a82c90036 0xec5058113004e 0x6405888288033) (w 0x44c01380350036 0x188c1e587368033 0x14e1dc83bb070e 0x6601a80190d71))) (q (q (w 0x16e31280b11485 0x26f42eb804f0d15 0x6417b82f910ae 0xd416480270076) (w 0xee21489fc8033 0x11042c68a9d029d 0x255c13f404f804e 0x1f1c054405f891e)) (q (w 0x3ee3fc810080c3 0x44e17c84e71515 0x11c43b280430e6d 0x4a600c876d0ebe) (w 0x28a082c1050c9d 0xba41a6823502da 0x3bc07683e305d6 0x14d4416856f0e0a))))) (q (q (q (q (w 0xefc29e853b0252 0x24b447883c70786 0x1d4c38a880f0dae 0x24c03f80cb0d3a) (w 0x1c9c33881050132 0x1d141f787bf055a 0x1fe39b80e30c9e 0xab43cf82eb0e09)) (q (w 0x15bc12a8205054a 0x26629f853b0fb2 0x19c2051c79f0341 0x94a076c05d0202) (w 0xbac2b787ef0146 0x7440ea81d702a2 0x1b5c3cf8705055a 0x95410282aa8147))) (q (q (w 0x1f640eb81cd02a2 0x19c429f807f0f92 0x1c403980ed0b66 0xab436b80a300ba) (w 0x1faa051c79f0e0a 0x17433887c903ae 0x1e7c38280a31082 0x87415140a3855a)) (q (w 0x1c403985b300fe 0xaa2077c0a31082 0x26417740a38146 0x32c07786d702a2) (w 0x28c03f893b03ae 0x164421a81d48133 0x266051807f0132 0x1743e482ad0f7d)))) (q (q (q (w 0x273c382811103ae 0x16cc3aa807f039a 0x182c338879300e6 0x1c9a051c87b00de) (w 0x4a636b80ef8172 0x26fc05180a711ae 0x262051c1590ce2 0x19c408280ef81de)) (q (w 0x87451f86d7059e 0x1fc3df82ab057a 0x1cc09f407f8146 0x28fc0d688790a12) (w 0x1fc05182bd0552 0x29c53d8128831b 0x28fc16581050132 0x24ec0518755035a))) (q (q (w 0x28c077409980fe 0x1c140f7860a81df 0x3bc31883090216 0x28c3aa8a5b0dae) (w 0x63404c82a51276 0x3bc17840a380fe 0x794382860b0222 0x4e40e480a31606)) (q (w 0x63449d8099054a 0x2fa03fc67100fe 0x2663b68603059a 0xfb442583c30475) (w 0x118422f83410132 0x20dc24784151216 0x16f42f285ab0876 0x11c429e853b0eca)))))) (q (q (q (q (q (w 0x1d543a9871501da 0x72c0e38187030a 0xd8c393849300fe 0xd9c39b80910e8a) (w 0x1bc03880730b66 0x262436b40918ebe 0x1c9c04880a70172 0x16cc03f81cb0ce2)) (q (w 0xdba048c07100e6 0x71c048814f0396 0x29c41aa407f80fe 0x221c4964091835e) (w 0x11d400286f70d86 0x1bd431e865d0dfe 0xa1c2e840998df2 0xa051c0f30912))) (q (q (w 0x64c30e40bf8262 0x43c50c8a3c81db 0xcc2f4815703e6 0x253c077c10313f6) (w 0x24fc3f0889481e7 0x87c3c0859b0bba 0xad414b41058152 0x854054410b81be)) (q (w 0x4a610c80a88223 0x2a20c6c21b0151 0x130405441c5897a 0x72625180a8838f) (w 0x2a20e5c4a10151 0x124c26641e5894a 0x7ce3d980a883d3 0x2a20a7c493029d)))) (q (q (q (w 0x12e405441fd893e 0x86625f80a8842b 0x2a210dc4930721 0x12ec054421d843e) (w 0x88611080a8843f 0x2a211ac8a50151 0x1a0c05442439212 0xa562f080a884ff)) (q (w 0x25da14ec98b0151 0x124c11142a18926 0xa8e41580a88447 0x2a215dc9b70151) (w 0x124c2f942c18dce 0xb8e53480a8859b 0x2a2177ca670151 0x272405442f192e6))) (q (q (w 0xc2624984c885ef 0x2a218cc4930be1 0x22f40544321955a 0xd064cf80a88663) (w 0x2a21a6c38b0151 0x194054435d9036 0xe2e1c680a880cb 0x89a1c6c3950151)) (q (w 0x89405442278926 0xe4656780a8844b 0x2a21cac5510151 0x232c0544399955e) (w 0xfde55080a887b3 0x2a221aca710151 0x124c186445d9592 0x117e44e80a8861b))))) (q (q (q (q (w 0x2a2243cac50151 0xadc05444899066 0x127e54e80a8856f 0x2a2250c99d0151) (w 0xdd40544087810e 0x128e2498a7c86eb 0x2a21fac3f50151 0x554054413d827a)) (q (w 0x7660ec80a882ab 0x2a20fac49303e9 0x16a405444a58bd6 0x4600880a8895f) (w 0x2a224cc4990151 0x64405444b58c2e 0xfe01f80a88323 0x2a225cc6910151))) (q (q (w 0xe6c05443a7874e 0x99e24982668737 0x2a218ac3150151 0x4b4054409b8136) (w 0x16e249805a825b 0x2a2048c0910151 0x65c17540a38146 0x65e013828e8153)) (q (w 0x7c4175c345104d 0x222c3a2434591aa 0x44e0f881128927 0x1d1a25dc1430bd9) (w 0x11942e744bd95da 0x11960a6850109fe 0x1b62034c0691161 0x137428144bf8032)))) (q (q (q (w 0x1b2c08786588983 0xa2437f44c78c32 0x101c08e84750ebe 0x7dc0f388810006) (w 0x12a402f886f03f2 0x85420c82190852 0xa263b7807c823b 0xc2220cc2e10599)) (q (w 0x47a184c14905a2 0x47e081883905c2 0x1ebc23381f900bd 0x17e0818839023e) (w 0x130208fc86f1101 0x140c261814b10de 0x79c01641f988ce 0x1f2214c14313d2))) (q (q (w 0x101a0fcc2e103f2 0x119c0a581f906f2 0x47c07841f98832 0xb840fc839b0296) (w 0x24b432d411f88ce 0x18ec37086e30fae 0xcfa0fcc24d0036 0x79c300433f849a)) (q (w 0x6260c4850886f3 0x10a2015c02b0ded 0x1b8a20cc467029e 0x12a427d83e70822) (w 0x15d43c187d109aa 0x96436d82e90ae6 0x10a6246843d0dde 0x104422dc45b0e55))))))))) (q (q (q (q (q (q (q (q (w 0x15d42b087d110fa 0x35420044c18ade 0x248437b863d0822 0x1cda200c4c105d2) (w 0xac02a826d01aa 0x10442da851910fa 0xf9c12684010b26 0x6b41cb836b0852)) (q (w 0x106418482cd055a 0x119c02f833f023e 0x245426a4055849a 0x1bdc109872a81ab) (w 0x21f42e585650e6e 0x1704254801b1122 0xdac21e842900aa 0xab40d68397091a))) (q (q (w 0x93420c82cd0612 0xcfc08f805f08ce 0x35613680d480ab 0x84e252827d00f9) (w 0x21bc208821907b1 0x193c39b84930433 0x1a7c10c427d86d6 0x52c13e80d50dee)) (q (w 0x10f419f811f00be 0x119c247836b091a 0x35437c421980aa 0x123421e82190e8a) (w 0x86619f805f08ce 0xa24233839705ed 0x1540a58219094a 0x13f402a811c8433)))) (q (q (q (w 0x119c10c81ad0a02 0x6b448d80d4823b 0x119c4c985010dde 0xde448d421980be) (w 0xa2637786e901aa 0x10f430080d50ebd 0x10241ab81250916 0xa2416884fd0762)) (q (w 0x86408f805f08ce 0x49438f40d5823a 0xcfc06a86db05a2 0x6b410940d5823a) (w 0x119c06a82f7023b 0xdac3ea40d580aa 0x47412c848f05d2 0xb4423386db0dc6))) (q (q (w 0x286c015411d835a 0x9f428c8783052e 0x47420885b50b5e 0xdac02f833f07ce) (w 0x10f41d281e5040a 0xd5c204801b091a 0x220c0d6811f091e 0x12a40a5846709f6)) (q (w 0xae126805501aa 0xac2c9845b0895 0xe940f282050036 0x6b424783570812) (w 0x13ec1f3811f023a 0x354254888308ce 0x93402f833f00aa 0x12a444181ad0426))))) (q (q (q (q (w 0x2192015c05501aa 0x123c0f3833f0c02 0x13f41d8840906ae 0xab417b811f0a02) (w 0x35602a84670056 0x214c30084210ebd 0x3541f3824d0036 0x10241ab848f03ce)) (q (w 0x13f417b84a90762 0x15401582ad0a02 0xae233805f023e 0x199202ac2df0ce9) (w 0x255202fc4b313f6 0x253c081805f05ba 0xc23a874a81ab 0x47e50e859e823b))) (q (q (w 0x2b5a092c3a30435 0x154a109c4c505ae 0x2c454042198956 0x127210dc6cb0dc6) (w 0x15dc2e382e90526 0x13e42da85ab08b2 0xe1c12e88d10042 0x53c2194259878a)) (q (w 0xa264a4891084fb 0xdf2000c0010009 0x86a002c59707ce 0x103c02d421b8abe) (w 0x1d12166c5990fa2 0xf1c42942f78346 0x9b613682e88613 0x14a41abc4710a29)))) (q (q (q (w 0xe5e0a781e086f3 0x1d3a1ecc4850e9d 0x1e6c314440194aa 0x108c3e1811c8813) (w 0xc5c204411d884a 0x26cc21184330d0e 0x1cf40a5814d028e 0x109c212848b06d6)) (q (w 0x476200811d0d9e 0x1d2c23883d90c01 0x30c359411d823a 0x201426c41478b06) (w 0x10c421e814b876e 0x51c061840d0ce2 0xe0c05380790176 0x1984013865d012e))) (q (q (w 0x5362158410828f 0xf663bc80df07c9 0x282c39888890dd1 0xda41b5860110a6) (w 0xe4c18780f9068e 0x10ec09d80370186 0x29c21d813b004a 0x253c35f8147012e)) (q (w 0x216a012c079004e 0x9207cc0030c02 0x1812012c09714ae 0x1c120a3c66b15d6) (w 0x22841db43938ef6 0x9601280bc87cb 0x17fc37b86a313b9 0xf6436044018d92)))))) (q (q (q (q (q (w 0x2a3c01044098d92 0x1066398870f0d26 0x47400744238c02 0x3608e800c801f) (w 0xc12004c11d0011 0x4742034305823a 0x109608e85b6880f 0x26aa213c11d10dd)) (q (w 0x4740ad4429823a 0x10ae08e8a4c82b7 0x192218c11d14f1 0x4742c74065823a) (w 0x116e08e8ab88867 0x62a1fbc11d07ed 0x4742cf418b823a 0x121e08e8486890b))) (q (q (w 0x2ad2245c11d15b5 0x4741b84493823a 0x4608e801086e3 0x3c2118c11d0461) (w 0x47433b40f1823a 0xe9e08e83a6893b 0xbca1aac11d06a9 0x47409642f3823a)) (q (w 0x24608e8090825b 0x156208ec11d023d 0xb24089411f8162 0xdb2089c1f105f2) (w 0x226c17d811313c6 0x6cc4f48aa903e2 0xbe417d811313c6 0x3ea0d9caa903e2)))) (q (q (q (w 0x24340e6805d02a2 0x122c31280ad03d6 0x199401386cb04d2 0x23540f881b30206) (w 0x3ee0f888d505d6 0x10b410282090581 0x19140e6805d0b62 0x21e43a38a8b0dc6)) (q (w 0xcfc52f82d9034e 0x199401386cb0292 0x3ec0f881b30206 0x8240e441a7904e) (w 0x744216805d0b62 0x145c18841c9839a 0x7240c282990ace 0xb54124864501a2))) (q (q (w 0xbcc54986e30482 0x1b2c3a38a8b0626 0x7c40d981030cca 0x69c41382ad004e) (w 0x2a4c1a8808a81a3 0x69c06882d713ca 0x1caa045c1f1104e 0x11dc0a889c701be)) (q (w 0x19943718625015a 0x22c13481f10206 0x9c365802b0366 0x10c3954035806a) (w 0x6a068c0350e8e 0x11dc21e815100d6 0xd407d802706b2 0x3ec14680d103e2))))) (q (q (q (q (w 0x1cfc553808b004e 0x14ec42681d2806b 0x9b409e856f03da 0xa9c0c382ad0596) (w 0x2a7c10281510556 0x1c741ca406b9226 0xba417682ad03ae 0x1ae03587ef0ade)) (q (w 0x22e08380b90565 0x54405789c70d95 0x17344838625150a 0x127406f82690e36) (w 0x169c220888301aa 0x11c43a0807d0cca 0x1cfc3958215069a 0x141c06340d18dc6))) (q (q (w 0xcf206ac34f018a 0x14c4063883d0062 0x10f441f82af0b6a 0x16bc3c1861109b2) (w 0x9bc32c40318636 0xc6c0188443107e 0x5fa018c611107a 0x3ee3088661055e)) (q (w 0x41e1f389850a99 0x52413d815b024d 0x56e0db8600827b 0x16344f4804f0809) (w 0x2c41e5814a834f 0x209c30f843d04d2 0x1aac0f8842b02e2 0x64384831302b6)))) (q (q (q (w 0x7c40b8415b8602 0x1c5446a84410c02 0x102c2a0415b82b6 0x2e406f83d90bea) (w 0x197c386870b0e12 0x1b7418082ff05fa 0xf1c30f415b82b6 0x2bdc149891282e3)) (q (w 0x3220d9c26b154a 0x125c1fb84af03da 0x24dc47884a90196 0x18fc2a185c905a6) (w 0x165430086dd0e2e 0xf9c1f683ef0b36 0x17d408a869907b2 0x1c2c38687090172))) (q (q (w 0xbf40ad86f30cbe 0x1c3c180830305fe 0x56e0e7859a8193 0x72618082ff073d) (w 0x75c0f882ed0de5 0x13641b5843d0922 0x15dc2d585d50826 0xf141da859b1006)) (q (w 0x2ca0e7c30105fa 0x11c438741eb9006 0x32606482418e22 0xed2146c6010e1d) (w 0xfb4477417182e2 0xdac38687af0392 0x1c5c1aa809106fe 0x21c13f84891522))))))) (q (q (q (q (q (q (w 0x32436280270882 0xbfc0a642998e16 0x342b6414d8602 0x12d4436800f0012) (w 0xfb41f787170c7e 0x532006c70b07ce 0x9c379800d13b6 0x1c3438580c90d8a)) (q (w 0x7b40e9400d86d6 0x10e438783610c02 0x1b14006844502ba 0x45432f400d8192) (w 0xa340968269039e 0x1b1401386f30e1a 0xa6438a87090192 0x6441228430829b))) (q (q (w 0x4440a4880f031e 0x4b40c8818e848b 0x7941d687b712ca 0x524088824507ae) (w 0x6464f1828e831f 0x91606486c5004e 0x91411a83d70641 0x133c3008161025a)) (q (w 0x53406486c5031e 0x2a0c15d418f8e1e 0x16740e4870c846b 0x8d436e82e70ade) (w 0x73413481d703ce 0x9c3798161025a 0x1c5c38580c90d8a 0x63e387818f0c02)))) (q (q (q (w 0xd5409884750d55 0x3243628087035e 0x23f20c7c18f0e1e 0x1c340e483ed0b3a) (w 0x1c2c38b818f06d6 0xcc20c7c14d077a 0x22fc0d7801102fa 0x1b12008c441010e)) (q (w 0x1802043c0c9032e 0x71c0f283d7101e 0x5340be80870222 0x32436280110e1e) (w 0x21e0c7800d0922 0x1c3c043812d0c01 0xe9a043c0c90d8a 0x269c1d683ab0b82))) (q (q (w 0x21c221844507a2 0x5340c7800d0022 0x3612080c90d8a 0xc0417e81710e11) (w 0x21e0db828c8023 0x9a42e480b714ed 0x1c2400881cf0b2a 0x11c438884410e2a)) (q (w 0xc04181814f0f86 0x1bcc32f8115001a 0x21c355870d004e 0x402006c0c90d8a) (w 0x15dc2a182ed045e 0x36006870e8023 0x21e3a380190df1 0x287408e82cb07ed))))) (q (q (q (q (w 0x112414084a2816f 0x38c558838a8193 0x604206414d843a 0xb3c0a682e30012) (w 0x1baa004c2ef0596 0x22e407e414d8096 0x63e23c884282e3 0x21ca0cbca950d5d)) (q (w 0x1cac311879b062e 0x299409886c906d6 0xb6c37b819703da 0x4c638c818f0e66) (w 0xa1417d81fb0065 0x5c20c7c94f0206 0x1124198417181be 0xc141af877c832f))) (q (q (w 0x10e448383d30756 0x60410a84b91336 0xee20cbc19702f2 0xc5c401801b055e) (w 0x5e40c083bd0872 0x2a3c238876682f3 0x12ec554840f1096 0xef40bc85ab02fa)) (q (w 0x5e6098818f032e 0xcbc0e3c8730d71 0xf4c230833312c6 0x2944254821f09d6) (w 0xfb442585ad0bca 0x4c40c78179077a 0x73e439884e8393 0xccc4b1832f0e82)))) (q (q (q (w 0x138c237821f07a6 0x266c0a181c90892 0x1d9a0e4c19702f2 0xccc4b1832f039e) (w 0x138c237821f07a6 0x7244cd81430892 0x97a0bcc19702f2 0x57401f80c30fce)) (q (w 0x5e401fc28115ba 0x1d9c238876082bb 0x72621383a882f3 0x50c23588a9043e) (w 0x5e453783a8839f 0x574454821f039e 0xc5c0e341cf832e 0x16ac40188e501ea))) (q (q (w 0xe0400d83c71096 0x29bc02384b083cf 0xfb40f383a906d6 0x6c454821f0952) (w 0x63c0cb815d007e 0x2aa201fc131039e 0x22a410f803f0392 0xfa4479403f82ba)) (q (w 0x8f4023c00d07d6 0x104c26c80c50652 0x1d1c25e8527081e 0x170a098c4d10eae) (w 0x2a7c00d4117822e 0x6fc176856f0fde 0x6f448e415d8386 0x9ac05c815d0efe)))))) (q (q (q (q (q (w 0x63e391824d0c5a 0x1f741f1836b0a6d 0x1d9c29e83ed105a 0x32c3a0839111e2) (w 0x69421c80b7023a 0x1c7418f8b0b02c6 0x63c001839500e6 0x2de15687230172)) (q (w 0x2dc36980370731 0xb3c24340b7855a 0x1af208ec3990596 0x150c06588cf08a6) (w 0x63e2d5859d0b6a 0x58409682690021 0x1ba43008a990cb6 0x144419041978f62))) (q (q (w 0xad425481970942 0x16d427884eb055a 0x16b42f285ab0b3a 0x12a40128320837b) (w 0x55415684ef0393 0x16b42f2818f0942 0x9c00089db037a 0x6e4001418f87da)) (q (w 0x5b40cf8067045a 0x25fc4c0826903ae 0x107c0c78197056a 0x276c1f6824d037a) (w 0x14642bb80270002 0x2441ab416d8b6a 0x14a4505836b007e 0x5b42078411077a)))) (q (q (q (w 0xfb4013800113b6 0x23b40bd81268123 0x12c35c41278502 0x63e0eb8a2c82db) (w 0x2c00380e313c1 0xa8c2168330800f 0x65e08a81da81c7 0x14540cfc0af0211)) (q (w 0x192c31687410e46 0x11a0dcc66d0e66 0x225420d84d9064a 0x1e0c3a6876504ea) (w 0x16ac425840f0a7e 0x4543918af70a76 0x2a140718262837b 0x18425282a3012e))) (q (q (w 0x1c3758271037a 0x103c42583e70ece 0x2bdc29d856f0b56 0x18b40dc87230a2a) (w 0x9c1108701022a 0x1e3a0866d0e66 0x259c102838300c1 0xab41de86eb052e)) (q (w 0x8541a68315126e 0xf9c3d483ed0ece 0x1ff429e85630e66 0x145420740618a7e) (w 0x23c429d85ab00c2 0x2974030c7230e82 0x19b400386d30e82 0x212c1198046812f))))) (q (q (q (q (w 0x1e0c2d584d7081e 0x1e2c29f853b0646 0x2e447888df0f2a 0x1c042ec811501c7) (w 0x4563b286d30e9a 0x18b4087826f01c5 0x1c8c04b87650eee 0x1d0433687330e9a)) (q (w 0x11a003c0070da6 0x103c42582330652 0x1e0c2d584d709b2 0x1e5446d853f0a76) (w 0x2664380409781fa 0x1d9c1a682ad05ba 0x16ac207884b07ce 0x3f4084853b0c96))) (q (q (w 0x15fa0dcc10f015a 0x3418341bd801a 0x76e0068580839f 0x16120f3c00d0ee9) (w 0x3428241ed801a 0x8b6006823a83f7 0xd0a010c00d0041 0x34066422f801a)) (q (w 0x8d60068462819b 0x38211dc00d07f1 0x3404640e1801a 0x4ae006812a811b) (w 0x77205ac00d0169 0x340bb41dd801a 0x906006825882ef 0x2a5a006c00d01a9)))) (q (q (q (w 0x9a4271817b05e2 0x103c2da857705d2 0x81c16487a90e02 0x35610a82ad05a6) (w 0x117425c83410145 0x243c1d583a5052a 0x5ee06a834d042a 0x64380846d156d)) (q (w 0x19413486b906b6 0x103c2da857702f6 0x35427e834d07ce 0x8da032c767042a) (w 0x36405b801f03f6 0x247432583b901ba 0x1d3449680b911e2 0x150c2bb83ed0d2e))) (q (q (w 0x17942d588030b6a 0x2de391884b0b5a 0x1c0406ac2c707ed 0x23c405b864b0196) (w 0x1c8c01f883d125a 0x19442585b50a86 0x12e35c804b0da6 0xe2004c00908bd)) (q (w 0x9c000406587f6 0x13e46a804e8003 0x1c6a05bc4b3131d 0x1ffc478405b80b6) (w 0x11c429440d98172 0x81e137800c82f7 0x12b410581fb03cd 0x27443b420b84a2)))))))) (q (q (q (q (q (q (w 0x27614e824304f6 0x1ce442a80d30d1d 0x66427842378ca2 0x5407041998572) (w 0x20e02080c70106 0xcac00a83eb0255 0x31c062840f0826 0x1042ae852f0fa2)) (q (w 0x43c353825111b6 0x37400640e1815a 0x1eec2078413002a 0x145c3e880c701fa) (w 0x36056810f0a5e 0x3741f5849511a1 0x153c0fd81cf041e 0xe8405285230a4a))) (q (q (w 0x3141968017010a 0x56119810f018e 0xfac194820b0119 0x103c20980dd003a) (w 0x14ec2da80fd0f76 0x8cc00a852b0a62 0x157442e84d904a6 0x2b4070800d0bb6)) (q (w 0xa00ac3cf021e 0x404176814d037e 0x14bc29d85750ef2 0x9c380810f0a56) (w 0x19b40b6825a803b 0xfac1f487e8810b 0xbb4207819b02de 0x14ec11c856f0b56)))) (q (q (q (w 0x1e5407e84370656 0x7406380c5010a 0x1c041e7866d021e 0x226c214401d804e) (w 0x12440c0828a810b 0x2360f882fb1136 0x212056c1ef0d29 0x1bc0b1815900ee)) (q (w 0x253c01980ad03de 0x7fc145406f8206 0xa141aa4077804e 0xcdc4af889b00ee) (w 0x40c32486b90402 0x48c03786010232 0x1804302806f0c02 0x18ac037c12100de))) (q (q (w 0x6940d682a880ef 0x2ae05588d6810b 0x1192056c36b0b7d 0x1ab2087c2df080e) (w 0x32606482290502 0x79208cc1df0005 0x792090c18d038a 0x15a2091c247047e)) (q (w 0x18cc06f820907da 0xab416382dd0c36 0x5361018a7e8257 0x74c0ea817d0925) (w 0xc8c00f808e82b3 0x2e426989670826 0x16643c5897d0082 0x824489855d0fa2))))) (q (q (q (q (w 0x157c46c81e48083 0x103c21085b50952 0x2060408604811f 0x1ba42a180590cd5) (w 0x2af442580430b6a 0x18ac398807708f2 0x35205cc0270da2 0x23c437486490196)) (q (w 0x71c33580590f4a 0x150c40180f5062e 0x212c20c85b50b56 0x9c368807709d2) (w 0x2e43af87310c56 0xdcc04040598e42 0x37c324879505ba 0x2c43988077125a))) (q (q (w 0x19ac01386d10c56 0x1643b080190dd2 0x16639080b90eb6 0x5c0ba812f02ed) (w 0x47c12e84d90656 0x157c2d585d5018e 0x23042cd88030a62 0x20613780b10142)) (q (w 0x157454080df01c5 0x19ac496800d002a 0x1d24349805904de 0x1c84058873100ee) (w 0x14a401386d10c56 0x16d42a1814680b3 0x2af4220884b09b6 0x2c439884730d72)))) (q (q (q (w 0x1b4403b87210a52 0x164001862b004e 0xab4136407789a2 0x16d4254857709fe) (w 0x8da050c4130f22 0x19cc3198729015e 0x29c05582ae8173 0x125c22c852881ab)) (q (w 0x1884311838707be 0x10442d585c70b3a 0x11c450740e38c4a 0x1f4505411f8c42) (w 0xc7408f8515077a 0x6ac177411f8c4a 0x8ac1a0412f84f6 0x13f409780a30bae))) (q (q (w 0x1e8a051c37508d2 0xad452785a1014e 0x1f02097c0df1476 0x15c2f74147853e) (w 0x12c40eb807506d6 0x16742bb85ab05da 0x13dc1f0805d0b46 0x9ec54489bb0196)) (q (w 0x1394454818304d2 0x188c312862109c2 0x9c30e80ed0c22 0xa202bc0c3028e) (w 0xa6124827b1262 0x2a240c583d51375 0x1f9430780290192 0x14e40a380570952)))))) (q (q (q (q (w 0x30c076861d025e 0x13a450583bd004e 0xe1c08f862507da 0x15e30886230c42) (w 0x2a241438b031199 0xef427288a90bae 0x145203ac6211416 0x5ec042850b091e)) (q (w 0x12a40718a8906d6 0x14e4065807512a6 0x1a14069860f149e 0x18941f68621070e) (w 0x188c02b82af023e 0x9a43ef40858c22 0x11340248a23055a 0xde40a18a0b115e))) (q (q (w 0xecc18784a90c3a 0x1d44a981e90762 0x1a1406580d30c1e 0xabc527853909d2) (w 0x18841c3811f07da 0x15c31286110c46 0x282c0428319010a 0x3b2024c11f09d2)) (q (w 0x282c024805781de 0x175c4fc40498c4a 0x1894048862280eb 0x8d2042c049023e) (w 0x8b40cc845308f6 0x14f41a485630bca 0x37c3d588b7007a 0xefc3138611055e)))) (q (q (q (w 0x18641f686210786 0x188c31287a1010a 0x1a1201ec049023e 0x7141c184e5158e) (w 0x110450540858682 0x18840b2837901c7 0x188c08f86250122 0x4be0248a0b007e)) (q (w 0x4bc58186010a51 0x18441578085090e 0x282c01f83ed077a 0x12401e85390122) (w 0x3cc312811f0c46 0x139201ec6251416 0x9ec09e82110052 0x12602b86248053))) (q (q (w 0xa601c80290035 0x6c02bc8190281 0x62c4f040f38072 0x47e01c801b00ca) (w 0x22640a681ef0611 0x28a097c05f0066 0x1294051c35d042a 0xe4093829d0d0e)) (q (w 0x30407e413d8036 0xfd42b8853d05d2 0x30c08e8547057e 0x9c37a80d70cc2) (w 0xa7434389bb0196 0xe400d821d024e 0xef4505813d063a 0x30601e83c70e32))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1499200),(1,1425454),(2,2821208983389333620091991247896895687502331926),(3,1080944732324888602),(4,842273747042017394),(6,71281879755114352782148243267682295833),(7,98967590600851),(8,1072108970650359255324858507286),(10,164713282907300581937537245383196120678425),(12,16980123835),(13,1491030),(14,4868231427504917901842192254836758),(16,2332739577028116335812482997436448),(18,1728663),(19,1581239),(20,136903694655574),(21,139104395567159),(22,9187564040474582171816),(24,874050957146116978146604744734),(25,1179681),(26,12953444448),(27,12550856839),(28,1523798),(29,134702188298408),(30,729112),(31,16711491698),(32,10505658187620803681588654651823965248114730991647),(33,8892199941072168656987),(34,704559),(35,2515308503280075556285756197109812),(36,16710377496),(37,5050914259049611347184027532197920),(38,9298276038363923882159),(39,1121528811319894190),(40,14564114486),(41,12618689902352678830102),(42,1139547609687826589),(43,6936818045462169100422),(44,106114617000033),(45,1540294300922478647),(47,1277985),(48,616566679319658336853006999578),(50,86322065752150),(51,101167352119471),(52,299616249482075199291347124249),(53,22015953770196533886571634690275660586089066004511),(54,10552618576334530732097),(55,6509830169),(58,9187451429043353919642),(59,136902150537313),(60,1237131),(61,113647919167118731203190840),(62,139104932995288),(63,1116995523670302840),(64,164713282907300591005624658191025212489753),(65,214036185039945389884543622185169514101459907418177551),(66,41376602832324178097284382141354074134),(67,102812659482688),(68,12618009843415447429145),(69,26296534919090934823247901),(70,74962293083605374416052384),(71,285857295099459439154265002365190611927062),(72,824227458936741979),(75,1349350269887736214376938461898709597021224982),(76,12886179904),(77,124257364795506),(78,136901480063090),(80,42041297796421577053251128640680681504),(81,76473745564588280112283762),(84,11806208974138261200928),(85,100617462079638),(86,710650424794948486339376709657),(89,1020135437826175645975857856537),(90,1012721392360838498943123038222),(91,7084369465204999159839),(92,1134992876326772768),(94,1491095),(95,1121528812326428718),(96,7651205209),(97,16711606407),(100,1121496924610175091),(102,15089589791726120427526),(103,157236202831886),(104,9335174000970824564832),(106,12148138007),(107,704545),(108,26297162157928485549760538),(112,16617317566374688207582504735411003417),(113,16175145049),(114,12618392664777339625542),(116,12483518599),(118,12885172248),(119,136902150463521),(120,9335137985368885264541),(121,846772948824014934),(122,12618009843414642122777),(124,95667175546895),(125,55010367980501777648975902),(127,12986944724889504055321),(130,3793263718511453111298992850067481),(131,1121499123699916830),(132,3579078226246335963158),(133,94905288935630121780789279),(135,1139543210299138205),(136,100617462112370),(137,1085473625619161248),(138,2765619107595204950145381918234197714673066010),(139,11806208973589243469849),(140,95665095450673),(141,1139543208688459806),(142,6899906534668695027826),(143,9334863241599473729622),(144,1121511768084078706),(145,115461137539186),(146,14564352115),(147,1121515067021910185),(148,102816485367922),(149,32071459162475932184355256359138353176),(150,1085468677548400754),(151,5050854839742811406745565061718041),(152,34349213789589285292483401352783769635786288472086),(153,12618090910408166268950),(154,842273747243294867),(155,94018043199622),(156,806240551976616082),(157,124804368777350),(159,95117554827398),(163,9298280512273448853638),(165,36573843362474465589395478),(167,1859699),(169,179225227747334),(170,842273745968218226),(171,1121502421430018193),(172,833264898855452814),(173,6957299824448018501093261901553686),(174,450629821410730217863016341519),(175,86443951878440389670305818),(178,8560154041396520230999),(179,819750800968704134),(180,12654876294568583880726),(181,2515266397298923009770605854867484),(182,131953946189936),(184,27505276271257128777539606),(185,110514207506569),(187,14315123814493904920648),(188,16913399932),(189,925785),(191,284755528844462396549617623062),(196,96768768712843),(199,96216797290535),(200,9150449853955390734511),(201,4362346520),(203,37782510941170765541007391),(206,1085468677548400809),(207,29319808829440770670043161),(208,136352328237113),(209,1135043453593067613),(211,76171514199767610885062830),(212,1121502422638174368),(215,136905372598445),(216,1022573837773095336522956595222),(217,6491138682434297600114784385359897),(220,338961116605600279790607406148592083353625),(221,3288653839),(222,1787984033285242952),(224,284753715345052498618726211606),(226,136905640812658),(228,842273745766621298),(229,134155586912370),(231,1805998431794724936),(236,6936818045460558168178),(237,1824012830304206920),(238,29233222134314316329594321042099601097795785900042),(240,15168036999),(242,134154512908402),(243,1747451636638908488),(245,849299712404793168039778713625),(246,1837523629186318408),(249,842271545871089778),(250,9334894774494520754291),(252,837755300718526519),(254,134705409581170),(255,16174620817),(257,106114483200145),(259,209531928449054416897175884165599798392596960473333766),(262,11289920813158069854226),(265,1139547607875911861),(266,139104933027954),(268,37783396492984790827851801),(269,1072112295786884207889086873625),(270,102816619585650),(271,136905641074802),(272,100617327632498),(273,6899902034917157068915),(274,9003029023752843591794),(275,6936818044912748806259),(279,7626493056676983223126425174900808),(280,1121528812595151024),(285,15052993577442286829597),(288,164715775209795164509659265784986474922016),(293,12214067223),(295,132504507252903),(301,1080966172666748955),(306,842273747377504403),(307,1540367420056559704),(312,11806208973589042167833),(316,11806699895636045004832),(318,15570878579),(319,1121528812863660146),(324,7505108112779465355210474054443063),(334,1121515066753458290),(336,6863013045421294633075),(343,1490967),(347,1121515067424546930),(350,102816485294234),(358,129661537319185482252738592),(377,7121294495597542572193),(379,138555109081181),(388,95663485018137),(389,2031833),(390,9187564017384435327091),(393,138554639917225),(394,1139547609688113266),(396,1135044008248418419),(400,1098993770350174322),(403,328052308252839988871399135960322678136854),(410,37783101264017565484982304),(412,136905574031544),(413,13023964301730452537376),(416,1121511768487010418),(418,1121528811319918767),(425,76171219011303095710113963),(426,1121528810447405224),(430,1139547609419415666),(434,1585388571379564576),(439,124256626532518),(440,98967590600871),(443,72846156394952057429475470),(446,42041297796418856933272514776873041942),(448,1966104),(454,1032495794575179479632694444058),(455,842270998598623371),(457,86447346552299937019469846),(459,11745157235),(460,6936818045460960821362),(461,1139527816330846322),(462,10552375365456609140758),(486,98967590600794),(492,27506087995559712257204246),(498,240186967199498103152007438358),(504,1896107256035295254),(507,6936818041063652671602),(510,206716307021912),(512,475423986523446134224198033430),(516,460568703764553252039676911638),(523,309521584070535900715876286496),(525,3579060201952221806617),(529,76168746620626578298298400),(530,98968060395688),(531,16174973137),(535,102815948431456),(536,842274297670369430),(537,6899906541266771706006),(538,1121528812863398002),(539,19647258430245742634549270),(543,1621357445551554600),(549,55009666959171736945557530),(551,37782289539703984942719001),(552,309521583664748077784295014425),(554,1425494),(555,1032479775976032704315389599826),(557,7121285484550198460570),(559,842273747041992818),(571,837766299459616934),(574,8338770595064162148502),(576,36574175444400737622622240),(578,810744151738220686),(579,98967590600818),(588,1139531664957284466),(589,13651694059681800183858),(591,1121523863517569138),(594,1139547609687761010),(595,12654984380961251581974),(599,9334894770645156020338),(602,1139531664151781490),(603,4464548965583463874585),(605,1135039609665093801),(607,869297544634531894),(611,12214255649),(633,1139547611097038878),(645,130304678666394),(646,36574286205931623916429337),(649,15089887040847405711394),(650,16107044953),(651,3514655),(655,309521584107469935555471933472),(656,15237447501882203758617),(662,3449113),(663,3514649),(664,3547417),(669,3383583),(673,3547423),(676,132506319184041),(678,16912195614),(679,3186995),(682,710652844971044110869247524896),(683,34760233285634986286137366),(685,136904835801300),(687,3547447),(689,3416379),(693,1085495066498539680),(699,3547457),(700,3187015),(708,864776898751496253),(709,284753715345052483775252078606),(715,284755528881373903497283764246),(723,136905574195384),(732,1121523862846480534),(735,710650428004830577800832614425),(740,3416435),(742,16711958729),(745,842270998531358858),(747,102816753819802),(751,86441553801710807428620317),(753,842259452384034912),(755,136905372311633),(756,106114483200033),(766,475406757559489587491872391193),(768,1425515),(795,1139547609419407541),(803,4612122915974116999197),(810,1139544862251253964),(811,8356976741353006003812947211067424),(820,9335174003719268589713),(826,1139547609687883957),(830,837768498281513018),(834,27808651527870649867649046),(835,98967590600790),(859,136903694753961),(860,1966254),(867,1499169),(879,1139531664017686696),(910,11812593799),(956,10551947470165694996502),(959,19647110820264355939139598),(960,1072112597870639041122626953241),(961,3449209),(970,29319698112917294823981078),(972,102266461053066),(974,1080943081916342302),(981,86441553801713007995387935),(984,16107651130),(986,1085495065290580110),(990,139104596893867),(998,1139513522008596634),(1000,3514721),(1004,3449143),(1011,12013723782),(1013,100617126535338),(1014,29319845722916825407553568),(1015,3383607),(1016,136904365695145),(1022,3449175),(1024,26599578080260235488083990),(1025,3383639),(1027,136905372442797),(1031,100617260753046),(1034,6457108103609828458526),(1035,842269349196906635),(1043,1085473625686343855),(1047,68311614263863674535338006),(1051,132504440135849),(1054,1966110),(1057,1966170),(1058,12282290206),(1059,85768349671451),(1061,12987070831177367224352),(1064,136351656190009),(1065,1425504),(1066,16912711773),(1071,1135043453391888414),(1078,1139543211641249949),(1082,849303339624973870246088081440),(1083,14564352146),(1084,103915594293390),(1089,1139544862318100653),(1095,309519770017737215563647942678),(1098,13872496542762007986201),(1099,113643639274792352479641625),(1100,1121515067424448672),(1103,869297544030929050),(1112,10551929440923711389721),(1119,136905372598448),(1120,29319698144468883111936022),(1128,29319845736440270149648410),(1129,12987016787981636984849),(1130,139104932995265),(1131,101167352111254),(1133,16926990841650492131721238),(1134,26599578134303431016497166),(1135,26599578080272879938953242),(1136,132506319249577),(1138,16107618358),(1144,10551929453568162258970),(1152,134702725243034),(1166,10551929453568162258958),(1168,96721149956649937485103136),(1171,3579060207452397232153),(1172,18943527341844850648433164718503567378),(1174,29319808829440772280672285),(1179,1139544860908806301),(1180,1085473625619234989),(1190,9002812801486598889555),(1191,1572897),(1192,15975290227836303171606),(1197,1139514622124294240),(1200,37783211944482009621430304),(1206,37783396411922195417628697),(1212,11807033199941621514272),(1215,11806479192865622130720),(1217,1139547610493149365),(1220,842273746773524627),(1222,842273747780214938),(1228,2398346975798534291481),(1229,1777869),(1240,98967590600734),(1244,36574286124867380446691360),(1245,102816283992218),(1250,842269349196808334),(1251,16926990787607296603275286),(1256,138544975421470),(1258,132505178218652),(1260,284755528844466903997535723542),(1265,102266997956777),(1273,36573585126059735993524249),(1275,1425438),(1285,2031705),(1286,1121515066753458342),(1296,10551785325185745502233),(1297,15570763865),(1300,8892267494516890919078),(1307,136904768463029),(1312,1540294300922478614),(1314,1134973634403524694),(1317,85772310077578),(1319,27808651527885493341773846),(1324,124806650757288),(1334,309521584070549423609117614102),(1337,824254950485975175),(1339,101167352135855),(1344,11437499272096421175318),(1348,98967590600728),(1350,75262753488934623635546208),(1353,98967590600800),(1356,12482723863),(1359,11437373169657520111647),(1361,6899875013319594303622),(1368,1022419930287661190),(1371,96720965439677298989531168),(1387,1139547611298496696),(1388,1139547607540367541),(1391,1012665177679264893948108488729),(1393,1966127),(1395,124258102993071),(1402,54102640413455298880331802),(1411,1121528810917191853),(1413,11745443975),(1415,9335174029558261653676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048908 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e02051c0a30629 0x4a437c866504d6 0x1b2c38d83bd056e 0x4a617080d081fb) (w 0x4f644c85e91525 0x11416880f30005 0x3ce00d80c30072 0xe3c0738a4b04c9)) (q (w 0xe434389bb0036 0x51c4dd806508aa 0x49c34380c301e6 0xf1c00d80390052) (w 0xa601e8a0b077a 0xef450681610611 0x39e38d803d1416 0x9cc4bf81170805))) (q (q (w 0x6f413885130b4a 0x14ec1a5856f03da 0x2bc1ec8779149e 0x15bc0548170822f) (w 0x1de408b853b0562 0x1cec34686f9129e 0xa22054c665015e 0x112c29e82690b92)) (q (w 0x199406f871b0ef2 0x4ba08bc6cb0412 0x2a401381170206 0xf041e48a0b077a) (w 0x1994057872b070e 0x45e014871b007a 0x1d0423980570005 0x282c093895b00fa)))) (q (q (q (w 0x21543424057877a 0x51c4dd80cb0bc6 0x30c4a78a9300ae 0xef4013812701ce) (w 0x2bc39583871416 0x1b8c38d803d0cca 0x2c3a02bc029022e 0x5240a2895b00fa)) (q (w 0x79c2bc815281cf 0x1a1406c801307e6 0x191403a80cb0bc6 0xef40738747089e) (w 0xf041e4873b1416 0x1994057872b070e 0x45c371871b007a 0x1d601480570d96))) (q (q (w 0xab416782c5016d 0x366332842f044e 0x12ea073c17b0e81 0x1f42268a2302fa) (w 0x2a4c50583bd01ce 0x45c371805701b2 0x4f202bc0750052 0x40c4a7805f0352)) (q (w 0xa408b86e300ae 0x2532014ca0b077a 0x71405484e5047e 0x248202bc71b056e) (w 0x1d61ae812904d2 0x1d1c4bf89290215 0x2a4138838900ea 0x1cec12680270df2))))) (q (q (q (q (w 0xfc02b8487032a 0x14ec2b7853d0ac6 0x1cac38d80af0ef2 0x1d1a03ec6650dc6) (w 0x15bc06f80750bfa 0x1c6c05787790a76 0x214a03ac6e30e56 0x1f43658075006a)) (q (w 0x1b8c02b84870cca 0x1cac38d83c90782 0xfc1de803d0182 0x17a03ac0291416) (w 0x121c03a894f0bd2 0xfc1de86e300ae 0xf041e4872b1416 0xf401480c10e36))) (q (q (w 0x15e4009815280af 0xeec2eb81e70bc6 0x13942cd885507e6 0x71407e80850706) (w 0x1cac39d8341053a 0x199405783c10792 0x28c3a3871b007a 0xef4505803f00ae)) (q (w 0x14f2009c0290182 0x21542c488b1071a 0x87422f80090196 0x1d1c395871b004e) (w 0x1c6c07181648013 0xef4051842f0012 0xf4060866500ae 0x4c243817b0a2a)))) (q (q (q (w 0x1d60148a0b007e 0xa94065826915e9 0x1d4162889f1272 0x24365817b0a2a) (w 0xf40098487085e 0x28c06086650e36 0x282c014803f00ae 0x17a42434009877a)) (q (w 0x244a7805f056e 0xef45058029007e 0x175c48084e48013 0x47c0a788e08027) (w 0xa601c8065131a 0xf63948a450a3d 0xdc08480290c81 0x1c6438d80390cc2))) (q (q (w 0x75c23e860080af 0x15dc176814f0e42 0x19041f7840f0b6a 0x15c01b80a70052) (w 0x1c8c01c8719007a 0x9c37a82750902 0x126a014c7270e36 0x193c3e68937040a)) (q (w 0xe4c06583e705ee 0x22c42e4859713b2 0x166c2ca80af0a86 0x1d1439b82670ce2) (w 0xf60048029004e 0x772002c3870009 0x15e2bb85430a62 0x3fc3ca85b501b6)))))) (q (q (q (q (q (w 0xc5c573860080eb 0x200c1dc814f0e62 0x1ccc03a836b0166 0x1a2439686630dc2) (w 0x413a8481000a 0x200c1b5865680fb 0x24099817f14da 0xad420b408584ea)) (q (w 0x21437087390147 0x2a600482750902 0x1f6004807d0002 0xc5c0a788450875) (w 0x9041f38875076a 0xe1c013865d0ca6 0x28c33940c18cc6 0x2a6432e82750182))) (q (q (w 0xf403e80af004e 0x14a03ec0090052 0x2b9c00883170b36 0x53c398860102c2) (w 0x2413a80050cc6 0xf400480290002 0x33c04188b080a7 0x191c2ee85430a62)) (q (w 0x1a243318739112e 0x2413a8481010a 0x1bdc4478706810b 0xa40138053010a) (w 0x1f4148803d0012 0x18044c4881480a7 0xdc148866b108a 0x14c05380af0147)))) (q (q (q (w 0x14e03e80090052 0xedc06e80570b35 0xe1c057806904ea 0x1cec39586650df2) (w 0x9c01e80530d1a 0x382014c0090052 0x1f3400c82050342 0x23c43bc80cb0dde)) (q (w 0x165c2a1864f05ee 0x19c4058859b125a 0x1d4c34e86d704ce 0xa400d80090e6e) (w 0xd7c0f580e4807b 0x1ccc0a7882f062e 0x120400d80050d92 0x2a4148808480a7))) (q (q (w 0x6c004885100a6 0x12fc3604053855e 0x1a42cb80df07da 0x9bc0d086590d92) (w 0x5202bc2af0036 0x37c20e84090cf6 0x2764034814b07ba 0x10203ec3870b2e)) (q (w 0x1f4416680ff069e 0x1b243708a810aba 0x10603e86890e5a 0x198c32d84a70265) (w 0x52020c0410cb2 0x19fc36186fb13b2 0x5203ec65d0dee 0x1b64042c6a10eae))))) (q (q (q (q (w 0x2472054c9d914da 0x14c41ff88f10106 0x12ac2ee89b90a86 0x1a243648739112e) (w 0x217c28640838152 0x6404186590cc6 0x15c020829100fa 0x6c00482af00a6)) (q (w 0x21a01ec03d0052 0x15bc295854303ba 0x3740d8859b0dc6 0x9bc02d821901be) (w 0xe1c034850d055e 0x1cac33287450d96 0x2401e868d0e76 0x86a014c0290036))) (q (q (w 0x2904536859b010e 0x9c263826f0e56 0x1d144a7810d015e 0xa406b806f0cca) (w 0xb4c1cc40298012 0x10619d884a807b 0x2941588adf0189 0x7b41068525052e)) (q (w 0xe241a7854f039e 0x9c42078177070a 0x15bc2d58323076e 0x1e542b1852d0ffa) (w 0x14f429f853b0836 0x934377839301be 0x9c382869d0ea6 0x19c439b80af0212)))) (q (q (q (w 0xab40e4896080a7 0xe643b681a302aa 0x26c01b803d1562 0x2bc084864f00a6) (w 0x14e39b87270ce2 0x1d243bc80ad00e9 0x9d430089f70d26 0x2ac012812280af)) (q (w 0x9c09689e3051e 0x1ba40578056804b 0x24012860113ee 0x2bc00e405b8072) (w 0x120401c805b0cda 0x180200ec2750012 0x743998731004a 0x413a80090902))) (q (q (w 0x76004802900a6 0x234425483830641 0x16e1f780d31372 0xe6439482ad12d9) (w 0x9d402d8641007a 0x9c37a87190cc2 0x1a613a810480b7 0x28c25b82ad03b1)) (q (w 0xdc01e863507de 0xe6431a407d80d2 0x19cc25b8647055a 0x1a4331807d0a9a) (w 0x401b805b04ea 0x240148053003a 0x9c0c8812c803b 0x1d02029c21d0222))))))) (q (q (q (q (q (q (w 0x1cfc4298471004a 0x199202dc01d0052 0x1c6c014805b00d2 0x9c00e86f90e8a) (w 0x75c23b401d8d8e 0x15d44e3897902a2 0x1d9400680df0056 0x1d7c23886010ce2)) (q (w 0x1bbc05880410eda 0x1cdc3a9869d0dae 0x74428801b0012 0x56075801480b7) (w 0x19ec37281f90cb6 0x96c08a40698d82 0xc41b2407d8cda 0xc6004810f096a))) (q (q (w 0xc431a83ef13e5 0x20418b8837090e 0x199c33981b70056 0x10419380570cb2) (w 0xb94185806900fa 0x2400d805b0902 0x74157802910a2 0x14b410384b68063)) (q (w 0x3d42b980230526 0x36c0d9825304a2 0x2cc47887ef1006 0x210c03a836b0b7e) (w 0x1cb433186c90dc2 0x2415780310d12 0x16c00e88510036 0x16ac1c185208047)))) (q (q (q (w 0x10fa018c40f011e 0x76c11785bb08fe 0x103c425838507d6 0x1ff42d58323076e) (w 0x14ec20d87950f06 0x19643bc80df0a7e 0x9dc36686c90d82 0x1e0c1fe404184de)) (q (w 0x1de406f853f012e 0x103c00b820680af 0x157c2d580c704a6 0x166c40180db0a62) (w 0x5e07a88df124e 0x225411e832b008d 0x31c207884b07fa 0x14c42d585d5018a))) (q (q (w 0x3d4460859b1006 0x12d41b840478162 0x28a41f382f708ce 0xdac2078837091e) (w 0x237c3ca85ab062e 0x1d940f8853b0c9e 0x18043bc810901be 0x1bbc3af867108e2)) (q (w 0x6c39b86d70e0a 0x7c43c1807a80b7 0x37c300853f0f2a 0x196436888e50ef2) (w 0x1ee36486c10d86 0x20dc24c886d14b1 0x27dc2a68635105e 0xfbc18b865d107a))))) (q (q (q (q (w 0x1ec034804700ae 0x11e1f3801b0082 0xae0158499090d 0x10b40e983631451) (w 0x20bc41b802b009a 0x5c300831703e2 0x1bdc37088430e62 0x11c344872d0cc6)) (q (w 0x10403d803107ce 0xa400482af00b6 0x5e011801d0036 0x14b43e8884b0261) (w 0x8e2b985750f06 0x15744bc818f04a5 0x1804006807f0aea 0x1a7436b875f0ce2))) (q (q (w 0x214400487370ea6 0x5cc078402b855e 0x1cc0b1831f005e 0xbe16984af0736) (w 0x2adc21e81d706a5 0x1b64011845112f2 0x4243008639005e 0x1b2432c86d111ca)) (q (w 0xabc01488510012 0x7400b802b017a 0x16fc017815e8047 0x11e08a883c8083) (w 0x16fc02088f113ed 0xdf41b583db008e 0xf9c24082e50142 0x19ca020c01b07de)))) (q (q (q (w 0xfbc0208047810a 0x6c018829107da 0x2d400f80cc8083 0x16fc1918a210476) (w 0xbc1b580f50c86 0x1a241f380a110ea 0x2b4478401f8e5a 0x215403580cb0f2a)) (q (w 0x210c3988601003e 0x8c01880410cc6 0x2415780bd0056 0x214400b801b0052) (w 0x12fc361401f803a 0x26400a865c8047 0x56137867f0df6 0x239401180430c01))) (q (q (w 0x1d92011c6c30da2 0x11c4300876d0086 0xae382875f0032 0xfbc00a8019008d) (w 0xac137803107da 0xa400480230162 0x5c148801d0036 0x1c745514015803e)) (q (w 0x44c0f882f307ee 0xc4300831310aa 0x2c400c88430e62 0x1cdc36486f704de) (w 0x2400b801f002a 0x5600e801b0052 0xab4213839b0e8d 0x26642df85fd0c8a)))))) (q (q (q (q (q (w 0x19943bc80df0116 0x11c401a87410df2 0x1cac371873f10a6 0x6c365826f0162) (w 0xd8c1bb882e802f 0x271c2df831702a2 0x191442385df11be 0x1994058826f0e56)) (q (w 0x58c1bb85be803f 0x23c40f08073063e 0x7c03580cb0bc6 0xd43a086f90cca) (w 0x5c39f885308e2 0x543a286cb04de 0x7400d80290012 0x253a00bc06f002b))) (q (q (w 0x5400b8853006a 0x5e01b803c802b 0x67453b886d0dbd 0xf9c23886010c5a) (w 0x165c13488510c1e 0x18c400480050212 0x1894308862b0c42 0x1600a86230326)) (q (w 0x152406a828f11ad 0xabc23886010c5a 0x18743158005014e 0x16b2002c015029e) (w 0xe1c1f6884b08ae 0x18ac31080090c46 0x64c00a86310956 0x187400286330c4a)))) (q (q (q (w 0x5c0124005802a 0x15c017861a802f 0x5c30c81a1017a 0x18c400481090c1e) (w 0x18740c98625000a 0x18b430086110c46 0x5e00a862b08e2 0x29c1578053101d)) (q (w 0x11c4300862d002e 0x5e00280150c56 0x25e448e81bb153d 0x157c04886190342) (w 0x212c2da85770a86 0x188400486230c22 0x5c31980050c3a 0x3b400a8625002a))) (q (q (w 0x4ac4134005802a 0x24b4417860f04d2 0xdbc3118625049e 0x11c4300862d03e2) (w 0x18ac31886210012 0xabc308814f0c32 0x5e0028027002a 0x186c17a826900ad)) (q (w 0x5c318801905ba 0x11c4316860103e2 0x1894496860f055e 0x188c31086110012) (w 0x1401386190c56 0x254430d4017802a 0x18cc42580430b6a 0x189430882af002e))))) (q (q (q (q (w 0x11c4300862d0c46 0x9c00a862b0012 0xdec0194017800a 0x11c4300862d011a) (w 0x1401380150c56 0x10da002c0170206 0x191c3204015855a 0x26ec130806504d2)) (q (w 0x24061871b028e 0x1ca401c801b000a 0x7604e8004802f 0x220c0e8827900d9) (w 0x40415681d700ba 0x15dc2a182e905da 0x37c00a401f8f7a 0x103c39586e301a2))) (q (q (w 0xce4134801f0b6a 0x2410a84a507ce 0x87c2134015800a 0x29da00fc1af0b4e) (w 0x69453940238fce 0x19c53b80950176 0xb4456b402591ae 0xa82014c005042a)) (q (w 0xae1b8800f0176 0xbe370888f0de1 0x1952011c0230155 0x260c19c899b0882) (w 0x1413d84c50c6e 0xc401184228063 0xe4004802b04f6 0x322015c0050186)))) (q (q (q (w 0x5a43714031828a 0x240158a410e56 0x140188039015e 0x1bac2f3817e8057) (w 0x1cc40e086e30dc2 0xc6001860108e6 0x2bc0028009004a 0x1cca01bc02b0072)) (q (w 0x104c3bf81af0906 0x1741b181331482 0x440ac859b0b6a 0x524002800902c2) (w 0xc4008c00104d2 0xe405780050012 0x792015c02b006e 0x10e41c1822109be))) (q (q (w 0x1c41b388dd027e 0x940b0815900ba 0xc600280c30012 0x214c39880910ec1) (w 0x400a80310c02 0xfc04e84870072 0xac01c80af000a 0x22c406e81dc8057)) (q (w 0x15dc2a1853104d6 0x1b0436d867b0dca 0x2bc09981c10b36 0x145c2b781dc8063) (w 0x15743f780db0a5e 0x9ac1048a8111b6 0x1cb437b86c90dc2 0xc605780310d12)))))))) (q (q (q (q (q (q (w 0xe8c17681d70461 0x344cd81230aea 0x1ec413584350b4e 0x1b8c36d867b0dca) (w 0x140e280090d82 0xa6c0c28138801b 0x7942718205085a 0xe0c09181210396)) (q (w 0x14fc2b187fd076e 0x3406f87790a7a 0x71401c80af0012 0x1e640ad400d800a) (w 0x21dc45f83b70016 0x1d4091836b0706 0x210c13584350b4e 0x1bdc36486e10e56))) (q (q (w 0x2bc00686890e5a 0xe40158031038a 0x2372006c0050012 0x9ac091815d0706) (w 0x1ae436886ff0b4e 0x2bc00680030c02 0xe40158031038a 0x942006c0050012)) (q (w 0x1394102805104d6 0xedc1c1812303ca 0x71400487d90ffa 0x212c3b04037800a) (w 0x11c437f873f002a 0x37c29d85ab00c2 0x2442188e50ef2 0x7c3d88039000a)))) (q (q (q (w 0x1401f8287090e 0xac018800d015e 0x174a006c0090072 0x10c405d80790126) (w 0x30c13d82110046 0x2ec2194015800a 0x30c00a80c9001e 0x4d405d400f800a)) (q (w 0x1407980168057 0x460088024802f 0x1104018c35f04f9 0x11cc0b68039835e) (w 0x5c05780110006 0x30c000800f0056 0x27a000c00d000a 0x4941e983af042e))) (q (q (w 0xaf40098223026e 0x4cc421400f800a 0x14fc13e87fd0882 0x32c40088b1062e) (w 0x240a785cd001e 0x2f4125801b000a 0x4600683970002 0xf34242805d0b15)) (q (w 0x24008814f0fe2 0x46000801b000a 0x140a2814f0059 0x5e000800315c6) (w 0x7fc20080f90b15 0xc571801706aa 0x6c00280090022 0x402008c0010496))))) (q (q (q (q (w 0x215405c805d0aaa 0x89c15682cf10f2 0x92c002818703ea 0x69411340178292) (w 0x145718807061a 0xc0a48143050e 0x50c06c8287002e 0x400680110292)) (q (w 0x203c01584868003 0xfc10e809d0186 0x156c2714011800a 0x32c00985d70746) (w 0xedc2cd85431162 0x240e283410706 0x5e125801b000a 0x7340f981ad0549))) (q (q (w 0x262015c187102e 0x32c55882ad1332 0x138c0fe89bb054a 0xae0c3802b085a) (w 0xc5c29f83f10875 0x32c10288011162 0x1fb2016c3f7054a 0x26442a804b066a)) (q (w 0xb415682cf016e 0x210c58581790056 0x2c1c0c3802911ca 0x92c00b8487050e) (w 0x3400480110036 0x460028001007e 0x214c398819f0c91 0x24061811d008a)))) (q (q (q (w 0x140018601007e 0xa1c00f8ae28053 0xc0148017090e 0x401f800d0022) (w 0x13cc2a64001800a 0x180423980210cda 0x3633286530006 0x46061827b0045)) (q (w 0x157c0838a810cb5 0x9ac04485970b36 0x340088659055e 0x19841c386650292) (w 0xd8c0d7883c8047 0x27dc0b0802502b2 0x9600280c91362 0x2a04128816b04a5))) (q (q (w 0x15dc2af82e905da 0x165c4ec859b07da 0x1964157826b0112 0x19941c38023004a) (w 0x199c329865d0cc6 0x400280090cc2 0x1fac08c866c8047 0x15dc17681d70236)) (q (w 0xce420782690b6a 0x85425287bd07ce 0x1400480910ce6 0xdc2d740258cca) (w 0x7433982af1096 0x1994004848709e6 0x20f43308005007e 0x94143801e803b)))))) (q (q (q (q (q (w 0x198c41e801d0292 0x19740028023007e 0x2b62000c94f0002 0xe7433e82dd0506) (w 0x150c00c80050382 0x6c00481330b36 0x19a43ce401d804e 0x199400689b101f6)) (q (w 0xabc00d8009003a 0x3600288d5004e 0x125c1e984150b99 0x112427184a90986) (w 0x172400686b7050a 0x241c381330b2a 0x9c157801b000a 0x141418212801b))) (q (q (w 0x80c46985f8803b 0x7041ce86e30dd6 0x200c2d5859b0a86 0x20f4013801b0266) (w 0x9c1578009001a 0x210c00c800511aa 0x1b02006c00511aa 0x1b8a009c0510026)) (q (w 0xc7c0074023805e 0x70c223843b0006 0x954271841502a2 0xa9c102803b0aae) (w 0x1414180130586 0x4cc2cd855f017a 0x9c00d82af0012 0x3c212845a801f)))) (q (q (q (w 0x70445880cb0046 0x1400683190b16 0x24099859b0a86 0x4013801b055e) (w 0x19944e88596801f 0x142c0d386b88027 0x17401180cb138a 0x162c0e088b1001e)) (q (w 0x4cc2cd85430026 0xabc00d80050012 0x3e000800d004e 0x141418345009d) (w 0x4e000800f1086 0x210a00dc031035d 0x3c00983cd0072 0x4002800d0632))) (q (q (w 0x11c4003813a801b 0x78c38e818901be 0x1ec4243803500b2 0x7441e82250d72) (w 0x9c46a82150032 0x6e2003c005007e 0x16400b847104b6 0x110435c883d006a)) (q (w 0x2415b849f00a2 0x340008027000a 0x3dc0748166801f 0x1ed413f83ab075e) (w 0x109c4ea81b50872 0x15ac246835f06c6 0x11040d7880703ee 0x4e0138005007e))))) (q (q (q (q (w 0xd402c847100c1 0x1ec406f86b911ca 0x5e01380050026 0x2c1c30080770e7d) (w 0x164238804a803b 0x2400e86b9006a 0x5c41e4023800a 0x3c24380230026)) (q (w 0x14006803f0002 0x127c2208842801f 0x210c00e8012802f 0xfc0078017090e) (w 0x360008005001a 0xcc2f481571519 0x400280ef00be 0x18ca000c00d0206))) (q (q (w 0x260c001861b032e 0x18440028011002a 0xe0a480010c46 0xf9c1f686750c65) (w 0x28dc00182af0b2e 0x43118621000a 0x15430740038012 0xf9c1f683ef0c66)) (q (w 0x110431684710042 0x188430980050006 0xe00480010c46 0x2374031836b017d) (w 0x7fc15785ef07ca 0x188400280090192 0x2a22006c0010c22 0x14220800d0036)))) (q (q (q (w 0xe1c00183810002 0x3b430e86250c46 0xaba001c0010c42 0x3600280a70b72) (w 0x9fc1d1825703c9 0xd7c2138439043e 0x2a2400f81af050e 0x3e00284410002)) (q (w 0x1741a3831b06d1 0x237400583d3084e 0x48c1c188770746 0x10d400685a71336) (w 0x24308800f038a 0xfc00080ed0c42 0xe0400284410006 0x6431940038002))) (q (q (w 0x165c0e083ed0c36 0x3bc15786230c42 0x189400280090c22 0x2e00180270002) (w 0x1eac31680430c35 0x18ac2a184710c02 0x1c319884b0b6a 0x186431280090c22)) (q (w 0x2c3108003004e 0x1402480010c46 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h76 h95 h97 h103 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2048908 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1228,Z2354,(R Z3909 u112 112)⟩,⟨(R u1 Z408 1),Z1429,(R u55 Z2866 55),Z3988⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z3227 u125 125) u128 128),Z4075⟩,⟨(R u82 Z1011 82),(R Z2063 u112 112),Z3637,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z103 1),Z1277,(R u34 (R u18 Z2561 18) 34),(R (R Z3929 u76 76) u107 107)⟩,⟨Z459,Z1490,(R (R Z2959 u123 123) u125 125),Z4015⟩,⟨Z795,Z1799,Z3385,(R (R Z4119 u107 107) u117 117)⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),Z3739,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),(R u115 Z2678 115),(R Z3950 u107 107)⟩,⟨Z575,Z1525,Z2998,Z4034⟩,⟨(R u82 Z903 82),Z1860,Z3465,(R Z4137 u112 112)⟩,⟨(R u55 Z1145 55),Z2227,Z3820,(R u55 Z1145 55)⟩⟩,⟨⟨Z305,(R (R Z1390 u95 95) u123 123),Z2753,(R (R Z3970 u79 79) u107 107)⟩,⟨Z643,Z1546,(R (R Z3118 u123 123) u128 128),(R Z4055 u109 109)⟩,⟨(R u115 Z961 115),(R u103 Z1991 103),Z3589,(R Z4161 u117 117)⟩,⟨Z1199,(R (R Z2299 u47 47) u61 61),Z3868,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1248,(R (R Z2377 u109 109) u112 112),Z3915⟩,⟨(R u1 Z417 1),(R Z1443 u76 76),Z2904,(R Z3997 u109 109)⟩,⟨Z781,(R u98 Z1735 98),Z3319,(R Z4081 u107 107)⟩,⟨Z1052,Z2077,Z3651,Z1052⟩⟩,⟨⟨(R u65 Z128 65),Z1286,(R u98 (R u82 Z2587 82) 98),(R Z3933 u76 76)⟩,⟨Z513,(R (R Z1497 u95 95) u125 125),Z2965,Z4019⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u34 Z1811 34),Z3420,(R Z4123 u107 107)⟩,⟨(R u82 Z1108 82),(R u98 Z2152 98),Z3756,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),(R u115 Z2682 115),(R Z3956 u117 117)⟩,⟨Z591,Z1530,Z3013,(R Z4040 u109 109)⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z3495,(R Z4143 u117 117)⟩,⟨Z1161,Z2232,Z3835,Z1161⟩⟩,⟨⟨Z329,Z1394,Z2795,(R Z3974 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1629 u31 31) u64 64),Z3177,(R Z4060 u117 117)⟩,⟨Z970,(R (R u103 Z2007 103) u119 119),Z3596,Z4165⟩,⟨Z1213,Z2330,Z3876,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1262,(R (R Z2459 u47 47) u64 64),(R (R Z3919 u76 76) u79 79)⟩,⟨(R u1 Z426 1),Z1447,(R (R Z2910 u119 119) u128 128),Z4004⟩,⟨Z785,(R u98 Z1740 98),Z3327,Z4095⟩,⟨(R Z1072 u117 117),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3706,(R Z1072 u117 117)⟩⟩,⟨⟨Z141,(R u18 Z1296 18),(R u115 Z2636 115),(R Z3938 u76 76)⟩,⟨Z522,Z1502,Z2977,(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z3439,(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3762,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),Z2699,Z3960⟩,⟨Z621,Z1535,Z3071,(R Z4045 u117 117)⟩,⟨Z917,(R u34 Z1918 34),Z3559,Z4148⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3849,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z342 103),Z1406,(R u63 (R u55 Z2808 55) 63),(R Z3979 u79 79)⟩,⟨Z697,Z1644,(R (R Z3201 u61 61) u64 64),Z4064⟩,⟨(R u18 Z983 18),Z2029,Z3615,(R u18 Z983 18)⟩,⟨Z1217,Z2335,Z3896,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1268,(R (R Z2539 u97 97) u117 117),(R Z3923 u76 76)⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨Z790,(R (R Z1769 u39 39) u51 51),Z3339,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3722,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1305 18),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3944⟩,⟨Z531,Z1509,Z2992,Z4030⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3458,(R Z4132 u109 109)⟩,⟨(R u55 Z1133 55),(R (R Z2195 u47 47) u59 59),Z3794,(R u55 Z1133 55)⟩⟩,⟨⟨(R Z296 u66 66),Z1370,(R u55 Z2712 55),(R Z3964 u79 79)⟩,⟨Z631,Z1540,(R (R Z3096 u59 59) u64 64),Z4049⟩,⟨(R u115 Z950 115),(R u98 Z1943 98),Z3574,Z4152⟩,⟨Z1184,(R (R (R Z2274 u76 76) u107 107) u112 112),Z3861,Z1184⟩⟩,⟨⟨Z402,Z1421,Z2859,Z3984⟩,⟨Z723,(R (R Z1656 u95 95) u128 128),Z3223,(R Z4070 u112 112)⟩,⟨(R u82 Z998 82),(R u103 Z2043 103),Z3620,(R u82 Z998 82)⟩,⟨Z1224,Z2342,Z3902,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1231,Z2355,Z3911⟩,⟨(R u1 Z411 1),Z1433,(R u55 Z2869 55),Z3991⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),Z4076⟩,⟨(R u82 Z1012 82),Z2064,Z3639,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1280,(R u98 (R u82 Z2577 82) 98),(R (R Z3930 u76 76) u109 109)⟩,⟨(R Z483 u2 2),(R Z1494 u95 95),(R (R Z2960 u123 123) u125 125),Z4016⟩,⟨Z796,(R u34 Z1800 34),Z3412,(R Z4120 u107 107)⟩,⟨(R u18 Z1095 18),(R u98 Z2145 98),Z3741,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1323 82),(R u115 Z2679 115),(R Z3951 u109 109)⟩,⟨Z587,Z1527,Z3003,Z4035⟩,⟨(R u82 Z906 82),Z1872,Z3467,(R Z4138 u112 112)⟩,⟨(R u55 Z1148 55),Z2228,Z3823,(R u55 Z1148 55)⟩⟩,⟨⟨Z308,(R Z1391 u123 123),Z2776,(R (R Z3971 u79 79) u109 109)⟩,⟨Z650,Z1551,(R (R Z3119 u123 123) u128 128),(R Z4056 u112 112)⟩,⟨(R u115 Z962 115),(R u111 (R u103 Z1993 103) 111),Z3591,Z4162⟩,⟨Z1210,(R (R Z2300 u47 47) u61 61),Z3873,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1251,Z2448,Z3916⟩,⟨(R u1 Z421 1),(R Z1444 u76 76),(R (R Z2906 u119 119) u128 128),(R Z3998 u109 109)⟩,⟨Z782,(R u98 Z1736 98),Z3321,(R Z4083 u109 109)⟩,⟨Z1057,Z2086,Z3670,Z1057⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R u115 Z2623 115),(R (R Z3935 u76 76) u117 117)⟩,⟨Z517,(R (R Z1499 u95 95) u125 125),Z2966,Z4020⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u34 Z1812 34),Z3432,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3758,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1337,Z2690,Z3957⟩,⟨Z618,Z1532,Z3015,(R Z4041 u112 112)⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),Z3496,(R Z4144 u117 117)⟩,⟨Z1167,Z2233,Z3837,Z1167⟩⟩,⟨⟨Z332,Z1400,(R Z2801 u117 117),(R (R Z3976 u79 79) u117 117)⟩,⟨Z671,(R (R Z1630 u31 31) u64 64),(R (R Z3198 u61 61) u64 64),Z4061⟩,⟨(R u18 Z971 18),Z2011,Z3602,Z4166⟩,⟨Z1214,Z2331,Z3878,Z1214⟩⟩⟩,⟨⟨⟨Z88,Z1264,(R (R Z2460 u47 47) u64 64),(R Z3920 u76 76)⟩,⟨(R u65 Z443 65),Z1453,Z2912,(R Z4007 u117 117)⟩,⟨Z786,(R u98 Z1742 98),Z3328,Z4097⟩,⟨(R Z1074 u117 117),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3716,(R Z1074 u117 117)⟩⟩,⟨⟨Z146,(R u18 Z1297 18),(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z3939 u76 76)⟩,⟨Z524,Z1503,Z2978,Z4026⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z3445,(R Z4129 u109 109)⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3763,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),(R u55 Z2703 55),(R Z3961 u79 79)⟩,⟨Z622,Z1536,(R (R Z3092 u59 59) u64 64),Z4046⟩,⟨(R Z940 u51 51),(R u34 Z1924 34),Z3560,Z4149⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2271 u76 76) u107 107) u112 112),Z3854,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z345 103),Z1411,(R u63 (R u55 Z2815 55) 63),(R Z3980 u79 79)⟩,⟨Z701,Z1646,Z3220,Z4065⟩,⟨(R u18 Z985 18),Z2031,Z3616,(R u18 Z985 18)⟩,⟨Z1218,Z2337,(R Z3897 u79 79),Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1271,(R u34 (R u18 Z2551 18) 34),(R Z3924 u76 76)⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4012⟩,⟨Z791,(R u115 (R u103 Z1778 103) 115),Z3355,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u18 Z1087 18),(R u34 Z2126 34),Z3724,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u18 Z1306 18),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3945⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1510,Z2994,Z4031⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z3460,(R Z4133 u112 112)⟩,⟨Z1135,(R (R Z2196 u47 47) u59 59),Z3799,Z1135⟩⟩,⟨⟨(R Z298 u66 66),Z1375,(R u55 Z2713 55),(R Z3965 u79 79)⟩,⟨Z632,Z1541,(R Z3097 u64 64),Z4050⟩,⟨Z951,(R u98 Z1948 98),Z3575,(R Z4158 u117 117)⟩,⟨Z1187,Z2283,Z3863,Z1187⟩⟩,⟨⟨Z403,Z1424,(R u55 Z2862 55),Z3985⟩,⟨(R Z746 u47 47),(R (R Z1657 u95 95) u128 128),(R (R Z3224 u125 125) u128 128),Z4071⟩,⟨(R u82 Z1000 82),(R u103 Z2047 103),Z3632,(R u82 Z1000 82)⟩,⟨Z1225,Z2343,Z3903,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2374,(R Z3913 u117 117)⟩,⟨(R u1 Z414 1),Z1438,Z2897,(R Z3995 u107 107)⟩,⟨Z778,(R u34 Z1719 34),Z3317,Z4077⟩,⟨Z1023,Z2065,Z3641,Z1023⟩⟩,⟨⟨(R u65 Z125 65),Z1282,(R u98 (R u82 Z2583 82) 98),(R (R Z3931 u76 76) u112 112)⟩,⟨(R Z484 u2 2),(R (R Z1495 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨Z797,(R u34 Z1802 34),Z3417,(R Z4121 u107 107)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3745,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),(R u115 Z2680 115),(R Z3952 u112 112)⟩,⟨Z588,Z1528,Z3004,Z4036⟩,⟨(R u82 Z907 82),(R Z1875 u39 39),Z3488,(R Z4139 u112 112)⟩,⟨Z1156,Z2229,Z3824,Z1156⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),Z2793,(R (R Z3972 u79 79) u112 112)⟩,⟨Z652,Z1606,(R (R Z3120 u123 123) u128 128),Z4057⟩,⟨(R u115 Z963 115),(R u111 (R u103 Z1999 103) 111),Z3593,Z4163⟩,⟨Z1211,(R (R Z2302 u47 47) u61 61),Z3874,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1259,(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨(R u1 Z423 1),(R Z1445 u76 76),(R (R Z2907 u119 119) u128 128),(R Z3999 u112 112)⟩,⟨Z783,(R u98 Z1737 98),Z3323,(R Z4085 u112 112)⟩,⟨Z1063,Z2088,Z3691,Z1063⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),(R u115 Z2624 115),(R Z3936 u76 76)⟩,⟨Z518,Z1500,Z2968,(R Z4023 u107 107)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u34 Z1815 34),Z3434,(R Z4125 u109 109)⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3759,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,Z2691,Z3958⟩,⟨Z619,Z1533,Z3016,Z4042⟩,⟨(R u82 Z914 82),(R u34 Z1912 34),Z3498,Z4145⟩,⟨(R (R Z1177 u95 95) u119 119),Z2236,Z3840,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z333 103),Z1401,(R Z2802 u117 117),(R Z3977 u79 79)⟩,⟨Z694,(R (R Z1631 u31 31) u64 64),(R (R Z3199 u61 61) u64 64),Z4062⟩,⟨(R u18 Z981 18),Z2025,Z3613,Z4167⟩,⟨Z1215,Z2332,Z3881,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1265,Z2488,(R Z3921 u76 76)⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),Z2922,(R Z4008 u117 117)⟩,⟨Z787,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3333,Z4099⟩,⟨Z1076,(R u34 Z2119 34),Z3718,Z1076⟩⟩,⟨⟨Z158,(R u18 Z1302 18),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z3940 u79 79)⟩,⟨Z529,Z1504,Z2989,Z4027⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z3452,(R Z4130 u109 109)⟩,⟨(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3764,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1367 u31 31) u59 59),(R u55 Z2704 55),(R Z3962 u79 79)⟩,⟨Z628,Z1538,(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨Z948,(R u98 Z1937 98),Z3561,Z4150⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2272 u76 76) u107 107) u112 112),Z3858,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z363,Z1413,(R u63 (R u55 Z2821 55) 63),Z3981⟩,⟨Z720,(R (R Z1654 u95 95) u128 128),Z3221,(R Z4068 u107 107)⟩,⟨(R u18 Z986 18),(R Z2034 u39 39),Z3618,(R u18 Z986 18)⟩,⟨Z1222,Z2339,Z3900,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1273,(R u34 (R u18 Z2557 18) 34),(R Z3925 u76 76)⟩,⟨(R u65 Z452 65),Z1478,(R (R Z2938 u59 59) u61 61),Z4013⟩,⟨Z792,(R u103 Z1779 103),Z3375,(R Z4116 u107 107)⟩,⟨(R u18 Z1088 18),(R u34 Z2131 34),Z3733,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1308 18),Z2647,Z3946⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z1513,Z2995,Z4032⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,Z3462,(R Z4134 u112 112)⟩,⟨(R u55 Z1136 55),Z2223,Z3803,(R u55 Z1136 55)⟩⟩,⟨⟨Z300,Z1381,(R u55 Z2716 55),(R Z3966 u79 79)⟩,⟨Z633,Z1542,Z3111,Z4051⟩,⟨(R u115 Z952 115),(R u98 Z1950 98),Z3578,(R Z4159 u117 117)⟩,⟨Z1190,Z2285,Z3864,Z1190⟩⟩,⟨⟨Z404,Z1425,(R u55 Z2863 55),Z3986⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z3225 u125 125) u128 128),Z4072⟩,⟨(R u82 Z1007 82),Z2053,Z3633,(R u82 Z1007 82)⟩,⟨Z1226,Z2344,(R Z3907 u107 107),Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1247,Z2375,Z3914⟩,⟨(R u1 Z415 1),(R Z1441 u76 76),Z2898,(R Z3996 u107 107)⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),Z3318,Z4078⟩,⟨Z1051,Z2076,Z3642,Z1051⟩⟩,⟨⟨(R u65 Z126 65),Z1285,(R u98 (R u82 Z2586 82) 98),(R Z3932 u76 76)⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨Z817,(R u34 Z1810 34),Z3418,(R Z4122 u107 107)⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3749,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1329 82),(R u115 Z2681 115),Z3954⟩,⟨Z590,Z1529,Z3010,(R Z4039 u107 107)⟩,⟨(R u82 Z909 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3493,(R Z4140 u112 112)⟩,⟨Z1158,Z2230,Z3833,Z1158⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z1393 u95 95) u123 123),Z2794,(R Z3973 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1628 u31 31) u64 64),(R (R Z3122 u123 123) u128 128),Z4058⟩,⟨Z964,(R u111 (R u103 Z2002 103) 111),Z3595,Z4164⟩,⟨Z1212,Z2329,Z3875,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1260,(R (R Z2458 u47 47) u64 64),(R Z3918 u76 76)⟩,⟨(R u1 Z424 1),(R Z1446 u76 76),(R (R Z2909 u119 119) u128 128),(R Z4000 u112 112)⟩,⟨Z784,(R u98 Z1739 98),Z3325,(R Z4093 u117 117)⟩,⟨(R Z1071 u117 117),Z2089,Z3697,(R Z1071 u117 117)⟩⟩,⟨⟨Z139,(R u18 Z1293 18),(R u115 Z2630 115),(R Z3937 u76 76)⟩,⟨Z519,Z1501,Z2971,(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z3437,(R Z4126 u109 109)⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3760,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),Z2692,Z3959⟩,⟨Z620,Z1534,Z3017,Z4043⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z3553,Z4146⟩,⟨(R Z1178 u119 119),Z2242,Z3848,(R Z1178 u119 119)⟩⟩,⟨⟨(R u103 Z336 103),Z1404,(R Z2804 u117 117),(R Z3978 u79 79)⟩,⟨Z695,Z1643,(R (R Z3200 u61 61) u64 64),Z4063⟩,⟨(R u18 Z982 18),Z2026,Z3614,(R u18 Z982 18)⟩,⟨Z1216,Z2333,(R Z3895 u76 76),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1267,(R Z2511 u51 51),(R Z3922 u76 76)⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨Z789,Z1746,Z3337,Z4101⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3719,(R u18 Z1077 18)⟩⟩,⟨⟨Z159,(R u18 Z1303 18),(R (R u115 Z2643 115) u119 119),Z3943⟩,⟨Z530,Z1507,Z2990,(R Z4029 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z3456,(R Z4131 u109 109)⟩,⟨Z1129,(R (R Z2193 u47 47) u59 59),Z3767,Z1129⟩⟩,⟨⟨Z287,Z1369,Z2706,(R Z3963 u79 79)⟩,⟨Z630,Z1539,(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨Z949,(R u98 Z1942 98),Z3572,Z4151⟩,⟨Z1182,(R (R Z2273 u76 76) u107 107),Z3860,Z1182⟩⟩,⟨⟨Z400,Z1414,(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3982⟩,⟨Z722,(R (R Z1655 u95 95) u128 128),Z3222,(R Z4069 u109 109)⟩,⟨(R u82 Z997 82),(R u103 Z2040 103),Z3619,(R u82 Z997 82)⟩,⟨Z1223,Z2341,Z3901,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,(R u34 (R u18 Z2560 18) 34),(R Z3926 u76 76)⟩,⟨Z455,Z1481,Z2947,Z4014⟩,⟨Z793,(R u115 (R u103 Z1791 103) 115),Z3384,(R Z4117 u107 107)⟩,⟨(R u18 Z1089 18),(R u34 Z2135 34),Z3735,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1316 82),(R Z2670 u51 51),Z3947⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z1516,Z2997,Z4033⟩,⟨(R u82 Z902 82),Z1852,Z3463,(R (R Z4136 u112 112) u117 117)⟩,⟨(R u55 Z1139 55),Z2224,Z3816,(R u55 Z1139 55)⟩⟩,⟨⟨Z302,(R (R Z1389 u95 95) u123 123),(R Z2725 u61 61),(R Z3967 u79 79)⟩,⟨Z634,Z1545,Z3112,(R Z4054 u107 107)⟩,⟨Z960,(R u111 (R u103 Z1989 103) 111),Z3579,(R Z4160 u117 117)⟩,⟨Z1191,(R (R Z2297 u47 47) u61 61),Z3866,Z1191⟩⟩,⟨⟨Z406,Z1427,(R u55 Z2865 55),Z3987⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z3226 u125 125) u128 128),(R Z4074 u117 117)⟩,⟨(R u82 Z1009 82),Z2056,Z3635,(R u82 Z1009 82)⟩,⟨Z1227,Z2345,(R Z3908 u109 109),Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
