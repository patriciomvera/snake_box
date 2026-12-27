import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 16308953267) (lf 1558296054712647754) (lf 3244363)) (node (lf 30238650343447) (lf 35738222026805) (lf 827491) (lf 9664225296)) (node (lf 35736342749209) (lf 1646665) (lf 68727329415221) (lf 12482723875)) (node (lf 1342096881098178570) (lf 12470404365078758056002) (lf 3383707) (lf 14630469699))) (node (node (lf 2885902347) (lf 16443220149) (lf 53332555816989) (lf 3408225)) (node (lf 32437673631771) (lf 103916399665309) (lf 1908841) (lf 12885426200)) (node (lf 106113677910173) (lf 1486229663507824650) (lf 66528306077753) (lf 1425509)) (node (lf 11879686315) (lf 6241853525) (lf 3440927) (lf 16913121404))) (node (node (lf 113811198828687) (lf 35737953558581) (lf 139103322218709) (lf 3359091)) (node (lf 120409073901723) (lf 11806208974138999439392) (lf 8389500973) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 2072701) (lf 15436529718)) (node (lf 96768768655502) (lf 1540279456911474758) (lf 3326251) (lf 136354072559706))) (node (node (lf 1237141) (lf 1116998273120764072) (lf 1585320401054597152) (lf 3187075)) (node (lf 1302559) (lf 1679561) (lf 64329148555315) (lf 102265185058846)) (node (lf 126456052383911) (lf 1712209) (lf 2040033) (lf 136351925076026)) (node (lf 1466419) (lf 66526426882121) (lf 3375425) (lf 16644874360)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 1558295504352788506) (lf 3408215)) (node (lf 47830836371463) (lf 68723570860085) (lf 1876195) (lf 123154966773776)) (node (lf 53330676293663) (lf 7047094345) (lf 112434676543674628493180980) (lf 1884195)) (node (lf 129205167055019) (lf 14430150867) (lf 3178773) (lf 16241279043))) (node (node (lf 42333143965709) (lf 1396146674501828646) (lf 68725987057749) (lf 3514795)) (node (lf 50029859659787) (lf 139100906021021) (lf 136904835915945) (lf 14630469656)) (node (lf 123708011454623) (lf 129207314800843) (lf 1693419988130267192) (lf 16241770610)) (node (lf 12685025453) (lf 6241820693) (lf 3178789) (lf 15369683030))) (node (node (lf 1187857) (lf 66524816023607) (lf 139103322218653) (lf 3506547)) (node (lf 51131384569877) (lf 12953559201) (lf 130307900154029) (lf 117658213859356)) (node (lf 1482925) (lf 14027432077) (lf 1711436585662906428) (lf 138550679928886)) (node (lf 3288702993) (lf 119311441748167) (lf 3359031) (lf 15436873824))) (node (node (lf 1269911) (lf 1414163272303001626) (lf 15101304993) (lf 3416479)) (node (lf 1288046537603203086) (lf 1876173) (lf 1666395641519685682) (lf 117658348077086)) (node (lf 7046897705) (lf 123709085573325) (lf 3162371) (lf 117660629778496)) (node (lf 63225878470707) (lf 66526963769369) (lf 3506497) (lf 16242229362)))) (node (node (node (lf 4765048839) (lf 7852236853) (lf 120960977617050) (lf 3342681)) (node (lf 14429708439) (lf 68723839311925) (lf 128108608643271) (lf 133050571571216)) (node (lf 35736342732817) (lf 14564270279) (lf 136905641320629) (lf 12215238710)) (node (lf 1417261) (lf 133605361377491) (lf 3490073) (lf 14631419994))) (node (node (lf 112161730035853) (lf 101717107957927) (lf 123709890977997) (lf 3260771)) (node (lf 10671595675) (lf 9298023808194401697964) (lf 129207851638955) (lf 1916952)) (node (lf 1008894837821505680) (lf 1679437) (lf 16712114409) (lf 105565330604086)) (node (lf 15906218125) (lf 16443416787) (lf 3309861) (lf 136353804124246))) (node (node (lf 114910844559501) (lf 66524816023593) (lf 1843297) (lf 3342709)) (node (lf 121508719763613) (lf 12953460897) (lf 892977) (lf 15436316700)) (node (lf 1368103) (lf 8707854109071898132620) (lf 16980549821) (lf 117660227125306)) (node (lf 97318524526737) (lf 118761685827734) (lf 3522871) (lf 138553498501216))) (node (node (lf 1728667) (lf 103916399583387) (lf 1013430876934635680) (lf 3383707)) (node (lf 87971601760398) (lf 1468213065706651654) (lf 134156727894226) (lf 15369224222)) (node (lf 11342766217) (lf 123709085573265) (lf 3293443) (lf 15369502784)) (node (lf 102816619602099) (lf 123709622509769) (lf 3227973) (lf 16644915320)))) (node (node (node (lf 2885787659) (lf 12685090997) (lf 1810525) (lf 3490139)) (node (lf 48932092846101) (lf 106115557187765) (lf 127558852821190) (lf 10603446296)) (node (lf 53328528744465) (lf 15638077641) (lf 9298262528114529304756) (lf 1687726)) (node (lf 4094042157) (lf 1089990970954121427) (lf 3490077) (lf 1884366))) (node (node (lf 1215980696489771014) (lf 101167352135830) (lf 121510733455517) (lf 3285391)) (node (lf 14698127515) (lf 1441187618913452080) (lf 129758144315562) (lf 86871887822876)) (node (lf 417827) (lf 5436448781) (lf 16712016057) (lf 119858981978166)) (node (lf 96218744414351) (lf 16443482325) (lf 3309863) (lf 15369715802))) (node (node (lf 7674638247921714299016) (lf 106115288719529) (lf 1585320401323098192) (lf 3424633)) (node (lf 8117414157133615939732) (lf 680003) (lf 7315726385) (lf 138548935098396)) (node (lf 127005875314855) (lf 114363102478534) (lf 1139544861982818492) (lf 15369453626)) (node (lf 106114751766673) (lf 66526426882133) (lf 3506491) (lf 1917157))) (node (node (lf 1243039680132481045) (lf 103366643826842) (lf 133606435250403) (lf 11678122000)) (node (lf 18144022470673) (lf 127008023109831) (lf 2007157) (lf 136350046027806)) (node (lf 15637815465) (lf 1728595) (lf 3449251) (lf 136352327729216)) (node (lf 133603213615283) (lf 1117015867454570696) (lf 3162439) (lf 138555109113976))))) (node (node (node (node (lf 1006706695) (lf 16308986035) (lf 12765561280206010400794) (lf 3342667)) (node (lf 47830836387863) (lf 35738222026797) (lf 860261) (lf 13825605648)) (node (lf 53328528793625) (lf 5436416071) (lf 68727597867093) (lf 12885426211)) (node (lf 102816082665643) (lf 12470512451469814947906) (lf 3244303) (lf 15033172035))) (node (node (lf 5033385995) (lf 9002857885867424759956) (lf 68725718605909) (lf 3440993)) (node (lf 50029859676187) (lf 139100906021045) (lf 8121032777) (lf 548888)) (node (lf 123705863954589) (lf 120410416455883) (lf 66528305946681) (lf 1876142)) (node (lf 12684992683) (lf 7852466261) (lf 3473695) (lf 119861129461846))) (node (node (lf 95668115996815) (lf 66524279136309) (lf 123709890928797) (lf 3391859)) (node (lf 14698373275) (lf 12953559225) (lf 13429788191944442740780) (lf 105563585773596)) (node (lf 1417385) (lf 13758980237) (lf 68727329366109) (lf 15704965174)) (node (lf 96218677297294) (lf 1540279456911474710) (lf 3162419) (lf 138553095848026))) (node (node (lf 1269909) (lf 1531963) (lf 15101305049) (lf 3219847)) (node (lf 1288047087694594070) (lf 1745097) (lf 64329148424243) (lf 105563719991326)) (node (lf 1384489) (lf 6510223437) (lf 2040001) (lf 138550948364346)) (node (lf 32439284441139) (lf 66526426882073) (lf 3408193) (lf 16912449637)))) (node (node (node (lf 4764852231) (lf 4094107701) (lf 121510733439179) (lf 3424599)) (node (lf 47832447049751) (lf 33539064438813) (lf 1908965) (lf 15369109520)) (node (lf 18143888220177) (lf 5436416009) (lf 112434676557187076642734132) (lf 1916963)) (node (lf 102266259734699) (lf 133605361361107) (lf 3277077) (lf 16643981379))) (node (node (lf 95118293082253) (lf 1396146674501828630) (lf 68725987057741) (lf 3539297)) (node (lf 50031738740763) (lf 106115557138589) (lf 1117020815994978472) (lf 15033171992)) (node (lf 106113677893777) (lf 119860593524939) (lf 1693419988130136120) (lf 16644423800)) (node (lf 15906250925) (lf 7852433429) (lf 3195173) (lf 15436791894))) (node (node (lf 44533509398537) (lf 66524279136297) (lf 9298167940976811344076) (lf 3539315)) (node (lf 85837127663781805736280084) (lf 106115288670369) (lf 1135037413527748780) (lf 119857237147676)) (node (lf 1876141) (lf 15906611405) (lf 1711436585126035516) (lf 105565599039546)) (node (lf 4362477609) (lf 118211661586583) (lf 3408183) (lf 15705309280))) (node (node (lf 1466519) (lf 1414163272302936090) (lf 15101272273) (lf 3441021)) (node (lf 88521357615247) (lf 1876181) (lf 1666395090623021106) (lf 119857371365406)) (node (lf 7046766601) (lf 114912858316945) (lf 3187075) (lf 119859653066816)) (node (lf 11289668611578937106466) (lf 103971162662587912732344344) (lf 3522881) (lf 16644882552)))) (node (node (node (lf 22541666230281) (lf 12416622771) (lf 120960977551514) (lf 3359067)) (node (lf 14429905047) (lf 68723839311917) (lf 128108608643239) (lf 136349106503696)) (node (lf 53328528777233) (lf 15638012103) (lf 139104664576213) (lf 12483674170)) (node (lf 3288703019) (lf 14698602707) (lf 3522841) (lf 15034073184))) (node (node (lf 1171471) (lf 101717107859607) (lf 139103322218715) (lf 3309923)) (node (lf 102815008792731) (lf 9298023808193998979228) (lf 129758144512202) (lf 16241279000)) (node (lf 1008911880453062800) (lf 5436448843) (lf 16712114393) (lf 12214362166)) (node (lf 97318524510375) (lf 14295916693) (lf 3326245) (lf 138552827412566))) (node (node (lf 114910844690577) (lf 66524816023577) (lf 53332555800657) (lf 3252619)) (node (lf 121508719730829) (lf 869298094524989600) (lf 860241) (lf 15704752156)) (node (lf 1324080283297005574) (lf 114912858300615) (lf 16980484285) (lf 119859250413626)) (node (lf 106114751783081) (lf 118211594469526) (lf 3359035) (lf 1884261))) (node (node (lf 1728691) (lf 102816351084699) (lf 1859683) (lf 9663873040)) (node (lf 87421510402190) (lf 118211393167559) (lf 134156727894194) (lf 15436333086)) (node (lf 15637749927) (lf 123709085556881) (lf 3318163) (lf 15436611648)) (node (lf 12282405043) (lf 136903762043081) (lf 3260741) (lf 16913350780)))) (node (node (node (lf 1812062219) (lf 12416622741) (lf 53332555817045) (lf 3539291)) (node (lf 84628054252200188107210772) (lf 106115557187757) (lf 127558852821158) (lf 1425432)) (node (lf 53330676293657) (lf 14027399305) (lf 9298276040562678857908) (lf 14362722390)) (node (lf 3288702989) (lf 1744981) (lf 3522845) (lf 1917134))) (node (node (lf 96217938927759) (lf 101167352037526) (lf 139103053766861) (lf 3375473)) (node (lf 120409073885339) (lf 1441187618913452064) (lf 129207784521898) (lf 10469269532)) (node (lf 811043) (lf 7315628109) (lf 16711884985) (lf 123157516910646)) (node (lf 792729753094504590) (lf 16443416725) (lf 3326247) (lf 15436824666))) (node (node (lf 7674638256168252850316) (lf 136902151184567) (lf 12986944727638820388896) (lf 3449251)) (node (lf 8117414157133615939724) (lf 811075) (lf 7315529777) (lf 10603487262)) (node (lf 127005875364007) (lf 114363102478478) (lf 2072825) (lf 15436562490)) (node (lf 106114751733905) (lf 53332287348809) (lf 3522875) (lf 16241279077))) (node (node (lf 1243039680132513813) (lf 103366643761306) (lf 128658297356515) (lf 100065222246416)) (node (lf 35736342749213) (lf 117661570236615) (lf 68727597867123) (lf 138549069316126)) (node (lf 12416524425) (lf 50033618231379) (lf 3482023) (lf 138551351017536)) (node (lf 16308936883) (lf 1117015867454554312) (lf 3211591) (lf 16308936883))))) (node (node (node (node (lf 2617319431) (lf 1482805) (lf 1558296054712647706) (lf 3342675)) (node (lf 47832447000599) (lf 35738222026781) (lf 893029) (lf 117657408552976)) (node (lf 35736342749201) (lf 5973286983) (lf 68727597867061) (lf 14362001443)) (node (lf 129204361732267) (lf 120410953392339) (lf 3457297) (lf 1884227))) (node (node (lf 5033517067) (lf 1499191) (lf 68725718605901) (lf 3473761)) (node (lf 50031738724379) (lf 103916399599773) (lf 8121032745) (lf 1687576)) (node (lf 106113677910161) (lf 129206509478091) (lf 66527500640313) (lf 1884334)) (node (lf 11611234445) (lf 5973385237) (lf 3490079) (lf 123159664394326))) (node (node (lf 113260302041231) (lf 35737953558569) (lf 139103322218701) (lf 3424627)) (node (lf 1286173) (lf 106115557105825) (lf 139104127639757) (lf 10469531676)) (node (lf 1482921) (lf 14832771277) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 1450033) (lf 1540279456911376406) (lf 3309875) (lf 15033213024))) (node (node (lf 1466517) (lf 33539064487963) (lf 123709890961569) (lf 3375485)) (node (lf 1288047087694594062) (lf 1876169) (lf 1666395641519816786) (lf 10603749406)) (node (lf 3825541159) (lf 6510223433) (lf 1843393) (lf 12885450816)) (node (lf 63225610018867) (lf 66526963769429) (lf 3440961) (lf 16913309820)))) (node (node (node (lf 2617434119) (lf 3825639445) (lf 121510733373595) (lf 3490135)) (node (lf 10256777031044749778950) (lf 68723570860077) (lf 1941733) (lf 15436218384)) (node (lf 35736342732825) (lf 7047028745) (lf 139104933028083) (lf 16643981347)) (node (lf 128654538801323) (lf 14698586323) (lf 3326231) (lf 16912449603))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 68725987057693) (lf 3162467)) (node (lf 50031738707979) (lf 106115557073053) (lf 130307900334283) (lf 1875992)) (node (lf 123705863938193) (lf 128656686547147) (lf 1693419987324829752) (lf 16912859260)) (node (lf 12684992653) (lf 14564368595) (lf 3227941) (lf 15705227350))) (node (node (lf 82209907429036952849072140) (lf 66524279136281) (lf 9298154428528259072156) (lf 3277173)) (node (lf 85837127663781805736280076) (lf 12953526449) (lf 893033) (lf 123155772080156)) (node (lf 1876149) (lf 14832738445) (lf 16980549869) (lf 12482797626)) (node (lf 4362477585) (lf 118761685926086) (lf 3424567) (lf 133055940280416))) (node (node (lf 1728663) (lf 1414162721943142426) (lf 15101272225) (lf 3506557)) (node (lf 87971601793174) (lf 125358554317000) (lf 134706483716307) (lf 123155906297886)) (node (lf 11879653543) (lf 123709085573321) (lf 3195139) (lf 123158187999296)) (node (lf 11289920813158069854242) (lf 123709622509781) (lf 3547567) (lf 16913318012)))) (node (node (node (lf 13423149193) (lf 12685058227) (lf 990912328639266970) (lf 3391835)) (node (lf 118209782210711) (lf 68723839311901) (lf 128108608413863) (lf 138548129792016)) (node (lf 53330676293661) (lf 13490512009) (lf 139104664576181) (lf 12886327360)) (node (lf 4094009387) (lf 16309215443) (lf 3244315) (lf 1687653))) (node (node (lf 17043571204107) (lf 828762948696850582) (lf 123709890977949) (lf 3342691)) (node (lf 120407194837147) (lf 1581121) (lf 129758144512170) (lf 16643981336)) (node (lf 319523) (lf 6241755211) (lf 16712114361) (lf 13825916982)) (node (lf 97318524510351) (lf 14832836821) (lf 3162407) (lf 123159932829786))) (node (node (lf 6493974569610265067656) (lf 106115288719541) (lf 53332555800609) (lf 3375481)) (node (lf 6936696433977169445004) (lf 581699) (lf 860209) (lf 133051376877596)) (node (lf 100617059377319) (lf 114912858300559) (lf 16980353213) (lf 123157785346106)) (node (lf 97318524493969) (lf 1777753) (lf 3391803) (lf 1884389))) (node (node (lf 945853788618670228) (lf 846779546229620890) (lf 1594329250314862626) (lf 85771570872336)) (node (lf 1318945) (lf 127007486189767) (lf 134156727763122) (lf 15704768542)) (node (lf 12416589993) (lf 123709085524113) (lf 3326211) (lf 15705047104)) (node (lf 133602945179827) (lf 9150593986187843240136) (lf 3293509) (lf 136355683172466)))) (node (node (node (lf 2885804043) (lf 16443187381) (lf 53332555817037) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 106115557187741) (lf 127558852591782) (lf 12214255640)) (node (lf 53330676293649) (lf 15638143177) (lf 2039929) (lf 14631157850)) (node (lf 7315267629) (lf 6241820755) (lf 3359007) (lf 16242032754))) (node (node (lf 113810124972175) (lf 100617260679318) (lf 121510733389981) (lf 3457393)) (node (lf 12550660251) (lf 1441187618913386528) (lf 1941613) (lf 11678220316)) (node (lf 368681) (lf 14027432139) (lf 136904835801273) (lf 12214640694)) (node (lf 96768768688294) (lf 1761367) (lf 3244331) (lf 15705260122))) (node (node (lf 7674638256168252850312) (lf 136901614297257) (lf 1585320401323098144) (lf 3506553)) (node (lf 8117414155484147122316) (lf 630857) (lf 1657384043480219696) (lf 11678236702)) (node (lf 100067236446375) (lf 114363102445710) (lf 2072801) (lf 15704997946)) (node (lf 864788446912544936) (lf 66526963769431) (lf 3326269) (lf 16242221170))) (node (node (lf 12147990677) (lf 102816283967642) (lf 133056343867619) (lf 102264245534736)) (node (lf 53328528793629) (lf 126457663258823) (lf 66528306159701) (lf 1425443)) (node (lf 15637881001) (lf 63227757764691) (lf 3514795) (lf 1687619)) (node (lf 12550856883) (lf 1794139) (lf 3342663) (lf 12550856883))))) (node (node (node (node (lf 1543626759) (lf 3825639475) (lf 1558296054712582170) (lf 3359063)) (node (lf 30238650327047) (lf 68723839311931) (lf 958565) (lf 119856431841296)) (node (lf 53328528793617) (lf 5973352521) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 129205167038635) (lf 133605092925651) (lf 3522833) (lf 1916995))) (node (node (lf 1155085) (lf 31339772796951) (lf 68725718605853) (lf 3490145)) (node (lf 32437673615371) (lf 139100906021037) (lf 136904835915977) (lf 14362001432)) (node (lf 123705863954577) (lf 129207314784459) (lf 1693419988130267224) (lf 1917102)) (node (lf 15906218155) (lf 7852499029) (lf 3522847) (lf 14362124374))) (node (node (lf 113261375897743) (lf 35737953558553) (lf 123709890863261) (lf 3473779)) (node (lf 51129237069845) (lf 12953559217) (lf 139104127639725) (lf 13825703964)) (node (lf 1876137) (lf 15906513101) (lf 1711436585663037500) (lf 136351656640566)) (node (lf 4362477613) (lf 1540278906820018198) (lf 3326259) (lf 15369764960))) (node (node (lf 1728661) (lf 1414163272303001642) (lf 15101305041) (lf 3391869)) (node (lf 1288047087694561294) (lf 1745101) (lf 1666395641519816754) (lf 13825720350)) (node (lf 3825606697) (lf 6510223377) (lf 138555109933248) (lf 13825998912)) (node (lf 63225878454323) (lf 66526963769417) (lf 3473729) (lf 1917158)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 120960977617098) (lf 3539287)) (node (lf 12282224791) (lf 68723570860061) (lf 2007269) (lf 15704653840)) (node (lf 53328528777241) (lf 14027399367) (lf 136905641320661) (lf 16912449571)) (node (lf 128655344107691) (lf 16309199059) (lf 3375385) (lf 14362984534))) (node (node (lf 112161729937549) (lf 1396146124410372118) (lf 123709890978005) (lf 3228003)) (node (lf 10404369013426366930954) (lf 139101174472861) (lf 130307900137643) (lf 1884184)) (node (lf 123708011454621) (lf 128657491853515) (lf 13872496542763149099064) (lf 102266795671606)) (node (lf 15906349229) (lf 14832804051) (lf 3260709) (lf 133055269191766))) (node (node (lf 82209907429036952849072136) (lf 66524816023605) (lf 9298167940976408625308) (lf 3309941)) (node (lf 103914654638229) (lf 12953526433) (lf 893009) (lf 15369207836)) (node (lf 125356406571176) (lf 15906480269) (lf 16980549853) (lf 13825949754)) (node (lf 106114751783085) (lf 118761685926038) (lf 3506487) (lf 136354475212896))) (node (node (lf 1466523) (lf 103916399648939) (lf 15101206689) (lf 3539325)) (node (lf 87971601793166) (lf 1630279) (lf 134706483716275) (lf 10604027934)) (node (lf 12416524455) (lf 114912858284177) (lf 3227907) (lf 12885729344)) (node (lf 11289920815357093109794) (lf 136903762043093) (lf 3178821) (lf 16242262130)))) (node (node (node (lf 1006739467) (lf 16443154611) (lf 120410617757850) (lf 3440987)) (node (lf 48930482233367) (lf 95509714816837451367415836) (lf 127008828350631) (lf 10469212184)) (node (lf 35736342700049) (lf 14564335817) (lf 134706483601589) (lf 1425475)) (node (lf 3020251149) (lf 16309248211) (lf 3391773) (lf 1876174))) (node (node (lf 17043571204103) (lf 101167352135846) (lf 139103053766869) (lf 3309933)) (node (lf 12550643867) (lf 35738222010417) (lf 1062978719843958954) (lf 16912449560)) (node (lf 352291) (lf 6241787981) (lf 16712016089) (lf 117659958689846)) (node (lf 97318524477583) (lf 16443449557) (lf 3211559) (lf 14630559834))) (node (node (lf 7674566190327676371080) (lf 136901614297269) (lf 53332287299617) (lf 3408249)) (node (lf 8117288054694580748428) (lf 614467) (lf 663601) (lf 136349911810076)) (node (lf 127005338443943) (lf 113813078204559) (lf 139104664395965) (lf 12483076154)) (node (lf 106114751783057) (lf 53332287348821) (lf 3440955) (lf 1917029))) (node (node (lf 1220629) (lf 103366643826858) (lf 13060808269526108487714) (lf 86871082516496)) (node (lf 18144022470681) (lf 127008023060679) (lf 133605831098546) (lf 133051511095326)) (node (lf 11879653513) (lf 1008921229187940496) (lf 3350935) (lf 133053792796736)) (node (lf 12550840499) (lf 1008925627905638600) (lf 3342661) (lf 138554706460786)))) (node (node (node (lf 5033287691) (lf 12685058197) (lf 68725987057755) (lf 3375457)) (node (lf 1269787) (lf 139101174472891) (lf 127008761233574) (lf 12482723864)) (node (lf 88521357631633) (lf 1663051) (lf 66528306077785) (lf 15033811040)) (node (lf 4094009357) (lf 7852433491) (lf 3408159) (lf 16644685944))) (node (node (lf 113811198713999) (lf 1515577) (lf 139103053766813) (lf 3482023)) (node (lf 14698143899) (lf 1441187618644951072) (lf 8389501005) (lf 100066027552796)) (node (lf 434221) (lf 14832738507) (lf 1121530463204868280) (lf 15369420854)) (node (lf 96768768688270) (lf 48934106587159) (lf 3309867) (lf 133055537627226))) (node (node (lf 7674638256168252833928) (lf 1116994424628740264) (lf 1585320401323032608) (lf 3539321)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 1990771) (lf 100066161770526)) (node (lf 126455515512999) (lf 113813011087502) (lf 2072769) (lf 133053390143546)) (node (lf 864788446778294416) (lf 53332287348761) (lf 3350935) (lf 16643981413))) (node (node (lf 1237015) (lf 1548349) (lf 133056612303075) (lf 105562780467216)) (node (lf 18144022437905) (lf 126458200129735) (lf 68727329415253) (lf 12214255651)) (node (lf 1400875) (lf 63228026216531) (lf 3547567) (lf 14362001475)) (node (lf 133603213631667) (lf 51133398278171) (lf 3162443) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a3fdc3910799 0x73438a44c3890a 0xfc34647fd8cf2 0xc5c17647ff8e4a) (w 0xd7c1ae83251003 0xd7c187835a9007 0x201e338859c900b 0x202e07188098bc2)) (q (w 0x1782406c3e90d5d 0x2ac071480f8ce2 0x204e03482789023 0x205601f836b06b5) (w 0xafc2f5c57f0bd5 0x1fac40687c8902f 0xafc2be85e89033 0xbe440c481b8b4a))) (q (q (w 0x196240ec55d0ab6 0x20862f2881f8cb6 0x2074411c3950799 0x2ac3aa481d87aa) (w 0x9e408080e3104b 0x1ed404880690dda 0xfea413c07f0652 0x13b41e68829862e)) (q (w 0x15742ad84b306b2 0x1262415c5130a9a 0x12843e4882d88f2 0xc74411482f8aba) (w 0x157424c87c89047 0x144c19282ed1046 0xf4a411c82b091e 0x208c27684ef104e)))) (q (q (q (w 0x14bc32a85810b3a 0x13e435582531056 0x15743e7881d0aa2 0x1952297c82f0ab6) (w 0x208e29580e7100e 0x1964413c65b0c45 0x20be29584611057 0x42423048318212)) (q (w 0x1eec055875a9067 0x38c04f8279106b 0x20cc30f85810b3a 0x13da41bc6f30212) (w 0xe541e9883980d6 0x20f6403861e9077 0x19c432a483f81ce 0x46c12988229083))) (q (q (w 0x208e3f586af0de6 0x200c03f80330122 0x11e427683cd07a6 0x13e4247852f1076) (w 0x14be40e85130ab6 0x20da401c2530a55 0x208c019835b06c2 0xfec1e7807f0122)) (q (w 0x19c430f4823881e 0x174e33885d2906f 0xd9c346483b8c3e 0x21161b386769087) (w 0x15742ad84f91045 0xc942a782f90aa2 0x208e24782f305da 0xafa423c65b0bc9))))) (q (q (q (q (w 0x8e2424c52b1042 0x208c3e4484b82de 0xc9425984ed09de 0x14bc17c82f305da) (w 0x15342ae848f103a 0x8040ae44ef8a26 0x5cc0a781850a5f 0x207617a849f0932)) (q (w 0x5cc0a781850e35 0x123c17a849f0932 0xbb425a85150f56 0x12cc2478513064a) (w 0x1722411c54d09de 0xfa435348419082 0x213e194840e909b 0x13bc41184790f55))) (q (q (w 0x208e11f823889df 0xd62428c1730955 0xe4420748299052 0x215619e880090a7) (w 0x1ac1e9485786ba 0x216e17c87e690b3 0x13bc3d684f710b2 0x217627787ad072a)) (q (w 0xfec20882e1065d 0x20a41e983cd00d2 0x11ec27682f9079a 0x123c27787ad10ba) (w 0x144c2a7855d0ab6 0x12740ad87269053 0x1f9c12484a10e86 0x15e432c852b0a4e)))) (q (q (q (w 0x217608e84610c46 0x217e1b5836f05d9 0xd641b0885d0d1e 0x502430c4f9091e) (w 0x5642d8814f0322 0x1d0c2fa823b0ae6 0x92412784a305be 0x1fc3f38169047e)) (q (w 0xf14295852706f6 0x15e430386590782 0x118430f86230b02 0xcc41b5868f023a) (w 0x123c1b0830f05da 0x1f5c3c3870b09f2 0xbb20b4c2ef07ba 0x1f9c01382f506a2))) (q (q (w 0x18942bd8585009a 0x123c08e81cd08c2 0x1a3c01f8726804f 0xcc1ee802706a3) (w 0x15ce1008238804f 0xd422d8c2530d61 0xd6c013886386ce 0x103c3de886102d2)) (q (w 0x1454289854f0a9a 0x1f2c2ad87f107ba 0x14aa013c8290aba 0x5a627c86550b62) (w 0x8fc12485730e85 0x179426b82be8ae7 0x15cc29586590af2 0x15cc295486589f2)))))) (q (q (q (q (q (w 0x118431185790cb2 0x181c1e2807f10ca 0xf7427c81690b02 0x15743e5855b0fe2) (w 0x3ba0b4c2ef1052 0x1bd436988658162 0x5a407a8109022a 0x9c2ae87cb06ae)) (q (w 0x1bd42b9883082d3 0xcbc20880bf00d2 0x15ca418c361067a 0x1964073852b00fe) (w 0x188c2c085790b3a 0x1bd408488330c3e 0xcc42e868f007a 0x5a4418835d10c6))) (q (q (w 0xf742a784f9004e 0x15743e5855b0fe2 0xb8425540279052 0xcbc24c849f02ae) (w 0xbbc43087e70e4e 0x19542c086070782 0x123c1cb85b10a56 0x1fc41ee851309f2)) (q (w 0x20a42ae87cb0ab6 0x9e01384ed06f2 0x5a61af880505fd 0x394276c57f0b4d) (w 0x6240e145738156 0x169e0ff82388b3b 0x1aaa2d8c2530d5d 0x7fc13b483187c6)))) (q (q (q (w 0x574130823890bb 0x5cc036814f030a 0x207424c849f09ee 0x12cc19282ed05ea) (w 0x157c2ad848f08f2 0x20762a685150a26 0x45437988650da1 0x1182430c0f50212)) (q (w 0x2182431c2bf09ae 0x188c431811d0ffe 0x14ac32c85790bca 0x1fac3e483dd0b62) (w 0x19662ae855b09f2 0x22c408481d903a 0x1aa2433c10910c3 0x1a407748698106))) (q (q (w 0x624370486b81e2 0x5b40b0486d8dba 0x1962437c1bf0386 0x20a440e84b508f2) (w 0x1dcc013c0270a9a 0x61438a46598abe 0x126424f8173029e 0x12d428a865905ea)) (q (w 0x1534259832505da 0x144c2af80270eea 0x4642304659891e 0x11e43b9481d86ce) (w 0x157c01387750cb2 0x196605f8410804f 0x424414c0ab01c9 0x215e42b835e90e3))))) (q (q (q (q (w 0x1a22439c17d046d 0x213243ac109020a 0xdc41ae487787ba 0x21ee09380f090f3) (w 0x16a42e1c6610b85 0x8a20f6c14103da 0xa1c15c487d8492 0x220610e851a90ff)) (q (w 0x220e28282890a8d 0x2216187831707a1 0x221e081808101cd 0x3c2444c5d30bc1) (w 0xca4369488b8252 0x2152446c6cb0d8e 0x56c24d488f875a 0xaf440480e69123))) (q (q (w 0x199c33486209127 0x225e1548278912b 0x1cd244cc04101dd 0x199244dc7110082) (w 0x18a4313489d8b02 0x117c450c5e9113f 0x15e62bc85cc9147 0x178a452c83d08bd)) (q (w 0xaf4453c6670cd2 0x22ae33886129153 0x15f42ec48ad8c3e 0x175633485d4915f) (w 0x22bc30c48b18b3e 0x22ce4558664915f 0xaf245ac43f0fa1 0x18e42d748b79146)))) (q (q (q (w 0x1e603c81410b16 0x16cc16f85770bed 0x22e61b682ec8b5f 0x22e245dc2f906b1) (w 0x110417648b98862 0x10438f4445888a 0xda417648bd8f26 0x230633885c8917f)) (q (w 0x1782461c8210a55 0x231e11688c59182 0x173a464c1e104d1 0x169411688cb8afa) (w 0x233e32d860a919b 0x234e1e288d18b42 0x195446ac6710c0d 0x23662bc85a091af))) (q (q (w 0x236e2d288cb045d 0x1da439b82490f61 0x237e0ad823c91bb 0x1d1a21dc43b05d9) (w 0x238639d873707ba 0x199a471c8d50c3d 0x15f42d248e58cd2 0x181e40786068b4b)) (q (w 0x1cec3b682490f9d 0x15f4313845e91cf 0x189e02081be8afb 0xb7a474c7a9029d) (w 0x1f940a748eb8bde 0x5042bb85b291db 0xb7c10685f70aef 0x23be24784f28b67))))))) (q (q (q (q (q (q (w 0x12e2478c8a10579 0x10407948f38312 0x23de2ea85ca91eb 0x12d247cc22f04d2) (w 0x10435248fb88f2 0x2fc07648fd8d36 0x2406334861491ff 0x11e427b49038c12)) (q (w 0x241e021835c920b 0x1272484c8d301cd 0x56c0e1490b82b6 0xa1c14286d8921b) (w 0x1d6c14286d0921f 0x1b54142875e9223 0x1af414a872c9227 0x1b4c14a87f2922b))) (q (q (w 0x246640d80e6922f 0x246e36680a30f69 0x2476244848f09e1 0xc940c284c9096d) (w 0x247e1c483ce896f 0x1d6c37980a10da1 0x248e0fe82389243 0xd7c18b833d06ed)) (q (w 0x15ec31e492586ba 0x1c6c1ee872a8af7 0x1f4421387b48c7b 0x6bc25c49278d9a) (w 0xd1c26549298346 0xb9c1bb492b891a 0x52412f492d85c6 0x196c322492f8286)))) (q (q (q (w 0xcba32dc5d70c8b 0x19c43204931867a 0xcb249ac5e11267 0xcb62088417067e) (w 0x190249bc8a70575 0xd841ae4641913a 0x84c10c8278913b 0x195e47286569273)) (q (w 0x24ee15d888904d1 0x15a249ec11b0d4d 0x13f4295493f8cc2 0x250e1f4852a9283) (w 0x190a4a2c4fb0df1 0x251437d46438cd2 0x15ac2b48000928b 0x15ae27d84e88ad3))) (q (q (w 0x251e13388f7045d 0x252611688410a59 0x1a9a4a5c1a1031d 0x92435a494d84a6) (w 0x2224135494f848e 0x1c44124871492a3 0x15fe2bf85da92a7 0x3ca2edc24d1285)) (q (w 0x11f24a1c22d00fe 0x174c332447d8912 0x255e194835e92ab 0x6fa4acc82b0a59) (w 0x934352495b8312 0x23de47b822892bb 0x1b8a4afc24d0d4d 0x7a427549618492))))) (q (q (q (q (w 0x10ee21b843a92c7 0x1b40764965881e 0x25a6061841092cf 0x25ae0d181a9037d) (w 0x9a24b6c16d037d 0x211c15d496f83d2 0x19842ff45cd8b9a 0x211e27d87a08bff)) (q (w 0x105a45cc42f1171 0x128429649718652 0x25d6126877892e7 0xf3c17983ed05d9) (w 0xc4417e497787a6 0xf4217ec3d3079e 0x105a4bcc3f105e6 0x11941e7497b8722))) (q (q (w 0x212e425815e88cb 0xbb24bec2f906bd 0x10c4207497f8862 0x260e14786c29303) (w 0xd6a4c2c3b505d9 0x119420849878082 0x262619f841088cb 0xf424c5c14903bd)) (q (w 0xfc4176488f911e 0x50c130498d87da 0x2646217897e931f 0x9f24c9c3e30a55) (w 0x11a4077499583c2 0x26662b0876c932f 0x126a4cdc4f90a51 0xdb445f499d82ba)))) (q (q (q (w 0x22fe020835e86db 0x8f20afc16f02bd 0x19942a5484b9096 0x17ba2c0c581133f) (w 0x24fe16f8001127e 0x26862ab82210a35 0x222a4d1c1ff0479 0x9f2445c0ef00d2)) (q (w 0x16bc0a049a583fe 0x1e8c05286c88b5f 0x1c44123869a934f 0x11ee244847a9353) (w 0x11724d5c31105f5 0xd9c23048f191e2 0x26be1c883ce935b 0x10444d8c3b909e1))) (q (q (w 0xca41ac438b8716 0x26d641e845c9367 0x38a4c4c989082d 0x7fc27b49b78106) (w 0x26ee24b847c9373 0x39a4dec6690b3d 0xaea4dfc22b11b2 0x230c15d49c1852a)) (q (w 0x270e06082789187 0x160620085810c25 0x5ec4e2c3150029 0xf14471846082f7) (w 0x18564de8614938f 0x26f605584071022 0x272610b822104ed 0x3944e5c83d08c1)))))) (q (q (q (q (q (w 0x273e05080e2939b 0x27463e8855b0f9d 0x234a4e9c11f10d5 0x27564db808307be) (w 0xe1617683850655 0xf4a4ebc01500bd 0x107c20349d985f2 0x277601384f493b7)) (q (w 0xaca4b6c96d0385 0x11724efc5650aba 0x180a4f0c405115a 0x419085750bbe) (w 0x279626284b293c7 0x7fc27949e7864a 0x27ae05a80ee93d3 0x1a6a4f6c50f0955))) (q (q (w 0x232c30649ef8206 0x27c613c87129197 0x11724f9c8d90455 0x39a305c60b104e) (w 0x38a413c3c311a2 0x234c07149cb9396 0x1af24fac08b11a7 0x108439689f78552)) (q (w 0x27bc36e49f9883e 0x27ee1f4869a93df 0x1a6a2fbc5f705bd 0x27fe38a89fd8236) (w 0x1722500c3e30d35 0x229c2a545c9906e 0x280e44a8544906f 0x1c7a502c3df0d35)))) (q (q (q (w 0x18a43064a078ac2 0x17462f685d08c1b 0x9a2504ca050e35 0x182c1e24a0b851e) (w 0x27b4297849a941b 0xb9c26584790286 0x13c428984f70e46 0x1b72297c72508f2)) (q (w 0xd624f6c679007a 0x80c0c54a0f85fe 0x1c9423c84f70976 0x14bc17683410992) (w 0x22b422f452f8e46 0x18844fe845e9423 0x285604580e29427 0x17ba50bc2530d35))) (q (q (w 0x17be16f862d0cc2 0x14242fa861d0c9d 0x5d411d4a1985be 0x188c46783c29437) (w 0x287e0368238943b 0x144417684c9029d 0x62c25d4a218762 0x288e17683410992)) (q (w 0x13ca512c1590935 0x19e2513c51103ea 0x11741b380f500be 0x199c334862108b2) (w 0x1c72333c41f0a8a 0x5b43338a29872e 0xd1c1a7849b02e2 0x2884176872d0952))))) (q (q (q (q (w 0x1c8c27c83b10a1a 0x1c9423c852f097a 0x199e03984f28a1b 0x14bc39284790a1a) (w 0x17c416f450d940e 0x194c1ed83d70be3 0xc8417c86010e36 0x100420280230e32)) (q (w 0xcc424c86710c26 0x151417684a90cca 0x1c5c27c83b11442 0x11e41bc84bd0e42) (w 0x156c396841f0e4a 0x14ba338c7230a5e 0x11e433884f300e6 0x28a4503850d0e4a))) (q (q (w 0xbec24c450d8a5e 0x1264428849e8ce3 0x146c110827890a3 0x1314038807309e6) (w 0x11e429782ed1446 0xe3c28687250e46 0x2444f7450d8a5e 0x260619389808a5f)) (q (w 0x101a4f7c4f90a91 0x17d416f4a078156 0x13dc10b851a8beb 0x157c38a4a2189e2) (w 0x94c08682ba9447 0x28ae19389649453 0x27b2516c82b0a4d 0x1c4a4f6c109023a)))) (q (q (q (w 0x27de05580a313ee 0x184a30cc6290c31 0x22c1154613901e 0x28be19584b2901f) (w 0x99a518ca170e29 0x208415d4a33850e 0x28de217884e946b 0xd7a51cc29d04f1)) (q (w 0x12ac4ce4a3b8962 0x80c0c582010286 0xbe41e64a3d8e46 0x23ec2878a3c947f) (w 0x143423c84f109ee 0xc9438c4a3d8e4a 0x12cc3918a3d05da 0x28f6286872508f2))) (q (q (w 0x52520c2531185 0x123c28c417182e2 0x220624788808a33 0x1e6228dc48f0a35) (w 0x122c25547ff8ffe 0x132e24684ca8957 0x2682521c2b50ff9 0x4dc0c049a18772)) (q (w 0x142624385088303 0x142a190c2d70641 0x121c283450b890e 0x7be09c81ee8a0f) (w 0xe020f5c13903d5 0xb641c1438185b2 0x54e09a81528707 0x11d2178c2d505e1)))))))) (q (q (q (q (q (q (q (w 0x4ec23b44758276 0x7b609c81ec88ef 0x24f1c2d713c5 0x15d400045718ae2) (w 0x15b62b680008aeb 0x502000c56f0001 0x16ac0a0456f8b52 0x5062d681408b53)) (q (w 0x165a16fc5f305bd 0x18fc2c245978cd2 0x164631485908b0b 0x161a2ccc6290b31) (w 0x17b42c945878bda 0x166e2f6859a8b27 0x17e22d5c6610c59 0x19842da45ad8cc2))) (q (q (w 0x15b6331856c8b6b 0x18ba2d4c6630b51 0x194c00045ed8ca6 0x50632981408003) (w 0x18c22f8c6530be1 0x18e416f45f38c72 0x15c630e857085bf 0x16322fac61d0be9)) (q (w 0x177c2dd458d8bbe 0x17062ef85c08b77 0x17722e3c5df0b8d 0x177c2ba45dd8bbe) (w 0x11d616d84748aeb 0x11d223bc2db08ed 0x120423b44758902 0x11fe244847e88ef)))) (q (q (q (w 0x27522efc48f1341 0xf642fa45f98206 0x18a61e0861d87c2 0xbb2316c2ef06b1) (w 0x1c413c462f871e 0x146c0a482210316 0x15742b0807309e6 0x28f4391862f05ce)) (q (w 0x1c94286847911f6 0x18e60528a0a8c63 0x1a6c36e80ab136d 0xaea31fc0f50246) (w 0x94c4e04653850a 0x198e2f582bc8cc3 0x1712334c61501c9 0x235c1e145c58ae2))) (q (q (w 0x2cc06c48d78a56 0x27560518a149343 0x13da4d8c3af1361 0x1b72505c4f30762) (w 0xcbc1ac4a4581ca 0x39c0448574948f 0x292e14985769493 0x29363fe89150579)) (q (w 0x101a318c6310e4d 0x109c052854b1166 0xbe44834a4f851e 0x294e41b82bc94a3) (w 0x208615f88210a59 0x127252ac37909e9 0xbbc52bc4a102a2 0x296e0e2866294b3))))) (q (q (q (q (w 0x2976100808f0471 0x1c4a52fc1e11045 0x1af4530c2870176 0x15124e0c9c10576) (w 0x1012531c4e50c82 0x240c1e148b39166 0xdfc1f18083080a 0x299e266852894cb)) (q (w 0x3b4177807f078d 0x28c23986dd10a2 0xdfc20284e5013e 0x28fc38c4a698e46) (w 0x22ac4998a690e36 0x24542a4866511aa 0x10642b284690e2a 0x1ca439584fb0d7a))) (q (q (w 0xebc1da872d0c62 0x1104217871d0886 0x1106392872305da 0x1102234c08511ad) (w 0x22cc2a444418ac2 0x1012459c28f014a 0x235e2a4863909c6 0x20c1e18607057d)) (q (w 0x1a6c36e83e304a6 0x4bc09187fd0e2a 0x18a2303c0f5025a 0x11d4428863305de) (w 0x28c532462988e6 0x29a609386dd0d36 0x12ca535ca17057d 0xc7c2398a6d897a)))) (q (q (q (w 0x239420084e50a8a 0x17842f188ab1266 0x29ac08b869a94df 0x11c41b886790e2a) (w 0x18a43924a718aca 0x2354499842509ca 0x1ff453885e114de 0x1c84238871906e2)) (q (w 0xdfc22087230e2e 0x157439684fb0aca 0x18a639586310e52 0x29bc3fe8a170581) (w 0x1af448a842714d2 0x13ec31480f50c0e 0x15942ae87150e5a 0x18c4394872b06fe))) (q (q (w 0x22a645485488c53 0x29a627d8427052a 0x69c2654a6f8222 0x12cc539c4bb14e3) (w 0x28fc1a9847d14eb 0x268436e4a77879a 0x21fc082827f0e26 0x21424d0c2bf0572)) (q (w 0x1394392847305f2 0x28c44d085e11266 0x1af453b83790766 0xdc433c87fd14de) (w 0x1c8c17684710e32 0x1c54314871b0882 0x157439684fb0aca 0x268639586310e52)))))) (q (q (q (q (q (w 0x19bc2f586610d35 0x1c5421382950a92 0x1c92330c0f509f6 0x1af4096812314a2) (w 0x268423787190cc2 0x1c6c2b2855d0e5a 0x18c4394872b0c52 0x2141e1446f8e4e)) (q (w 0x8f4428815e8c53 0x78423987110472 0x139403f808505de 0x24cc1e183c109d2) (w 0x13ec295865511aa 0x157438a872d04a6 0x1a6c1ea872b0aca 0x11bc1f6871b06fe))) (q (q (w 0x18c4394872305da 0x11a6126846882bf 0x1c9a237c3290825 0xbb438c838d109e) (w 0x57c38e84410e46 0x110607f89b682bf 0x16ba459c4271165 0x151a2d7c4c1097e)) (q (w 0xca453a49a191ca 0x29d61bc83ce94a3 0x235e21380a511ad 0x10120afc56102bd) (w 0x29aa53bc0a3084e 0x4bc38a8a6b8ffa 0x53a53cc12d01ea 0x4544784a7b8e46)))) (q (q (q (w 0x78411c895294fb 0x54424d4a7f847e 0x11cc2754a818942 0xde42004a838966) (w 0x2a1e17383fa950b 0xf32544c8e50a89 0x2a361e88a8b80da 0x139a547c9fb0e55)) (q (w 0x11e45104a9188ea 0x2a5623c84b29527 0x14224ffc55f13fd 0x13c254bc52d041e) (w 0x149a54cc513070e 0x14542794a97952e 0x89e11381ea9537 0xedc54ec31107f5))) (q (q (w 0x2a7e04984f507a6 0x2a862a4889508b9 0x28f2551c8a108b9 0x2a963918a9305c6) (w 0x132a553c5b902a5 0x12ec28681a705c2 0x126a286c479152a 0x9ea554c49f0626)) (q (w 0x287422e4aab853e 0x29f61428a7c943b 0x2a1a556c2210a35 0x22940714a8785c2) (w 0x2ac6101827c955f 0x7fc388824d0455 0x7e42794ab383c2 0x1c42094ab58a2a))))) (q (q (q (q (w 0x2ae60378238956f 0x2aee0e5825110fd 0x2a1255ec4d90a51 0x2a162868aa5063e) (w 0x28a2526ca4d0e29 0x1522514c6bd122a 0x4445264aa584fe 0x293633c86bd0e2a)) (q (w 0x28a638a8a290d35 0x16bc12881cb0571 0x152c2a485050a06 0x28a653c8a288a07) (w 0x1c8c286840b1525 0x2afe23984e48817 0x8da560c2f71519 0x10e41764ac383fe))) (q (q (w 0xd2c5384439887a 0x602538c4b30976 0x152a562c1410b7a 0xa3c44ac45f112a) (w 0x298448a4ac7885a 0xfbc1764a61857a 0x129c24c4ac987e6 0xed41a288009597)) (q (w 0x2b3655b840e9003 0x1042567c2870575 0x2b4e1c98ad18172 0x279256ac2870579) (w 0x1bc13d49e5864e 0x20c4e34ad784ee 0x1ff456a4ad98206 0x7f411e4adb8e2a)))) (q (q (q (w 0x2b7e110851895bb 0x2b8617182e702bd 0x2b8e13f826513e1 0x29ea572c4930475) (w 0x8ec11c815903e2 0x2b920acc1870126 0x24dc2a4453d8a7a 0x2b961cb84f6926f)) (q (w 0x103a573c08101c5 0xfda574c34b0682 0xbb21fbc2e105ce 0x7fc13c4aeb868a) (w 0x14440fc84f495db 0x2bc6502845c95df 0x13c22f7c5ef08ed 0x16ac2b74af38cce))) (q (q (w 0xc7c3164af588ee 0x235e14788d68c5b 0x2bde01e811f01dd 0x2ac05286dd0d7a) (w 0x18b42004af9813e 0x18b646a88ab0782 0x2b3257dca711599 0xbe424c4afd9002)) (q (w 0xf429780f095ff 0x40c08c86dd0cf2 0xf4077452f81ea 0x1b7435e8679016a) (w 0x3d4081810f0232 0xeb44274b018d36 0x2c161918acc9607 0xafc38981591351))))))) (q (q (q (q (q (q (w 0xd1c3fe8adb0972 0xc942f5835906d6 0x1c94393862b05f2 0x1c8c56489fd08ba) (w 0x56638a83d50e32 0x18b430f89fd08b9 0xb7417849a987aa 0xb762ba89e30bfa)) (q (w 0x1004202800f0046 0x22ac56dc3c30782 0xd8422c861f11aa 0x56438d837f1352) (w 0xf5438c86fd0e2e 0x29320acc7290e2a 0x22ec400836b15a6 0x117431587250bd6))) (q (q (w 0x1c8c56489fd0646 0x1c542ad83d50e32 0x2fc52249a98ac6 0xf041bc8417013e) (w 0xd641ad82ef0066 0x23541948afd13fb 0x18ac30f872709da 0x26a438d8b0108ba)) (q (w 0x14ec39681590e3a 0x1c8c1ea855b0ac6 0x247a0acc71f0e32 0x69c0c5491f8122) (w 0x291604886dc9353 0xc82526c2f91519 0x2b4e47585ff8bfe 0x139427582090a15)))) (q (q (q (w 0x17c427f8a6295fb 0x17b423a84cf06ca 0xccc01183210c02 0x1c5c3908401080a) (w 0x18cc23a8afc89ff 0x17b616f85f50c9a 0xf041e1800f05b9 0xac06a42dd8046)) (q (w 0x17c61ef86288057 0x56438c8a4d0e49 0x18a60118ad28c03 0x100420283db07ae) (w 0x88a531c8ab0c5a 0x152c13f891500fa 0xcc40fb8a630cca 0x69c0c584cb14f6))) (q (q (w 0x124425984bb097a 0x1c6438b872106b2 0x18845784a7b8e5a 0x2bc61bf84011202) (w 0x1af436e89d30cf1 0x27b408a8109023a 0x29ec18f8af115fb 0x1c6425485310a72)) (q (w 0x156c1bf85630e2a 0xafc11f853e94f7 0x151426b84f915e3 0x187c332845f1603) (w 0x132c1988a630bc2 0x12cc25d84bd034e 0x27c0f08ae2960f 0x101427584bf0a96))))) (q (q (q (q (w 0x22ac4998a6311ca 0x1c5c390861f0c42 0x89a531c37f0e32 0xaf41e384eb0416) (w 0x233c32282bf15aa 0x186c30b85c30bd6 0x13fc1b184d711d6 0x117422f83db07ae)) (q (w 0x27b4583847314c6 0x1c841ac835b05de 0x1cb41bf87190e2e 0x117c2678b00844f) (w 0x22ac2f586210cca 0x100457e861b1202 0x1c6453d8227063e 0x156c39685630e2a))) (q (q (w 0x2a0a113c72706fe 0x9e40c381e10996 0x9fc143871304f6 0x2b4c19884bf0a96) (w 0xb7401183db07ae 0x23942008405013e 0x188446a88ab1266 0x1c8457e845f0c3e)) (q (w 0x1cb438c86fd0e2e 0x2404509402386fe 0xdfc011831f0802 0x1c54113872706c2) (w 0x1c6c392855b0ac6 0x56438f871d0c02 0xe4c51f40238e52 0x2bea113c7190e4a)))) (q (q (q (w 0x28144fe42dd8652 0x18ac30f84ed11aa 0x294a27fc7190652 0x135c5668439122a) (w 0xbd427f845f099e 0x1c8c194835915fa 0x1cb42b187150e32 0x89e113871b0ab6)) (q (w 0x152a27fca610e59 0x270427f84d1056e 0x1ff457844ff8e5a 0xbb427c836f094e) (w 0xde41d7834509ca 0x239427f84170826 0x187c31085eb1266 0x89c1b0845f0c56))) (q (q (w 0xb74239847d15fa 0x1c5401187270652 0x1c64391855b0ac6 0x8e0ac87290e3e) (w 0x29120acc4390825 0xde41e9807f01ce 0x187c27688ab0802 0x1a6c297845d0c56)) (q (w 0x22ec1ae831f0066 0x89e1ea871905f2 0xf0c1e0800f05e1 0x149c2668544801f) (w 0xdfc56d44ff89f6 0x18061798a8c8a5f 0xd624e0c3b51605 0x207c27f49ed85ea)))))) (q (q (q (q (q (w 0x1164310862311ca 0x1c641138a4c93fb 0x276403f80e6844f 0xf417683890dba) (w 0x284e019872306d6 0x291629684d5057d 0x157c4ff87151462 0x188c39685eb103e)) (q (w 0x27ec22c89fd0c56 0x1cac38f822706c2 0x1c94394871d0046 0x1c7c4fd89fc844f) (w 0xd84011872b0e52 0x1c6411383291176 0x294e1c9884e93f7 0x2214530c06d147d))) (q (q (w 0x1c8c529843b1002 0x221638c83291176 0x89c44289fb0e59 0x2bf438a42278e4a) (w 0x117427f872d0abe 0x18b430f86550cca 0x280a442c71906fe 0x1af407e845d099e)) (q (w 0x2b3401e84390dba 0x13ec4fe83670cf2 0x1c641ad87290e46 0xca455b884e93f7) (w 0x10ec4fd872c9407 0xca41ac82f51406 0x1ca439188850e3a 0x29aa442c71b0e32)))) (q (q (q (w 0x2bf4501843b06de 0x27f4396855f0e2a 0x1c7431585eb0e46 0x187c46a88ab0a5e) (w 0x1c5c37e836108b2 0x1c6c39488850e32 0x1c7c113863d0e4a 0x1522011c0230e56)) (q (w 0xc74428422789f6 0x20ae415845c8c7b 0x15da011c0230e4d 0x149a442c1c70396) (w 0x133c26985450cae 0x8aa4fdc4fb13fa 0x22c07349fd89c6 0x18b61bf862c94a7))) (q (q (w 0x14be45588d50a5d 0xd6a531c20703d9 0x18bc51e4a6b863e 0x29ee39182f5147b) (w 0x29ec41684a71479 0x1c94391850d064a 0x141a51ec7190046 0x1c9a283c5f50c9e)) (q (w 0x261251ec72b147a 0x156c51e4985867e 0x13e45794a3d8e56 0x11642678a7b8a8a) (w 0x240445586210cca 0x1c9c3968a8508f2 0x1c9c194850c9507 0x147438c8a830e3a))))) (q (q (q (q (w 0x1c9438f8023147a 0x28f60138af28a1b 0x2a0e393871908f2 0x143252bca570a59) (w 0x8e39280231506 0xf5438c8a4d1411 0x8441d185068a1b 0xe5404983ce8747)) (q (w 0x2a3628784f09413 0xe8e2a583a30a89 0x2ade1cb80c3082d 0x8c38f850d0e49) (w 0x143627c8aa48047 0xf3a552c32506b1 0x205c3154adb872a 0x93452b822c902f))) (q (q (w 0x204436e80950e22 0x295e17c89d900fe 0x8e2571c2870a91 0x14bc30f4af19102) (w 0x143427a452f88ba 0x2a14392450d84f2 0x133c2a54a859156 0x2bf60f084ea95f7)) (q (w 0x13ca580c5f50c9d 0x20443894b0383c2 0x27c2559c0831566 0x27c604f89f70156) (w 0x22724fbc3dd08c1 0x280c3934b0785de 0x1c7420c87191613 0x1cb438f8023083e)))) (q (q (q (w 0x2c3620c8a029617 0x1042587c7190046 0xe5c5684b11871a 0xfee49683fa95a3) (w 0x295c2ac89f90e25 0x21441d683b7095a 0x1064391831710ae 0x207c31585d109da)) (q (w 0xbe41af872b0c46 0x1c440fe89f093f3 0x39441488870e26 0x1ff413f82bc93e3) (w 0x13e42af85590e2a 0x2bfc23984ad09ca 0xde41d682ed063a 0x1b7401e809113b2))) (q (q (w 0xc94019869b13e2 0x1c8c45d8a4d06ba 0x2c2c01184190e3e 0x1ff638c82f90e52) (w 0xfea4fcc9f90d35 0x293418b89f91426 0x13b449987fd0ab6 0x8c315861f0bd6)) (q (w 0x2c2c38e87190e36 0x94c51143fb8e3e 0x168440f84d30a5a 0x2b24395869b13e2) (w 0xf419280330dba 0x19e445d8a4d06ba 0xfec23089ad06c2 0x1c6438d82f90e46))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c38f8b0b0e3a 0x1c403489d887f7 0x1b744f8869a8ffb 0x1c924f8c033007a) (w 0x156c54743fb87f6 0xfee58583fb0e3e 0x19e231ec63d0931 0x93c12481eb15f2)) (q (w 0x218c20484eb135a 0x17ac48086430c46 0x3c3078609119e 0x171c2d585ad08ea) (w 0x1c5c39085f711d6 0x29fa0f5c37f0e32 0xf0c275852d00fe 0x188c46a8933103e))) (q (q (w 0x214423084730c3e 0x7ac18083650946 0x1074391855f0e2a 0x156c395831f0836) (w 0xfec1bf871906b2 0x8c58587290e3a 0x28b423045c78e3e 0x27e62ad8b0a90c7)) (q (w 0x16b647585ad001d 0x254c2398afd0471 0x14b411f855f10a2 0x1cac2d683010946) (w 0x207c1e1807f13f2 0x187c31188d51266 0x1c8c2e3836108c2 0x107458587170e42)))) (q (q (q (w 0xdfc38f80230836 0x16b638e872907f6 0xc7c2af81eb0e29 0x19e42f689f106b6) (w 0x11844d6836106ca 0x233c27686430c46 0xbbc1e0860f0c12 0x150438b87210b5a)) (q (w 0x1c7c011841b083a 0x1c7439483fb06fe 0x1922011cb0b0e32 0x8c39241eb8c1a) (w 0x2c3c38f83fb140a 0xfee17a8aca8047 0xbb2011c0230e4d 0x2a0c01145ad868e))) (q (q (w 0xf0a011c7251616 0x27fc58545c786fe 0xf02011c71f0046 0x19406c45ed86fe) (w 0xa1c38980b704f2 0x285c49b471f84fe 0x159438a84fb0e3e 0x8c09685610e56)) (q (w 0x178438f82ba92a7 0x1a6c5238a8504a6 0x1ca431882e10622 0x159438a872d12a6) (w 0xdb423885610e56 0x1c64096872315c2 0x1c9a4a9c71d0046 0xc440af89f1864a))))) (q (q (q (q (w 0x2b841b6887906b6 0x27e601187230e32 0x1c6a4ffc4fb1185 0xc041f885f71492) (w 0x2a44ff87290c62 0xaec2f0880701ca 0xf438f86dd1462 0x109421189f90066)) (q (w 0x1c5c390871d12a6 0x159438a872d0dfa 0x11c41ea85610e56 0x4b43918ae106da) (w 0x1ca24a9c0230e32 0x2b4438f8a3113fe 0x159438a872d12a6 0x11c41ea85610e56))) (q (q (w 0x4b43918ae106da 0x1a6a38fc0230e32 0x27e401e86dd0202 0xdb423885650e2a) (w 0x1c64096872315c2 0x1c9238fc71f0046 0x199427f495385ea 0x2b841b6862d0caa)) (q (w 0x280439187190046 0x1c6427fc6010e36 0x80c13c49f98e3a 0x1c4c502c0b71403) (w 0x140a509c27f050e 0x1c9c54285e10cca 0x1c844fc87291426 0x159438a86fd0e2e)))) (q (q (q (w 0x118c20c85610e56 0x1c74223815f0602 0x1cb4011871f086a 0x20c1bf88268e3f) (w 0x285e04780ec93f3 0x288e2008903078d 0x22ea483c2f3120d 0x2b841b6898d13e2)) (q (w 0x27c601187230e32 0x1a6c08b82531091 0x13ec2b2871507aa 0x212601185610e56) (w 0x106422384ff02bd 0x2b841b6884908e2 0x290c33c87230e32 0x158439585650e2a))) (q (q (w 0x1c9227fc71d0046 0xc741888a47105a 0x1c8c38c8ae106da 0x2126011863105c2) (w 0x17843328a130a05 0x1c5c3908a47150a 0xc04170872b0dfa 0x1c7442484710832)) (q (w 0x1ca431885650e2a 0xdb438f872d09fe 0x158438c872315c2 0x1ca431889530046) (w 0x8c38f871909fe 0x293438d44ff8e5a 0x13ec295872507c6 0x158439582530e32)))))) (q (q (q (q (q (w 0x140e01185650e2a 0x1c4c04f83ff0a19 0x18fc2208ab306f2 0x18c4483871b0c0e) (w 0x239440f85030e52 0x178c2f288071182 0x29e436e869b0bc2 0x13fc07a846d0246)) (q (w 0x1c64570836d0e3a 0x1c7c33c872d0e46 0x13fe01185610e56 0x8c27f84351611) (w 0x22bc13544ff8e32 0x27c4316871a8a07 0x1c64570836d07aa 0x181e01187250e46))) (q (q (w 0xcfc1bf8abf14e1 0x11c4526844d0e36 0x199449987250c0e 0x109c33085490e4e) (w 0x1c64570836d0e3a 0x1c5448a86bd0e46 0x1cac27d84ff0aca 0xcfe39680230ac2)) (q (w 0x29c40af82f508f9 0x280c194843106b2 0xdb426f833f0e4e 0x1c8c38c802315c2) (w 0xcfe205872482bf 0xc44392882d0e4d 0x57c3948631063a 0x2a14393440b8046)))) (q (q (q (w 0x109c2388a290bc2 0x2b841b6871d089a 0x1af439687230e32 0x57c394863105c2) (w 0x8c2b285610e56 0x280a205c40b09fe 0x102c2b08ae1067e 0x1c640af87290046)) (q (w 0x78411b415f8e4e 0x8c2ae815e867f 0x57e07f89f88047 0x2a82205c081137d) (w 0x3c2226c42d0226 0x5e425544ff807a 0xd0c0174607863a 0x18b605284048687))) (q (q (w 0x132a318c47910a1 0x15362a6851b0292 0x1a7231fcafb08bd 0x9ec39746618236) (w 0x205c230467984fe 0x83403c46fd84a6 0x59c0cd8099074a 0xaec15e80cd0196)) (q (w 0xa1431585eb0b36 0x1d1c1f4869c80f3 0xce41d285b28133 0x33406581670336) (w 0xaf456a86788337 0xe962f08ad4841b 0x13e42cdc4f50e89 0xa5421688f08b67))))) (q (q (q (q (w 0x1c4e12987468cf3 0x9f22d9c5b3126d 0x156c3a447198312 0x228c56a471d8e8e) (w 0x2d439c471f883e 0x11e425d47218d7e 0x1cae0eb81c08e47 0x109c39d855d0e91)) (q (w 0xa3c2a5472d8842 0x9ac0bf81be9093 0x71404f857f0e22 0x47c35f872f050a) (w 0x1a407881250e62 0x1c72451c67b1136 0x118422f83e9085a 0x136c216854a8e3b))) (q (q (w 0x21ec39d855b0e92 0x47c35f872f050a 0x1a407881250e62 0x228c337867b1136) (w 0x136c1f4874689b7 0x228c315871d08ba 0x2fc39c872d017a 0x1a7443d873b01ea)) (q (w 0x1a4078811f0d7e 0x1cda26dc67b1136 0x29f41ea83df079e 0x1c439c872f0e5a) (w 0x21ec39d80bf017a 0x1afc34e81250e62 0x226c03480f1023e 0x4ca26dc4db0cf6)))) (q (q (q (w 0x114426d80490162 0x1c7644d886b056a 0x1c86216841f0e41 0x228e25184a50b5d) (w 0x2384549852f0e89 0xd6c4be892d0e6e 0x1cfc3a187350e82 0x12444d86ff0e66)) (q (w 0x101c18f856308a2 0x2fc39c840506f2 0x117c30f88ab013e 0x1d2439084db06ce) (w 0x12638e87310abe 0x16ca38ec83715a9 0x1c434e8a6f04a6 0x1afc396829500de))) (q (q (w 0x1d242b087470162 0x1cc426d81cd0aba 0x1ce4024873b0aca 0x159439d4049817e) (w 0x45c08c87310b67 0x136c02487218d3a 0x13e427d859a8093 0x1cbc147844d09b7)) (q (w 0xb24036806b04f2 0x19ec3a3855f0e92 0x3bc09086bf024a 0x3cc2b2873b0132) (w 0x11362b1889b0092 0x1b403584db0a55 0x207c079873707c6 0x1d1c12982c10bca))))))) (q (q (q (q (q (q (w 0x19ec0e6869d0ac2 0x1d2414a80f5024e 0x1afc22687310aba 0x226c02480ef0246) (w 0x226c02480f30122 0x107c32c87388583 0x1b4160873b0832 0x136e44d804901e6)) (q (w 0x47c35f459b941a 0xd9c511867b0842 0x27743a289c706fe 0xbbc07780f500fe) (w 0x1ac036831f06ba 0xf7c1ad83290e72 0xb0439d80910e6e 0x12407987430d3a))) (q (q (w 0x166c3a448379136 0x1a7439b83df106e 0x1fc1ae82ef0122 0x12407780f501e6) (w 0x166e160873b1136 0x143427c8ae30e5d 0x1134398804909ea 0x20de19487428a1b)) (q (w 0xbbc1bf835f0e72 0x14343a289c70786 0x188439b88d511ca 0x1ac04884db0c3e) (w 0x3cc03f846100da 0x226c02480ef01ea 0x166c1b082c10e76 0x1a741ef873689b7)))) (q (q (q (w 0x12407984db0122 0x136e160873b1136 0x11fc1bf83290e71 0xd7c27a84990e8a) (w 0xbbc25084f90e82 0x271c1e1852d0a56 0x1cdc46a881f04a6 0x24430f86230d3a)) (q (w 0x264230806d00d6 0x136c3a4855b0e8e 0x3cc03f859b06c2 0x226c02480ef01ea) (w 0xb0439d844d0e62 0x29c2ba40498e6a 0xaec10785488133 0x254456a42c18522))) (q (q (w 0x239457d444d850e 0x83413d85e304fe 0x62438844db8cc2 0x2ac39784db0a1b) (w 0x12436f8619080e 0x834286872e89b7 0x198426d85e915aa 0x17ac286820c89b7)) (q (w 0x117c38f862b0e5e 0x1d12106c66109b6 0x9fc2a484fb0406 0x1884472827b04fa) (w 0x2ac397809f0a1a 0x187c455831f13b6 0x12436f83290e72 0x166e01f81be89b7))))) (q (q (q (q (w 0x7140e687110cf6 0x143413d827f057a 0x157c398862b0bd6 0x143404f84068a1b) (w 0x281c39784db0e92 0xca439c861f1156 0x136e02486df063e 0x1c4433d803f12b5)) (q (w 0x27c10681c5039a 0x156c398874913b6 0x1cbc26d87470ac6 0x1b7c30f88ab140e) (w 0xca439c831f0092 0x136e0548570841b 0x100e22f88ad0805 0x110e223844305d9))) (q (q (w 0x9f2286c3251029 0x53a456c27b042a 0x13ec27249078e7e 0x1ce441b8358922b) (w 0x1cd418b8311083e 0x82c0cf8296906f 0xafc15e8871009a 0x17ac27685870bba)) (q (w 0x1074210862b0bee 0x26b41b381cd0836 0xca4330867b0e72 0x1b7c3988033007e) (w 0x1242af885706b2 0x20dc3a487110e86 0xf5439e87330e7e 0xc5c188830105c6)))) (q (q (q (w 0x83422c404d8e6a 0xfc33d8367020e 0x67e44d87110dbe 0x1cd40cf83590e69) (w 0x1cd418b83d506ba 0x1363a18311009a 0xfc3a2815f0cf5 0x1d0438886df105a)) (q (w 0xd6419487391136 0x215c3a180330e6a 0x1cec1f8869d0e6e 0xc4418b8735009a) (w 0xf5439f82e3063a 0x57e21089e0809b 0x9aa0cfc1030d39 0xeb4278420b813e))) (q (q (w 0x2a941764297876e 0x8322c3c479052e 0x1a722eec9ad083e 0x1cfc4c6873713f2) (w 0xaa413d473d87aa 0x18f4397809f0962 0x156c41480e50d7e 0x8343a484ed0e5a)) (q (w 0x1cec4d685dd0c56 0x1d042c387450e7a 0x1b7c02683d50e7e 0x26cc39c83590092) (w 0x1c841ae80330e86 0x19ec01f87108b0f 0xb9c39a835d0b0e 0xbb455287348b0f)))))) (q (q (q (q (q (w 0x13439f87430b0e 0x1776041869c8b0f 0x161a390c18904f5 0x11e414b472d88d6) (w 0x20a401988568e7b 0x18ac47984ed0e5e 0x19ec08389ad0e22 0xbb442a834706d6)) (q (w 0x161c02683d50e7e 0x20de02486df0e6a 0xdda2b9c5730e5d 0x21561af8711007e) (w 0x107c22c819f0419 0x9fc52d419f87aa 0x20cc2ac81bf0c56 0x1cc425684b10cc2))) (q (q (w 0x1d242ad855f0c7a 0xd543a08711033e 0x20dc17383b710aa 0x1341ea872d0e76) (w 0x1cfc2c3880106c2 0x67e02486df0e6a 0x1cfc2c388011405 0x67c39c420d8e6a)) (q (w 0x1b7a0cfc743041a 0x137c4dd420d8092 0xfd42998af2895b 0xfe22c3c73d08f2) (w 0x14bc20f87490ab6 0x161c3a286ff0e66 0x1cdc1ea804d08a2 0xfe60cf874105f2)))) (q (q (q (w 0x1d24396c41f13f5 0x1cc42b1855f0e8e 0x161c3a283f90cc2 0x1341ea874105f2) (w 0x19ea1fcc451033e 0x1c444788815039a 0x1cc435f8661052a 0x158c20c843d0e92)) (q (w 0xf541fa8acd0ab6 0x2704176832908a2 0x1cfc02683f90e72 0x213c5158a7087eb) (w 0xfd417c83c908fa 0x27041768329033e 0x1cfc02683f90e72 0x2a541cb8ae88793))) (q (q (w 0x270417683c90e82 0x1cfc1fc87390652 0x15cc30743c9809a 0x1c6439c8033020a) (w 0xe5c1ad867b0782 0x20541bc807300e2 0x1cf41768a93064a 0xbbc02683d50e7e)) (q (w 0x157423580490dbe 0x1c442b287310ac2 0x1cec3a082f90e6e 0x1a72026c19f0792) (w 0x17b446a86551006 0x159439882ef07aa 0x67c3a082f90e6e 0x1d24026874509f6))))) (q (q (q (q (w 0x1cec2b087470aba 0x280c39c404d8792 0xf2439d8463009a 0x67e1da897e809b) (w 0xf260e0894b0385 0x1d0a1fac0831211 0x55c24d404d809a 0x118e14389fe87f3)) (q (w 0x3ba026c04d0e69 0xd722b9c0b30246 0x240c1e045878082 0x7e413b46618812) (w 0x12d41a0832a9007 0x2c0454b48158976 0x16c0bb89c4906f 0x18c06f485580ae))) (q (q (w 0x11e4539406381b6 0x144427940db952a 0x147c2a240df83f2 0x24260ab81bc9137) (w 0x252e14d8299120d 0x35c06c81ad005d 0x254e17a82ec835b 0x10424bfc1130d71)) (q (w 0xed420849f18876 0xa5449b49f985da 0x284e0f484e6941b 0x127c25081511291) (w 0x26244fc49498932 0xf4c1e7831113f3 0x25464a882bc9453 0x6a4515c2150565)))) (q (q (q (w 0x231e46382be945b 0x105c20983af15d5 0xd72187c30f075f 0x28c645f89319262) (w 0x2492447c88f06b9 0x24447f4a4385f2 0x291e1c884f691ff 0x8ea524c49708f5)) (q (w 0x91c4634a5782b6 0x127c0b9815c918f 0x46c3544a5b8932 0xa1408882bc94df) (w 0x23de47b826894e7 0x26a625d89a90965 0x127a53cc09101d9 0xc3c1ad4a7d85f2))) (q (q (w 0xbdc176430f86be 0x196e32d84e894ff 0x12e2541c1e909d1 0xdda542c31f097a) (w 0x7a41144a8f868a 0x122c57f87d4952f 0x223c4ec4ab38912 0x1272447c2f912fa)) (q (w 0x23041144abf85f2 0x155c56f4acb8bc2 0x2b860d784ca8aaf 0xf4c1e782f713f1) (w 0xf42571c39313f3 0xed41e74ae985ee 0x1b40794aeb8712 0xd845354af9817e)))))))) (q (q (q (q (q (q (q (w 0x2bf6035823694d7 0x195c2a34b018476 0x2c2603684f48caf 0xa260f1828904cd) (w 0x2c2e25a83410975 0x19fa587c08b0785 0x2c4e3b686e3020e 0x26fa58ac42d08b9)) (q (w 0x2b8413d4b178116 0x1dda570cb0b096a 0x9f258cc69103ae 0x227c3244b1b8182) (w 0x2c7e0c18ad6963b 0x15f2590c6f1029d 0x195c2944b23883e 0x2c963b8814e8caf))) (q (q (w 0x2c9e2798a0b1101 0xdfc459c4fb1165 0x20ae415852a9653 0x127a595caa905f5) (w 0x11e424d4b2d88f2 0x2cc610c8276965f 0x6f2599c07109e9 0x2b5a59ac17502de)) (q (w 0x1bc11e4b37854e 0x70c0c283c89673 0x2cf626384b49677 0x25ac13d4b3f830a) (w 0x84c5984b418306 0x107c21086d89663 0x1f041f486a89687 0x2d1e0588a78968b)))) (q (q (q (w 0xbf25a4c5650ea9 0x2f453c4b4b872a 0x2d364ef813294f3 0x1f0a5a7c38905d9) (w 0x2d0e5a186cb085a 0x9e2423c8470f39 0x182c2e34b5180d6 0x1741a480308c17)) (q (w 0x7dc13a434980aa 0x73c0e9814f0532 0xd340174275836a 0x2052017c0d501b2) (w 0x62425d434d8312 0x295627c8a54902b 0x19c6172848b0ce1 0x2d0c4934b538912))) (q (q (w 0x2cce5998a00924f 0xbb25aacacb0571 0x1a621b9c37306ea 0x63c59a437587d2) (w 0x46c34c418f8286 0x2d6618e84aa96af 0x1bca5adc41f0dd5 0x1a625aec6e713b2)) (q (w 0x20b25afc6b9021e 0x26a25b0c31d0622 0x14441018b2102ae 0x2d8e23c84f109ee) (w 0x12a424d81570db9 0x199c23c85111642 0xc94317466788f2 0x1bc433381a7152a))))) (q (q (q (q (w 0x2c2c317466785ea 0xbd423c86f10cce 0x199e254849a8c5f 0x2a542648b631642) (w 0x143c28882ed064a 0x11e4378862f09e2 0xf84314462f85ea 0xf04200840507b2)) (q (w 0x151433288d51156 0x1bac06e86b9084e 0x1bbc372839700e2 0x146c11083790dd2) (w 0x28840338af309f2 0xd2c1a784c50df6 0xcc41928a95097a 0x1be423c86f105ce))) (q (q (w 0x6bc06e86b88663 0x12f42658a4f0362 0x12ac4ce43d98df6 0x18a60a18185098b) (w 0x55c24d81790381 0x23ec3148b210316 0x80403786e107b2 0x36c18f83570406)) (q (w 0x145c1dd85130dd6 0x282c1c784f1109e 0x18bc19882ed1362 0x11e437882f905ea) (w 0x2c9c11c433185de 0xcc619886e68777 0x1a641ecc3e308d1 0x144e29c823a88d3)))) (q (q (q (w 0x1ba2317c51115e5 0x8e436f839508d2 0x1454510837900da 0x13e428b8217043a) (w 0x1bc43178af30df2 0x61436e421788f2 0x127c0b982171642 0x85e198882d08f2)) (q (w 0x11a6171850f0c61 0x11a451084a705d9 0x7ec2788b21098e 0x127c0b986f100e6) (w 0x2c2c25a8331105a 0x146a234c479042e 0x132a263cb21098e 0x129c26381490a2a))) (q (q (w 0x11a42798a0b05da 0x5cc10b84b51616 0x11e4198882d093e 0xca41ad42178de2) (w 0xdc401f835a8663 0x129e1bf8a2288d3 0x20c2263c3190955 0xf7c3e7450f87ba)) (q (w 0x1e92318c50f0d6a 0x2ce450b46ef909a 0x1bbc3d84831811e 0xf7c3c7484d8c62) (w 0xf7c35849b18d4a 0xf7c3e64a238f96 0xaac5904b398d66 0x85c37b4b63855a)))))) (q (q (q (q (q (w 0x2d9e042869896cb 0xdfc2e381eb09d5 0x5e40b981c083d7 0xb84197880496d3) (w 0x2b9e07b8ae6865f 0x53a5b5c0bd01e5 0x2db6244847b02ae 0x2dbe20c8411124d)) (q (w 0x1bb2301c5c10c05 0x21d643a8677023a 0x88a5b8c1891391 0x152403b81e109f2) (w 0x175447280cb04d2 0x1cda03bc28f0b2e 0x45445b45dd8bba 0xfc40cf4b73850a))) (q (q (w 0x155e1dc8556833f 0x1bba43ac8751625 0x247451046ef8a1e 0x141e2438506923b) (w 0x2b4a510c3df15b1 0x45433c4ad385ae 0x121624285ae8cf3 0x18022d7c4831145)) (q (w 0x80c59943f387e6 0x228e0208a308c03 0xe203cc0a500f1 0x13ca01cc0010b06) (w 0x11a22c1ca0b0a36 0x2c40174a318652 0x1042017c2ab00fa 0x8840a74ad98832)))) (q (q (q (w 0x2cce194830e9627 0x2dd612c8255029d 0x1eca0b8c2e102e1 0x2dde36487a5158e) (w 0x8f25bcc0b1142d 0xbfa5bdc08f0402 0xcbe45182ff865e 0x1982589c96b1625)) (q (w 0x2df61ad82ef063e 0x12aa5bfc10f0d85 0x1bb25c0c49b1552 0x2ae450b4b838aca) (w 0xec4354b85811e 0x7e00f8570970f 0x12d25c4c03f06b9 0xec43d4b8b8316))) (q (q (w 0x2e3608c869890f7 0x132a5c7c28f044d 0x53a5c8c4b51616 0x53a5c9c1cf03a6) (w 0x2cac24f4b958fc2 0x23d40478ab89657 0x171c3d24ab9811e 0x2e663e68b978f6a)) (q (w 0x1eca5cdc1290f99 0x2b5a5cec7af09f6 0xa640a74b9f8312 0x7fc5934ba18536) (w 0x2e961bf84e49747 0x2dd25d3c4471319 0x13ec3f24ba98912 0x2eae0a787e10fba))))) (q (q (q (q (w 0x53a5d6c489029d 0x109c3df41f183e2 0xec41114baf8daa 0x13ec3a342238766) (w 0x9ec15281f08763 0x1a413e41f184fa 0x2ec61f185c68767 0x12d25d9c1a90379)) (q (w 0x8e25dacb910356 0x56c11b4bb78126 0x2b661bc8ad89773 0x1522320c641044d) (w 0x1b7252ac40514aa 0x1bd443686f31212 0x74c48446dd858e 0x2c8413186dc90db))) (q (q (w 0x1bd236ec29b0532 0x21b25ddc6f7042e 0x25452b4bbd8312 0x2f060f4822a977f) (w 0x2f0e5988b351759 0xd725e2c2a304f1 0x1ab40a7417b82f6 0xde432d826c978f)) (q (w 0x103e209840f013e 0x96432dcbad0b05 0x1e5c0a7425b84b6 0x2ac05086ca9793) (w 0x171c471845a9797 0x1a9a22dc08507be 0x19ca5e6c08b0102 0x1ae2089c113021e)))) (q (q (q (w 0x1d425e7c0a50156 0x2f4634f86e10106 0x1aba2eecbcd0bb9 0x40c3444bd38102) (w 0x1f1c0a74bd581fe 0x2f663ea814e97af 0x2f6e3f8824d0d61 0x1fea514c3911451)) (q (w 0x13d2189c313063a 0xc4c17683b900d6 0xe4420889891452 0xc76045822c8627) (w 0x236a1dcc0a115cd 0x1ac1e748db8116 0x2cf60c38b3c97bb 0x27a65d1853513d1))) (q (q (w 0x13d242ec18710b9 0xedc4404bdf8a6a 0x2ece5d98bc29103 0xaea5f0c1010d55) (w 0x151a5f1c2470202 0x18d427c85770982 0x11de239847709e6 0x6025f2c4b1037d)) (q (w 0x2f9e13382690042 0x2fa61008b090471 0x132a584c06b1611 0x2f843b6434f869e) (w 0x2a0e1bf8a8297d7 0x9a427483ff0a91 0x2fb62ea864311ca 0x71c2a3895517cd))))))) (q (q (q (q (q (q (w 0x1bca5f7c28709a2 0x6f25f8c6af0202 0x13d2118c2770462 0x1cc5ee4bf383fe) (w 0x263e0a4898e97eb 0x1bf2281c503080d 0x1a9c3d287b1109a 0x13ec2828af48dfb)) (q (w 0x15242a5819d0a0b 0x2fde21485f495eb 0x292a5fcc3290f45 0x2e7c3a84a4b8522) (w 0x3b25fdc27f050e 0x13ec2f74bfd96a2 0x14b429483e507ce 0x2e440d78ad68bdf))) (q (q (w 0x2b525ffc189096a 0x10a42fb4c01927a 0x9442944c038856 0x79c26684c10aee) (w 0x23945f6881f0a8e 0x13ec14385e30bca 0x2fb60ad8b0083cf 0x79c43f823f11ba)) (q (w 0x1c143d382dd0f46 0x150415a87ab08e6 0x1ec423a86350f5a 0x79e3c787510ac2) (w 0x14a45f384f91605 0x17842e984cd0982 0x2e42581c5e5103e 0x2f9c133819102fe)))) (q (q (q (w 0x11dc1288b02980b 0x160c27c82050a8e 0x239460281e109e6 0x11cc2f085e30ba6) (w 0x21fa128c2870a82 0x11de2b087b1129a 0x1e9c0f382510f5d 0x18d42e087ad0e0a)) (q (w 0x11dc2b087b108ea 0x1c6a0f3c71b0ea2 0x11cc0f3825197fe 0x1e8a0f3c7ad0a82) (w 0x138416e8549083e 0x23a2270c54108e6 0xbb424d84b702ae 0x13cc50585310a22))) (q (q (w 0xfec0f084e10f5e 0x1ea43c7871b180a 0x1eb42a087ab08e6 0x138623a86350b82) (w 0x159a298c42b17ed 0x178c2e988e509c2 0x1e942a082b50bc2 0x1e9460084e1850e)) (q (w 0x2ffa0f3c75103ce 0x79c3d6854108e6 0x2af444141e78e36 0x72c4428505049e) (w 0x13842b087b1038e 0x11d431a87050f4e 0x207c2f188e503ce 0x9443a844e18bca))))) (q (q (q (q (w 0x150423984e1157b 0x81c5f744e18f5a 0x221449e82bb041e 0x1c143d385610f4a) (w 0x1cda581c2870b82 0xa2424d81e110e6 0x23a42bf8157180a 0x14a40bf81850cbe)) (q (w 0x11cc25e84d9096a 0x17043d685410f56 0x81438d84750c6a 0x30140f1873690e7) (w 0x19bc250857f1122 0x93c43988830cae 0x2aec0e388850a0a 0x1eac23987050f4e))) (q (q (w 0xa1c2e087ad0a82 0x79c2708b030f62 0x2af438d84750c6a 0x79e3d6854108e6) (w 0xafa04bc09707d5 0x7dc13c424f929a 0x2bf452b43eb816e 0x22440ad8b8102fa)) (q (w 0x156c3d5847309c3 0xf9c19d85f48a0b 0x133c230845f07ca 0x2f9c09e815290e7) (w 0x2f040f48a97001a 0x2bca09ec5d31182 0x1e3c09e87af09de 0x141446e873708e6)))) (q (q (q (w 0x79c3d9855b056a 0x18d42e085bb0f5a 0x237415f85e108ea 0x24f42ad82b50a0a) (w 0x79c3d9855d0f4a 0xf9454b850889df 0x2e04296852902a2 0xa042bb8163094a)) (q (w 0x230440f84ef0506 0x1e9c15f85e10bca 0x1ec43d584730e0a 0x1cdc2ae87a5127a) (w 0x156c15a850511ba 0x193431a81e70f66 0x54a277c4750be6 0x230443e822b001a))) (q (q (w 0xa040f182bb0bc2 0x16ec27781cb110a 0x1c143d384750c6a 0x15743d2893d0f62) (w 0xad428288dd0e6e 0x1d440f387b30ab6 0x154c56b44ef8e36 0x11cc282c189096a)) (q (w 0x1eb438d81e70f66 0xd8c26e41e789de 0x41c37444ef8bde 0x17ce01f80410d0a) (w 0x193624d8b691701 0x1774374494d8ac6 0x8b403f80f11577 0x25340a8815b0e6e)))))) (q (q (q (w 0x1eac23980f50be6 0x1e3c38d88c10f4a 0x2af60f387690aca 0x29c456688290f45) (w 0xcc02083570dd2 0x1eac2af849f129a 0x21c26d4a7188e6 0x23d420f86e9080a)) (q (w 0xde41cb80710f46 0x1ebc03f81e109ee 0x1cdc54b822d0452 0x2af4538815102b6) (w 0x201c3d287050efe 0x18cc3d688ab1182 0x1ecc38d878f08ea 0x79c3b485650abe))) (w 0x26dc4730f56 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231586822),(7,12619041168280206852168),(15,14942200505962955137030),(17,174),(19,139104664576207),(21,56825896815999337094086801),(23,58337349292467648046801040),(28,2435123348914091147270),(36,12215115830),(38,14564114486),(49,990895282853224588),(59,69289822828910869351608530264234631194),(60,58654213782778251633642296189116481565),(75,851731764531920181103364939799),(76,123615100291544634567647238),(109,9298253517067185127626),(111,1121529913046163637),(137,79171347030045),(158,1022628548270488859227864891447),(160,14647165183078376472610),(169,161630893957126),(172,8412701696994047139994),(175,29319808829438021958082586),(180,1035945575932575886),(184,13758685321),(189,936862534362841225),(192,163830185680906),(199,1053944579802652841),(205,212523165492200682788326650029407069528578917757329434),(207,8412728729038447386839),(214,66498447071048940483936400),(243,117654388654145),(245,34760233285634986286137366),(246,34458075451054643992690728),(247,1378164162030895155),(248,68915671624569631903293594),(261,1414215499172503594),(262,12214255646),(267,1094503917570736158),(273,7859263338288086687922),(275,14020088512500852293692),(280,56826413437437686773571754),(295,96721961320616719938879520),(296,9298217483321222848598),(301,623995229164649726271867469996),(314,68915893003516763687829647),(324,11585118260682304167978),(331,133605831155925),(352,114859759342597481028821024),(366,1135036313882026191),(367,14794739153262386675778),(376,179225227747334),(382,1035946125889749142),(383,70730646931632093518160014),(391,8412701699742960402574),(393,8966167083895043580058),(398,11437373169657520111647),(400,181424519471114),(406,1053962723422486682),(407,579425459663930110099156361358),(408,1058466322915647630),(415,101167352037427),(417,111611974123661),(420,53199082463666751791022216),(422,8670987648019868377263),(423,138554371309709),(424,128656753156112),(438,1026944424327389391),(441,1026944424327389329),(442,711635268088307742),(448,1522266157846528083),(449,1522279351986061395),(450,68916704768358342830153928),(453,1094498968963555482),(465,517249969341432039186687935647780430217282),(466,15200680102428179562528),(471,8412701700842472407194),(472,9150404784419448447030),(473,102816283967639),(476,10551803352778528759833),(477,76171477315281164491440278),(484,1053944579131490446),(492,4464634531228745654297),(501,103366643851421),(505,136903627759817),(506,26599578080260235488075790),(507,123159866687693),(508,1044962122311000233),(509,1121523315976560841),(513,240188176272891670371462545434),(517,16926990841650492131713038),(519,544759813427198308464242081834),(540,1026942225773822109),(541,1139536064883155144),(544,10551929440373620023313),(545,1026944424931295389),(546,1139536065151606984),(550,37781330205425513064038426),(557,2332717292596215012942302222221337),(561,309521584070535900715809177632),(562,68010157995616555272192150),(564,1013423729169260689),(567,1058466873409659034),(570,2900067),(571,792349635115766159610988683312),(573,15705358563),(574,16242229475),(575,16242262243),(578,309517956149306867213540851746),(595,34760011924705551143452694),(597,136355079848104),(598,124807925784691),(603,8670987641972487217325),(609,1639378441399271468),(610,74961924229792541808378024),(611,136355079921832),(613,138554371571884),(621,15237974429635944341560),(624,1117019716348993711),(630,3547423),(631,4193041013739506645154769735670158632734359600),(639,932333094467453073),(641,27808651491857247890653210),(642,1139539913509134511),(643,297140974714950986839901093940),(644,13724936101522781667380),(645,13724936103172250435636),(646,1058459725644292241),(647,123153423212631),(649,1121524412602171542),(652,1135041812513849524),(653,1135043461982617780),(663,2332717292596215017449750878502944),(664,122408351372412926619615298),(670,75264229494205337832972438),(678,1117027413668823244),(683,134706416558269),(692,1751936541212622854),(693,13651153631026661179442),(694,1769950939722104838),(695,14315123789751604543522),(696,1823994135250550790),(697,1013412731167154318),(698,1842008533760032774),(699,15089887040847405711394),(700,3449143),(701,3481969),(702,1932097572630560800),(703,3547451),(704,37782916774058281973399612),(705,9298276039463032750258),(706,3481873),(707,936862535235526815),(710,3350807),(712,3514649),(713,3547417),(715,3416349),(716,3514653),(717,932341891634380945),(718,1058448728514674830),(722,3514655),(723,1094477526137757846),(724,14499591230488700059682),(725,3187043),(726,1067478470241165512),(727,309521583849251543470790049826),(728,126451957899321),(729,106115086680118),(730,3186983),(733,3350823),(736,3350827),(737,3186995),(738,1382641371768242182),(739,12618090910408166268950),(740,2892087),(742,1400655222267117600),(744,3547447),(745,3383611),(746,3416379),(749,13872496542762679066649),(750,117659958239255),(751,136355885326525),(757,3547457),(758,12618090910408166268998),(759,62476251402704427753448656560152133688),(760,12618009843415447429145),(761,64685169089637732982636577),(762,14942313105852063088706),(763,15052993570294320398402),(764,3579060201952221806617),(767,213860112490506),(768,134156727582907),(769,2711851),(771,136355079987377),(773,284755528881373903497283764246),(774,3514711),(777,2842945),(778,2842911),(780,3514715),(782,122408203798455938494070850),(787,932341891634380959),(788,614089292400864661346956189867),(790,12765561280206010277917),(791,136905506963637),(792,136354474958935),(796,11585118278274758623261),(798,9150625517433354133702),(799,114860939934220949031190560),(800,13688047119174080364604),(801,3416435),(802,3449203),(806,9150625516330419536014),(809,11806208973589243494429),(811,37783396497499936803749944),(812,120960977617055),(813,76171477315255875388407976),(816,27506309415048039130251290),(817,1950094376806252576),(819,1121523315976249510),(820,1562766664964194318),(824,1040457423172321486),(828,4612122915974116933661),(878,869298644481982494),(887,123159664599129),(894,614085967227040852684218695712),(905,9150404751430072582169),(908,1058448728716075162),(910,309517654212968340240143351840),(911,309514329630138468605683433504),(912,1058449279075868826),(913,1094503917571096746),(917,869290946491195534),(918,4612231017210728636504),(926,1094503917571219669),(1021,1094495120471548102),(1022,127008023109787),(1023,15436210192),(1024,125359158403281),(1025,1094478076094881962),(1026,113813011112078),(1027,3383583),(1028,2629919),(1029,1445673074652561430),(1030,126451958161497),(1031,11437373169657520209951),(1032,10551947470165694996502),(1033,103366643826839),(1034,1058470170803527855),(1035,1589806406348177440),(1036,136354878718041),(1037,1292568830941724704),(1038,1585320401054146577),(1039,3449209),(1040,36573843362462369216593952),(1041,100617260548153),(1042,8264979067335235330075),(1043,26599578134303431016497166),(1044,10551947470165694996494),(1045,36574286124867380446691360),(1046,1094503917638443206),(1047,36574286124865180886564896),(1048,100616455323807),(1049,12986944725439260139551),(1050,1035947773545144347),(1051,511805285337479959051515661745160391819330),(1052,133605831098519),(1053,2892091),(1054,2892063),(1055,1589788262728384526),(1056,3088695),(1057,126453501665361),(1058,711647912471961630),(1059,1135040160829743221),(1060,14020088505352482938909),(1061,1035928531555958934),(1062,136354475982937),(1063,1058466873409683663),(1064,9150625517433353994438),(1065,1094495670428688586),(1066,7674741838959682371724),(1067,8412692695292820635790),(1068,118211594469555),(1069,128657290551495),(1070,8966176069101918019757),(1071,1026937277300465809),(1072,86441553801713007995387935),(1073,36574286156395326617550880),(1074,87971601817742),(1075,708131022280062442320593084447),(1076,981834202628743191),(1077,10738720910),(1078,1040437628540108969),(1079,1035927981598785678),(1080,86441775180659589822799886),(1081,1002837821757887123214851129376),(1082,1008911880251637793),(1083,117655865139289),(1084,1013423728900579470),(1085,1013406134097330321),(1086,11437526296992653131814),(1087,11806479192865622130736),(1088,1135043461982658745),(1089,14020088512500382261301),(1090,15089887047994768236578),(1091,10551974489564368805902),(1092,2629947),(1093,1013416029769162894),(1094,111610899939356),(1095,8523422700980246069390),(1096,1044962122311065775),(1097,19647258394216945615552526),(1098,37782916796576829731733536),(1099,1139513522008596634),(1100,932341340871843994),(1101,114852565094403134571905113),(1102,113812742193233),(1103,3514721),(1104,2892097),(1105,8634058125027579388063),(1106,1292586425543950368),(1107,3121473),(1108,37783211921949166198456352),(1109,3383643),(1110,102816485294234),(1111,2842939),(1112,2580767),(1113,37783396492986989851140125),(1114,8265136760946588352608),(1115,29319845686888028388589600),(1116,8412728729038447321295),(1117,1040449725382910154),(1118,123155973791840),(1119,932356186829086879),(1120,3383607),(1121,36574286084320138514333728),(1122,2629943),(1123,19647073926779507122053142),(1124,1414228693312036890),(1125,2810167),(1126,1292563883072208918),(1127,3449175),(1128,2810143),(1129,26599578080260235488083990),(1130,3383639),(1131,940939013525403965817992208413),(1132,2547999),(1133,10588822941716789379103),(1134,9150548936445525671993),(1135,1040432131183337622),(1136,9150593984536427307062),(1137,2892119),(1138,3416445),(1139,9150593972441799458873),(1140,963869287847886934),(1141,14315123807345938333762),(1142,1135006073687965820),(1143,133606032556210),(1144,29319845722916825407553568),(1145,1062978718233223343),(1146,932341340804694166),(1147,18136064262251954405949466),(1148,18136064257745605194104854),(1149,1094504467595583658),(1150,10671480856),(1151,120410952958111),(1152,3416411),(1153,2842967),(1154,1094503917571162290),(1155,819754099772031030),(1156,1040428282691272873),(1157,1044962120432017583),(1158,1040432130981970062),(1159,1134992872366907451),(1160,1035930179346112573),(1161,8929061886975671803965),(1162,13651153631026661310546),(1163,1135035759427330109),(1164,19647110820264355939139598),(1165,8265123215508995563547),(1166,9298276039463033012434),(1167,118761685950623),(1168,1035930179481075739),(1169,102816686727318),(1170,8265118739953760731278),(1171,1135030266030686301),(1172,129206173802669),(1173,138554371612844),(1174,123159598211216),(1175,136351858475181),(1176,8634058125027915120782),(1177,3383667),(1178,3039553),(1179,37783211921949166198521888),(1180,102816753819802),(1181,19647258443769736931311642),(1182,963823652343128097),(1183,247613398103517356855681695750),(1184,13872496542212319518776),(1185,93697617778381612376317990),(1186,9298275992726473170974),(1187,18136064257745605462638614),(1188,571996609764109550677930729494),(1189,7121294495598012334134),(1190,8523413681684216070286),(1191,136343804387383),(1192,19647258443765338347929626),(1193,8523422699330979070151),(1194,3121467),(1195,1058466322848465038),(1196,1589837195895308344),(1197,1058448728581857422),(1198,113257818300471),(1199,963836846482595895),(1200,7084261359569871495198),(1201,13651108582383788974135),(1202,9335079442422691348680),(1203,116009215451290),(1204,120960977617083),(1205,103915594293390),(1206,96218677321870),(1207,11585073225236054728730),(1208,1058466323049865370),(1209,1693481561116835896),(1210,9150449786876590481433),(1211,68917073721256414755258518),(1212,1013428127551529110),(1213,1094495120404332698),(1214,1040449725315760270),(1215,5829873742162616893457),(1216,1058469622188753101),(1217,7084252354570109820987),(1218,1026942225639629000),(1219,936862535503962271),(1220,120410617782426),(1221,864790646137094288),(1222,1026944424662982860),(1223,136352328261805),(1224,1026944424931451080),(1225,13872496542762007986201),(1226,102815746965555),(1227,1013431422864801934),(1228,136902083346496),(1229,1693488158186733624),(1230,8560329705972183711912),(1231,1855551773201891388),(1232,1878069771875745852),(1233,1094477526070509718),(1234,1094477526070542490),(1235,8043744272225300602907),(1236,1058470170803519662),(1237,119311374598343),(1238,1585320401054203921),(1239,1094495120471548054),(1240,117661569392729),(1241,1058466322915647686),(1242,1292586425544015904),(1243,10551929440923711389721),(1244,1094498968359362743),(1245,133056142303399),(1246,27808651491856696322809878),(1247,16926990841650492131688462),(1248,1058466323519676623),(1249,986391685037965471),(1250,13356040329),(1251,29319698144468883111936022),(1252,134702725243050),(1253,29319698112917294823981078),(1254,29319698112917294823981070),(1255,10551803340134145040406),(1256,123153624793184),(1257,87421711687822),(1258,86441553801710807428620317),(1259,62871522110316105037914252),(1260,1040449725517127830),(1261,12765709902292852490266),(1262,1139544310482067634),(1263,1013413832088191132),(1264,29319845736440270149648410),(1265,342314805647982598),(1266,1139539913509396685),(1267,1139539913509298381),(1268,9298253512116429856951),(1269,986376289995956366),(1270,1040445877025063113),(1271,1711502556964552764),(1272,9335079442422691332250),(1273,1292563883072307222),(1274,26599578080272879938953242),(1275,12987052816778589241376),(1276,69823878784448976383066262),(1277,4612231017210728644696),(1278,93696068076206599713513494),(1279,309521584070535900715876286496),(1280,133603280773274),(1281,129207382008015),(1282,133603280773277),(1283,12765561280205473407007),(1284,133605160050871),(1285,133605831123122),(1286,37783211921949165929889821),(1287,8486466158589753508040),(1288,1562802403186180128),(1289,13651113095330338922551),(1290,10551929453568162258970),(1291,100616052662426),(1292,2515308503280075497729613917339700),(1293,824256049930616982),(1294,29319845722928921511723030),(1295,116010826260658),(1296,3579060207452397232153),(1297,128657893564503),(1298,1044962122311065769),(1299,1121529913046130869),(1300,8966144560948835467414),(1301,9298023808193931870364),(1302,9298023808193931911324),(1303,8707921672962785788108),(1304,8670983144970063831185),(1305,11585118263981107462186),(1306,1697892797673570336),(1307,8670983144970466771151),(1308,869297544366366874),(1309,8670992145571644792974),(1310,139104530219215),(1311,1040450275608510671),(1312,36574286084320138514137113),(1313,69823731201489187250503822),(1314,113650833504966254321401888),(1315,1094498968963571890),(1316,128658095792295),(1317,123617277192009961460531234),(1318,127008090284239),(1319,4612172457219889520669),(1320,9298217483321558556876),(1321,10551929453568162258958),(1322,7708172377343631389729685710012442),(1323,1040432681274695830),(1324,127000640020519),(1325,1040455772025569454),(1326,133603012305055),(1327,100615380738099),(1328,1040450275608486039),(1329,34458075464566542386429992),(1330,299616249518986732073845473305),(1331,1693419988130308152),(1332,309521584070549411513952895005),(1333,113808983597131),(1334,129207784521837),(1335,981838051121045537),(1336,389322078170878004800716622876484345225248),(1337,11806208973588706598929),(1338,118761685434451),(1339,12765709898993713274909),(1340,118210050654367),(1341,14020619994981913690204),(1342,1040455773166624934),(1343,8523422700980582056135),(1344,127008760471591),(1345,111829918476942290041921591),(1346,129204025663563),(1347,136354476007629),(1348,1878069771875745884),(1349,118761685827735),(1350,1121529913046376658),(1351,1008927826593251472),(1352,1666526483470770226),(1353,623996742166823858302160109778),(1354,1094504467595583690),(1355,11437499272096421175334),(1356,1139544311555875029),(1357,1139544311555596466),(1358,1117015867454554311),(1359,614091709994208949424941883570),(1360,37783211944482009621430304),(1361,1445708812874612768),(1362,1058460275534569670),(1363,222104033484806),(1364,127008761258150),(1365,1139516821147566234),(1366,1135043461982617789),(1367,29319845686869884500394006),(1368,133603213525146),(1369,15369691343),(1370,1139544311555645621),(1371,133605361270971),(1372,932346290217803935),(1373,963870386419318807),(1375,1044962121573064870),(1376,127008090284233),(1377,1094477526137757862),(1378,30225064149931420949954570),(1379,37782916796570231252451357),(1380,1121521666105204940),(1381,1445686270402904102),(1382,14765744330),(1383,11806479192865622130720),(1384,133605428519069),(1385,3689727158897085054986),(1386,11806479192865622065184),(1387,12617998506),(1388,120406858768467),(1389,133605160050838),(1390,102816619479190),(1391,1135041812513849533),(1392,9298217483319410770074),(1393,8523422703179806228630),(1394,133605831172274),(1395,10551785325185745502233),(1396,1040450275608436886),(1397,121510465020054),(1398,1094478076094898330),(1399,1121529911972421813),(1400,76171477324280667164786838),(1401,16376553698),(1402,63140865400595676727155911773529636898),(1403,932332544577454225),(1404,120410684514446),(1405,1711436584052203580),(1406,101167352037527),(1407,1044962122311327951),(1408,12349530278),(1410,120960977592525),(1411,113808983597127),(1412,16376553623),(1413,129207784546474),(1414,129207314800733),(1415,12617969311018801094687),(1416,120960977641626),(1417,9039931520748315017358),(1418,12987070831177165439005),(1419,26296202859679909463449614),(1420,8929021365024385925136),(1421,986391134678106271),(1422,3039585),(1423,103366643802285),(1424,810742502202261534),(1425,15827869418528638107680),(1426,864790096045736000),(1427,9298276039463032791218),(1428,37783396492986990186684445),(1429,1040455773099507878),(1430,1094503917571063974),(1431,1094503917638443174),(1432,102816753819818),(1433,8670996655768945770638),(1434,101716571013289),(1435,139100771688618),(1436,1089994262777110615),(1437,837765749569536142),(1438,1139539913509134509),(1439,1139539913509036205),(1440,842269349196808334),(1441,1135026963334570077),(1442,1117012560865607769),(1443,118208238706845),(1444,106115355115578),(1445,1094501167718318230),(1446,58035413021504564328890512),(1447,1026938926702100680),(1448,103366643630231),(1449,127008962691278),(1450,19647258430258388293517350),(1451,711622071800832030),(1452,136355079987368),(1453,8043492053604476100638),(1454,968389379210002462),(1455,711654509541335070),(1456,1094503917571219657),(1457,7121294485151041167390),(1458,1058472916629209118),(1459,711616573571579927),(1460,128104850071694),(1461,102815008735374),(1462,8634098642579275219111),(1463,9298167934925336166493),(1464,1103511113872875695),(1465,29319845686888028321480733),(1466,1026926830329192620),(1467,5111721881941108017167564483813408),(1468,100616052662429),(1469,133602945056927),(1470,4219253764885110406635521900691482),(1471,7084252339176946802713),(1472,1117019716348870822),(1473,106113476067358),(1474,101167351988383),(1475,96218006151313),(1476,936862535235526801),(1477,8707921672960638042284),(1478,711622069653323793),(1479,114852565094406981989916701),(1480,1135036313881641130),(1481,1026926829993599151),(1482,1116991675178483832),(1483,846818694760842776950768074774),(1484,846824135148410040490903928854),(1485,8929093414924862767200),(1486,9298249001915302977622),(1487,129205234262191),(1488,1026926830597660840),(1489,76171477315281164759933111),(1490,13651113095330339184727),(1491,8412728729038313152669),(1492,1022423230701822124),(1493,76171477310752275358351477),(1494,124806650757288),(1495,8929206002164486258781),(1496,103367622207080622914215958),(1497,68613513974664914764382374),(1498,1135036313881682090),(1499,118209849516210),(1500,1040432681274720431),(1501,127004197142558),(1502,8671010152272834715817),(1503,8523364137141049614495),(1504,11437499272096421175318),(1505,8375664084311025746090),(1506,1139513522210095258),(1507,98967590600728),(1508,113261778665640),(1509,981870484633411611),(1510,117651435413527),(1511,711654509138894875),(1512,963872585442344983),(1513,126447528435735),(1514,1008885483583037465),(1515,1008905284121591904),(1516,126455918198952),(1517,136355145785399),(1518,118761685926067),(1519,1121529911972405426),(1520,1008859097451470879),(1521,11806208974138932191257),(1522,8670992143371145175182),(1524,134156727550135),(1525,1008911876089978911),(1526,127005942538415),(1528,126454440927265),(1529,1099011913835569335),(1530,14497276083),(1532,8670933598776823857238),(1533,71032287897021671740547133),(1534,846779545021571226),(1535,1135036313881764015),(1537,123315045737123898500644930),(1538,777516418942997585821052657714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c3d7822115e5 0x23a460281b303d2 0x15dc0c8828d1722 0x56c39b824b0486) (w 0x3d42f9894d02ae 0x15943d287050f4e 0x157c3d985630f62 0x1c6c3d681e70ed2)) (q (w 0x18d42e084730f56 0x1cda0c8c23f08ea 0x644538815b12be 0x1eb438d878f09b6) (w 0x1ec43d588070ba6 0x6460f387690ac6 0x12fe27784bf0bdd 0x14c422cc89b08b1))) (q (q (w 0x12fc25184d3099a 0x1e9c3bf84750c66 0x158c3d885650f4a 0x79c3b4855f0f66) (w 0x199432a863b0c3e 0xd9c26e44bf8322 0xfc2f9868510e6 0x1dfc24d894d0942)) (q (w 0x1e943d584730f4e 0x187c2b187b10aca 0x136e3c7871b0c76 0x14c4290836509b9) (w 0xa34260854b0a8e 0x92c1218576851b 0x136c0ad871a89df 0xa3427787370f56)))) (q (q (q (w 0x1dfc23a86330c6a 0x15943d287050f4e 0x158c3d8855f0f66 0x199431d81e70ed2) (w 0x1eb2146c4bf0322 0x1da42af847304a2 0x946146875103ce 0xa3627c8af31739)) (q (w 0x1ec42af84730a52 0x29443d144bf8ac6 0x2bd4342841f0a1a 0x59c2bb81990392) (w 0x19543328883097e 0x18d45ff87510322 0x1eb423a871b0f1e 0x1c143d384d109aa))) (q (q (w 0x1ecc2b287a508e6 0x1da42b187b10abe 0x2bf20c8c25103ce 0x6660ad85130a72) (w 0x1eaa0e4c7ab1122 0x2fe20e4c1c909c2 0x12f426784b30e3e 0xb743d141e78f1e)) (q (w 0x1e3c0f3854b083e 0x178c47287b30ea2 0x1ecc5ff8bfb057a 0x15843d2893d0ab6) (w 0x5fc14441e78f5a 0x12f41d08485096a 0x152429584a3094a 0x207c14685290a8e))))) (q (q (q (q (w 0x178c2f285d311ca 0x2fec3a882b90bc2 0x1cdc382877f17fe 0x1eb42a081e70f62) (w 0x4fc09e850884a3 0xcec2ac84c304fe 0x193c27c83a70832 0x117c2dc85bf0c6e)) (q (w 0x133426788730a52 0x6243a8813f897a 0x1e9c3bf84bd096a 0x227c2f2881f0bc2) (w 0x1e9449e82bf0bd2 0xa263d687b30aba 0x16ec2e0813d0f5d 0x13e41f285f715e6))) (q (q (w 0x14a4296836306ca 0xa363d3877f09ba 0xbb43d781e11415 0xbd454b8b550677) (w 0x128424d849902a2 0x1eac46087a9051a 0x1e8c18f8a06851b 0x274c198835b0dd2)) (q (w 0xd9c2298685007e 0x1e3c26e852d06c2 0x2a5c19d8228874f 0x126c24c815105ea) (w 0xa1436483a70942 0x22ac46087a9051a 0x15ec2f2881f0bc2 0x1eb449e82bf0bce)))) (q (q (q (w 0x1d42146c7ab0f1e 0x1e3c4f3828d0a0a 0xa243d6855d0f4a 0x1ec446e82510f66) (w 0x1da40e4873703ce 0x2ee05d846e8393 0x93a0e4c1c90e35 0xde427241e7927a)) (q (w 0x1e8c20c8543109e 0x644267871f08be 0x2b542f4889f0f1e 0x107c50187a2849f) (w 0x93c2a582518832 0xa1c56a85e311ca 0x1ebc3c789330ea2 0xa3603487188513))) (q (q (w 0xa2219dc1fd15ba 0x299c2a34289927a 0x17941d3c8e5103e 0x8fc25fc2b90bc6) (w 0x2e7427381e1046e 0xa243d285610f62 0x24cc0c887b3050e 0x1d443d787ab02b6)) (q (w 0x2434258835a8513 0xd841b38685007e 0x156c3d2893d0dfa 0x56c19d82890aba) (w 0x1eb43d5878f08f2 0x14a41ce85ae8513 0xa2438d439d8a8e 0x107c42787a28513)))))) (q (q (q (q (q (w 0x178c472854b0832 0x1e9449e824f15aa 0xde45ce87b10ac2 0xa1c0f484eb09ce) (w 0x1ecc3d7878f0322 0x1ba42ee80e6849f 0x1e3c2ce80330082 0x1b22261c769127a)) (q (w 0x107c21687a30176 0xfc34240bb8832 0x136e1b0836706ba 0xaf4277c27f15ad) (w 0x117c31585eb0a0b 0x130c4dd80bb09b6 0x11e43c78769127a 0x136e0c481c90f56))) (q (q (w 0x78413b827f097d 0x1ec446e8b9d09ce 0x62426d87a50ac2 0x6443d9824f0ea2) (w 0x1cdc49988070ed2 0x7243d584790f5e 0x118428f84dc849f 0x136e0bf826c897f)) (q (w 0xfa404680a70386 0x14b42c68575007e 0xd9c26985f70d0a 0x13f425f836306ca) (w 0x4fc2738151001a 0x1dfc0f48bc1152e 0x23040c887050f4e 0x1e3c38d89330ba6)))) (q (q (q (w 0x1ec42ae87a50a82 0xa8c474400d8ab6 0x21f40f08277054e 0x624261815102ae) (w 0x15ec44f800d0ea2 0x17942f385e9103e 0x1ec446e893d057e 0x93c2ae855b0f4a)) (q (w 0x201c3d584790f5e 0x1cdc38d87ad1182 0x363b481c90512 0x2363d78b9d1425) (w 0x239440f839d0a91 0x9fc15c85e30bca 0x139c0f081e504ee 0x1dfc3d78b9d09ca))) (q (q (w 0x4fe3d981910e0a 0x1e920f2c39712d1 0x11dc3b4424f927a 0x93c3d9800d0bc2) (w 0x342f0876915aa 0x24f4282424f8f66 0xcea144c71b0312 0x25c115433b82b6)) (q (w 0x15140f086110742 0x128c2e882770aee 0xa4414984a5099a 0x14a4295864b04fe) (w 0x237409f82b9057e 0x1ec45ce833b0e6e 0x62414487a50ac2 0x1e9c3d5871b08f2))))) (q (q (q (q (w 0x17840e487690e0a 0x1ecc00686650caa 0x25e3d6824f0ea2 0x342f081e70ed1) (w 0x156c3d8855d0f4a 0x2ac281400d812e 0x12cc3d1831f083e 0x1ecc2b087a514a2)) (q (w 0x125c51d40978ab6 0x274c3748097027f 0x1d44265828716ee 0x6fc0bf8189030a) (w 0x1e3c01f850d0382 0x71426884d70f56 0x156c3d981cd0d0a 0x1c6c2b087a5127a))) (q (q (w 0x25e3d68769001a 0x13e45ce81fb09e5 0xa1c23486570962 0x1ec43b487b30ace) (w 0x1eba0e4c1890ea2 0xaec2f0813d147a 0x4f62ae87a5127a 0x13ac1f280ab0701)) (q (w 0x1754321883304da 0x7a42e785cb113e 0x7ec54d41e7952e 0x274c37481e70f5e) (w 0x64409e82850d92 0x15743d2871b007e 0x16f42da81c9027e 0x22140a0856f0c0a)))) (q (q (q (w 0x23743a888e9040a 0x5fc0c481850e6e 0x6fc0a8815b02ae 0x1eac3c7803f0382) (w 0x1e9c26884d709aa 0x72c0e381c50e0a 0x340e686850e36 0x25c3d887ad0ed2)) (q (w 0x25e01d80ee801b 0xbea09ec5b502a5 0x704554849f007e 0x1e8c56886c88283) (w 0x72620c841f085a 0x24cc32a85db0d4d 0x1e940c88b9d011a 0x157c2b187b10aca))) (q (q (w 0x2bdc37441e7801a 0x140c04f89a70156 0x29440bf831f0f46 0xfc28681bf01b6) (w 0x1e942af87b30392 0x79c3c7800d0aca 0x342b184e10e6e 0x19401588e8849f)) (q (w 0xb4c593821300de 0x9fc14786c90256 0x93c2af87b30ac6 0x138439b81e702ae) (w 0x5060a0800d0ac6 0x2ffc3d641e78f5a 0x342af81e70ea2 0x41c43586e883cf))))))) (q (q (q (q (q (q (w 0x117a127c0f50be6 0x2c8c3d14289883e 0x64404682dd0c92 0x29b426e42918f66) (w 0x126c24f84a106ae 0x299c2a24293929a 0x8a40f084f309f2 0x207c149815112be)) (q (w 0x188c2e8857b11ca 0x117c31586250c42 0x1e3c12782910392 0x1cdc3d8855f0f66) (w 0x1a141b3856309c2 0x15943d287ab03ce 0x1eb45ff8751001a 0x1eb20f3c00d0abe))) (q (q (w 0x74c5c081b3176a 0x157c2b187ab03ce 0x4fc0df41e7801a 0x2b5a09fc03f0e56) (w 0x8a60c48bbd1742 0x340f3813f0f1d 0xe065ba8b008527 0x117c3d18419081d)) (q (w 0x1924276889f1052 0x1cdc04681e90c96 0x1042f986e90702 0x5fc0c284b10066) (w 0x6443d481bd0382 0x1ec45ce85650f4a 0x1d442af87af0ac6 0x149424284dc8703)))) (q (q (q (w 0x117c230842907ce 0x2a5c1258243049e 0x19242e8857b113e 0x1cdc046864b0c8e) (w 0x1dfc1c0815102b6 0x157c3d981910e0a 0x11e43d785630f62 0xd9c3d482290ea2)) (q (w 0x1a143c785650f4a 0x1eb40f3800d0526 0x207458e84e68487 0x8dc35386ef03c2) (w 0x117a125c7a50322 0x234324889f04a2 0x6441258737049e 0x1ebc5ce87a506ce))) (q (q (w 0x1b22125c78f0f66 0x15fc30c866511ae 0x192c324893300c6 0x2343d183430896) (w 0x255c1af833d125a 0x56c0db835d0e6e 0x15940c8824b092e 0x158c3d8855f0f66)) (q (w 0x73c16882cd058e 0x1ebc00681d70d0a 0x27ea046c78f08f2 0x2343a880bb109a) (w 0x1ec42b287a50f1e 0x1ecc23c87af0ac6 0x90c0f3800d0abe 0x29ea046c7ab0f5a))))) (q (q (q (q (w 0x72422f862111ca 0x13443c7824f0522 0x1cdc34283670f66 0x15943d284e10282) (w 0x8a43a885630f62 0x157c3d4808d038a 0x213443140bb801a 0x1e3c09f8685049e)) (q (w 0x15943d284d709aa 0x1ec423c8b9d038a 0x3405d855f0ac6 0x1c6c3d587ad011a) (w 0x2364d085e2801b 0x2ee0ad823f067d 0x15a209fc4b1082d 0x55c3334141814e))) (q (q (w 0x23d20e4c4790323 0x240452a41e7813e 0xcc0e0422991ca 0x92e2188b048487) (w 0x7040bf8151128d 0x22c4074424f837e 0xd9c144425184d6 0x54403f88f88513)) (q (w 0x21e04385688523 0xeac0038307127d 0x117c2a48339002e 0x32c07280e308ba) (w 0x169444f8665019a 0x9a42ec85d30b32 0x5e14780a1085a 0x32e055841f155d)))) (q (q (q (w 0x25ba149c39f0a15 0xd6a19cc5e10ba6 0x11d219fc805151e 0xa4c27543438b56) (w 0x16ac328847509ce 0x8a2149c56f0aee 0x2caa1c0c41f0156 0x23241c0439d88f2)) (q (w 0x6ac25c43818156 0x1fc408439f8342 0xf9e0be8a2487cb 0x103e10a8219046d) (w 0x2c02214c20115c9 0x13ec36c444b82aa 0x92435f44778daa 0x12962e281ee890b))) (q (q (w 0x9e413e81a30565 0x42ca80ae897f 0xb5416c83c68003 0x130e0e08022815f) (w 0x13560e2803302a2 0x1bca252c1390949 0x285210bc6f5042e 0x152226ec08b13e6)) (q (w 0x132425c44fd883e 0x140e0a8859c8993 0x294a282c9b514a5 0xd9c341450989da) (w 0x144e254849c8a17 0x147e22e841f0f21 0x6fa290c41f0c15 0x14c60c1852583a2)))))) (q (q (q (q (q (w 0x14e64a787130d39 0x150e4a789750d41 0x15161de85dd16cd 0x15de0ea81550381) (w 0x15ee4ea84211369 0x163615382a317ad 0x17b22cac5fb05e1 0x1f740a7459985de)) (q (w 0x1a4c124867a8b5f 0x1a5420f86868b6b 0x16f65ad86fa8b77 0x14161ea85050099) (w 0x120e24384830a4d 0x149e3d1808b0e71 0x16fe39284790e4d 0x35a2e0c0ab0e5d))) (q (q (w 0x7e413c40d7805a 0xa941508b208b8b 0x121624286d68bcf 0x17be39a82490f3d) (w 0x17ce48382491729 0x17ee0f4837f09d5 0x18463f9841f0f79 0x18960a8807f0459)) (q (w 0x53a31bc0fd0d85 0x41c33a41a18342 0x25fc33b463b81fa 0x3f44e7463b8c76) (w 0x193e2468b8a8c8f 0x1a822bdc0fd0af5 0x2d5a328c1090206 0x3f434b46578212)))) (q (q (q (w 0x1e7a333cb5f0206 0x1d82342c6a507d2 0x53a353c7c10156 0xfa43b046e98f72) (w 0x1c16342845c8dfb 0x44c34b81190ce9 0x1c8c0d38a948227 0x1adc1f487f88e27)) (q (w 0x1bf637e869e8e37 0x117439bc41f0f41 0x1c1420f871a8f47 0x1adc1ef87b28e0b) (w 0x1c1638287a28e37 0x19ca3d1c1071719 0x20ce3d186770206 0xb4a059c0b304f5))) (q (q (w 0x26a20ecc12b03b2 0x234440848638652 0x107c29748738b8e 0x1fb438487850fd2) (w 0x1ac11d48838f76 0x1f0c5a2851e9137 0xab40ec451f8e0a 0x1d8c05587c283b3)) (q (w 0x232631e83d08e0b 0x96a41fc033107d 0x2acc464425b84aa 0x18f453048c985f2) (w 0x126246ec2f91566 0xbe41e849078916 0xf3c54e83d287a3 0x24f617c8856925b))))) (q (q (q (q (w 0x217642e847b1745 0x251e5e382ab0ccd 0x1e143e980170da1 0x25363ad87ed0e12) (w 0x257e4e788110d95 0x19d24bac6cf029d 0x288c3d6497f86ce 0x1a7c1ef87509343)) (q (w 0x1a5c1ef86c8934f 0x16c18d8014936b 0x6c41a7405580aa 0xc4e24583128363) (w 0x151218dc2a107d5 0x1f545c9434f844a 0x1516035881287d7 0x5a017c149005d))) (q (q (w 0x120c41b401781fa 0x275623c84f0906f 0xba445c1291115 0x108433a402f8242) (w 0x69c0a749e78d0e 0x57e052815e93e7 0xbf611c807305f9 0x1b02503c083139d)) (q (w 0x2e52509c753084e 0x16ba511c29b0532 0x1dfa512c29b0532 0x6bc5c840af815e) (w 0x1eb41f186b09477 0x1b4405287ba947b 0x1fb427d87e894ab 0x2e02530c367105e)))) (q (q (q (w 0x3d44414a6d82b6 0x1d52538c7ab109a 0x1eaa3a8c75107ba 0xf743d54a7b9106) (w 0x2ca43664a7b94f6 0x1e943e687b50eaa 0x1e623d2ca7b0fa2 0x11f45388a7b85ba)) (q (w 0xa6c0c48b9094e3 0x44c53d87a4951f 0x2f623d2c47d0f92 0x281c3794a7b84b2) (w 0x1eac3ad86af0da2 0x1f441ee87b2940f 0x2a7620f845c8f67 0x232255ec0f70d99))) (q (q (w 0x28413448c991ba 0x1ad2572c28f11bb 0xf5453a4af581ee 0x2bf62138b8e94eb) (w 0x2f5a581c2590895 0x2c164748b9507ba 0x1eec073803312ad 0x18ac05582ef09da)) (q (w 0x20c40e89cb1442 0x1bcc3e4868d1086 0x1eae3cc87ab0d5e 0x2c761bc8419109d) (w 0x1baa591c7510ec1 0x26b2594cbcf1796 0x15144914b45820e 0xb4a491c2cf0592)))))))) (q (q (q (q (q (q (q (w 0x1f9c5478189176a 0x157c011847d1246 0x2a3e0c1814e9247 0x248c1618b9f0fcd) (w 0xa6c32d49238046 0x2b0c0aa88130532 0x169e2af81ff0b4e 0x169c161885d04b5)) (q (w 0x8c491855f03fe 0x2ea40c182308b4f 0x13845f682cd0586 0x19ca118c0230b4e) (w 0x1f9a2d3c1030f46 0x196e11b81b31722 0x1f9c5da81b31135 0x157c23e865b08fa))) (q (q (w 0xfaa32dc023039e 0x169c3d541f583ea 0xf743ad808f042e 0x8e400681d70aca) (w 0x1f9c118865b03ea 0x2eda1f5c7eb0046 0x8c32d83eb03ea 0x159453887e683eb)) (q (w 0x6c425a43eb8abe 0x2bac0a780dd030a 0x7cc098892d05d6 0x1ac039806500de) (w 0xfac3f387991572 0x7d416985650abe 0x37623e80231606 0x4ac092894d0de5)))) (q (q (q (w 0xb4c07a81e101ba 0x376118855f03ea 0x7d41698bb707d5 0x6c610080dd81ba) (w 0x1e643ad8ab90f55 0x8c42b283dd0fce 0x7d416980f50046 0x6c45db87eb001a)) (q (w 0x18ac2768a068363 0x1b40348b6f08ba 0x80411c8565109a 0x3740d8812b024a) (w 0x8c40fa82d301ea 0x3741008bb70abe 0x1e6416e888281bb 0x157c00683dd0fce))) (q (q (w 0x1f9a0d8c7eb08fa 0xb245c2875b0f56 0x8c406e800d07ba 0x2e1441987eb0aca) (w 0x1eea0fac0dd0592 0x1bc20c841f0822 0x1fa45db89fb00e6 0x20340fa855f0fda)) (q (w 0xfae156814e85d7 0x2eda175c2eb0fd5 0x7d417585a78402 0xfc2478b1283eb) (w 0x2c040aa879917d2 0x8c06e81f50362 0xfc4b58bd88363 0x24c5db821505fa))))) (q (q (q (q (w 0x7d40d88b0102aa 0x1b420d8c02301ba 0x40c07e8947055a 0x3741648b850de6) (w 0x1f240118b030362 0x2fb401140dd8aca 0x1eaa06ec0dd0363 0x1e945bc81f59066)) (q (w 0x2134167875b0fce 0x157c06e82310aca 0x1e640c2859a855b 0x8c53d82ad0fce) (w 0xab606e82cd04aa 0x1d6c3cc804103e9 0x2c9c23d8185037e 0xb342af820104b6))) (q (q (w 0x8c406e8565109a 0xfc3cc41f58046 0x11ec0c281bf03ea 0xab41008b2704b6) (w 0x37416680230abe 0x1a3408c8a6083eb 0x6145ec42318d5e 0x2064118803f037e)) (q (w 0x8c2af87e70f32 0x9641668255047e 0x2a7a118c56501ba 0x96e1ca8a090402) (w 0x7d62b281f50462 0x8c60df81a500a9 0x20aa0fac1f50fd5 0x35427c866716de)))) (q (q (q (w 0x1b403480611612 0x96c418823d109a 0x8fc2b2855f0402 0x11fc0d282c3059e) (w 0x56c0de8ba9030a 0x8c0fa8a6d059a 0x6143f880dd04b2 0x56c53681bd1752)) (q (w 0x964166802303ea 0x15943e481a581ba 0x6f40c287ca83eb 0x6945eb81f502b6) (w 0x37412a82cd04b2 0x1b8a06ec5650046 0x19fa0d2c6510cae 0x46c34f41f58232))) (q (q (w 0x47c50b42558e96 0x96e039823c84b3 0x4ca156c4210c15 0x106450e42cd8076) (w 0xb3e20b841306f2 0x32175c1f50d41 0xbf61ea83dd079e 0x9f22cdc6370dc5)) (q (w 0x291231bc18903fa 0x18ac31185eb103e 0x135c26988208cb7 0x16c432dc65b08c2) (w 0x114406e88190ee6 0x45408486b88f47 0x424379459b8b36 0x2de436847a58ee6)))))) (q (q (q (q (q (w 0x1e8c07a8773022a 0x2dc2cd47ab81ba 0x3743d581a4901b 0x13aa3d1c7eb0f46) (w 0x3ca09cc1390276 0x2a8209dc0ed059a 0x1cc50f42cd89f6 0x204e14782cc8f57)) (q (w 0x13da410c83b04d5 0x19ca41dc06f00e2 0x9a242ec11d0236 0x17a42ec82bb14be) (w 0x226e09180f09107 0x2a3a491c1010d49 0x24b60e081c302ea 0x193e244814b0c9d))) (q (q (w 0x251e4bc8b4f12ed 0x18f24a6c3411599 0xe4c4b4463d920e 0x281e49a84e4920f) (w 0x263250bc09f12dd 0xc944c64a1d8646 0xd3e1a78aba943f 0x19ca420c8411781)) (q (w 0xf8c3524a458222 0x43408b867494bf 0x29b60488ada94c3 0x1962522ca450d2d) (w 0x13ec49b4a71872e 0x29fc3fd4a7b852a 0x29fe0a88a968ff7 0x1cc2522ca611489)))) (q (q (q (w 0x3ec33a45438a86 0x2ac2024a9f820a 0x2aee40886151543 0x20cc3558bd50dd9) (w 0x1f2c08487749067 0x1bac084876a95b7 0x2b6e56d86f49607 0x2c4e37581030d51)) (q (w 0x1b0c35080f70dc5 0x2d560808696969f 0x2522537ca6f0ed5 0x94c3524949849a) (w 0x2f8c040880a96af 0x1aac08b868896b7 0x2c0c3da485d90ba 0x2d7e08086729607))) (q (q (w 0xe025b3c1cd0d19 0x2dd62cf83818baa 0x26725aac0fb16a9 0x2dde24481470916) (w 0x1db436680fb0dd9 0x20e41e7459b8b36 0x1db45f086ec9073 0x38a5c5c1a5170b)) (q (w 0xbac3b648cd919a 0x242c01142eb90ba 0x1a6408686b8971b 0x2d3e5a78b8f96aa) (w 0x2e763638a770dcd 0x9ec13c81f9151d 0x95612a875483f3 0xaea289c1570a25))))) (q (q (q (q (w 0x40c34f4a8f89de 0x1ae408886769747 0x211c3cf4111953e 0x2bf44aa8638908f) (w 0x110c5d38ac0953f 0x9a44aa822695fb 0x2e9e049823c92ab 0x8f411f81e11275)) (q (w 0x1aca49dc15b14ae 0x13b40714ba98106 0x2f560df8022976f 0xd3e2ee834f0dbd) (w 0x17765798511029d 0x1b9a468c8d1078d 0x2f863c78735162e 0x10125f1c8af0c59))) (q (q (w 0x2e725f3c59f1202 0x1e3c3d0879106fe 0x2fbe19188ba973b 0x1efa5fbcac91499) (w 0x8fc0d84bf9883e 0x61423f4bfb8576 0x30060e881bd1656 0x284539880901c9)) (q (w 0x301659c87ae94e7 0x1fd4603c3e90d65 0x302e0e686909813 0x112a606c0a101c9) (w 0xea449f4c0f82ea 0x24fe1c989d88753 0x1a440348af70f39 0x1aca608c6b30232)))) (q (q (q (w 0x304660886d5021e 0x304437b81030d65 0x1b5405880ec9823 0x1acc081810f0dee) (w 0x17a608c0f51822 0x15943e6405f81a6 0x1efa608cc111827 0x2e1c0114c158156)) (q (w 0x1bdc08b869101ea 0x30443bb86b30202 0x305e0c4896c9823 0x1f3260cc55f0eed) (w 0x15e418e4c1b8aba 0xc444d94c1d8b42 0x26643bc4c1f862e 0x1daa4ccc3e307be))) (q (q (w 0x7f41d94c218b8e 0x308e498835e8767 0x3096061806d0659 0x1002613c18910dd) (w 0x127a614c6091202 0x28426e4c2b82b6 0x30be0f484dc985b 0x1022618c8cb0789)) (q (w 0x18542044c3386fe 0x30d60e180228c2b 0x30de35080850e61 0x23da2a1c5390a85) (w 0x167401148f783d2 0x2ac30a88289873 0x30f61bf84049877 0x1cec355891b16b5))))))) (q (q (q (q (q (q (w 0x21743b64c3f8eda 0x4045ad4c418226 0x2a3e0c48a8e96b7 0x1d9a621c1cd0579) (w 0x180c0c045ef8bde 0x9419a81818642 0x9a45508409032a 0x19242bf861904da)) (q (w 0x9605584eb0c96 0x6563cd84790f31 0x1492190c4270451 0x2a3c0114525830a) (w 0x35e22380d68c07 0x2bba40dc81b01c9 0xa6c56b4aef80e2 0x201c072429b8306))) (q (q (w 0x311e0b081bc988b 0xd6c1ae832312a5 0xbd44d9485f90be 0xd9c22f495385da) (w 0x312e21084069893 0x53a4acc9591629 0x2a0a626c2a50542 0x22c5878bc10a46)) (q (w 0x1914467861b0ba2 0x1b7a30bc37f0c2e 0xf6c2fb4c4f81ce 0x1ac38c4c5187ae) (w 0x118447185c698a7 0x29462548e387be 0xd7418889849897 0x158c06e431186b6)))) (q (q (q (w 0x202e40582ba81bb 0x56c036847b1371 0x30a24c2c1891586 0x1b4a614c5ed06fe) (w 0x1baa62ac7f3084e 0x17b62f683c50a4e 0x315e3b082490e95 0x294a253c4a70ed5)) (q (w 0x31663a286f71822 0x1a4a62dc6510ed9 0xf0a339c673049a 0x207c467852b09c6) (w 0x20426e8ae70b42 0x22c45724ae787c6 0x317e4658bc098bb 0xf8c0428c61878a))) (q (q (w 0x2f044628ace98c7 0x1d7c04288e298cb 0x319e3a987550d3e 0x1eba18bc31706ed) (w 0x1fc0198c69911e 0x1fc0458c6898d7 0xee43594c698fba 0x1bdc44386b28773)) (q (w 0x31be194880498db 0x2ca62cc04118b1 0x11f41a640b38552 0x6240ea803f1212) (w 0x15140794c71982e 0x31d60e284c298e7 0x294a63bc4191055 0x1aba63cc08b11a2))))) (q (q (q (q (w 0x1bcc63dc7c90206 0x316e0808c5a98fb 0x31fe15e88a709f9 0x1ddc610cc210ed1) (w 0x320e2de86ec9903 0x12d2642c50b0f25 0x24e40a74c878312 0x2141e24c8982de)) (q (w 0x3c2646c3df1917 0x323e020889900d2 0xd72290c5210ec5 0x273a19ec35f067a) (w 0x49427f4c5d98ba 0x2a8427184fc9923 0x2404472826909fb 0x20a4055859f0baa))) (q (q (w 0x24c1e94c93883e 0x8f264ac2f9072a 0x7fc5848be91912 0x1c457689a50346) (w 0x68c2a24bf397e6 0x56c0114c978766 0x248e49186e69933 0x230a64dcc990f31)) (q (w 0x13e43c7810107c6 0x23c5f980930dce 0x9fc06e87670f2e 0x974352879f0a8a) (w 0x8641d981a31792 0x268c561823f0a8a 0x2eb4477478f9936 0x7fc4d281a31912)))) (q (q (q (w 0x27a20d1c21902de 0x8660ff84f30aa2 0x230e10e853504c1 0x8e40b7848917e6) (w 0x2bb2477c1ff047a 0x8e447782191076 0x1b44dc421983fe 0x19463288bea91df)) (q (w 0x23bc1d989850b7d 0xdc402145bf8432 0x11e42588169141e 0x264c3504043831a) (w 0x207c2f082bb0ef2 0x85a0c6c5a1100e 0x6b407a818d01ce 0x10c496803f0066))) (q (q (w 0x146c2b382e305ce 0x8fc11985350bbe 0x8842a884bf0b7e 0x23c0308c9709f2) (w 0x345f983b300d2 0x9fc47784890126 0x1e3c10c807f0a8a 0x2bb2021c1ff01ba)) (q (w 0x7fc11c823d0346 0x68e6218690831b 0x1ac20d6c3dd08b9 0x12344f941ff8202) (w 0x183c27680e88433 0x1b8c07c867e81d3 0x96207cc1110d86 0x4b406b41118162)))))) (q (q (q (q (q (w 0x8ce1a5894c81af 0x29ca11ec1371589 0x934631425981f6 0xcbe020832e8697) (w 0x8c21d9c3bd0bd9 0x14743d142318286 0x8c60e882308b7f 0x1ada2f6c18915c1)) (q (w 0x158c3f8478f849a 0x25362b287ca91df 0x20aa4c2c6270045 0xa8c5d6482b87ba) (w 0x258436f4993854e 0x268e2ae87c692c3 0xc7243ec8c510f9 0x71412149e989aa))) (q (q (w 0x20142d6835a8487 0x27ce05286cc8b5b 0x15aa507c37f0c59 0x15ae37586f906fe) (w 0x29ce3338abd0d55 0x178a334c6690809 0x2af61438ad50702 0x21c61438b7510e1)) (q (w 0x2d3a561c0810d49 0x1ce2562c0f501b2 0x1d82570c6a90102 0x2812576c69f04a6) (w 0x5e448442a98552 0x14c40114b7587f2 0x1bec38f86e297d7 0x1d3a5f9c6eb0dc2)))) (q (q (q (w 0x310e37387910156 0x6922bec57d0bb1 0x158c5c241a58ac6 0x61462341a5834a) (w 0x286e0b68a1a970b 0x1cba631c9610df1 0xedc28d4c5798ae 0x32261248ace876f)) (q (w 0x325e37181cd0ced 0xa543b14bf397e6 0x1e42487c90f0d82 0xa1c38e47378e6e) (w 0x12cc10c84ba8e3b 0x326e4b887748433 0x326a410c82108bd 0x10457c4c9b817e))) (q (q (w 0x22bc1364c9b9936 0x32761bf81e90812 0x232e11788cb078d 0xd7418f82ef1851) (w 0x78446f4c2986b6 0xa1c0f487f6993f 0x1fda650c26b04da 0x1a42084baf975e)) (q (w 0x15ba651c391079e 0x59c2a582c1033a 0x8f20cec2bd0576 0x9a413380210326) (w 0x1a6412986f88583 0x66e183819a994b 0xc1e0e881d51641 0x1bb45c5829d0ccd))))) (q (q (q (q (w 0x179c0ab86f29643 0x70401f86e68bcf 0xa8418385e7194f 0xc1e5908565169e) (w 0xc1c37a80b70e41 0x2d3c3338b82860f 0x7a454f4307860e 0x2a7e1bf83d88bcf)) (q (w 0x1b024dbc809136d 0x1112590c0a3179e 0x1d4a222c4490d9e 0x38a590cbcb1642) (w 0x91c3b54b8397ce 0x170439c4bcb8d52 0x1afc06e86c28b83 0x1d9a5f3c24d04a6))) (q (q (w 0x66c22e49239246 0x187c15e82bb08be 0x167c40385970bc2 0x240c316419b850a) (w 0x1a5a316c37f0b8e 0x11e441d4be797ce 0x282c14b8bdc9953 0x4543504297870e)) (q (w 0x1b321c3c6970d56 0x13743764bdd821a 0x10646244cab8e76 0x270460f82ec995b) (w 0xcc281874a9383 0x221c408822d0a07 0x14b2657c4ed0ba2 0x197c658c46109a6)))) (q (q (q (w 0x1cc42a18caf0c56 0xfa401186a10ef2 0x2042288c5b0ef2 0x140a657c6a10e62) (w 0x1744443822d1782 0x1d9a281c08109da 0x18ac22e84191406 0xfa4657876b0a06)) (q (w 0x316c2a187310ef2 0xea2281c6a108a2 0x140c0114caf8616 0x32ce47a87668a07) (w 0x1c6265ac435169d 0x25c43b34cb78406 0x1dcc1cb8ca91973 0x171614c85c49977))) (q (q (w 0x2a82401c2991005 0x2a0a65ec37f0c2e 0x14dc31e4cbf89f6 0x2d841764cc18932) (w 0x2c44b3473d8e7a 0x2d86055840892cf 0x1edc3ed8ba50f4d 0x1f323d3c4870902)) (q (w 0x196a5d2c6f71396 0x14406a4cc384a6 0xc944d4405180a6 0x2b3c404881081ab) (w 0x1db44d6867e9353 0x1c4036818c998b 0x1bbc520418d9372 0x1b403489709373))))))))) (q (q (q (q (q (q (q (q (w 0x331e06e8b4e9483 0x30a2664cb550d71 0x249c17c86c9136a 0xfc198835d0d96) (w 0x8c36386d30da2 0x14ec5044c298d9a 0x2c7c01145a78b4e 0xaec13f890f1413)) (q (w 0x8c0ad86d09997 0x8ea11bc237199b 0x8de11b806b199a 0x99a11dc11b070d) (w 0x223456643878ba6 0x18fc1fe8ccd8832 0x227c2f188e5050e 0x158c3618ad50bd2))) (q (q (w 0x156c2b086cd0db2 0x2af44b786d4999f 0x174c66786cb1642 0x15843668ad50bc2) (w 0xa1c13182370d7e 0x158c361855b0db2 0x13444cf4abd81c2 0x117a4cfc96f0ba6)) (q (w 0x1b541c0862109ae 0x1b2c4938b21133e 0x8dc35f85610d9a 0x156c36c828704c6) (w 0x267e07085630d86 0x8dc35f8b5b0d2d 0x1b0c2ad86d9050e 0x223420b4b218ac6)))) (q (q (q (w 0xff41cb8b21013e 0xfc127499f933e 0x156c36c82870d8e 0x1b540f485630d86) (w 0x1a5a127c2370d7e 0x1afc4cf824f0102 0x19d401181c5046e 0x2af42b186c3039a)) (q (w 0x250e04f8942849f 0x178446085d304d6 0x5fc34b82470576 0xec0e081bf02a2) (w 0x7140e680230cea 0x1b6414382370d7e 0x1ae42b186c30ab6 0x250c226499f849e))) (q (q (w 0x7040df815102fe 0x178446082370d7e 0x1b0c2ad86d915aa 0x11e431749438ac6) (w 0x30a436986d10daa 0x7440ea805312ea 0x21ac34b82471286 0x1b0c2ad85610076)) (q (w 0x18be11b86bf0ac6 0xa246248ccd0d95 0x1b34011862f0cea 0x2b542f4889f0ac2) (w 0x158c361855b0db2 0x8ec12786b9133e 0x158c36185610d9a 0xaec5b78aa2849f))))) (q (q (q (q (w 0x9fc4da806d0c5f 0x156c5fe8a7901da 0x1b34361823b017a 0x18ba4a1c5610ac6) (w 0x15162a2806d04fe 0x1514317c13b0045 0x8ec05e855b136a 0x1afc34b82470d9a)) (q (w 0x158c2b086c3046e 0x1514048862e8a8b 0x1b042b08563017a 0x1c840114545849e) (w 0xaf413f86d30c5f 0x19d40e6862b0bd6 0x26d233ac5630d86 0x118420c8b43120e))) (q (q (w 0x156c4bf867508be 0x158c2b0859b0d9a 0x8c38c86d28ceb 0xfc2928a2a933f) (w 0x8c36386d30e42 0x19d42b1855b133e 0x19d612786c10a8a 0x267e38c8a2b0e41)) (q (w 0x125c5c84a2b8da6 0x21bc298835d0b3a 0xd844bf86c7007e 0x6242b086cd0ab6) (w 0x1b444ec800c8a63 0x1afc557808b0d8e 0x2a8c29886d29547 0x8dc2b086cd0046)))) (q (q (q (w 0x30c0348071124e 0x1ae42cd8675013e 0x158c2ad85610a8a 0x1b3211bc24f0d82) (w 0x158c36185610476 0xec0998942849f 0x1b3c4ba816f125a 0x8dc11f85630ac2)) (q (w 0x15160c486d28a63 0x1b4a33ac2371662 0x2b5a496cb1f1252 0x24b415985458a8a) (w 0x8c2b1855b0cea 0x239444f863e8ceb 0xaec496c5e30bd2 0x8fc36c85610d9a))) (q (q (w 0x158c361890f046e 0x1b3411d855b0cea 0x19d62b186c30ac2 0x2d0a4a1c23b0d85) (w 0x1b3433a8419159a 0x276a33ac55b0ac2 0x30c36589271422 0x156c36c85610d9a)) (q (w 0x1b52508c675063e 0x1bc03884f51852 0x8dc29a855b0ac2 0x1b34508836112fe) (w 0xcc62245358ac2 0x28ac6658b410bc2 0x8fc2b186c30ab6 0x8c35c82370a6a)))))) (q (q (q (q (q (w 0x22ac4ed888c8a6b 0x1b642b086cd0bc2 0x25fe33a831f0ab6 0x25fc66585310045) (w 0x8fc2b186c30ab6 0x24e2298c535046e 0x8dc29a8531017a 0x14d647a86c68a63)) (q (w 0x156c25f806b0046 0x93c298809f1272 0x12fa4bfc563046e 0x27c49c855b03fa) (w 0x158c11b824f0a62 0x203c5fa800c9423 0x14ec11f85e11182 0x24e42ad84bf03c2))) (q (q (w 0x8dc1278531013e 0x1afc4bf86b90ac6 0x9fc2a245319422 0x93c29882bb0046) (w 0x8dc11f85630d86 0x223420f863e849f 0x178c2f488e5113e 0x1b642b086cd0576)) (q (w 0x243c33a8237047e 0x93c2ad85630d86 0x1b0c2b086cd0476 0x5144c542378ac6) (w 0xbbc0198c788477 0xe5c0fd84f6849f 0x10442a7891c8a63 0x20ec1cb838b09e2)))) (q (q (q (w 0x8fc3d584848a77 0x1afc1ec86968a8b 0x8dc36b80dd0a9f 0x13e41ca86c906f2) (w 0x166a33ac07309e6 0x15123d5c0f501da 0x3b46644545846e 0x153a446c6c301ea)) (q (w 0xde436b855d0776 0x8dc1ca86c900da 0xeee03984f309f2 0x1eac2a7c3dd0cb5) (w 0x20ec36b83bb0d9a 0x8dc1ca86c900da 0xeee33a86c30a8a 0xeec27880270d8d))) (q (q (w 0x223424284dc8a8b 0x19d635f82370d86 0x704314815712e9 0xd5c33a8b93037e) (w 0x214406d86b9179e 0x1b1c35e86d111ea 0x78441d86cf0da6 0x80c360820100d6)) (q (w 0xb9c171853b0d96 0x151428d82970d92 0x13dc0fd84f1046e 0xf8c34b43bb8776) (w 0x5f45c044f78d92 0x11e436945458936 0xbe43cd43bb8776 0xafc4f48a528ceb))))) (q (q (q (q (w 0x1b262f584ed0ba2 0x249a1ddc3bb0da1 0x1b1a3d5c419159a 0xe9a428c6d1149a) (w 0x2b5c2f185e504fe 0x13da1d3c189151e 0xf5411b86d710a2 0xae426c854689ef)) (q (w 0x14d6047853489b3 0x14d403788df0da1 0x243c4ff4535811e 0x14d435e48518db2) (w 0x196c4a186cc8a6b 0x121427b86d70d9a 0x223636182370a6a 0x3d44ff83a7121d))) (q (q (w 0x1b1c369804110d6 0x22342ae86d908ee 0x1b5429a84850d7a 0x13dc11b86d70776) (w 0x157442844858d86 0xeec36a865b0d9a 0x14d627b82370dae 0x1b6423b83a70da5)) (q (w 0xeec32d86cd0aba 0x14d427b82370dae 0x8dc36b8be70d86 0xe9e2428b4f0d7a) (w 0x1b4c49383290f55 0x159436689fb0d8e 0x1b6427b82370dae 0xe9c1dd86d50abe)))) (q (q (q (w 0x28dc1b68952874f 0xb7423984e506f2 0x28ec25a424b8496 0x11de48184048777) (w 0x121626884d71129 0x1dd227bc53313a9 0xbb2299c68f039a 0x20435a4535867a)) (q (w 0x1af604088108d1f 0x14d617c8ab30a69 0x21621f5c2ab07d5 0x13c627884f50922) (w 0x1002428c12316f1 0x4845a348598c32 0x22561f488ee911b 0x4bc0968c0b0eed))) (q (q (w 0x2ef45128ad6825f 0x24765ff847d0312 0xcc46f8c690e89 0x201c07180e500fe) (w 0x1ddc15e85e10f3a 0x254e1ee8b149287 0x1e724bac5610f99 0x1c824bfc729191e)) (q (w 0x1bbc32d498b817a 0x24943fa8539149a 0x26ec3ce855b02b6 0x1f340ef8b3f0fd2) (w 0x30444898123023e 0x70c0df82b512fe 0x1ca44c5872912da 0xfa432d46ef84fe))))))) (q (q (q (q (q (q (w 0x1f342ad87f504a6 0x249660889130246 0x62439080eb0ddd 0x1acc13f8729124a) (w 0x1292075cc1912fe 0x6c108800304ca 0x176c071809d0456 0x1e24040824d110e)) (q (w 0x330c3bb426587d2 0x207c132874501ba 0x188c27685930ba2 0x1acc1f484610c56) (w 0x9962ad87f51822 0x195446a8ba90789 0x1ebc1cd83dd106e 0xbbc17a82f905da))) (q (q (w 0x1a4401f850d06ba 0xd9c1b2836309a6 0x1f743c4826506c2 0x156c3fa879d0a82) (w 0x306c132c7290fd2 0x1fda075c0eb0dee 0x1ac146439b97f2 0x8b2146c7290fde)) (q (w 0x22c460646ef849a 0x16941dc492595ca 0x6fc0bf826b0bb2 0x1fdc14780a10e52) (w 0xee637b86d50ebe 0x16bc15d81f31045 0x1d1406e81550eee 0x17844e7807f0772)))) (q (q (q (w 0x17642e981850b4a 0x7040bf826b0fde 0xa3c07a8729037e 0x1fdc36a86f70142) (w 0x7844a143b98ebe 0xaf42f085d304d2 0x2841478729056a 0x88c1b64823838a)) (q (w 0x10b442783310f9a 0x78403b8419175e 0x31a44e78c5d0b3e 0xb143a287ef0f3a) (w 0x1ddc06e8b930596 0x1f741dc87e91046 0x2843fb80f50e52 0x1de3af86d50dee))) (q (q (w 0x88e20c8a03175d 0x8f402780130d65 0x65c00c84cf09a2 0x1fbc11180cd0a96) (w 0x1b543fb80f50fb6 0x23942cb803f0d22 0x175413585a30b0a 0x303414780a10b3e)) (q (w 0x3743a281e30e52 0x1fdc36a8033124a 0x4e37b879d01ea 0xaf43ce803f1815) (w 0x201c2f080130eee 0x1bdc03b8033181a 0x1b5414780f50e52 0x1dda009c7f70ebe))))) (q (q (q (q (w 0x13e15e845f1736 0x186c45585eb0c3e 0x2945278407099e 0xc7c19887bf175e) (w 0x10414780f506b6 0x1b543f781c50e52 0x2ccc3df40778fee 0x78e3ee809f014a)) (q (w 0x65c00c80290301 0x2404066826b080e 0x13a00cc5970baa 0xa607a85e30c42) (w 0x643df80bf1665 0x78c07a87dd0052 0x13e39480410fde 0x10645d78af9109d))) (q (q (w 0xd840298691009e 0xa3c0e287ef00ee 0x1ca402087f70daa 0x1de0f187ee809f) (w 0x1ddc34881cd089a 0x10407a8129024e 0x2bec01440cd8e52 0x12142e985d50cca)) (q (w 0x10b403b80f504d6 0x6fc0bf80cd0f9a 0xa3c3948041009e 0x4c3fb875f0daa) (w 0xa61f18c8a8027 0x1bda009c0130f39 0x1ca4019804101ca 0x2fec2b08542809f)))) (q (q (q (w 0x17843bb82bb0fd2 0x1ddc143826b0ba6 0x280c3df40778aca 0x38a066c419083e) (w 0x1bda0c0c04f18d2 0x18ac2768181005e 0x3743a280cd08be 0xa3c2168820832f)) (q (w 0x1fbc3f481970daa 0x75c58c85af06ce 0x1f3439481cf03a6 0x65e15a879d00ee) (w 0x174c44f86650c7d 0xb4a111c26b0bb2 0x4ac01f805d02f6 0x1ca41b083670d22))) (q (q (w 0x1bdc090886a80bb 0x18ac276804f0302 0xa3c36a805d08be 0x1dc3e6822304fe) (w 0x1e740cb80dd0e8a 0x2e423787ee80bb 0x10b420f86d50f7e 0x1f3402e812b8832)) (q (w 0x1763f4879d00ee 0x1134143812b0909 0x1f343ce805d0eee 0x156c604405d80ee) (w 0x5ee5d48ba48257 0x1743fb80eb12a1 0x157c0e287ef0eee 0x2c620cbc05d0fee)))))) (q (q (q (q (q (w 0x1d7a111c72906ce 0x1ca40bf818900ee 0x5ee070817a80ef 0x1fda15ac21311bd) (w 0x2b3c3af42c58256 0x9246088729151e 0x1e745c486908597 0xee61b0872906ce)) (q (w 0x2e7a226c15b15b9 0xa7e394891d053e 0x11be394803318b1 0x12ea2c2c2490b99) (w 0xaf22cbc8bf1376 0x187c22f82231226 0x108430d88ab0bd6 0xc7c19487bf1896))) (q (q (w 0x1ca402081c30b2e 0x31413181c51822 0x276a111c7ef0f3a 0x196a131cad50c26) (w 0x24342ad87f50a72 0x98c3fb87e90256 0x98e39480411822 0x1ddc0eb802f1725)) (q (w 0xc7c19487bf04c6 0x1f7402081c30b2e 0x1b543f781c50e52 0x30440cb817f0446) (w 0x2f447a402f8f3a 0x65e394828d0f3a 0x88e2f4889f1359 0x1a443bb8247057e)))) (q (q (q (w 0x78c36a8af70242 0x304439480411132 0x1d7c017809f038a 0x2ce43ce87ef032e) (w 0x2443a286b30f5e 0x1e72131c451011e 0x27c394826311ea 0xbe0cb875f005e)) (q (w 0x227c04e804b08c1 0x8b459c85cf0b22 0x24446382470f5e 0x304403f808f0e8a) (w 0x7040a886b308a2 0x1ddc394802f0082 0x226457b81210d22 0x12e39480b111ea))) (q (q (w 0x93444f881f1961 0x9ac3fa85d90bae 0x4ac075855b0e8a 0x1743f487f702b6) (w 0x1d7c02586d503c6 0x5fc3598c110312 0x1ca402081c10c4e 0xbe3ce87ef005e)) (q (w 0x31b2025c6c90c1d 0x602075c745005e 0x30443ee8b33182a 0xcc4ad875f0f3a) (w 0xbc37b872901d6 0x1fda075c7450fde 0x174135812b84ca 0x2ccc3df80ab032f))))) (q (q (q (q (w 0x256c0bf875f0f3a 0x1ca43ee8033037e 0x1fbc01786f71822 0x4aa0f1c59f0baa) (w 0x31a40bf825100ba 0x1bdc6088729037e 0xa24162405d805e 0x17401f8691135a)) (q (w 0x1bdc60887290156 0x32b4348405d805e 0x2ccc194803f0826 0x4ae60887290fba) (w 0x9fc01f81a30eed 0x1d7c5cf895b053e 0x1ca409587bf00ba 0x17843a287ef1822))) (q (q (w 0x3ac0f188070c3e 0x27643d7405d8f3a 0x246403f8ba904b6 0x1e7401f8691039a) (w 0x1ddc0e0823f0066 0x17406e815b17da 0xbc37b8c110e52 0x156c1cd405d8fd2)) (q (w 0x301c20c87f5109e 0x3ae60889ad1892 0x256c0bf81970ebd 0x3ac348803f037e) (w 0x187c2cf85d500e2 0x237c3a28181100e 0x3044394806900de 0x1bdc3f4805d013e)))) (q (q (q (w 0x1763ce87ef005e 0x27345d2817b18d5 0x1bdc2288c110fba 0x3ae3f4879d005e) (w 0xbe43d78ba911a5 0x304407583b905de 0x1fa43ce802f0dee 0x19bc5d48bb681d7)) (q (w 0x114c52683a30f5e 0x1e24267836306ca 0xbc37b8c110fb6 0x1fd42ad87f707aa) (w 0x1fa43ce80eb180e 0x30440668aae8257 0x156c3fb802f0dee 0x1e740758c070fea))) (q (q (w 0xf4460240cd8256 0x3ac1ea80cd00fe 0x336228879d0fd2 0x2ac3df8329073d) (w 0x1ca40d487210ebe 0x27c02e802f0dee 0x14dc30340eb819a 0xf4417c81b7093a)) (q (w 0x1fa45d487af111e 0xbc37b87290fba 0x224a095c07f00ba 0x74c60b87770066) (w 0x9f413f82150b5e 0x304439481890e42 0x1740e2802f0dee 0x4ac07580cd013e)))))))) (q (q (q (q (q (q (q (w 0x10fc26584b88257 0x2ccc20981b5087a 0x2ac36a87bf0652 0x3ac095875f0142) (w 0xbc37b87290fba 0x1e74066809f00ba 0xf145838460805f 0x168440388cf0c3e)) (q (w 0xbe01787ee80bb 0x3360bc816d0939 0x2634075c3691549 0x1f743ce82f9149a) (w 0x1fbc3d7802f0f9a 0x5b60178c1a8257 0x304a0bdc02f12e9 0x201c2204181805e))) (q (q (w 0x1acc37b85e10156 0x4b40918ad50d22 0x1f346088013025e 0x4e3fb875f005e) (w 0x26ec04f80770385 0x1ca43ee89571666 0x4b601787cd1822 0x56c20b8a4104b5)) (q (w 0x4b4027846f013e 0x73456a85e1100e 0xca451882dd0d22 0x4ac394802f0f9a) (w 0x1ddc3ce87f70ebe 0x1bda096cc110302 0x1ca404f80ab1132 0x201c02781c2825f)))) (q (q (q (w 0x30440ad8bfb0bc2 0x189407841978e52 0x218402786f70386 0x9242f088071182) (w 0x1dc0cb87450596 0x4b43df8013025e 0x6043bb82870f3a 0xbc3e68c110fee)) (q (w 0x1fd43af812b0e52 0xbc3e6855d02f6 0x13e237879c8027 0x77c18e887b0ded) (w 0x167460b896b02a2 0x201c460804f12b6 0x1fd416582490bc2 0xbc3e687450ac2))) (q (q (w 0x1ddc3fb828d0256 0x4c394816d123a 0x13e0d48bc2805f 0xbc0ad8bb314ad) (w 0x5b45ff8189051a 0x4c5cf87290026 0x10459540138e52 0x1fa400987ee805f)) (q (w 0x2ee402782768027 0x30ea027c15b037a 0x2904009876b06fe 0x19fc02288fb01fe) (w 0xe7c0e881ab063e 0x3a203bc6e30066 0x3a63b58c810156 0x1de427a83e31972))))) (q (q (q (q (w 0x1dc5928257043a 0x24c37187690d42 0xcc034808f00da 0x56c48681bd166a) (w 0x2ee406e833b0e96 0x2caa03bc8df00fe 0x56c5d38971027e 0x237c03b806900da)) (q (w 0x3744cc87688257 0x4b448280e8825b 0x1fc19d874b0256 0x1b8c036815b174e) (w 0x37446f86a1011e 0x2b14408412d8066 0x183c53284ed0832 0x1b8c3b58c810156))) (q (q (w 0x4c3b486a107c6 0x103c3bc89d50256 0x5d40a78257043a 0x1a4030812d0382) (w 0x6145d3808f00da 0x1d2c0ad877100ee 0x237c03f80dd0676 0x32d462d40779772)) (q (w 0xbbc3b583f5082a 0x70448581eb0066 0x5f459a84730962 0x2c0413083e71436) (w 0x7cc037807300d6 0x1dc0f0815b01ba 0x1da404180e10026 0x32ca095c51d01ba)))) (q (q (q (w 0x4ac371806b00de 0x3a2095c0dd00ee 0x1044b886e30106 0x2c9459d80330ece) (w 0x1bc0398b0104ba 0x1dc3a5815b03e6 0x4ac3bc833b0ed2 0x3743b4899901ba)) (q (w 0x4ae1bf802481d3 0x37438a80e90d41 0x4b6100807681d3 0x1ac12d89d90ecd) (w 0x56c03b812d01d2 0x3743ba80dd0e2a 0x3a646184f480ef 0x1aba096c0770ee5))) (q (q (w 0xdb435883251176 0xfb4356898d0d4a 0x4fe4ca822e825f 0x4bc3578a4d0d49) (w 0x5b60588af6825f 0x4a0bdcb870d35 0x10744754181965a 0xb442a41978836)) (q (w 0x195a0d1c36b067a 0x3d442e86ab02f6 0x6ae523801282f7 0x1a9401f832912f9) (w 0x6de34d86b10d5e 0x3d40db88ff1065 0x3c401e86a4836f 0x1aac07a86670122)))))) (q (q (q (q (q (w 0x7ae1c0801283c7 0x1f3a128c5c70d51 0x98e37c8693020e 0xdfc35483e30f81) (w 0x1172132c3c5078e 0x2e62146c9ad13ce 0x3214fc6ab010a 0x20409742c586fe)) (q (w 0x288c56b42cb979a 0x1fc219dc7f1177a 0x1b5a19dc33b0312 0xa8c0a7436595ea) (w 0x7143fc89291212 0x30cc15e8a77063e 0x2b5c009827f06fe 0x1de43f887e1120a))) (q (q (w 0x201c19d89010bc2 0x1ec43a38a150b3e 0xd943f587fd11be 0x30c37c86d70f82) (w 0x1a403780bd016e 0x150a19dc09f00e2 0x39c37c436b9446 0x8b21b6c0330082)) (q (w 0xaf42f088c106d6 0x6fc0e181c502a2 0x1d1c511877904fe 0x6f40a8813e86d7) (w 0xcec4498579038a 0x1041b686f90b42 0x9fc3a3836b0066 0x1fc209fca230ef2)))) (q (q (q (w 0x9ec09f833b0c6e 0x13bc449413f8676 0x1de408281c50066 0x1f8419d81bd04ea) (w 0xfc34980410df2 0x27643d8427592da 0x1d1c13e808b00e6 0x9d403f87eb14ae)) (q (w 0xcec02086f9166a 0x3fc35a427592da 0x8bc2e785a506da 0x1be413e81e10d1e) (w 0x54401f86930082 0x5543a3896d0676 0x22c3d8427584ea 0x311c1b289d9027e))) (q (q (w 0x23d40d482a50df2 0x1ac0398b950e8e 0x2b5c13e88ad03fa 0x1ad209fc2750676) (w 0xa9c5ca4275810a 0x1e7a19dc8ad04f6 0x4a1b2c189027e 0x2d2c009436b9562)) (q (w 0x28042a88aac86db 0x80c41d84f31416 0xe6e1b287f08703 0x1a821d1c7190045) (w 0x21fc37043b982f6 0x19da1f3c6e30df6 0x41434c441596be 0x9a208bc415022e))))) (q (q (q (q (w 0x2eb220ac0ab050e 0x145c4ea443d8542 0x90416044419526 0x4a160c16703d2) (w 0x214352446f91f6 0x13be27c8c76893b 0x4a1bac3750df1 0x7ec00943918722)) (q (w 0x1446288801283f7 0x4a28ac5150025 0x13d400944f389e6 0x11e623c801289eb) (w 0x4a28bc4df0a31 0x137c23f42038406 0x9e013801288ff 0xe621c7c38f0025))) (q (q (w 0xe5c009439989be 0xe561ca8012872f 0x4a100c2010025 0x137c23e451992f6) (w 0xe2e1c5801288fb 0x4a2cbc9dd0025 0x2a6400945a39526 0x173641680128b5f)) (q (w 0x4a303ca5d0025 0x2a5400946139416 0x189e57980128c4b 0x4a31fcab70025) (w 0x36c009465795a2 0x37e06f801281b7 0x155a348c4df15bd 0x2804009455789be)))) (q (q (q (w 0x180630080128d37 0x4a359cb270025 0x137c5d545838b06 0x1bde54d80128dab) (w 0x4a38acbe90025 0xc4c0094721935e 0x1ca651480128627 0x4a3a2cab50025)) (q (w 0x289c009475f9612 0x8a611480128ed3 0x4a391c7230025 0x72400941e583ca) (w 0x85e10b80128393 0x4a389c7130025 0x10a4009477793aa 0x1e2641d80128853))) (q (q (w 0x4a3ceca050025 0x214c00947af9072 0x7e60fc80128f63 0x4a3dfc7fb0025) (w 0x137c42347cd94da 0x1f7653880128fb7 0x4a3f4c9a50025 0x177400947ef97be)) (q (w 0x1fd626f8c008bbb 0x31c23fbcaef0025 0x241400947fb89be 0x208e26f8c669043) (w 0x4a416cb2f0025 0xc8400940438086 0x20e664a80128643 0x4a41dca8d0025))))))) (q (q (q (q (w 0x328c00942a98552 0x214e26f8ca0908f 0x4a438c8710025 0x200c00945c58b8a) (w 0x14c629880129007 0x4a43fcca90025 0x1cf400944f189e2 0x230e65d80128e7b)) (q (w 0x4a3d3c4df0f4d 0xa5c00948fb996e 0x169e2d38012852f 0x4a0c6c18d0025) (w 0x13dc009453b8a76 0x23fe5bd801289ef 0x4a1cec39d0025 0x137c14f40e981d2))) (q (q (w 0xe061c08012853f 0x4a0cac1950025 0x16d433f40138882 0x7d608d81f48883) (w 0x3b401e80b11881 0x223a01ec0f501e2 0x11f447d44df8082 0x22b414d8bad177a)) (q (w 0x2ffc2dac189017a 0x24160c480bd1556 0x1f9a485c2c90d35 0x23243cd4913920a) (w 0x2414485847f1226 0x242c44c879a9217 0x241605e8563120a 0x11945758555089d)))) (q (q (w 0x119648380d11312 0x1cdc21080b3074d 0x6f445e81c511e2 0xf3c24b846d07aa) (w 0xd343c8847d07a6 0x3cc482876708ca 0x9fc53c80f511ea 0x2f413e807315ae)) (w 0x4658122 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222849156487367541195838406662),(6,1753174),(7,12619041168280206852168),(9,623996741871657937073822146674),(11,2535548817783202240660741470543901),(12,8457992613195251348008216243159057),(15,14942200505962955137030),(17,174),(18,34760233285631685872205855),(19,139104664281202),(20,12618117929805699014681),(21,56825896815999337094086801),(23,69823804974932690222702735),(28,2435123348914091147270),(30,8265073695708532621345),(33,12550856818),(36,12215115830),(37,103668599058188042988945439),(38,14564114486),(39,69823841746828046554751146),(40,63173310847859545213141137),(42,6494010606653822582924),(46,710640149700285549333606301718),(47,547232368480420023590592848008),(49,990895282853224588),(59,15503646784),(60,58654213782778251633642296189116481565),(67,117570471175457090184601610),(70,1445724207648178236),(75,788217906391629969),(76,123615100291544634567647238),(87,188030850195478),(89,1139513521471742109),(93,1040432130981044275),(101,309514329630138465305336471574),(102,127006882013353),(106,8670987641972487307438),(107,8301958157414907936913),(109,9298217486069330952306),(110,1581239),(111,1121520564580032626),(116,7748497303803239137394),(117,1058469621383405766),(124,864778000343892001),(136,100615985537169),(137,85771571437601),(139,86871082803233),(149,34760233285634434651275295),(150,12886401088),(151,15101255704),(156,203417369329699),(157,67706930236360894685855894),(158,213857696276486),(159,9150517408498885935224),(160,117570471193471488694116358),(169,161630893957126),(172,8412701696994047139994),(175,29319808829438023770046493),(180,1035945575932575886),(182,113810125070481),(184,13758685321),(189,123149664657432),(192,1058472919313989746),(198,124257364795506),(199,1053944579802652841),(200,1121523315976298665),(202,15235399794),(203,117269494288334069109948482),(204,1121524415823536303),(205,390660774542806199975480254115423709274138),(206,64475265903537215234865257122017591328),(207,8412728729038447386839),(208,1026919682966642856),(209,7637875372410832822414),(210,136904231338017),(213,1017933926738837618),(214,12987052816778924843040),(216,15503655095),(219,1008926727482908696),(228,9187537021625127215218),(236,869295894763380881),(241,8265109704713401802776),(242,120960977428594),(243,932341340804661275),(245,1032479775902164654429017956383),(246,34458075451054643992690728),(247,1378164162030895155),(248,68915671624569631903293594),(250,864770299802165273),(252,68915708536074926610923634),(253,12148170866),(255,128647222796319),(256,12282388594),(257,12550824050),(261,1414215499172503594),(262,12214255646),(267,10604134430),(268,1058470170803470504),(273,1445708812605718545),(275,14020088512500852293692),(276,1032495794575179479632694444058),(280,788225053284245646),(281,15906595021),(283,16711385116),(285,105565264421008),(286,3689583026114675408906),(289,96218407903247),(293,61481906554174121685688113220847304819),(295,60149335686491133622616095),(296,103371200875429273299779606),(298,1008911882129981473),(300,19647221500728248306376718),(301,116010759012502),(305,9150593953747551846433),(306,103372308143959300899389462),(314,1116958684124471319),(324,12987070831177366765585),(326,106393515609144217955926048),(328,50478224155869445255217178),(329,61479310120983581664321861974965420066),(331,124259244089458),(333,106115422871725),(335,6937138747480824028780692069081143),(340,139100771557490),(342,284755528844466903997535723542),(346,8523229028602338467990),(352,6368961371981203987926392372650033),(354,117655462436947),(357,123698749366295),(358,309521584070576447957808676896),(359,542278793642921171429886263318),(366,1135036313882026191),(367,14794739153262386675778),(373,123158188392481),(376,179225227747334),(382,945838393240854617),(383,70730646931632093518160014),(387,6899870500373311791134),(391,8412701699742960402574),(392,8412710712440176369806),(393,1049459124130234482),(395,1008925627570028688),(397,12550840477),(398,11437373169657520111647),(400,1032495794575179479080858001434),(406,1053962723422486682),(407,70730646931632093517963423),(408,1058466322915647630),(412,11843327642267988451354),(413,76473708517952455319961720),(414,113813212414094),(415,8265136754352538648718),(417,3186787),(420,53199082463666751791022216),(421,36574249186331140179812377),(422,8670987648019868377263),(423,117659959279639),(424,128656753156112),(434,1117021912754937976),(437,102815746965618),(438,1035946125620854898),(441,1026944424327389329),(442,1116979575516766238),(448,136354609979506),(449,1522279351986061395),(450,68916704768358342830153928),(451,1860019635412680746),(453,1017933926604423282),(455,14295916658),(456,120410953375858),(458,14430134386),(459,14698569842),(460,981902380739747955),(461,136351992635512),(462,8671010163818981802098),(463,129206173704365),(465,129205167079578),(466,15200680102428179562528),(467,1277980),(468,2028471240184721324206693374050310),(471,8412701700842472407194),(472,9150404784419448447030),(473,846816880043695580120248672326),(475,1135043461982658740),(476,123158187483160),(477,1135036313881780394),(484,1053944579131490446),(488,1040450275608486038),(492,4464634531228745654297),(498,10552217703737335218207),(499,792357794553666578273781809182),(501,1026926830597505181),(505,136903627759817),(506,26599578080260235488075790),(507,123159866687693),(508,1044962122311000233),(509,1121523315976560841),(513,240188176272891670371462545434),(517,16926990841650492131713038),(519,103916131229862),(522,94905288935630121780789279),(532,124259512279154),(540,1026942225773822109),(541,1139536064883155144),(542,8375673092609590755485),(544,9150449851753615007760),(545,1026944424931295389),(546,1139534415615557660),(549,101167352111273),(550,1040434330542137494),(556,7708187196958688130282974519984208),(557,2332717292596215012942302222221337),(561,309521584070535900715809177632),(562,71032324844580508116705395),(564,1013423729169260689),(567,1062978720179241074),(570,2900067),(571,1544785255830536218),(572,129208120270962),(573,15705358563),(574,15436898419),(575,15705333875),(577,206716307021912),(578,4612122918172804653088),(590,113255536582679),(594,34456821090472030252384262),(595,4422040697331161645130067583959062),(597,136355079848104),(598,124807925784691),(603,8670987641972487217325),(607,76169411027718040785748122),(609,11812520078),(610,74961924229792541808378024),(611,136355079921832),(612,1058458625931321514),(613,138554371571884),(618,3288653839),(620,940931148534666672970196811832),(621,1414224295198343194),(622,26296202859679909463449626),(623,69823878766430177478303894),(624,1117019716348993711),(630,3547423),(631,74054860457265503704383520),(632,9003060573691461648498),(633,134155586650226),(634,134154512908402),(635,9187537021627946123378),(638,517286689366230118061172669833153459150879),(639,932333094467453073),(641,614089290961820418479057535007),(642,537320986753730234229943689230),(643,297140974714950986839901093940),(644,15975272211238770434062),(645,113259362132049),(646,1058459725644292241),(647,123153423212631),(648,136905640812658),(649,1121523314097250473),(650,139104664068210),(651,1135041810500321395),(652,986406529451376754),(653,1135043461982617780),(655,106394770402113085168689184),(656,41874454680166658051635680586850631702),(658,1058442131310518414),(659,8043744286519219970071),(663,2332717292596215017449750878502944),(664,124259512262770),(665,128655746531377),(666,8523364152535823220878),(668,136351656190009),(669,136354610241650),(670,75264229494205337832972438),(673,136352328237113),(674,1117019716349010086),(678,1117027413668823244),(679,4464548962834684772384),(683,134705007009907),(692,1751936541212622854),(693,7505105637502890508614596360028190),(694,1769950939722104838),(695,14315123789751604543522),(696,1823994135250550790),(697,1013412731167154318),(698,1842008533760032774),(699,824254950418817166),(700,3449143),(701,29319808829440772280672285),(702,1418687215110324256),(703,3547451),(704,37782916774058281973399612),(705,9298276030114096889970),(706,11474419785140407820320),(707,936862535235526815),(710,9335061411529963667552),(712,3514649),(713,3547417),(714,215509111463942),(715,1139526168338645106),(716,12618469225971206258775),(717,1008911880251736097),(718,1058448728514674830),(721,623996741871657937073956601970),(722,3514655),(723,136903627563122),(724,14499591230488700059682),(725,3187043),(726,8744783628215493673102),(727,1139534964968824946),(728,126451957899321),(729,106115086680118),(730,8670992137874325233823),(733,9298140877039728304144),(734,9298140884736309698590),(735,126456119107681),(736,8043618185727237677083),(737,3186995),(738,869297544567668850),(739,12618090910408166268950),(740,2892087),(742,1058473471284658290),(744,3547447),(745,3383611),(746,3416379),(749,13872496542762679066649),(750,9187505493678755217522),(751,136355885326525),(755,37783396492986988307603485),(757,3547457),(758,9298217483319410811034),(759,1117005970171936825),(760,12618009843415447429145),(761,74960116241692341310070841),(762,14942313105852063088706),(763,15052993570294320398402),(764,3579060201952221806617),(765,111829881506892948957519927),(767,213860112490506),(768,134153036587122),(769,11806974655895244832800),(771,101167351980146),(773,284755528881373903497283764246),(774,3514711),(776,1135035763588341853),(777,124259109585010),(778,1292583126337929242),(779,859166961513258265664530341919),(780,3514715),(782,122408203798455938494070850),(786,1062978720179503218),(787,16376414322),(788,614089292400864661346956189867),(790,284754017687192385712879280150),(791,129205234262170),(792,136354474958935),(795,1058448729051619482),(796,11585118278274758623261),(797,711654512695975969),(798,1117019716349272262),(799,120410080764018),(800,13688047119174080364604),(801,3416435),(802,3449203),(803,10551974491763392094230),(806,9150625516330419536014),(807,129207985717422),(808,123158187483167),(809,11806208973589243494429),(811,120960977182834),(812,120960977617055),(813,4464548963384440586272),(816,27506309415048039130251290),(817,1950094376806252576),(819,86871888371745),(820,27808651527870649867649038),(824,1040457423172321486),(825,1116971876250738704),(826,128658364358855),(828,4612122915974116933661),(834,136353267064921),(839,1116958681976791063),(840,1135041810500395123),(845,103366643630194),(851,9150566947541339070491),(857,9298276030114432434290),(862,86441553675610017862246425),(868,130869429999517199419834399),(874,76171477031524700146016371),(878,869298644481982494),(884,981883686357368922),(887,11437526291493953937430),(891,1139534962686836850),(894,1116994968679555130),(898,9298140900131283918875),(905,1058472919582482546),(906,134152768118898),(908,1058448728716075162),(909,1135024762163830873),(910,37782916774043986778521632),(911,309514329630138468605683433504),(912,986407080079573106),(913,1058472919582457970),(916,8412701704137785655410),(917,869290946491195534),(918,4612231017210728636504),(923,1135026966690013277),(926,8671010171516301705330),(930,1139534963089514610),(936,8265105217604838694970),(943,16375799922),(948,1121520564311597170),(955,1099007517198532722),(964,15167873138),(967,1134975283938926647),(974,103366643654770),(977,136354878382177),(978,1035933478015475745),(979,1666451723256750181),(981,1135030264956944477),(983,1017932277471658098),(984,990912328974811250),(985,9298167937122211668057),(991,571997215002210520882378014834),(998,118761685508210),(1005,1135043459364593779),(1006,120960977199218),(1012,842273747041992818),(1015,1121511768352768114),(1018,571992983282041853086264336499),(1019,1121499123700424818),(1021,71032435525044950306791539),(1022,127008023109787),(1023,15436210192),(1024,125359158403281),(1025,869297544567799922),(1026,113813011112078),(1027,3383583),(1028,2629919),(1029,19647258430245742634549270),(1030,7084391984306607366177),(1031,11437373169657520209951),(1032,10551947470165694996502),(1033,2535600816706162261670368614023197),(1034,1058470170803527855),(1035,1589806406348177440),(1036,136354878718041),(1037,19647110820264355939172366),(1038,1585320401054146577),(1039,3449209),(1040,1058472920119394418),(1041,4543799549294396355838402066047008),(1042,8264979067335235330075),(1043,26599578134303431016497166),(1044,10551947470165694996494),(1045,36574286124867380379582496),(1046,1058473471284396146),(1047,36574286124865180886564896),(1048,100616455323807),(1049,123155906691105),(1050,1035947773545144347),(1051,62476231120297846563851675032787419202),(1052,1040449725315604594),(1053,1121520566325100658),(1054,2892063),(1055,1589849285690908694),(1056,13909362977973501091862),(1057,126453501665361),(1058,711647912471961630),(1059,990912329042026610),(1060,14020088505352482938909),(1061,1035928531555958934),(1062,136354475982937),(1063,1058466873409683663),(1064,123707340349597),(1065,777502511240898437642916806682),(1066,7674741838959682371724),(1067,8412692695292820635790),(1068,1932094823784398922),(1069,128657290551495),(1070,123154966519841),(1071,69823878784447326914224270),(1072,86441553801713007995387935),(1073,8670987648569691291822),(1074,87971601817742),(1075,708131022280062442320593084447),(1076,981834202628743191),(1077,10738720910),(1078,1040437628540108969),(1079,1035927981598785678),(1080,309519467786282299260091490318),(1081,284753715345052498618726211606),(1082,1008911880251637793),(1083,117655865139289),(1084,1013423728900579470),(1085,1013406134097330321),(1086,11843354666614263267366),(1087,129208119681138),(1088,1135043461982658745),(1089,1059731987518848873676346228762),(1090,15089887047994768236578),(1091,10551974489564368805902),(1092,2629947),(1093,123708011438222),(1094,118210453299357),(1095,8523422700980246069390),(1096,1044962122311065775),(1097,19647258394216945615552526),(1098,1053948422187065369),(1099,1139513522008596634),(1100,932341340871843994),(1101,1013397337870090382),(1102,113812742193233),(1103,3514721),(1104,2892097),(1105,8634058125027579388063),(1106,1292586425543950368),(1107,3121473),(1108,37783211921949166198456352),(1109,3383643),(1110,102816485294234),(1111,2842939),(1112,2580767),(1113,37783396492986989851140125),(1114,8265136760946588352608),(1115,29319845686888028388589600),(1116,8412728729038447321295),(1117,1040449725382910154),(1118,123155973791840),(1119,932356186829086879),(1120,3383607),(1121,1058466321841143872),(1122,2629943),(1123,19647073926779507122053142),(1124,1117019716349255887),(1125,26297162157928486757777430),(1126,16926990787607296603275286),(1127,3449175),(1128,1292580927314640918),(1129,26599578080260235488083990),(1130,3383639),(1131,940939013525403965817992208413),(1132,2547999),(1133,10588822941716789379103),(1134,11584825526706189361181),(1135,1040432131183337622),(1136,9150593984536427307062),(1137,284755528844462396549617623062),(1138,3416445),(1139,9150593972441799458873),(1140,963869287847886934),(1141,14315123807345938333762),(1142,1135006073687965820),(1143,15705055352),(1144,29319845722916825407553568),(1145,1062978718233223343),(1146,932341340804694166),(1147,34758831188952601950732314),(1148,18136064257745605194104854),(1149,1058448728514576498),(1150,10671480856),(1151,100616455315570),(1152,3416411),(1153,2842967),(1154,968380035307528351),(1156,1040428282691272873),(1158,1040432130981970062),(1159,1135009371148263485),(1160,1035930179346112573),(1162,13651153631026661310546),(1163,1135035759427330109),(1164,19647110820264355939139598),(1165,8265123215508995563547),(1167,118761685950623),(1168,1035930179481075739),(1169,113262583857185),(1171,1135030266030686301),(1172,129206173802669),(1173,138554371612844),(1174,11843372698607441903648),(1175,136351858475181),(1176,8634058125027915120782),(1177,3383667),(1178,3039553),(1179,37783211921949166198521888),(1180,102816753819802),(1181,4685689757393953241241532473016346),(1182,69823878775441777262977166),(1183,1040451924875927702),(1184,13872496542212319518776),(1186,9298275992726473170974),(1187,8412728725739107090582),(1188,571996609764109550677863374870),(1189,7121294495598012334134),(1190,15705055328),(1191,136343804387383),(1193,106390084357094681826557981),(1194,309521584070553912365539541018),(1195,1058466322848465038),(1196,309521583664748076135027572765),(1197,1058448728581857422),(1198,113257818300471),(1199,86446239585456102966550550),(1200,7084369466306188484638),(1201,13651108582383788974135),(1202,9335079442422691348680),(1203,116009215451293),(1204,120960977617083),(1205,103915594293390),(1206,96218677321870),(1207,11585073225236054728730),(1208,1058466323049865370),(1209,1693481561116835896),(1211,68917073721256414755258518),(1212,1013428127551529110),(1214,1040449725315760270),(1216,1058469622188753101),(1217,7084252354570109820987),(1218,113811266027679),(1219,936862535503962271),(1220,120410617782426),(1222,1026944424662982860),(1223,136352328261805),(1224,1026944424931451080),(1225,1139535512979595432),(1227,1013431422864801934),(1229,1693488158186733624),(1230,8560329705972183711912),(1231,623992811276126011666770133146),(1232,128657894588505),(1233,16980418656),(1235,963872581348958266),(1236,309512515282083774287235506198),(1237,119311374598343),(1240,117661569392729),(1241,1058466322915647686),(1242,963856088674541596),(1243,11843201526083380002841),(1244,554661819595834264948295598105),(1246,27808651491856696322809878),(1247,16926990841650492131688462),(1248,8670996655769617293516),(1249,986391685037965471),(1250,13356040329),(1251,29319698144468883111936022),(1252,134702725243050),(1253,29319698112917294823981078),(1254,29319698112917294823981070),(1256,123153624793184),(1257,87421711687822),(1259,62871522110316105037914252),(1260,1040449725517127830),(1261,12765709902292852490266),(1263,1013413832088191132),(1264,29319845736440270149648410),(1265,342314805647982598),(1266,1139539913509396685),(1269,986376289995956366),(1270,1040445877025063113),(1271,1711502556964552764),(1272,9335079442422691332250),(1273,8264843959346414444571),(1274,26599578080272879938953242),(1275,12987052816778589241376),(1276,69823878784448976383066262),(1277,4612231017210728644696),(1278,93696068076206599713513494),(1281,129207382008015),(1283,1445719259778662482),(1284,12617998509),(1286,37783211921949165929889821),(1287,104576326562183576145059869),(1289,8043618171438351753274),(1290,10551929453568162258970),(1291,11585253399457786454071),(1292,2515308503280075497729613917339700),(1294,68917073739274662092333259),(1295,71032804631086303169601739),(1296,3579060207452397232153),(1302,9298023808193931911324),(1303,8707921672962785788108),(1305,11585118263981107462186),(1306,1697892797673570336),(1308,869297544366366874),(1310,128657222738009),(1311,1040450275608510671),(1312,129207314800791),(1313,69823731201489187250503822),(1314,85771571175457),(1316,128658095792295),(1317,123617277192009961460531234),(1318,127008090284239),(1320,9298217483321558556876),(1321,10551929453568162258958),(1322,1035947771532107803),(1323,1040432681274695830),(1324,127000640020519),(1325,1040455772025569454),(1327,113257818562647),(1328,702640711069343769),(1329,34458075464566542386429992),(1331,1693419988130308152),(1332,309521584070549411513952895005),(1333,113808983597131),(1335,981890278393331745),(1337,1008893188418838559),(1338,118207567044691),(1340,118210050654367),(1341,309521584070553915114117136413),(1342,1040455773166624934),(1343,11437733490063571353655),(1344,127008760471591),(1345,111829918476942290041921591),(1346,129204025663563),(1347,136354476007629),(1348,1878069771875745884),(1349,118761685827735),(1351,96722736381154319414001696),(1352,1666526483470770226),(1355,11437499272096421175334),(1358,12987070831177367224352),(1359,36574286205931623916429337),(1360,12765561280206010277919),(1362,1058460275534569670),(1363,222104033484806),(1364,127008761258150),(1366,1135043461982617789),(1367,29319845686869884500394006),(1369,15369691343),(1372,932346290217803935),(1373,27808651527885493341773846),(1375,1044962121573064870),(1376,127008090284233),(1377,113253388902423),(1379,37782916796570231252451357),(1380,1121521666105204940),(1381,1445686270402904102),(1382,14765744330),(1383,11806479192865622130720),(1385,3689727158897085054986),(1386,11806479192865622065184),(1387,12617998506),(1388,120406858768467),(1389,1053965470993203233),(1392,981884780364947479),(1393,8523422703179806228630),(1394,11585118260681968443421),(1395,20106906128769766346185588702034739225),(1396,1040450275608436886),(1398,1116994966531817529),(1400,76171477324280667164786838),(1403,932332544577454225),(1404,120410684514446),(1406,8523422706478744264861),(1407,1044962122311327951),(1408,12349530278),(1409,8265123235304366096417),(1410,74961665921321318558793817),(1413,129207784546474),(1414,129207314800733),(1415,12617969311018801094687),(1416,120960977641626),(1417,981871586695659553),(1419,26296202859679909463449614),(1421,986391134678106271),(1422,1058466322847604819),(1425,9150593984536695742522),(1426,864790096045736000),(1428,981871590654828571),(1429,1040455773099507878),(1432,102816753819818),(1433,8670996655768945770638),(1434,101716571013289),(1435,139100771688618),(1437,837765749569536142),(1438,1139539913509134509),(1439,1139539913509036205),(1440,842269349196808334),(1441,1135026963334570077),(1442,1585320401054195729),(1443,118208238706845),(1444,106115355115578),(1446,58035413021504564328890512),(1447,105563720744993),(1448,103366643630231),(1449,127008962691278),(1450,85766269313055),(1451,113257818366009),(1452,136355079987368),(1454,968389379210002462),(1456,12765556771658043711519),(1457,7121294485151041167390),(1458,1058472916629209118),(1459,126453501403185),(1460,128104850071694),(1461,102815008735374),(1462,8634098642579275219111),(1463,9298167934925336166493),(1464,1103511113872875695),(1465,29319845686888028321480733),(1466,1040455770481967273),(1467,127008962429102),(1470,4219253764885110406635521900691482),(1471,7084252339176946802713),(1472,1117019716348870822),(1473,27808651527870649867649046),(1474,71032878224385271357874344),(1476,936862535235526801),(1477,123158188507169),(1478,127558852591799),(1479,86871888109601),(1480,1135036313881641130),(1482,1116991675178483832),(1483,846818694760842776950768074774),(1486,856730677555863171586124382323),(1487,129205234262191),(1488,1026926830597660840),(1489,837722860897443871),(1494,124806650757288),(1496,103367622207080622914215958),(1498,1135036313881682090),(1500,1040432681274720431),(1501,127004197142558),(1502,8671010152272834715817),(1503,8523364137141049614495),(1504,11437499272096421175318),(1505,8375664084311025746090),(1506,1139513522210095258),(1507,98967590600728),(1508,113261778665640),(1509,981890277923299383),(1512,963872585442344983),(1513,126447528435735),(1514,11812552846),(1515,1008905284121591904),(1516,126455918198952),(1517,136355145785399),(1518,8264843959344669401113),(1520,529900603209179353420405145614),(1521,11621863147636018077725),(1522,8670992143371145175182),(1525,102815948218510),(1526,127005942538415),(1527,8523382168583667310797),(1528,126454440927265),(1529,41875103907943642026640147687741325342),(1530,14497276083),(1531,9187519005580034957516),(1533,11806956639297712128032),(1535,1135036313881764015),(1537,123315045737123898500644930),(1542,10551803340134145040398),(1543,100617193644201),(1547,1058448728514699406),(1550,10588822942266880737311),(1551,1058466323519627465),(1552,846816881224440323224990384150),(1553,1053962173465280654),(1554,1053962723153895575),(1555,8671005645374336917646),(1557,1040455772025577647),(1558,215419400557778545337688121373),(1559,284752505349182113926925770778),(1560,1400667868462891030),(1561,12765664862997775466522),(1562,11409866894),(1563,864791189852258327),(1564,129205166981262),(1565,27506087995559712257204238),(1566,12765664863547799822362),(1567,4543799551110257259723393423638559),(1568,1008911880117420065),(1569,981897980947972123),(1572,1585320401322639377),(1574,1026924631440031901),(1575,86444911428887246354432014),(1576,123314123386405015691821122),(1577,1058448728514576535),(1578,1135035759427559515),(1579,9150449853955188408377),(1583,12654984380961251581974),(1584,284752808613717738307371589654),(1585,9150449851754554531870),(1586,309519768837001462063827255318),(1591,1058466322848489614),(1593,846779544954421390),(1594,11141234737),(1596,26297162157928485549760526),(1597,126458869850143),(1598,126458870874145),(1599,309520072249192106574746091552),(1601,9298167939323516395550),(1602,123159127916625),(1603,1062978719843836079),(1604,96718677800160054364004384),(1606,12618009843414642122777),(1607,113811198836895),(1608,932351236409311377),(1609,2535585955985303143781221217329166),(1611,864777999537807390),(1612,15503646887),(1613,8080606254972510920768),(1614,284753715308100463677694885914),(1615,1040432130981806131),(1618,1116979573369020446),(1619,6494042135150621499422),(1621,4543710409148386094868209466605594),(1623,16617236411973846406574649498386112518),(1630,299616249518986732075724759071),(1631,916113412467674390415538610231),(1632,127008761389254),(1634,106393737132202688451706912),(1635,100615918420001),(1636,711654507393851420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24405e88f50f35 0x11b2232c46508db 0x2d32232c4650312 0x60c03a821f019e) (w 0xdac101869b072a 0xec53c890508ca 0x33e05e809101e6 0x14fa232c24914f5)) (q (w 0x2fc571446d87aa 0x1dc426f8766920b 0x18e65f186388ee3 0x2d1a3b8c0910ee1) (w 0x2984097490781ea 0x3c401d89071882 0x1a7a485c0f50122 0x23045e04913848e))) (q (q (w 0xf743e0491d8bc2 0x1e422f49258f6a 0x1de436b842102be 0x1d843ef870d0f9e) (w 0x5ee08d817a80f3 0x1cc2210cb2517ae 0x4a42a149438aca 0x2546081820c8253)) (q (w 0x55c0ea803b0381 0x1b7c080894292eb 0x1cea4a1c69d0092 0x250e34e894312a2) (w 0x250c3988543159d 0x1fc1e8834e92a3 0x30cc003801e87a3 0x1cbc41480ab1022)))) (q (q (q (w 0x11cc23a8bff0c66 0x3439c837f09ca 0x1d241d88a4d0496 0x22ac499855d0ac2) (w 0x1cfc39986ff100e 0x13402486df1286 0x1c443a187350e82 0x92e2688546803f)) (q (w 0x2a3a4bdc28715aa 0xec44bd872f0a86 0x15942b087490e62 0x1c443a189430aba) (w 0x7e00f86650bc2 0x250c34e89b712a1 0x3429d87390156 0x1d0c3a08479149a))) (q (q (w 0x15742b28749009a 0x1cbc00f80490dbe 0x36a1d8c7350ac2 0x11e43a0469d863e) (w 0x1c463a1871117fe 0x1c424a8c47917fd 0xec600f83b10aba 0xee2222c4450ab1)) (q (w 0x15ec37045598236 0x1b043a987550ea2 0x27cc3da4711801a 0x25ee05287c08ea3) (w 0x25fe1248a350a51 0x1bb24bdc97b0dad 0x2d3a4c5ca730cce 0x157c1dc49958abe))))) (q (q (q (q (w 0x171c40e86869333 0x2076306889f172e 0x2696610811b172d 0x15041ef83e313a1) (w 0x26b6224800d1332 0x101404f8af70f25 0x1ed43b6837f10ba 0x26be30489011716)) (q (w 0x101404f8af70ecd 0x46c0fa8a6f06fe 0x26943048901135e 0x10fc0068999135a) (w 0x11242af8b8b0832 0x46c01e876683eb 0x13fc3c9403d9716 0x1fc01e876d10ba))) (q (q (w 0x2e2c4cc80f503ea 0x2e2a01ec4490abe 0xf422480f5168e 0x46c5ee403d8abe) (w 0x46c5bf876c8237 0xf42ae811b8772 0x11dc2e3403d8abe 0x1ac39441f586fe)) (q (w 0x1cfc224c1ab0f12 0x1a4026872088ef 0x313a27fc3910822 0x1034394807f0122) (w 0x1cec22e862b09da 0xf544a1873f033e 0x103601984ff0832 0x27c07280bf0dbd)))) (q (q (q (w 0xc44019840d0a32 0x117431584ed1002 0x250c39f819f0e76 0x1cd427f841907aa) (w 0x28fc520847a881b 0x103439084770722 0x2da40a7440d8e6a 0xe661d6839888ef)) (q (w 0x2f021d6c4fb07b1 0x190465f44ff810a 0x1ca64d887928c83 0x183444f845d053d) (w 0xd240b88030853f 0x1560e0823100aa 0x18da0b8c37f0be1 0x156c270847f017a))) (q (q (w 0xbe017864c8693 0x1c64059806b0275 0x2f4017847f0312 0x8c2ad855d0abe) (w 0x17cc08a865a8277 0xe9c2c68b05164a 0x2cc56b88ad0676 0x2f42af855b0aba)) (q (w 0x2c9432d8b948167 0x150c151858d01ea 0x6e463980ef109a 0x156c2ae80bd0166) (w 0xd2409d81570abe 0x6e463940b38046 0xaea08ac0bd15ae 0xdfc1d6413b8492)))))) (q (q (q (q (q (w 0x4ec3b586a10ef6 0xbbc132860f0bd6 0x26841e2433b9146 0xd2615e85e111aa) (w 0x249c25343ad922e 0x261c18f83ad1936 0x77c0938af700a6 0x3cc03f80f5038a)) (q (w 0x5e417780bd191e 0x1040e0849b093e 0x9fc4e143ad88fe 0x18342f082650576) (w 0x150c11685cf1182 0x3bc0fb807f01ea 0x1de405e8b9501e6 0x4ca132c0410e8e))) (q (q (w 0xc41a981b300b2 0x2c6c4e1899701a2 0x323c32c8989082e 0x3cc0368157138a) (w 0x1f2a018c041017a 0x14fc1ea87bd055a 0x12fc11b89390442 0x73434540598ac2)) (q (w 0xd2402c811f189a 0x45407a827f0ac2 0xc43ba80bd02ae 0x323c079807f00d6) (w 0x12541778041017a 0x55c0a882ef04ca 0x12143e54031875a 0x231c35840598fe6)))) (q (q (q (w 0x106413f807f00b2 0x10bc07980f50092 0x326c57c89691386 0x308c05e8c8f03ee) (w 0x122c23b831905da 0xc424c8587067a 0x10423f83ad02a2 0x34605e88ac8063)) (q (w 0x256c60b8bb5175a 0xc602080310312 0x19320d9c08f0899 0x326a11bc47f0082) (w 0x230419d85e10276 0x124639822d04fe 0x14742a1823702a2 0x314c03f8c8f01ea))) (q (q (w 0xc402080bd01e6 0x31ca018c1b3001a 0xc464780bd0592 0x2f407740318082) (w 0x4540e041b385a2 0x1ba422d8bc6846f 0x3d4092850b1686 0x1e4c14e82991296)) (q (w 0x2f4612823701de 0x7045b581571116 0x256c01880dd001a 0xba0d9c0b30366) (w 0x158c5de815708fe 0x53c5d68670846f 0x2cc14c8031046e 0x9962da847e846f))))) (q (q (q (q (w 0x99459581b915ad 0x2cc01881b3046e 0x8de23f8b2a8367 0x145c29f42658312) (w 0x26ac17d856705c6 0x3b40bc80cd0246 0x22b44cf806b175a 0x11fc05e8bc30e32)) (q (w 0x2cc0de80311656 0x2cc01882650366 0x346068814e819b 0x3340ab81b916a6) (w 0x1e6a066c0b30062 0x30943de426592b6 0x178c472822718aa 0x1c643cf87a1057a))) (q (q (w 0x85413281c50ece 0x3d4079827f0542 0x3ce01880bd01de 0x2e540a789b90d59) (w 0x1e6a10acb250daa 0xacc2b98215182e 0x2f407780f501e6 0x1672079c03104fe)) (q (w 0xc43cd4115822a 0x6cc06680f3022a 0x305c06840f38166 0xc45a9879b0312) (w 0xc601180cd0166 0xec4ba80b100a9 0x260c3bd405583ae 0x109c61e40b3921e)))) (q (q (q (w 0x34622889a2819b 0xa1c14284450fc9 0x123424782e504fe 0x123c2448626822b) (w 0x8c44887d48367 0x2f6210ac48b0912 0x321c01142279122 0x23e40f4862684cb)) (q (w 0x321c3ac81150156 0x1ee4246848f0912 0x5340a588e90116 0x2c9457f87d9028e) (w 0x1cfc0a5814d028e 0x122c24d8151042a 0x15842f942a18912 0xab60a58147029a))) (q (q (w 0x1e5c3ea82a116ed 0x2acc3cb42a1842a 0x122424d87d48593 0x242c59242d18916) (w 0x1f544ce814b029a 0x51c10a84890916 0x23da172c2a10de2 0x22643ac809f022a)) (q (w 0xb940d9879701e6 0x53459282ad01ea 0x1bc439f85610296 0x267416881510542) (w 0x854244848b0faa 0x161454b42e5828e 0x6cc0798759022a 0x53459282ad0e7e))))))) (q (q (q (q (q (q (w 0x1bc42b087e10296 0x267416881510542 0x854244848b0faa 0x45616482e5028e) (w 0x12243cb8a510fb1 0x454068821585d2 0x12240a6822681a3 0x456245814b028e)) (q (w 0x1ea2113c2490a9d 0x156c3f042a18592 0x5340a38b25044e 0x108406887c70296) (w 0x5340a381150e7e 0x8c15080d10296 0x52c0a38bd8822b 0x2c447a42a1829a))) (q (q (w 0x1fc04586cf0de2 0x23a41bf88cb0c72 0x1ee43cb841f1566 0x224439f81e9042a) (w 0x12640a882ef0c9e 0x1f1c24584890936 0x454476875901a2 0xa840a6814b028e)) (q (w 0x1f62068c1b30fb2 0x3442468489190e 0x4562af80d18046 0x27ea10ac56301a1) (w 0x1ee420f8ab3160a 0x1144174848914a2 0x51c0a6814b11da 0x45410a87e10fb2)))) (q (q (q (w 0x1f1a08ac7970366 0x34606881150aca 0x45640880ab0c29 0x1d2a0a3c7b30ff1) (w 0x117a059c0b3121e 0x1b8a0a5c6890b76 0x2e8c370414d8a06 0x856019835e8367)) (q (w 0xbb2150caad09e9 0x3444bb42ad81a2 0xb46068843a8593 0xe12172c0d11319) (w 0x34442b42e981a2 0xc6606885a285db 0x2b220a7c0d1029d 0x344400433b81a2))) (q (q (w 0xd7e06884388693 0xeba1c2c0d1111d 0x34418743ad81a2 0xebe0688964861f) (w 0x27e2210c0d113e1 0x3441b9443981a2 0x10ee06888b886e7 0x2e820f8c0d103e1)) (q (w 0x34449e444581a2 0x566068815888b7 0x2872244c0d1128d 0x34450f448b81a2) (w 0x7e606881f8891b 0x2642247c0d10f7d 0x34422144a781a2 0x140e06885dc8887))))) (q (q (q (q (w 0xc42285c0d11899 0x3440d0431181a2 0x153e06885ac8343 0x2cca2c2c0d110bd) (w 0x34439e458781a2 0xfae06883ea8b1b 0x2bf22cec0d11381 0x34400945a381a2)) (q (w 0x16b60688bf68027 0x241226fc0d109bd 0x34422445b581a2 0x67e068819e8893) (w 0x1aca068c0d108ed 0x21437744778426 0x26c657809c8b77 0xa1c12545dd866e))) (q (q (w 0x17942a086e307ce 0x45a125c6e10cd6 0x1b8c1258a8f060e 0x15041fe8c830aca) (w 0x179401186f509f6 0x92c50186ea8497 0x92e37a86e70832 0xf9e3718c970579)) (q (w 0xff63bf808b015d 0x17c616c82db1229 0x13d22f9c3df0d45 0xb6c4b145df8bbe) (w 0xb5c5b0461585b2 0xf8c351464f85b2 0x10240f386e48cb3 0x27c26d41e78c9e)))) (q (q (q (w 0xb5c0f344db8976 0x12844cd41e785b2 0x19c608086a28cd7 0x53a345c55b17fd) (w 0x6243a28b3d16ea 0x25c2356c47912a2 0x2082367c87f072e 0x1b5647a806d00d6)) (q (w 0x27640f3890307f9 0x20844b8806b0f02 0x1df443f86d50dca 0x1bbe38b87850f0e) (w 0x1e04304890103cd 0x1b41ca839707fa 0x1b5437286ef0e2e 0x1e143be871710fe))) (q (q (w 0x79e32486150f0e 0x1dfc1fe89031865 0x30c3fe86e50f02 0x27c3be82d7017a) (w 0x1ab427581e10e32 0xb6416d86490f0a 0x1c5c0f3874d0f0e 0x2fc204878083cf)) (q (w 0x1b9403f88f5013e 0xb6416b83fd015e 0x79c30c860d0e2e 0x1b9408186bc87fb) (w 0x1a8c3c087830e9a 0x255c2468c530122 0x169438b897d070a 0x1ff417c8a4d03ce)))))) (q (q (q (q (q (w 0xb92246c78507fa 0x2d143c180eb81d6 0x10401f86e50d02 0x79c44f8717091a) (w 0xff452683d505f2 0x79e3c3877d0f0a 0xff60f380430e65 0x10a21e0c5f30781)) (q (w 0x1ccc3c3848d88f2 0x1e1a2f9c78503ce 0x1b943c287170daa 0xf74330809f0156) (w 0x1d3416c82d705aa 0x18262f9878107fa 0x1b1409188990e2d 0x27c05580a50dca))) (q (q (w 0xb6416b82d50cc2 0x17cc3c083fd0e9a 0x1df432c86090f06 0x53c1ab8b3a814b) (w 0x56c61587690432 0x1c5c3c384790392 0xff40f387330f0a 0x1df43bf80a50f16)) (q (w 0xb5c3388c3a814b 0x1ccc06e876505b2 0x1d342f9878103ce 0x20e4425421987fa) (w 0x1b9404a80410402 0x79c39980330432 0xe1210cc0a50efa 0x29410c87850126)))) (q (q (q (w 0x2960f387330efa 0x25a10cc0410e2d 0x8641c242d7823e 0x1c5c04788de8433) (w 0xff63c281e70e66 0xb6416a83c10efd 0x1ccc04a821885ab 0x1e1416a877d03ce)) (q (w 0x78427586490c1a 0x29416c82db07fa 0xa1446e40958f06 0xc9c17484108433) (w 0x29341a488ba85d3 0x14b411f8a568693 0x2afc1ea84a10126 0x14f21e0c15b149a))) (q (q (w 0xf043c583fd8126 0x1df453e8a4d157e 0x24cc306865505aa 0xb6c0f084eb0c92) (w 0x56c3c180a505b2 0x79c39987850e2e 0xafc12180e685b7 0xb52121c5eb09da)) (q (w 0x8fc121860f0126 0xb6c46f8bb900fe 0x1d9404a86e50212 0x1ccc0ad878301ba) (w 0x2563c2871703ce 0xbe452683ed05d9 0x1b14091883085ab 0xb6432788b30dca))))) (q (q (q (q (w 0x186404a81e70e66 0xb6605285f10c92 0x1e0216dc07f193d 0x1bc3a6897105b2) (w 0x1fc46f844d00e6 0x1e141e0815b015e 0x183432a87870efa 0x1e342f886491266)) (q (w 0x1ccc2b0855d0f16 0x1c5c04a80a503ce 0x12d40dc835c812b 0x36c313832b0a9a) (w 0x12ac26382e105c6 0x17340b985610aba 0x29623c8a5b0302 0x160a057c2e101b5))) (q (q (w 0x62c10081490aba 0x2940ad8479031a 0x184a0b9c5610302 0x153431341e78402) (w 0x15840b9846f1616 0x29623c80a503ce 0x1c8c15682f50655 0x5ce05284791616)) (q (w 0x2ed40df81430989 0x80419583570996 0x294585872308de 0x11e40b9861305c6) (w 0xab20b9c55d0ac2 0xbea0f3c2f5064a 0xb662b08319072a 0x11e40f38a2f05c2)))) (q (q (q (w 0x79e312855d014a 0x62c0a780d107f1 0x158410081fb0c52 0x184c51783570406) (w 0x18940f382e305ce 0x3460b980a508f2 0x12bc2ae82e701b5 0x29206dc17301a2)) (q (w 0x29606d855d05b2 0x344257855d015d 0x158428d40af82e6 0x3540c6815d028a) (w 0x189c156855d0372 0x2bc052854f08f2 0x36c0b980d1095e 0x514254851a814b))) (q (q (w 0x2bc2818b80815f 0x36c05286270936 0x5cc2ae80d1034e 0x20f454e40a588f2) (w 0x34621e81f8815f 0x3564eb81a903b9 0x53a06dc2530d6d 0x62460b8b41115a)) (q (w 0x5ce194851882bb 0x2e120c5c8d914a5 0x3fc371418d8286 0x3fe08b86a10cfe) (w 0x31220d3c84517e5 0x286208ec11d102e 0x77604a841d0836 0xb920f3c093127d)))))))) (q (q (q (q (q (q (q (w 0x94e1c888471302 0x163216cc66b09e5 0xb8e23c872113ca 0xbb6156858d15d1) (w 0x2a1c17dc395079d 0xbb417180a50ab6 0xc62171c4790b5e 0xa5e23c8395052e)) (q (w 0xa5c17d839509ed 0x1fc1c242e385c6 0x14543bb42ed801a 0x10b440940138026) (w 0xcc04f815c85f7 0x38a1fcca53142a 0x25f220dc22b11b2 0xbe431e443d9262))) (q (q (w 0xa940c38ad68943 0x305c3fd8044830f 0x12be46f80228957 0x167442783450661) (w 0x6ac390836d08f6 0xdb6038806f00d2 0x26ca262c9ef09e9 0x3192127c587049e)) (q (w 0x131e12380810202 0x86632388b10431 0x18e227bc91d0ca5 0x56c47f451586fe) (w 0x14f604882e28a37 0x1f9a2a6c24709ed 0x160e1ad8385064a 0x13d42d385971101)))) (q (q (q (w 0xe543e686070402 0x4ec4048a528b1b 0x1e64052879a8b3b 0xda61b485828b5f) (w 0x17a2c1c6431505 0x7a420d405f88ce 0x1e6c25087e688cf 0x2a7410481dc8943)) (q (w 0x207c30f852b08ba 0x13742d088070606 0x22c50a89f51396 0x82418481dc8be3) (w 0x14ac296845d153a 0x1684403881f0c3e 0x77607189cb0836 0x15c22f9c0950c39))) (q (q (w 0x2542ba4571812a 0xb7e04a82de8aeb 0x23aa2fac0950be9 0x2542fb4607812a) (w 0x15a604a85688bef 0x141a2b6c0950ad9 0x2542974507812a 0x26604a80988a5f)) (q (w 0x300a304c095106d 0x25400b4615812a 0x21e04a8086802f 0x20a0c0950281) (w 0x2542524001812a 0xea604a83a8894b 0xe230ec09518a1 0x2540cd4039812a))))) (q (q (q (q (w 0x65e04a81968337 0x1e6a04ac0950bb9 0x8aa2eec7990d5a 0x18ac27a85d103c2) (w 0x374096462589f2 0x189e0708a72825b 0x331a0bdc45102f5 0x2cfc2f6462981c2)) (q (w 0x189e3138c3e8bdb 0x3ca07bc0f715cd 0xef414f40f3819e 0x37460781de853f) (w 0x22c4688a14877b 0x1bd404587428c7b 0x1cec624867a8c8f 0x294c1b088a48c9f))) (q (q (w 0xe44208424f849e 0x196612680948ca7 0x19864a085690c0d 0x14aa335c3c90045) (w 0x298a338c24913fa 0x224a0b3c1670326 0x84134419380fe 0xce415e402184ce)) (q (w 0x21e01a80868673 0x227c1e18ad908b9 0x1a062f085e911aa 0x6c04e80030001) (w 0xc20e83a88003 0x26c22e84610616 0x173c2c8889f013a 0x102c115841b0036)))) (q (q (q (w 0x25200dc0810206 0x117423080030152 0x227c04e80e3110e 0x20408185910b4a) (w 0x107427189e08007 0x15a416f81ef0152 0x1ec2c4858b0b86 0x26c18680050756)) (q (w 0x1ee1048103013a 0x107418486610949 0x117423080a90012 0x201c31580e3110e) (w 0x82403d858f0b26 0x173c2ed852d045a 0x20400d80030cba 0x1e7a00dc3e90206))) (q (q (w 0x11e4359407b92ba 0x11542668458812b 0x1954295852908ae 0x172c460889f11ca) (w 0x25427d8a970b9e 0xaac169823f0426 0x262c0a881610d3e 0x1aac43581c112b6)) (q (w 0x1adc0a280dd1286 0x1ad41dc80f50abe 0x10401f883283df 0x3620f7c6a503de) (w 0x207c20c824b0162 0x13ec2ed83a713f6 0x15416b40d987d2 0x15636c86fb0d2a)))))) (q (q (q (q (q (w 0x1a4c3cf816d0df1 0x25402a83a701b2 0x157c06e814502c2 0xb0c109821b047e) (w 0x10434140558046 0x323c34140958076 0x219206cc11901ea 0xe9c06c80f50076)) (q (w 0x323c3b340d9821e 0x5b60eb8ca682c3 0xb4c2b180550de9 0x55c118814f16c6) (w 0x31f40eb86e7007e 0x262c06e894302da 0x3d406c8b8b1066 0x40c08c810f08a2))) (q (q (w 0x323c01140558046 0x1a94087c0f501b3 0x1144419811980aa 0x5860b0802282db) (w 0x82622880550771 0x86e3a581090dc1 0x8c637d81090ef5 0x7ec037802b029d)) (q (w 0x9ac4578c3c8057 0xb5e03f822e8587 0xa6c5d6829915ad 0xb7e5ff8189177a) (w 0x3dc37689fb0df5 0x2fc05c87ab074e 0xc2604f824d0652 0x3dc186c0b9074d)))) (q (q (q (w 0x2fc04f824d0dce 0x210429540f78612 0x93428e87db0e9e 0x209c4a24309810a) (w 0xfc02083d91066 0x25c42c383790066 0x159416f80f70612 0x3de2af80850a3a)) (q (w 0x19542dd8a810a59 0xf1430788d50ba2 0x3dc23f894905de 0x252207bc24d010a) (w 0x11fc07b800d0cea 0x1fc49f879a85bf 0xb7e07b800d05be 0x1d9a1d4c0910b69))) (q (q (w 0x20420d43ab850e 0x1aac1ecc24d0773 0xad452b43e983d2 0x7a41ec86a4856b) (w 0xf62205c79f0e6a 0x222409d43d983d2 0x1494011445592de 0x1dac055874a88af)) (q (w 0x7440e7887488b3 0xe4c05c8970894b 0x7ec28884f48727 0x37449781d889c7) (w 0x7040ab86ae83b3 0x76c3528023007e 0x16260eb80228a23 0x14445e382ab05a6))))) (q (q (q (q (w 0x20cc2b181d901ea 0xaae02a84510cce 0x144610e821309e9 0x7bc2798a491845) (w 0x5bc12f821d0426 0x8c0eb803f0382 0x20cc02a81b701ba 0x1a94155856308a2)) (q (w 0x107c4aa421380aa 0x1a7c35b80ab03d2 0x87613f829d055e 0x1a9402a8abf0d5d) (w 0x7645e3816f02fa 0x114441986670ac6 0x2f1c0ed82d300aa 0x87441981d901ea))) (q (q (w 0x1a642b186b50426 0x11440db86a90cce 0x5f606e894300aa 0x8c0eb81ef0d61) (w 0x11440be85631066 0x78c089417d80aa 0x1540be8b4708a2 0x4bc355411381ea)) (q (w 0x244648879282fb 0x241c366810b0d12 0x5f62b2811302fa 0x16b44be8be51191) (w 0x1e4c3e4803f0346 0x20cc4c587cb03ae 0x5f408980f50aca 0x159441941138046)))) (q (q (q (w 0x1a5408386fa82fb 0x42c36141078fa2 0x2e2a085ca450cfe 0x1e943e441b78226) (w 0x76e10d875483b3 0x6820f1c11301fd 0x70e0e081c302ea 0x46a0f7c2310fa1)) (q (w 0xf5452642138226 0x84e48382128437 0x15c02d81770029 0x44c085812e802b) (w 0x8a02bc213120e 0x84c048805b90f6 0x44c491405780ae 0x6ec011417780ae))) (q (q (w 0x84e02b81b68377 0x5dc109837101fd 0x2a2a0bbc0570226 0x8a109c97905e6) (w 0x50c158421d807e 0x18c01f80d5028a 0xb84223802d0346 0x11c4109844280c7)) (q (w 0x2d3c2ae806305ca 0x44c07a81e31716 0x3563cc817700ae 0x2d3a0a1c5611715) (w 0x44c07a84710b46 0x35606a817700ae 0x35417280631245 0x2e2c5a780ff0aba))))))) (q (q (q (q (q (q (w 0x44c07a805702ee 0x12242d1879880af 0x19c1b980d708e2 0x11a031c3cf0712) (w 0xc5442a805f036a 0x11c422180d30426 0x18c03683cd04fa 0x15c05b8bf504f2)) (q (w 0x2d3c07f81b701ea 0x1364294405f8226 0x17c1b8892280c7 0x17e0db811301fe) (w 0x19c030810116b9 0x2dc02f82e501ae 0x6dc5a7812f00ae 0x11a069c11301fe))) (q (q (w 0x1dd43b9871913b2 0x19c032806101a6 0x11ac01680d7002a 0x2dc02f83f105ca) (w 0x44c07a8b4f01fe 0x15c53c81b700ae 0x154358401581ea 0x167c2678a88805b)) (q (w 0x11e04588610196 0x114c1ae82ef18c1 0xc0c230405586c2 0x10ac30a861d078a) (w 0x294c004822e80af 0x17e04588071182 0x1bd2030c8950d61 0x13bc3af4067910e)))) (q (q (q (w 0xb7c3fe893f0ca6 0x184016879b0fce 0x1ac42b187f1049a 0x20aa069c0dd0e86) (w 0x1b4a06ac45d0c4a 0x35420c842d0cae 0x157c07b87f3072e 0x1fc41268061005a)) (q (w 0x34c3d680850ac6 0x1f9c06e87430d62 0x5ac09e819681a7 0x6b4296830b000a) (w 0x187c32a809d0b76 0x183c46a85930ba2 0x9340428029138e 0x2f0405585f081ab))) (q (q (w 0x15ec001801b0b9e 0x35417788a30dea 0x1f5c38588ef049a 0x21406987bd005a) (w 0x3743a186b10f5a 0x157c30840038f36 0x10403340d581a6 0x1ac406e87430066)) (q (w 0x19c42d835c80cf 0x35422e862b09da 0x1e6c001802d06c2 0x1f9c17c8c2281ab) (w 0x118431584ed00ce 0xc069802d01aa 0x8aa001c0610f36 0xc39340618ba2))))) (q (q (q (q (w 0x31c064896e8007 0x172c2c885d50136 0x196a033cbc10b9e 0x3260018775005a) (w 0x1ed2069c1e9045d 0x1b2c3b587c30cf2 0x35e14d802281ab 0x8a07bc1830045)) (q (w 0x305c01141139682 0x4f62898022825f 0x1db20b5c5f50c65 0x317c2e3414d829a) (w 0x207c4b985cc82ef 0x204446985a105de 0x6a041c0830156 0x1d5c38886e1018a))) (q (q (w 0x182200dc72f0e02 0x2a741bd841d09a6 0x187c18183c308ba 0x17e44e5881f119e) (w 0x204405585a1100e 0x93439c872f0dbe 0x1b7c04187408307 0x68e0c187390e5e)) (q (w 0x16840ee881f0905 0x1bca0dbc8110156 0x60c00d81b716ca 0x196200dc00d0346) (w 0x274116845d000a 0x29c2c985d10c3e 0x27d4510860f11aa 0xfe40114005991a)))) (q (q (q (w 0x5760ae8022813b 0x26c00080c708b9 0x183c46a85930c3e 0x32344fa83f5000a) (w 0xa940fc4001849a 0x19c41e1400581a2 0x26e40f8579119e 0x1d4a063c6ad0045)) (q (w 0x107c55d40d18a42 0x3443aa418386fe 0x3740e7818c81a3 0x68e40a8022831b) (w 0x73e0a985710b71 0xb020eec8250f69 0x84e5e081e3856e 0xce42f0805f0131))) (q (q (w 0xa1c0f4888515aa 0x8c60518b828457 0x2e0a12fc3dd0fe1 0xdfc05587df032e) (w 0x24941ee83db0116 0x2b5214dc00d11c2 0x17ac2e8857f0426 0x34e04580d28427)) (q (w 0x1b8c37c8c630cb5 0xabe04588728557 0x1d0c3ba88670eb9 0x15b42ca42b18f7a) (w 0xb062218470856f 0x295a16fc4ed01cd 0x7ac2cf42e18386 0x6b43cf42e5850e)))))) (q (q (q (q (q (w 0xc2e60e8a5285e7 0xb8218ac4830fbd 0x1152170c15b056a 0xa1c4b74373850a) (w 0xdee3bc87470ff2 0xb821c4c07f1275 0x96c17e43c3808a 0x2ec20a43cd80fe)) (q (w 0x20442cf85d51352 0x2ee05582870712 0x106a1c4ca1308c9 0xfc60f483cf8596) (w 0xf6639883d90d41 0x1fc04582e30019 0xb2e16589a887eb 0x1e8210dc21b0019))) (q (q (w 0x1d3c3cf87351912 0x198c32543f98ece 0x233c2cc83588857 0x27342d0831f06c2) (w 0xdfc05588291876 0x1f3c34789ca8887 0x924655444787aa 0x114e47083dd03d2)) (q (w 0x8a22acb7d06b9 0x1de43fc80bb8176 0xbb601982ec88cb 0x1694414881110c2) (w 0x2ac3a3837b0bb2 0x11ae03f82b486f7 0x295a238c09305c1 0x1a1432d823f0126)))) (q (q (q (w 0xb6c43940938f3e 0x341bf83dd004a 0x1e7c27084730126 0x1d3c3c887930046) (w 0x1d3c055840a8127 0x24e3c8809305b7 0x1e82205c80917f5 0x1d3c05d84838aba)) (q (w 0x24e3c882db0126 0xb6e1ea8a4d1645 0x1d5416d8aed0cb5 0x12c448644898ec2) (w 0x11a4270803f08fe 0x13941e082c489b3 0x17842f28933103e 0x73427d8aed057e))) (q (q (w 0x1574239867d0ec6 0x122401184e109b2 0xb1604987530ec2 0xb821e0c03f08e1) (w 0x1784019880707ca 0xf9605582bf1036 0x73463a803f0d25 0x56c580823f07ca)) (q (w 0x293400644718046 0x13961ea83dd0913 0x73434484ef8cb6 0x8fc5f6451387ca) (w 0x143c43945138a26 0xf04170800d00fe 0x11c40118513007e 0x196a238c2c50126))))) (q (q (q (q (w 0x2c0411f8919079a 0x6141de43cd8066 0x7341e6890d0382 0x1421dec15b0d0e) (w 0xd6c207807d013e 0x1ba402e80e312be 0x1494492807f0962 0xb8448685770382)) (q (w 0xef41e0803f001a 0x1ef4011815b09c2 0x24c23887c10f6a 0x36c1f24051858a) (w 0x15742328695039a 0xb1405d802309b2 0x14a203ec09300a2 0x7842668bb9047e))) (q (q (w 0x239440f84e70a8e 0x17842f185e51266 0x73414384fb15aa 0x157423986870f86) (w 0x1f0401184e109b2 0x24c162805100fa 0x315c32d875480a3 0x204203ec2db0ec2)) (q (w 0x192c2768829010e 0x21e0f4856f0526 0x137420d82ed1035 0xa0c1408087048a) (w 0x7a405581cd0672 0x941a1829a810f 0x1f3c006837f055e 0x111a06dc74703d2)))) (q (q (q (w 0x36c52682f9113a 0x15040438693007e 0x1f7c386874706f6 0x14403e80ab0046) (w 0x278c61942818126 0xdc01a841d1156 0x27dc221852f0c3e 0xd9c526800d11c2)) (q (w 0x239c22086ff009a 0xd603e80ab0492 0x89c01bc21b0cb5 0x1cea10dc67b0d12) (w 0x34229808b168a 0x227c408807f070a 0x17842f48033100e 0x86c0e682bf1036))) (q (q (w 0x1f405580e1006a 0x13403f8466806b 0x1cea10dca4d070a 0x3422982af0cb6) (w 0xd401f85390436 0x8c03e80ab0502 0xd6028809301c2 0x1ce41138249006d)) (q (w 0x24c01a87c10f6a 0x150c1e7403580a2 0x1d843a380ab03d2 0x293417c80ea806f) (w 0x441f082b681d7 0xc7458780a9078e 0x341bf8a150116 0x201c46088d501d6))))))))) (q (q (q (q (q (q (q (q (w 0x73415f875d0bc2 0x12c1e3421b8e02 0xbbc006837f0116 0xdc401f835d05aa) (w 0x315c011821b0cfa 0x14401a80370e5e 0x92400f404b8126 0xfc40264037806e)) (q (w 0x30bc00f421b949a 0x2ac01b821b001a 0xd402880930096 0x23042938bc0803f) (w 0xafc3de85e101d6 0x1aa201bc739039a 0x21e400682ef0696 0xdc343803f05aa))) (q (q (w 0x1f0439c82490046 0x14401a801f0ea6 0x384491401f8126 0x7a01bc01f006b) (w 0xbd4160404b8ca2 0xfc22a835d07aa 0x2ac01180ff06e2 0x3841bf8cc90d3e)) (q (w 0x40407d800d01ea 0x12c01b801f002a 0x7e00f81010d52 0x1d2c22c812d07b1) (w 0x167c2918582806f 0x34157886109ba 0x14600f812c8097 0xc7c5c5846901fd)))) (q (q (q (w 0x250c30b8c330046 0x54006876700a2 0x11643a58779006e 0x7e070801f0ed6) (w 0xde011819509c1 0x1382028c2e10045 0x602049c02308f2 0x1ebc46683cb02a2)) (q (w 0x1e6c0ca83f505c6 0x89c32d800d07aa 0x1e7c3c987350bde 0x7c01b80e11886) (w 0x1c5201bc01f0b5e 0x97c32d8181847e 0x1fcc00687cb004e 0x1d7405d87f11072))) (q (q (w 0x86e01b801f0126 0x7c10d80a50eb9 0xa0e2ae87f28503 0x86c05282810176) (w 0x24c3de421b803e 0x10f210dc21b003e 0xd9c4e64281807e 0x86c03e80368527)) (q (w 0x14e214dc01f014a 0x143415642b78436 0x73455486130d26 0x106c15f815103c2) (w 0x178401182b7119a 0x1d1c1fa8811100e 0x7c10d8479006e 0x1102160c29b0156))))) (q (q (q (q (w 0x272c02e8367007e 0x196a162c0ab1022 0xb62170c73b11c2 0x16840f0882d103e) (w 0x233443084dd02a2 0x2ac23c82e107ea 0xb0446482b7001a 0x7c05284790536)) (q (w 0x1d7414dc21b006e 0x14e432d87ca856f 0x1d0a160ca4d07aa 0x89c3e542d98492) (w 0x3416c82e105c7 0x86c01b87f10582 0xa0429942c18536 0x14e4019881b0046))) (q (q (w 0xa0605582f905aa 0x1d0c04589a90505 0x1fc4140800d05b2 0xdc14d82b70582) (w 0x89c00642818436 0x29423c87b51192 0xa0439c87bd0f82 0xde00f80370436)) (q (w 0xdc096421b8ece 0x8c16281b68503 0x1db4464800d07ba 0x7c052847907ea) (w 0x86c3bc874b0ed6 0x1dd401b82810e62 0x2945c54037806e 0x7e01b801f01c2)))) (q (q (q (w 0xde01b81010d62 0x7e01b801f0ee9 0xbdc1af82e902b1 0x1a145ab865a806f) (w 0x138401141b78f3e 0xa060db87928437 0x237c12d806f12e1 0x1be0118a4102b6)) (q (w 0x93a141c01f0502 0x31bc20b803306f2 0x86436b835f0172 0x10641a4800d0116) (w 0x1d1c3e781e9159a 0x26a14dc3290ec2 0xcc637409b8116 0x10fc35f8c0d05a2))) (q (q (w 0x26c39789fb0e92 0x6b4315862309da 0x10641a4800d07ba 0x26e1948acd0652) (w 0x30b463288b50d99 0x2b341a4800d0116 0x1d5439d88e703d2 0xca4141829b0136)) (q (w 0xa04367801f0502 0x534096809b803e 0x26c461809b01c2 0x229c2a4409b803e) (w 0x2cc3ed87a117f6 0x7c20c84350866 0x4b600f809b159a 0x74448c846b1791)))))) (q (q (q (q (q (w 0xcc02281c5181e 0x12c45ab890d037a 0x8c07084e102b6 0x151a096c79f025a) (w 0xa1c472897f099a 0xfe43ed87a10bc6 0x26c3a7855d0e6a 0xe2a096c12d0f3e)) (q (w 0xc62140c47910fe 0x4b4140855d072e 0x27b2096c09b003e 0x280c140c4a70876) (w 0x26c09682838652 0x26c1418767003e 0xdbc1ac409b803e 0x2e2c04d412d85ea))) (q (q (w 0xd7c566429b81c2 0x280c01a809a856f 0xa6c0708b4f086a 0x1e6c01ac01f0136) (w 0x11fc27087268137 0x15c455380d28537 0x178405388c100be 0x17e0f482bd0672)) (q (w 0x9243e583dd0191 0x1d0c464800d0fe2 0x26c01a847f0536 0x1fc2064c0350eea) (w 0x9c0c042c1806a 0x341ee85670cb6 0x7c064809b03ce 0x2e2c01a87cb0582)))) (q (q (q (w 0x1724116402781c2 0x10640a8845d0303 0x1ff41898653157e 0xf5412489d900fe) (w 0x79e526840d0722 0x9c162c0350e85 0x26c0f3800d044e 0x7c06482c1004e)) (q (w 0xd456d80350f96 0xd43ba402781c2 0x1574013c0270193 0x10c40cf848e83cf) (w 0xd414d419f885e 0x1b4c2058c0c8537 0xbd41ae80330eba 0x10d421d84a70166))) (q (q (w 0x7c04d8027006a 0x14cc0c942c183ce 0xfc05080331276 0x1c9c369815b0792) (w 0x26c01a80b30eba 0xa6c160865703ce 0x56e01a8775003e 0x18a40c9c4350cad)) (q (w 0x9c00f829b02b6 0xa6e01f858482b7 0xb12160c48b0f61 0xd43ae42c582b6) (w 0xb8612487f085b3 0xb641708c650fe5 0x232400682c50116 0xd40f3809b08fe))))) (q (q (q (q (w 0x29340cf82c085b3 0x1d7405086d2833f 0xbc2050c0b31016 0x2c3c1e385fd07c2) (w 0x4d400483790132 0x235404f831d0822 0x1784405859d1182 0x1fc43f98c89050e)) (q (w 0xb8405084350eba 0xb140cf800d0116 0xd400f81e705b2 0x26e064809b004e) (w 0x23942f0865500c5 0x172c46084fb050e 0x1fc434f8bc10fe6 0x34045810105c2))) (q (q (w 0x15740ad8943002a 0x1dd401a80270136 0x64c5a74063806a 0x9c04d806301c2) (w 0x9e3ad801f803e 0x196a031c1cd0239 0x1d04124809b9032 0x7c3e487eb0b7e)) (q (w 0x3260a0856e8143 0x22ac47284fd0829 0xa1c2f085e30ba6 0x7c2ae87ec8203) (w 0x10d4501411d8142 0x23604682ba8283 0x299a0adc5b10fd5 0x2b3c04685e5103e)))) (q (q (q (w 0x13ec3ad828702b6 0x56e00f811d0fd6 0x56c0c9c01f0ee5 0x14942bb814e82b7) (w 0xb0658681ac83cf 0x81c0e381cb03d9 0x17542f0841515aa 0x26a4408859f100e)) (q (w 0x2b3c0b38ad483db 0x17542f0841504d6 0x2ac143859f100e 0x94c20c854882cf) (w 0x6ac27a847b09f2 0x1754472826903c2 0x29d454e41ab8722 0x201c480861f080a))) (q (q (w 0x1a02103c41f0b3e 0x14440a74253813e 0xe0c1df852c84d3 0x102430386050946) (w 0x744f185690aea 0x207c13584250846 0x178c2f285d30452 0x8fc0038acf0bc2)) (q (w 0x220c11c88290c32 0x1c240f6807f02ce 0xa1c11282010fa6 0x92416540078156) (w 0x1fac05080070e82 0x9c0ad801f0f76 0x1a44414007823a 0x7604f80e30b4a))))))) (q (q (q (q (q (q (w 0x25c20b3c2531015 0x7603f806d003a 0xb3a0f6c0330b0d 0x7b2129c0e3013e) (w 0x2bc427a41ed813e 0x2b341cb8201085e 0x6aa00ec329003a 0x28520d5c173013e)) (q (w 0x6ac006859d03da 0x32242f085e3100e 0x1fac050801d0e82 0xa1c00387990fce) (w 0x7c013811d0a82 0x29ac4de400782b6 0x64a00ec41f0196 0x3845f84007800e))) (q (q (w 0x101c542854a804f 0x1c00f80268143 0x156c003c01f0ee6 0x9140e582be804f) (w 0x56e12e844a823b 0x73a0c9c87f0821 0x14ea0d5c165026a 0x6ac11741cb88f2)) (q (w 0x94a0d5c1e91782 0xfbc29a41cf907a 0x20fc22d41ed949a 0x194c20c83b508ba) (w 0x1fc52683d50ffa 0x1d0a129c39113b2 0xde4007425d81ba 0x5644b885fd0602)))) (q (q (q (w 0x22404f80990d7e 0x235407380e5181a 0xb04315861f09da 0x1bfc006825d0652) (w 0x114406e88e10e8e 0xebc17d8748801f 0x31bc05c80710d7e 0xcc12e83290b0e)) (q (w 0x3743a388e1001e 0x17d4553400f88a2 0xdf41818011066e 0xc541e2846108ba) (w 0x2c7422e4089904e 0x187c0018631104e 0x22c2288a53100e 0x2aba04cc00f001a))) (q (q (w 0xd8404f8acd0832 0xc19483310b0e 0x3c04580990066 0x3742d9400f801a) (w 0x566007894c8133 0x25bc366828b0b51 0x54c04f80b90b6e 0xf141bc8011082e)) (q (w 0x167c2ea808b104e 0x34c0b28135119e 0x2c5c52985a10af2 0x105a008c7c503d2) (w 0x139c1bc847309b6 0x420a9c32909d2 0x2c5c10787cf0a46 0x2b340a9828103d2))))) (q (q (q (q (w 0x294c2cf85d50c86 0x2b92008c32903d2 0x167c3e886cd0baa 0x285414082d106be) (w 0x161c637809f159a 0x56419480110066 0x34007809903d2 0x46001894c801f)) (q (w 0x73a007c00f0396 0x54e19482c107ba 0x1cbc045875d1692 0x374006800f0ec2) (w 0x293423f84a0801f 0x1ff41d64159801e 0x5641948c1f1366 0x5660078a4d05f2))) (q (q (w 0x67c23c82530f95 0x3e00781590892 0x187c06981650111 0x201c40f8579119e) (w 0x22c52989bf0b42 0x227c5a2408983d2 0x6ac01c85cf02b3 0x30c41174039814e)) (q (w 0x1e7a005c0090016 0x65429d40a794be 0x1cac2e88a7e833f 0x20bc2958c850cbe) (w 0x2b0c39a41ab88a2 0x26fa0e5c0dd001e 0x1ec0d541cf80f6 0x157c3ed81cf0066)))) (q (q (q (w 0x37439a81e90046 0x72c007879f033e 0x3c3a7800f0d0a 0x72e2b287928357) (w 0x21ca007c00f0356 0x3744708739069e 0x28520d5c45101c2 0x2c383805d0072)) (q (w 0x22c04482af0066 0xf7406d400b83d2 0x340d5800b124a 0x1922005c45101ba) (w 0x94275868702b2 0xe144ec803f06f2 0xe60118a4d07aa 0x25f445d803f062d))) (q (q (w 0x13ec3e04089949a 0x190c40884e70f86 0x8bc2e785cb0b4a 0x21b45ac8abf02a2) (w 0x1fc54380890962 0x7a4011855f0072 0x2324026847308fe 0x3c06e800b149a)) (q (w 0x1cb43b1400b88a2 0x1d843a982db0abe 0x2e228800f0016 0xc644ed82e70d39) (w 0x278430f83791156 0x157c3a4841f153a 0x1d0c47087390b82 0xe6228800f01ba)))))) (q (q (q (q (q (w 0x1fcc12f80af10c1 0xbbc4a4404d8f7a 0x1c1c3db86a90002 0x604586a70156) (w 0x134c34986730a59 0x17440f803f06ce 0x450a89cb0b42 0x157c02684790116)) (q (w 0x3c00680390046 0x84428340018016 0x167c023836303d6 0x51c430841f0196) (w 0x24941ee83d707b6 0xe4045855f0002 0x2c228800f001a 0x232423c80028003))) (q (q (w 0x1a7a000c00b0002 0x11e41fa88c90036 0x1d4c397875d05b6 0x37400580010ec2) (w 0x6228800f01c2 0x1e82005c0dd0e69 0x1e7c2af873713f6 0x4342800f0002)) (q (w 0x13b46218a148037 0xa5c00682f30c56 0x157c070879b0e6e 0x3c000801b0016) (w 0x7741f487ce8003 0x12a005c00d01d6 0x1fc405588c903d2 0x6e3de847f0eba)))) (q (q (q (w 0x5aa01cc5650f69 0x120423a83350742 0x9408a8abb060a 0x2ac1bf82af0c7a) (w 0x2c0f4808b0072 0x3c00080990036 0x1d0a005c0011692 0x20a00dc73b014a)) (q (w 0x1f3c42686ab049a 0x6c00687b50f96 0x37400780010016 0x11e44a6401b8aca) (w 0x2c000801b1192 0x1d7405287548037 0x2c000800f0036 0x2c00081ca8017))) (q (q (w 0x2e2d787928003 0x2ac3158ae105bd 0x2007c9cd08c2 0x6cc3aa40018ac6) (w 0xe62e880d28037 0x2b32016c02d0f95 0xb419482dd007a 0xd7c0968832807b)) (q (w 0x2b344c580478652 0xf4025c47f0652 0xf62b2800101c2 0x3272026cb130f69) (w 0x132c0bf84b3063e 0xfc2868525037e 0x250c00a800d03ae 0x2e5a02ec55f01ba))))) (q (q (q (q (w 0x109432485f30c1a 0x5b40838cbd197e 0x3842af805d04c6 0x9424080ab0116) (w 0x54006802d06fe 0x18cc06e894303d2 0x1341bf802508ea 0x7a400a800d01c2)) (q (w 0x13202ec0dd1286 0x174239812b01c2 0x34070801b03d2 0x3740008943002a) (w 0x15942b1803d0046 0x1e4c08186a48037 0x6e2b2801b0002 0x7ec169822109e5))) (q (q (w 0x14940ab814f08ee 0x157c01f81d70382 0xb4419856308f2 0x407a80e10046) (w 0x194015403d8036 0x55c1f582d30d66 0x158c2af83a7073a 0x3f40b6802303ae)) (q (w 0xf40ca87930f36 0x6c000801501ea 0xc3e540018aca 0x6e00087e68007) (w 0x10641c9824f0019 0x25c4019841306f2 0x20d43cc85870652 0x3743e487411242)))) (q (q (q (w 0x27c00d800101c2 0x24ac21b8acc8057 0x39401983310a9e 0x5fc13685d90b4a) (w 0x11f40f484b30976 0xbf4149403d8652 0xdb452080330ffe 0x1e6419483910a32)) (q (w 0x340458152807f 0xf42b187eb007e 0x43a08799031a 0xa243ff403d81ba) (w 0x201c30f87ed003a 0x1e642af8bd301c6 0xf43dd80dd0e82 0x6c000802b0f92))) (q (q (w 0x31ea00dc0010e4a 0x93a00dc01b0002 0x1d6a015c3790832 0x62b280010036) (w 0x6e05f8a4101d9 0x1bac33b82890df5 0xc8c1a287b0807b 0x21dc4fd403f97de)) (q (w 0x13656684190692 0x1be437a83290de6 0x1bb437d8563042e 0xa02ec55f0002) (w 0x1bca00dc05d0036 0x27ec1ea83dd0912 0x85c37c86fb1906 0x437685630abe)))))))) (q (q (q (q (q (q (w 0x1e6400dc0d90036 0x19600086e680bb 0xc2405f88fd01dd 0xea400689b10f3e) (w 0x158c00d80650abe 0x17600d879300ba 0x20e3d085e70f3d 0x1e443a7888d074e)) (q (w 0x6c02e855f0dce 0x1cdc17940898002 0x1e443ed8a828133 0x1d3c04c861f1266) (w 0x1742af8089001a 0x6c3c985630036 0x22600d879a80bb 0x266000801b0dcd))) (q (q (w 0x1fc2e8807b0459 0xbcc07681510c56 0x14f443f800d1656 0x6540cf855f0e6e) (w 0x26400d87990f26 0x6e044805d0ac6 0x6c02ec0010419 0x37402e401b81ba)) (q (w 0xb44096813080bb 0x6c3798acd087e 0x1be2044c3290002 0x1bec2b186f3009a) (w 0x437683290112 0x1be41ba89fa809b 0x157c37d85bd0ac6 0x13600086ed009a)))) (q (q (q (w 0x12cc5288347130d 0x27ea044c32910c6 0x2663b18761085a 0xca4020833f1599) (w 0x134057c1250046 0x93427f40cb8036 0x26206dc7c10d52 0x293440c40998dfa)) (q (w 0x235c3f640e187aa 0x22ac315857f0f76 0x3be31088e50c3e 0xa340778a431499) (w 0x283a081c3a701c2 0x173c30f80db1156 0x34426829f051a 0x2d0c01180410206))) (q (q (w 0x7b204cc3a70132 0x208c00680db87e6 0x40e3ad867d06ce 0x210c36880ef08bd) (w 0x145435440ef9686 0x2d0c4da83df0e36 0x1b2c35d852e820f 0x14040b2823c822b)) (q (w 0x15242608bc1045e 0x212404282670042 0x7a43e186a9051e 0x22ac3d38115141e) (w 0x173c2ec86490cda 0x41c146829f0c3e 0x7a407780db001a 0x2d0c01180410206))))) (q (q (q (q (w 0x494065855f0132 0x8600d804d0242 0x1f2400688bd01b5 0x179c31c87cf06fe) (w 0x1ed42af87d1124e 0x1d5436681e9015e 0x6c02681210042 0x1364c380228043)) (q (w 0x194010c0210005 0x20bc17d878e80cb 0x1f6c1d386850f3e 0x4842af874f0ac6) (w 0x6c0328125190a 0x8601087930042 0x2b1c12684cd12b1 0x1b443f688190d5e))) (q (q (w 0x1963f5875b1086 0x2140a8807b0301 0xbc36a851f0d4a 0x14f443f853b001a) (w 0x48403284790046 0x6c0008217024a 0x6e2b1855f0042 0x1e4c011887f0da9)) (q (w 0x400d86ed0f92 0x15f200dc0030042 0x5c43e1402186c2 0x38442640658d6e) (w 0x1fc401486b080f7 0x2660aa80228053 0x8a057c1850045 0x6f401140cb8312)))) (q (q (q (w 0x3be0e9802281c3 0x8a01dc03b0045 0x10401141038372 0x41e0da80228083) (w 0x8a08ac1570045 0x744011412183aa 0x4b625b8022824b 0x8a098c8bf0045)) (q (w 0x25b4011414792d6 0x556479802282a7 0x8a0abc50d0045 0x2424011415990de) (w 0x5ae59a802282cb 0x8a0b6c34d0045 0x23d40114171831e 0x61655c80228303))) (q (q (w 0x8a0c4c90d0045 0x2db4011418f865e 0x67e5df8022832b 0x8a0d5cbc30045) (w 0x18dc01141b38392 0x6e60fc8022836b 0x8a0c8c1910045 0x2e7c0114097812e)) (q (w 0x6fe2f68022837b 0x8a0e0c7f50045 0x2cfc01141c99132 0x73e4ad80228397) (w 0x8a0e8cbb90045 0x326c01141d3860e 0x75e5ba802283ab 0x8a0f5cb710045)))))) (q (q (q (q (q (w 0x2ffc01141ed91f6 0x83e226802283f3 0x8a108c3650045 0xe6c011404f809e) (w 0x4fe09f8022845b 0x8a017c02f0045 0x137c011423d8c9a 0x93e4ba8022849b)) (q (w 0x8a129c7710045 0x3cc01140cf819e 0x976345802281e7 0x8a121c2430045) (w 0x309c0114005800a 0x98e255802284bf 0x8a135c51b0045 0x70c011426d8bba))) (q (q (w 0xa0643680228387 0x8a144c4a50045 0x634011428b856a 0x25604a8022831b) (w 0x8a0ccc1990045 0x79c011428d8786 0x56e0ad802283cf 0x8a147cb890045)) (q (w 0xa6c011429389b2 0x8e1f28022852f 0x1bca00ac0150019 0x2514541429b8002) (w 0xad6087801a853f 0xb7214dc7990536 0x157c0018bbb0096 0x320c4fd8bba8097)))) (q (q (q (w 0x1bec1ee86e70096 0x5400086ed0df2 0x157c2b1829b0036 0x11e2025c2b50003) (w 0x6a14dc4730bf6 0x12c3c980010232 0x29642dd400180ba 0x62b280008037)) (q (w 0x1bca025c15111f1 0x466000805d800e 0x1f2215ac0010ee5 0x1f2204dc2490136) (w 0xad404d817b82f6 0x2d42c3409b8fd6 0x5fc10542bf8082 0x840acc58702b2))) (q (q (w 0x157404d40218662 0xb0609180d88417 0x109c00c42c58f32 0x1fb434686d114aa) (w 0x5643dd80d9024e 0x4ec2f085e30ba6 0x1e6402082c5121e 0x894000875b0ee6)) (q (w 0x43c08c809b0416 0x663f587990232 0x1204273409b8ab6 0x4d40644127890e) (w 0x294c0698a150012 0x32619482b68013 0x107c09ac4850671 0x1dcc14387bb106a))))) (q (q (q (q (w 0x1bcc16e87ed0002 0x11f404d87c90f32 0x133c38f41598eb6 0xa1c20f84850e3a) (w 0x285c0c0420b8fda 0x31942f0807f0ba6 0x1eea15bc287159e 0x1e64044820b8416)) (q (w 0x1d6c0ac87c90ee6 0x22623e809b0002 0xad20acc00104a9 0x1584044817b82f6) (w 0x66c36840898032 0x27c20c80e30726 0x1c2419481730f62 0xcc01541738fa6))) (q (q (w 0xca42c389710826 0x121444280568057 0x178430f824115aa 0x1684403880b119e) (w 0x34015809f01c6 0x1c243e98bd302e6 0x22410b8799050e 0x1f24105809b0fda)) (q (w 0x158404d875b056a 0x10b41d340898032 0x82c02082bf0042 0x1dcc3cc87ed050e) (w 0x26c00087c90eb6 0x852010c089044a 0x1584010408985de 0x45c540218032)))) (q (q (w 0x46c01d89ea8137 0x820b9c0f505d6 0x6600c856102f6 0x8650a809f0055) (w 0x214a0bdc2470771 0xac2cf809f0baa 0x1dec37d87d10042 0x1db40c1876a8337)) (w 0x218445884148307 0x42b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,15705309377),(2,8375664074963968802930),(3,136352328269855),(4,3457004807909685036328169793717562286308327455),(5,119860592787552),(6,1753174),(7,4422015933090062143772702359674894),(8,1917121),(9,9150643533480057020530),(10,704545),(11,309515236545769524621889232925),(12,129208052826167),(13,767592644287603506904402681881),(14,4198810400709563766922617561538582),(15,1117019714067316767),(16,5801351044659167882822575827714079),(17,4685689732003375055817991654735903),(18,34760233285631685872205855),(19,139101107339295),(20,12618689967773620682807),(21,4766908537162942745316768503562271),(22,15705309217),(23,9150625516333036781727),(24,8523359635189951357043),(26,9150643533478849101855),(27,581901642010853765505149542554),(28,130870463116266168224366623),(29,10671497359),(30,871585958027035499216826007582),(31,8523382168583600185458),(32,13892837519),(33,12550856818),(35,4766938252864292741016549305065505),(36,12215115830),(37,50474866843942231130456086),(38,114363102478495),(39,8523418181985845526698),(40,127005875159182),(42,281777395940179522902717084389051325669398),(43,67797768039999964398932169738355474454),(44,76170960720805032169447456),(45,123705729663121),(46,1117019164311503006),(47,156544345456591049029028168868616160411679),(48,1950089428668399638),(49,436899745752350737),(50,846827157241174755388594774071),(51,19109538921396585914690949577579896854),(55,1058472920723611831),(59,15503646784),(60,41210611604508805926315721856813498400),(61,136354475925593),(62,41210753660610542191288864793415860256),(65,623996740801224287915212202013),(67,172873631210643075452992063638485656434165257928433681),(68,113813010046991),(70,37783211994006760236449824),(73,1117021915707793522),(74,10671480848),(75,87971601793169),(76,12282306727),(77,123157785853985),(78,86446866914381592246091807),(80,7708172374925484602595248007774234),(82,1058472921126355058),(83,136353266999383),(87,15772000427),(89,1135012671697158205),(93,571983611118188938019704406047),(99,129208119943282),(100,1058466322848481437),(101,15772115115),(102,104576695600647841765367834),(103,14429937823),(104,41875225666774144392830268248814780438),(105,93695994163116321102151711),(106,623989487689375270816709279792),(107,12953542829),(108,13892845727),(109,1121523315238363278),(110,1581239),(111,1121520564580032626),(112,11812552870),(116,7748497303803239137394),(117,1058472921126330575),(119,12953460905),(121,9150625494889741410419),(123,12550774955),(124,864778000343892001),(127,105563720646689),(128,6510963002542203947807878729392159),(129,11476983951),(131,11879669903),(133,864776900026048537),(135,13892837409),(136,100615985537169),(137,102815948292238),(138,15503532199),(139,86871082803233),(140,136354878406814),(141,123158188490785),(142,1441187618577784864),(144,11879653521),(146,11879686289),(147,203417369485362),(148,9150598470542459920441),(149,34760233285634434651275295),(150,1058470171139219629),(151,129205167005838),(152,113813011087519),(154,20771520151431905769782627051394826266),(156,203417369329699),(157,11806461178467179749408),(158,136904701427881),(159,1117006519592108152),(160,1058469622188728477),(161,136902083854369),(163,12684992654),(165,871585958248666644077842006032),(166,614089292142457112030476132416),(167,12081004712),(169,11409891470),(170,129758144315579),(171,129206509478033),(172,123157785034785),(173,16711606441),(174,129205166882958),(175,29319808829438023770046493),(176,105563854987328),(178,127005405561001),(179,436958948710481234456654919306464085663766),(180,1035945575932575886),(181,12416532649),(182,1058470171877425339),(184,128655344214185),(185,1008926725940437025),(187,284753715345052498620337020950),(189,19647073935783407774810137),(190,106113476460577),(192,113810125045910),(193,304929226118578165891489679120082112077846),(194,113811803005087),(195,129205167038621),(196,127005875323022),(197,11474266657253639839758),(198,129208052883629),(199,8634112174271495790751),(200,136904701657257),(201,8671010167118389461106),(202,1053967119455453351),(203,14315123814493904920648),(204,136904835915959),(205,188590255558262299741444887228493273266273444159635488),(206,64475265903537215234865257122017591328),(207,1040449723772100767),(208,98967926169768),(209,129207784521915),(210,136904231338017),(211,5111707020012651614580096152895518),(213,1022419932166848682),(214,12987052816778924843040),(216,15503655095),(217,1121525515335049330),(218,129205167120538),(219,1117005963795636256),(220,846779545558401138),(221,96768433111182),(222,15772123323),(223,1058470169796780186),(224,69823362217045024662757491),(225,101716906524814),(228,113810192195738),(229,139103993348269),(231,129205167063182),(232,127005942538418),(233,842260001467932702),(234,986402130733817920),(235,127008761004201),(236,1035951072483721249),(237,8265006138415519318049),(238,8265123232001669980187),(241,777461104978174314382530895921),(242,120960977428594),(243,1058446529826791566),(245,134705946517685),(246,129205166882930),(247,9298167925029865488417),(248,6899906535768945041562),(250,34760011924706101771321366),(252,138554237534395),(253,12148170866),(255,128647222796319),(256,12282388594),(257,12550824050),(259,710642567847198789508945674266),(260,12885696545),(261,76170813119833593843507232),(262,12214255646),(263,127006143864982),(264,136355213959288),(265,8782592878151301594139630334378006),(266,2535526531840143661293822783258655),(267,10604134430),(268,29318849468124207614500886),(269,136354945843383),(270,13892722831),(273,1445708812605718545),(275,4464548962834684764192),(276,1032495794575179479632694444058),(277,4560672553392653797465530971283359852090621983),(278,16644530296),(280,27808651527870649867673622),(281,15906595021),(283,8634116675671562698867),(285,105565264421008),(286,1117019716348854414),(289,130872344585080843985477654),(293,1039917390181825225978125156382),(294,1040449725315408022),(295,127004935708817),(296,103371200875429273299779606),(297,1040449724308774976),(300,19647221500728248306376718),(301,116010759012502),(302,136904970092731),(303,1058472368820109454),(305,71032435610619940296704115),(306,129758144512187),(308,945857638117474418),(309,127005875232882),(310,13825958002),(314,1116958684124471319),(320,127006546411689),(321,1058472921126363343),(324,1008903634921177121),(325,127005875413142),(326,8523323604192969539728),(327,114363102445713),(328,50478224155869445255217178),(329,74961924225292790538575987),(331,1040451924674601105),(333,916146661986501892092209881143),(335,61481906586338495641332317799659790366),(336,76171477175660780352585842),(340,139100771557490),(341,614076294640216583453972627486),(342,14228750536),(343,284753715345052498620269723679),(344,5801348568476304855708753906556959),(346,15436562496),(347,4198852490671563435545028974796832),(352,123708950962333),(353,284754017687187867269845041178),(356,8302003222551797006486),(358,309521584070576447957808676896),(360,139103053766856),(362,1040455223410811022),(363,1396198901304148006),(366,1135036313882026191),(368,1117021354810875959),(369,70730425133784216629600288),(370,710615365687965782955581202463),(373,123158188392481),(383,70730646931632093518160014),(389,26296202859673312393682958),(390,14698111004),(391,986402131404865678),(392,995414828620832910),(397,12550840477),(400,1032495794575179479080858001434),(406,1053962723422486682),(412,284745856294081232413839851546),(413,136903762043084),(414,113813212414094),(420,1040453024387555530),(423,117659959279639),(424,128656753156112),(431,121510733349021),(436,8302003220902394904718),(437,102815746965618),(441,299616248522718419313334919194),(448,136354609979506),(451,1860019635412680746),(452,296757131670325759187838689644500419346461),(455,14295916658),(458,14430134386),(459,14698569842),(460,981904030141407347),(463,129206173704365),(465,129205167079578),(466,15200680102428179562528),(467,1277980),(468,127008291610783),(469,927847084743696443),(472,15100985398),(473,846816880043695580120248672326),(475,1135043461982658740),(477,1135036313881780394),(488,8523368653384993456151),(499,96721149830542548432846878),(506,8671010108833265868823),(507,123159866687693),(509,1121523315976560841),(510,75264229494205337833234615),(513,240188176272891670371462545434),(528,1139531116342476954),(532,124259512279154),(533,1670871199909281824),(540,8523382168583801094294),(546,106115557187752),(555,129204227285134),(561,309521584070535900715809177632),(566,1121530463204606041),(567,1062978720179241074),(570,2900067),(572,129208120270962),(573,15705358563),(574,15436898419),(575,15705333875),(577,15101182076),(578,4612122918172804653088),(582,1058472920723415154),(590,113255536582679),(598,124807925784691),(599,127005875388566),(607,76169411027718040785748122),(609,11812520078),(610,114855701297610190408613948),(611,37783174906860529969782809),(612,1058458625931321514),(613,138554371571884),(618,3288653839),(625,136903292002418),(626,1040445321497026649),(630,3547423),(631,69823103579780236181962784),(632,9003060573691461648498),(633,134155586650226),(634,134154512908402),(635,284745856257174233466464870422),(641,1121520563573293170),(642,537320986753730234229943689230),(644,15975272211238770434062),(645,103916399558813),(651,1135041810500321395),(659,8043744286519219970071),(663,284755528881373903497283780640),(664,124259512262770),(665,128655746531377),(669,136354610241650),(670,1058472920454783090),(673,136352328237113),(674,1117019716349010086),(678,284745856257169717222252421142),(679,1067469673812541582),(683,134705007009907),(684,1008911876157349921),(693,7505105637502890508614596360028190),(697,1013412731167154318),(700,3449143),(703,3547451),(704,37782916774058281973399612),(707,1058466322848104590),(708,12953460881),(710,968387731620356210),(715,1139526168338645106),(717,1008911880251736097),(718,299607786041985620508739362830),(722,3514655),(723,136903627563122),(725,3187043),(726,1121523315238363340),(738,869297544567668850),(745,3383611),(751,9150580471538992431218),(757,3547457),(763,1837523629186318408),(767,213860112490506),(768,134153036587122),(769,11806974655895244832800),(773,284755528881373903497283764246),(774,3514711),(776,1135035763588341853),(780,3514715),(787,554663031141388825649828298783),(790,284754017687192385712879280150),(791,129205234262170),(797,711654512695975969),(799,120410080764018),(800,2535600816705977789725482202652727),(802,3449203),(803,1053942378966736919),(807,106393737087166692446355488),(811,120960977182834),(813,4464548963384440586272),(817,1950094376806252576),(820,27808651527870649867649038),(821,128655344058510),(832,794823699591872109683300106262),(834,136353267064921),(840,1135041810500395123),(845,103366643630194),(868,130869429999517199419834399),(878,869298644481982494),(891,1139534962686836850),(898,9298140900131283918875),(905,1058472919582482546),(910,37782916774043986778521632),(911,309514329630138468605683433504),(916,123159665295449),(923,1135026966690013277),(936,8265123215508995792923),(943,16375799922),(974,103366643654770),(977,136354878382177),(979,1666451723256750181),(981,1135030264956944477),(1005,1135043459364593779),(1006,120960977199218),(1012,842273747041992818),(1015,1121511768352768114),(1019,1121499123700424818),(1022,127008023109787),(1023,15436210192),(1025,869297544567799922),(1026,113813011112078),(1027,3383583),(1029,19647258430245742634549270),(1030,7084391984306607366177),(1031,11437373169657520209951),(1032,10551947470165694996502),(1038,71284395073523871631597055878535258134),(1039,3449209),(1053,1121520566325100658),(1058,711647912471961630),(1062,136354475982937),(1064,123707340349597),(1068,1932094823784398922),(1076,981834202628743191),(1077,10738720910),(1080,309519467786282299260091490318),(1082,1008911880251637793),(1084,1013423728900579470),(1086,11843354666614263267366),(1087,129208119681138),(1092,2629947),(1097,19647258394216945615552526),(1099,1139513522008596634),(1101,1013397337870090382),(1103,3514721),(1104,2892097),(1108,37783211921949166198456352),(1109,3383643),(1110,102816485294234),(1111,2842939),(1115,29319845686888028388589600),(1117,1040449725382910154),(1120,3383607),(1122,2629943),(1123,19647073926779507122053142),(1124,1117019716349255887),(1129,26599578080260235488083990),(1130,3383639),(1133,10588822941716789379103),(1136,9150593984536427307062),(1137,284755528844462396549617623062),(1138,3416445),(1144,29319845722916825407553568),(1151,100616455315570),(1152,3416411),(1160,1035930179346112573),(1161,837705268711596087),(1164,19647110820264355939139598),(1165,8265123215508995563547),(1167,118761685950623),(1171,1135030266030686301),(1172,129206173802669),(1174,11843372698607441903648),(1178,3039553),(1179,37783211921949166198521888),(1180,102816753819802),(1185,12214255649),(1186,9298275992726473170974),(1190,15705055328),(1191,136343804387383),(1193,106390084357094681826557981),(1200,7084369466306188484638),(1203,116009215451293),(1208,1058466323049865370),(1213,9150566931048664883227),(1215,36574286156377732552253472),(1218,113811266027679),(1220,120410617782426),(1221,123155906789409),(1223,136352328261805),(1225,1139535512979595432),(1226,139098825392161),(1232,128657894588505),(1235,963872581348958266),(1236,309512515282083774287235506198),(1240,117661569392729),(1247,16926990841650492131688462),(1252,134702725243050),(1257,87421711687822),(1260,1040449725517127830),(1261,12765709902292852490266),(1263,1013413832088191132),(1269,986376289995956366),(1274,26599578080272879938953242),(1281,129207382008015),(1283,1445719259778662482),(1284,12617998509),(1286,37783211921949165929889821),(1290,10551929453568162258970),(1302,9298023808193931911324),(1305,11585118263981107462186),(1308,869297544366366874),(1310,128657222738009),(1312,129207314800791),(1314,85771571175457),(1317,123617277192009961460531234),(1318,127008090284239),(1321,10551929453568162258958),(1332,309521584070549411513952895005),(1342,1040455773166624934),(1352,1666526483470770226),(1359,36574286205931623916429337),(1360,12765561280206010277919),(1362,1058460275534569670),(1364,127008761258150),(1367,29319845686869884500394006),(1375,1044962121573064870),(1376,127008090284233),(1381,1445686270402904102),(1382,14765744330),(1383,11806479192865622130720),(1385,3689727158897085054986),(1386,11806479192865622065184),(1387,12617998506),(1408,12349530278),(1409,8265123235304366096417),(1413,129207784546474),(1416,120960977641626),(1419,26296202859679909463449614),(1428,981871590654828571),(1432,102816753819818),(1435,139100771688618),(1441,1135026963334570077),(1443,118208238706845),(1447,105563720744993),(1448,103366643630231),(1450,85766269313055),(1458,1058472916629209118),(1459,126453501403185),(1463,9298167934925336166493),(1465,29319845686888028321480733),(1473,27808651527870649867649046),(1477,123158188507169),(1478,127558852591799),(1479,86871888109601),(1480,1135036313881641130),(1486,856730677555863171586124382323),(1494,124806650757288),(1496,103367622207080622914215958),(1501,127004197142558),(1504,11437499272096421175318),(1506,1139513522210095258),(1509,981890277923299383),(1512,963872585442344983),(1514,11812552846),(1517,136355145785399),(1520,529900603209179353420405145614),(1525,102815948218510),(1533,11806956639297712128032),(1553,1053962173465280654),(1561,12765664862997775466522),(1562,11409866894),(1563,864791189852258327),(1564,129205166981262),(1566,12765664863547799822362),(1572,1585320401322639377),(1585,9150449851754554531870),(1586,309519768837001462063827255318),(1591,1058466322848489614),(1596,26297162157928485549760526),(1599,309520072249192106574746091552),(1601,9298167939323516395550),(1602,123159127916625),(1604,96718677800160054364004384),(1609,2535585955985303143781221217329166),(1611,864777999537807390),(1612,15503646887),(1614,284753715308100463677694885914),(1618,1116979573369020446),(1632,127008761389254),(1634,106393737132202688451706912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d418f84bd0b01 0x22c0c142558976 0x21406841838dc6 0x1d54006869f134e) (w 0x91c042806081a3 0x1f4403286b70c1e 0x1860f480010ef6 0x1a8461b83df0c15)) (q (w 0x67419985fe80cb 0x100422f81270272 0x227c32285e10cca 0x175c2e980ad0c32) (w 0x5fc13382c30bb2 0x107c032828704aa 0x1843b140ad86fe 0x34c26a8ad480c3))) (q (q (w 0x16942bc85e114a6 0x34e2ec85d70ba6 0x49e123808518c9 0x4e615d88c5101d) (w 0x1f6000807d0e95 0xaaa0cec1d50dc5 0x75637c86ed07ba 0x75402080bf0b0d)) (q (w 0xca45668349001a 0xaae15586ec84ab 0xf5415580910499 0x1544714091949a) (w 0x14bc2a186a1186e 0x1de43b6876b07ba 0x15602082250e06 0x942126c2270f81)))) (q (q (q (w 0x2f042e7860d103a 0x47c058818100fe 0x342a1884d01b2 0x9343da4251844a) (w 0xa1426b8338849b 0x139436b897b00f2 0x34126837f0002 0x57c11386d680f3)) (q (w 0x34126837f00f2 0x1b343a8837280f3 0x15412880790f9e 0x1f412a800d03aa) (w 0x41128019006a 0x6401a82250122 0x1a143c940558002 0x1e4c3cf82490cb6))) (q (q (w 0x15600080550ece 0x3ac00080350dcd 0x48c5a340798032 0xe9c041879080fb) (w 0xea42ae874f00fa 0x15400c80eb00f2 0xa7c49a8c8880f3 0x504375855d0df6)) (q (w 0x1ae203ec6f9001a 0x1f41418b2906e6 0x1be437086e30dce 0x1540008019006a) (w 0x157402a407d80f2 0x20c1c487628107 0x1d3c16086c10506 0x1d8403e80550032))))) (q (q (q (q (w 0x18b2041c0010e96 0xa0c1f1876b00ce 0x1d9c3508c370d86 0x1de40b081230252) (w 0x1042033c225001a 0x48c21a80b512ce 0x1b1c24e84f68123 0x24405ac79f0492)) (q (w 0x120a094c00d0506 0x3643cf80a708c6 0x2142a640a78246 0xdca0afc6a90d96) (w 0x2140c08697013e 0x18345d8422780fe 0x2f0427b85cf0d2e 0x13da0afc15f044e))) (q (q (w 0x2d40af86d704ea 0x19c094894f014e 0x400c807d0106 0x15603c800d00aa) (w 0xae2023c0471405 0x5fc0e282671112 0x152033cc350986 0x92a03cc0011716)) (q (w 0xa7c14386410c8a 0x1bac2ae86f90df6 0x1be44b080150282 0x2d3c37386e3044a) (w 0x6401a86e100f2 0x1e4a03cc0550002 0x20e000807d8412 0x15407a807901b2)))) (q (q (q (w 0x1f6c54f86a4814f 0x1e7c04887910aba 0xe9c08686a48123 0x58404880f501b2) (w 0x403c80d9014e 0x15602a801501ea 0x53c00980730ded 0x11e40e5802f022a)) (q (w 0xd429e8b648027 0x4c00c80550002 0x64000803516ca 0x14ec052401380aa) (w 0x6402a84790ace 0x1aaa009c0010026 0x43b681dd02f6 0x4a017c75503d2))) (q (q (w 0x131c35240358ab6 0x1d3c1d486e70ece 0x1e600080558f42 0x6400985ad006a) (w 0x1b840ed80208123 0xaf2010c7550002 0x2e422f80b309ae 0x201c01585e10c3e)) (q (w 0x1d2c01086e103b6 0x602010c7550002 0x5c18640a5817e 0x1c0c3b786e30056) (w 0x12142e983a4814f 0x29e053828704ce 0x1bb414380d304cd 0x7a40cd80a70eda)))))) (q (q (q (q (q (w 0x11e023859a814f 0x10640528021014e 0x12e40bf8acd1482 0x6401a80010652) (w 0x17c3ca81e2814f 0x4e41338245026e 0xa1c0f4810901a6 0x2fe09386a4816b)) (q (w 0x1d9c05a86e702e6 0x29c3c987a10e9e 0x29e00680350002 0x24601a84cb0122) (w 0xc9c5668349014d 0x6205ac0190122 0x2d4053803500f2 0xaf203cc0910466))) (q (q (w 0xd8c26b85f71496 0x14bc22f83db07ae 0x824048c41f023a 0x186c45585eb0c3e) (w 0x1d4c20f837f0802 0x1d5c3a587550ec6 0x29e01a80010e02 0x327205ac1830ef5)) (q (w 0x34e37d87c30e0a 0x24637586db0121 0x1bb2004c1c70011 0x2b5412280090122) (w 0x19142f087a7159e 0x174c2d2889f0af2 0xa1c13385d90bae 0xd400080b501a6)))) (q (q (q (w 0x2600680a703d2 0x2463b680ad0ed5 0x152c0a589d3124d 0x2b5426884d7039a) (w 0x174c44f85e10cca 0x24414382670bb2 0x81400480610082 0x2e440c8817f029e)) (q (w 0x6401a80130002 0x89400680a703d2 0x4ac3e1400980f2 0x121402f40918df6) (w 0x183c315822b00ae 0x4e41098241048a 0x1edc37587070a4e 0xa1c0f48225001a))) (q (q (w 0xa6c242842a80af 0xa1c0068057083e 0x1bb410a87b480bf 0x3405a809100be) (w 0xd7202fc47303d2 0x54c0ef8053092e 0x1044c2886b186a 0x400484b100be)) (q (w 0xc7c0538019006a 0x99a004c079001a 0x320c1438401115e 0x7a464e80ab0dc6) (w 0x320c42c40ad86fe 0x11cc14d80250c92 0xdfc056817f096a 0x3640f48b0303de))))) (q (q (q (q (w 0xc7c053800901ea 0x6403c80350002 0x2241e34009801a 0x187c27688d514a6) (w 0x2b4c1b1845f0c56 0x2260458b830152 0x642d6803501a1 0x130a054c1590026)) (q (w 0x201424b837700a6 0x4c4020804d01b2 0x1b8c2bf8a32809b 0xdfc14d80250c96) (w 0x134048805f1606 0x11cc0bf80a903d2 0x3400484b30972 0x6400980010b5a))) (q (q (w 0x2601a84cb00f2 0x1cdc1d580ab0269 0x1e4c3d087670dce 0xd43a780010f22) (w 0x2b0448f82ac804b 0x2fc006404d8676 0x1e843b3804d00a7 0x4c000874f004a)) (q (w 0x2401a80790032 0x26000800900fa 0x19f420f891300c5 0x1d2c3aa87630ea6) (w 0x69c376404d8002 0xdfc63c405f8002 0xcc1b0800e8153 0x36c45d802f07aa)))) (q (q (q (w 0x4c00c8225149a 0x1f0c02b87b4801f 0x1f8c0438694805f 0x2d401782150e1e) (w 0x402f800f001a 0xc94009851d0032 0x240ab804d03d2 0x14fa02bc03500f2)) (q (w 0x8ec0ba851707ee 0x124424b84c303be 0x4c40ab80010966 0xb9c020854f01b6) (w 0xd40098057064a 0x55c17580190012 0x2b2a004c0090002 0x91c03382bb02a2))) (q (q (w 0x1c7a02bc03b0d4a 0xa1c02b8c85090a 0x1e443c987a10e6e 0x1e8202bc1e904a6) (w 0x15c0068767017e 0x64000874f004a 0x43b34025806a 0x2403e802480af)) (q (w 0x1b0a004c0790002 0x7a401580170172 0x1dbc3b6877b033a 0xd4000874b0e06) (w 0x8601a8020802f 0x22c05c82190db1 0x1212015c6fb0056 0xae015871d050e))))))) (q (q (q (q (q (q (w 0x22c2a582130cdd 0x1f143e886ed050e 0x5c01081e90056 0x2614566800d0832) (w 0x13241cf84bd0b5a 0x4c00c83290972 0x5e00480af006a 0xc94007c00f00bd)) (q (w 0x642d6825302ae 0x1d2c00b80350026 0x19400640218002 0x1dec3b5841f0042) (w 0xd411280010eda 0xc7c0444021802e 0x14bc05383db07ae 0x16b4370800d06fe))) (q (q (w 0x107c0928157130a 0x1d543b18753009a 0x4c00c87010eae 0x5c00480af006a) (w 0x8741aa800e8057 0x36c2d68aa50082 0xd4009801905f2 0x65a007c02b002e)) (q (w 0x22c2d58b8307b6 0xdfc23a80ab055e 0x1f8c3e180910df6 0x854017404d83d2) (w 0x115a017c00d03d2 0x13401781a7043a 0xac010800d0012 0x401a8017001e)))) (q (q (q (w 0x1f4401786ec809b 0x8400b8035009a 0x602017c00f0056 0x178404f88c105ae) (w 0x7140a88ad50672 0x1844c28c35050e 0x3c006802f0082 0x5c010802b03d2)) (q (w 0x3e0048035015e 0x400c803500aa 0x1d3c3b387a100a6 0x940008035001e) (w 0x5cc023400f801e 0x5e00780190002 0x5cc373402180ae 0x401087930212))) (q (q (w 0xe200bc017001e 0x2a840dd861b02a2 0x21d414486e3043a 0x1dac06c841f06fe) (w 0x43a5876d0ef6 0x3c00a80f5006a 0x8600480af002e 0x22c0ee804b0375)) (q (w 0x21d414486ed043a 0x56405780150002 0x15643e8828701b2 0x4010815903d2) (w 0x3c07a8009006a 0x20c0074009802e 0x2600985610012 0xab2007c38f1075))))) (q (q (q (q (w 0x6cc0078503025a 0x4c007c47907f6 0x1c7200ac0190012 0x106423784bd090a) (w 0x14c40a78193015e 0x1e4c3d08287072e 0x1d3c3b381b308f2 0x24009855b002a)) (q (w 0x204200bc0010032 0x2c3c887a105ca 0x156c0008767002e 0x543a783f50026) (w 0x2e00c80091776 0x23c200bc0150e9d 0x1f7420c84850e52 0x863d082870f26))) (q (q (w 0x2bc195834108dd 0x14f401085030e26 0x40d980170ece 0x6400984790ab6) (w 0x158400a800b0012 0x5604d800b8026 0x5443f809705d5 0x3d400480190002)) (q (w 0x2600985610016 0x2e00080071289 0x4e37d828707cd 0x400ac561000d) (w 0x6600487e6802f 0x8600480010ee9 0x232400682e30fe1 0x64004879b08fe)))) (q (q (q (w 0x1ef409189ea804b 0x2142a681770da6 0x3412486b1147a 0x232437a8041004a) (w 0x11fc000801f0fe2 0x1d743cd80210032 0x1bd200fc55b0012 0x1e6c06c8001004e)) (q (w 0x7e004801f01ea 0x1fcc37a84c70d61 0x243ba875d003e 0x91c35840258002) (w 0x1fcc012879b056e 0x1d740008775003e 0x5437a40258012 0x19aa00ac001005a))) (q (q (w 0x724078809f0522 0xa1c0f480150082 0x1e6c3f9875d0eea 0x400f802501ea) (w 0x10406d401f8012 0x9e004875c804b 0x1fc412484ef0f95 0x6400480210f36)) (q (w 0x156c015c009005a 0xd60008566805f 0xe6004802f0fe5 0x91c04089a90f79) (w 0x94358803f0dea 0x2b3a012c79b0b5a 0xe9201fc28702ce 0xac43088807090a)))))) (q (q (q (q (q (w 0xa1c00482250002 0x1ac4123803e808f 0xbc04580471342 0x6401c8025001a) (w 0x7c013802b0042 0x133c5b9402f8012 0xa1c21684850e3a 0x47c29988c6807f)) (q (w 0x19ac06c808502a2 0x10401f86d30d62 0x94006802f1776 0xac013801f0002) (w 0x1e6c01c80190042 0x7e00487cb0012 0x7e00f80090059 0x6c29640258aba))) (q (q (w 0x3451e86b10052 0x230446a881f0037 0x322416a85e10bca 0x1e6c3f987f10082) (w 0x1c00c82e10dea 0x8400f80270002 0x7c2b08009004a 0x7e00480150033)) (q (w 0x3d400480d90f35 0x195a004c01f0032 0x1e8c3e4401986be 0x2408c8049003f) (w 0x9600487408043 0x122013c0b10301 0x329427740298012 0x1c37c86e30dda)))) (q (q (q (w 0x142015c0210002 0x104014802f811e 0x53a010c0210056 0x2f5411c80af03e6) (w 0x740e2823f00fe 0x4040198ad5159e 0x1eec143841f1926 0x1bcc3ad87730fda)) (q (w 0x11f416e815b0002 0x1f2401280210ab6 0x95c0f38132803b 0x23c0788027030a) (w 0x740208025004f 0x8200ec0210002 0x743f3402b8ab6 0xe604780a4803b))) (q (q (w 0x1d6c15a820b0f91 0x156c2d381690652 0x1f9c0128021003a 0xe5c3f78238808f) (w 0x10a2024c2011482 0x1eea024c04908f6 0x1f2415a87ed10e2 0x12402f80330eb6)) (q (w 0x8400e80250ab6 0xa4012c047043a 0x1040008026808f 0x9c2c6818e804f) (w 0x7401280470072 0xfc3a4401d8042 0x31bc06482d10d7e 0x1d22012c329159a))))) (q (q (q (q (w 0x1afc2f5843f15aa 0x193c0e682590c56 0x94019821d0cf6 0x1cec1948acd0832) (w 0x40456a40258e86 0x1d24143841f090a 0x1b7c01287390056 0x4398872f0e76)) (q (w 0x95c0d840258012 0x56c0c484c30342 0x96c4ec40279932 0x73448c807f17a2) (w 0x2afa023c6e10cfa 0x32645268a7d07fa 0x246401188688093 0x53c05780e1038a))) (q (q (w 0x17c01980771932 0x11c024800d00de 0x8740d8823f04ae 0x56c03b80270066) (w 0x8400e80251932 0x66424d40238056 0x3264011802b88fe 0x8e010801d004a)) (q (w 0x8c02080270052 0x1d0a011c021003a 0x8400e8023001e 0x5c407440258012) (w 0x4100839703a2 0x3264007866a808f 0x84011801d004a 0x178456787f28093)))) (q (q (q (w 0x8fc03f80e7100e 0x17c10081d1095e 0x1d740248033043a 0x156c007804700ee) (w 0x7401280210046 0x126020866a808f 0x9464c800f008e 0x3e010801d0046)) (q (w 0x2e2a00ec08f01e1 0x3e0078001021e 0x5e004820d002e 0x8608c8561001d) (w 0xb22011c56100b9 0x198c30d402586d2 0x5a418f8c3316ce 0x24440388025001a))) (q (q (w 0xe400087730f76 0x3c02d80411136 0x5c0478181013e 0x5bc13440258042) (w 0x61447f8071131e 0x23c0c080250ac2 0x3c00080170042 0x76020801c8043)) (q (w 0x8407a89430046 0x8600780090002 0x281a011c2ff1845 0x11cc375801306fe) (w 0x1bc00586e10526 0x400380930436 0x3ac006855d00ee 0x15840108017001e)))))))) (q (q (q (q (q (q (q (w 0x104017400b801e 0x2e00b80210016 0x2c00080070de9 0x2c024800f0ac2) (w 0x2e01080171932 0x15840498293022d 0x1dc07a800f003a 0x84004800b1286)) (q (w 0x3c00a800a801f 0x250c64c800f0092 0x2e00480210016 0x1b9a007c39509c5) (w 0x1e0058001000e 0x5601a80138ab6 0x5e00580090e69 0x2e3200ec00b00ad))) (q (q (w 0x2c0cc80b9006e 0xa2c0e0814e8043 0x9664c800b051a 0x38c04f89b10d01) (w 0x84006802500fe 0x2fec36385e1100e 0x1e44143815b007e 0x1e643a786e70176)) (q (w 0x743d087930016 0x4c0058015002e 0x2ec2468790802b 0x1e843a786e70f32) (w 0x4c00a8017003a 0x4e005879b0016 0x5600e800b036d 0x18a00bc0290025)))) (q (q (q (w 0x67c39b8095047e 0x2c3cc83a9004e 0x5c2ad801d0026 0x88c5fd4021802a) (w 0x9c1438729012a 0x843a787990f42 0x74009800b0ab6 0x1e62009c017002a)) (q (w 0x4c3c940158016 0xe1c3a740138016 0x15740598bfb0bc2 0x784130816b02fe) (w 0x6c404784af0516 0x214403b800b0002 0x4c0038029002a 0x2e2c005c0130ac2))) (q (q (w 0x417540138002 0x214452240178016 0x444000811a803b 0x240058943000e) (w 0x84047805a8043 0x240058943000e 0x1da00bc0170043 0x540108017003a)) (q (w 0x240058943000e 0x1c2b08012800f 0xbac088811a8027 0x158400489430002) (w 0x600580070026 0x1e522810b0d41 0x11f400083290c7d 0x2600083290346))))) (q (q (q (q (w 0x3f40e9400b8f32 0x2009c0010c76 0xa64000401583ee 0x761518000802f) (w 0x2010c0cb0001 0x30c00040258406 0xa60608000804f 0x2017c2730001)) (q (w 0xa740004035817a 0xe605b8000806f 0x201fc2770001 0x9e4000404784f6) (w 0x12e13e80008093 0x2026c0f70001 0xa9c000405184de 0x156152800080a7))) (q (q (w 0x202bc2710001 0x554000405b9392 0x17e2b9800080bb 0x2030c36b0001) (w 0x37c000406395ae 0x19e0b6800080cb 0x2037c6010001 0x44c00040779872)) (q (w 0x1f649c800080f3 0x2040cb310001 0x7c4000408396a2 0x21e2228000810b) (w 0x2044c6dd0001 0x2824000408f978a 0x24e0d580008123 0x204ac31b0001)))) (q (q (q (w 0x2fac000409b83ca 0x29e0da8000814b 0x2055c80d0001 0x6e400040ad8f3a) (w 0x2c625f8000815f 0x2059c7e90001 0x18bc00040b5837a 0x2e61d18000816f)) (q (w 0x205dc1bf0001 0x142c00040bd8fee 0x30651c8000817f 0x2061c2650001) (w 0x180c00040c9825e 0x34606b80008197 0x2021c0430001 0x73c00040d39326))) (q (q (w 0x3660fe800081af 0x206fcb370001 0x171400040e783a6 0x3ae401800081d3) (w 0x2078c1eb0001 0x7e400040f783da 0x406107800081fb 0x2084c2110001)) (q (w 0x13c000410b8702 0x4364568000809f 0x2087c22d0001 0xaa40004111827e) (w 0x45e34d80008227 0x2067c0cf0001 0xc400040f381e6 0x46612e80008063)))))) (q (q (q (q (q (w 0x2063c0c70001 0x97c0004005800a 0x4760ae80008237 0x204ec09d0001) (w 0x98c000411f830e 0x49613680008247 0x53a000c8970001 0x43403c812782a6)) (q (w 0x2e00587e680f3 0x1b8a062c0c50025 0x13b415e8731142a 0x154c06141298bd6) (w 0x4ae3f3847d016e 0x4ac096c0fd0fcd 0x44c2cd412b88fa 0x843f3412f8abe))) (q (q (w 0x4ac09ac0610263 0x394019811a8257 0x32c2f08807026f 0x1bcc3a087730492) (w 0x44404f80fd0abe 0x4ac09887e708fa 0x187c62487fe827f 0x2d0c04480e5100e)) (q (w 0x49c0198039016a 0x2c075855f031a 0x1ec32d4141813e 0x4443a087730492) (w 0x4ac098813f0282 0x4fe012803e80f7 0x4b203dc07b0fcd 0x50623e81d90abe)))) (q (q (q (w 0x4fc05580371315 0x4ac098807b0282 0x156c03dc7c90f32 0x2ac23e812c8157) (w 0x4c61038136825b 0xc7c1b387ff06b5 0x2abc480836113b6 0x3450a808b0b3e)) (q (w 0x1fb43dd841f0262 0x1a404f86f30e82 0x2ac005802100c2 0x6943cc87e7025a) (w 0x19a03dc7c900f6 0x7c03d408b88fa 0x2ae10e80a4803f 0x4b623e81190fcd))) (q (q (w 0x40c0a782571601 0x7a098c15b009a 0x14c048401f825a 0x7c0214053829e) (w 0x154c265401f80f6 0x2ec58580c3016e 0x11f43f380290042 0x10408d407b803e)) (q (w 0x1ec045c7e70116 0xa409a407b803e 0x2ee12480ca8053 0x1ec00f803501ed) (w 0x474011407b8fce 0x1f9a011c0cf0082 0x7c01a807b014e 0x11f42ae80fc803f))))) (q (q (q (q (w 0x32e2ae801e80f7 0x1ee00f807b0fcd 0x12413f813b0761 0x1ee03d80f68237) (w 0x3de3a080bb0ee5 0x4b6095809f026d 0x28401b84270da1 0x843dd87ed01ee)) (q (w 0x240447285e104fe 0x27c096859f100e 0x8408880090256 0x1bcc01080630196) (w 0x2d3a004c7990fce 0x7c2b280378072 0x3fa004c07b0012 0x243f3407b8242))) (q (q (w 0x32e10e80fe8013 0x2600f85610011 0x2e004800b0115 0x2e00580290011) (w 0x2c00480350045 0x5ac11a40098f32 0x74034814f0132 0x6bc07e8021007e)) (q (w 0x30c06c80a7007e 0x84004804308fa 0xc3ba40098fce 0x343a187f105c6) (w 0x2e423f80091192 0x1dd2001c0b9005a 0x3041d3400b85c6 0xa00fc7cb018a)))) (q (q (q (w 0x13344bf40238aca 0x1fcc12484fb011a 0x15743a187750fe2 0xa605c804904fe) (w 0x1b4c13f80a31015 0xa2000c0010092 0x8f2011c0030046 0x1bd408a810506a2)) (q (w 0x1dd45c78095029e 0x2e423f8565009a 0xe00180230012 0x8e04d83970bbd) (w 0x2afc1ca83b709e1 0x14243a14029949a 0xa400681ad0c56 0xcc0878023124e))) (q (q (w 0xb1c04481950986 0x157c3e580e90182 0x8e08580490172 0x1ef43ba82490001) (w 0x7543a187f10c8e 0x13d404d8395001a 0x8c2b385510aaa 0x159a000c0490172)) (q (w 0x2e4000812f003e 0xfb415040018012 0x6a00fca4d072a 0x1784307865f1182) (w 0x1dd4124811b0d92 0x2e41d882170fe2 0x157400f800d0aca 0x7fc3ba401b8092))))))) (q (q (q (q (q (q (w 0x42b2801b042e 0x13405c80090006 0x602580b90f36 0x130c0198bdb137d) (w 0x540a7811501de 0x343a186f50c8e 0x13400081e11192 0x1e6c010847f0012)) (q (w 0xe00080250042 0x454077854505a5 0x1340048015029e 0x11fc012401b80a2) (w 0x8400180f50036 0x2a43a140038002 0xbbc210801b8f7a 0x127c55481d50066))) (q (q (w 0x34001855d047a 0x1cc010847f1192 0x400a814f022a 0x2a4200fc009009a) (w 0x90c525864b0c6a 0x13ec38587d70272 0x191c3ba87f30492 0x7c3a187f10dea)) (q (w 0x540a78163022a 0x78400488c9001a 0x11fc0018001009a 0x843cd401f8042) (w 0x8400f879a8047 0x454065823c803f 0x1340048015029e 0x7c3cd802108fe)))) (q (q (q (w 0x9400180010042 0x3440a740038002 0x24140810d003f 0x224a028c0030053) (w 0x340ea814d069e 0x1144ec855d0113 0x14c0b281c50242 0x47401980510012)) (q (w 0x43403980b704fe 0x14e000800300d6 0x1ce433d81cd14d1 0x2832045c7310e92) (w 0x150c58b408d884e 0x4ec49a856a8133 0xec404c86e30df6 0x25c44ec800d0ace))) (q (q (w 0x474019810903c2 0x1ac03980b704fe 0xf4c2a18be08133 0x53c0d480e1092e) (w 0x2dc08e803303c2 0x3f4035810d00e6 0xc02880530132 0x59204dc0090002)) (q (w 0x11404d80a98242 0x2408e80530132 0x602880030002 0x1bd43a1859d0ee9) (w 0x11c03c827f0066 0x24464800d0222 0x423f80510006 0x37c086814e80a7))))) (q (q (q (q (w 0x4029879a8133 0x87402a80f88003 0x11c0868079029e 0x14e001800100a2) (w 0x4345d6811f169d 0x39a04cc09901fa 0x1143ba805516aa 0x11c0868079029e)) (q (w 0x14400180530132 0x1ec0b240538002 0x24028800100a6 0x600180610006) (w 0x254a001c281010d 0x1dec361876d0c3e 0x146529859d100e 0x238439d842d0599))) (q (q (w 0x14e3a387490d7e 0x8426184951845 0x1ae4213893680f7 0x318c37586fb128a) (w 0x92418540878dc6 0x3400587428133 0x11fc464800b8aba 0x26e004855f0042)) (q (w 0x1ef41bf84271705 0x306006834f0fe6 0x1ef4061c9010199 0x31650a859f0fe6) (w 0xe9c060c0c10de9 0xe4013809b0197 0x11fc00488c90fe2 0x26e000809f0042)))) (q (q (q (w 0x2e3f8855f0015 0x26e010809b0f35 0x1dd4073c0211299 0xe9c00986f501f6) (w 0x404d80210072 0xa54190859e8137 0x1dd43f987bd142a 0x1bea074c0210e86)) (q (w 0x1b8c63186eb011a 0x13e42cb801101d2 0x1c403783a7001a 0x27c05680270ffa) (w 0x84000802f00ae 0x492017c0090136 0x39a017c02f0136 0x2b45a783a70026))) (q (q (w 0x159400987ca80df 0x2365a78013874e 0xbc000805700dd 0x714044402f8136) (w 0x49c0a7803302ca 0x37c2af827f003a 0x22037c02f0012 0x157403740898ffa)) (q (w 0x4540b28179157e 0x2d406f801d029e 0x159a037c02f0012 0x8ec4ef409b8006) (w 0x30d4070821d0352 0x51c43c81de81bf 0x3343b540e781ae 0x167c2ce89010ef6)))))) (q (q (q (q (q (w 0xcc10e80e50116 0x37c08a84ad01ce 0x3404d8003010e 0x1bc1dd83a70112) (w 0x9c01c80b504fe 0x404f80090222 0x9c000406f805e 0x48402280c88113)) (q (w 0x21f405d408b82ca 0x54439a879f0ece 0x19c06980628137 0xbc037808b0112) (w 0x5c5d640bb8012 0x4ec3b3401781a2 0x39440385e10762 0x32661a8033021e))) (q (q (w 0x12b4034807107a5 0x21c04f85670192 0x19c004808b002e 0x4017803900de) (w 0x33605d808904fe 0xcc087805100a5 0x1460068c350192 0x43c39a80990ecd)) (q (w 0x2e72029c00d0066 0x35c0e281290c36 0x34028815100a6 0x9fc00b8087019a) (w 0xe40448067013e 0x4017806f0116 0xbc03180bb0012 0x11fc464800a80a3)))) (q (q (q (w 0x1d0a005c00900a2 0x2c1d386f5018a 0x24464800d0072 0x14423f8001013e) (w 0x2e028879b0112 0x1d2439c80c30d7d 0x146072830b0b3e 0x37c1b884ad051d)) (q (w 0x3f4001859b01f2 0x2401c8995016a 0xc01c80128007 0xdc000800b005e) (w 0x5f2001c00b0002 0x24c00b82d30b12 0x157c14080d101fa 0x401b80f50012))) (q (q (w 0xc3cd800b005e 0xa04075801e8007 0x21e42b3400b8012 0xfc279801d092e) (w 0x30d409381fb00b6 0x13d2009c0ab043a 0x9409f80710aa2 0x5e0008003005e)) (q (w 0x17843a1813b0ee9 0xcc13f80e5100e 0x1bd40888bd500c6 0x2c0638001013e) (w 0x76004802f0006 0x8ec09f81a913bd 0x4c00b8567003a 0xbc00580010072))))) (q (q (q (q (w 0xc09280090006 0x2c01c808c8017 0xc0048001018e 0x8406c804e8003) (w 0x24000821b08fe 0x1bd2000c0010086 0x16444940038036 0x22dc3e5400b8eea)) (q (w 0xe345b7877500b2 0xd7419e8361055a 0x126424f810300f6 0x2542b08563011e) (w 0x53c00a804904fe 0x41fd804d0322 0x4e010847f0012 0x14fc15683111621))) (q (q (w 0xc3c24a83530646 0x2a00bc0090986 0x1bd43d5853707a2 0xcc08183570936) (w 0x158c0478021002e 0x9fc03e80950ac2 0x53c00a80490442 0x41fd804d0322)) (q (w 0x246c46940178012 0x1fc30f845d0dea 0xe641d9807511aa 0xa00dc00d07aa) (w 0x6c29f807b0066 0xbe40068017124e 0x1584047801305de 0x88410f809500fa)))) (q (q (q (w 0x6440a780150092 0x24000802108fe 0xe010879b009a 0xaf2009c0a30189) (w 0x1fcc3ba87cb125a 0x23c14b838d16de 0x53c00a804904fe 0x4010847f0322)) (q (w 0x1ef200bc04d0012 0xe9c00b87430026 0x158404a823b0dea 0x23c06d800d0ac6) (w 0x1340c8814f002a 0x40018107038a 0x8c004802108fe 0x158404a859a8007))) (q (q (w 0x8423f8191029e 0x42b1804d0012 0x5601380038006 0xe9c06087fd0045) (w 0x842ad80150072 0x40048003013e 0x42b185611716 0x1bd4323800a8007)) (q (w 0x104420c803312e2 0x8fc5f0401580e6 0x113c24983b50a7e 0x2a40a780bf0382) (w 0x54196804501fa 0x262421c8557001a 0x1cc13f80330822 0x1e42b0806b03c2))))))))) (q (q (q (q (q (q (w 0xa4086804b008e 0xc00480010ab6 0x4e00986d2802b 0x53c00bc055008d) (w 0x331200dc2f9027a 0x23542f5861f057a 0x14fc1ea83b30c1e 0x17426582e70d22)) (q (w 0x5941778357038a 0x2fc049813d0952 0x47c2b0821d04fe 0x4642b1811d016e) (w 0x62c117401d8ab6 0x54401987430c8e 0x11a00fc0e117aa 0x7423f81d7017e))) (q (q (w 0x24000801b001a 0x27200dc0150006 0x28c334401d91b6 0x7600e873906fe) (w 0x1bb415e88a10079 0x54400e8c970dc6 0x249c4ec80e1001a 0xcc10e827f145a)) (q (w 0xe9c0f0807300d6 0x2e408e80b70ac2 0x24000855b0ac6 0x8e00d80150006) (w 0x2452682f91981 0x4c3de402f88fe 0x7a009c6f50e86 0x11c37a81e1145a)))) (q (q (q (w 0x342ad85630096 0x8c0018001005e 0x6e001810d0036 0x1e6c08f8123029d) (w 0x1b9a00fc01b002a 0x12b41e9800d003a 0x28b449380e102a2 0x1ac2b083a70066)) (q (w 0x47405b81e100e6 0x156c2b180fd0172 0x6c00a80030002 0x43400d879b003e) (w 0x2f2c32740158006 0x201c480861f1866 0x249c02880e50b3e 0xdfc42284028037))) (q (q (w 0x54400d86eb0dda 0x3418f80e10066 0x24a405581a9028e 0x158415989270ffa) (w 0x158c01c8063004e 0xc00480010ab6 0x5200dc015013e 0x4c006401d8072)) (q (w 0x6c013801d0ffa 0x5400480010ab6 0x14fc28286268027 0x35c07080330926) (w 0x156c2b089270ac6 0x124c23680d48037 0x87430d8077187a 0x4640e281df0252))))) (q (q (q (q (w 0x156c2b089270ac6 0x7d400d86ea803b 0x124c29f834f07aa 0x1ff4006801d01c2) (w 0x2042b0827f124e 0x156c08c80f1016a 0x27c00180090002 0x9c01c8149028a)) (q (w 0x32a009c0150026 0xe401380130ffa 0x27c00480010ab6 0x23940504013802a) (w 0xaf42f085e31156 0x1e843c98295090a 0x249c04f87670f22 0x156c2b18561074e))) (q (q (w 0x4c01380390f36 0xe0018001002a 0xc00085630285 0x87409084c28007) (w 0x71427c88a88027 0xde41ff84c309ea 0x183452983c70066 0xffc26240158b4a)) (q (w 0x130c0198c7906f2 0x17a433682bd038a 0x18441144015802a 0x5450a859f0f96) (w 0x1fcc3de86470eea 0x158c2b086f50e86 0xbe400c800d04fe 0xbbc08a855b05ea)))) (q (q (q (w 0xc0638001027a 0x9415981250012 0xc2b1855b022e 0x184000804d029e) (w 0x26844fa40158006 0x38c403861f0c9e 0x9c37a8927069e 0xbe400980ad001a)) (q (w 0x15c04f85610ab6 0xbbc00180c7022a 0x4940048001027a 0x54001804d029e) (w 0xfc01c82b2801b 0x42b1855b004a 0x6e02a80ac8027 0x249c37a834f0015))) (q (q (w 0x9fc0a38033004e 0x31c2b185610ab6 0x43fe80030036 0xc00980910012) (w 0xc092800d002a 0x31c0008561005a 0x1ef2005c0090006 0x249c37a834f0462)) (q (w 0x15842ad800f072e 0xe9c2718379018e 0x2c0328145000a 0x2f400480030002) (w 0x2e2c00180010016 0xe00085610ac6 0x2e405b80851459 0x56c070802b01ba)))))) (q (q (q (q (w 0x70c09880b30ab6 0x464c8b0104ae 0x402000c0030012 0x24001800100d2) (w 0xa401080108003 0x17c02081248007 0x3cc00181130ace 0x160008009009a)) (q (w 0x15443af81810249 0x9408b80050162 0x4004804d01e6 0x51c02340058006) (w 0x26c070400b8082 0x18c05c81a903c2 0x1406780310016 0x1e6c00480010006))) (q (q (w 0x1406780310016 0x1dd2006c0090002 0x3b403580b9148a 0x5c00680f5012e) (w 0x1400180cf0062 0x1403080010012 0x1603681808007 0x88427a800d824a)) (q (w 0x52407981fb015e 0x40048003028a 0x3e01a80008007 0xe00080350005) (w 0x121445b40118ac6 0x2dbc3d087670f26 0x9fc039803b190a 0x2e408f811d0ac2)))) (q (q (q (w 0x134005855b00c6 0x292009c0cf0062 0x4c3cd40158076 0x3c00880030016) (w 0x40678031009a 0x154003400b8012 0x4400a800b008e 0x24018804d001e)) (q (w 0x1f2a003c001019e 0x1fcc3ba87bd18fe 0x71400c827f09f2 0x1ac04184f50266) (w 0x60400282f50986 0x412780410392 0xbac0928009022a 0x156c0a7813d049e))) (q (q (w 0x31c00185630ac2 0x1340008009000e 0x1400684e2800b 0x18400080070006) (w 0xe0008035000e 0x6240538041046d 0x33c018804d001e 0x240018c990002)) (w 0x24000800304d6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h55 h56 h59 h67 h69 h73 h76 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2815 55) 56) 63)
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u73 Z1277 73),(R (R Z2297 u47 47) u61 61),Z3665⟩,⟨Z518,Z1501,(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z783,Z1799,Z2972,Z3985⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z2086 u9 9),Z3341,Z4083⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),Z2333,Z3759⟩,⟨Z621,Z1532,Z2647,(R Z3925 u76 76)⟩,⟨Z806,(R (R Z1875 u39 39) u53 53),Z3086,(R Z4026 u23 23)⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3463,(R Z4113 u39 39)⟩⟩,⟨⟨Z346,Z1395,Z2367,Z3833⟩,⟨Z660,(R Z1632 u64 64),(R u56 Z2768 56),Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3177,(R Z4044 u51 51)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3525,Z4131⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z1446 u76 76),(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨Z724,(R u98 Z1735 98),Z2921,Z3965⟩,⟨(R (R Z967 u67 67) u81 81),Z2011,(R u128 (R u127 Z3296 127) 128),Z4063⟩,⟨Z1235,Z2231,Z3614,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3718⟩,⟨Z530,Z1507,(R u98 (R u82 Z2577 82) 98),Z3909⟩,⟨Z787,(R u34 Z1811 34),Z2990,(R Z4005 u51 51)⟩,⟨Z1064,(R u73 Z2094 73),Z3412,Z4097⟩⟩,⟨⟨Z262,(R (R Z1363 u31 31) u59 59),Z2341,Z3763⟩,⟨Z633,Z1536,Z2682,(R Z3930 u76 76)⟩,⟨Z813,Z1892,(R (R Z3093 u59 59) u64 64),(R Z4031 u23 23)⟩,⟨(R u82 Z1113 82),(R u34 Z2135 34),Z3488,Z4117⟩⟩,⟨⟨Z353,Z1401,Z2371,Z3840⟩,⟨Z690,(R u128 Z1648 128),Z2789,Z3950⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),(R (R Z3200 u61 61) u64 64),Z4049⟩,⟨(R u56 Z1198 56),Z2198,Z3572,(R Z4135 u51 51)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1470 u31 31) u61 61),(R u128 Z2477 128),Z3875⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),Z3970⟩,⟨(R u18 Z985 18),Z2039,Z3317,Z4068⟩,⟨Z1248,Z2242,Z3618,(R Z4155 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3732⟩,⟨(R u73 Z551 73),Z1513,Z2623,Z3915⟩,⟨Z791,(R u98 Z1827 98),Z2995,(R Z4017 u23 23)⟩,⟨Z1076,Z2102,Z3437,(R Z4104 u39 39)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1369,Z2357,Z3771⟩,⟨(R u73 Z645 73),Z1548,Z2745,(R (R Z3935 u53 53) u76 76)⟩,⟨(R Z825 u76 76),Z1905,(R u128 Z3108 128),Z4035⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3495,Z4122⟩⟩,⟨⟨Z395,Z1412,Z2435,Z3849⟩,⟨Z713,(R u128 Z1652 128),(R u56 (R u55 Z2863 55) 56),(R Z3955 u51 51)⟩,⟨Z917,Z1955,(R u128 Z3216 128),Z4054⟩,⟨Z1211,(R (R Z2221 u111 111) u123 123),Z3579,Z4140⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1481,(R Z2483 u111 111),Z3881⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1769 u39 39) u51 51),(R (R Z2959 u123 123) u125 125),Z3974⟩,⟨(R u82 Z999 82),Z2046,Z3325,Z4072⟩,⟨Z1262,Z2254,Z3635,(R Z4160 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u82 Z1325 82),Z2329,Z3739⟩,⟨Z581,Z1527,(R (R Z2641 u119 119) u123 123),(R Z3919 u76 76)⟩,⟨Z795,(R u98 Z1837 98),Z3016,(R (R Z4022 u23 23) u39 39)⟩,⟨(R u18 Z1087 18),(R Z2111 u97 97),Z3456,(R (R Z4108 u39 39) u51 51)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R Z1390 u95 95) u123 123),Z2362,Z3823⟩,⟨(R u73 Z651 73),(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3940⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1918 34),(R u128 Z3115 128),Z4040⟩,⟨Z1167,(R u98 Z2160 98),Z3505,Z4126⟩⟩,⟨⟨Z402,Z1425,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R u56 Z2872 56),Z3960⟩,⟨Z952,(R (R Z2005 u111 111) u119 119),(R Z3228 u125 125),Z4058⟩,⟨Z1222,Z2226,Z3595,(R Z4144 u53 53)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z1496 u95 95) u125 125),Z2525,(R Z3900 u23 23)⟩,⟨Z779,Z1789,Z2965,Z3979⟩,⟨(R u82 Z1009 82),Z2064,Z3333,Z4077⟩,⟨Z1268,(R Z2274 u76 76),Z3642,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u73 Z1280 73),(R Z2298 u47 47),Z3670⟩,⟨Z519,Z1502,(R u34 (R u18 Z2557 18) 34),(R Z3906 u39 39)⟩,⟨Z784,(R u34 Z1800 34),Z2977,Z3987⟩,⟨Z1051,(R Z2088 u9 9),Z3385,Z4085⟩⟩,⟨⟨(R u1 Z212 1),Z1337,Z2335,Z3760⟩,⟨Z622,Z1533,(R u56 Z2664 56),(R Z3926 u76 76)⟩,⟨Z807,Z1880,Z3087,(R Z4027 u23 23)⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3464,Z4114⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1398,Z2368,Z3835⟩,⟨(R u73 Z663 73),(R u128 Z1645 128),(R Z2778 u53 53),Z3946⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z3194,(R Z4045 u53 53)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3553,Z4132⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1447,(R u128 Z2473 128),Z3868⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1736 98),Z2922,Z3966⟩,⟨Z970,(R u56 Z2025 56),(R u128 (R u127 Z3297 127) 128),Z4064⟩,⟨Z1236,Z2233,Z3615,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1299 18),Z2307,Z3719⟩,⟨Z531,Z1508,(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z788,(R u34 Z1812 34),Z2991,(R Z4007 u53 53)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2096,Z3417,Z4099⟩⟩,⟨⟨Z287,(R (R Z1364 u31 31) u59 59),Z2343,Z3764⟩,⟨Z634,Z1538,(R Z2699 u120 120),(R Z3931 u76 76)⟩,⟨Z817,(R (R Z1900 u69 69) u97 97),(R (R Z3094 u59 59) u64 64),(R Z4032 u23 23)⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3489,(R Z4118 u51 51)⟩⟩,⟨⟨Z372,Z1403,Z2376,Z3841⟩,⟨Z694,Z1649,(R Z2805 u120 120),Z3951⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64),Z4050⟩,⟨(R u56 Z1200 56),Z2211,Z3574,(R Z4136 u53 53)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1471 u31 31) u61 61),(R u128 Z2478 128),Z3876⟩,⟨Z752,(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z3971⟩,⟨(R u18 Z986 18),Z2041,Z3318,Z4069⟩,⟨(R Z1256 u9 9),Z2245,Z3619,(R Z4156 u51 51)⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨(R u73 Z554 73),Z1515,Z2624,Z3916⟩,⟨Z792,(R u98 Z1828 98),Z2997,(R Z4018 u23 23)⟩,⟨(R u18 Z1077 18),(R u73 Z2103 73),Z3439,(R Z4105 u39 39)⟩⟩,⟨⟨Z300,Z1375,Z2358,Z3773⟩,⟨Z647,Z1552,(R (R Z2747 u119 119) u125 125),(R Z3937 u76 76)⟩,⟨(R Z829 u76 76),(R u34 Z1906 34),(R u128 Z3109 128),Z4036⟩,⟨Z1156,(R u98 Z2152 98),Z3496,Z4123⟩⟩,⟨⟨Z399,Z1413,Z2446,Z3854⟩,⟨Z717,(R Z1653 u95 95),(R u56 (R u55 Z2865 55) 56),(R Z3956 u53 53)⟩,⟨(R (R Z940 u23 23) u51 51),Z1985,(R u128 Z3218 128),Z4055⟩,⟨Z1213,(R (R Z2222 u111 111) u123 123),Z3589,(R Z4141 u51 51)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1490,Z2488,(R Z3895 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),Z1777,(R (R Z2960 u123 123) u125 125),(R Z3975 u51 51)⟩,⟨(R u82 Z1000 82),Z2052,Z3326,(R Z4073 u51 51)⟩,⟨(R u73 Z1264 73),Z2257,Z3637,(R Z4161 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1328 82),Z2330,Z3741⟩,⟨Z588,Z1528,(R (R Z2642 u119 119) u123 123),(R (R Z3922 u23 23) u76 76)⟩,⟨Z796,(R u98 Z1838 98),Z3017,(R Z4023 u23 23)⟩,⟨(R u18 Z1088 18),Z2117,Z3458,(R (R Z4109 u39 39) u53 53)⟩⟩,⟨⟨Z334,(R (R Z1392 u95 95) u123 123),Z2363,Z3826⟩,⟨Z654,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R u128 Z3116 128),Z4041⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),Z3506,(R Z4127 u51 51)⟩⟩,⟨⟨Z403,Z1427,(R Z2457 u47 47),Z3861⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R u56 Z2875 56),Z3961⟩,⟨Z961,(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3291 127) 128),(R Z4059 u51 51)⟩,⟨Z1225,Z2228,Z3596,Z4147⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3901⟩,⟨Z780,(R (R Z1794 u67 67) u97 97),Z2966,Z3980⟩,⟨(R u82 Z1010 82),Z2065,Z3335,Z4078⟩,⟨(R u73 Z1271 73),(R Z2275 u76 76),Z3644,(R u73 Z1271 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1288,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨Z522,Z1503,(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨Z785,(R u34 Z1801 34),Z2978,Z3995⟩,⟨Z1053,Z2091,Z3395,(R Z4091 u51 51)⟩⟩,⟨⟨(R u1 Z213 1),Z1341,Z2337,Z3761⟩,⟨Z628,Z1534,(R u56 Z2665 56),(R (R Z3928 u39 39) u76 76)⟩,⟨Z811,Z1881,Z3091,(R (R Z4028 u23 23) u51 51)⟩,⟨(R u82 Z1108 82),(R u34 Z2132 34),Z3465,Z4115⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1399,Z2369,Z3837⟩,⟨Z671,Z1646,Z2787,Z3947⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨Z1182,(R (R Z2195 u47 47) u59 59),Z3560,Z4133⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1453,Z2474,Z3873⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z3967⟩,⟨(R u18 Z972 18),(R u56 Z2028 56),(R u128 (R u127 Z3300 127) 128),Z4065⟩,⟨Z1239,Z2235,Z3616,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1302 18),Z2311,Z3722⟩,⟨(R Z534 u9 9),Z1509,(R u98 (R u82 Z2586 82) 98),(R Z3912 u51 51)⟩,⟨Z789,(R u34 Z1815 34),Z2992,Z4013⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2097 73),Z3430,Z4101⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),Z2345,Z3765⟩,⟨Z638,Z1540,Z2732,(R Z3933 u76 76)⟩,⟨Z818,(R (R Z1901 u69 69) u97 97),(R (R Z3096 u59 59) u64 64),(R Z4033 u23 23)⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),Z3491,(R Z4119 u53 53)⟩⟩,⟨⟨Z377,Z1404,Z2380,Z3847⟩,⟨Z695,(R u128 Z1650 128),(R u56 (R u55 Z2860 55) 56),Z3952⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R u128 Z3214 128),Z4051⟩,⟨(R u56 Z1202 56),(R (R Z2217 u111 111) u123 123),Z3575,Z4138⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1473 u31 31) u61 61),(R u128 Z2480 128),Z3878⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2946,Z3972⟩,⟨(R u82 Z997 82),Z2042,Z3319,Z4070⟩,⟨(R Z1259 u9 9),Z2250,Z3620,(R Z4157 u51 51)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u82 Z1319 82),(R Z2327 u125 125),Z3735⟩,⟨Z557,Z1516,Z2630,Z3917⟩,⟨Z793,(R u98 Z1829 98),Z2998,(R Z4019 u23 23)⟩,⟨(R u18 Z1081 18),(R u73 Z2106 73),Z3445,(R Z4106 u39 39)⟩⟩,⟨⟨Z302,(R Z1388 u95 95),Z2359,Z3774⟩,⟨Z648,Z1606,(R (R Z2748 u119 119) u125 125),(R Z3938 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R u128 Z3110 128),(R Z4038 u39 39)⟩,⟨Z1158,(R u98 Z2154 98),Z3498,Z4124⟩⟩,⟨⟨Z400,Z1421,Z2448,Z3858⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R u56 (R u55 Z2866 55) 56),Z3958⟩,⟨Z948,Z1988,(R u128 Z3219 128),Z4056⟩,⟨Z1214,Z2223,Z3591,(R Z4142 u51 51)⟩⟩,⟨⟨(R u73 Z455 73),(R Z1494 u95 95),(R (R Z2511 u51 51) u53 53),Z3896⟩,⟨Z777,Z1778,(R (R Z2961 u123 123) u125 125),(R Z3976 u53 53)⟩,⟨(R u82 Z1007 82),Z2055,Z3327,(R Z4074 u53 53)⟩,⟨Z1265,Z2270,Z3639,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u82 Z1329 82),Z2331,Z3756⟩,⟨Z590,Z1529,(R (R Z2645 u119 119) u123 123),(R Z3923 u76 76)⟩,⟨Z797,(R u98 Z1839 98),Z3071,(R Z4024 u23 23)⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3460,(R Z4111 u39 39)⟩⟩,⟨⟨Z335,(R (R Z1393 u95 95) u123 123),Z2364,Z3829⟩,⟨(R u73 Z656 73),(R (R Z1630 u31 31) u64 64),Z2753,(R Z3943 u23 23)⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),Z3117,Z4042⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,Z3521,(R Z4128 u53 53)⟩⟩,⟨⟨Z404,Z1429,(R (R Z2458 u47 47) u64 64),Z3863⟩,⟨Z722,(R u34 Z1719 34),(R (R u56 Z2885 56) u64 64),(R Z3963 u23 23)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),(R Z4060 u53 53)⟩,⟨(R Z1230 u120 120),Z2229,Z3604,Z4148⟩⟩,⟨⟨(R u73 Z491 73),(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3902⟩,⟨Z781,(R (R Z1795 u67 67) u97 97),Z2968,(R Z3981 u23 23)⟩,⟨(R u82 Z1011 82),Z2067,Z3337,(R Z4079 u39 39)⟩,⟨(R u73 Z1273 73),Z2276,Z3651,(R u73 Z1273 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1290 18),(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨Z529,Z1504,(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨Z786,(R u34 Z1810 34),Z2989,Z3997⟩,⟨Z1058,Z2093,Z3399,(R Z4093 u53 53)⟩⟩,⟨⟨Z247,Z1344,Z2339,Z3762⟩,⟨Z632,Z1535,Z2681,(R Z3929 u76 76)⟩,⟨Z812,Z1886,(R (R Z3092 u59 59) u64 64),(R (R Z4029 u23 23) u53 53)⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3467,Z4116⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1400,Z2370,Z3839⟩,⟨Z678,(R u128 Z1647 128),Z2788,(R Z3949 u39 39)⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R (R Z3199 u61 61) u64 64),Z4048⟩,⟨(R u56 Z1197 56),(R (R Z2196 u47 47) u59 59),Z3561,Z4134⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1469 u31 31) u61 61),(R u128 Z2475 128),Z3874⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),(R Z3969 u39 39)⟩,⟨(R u18 Z981 18),(R u56 Z2031 56),(R u128 (R Z3316 u120 120) 128),(R Z4067 u39 39)⟩,⟨Z1242,Z2240,Z3617,(R (R Z4153 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3724⟩,⟨(R u73 Z550 73),Z1510,(R u98 (R u82 Z2587 82) 98),(R Z3913 u53 53)⟩,⟨Z790,(R u98 Z1826 98),Z2994,Z4015⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2100 73),Z3432,(R Z4103 u39 39)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1367 u31 31) u59 59),Z2356,Z3769⟩,⟨(R Z643 u9 9),Z1542,Z2736,(R (R Z3934 u51 51) u76 76)⟩,⟨Z819,(R (R Z1903 u69 69) u97 97),(R Z3097 u64 64),Z4034⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3493,Z4121⟩⟩,⟨⟨Z378,Z1407,Z2381,Z3848⟩,⟨Z709,(R u128 Z1651 128),(R u56 (R u55 Z2862 55) 56),Z3954⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1950 98),(R u128 Z3215 128),(R Z4053 u39 39)⟩,⟨Z1210,(R (R Z2219 u111 111) u123 123),Z3578,Z4139⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1478,(R u128 Z2481 128),Z3879⟩,⟨(R (R Z774 u95 95) u111 111),Z1746,Z2947,Z3973⟩,⟨(R u82 Z998 82),Z2044,Z3321,Z4071⟩,⟨(R Z1260 u9 9),Z2252,Z3632,(R Z4159 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3737⟩,⟨Z572,Z1525,Z2636,(R Z3918 u76 76)⟩,⟨Z794,(R u98 Z1836 98),Z3001,(R Z4020 u23 23)⟩,⟨(R u18 Z1082 18),(R u73 Z2109 73),Z3452,(R Z4107 u39 39)⟩⟩,⟨⟨Z305,(R (R Z1389 u95 95) u123 123),Z2361,Z3816⟩,⟨(R u73 Z650 73),Z1617,(R Z2749 u119 119),(R Z3939 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R u128 Z3114 128),Z4039⟩,⟨Z1161,(R u98 Z2157 98),Z3500,Z4125⟩⟩,⟨⟨Z401,Z1424,Z2453,Z3859⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),(R u56 (R u55 Z2869 55) 56),Z3959⟩,⟨Z950,Z1997,Z3222,Z4057⟩,⟨Z1216,Z2224,Z3593,(R Z4143 u53 53)⟩⟩,⟨⟨Z459,(R (R Z1495 u95 95) u125 125),(R Z2513 u53 53),Z3897⟩,⟨Z778,Z1780,(R (R Z2964 u123 123) u125 125),Z3978⟩,⟨(R u82 Z1008 82),(R Z2063 u120 120),Z3328,Z4076⟩,⟨(R u73 Z1267 73),(R Z2271 u76 76),Z3641,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u82 Z1331 82),Z2332,Z3758⟩,⟨Z618,Z1530,(R (R Z2646 u119 119) u123 123),(R Z3924 u76 76)⟩,⟨Z805,Z1852,Z3085,(R Z4025 u23 23)⟩,⟨(R u18 Z1093 18),(R u34 Z2125 34),Z3462,(R Z4112 u39 39)⟩⟩,⟨⟨Z336,Z1394,Z2365,Z3830⟩,⟨(R u73 Z657 73),(R (R Z1631 u31 31) u64 64),(R u56 Z2767 56),Z3944⟩,⟨(R u18 Z894 18),(R u98 Z1936 98),(R Z3121 u123 123),Z4043⟩,⟨(R (R Z1179 u95 95) u119 119),Z2174,Z3524,Z4130⟩⟩,⟨⟨Z405,(R Z1444 u76 76),(R (R Z2459 u47 47) u64 64),Z3864⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),Z2912,Z3964⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3294 127) 128),Z4062⟩,⟨(R Z1234 u120 120),Z2230,Z3613,Z4149⟩⟩,⟨⟨Z512,Z1500,(R (R Z2539 u81 81) u97 97),Z3903⟩,⟨Z782,(R (R Z1796 u67 67) u97 97),Z2971,Z3983⟩,⟨Z1023,Z2076,Z3339,Z4081⟩,⟨Z1274,Z2283,Z3661,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
