import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155655) (lf 68723570860085) (lf 3187075) (lf 827459)) (node (lf 10671546515) (lf 1810641) (lf 3457359) (lf 10671546515)) (node (lf 368681) (lf 2072797) (lf 105562780467216) (lf 368681)) (node (lf 63225610018867) (lf 16980517101) (lf 12885426211) (lf 63225610018867))) (node (node (lf 1138699) (lf 1532063) (lf 3424537) (lf 126458467762266)) (node (lf 50029859659787) (lf 114363102445710) (lf 3457383) (lf 50029859659787)) (node (lf 8486322021408760414342) (lf 133056343859362) (lf 548888) (lf 8486322021408760414342)) (node (lf 4094107701) (lf 1666395641519816786) (lf 12215238710) (lf 4094107701))) (node (node (lf 43432789811215) (lf 614467) (lf 3309863) (lf 15704457322)) (node (lf 10551960966121102983190) (lf 63228026200147) (lf 3424627) (lf 10551960966121102983190)) (node (lf 129205167022219) (lf 62129454243913) (lf 10469531676) (lf 129205167022219)) (node (lf 35737953558581) (lf 68727597867093) (lf 113261912113206) (lf 35737953558581))) (node (node (lf 7674566190327676371080) (lf 1663051) (lf 3522875) (lf 7674566190327676371080)) (node (lf 35736342732817) (lf 12765570287955624935450) (lf 3416479) (lf 35736342732817)) (node (lf 11745452175) (lf 129758144512170) (lf 10603749406) (lf 11745452175)) (node (lf 32439015923739) (lf 14020102025498287898684) (lf 131953878499386) (lf 32439015923739)))) (node (node (node (lf 1335431) (lf 68723839311917) (lf 3285391) (lf 16241279043)) (node (lf 12282159239) (lf 1810573) (lf 3359067) (lf 12282159239)) (node (lf 1482925) (lf 6376087583) (lf 128652524994576) (lf 1482925)) (node (lf 63225610002451) (lf 13577380161132188991568) (lf 14631067738) (lf 63225610002451))) (node (node (lf 2885902347) (lf 864793395251757214) (lf 3440927) (lf 14630715482)) (node (lf 120407060603027) (lf 62127843434513) (lf 3457387) (lf 120407060603027)) (node (lf 11879653543) (lf 893029) (lf 15435874328) (lf 11879653543)) (node (lf 16443154611) (lf 134706483716307) (lf 13825851470) (lf 16443154611))) (node (node (lf 113809185431687) (lf 1630279) (lf 3309867) (lf 138554572243056)) (node (lf 10805829787) (lf 16309182611) (lf 3342709) (lf 10805829787)) (node (lf 4094009387) (lf 66528037642281) (lf 126454307012636) (lf 4094009387)) (node (lf 66524816023607) (lf 139104664576181) (lf 128655075131446) (lf 66524816023607))) (node (node (lf 5570224147) (lf 15772278987) (lf 3440961) (lf 5570224147)) (node (lf 12953329823) (lf 120960977551514) (lf 3383707) (lf 12953329823)) (node (lf 62126769446957) (lf 68727060930667) (lf 126454441230366) (lf 62126769446957)) (node (lf 1414163272302936090) (lf 139104597278908) (lf 12885450816) (lf 1414163272302936090)))) (node (node (node (lf 1006706695) (lf 139101174472861) (lf 3449251) (lf 13825253454)) (node (lf 32437673631771) (lf 52232104534087) (lf 3342685) (lf 32437673631771)) (node (lf 56628540137479) (lf 1712289) (lf 138548129792016) (lf 56628540137479)) (node (lf 133603213615283) (lf 132506789224625) (lf 16107044899) (lf 133603213615283))) (node (node (lf 11476787339) (lf 11806492703664571351072) (lf 3178789) (lf 983141)) (node (lf 120409073868939) (lf 16174948559) (lf 3285391) (lf 120409073868939)) (node (lf 1400875) (lf 1612345848116297766) (lf 983064) (lf 1400875)) (node (lf 31339772796951) (lf 134156727894194) (lf 15704899690) (lf 31339772796951))) (node (node (lf 113811198697611) (lf 15503843527) (lf 3277107) (lf 113811198697611)) (node (lf 18144022470681) (lf 7852433491) (lf 3424633) (lf 18144022470681)) (node (lf 12684992683) (lf 1925227) (lf 10469965852) (lf 12684992683)) (node (lf 66524816023593) (lf 13872528070710125199416) (lf 138550679928886) (lf 66524816023593))) (node (node (lf 14161436819) (lf 15772246155) (lf 3547567) (lf 14161436819)) (node (lf 319523) (lf 68725718556701) (lf 3506559) (lf 319523)) (node (lf 11216124826914660876304) (lf 13429734148749317144620) (lf 10604183582) (lf 11216124826914660876304)) (node (lf 103916399648923) (lf 25636634718) (lf 126456722931776) (lf 103916399648923)))) (node (node (node (lf 13355786375) (lf 1581231) (lf 3383707) (lf 133054732320846)) (node (lf 50031738724379) (lf 12322848423038629232654) (lf 3309923) (lf 50031738724379)) (node (lf 127005875364007) (lf 106993846205060452603936802) (lf 1425432) (lf 127005875364007)) (node (lf 133603213598867) (lf 132506722107568) (lf 983075) (lf 133603213598867))) (node (node (lf 13624500363) (lf 12953559217) (lf 3309861) (lf 133056342933606)) (node (lf 8117414157133615939724) (lf 1712273) (lf 3482023) (lf 8117414157133615939724)) (node (lf 10994736873683535806474) (lf 127558852591782) (lf 11678220316) (lf 10994736873683535806474)) (node (lf 1396146674501730326) (lf 68727597867123) (lf 16912859260) (lf 1396146674501730326))) (node (node (lf 6420178585566483398790) (lf 126457663250566) (lf 3522871) (lf 6420178585566483398790)) (node (lf 35736342749209) (lf 14094483606) (lf 3187075) (lf 35736342749209)) (node (lf 11879702699) (lf 1630362445917274154) (lf 11678236702) (lf 11879702699)) (node (lf 105565532881064) (lf 2072701) (lf 119859250413626) (lf 105565532881064))) (node (node (lf 30238650343447) (lf 129207314768011) (lf 3342661) (lf 30238650343447)) (node (lf 1368227) (lf 14832853149) (lf 86871082516496) (lf 1368227)) (node (lf 132504104607889) (lf 16175177963) (lf 12214255651) (lf 132504104607889)) (node (lf 35738222026805) (lf 8658034801) (lf 12885884992) (lf 35738222026805))))) (node (node (node (node (lf 548875) (lf 68723570860077) (lf 3195139) (lf 15435874371)) (node (lf 12282159251) (lf 1941713) (lf 3490127) (lf 12282159251)) (node (lf 10773348927599370633250) (lf 1810589) (lf 9664225296) (lf 10773348927599370633250)) (node (lf 63225878454323) (lf 139104396091565) (lf 12886237248) (lf 63225878454323))) (node (node (lf 1812062219) (lf 1499311) (lf 3244315) (lf 128657491050586)) (node (lf 50031738740763) (lf 113813011087502) (lf 3359083) (lf 50031738740763)) (node (lf 3825541159) (lf 133056612294818) (lf 13825064984) (lf 3825541159)) (node (lf 7852204085) (lf 1666395641519816754) (lf 12483674170) (lf 7852204085))) (node (node (lf 43432789794827) (lf 680003) (lf 3326247) (lf 138554169589866)) (node (lf 10551960966121102983182) (lf 12470512450370236071954) (lf 3506547) (lf 10551960966121102983182)) (node (lf 6862972516324592599178) (lf 66527500755017) (lf 113260167282716) (lf 6862972516324592599178)) (node (lf 66524279136309) (lf 68727597867061) (lf 119858981978166) (lf 66524279136309))) (node (node (lf 7674638256168252850316) (lf 58829979639883) (lf 3350935) (lf 7674638256168252850316)) (node (lf 35736342700049) (lf 12765570287405265141786) (lf 3441021) (lf 35736342700049)) (node (lf 792729753094504590) (lf 129758144315562) (lf 113260301500446) (lf 792729753094504590)) (node (lf 11584825526706189451290) (lf 139104664527037) (lf 133053390143546) (lf 11584825526706189451290)))) (node (node (node (lf 1335435) (lf 68723839311901) (lf 3293443) (lf 983107)) (node (lf 10330428900450345598996) (lf 1062970472298791052) (lf 3391835) (lf 10330428900450345598996)) (node (lf 98967590600866) (lf 6375989279) (lf 131951059927056) (lf 98967590600866)) (node (lf 63225878437907) (lf 13577380161132188991536) (lf 15436374118) (lf 63225878437907))) (node (node (lf 5033517067) (lf 1581121) (lf 3473695) (lf 138553095848026)) (node (lf 120407194820755) (lf 62127843385361) (lf 3539307) (lf 120407194820755)) (node (lf 15637749927) (lf 958565) (lf 15704342552) (lf 15637749927)) (node (lf 16443220149) (lf 134706483585203) (lf 14631157850) (lf 16443220149))) (node (node (lf 113810124972175) (lf 56630151028807) (lf 3326251) (lf 16241328242)) (node (lf 10805829775) (lf 133605361344659) (lf 3252619) (lf 10805829775)) (node (lf 4094042157) (lf 132506789404841) (lf 128653330300956) (lf 4094042157)) (node (lf 66524279136281) (lf 16443654324) (lf 131953610063926) (lf 66524279136281))) (node (node (lf 3422773267) (lf 13893197963) (lf 3473729) (lf 3422773267)) (node (lf 10805813393) (lf 1810525) (lf 3408255) (lf 10805813393)) (node (lf 35737416572945) (lf 62129722712109) (lf 128653464518686) (lf 35737416572945)) (node (lf 1414162721943142426) (lf 139104060407996) (lf 113262583201856) (lf 1414162721943142426)))) (node (node (node (lf 1543626759) (lf 7084401006900703232156) (lf 3482023) (lf 126457662455886)) (node (lf 50029859676187) (lf 12322848423588720623686) (lf 3318163) (lf 50029859676187)) (node (lf 10846928731713944436742) (lf 14765654176) (lf 10469212184) (lf 10846928731713944436742)) (node (lf 133602810945683) (lf 132506990739664) (lf 16107462768) (lf 133602810945683))) (node (node (lf 13624270987) (lf 11806492703664571285536) (lf 3195173) (lf 16912449637)) (node (lf 6862900449933387776138) (lf 14027448465) (lf 3375473) (lf 6862900449933387776138)) (node (lf 58827831877675) (lf 1612345848116068390) (lf 16912449560) (lf 58827831877675)) (node (lf 30239992635415) (lf 134156727763122) (lf 16107552880) (lf 30239992635415))) (node (node (lf 113810124955783) (lf 13893165191) (lf 3309875) (lf 113810124955783)) (node (lf 18144022470673) (lf 7852499029) (lf 3449251) (lf 18144022470673)) (node (lf 15906218155) (lf 59930564976683) (lf 138548935098396) (lf 15906218155)) (node (lf 66524816023577) (lf 1693423836756607032) (lf 105565599039546) (lf 66524816023577))) (node (node (lf 1237015) (lf 129207314800843) (lf 3178821) (lf 1237015)) (node (lf 352291) (lf 1567303803656110108) (lf 3539327) (lf 352291)) (node (lf 132503030849705) (lf 13429788191944845590572) (lf 138549069316126) (lf 132503030849705)) (node (lf 12550824107) (lf 8658067577) (lf 128655746220096) (lf 12550824107)))) (node (node (node (lf 11208351879) (lf 1581215) (lf 3244303) (lf 13825409102)) (node (lf 32437673615379) (lf 114363102478534) (lf 3342691) (lf 32437673615379)) (node (lf 127005338427527) (lf 106994141352965631956762658) (lf 12214255640) (lf 127005338427527)) (node (lf 6863008549520194945170) (lf 1990771) (lf 1335416) (lf 6863008549520194945170))) (node (node (lf 1171471) (lf 12953559201) (lf 3326245) (lf 15436021862)) (node (lf 1302559) (lf 16174948497) (lf 3539313) (lf 1302559)) (node (lf 129204361732267) (lf 127008761233574) (lf 100066027552796) (lf 129204361732267)) (node (lf 12282388631) (lf 66528306159701) (lf 102266795671606) (lf 12282388631))) (node (node (lf 26940249612303) (lf 5436416071) (lf 3211577) (lf 26940249612303)) (node (lf 35736342749201) (lf 1794139) (lf 3219847) (lf 35736342749201)) (node (lf 97318524477583) (lf 1630361895557480490) (lf 100066161770526) (lf 97318524477583)) (node (lf 33539064487979) (lf 14020102025498824900700) (lf 12483076154) (lf 33539064487979))) (node (node (lf 30238650327059) (lf 1712331) (lf 3211591) (lf 30238650327059)) (node (lf 1400995) (lf 16980353243) (lf 11678122000) (lf 1400995)) (node (lf 7084346957107568115856) (lf 16980484331) (lf 12215148598) (lf 7084346957107568115856)) (node (lf 35738222026797) (lf 8658034753) (lf 138551351017536) (lf 35738222026797))))) (node (node (node (node (lf 9518817198302440800262) (lf 68723570860061) (lf 3227907) (lf 15704342595)) (node (lf 10671546503) (lf 1712269) (lf 3277139) (lf 10671546503)) (node (lf 1384611) (lf 16980353181) (lf 119856431841296) (lf 1384611)) (node (lf 32439284424723) (lf 1974385) (lf 13825761358) (lf 32439284424723))) (node (node (lf 2885804043) (lf 1499295) (lf 3359007) (lf 131956025983066)) (node (lf 85232590957988797898440714) (lf 1712209) (lf 3391851) (lf 85232590957988797898440714)) (node (lf 3825606697) (lf 827491) (lf 14630469656) (lf 3825606697)) (node (lf 7852236853) (lf 1666395641519685682) (lf 12886327360) (lf 7852236853))) (node (node (lf 43432789794823) (lf 811075) (lf 3162411) (lf 133057014022256)) (node (lf 10551960966121102950414) (lf 16309248211) (lf 3539315) (lf 10551960966121102950414)) (node (lf 8633913990596238000266) (lf 66527500754985) (lf 119857237147676) (lf 8633913990596238000266)) (node (lf 35737953558569) (lf 112434528969722038816768052) (lf 12214640694) (lf 35737953558569))) (node (node (lf 1812111379) (lf 12175328513094792527882) (lf 3375425) (lf 1812111379)) (node (lf 10805829789) (lf 120960977617098) (lf 3539325) (lf 10805829789)) (node (lf 1450033) (lf 129207784521898) (lf 119857371365406) (lf 1450033)) (node (lf 1414163272303001642) (lf 139104597410012) (lf 12483231802) (lf 1414163272303001642)))) (node (node (node (lf 1335443) (lf 139101174472891) (lf 3326211) (lf 16912449603)) (node (lf 10330428900450345598984) (lf 1695823) (lf 3490139) (lf 10330428900450345598984)) (node (lf 1368103) (lf 1810641) (lf 133050571571216) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 13577380161132188794928) (lf 15704342563) (lf 92487031319405306755432466))) (node (node (lf 9597722763) (lf 35738222010417) (lf 3490079) (lf 16107044965)) (node (lf 120409073901723) (lf 1712335) (lf 3178861) (lf 120409073901723)) (node (lf 11879653513) (lf 1892455) (lf 16107044888) (lf 11879653513)) (node (lf 1499191) (lf 133605898215603) (lf 1425509) (lf 1499191))) (node (node (lf 113811198713999) (lf 56630151012359) (lf 3211569) (lf 138554706460786)) (node (lf 10671579279) (lf 133055538421906) (lf 3375481) (lf 10671579279)) (node (lf 7315267629) (lf 15638249640) (lf 131951865233436) (lf 7315267629)) (node (lf 35737953542169) (lf 16913440948) (lf 133053121708086) (lf 35737953542169))) (node (node (lf 12013756563) (lf 15772377291) (lf 3506497) (lf 12013756563)) (node (lf 12953329821) (lf 68725718605909) (lf 3441023) (lf 12953329821)) (node (lf 62126769446953) (lf 68726792478765) (lf 131951999451166) (lf 62126769446953)) (node (lf 12685107371) (lf 1139544861982818492) (lf 119859653066816) (lf 12685107371)))) (node (node (node (lf 2617434119) (lf 1581243) (lf 3514795) (lf 128656685744206)) (node (lf 32437539397651) (lf 100948774286038799349235726) (lf 3514795) (lf 32437539397651)) (node (lf 10847144904496058220550) (lf 1859683) (lf 10603446296) (lf 10847144904496058220550)) (node (lf 133603213631667) (lf 132506990739632) (lf 16241279011) (lf 133603213631667))) (node (node (lf 11476885643) (lf 11806492703664302850080) (lf 3227941) (lf 128658296356966)) (node (lf 1286173) (lf 132505178595473) (lf 3441009) (lf 1286173)) (node (lf 58827831861259) (lf 127558852821190) (lf 86871887822876) (lf 58827831861259)) (node (lf 1396146674501828646) (lf 133605831098546) (lf 16241770610) (lf 1396146674501828646))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 3359031) (lf 113811198697607)) (node (lf 35736342749213) (lf 1728711) (lf 3473785) (lf 35736342749213)) (node (lf 12685025453) (lf 1630362445917470794) (lf 10603487262) (lf 12685025453)) (node (lf 66524279021593) (lf 1693423836756508728) (lf 12482797626) (lf 66524279021593))) (node (node (lf 17044108140563) (lf 120410416439435) (lf 3195205) (lf 17044108140563)) (node (lf 417827) (lf 1810651) (lf 9663873040) (lf 417827)) (node (lf 132504104607919) (lf 13429788193594314358828) (lf 1425443) (lf 132504104607919)) (node (lf 12550758555) (lf 8658067569) (lf 131954281152576) (lf 12550758555)))) (node (node (node (lf 13355835527) (lf 1532087) (lf 3211543) (lf 138552290541646)) (node (lf 50029859659795) (lf 936862535504150670) (lf 3359079) (lf 50029859659795)) (node (lf 127005875298439) (lf 133606435250403) (lf 12482723864) (lf 127005875298439)) (node (lf 3825639475) (lf 64329148555315) (lf 16912449571) (lf 3825639475))) (node (node (lf 17043571204107) (lf 12953460897) (lf 3162407) (lf 138553901154406)) (node (lf 18144022454295) (lf 16174948497) (lf 3359091) (lf 18144022454295)) (node (lf 129205167055019) (lf 1908841) (lf 102265050841116) (lf 129205167055019)) (node (lf 828762948696850582) (lf 66528306159669) (lf 105565330604086) (lf 828762948696850582))) (node (node (lf 44533509398537) (lf 7047028807) (lf 3359035) (lf 44533509398537)) (node (lf 18143888220177) (lf 12765570287955625001034) (lf 3375485) (lf 18143888220177)) (node (lf 11879702671) (lf 130307900137643) (lf 102265185058846) (lf 11879702671)) (node (lf 33539064487963) (lf 14020102025498824900668) (lf 126456320278586) (lf 33539064487963))) (node (node (lf 30238650327047) (lf 1810635) (lf 3342667) (lf 30238650327047)) (node (lf 1466531) (lf 14832853149) (lf 100065222246416) (lf 1466531)) (node (lf 1466419) (lf 139104127639725) (lf 12482723875) (lf 1466419)) (node (lf 35738222026781) (lf 8657969217) (lf 13825065027) (lf 35738222026781))))) (node (node (node (node (lf 1204359) (lf 68723839311925) (lf 3260675) (lf 16107044931)) (node (lf 12282224791) (lf 1941725) (lf 3342675) (lf 12282224791)) (node (lf 1482915) (lf 6376087631) (lf 126453501706256) (lf 1482915)) (node (lf 63225878470707) (lf 62129722695729) (lf 14630469667) (lf 63225878470707))) (node (node (lf 5033287691) (lf 1433759) (lf 3408159) (lf 133055537627226)) (node (lf 120407194837147) (lf 62127843434569) (lf 3441003) (lf 120407194837147)) (node (lf 7046897705) (lf 860261) (lf 827416) (lf 7046897705)) (node (lf 12685058227) (lf 1666395090623021106) (lf 1425475) (lf 12685058227))) (node (node (lf 9961593089371192508422) (lf 1459221260487163970) (lf 3244331) (lf 16107110512)) (node (lf 88521357615247) (lf 14698569875) (lf 3309941) (lf 88521357615247)) (node (lf 3288703019) (lf 66528037642313) (lf 10469810204) (lf 3288703019)) (node (lf 35737953558553) (lf 112434676557187076642734132) (lf 126456051843126) (lf 35737953558553))) (node (node (lf 3422740499) (lf 14698537163) (lf 3408193) (lf 3422740499)) (node (lf 10805829777) (lf 120960977617050) (lf 3359103) (lf 10805829777)) (node (lf 35737416605713) (lf 1941613) (lf 10604027934) (lf 35737416605713)) (node (lf 1414163272303001626) (lf 139104597409980) (lf 138550948364346) (lf 1414163272303001626)))) (node (node (node (lf 89070240874630) (lf 139100906021021) (lf 3350935) (lf 119860592590926)) (node (lf 1269787) (lf 44535523139655) (lf 3539291) (lf 1269787)) (node (lf 56628540153895) (lf 1810593) (lf 9664659472) (lf 56628540153895)) (node (lf 133602945179827) (lf 13577380161131920359472) (lf 15704809578) (lf 133602945179827))) (node (node (lf 10403045515) (lf 11806492703664571351088) (lf 3522847) (lf 16241279077)) (node (lf 120409073868947) (lf 16174948559) (lf 3244397) (lf 120409073868947)) (node (lf 15637815465) (lf 1612345848116297798) (lf 16241279000) (lf 15637815465)) (node (lf 31339772796967) (lf 134156727894226) (lf 15436464230) (lf 31339772796967))) (node (node (lf 113810124955787) (lf 12027628456416746422278) (lf 3162419) (lf 16912449656)) (node (lf 1318945) (lf 6241820755) (lf 3408249) (lf 1318945)) (node (lf 7315365933) (lf 16108036264) (lf 133051376877596) (lf 7315365933)) (node (lf 66524816023605) (lf 1693423836756607080) (lf 12214796342) (lf 66524816023605))) (node (node (lf 14161240211) (lf 14698504331) (lf 3522881) (lf 14161240211)) (node (lf 12953329809) (lf 68725718605853) (lf 3473791) (lf 12953329809)) (node (lf 62126769446929) (lf 68727060930605) (lf 133051511095326) (lf 62126769446929)) (node (lf 103916399648939) (lf 1056863) (lf 12885729344) (lf 103916399648939)))) (node (node (node (lf 4765048839) (lf 1581239) (lf 3547567) (lf 131955220676686)) (node (lf 32437539397643) (lf 12322848423588720623630) (lf 3162467) (lf 32437539397643)) (node (lf 127005338443943) (lf 63229100089443) (lf 286744) (lf 127005338443943)) (node (lf 133602945163411) (lf 132506990543024) (lf 16241680498) (lf 133602945163411))) (node (node (lf 13624369291) (lf 96718788228420168508112928) (lf 3260709) (lf 131956831289446)) (node (lf 103914654638235) (lf 1974481) (lf 3457393) (lf 103914654638235)) (node (lf 10994520700901422022666) (lf 127558852821158) (lf 10469269532) (lf 10994520700901422022666)) (node (lf 1396146674501828630) (lf 2007157) (lf 1425528) (lf 1396146674501828630))) (node (node (lf 113811198828687) (lf 15503777927) (lf 3424567) (lf 113811198828687)) (node (lf 18144022437905) (lf 1728663) (lf 3539321) (lf 18144022437905)) (node (lf 15906349229) (lf 1630362445917470762) (lf 10940039198) (lf 15906349229)) (node (lf 94298575369917379513745432) (lf 13872528070710125199416) (lf 113262180548666) (lf 94298575369917379513745432))) (node (node (lf 17044108140551) (lf 129206509461643) (lf 3293509) (lf 17044108140551)) (node (lf 811043) (lf 16980353243) (lf 85771570872336) (lf 811043)) (node (lf 132503030849681) (lf 139104396091627) (lf 1425571) (lf 132503030849681)) (node (lf 1548349) (lf 8658067521) (lf 133053792796736) (lf 1548349)))) (node (node (node (lf 11275411590) (lf 1532079) (lf 3375385) (lf 14630559834)) (node (lf 32437673615371) (lf 114363102478478) (lf 3424615) (lf 32437673615371)) (node (lf 6715398561535624495238) (lf 128658297348258) (lf 12885426200) (lf 6715398561535624495238)) (node (lf 4094074931) (lf 64329148424243) (lf 16912769148) (lf 4094074931))) (node (node (lf 17043571204103) (lf 581699) (lf 3211559) (lf 133056611369066)) (node (lf 17044242358287) (lf 1728595) (lf 3391859) (lf 17044242358287)) (node (lf 129204361715851) (lf 66528037642343) (lf 105563585773596) (lf 129204361715851)) (node (lf 1515577) (lf 68727329415253) (lf 12214362166) (lf 1515577))) (node (node (lf 97317584773263) (lf 7047094345) (lf 3391803) (lf 97317584773263)) (node (lf 35736342732825) (lf 12765570287955625000986) (lf 3391869) (lf 35736342732825)) (node (lf 11745452199) (lf 129758144512202) (lf 105563719991326) (lf 11745452199)) (node (lf 33539064422427) (lf 14020102025498824769596) (lf 128655343566906) (lf 33539064422427))) (node (node (lf 10256632912558071889926) (lf 1941707) (lf 3359055) (lf 10256632912558071889926)) (node (lf 1859747) (lf 139103053766813) (lf 102264245534736) (lf 1859747)) (node (lf 32439284441139) (lf 15906726061) (lf 12483584058) (lf 32439284441139)) (node (lf 68723839311931) (lf 3162371) (lf 14630469699) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194627d816f0b49 0x194e07880f70661 0x109232ac4e90939 0x195e232842589d2) (w 0x13a423246598182 0x197605180c08cb7 0x11b2237c41708dd 0x11b62168235082a)) (q (w 0x11a4268c4d309a1 0x8d2330c3d10cbf 0xc7419a466382de 0x199e19f83ce8ccb) (w 0x19a620c84e707e1 0x1332335c4e909cd 0x199c197866d8caa 0x13a422e466f867e))) (q (q (w 0x19c632f823488bb 0x1332339c4130941 0x19d61f8866b8cd6 0xd3a33bc27305c9) (w 0x9ec15046798256 0x19f620b842e8cf7 0xdcc21a84cb095d 0x13c627883f086e7)) (q (w 0x10bc1f8841709e5 0x19fe0fe854c885f 0x1a0611881fd0a89 0xa8a341c0a30185) (w 0x66400746858cf6 0xacc150419981fa 0x113e26c844e8d0f 0x8ba344c1c90369)))) (q (q (q (w 0x1174232468b83fe 0x17b417b85fa8d1b 0xba413d83128d1f 0x86c10c85588d23) (w 0x120625c84808d27 0x1254241469589de 0x104620884568907 0x115e26f84e108cd)) (q (w 0x117a34bc4e90911 0x1624007445f89c2 0x1a6634b84dc8b13 0x3a2cfc59f001d) (w 0x15fc00745838b06 0x1a6e20784788aff 0xa6a34ec43b048e 0x13b41f8469f84a2))) (q (q (w 0xbec13382e88d43 0x1a9615685ea8d47 0xf4a22ac4e908a9 0x5f40f346a78cbe) (w 0x15ee2bd800e8d53 0x10b2355c4e109bd 0x10242284415882a 0x91a204c437031a)) (q (w 0x103c21d442d88e6 0x4f41b1440f8206 0xdce1b98102886f 0x11fa21dc31d06c1) (w 0x1384245445189d2 0xfdc1f985f888ff 0xfe41fe85f88d5b 0x1ac6240842a8d5f))))) (q (q (q (q (w 0xce2359c381072d 0x169235ac1170696 0xcc02c46b787f6 0xa6a02cc2a10536) (w 0xab435cc31304fa 0x16a418585588d77 0x1afe13a82e48d7b 0x1b060ff81fd0aa5)) (q (w 0xfc4119865b09cd 0x17740fe85488cb7 0x153c0fe85e28d87 0x14e410585b88d8b) (w 0x15c418486288d8f 0xcce19f83328d93 0x1b2e2b8830b0c35 0x3a236c46d0189))) (q (q (w 0x161400746cd8aee 0x15bc18b856a8b0b 0x1b4621780c48d9f 0xd8a369c413096d) (w 0x128a36ac15102ae 0x1b5e26684a389d2 0x12f2260c4d30981 0x1b6e23286d989d2)) (q (w 0xf5222bc4570461 0x1b7e20c86dd899a 0xf441ed86ab099d 0x8c434681e68dc3) (w 0x1b9626c83fe8dc7 0x1b9e08180050862 0x12fa374c3bb07a5 0x1b6426644bf89c2)))) (q (q (q (w 0x106426683d28dd7 0xffc00244bd897a 0xee41d243ff8802 0x71c0e485308803) (w 0x8c434681e88ddb 0x1692377c3ef03fe 0x1182378c5a10392 0x3fc1904417882e)) (q (w 0x118619f86dc8643 0xd8236ec33f07a9 0x104c23546f386ee 0xfbc0fe86e28827) (w 0x104e20984b68dc7 0xfa237ac38d046a 0x1be61db86f783ee 0x1b8a37dc37707c9))) (q (q (w 0x7242af46e3830e 0x1bfe0c383a68dfb 0xb9a380c2fb05c9 0x12e42544703815e) (w 0xfac0d583e48953 0x1c1e0c381e68e0b 0x792252c4e10949 0xd9c1c94709882e)) (q (w 0x1c361db83d28e17 0x1b32387c3b90c39 0x198a388c05300ae 0x8341f4466387de) (w 0x1c4e02b85a4841b 0x1b7238ac6510b65 0xda41f046dd87de 0x1c660e585f88e2f)))))) (q (q (q (q (q (w 0xe3238dc2270b49 0x134c24f471d86d2 0x1c8612882a28e3f 0xb92391c2f505d1) (w 0x81429f472585ea 0x15e02b829e8e4f 0xc2c38dc71b0abd 0xe5c097834c8e53)) (q (w 0x554109412f8726 0x1cae12982d8869b 0x1cb639482670bd5 0x1cb42f683090e35) (w 0x1ca639486a48e5b 0xee41e986eb0749 0x1cb406482e88e5f 0xc4c2f5830b0abe))) (q (q (w 0x1cc63968729053a 0x157c185829b0bd5 0x1cb439883130196 0x1cb406682e88e67) (w 0x1ccc352830b0abe 0x1c4c15140cd8e62 0x157c18385eb0e5a 0x33606685ed0612)) (q (w 0x12c32846a58502 0x17ac352829a8e27 0xbd42f646a58e5a 0x33606686a5060e) (w 0x17b416a872d05c9 0x3362f682f5019a 0x17ac2af80570b49 0x1cb406683070612)))) (q (q (q (w 0xc5c2f940cd8e52 0xbd417346a58be2 0x1ca401b82e48e53 0x1cc625483588e5b) (w 0x1cce159804b0539 0xf8239ac2b10535 0x11ca20cc41909ba 0x11ce12380050dca)) (q (w 0x6160bf81850dcd 0x1b9630d83070c51 0x1702082c105001d 0x40a39bc5c3060e) (w 0x105c0f3469d8d3a 0x1cee17b83e88e73 0x109a204c4090205 0xae4189473d89c2))) (q (q (w 0xf4a3a0c0ef0e7f 0xee43a1c3f10cd6 0x55e0ab83e48e8b 0x1d1e1fb820b0461) (w 0x1a9e1fd86a70461 0x1d261ad81e1074d 0xb7420cc4190911 0x12261b4835485bb)) (q (w 0x122a00cc019003d 0x13bc1f8401f8e7a 0x128439ec4b90917 0x59419e83988e97) (w 0x74c11a83d50e9b 0x98c04982e08e9f 0x1d4e04880c08ea3 0x1623aac25105b1))))) (q (q (q (q (w 0xf5202cc2a10036 0xd7a3abc51903a6 0x6541d8475986f6 0x16cc1bb85b88eb7) (w 0x19723aec3f907e6 0x13ac1f8475f885e 0x83e10785388ec3 0x137e26f84e109d5)) (q (w 0x13ae1ed84e187e2 0xf7223cc479048d 0x10bc060476389ba 0xcfc3a5832e8ecb) (w 0x19b41ea474b8b66 0x16bc2d9833f065e 0x1d2e3a585ae8cdb 0x8842d281ff0b45))) (q (q (w 0x12da3b3c5590d26 0x1cf61c484b78e7a 0x137e1f884df07c1 0x1ce20a0c1410331) (w 0x169427980a303fe 0x89410b83f10ab2 0x1ce620b84f28333 0x199a3b4c3f103d6)) (q (w 0x1db62d9876b8cea 0x1d1a3b7c2210ab1 0x11c422c477188de 0xfc40db84f308b3) (w 0x1dce102853888e3 0x6660ca81990b45 0x7614f801d0535 0x50a3bac20503cd)))) (q (q (q (w 0x1c4a0a0c0310282 0xfc418485590d26 0x12e425984ef0716 0xcbc24e84a109d2) (w 0xd9418a85b7067e 0x16bc2d985770282 0xc5433785b68283 0x5041d983b5076e)) (q (w 0xa6c14f801d0492 0x16e42d785b307ea 0x1bc43a084fa8283 0x13341c483d50552) (w 0xfc427384e90966 0x16dc0cc833f093b 0x16bc2d983f502fa 0x5042d483070b72))) (q (q (w 0xde4143828306fe 0x6661b3827f06f6 0xecc1db876b0b6d 0x5042d483070332) (w 0xdfc141827f06ce 0xde42d785b307ea 0x16aa0a0c37b0b72 0xa1c13f814105ca)) (q (w 0xed40d483cc8283 0xdfe18e8199875e 0xa6a0a0c37b0282 0x74c36f43cd85aa) (w 0x85c1f885a509ce 0x146224ec519093a 0x13343ab46df83a6 0xc1c24e46f18b4a))))))) (q (q (q (q (q (q (w 0xb142d583cd0b52 0xa0c2d785b3067e 0x5041b3827f050e 0x12761bc85b70eba) (w 0xcea389c33f065d 0x50233cc3350cf2 0x127418e867905aa 0x72c28c414186f2)) (q (w 0x28c3b3449d8b42 0x1c923aec1e503d6 0x1dde2d5876784da 0xaa418980eb09f5) (w 0x11dc1234779854a 0x169436f866c88ef 0x19b62d983f90d26 0x16aa3bdc30907e1))) (q (q (w 0x13bc336877b0e4a 0x92419784a10972 0xab41af829b062a 0x16cc19f83f904d2) (w 0x19ac1ea44a18b5e 0xeba25cc1cb0ef6 0xcbc1db84ef862a 0x134c266849f0cce)) (q (w 0xfe427384ed09d2 0x16dc1fc83f1067e 0x110a335c5af0b66 0x75408982470d36) (w 0x199c1ea83310782 0x13a426984cd093e 0x12e43bd84e709da 0x16b42ba85a70ab2)))) (q (q (q (w 0xc542db833f07f2 0xf520eac3d90332 0x16840e584438cea 0x93416c81d5010e) (w 0xc1c33582490496 0x16cc2db833f07f2 0x16a428c87770b5e 0x21e2db81410942)) (q (w 0xa7c0f6802d0285 0xab41b186d50516 0x19d41e7402d84d2 0xedc01685a9060e) (w 0x15dc18083e507d6 0x16dc19f83f90282 0x21c2dc85af0b66 0x7561368700805b))) (q (q (w 0x16e40ea802d0b55 0xadc097402d810e 0xb60168141010f 0x28c049820f0b45) (w 0x5e60bc84fa841f 0x4c40f9875d0b45 0x1254246424d82fa 0x12363b785a28517)) (q (w 0x16ba24ac73907e1 0x264246449f8eda 0x12540f3448d8126 0x139e18083e48943) (w 0x7be0f781510285 0x9f4274c3eb0331 0xed41af803903de 0x504016843b063a))))) (q (q (q (q (w 0x104368402d8aee 0x15de34a83f089db 0x30a335c1d30d4d 0x1a56049866d8082) (w 0xc7a34dc3f90b6d 0x3e408f431f81fe 0xc8e07f8322823f 0x5120a1c0fb0285)) (q (w 0x3e4090414581f6 0x66e07e819a8243 0x1c42380c22b0e29 0x3f40f74711809e) (w 0x4e6079813883df 0x992333c3f90ccd 0xcac1e342658482 0xf1619583c4878f))) (q (q (w 0x44a0c6c0f50319 0xca41ba411381e2 0xdc6194837086eb 0x4da161c2430585) (w 0x3c408a413781e6 0x45611f824e81e3 0xc62127c0f70635 0xc2432e431981ee)) (q (w 0x19761fc866e8637 0x12337c0d70635 0x1034002440b8816 0x100e2018004881b) (w 0x12202c4050009 0x10c40814005880e 0x10c62198102880f 0x40a219c4350205)))) (q (q (q (w 0x11d412341038872 0xfc627983f0848f 0x125a210c4d30841 0x136421e443589b2) (w 0x10f626c84448873 0x10c2201c4db0805 0x136c123443189b6 0x10162658404848f)) (q (w 0x12219c4cb0865 0x124c20540058962 0x111624984768817 0x1032225c4630895) (w 0x3e4007440d88c6 0x41e083800e81f3 0x3a07fc0ff001d 0x3f400740fb81f6))) (q (q (w 0x118e2ab800e81fb 0x3a23ac58b001d 0x164c00744778b2e 0x125e2cd800e8927) (w 0x42a007c58f001d 0x2c08540098012 0x36006810a8017 0xc62085c245049d)) (q (w 0xc94085424f848a 0x93e192824e8217 0x93218cc3f70d15 0x139c1b085b9092a) (w 0xb40a083ab075a 0x72c0de85a0849b 0xcc41ea810d037e 0xeae04385b2837f)))))) (q (q (q (q (q (w 0x1c7c26881bf067e 0xb5c2db85190d42 0x5041d883150b5e 0x16da0dfc24d005a) (w 0xd7c13d812f093e 0xb40a083b70752 0x1c4414f41bf837e 0x16a42ac82ad04d2)) (q (w 0xa6a126c3070612 0x9340df43ad8492 0xeaa0dfc02d0592 0x16ac0a081bf0d36) (w 0x66a0dfc02d058a 0x50c19d8109023a 0x1c407e81f304ae 0xf4433885a4849b))) (q (q (w 0xe5c24e8165047a 0xcec33c833d023a 0xb2416a80fb066a 0x9341d883b70b6e) (w 0x9ec01c8313019e 0xd7c016843b04fa 0xb60df8141063a 0xe5c2db823d0d6d)) (q (w 0xc4c016869b0b66 0xc741af827b04fa 0x16e2016c1bf0282 0xe241b3836909ce) (w 0x47601685b1067e 0xeba0a0c0990ee9 0xf420dfc02d063e 0x2407e424d845a)))) (q (q (q (w 0x4742d943ab8016 0xc0c18982a5056e 0x1b4c22f81410a72 0x1dba08ec48b0ec2) (w 0x12560e5847100f2 0x16ac18386bb0b51 0x65424a85a08963 0xa0c189449582fa)) (q (w 0x4742dc830109ce 0x146425884950b46 0x4760be85ab05aa 0x1d1c11886f70b71) (w 0x3a407285a50a72 0x127423880790ab2 0xfc423780cf0b42 0x98c14e85a8892b))) (q (q (w 0x30c171803b04c2 0x7f411844cb8146 0x169429c81d309a7 0x132c2ac80e901ca) (w 0x11bc24a81950b46 0x13c41f884150516 0xa820cac0cf02fa 0x16a424ac5590e22)) (q (w 0x14640ca83070612 0x47416a8311061e 0x16c418f83b100e2 0xafc2d785ab005a) (w 0xe5a08ec5b7037e 0xe042734195850e 0xfcc1fc85b90b66 0xf3a08ec11d0b6e))))) (q (q (q (q (w 0x16a20dfc4e309a2 0xadc156849f060e 0x136e0e9823489b3 0x3a407385a50ca2) (w 0x135c2ac846f0a32 0x16cc24f86670612 0x127e06785ab0b5e 0x127c271c381025d)) (q (w 0x66418084d90626 0x16dc1db802d063e 0x1a7224fc5ab023a 0xf7a279c343068a) (w 0x155e17583030ee6 0xe322c5c66908c9 0xc2433a44b7896e 0x88424e855907a6))) (q (q (w 0x4741db85b7043a 0xb54258458f8b56 0x16e42ab84dd0cd2 0x1562258c30f0602) (w 0xb542658557844a 0x11fc20a83d3093a 0x19a43b084f1099a 0x11fe06785b7057e)) (q (w 0x16a416482d50929 0xc4c23f83070612 0x13642c785a30962 0xb42d885ab0b6e) (w 0x47608e849f076e 0x16e42d98381010d 0x11fe2db83f307f2 0x472229c40b08a5)))) (q (q (q (w 0x19ac28c411d88fe 0x2dc05980e90b4a 0x6641f581f703e2 0xedc1da806d0b6e) (w 0x9ec18980cf075e 0x1ca4172826f04fe 0x79a059c2f5063e 0x7c60fe80b78122)) (q (w 0x47401682c50165 0xadc34d85b28167 0x11fe35880c2823b 0x156224ac2170b41) (w 0x12a4245449d8186 0x127e2d885b30912 0xb82258c209081d 0xbbc04c83e10d32))) (q (q (w 0xbbc3a844cb840a 0xd5415f84ee89b3 0x1b4c1c644ef85c6 0x164e18a86788b1f) (w 0x128c14983550492 0x19441c684b308a2 0x1d42228c2a50572 0x14e436382ef0832)) (q (w 0xaa437a441987b2 0x146427d865103a6 0x165e06785a501d6 0x14e436382ef09bd) (w 0x8d226fc5a507b2 0x19440e9859b8b16 0x169426f80eb0a32 0xed226fc0cf0b6e)))))))) (q (q (q (q (q (q (q (w 0x3ac189466b862a 0x19d618182b90ce3 0x8542ac84190b49 0x2d426585a30442) (w 0x1144189441984c6 0x1042ac869301ca 0x19d427d8577052e 0x106429c83030ef2)) (q (w 0x16cc1b480b304c6 0x1a7a20cc02d0b62 0x82c1f04451855a 0x1a5c10a84dd0b4a) (w 0x123426582e10b46 0x3b426f448d85de 0x9f4189848d0a72 0x16a4156845104c2))) (q (q (w 0x16cc1b480b30832 0x16a220cc02d0b62 0x114613082630d3e 0x8d426fc65f07a9) (w 0xe5c1c98165067a 0x19bc0bc83988aef 0x13c425c8415067a 0x8f41cb417980f2)) (q (w 0x16840bc85a28973 0xadc3498217042a 0x19d427684fa82f3 0x123434f85390b52) (w 0x1e42bb836704fe 0x3640e982b708a2 0xb0c2068486891b 0x4c03a813505da)))) (q (q (q (w 0x30c0f482e105c6 0x109422e86970182 0x28c0ff823108ca 0x12342d0821d0b46) (w 0xe6c2ba85a701b2 0x12360e982b708a2 0x133418c874d0ead 0x14642db81d308ca)) (q (w 0x156411085a30cd2 0x14640bc85a5091a 0x2cc01685b10b6e 0xeca0bcc419056e) (w 0x12360be8419857e 0x10423fc47f052d 0x72c3a1465f841e 0x37432f86928cdf))) (q (q (w 0x16a427d82110a72 0x38c32f85568423 0x19bc2d082110b4a 0x16a41db82630a32) (w 0xab427d84e707d6 0x16c415282b90506 0x16e42db8301005a 0xaa423f421182f2)) (q (w 0x8ec1f5447f8082 0x197e34f827f0aaf 0x11fc2d983810aad 0x14e4049865f0b52) (w 0x1d04076855909f6 0xc4c067845101d2 0xd1c23945578602 0x10c0098075059e))))) (q (q (q (q (w 0x30417082e307ae 0x109434b84d10186 0x83c118846508d2 0x139c1f583b703ee) (w 0xc042ba85a70b5a 0xf5e0e981790b72 0x119434b84a309dd 0xd9c0fb83e30462)) (q (w 0x5f415f866a87c7 0x128c0f382e306aa 0x8c4232845d0d2e 0x30a239c5a303fa) (w 0x119415084250076 0x83c2d4823104a2 0x11441f583d703ee 0x16940e98313019e))) (q (q (w 0xb42d880b30aae 0xc0410885190b6e 0x11ca107c1790b72 0xedc33785a1043a) (w 0x14e404983e307d2 0x9fc34f85a90b2e 0x33c228820f06ce 0x155c2d281d30626)) (q (w 0x14642db85b10166 0x5e42dc83010422 0x166a107c02d0b66 0x83c2ac80e70ca2) (w 0x74c18980cf0b66 0x16c405985570b4a 0x84428c85b7005a 0x83e0bc85b90602)))) (q (q (q (w 0x7dc19e86610461 0x139c1f58393076e 0x16940e9820f0702 0xc4c06785190aae) (w 0xb42d885b70422 0x5e42dc83010166 0x83e099869c82f3 0x12da108c0d708fd)) (q (w 0xb1417243d786d2 0x16ac17a827b07c7 0x12e42d9445182f2 0x99c13f85a90422) (w 0x1ca4172808f04c2 0x13ec2ac8519058a 0xbd4189874101d2 0xd2c0aa817a8423))) (q (q (w 0xe041c9839707d6 0x11ce2bb849e82f7 0x11fe04180890d99 0x16e40cc831508e5) (w 0x11ce2d280cf0b6e 0xfac1db81f70d4d 0x98413f847309ce 0xb1428c82e503a6)) (q (w 0xc4c06782110b4a 0x5e42d582f5005a 0xb9a016c4510b6e 0x9ec1724179857e) (w 0x114616482d88423 0x94415087110102 0xc242d48559055a 0xb62239c5ab060e)))))) (q (q (q (q (q (w 0x1b34042849f84ae 0x9bc13386bd0156 0xbd4162872905ca 0xb6059802d08e6) (w 0x2162dc83f30b6d 0x12e2059c02d0602 0x16e42d285b30702 0x16dc1f983fb07f2)) (q (w 0x2cc016811d0626 0x2ce2378230805b 0x4761b4826305b9 0x8da16ec58b0461) (w 0xb7a11bc4e508de 0x5061ef8141073e 0xc5c33386d70911 0x19bc24a44738772))) (q (q (w 0xdbc34e44958772 0x74c0ff86a6896f 0xbbc04c81408973 0x8d4209838e8283) (w 0x156434a84fa89cb 0x194426d851889df 0x136e06780ed0b4a 0xf2a2abc1ab07d5)) (q (w 0x3ac26d41ab8356 0xf940d583ea8797 0xcf408683368357 0x165e1b483da89b7) (w 0x1c2a1b8c4af06e1 0xc741af44af867a 0x63c1e483b08b47 0xde4136835e831f)))) (q (q (q (w 0x165e1dc85968ca3 0xd6174803506c9 0x8d232fc27d0b45 0xadc189466188ca) (w 0xecc04786a88cd7 0x7fc32d466f85ce 0x125624a85188d17 0x40a349c6df0e89)) (q (w 0x1a4c2d2469582d2 0xb42db85b90b6a 0x1a6613082e88d27 0x16d42db84950d25) (w 0x93c1d044958b72 0x125601684948d27 0xc4c34dc2830355 0x1a52354c4950602))) (q (q (w 0x1d0c11a8445077a 0x74c1a483470dd2 0x169c2d685a50de2 0x134433480cf0aea) (w 0x15d61f8846f0d42 0x3bc2ac866d09f5 0x105428c857501d2 0xba42d984f1011e)) (q (w 0x12540d5827f0702 0x1aa406785b70b6a 0x16b61c081aa89f7 0x15d428c4695892a) (w 0x3a407784ee8aeb 0x11bc1e585390aea 0x16cc27883f1082a 0x16d427d85ab0d2a))))) (q (q (q (q (w 0xc3c35480cf0b6e 0x8c2077c02d0d52 0xd7a277c7430df2 0x111c09c44fb850e) (w 0xe041f244478866 0x1aa61bc835e8d2b 0xfaa358c3790725 0x8c235bc37d0daa)) (q (w 0x7fc11946cd83fe 0x1b5e13687588dab 0x4de203843d026d 0x10f635084c10741) (w 0xe5a358c2b70d61 0x115c1ef46df854a 0xb2e16583b488af 0xb92378c0790181))) (q (q (w 0xcba37ac28704fe 0x9841d646f78ce6 0x50610281408df3 0x50a385c2510669) (w 0x1c4424e471583da 0x54c0a1449d8076 0x5c4218844c8e23 0x11361bd81aa82e3)) (q (w 0x1bea018c031053d 0x9a4354472585f6 0x1ce61dc83de8d53 0x103a123c24708f5) (w 0xcc223dc16902da 0xf423a6c345021e 0x131c1e241af835e 0x9fc1c944c7888a)))) (q (q (q (w 0x1d66134829a8eaf 0x4ba0d3c1a70335 0x954151475d84fe 0x30c055855884ab) (w 0xa8e01d808f093a 0xa6a094c129023d 0x10bc151449d84fe 0x1db612882a08547)) (q (w 0x11823b7c3b90d4d 0xc7c0cc44618cd2 0x1136180844c8ee7 0xc5c3a54775892a) (w 0xa843b682490b5e 0x1d2e07785a9055a 0xc4c2db80e90ae9 0x16a415684950602))) (q (q (w 0xec3a5457581de 0x15d42ac80930186 0xc4c06783cb0a72 0x3bc2d482ad0602) (w 0x19f423785b3092a 0x1dd42d885b707e2 0x16b21e5c5b50b56 0xf2c24a85398602)) (q (w 0xa8c14e43cb805a 0x99c35182e505aa 0xf2c17b8313019e 0x3bc2d482ad092a) (w 0x7a2042c08501df 0xb42d642a3882e 0x16dc1fc85b3010a 0x216042830101de))))))) (q (q (q (q (q (q (w 0x19e2077c09905bd 0x74c2e743cb863a 0x15d61298684892b 0x12de1a38349096d) (w 0x1032209c4130e39 0x8c22d8c09b013e 0x102a351c1cf040e 0x8c23a5c09d0142)) (q (w 0x1aca3b6c1f9039a 0x2c2bd42bb8576 0x56c094457b801a 0x242bd41298036) (w 0x1ace11385a08af7 0xa7a3bac159072d 0x156a3bbc36502c2 0x1bc17246b38d66))) (q (q (w 0x86c2ad477985d2 0x45c19b477b8b7a 0x1dfe0ff876e8efb 0x6236fc3670dbd) (w 0x660308063025a 0xe5a030c12b0241 0xc24061412182aa 0x124150412d8126)) (q (w 0xbec173404984a6 0x94e35380cc82ab 0x66a3c0c28105d1 0x1e0e1da83af0352) (w 0xb621b6c36d07b9 0x6a41da425984b2 0xed23c2c2c5075e 0x66e16287850336)))) (q (q (q (w 0x104e0b784130da9 0xcd419d812b023d 0x7f40708232823f 0x1e160718662866b) (w 0x1c461b2871106bd 0x3323c3c2510675 0x1e0414f47898436 0x1e2e18b83a08f03)) (q (w 0x45611f82470229 0x1c82123c1870369 0x1a1233dc2510cf6 0x7fc2bf472185aa) (w 0x5fc10081e48aff 0x189c1dc862a8403 0x1e3e18b83a28f1b 0x1e461b0827f06c9))) (q (q (w 0x1c8a1c7c2a9071d 0x1c241f8472384da 0x2c231470983fe 0x1c5a3c9c00d0012) (w 0x82c07082ef046e 0x2c0068582846f 0xc7419d45838012 0x1e5e1bb83948f2b)) (q (w 0x9623ccc2630525 0x1b641d2479b8592 0x1c3e3878618874b 0x14323cec3b90c7d) (w 0x10623cfc5110772 0xa1c1f44419876e 0xcfc1c543e787ce 0xddc2ab86fa8f43))))) (q (q (q (q (w 0x1bee18083ea8aaf 0xb82090c3830241 0xda439e42e184c6 0x72c28a473d87ea) (w 0x118c0cb855b0e86 0x168c2b28271060e 0x6641fc837b0dae 0xed41d783b70ae2)) (q (w 0x4fc2ac47a3863a 0x1e8c2b1413f86ca 0xcdc1a5856d04a2 0xc743c98143022e) (w 0x197c27441178072 0x1c40c9811702a2 0x45e1ae831d000e 0xe408b825708c5))) (q (q (w 0x1e4c09d8558822f 0x45e0f981168277 0x95c0c9c2c908c5 0xe408b83b503e7) (w 0x45e18e8791063a 0x66209fc31d027e 0x168c18e81f306f6 0xd3a08bc13f022e)) (q (w 0x4ac01c85a306f2 0x45c332831d0676 0x118c08d8142827f 0xebc1d880710322) (w 0x156408d819280e3 0x42403883c90332 0x4fc08b831d0676 0xc7419d812b0276)))) (q (q (q (w 0xc743c881170cca 0x426139829e80e3 0x45e159804d053d 0x15ba095c2ad053d) (w 0x344378407180e2 0x4fe225847c8277 0x64610e82250ab9 0xc4a0c9c2f90d21)) (q (w 0x8642d041f3855a 0xcde14186fa8567 0xaca19dc2f50e6d 0xfdc36a434f842e) (w 0x11f61fa871c8897 0x1ce21d5c00d0755 0xfd438b44e987e6 0x1b5618387508ccb))) (q (q (w 0x1362336c30b0cd9 0xc2434144d9860e 0x1a8e1f986a28d07 0x104a263c32b098d) (w 0xfe43b5441387fa 0x1c5e1f987448de3 0x12da22bc3f708ad 0xc9c27944b7864e)) (q (w 0x8de1fe823689e7 0x1d3a2bbc3fb0aed 0xfe42cb471d87f6 0x1a2e1fb868a8b2f) (w 0x8da384c3f70e11 0x106c023423782de 0x82c22b4047880a 0x1cde18b83308837)))))) (q (q (q (q (q (w 0x75a39cc36b0d39 0x193a0ebc43108b6 0x44a22dc63d067e 0xcfc3254745887e) (w 0x3424b474f8c72 0xb8a3a8c0090016 0x98c1ad476b84c6 0x2c00680fe8f47)) (q (w 0xaa430c40098012 0xee4322400b8a1a 0xbbc314400d8c92 0x52409b42ef8aa2) (w 0x1e9619f83d0826f 0xeba12ac05504a9 0x1b4c23e47a7858a 0x1eae21887448f53))) (q (q (w 0x13861f984e109d1 0x137416f841907bd 0x106627886690516 0x14923d6c187036d) (w 0x14623d7c30905ea 0x1ebe3d78515044e 0x1bea0abc15707d1 0x2442a247b18702)) (q (w 0x28c29a47b38146 0xc242b147b58132 0x24c29e47b7860e 0x1eee16287288f73) (w 0x4ea3dec3f50915 0x364118413b8122 0xa409c47bf838e 0x191a3e0c1e503ce)))) (q (q (q (w 0x166a3e1c3fd07f6 0x81c258459b8392 0x12c600a80f0840f 0x1de23e2c4a906ad) (w 0x27c1ff47c784e6 0xdc621983708f93 0x10ce1b487c50f79 0xfc23e5c2bd072d)) (q (w 0x9b41b142a38546 0x5bc1c747cd86f2 0x1f3e03e83fe871f 0x1e5a3e8c13102c5) (w 0xcdc18947d38696 0xb4616883c68fab 0x19b23ebc3f90f49 0x26c3e4442f885e))) (q (q (w 0x1f3a3e4c4070137 0xb441d347cf80f6 0x132412782d18746 0x1f66203840f086a) (w 0x40c12783bd0745 0xaf4338424f8932 0x1f6e17c86708933 0x1e820cbc1970595)) (q (w 0x9361fd833f049a 0x154a165c7a908d5 0x14ea2a7c54f0772 0x114c0c647a98392) (w 0x101421180a488a7 0x3d40358452814b 0x10160b5823480d7 0x7042034423838a))))) (q (q (q (q (w 0x10c02280a488a7 0x1bb424a851a8fbb 0x1bb438c851e892b 0x153410586488ddb) (w 0x153404986248e33 0x12b61ff84ac8fbf 0x1282096c67d0259 0x72416e47e182fa)) (q (w 0xeaa16ec5710ab6 0x28c2dd41a98352 0x1f8e1a583988757 0x131a03fc41d00fd) (w 0x61c250441d84be 0x1ea63d48550898f 0x1f962e081c90c35 0x15ee2bd81c90ea1))) (q (q (w 0x1a723f3c2ff07d5 0x1a762c8862d0c0e 0x123a031c03b00c5 0x1e942f2412d825a) (w 0x1362247c5dd0bc2 0x28c315412d825a 0x9fc1cb44d98bce 0x3fa3f4c69f0f4b)) (q (w 0x19123f5c0830112 0x19e23f6c6490e2e 0x1fb432347ef84a2 0x16602c87868fdb) (w 0xd923cec3690f39 0xc1c3cc40fb81f6 0xe3e1fe838e8f33 0x4da1fec3f90f41)))) (q (q (q (w 0xca41b8413781e6 0x3d607a81848653 0xb820c2c30b085d 0xfec2cd42e1860e) (w 0xf5e1fa83d686e3 0x116a217c0990aa5 0x15322cdc4430e2e 0x1d3a3d0c56d01a2)) (q (w 0x14ca2cdc4430b36 0x166c3f6474f8772 0xaae15584448b37 0x4523d0c7a10a59) (w 0x123407747ed8776 0x3be22e869703ce 0x2da246c2c50ecd 0xac402c40b7840a))) (q (q (w 0x88c042405984a2 0x17b43b585ea8fe3 0xbfc2a8476b8be6 0xc601c80308fe7) (w 0xa6a202c1d10809 0xabc27147f58eba 0x19a423284ee8fef 0x12f60e984bc89df)) (q (w 0xed23fcc2270109 0xfa2037c06d00de 0x183a0abc1570426 0x1ede3db85650616) (w 0x1af200ec2670039 0xab400e47fb8446 0x15a41858612803b 0x1ff606c85228c27))))))))) (q (q (q (q (q (q (q (q (w 0x185a00ec01d0ff5 0x723ffc56d0616 0xc2c291401d844a 0x82c3b748018a2a) (w 0x16e4363876e9007 0x137c33146c78b6a 0x137e0e983ef067e 0x201631083090ad1)) (q (w 0x201e31583090ae5 0x1cac16682230059 0x22400e87b7000e 0xdec273401d844a) (w 0x1c3c183878c8113 0x1b6e36d8400859b 0x7407e82f50d7d 0x65e16283b5032e))) (q (q (w 0x1616231830b0b09 0xed40cb81bb04b1 0x18720cbc2c5003a 0xc7a0ddc5730616) (w 0x1afe16281970ece 0x118e23183090b11 0x162631283090ad9 0x15662d583090ab1)) (q (w 0x1cae29283090a29 0x1afc3c6c2230ab1 0x11cc2b646bf844a 0x11fa404c5690ade) (w 0x7640de447f8446 0x41c07c821708fe 0x3f600e810501fa 0xb1c3bc826704b1)))) (q (q (q (w 0x7417b80fd0106 0xfbc0df40fd8f1a 0x15fc0664105867e 0x4141ee8217043a) (w 0x167c1b483ef0772 0x125c00e800f0926 0x1afc00e847708ea 0xbd43bc400f81fa)) (q (w 0x20c163825904ce 0x189a007c01d001e 0x201423988090612 0xc242b540838b12) (w 0x3c3c640fd8c46 0x161413980fa801f 0x41c1638766820f 0x3c35f8321003a))) (q (q (w 0x8741118710820f 0x3c08387b704d2 0x4aa007c6bf0642 0xbe13a82e9005e) (w 0x1bd40d5410785ee 0x1fea0dec2f705ae 0x3a083c00f020e 0x4142cb402f805e)) (q (w 0xbe17a802e820b 0x18620dfc2d70e59 0x1b3c18b81d98616 0xe2425984a30912) (w 0x185216bc3ef06d2 0x15ba23ac56b0616 0xafc3c541d983b2 0x98425982e50db2))))) (q (q (q (q (w 0xcfc1dc82d70712 0x76423a836907de 0x6fe0df800e85af 0xee43c586eb0ccd) (w 0x96415f847f8d96 0x6ec3ff801d037e 0x11d435f81d9020e 0x412017c02f0c26)) (q (w 0xbd401741058772 0x9e41908034805f 0x13ec007802f0d7e 0x1afc190802f04f2) (w 0x15ba007c78d001e 0x1972017c6270612 0x89400740358df2 0x1cd416a82e4801f))) (q (q (w 0x3c158830f0eba 0x41c17a8312820f 0x4ba083c00f0562 0x41c3c641bf850e) (w 0x82c3534107844a 0x9bc05882e884b3 0x33425e878a8163 0xfbc37a8217057e)) (q (w 0x11d40cb81d90772 0x4bc0dd8379063e 0x3c365880109c6 0x41e08387b70c26) (w 0x65e31583070c39 0x3c15b8225020d 0x3fc3f58450801f 0x89402c41078646)))) (q (q (q (w 0x1e1c08c87e900be 0x1d6408386790cd6 0x944150803304fa 0x3e007801d0d3e) (w 0x2c42c282c70e05 0xb541918678803b 0x3c3fd4033858a 0x175c185855c801f)) (q (w 0x3e112800e80b3 0x17e2d483070b55 0x2c62a183070a89 0x89400782ad0ff5) (w 0x156c18585c0801f 0x86435e4107801e 0x33c25c8119819a 0x20040dd83b90626))) (q (q (w 0x87c35e426f8d96 0x7642d6826f00b2 0x81403c853484df 0x161402c80a90f5a) (w 0x95c394872d003a 0x135c22c86790066 0xf4c26786ab07ba 0xda408388010396)) (q (w 0xee41f787ff08ea 0x1bd200ec1bb0d96 0x9bc00e81ab0066 0x19e200ec1d90646) (w 0x1b641d083150ca2 0xb541dc83d3099a 0x11343b381bb057e 0x72c0ec83ef003a)))))) (q (q (q (q (q (w 0x7608386cb1002 0x1e2c15f875d05c9 0xee41e984cd0db2 0x72c1f785ad0376) (w 0x11d408386cb1002 0x452019c61303b2 0x96c14782cf0c22 0xb5c082847f08e6)) (q (w 0x19541988713002e 0x20040e586dd099a 0x11d418b833f020e 0xcac3f6411583b2) (w 0xe243c5829104b6 0xb641b382bf06aa 0x4540dd81bd0356 0x1c4c1988249002e))) (q (q (w 0x195425186d90da6 0xcfc36e84cd09aa 0x11d418b80330ffe 0x20040e581d907de) (w 0x7430981070d96 0x1640fa87908067 0x133436c8401030e 0x6ec15f87ff0dba)) (q (w 0x11343b387230ca2 0x7430983210066 0x41c0ec88010396 0xafc1d2401d8d96) (w 0xfbc1e98767099a 0xafc39781ba8067 0xa0c0e582e50356 0xfbc365880104f6)))) (q (q (q (w 0x184a08ac10703b2 0xafc23f82d50cf2 0xc8c23a81d90ffe 0x6f600e8211056e) (w 0x740de869b0375 0x16409e86bc837b 0x9ec141818706c6 0x7408381d9022a)) (q (w 0x72c400401d837a 0x1b6c18c4059820e 0xb9208ac1c9030e 0x4f600e8267079a) (w 0x4f208ac16f0229 0xe5a00ec01d055a 0x1e1c33d827f0252 0xc242e1413d8d3e))) (q (q (w 0x4da0dec00f0ab6 0xf741aa802b064e 0xd5c0c38181065e 0x1e3c12483670e9a) (w 0x20143fa812f062e 0x128c36c86ab027a 0xf4c26684cf0caa 0x3c1f7872b0396)) (q (w 0x1b241dc81bd0f6e 0xc8c00e80fd005e 0x1edc01a8082826f 0x201418b85890772) (w 0x1edc09b87ef005e 0xc8c00e80fd0d92 0xcc40d7878e806b 0x12d432a86d909a2))))) (q (q (q (q (w 0xcfc18b83890966 0x16243f78369100a 0xc8c01a82a50562 0x6f43db83ef01fa) (w 0x7401786c90772 0x20e1bc812e806b 0x1a7a09bc2690d3e 0x5841b2418184d2)) (q (w 0x9a43bb8558835f 0x1edc0c083210f6e 0xd600e8807006a 0x7660de81cb0e55) (w 0x743db82ad0069 0xc8c09e87ee806b 0x7d613f81aa827b 0x195438982490536))) (q (q (w 0x1fdc2c486dd099a 0x76409e8805062e 0xd43db802f001e 0xab400e86c901fa) (w 0xd4226801d0f6e 0x15dc11e80cc803b 0x127a01ac0cf072e 0x1b40db858500e6)) (q (w 0xf4c1db83b302fa 0x12ac253845909a2 0x41c40081cb07de 0x1ffc01a866a80db) (w 0x20040e5806d0912 0xb9c172803704c2 0xc7c083801d058a 0x6ec37a8199062a)))) (q (q (q (w 0x7416284750d96 0x7416282e504ce 0xde00e82c50422 0xedc0fb86a70231) (w 0xf941f580cf00b2 0x1b2c10886f50626 0x99c00e82c5006e 0xde00e82c505ca)) (q (w 0xde01b848d0039 0xd634f827f0069 0x1fd402cc2d50331 0xc4c01a831f0fee) (w 0xb240398754806b 0x43400d80f90372 0x13441ea833d0672 0xfbc25584a708b2))) (q (q (w 0x8ec129401b84a2 0xf941f583b703ee 0x6c244880700db 0x98413f826b062a) (w 0x1a7c128867b0cf2 0x1cac0e5801d0f6e 0xc4c06781bd0d92 0x13e200dc0370b12)) (q (w 0x45c03c80cd0cc6 0x5f401681b70432 0x1edc14d82d5076a 0x135c22c846f003a) (w 0x1b2439581cb0dba 0x156207cc037037a 0xb24390846300aa 0xc7c07c826b0332))))))) (q (q (q (q (q (q (w 0x162407e801b100a 0x6f439581cb006a 0xc4c067801d0d92 0x9fc03680370f6e) (w 0x162418980cf01f2 0xd400d831f100a 0x1b240de872b0396 0xdc07e801d0f6e)) (q (w 0x6e01b87b7055a 0x1c4c2ac8315035d 0x92436e84cd0caa 0xa7c14d81cb100a) (w 0x6f4134872b0d3e 0x7609b85890d92 0xab401b87b70036 0xbd400dc0370f6e))) (q (q (w 0x6fc13e869e806b 0x1edc00d82b1006f 0x414402406d806a 0xc8c03685890fde) (w 0xbc36482eb01fa 0x6c3db8301100e 0x9f427d402f806a 0xbc0c083210036)) (q (w 0x6c18680350f6e 0x1a7c16a8772805f 0x1edc187827d0d76 0xd400d8301005e) (w 0x1b61f786e0805f 0x7400d830d005d 0x6c18680350f6e 0x16da00ec0c90037)))) (q (q (q (w 0x1682017c6ed0d8e 0x394067802f001e 0xbe00d80e9019a 0x18e42a488030c79) (w 0x16ec1548412806b 0x17442e085c909fa 0x1c6435340f98b96 0x33407280cf001a)) (q (w 0xba07ec01b01d2 0xba2017c01b044e 0x6ac064810584fe 0xbe189801b005e) (w 0xbc162801d0e51 0xb3412c401d8626 0x89c02f402f832e 0x7600d801d00bf))) (q (q (w 0x32600d82270059 0x1b0410582210bcd 0x5bc2c741078036 0x1c3c3cf846b0552) (w 0x45e1f786a70462 0x1132017c0df005d 0x3c19d4119891a 0x60610d801a82fb)) (q (w 0xc0c05880c9005d 0x72c1808181019a 0x5f43d782f50dca 0x1e7408b401d803a) (w 0x39c067820b0d4e 0xef439c402f8036 0xd1c1e986e9071a 0x139426886d30692))))) (q (q (q (q (w 0x1e14154846908d6 0x18cc288861d02de 0x1934321859d0c1a 0x33c1f780fd005e) (w 0xb2a058c01b01ce 0x152c0b787850552 0x154c2a184f70a26 0x38c27b41178a9a)) (q (w 0x12543a3417d81be 0x6a0c0c00f019e 0x8dc3134197844e 0xee43cf800d0c7e) (w 0xcfc03641af8a9e 0x1c642a5854906d2 0x1b60d784570416 0x743ae80570d8d))) (q (q (w 0x125407280cf0192 0x3c00d80e9019a 0x1444239850c835f 0x15c33182610a12) (w 0x1b7426b86c708de 0x4f401a81af01fa 0x39c07480cd092a 0x6c00780cf01ca)) (q (w 0x6201ac0c9003a 0x6600d87330096 0xa2400c817d00d9 0x12542dc87af05d6) (w 0x1e2400d8057001e 0x4f401b827d0606 0x6c00780350626 0x4ba00cc0c9003a)))) (q (q (q (w 0x1aac1f08367027a 0x60411b84670c8e 0x143c06686ed0416 0x39c074855105de) (w 0x7400d83ef01ca 0x3c2e786290192 0xd600c86410c9e 0xc4c13e80570b6d)) (q (w 0x7400d8019006a 0x6c02b85b28033 0x1b742d7403583ea 0x1c0411a846909a2) (w 0xd40cb85b707de 0x4f406687f7092a 0xc4c06780e701d2 0x7400d800f0602))) (q (q (w 0x14b200cc0190192 0x1b1a01ac50b01c6 0x11343d7830302fa 0xde00784950192) (w 0x15c01b80cb0625 0x9a400d829f0096 0x9a402b85b7003a 0x6c3c4801d0036)) (q (w 0x31c14e40198032 0x6c17282e905aa 0x7413382f50626 0x17c00d40198032) (w 0x179c1058664803b 0xde29e85df0bc2 0xa940b782cb0f09 0x136c1ea404b8032)))))) (q (q (q (q (q (w 0x11a422a84d1048e 0x18d202bc3ef08ca 0xc3400c405f89be 0x31e156801880db) (w 0x116c025805f0c81 0xa941f7816f09ca 0x38c00784950032 0x32e063801c80bf)) (q (w 0x8cc0e3820b0a25 0x11f425d846f0cc6 0x5bc00c82a507de 0x3f61888018819b) (w 0x106a09ec2f50cd5 0xae42a6850b01c2 0x60600c82eb05f2 0x7dc38c80a70171))) (q (q (w 0xae414280350ede 0x19140e4800d0302 0x3c09e85cb0c8e 0x32c06480190036) (w 0xadc324400d81fa 0x6c3c48019001a 0x3940178116801b 0xbe1c2801b01ce)) (q (w 0xbc32080cd0a1d 0x3c24a80cf01f2 0xe1400d80e701ca 0xbe006801b0442) (w 0x143431f804b0a5d 0x7fc0b784fe806b 0x1aac36983dd08fa 0xee41e984cf09aa)))) (q (q (q (w 0xda400c82a507de 0x192c0e480348097 0x177a01ac00f0b9a 0x3c2e48509022a) (w 0x33600784948173 0x12e066804b0171 0x104a05cc6910195 0x143c2f2855101c2)) (q (w 0x2b4053804b0c82 0xafc15c80350172 0xa9400d806d0422 0x32401780cb0032) (w 0xbe00d8789001a 0x3942a980b10a65 0x17440e483850036 0x15c02f4035801e))) (q (q (w 0x14cc15c85110f0a 0x174432781c90032 0xc8c32685e7001e 0x12e00680c9005e) (w 0xd402580ad0171 0x34065801b00da 0x1e24017864f0192 0xb1434d400d8036)) (q (w 0x6400682f70422 0xf8a006c0c70196 0x1b400e800d04da 0x178c083876e805f) (w 0xd637785e50a7a 0x154c2f386e30c99 0x5f409880350ba2 0x9ec15c828306c6))))) (q (q (q (q (w 0x3f4348808f014e 0x7400680190036 0x3c24a802f00da 0x100201ac01b0f12) (w 0x1254019404b82f2 0x61c29883b9001a 0x14bc3c4800f0a36 0xbc01a85330a3a)) (q (w 0x6c110801d0036 0x62006c019055a 0x3417b800d0d36 0x64156802f003a) (w 0x147406f853c801b 0x6637685bc801f 0x6e1fc83f30c91 0xb7200ec42f0c55))) (q (q (w 0xfd4323402f801a 0x28c16f403387e6 0x3542a24035801a 0x3442af40578aca) (w 0x144a02fc53f0a3e 0x1f8420c406d81b2 0x343fc40ad801a 0x1efc03c86588163)) (q (w 0x3434540b9801a 0x32600687f0818f 0x212065c2810329 0x34600680cd8432) (w 0x2b2070c00d0239 0x1ab429f82050132 0x1b606a806c8133 0x7fc05887b50159)))) (q (q (q (w 0x1b3204cc6ad0132 0x15140e980df0b16 0x26431485250bda 0xc0c00686ad05d6) (w 0x122204cc00d019a 0x134438640ad84c6 0x8c4232846901de 0x1b041fd81d301be)) (q (w 0x742a9862b05d6 0x3442fd401d801a 0xc0c3278533003a 0x34042401d8132) (w 0x1abc3e185f4810b 0x6423885bc8133 0x73c20340cd801a 0x76180801c81cf))) (q (q (w 0x8d2077c67f0be9 0xfec2fd40f9892a 0x64207ec6ad0c9e 0x11942dd86970daa) (w 0x32c0b2874706e2 0x41e0e9800d05d6 0x41a08ac21f0059 0x17942e9851d001e)) (q (w 0x175c2ef85e70a7a 0x2b2083c01d022a 0x128c0cc80ad862a 0xdc07084dd057e) (w 0x14f42e985e10416 0x3f42eb85df0bce 0x41c175801d022a 0x145406f8534806f)))))))) (q (q (q (q (q (q (q (w 0x1dc202fc05f00da 0x174c2dd83f10392 0x18c061406d801a 0x61433e816509fe) (w 0x157404983f10cb6 0x82c2eb806d044a 0x3c00685d30a7a 0x174c2f382810512)) (q (w 0x742f2830f003a 0x10dc016400f81fa 0xdc143827d001e 0x7408a85d8801f) (w 0xb2007c0d1001e 0x564016401d8432 0xde10f8084805b 0x3e1808303001d))) (q (q (w 0x302031c21f0b41 0x34062406d801a 0x30e00680c28183 0xa5a062c00d05c5) (w 0x3414a40e1801a 0x4560068292820f 0x1b4208bc00d0531 0x34236411d801a)) (q (w 0x5e60068716827b 0x11c20bec00d0ea5 0x343344181801a 0x65e00687428323) (w 0x1a820d7c00d07e1 0x343b041bb801a 0x6fe00684f0837b 0x1da20ecc00d0915)))) (q (q (q (w 0x343b241f5801a 0x50600681408423 0x1c2210dc00d0995 0x3439e4221801a) (w 0x91e006843c846f 0x13aa129c00d0de1 0x342704257801a 0x9ae00684a084b3)) (q (w 0xdc209dc00d0275 0x343de426d801a 0x9e6006843284df 0x196a142c00d07ad) (w 0x341514289801a 0xa4600684ec851f 0x166a149c00d098d 0x342304295801a))) (q (q (w 0xa660068442852f 0x1d7a14ec00d0ed5 0x3427742a3801a 0xb2e10c85b4801b) (w 0x5d404242cd8bee 0x1b418d87b882eb 0xb7602080c085af 0x15ba16fc2670d3d)) (q (w 0x88c2e642e3844e 0xbbe13a847685cb 0x1b2183c0910185 0x19603a808b00ca) (w 0x6ba045c1950625 0xc143ea41958cfa 0xc2e35581bc8613 0x17dc29780d905c5))))) (q (q (q (q (w 0x147a165c5b50596 0xaa428042e381ae 0x7e00f80c4861f 0x160a193c4ad06e9) (w 0x212195c75107f6 0x4cc193433982ba 0x125400c4135826a 0x3f419684e28033)) (q (w 0xfec2f84327856e 0x484195433b8c76 0xadc193833b0696 0xe4c07e83eb0e0a) (w 0xc0407e8381056e 0xe4a04cc09901fa 0x64433040fd856e 0xcae1bb86fa864f))) (q (q (w 0x6ea19dc27b06bd 0x2e21a4c3a30982 0x1f942f540b981b2 0xd960b7838c8697) (w 0xac132813f0271 0x7ac0f380c50292 0x131426184170516 0x6ba015c0a3074e)) (q (w 0x1cc40ec40b38166 0x7ae25481d8827f 0xda41fa81910ec5 0x67c033840884cb) (w 0x116411881b50372 0x6bc0b6816908de 0x67c20441b9864e 0xedc1b3824c833f)))) (q (q (q (w 0x4a609482a0849b 0x31209fc263027d 0xc2c1f0437184c6 0xdd606782888617) (w 0xe9604c86810bd9 0x1b9a1d3c7130be1 0x7a401280130266 0x6fc20a82110186)) (q (w 0x6aa1d9c1bd08be 0x133438e43cd8602 0x7fc18543d788ca 0x95e1dc82568617) (w 0x8c40b3816b01cd 0x35426940e78466 0xfbe04c81bc87c3 0xd6a02bc0570bd9))) (q (q (w 0x7242e941eb83d6 0xc9c2af435b8bca 0x15c1d243f18132 0x28c2f040578bb2) (w 0xd5430243a58c4a 0xa621fac241048a 0x88c2e681c90132 0x192c19f82190bee)) (q (w 0x18e412886868813 0x512204c04d0812 0x58c018815306ba 0xe641cb825100c2) (w 0x126024829f0542 0x102432282b502ee 0x1860268223043e 0x9b41724145810a)))))) (q (q (q (q (q (w 0x3442fb816f0b6a 0xb2c0a2850d0c96 0xf7416983c4828b 0x64426e81ff0616) (w 0xfac0a8836082a7 0x7fc182864c82a3 0xb2c14485e30d8a 0x2a0b1c22b0132)) (q (w 0xd9c1c682a50ce2 0x12cc0fb86c507d6 0x31c0c882890c9a 0x8ac04c85e30596) (w 0x14ba005c14502c6 0x1f3c0c04145838e 0x8c40fc81dd080e 0x18bc304809f028a))) (q (q (w 0x2c42b782cb0b2a 0x8ac04c819108ca 0x58e0fc8102813f 0x10c07a840b03ce) (w 0x844061807b00fa 0x2640d784170cfa 0x186404f82e58456 0x1654317860900c2)) (q (w 0x1734058856f0596 0x5a42da850d0446 0x178c005816d02de 0x5dc02680488017) (w 0x214024c2b50446 0x30a030c00b0c8a 0x7140fd809f8f92 0xa2433e807d0382)))) (q (q (q (w 0x2640d7811d064e 0xb1c17742b58456 0x23c39485750f02 0x19f434180c30c4e) (w 0x2c42b782cb035e 0x101a177c22b0132 0x2fc3e781e703f2 0x60404d8452817f)) (q (w 0x105c07a80bf0422 0x2fe1158099035e 0x2fc0b381fb0511 0x2640c884650846) (w 0xbbc01e803f0456 0xb2c2ca862f0c12 0x30a07ac0b10ade 0x47433e807d0136))) (q (q (w 0x59c0fc8407035e 0x18bc30482350462 0x108c058856f0b2a 0xbbe11580990596) (w 0x19f403e8167013d 0x7040d7811d056a 0xb2c2ca862f0c12 0x8ac04c80b10ade)) (q (w 0x264165842305de 0x27e11185cd0456 0xec04f819108c9 0x21411185cd01ea) (w 0x143411580990bc6 0x9f40d5406180c2 0x189a04fc37706c6 0xf4405183b70e4a))))) (q (q (q (q (w 0x11a422e84d103d2 0x192c0e4823108ca 0x1e5c19e832b03ee 0xb2c04f813102b2) (w 0x8ac04c80b10ade 0x1b3204fc2230b9a 0x2641658465028a 0x27c32681910456)) (q (w 0x8ac04c82230b9a 0x189a04fc0850c8a 0x4fc1ac808f0d32 0x52c0a3814d03d2) (w 0x6f425281af082e 0x10c02280be81eb 0x8d415a81fb038a 0x2640c884650466))) (q (q (w 0xaec326413f8456 0x19b4092850d0d9a 0x19f40c8846505ca 0x5941158099035e) (w 0xb2c058856f027e 0x516304862f0b2a 0x189c174827b0f49 0x3d40a2808f0146)) (q (w 0x59411580990196 0xb2c058856f027e 0x1734304862f0b2a 0x27c31f85b50446) (w 0x2c32280610c32 0x4e2005c2cd0bc6 0x1e415140618892 0x71c03c813c813f)))) (q (q (q (w 0x3d618b83488197 0x173a09cc1950d05 0x9741c4413d8192 0x1ff42b1414584b6) (w 0x17c407a85f682b3 0xe6207ac0990be6 0x34404c419582ee 0x97617d85ac84b7)) (q (w 0x32a13dc3f70d99 0xfec20240cb81b2 0x4de1588136856b 0x332165c0f3088d) (w 0x3cc09a40cd8132 0x6e00d8294826b 0x8ca006c3fb0019 0xa5a119c22b0132))) (q (q (w 0xfcc12b429587f2 0xa5e1fb830a84af 0x156a166c30d0d35 0x80c1b642e58dfa) (w 0xbdc08283cc85df 0xc2e03980c0820b 0xc3629280790b85 0xd2628e81d30bc9)) (q (w 0x15c21aec0a306e1 0xd6c2dd436d85ca 0xe360e4827a86b7 0x17042eb809f0a45) (w 0x13e21ccc5630c1e 0x4e21e2c56d02de 0x17ac28085d30082 0x157c1e6c0990bda))))))) (q (q (q (q (q (q (w 0x14f410585e687ef 0x51c16543fb8d82 0xa60f381e50052 0x79618a86f703b1) (w 0x176404987b50a79 0x7f42f540938f66 0x1efc29841e78a86 0x170a202c0990bf2)) (q (w 0x5cc3e943ab8756 0x76425483548813 0x2642f685f304c6 0xd9615483648827) (w 0x74c29d82170a7d 0x5642f541cb8396 0x1e003879a82b3 0xcc20e5c1cb0a25))) (q (q (w 0x542091c1270246 0x1a7c007415186fa 0xfac17d837d84fa 0x177220cc3370702) (w 0x45a20dc5df062e 0x94c2fa442f8906 0x89611280188867 0x13d2171c2e30a01)) (q (w 0xb8e17180d901b6 0xd8a21bc0a30189 0xb0a018c2770062 0xe1c1ee4277859e) (w 0x6741274387845e 0x10f60c884cc849f 0x110e2a881cb02f1 0x4a2223c0b10ae1)))) (q (q (q (w 0x94438587870722 0xa06140837c8253 0xc6a0d3c2c9034d 0x2043aa439180f2) (w 0x14c02780ff0592 0xa94257404f8cf6 0x3dc3d1858c80a7 0x13240a9408181e6)) (q (w 0x88423d839d01ef 0x12a41b4820106ae 0x9940d7841704de 0x11ec07b415383fe) (w 0x9ac05e81b681ef 0x11bc0e0817f04f6 0x2f60ff81af08b2 0x1c1c05b80a305e5))) (q (q (w 0x11ec07b8491030e 0xa5c0ff81af082e 0x10741c540b7817a 0xd5c1108153073a) (w 0x9bc25486d30402 0x99416981af082e 0x3de1b4829703fe 0x71407b825f041d)) (q (w 0x1b4c18c82850716 0xb4c0d7846f04de 0xda414b81ff04ca 0x2dc113857081ef) (w 0x182c2cc80f7010a 0xb4c1c280330c62 0xda414b81ff04ca 0x111a05bc5e50c82))))) (q (q (q (q (w 0xe1401980b7017a 0xfc04d40338bca 0x1f2201fc0c100da 0x87c005406d8eda) (w 0x17602e808c8017 0x27410880690189 0x16d2034c1bf0516 0x68c059400b8016)) (q (w 0x27623d820704ca 0x84405981dd0301 0x3205bc22b0132 0x88c2d240bd83a6) (w 0x35c16e40c5842e 0x54e130874881ef 0x94a0adc15b0109 0xe6c0bfc44d0e9e))) (q (q (w 0x7940cc42018a62 0x58438a419987b2 0xfac35b83630062 0x664299830106f6) (w 0x14a419f82010016 0x1a7c14f824905aa 0x14c41fc82690eb2 0xb5424e40318a46)) (q (w 0x94c1db83af09ce 0x1fdc296831f055a 0x58629485310a46 0x1d040ccc0c90031) (w 0x51c08182ab09ea 0xd640d183c1024a 0x94c14a82370716 0x148428b833f06d2)))) (q (q (q (w 0x12a40c884b30a4e 0x14c429583f303b2 0x14b20f2c27d04c2 0xab413f81e5025e) (w 0x58429985290a46 0x79402c829a83cb 0xc7c29182ad02c2 0x19cc1d6871280b3)) (q (w 0x148c15683f903b2 0x52427941618a62 0xf3c1ee83570342 0xb3c26684dd0952) (w 0x95c123819103b2 0xd9c1dc83f302f2 0x145c3fb812f0a66 0x14a418b85310a42))) (q (q (w 0x9fc0d585328293 0x94c0b083b904fa 0x2c18b81490a5a 0xab4298852900b2) (w 0x1fa202cc52b0a46 0xc8c3f7878702b6 0xab402c867b0736 0xce43f441498a46)) (q (w 0x148c15680590cf6 0x33c185875482b7 0x14cc27386b90752 0xc5402784890a2a) (w 0x12a40ad852d0cf2 0x14ac0d781d90cfa 0xec13f826104a2 0xab402c869f0cf6)))))) (q (q (q (q (w 0x13e0a4800b0a46 0x14b41f582390fd1 0x2641f983f90a66 0x9f413f804f0a62) (w 0x148c15680590d3e 0x4dc018852c809f 0xc629182ad009e 0x14c411180190531)) (q (w 0x14c419f83f9010a 0x2a00ec529003a 0x14a400e853102fe 0x14b415b8082803b) (w 0xb421d401d803a 0x3e428f402d86f2 0x33c0b2821d047a 0x112c0ba851e809f))) (q (q (w 0x135c237804f0a3a 0x14cc1dc83f3079e 0x33c016800b089a 0x1ac419e85310cd6) (w 0xadc1bc839702ca 0x10f41e7402d803a 0xa041f9800b0772 0xb418082f50a66)) (q (w 0x7429886b1067a 0x147c10a851c805b 0x9641058205009f 0x14cc289865f0016) (w 0xbac1808303050e 0xb0421a869280b3 0xee40a784b7080e 0x81c101804e8107)))) (q (q (q (w 0xbb422284790206 0x145c0d0808304ae 0x6ec26085270a42 0x13e1a3812707f2) (w 0xdbc25b8445049d 0x13c1ef83dd05da 0xee429385210a2e 0x6ec260819109ba)) (q (w 0x13e1a3812707f2 0xafc16a85930741 0xf3c02785250ece 0x6440dd84cd0982) (w 0xd4400583b902f2 0x14c41fc801d065a 0xdfa027c02d0a5a 0xf6402783cb05aa))) (w 0x16c02d003a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(3,1094501167113879699),(4,124806650757288),(5,1982578),(6,9335043359739870642208),(7,133605495619790),(12,12886392889),(13,9298249016216269037624),(14,15772467224),(15,1292583126337929242),(20,6368939089060312379133258705018920),(21,2332739577330310856690096788619295),(22,15771607064),(23,55011954540089410125561886),(24,639000),(25,70729023199267158376325175),(26,12765561280206010277919),(27,187),(31,7890565457472423925014783756255249),(35,193138594659002634868287946758),(36,1085481322133446801),(37,916142128071627735384957280306),(41,132498466873425),(43,792347518684199853932508037176),(44,1058472920857124888),(46,693270904813916180415372247057),(47,105563720744993),(48,1819512526527094794),(49,12550848566),(50,86448526531346436739768339),(52,4722776351119813894163),(53,282270278373146871828672757766),(54,239464121388520886614409874171908670464150277449785350),(55,133605830647955),(56,1058472916629209118),(63,14462490561363849658374),(64,1630431714076123171),(66,174),(67,16175169766),(68,16980541675),(69,132505111232672),(73,8043618172539943247899),(76,1572993),(77,117570471193471488694116358),(78,556723222466168892127839933873859724591136),(79,38688983800832165461352473),(82,1825580289944514897476308764278790),(86,109416162059945487457017935),(88,159),(89,576496490458316832),(91,19647221536770239666315286),(92,38688024574643932124889113),(94,9335043359739870445593),(95,9135121246392914320891094153031535434934031302662),(96,1288047087694561294),(97,1288047087694594062),(98,1499200),(99,562985691509030944),(100,183),(101,38688024552122085697331214),(102,864791188308639766),(104,193),(112,1504246261309063182),(115,64474048483590812123112580156039102481),(119,8855301932278463569979),(120,1324114368224616454),(122,73148646198845036336513074),(123,10551893411576533925905),(125,8670987639219748421766),(126,16175169768),(127,124804368777350),(129,14905419600110310195234),(130,139104463052954),(131,12322785372643846045710),(132,1058466322915647630),(133,194621209362531),(137,1324087979945549830),(138,1504246261309063238),(139,1504245711217672206),(140,16980467931),(142,576478346570022926),(143,8523413684433464967302),(144,1139543210836074669),(145,1612345298024603689),(148,8892371099300633428145),(149,13893189774),(150,309517351944682983435171766286),(151,132506990723280),(154,2515296122368783542751469303382022),(156,4722776342873476685838),(157,10551803352778528759833),(158,983094),(159,16616952421097869300463539164922773535),(160,7708172398800220013494626989596701),(161,837765199746654346),(162,13577380161132188737607),(168,1139539913509404845),(169,7505387883296789250697935456788507),(170,139102919475354),(171,76473561092630749182853276),(172,927847086958428193),(177,1000285777286429109445917474850),(184,277328793864097631546246447120),(188,68727597850680),(189,626470506182420868840662876304),(190,10551803340134145040406),(192,576491542320398358),(194,4722722284834474115089),(198,11289920815357093109778),(199,1139544311555612853),(200,3383424),(201,120407261946010),(202,1085495067505189009),(203,70376865300536),(204,1572921),(205,8966135553747634798738),(207,2312442301262406305528384630046738),(211,8966067983260549824691),(212,134702188298408),(213,139104463192284),(215,3539072),(220,174243515654620321212117155498786189230112),(221,3440768),(222,3408000),(223,3506304),(229,85770027606044),(234,139103993290962),(235,2028399433919380983149711151349784),(236,3473536),(243,7600923335263932358715),(245,576519582752784426),(247,851278747542053002),(248,11584848044704326213661),(249,14765645984),(250,576493191252230170),(262,1139544860908855483),(264,576478346570055702),(269,38690238400125353480118301),(274,12886204473),(281,1441187618913386528),(283,563012083009781840),(291,576524531696156754),(294,7627097208897392872371151748735037),(297,66528239034471),(298,1040445326933483655),(299,563016481593196636),(300,563016481593065532),(301,129),(302,139104463233243),(306,563013732679901244),(309,576493741612089370),(310,544971292731113504),(311,28455182449),(315,1522279352455815186),(316,563012083009732650),(317,11806479192865622130720),(320,133606166733018),(324,576496490458251296),(325,3514715),(327,576493741612023834),(328,4722722284834474082321),(329,4722884429816101527578),(330,66528037625912),(332,70376865202232),(334,856725237389638869256136818714),(337,4722776342873476685846),(345,12953501750),(346,11806461178465904492561),(349,139104395591825),(353,1522279351851835410),(357,32040223802813787805122570),(358,16980525265),(360,921139219441970303187357696050),(363,86445058993852977741291542),(367,127008291553487),(368,12765628834750780792858),(369,105562780213279),(370,7084369466306188484638),(375,114852675792886373519155245),(387,10551803340134145040398),(388,139100838690973),(390,981884780364947479),(391,7084198304778652606528),(396,11806479192865622130736),(397,10551947470165694996502),(399,15705358563),(400,16242229475),(401,16242262243),(403,576496490189815840),(404,33853944816827836330737698),(405,139104396075196),(409,13208413754460270542886),(410,96718788228419618215272465),(411,16980254908),(413,129758144512209),(420,102258943934521),(421,927847088569040953),(422,7084401006900703273116),(423,1581110),(429,864793395250806841),(430,104576031409769848825667615),(434,111225898279994890541080593),(438,864791194616930334),(440,12765628834200420999194),(441,307042076882518938999410982946),(442,725149913113395248),(446,1094501717876883664),(447,1135040712532615378),(451,63144820487807105766540395606845128760),(454,96718677800160054364004384),(455,13577312602188029632529),(456,86441553675610017862246425),(460,539804123671144490680659329056),(466,8855419042361449373723),(467,886434588447054839993682411584),(469,8043618185727237677083),(473,11693206324639258850398830625206598190873434079250),(482,8855148803290908991518),(483,13724936103172250435636),(486,539804123892523426262806691871),(491,124528251687765580307496985),(496,96718788228419618752159773),(497,133605428519114),(499,16980541628),(503,3408064),(504,7084261323835139424286),(506,199027308986435),(507,539804123892523433964757057568),(509,1135009371148263485),(510,13577348635934797389872),(511,14351864145614343323654),(512,13651153631026661179442),(513,14499438098204019736582),(514,11806780964277292818463),(515,14315123789751604543522),(516,9335137998015349252265),(517,14942159955973048975366),(518,15089733908562725388294),(519,15089887040847405711394),(520,3449143),(521,70730204092622452745166912),(522,3514655),(523,3547451),(524,1139544312562639036),(525,8634112156672665083962),(528,3449113),(529,96718788228417418722279441),(530,3383583),(534,1747451636638875714),(535,1932087675817869326),(536,14499591230488700059682),(537,8855301913037278863424),(539,12765556771658043711519),(540,3186983),(541,1094504467595583658),(545,85770296516636),(547,983070),(549,11806479192865622065184),(550,16980525291),(551,3186995),(554,3383607),(556,3547447),(558,3383611),(559,3416379),(567,3547457),(572,1837523629186285634),(573,123616834470152191827386402),(576,3481935),(577,3514703),(580,13356005721448725102666),(582,16309379291),(583,931003453578122858288237723704),(585,1080944184179867760),(586,12214345785),(588,132505916383377),(594,3416427),(596,3481963),(600,1324114368224616471),(607,3416435),(608,3449203),(616,3449209),(617,96718788228419618752167965),(620,9298140900131283918875),(625,139104396034256),(627,16980541676),(628,14020088512500852293692),(633,299613227610234528381664591906),(668,16980525297),(683,1139543212648267957),(698,13892698247),(699,72846488431799445993488416),(701,6715425585332478287929),(721,1094504467595583690),(728,123615100291544634567647238),(809,196819561537571),(811,2629919),(815,1094504467595583709),(818,14020088508102268911676),(821,16175038624),(822,10551893412126692425745),(823,777500098112323837167787278395),(825,3481959),(826,1286289),(827,1058466873409683663),(828,131956899332294),(829,15503843470),(830,3547423),(834,13893157006),(836,11437526296992653131814),(838,2629947),(839,995401079087382592),(842,139104597450972),(846,72539681625892216029675560),(849,11806479223652350337056),(850,8634112159971199967296),(851,4464634519132641361952),(852,132506923581647),(853,3416445),(857,12214255646),(858,1085494517078286505),(865,8486340029205837258813),(873,3481969),(875,139103993348315),(879,132502963200081),(889,1139543212648317098),(893,16980476092),(895,13651108582383788974135),(898,139104060407989),(899,11585073225236054728730),(905,13208413754460270772294),(909,12885426206),(911,3449191),(912,14161666190),(915,7084252354570109820987),(916,14698561690),(922,132505044336838),(923,13208386729564038815782),(925,139104597270716),(927,14765260945),(928,14765531281),(930,1765440743427858438),(932,7505387856700126030729720984199195),(933,122407096840658888262115334),(936,98967590600824),(939,132506722107595),(941,1099011914909311159),(947,15772377298),(950,96718788228419618550841369),(954,1085497266528444587),(956,120960977551507),(957,100059853537310),(958,1044962122311000233),(959,37783396492972694656450592),(961,8966135548799832473746),(968,15772434602),(969,810742502202261534),(970,1094503917571063974),(972,12322906976431257542726),(976,1080950782457413665),(977,13355924648408021327914),(979,134156727894235),(980,819740898450939932),(981,247604330274300416515931127814),(982,11437499272096421175318),(984,16980517052),(989,16309248154),(992,94911671576630870917136428),(994,1914089222441812010),(995,1058466873409659027),(997,132506990280849),(998,132506923524266),(999,117570471175457090184601610),(1000,792729752825872427),(1003,13872496542763753201720),(1004,4125806661722910743014263376384913609589063714),(1005,120410483171473),(1006,14955417426364607916704153666395979791),(1007,8855419025868774957083),(1009,1085494517749383337),(1011,1139540462795194525),(1012,1085494517749637296),(1015,131956899332303),(1017,1139532216457429020),(1019,139104396034255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c28f80190d4d 0x50c18982230432 0xcec0a8827103da 0xedc1af843b03ee) (w 0x2241bd83eb063a 0x1640168533089a 0x146200ec531003a 0xb14337402d843e)) (q (w 0x3f202cc3b7009f 0xf7419e852d06ce 0x2a041c3cf04ca 0x20c1db83b9009e) (w 0x105c17a851d0a62 0x64426e84cd035e 0x13e00e852b005a 0x7fc041c0d10a3d))) (q (q (w 0x13e016851d009e 0x55207cc2230a31 0x2a07ec105058a 0x12540c3819700b2) (w 0x9ac04282230a36 0x1660d784170a62 0x19d4296836509e9 0xfac28983670702)) (q (w 0x12cc02c81f703fa 0xb428e80310322 0x14cc07e808f05ea 0x86428c404f809e) (w 0x13e027808280b3 0xe041f58239072d 0xfe4299852d056e 0xbd4027809907e6)))) (q (q (q (w 0x12043cc404f8a62 0xaa433c81d90492 0x6207ec38507f2 0x147c298800d01f2) (w 0x8bc112851481f3 0x13d40fb804100b6 0xa9415c833701c2 0x120407c80cf0626)) (q (w 0x98c0d781d908de 0x14ac018804f0a4a 0x147c04c8301003a 0x1254059405980b2) (w 0x14740ff80850446 0x16429983f3005a 0x16e06780830a62 0x144c28a80410259))) (q (q (w 0x1d0407680e909ea 0x16c3354083819e 0x2c102825880b7 0xbac181837d0a26) (w 0x147429882b700b6 0x164299804f005a 0x3f425480ac80b7 0x19d427a83f303b2)) (q (w 0x14b41b4821b0a26 0x16429983f300b6 0x1474027852504c6 0x742958531005a) (w 0xee4132404f8062 0x3c3a0851e80b3 0x11e41fe87a708f6 0x68c1db83c109ea))))) (q (q (q (q (w 0x94c15482a70966 0xda411b81910532 0xa3429385210a2e 0x7418f80310a56) (w 0x14a4298833f07f2 0x8540d3405b809e 0x85c1f483af0762 0x2b61db82528133)) (q (w 0xc7c29485310132 0x14cc180801d009e 0x55a04cc52d00b6 0x1d6c0c784f50cea) (w 0x12cc00c83b7071e 0x147c0c8829904a6 0x16c29983010132 0xfe400e831f0062))) (q (q (w 0x14a4298852d067e 0x11ec1ba405b809e 0x11e40fb851f0626 0xc041f3820d059a) (w 0xeec38985330496 0x1c7c0d183b70772 0x145c0dd829904a6 0xfe401885270a42)) (q (w 0xc5c298852d067e 0x13c294805b0016 0xd5a04cc01d0a56 0x11e4207836b0266) (w 0xeec25487130496 0x76438f81a30246 0x14740dd829904a6 0x16c00583170132)))) (q (q (q (w 0x145c29683f9067e 0x7429585270a42 0x14c402785290062 0x7fc16783de80b7) (w 0x61c0c181d709e6 0xf3c17781230746 0x133426e871f0982 0xee40c881bb048e)) (q (w 0x138c29983f302f2 0x148428b800b062e 0x26629885290a4e 0xf74074c367025d) (w 0x144a07cc3f303fe 0xbac178866b01da 0xfcc07483da81fb 0x70c27940e98a62))) (q (q (w 0x85c074851b01fa 0xf3c17780f90a3e 0xadc2908517032e 0x64426e84cd00b6) (w 0x74295851d07e6 0x3a6298804f0a52 0x20c28f819904f5 0x1494007866b019e)) (q (w 0x11bc07483b70f4e 0xa3429983f3035e 0x147404c8531063e 0xc4027805b056e) (w 0x13c271801d0a56 0x76016805b056e 0x2a016c2cb03d1 0x1042e040318f2a)))))) (q (q (q (q (q (w 0x10430d404f89fa 0x1e400e405b8a1e 0x266158829e8107 0x2a074c3b50015) (w 0x1c00540f98cbe 0x157c1e283f0800f 0x22a082c36d01fb 0xc642ae412782ee)) (q (w 0x13d2096c55f0ae6 0x145209bc4f901b2 0x4de09b80e301b6 0x17720a1c3a70be9) (w 0xa20a4c5e10e26 0xa609281870382 0x2a0abc2c50015 0xc74005415b8792))) (q (q (w 0x5d61cd832282c3 0x8ba0bfc25b0469 0x96c1e9418f84b6 0x68612d83d48333) (w 0xf420d3c25b079d 0x96c1c441c384b6 0x79612d83dc83af 0x472100c25b0461)) (q (w 0xe6c190411d84b6 0x60612d81808407 0x6aa102c37f0015 0x96c0c841ab8736) (w 0x65e12d81968323 0x6ea0d7c25b035d 0x96c0de41bb84b6 0x6fe12d81be837b)))) (q (q (q (w 0x7d20ecc25b03b1 0x96c10841f584b6 0x50612d8140840f 0x1db2105c5a30015) (w 0x66c005420d84b6 0x83e12d83348337 0x2a108c25b048d 0x96c13542158f06)) (q (w 0x8863dd800a8437 0x612112c25b0511 0x96c017418584b6 0x8be12d828e805f) (w 0xa42118c25b0845 0x96c247423584b6 0x8e612d8292846f 0x2a00dc39b0035))) (q (q (w 0x96c14c423d891a 0x93e12d82a2848f 0xb3212ec39b04b9 0x1bc005425f8736) (w 0x2e612d80b880df 0x2a007c00f0015 0xe6c29c426b87c6 0x9f612d832684e3)) (q (w 0xeca142c25b07c1 0x96c0dc428784b6 0x27e12d809e8373 0x134a065c25b0195) (w 0x96c073428984b6 0x7ae12d81ea81cf 0x51207ac39b01e9 0x96c059414584b6))))) (q (q (q (q (w 0x4e612d81388167 0x2a147c25b0731 0x106400542818502 0xa4612d83868017) (w 0x1a2036c25b00d9 0x96c04e406984b6 0x78c0a38232813b 0x7040d8840703f6)) (q (w 0x71620b846f038a 0x1e8a077c0ef0bc1 0x17c42f685eb062e 0x119422a87ac83c7) (w 0x76418b87c48467 0xa4e19f873684b7 0xa5e2de818701e9 0x79214cc1870301))) (q (q (w 0x12540bc429b86ce 0x1d042de42a38b9e 0x2cc06e80df09fa 0x8ac180801d0032) (w 0xdc2dd853b03fa 0x16f206ec2a30ba2 0x6206ec0dd0566 0x37e2e78179069e)) (q (w 0x3b42de80190019 0x173c182825f0626 0x174433a84fd01ae 0x146c2ad80dd01be) (w 0x394053819281bb 0x37605880dc814f 0xd3c2de80d50d65 0x1dea06ac6750a76)))) (q (q (q (w 0x35427e80d701c6 0x7fc05940d58a36 0x37e2dd80d50ba2 0x7ca071c0d50019) (w 0x38a072c30301da 0x18c2e780df060a 0x18e07285bd0032 0x13c09c821f0b75)) (q (w 0x37e06a82270ab6 0x1682071c0410d65 0x19d403185c301be 0x30c33e81ae81bf) (w 0x3540ab8729011e 0x37c053855b01ba 0x170433a84fd01c6 0x7dc195406380c6))) (q (q (w 0xfac15b8120814f 0x37e0fe80b281ab 0x3561c1830101a9 0x38e0db84b10369) (w 0x1be0cd806f0441 0x802072c4c10375 0x11bc0c741938392 0x1c9c2fd418f835e)) (q (w 0xa940eb419b87f6 0xc6c051801e836b 0x66c1fd85d2803f 0x6de10f85d48337) (w 0x129408a86df07e9 0x8fc0df81bd0906 0x10ba115c3510482 0x89c2b081bf0082))))))) (q (q (q (q (q (q (w 0x5dc2818241047e 0x8ae2fe80850456 0x1cd212fc2270ac1 0x1e400f85ff04ce) (w 0x90c120852101b2 0xdc2ea80d10bd2 0x21412f822b04a2 0xaf40758126803f)) (q (w 0x32c0e3805c824f 0x120408382190bd2 0x3dc214842b0842 0x49c281804101ae) (w 0x90411f85210106 0x59c0e0802c80bb 0x83c118828503fa 0x86422f84650bd2))) (q (q (w 0x2441838427084a 0x104069821f0baa 0x1f2a001c0030c02 0xc281817706f2) (w 0x7c302805d0a82 0xb610c85e88007 0x7fc13d80290895 0x29e053819280bb)) (q (w 0x32e12182450dfd 0x1cd2069c1610d51 0xac2ff825104e6 0x90c12280d3030e) (w 0xc2fe801f0c0a 0x90421b4003836e 0xc2d3401f8486 0x158411385a68007)))) (q (q (q (w 0xbf433b40038006 0x654281402b82ae 0x45c08a8041054a 0x17fc2a0802b0bfa) (w 0xa2c237801f050a 0x76424081bf035e 0x89c2b08241047e 0x87c2ea82190bd2)) (q (w 0x19cc0ec402b867a 0x91411f802b065e 0x97a015c0030c06 0x39406540d3803e) (w 0xae0db802b0197 0x169a065c0cb0ba9 0x87c2d3402b8056 0xb40e4860a81cb))) (q (q (w 0xd52015c5a70056 0x12a4197811500a6 0x6ec0ec871f0902 0x180c1228241047e) (w 0xb601586050006 0xcbc19e82b10725 0xd9c11f81bb0e3e 0x9140ec84a906aa)) (q (w 0xc301802b0c0a 0xe01685fd0482 0x7a015c0d90a41 0x1542ba401f8516) (w 0x14e07280ca805b 0x6ec38f87130c15 0x181c3018245047e 0x7dc3f340558006))))) (q (q (q (q (w 0xac14281930a82 0x17a40e482270ac2 0xd9c30585a70432 0x76423784a907ea) (w 0xae07285d5035e 0x6fc2ea801f0ac1 0x17fa00fc21f044e 0x6fc14580d300de)) (q (w 0x14c10f85d502c2 0x14e0d685a700aa 0x1834015801f0bfd 0x18140ec84a90912) (w 0x181c122824100a6 0x16fa001c5a70006 0xe2d380030446 0x7e018811b0109))) (q (q (w 0x47c018815f0f21 0x7e064801f02c2 0x7a015c1610f21 0x1a9c1e6403185aa) (w 0x1012029c0c100b6 0x109426884650386 0x1c404180530852 0x18c0758019067a)) (q (w 0x84c111877d044e 0x7b411d81ef019e 0x3a41db81a903ee 0xfac0a887050626) (w 0x9a407c80310112 0xdec10580390676 0x812015c02b02c2 0xac00fc01f05aa)))) (q (q (q (w 0x10c05080c28057 0x5bc06d827c8063 0x30c32b817e8073 0x140406b855e80a7) (w 0x1b5a02ac1370a3e 0x178202dc02b02c2 0x17d42e58647071a 0x16c00f40898c92)) (q (w 0x16e1a181a6803f 0x2862fa80ef0165 0x81c05081b10435 0x88c2e580ef0bc2) (w 0x2bc04780d1010a 0x2ac05487a10ada 0xa22050c2c70e52 0x19d428540a98466))) (q (q (w 0xdc2f0809f01ae 0x2c42b680a10c4a 0xc0c0f940ab8a5a 0x142c0208138815f) (w 0x185c10e85e10cea 0x3640508625015e 0x85c2fa80b10ada 0x2ae29680ab0b96)) (q (w 0x17841d281ff0171 0xfa41db8198815f 0x7dc18284d10c8e 0xe4405c86490852) (w 0xdc2f083a5015e 0x17d406485cb038e 0x2ac06780ed0a5a 0x2c42b680a10c4a)))))) (q (q (q (q (q (w 0x172c04182068157 0x15b43ef87a10192 0x28605880ab0142 0x102a002c0030009) (w 0xc20640ab8006 0x2e6001842c815f 0xffa060c00308f1 0xc20140cb8006)) (q (w 0x35e001874a81a7 0x1f3a06dc0030b61 0xc04d40e58006 0x29600180a48137) (w 0x1f72035c00300d5 0xc09a40e98006 0x3de001828681db 0x4fa05fc003017d))) (q (q (w 0xc02340f98006 0x1b6001806c808f 0x122001c003007d 0x2ec049403f843e) (w 0x24e048822e8093 0x41e2e982390b79 0x14613a80510255 0x17cc2ef838d0c81)) (q (w 0x21208ac6430b92 0x1f1c07d405180a2 0x1de402880ff00a2 0x3ee0ab82e680a3) (w 0x81a07fc0c90ba1 0xb2a08bc21b0362 0x44052411b804a 0x46011808d00ca)))) (q (q (q (w 0x8e383868d0325 0xf1c0e681a50401 0x17b405185d280cb 0x1fe069807e811b) (w 0x152052c4430aa5 0x2c4068805f0cea 0xce019864e80ab 0x212069c0c5020d)) (q (w 0xa440e1403f807e 0x47e39082d8820f 0x36a030c0ab00c1 0x13440d040db808a) (w 0x1102093c33d0852 0x8b4014412b8156 0x4d62ab87928053 0x117c0c8846500b9))) (q (q (w 0x5dc3e5405d837a 0x15cc0ff802e827f 0x98c03480ca82a3 0xc42e285c90172) (w 0x13fa05cc1bf082a 0x57e04182350cea 0x16ec0af808305ad 0x2140df84150446)) (q (w 0x5fe1a4817882bf 0x372027c13f009d 0x214111813f8106 0x66604185bc832b) (w 0x1540af8195049d 0xaec382834c82bf 0xc440bd83810cea 0x5ee33582230016))))) (q (q (q (q (w 0x64c0cac1f70f61 0x1aa0d0c2230b76 0x4741038181008a 0xd2411185bb0106) (w 0x11bc0d085e70d46 0x6fc20a8031035e 0x57c04285e50ba6 0x14ec24a828480d7)) (q (w 0x20c03185bd02bf 0x1424282c28343 0xd741708069059e 0x88c0d0400584c6) (w 0x11bc035824f010a 0xc0c189406b835e 0x33c171805f057a 0x1492035c0bb00d6))) (q (q (w 0x2da06cc5ed01b2 0x88c2e181c9061a 0x17b431480d9010a 0x19ea035c06b0bb2) (w 0xe3430e40d98076 0x17ac2eb861b0b82 0xd6c0bc85e68343 0x36409c41798bca)) (q (w 0x11bc0d0817901b3 0x1ac13880c9035e 0x4a415787e88343 0xad40fd81628253) (w 0x32e06580ab01ce 0xd2c05981f70015 0x1ac2f581a10192 0x39e140817a8017)))) (q (q (q (w 0x4a400483810e09 0x39c11486b501aa 0x68405d82510502 0x5743f440098016) (w 0x2e12882af0542 0x8a2073c1730fc5 0xd2c059400b8016 0x175c30e81ff0192)) (q (w 0x26004806b0bd6 0x15da094c3d70a39 0xd6c158873504fe 0x14a0aec5d30bca) (w 0x1fa401d801902ca 0x14e05182b10cf6 0x643ab81270721 0x17e41588735003a))) (q (q (w 0x9440ae80530b7a 0x2a004c0c90012 0x324035860f0176 0x2ec0ac40098012) (w 0x24171806b007e 0x2e07583088013 0xfe041867505ad 0x6fc01c841509fe)) (q (w 0x14e2dd835b0bc2 0x324029813f049d 0xc343d640538012 0x116406485c30392) (w 0x14c2ec8629035e 0x136026867a80a7 0x1ae042803909fe 0x1412093c0390c49)))))))) (q (q (q (q (q (q (q (w 0x7240428127009a 0x14a026c6290b86 0xe4428f405380aa 0x6bc064867d0b7a) (w 0x154093c5d30bda 0x20c2e5405380a6 0x1894064824f027f 0x14120acc0090bc2)) (q (w 0x1f4095415d8016 0x1a40cf818101c6 0x64c131816902da 0x16ec1ad85df04da) (w 0x116423785db0bca 0x2040d7867d0062 0x1722095c3ef094a 0x11400281638106))) (q (q (w 0x4ac0518139049e 0x6bc33e80310102 0xfbc25281bf0516 0x18ac0fb815c800b) (w 0xe340c9803900ae 0x176431485c30392 0x3240d7846f0176 0x14147403182b2)) (q (w 0x56401580c90062 0x16029832d0176 0x241ad806b0bc1 0x14ea015c0c9000a) (w 0xaa018c06301be 0x324026800501b2 0x9da002c009000a 0x2bc14e82e1090e)))) (q (q (q (w 0x10c00f807b02c6 0x4e4127828b008a 0x17ac06285bd037e 0x2342f6858100a6) (w 0x174c06c80050ba6 0x1cfa002c0050bda 0x1540024009860a 0x1f640fc80b2800b)) (q (w 0x5b420b84bf0052 0x3e40d783ef02d2 0x16642e78647030e 0x174327401f8c62) (w 0x2fa015c6310b9e 0x5a40b68043008a 0x212021c0f9023a 0x1f32022c05104aa))) (q (q (w 0x8a415b83790eea 0x13606480bb000a 0x179400f83d90055 0x4640bc401f8c36) (w 0x2ca015c0c9000a 0x14ec0fe8051892a 0x724041829880a7 0x13400f802b01ba)) (q (w 0x7e19683510192 0x1ba015c18901d1 0x7c0b0804d8192 0xbd4022401f800a) (w 0x7e002801f04e6 0xbdc347819b09d1 0x11616d82eb05f2 0x17ec20082bf0ecd))))) (q (q (q (q (w 0x140dd84c10232 0x174c2de81870bf2 0x15e00f80c5003e 0x584037801f0189) (w 0x7e02a800500ae 0x173c2a8818703e1 0x45c14240578bca 0x644232809103fa)) (q (w 0xe0c0ad857a80d7 0x1a52040c3eb07d2 0x204090857b02b6 0x81a040c2fb01ce) (w 0x12057c11d01b6 0x32402840bf84ba 0x2fe05f819b018b 0x81c2be802b0bad))) (q (q (w 0x2d414c8181023a 0x37400c802b8106 0x1416d80bf01b3 0xd6c00640bf8192) (w 0x6bc20b805701b7 0x37e00282f70192 0x14dc2a380830085 0x37c0f381fd00a6)) (q (w 0x32405f80c501de 0x32400282db01b2 0x64c02c85d08087 0xaa029c19b00ae) (w 0x14c06e80330392 0x105c0218089022a 0x2fc0c881af08ca 0x32400f800505b6)))) (q (q (q (w 0x15dc09087508057 0xe04040870507d6 0x10e17b82b701ce 0x8a4021819b00a1) (w 0x1401580c90176 0x742be80108087 0x20c05b811d040e 0x10c05a80630032)) (q (w 0x6440df841f082a 0x4600280c905b6 0x1417b80db0bc9 0x20c05b401d8192) (w 0x57c03587a90087 0x10a028c19108ca 0x740288063092a 0x40c6401d8192))) (q (q (w 0x10e422780e301e2 0x1a8c104816d080e 0x179c13681930372 0x15f42f285bb06b6) (w 0x1044015832d0bb6 0x64423280890376 0x600e80c90022 0x15e40ce806701ed)) (q (w 0x1ac0f8817d0b8a 0x8943d481250122 0x6fc20a819b0166 0x10a015c1af082e) (w 0xac03180330392 0x119404481150002 0x7c008801d0322 0x20c06640018192)))))) (q (q (q (q (q (w 0x16f42e981870023 0x4ec28f401d8192 0x20c11a85008067 0x19ac019853f01d6) (w 0x17ac2e9800505ea 0x3240df84150b7a 0x442de40438002 0x76000801c8023)) (q (w 0x3ea004c0eb0011 0x242808185011e 0x174c17b80330a7e 0x42c13c40098b7a) (w 0x81c05781e10936 0x16f42c080830022 0x17d400e80090bf6 0x17ac0df84150086))) (q (q (w 0xcb400085d30be6 0x6064801f000a 0xb7a004c26704d5 0x1fbc00080050562) (w 0x4600f800102ea 0x1400882f50011 0x24a000c0550002 0x1a4076400583fa)) (q (w 0x4e400981eb06aa 0x1f440424009849e 0x2443f982e88023 0xafc0a9401d811e) (w 0x26c30f84068067 0x88c2e740438146 0x554314405180ba 0x60c07b808f0146)))) (q (q (q (w 0x8441d182bf0316 0x6ec26085990c62 0x4cc0a6835680a7 0x166138864e80af) (w 0x1544182837b07d5 0x1a62f281f703fa 0x1a411280290279 0x6bc20b85e50c62)) (q (w 0x19d42a8402986a2 0xa401c82890a1e 0xa60c884650bca 0x7ac00980270155) (w 0x7740ed82070186 0x40c26482d10316 0x10540fc81fb081e 0x9e0dd84c1037e))) (q (q (w 0xd4130801d0c51 0xe7c16980f70e92 0x14c416880650316 0x14c0d1847b0992) (w 0x18c40918027044a 0x644232864f0b32 0x130438f81bf0516 0x9a00ec3170376)) (q (w 0x74059827d02da 0x12940148641062e 0x193c02c864707de 0x18c42cc863b0bca) (w 0xf4061401d8002 0x1dc03a806d0156 0x40c20381710006 0xc1a282468007))))) (q (q (q (q (w 0x7ec29981d304fa 0x18cc2f3838503f2 0x10540c884650b3a 0x74c2994027837e) (w 0x1eb2013c0270166 0x9c31e40298106 0x9e00e800104e2 0xd6042822300c5)) (q (w 0x8b41fe814f06e5 0xa54029c1cf03a2 0x15f42ed81910966 0x177400e80270bc2) (w 0x2ca02cc3510002 0xdac3d540658692 0x73c0e8822d07fa 0x176c0c884b30392))) (q (q (w 0x44a034c0650afa 0x1cec21f85d9007e 0xedc1de84ff0862 0x8dc01c816902da) (w 0x52400b806904fa 0x1642ef841b0526 0x17742f0806503ee 0x9c00e85db0afa)) (q (w 0x6fc20a8191099a 0xfe00081bb0e3e 0x149c28b80530a51 0x1661a881d30a5a) (w 0x152429483050179 0x1a6064853a80cb 0x18b429683450005 0xedc3eb81c30b22)))) (q (q (q (w 0x194034830507d2 0x64426684650052 0x6ec20881bf082a 0x7ec0fc81fd03ee) (w 0x644259805904fa 0x1408d830680b3 0x6d2032c1bf082a 0x3ac0d5831306ce)) (q (w 0x13d403281cb060a 0x14a419f816f02d2 0x644259852d0a4e 0x1960e881d3039e) (w 0x94009818b00c1 0xc1c0f880f3028e 0x6fc20a800502fa 0x892002c1af082e))) (q (q (w 0xd4402c80b300ca 0xfc0008027003a 0xd9c05683ec80b3 0x14a40e583fd060a) (w 0x5c3a240618a5a 0x1a6218871300cb 0x12cc0e9822d00c1 0x1860fe81f70322)) (q (w 0xc5c2188065065d 0x151c19f816d0526 0x3bc361854b0a6e 0x142c0b5800280cb) (w 0x1644316852d0cea 0xa5433a850680d7 0xa4032806b0072 0x6fc20a819108ca))))))) (q (q (q (q (q (q (w 0x7f40dd871f0822 0x18413e81fb03f2 0xa4c02b80688053 0x149c28b8529062e) (w 0x74c0e8852b0a5a 0x2cc1128193039e 0x7401f80590052 0x1c7c0c88465004e)) (q (w 0x41f784a50376 0x12cc029801a8053 0x1674319863d0322 0x3fa01fc3510c92) (w 0x119400e803f0326 0x9c01480010322 0x7240e887aa807f 0x7e400b859d0c66))) (q (q (w 0xa4c00d85e703f6 0x18f432183170e26 0x6e32481bb0e3e 0x73c0e881690f55) (w 0x6c05982250326 0xc5c1498713002e 0x1674324803f0c86 0x1c7c014863d0c66)) (q (w 0x40c881bb08ca 0xa00dc027003a 0x105405181e9028e 0x7fc0d78417037e) (w 0x83413d80c7024a 0xa00ec19108ca 0xbe424c850f02ce 0x14c4106801d0c52)))) (q (q (q (w 0x9ec09280050aa2 0x18c42cc85e5018e 0x10540c88465070a 0x5fc00d401d837e) (w 0x9e00d8351003a 0xe54194833d0ca5 0x74c1b3814d0a52 0x9ec0f28165024a)) (q (w 0x1a8c01381ff018e 0x137438f801d0772 0x40c881bb08ca 0x761a883850036) (w 0x14c409281cd0005 0x105423284a500ae 0x64418b83ef0166 0x19040ff80c7037e))) (q (q (w 0x18c42cc863b0bca 0x741c2801b0002 0x9e2c683288007 0x9c01a80c90055) (w 0x7240e781e5029a 0x31c05984dd024a 0xee41c283d90322 0x74001817f03fe)) (q (w 0xd4402840038036 0x762f280850c62 0x3041a08145065d 0xc5c132809d077e) (w 0x49400e864106d2 0x31c05986d30ce6 0x179432381ff04de 0x7631885990c76))))) (q (q (q (q (w 0xee42ee82530bc1 0x1401a80a4804f 0x7fc05981c907b2 0x1a72002c0c7003a) (w 0xc5c108805b059e 0x53400283690c6e 0x137409281cf03ca 0x31c0598259099a)) (q (w 0x9c0ff83b90322 0x6c0008003003a 0x8bc12e808c8007 0x1bcc098832b03ee) (w 0x400185d30406 0x6e0648296800b 0x7604782e90119 0x72013c68f07d5))) (q (q (w 0x3da00ec08d05ee 0x81c10d80670306 0x7401981548053 0x6aa015c08f011a) (w 0x234048853f05fe 0x104c2f540338ba6 0xec1db80990e76 0x77c0ed80c301ea)) (q (w 0x17c41aa825b04c2 0xfbc25281bf082a 0xd60fb85f30d4a 0x78a013c0270bf5) (w 0x2413083530132 0x30c01d802705b6 0x7dc01a83670066 0x6fc20a83850ba6)))) (q (q (q (w 0x435283ef094a 0xc2fd80050be6 0x130401585d28013 0xae1f784a50376) (w 0x1a942f9800901a6 0xc2fd8001000a 0x2141118198800b 0xc3c2f54009840e)) (q (w 0x7429f82730fb6 0xa94004808d0122 0x17d419f85d303ae 0x64425985f10bf2) (w 0xc2fd8001000a 0xd9c37d85fa8013 0x8bc0988360803b 0xd9c019801d03ee))) (q (q (w 0x17ec2e982030012 0x42004c0010006 0x461fe825b02ca 0xb3c11180830171) (w 0xa7412582e1010a 0x5c14585810bd6 0x1c7c2f8833f0662 0xac10381bf0376)) (q (w 0x1a142f686a50be6 0xac061803b0492 0x17cc35281bf082a 0xa409181c2802f) (w 0x9c1f281f7076e 0xd9c00b82db05ee 0xac061803b0022 0x17cc0a18331021a)))))) (q (q (q (q (q (w 0x105438f80090d4a 0x6ec19f84b3099a 0x142fa8191037e 0x174c2f785810bf6) (w 0x400185f10bf2 0xbac0ee804a800b 0x23c1dc825703ca 0x384152812e8013)) (q (w 0x98413985eb0082 0x126417483670a02 0x244022853f0012 0x17e42e9808f011a) (w 0x6fc241819109ba 0x2600081bb0982 0xfdc1588269053d 0x17b40a0853f0cea))) (q (q (w 0x64426e85d30176 0xec0d784170516 0x460df84150186 0x12641cb819b0535) (w 0x21428082bd02ee 0x5e1ec85eb0cda 0x11400b82b10211 0x24061803b0022)) (q (w 0x13742fc80050772 0xc0df84150322 0x141dc85f10866 0x6c00080030bf2) (w 0x174c2fc80050772 0x32001c0010006 0x1618285e50692 0x7dc1f5824d07d1)))) (q (q (q (w 0x136400280488013 0x4606483aa800b 0x1f4021810f0d11 0x2dc0a581f903ba) (w 0x161c13681c90326 0x10440c884650146 0x18a431080110376 0x1600080050146)) (q (w 0xc008c15702a9 0x23c00840178bce 0x3ea008c003000a 0x244008855305f2) (w 0x23c0018005002e 0x4603c851c800b 0x21411180178b76 0x21200dc005040e))) (q (q (w 0x3940e2401d805a 0x81c0d78039007a 0x173c04f8530804f 0xa600d86290192) (w 0xddc053804f0451 0x724006402b8176 0x17241b885c0801b 0x85415f800d0b86)) (q (w 0x3c003802b063e 0x1cc145819108ca 0x81c0df84150186 0x1e00080030192) (w 0x1a006c03d0195 0x57a003c0010fee 0x24294402b80c6 0x1e426684b3027e))))) (q (q (q (q (w 0x6442328193040e 0x644232800f0056 0x1c00180010192 0x26002801b0052) (w 0x1ec010800d008d 0x18b42e580a10926 0x74009828d0b22 0x171c03c8528801b)) (q (w 0x64018400f840e 0x11c01281f4803b 0x7403d80270366 0x9241998713064a) (w 0xec039828d023e 0x3419f86530026 0x11940df84150186 0x6ec38f82070322))) (q (q (w 0x1c00480c9001e 0xa400d80050002 0x174403c8532800f 0x1c10380c90013) (w 0x75418f4007800a 0xc003815700de 0x81c00480010192 0x2ca002c0050192)) (q (w 0x28c06485cf022e 0x142f281ff0c52 0x19ac1888128800f 0x40c08880d68013) (w 0x241d2816d0372 0x17742ec82090606 0x7240c985db0afa 0x1241d5826d071a)))) (q (q (q (w 0x260c884650d46 0x15e4033802500fd 0xe3410d822f03a6 0x4c00b81ff04f6) (w 0x105400482070186 0x3240c881bf08ca 0x1c00180050002 0x81c04780030442)) (q (w 0x1e06485bb0022 0x1c0ff80190165 0x1609380050192 0x1e00280030479) (w 0x14003831f0099 0x602a80010006 0xe0e783c3020d 0x15b2002c4090109))) (q (q (w 0x6442324007852a 0x157c2b48007014e 0x15740a881ad06da 0x6b406880010abe) (w 0x15b41bb8086800f 0x15a2004c569052a 0xaf409b400d852a 0x33c0c781650116)) (q (w 0x342b6800f83fe 0xdb42af80090ae6 0x42ae8007035a 0x111a003c0b101a2) (w 0x1e00380d10002 0x14d2004c0b10ab9 0x7dc0fe85730016 0x159c01780fd00ba))))))))) (q (q (q (q (w 0x15c4172855d0abe 0x34400f8351035a 0x2e02a80b1000e 0x4d2006c77f0ae5) (w 0x3406a8305000a 0x4043e040058ae2 0x2ac220844901c6 0x115422e8689002a)) (q (w 0x8c2328097012a 0x14d40fe82890152 0x15c41968351000a 0x157c02a81870aaa) (w 0x6b42b882e50aba 0x2c0688007003e 0x2c403840058162 0x1400380d1003e))) (q (q (w 0x344000855c800b 0x2e0688000800f 0x42af40098012 0x438d400d81a2) (w 0x7f429a401181a2 0x2c4082802f0cea 0x6b400480110002 0xa0c273401381a2)) (q (w 0xc140cb8313076e 0x33c02f836d0ae2 0x34400081ad0026 0xd1c12340138162) (w 0x99423d82d30182 0x4b40ff80030cca 0x15ac2aa85670ae6 0xdb42b8855f0ada)))) (q (q (w 0x1aac00481ad0002 0x133423280d107de 0x2c400980050322 0x40ca802e8007) (w 0xc0d6801101a2 0x542002c0550162 0x140d680d10002 0x260588009001a)) (q (w 0x41b6800f0ae5 0xc00281ad01a2 0x2c400480070022 0x400586b28003) (w 0x370192 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h95 h97 h107 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106) u114 114)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1507,Z3318,Z4087⟩,⟨(R u107 Z551 107),(R u102 (R u98 Z1942 98) 102),Z3684,(R u107 Z551 107)⟩,⟨(R u18 Z890 18),(R u112 (R u102 Z2369 102) 112),Z3903,(R u18 Z890 18)⟩,⟨Z1239,(R u102 Z2793 102),Z3987,Z1239⟩⟩,⟨⟨Z194,(R u127 (R u95 Z1595 95) 127),Z3434,Z4127⟩,⟨Z633,(R (R Z2009 u111 111) u119 119),Z3789,Z633⟩,⟨Z967,(R (R Z2538 u97 97) u114 114),(R Z3926 u76 76),Z967⟩,⟨(R u18 Z1299 18),(R (R Z2933 u59 59) u61 61),(R Z4017 u23 23),(R u18 Z1299 18)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1666 1) 34),Z3505,(R Z4160 u124 124)⟩,⟨(R Z747 u31 31),Z2070,Z3837,(R Z747 u31 31)⟩,⟨Z1069,Z2653,Z3947,Z1069⟩,⟨Z1395,Z2977,Z4038,Z1395⟩⟩,⟨⟨Z401,Z1852,Z3596,Z401⟩,⟨Z791,(R Z2300 u61 61),Z3875,Z791⟩,⟨(R u95 Z1169 95),(R (R Z2748 u119 119) u125 125),Z3967,(R u95 Z1169 95)⟩,⟨Z1464,(R Z3201 u61 61),Z4061,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1515,Z3324,Z4097⟩,⟨(R u107 Z558 107),(R u102 (R u98 Z1949 98) 102),Z3733,(R u107 Z558 107)⟩,⟨(R u82 Z910 82),(R u63 Z2398 63),Z3913,(R u82 Z910 82)⟩,⟨Z1251,(R Z2880 u55 55),Z3998,Z1251⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1600 95),Z3463,(R Z4131 u124 124)⟩,⟨Z651,Z2021,Z3806,Z651⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2560 18) 34),(R Z3934 u76 76),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),Z2946,(R Z4022 u23 23),(R u82 Z1323 82)⟩⟩,⟨⟨Z333,Z1746,Z3524,Z4164⟩,⟨(R u95 Z753 95),(R u107 Z2106 107),Z3849,(R u95 Z753 95)⟩,⟨(R u18 Z1081 18),Z2665,Z3955,(R u18 Z1081 18)⟩,⟨Z1401,Z2998,Z4045,Z1401⟩⟩,⟨⟨(R u1 Z421 1),(R u102 Z1881 102),Z3616,(R u1 Z421 1)⟩,⟨(R u112 Z813 112),(R (R Z2326 u111 111) u125 125),Z3881,(R u112 Z813 112)⟩,⟨Z1197,Z2755,Z3975,Z1197⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3226 u125 125) u128 128),Z4065,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1542,Z3333,Z4106⟩,⟨Z621,Z1969,Z3749,Z621⟩,⟨Z937,(R u112 (R u108 Z2479 108) 112),Z3917,Z937⟩,⟨Z1268,Z2904,Z4009,Z1268⟩⟩,⟨⟨(R u65 Z232 65),(R Z1629 u31 31),Z3488,(R Z4149 u124 124)⟩,⟨Z664,(R u112 Z2045 112),Z3823,Z664⟩,⟨Z1023,(R (R Z2616 u55 55) u59 59),(R (R Z3938 u76 76) u124 124),Z1023⟩,⟨Z1344,(R (R Z2960 u123 123) u125 125),(R Z4029 u23 23),Z1344⟩⟩,⟨⟨Z342,(R u107 Z1789 107),Z3559,Z342⟩,⟨Z778,(R u34 Z2125 34),Z3860,Z778⟩,⟨(R u82 Z1107 82),Z2700,(R Z3959 u124 124),(R u82 Z1107 82)⟩,⟨Z1412,(R Z3093 u59 59),Z4049,Z1412⟩⟩,⟨⟨(R u65 Z452 65),(R u102 Z1888 102),Z3620,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2348,Z3885,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1205 u23 23),(R Z2776 u38 38),(R Z3979 u124 124),(R Z1205 u23 23)⟩,⟨Z1479,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4073,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R u95 Z1588 95) 127),Z3341,Z4111⟩,⟨Z628,(R Z1984 u55 55),Z3773,Z628⟩,⟨Z961,Z2511,(R (R Z3922 u23 23) u76 76),Z961⟩,⟨Z1280,(R (R Z2910 u119 119) u128 128),(R Z4013 u124 124),Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1634 95),Z3495,Z4155⟩,⟨Z721,(R u112 (R u102 Z2052 102) 112),Z3830,Z721⟩,⟨(R Z1046 u23 23),(R (R Z2645 u119 119) u123 123),(R Z3943 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2966,(R Z4033 u23 23),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z347,(R (R Z1795 u97 97) u100 100),Z3579,Z347⟩,⟨Z783,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3866,Z783⟩,⟨(R u95 Z1157 95),(R (R Z2724 u55 55) u61 61),(R Z3963 u23 23),(R u95 Z1157 95)⟩,⟨(R (R Z1446 u76 76) u124 124),Z3177,Z4055,(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨Z518,Z1898,Z3641,Z518⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2359 112),Z3897,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1228,(R u102 Z2782 102),Z3983,Z1228⟩,⟨Z1501,(R u63 Z3269 63),(R Z4077 u124 124),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1509,Z3319,Z4091⟩,⟨(R u107 Z554 107),(R u102 (R u98 Z1943 98) 102),Z3686,(R u107 Z554 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 (R u102 Z2370 102) 112),Z3904,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1242,Z2794,Z3988,Z1242⟩⟩,⟨⟨(R u1 Z205 1),(R u127 (R u95 Z1597 95) 127),Z3445,Z4128⟩,⟨Z634,(R (R Z2010 u111 111) u119 119),Z3801,Z634⟩,⟨(R u18 Z972 18),(R (R Z2539 u97 97) u114 114),(R Z3928 u76 76),(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),(R (R Z2934 u59 59) u61 61),(R Z4018 u23 23),(R u18 Z1303 18)⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1668 1) 34),Z3506,Z4161⟩,⟨(R Z748 u31 31),(R Z2088 u43 43),Z3840,(R Z748 u31 31)⟩,⟨Z1070,Z2655,Z3949,Z1070⟩,⟨Z1398,Z2978,Z4040,Z1398⟩⟩,⟨⟨Z403,Z1866,Z3613,Z403⟩,⟨Z794,(R Z2302 u61 61),Z3876,Z794⟩,⟨(R Z1178 u119 119),(R (R Z2750 u119 119) u125 125),Z3969,(R Z1178 u119 119)⟩,⟨(R Z1468 u31 31),Z3221,Z4062,(R Z1468 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1516,Z3325,(R Z4099 u124 124)⟩,⟨(R Z588 u44 44),(R u102 Z1955 102),Z3735,(R Z588 u44 44)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u63 Z2402 63),Z3914,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1254,(R Z2881 u55 55),Z4006,Z1254⟩⟩,⟨⟨(R u1 Z213 1),Z1606,Z3464,Z4132⟩,⟨Z657,Z2030,Z3809,Z657⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2561 18) 34),(R Z3935 u76 76),(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2948,(R Z4024 u23 23),(R u82 Z1332 82)⟩⟩,⟨⟨Z335,Z1752,Z3525,(R Z4165 u124 124)⟩,⟨(R u95 Z758 95),Z2109,Z3854,(R u95 Z758 95)⟩,⟨(R u18 Z1087 18),Z2680,Z3956,(R u18 Z1087 18)⟩,⟨Z1404,(R (R (R Z3015 u106 106) u114 114) u124 124),Z4046,Z1404⟩⟩,⟨⟨(R u1 Z423 1),(R u102 Z1882 102),Z3617,(R u1 Z423 1)⟩,⟨(R u112 Z818 112),Z2329,Z3882,(R u112 Z818 112)⟩,⟨Z1199,Z2757,Z3976,Z1199⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3227 u125 125) u128 128),Z4067,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1547,Z3335,Z4108⟩,⟨Z622,(R Z1979 u55 55),Z3756,Z622⟩,⟨(R Z938 u23 23),(R (R u112 (R Z2485 u111 111) 112) u128 128),(R Z3918 u76 76),(R Z938 u23 23)⟩,⟨Z1271,(R (R Z2906 u119 119) u128 128),Z4010,Z1271⟩⟩,⟨⟨(R u65 Z233 65),(R Z1630 u31 31),Z3489,Z4151⟩,⟨Z665,(R u112 Z2046 112),Z3826,Z665⟩,⟨Z1032,(R (R Z2619 u55 55) u59 59),(R Z3939 u76 76),Z1032⟩,⟨Z1355,(R (R Z2961 u123 123) u125 125),(R Z4030 u23 23),Z1355⟩⟩,⟨⟨Z344,(R u107 Z1790 107),Z3560,Z344⟩,⟨Z779,(R u34 Z2134 34),Z3861,Z779⟩,⟨(R u82 Z1109 82),Z2710,Z3960,(R u82 Z1109 82)⟩,⟨Z1413,(R (R Z3094 u44 44) u59 59),Z4050,Z1413⟩⟩,⟨⟨Z512,Z1892,Z3632,Z512⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2351 u38 38) u48 48),Z3886,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1215,(R Z2778 u38 38),Z3980,Z1215⟩,⟨(R u95 Z1484 95),(R u63 Z3265 63),Z4074,(R u95 Z1484 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u95 Z1589 95) 127),Z3385,(R Z4112 u124 124)⟩,⟨Z630,(R (R Z2005 u111 111) u119 119),Z3774,Z630⟩,⟨Z962,Z2512,(R Z3923 u76 76),Z962⟩,⟨Z1282,Z2912,(R Z4014 u124 124),Z1282⟩⟩,⟨⟨Z300,(R u95 Z1635 95),Z3496,(R Z4156 u124 124)⟩,⟨Z724,(R u102 Z2053 102),Z3832,Z724⟩,⟨Z1053,(R (R Z2646 u119 119) u123 123),Z3944,Z1053⟩,⟨(R u95 Z1379 95),Z2968,Z4034,(R u95 Z1379 95)⟩⟩,⟨⟨Z361,(R u34 Z1800 34),Z3582,Z361⟩,⟨Z785,Z2276,Z3868,Z785⟩,⟨Z1161,(R (R Z2726 u55 55) u61 61),Z3964,Z1161⟩,⟨Z1452,(R Z3198 u61 61),Z4057,Z1452⟩⟩,⟨⟨Z524,(R u102 (R u98 Z1932 98) 102),Z3644,Z524⟩,⟨(R u82 (R u65 Z862 65) 82),(R u102 Z2363 102),(R Z3900 u23 23),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1229,(R u102 Z2787 102),Z3984,Z1229⟩,⟨Z1502,(R u63 Z3271 63),Z4078,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1510,Z3321,Z4093⟩,⟨(R u107 Z556 107),(R u102 (R u98 Z1944 98) 102),Z3703,(R u107 Z556 107)⟩,⟨(R u82 Z901 82),(R u112 Z2371 112),Z3908,(R u82 Z901 82)⟩,⟨Z1247,Z2859,Z3994,Z1247⟩⟩,⟨⟨(R u1 Z206 1),(R u127 (R u95 Z1598 95) 127),Z3460,Z4129⟩,⟨Z643,Z2011,Z3803,Z643⟩,⟨(R u18 Z981 18),(R u34 (R u18 Z2551 18) 34),(R Z3930 u76 76),(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),(R (R Z2935 u59 59) u61 61),(R Z4019 u23 23),(R u18 Z1306 18)⟩⟩,⟨⟨Z318,(R u34 (R u1 Z1669 1) 34),Z3517,Z4162⟩,⟨(R Z749 u31 31),(R u107 Z2102 107),Z3841,(R Z749 u31 31)⟩,⟨Z1074,Z2656,Z3951,Z1074⟩,⟨Z1399,Z2989,Z4042,Z1399⟩⟩,⟨⟨(R u1 Z411 1),(R Z1875 u38 38),Z3614,(R u1 Z411 1)⟩,⟨(R u112 Z807 112),(R (R Z2323 u111 111) u125 125),Z3879,(R u112 Z807 112)⟩,⟨Z1182,(R (R Z2752 u119 119) u125 125),Z3971,Z1182⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),(R Z4063 u124 124),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1530,Z3327,Z4101⟩,⟨(R Z590 u44 44),Z1958,Z3739,(R Z590 u44 44)⟩,⟨Z917,(R u112 (R u108 Z2472 108) 112),Z3915,Z917⟩,⟨Z1260,(R Z2883 u55 55),Z4007,Z1260⟩⟩,⟨⟨(R u65 Z221 65),Z1617,Z3465,Z4145⟩,⟨Z660,(R u112 (R u102 Z2039 102) 112),Z3810,Z660⟩,⟨(R u82 Z1008 82),Z2594,(R Z3936 u76 76),(R u82 Z1008 82)⟩,⟨Z1341,Z2958,(R Z4026 u23 23),Z1341⟩⟩,⟨⟨Z336,Z1765,Z3546,Z4166⟩,⟨(R u95 Z764 95),(R (R Z2115 u97 97) u106 106),Z3858,(R u95 Z764 95)⟩,⟨(R u18 Z1089 18),(R (R (R Z2697 u100 100) u114 114) u124 124),Z3957,(R u18 Z1089 18)⟩,⟨Z1406,(R (R (R Z3017 u106 106) u114 114) u124 124),Z4047,Z1406⟩⟩,⟨⟨(R u65 Z449 65),(R u102 Z1886 102),Z3618,(R u65 Z449 65)⟩,⟨(R u112 Z819 112),Z2335,Z3883,(R u112 Z819 112)⟩,⟨Z1200,Z2762,Z3977,Z1200⟩,⟨(R u95 Z1475 95),(R Z3229 u128 128),Z4069,(R u95 Z1475 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 (R u95 Z1583 95) 127),Z3337,Z4109⟩,⟨Z624,Z1980,Z3763,Z624⟩,⟨(R Z940 u23 23),Z2488,(R Z3919 u76 76),(R Z940 u23 23)⟩,⟨Z1274,(R (R Z2907 u119 119) u128 128),Z4011,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R Z1631 u31 31),Z3491,Z4153⟩,⟨Z671,Z2047,Z3828,Z671⟩,⟨Z1043,(R (R Z2641 u119 119) u123 123),Z3940,Z1043⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2964 u123 123) u125 125),(R Z4031 u23 23),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z345,Z1791,Z3572,Z345⟩,⟨Z780,(R u108 (R u107 Z2198 107) 108),Z3862,Z780⟩,⟨(R u82 Z1113 82),(R (R Z2721 u55 55) u61 61),Z3961,(R u82 Z1113 82)⟩,⟨Z1414,(R (R Z3096 u44 44) u59 59),Z4051,Z1414⟩⟩,⟨⟨Z513,Z1893,Z3633,Z513⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 (R u102 Z2357 102) 112),(R Z3895 u76 76),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1217,(R Z2779 u38 38),(R Z3981 u23 23),Z1217⟩,⟨(R u95 Z1487 95),(R u63 Z3266 63),Z4075,(R u95 Z1487 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u95 Z1592 95) 127),Z3424,Z4113⟩,⟨Z631,(R Z2006 u111 111),Z3784,Z631⟩,⟨Z963,Z2525,(R Z3924 u76 76),Z963⟩,⟨(R u18 Z1290 18),Z2921,Z4015,(R u18 Z1290 18)⟩⟩,⟨⟨Z302,(R u95 Z1640 95),Z3498,Z4157⟩,⟨Z725,(R u112 Z2057 112),Z3833,Z725⟩,⟨Z1064,Z2647,Z3945,Z1064⟩,⟨(R Z1391 u123 123),Z2969,Z4035,(R Z1391 u123 123)⟩⟩,⟨⟨Z372,(R u34 Z1802 34),Z3589,Z372⟩,⟨Z788,(R Z2297 u61 61),Z3873,Z788⟩,⟨(R u95 Z1163 95),Z2736,Z3965,(R u95 Z1163 95)⟩,⟨Z1453,(R Z3199 u61 61),Z4059,Z1453⟩⟩,⟨⟨Z529,(R u102 (R u98 Z1936 98) 102),Z3670,Z529⟩,⟨(R u82 (R u65 Z864 65) 82),(R u102 Z2364 102),Z3901,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,Z2788,Z3985,Z1235⟩,⟨Z1503,(R u63 Z3273 63),Z4079,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1513,Z3323,Z4095⟩,⟨(R u107 Z557 107),(R u102 (R u98 Z1948 98) 102),Z3706,(R u107 Z557 107)⟩,⟨(R u82 Z903 82),(R u63 Z2396 63),Z3912,(R u82 Z903 82)⟩,⟨Z1248,Z2872,Z3997,Z1248⟩⟩,⟨⟨(R u1 Z207 1),(R u127 (R u95 Z1599 95) 127),Z3462,Z4130⟩,⟨Z648,Z2017,Z3805,Z648⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2557 18) 34),(R Z3932 u76 76),(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),(R (R Z2938 u59 59) u61 61),(R Z4020 u23 23),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z323 u23 23),(R (R u34 (R Z1729 u2 2) 34) u38 38),Z3521,(R Z4163 u124 124)⟩,⟨Z752,(R u107 Z2103 107),Z3848,Z752⟩,⟨(R u18 Z1077 18),Z2664,Z3953,(R u18 Z1077 18)⟩,⟨Z1400,Z2991,Z4044,Z1400⟩⟩,⟨⟨(R u1 Z420 1),(R u102 Z1880 102),Z3615,(R u1 Z420 1)⟩,⟨(R u112 Z812 112),(R (R Z2325 u111 111) u125 125),Z3880,(R u112 Z812 112)⟩,⟨Z1196,Z2753,Z3973,Z1196⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3225 u125 125) u128 128),Z4064,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1536,Z3328,Z4104⟩,⟨Z618,Z1959,Z3741,Z618⟩,⟨Z926,(R u112 (R u108 Z2474 108) 112),(R Z3916 u124 124),Z926⟩,⟨Z1265,(R Z2884 u55 55),Z4008,Z1265⟩⟩,⟨⟨(R u65 Z231 65),(R Z1628 u31 31),Z3467,Z4147⟩,⟨Z663,(R u102 Z2040 102),Z3813,Z663⟩,⟨(R u82 Z1009 82),(R (R Z2615 u55 55) u59 59),(R Z3937 u76 76),(R u82 Z1009 82)⟩,⟨Z1343,(R (R Z2959 u123 123) u125 125),(R Z4028 u23 23),Z1343⟩⟩,⟨⟨Z341,(R Z1768 u43 43),Z3553,(R Z4167 u124 124)⟩,⟨Z777,(R u34 Z2122 34),Z3859,Z777⟩,⟨(R u18 Z1094 18),(R (R (R Z2699 u100 100) u114 114) u124 124),Z3958,(R u18 Z1094 18)⟩,⟨Z1407,(R (R Z3092 u44 44) u59 59),(R Z4048 u124 124),Z1407⟩⟩,⟨⟨(R u65 Z450 65),(R u102 Z1887 102),Z3619,(R u65 Z450 65)⟩,⟨(R u112 Z823 112),Z2339,Z3884,(R u112 Z823 112)⟩,⟨Z1202,Z2768,Z3978,Z1202⟩,⟨Z1478,(R u63 Z3235 63),Z4071,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 (R u95 Z1586 95) 127),Z3339,Z4110⟩,⟨Z626,(R Z1982 u55 55),Z3765,Z626⟩,⟨Z950,Z2499,(R Z3920 u76 76),Z950⟩,⟨Z1277,(R (R Z2909 u119 119) u128 128),Z4012,Z1277⟩⟩,⟨⟨(R u65 Z238 65),Z1632,Z3493,Z4154⟩,⟨Z700,(R u112 (R u102 Z2051 102) 112),Z3829,Z700⟩,⟨(R Z1044 u23 23),(R (R Z2642 u119 119) u123 123),Z3941,(R Z1044 u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2965,(R (R Z4032 u23 23) u124 124),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z346,(R u107 Z1792 107),Z3575,Z346⟩,⟨Z782,(R u108 (R u107 Z2200 107) 108),Z3864,Z782⟩,⟨(R u82 Z1120 82),(R (R Z2722 u55 55) u61 61),Z3962,(R u82 Z1120 82)⟩,⟨Z1415,(R Z3097 u44 44),Z4053,Z1415⟩⟩,⟨⟨Z517,Z1894,Z3639,Z517⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2358 112),Z3896,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1218,Z2781,(R Z3982 u23 23),Z1218⟩,⟨Z1500,(R u63 Z3268 63),Z4076,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R u127 (R u95 Z1594 95) 127),Z3432,Z4125⟩,⟨Z632,(R (R Z2008 u111 111) u119 119),Z3787,Z632⟩,⟨Z964,(R (R Z2537 u97 97) u114 114),(R Z3925 u76 76),Z964⟩,⟨(R u18 Z1293 18),Z2922,Z4016,(R u18 Z1293 18)⟩⟩,⟨⟨Z305,(R u34 (R u1 Z1663 1) 34),Z3500,Z4159⟩,⟨Z735,Z2064,Z3835,Z735⟩,⟨Z1065,Z2652,Z3946,Z1065⟩,⟨Z1394,Z2971,Z4036,Z1394⟩⟩,⟨⟨Z387,(R u34 Z1811 34),Z3591,Z387⟩,⟨Z789,(R Z2299 u61 61),Z3874,Z789⟩,⟨(R u95 Z1166 95),(R (R Z2747 u119 119) u125 125),Z3966,(R u95 Z1166 95)⟩,⟨Z1455,(R Z3200 u61 61),Z4060,Z1455⟩⟩,⟨⟨(R Z536 u43 43),(R u102 (R u98 Z1937 98) 102),Z3680,(R Z536 u43 43)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2365,Z3902,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1236,(R u102 Z2789 102),Z3986,Z1236⟩,⟨Z1504,Z3317,Z4083,Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
