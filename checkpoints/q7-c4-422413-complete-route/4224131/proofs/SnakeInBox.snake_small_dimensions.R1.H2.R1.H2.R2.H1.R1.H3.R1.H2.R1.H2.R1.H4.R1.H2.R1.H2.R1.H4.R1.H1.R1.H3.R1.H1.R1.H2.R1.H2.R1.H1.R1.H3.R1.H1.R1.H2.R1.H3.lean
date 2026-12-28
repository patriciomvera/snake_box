import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 13893157006) (lf 3473791) (lf 1161964990027153414)) (node (lf 88521357615247) (lf 68725987057741) (lf 12483035194) (lf 88521357615247)) (node (lf 97318524510375) (lf 1941613) (lf 983152) (lf 97318524510375)) (node (lf 103366643761306) (lf 3424567) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 116560313417877) (lf 133605361377491) (lf 10469769244) (lf 116560313417877)) (node (lf 1876137) (lf 6375989279) (lf 13825212494) (lf 1876137)) (node (lf 102266796671155) (lf 134156727763122) (lf 102266796671155) (lf 102266796671155)) (node (lf 4228341815) (lf 3490127) (lf 4228341815) (lf 4228341815))) (node (node (lf 117659959230615) (lf 12617996333166656798742) (lf 10604118046) (lf 117659959230615)) (node (lf 11879653543) (lf 1876195) (lf 14630559834) (lf 11879653543)) (node (lf 11437260579666835947542) (lf 1711436585662906428) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 811075) (lf 3342691) (lf 811075) (lf 811075))) (node (node (lf 12550643867) (lf 66526963769369) (lf 15369355310) (lf 12550643867)) (node (lf 129205167055019) (lf 1908841) (lf 15436914790) (lf 129205167055019)) (node (lf 12416622745) (lf 3408159) (lf 12416622745) (lf 12416622745)) (node (lf 58829979639883) (lf 3539315) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1269903) (lf 7584096335) (lf 95667712540696) (lf 1269903)) (node (lf 87971601760398) (lf 121510733455517) (lf 128655343566906) (lf 87971601760398)) (node (lf 96768768655502) (lf 68727060930605) (lf 1015928) (lf 96768768655502)) (node (lf 68723570860085) (lf 3391803) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 30238650343447) (lf 7852433491) (lf 133051376877596) (lf 30238650343447)) (node (lf 30239724216359) (lf 106993846205060452603936802) (lf 13825343566) (lf 30239724216359)) (node (lf 7852236853) (lf 66528306159669) (lf 7852236853) (lf 7852236853)) (node (lf 4228309023) (lf 3424599) (lf 4228309023) (lf 4228309023))) (node (node (lf 972878684850667668) (lf 118761685926086) (lf 12482723875) (lf 972878684850667668)) (node (lf 1044936280432255142) (lf 1892455) (lf 14630649946) (lf 1044936280432255142)) (node (lf 100617327796375) (lf 3162371) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630279) (lf 3539303) (lf 1630279) (lf 1630279))) (node (node (lf 14698143899) (lf 12765570287955625000986) (lf 102266795671606) (lf 14698143899)) (node (lf 11879686315) (lf 128108407095464) (lf 983141) (lf 11879686315)) (node (lf 33539064487963) (lf 3522847) (lf 33539064487963) (lf 33539064487963)) (node (lf 14698537163) (lf 3424633) (lf 14698537163) (lf 14698537163)))) (node (node (node (lf 1663131) (lf 925773) (lf 10201333784) (lf 1663131)) (node (lf 10805813401) (lf 6510338135) (lf 12483264570) (lf 10805813401)) (node (lf 97318457409704) (lf 64329148424243) (lf 97318457409704) (lf 97318457409704)) (node (lf 68723570810909) (lf 3350935) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 30238650327059) (lf 14295916693) (lf 102265185058846) (lf 30238650327059)) (node (lf 100617059377319) (lf 128658297356515) (lf 119861129461846) (lf 100617059377319)) (node (lf 16443154611) (lf 134705476960436) (lf 16443154611) (lf 16443154611)) (node (lf 1548449) (lf 3391835) (lf 1548449) (lf 1548449))) (node (node (lf 32437673631771) (lf 1777753) (lf 1876003) (lf 32437673631771)) (node (lf 58827831877675) (lf 1612345848116068390) (lf 827488) (lf 58827831877675)) (node (lf 100617260679318) (lf 3326211) (lf 100617260679318) (lf 100617260679318)) (node (lf 127008023060679) (lf 3457387) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 6936696433977169445004) (lf 120960977617050) (lf 12214599734) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 1630362445917470794) (lf 15435956326) (lf 15906250925)) (node (lf 11584834534455804051482) (lf 3440943) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738507) (lf 3375485) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 13892968591) (lf 63228026216531) (lf 86871887822876) (lf 13892968591)) (node (lf 811043) (lf 6376087631) (lf 917571) (lf 811043)) (node (lf 102816619602099) (lf 1666395090623021106) (lf 102816619602099) (lf 102816619602099)) (node (lf 12685107357) (lf 3293509) (lf 12685107357) (lf 12685107357))) (node (node (lf 118208171548823) (lf 14832803989) (lf 10603986974) (lf 118208171548823)) (node (lf 100067236446375) (lf 827491) (lf 133055269191766) (lf 100067236446375)) (node (lf 34638441930803) (lf 1693419988130136120) (lf 34638441930803) (lf 34638441930803)) (node (lf 103366442483872) (lf 3408225) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 32437673615379) (lf 66526426882073) (lf 100067235512366) (lf 32437673615379)) (node (lf 129204361732267) (lf 127558852821158) (lf 917600) (lf 129204361732267)) (node (lf 66524279021593) (lf 3514795) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270279) (lf 3482023) (lf 14564270279) (lf 14564270279))) (node (node (lf 1288081174635470874) (lf 68725987057755) (lf 12214730806) (lf 1288081174635470874)) (node (lf 1360121175480811558) (lf 129758144512202) (lf 15704391786) (lf 1360121175480811558)) (node (lf 103916399648923) (lf 3162419) (lf 103916399648923) (lf 103916399648923)) (node (lf 1504253957890457670) (lf 3359103) (lf 1504253957890457670) (lf 1504253957890457670))))) (node (node (node (node (lf 4765048839) (lf 113813011087502) (lf 3506559) (lf 4765048839)) (node (lf 88521357582479) (lf 68725987057693) (lf 12483076154) (lf 88521357582479)) (node (lf 97318524477583) (lf 68727060930667) (lf 1015920) (lf 97318524477583)) (node (lf 102816283967642) (lf 3473719) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1237015) (lf 119861130461395) (lf 15369207836) (lf 1237015)) (node (lf 1876141) (lf 1585320401457348696) (lf 15369617486) (lf 1876141)) (node (lf 133053122248883) (lf 133605831098546) (lf 133053122248883) (lf 133053122248883)) (node (lf 4228341807) (lf 3342675) (lf 4228341807) (lf 4228341807))) (node (node (lf 117659959279767) (lf 12617996332616565440534) (lf 133051511095326) (lf 117659959279767)) (node (lf 12416524455) (lf 1908965) (lf 15369715802) (lf 12416524455)) (node (lf 11437260579666835849238) (lf 1711436585126035516) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1459221260487196738) (lf 3359079) (lf 1459221260487196738) (lf 1459221260487196738))) (node (node (lf 14698127515) (lf 119311441764505) (lf 11677859886) (lf 14698127515)) (node (lf 15772016811) (lf 66528037642343) (lf 15705350250) (lf 15772016811)) (node (lf 12416524441) (lf 3440927) (lf 12416524441) (lf 12416524441)) (node (lf 12175256455500821782594) (lf 3309941) (lf 12175256455500821782594) (lf 12175256455500821782594)))) (node (node (node (lf 1400975) (lf 794703) (lf 100065759117336) (lf 1400975)) (node (lf 87421510402190) (lf 121510733389981) (lf 12483166266) (lf 87421510402190)) (node (lf 96218677297294) (lf 130307430383788) (lf 96218677297294) (lf 96218677297294)) (node (lf 33539064438813) (lf 3473723) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 47830836387863) (lf 7852466261) (lf 10469998620) (lf 47830836387863)) (node (lf 56628003282983) (lf 106994141352965631956762658) (lf 133054732320846) (lf 56628003282983)) (node (lf 12416622771) (lf 68727597867093) (lf 12416622771) (lf 12416622771)) (node (lf 4228243487) (lf 3473751) (lf 4228243487) (lf 4228243487))) (node (node (lf 972878685320454294) (lf 118761685926038) (lf 13825064995) (lf 972878685320454294)) (node (lf 1400875) (lf 57731273482311) (lf 133055537627226) (lf 1400875)) (node (lf 101167352135846) (lf 3187075) (lf 101167352135846) (lf 101167352135846)) (node (lf 56630687948871) (lf 3359083) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 120409073901723) (lf 12765570287955624935450) (lf 113261912113206) (lf 120409073901723)) (node (lf 12684992683) (lf 1925227) (lf 1876088) (lf 12684992683)) (node (lf 33539064422427) (lf 3178789) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772278987) (lf 3449251) (lf 15772278987) (lf 15772278987)))) (node (node (node (lf 1663147) (lf 925793) (lf 126454038577176) (lf 1663147)) (node (lf 319523) (lf 6510338127) (lf 14630469699) (lf 319523)) (node (lf 1466419) (lf 1666395641519816786) (lf 1466419) (lf 1466419)) (node (lf 68723570745373) (lf 3547567) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 30238650327047) (lf 14832836821) (lf 113260301500446) (lf 30238650327047)) (node (lf 127005338443943) (lf 133056343867619) (lf 14362083414) (lf 127005338443943)) (node (lf 16443187381) (lf 66527500640313) (lf 16443187381) (lf 16443187381)) (node (lf 1515697) (lf 3490139) (lf 1515697) (lf 1515697))) (node (node (lf 50029859676187) (lf 53332287348821) (lf 15704342563) (lf 50029859676187)) (node (lf 58827831894059) (lf 1612345298024710182) (lf 1876064) (lf 58827831894059)) (node (lf 1515577) (lf 3350935) (lf 1515577) (lf 1515577)) (node (lf 127008023109831) (lf 3539307) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 8117414157133615939724) (lf 120960977551514) (lf 15369420854) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 1630362445917470762) (lf 133056342933606) (lf 15906349229)) (node (lf 11584834534455803985946) (lf 3457327) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15906480331) (lf 3391869) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 113811198828687) (lf 102157552558725185994768402) (lf 100066027552796) (lf 113811198828687)) (node (lf 10773348927599370633250) (lf 6376087583) (lf 983107) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 133605898215603) (lf 133602945179827) (lf 133602945179827)) (node (lf 103916399599773) (lf 3342661) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 118209782161559) (lf 1761367) (lf 15369224222) (lf 118209782161559)) (node (lf 126455515512999) (lf 860261) (lf 14362280022) (lf 126455515512999)) (node (lf 31339772698647) (lf 1693419987324829752) (lf 31339772698647) (lf 31339772698647)) (node (lf 581699) (lf 3440993) (lf 581699) (lf 581699))) (node (node (lf 50031738740763) (lf 66526963769429) (lf 102266258800686) (lf 50031738740763)) (node (lf 12550774955) (lf 1044962122311188646) (lf 16241279072) (lf 12550774955)) (node (lf 12416639157) (lf 3547567) (lf 12416639157) (lf 12416639157)) (node (lf 15638012103) (lf 3359091) (lf 15638012103) (lf 15638012103))) (node (node (lf 1288081174635470870) (lf 53332555816989) (lf 12214796342) (lf 1288081174635470870)) (node (lf 166030416928810) (lf 129758144512170) (lf 133056611369066) (lf 166030416928810)) (node (lf 103916399583387) (lf 3309875) (lf 103916399583387) (lf 103916399583387)) (node (lf 113813078204559) (lf 3383707) (lf 113813078204559) (lf 113813078204559))))) (node (node (node (node (lf 1171597) (lf 6510207053) (lf 3539327) (lf 1171597)) (node (lf 87971601793174) (lf 68725718556701) (lf 15369453626) (lf 87971601793174)) (node (lf 96768768688294) (lf 68726792478765) (lf 16241328242) (lf 96768768688294)) (node (lf 1548349) (lf 3522871) (lf 1548349) (lf 1548349))) (node (node (lf 17044108140563) (lf 133055269994707) (lf 126454307012636) (lf 17044108140563)) (node (lf 125356406571176) (lf 1859683) (lf 126457662455886) (lf 125356406571176)) (node (lf 133053390684339) (lf 2007157) (lf 133053390684339) (lf 133053390684339)) (node (lf 4228341791) (lf 3359063) (lf 4228341791) (lf 4228341791))) (node (node (lf 1253401) (lf 119311441649815) (lf 10604183582) (lf 1253401)) (node (lf 15637749927) (lf 1941733) (lf 126458467762266) (lf 15637749927)) (node (lf 11437260579116744491030) (lf 778303) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1745097) (lf 3424615) (lf 1745097) (lf 1745097))) (node (node (lf 120409073885339) (lf 1794139) (lf 11677925422) (lf 120409073885339)) (node (lf 15772115115) (lf 66528037642281) (lf 1876080) (lf 15772115115)) (node (lf 1531963) (lf 3473695) (lf 1531963) (lf 1531963)) (node (lf 13893214411) (lf 3375481) (lf 13893214411) (lf 13893214411)))) (node (node (node (lf 1663119) (lf 925775) (lf 113259898847256) (lf 1663119)) (node (lf 10805829789) (lf 121510263619740) (lf 133053390143546) (lf 10805829789)) (node (lf 11879702701) (lf 202317723697256) (lf 11879702701) (lf 11879702701)) (node (lf 68723570860077) (lf 3506491) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 47830433718279) (lf 14832804051) (lf 95668115193886) (lf 47830433718279)) (node (lf 30239724199943) (lf 106994141370980030466244642) (lf 13825409102) (lf 30239724199943)) (node (lf 12685058227) (lf 68727597867061) (lf 12685058227) (lf 12685058227)) (node (lf 1548473) (lf 3490135) (lf 1548473) (lf 1548473))) (node (node (lf 972878685320454292) (lf 118761685827734) (lf 14630469667) (lf 972878685320454292)) (node (lf 32438747504683) (lf 1612345848116297798) (lf 14630715482) (lf 32438747504683)) (node (lf 101167352135830) (lf 3195139) (lf 101167352135830) (lf 101167352135830)) (node (lf 12027664488512300269574) (lf 3391851) (lf 12027664488512300269574) (lf 12027664488512300269574))) (node (node (lf 14698373275) (lf 121510733439179) (lf 117659958689846) (lf 14698373275)) (node (lf 15906218155) (lf 59930565173291) (lf 1876092) (lf 15906218155)) (node (lf 32439015923739) (lf 3309861) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772377291) (lf 3187075) (lf 15772377291) (lf 15772377291)))) (node (node (node (lf 11745353871) (lf 1728595) (lf 10201464856) (lf 11745353871)) (node (lf 352291) (lf 6510338079) (lf 786499) (lf 352291)) (node (lf 63225878470707) (lf 1666395641519816754) (lf 63225878470707) (lf 63225878470707)) (node (lf 12685107381) (lf 3178821) (lf 12685107381) (lf 12685107381))) (node (node (lf 47832447049751) (lf 16443449557) (lf 117658348077086) (lf 47832447049751)) (node (lf 127005875314855) (lf 133056612303075) (lf 15369683030) (lf 127005875314855)) (node (lf 16443220149) (lf 1693419988130267224) (lf 16443220149) (lf 16443220149)) (node (lf 1515681) (lf 3318163) (lf 1515681) (lf 1515681))) (node (node (lf 32437539397651) (lf 66526963769431) (lf 983075) (lf 32437539397651)) (node (lf 102816082665643) (lf 127008828350631) (lf 15435874400) (lf 102816082665643)) (node (lf 66524279136281) (lf 3449251) (lf 66524279136281) (lf 66524279136281)) (node (lf 117661570236615) (lf 3375473) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 1302559) (lf 120410617757850) (lf 126456051843126) (lf 1302559)) (node (lf 1433647) (lf 1630362445917274154) (lf 15436021862) (lf 1433647)) (node (lf 11584834533905444192282) (lf 3506479) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906611405) (lf 3416479) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1812127763) (lf 133605092925651) (lf 113260167282716) (lf 1812127763)) (node (lf 1417385) (lf 6376054863) (lf 117661569302606) (lf 1417385)) (node (lf 133603213615283) (lf 134156727894226) (lf 133603213615283) (lf 133603213615283)) (node (lf 12685058205) (lf 3211591) (lf 12685058205) (lf 12685058205))) (node (node (lf 118209782210711) (lf 12617996333166656897094) (lf 126454441230366) (lf 118209782210711)) (node (lf 126456052383911) (lf 893029) (lf 14362312790) (lf 126456052383911)) (node (lf 30239992635415) (lf 1711436585663037532) (lf 30239992635415) (lf 30239992635415)) (node (lf 614467) (lf 3514795) (lf 614467) (lf 614467))) (node (node (lf 10671595675) (lf 53332287332377) (lf 113261375242286) (lf 10671595675)) (node (lf 129205167038635) (lf 127558852591782) (lf 983136) (lf 129205167038635)) (node (lf 12416639145) (lf 3383707) (lf 12416639145) (lf 12416639145)) (node (lf 15638143177) (lf 3391859) (lf 15638143177) (lf 15638143177))) (node (node (lf 10551960982613777399830) (lf 68725718605853) (lf 12214829110) (lf 10551960982613777399830)) (node (lf 166030416928806) (lf 129758144315562) (lf 15704457322) (lf 166030416928806)) (node (lf 103366643826858) (lf 3359031) (lf 103366643826858) (lf 103366643826858)) (node (lf 13893189830) (lf 3408255) (lf 13893189830) (lf 13893189830))))) (node (node (node (node (lf 1400973) (lf 7583948877) (lf 86871619387416) (lf 1400973)) (node (lf 87971601793166) (lf 68725718491165) (lf 126456320278586) (lf 87971601793166)) (node (lf 96768768688270) (lf 68727060930637) (lf 16241361010) (lf 96768768688270)) (node (lf 33539064504349) (lf 3359035) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 17044108140551) (lf 133055538430163) (lf 10469900316) (lf 17044108140551)) (node (lf 1368103) (lf 63229100089443) (lf 128656685744206) (lf 1368103)) (node (lf 7852171315) (lf 68727597867123) (lf 7852171315) (lf 7852171315)) (node (lf 4228309039) (lf 3408215) (lf 4228309039) (lf 4228309039))) (node (node (lf 828750302635278484) (lf 118211661586583) (lf 10604216350) (lf 828750302635278484)) (node (lf 15637815465) (lf 2007269) (lf 128657491050586) (lf 15637815465)) (node (lf 101717107957927) (lf 25636356158) (lf 101717107957927) (lf 101717107957927)) (node (lf 125358554317000) (lf 3457383) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 12550660251) (lf 12765570287955625001034) (lf 11677958190) (lf 12550660251)) (node (lf 1417261) (lf 128108541542600) (lf 16242221170) (lf 1417261)) (node (lf 33539064487979) (lf 3490079) (lf 33539064487979) (lf 33539064487979)) (node (lf 129207314800843) (lf 3408249) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 1400987) (lf 7584096333) (lf 117657945423896) (lf 1400987)) (node (lf 10805829785) (lf 6510338139) (lf 12483231802) (lf 10805829785)) (node (lf 11879702697) (lf 1990771) (lf 11879702697) (lf 11879702697)) (node (lf 68723570860061) (lf 3522875) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 47832447000599) (lf 16443416787) (lf 100066161770526) (lf 47832447000599)) (node (lf 56628540203047) (lf 133606435250403) (lf 13825441870) (lf 56628540203047)) (node (lf 12148170901) (lf 112434528969722038816768052) (lf 12148170901) (lf 12148170901)) (node (lf 1548465) (lf 3359067) (lf 1548465) (lf 1548465))) (node (node (lf 1269787) (lf 118211594469526) (lf 786467) (lf 1269787)) (node (lf 58827026571307) (lf 1612345848116297766) (lf 14630748250) (lf 58827026571307)) (node (lf 101167352037526) (lf 3293443) (lf 101167352037526) (lf 101167352037526)) (node (lf 118211393167559) (lf 3441003) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1279072875734867994) (lf 120960977617098) (lf 119858981978166) (lf 1279072875734867994)) (node (lf 12685025453) (lf 59930564976683) (lf 128658296356966) (lf 12685025453)) (node (lf 11584834534455804051498) (lf 3326245) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 630859) (lf 3219847) (lf 630859) (lf 630859)))) (node (node (node (lf 13892837519) (lf 63227623530515) (lf 10201530392) (lf 13892837519)) (node (lf 417827) (lf 6376087639) (lf 1876035) (lf 417827)) (node (lf 92484965266054652776169490) (lf 1666395641519685682) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12685107373) (lf 3195205) (lf 12685107373) (lf 12685107373))) (node (node (lf 100615985504407) (lf 16443482325) (lf 119857371365406) (lf 100615985504407)) (node (lf 127005875364007) (lf 1876069) (lf 14362214486) (lf 127005875364007)) (node (lf 1499191) (lf 1693419988130267192) (lf 1499191) (lf 1499191)) (node (lf 1450145) (lf 3375457) (lf 1450145) (lf 1450145))) (node (node (lf 50031738724379) (lf 53332287348761) (lf 1015843) (lf 50031738724379)) (node (lf 11745468587) (lf 127558852821190) (lf 15704342624) (lf 11745468587)) (node (lf 66524279119897) (lf 3482023) (lf 66524279119897) (lf 66524279119897)) (node (lf 126457663258823) (lf 3457393) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 10551960982613777399830) (lf 1810525) (lf 128655075131446) (lf 10551960982613777399830)) (node (lf 1360121175480811558) (lf 1630361895557480490) (lf 15436054630) (lf 1360121175480811558)) (node (lf 103916399648939) (lf 3522863) (lf 103916399648939) (lf 103916399648939)) (node (lf 1695823) (lf 3441021) (lf 1695823) (lf 1695823)))) (node (node (node (lf 99516339658901) (lf 133605361361107) (lf 119857237147676) (lf 99516339658901)) (node (lf 1482921) (lf 6376054815) (lf 119860592590926) (lf 1482921)) (node (lf 133603213631667) (lf 134156727894194) (lf 133603213631667) (lf 133603213631667)) (node (lf 12684992669) (lf 3342667) (lf 12684992669) (lf 12684992669))) (node (node (lf 100066162573463) (lf 12617996333166656897046) (lf 128653464518686) (lf 100066162573463)) (node (lf 126456052433063) (lf 958565) (lf 14630518874) (lf 126456052433063)) (node (lf 11437260579666835947558) (lf 1711436585663037500) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 680003) (lf 3309923) (lf 680003) (lf 680003))) (node (node (lf 102815008792731) (lf 66526426865689) (lf 11677728814) (lf 102815008792731)) (node (lf 12550791339) (lf 127008761233574) (lf 1015904) (lf 12550791339)) (node (lf 12416639129) (lf 3490077) (lf 12416639129) (lf 12416639129)) (node (lf 1663051) (lf 3424627) (lf 1663051) (lf 1663051))) (node (node (lf 88521357615255) (lf 68725987057749) (lf 113262180548666) (lf 88521357615255)) (node (lf 1360121175480811558) (lf 129207784521898) (lf 16241279088) (lf 1360121175480811558)) (node (lf 103366643826842) (lf 3408183) (lf 103366643826842) (lf 103366643826842)) (node (lf 13893189774) (lf 3441023) (lf 13893189774) (lf 13893189774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b2285c2210491 0x143628084dd0412 0xdc21e1c3fb0785 0x2c0ff450f87d6) (w 0x135417184dc8a23 0x145613084128a27 0x140426c82610829 0x13d428a84d48a2f)) (q (w 0xfa61f583e88a2b 0xeea28cc05b0901 0xb8c19a451b87d6 0x131402d84868a3b) (w 0x148620183468a3f 0x1ec291c36706b2 0xd741fc83468a4b 0xfe2294c3e50a4f))) (q (q (w 0xfe61a383b707f6 0x11021c3c3fb070d 0xd5c1e3452b8426 0x1472297c2d30a5b) (w 0x14a419b45318a52 0x14d60e481fc8a67 0xba229bc1d303f9 0x341004539818a)) (q (w 0x14f610984f88a77 0x7fa0f2c1e5038d 0x1506139853f8012 0x13721b4c35b06d1) (w 0x13222a1c5010426 0x9ec21345458426 0xf641b245478992 0x724100454986e6)))) (q (q (q (w 0x1536109848a8a97 0x14a419c454f8902 0x15460d180fe8a53 0x154e14782910961) (w 0x154c2598297097d 0x155602d80788aa7 0x155e1478295086d 0x155c25f829b0871)) (q (w 0x156606980fa8aaf 0x22a1bcc3ed06f1 0x8d418e455b807a 0xcc210ec21d0496) (w 0x62419f41338266 0xb941864189865a 0x15760958120846b 0xb622afc1b50111))) (q (q (w 0x6c0434561816e 0x15961ae83f08ac7 0xe021d0c3bd0741 0x684218456786aa) (w 0xebe1fd83ae8ad3 0xfd41c4456b876e 0x70c1a9839a8adb 0xffc1a3456f86de)) (q (w 0x15c600b849e87ff 0x12822b9c35706e5 0x5c24e4575802e 0x12ca2bbc5750522) (w 0x15dc14ec293053a 0x23c04380850072 0x128400d845e8aef 0x15ee1fd837c8af3))))) (q (q (q (q (w 0xd8c2bec3eb0751 0xe961fd83a486c7 0xdcc2bfc3d90801 0x11a1b9c0fd068e) (w 0xdda2c0c15f006e 0x160e07e837786b6 0x11c4236825508f5 0x9041d283b68b0b)) (q (w 0x16261fa83f28b0f 0x21a1acc35906cd 0x434052458b802e 0x163e27684670b1b) (w 0x163e2c7810f08cd 0x70a25ac4b50149 0x13b40524591872a 0x26c1a9836e8b27))) (q (q (w 0xdbe00c810a86a7 0x21a2cac1e904e5 0xa4421c4597802a 0x23c2c04599853e) (w 0x9d412382028b03 0x5fc007817c8b37 0x19c00a808a8b3b 0x168600d808a8b3f)) (q (w 0x168e04480090109 0xabc17d45a5807a 0xec61fa83b08b4f 0xeaa2d4c1d30401) (w 0x16ae12082d10a5a 0x7f2287c50f0701 0x116a2d6c201001a 0x10c22d7c42d034a)))) (q (q (q (w 0x16be2d781ab0346 0x42a2d8c1e904dd 0x86426245b3816e 0xb8c16845b589e6) (w 0x12cc14a84348b6f 0xa5421e45998b32 0xa9c21f45b989aa 0xa9c26b44438886)) (q (w 0x110e221829509b6 0x12fa010c12f0041 0xc722ddc42100a6 0x41a2dec2c1058e) (w 0x1ea2dfc01901be 0x17060d580fd0a92 0x100e1b383bd0805 0x12fa1ebc35707ad))) (q (q (w 0x170e21084df04fa 0x3ae07580f305f9 0x5ca2e2c3270671 0xf7a2e3c18f01a6) (w 0xfec1ed43df87d6 0xf861ad83e087f7 0xdfa2e4c3fb07a9 0xf6a2e5c3dd07ea)) (q (w 0xf9419d43db8aca 0x173610984b68acb 0x3fa1f3c58907cd 0xa6425f450f8a1e) (w 0xfb41a445cf8942 0xf761fa83dc87db 0xd1418a85cb0281 0x15dc0aa84108b97)))))) (q (q (q (q (q (w 0x23c206457789ba 0xd2c1a480008ba3 0xd2e0f481fe8693 0xf2e1ae83cb05e5) (w 0x12aa2e9c327062d 0x11aa2eac4db0526 0x12b22ebc4710526 0x137a2ecc4dd0526)) (q (w 0x127a2edc4af0526 0x173e2e7828f0526 0xe3a2eec0af0285 0x8c045435b86b6) (w 0xace16082b2871f 0xcf21c3c38707e1 0xd5c1c145df8506 0x4540c184808bc3))) (q (q (w 0x4417f45e38226 0x55404784108bcb 0x83426c45e789ba 0x2c00682fe8bd3) (w 0x1284148849c8bd7 0x17be10984a88bdb 0x17c614982950865 0x17c425082a10871)) (q (w 0x105610984148be3 0x17ce2388295085d 0x17b22fac5ef0941 0xa54216429d853a) (w 0xf641e8429588be 0x41a1c5c38b07a3 0x17841e343d98182 0xbd41c581728bc3)))) (q (q (q (w 0xf361fa83cc8717 0x12022f6c35b02dd 0x15c22fbc47f0526 0x173c0fb8575051e) (w 0x17e610984fe8ae3 0x17ee26a828f0989 0x17f626a82930949 0x179c0aa82930ba1)) (q (w 0xc0c1a145d18bb2 0x180603482728bff 0xf12301c22104e9 0x30c0a643c587d6) (w 0x74c10143eb8176 0x181e11981c68c0b 0xc62304c01b03fd 0x514153838507c2))) (q (q (w 0x182e009810687c3 0xc32306c0690115 0xbb607c82cf05da 0x9c2307c1130305) (w 0x50a308c26f0022 0xbb22f0c2d10bc2 0xd5c1ea8371078e 0xe041c1835d06aa)) (q (w 0x554171814306fa 0x42a176c0af068a 0x6c101435581c6 0xd761f5815086af) (w 0x70c00083ed0729 0xdf608f818286e3 0x26a1c0c1970301 0x143c0a243958ade))))) (q (q (q (q (w 0xac21f5c0af068a 0xa4c26b42b18582 0xa4c22f43ed894e 0x8dc18e450f88ba) (w 0x184e0f381fc8adf 0x7c613a81f104e1 0x14a230ac2d50565 0xfe41514617864e)) (q (w 0xec61d883fc8c33 0x1da178c30305e1 0x9aa30dc05b034a 0x5f230ec1e100a6) (w 0x1da09ac131026a 0x93a30fc1a500a2 0xf64085462183a6 0x14fe008853e87b3))) (q (q (w 0x188e134856b0545 0x100e1a3840300f1 0xa8a312c11f063d 0x1f21d4c3a90a36) (w 0xdf21b3c3bd06ce 0xe6c0e1437d81ca 0x146e291861a8737 0x1862313c3fd068d)) (q (w 0x9e430c46298506 0xfcc1fa83fc8c57 0xff619e83f3868e 0x1162316c3f1067d) (w 0x15fc1e344598352 0x5c04543c7868e 0x100620083468aff 0xeb2317c21308c5)))) (q (q (q (w 0xd6c20243ad877a 0xe12318c34702ea 0x50420283858726 0x63c0b84393868e) (w 0x18d60eb82488c67 0x52a317c62f08bd 0x4c419846378176 0xabc31cc31d0646)) (q (w 0x1de01a80768c77 0x8fa31ec2e30599 0x52a31fc3bb0afa 0x14e416f464182ba) (w 0xfd4313453985ae 0xfd60b983898712 0x7ac321c51105fd 0x5d602d81748c8b))) (q (q (w 0xeca1ccc3990385 0x1b413a43b3877a 0x116e0d0845a8c8f 0x192617d801305f1) (w 0xdc325c0670109 0xe261c481708c9b 0x9a2216c4590859 0x9221d8c3470762)) (q (w 0x29c167445983a6 0x4ce16381328c9f 0xb9a163c2c70661 0xb0c17442e78586) (w 0xc2e162830a85d3 0x78a198c5710aad 0xafc19741bd837a 0x25e04b811683c7))))))) (q (q (q (q (q (q (w 0x73208bc1bf0435 0x26415541cd8376 0xaa604c82a88437 0x186a155c0990559) (w 0x541aa42ad8536 0x15c62e885f0865f 0x18aa03bc1a900ed 0xa3c31145d1851e)) (q (w 0xd3e1a780008c37 0x21a8c3510001 0xdac04d4001869a 0x26e1b6809a869b) (w 0xd1a0e1c3970385 0xef41af4347880a 0x61f7800086bf 0xd3a0e1c3ef0385))) (q (q (w 0xed41cc434f876a 0xd461c8835086d7 0xaa210dc1c10435 0x70415542a98382) (w 0x86e15c821a8383 0x702154c2b90551 0xb0415a41c18572 0x1de14f80768557)) (q (w 0x18ca15ac1a30b8d 0xd3c1bd436d80ae 0xe46015807a86f7 0xc8a1cbc22d0add) (w 0x1872117c31f045e 0x5c2d4439984fa 0xd9e1b38520876b 0x9a21dec2150641)))) (q (q (q (w 0xc461a0836d0622 0xd2a076c0ed0615 0xc1c1ca43ef802e 0x85412543078612) (w 0x9f402b83108613 0x100e02984028623 0xcf2202c4610149 0x89c12444618606)) (q (w 0x44c1528314844f 0x171e0e4824c8adf 0x122230c32708c1 0xc9418f40218042) (w 0xb7c0ed82d88c3b 0x188e01a807a83b7 0x48a315c63f0545 0x18ce0c18181025a))) (q (q (w 0x18fe07280610301 0x19460cb80dd0301 0x89e0e281d1044d 0x52a329c11f0b39) (w 0xa9430e4655823e 0xa2c14481c68c3b 0xbfc0fa80ec8513 0x4ac09240ed85f2)) (q (w 0x1492145c151029e 0x15ac13542f98046 0x47c31b456b8546 0x14d60ef85348caf) (w 0x99a188c18f0621 0xe941d7823d0a6a 0x14d60e982d684cf 0x14ee0e9853b0a6d))))) (q (q (q (q (w 0x14da32cc1eb0a6d 0xc9c1a0465b83d2 0x70e0e1839c8cbb 0x99a32fc04f00f1) (w 0xb8418642678432 0xdac1f181e28cc3 0xf8e17082dc83c7 0x4a6094822b03c5)) (q (w 0xcf20f1c1eb03fd 0x21a094c3430252 0x16b2331c2030022 0x4b40904665839e) (w 0xb5c0ee85388ccf 0x19a610c823e83bb 0x92211ec2190479 0x44c0a541cf839e))) (q (q (w 0x85c09c80968cd7 0xde41548313062a 0xc1c1a9834d0782 0x64c0c8818f05ca) (w 0xcf419c83350a3a 0xfec193834108c2 0xfa41dc8589076e 0x84c23841398776)) (q (w 0x85e2e8847c8327 0xcf60f4859b0115 0xde6235820b08e1 0x17420c9c19308f1) (w 0x63c1a143bb84c2 0x19b617283068b37 0xd42337c01903fd 0x4b40c1435180b2)))) (q (q (q (w 0x11cc05246718302 0x19ce00c820288e7 0x19d61ec80bd0215 0x80230ac30f0c29) (w 0x4740be46778036 0x2ce05981048cf3 0x11ce0b0816308e5 0x155c123800904e9)) (q (w 0x19ee2f881fb0b32 0x4ac09281ad0301 0x2bc2f9814f02a2 0x2400c8603052a) (w 0x7ec05385570016 0x16642f881d30b72 0x84c21c412b8cf6 0xe1c2ff41518882))) (q (q (w 0x155a0fdc18f056a 0x29c07e42b584ea 0x17c429f82b48be7 0xad62f8855703d2) (w 0x88415986450be1 0x17c233dc5570b32 0x17c40f485570a82 0x160c1e445418aae)) (q (w 0x160e1bb80fe8793 0x6416983c90529 0x7f40ff81c90256 0x14dc2dc867b0886) (w 0x166411085f1068a 0x155c15a854104da 0x3d410685788257 0xa5600a812a84db)))))) (q (q (q (q (q (w 0xa24210818f0bb5 0x1282144c5cf09a6 0x6dc08342b58bd2 0xf260f4860885a7) (w 0x60a221c12b056a 0x37c0c045418292 0x4ac03380868aaf 0x6dc2df45998902)) (q (w 0xad414a84810b32 0xc7409881208b33 0x14fc04545b98646 0x17c614a82b50256) (w 0x182233dc00f0215 0x4ac15a810b0026 0xc1419f467d852a 0x1740468086860b))) (q (q (w 0x1a0614a812b0cff 0x15b40b980cb05a5 0x108402b8295068a 0x110c2cc84bf0d02) (w 0xdfc2f3814285a7 0x19f4053834505a6 0x110c2a9803d08e2 0xb4e09585f10046)) (q (w 0x1084169818f09bd 0x19d2169c5990d02 0x44007835703a6 0x17c401e82d3010e) (w 0xa5415a84430aa6 0x1a404342958256 0xd5e2e7812b05a7 0x93c12581d903ad)))) (q (q (q (w 0x110e10684a083af 0xc8a2ccc2210645 0x4c6110831d0262 0x88409881210645) (w 0x17c606f86328263 0x9842ec85710b89 0xa4c2f745c58bb2 0x602340c2950cfb)) (q (w 0x1a1606f86838362 0x1a02343c0150ab5 0x22a1e4c12b0792 0x4ac340801b0022) (w 0x1a2609586810c12 0x7fc0e980130ce9 0x1a2401e868b8402 0x1a0400d82910962))) (q (q (w 0xa5414783c90256 0xa5600b86628523 0x4aa1e4c3310111 0x154c2e781d3052a) (w 0xb7c06280b88963 0xf41e440b985ae 0x12fa062c5530256 0x7242f043c98a8a)) (q (w 0xe4208829502aa 0x144c19880890046 0x11c405784d909ba 0xd1425885fb018a) (w 0x117c2a985cf0256 0x31614883c9051e 0xa5609581f70ae9 0x34c1f580b909a9))))) (q (q (q (q (w 0xa4422f83ed0556 0x91c2ea85e30046 0x180c319848104ea 0xf42eb800d0016) (w 0x4ac1ab829d010a 0xc9c2e54331818a 0xa942ed85d90aee 0x178c011833105fe)) (q (w 0x3430185d70baa 0x21401e83570016 0x1a4062812b053a 0xb4c14a812b018a) (w 0x31214ac12b018a 0xa52062c12b05a6 0x74c16f42958cfa 0x4ac00b829485a7))) (q (q (w 0x74c05c40c5818a 0x30c092814c852b 0x30e14580bb013e 0x1be1c6835f00dd) (w 0x32c307428b82e2 0x1912198c0f9028a 0xbb416784d7054a 0xe0c29684dd0a26)) (q (w 0x2bc16483450286 0x117c29f855b08e2 0xe420880230522 0x11c406285e70256) (w 0x22c095853f0ab6 0xbb6109812b0a7e 0x70e0dd81c30399 0x13821abc115027d)))) (q (q (q (w 0xb0e16082c30a6a 0xbb41a585a90bf5 0x136414784c885db 0xf260e982dc86bf) (w 0xd7a1f5c2450401 0x4ac29f833d05da 0x128c14984d285db 0x173c306812a867b)) (q (w 0x744285435f85da 0x8dc19c81c704a2 0x5040898321064a 0xcf41a285d90ae2) (w 0x9c401e85d70046 0x1fc17685cf03e2 0xfa4062812b06be 0xbdc1e983cf070a))) (q (q (w 0xf409882a50562 0x143c069816503be 0x9d40f683ed0522 0x4ac1af80c500fe) (w 0x10420e3c2ed0b9e 0x176a19cc40d0526 0xa2606282890b8a 0x17f414481d10171)) (q (w 0xf9417b816f054e 0xdfc2bd83d10ada 0x4542b881410706 0x34c0e385d50556) (w 0x8c148850f068a 0xe419c803d0bae 0x7b41f681df04e2 0xd7c062807f04ea)))))))) (q (q (q (q (q (q (q (w 0x71e17685cf0256 0x4c0e386830bed 0x31403f85cf04ea 0x71e176812b06be) (w 0x7461a280af07c1 0xaac0e880b90bf9 0x4b40c080e507da 0xa4428781130246)) (q (w 0x175c062807f0046 0x91c10a812b007a 0x71c11085d506be 0x176a05cc2ed0b9e) (w 0x6141bf85890cba 0x19741f383368247 0xb6c17085db064e 0x15c40918143014e))) (q (q (w 0x61406283450bb2 0x17742fe412d84ee 0x17642b8812d0246 0xa4428780c5068a) (w 0x4c155827304ee 0x2e40c1817f01ca 0x175c062807f0046 0xd7c123812b007a)) (q (w 0x173c0e382210baa 0xc9c2ed40b985da 0x5041bf83dd062e 0x3141a285d90ae2) (w 0x17dc08a82150046 0x175c11085d50172 0x71c095835f007a 0x12a205cc2ed0b9e)))) (q (q (q (w 0x9ca062c4d90526 0x3cc185412381da 0x71e12885c6825b 0x15d20e8c00d04e5) (w 0x2e40958213041a 0x4ac05c8017018a 0x89411682728173 0x9dc13940c58c8e)) (q (w 0x5bc053866a844b 0x3e61bb835b01f2 0x154a144c0af09a9 0x2e4095829d07de) (w 0x4ae181833e8173 0xc52148c53f010d 0x7cc17f4293854e 0x83423f41f385f6))) (q (q (w 0x12a410584d8853b 0x6ac0d3842e85b7 0xa26144847085db 0x110421982090871) (w 0xbec096818085ef 0x17b41a3412d83e6 0xcf627380a48673 0x2921afc10f0b19)) (q (w 0x15a4217437f890a 0xf3e0d3845a8707 0x11a21e9c009020d 0x10b21f0c1a9034a) (w 0x19c2ab42ed85da 0x36c033818087cf 0xf4a1f3c3e7080a 0xf3c1bf859701ae))))) (q (q (q (q (w 0x64c0d381a107ce 0xe0e1f0838281af 0x3541e7c3d30301 0xf9e21d80a507c3) (w 0xf9c0d483e108e5 0x6d406b82ed0706 0x5840b181b3035a 0x8bc09940d782be)) (q (w 0x76c0ea4133863e 0xbb610984e483ab 0x17ba1c1c20b095d 0x84c21343e18416) (w 0x9e413d842a87cf 0x1016033848087db 0x10b601e80090abd 0x21214ec29d0915))) (q (q (w 0x64c01e842d036a 0x10ee2a6842d8342 0x86e1a983c10435 0x10b6216843b0901) (w 0x10ee2fa83e10bd1 0x22a22dc0670ab5 0x69c0c944738016 0x82c256447f8c5e)) (q (w 0x107c14184ce890b 0x84c28043ed87da 0x12c619384fa8947 0x60227dc3270995) (w 0x19c285c0870016 0x10b40da81ad0a1f 0xea61d48668885b 0x64a29ac3450c55)))) (q (q (q (w 0x11fa2a9c1510352 0x11fe0338087002a 0x12721dec3250779 0xfb42e1455f8416) (w 0x11fe23f85528ad3 0x9aa2b8c2e30619 0x194138457583c2 0x15ee06982f28aef)) (q (w 0x14be153852f0801 0x10422c6c1a10325 0x13722d4c25504b2 0x105e2d4841704ae) (w 0x12ec2598261081d 0x95c24e45a9882e 0xf6c19f4257881a 0x170e0058104893b))) (q (q (w 0x10e22e2c1250295 0x171e203844504c2 0x3c04481b707a5 0x16a401e8687002a) (w 0x171e2c681a50b8e 0x102422f826108c9 0x12a204c1a30b8e 0x35c0254465806e)) (q (w 0x9440c98037011e 0x6940a881a10812 0x68600c868a81af 0x132084c5c30211) (w 0xa5c334404d803e 0x170e15080788813 0x15521ccc2990731 0xa7c31145c78536)))))) (q (q (q (q (q (w 0x172e2de8638853f 0x19b2183c2bd060d 0x68c07c42bb8576 0x171e0d285c681f3) (w 0xa7a11ec2970479 0xa5c133429f8352 0x49c1bd809684cf 0xc4c134801d005a)) (q (w 0xa9c10c84090632 0xb1c18f401d868a 0x9dc138402d845e 0x49e105841c812f) (w 0x6c14bc60b0c11 0x173e0ad80a486f7 0x4c0ff45d582ba 0x16ae1a285aa8baf))) (q (q (w 0x76e16c81db05d1 0x8342508579052d 0xf8214bc2130346 0xa5e14b84d906f6) (w 0x542174c31b0565 0x68c31781a5052e 0x2ee05d814e852f 0x1174148c0170521)) (q (w 0x6dc22f84630412 0xa5c0d181650b5e 0x9ee13d856a8347 0x135405385130b55) (w 0x16cc08580230966 0x72400985a10ab6 0x128433b86090a7e 0x163406b8015041a)))) (q (q (q (w 0x84c21c82130346 0x63c32e4297834a 0xbec0f9830a86f7 0x117627580a483e7) (w 0x12ca0eac1d505bd 0x102626d84bf0812 0x117e25c83270979 0x132402b834504f5)) (q (w 0x136421381df03d2 0x14fc043808d03fe 0x68c14b80d70036 0xa5c220829705b6) (w 0x65405240d7834a 0x6542ce41a3832e 0x9ee01d814c834b 0xac214bc11f0265))) (q (q (w 0x195416dc02d016a 0x30432a4345823e 0xb042ea44638cae 0x139c19384ec8973) (w 0x15e6052856b89d6 0x2922c6c20d0955 0x46405245a18582 0xf6e1ed83168b57)) (q (w 0x16be281832709fd 0xb8c18a85c90619 0x440c045b3854e 0x175617183368b93) (w 0xc722ecc0e1079d 0x7ac17f45db8442 0x6040cd85aa8bbb 0x4e4151419b8306))))) (q (q (q (q (w 0x178e08f817c8bc3 0x92c12781d90c0d 0x17a606f817c83b3 0xbea2f6c3030b65) (w 0x60217dc1f301e2 0x31c0ed45ef8bca 0x25e10a80968bef 0x5340a780b50b55)) (q (w 0x17f61f9865c8bf7 0xfc413483bd0681 0x9a629085270766 0x5021dec10f0165) (w 0x127418a4141822a 0x3c0098602893b 0x181e27180a4801f 0x574306c5a10059))) (q (q (w 0x1294057846a8c1f 0x35c069838a88d7 0x12840f084be8717 0xd4014840e83c3) (w 0xd5e06b8356881f 0x103c205802b08d9 0x3ec2a485c6881f 0x134c052446d81ae)) (q (w 0x188e27080a48a93 0x11b22c1c583068d 0x764138446d81a6 0x10020ecc22103e2) (w 0xd40a1462b81ae 0xe2606b83888c73 0x39417f82e90305 0x178a174c64700da)))) (q (q (q (w 0x56c30782ff81ba 0x6ac0a84663835a 0x11dc05784ee8cd7 0x15ea277c0fd0ab2) (w 0x51c08245598606 0x36c2f1466d82fa 0x29c0ed45e3832e 0x19f61b485c68cef)) (q (w 0x1a0625b82130965 0x9fe140827f0735 0x4d2140c0e303e5 0x189408f802d01ca) (w 0x189605b8108826b 0x18942b080b70bed 0x17de071836e8ac3 0xf921e3c3c7059d))) (q (q (w 0xf4417943cb8796 0x1a1e00c81068d07 0x19ba174c1ed05d1 0x6dc1e7466f83d2) (w 0x1a0c31546898362 0xd642e346838606 0x77c304438d871a 0x22e027808a8c13)) (q (w 0x9ae1a182ef04d5 0xd22177c3d70c55 0xa0c145468b8066 0xa2e06b818f00a2) (w 0x1a3605c85a90a51 0x170a0c5c18b0699 0x79c32145c38a46 0x34c06b80fa8c87))))))) (q (q (q (q (q (q (w 0x15ec30e833e8d1f 0x1876018868a8af7 0xce2345c1c1059d 0x154219cc0d701a6) (w 0x2bc1b9455181a6 0xaa419483148d23 0x198204dc3bf0136 0x10d2194c2d90602)) (q (w 0x4cc0a64661881e 0x1a562f9814e8d27 0xbf234bc07b0046 0x34078c0e901e2) (w 0x10a4193842a8d33 0x10ae12a84848853 0x1da16ec1c905b9 0x84c281407786b2))) (q (q (w 0x10ae21582a2890b 0xc9c10c83db0cb9 0xf6e089811f09b6 0x6ee0dd81bf0485) (w 0xe020dfc01907b1 0xa0c1c143d98cbe 0xe0e2158127824e 0x10ae10982550a01)) (q (w 0x17ca32ec2ed0b55 0x8c200814f0ae6 0x103c01784068be7 0x3942ee423b8476) (w 0xd8e1b1829e8bbb 0x1a6e28182790991 0x14e21380530991 0xe6a2f9c5f30a49)))) (q (q (q (w 0x44c1c4425384a6 0x171605a85c48d3b 0x11a234fc0db0301 0xc0c25446a180b6) (w 0x8c0a144a9894e 0x34c0ba46a3814e 0x122c2ea848e82eb 0x34c27c46a5890e)) (q (w 0x8413d46a78916 0xb1405240218076 0xb1627280a484f7 0x1aa620682610959) (w 0x171e24585c70991 0x1aae266805b091d 0x109a261c4c30149 0x1a6a356c5030506))) (q (q (w 0x51c0ed469b8426 0x132409c84ca8d5f 0x133420f84cf089a 0x117c1a041398926) (w 0x149222fc4bd0976 0x4d2249c02b0cd6 0xc6c07644bb855e 0x1662076c27304ea)) (q (w 0x76c31d821d0292 0x87611085bd055e 0xac42e583970b61 0x79c29f86028637) (w 0x1734110865b0636 0x93a18dc49307c2 0x1a6c151424f85aa 0x124402d84ce8997))))) (q (q (q (q (w 0x16f610985168b63 0x19ac1fc84cb008a 0x19ac17c431b8636 0x27c16d864087f3) (w 0x17360ad860e85b7 0x171a307c1e307c1 0x185c27f45c78426 0x54c25182130a06)) (q (w 0x14e432d82268d63 0xb240e982c303ba 0x1a0429d83e083a7 0xc6c06141dd8926) (w 0x30e07a81dd07f2 0x6920eec09f0b89 0x168409642278232 0x1814004812d8ca2))) (q (q (w 0xaac11381eb01ca 0x124c1f0868103a6 0x1792161c0c30636 0x2ea1fcc65101ba) (w 0x3d416186b105f2 0x15a2249c31b0cd6 0x196415545398b2a 0x66429c42d385a6)) (q (w 0x14fc07f80cb0302 0x18641a3827706ee 0xf8417c814f014e 0x30c335849302ba) (w 0x7e40f7837081ff 0x94013824d0392 0x94435485250046 0x126c02285a904ba)))) (q (q (q (w 0x7e613084e908aa 0xc6415383f909f9 0x8541ae81130b56 0x189c1ee82f90496) (w 0x16a428a84eb0a0a 0x19ac07a82c30566 0x944061831b008a 0x12b212ec0ff04c2)) (q (w 0x16a4280820905a6 0x177427e42c3816a 0x53c0e480a70a5e 0xe840fc82f9049a) (w 0x16a428a85050a42 0x9740ae82c30566 0x30c07f825104c2 0x116022866b0636))) (q (q (w 0xb8c061c5270ac9 0x7e6357813281ff 0xa5a022c0450a55 0x105212ec2ff0562) (w 0x84c1624297808a 0x84c35385828587 0xb4e17c814f014e 0x140c245828b084d)) (q (w 0xbe40a681130426 0xb4e33582d28517 0x1a0c2c182a50ced 0x44c2bd42ff81a6) (w 0x189c19c83f1079a 0x9ec324431b8a4e 0x6740cf827b8b42 0xa2e335828a86bb)))))) (q (q (q (q (q (w 0x148c1f081e70b8d 0x14fc13985c686e3 0xdc430c83e104ee 0x1a021b8c66b0a46) (w 0x12c01d83a18856 0xa5c048837104a2 0x3a417d404b8516 0xa2e1ae81b90222)) (q (w 0x9ee31b811b04f5 0xdc606082f9029d 0xa4a025c04b05a5 0xa4e27f84f90b5e) (w 0x4aa169c3030961 0x12c295412b864e 0x12c0af84148097 0x8242524045808a))) (q (q (w 0x187c156841e8097 0x109c20184c8855b 0x105618183fc8807 0x1682201c2130805) (w 0xb6c0d2802d0bc6 0x107e08f81a58976 0x10ae05a80c705b1 0x10ac0ed80a706e5)) (q (w 0x2440dc863f0556 0x100a1b9c15f0332 0x89c072812d00da 0x11414b841f06e6) (w 0xa0c211412d8cd6 0xb143038415014a 0xf62201c5930af2 0x14841ac840301b6)))) (q (q (q (w 0x107c1b9812d044e 0x36e3358045052e 0x27405082f90bf5 0x57c022866b01b6) (w 0xe0c2af40a1852e 0x29206dc527076e 0x84c356412d8846 0x95434042f98c32)) (q (w 0x2440dc437385f2 0xec05d43838332 0x197c0cd40bb86e6 0xe0c08880a301d2) (w 0x57c05d80f502be 0xa5c050852106b2 0x3d433580450946 0x57c1b883828143))) (q (q (w 0xa5c050866b008a 0x841188048808b 0xbe401d82510496 0xa5c0af804506e6) (w 0x86295866b0946 0x1322022c0d70a99 0x8041f040498bfe 0x28e02e858a8143)) (q (w 0x132205dc5bd05f1 0x3a62e883e107de 0xf820cdc05d0109 0x5c0f14231802e) (w 0x75e01e81d70497 0x84242821301d1 0x44434c808681d3 0x2341ae81b900ba))))) (q (q (q (q (w 0x66e01e819a80bb 0x2340cd85a901d1 0x11602280bb0042 0x168a05dc3270a61) (w 0x1602074c08f006e 0xdc0a68125025e 0x840748044824b 0x4be15781f8808b)) (q (w 0x1034225801d093d 0x16d40e584a70956 0x157c29a82410376 0xedc1fd83af074a) (w 0x4dc11d401d8546 0x5c606b81708337 0x5ba0b9c0d702e5 0x35c1b6416f81ae))) (q (q (w 0x7e6270835e8377 0x155211dc11f0cc5 0x69c34842978356 0xdc606b863086db) (w 0x14921b9c0d709dd 0x35c1fa43d98542 0xa3e14783a887df 0xd12188c0d70621)) (q (w 0xa842e1409f813e 0x4e626081388543 0x5021a2c1a90c71 0xa642ba414181ae) (w 0xa5e14d82968533 0xf620bac0d702e9 0x3406241ab8356 0x1fc0d8817e8537)))) (q (q (q (w 0xea60da811f029a 0x177a1ecc1e90189 0x164c2bc812d0606 0x132a1fac607058a) (w 0xb7c1ec81c90b0e 0xaac011814903aa 0x5fc0c080e508e6 0x23c2d486810362)) (q (w 0x52601080450752 0xd041a182d30b5d 0xa4c27841d58946 0xb4e10982938a02) (w 0x7216fc3d907c1 0x8c09b85690bae 0xbe40b2808305be 0x2340d8818101ca))) (q (q (w 0xea40a4808f0b52 0x6042398021008a 0x7602280210362 0x4e430d82190bf1) (w 0x1a042d482f90546 0x15a41d4804f011e 0x234022801d00d6 0x19a4283401d8042)) (q (w 0x16240c281d508be 0xee409c850f074a 0x16a417c84cb076e 0x15a40428023006e) (w 0x74022802100ce 0x17c0cc850a8293 0x1ac14d808680bf 0x8402f814900d7))))))))) (q (q (q (q (q (q (q (q (w 0x141a0a4c01d008a 0x4e4180828f0686 0x36c17e818508be 0x394006850f0b12) (w 0x16a415183b9002e 0x21c0428023006e 0x740a480670ad2 0x1ac02f80450042)) (q (w 0x760108045003a 0x195c033837d05b5 0x7401bc11f083e 0x21e022802101ea) (w 0x7408f85e30b99 0x156a00ec045010e 0x20422d40878462 0x740228021010e))) (q (q (w 0x7401e80450c96 0x11942d4401d8042 0x862d4815f04a2 0x1182022c30309ad) (w 0x15a420483a70b12 0x39400984d7018a 0x137404681b10302 0x137c259808f082e)) (q (w 0x7403f802309b6 0xcd415d833e80ff 0x55c1f48589050a 0x185c1ff86270bfa) (w 0x20619380d7031e 0x21e230826707e1 0x128426b8613097d 0x8340e482a70432)))) (q (q (q (w 0xfec16882cf062e 0x135419a83e50786 0x1a7a062c4dd0a26 0x29c06285fb080a) (w 0x6c40a6814f0226 0xc9c269807f036a 0x137c26d80810902 0x104422784b3082e)) (q (w 0x108424a84dd011e 0x7426c801d011a 0xcac0ac830680ff 0xcd419d830d065a) (w 0x7241008442818b 0x20e01180830482 0x35c0c783030635 0xe242f5808a81b7))) (q (q (w 0x135c15786930226 0x314289808301b6 0xffc1eb83e90afa 0x120406b818f0c56) (w 0x108426c807f0752 0x104426e8495011a 0x12cc0478417089e 0xc4a03fc01d09be)) (q (w 0xfa411e83350596 0xfc41fb83a507f6 0x15cc34740838432 0x36e0af86968117) (w 0xd1c1b483910821 0xd1c2b9836901b6 0x12cc21c801d0802 0x7403f866b01b7))))) (q (q (q (q (w 0x47c028848080ff 0x8c1ac814d00f2 0x10e209cc5250a42 0x6c633581498be6) (w 0x102401184050109 0x8428e83e5074a 0x136426e816500d6 0x14c407485a88043)) (q (w 0xc9c010848101ae 0x136426e84db09be 0x15a404384428043 0x135c02f84bf09be) (w 0x60a043c01d09b2 0x143c072818507b6 0x17c2b441d580ce 0x1fc2d4808703aa))) (q (q (w 0x12cc25f84dd09be 0x136c035864d003a 0x135a02fc01d00fe 0x10840ee805d05fe) (w 0x1044346808102a6 0xc9c22784950b52 0x136426e84db09be 0x3d403f802109aa)) (q (w 0x7402f848101ae 0x840af81248043 0xc4425f402180be 0x65c0ca845c80bb) (w 0x1ae00e81b080bf 0x84335801d01b5 0x90416e85128043 0x12542d48411018a)))) (q (q (q (w 0x3b2040c44f09ba 0x16c26b84bf03da 0x10e403e868f009e 0x15f41ac808101d2) (w 0x14841eb857307ca 0x35c315852707fe 0x19040a784810046 0x30426f84d90caa)) (q (w 0x5740dc8681018e 0x1f6010807f003a 0x20617282110729 0x86a043c3030ae1) (w 0x156411a81890572 0x15c426a40c18606 0x35c26e830305fe 0x31626c862b07ae))) (q (q (w 0x834063c1eb0941 0x31426b811101e2 0x136426f848101ea 0x30426b40c5803a) (w 0x30c28982e3025e 0x57c2e785a901ce 0xfc406281b902a6 0x18ac29383d707a2)) (q (w 0x1364329848101ae 0x1374269844f09be 0x84187807f003a 0x27c2a4407d80fa) (w 0x1fe0d68197032a 0x1fc24080d70635 0x137c0c284d70606 0xa941e3407f803a)))))) (q (q (q (q (q (w 0x19ac05384d50a26 0xdc32a84bb026a 0xbf201bc01d01ea 0x18f418081cb018e) (w 0xa9415784d50ae2 0x137407c80cb03e6 0x1364315852d07ae 0xd1c3408185013a)) (q (w 0x1fc01b848101ae 0x8403e81ad09b2 0x3cc0f9409f803a 0x110a060c2af0b4e) (w 0x6ec25f80c583ce 0x18dc13d811301d6 0x3d407c80cb0182 0x15b426c8347030a))) (q (q (w 0x120406b84df0c4e 0x31e0dd84be8183 0x27c1ae80c10841 0x6b426c807f006e) (w 0x8603e8021003a 0x20a01bc5f909b5 0xcf426183f504aa 0x4340fc84b50af2)) (q (w 0x4342d5811909a6 0x13942f684e080fb 0x16ac2b584ed09ce 0x1fe2d584e30226) (w 0x153a041c0b703b5 0x2ec26a409f81ae 0x2ee26f84db09b2 0x30618182a70795)))) (q (q (q (w 0x36e0cb80e103e5 0xd0c19f827d0851 0x10e2074c33f09f6 0x95425e40ed8272) (w 0x193c0a540f189be 0x3ce1ea81130786 0x136426f812b09ad 0xc0e140f989b6)) (q (w 0x10b43354003859e 0xc9c28985328223 0x136c26c84dd09be 0xac4113802c824b) (w 0x9a425f412b823e 0x3a209ac4df0ad2 0x3a618185ff044a 0x163419382a70939))) (q (q (w 0x85432341398606 0xc9c1cc8317098a 0x4e427984a5084a 0x3a41f883af07f6) (w 0x181c04382c481d3 0x21e086810f03f2 0x15e419b82e30c45 0xbbc0434139858a)) (q (w 0x43c07a837f0b1e 0x3cc2b84087821a 0xa9c17183030b66 0x122c2448487064e) (w 0x3ce06b8491091a 0x15c4106834b0951 0x136c02e84208387 0xefc055868a80bb))))) (q (q (q (q (w 0xcb41cd836b06a6 0x14b41f28207066e 0x39c315852704be 0x128424a844f01fe) (w 0x13442a484110a26 0xc1c18640ab89aa 0x55e0ac815704be 0x52600e808d0291)) (q (w 0xd4a0acc3b50885 0xe6c11a80f90322 0x97c14383d507e2 0x185c07384150a4e) (w 0x10442a48303064e 0x136c2688495089e 0x3e2073c4d70842 0x1084240818f07e6))) (q (q (w 0x56426c40f989be 0x77c110826e82b3 0x7ec1c582770ad2 0x135c0c780510606) (w 0x64621084810872 0x5c60c7805102e1 0x64626f819109b1 0x5b4172834f0135)) (q (w 0x3ec03c8337019a 0x54c01380250d1e 0xddc1b483e507ba 0x149c31385f30a4a) (w 0x12fa012c327068e 0x135c221846d0cb6 0x104401284da804f 0x12042688495089e)))) (q (q (q (w 0x16c15040258c5e 0x120425f84a101ae 0xc2204dc2f707c2 0x7426f40cd84a2) (w 0x9f41bd416d88ce 0x15c2cc84be8397 0x34c19c83ef0226 0x5b421084d7031e)) (q (w 0x18bc00e82b10902 0x18441cb85ca83ab 0xd6414b41dd8442 0x12fc089817483db) (w 0xcdc19285db063e 0xd1c1ff835b07d2 0x137426b84390a26 0x5d6158848109b2))) (q (q (w 0x12d422e82550a91 0x12dc12a84d883f3 0x29c2db41fb8a02 0x57c126814f0392) (w 0x84317403b8076 0x55e0ab84108403 0xad2103c2830bc1 0x6c400e845b002e)) (q (w 0x18bc10081b5003a 0x54c08881248423 0xf5c01d81568223 0xffc2008251078a) (w 0x169433581250176 0x137424a844f0a26 0xee00e84d909aa 0x804108816d0c5e))))))) (q (q (q (q (q (q (w 0x5f42b783f88177 0x51c0bf40dd81ba 0xaac07382d900c2 0xcdc2a482e101ba) (w 0x56c0af815d035a 0xf741f4806b02a6 0x1694335862707fe 0x136426d84dd064e)) (q (w 0x804108816d003a 0x4d205dc62f0176 0x13c317801d0cd6 0xba41be81850332) (w 0x8ec2d284630372 0x2ec08f82110256 0x2ec08f81a50402 0x3e432182b48177))) (q (q (w 0x44401d814900ba 0x14841d980210566 0x189c2c4834706b6 0x7424080d709ba) (w 0xee0b680bb0c5e 0x120406b803d0d29 0x6d40d8862f003a 0x74240862b0ae6)) (q (w 0x15cc34b405d8c5e 0x35c29083590c56 0x9206ec01d0902 0x3740af848101ae) (w 0xb2402e85a50872 0x136426e80210076 0x5b405d862f003a 0x44c11080c6804b)))) (q (q (q (w 0x6d401e814d03ae 0x5240ea842101da 0xd6c0128021036a 0x7424080d7068e) (w 0xee0b680bb0c5e 0x18f202ec06b0c5d 0x7ac15281fd0392 0x5d417580ab0c8a)) (q (w 0x54c0ad815f02ba 0x14b401d85a500ba 0x137401084d50c56 0x7424080d709b2) (w 0xc3c0b680bb0c5e 0xc042cd403b804a 0xab41b086490b12 0xe340b8405d8046))) (q (q (w 0x15a402e814d0226 0x108415781dd097e 0x9c26c405d8322 0xf5c19440278902) (w 0x17041b280a70c92 0x12fa035c02300f6 0x3f410e837503da 0x1ac0a780a7016a)) (q (w 0x56421c8027055e 0x35c26c8021036a 0x2ec317801d0902 0x120203dc03b004a) (w 0x169421c816d00ba 0x8401d802500f6 0x17605d862f003a 0x1362055c0270c5d))))) (q (q (q (q (w 0x1ae00e82af00d6 0x1ac0a780b50515 0x35c02e80ab055e 0x1ec2d284390902) (w 0x74010803b004a 0x9a02ec0bb0c5e 0x10e402e815d025e 0x9401d807b0b4a)) (q (w 0x2ec317801d0042 0x8606f8688803b 0x962d5807f09d5 0x36c07082fb0371) (w 0xee0368556804f 0xec2f4807d0a85 0x150201dc1b9021e 0x17606f810907a6))) (q (q (w 0x84013803b035e 0x117201dc01d0566 0x1ae08c810d00fe 0xadc2288497040d) (w 0x4b40fc85930806 0x68c02f833d058a 0x46403581b9032e 0xec0a7814d0162)) (q (w 0x741598021004e 0x52c080817c8077 0x434087802500d7 0x9c01d81990372) (w 0x9600e80210566 0x188c2c980c10271 0xcf422e82c50c0e 0x176433680cb01aa)))) (q (q (q (w 0x56c0d9815d035a 0x74012803b82a6 0x6540cb860c804b 0x47c32a80b10b3a) (w 0x6b412e85cc80f7 0x1aa03dc11f00f6 0x6e4086810f0cba 0x164c08980e880fb)) (q (w 0x3402f82c50c0e 0x41c1e980b1029a 0x37c2df810900ba 0x6640ca819702a2) (w 0x169403e8185035e 0x941598021004e 0xea012c01d00f6 0x16ac035402780f6))) (q (q (w 0x6e201dc10d021e 0x42201dc03b0042 0xec0d781a30162 0x74013802509a6) (w 0x189408c835e804b 0x19b2013c0b70296 0x6cc0d684b901aa 0x942b082c1004e)) (q (w 0x3cc2474025803a 0xf74169402781ae 0x9401dc0270c4e 0x17e07182fa80bb) (w 0x44c159801d00ba 0x9040e480a080bb 0x128c29083ad04aa 0x40c08081f3004e)))))) (q (q (q (q (q (w 0x1740a6814b0046 0x9400e810d0d02 0x17c01d405d8566 0x149201dc2b30226) (w 0x54408081f3004e 0xec0a6814b0046 0x94159805d0b4a 0x9e00e810d036e)) (q (w 0x43c086808708b9 0x122c0e184868077 0xf5c29080d70922 0x95411f83ab075a) (w 0x85411181030946 0x8bc191814b0046 0x1a0401d811b0d26 0xac4013801d004a))) (q (q (w 0x91c08180a080bb 0x46c0a683230296 0x94158805d0076 0xb0a01dc027003a) (w 0x176087810d0236 0x1740a581030c1d 0x9e00e80270076 0xf8400c860b03fd)) (q (w 0x9e013803b803a 0x640ff81eb09ad 0x13542b884430606 0xf5400e84d909be) (w 0x120426e80d70a4e 0x9e013802500bb 0xc2c0fa82730135 0x17dc004800d05fa)))) (q (q (q (w 0x941aa832f01c6 0xd7c08d82ab021a 0x15840a586250582 0x36013801d016e) (w 0x9e00681b30075 0x135a01dc02500ba 0xa9406580d90d06 0xec05b8083020a)) (q (w 0x137c26c84810a92 0x56c0d9815d004e 0x3600e8025001a 0x144200ec1c90b59) (w 0x91c2d640258026 0x174a01dc249004f 0x66c330405d842a 0x1ae06f867480bf))) (q (q (w 0x1492024c049098d 0x1a74134407b8172 0x63c02b80b901ae 0x11602284d880fb) (w 0x13203fc0b90c31 0xa8a026c1210aba 0x23428740838172 0x11426f40878332)) (q (w 0x3605c800c808b 0x26e11682330c69 0x28627880af08f1 0x6ea055c0b90761) (w 0x1e2058c1cb070e 0x2e412040798172 0x2de05c8242816b 0x185a05dc0b9047d))))) (q (q (q (q (w 0x2e41c940c18172 0x36e05c8526818f 0xd1a06ec0b90a51 0x2e41ff40e78172) (w 0x3b605c862681d3 0x1002079c0b90a41 0x2e41b840f98172 0x42605c83668207)) (q (w 0xe22088c0b907f9 0x2e434141198172 0x47e05c826a8237 0xdb2092c0b90671) (w 0x2e407f412b8172 0x4b605c841481ff 0x18a2061c0b90185 0x2e428d412f8172))) (q (q (w 0x4d61d980f28173 0x10ba09cc3ad0169 0x17ba02fc40f00be 0x9dc2ff40e181c2) (w 0x1460288078828f 0x40a0a4c58901d9 0x23c04240d381a6 0x1d433580fa810b)) (q (w 0x51e0c281468207 0x2da0a5c2190155 0x454245414d86c6 0x55e08a8144829f) (w 0xdcc243812b08d1 0x96401580ba82b3 0x1f613e807c8057 0x56e079835900f1)))) (q (q (q (w 0x6020aec2790105 0x4341e7415f8332 0x18b20b6c0d5032e 0x4120bac30301b6) (w 0xe1419840bd817a 0x7bc0de417d86ee 0x4e609c80f282ff 0x122a0c8c3270221)) (q (w 0x3e20cbc4c900b6 0x9fc03f408b8116 0x69633e80e68337 0x40a0d4c1a902a1) (w 0xd40a641038196 0x1fc04b80ba829b 0x60204bc0e90afa 0x35c0284025804a))) (q (q (w 0x1d40d4810880a3 0x2d601780b48363 0x11fc04781a10081 0x54404f859f026e) (w 0x69c317409f8bea 0x27e0068193013e 0x27c03a800d0aa5 0x4de0bd83d2813f)) (q (w 0xac20bdc2550105 0x6862cc8221049e 0x27a0d3c20b013d 0x35c05c41b3841a) (w 0x26e0e2809a8173 0x10820c6c18d0609 0x49c03f41b580ae 0x111c1dd8444824f)))))))) (q (q (q (q (q (q (q (w 0x6de20384370872 0x13740aa8029018d 0x2f20dec4390822 0x9fc04140d981b2) (w 0x1be03781ba8107 0xa62058c1150161 0x240c04135826a 0x70e350846e8013)) (q (w 0x18ca001c0030599 0x16c0d841c5861e 0x72e0ca86788363 0x1aa0eac3ad0175) (w 0xf9c210406b8032 0x21601c808483af 0x69e0d981a709b1 0xc342b882e50435))) (q (q (w 0x7760aa81428367 0x22205ac2590169 0x14fc2b140898d46 0x9cc0a3818083db) (w 0xbc417981df0196 0xc9c0ba41478606 0x7ce095841283df 0x28208cc18f0231)) (q (w 0xa7c34041f58426 0x75610a81d483f3 0x60422e80ef0d0d 0x3be29f81bf0ce2) (w 0xda0dfc03500f5 0x47401b42018442 0x81e18f8036823b 0xda106c31d006d)))) (q (q (q (w 0xabc01b42118642 0x86e18782aa8433 0xda10ec21f006d 0xc3c159421f8c06) (w 0x88e2e580368443 0xda112c63b006d 0x4c401b4227872e 0x8b618785f08263)) (q (w 0xda099c133006d 0x16e401b402d805a 0x3e0078036845f 0x74a0ecc1d9006d) (w 0xc3c14941d3861e 0x1f603e80368463 0xda0d0c1a1006d 0x46426f40378396))) (q (q (w 0x72e34285968233 0x4d60d3827d0269 0x5ca0e5c0670395 0x15c13e818f023e) (w 0x540718674823f 0x29c007810a802b 0x1a41c781430282 0x1a61048410801f)) (q (w 0x34a045c0d70115 0x44c10840d3822a 0x5060da84be81c7 0xde2071c32501c5) (w 0x14fc10f417383d2 0x85a0b9c37902e6 0x12820dac471034e 0x5242ff421784ae))))) (q (q (q (q (w 0x8ce17684d28293 0x3a42be854b016d 0x15f400e80b6846b 0x760fb809f01d2) (w 0x9c0118215086a 0x19940f281fc816f 0x27c03d41e58466 0x2de05b802303ee)) (q (w 0x1a02078c0f10a11 0x8d201ec0b7007a 0x27c01e82150046 0x10405b801703ee) (w 0x85400e4027804e 0x9c01c86810046 0x7d4144401d816e 0xe61bb8158804f))) (q (q (w 0x960cc80610049 0x19d201ec0170cfd 0x641f584590bae 0x9d200cc01d001a) (w 0x73a031c1e900c6 0x2bc0ab40b7803a 0x1ec21e842f0862 0x121a0abc0e90ace)) (q (w 0x10f423a84c50362 0x122c2db848e82b3 0x6c60578145022a 0x11bc23480b9085d) (w 0xf142b381590362 0x8c012800d01d2 0x7240fb809f0c5e 0x7403184590032)))) (q (q (q (w 0x1ca012c00d0086 0x1c1068223046e 0x18431f81810562 0x13410840078332) (w 0x1c411c801f058e 0x140f1404d80e6 0x6bc06480a4800b 0x1340ce80eb035a)) (q (w 0x8bc15880050a7e 0x2fc04882e7000e 0x3405b801908b2 0xec0128233003a) (w 0x160068043007e 0x8c0af8157045d 0x6431780130022 0x7ac15881f7013e))) (q (q (w 0x10c00e8459000a 0x98c0f24005801a 0xfc0218005048a 0x892002c43b001a) (w 0x8cc05240078466 0x66119835e8023 0x76200ec2330345 0x61c0c540258466)) (q (w 0x45402a81250692 0xee05480ad01a6 0x19ea01fc02f03b9 0x35c07485670112) (w 0x13600684710902 0x136202ac1650809 0x13602a804d04da 0x13602685630569)))))) (q (q (q (q (q (w 0x120408f800f097d 0x6c00684710396 0xbd2007c1f7013e 0x29c08580cb0c12) (w 0x3c340802f0286 0x159c1ad83f1079a 0x39c06d80ed0766 0x137c02280f301d2)) (q (w 0x234210800d08e2 0x6c026808f0822 0x10ec26b81f7013e 0x342f38470801f) (w 0x7b421d400f801e 0xa403d400f801e 0x11c40d481610822 0x6e006800f0872))) (q (q (w 0xbcc15281210265 0x3408280cb01aa 0xa94016404d821a 0x78202ac0cb05e6) (w 0xb5417881df0ce6 0x15405e802d054a 0x1a0408980230342 0x29c1a2813f0286)) (q (w 0x4340a98439009a 0x3a42b3804509be 0x6c2a480ed079a 0x34238800f0352) (w 0x1202026c4d709b2 0x76c0b680a706ae 0x86c19385d509aa 0x3a41f48567009a)))) (q (q (q (w 0x6a400d854909be 0x3426c8471001e 0x1ea00dc15309ba 0x10e420880290352) (w 0x3c026c00d08e2 0x46a00dc01b02c6 0x6340ba81670366 0x6241ea8207064a)) (q (w 0xc3202ac0db07e2 0x3440ba832b0102 0x15415282f302ce 0xf542688495089e) (w 0x13740c480ed079a 0x6a406d83f109be 0x34240804508e2 0x15626b800f09b2))) (q (q (w 0x51405383c90085 0x10ec00f80470046 0xc342a484d505c2 0x1374087810d0ae2) (w 0x36c1ea80e90ace 0x3423881a909b2 0x32c05982b08087 0x67c0b7802d0a92)) (q (w 0x10c0dc8185033a 0x10e402a81710842 0x6a4073835b09be 0x1204022804d08e2) (w 0x10e007800d0036 0x152400f8005008d 0x199c0dc810f021a 0x10c08981710842))))) (q (q (q (q (w 0x137c21c8481009a 0x6a400d80e706b6 0x7e0068471001e 0x41c13b81d10ad1) (w 0x6140bc81770292 0x6f400c83830372 0x11c40d48113023a 0x76a00cc4df001a)) (q (w 0x32c08082f3054a 0x15c42a484d5006e 0x137426c810f021a 0xa9409b81468087) (w 0x6640a4802d0ad2 0x10c0dc8185032a 0x11426f801f0032 0xf3406d83f107aa))) (q (q (w 0x3c0d4801b01da 0x135c26c800d08e2 0xd419981388033 0x7240538681068a) (w 0x10ec16b81db03a6 0x15c418684d505c2 0x7bc0c281b9021e 0x159c1ea80190436)) (q (w 0x137c02280e901b6 0x135c26c84dd0036 0x10e400684710352 0x6e0108019801e) (w 0x104404880510841 0x3cc1ac807b0052 0x6a4240800d08e2 0x6c21c800d08e2)))) (q (q (q (w 0x1842007c00f0032 0x661008223044e 0x6e24a82130931 0x36200fc1e7043d) (w 0x17442424021813a 0x864322843a805b 0x1160d381be8087 0x2c00981ff0875)) (q (w 0x18ba009c06102be 0x1ea023c1a701f6 0x3d4023404d834e 0x1460d380da808f) (w 0xfa02ac1a70295 0x372031c1a7015e 0x69c07e4071834e 0x1ee0d380f680e7))) (q (q (w 0x50a03cc1a700f1 0x69c0a24081834e 0x1fe0d3807e8113 0x1742048c1a70181) (w 0x69c063409d834e 0x2960d380e6813f 0x3b2056c1a701d1 0x69c07940b3834e)) (q (w 0x2e60d380f8816f 0xe6a05ec01b0b21 0x6c00040bf8036 0x3060d381088003) (w 0xd42063c01b0251 0x69c08840c98036 0x34e00d827e81a3 0x3fa06ac01b0c39))))))) (q (q (q (q (q (q (w 0x69c09640d7834e 0x30e0d380c281b3 0x2aa06dc1a7025d 0x69c0c840ab834e) (w 0x39e00d825281bb 0x25a074c1a702f9 0x69c0934097834e 0x3b60d381a481d7)) (q (w 0x20a079c1a7036d 0x69c0cd40838036 0x69c0ad40f78036 0x6e00d803a81f3) (w 0xb201dc1a7007d 0x14ec21d402d834e 0x1402980c0807f 0x29203ac02300ea))) (q (q (w 0x3423c80a101d2 0x19c01f81cb0c5e 0x26c14640a18046 0x191c13881f103d2) (w 0x1d4002820100da 0x160508441007e 0x2aa01fc06d0049 0x14e26480530a8e)) (q (w 0x151c02980cd00fd 0x1401f84d90026 0x151c28b807e8027 0x1104043808509b2) (w 0x16002803f0026 0x1403380130881 0x1c4071809e800b 0xfe011804c8027)))) (q (q (q (w 0x10f2029c00d0389 0x292038c42f0256 0x88432281c50072 0x19bc317800d0a6e) (w 0x7a410f834b0016 0x11c42c2807e8017 0x1a040fe81c9029a 0x9dc10a800b001a)) (q (w 0x5440f4827504e6 0x2e29f834b002e 0x16da01cc20104e1 0x11a03ac0d7038e) (w 0x8ba023c0a506ee 0xe1405240858432 0x27e02780788137 0x132050c14f08f1))) (q (q (w 0x2c40eb40ab8052 0x6000839c8163 0x2bc03a80230101 0x135c045848080eb) (w 0x2be0b6862e8103 0x4e05b81d50025 0x86006810d0041 0x272066c519097d)) (q (w 0x24c03d40e384aa 0xd40604093812a 0x8240bd84ac81d3 0x3f629d868081f7) (w 0x1a0207fc0d50699 0x8740424045808a 0x5ec07d8500810b 0x2fc12d808281f7))))) (q (q (q (q (w 0x13c04b4083840a 0x1a0401a82550182 0x5a402e8270817f 0xc9c06e833f04ee) (w 0xac340405d809e 0xfc012402b842a 0xfe0648078804b 0x264229811b08ad)) (q (w 0xfc0414095812a 0x133422684c1099e 0xd6402883b701da 0xd407e403f816e) (w 0x64a041c04d0876 0x20e0418099801a 0x29e05383e30185 0x22c060c53d09ad))) (q (q (w 0x84c007408b8c5e 0x30e00684790116 0x13dc181805d09e9 0xf7c02883f10106) (w 0x8a408b405d815a 0xa9c076c319062a 0xcc06483a300ba 0x16c05683df006a)) (q (w 0x13404a811500b2 0x2b41ef81150462 0x4c4022405d8106 0x304158800d00ba) (w 0xbd202ec0830186 0x124104816b02fe 0x1441f8839f01a6 0xc0c26080b3079a)))) (q (q (q (w 0x256019804c8093 0x16c422680490192 0x30402d805d032e 0x1e4061808b001e) (w 0x12a024c0b706b2 0x13c110812303ce 0x7c025405d89e2 0x3423a84f5017e)) (q (w 0x13c4027805d0106 0x20c26a80830a3e 0x84140401f8092 0x8604182210092) (w 0xa022c0250089 0xf0407b81c104b6 0x2b41e2803f0192 0x83c02d84c1089a))) (q (q (w 0x39c07b400385c6 0x83c04a80c90006 0x16c422684c10d56 0x13c1758045032e) (w 0x124010801f00b6 0x70c00583788007 0x48a001c00d0006 0x88426c804f018a)) (q (w 0x7c01281f8803f 0x11c406680b706b2 0x124041800d0006 0x222001c0f9009e) (w 0xaa200fc1ab08d6 0xf041d180ed0256 0xbac02c80930192 0x994052837707be)))))) (q (q (q (q (q (w 0x190c00f80350066 0x159c08a80490442 0x20c001862f015a 0x2dc1ac8079001a) (w 0x86095851e803f 0x7c03c80830c5e 0x7e00180b706b2 0x9607c804f0089)) (q (w 0x9403c80830041 0x2dc1ac862f003e 0xe00681930006 0xcc01880010399) (w 0x2b41e285b7006a 0x121c22481f7091e 0x34234848b0106 0x6001829d0006))) (q (q (w 0x8ac10780d50179 0x120c24786a501ae 0x122c24084870892 0x4ec041805107ca) (w 0x3400184690002 0x6c2a84001809a 0x15141d0802c8007 0x14ac00b860e8037)) (q (w 0x7d42a840178002 0x3040f6862f0a76 0x1534295801b002e 0x2941bb8001001a) (w 0xf405840178016 0x137424080010872 0x1f405184208037 0x120425f84df0036)))) (q (q (q (w 0x400580170872 0x6e0008150802f 0x10ec00680170325 0x7e10486ac802f) (w 0xe05283770005 0x84c28181bb0991 0xd6c1f3854d022a 0x14ec28a4021814a)) (q (w 0x63c02b806e804b 0x28421385030992 0x2c1f682130916 0x5c00d808d001a) (w 0x179c2d48090805b 0x190c110853b09ba 0x462018c08f09be 0x108408a80310282))) (q (q (w 0x6c046802d0902 0x2c010402d802e 0x8600b801b011a 0x108400780030c5d) (w 0x842688481089e 0xb4060801b011a 0x36a001c43b002e 0x84c21385030a2e)) (q (w 0x5c00d808f011a 0x1d400a862e8037 0x35c1c283c50b52 0x3426a80a5015a) (w 0x179c26e808f09b2 0x2ea00ac0010872 0x1a042d48215005e 0x12fc0428131000e))))) (q (q (q (q (w 0x137c05b807d075a 0x120400680150432 0x234210808f0822 0x5c00d80010872) (w 0x20431740018006 0x6000801b001e 0xe075820b042d 0x18ba003c0250b51)) (q (w 0x8b4317400f81be 0x5e07a8294802b 0x18ba00dc0e10c5d 0x1ac317402186de) (w 0xb60e5862e804b 0x18ba018c0ef0c5d 0x404c4033877a 0xf60e480a68003))) (q (q (w 0x2d201fc00b0875 0xe140aa803b007a 0xee05b83ad014a 0x128420e80db095d) (w 0x960128000807b 0x2007c00f0001 0x4740004045838a 0x12e07280008093)) (q (w 0x202bc06d0001 0x19c000405980ca 0x176030800080b7 0x2030c1830001) (w 0x54000405380a6 0x1961c08000802b 0x2033c5770001 0x74000406b8b92)))) (q (q (w 0x1b60438000803b 0x200dc01b0001 0x2bc000406f82be 0x26004800080fb) (w 0x201bc0370001 0xc4000402d805a 0x600280008063 0x342002c0250875)) (q (w 0x12012c2bf057a 0x3c0304005801a 0x196007806480c3 0x12403280330021) (w 0x14007801500c2 0x76019801c802b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429339760),(1,963883580425175137),(2,1884206),(3,113809654857817),(4,12617859215),(5,1794255),(6,183),(7,1400878),(8,12081004712),(9,36574212297355938035589142),(10,12215074862),(11,8523413693780991590447),(12,124259512541298),(13,129207784407086),(14,127006277976110),(15,85768417288271),(16,113810863341614),(18,8389435484),(19,126456051392551),(21,12618536832744187748377),(22,1302574),(24,113810862964782),(25,127005002899502),(27,12148097138),(28,990912328974418034),(29,8522940745993075220505),(30,113260167364686),(31,219),(33,15772475506),(34,100066967896179),(35,385066),(37,1925291),(38,253974),(40,413),(41,11409768563),(42,517964540790104090),(43,1794203),(44,14698127515),(45,1302683),(46,1286299),(47,963870386419859479),(49,93696215596118192817561625),(51,120960977617053),(52,83570467659800),(53,13624639658),(54,1302685),(55,11409793178),(56,1035927980456927262),(57,20267261990),(58,7261870225915882372859095769604143),(59,1932092072588992538),(60,19193389082),(61,166029410254886),(62,1417262),(63,6510313560),(75,8080367511959618904086),(77,311),(78,68725987041368),(79,19194404895),(82,432),(85,3691241497),(86,420),(89,416),(91,428),(92,424),(96,1917034),(99,7707625170669437038700102800842828),(108,563013732679901276),(109,68725987016733),(110,563016481593196636),(113,563016480385097815),(116,47832447049754),(120,14362312793),(121,119857371873310),(125,1585380325042389079),(127,247604632505755320172889235479),(129,166037731794975),(154,4612167953620597448730),(174,1585335794821455960),(185,986406528108871734),(189,1585333595798208599),(201,1490998),(213,43433863667734),(218,100061665755190),(233,1040455773166624883),(235,1277980),(249,1035911480870297624),(253,14362214489),(269,15705333875),(293,15772278943),(328,13892845727),(344,15705358563),(379,13825720350),(428,3514655),(443,3547439),(444,13825916982),(464,14362091609),(474,127008023109791),(482,3449191),(495,3449203),(519,963870386016215063),(541,206),(646,1687672),(669,15503909071),(691,3449143),(692,14631010397),(697,3481903),(702,3449175),(703,113810125045910),(708,3416445),(724,14362542169),(733,981870487116439579),(768,120960977551519),(778,124807925784691),(784,1040449725517127830),(832,1753174),(845,14630527069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x10dc223827d00a9 0x7e00f80fa8093 0x1ac01086150405 0x1400e801b0012) (w 0x15c00a4009801e 0x26004843a8037 0x11bc181827d01b9 0x3a423c847708fa)) (q (w 0x1a0402e81d70092 0x13c002803103a6 0x2410d800f002a 0x27c00a401d8036) (w 0x1062010c0b706b2 0x10cc223813500ba 0x74010843f086e 0x5402780090036))) (q (q (w 0xdc03e80108013 0x2400780050066 0x1ea002c02d001a 0x32c05c8573004e) (w 0x3fa004c045000a 0x1cc02680cf0152 0x3e05c8573008e 0x2dc1ac809f0011)) (q (w 0x12004c00500e2 0x12c0294011802e 0xddc0818052802b 0x1e40278005014a) (w 0x6e17b80b706b2 0x85418c813d00e5 0x1a040088621054a 0xddc1ef8023006a)))) (q (q (q (w 0x1405280ad009a 0x6a008c0090036 0x38c21c401d8016 0x10d400e8437088a) (w 0x24223801b0a76 0x2600681930022 0x1374266815d0a11 0xddc01380728023)) (q (w 0x86c00b801b814a 0x10ec0068005002a 0x5402d8008802b 0xa440478040802b) (w 0x10ec00a800d0afe 0x26004805b0012 0x7ca00ac0590071 0x9dc00a40178052))) (q (q (w 0x5e00b804c802b 0x10a00ec09b00c5 0xa40d540218012 0x14004800100d2) (w 0x8c02f81aa8047 0x1032011c00d000a 0x341bc80230156 0x14ec207402385ee)) (q (w 0x9e011800d009a 0x1fc21a80150831 0x10e4079803b01b6 0x9c2038445088e) (w 0x2401182c9000e 0x1a0402f8096802b 0x11bc20d817300b2 0x11c423e81b501b6))))) (q (q (q (q (w 0x241648007002a 0x131200ac023001a 0x13dc00384d5013a 0x5400b8004800f) (w 0x10d403a8000802f 0x740aa8567078a 0x101c21e8445015a 0x540048005002e)) (q (w 0x19c0b9802a802b 0x27413b841b08de 0x15f4130807f01b6 0x11ec23e8471015a) (w 0x2400a842f0816 0x5e1258015801a 0x104426e815500e9 0x5e00b843a8047))) (q (q (w 0x104426a801d09b9 0x540368002803b 0x2410980008007 0x541da843a804f) (w 0x1c01380228053 0xac421d80010032 0xf142b380090052 0x1e0028017015a)) (q (w 0x104401781550025 0xedc01e850d003e 0xec208401380a2 0x2c2b4801102f6) (w 0xedc004806d0026 0x16a4340801500a2 0x7a4001400b800e 0x1fc13b85690c02)))) (q (q (q (w 0x1a042d4800b003a 0x540368005000e 0x31a001c00d0326 0x9541078303004a) (w 0x30403f81fb01e2 0x8405985890d02 0xcb406c40078012 0x11c426f84dd001e)) (q (w 0x84c21c84d1089e 0x142b4800d0002 0x2401f80210182 0x11c42dd80768003) (w 0x1a0400380b70872 0xfc2b4800d0002 0x400d80048003 0xe8403f4001801a))) (q (w 0x1ba003c69b004e 0xd640658079009e 0x1c21c80b7008e 0x601f8001000a) (w 0x10ec000808f0521 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3884,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z752,Z2343,(R Z4056 u112 112),Z752⟩,⟨Z1156,Z2753,(R (R Z4163 u120 120) u124 124),Z1156⟩,⟨(R (R Z1497 u95 95) u125 125),Z3575,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2102,(R Z3952 u112 112),(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z909 82),(R u63 Z2402 63),(R Z4105 u112 112),(R u82 Z909 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2961 u123 123) u125 125),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 Z1566 63),Z3686,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z2195 u59 59),(R Z3977 u120 120),(R (R Z562 u67 67) u73 73)⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2577 82) 98),Z4125,(R u82 Z997 82)⟩,⟨(R Z1364 u59 59),(R (R Z3200 u61 61) u64 64),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3774,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u69 Z652 69),Z2242,Z4027,(R u69 Z652 69)⟩,⟨Z1064,Z2647,Z4142,Z1064⟩,⟨(R u96 Z1432 96),Z3462,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z1866,Z3841,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u40 Z2019 40),Z3922,(R u69 (R u65 Z231 65) 69)⟩,⟨(R (R Z775 u95 95) u111 111),Z2362,Z4060,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2768,(R (R Z4167 u124 124) u126 126),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1507,Z3591,Z1507,Z1507⟩⟩,⟨⟨Z518,(R u34 Z2125 34),Z3958,Z518⟩,⟨Z922,Z2511,(R Z4110 u120 120),Z922⟩,⟨(R u18 Z1306 18),Z2969,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u63 Z1572 63),Z3719,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z2217 u111 111) u123 123),Z3985,(R Z615 u68 68)⟩,⟨(R Z1021 u68 68),Z2594,(R Z4129 u120 120),(R Z1021 u68 68)⟩,⟨Z1381,Z3317,Z1381,Z1381⟩,⟨Z1746,Z3792,Z1746,Z1746⟩⟩,⟨⟨(R u69 Z659 69),(R Z2299 u61 61),Z4034,(R u69 Z659 69)⟩,⟨(R u82 Z1103 82),(R (R Z2699 u120 120) u124 124),(R Z4149 u124 124),(R u82 Z1103 82)⟩,⟨Z1453,Z3467,Z1453,Z1453⟩,⟨(R u69 Z1893 69),Z3860,(R u69 Z1893 69),(R u69 Z1893 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u40 (R u8 Z2027 8) 40),(R Z3931 u112 112),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u96 Z815 96),(R u63 Z2388 63),(R Z4064 u126 126),(R u96 Z815 96)⟩,⟨(R (R Z1231 u72 72) u120 120),Z2922,(R (R Z1231 u72 72) u120 120),(R (R Z1231 u72 72) u120 120)⟩,⟨Z1519,Z3613,Z1519,Z1519⟩⟩,⟨⟨Z524,(R u98 Z2152 98),Z3965,Z524⟩,⟨Z948,(R (R Z2537 u81 81) u97 97),Z4114,Z948⟩,⟨(R u82 Z1323 82),(R (R Z3017 u124 124) u126 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3735,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩,⟨⟨Z621,Z2223,Z4002,Z621⟩,⟨Z1032,(R (R Z2619 u55 55) u59 59),(R Z4133 u112 112),Z1032⟩,⟨(R (R Z1393 u95 95) u123 123),Z3327,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1780,Z3806,Z1780,Z1780⟩⟩,⟨⟨Z718,(R (R Z2325 u111 111) u125 125),(R Z4041 u112 112),Z718⟩,⟨(R u82 Z1115 82),(R (R Z2721 u55 55) u61 61),(R Z4154 u120 120),(R u82 Z1115 82)⟩,⟨(R Z1470 u61 61),Z3539,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u98 Z1936 98),Z3873,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u69 Z342 69),Z2076,Z3940,(R u69 Z342 69)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u63 Z2396 63),(R Z4095 u120 120),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1262,(R (R Z2938 u59 59) u61 61),Z1262,Z1262⟩,⟨(R u96 Z1529 96),Z3639,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z545,(R u98 Z2161 98),(R Z3972 u112 112),Z545⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 (R u18 Z2551 18) 34),Z4121,(R (R Z964 u67 67) u81 81)⟩,⟨Z1342,(R (R Z3094 u59 59) u64 64),Z1342,Z1342⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3759,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩,⟨⟨Z630,Z2233,Z4017,Z630⟩,⟨Z1053,(R (R Z2642 u119 119) u123 123),(R (R Z4137 u112 112) u120 120),Z1053⟩,⟨Z1414,Z3337,Z1414,Z1414⟩,⟨(R u98 Z1827 98),Z3830,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z2332,(R Z4046 u120 120),(R (R Z748 u7 7) u16 16)⟩,⟨(R (R Z1151 u24 24) u55 55),(R (R Z2747 u119 119) u125 125),(R Z4158 u120 120),(R (R Z1151 u24 24) u55 55)⟩,⟨Z1479,Z3553,Z1479,Z1479⟩,⟨(R (R Z1984 u7 7) u55 55),Z3880,(R (R Z1984 u7 7) u55 55),(R (R Z1984 u7 7) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z2010 u111 111) u119 119),Z3885,(R u1 Z104 1)⟩,⟨Z755,Z2345,Z4057,Z755⟩,⟨Z1161,Z2755,(R (R Z4164 u120 120) u126 126),Z1161⟩,⟨(R (R Z1499 u95 95) u125 125),Z3577,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z512,(R (R Z2112 u73 73) u97 97),Z3954,Z512⟩,⟨(R u82 Z912 82),(R (R Z2458 u16 16) u64 64),Z4107,(R u82 Z912 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2964 u123 123) u125 125),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 Z1568 63),Z3706,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z2196 u59 59),Z3978,(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2583 82) 98),Z4126,(R u82 Z998 82)⟩,⟨(R Z1366 u59 59),(R (R Z3201 u61 61) u64 64),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3784,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩,⟨⟨(R u69 Z653 69),Z2253,(R Z4030 u120 120),(R u69 Z653 69)⟩,⟨(R u69 Z1065 69),Z2652,Z4144,(R u69 Z1065 69)⟩,⟨(R u96 Z1437 96),Z3463,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R Z1874 u5 5),Z3848,(R Z1874 u5 5),(R Z1874 u5 5)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u40 (R u8 Z2020 8) 40),Z3923,(R u69 (R u65 Z232 65) 69)⟩,⟨(R (R Z776 u95 95) u111 111),Z2364,(R Z4061 u120 120),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2805 u120 120) u126 126),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1508,Z3594,Z1508,Z1508⟩⟩,⟨⟨Z519,(R u34 Z2131 34),(R Z3960 u126 126),Z519⟩,⟨Z924,Z2512,Z4111,Z924⟩,⟨(R u82 Z1316 82),Z2977,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u63 Z1573 63),Z3721,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z2219 u111 111) u123 123),Z3993,(R Z616 u68 68)⟩,⟨Z1023,Z2597,Z4130,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),Z3318,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1763,Z3801,Z1763,Z1763⟩⟩,⟨⟨Z660,(R Z2300 u61 61),Z4038,Z660⟩,⟨(R u82 Z1107 82),Z2700,(R Z4150 u124 124),(R u82 Z1107 82)⟩,⟨Z1455,Z3488,Z1455,Z1455⟩,⟨(R u69 Z1894 69),Z3861,(R u69 Z1894 69),(R u69 Z1894 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u40 (R u8 Z2031 8) 40),Z3934,(R u69 (R u65 Z239 65) 69)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u63 Z2390 63),Z4083,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1235,(R (R Z2933 u59 59) u61 61),Z1235,Z1235⟩,⟨Z1520,Z3620,Z1520,Z1520⟩⟩,⟨⟨Z529,(R u98 Z2154 98),Z3969,Z529⟩,⟨Z950,(R (R Z2538 u81 81) u97 97),(R Z4115 u112 112),Z950⟩,⟨(R u82 Z1329 82),Z3091,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3739,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩,⟨⟨Z622,Z2224,Z4007,Z622⟩,⟨Z1038,(R (R Z2620 u55 55) u59 59),(R Z4134 u112 112),Z1038⟩,⟨Z1394,Z3328,Z1394,Z1394⟩,⟨Z1789,Z3809,Z1789,Z1789⟩⟩,⟨⟨Z721,(R (R Z2326 u111 111) u125 125),Z4043,Z721⟩,⟨(R u82 Z1120 82),(R (R Z2722 u55 55) u61 61),Z4155,(R u82 Z1120 82)⟩,⟨(R Z1471 u61 61),Z3540,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u98 Z1937 98),Z3874,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨Z346,Z2086,Z3944,Z346⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 Z2398 63),(R Z4099 u124 124),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,Z2958,Z1265,Z1265⟩,⟨Z1534,Z3641,Z1534,Z1534⟩⟩,⟨⟨Z548,Z2170,Z3974,Z548⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 (R u18 Z2557 18) 34),(R Z4122 u124 124),(R (R Z966 u67 67) u81 81)⟩,⟨Z1349,(R (R Z3096 u59 59) u64 64),Z1349,Z1349⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3760,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z634,Z2235,Z4018,Z634⟩,⟨(R u69 Z1057 69),(R Z2644 u123 123),(R Z4138 u112 112),(R u69 Z1057 69)⟩,⟨(R u96 Z1421 96),Z3339,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u98 Z1828 98),Z3833,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z2333,(R Z4048 u124 124),(R (R Z749 u7 7) u16 16)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R (R Z2748 u119 119) u125 125),Z4159,(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨Z1481,Z3560,Z1481,Z1481⟩,⟨Z1997,Z3881,Z1997,Z1997⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u40 Z2013 40),Z3886,(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z773 u95 95) u111 111),Z2348,Z4058,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2762,(R Z4165 u124 124),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1500,Z3579,Z1500,Z1500⟩⟩,⟨⟨Z513,(R (R Z2114 u73 73) u97 97),Z3955,Z513⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2488,Z4108,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2965,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u63 Z1569 63),Z3716,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z565,Z2205,(R Z3979 u124 124),Z565⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2586 82) 98),Z4127,(R u82 Z1000 82)⟩,⟨(R Z1367 u59 59),(R u63 Z3246 63),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u98 Z1736 98),Z3787,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z654,Z2276,(R Z4032 u124 124),Z654⟩,⟨(R u69 Z1069 69),Z2665,(R Z4146 u120 120),(R u69 Z1069 69)⟩,⟨Z1447,Z3464,Z1447,Z1447⟩,⟨(R u69 Z1882 69),Z3858,(R u69 Z1882 69),(R u69 Z1882 69)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u40 (R u8 Z2021 8) 40),Z3928,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u96 Z806 96),(R (R Z2381 u112 112) u126 126),Z4062,(R u96 Z806 96)⟩,⟨(R u96 Z1210 96),(R (R (R Z2881 u24 24) u55 55) u64 64),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1509,Z3595,Z1509,Z1509⟩⟩,⟨⟨Z521,(R u98 Z2148 98),Z3963,Z521⟩,⟨Z934,Z2513,(R Z4112 u124 124),Z934⟩,⟨(R u82 Z1319 82),Z2978,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3722,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z2221 u111 111) u123 123),Z3997,(R Z617 u68 68)⟩,⟨Z1025,(R (R Z2615 u55 55) u59 59),(R Z4131 u124 124),Z1025⟩,⟨(R (R Z1390 u95 95) u123 123),Z3319,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1768 u36 36),Z3803,(R Z1768 u36 36),(R Z1768 u36 36)⟩⟩,⟨⟨(R u69 Z664 69),Z2307,Z4039,(R u69 Z664 69)⟩,⟨(R u82 Z1109 82),Z2707,(R Z4152 u126 126),(R u82 Z1109 82)⟩,⟨Z1464,Z3495,Z1464,Z1464⟩,⟨(R u69 Z1898 69),Z3866,(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),Z2064,(R Z3936 u120 120),(R u69 Z340 69)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u63 Z2392 63),(R Z4085 u112 112),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1248,(R (R Z2934 u59 59) u61 61),Z1248,Z1248⟩,⟨(R u96 Z1527 96),Z3632,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z531,(R u98 Z2157 98),Z3970,Z531⟩,⟨Z952,(R (R Z2539 u81 81) u97 97),Z4117,Z952⟩,⟨(R u82 Z1332 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3756,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩,⟨⟨Z624,Z2229,(R Z4013 u124 124),Z624⟩,⟨Z1051,Z2636,(R Z4135 u112 112),Z1051⟩,⟨Z1404,Z3333,Z1404,Z1404⟩,⟨(R (R Z1794 u67 67) u97 97),Z3826,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z724,(R (R Z2328 u111 111) u125 125),Z4044,Z724⟩,⟨Z1129,(R (R Z2724 u55 55) u61 61),(R Z4156 u124 124),Z1129⟩,⟨(R Z1473 u61 61),Z3542,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u98 Z1948 98),Z3875,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z2093,Z3949,(R u1 Z417 1)⟩,⟨(R u82 Z906 82),(R u63 Z2399 63),Z4103,(R u82 Z906 82)⟩,⟨Z1268,(R (R Z2959 u123 123) u125 125),Z1268,Z1268⟩,⟨(R u96 Z1538 96),Z3644,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z557,(R Z2191 u59 59),Z3975,Z557⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 (R u18 Z2560 18) 34),(R Z4123 u126 126),(R (R Z967 u67 67) u81 81)⟩,⟨Z1355,(R (R Z3198 u61 61) u64 64),Z1355,Z1355⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3763,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u69 Z646 69),Z2236,Z4022,(R u69 Z646 69)⟩,⟨Z1058,(R (R Z2645 u119 119) u123 123),(R (R Z4139 u112 112) u124 124),Z1058⟩,⟨(R u96 Z1425 96),Z3341,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u98 Z1839 98),Z3835,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z750 u7 7),Z2339,(R Z4049 u126 126),(R Z750 u7 7)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R (R Z2750 u119 119) u125 125),(R Z4160 u124 124),(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3572,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R (R Z2005 u104 104) u111 111) u119 119),Z3882,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u40 Z2014 40),Z3919,(R u69 (R u65 Z226 65) 69)⟩,⟨(R (R Z774 u95 95) u111 111),Z2349,Z4059,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2767,(R Z4166 u126 126),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1506,Z3589,Z1506,Z1506⟩⟩,⟨⟨Z517,(R (R Z2115 u73 73) u97 97),(R Z3957 u120 120),Z517⟩,⟨Z917,Z2499,Z4109,Z917⟩,⟨(R u18 Z1297 18),Z2966,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u63 Z1571 63),Z3718,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R Z612 u68 68),Z2211,(R Z3980 u126 126),(R Z612 u68 68)⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2587 82) 98),Z4128,(R u82 Z1009 82)⟩,⟨Z1369,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1369,Z1369⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3789,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u69 Z658 69),(R Z2297 u61 61),(R Z4033 u126 126),(R u69 Z658 69)⟩,⟨Z1076,(R (R Z2694 u120 120) u124 124),Z4148,Z1076⟩,⟨Z1452,Z3465,Z1452,Z1452⟩,⟨Z1892,Z3859,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u40 Z2025 40),Z3929,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u96 Z809 96),(R u63 Z2385 63),(R Z4063 u124 124),(R u96 Z809 96)⟩,⟨(R u96 Z1213 96),Z2912,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1510,Z3596,Z1510,Z1510⟩⟩,⟨⟨Z522,(R u98 Z2151 98),Z3964,Z522⟩,⟨Z935,Z2525,(R Z4113 u126 126),Z935⟩,⟨(R u82 Z1322 82),Z2989,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z3733,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩,⟨⟨Z618,(R (R Z2222 u111 111) u123 123),(R Z3999 u112 112),Z618⟩,⟨Z1027,(R (R Z2616 u55 55) u59 59),(R Z4132 u126 126),Z1027⟩,⟨(R (R Z1392 u95 95) u123 123),Z3325,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1777,Z3805,Z1777,Z1777⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (R Z2323 u111 111) u125 125),Z4040,(R (R Z695 u6 6) u16 16)⟩,⟨(R u82 Z1113 82),Z2710,Z4153,(R u82 Z1113 82)⟩,⟨(R Z1469 u61 61),Z3496,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u40 (R u34 Z1906 34) 40),Z3868,(R u40 (R u34 Z1906 34) 40),(R u40 (R u34 Z1906 34) 40)⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z2074,(R Z3938 u124 124),(R u69 Z341 69)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u63 Z2394 63),Z4088,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1256,(R (R Z2935 u59 59) u61 61),Z1256,Z1256⟩,⟨(R u96 Z1528 96),Z3633,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z544,(R u98 Z2160 98),Z3971,Z544⟩,⟨Z961,Z2541,(R Z4120 u120 120),Z961⟩,⟨Z1341,(R (R Z3093 u59 59) u64 64),Z1341,Z1341⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3758,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩,⟨⟨Z628,Z2230,(R Z4015 u126 126),Z628⟩,⟨(R u69 Z1052 69),(R (R Z2641 u119 119) u123 123),(R Z4136 u112 112),(R u69 Z1052 69)⟩,⟨Z1410,Z3335,Z1410,Z1410⟩,⟨(R (R Z1795 u67 67) u97 97),Z3829,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨(R Z747 u16 16),Z2329,Z4045,(R Z747 u16 16)⟩,⟨(R (R Z1150 u7 7) u24 24),(R (R Z2726 u55 55) u61 61),(R Z4157 u126 126),(R (R Z1150 u7 7) u24 24)⟩,⟨Z1478,Z3543,Z1478,Z1478⟩,⟨Z1958,Z3876,Z1958,Z1958⟩⟩⟩,⟨⟨⟨Z497,Z2096,Z3951,Z497⟩,⟨(R u82 Z907 82),(R u63 Z2401 63),Z4104,(R u82 Z907 82)⟩,⟨Z1274,(R (R Z2960 u123 123) u125 125),Z1274,Z1274⟩,⟨(R u96 Z1540 96),Z3670,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z2193 u59 59),Z3976,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 (R u18 Z2561 18) 34),(R Z4124 u112 112),(R (R Z969 u67 67) u81 81)⟩,⟨(R Z1363 u59 59),(R (R Z3199 u61 61) u64 64),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3773,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z647,Z2239,(R Z4025 u112 112),Z647⟩,⟨(R u69 Z1063 69),(R (R Z2646 u119 119) u123 123),(R (R Z4140 u112 112) u126 126),(R u69 Z1063 69)⟩,⟨(R u96 Z1426 96),Z3456,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z1852,Z3837,Z1852,Z1852⟩⟩,⟨⟨Z751,Z2341,Z4053,Z751⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z2752 u119 119) u125 125),(R Z4162 u120 120),(R (R Z1155 u7 7) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3574,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R (R Z2008 u104 104) u111 111) u119 119),Z3883,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
