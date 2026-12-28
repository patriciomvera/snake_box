import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885426211) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 319523) (lf 35737886392352) (lf 57181517430822)) (node (node (lf 112711552966797) (lf 131956025983066) (lf 112711552966797) (lf 112711552966797)) (lf 7315234859) (lf 119860459298954) (lf 132506990739664)) (node (lf 117108525703317) (lf 133603213631667) (lf 133605361344659) (lf 3260675)) (node (lf 50031738707979) (lf 101717107875993) (lf 1117012018962530456) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 1876141) (lf 1745097) (lf 66528037642281)) (node (node (lf 9664848006) (lf 136355683172466) (lf 9664848006) (lf 9664848006)) (lf 3288686631) (lf 14832738445) (lf 133605898215603)) (node (lf 47830836371463) (lf 12416622771) (lf 14295916693) (lf 3309861)) (node (lf 3394471143134332092428) (lf 33539064422427) (lf 120960977551514) (lf 10200793112))) (node (node (node (lf 110511187435657) (lf 119859250413626) (lf 110511187435657) (lf 110511187435657)) (lf 819747502366670982) (lf 127007083520135) (lf 9150634525732254580904)) (node (lf 114910844559497) (lf 62126769446957) (lf 925777) (lf 136905641074869)) (node (lf 31338296188951) (lf 30790016974886) (lf 119311441748167) (lf 3178821)) (node (lf 8117414155484147122316) (lf 4362575931) (lf 121510666272924) (lf 10469269532))) (node (node (node (lf 10403045515) (lf 14362001475) (lf 10403045515) (lf 10403045515)) (lf 15637815465) (lf 13490512009) (lf 13429734148748914294828)) (node (lf 10403094675) (lf 1466419) (lf 63228026200147) (lf 136905574121656)) (node (lf 7969822190145161576596) (lf 35737953558553) (lf 66526426882121) (lf 3318163)) (node (lf 35736342749201) (lf 106115557138589) (lf 1876069) (lf 12214255646)))) (node (node (node (node (lf 1204363) (lf 14362632278) (lf 1204363) (lf 1204363)) (lf 1368227) (lf 12953526433) (lf 128108608413863)) (node (node (lf 1140973575) (lf 15436914790) (lf 1140973575) (lf 1140973575)) (lf 7315365933) (lf 7315497035) (lf 132506722107568)) (node (lf 954862087519248530) (lf 8929061901273753084066) (lf 1089990970819895442) (lf 3350935)) (node (lf 120407060603027) (lf 136902151184565) (lf 51133398278171) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 3691323431) (lf 1876181) (lf 136905372803303)) (node (lf 44533509529617) (lf 3221569574) (lf 5436432399) (lf 133605831098546)) (node (lf 84023517438318590189256710) (lf 12685090997) (lf 16443482325) (lf 3309867)) (node (lf 103914386186381) (lf 32989308600346) (lf 6241869901) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 131953878499386) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384489) (lf 126457260597382) (lf 15906463915)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 7583965257) (lf 2039929)) (node (lf 101715094462613) (lf 12416639155) (lf 118761685926086) (lf 3342661)) (node (lf 18144022421519) (lf 4094124077) (lf 6241787937) (lf 105563585773596))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 15638143177) (lf 132507057627309)) (node (lf 12013723795) (lf 32439284424723) (lf 63228026183699) (lf 7852630109)) (node (lf 1269787) (lf 35737953542169) (lf 8120901705) (lf 3178857)) (node (lf 2214830097) (lf 1581243) (lf 958565) (lf 14362001438)))) (node (node (node (node (lf 1105927) (lf 1335397) (lf 1105927) (lf 1105927)) (lf 10773348927599370633250) (lf 581699) (lf 127008761233574)) (node (node (lf 2080497675) (lf 16242221170) (lf 2080497675) (lf 2080497675)) (lf 15906218155) (lf 14027432139) (lf 64329148424243)) (node (lf 17044108140551) (lf 1482805) (lf 6241820755) (lf 3211543)) (node (lf 120409073868947) (lf 136902151184537) (lf 50583642390554) (lf 119856431841296))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6912663591) (lf 6912811079) (lf 136904835915945)) (node (lf 97316511015053) (lf 1450033) (lf 5369315342) (lf 66528306159669)) (node (lf 100615582834823) (lf 16443220149) (lf 1761367) (lf 3309875)) (node (lf 103914386137229) (lf 12550824107) (lf 6241820701) (lf 119856968712216))) (node (node (node (lf 5033287691) (lf 117660629778496) (lf 5033287691) (lf 5033287691)) (lf 7046832169) (lf 7047028807) (lf 129757540335786)) (node (lf 1204243) (lf 132504104607913) (lf 132505178546321) (lf 66527500640313)) (node (lf 119307280507017) (lf 100617327796375) (lf 118761685827734) (lf 3195211)) (node (lf 17594266599438) (lf 4362575917) (lf 6174736416) (lf 10469810204))) (node (node (node (lf 9887797121270329483274) (lf 15369683030) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102815948431499) (lf 1663051) (lf 62129722695729)) (node (lf 14161436819) (lf 92484965266054652776169490) (lf 120410953392339) (lf 7785513052)) (node (lf 50029859676187) (lf 66524816023577) (lf 136903762043093) (lf 3244397)) (node (lf 4362346513) (lf 1581121) (lf 2007269) (lf 15435874334)))) (node (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 1417385) (lf 630857) (lf 62129454243881)) (node (node (lf 2080497671) (lf 133056342933606) (lf 2080497671) (lf 2080497671)) (lf 12684992653) (lf 14832771277) (lf 63779392602162)) (node (lf 30238650327059) (lf 4094107701) (lf 7852499029) (lf 3178789)) (node (lf 981886983818403978) (lf 9150418326558640242840) (lf 120410684874907) (lf 131951059927056))) (node (node (node (lf 110510650499207) (lf 136351656640566) (lf 110510650499207) (lf 110510650499207)) (lf 100616656707719) (lf 6912794631) (lf 132506789159081)) (node (lf 97316510998665) (lf 7583703081) (lf 663629) (lf 112434528969722038816768052)) (node (lf 118209782145159) (lf 31339772796967) (lf 48384350765126) (lf 3277113)) (node (lf 6936696433977169445004) (lf 1548349) (lf 121510733455517) (lf 131951596797976))) (node (node (node (lf 9597722763) (lf 126456722931776) (lf 9597722763) (lf 9597722763)) (lf 11342766217) (lf 5973286921) (lf 1941613)) (node (lf 3422773267) (lf 1080969475564863656) (lf 131955422724240) (lf 66527433523256)) (node (lf 119309428007061) (lf 35737953558581) (lf 66526426882133) (lf 3162451)) (node (lf 35736342749213) (lf 106115557187757) (lf 13060754226330580041762) (lf 133051376877596))) (node (node (node (lf 112710479093899) (lf 136353804124246) (lf 112710479093899) (lf 112710479093899)) (lf 837764100167843978) (lf 14698520779) (lf 62129655578672)) (node (lf 10182981059645284720658) (lf 133602945179827) (lf 120410819158163) (lf 3162371)) (node (lf 32437673615371) (lf 101717107974297) (lf 136903762043033) (lf 3252619)) (node (lf 106113677893777) (lf 35737953509409) (lf 57731273252903) (lf 12214255651))))) (node (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (lf 352291) (lf 12953559225) (lf 56631426072614)) (node (node (lf 918828891648401546) (lf 133055537627226) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094042157) (lf 1679437) (lf 132506990739632)) (node (lf 117110136316053) (lf 133602945163411) (lf 1089990970954121427) (lf 3285391)) (node (lf 85231410240267290920763402) (lf 136901614297257) (lf 1117012018962432152) (lf 9663922192))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 1876149) (lf 1876169) (lf 108807456308923179341512744)) (node (lf 9597698182) (lf 3288686607) (lf 15906480269) (lf 134156727894226)) (node (lf 47832447049751) (lf 12685058227) (lf 14832836821) (lf 3326245)) (node (lf 86322065875085) (lf 32439015923739) (lf 120410617757850) (lf 10200834072))) (node (node (node (lf 110512261177481) (lf 12483076154) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981128999074) (lf 127008023044231) (lf 9150666052578913616040)) (node (lf 114910844690577) (lf 35737416572945) (lf 663569) (lf 1117027414004498644)) (node (lf 48930482233367) (lf 30790016974870) (lf 119311441748119) (lf 3195205)) (node (lf 8117414157133615890572) (lf 33539064504349) (lf 121510263619740) (lf 10940022812))) (node (node (node (lf 11476787339) (lf 14630469699) (lf 11476787339) (lf 11476787339)) (lf 15637881001) (lf 14564335817) (lf 16175177933)) (node (lf 12013707411) (lf 32439284441139) (lf 63228026216531) (lf 136905573990584)) (node (lf 7969822186296669536392) (lf 66524816023607) (lf 66526426882073) (lf 3162467)) (node (lf 2214846481) (lf 106115557073053) (lf 827491) (lf 12482723870)))) (node (node (node (node (lf 1335435) (lf 14630469667) (lf 1335435) (lf 1335435)) (lf 1400995) (lf 12953460897) (lf 127558852821190)) (node (node (lf 2080514063) (lf 16107044965) (lf 2080514063) (lf 2080514063)) (lf 11879686315) (lf 6241787981) (lf 1990771)) (node (lf 1237015) (lf 8929043885775664726162) (lf 1089990970954113170) (lf 3326217)) (node (lf 102814874558603) (lf 136901614280857) (lf 51133398212635) (lf 102264245534736))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 6912548903) (lf 125358554317000) (lf 132506789404873)) (node (lf 2951695242168969052172) (lf 3221569550) (lf 5436399631) (lf 2007157)) (node (lf 84023517546404981246148614) (lf 12416622741) (lf 14832803989) (lf 3244337)) (node (lf 121506572230797) (lf 32438948806682) (lf 761947) (lf 105563317338136))) (node (node (node (lf 1138699) (lf 133053390143546) (lf 1138699) (lf 1138699)) (lf 3288670247) (lf 1646665) (lf 15235375275)) (node (lf 7674638256168252850316) (lf 132504104607917) (lf 5436416017) (lf 66528306077785)) (node (lf 119307280507029) (lf 101717107957911) (lf 972895731106496662) (lf 3211591)) (node (lf 17044242358287) (lf 4094124061) (lf 5973352481) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 3959791659) (lf 14564270217) (lf 1080994217999302828)) (node (lf 14161207443) (lf 63225878470707) (lf 102157552558725185994768402) (lf 7852630077)) (node (lf 17044376608787) (lf 66524816023605) (lf 5973286937) (lf 3211625)) (node (lf 4362346525) (lf 1581239) (lf 1876195) (lf 14630469662)))) (node (node (node (node (lf 4764803079) (lf 1876131) (lf 4764803079) (lf 4764803079)) (lf 1384611) (lf 614467) (lf 1908841)) (node (node (lf 2080497675) (lf 16643981413) (lf 2080497675) (lf 2080497675)) (lf 12685025453) (lf 14832738507) (lf 63228563054643)) (node (lf 30238650343447) (lf 3825639475) (lf 7852433491) (lf 3277079)) (node (lf 120409073868939) (lf 136901614182553) (lf 50033282596890) (lf 9664503824))) (node (node (node (lf 13745036271623) (lf 126456051843126) (lf 13745036271623) (lf 13745036271623)) (lf 6912532487) (lf 56630687899719) (lf 128108608430249)) (node (lf 114908697059469) (lf 4362477613) (lf 5369282574) (lf 7852679221)) (node (lf 118207768879239) (lf 16443154581) (lf 48934106587207) (lf 3326259)) (node (lf 121506572181645) (lf 12550824091) (lf 761933) (lf 10201374744))) (node (node (node (lf 2885902347) (lf 119859653066816) (lf 2885902347) (lf 2885902347)) (lf 7046897705) (lf 5973352521) (lf 15839346858)) (node (lf 1812127763) (lf 132503030800529) (lf 131955422757064) (lf 66528238960728)) (node (lf 119309428007063) (lf 12282290327) (lf 118211594469526) (lf 3244363)) (node (lf 17044175241230) (lf 4362575901) (lf 6174670880) (lf 15369207836))) (node (node (node (lf 86321394720907) (lf 126458199326806) (lf 86321394720907) (lf 86321394720907)) (lf 12550774955) (lf 6107537483) (lf 62129722499121)) (node (lf 7748434236364146507923) (lf 92487031301390908245950482) (lf 133605092925651) (lf 7785513020)) (node (lf 50031738724379) (lf 94298575369917379513745432) (lf 119311441764505) (lf 3309933)) (node (lf 87045020344130017658339344) (lf 35738222010417) (lf 1892455) (lf 16107044894)))) (node (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 1482921) (lf 696397) (lf 66527500755017)) (node (node (lf 122887) (lf 136354877866086) (lf 122887) (lf 122887)) (lf 15906349229) (lf 15906513101) (lf 63228495937586)) (node (lf 47830836371475) (lf 7852204085) (lf 14564368595) (lf 3195173)) (node (lf 981886983751221386) (lf 1531963) (lf 120960977617098) (lf 133050571571216))) (node (node (node (lf 92919001325703) (lf 105565599039546) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 98531217821732469624815622) (lf 136904835670185)) (node (lf 114908697043081) (lf 4362477585) (lf 7583965261) (lf 136905641320661)) (node (lf 819738705199775878) (lf 31339772796951) (lf 48384350765078) (lf 3326265)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 121510733389981) (lf 133051108442136))) (node (node (node (lf 10403029131) (lf 131954281152576) (lf 10403029131) (lf 10403029131)) (lf 15637749927) (lf 14027399367) (lf 7584194637)) (node (lf 5570256915) (lf 1080961228892078224) (lf 1728595) (lf 136905641238745)) (node (lf 119309428007049) (lf 31339772813337) (lf 5973401673) (lf 3293523)) (node (lf 2214846493) (lf 106115557187741) (lf 13060808269526108487714) (lf 136349911810076))) (node (node (node (lf 112711552835723) (lf 14630559834) (lf 112711552835723) (lf 112711552835723)) (lf 1417261) (lf 120410282221707) (lf 62129655382064)) (node (lf 86321931657363) (lf 102816485367955) (lf 133605361377491) (lf 3187075)) (node (lf 50029859659787) (lf 136901614297269) (lf 136903762026649) (lf 3187075)) (node (lf 106113677861009) (lf 35738154893360) (lf 56631493189671) (lf 12215148598))))) (node (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 417827) (lf 12953559217) (lf 128108608643271)) (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 3288702989) (lf 5436448843) (lf 1085497268139327664)) (node (lf 117110136348821) (lf 133603213598867) (lf 981902380739747986) (lf 3293443)) (node (lf 85232590957988797898440714) (lf 136901614297241) (lf 1117012018828214424) (lf 9663963152))) (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 1026919682631073954) (lf 1745101) (lf 108807751456828358694338600)) (node (lf 1187857) (lf 3288653839) (lf 8707854109071898132620) (lf 134156727894194)) (node (lf 47832446984199) (lf 12148170901) (lf 16443449557) (lf 3211559)) (node (lf 103914386186389) (lf 32989308665898) (lf 1810525) (lf 10939990040))) (node (node (node (lf 110512261243017) (lf 15369453626) (lf 110512261243017) (lf 110512261243017)) (lf 1035920284480454790) (lf 126458200129735) (lf 15906660555)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 7583965201) (lf 1103514964915290292)) (node (lf 48932092846103) (lf 30790016876566) (lf 119311441649815) (lf 3260741)) (node (lf 18144022454295) (lf 4094124085) (lf 6241853521) (lf 100066027552796))) (node (node (node (lf 13624270987) (lf 1876035) (lf 13624270987) (lf 13624270987)) (lf 15637749897) (lf 15638077641) (lf 16175177901)) (node (lf 14161191059) (lf 63225610018867) (lf 50033618214931) (lf 1121530463204868280)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 8120901717) (lf 3309923)) (node (lf 4362346527) (lf 864795044787683500) (lf 860261) (lf 12885426206)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 106115288670369) (lf 127558852821158)) (node (node (lf 2080514063) (lf 16108003440) (lf 2080514063) (lf 2080514063)) (lf 12684992683) (lf 7315529805) (lf 64329148555347)) (node (lf 17044108140563) (lf 8929061900174174208146) (lf 1744981) (lf 3178765)) (node (lf 120407060603019) (lf 106115288604825) (lf 50583642456138) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 119858981978166) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 1630279) (lf 132506789404841)) (node (lf 2951695242168969052168) (lf 3221536782) (lf 5033746447) (lf 8121131123)) (node (lf 100615582834835) (lf 16443187381) (lf 16443416725) (lf 3162419)) (node (lf 121508719730843) (lf 12685107379) (lf 6241869853) (lf 10201096216))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 3825541159) (lf 5436416071) (lf 15839543498)) (node (lf 7674638256168252850312) (lf 132503030833297) (lf 7583965201) (lf 66528306077753)) (node (lf 101715631349911) (lf 12416639143) (lf 118761685926038) (lf 3342663)) (node (lf 17594266632214) (lf 35738221977629) (lf 6174736464) (lf 117658213859356))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3959775243) (lf 15638012041) (lf 1974385)) (node (lf 12013756563) (lf 63225610002451) (lf 102158438002440724053245970) (lf 7852499005)) (node (lf 17044376608779) (lf 35737953443865) (lf 8120901657) (lf 3309929)) (node (lf 2214797329) (lf 1532087) (lf 1908965) (lf 827422)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 680003) (lf 66528037642343)) (node (node (lf 122891) (lf 16644874360) (lf 122891) (lf 122891)) (lf 11879686285) (lf 15906480331) (lf 63779392733266)) (node (lf 47830836387863) (lf 4094074931) (lf 6241853525) (lf 3244315)) (node (lf 837755303000948874) (lf 7084382990303170461848) (lf 121510733439179) (lf 15369109520))) (node (node (node (lf 9740205152083657170950) (lf 131953610063926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540137479) (lf 6912925767) (lf 136905372803273)) (node (lf 97316511015049) (lf 7583703085) (lf 4966629390) (lf 8121131093)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 48934106488855) (lf 3178809)) (node (lf 121508719730837) (lf 12550758555) (lf 6241755165) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 12885729344) (lf 5033385995) (lf 5033385995)) (lf 11879653543) (lf 7047094345) (lf 129757540335786)) (node (lf 3422740499) (lf 132504104607889) (lf 114912656949392) (lf 66528238960696)) (node (lf 101715094446217) (lf 828762948696850582) (lf 1777753) (lf 3293515)) (node (lf 1318945) (lf 4094074909) (lf 5906235424) (lf 126454307012636))) (node (node (node (lf 95117487743115) (lf 131955757547606) (lf 95117487743115) (lf 95117487743115)) (lf 11611234443) (lf 6107521035) (lf 62129454063665)) (node (lf 1220629) (lf 92487031319405306755432466) (lf 118211795902611) (lf 7785381948)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 136903762043081) (lf 3285391)) (node (lf 88521223381137) (lf 35738222010401) (lf 57731273482311) (lf 16241279006)))) (node (node (node (node (lf 9597689991) (lf 16241279011) (lf 9597689991) (lf 9597689991)) (lf 1876137) (lf 11953940565911115726914) (lf 66527500754985)) (node (node (lf 253967) (lf 133057014022256) (lf 253967) (lf 253967)) (lf 15906218125) (lf 14027432077) (lf 134706483716307)) (node (lf 47832446984211) (lf 7852236853) (lf 14832804051) (lf 3227941)) (node (lf 1286173) (lf 33539064487979) (lf 990912328639266970) (lf 136349106503696))) (node (node (node (lf 110511187370119) (lf 12482797626) (lf 110511187370119) (lf 110511187370119)) (lf 127004935774343) (lf 127008023060679) (lf 9150666052579048063176)) (node (lf 114909770817677) (lf 7583834161) (lf 663625) (lf 136905641320629)) (node (lf 963870385950048390) (lf 31339772698647) (lf 48384350666774) (lf 3326269)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 121510666338508) (lf 136349643374616))) (node (node (node (lf 11476770955) (lf 133053792796736) (lf 11476770955) (lf 11476770955)) (lf 12416589993) (lf 14564270279) (lf 7584194605)) (node (lf 5570453523) (lf 1080969475564863632) (lf 50033618231379) (lf 136904835801273)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 8120901719) (lf 3342675)) (node (lf 35736342749209) (lf 103916399665309) (lf 16309346531) (lf 286750))) (node (node (node (lf 95118293082253) (lf 15369715802) (lf 95118293082253) (lf 95118293082253)) (lf 3288703019) (lf 13758980235) (lf 62129386946608)) (node (lf 117108257235091) (lf 133603213615283) (lf 120410953375891) (lf 3195139)) (node (lf 50031738740763) (lf 106115288719513) (lf 136903761928345) (lf 3219847)) (node (lf 105563922038928) (lf 35738154893344) (lf 57181517660230) (lf 12482723875))))) (node (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 811043) (lf 12953526449) (lf 128108608643239)) (node (node (lf 17043571204103) (lf 15435874405) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 6241755211) (lf 132506990543024)) (node (lf 954862087250813074) (lf 6863008549520194945170) (lf 1089988771796639890) (lf 3326211)) (node (lf 102814874558611) (lf 106115288703129) (lf 1794139) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 1876173) (lf 108807751488355205353373736)) (node (lf 44532435656719) (lf 2886000655) (lf 5436432455) (lf 134156727763122)) (node (lf 84022336846697872777953286) (lf 16443154611) (lf 14564368533) (lf 3162411)) (node (lf 121506572230805) (lf 32989308665882) (lf 6241869909) (lf 100065759117336))) (node (node (node (lf 900812294115631238) (lf 126456320278586) (lf 900812294115631238) (lf 900812294115631238)) (lf 1035927981061849222) (lf 117661167575174) (lf 15906660523)) (node (lf 7674566190327676371080) (lf 91882494649641645356941328) (lf 5436448785) (lf 1117027413064843444)) (node (lf 84122774184073) (lf 30239925518358) (lf 118211661586583) (lf 3293509)) (node (lf 18144022454287) (lf 33539064438813) (lf 6241853473) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 15435874371) (lf 11476885643) (lf 11476885643)) (lf 8560118009301034123400) (lf 14027399305) (lf 15906480301)) (node (lf 10403111059) (lf 63225878454323) (lf 63227757748243) (lf 136904768684216)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 5973385241) (lf 3342691)) (node (lf 2214830105) (lf 851282596235411612) (lf 893029) (lf 548894)))) (node (node (node (node (lf 89070240874630) (lf 1876003) (lf 89070240874630) (lf 89070240874630)) (lf 1859747) (lf 869298094524989600) (lf 127558852591782)) (node (node (lf 139279) (lf 16241279077) (lf 139279) (lf 139279)) (lf 11611234445) (lf 7315628109) (lf 64329148555315)) (node (lf 30238247673875) (lf 8929061901273685835922) (lf 5973385299) (lf 3277077)) (node (lf 120409073885339) (lf 136902151184553) (lf 50583642456090) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 3691307015) (lf 5839069255) (lf 136904835915977)) (node (lf 79724190736521) (lf 2818883598) (lf 5369315398) (lf 66528306159701)) (node (lf 118207768879251) (lf 12685058197) (lf 9003002018649834406036) (lf 3277107)) (node (lf 103914654638221) (lf 12685107371) (lf 761941) (lf 117657945423896))) (node (node (node (lf 2885804043) (lf 12885450816) (lf 2885804043) (lf 2885804043)) (lf 3825606697) (lf 5973286983) (lf 15839543466)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 132505178579089) (lf 66528305946681)) (node (lf 101715094462601) (lf 12282388631) (lf 972895731106496662) (lf 3162443)) (node (lf 17594266632206) (lf 4362575925) (lf 50583441113120) (lf 119857237147676))) (node (node (node (lf 1155085) (lf 14362124374) (lf 1155085) (lf 1155085)) (lf 10994520700901422022666) (lf 8560262142083443769480) (lf 62129722695761)) (node (lf 14161240211) (lf 63225878437907) (lf 102158438020455122562727954) (lf 7315628093)) (node (lf 32437673631771) (lf 66524816023593) (lf 103972048106303450790821912) (lf 3342697)) (node (lf 4362346521) (lf 12886425782) (lf 1941733) (lf 1875998)))) (node (node (node (node (lf 4764852231) (lf 15436374118) (lf 4764852231) (lf 4764852231)) (lf 1482915) (lf 811075) (lf 62129454243913)) (node (node (lf 2080497671) (lf 131956831289446) (lf 2080497671) (lf 2080497671)) (lf 15906250925) (lf 13758980237) (lf 63779392733234)) (node (lf 47832447000599) (lf 7852171315) (lf 7852466261) (lf 3178785)) (node (lf 981886983818403986) (lf 9150449853405433594024) (lf 121510733439131) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 88859811120682653817520134) (lf 5839052807) (lf 136905372803241)) (node (lf 114910844559503) (lf 4362477609) (lf 1712209) (lf 8121131061)) (node (lf 118209782145171) (lf 1499191) (lf 47834326425623) (lf 3211577)) (node (lf 121508719730829) (lf 846779546229620890) (lf 761885) (lf 126454038577176))) (node (node (node (lf 5033517067) (lf 15369502784) (lf 5033517067) (lf 5033517067)) (lf 12416524455) (lf 7047159881) (lf 15168258218)) (node (lf 5570224147) (lf 864788446778294416) (lf 131955422757008) (lf 66528238829624)) (node (lf 119307280490633) (lf 1515577) (lf 5973401685) (lf 3342667)) (node (lf 18144022470681) (lf 95507501207548606221221916) (lf 1859683) (lf 131951865233436))) (node (node (node (lf 95118293049483) (lf 133055269191766) (lf 95118293049483) (lf 95118293049483)) (lf 12550758539) (lf 12175256454401242972170) (lf 62129655578704)) (node (lf 46732801187861) (lf 100617462112403) (lf 133605361361107) (lf 7248511036)) (node (lf 50029859659795) (lf 94300641436780481642561560) (lf 119311441666201) (lf 3309941)) (node (lf 106113677893785) (lf 35738221944865) (lf 57731273482279) (lf 16643981342)))) (node (node (node (node (lf 10134560903) (lf 16241680498) (lf 10134560903) (lf 10134560903)) (lf 1482925) (lf 1679561) (lf 66528037642313)) (node (node (lf 9664848010) (lf 136355548954736) (lf 9664848010) (lf 9664848010)) (lf 8707709976289488486540) (lf 15906611405) (lf 134706483585203)) (node (lf 30238650327047) (lf 4279914871868140961812) (lf 16443416787) (lf 3260709)) (node (lf 3394471143134332141588) (lf 33539064487963) (lf 120960977617050) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 118210990497927) (lf 8855486620552901755048)) (node (lf 114910844559501) (lf 7583703057) (lf 7583965257) (lf 134706483601589)) (node (lf 1253401) (lf 30239992635415) (lf 47834259308566) (lf 3350935)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 121510666338460) (lf 10469228572))) (node (node (node (lf 13624254603) (lf 136352327729216) (lf 13624254603) (lf 13624254603)) (lf 11879653513) (lf 15638012103) (lf 7315497005)) (node (lf 10134659219) (lf 1080969475564830864) (lf 63227757764691) (lf 136905574121688)) (node (lf 7969714099905612644488) (lf 35737953558569) (lf 5973401625) (lf 3211609)) (node (lf 2214846489) (lf 103916399599773) (lf 1089997568963535010) (lf 1335326))) (node (node (node (lf 112710479126669) (lf 126458467762266) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 14698504331) (lf 132507057856689)) (node (lf 99516339658901) (lf 133602810945683) (lf 133605092909203) (lf 3227907)) (node (lf 50031738707987) (lf 136902151184567) (lf 1117012018962530504) (lf 83572547584016)) (node (lf 1335331) (lf 35738154827808) (lf 57181517660198) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e15f82bd0f19 0x17f2452c4c1095d 0x17fa453c411082e 0x10aa454c201040e) (w 0x8c430148ab88c6 0x22be44d8839115b 0x1854458c56d0f6d 0x227c2b687b89167)) (q (w 0x22de0be81cc916b 0x182a458c8b11135 0x15dc21548b98bba 0x22f60f285d49177) (w 0x211a45fc6150da5 0x1e0a460c87f02fa 0x190a461c7f3099a 0x124445548c584b6))) (q (q (w 0x232611882a8918f 0x1002465c69d0c99 0xefc3eb48cd857a 0x23460998550919f) (w 0x794469c17d039d 0x1754368867c91ab 0xc1400748d78802 0x1dec39648d9841a)) (q (w 0x84417987190e5b 0x23761b1834091b7 0x1b1a46fc3c107f5 0xf1437948e1865a) (w 0x118c2a848e38d6e 0x116c22448e588b6 0x77c08981d091cf 0x23ae190830691d3)))) (q (q (q (w 0x3a476c5790dcd 0xe040ae48ef9012 0x6240c6800e91e3 0x3a479c7ff1082) (w 0x61c0c5880d901a 0x3a479c8f3031e 0x1ffc00748039006 0x107438487488fff)) (q (w 0x15cc45d48f58e46 0x23de27d85489177 0x65e0cc8009032d 0x6662158813001d) (w 0x3a409c2e1074d 0xd8c43c47fb8ff6 0x20e247cc8511056 0x59a47dc82b0aba))) (q (q (w 0x15e437148fd8722 0x24061ff87e491ff 0x84439b877d0e35 0xbd4381872e9207) (w 0x202411247038e3e 0x1d0420e471f90e2 0x84438487229013 0x1c8e075859e8e13)) (q (w 0x24162f585f10d49 0x193a483c4fd0a99 0x18a443949098bba 0x6d4084490b90ea) (w 0xffa084c32f0a56 0x1854300490d87a6 0x224c4818374921f 0x244e2dd81ba9223))))) (q (q (q (q (w 0x24562f585f10d45 0x15cc48bc4f50a99 0x91610482449233 0x246e12a825b0d11) (w 0x1a1c34184650c81 0x1fc40b787d4923b 0x17c4370491f908e 0x11a434449218bda)) (q (w 0x1a4329492388c6 0xa3414d8652924b 0x17bc24d866a924f 0x86410f83989253) (w 0x24ae15d84008733 0x24b602e80630189 0xe5a497c4f10a95 0x21fa498c219043e))) (q (q (w 0x11ba499c82d0462 0x1dec37c493584c6 0x8440008719126f 0x24ee35786d69273) (w 0x11a49ec6ad0fed 0x1be4000493f88d6 0x1aac37946f98df6 0x250635686988df7)) (q (w 0x1ef24a1c51d0b85 0x90a4a2c36106c6 0x169437842438412 0x83c2f585de928f) (w 0x19c03486568bbf 0x1a1c23284d49293 0x19432b494b8d06 0xd8c200494d80c6)))) (q (q (q (w 0x25461b187e4929f 0x152e45d812f0a95 0x167a4a9c61308dd 0xbac1d349558322) (w 0x2566118834092af 0x1d624adc2b10d11 0x25763a087598ef6 0x1d3a4afc6130bf9)) (q (w 0xaec3cc474f8ef6 0xd9c42f4961857a 0x259627d85a292c7 0x10aa4b3c3cb0f91) (w 0x98432049698a46 0x15324b5c6810d0e 0x1964329496d8b32 0x25c628e842a92df))) (q (q (w 0x1b7c373832d0d89 0xb7c10c82dc92e7 0xb7e30986e685bb 0x1b7c37182630c7d) (w 0x25de23f85a292eb 0x1d023d2c7a5001d 0x1d0620e8001126e 0x24de17182e91271)) (q (w 0x25e603b83e30371 0x25ca109c213001d 0x10aa4bdc6df0be2 0x175c352497d88ca) (w 0x23d647a821092ff 0x10e10e80430855 0x17024c0c45d088d 0x17522dfc5bf084a)))))) (q (q (q (q (q (w 0x13ec2a645c1899a 0x261645d88d09307 0x167c4c3c5290d45 0x98c371498989ee) (w 0x11742a6498b8dbe 0x22c3c4498d8aa6 0x1c0e3818210931f 0x26462d184930b3d)) (q (w 0x16324c9c6ad0dad 0x11d43a049958b56 0x1774351499788e6 0x266e1e983fc9333) (w 0x1224cec2d10d05 0x1a224cfc02308c2 0x13743a049a18c52 0x184c34444dd89ca))) (q (q (w 0x269604681ce9347 0x12024d3c16f0399 0x1224d4c42b09e2 0x26ae06780cb003a) (w 0x19da4d6c5ab0b21 0x48c0e649af8982 0x26ce316860c9363 0x12f42ea49b58476)) (q (w 0x26e62d585d0936f 0x153a4ddc2550489 0x16dc2e8454f8892 0x1d263a4841c937b) (w 0xdc0ae49bf8972 0x19ac11e89b29383 0x48c29e423d844a 0x270e13b88d89367)))) (q (q (q (w 0xd0a4e2c4490a91 0x15324e3c11706ce 0x17424e4c549005a 0xe1437149cb83de) (w 0x273e1e583a6939b 0x1b9a4e2c9c91389 0x130433d49d18706 0x275630a85fc93a7)) (q (w 0x18c430682570dcd 0x18c411d860c93af 0x1af417c86a493b3 0x277626085cc93b7) (w 0x277e306802f088d 0x231430849e18c16 0x18a436f48c58c16 0x279612d863e93c7))) (q (q (w 0x1a9a4f3c6ab0de9 0x16424f4c6bd05f2 0x1d1c20e49eb82fa 0x27b623c859a8e8f) (w 0x1a8c35483270d8d 0x25764ae841c93df 0x1b8a4f8c5711389 0x64c2d149f38af6)) (q (w 0x27de080852e93eb 0x193c326806b0901 0x27ee29289c493f3 0x22924fec6130d05) (w 0x18a434049ff886a 0xdfe1bf86e29403 0x902186c20d0619 0x82412342418412))))) (q (q (q (q (w 0x1b0e2f886c2848f 0xc2a362c5f10d89 0x82c13c430b841a 0xc3e106830e84f3) (w 0xc1a184c20d0611 0x17c44704307841a 0x1b1e2f886c691c3 0x18fa31ec5ed0c79)) (q (w 0x17b4321463f8bda 0x19ae2f7866a8c87 0x23aa320c5ed0c81 0x179431148eb841a) (w 0x10ee208843a8c47 0x9ba23bc41308ed 0x1794312426f8406 0x189e2f286268c4b))) (q (q (w 0xbd235cc5e90d71 0x81417942f5840a 0xbc610282f085e7 0x13ba330c5e70cc1) (w 0x105427544ef882a 0x13b620a84ec89d7 0x176211bc201046d 0x81c2ed45d9840e)) (q (w 0x246609789188bb7 0x244246dc20511b5 0x104c4cb49119042 0x137620a84dc932f) (w 0x211ec0070479 0x1c1c00047058e0a 0x1bf637e80008e0f 0x237fc6ff0001)))) (q (q (q (w 0x1c6410840018e02 0x1c6638d82108e03 0x84238dc71d0421 0x1d0c20e42118e42) (w 0x10763a2841c8e3b 0x1c9a390c77b0ec5 0x1df43a847278ef6 0x1bf63be86fc8e87)) (q (w 0x1c7238cc77d0e31 0x1de437f471d8efa 0x1c6e3bc871a8dff 0x1072000c7750001) (w 0x1d843aa441d8eea 0x1d463b0875a8e8b 0x1d1a382c7610e09 0x1cfc38547478ec2))) (q (q (w 0x1cce39f87328e17 0x1cf239dc73f0e75 0x1cfc383473d8e7e 0x826104800e8e0f) (w 0x3a10bc217001d 0x7fc007420f841e 0x82e105800e83ff 0x3a106c20d001d)) (q (w 0x20140074215842a 0x1d56408800e8e7f 0x3a3adc7df001d 0x207c0074761902e) (w 0x1dd640d800e8ec7 0x3a3bcc7c3001d 0x1e1c007477b9046 0x1e0038224801f))))))) (q (q (q (q (q (q (w 0x892005c00b0449 0x105c2ec400d801a 0x176620b85da844b 0x1762112c5e30449) (w 0x19c49245d98bc6 0x1df60f189a48bb7 0x12d211ec5ef0479 0x1e1e2c9853f0396)) (q (w 0x14123e1c23f060d 0x1f7e078820d0886 0x23aa402c173139d 0x84122434b8696) (w 0x2c003820c9023 0x206e1df83fc902f 0x23d240fc49f0d0d 0x187447a482388a6))) (q (q (w 0x1c1439849258c36 0x261e28e89868e63 0x2696352851f0d51 0x744090811b0e0d) (w 0x280e1e88708939f 0x1d02502c6bb13c5 0x1412503c437085e 0x3c42824a0981d6)) (q (w 0x283638387669417 0x1d72507c2510e11 0x136c3534a118e0e 0x2856113860e9427) (w 0x265a4bfc2e112fd 0x1a442c74a1789d2 0x1bd2402c6f5100a 0xa443354a198d22)))) (q (q (q (w 0x154250ec6571437 0xd9c36b4a1f8216 0x10dc21789969443 0x289635586949447) (w 0x1d1c3b64a278bae 0x19843a387729453 0x188a515c2890ee7 0x892516c7190ed6)) (q (w 0x196c47a4a0d941a 0x136c2a64a2f8cba 0x16b40b988049463 0x6fc0708106900b) (w 0xa42a94a338386 0x28de3a5843a946b 0x188a276c95d09d9 0x175c34d495d84a6))) (q (q (w 0x28ee13281649473 0xff251ec55513b9 0x93c36a4a3f83de 0x1422520c6210cfa) (w 0x290e2a8854901d6 0x1dc43304a45887a 0x10f4315860a8cc3 0x29162108a448ee3)) (q (w 0x1532523c4db0b1d 0x89434b4a498216 0x293621e860a9497 0x1dc2527c41f13f1) (w 0x119434147718bba 0x110c4684a518d0e 0x294e16a868891a3 0x193252ac5dd13dd))))) (q (q (q (q (w 0xac41ff4a578bba 0x296e09a855094b3 0x12ba52ec43d0c1d 0x1c1a52fc48b090e) (w 0x12cc2578051002a 0x14f406b84ee94c3 0x11fc2d04a638a72 0x1b5a533c18d14cb)) (q (w 0x13aa4aec6d312ba 0x37634b869501ba 0x29a633184790c99 0x154a535c3e10015) (w 0x14423b4a6d8266 0x31a537c4b3095e 0x10b42a84a71892e 0x29d616a840e94e7))) (q (q (w 0x299253bc7090edd 0xfc1334a658326 0x184422f860c94f3 0x29f621086c694f7) (w 0x27e253fc3310d8d 0x2a062ee8a570926 0x2592541c4430aa1 0x3ec0794a8588fe)) (q (w 0x16840778506950f 0xb141b788de9513 0x2a361e083fe9517 0x2a3e24080090a09) (w 0x14e2548c4350a71 0x1b3c37a4a9389b6 0xdbc16283fa952b 0x1bd435b86b5145e)))) (q (q (q (w 0x196c33b4a978dee 0x42c5184a998976 0x2a7626d86989537 0x11c42d04a9f8b3e) (w 0x2a8e2db85d29543 0x2a962dd85b90855 0x193432b849f1435 0x29bc3a788089437)) (q (w 0x2aa65148624954f 0x902555c2d50d0d 0x2ab6306860b005e 0x2abe21e85750aa1) (w 0xd5c558c5550dc5 0x2ad61fe85d11567 0x275c373834d1559 0x11e4215434d8c1a))) (q (q (w 0x198c2678680956f 0x139c08d853e9573 0x2af631a842a9577 0x2afe2ba85710855) (w 0x2932560c06704f1 0x155c2e64a4d8c5e 0x11744f04ac38b5e 0x15ec2154ac58c16)) (q (w 0x14a44b94ac78afa 0x2b2e31489e31593 0x22ae29184991155 0x2b36210863512e5) (w 0x9e2544ca890b35 0x1b9a567c6530bb6 0xf041fe4ad18722 0x2b560c4859e95a7)))))) (q (q (q (q (q (w 0xd5256bc6290699 0x25ca56cc35705c2 0x1d5a56dc42108ca 0x29bc04980990e0e) (w 0x2b7621a8abb0966 0x1b8a56fc4db1321 0xcc43624ae186f6 0x2b9601f816495c7)) (q (w 0xa2c16b4ae78726 0x18fc10d86c495d3 0x2bb62eb864e95d7 0x2a4250bc4e1142d) (w 0x1af45704aef89c6 0x2bc64eb8aac95c3 0x732579c5010d51 0x12542cd4af58226))) (q (q (w 0x12642154af7893e 0xd362ee834c95f3 0x1a9257dc07d0189 0x1952505c6a31416) (w 0xf2c4024afd8bae 0x2bfe331842a900b 0x1b8a580c29104f1 0x147c2154b038d82)) (q (w 0x2c1e1ab86e4960b 0x1a5a584caa50b41 0x3ca585c6b305ca 0x1ab437a40fd81fa) (w 0xb041628708961b 0x187411685fe961f 0x2c4e09181d09623 0x1ae258ac31311b5)))) (q (q (q (w 0x25a235cc7470eee 0x145c35c47778926 0x4dc2a64b17863a 0x1aec3514b1989fe) (w 0x1bc258ec4f31637 0xd3258bc6f7162e 0x974344434d8c52 0x107c212857e963f)) (q (w 0x2c8e32c86849643 0xc1a592c4690afd 0x18b44ce4b278646 0x2cae35586a69653) (w 0x1a6a4b8c49312e1 0x8fc3074b2d85c2 0x2b562808ad4965f 0x2312598c51b0a11))) (q (q (w 0x1b9a599c60b08d2 0x90259ac6310726 0x19d42004b3784aa 0x14ea33ac5d50db2) (w 0xf840dc4b3989c6 0x2cf620486e69677 0x2cfe215849f0d01 0x1b125a0c38f0dcd)) (q (w 0x2d163708b438a4a 0x2d1e23482610c85 0x2d2635b86b5145d 0x23125a5c4970105) (w 0x3ac1044b4d8bba 0x7943f04b4f8056 0x2d4e353883696a3 0x195a5aac3711071))))) (q (q (q (q (w 0xf2c37b4b578bba 0x2d6e2b6883896b3 0x2d7630f8621145d 0x2d4e35586ad16a5) (w 0x2d7e0ba81790e0d 0x2d861b583cf07f9 0xff45b1c31b0de9 0xadc3804b65879e)) (q (w 0x5ec3824b678566 0xda41fe4b6982ee 0xadc1084b6b8776 0x2c3fd4b6d8566) (w 0x2cda5b7c831001a 0x1c5b74b37804e 0x149428d86a296df 0x2dce0be877c96e3))) (q (q (w 0x166a5bac5dd16e1 0x7425bbc5a101de 0x198c3434b79822a 0x282628d8a0896f7) (w 0x16062c084210b05 0x1f822c1c83116dd 0xf842c14b6f83be 0x3840e14b7d87c6)) (q (w 0x177450e4b7f837e 0x11a42154a1d94ae 0x17745ba8ac51703 0x1fec46c8af29707) (w 0xbf435e86a4970b 0x2e2636586f0970f 0x2e2e1c3838d0b05 0x1efa5c6c171039d)))) (q (q (q (w 0xf2c3df41e983d2 0x2b2656486de971f 0x25d25c8c2eb0d2d 0x1b7a4b9c97315d6) (w 0x2d3c2a84a25944a 0x148c2cf4aeb8a92 0x2cc42a84b938856 0x2e5e074820c972b)) (q (w 0x168c2d0851d15f1 0x2e66193830695f3 0x11225cdc6a90d46 0x154c2a68b9d88ba) (w 0x1aa25d0c4fd173f 0xc9c3544ba389f6 0x24e25d2c4fb0d46 0xc1c3544ba784fe))) (q (q (w 0x2e4a5d4c4fb174a 0xd842004b939322 0x184412d82409757 0x3ec0b04bad8c16) (w 0x2ec624f866a975f 0x2c0632b8b010c99 0x2ece2a6898d1725 0x24e25dac43d0855)) (q (w 0x1e2a5dbc2330456 0x1c9c3804bb9857e 0x2ef617583409777 0x2efe20b85e31271) (w 0x2f06234845f0aa1 0x154c2a680291739 0x168424f8654973b 0x15545394bc388f2)))))))) (q (q (q (q (q (q (q (w 0x9c014861094e7 0x2f1e35686d4978b 0x154c2a6843d1725 0x2f2e21e85509793) (w 0x141a5e6cbc10c79 0x18a43064bcf8a3a 0x268e25b89a297a3 0x2f4e17183c50749)) (q (w 0x1b7a5eac92315fd 0x2e043704bd792be 0x2e0618388eb0446 0x86412e86890cd5) (w 0x231c23486e1072a 0x195c2f78ac70856 0xec45c383e90c9e 0x1a9435180f11702))) (q (q (w 0x125432b4b8196e2 0x15042234bd98c9e 0x18fc13c8003175a 0x87c10d841f0cc6) (w 0x3c45ec83b1060e 0x193423e827897b7 0x23ac10f86e117b6 0x2e045ec83b1060e)) (q (w 0x2e0635286a301e2 0x1e0a5edc2bd0555 0x7425eec08f013a 0x26e44294bdf813a) (w 0x2f8e26085d497c3 0x33a5f2c1230a75 0x78c3c64be780fe 0x2743f44be98fca)))) (q (q (q (w 0x1ec40ef87ea97d7 0x1fcc0b787d697db 0x19943274bef9092 0xc2238bac97e3) (w 0x2c745f9c4f70902 0x2f645f889750856 0x205c47582730cae 0x17b44c586e30642)) (q (w 0x1a8c0788b810dbe 0x27fc3f84b1d8d4a 0x2fa25fac7e90fe6 0x2fde0ea80cf03ca) (w 0xd0a5fcc10b03a1 0xaf441a88750246 0x2fee5fb83570802 0x216c42c89ff10a1))) (q (q (w 0xb841f48bf517f6 0x1a9435180f111d6 0x2fdc0e84bf588e2 0x2fec4ca87ea97f7) (w 0x42c0a680cf17ba 0x11b41f48bc1072a 0x11945fa84fb08ca 0xa5c58e862f08da)) (q (w 0x195c3278471053a 0x23ac1398bf109b6 0x262c3718321102e 0x3c45c086df0bda) (w 0x12c20a6c6a50d46 0xf041d24b1d8982 0x2fd604e87e49703 0x2fee32b84711149))))) (q (q (q (q (w 0x224400580070ec5 0x2c00387fe97fb 0x1fbc0054bff908a 0x300e3f780069803) (w 0x30066018c010eb5 0x14225ffc00d17fd 0x3002601c5970a3a 0x200a600c7ef001a)) (q (w 0xa5c3274c05801a 0x1c0058c04980f 0x26944704c0590ae 0x29ec2234c098d4a) (w 0x30362ee86109817 0x303e42c843510a1 0x1412608c5dd0c19 0xf40af4c138a3a))) (q (q (w 0x22142b687b0982b 0x2f065e08640982f 0x1a60cc4ff173d 0x1f3a60dc389071e) (w 0x137260ec5ab0b6e 0x284a60fc47508e6 0x272409d4a138d56 0xa446004c218a9a)) (q (w 0x309633286529847 0x1b84371846913c9 0x10844f286e6984f 0x30a661386c50a4a) (w 0x93c18c848b1045 0x1bcc37886770506 0x107c26c48238cf2 0x109426a44d789ae)))) (q (q (q (w 0x30ae26085d289b3 0xaf4616c6150cf1 0x182c22d891a985f 0x3002618c6390c1a) (w 0x57a619c2cd05a6 0x30de0fd8c358082 0x12cc22c80130069 0x4e26180ad0baa)) (q (w 0x1a0a01ac9a50855 0x1a40ca44598c52 0x30ee268842a9873 0x112261ec18f0b3d) (w 0x30fe2848a43000a 0x2772620c4690c85 0x9e403385a10b4a 0x3ac28284790ca6))) (q (q (w 0x10ac10c83550a86 0x177428d863f184e 0x1b6c36e86a50d4e 0x1fcc1f687ef0aaa) (w 0x1a942ee89748dbb 0x7c60f88782984f 0x17425284b70cf9 0x194c31f821904f2)) (q (w 0x1f9415e83ed14ae 0x310e30987f307d6 0x1fac622c5ab0de9 0x1f941e08c4308f2) (w 0x310e1f687e307d6 0xf0462185a50de9 0x309c35586bb0856 0xfb43f187ef0dba)))))) (q (q (q (q (q (w 0x1faa36ec3eb0fca 0x117445c4c278b56 0x245804c4388d2 0x3004623c23b060e) (w 0x1a8c35486bd1386 0xee40e04c498bba 0x311c3064c4b8f7e 0xa444e18c010c5a)) (q (w 0x177452b8657143a 0x31360358278988f 0x2f24240842513dd 0x864556845f088e) (w 0xc0c07680e9189a 0x17743f7800501e2 0x86413c4c4f80d6 0x10943ef89ee98a3))) (q (q (w 0x177403587ef0902 0xe940e08b8e8fbf 0xa3c14683ab02d2 0x1afc2968c511802) (w 0x10ac4c384f70d46 0x1d6c22087df08f2 0x17743f787e3189e 0xec4170806b04d2)) (q (w 0x111c0028504851f 0x110c27f875a8fbf 0x10ac23c87de971f 0x27e4280875a989f) (w 0x2e3c627841f0882 0x1ac14786a9134a 0xa3e2ee87ef0c92 0x2a3c280847f0eb5)))) (q (q (q (w 0x10f422089ef151f 0xa3c5ec87ef0842 0x2f242234c518bba 0x314e00280ed01d2) (w 0x278410c8bf10c85 0x314c3ad8443047a 0x11fc27b86a30d7e 0x314421589a50c9e)) (q (w 0x17743f7828f17b2 0x1bcc2d68c4a98a7 0x1a8c355852d0de2 0x17c034844709e6) (w 0x314c3f584810006 0x1964628842b130e 0x1fbc147864f17b2 0x1afc623428f8bba))) (q (q (w 0x10944d284f30d46 0x7ac4804c478bba 0x1efc3f283cb057a 0xcc419981c107d6) (w 0x190c55682f90d4a 0x24063f9849f0436 0xfac5ee8bdb0fc9 0x183413082650192)) (q (w 0x300435283070476 0x126c3f989010d8e 0x1f8c623842b0cc6 0x19c13b805d088e) (w 0x1fbc0018009129a 0x195c1348a570522 0x27ba480c5dd051e 0x1fbc2218b8f188e))))) (q (q (q (q (w 0x27ba5edc28f0bba 0x9e23efc5dd0fbe 0xa4411e8c4785fa 0x2694212865714ae) (w 0x2f6c22387df0bba 0x1f7e14787ef1202 0x13dc35186bf0479 0x131433b423d884a)) (q (w 0x984480c0c90f06 0x128c24d87f30c86 0x8c11e842b14d2 0x27842238613178a) (w 0x295c14886590fde 0x1f7c2ee828f0cae 0x25940338bda847b 0xa3c32b87df047a))) (q (q (w 0xac4064423d8bba 0x1f7e15782a917ba 0x1e0c5ee84c30965 0x1743ef4bdb8192) (w 0xa3c32b8269129a 0x29ec113846108b6 0x27ba3efc5dd047a 0xfb45804c4b8a02)) (q (w 0x1e842b18a210fc2 0x23845a780e502c6 0x312c50586ab13de 0x29ec3f487df0eb6) (w 0x117421e844108c2 0x1fdc147823d0842 0x300211ec5dd0fde 0x195c148828f93ae)))) (q (q (q (w 0x11742208a8f14ae 0x1af435d85dd083e 0x18c46114563847a 0x313c4f08bd914ae) (w 0x1fbc5c785630856 0x8f435e86bb0bba 0x18340178c488ac7 0x295c1488c010c62)) (q (w 0x1d6a3efc23d0bba 0x1834556802f0606 0x1fcc21688a49417 0x11c424884951402) (w 0x1fbc2158bd90fbe 0x177411e86bd0d76 0x177410c8a0a8fbf 0x1f7c22e862f051e))) (q (q (w 0x177435e85630d52 0xbe40a6428f847a 0x1f7e2ee85638d4a 0x1b8c5808b75189d) (w 0x1a9407883070692 0x532505c5dd0d46 0x11043ef8a0b0602 0x1a945c780f10eb6)) (q (w 0x17743f7828f0d46 0x2fec3f9428f847a 0x2764600827517e2 0x8f4147842d05f2) (w 0x18bc57844418bba 0x270c5ec842b08ba 0x1fbc35d86bd060e 0xa3c00480030bba))))))) (q (q (q (q (q (q (w 0x11040a68441047a 0x2f6a220c23d0bba 0x3004494825504b2 0x2a3a3efc29100ba) (w 0x195c5ec842b087a 0x1aa414780030fde 0x270e2ee8441134a 0x295c4a6842d0fbd)) (q (w 0x3004318860d00d6 0x1af414789c304ea 0x177411e84410d4a 0x10ac49189d68fbf) (w 0x183412a87df0cc6 0x9d452b8c010c62 0x269435e89c300d6 0x8f414784410d4a))) (q (q (w 0x10aa11ec5dd0fde 0x2872147c6630c56 0x11061478643083e 0xbe435289a50d7a) (w 0x9d452b8bad1802 0x96c3f7800300d6 0x8f445c85dd0c22 0x270e5c382788fbf)) (q (w 0x1102505cc470d49 0x30044e18a0b0d7e 0x96c3f782910c92 0x8f445c85dd0c22) (w 0x1cb438044418fbe 0x2a3e1f682788c93 0x1f94578c3630da9 0x22e4309827907d2)))) (q (q (q (w 0x2a3c3f087f70d56 0x1f7c10f89c31416 0x2eb24e1c5dd047a 0x1431786290dba) (w 0x147c34f85050d8e 0x8f445c89c30882 0x1f0c3ad46dd8bba 0x1b72505c0f10f87)) (q (w 0x1b6c215847915d6 0x1a944d286c70c5e 0x295c3ef87ef1416 0x270c60082730882) (w 0x22e42ee861104b6 0xc0c5d64441847a 0x1b7630887c3000a 0x9cc36e84410d51))) (q (q (w 0x96c3ef89c31802 0x8f445c85dd0c22 0x1f0e15f82ac8883 0x2534064878317ba) (w 0x8f430882270dba 0x2f1448046dd8bba 0x1a9436e8301175a 0x1084232846d0d8e)) (q (w 0x184412d86130c86 0x1fcc32c823d1172 0x19ac14e8297043e 0x1774220864f17b2) (w 0x195c23889948603 0x1a8c27b87eb09b6 0x22e4317842b0d76 0x17742208bd9047a))))) (q (q (q (q (w 0x2fca180c3010fde 0x1afc17c86a309e6 0x2fc41478c01134a 0x96c3f783010c56) (w 0x2f6411e88b90c22 0x1774220864f0cae 0x96e034819a847b 0x1574180c6e70fed)) (q (w 0x7bc5d544418aaa 0x1f7e23286428dbb 0x24062ae855f0f79 0x1e824e1c56d0f5d) (w 0x3c41864a0b8ada 0x21e2547c3270d3e 0x2712480c9011386 0x2a8a5c7c54908be))) (q (q (w 0x7dc3c187bf099a 0x30025edc1d503f6 0x30025f9c3e307c2 0x2e625fdc2d10596) (w 0x153435180e9069e 0x2e664d28b7109e6 0x308e1c783891801 0x1fc411ec23d0fe9)) (q (w 0x1b842928bd4988f 0x75c57a4bd58dce 0x152422f86e683af 0x11dc02b82aa95eb) (w 0x173440485ab0e9e 0x179432d84131586 0x12cc217867d0cf6 0x2aa202bc4c10962)))) (q (q (q (w 0x1d3e2f28411085e 0x7c2554c461008d 0x22ec0b341f183ca 0x15a624c07f0172) (w 0x313e3f08c4b813a 0x20d40b3882b0aaa 0xac416a80b91892 0x312c41a4c499062)) (q (w 0x31463f082b105aa 0x73a2e7c5a50b9d 0x173c0de8c5382d2 0x173e2aa84c303c6) (w 0x315616882cb0b05 0x3fc62a85c11069 0x263c3c481e30b9e 0x1f84202840b18a2))) (q (q (w 0x17062bc882b0aaa 0x76c2e7c16f039d 0x17043e2809d18a3 0x17061f488250fc2) (w 0x1f8262bc09d0fc1 0x315c1f4882518a2 0x2a94469882c98a3 0x130441a4c599062)) (q (w 0x168424b81be98b7 0x73c4698169105a 0x31443e281df18b2 0x1014205841f18ae) (w 0x1e9c1f488250fc2 0x2de44154c518b82 0x20c462881df157e 0x2743f085c10f4e)))))) (q (q (q (q (q (w 0x6fc3e245c18fc2 0x1e24266867c96f3 0x19f2628c8350562 0x317641a8c598982) (w 0x3172628c2c918a1 0x101c37386130562 0x1b042154c5d8b82 0x20c462e8c550c6a)) (q (w 0x101c2e086e70dc6 0x9ac0ba8bb698bb 0xaac15681cf04da 0x1e24188883303c6) (w 0xb5462a8629131e 0xac441787f91052 0x1f1455281bc98bf 0x234c0b4816f105a))) (q (q (w 0x101462b8831039e 0x102c1998c5d083e 0x209420385c10dc6 0x74a630c7e107d2) (w 0x42c0b48c63813a 0x1e9c03f81610372 0x31840ed81df0f8a 0x101410f833305b6)) (q (w 0x102c62f826118ba 0x101c2e086e30dce 0x31763f083e9104a 0x317c62e8c510b05) (w 0x1704373861304c2 0xfa441287e1080e 0x5bc2d28b788b83 0x73c2e9806f02d2)))) (q (q (q (w 0x263c3c484cd0156 0xb24167858280df 0x20d4158806e8157 0x101420580ab18aa) (w 0x78c3f083e9104a 0x1be05587890fc2 0x59a5bcc01f008d 0xb543c44c5181fe)) (q (w 0x174c61584c3106a 0x3176355833498ab 0xe9c37a80f505c2 0x31520cfc3cb033e) (w 0x169451e4c558b4a 0x58408581d298bf 0x6e404e816918be 0xb5407f88351892))) (q (q (w 0x76c3c487a70f8a 0x101c62a81e303be 0x102c3f0806f080a 0x5846248b7898ab) (w 0x86c07f8c510386 0x1f843be878896f3 0x315c0e7477d82d2 0x1f843d3816903be)) (q (w 0x1d24048870698c3 0x13240868111039e 0x17442ea81cd0916 0x3182632c50d03be) (w 0x101c202806f16f2 0x20b25bcc40b18aa 0x1fc2d0878916e6 0x6fc082842b092e))))) (q (q (q (q (w 0x10144188b79037a 0x1f8403783e9104a 0x1612082c40b18aa 0x20d25b9c52701fe) (w 0xb543d3858518ca 0x70c0b4877d1892 0x4142aa8b73037a 0x101c41787f91052)) (q (w 0x31543f0806f080a 0x67a082c5c10816 0x1bc20284070b6e 0x76c1f4882502de) (w 0x4143e2819f8fc2 0x1df604e81ce820b 0x31245b9c7a703be 0x70c0b4805b0106))) (q (q (w 0x101c0cf87c5037a 0x1f84037821f080a 0x41420f840b18aa 0x1f1407f8b7296f3) (w 0x1f845bc806f033e 0x31265f1883496e7 0x168402f808305aa 0x5a40be81bf105a)) (q (w 0x1e9c2b681df16e6 0x2de40cf87c501fe 0x20942028105083e 0x87c2e0883907d2) (w 0x315420587e100de 0x4160f187e080df 0x67e563838b18a1 0x1904234846d02cd)))) (q (q (q (w 0x17062a18a088817 0x300a320c52915c5 0x17c5a54a0981de 0x1be1f5806e9697) (w 0x2e2a4f2c5ed13c9 0x7c45f4437d86fa 0x270e2ae89c283e3 0x2b3240bc00d102d)) (q (w 0x81c5df4acd8846 0xa3e2f7828e96e7 0x27ba57ac57515e9 0x105427649ef922a) (w 0x1ae62f486b889db 0x1d3a5bcc1eb1379 0x88c0cf474f886a 0x28be2f38a2e833f))) (q (q (w 0x2d225aec5e516b9 0x8045db4b498bce 0x24962f289249717 0x27e04f80030141) (w 0x10d4261808f0965 0x2ede4228bfe8143 0x2efe4d286c70d49 0x65251ac0251469)) (q (w 0x1bd20cac003000a 0x16942cf4be987a6 0x22e42ee89de97ff 0x300e21a860093bf) (w 0x17ac21385ef13f1 0x17b42f7868298ab 0x3196224855098c3 0x319e3068a7b0c85))))))))) (q (q (q (q (q (q (q (q (w 0x1c6638c873706e5 0x31363278c4d0c99 0x295c035828b04f1 0x2240564c699212) (w 0x2b653b86248113 0x1b82219c43309b9 0x2f6433546258662 0x18544504a778c9e)) (q (w 0x343bd48999132 0x31ae44a80070016 0x21da605cc0b0c21 0x11b40244c6d8d5a) (w 0x31c6455859e98df 0x31ce44a86ad1121 0x343bd86ad17f9 0x31ce63980070016))) (q (q (w 0x1c005800d041d 0x341044c758bd6 0x31de28f86c48413 0x20e263cc6ad1139) (w 0x185436a4c7b8d5a 0x31fe27d86a298fb 0x1c1a640c4fb1391 0x1c1a0b5c16d02d6)) (q (w 0x63c2d04c838222 0x1bf43888126990b 0x27d623f89f4990f 0x682644c9e70dc5) (w 0x1843ad407180e2 0x154c22e89689917 0x11742c24c8d8a9a 0x323e35b88f48b0b)))) (q (q (q (w 0x324623284630dcd 0x1e82645c0251915 0x301c53b4c93826a 0x325615f8782980f) (w 0x2ffa64bc0e70eb5 0x284c37a4bff89b6 0x2ffc34c4a138b1e 0x1b845a186e69933)) (q (w 0x32761c786311937 0x28bc5ae85610da5 0x32861c786e0993f 0x31d2651c2eb0685) (w 0x32863708ca10712 0xe0e1bd838318e9 0x3296033806b12c9 0x1ed4005800d0f49))) (q (q (w 0x82a653c7b5000e 0x1f3a654c00d000e 0x73c4698cab82de 0x32be3148aac995b) (w 0x32aa514ca290c4d 0x44c3d74cab82fa 0x16c0414cb18246 0x1efa041c1c3037a)) (q (w 0x1f1a659c17302fa 0x45441f4cb582e2 0x20aa65bc7a90fc6 0x32c665887a7022a) (w 0x32e611881130f6d 0x173265dc00b001d 0x1c3b04cbd8ada 0x2226444800b001a))))) (q (q (q (q (w 0x226a5fec00d17f9 0x2eca65fc8390462 0x11a447b4cc189f6 0x118c47b4cc388be) (w 0x18145c74cc588b6 0x10ac3bb898711ee 0x167c4c889651986 0x27425a477789f6)) (q (w 0xd12663c4351987 0x5bc0eb4cc98246 0x332e5cb854c83af 0x23742ff86ab12fd) (w 0x9a4154497f8daa 0x333e15e83fe999b 0xd1a668c4790ca5 0x33560698cd385d2))) (q (q (w 0x17a4126831b0421 0x4bc099820a99af 0x336e3188b4099b3 0x1b0a66ec09d0559) (w 0x1fc2de4cdf8a4a 0x188a670c1bd0372 0x22c0e84ce388ae 0x339e11482ac99cb)) (q (w 0x17de36a85f71779 0x1b7a558c6ab1561 0x216a2f8c5f10bda 0xb62674c9611146) (w 0x241834ceb84ba 0x31c12f82d899db 0x3a42a64cef8196 0x33ce21a84b299e3)))) (q (q (q (w 0x1d1a67ac1e50fd1 0x171c37a4cf78b5e 0x280e1e78a0299f3 0x1d2267dc04f04dd) (w 0xab267ec5b30b5e 0x26da67dc2a919f6 0x16cc67b4cff8ad2 0x2e265c485cc99ef)) (q (w 0x34061b2835d0e11 0x23ba681c59b10d9 0x1cc0dc4d05830e 0x185411885fe9a0f) (w 0x21dc6368b909a13 0x18445e284469723 0x34043a44d0b94f6 0x33f454a85d09a1b))) (q (q (w 0x2d841fe8cff0e12 0x34460bc86f89a1f 0x2b4a689c6290dc1 0x1c6c3304d1583ca) (w 0x345e0f283fc8cc3 0x340e2d285ab1a05 0x732668c66319a1 0xe9a68cc3a70676)) (q (w 0x346e3f4886d02fa 0x84268ec3e30e3d 0xf8468e4d1f99ee 0x1af41c486e29a3b) (w 0x348e08f86f89a43 0x21b2692c0fb0279 0x349e0b4817d0b42 0x346c1d38169153d)))))) (q (q (q (q (q (w 0x346e0b783a6953f 0x70a694c6ab1539 0x47c0e84d2b8a4e 0x5e437c8d2d812e) (w 0xffc68c8b6702ea 0x278a697c1e51a2e 0x345a698c6ab0aaa 0x1162697cd2f06b2)) (q (w 0x21c443a890b17aa 0xaf45464d3390e6 0x21bc4308d2e9a6b 0x21441e0882b100e) (w 0x196437d4d2f8fd2 0x34de484814d0df7 0x189a697cd2f107d 0x189e2ff860308a2))) (q (q (w 0x33561748cd5074d 0x1c043b285d91621 0x34da588c6f90e0a 0x1acc34b4d378bba) (w 0x1c143b38211044a 0x8bc11480d30e0e 0x34e61758bbd1946 0x7dc3e6816f0751)) (q (w 0x34f633f8aac9a77 0x47c69fc3651271 0xcc42074d418232 0x17743528c09177e) (w 0xb84158823110e6 0xe9415582af1a76 0x74c08f8b109813 0x34fa171c2e30746)))) (q (q (q (w 0xd1c1a0811f06ba 0x9b41188cd505c6 0x445af42e384d6 0x172467e8bad039e) (w 0x12d437b844d085a 0x242423886590962 0xb8c43985dd16ae 0x23a43d78c0904d2)) (q (w 0x201c4378861013a 0xb8e34588791056 0x302c5df800511d5 0x103c43983870bba) (w 0xabc15882270462 0x34bc0fb882b0556 0xd9411483409623 0x1be469dc7011813))) (q (q (w 0xe740e98119023e 0x1ebc588826d0742 0xf143e6809d11d2 0xb8c1dc83cb0792) (w 0x20ac403886f10c2 0xb8e41f88791a5e 0xe760ba82e90755 0x2c4615781cb068d)) (q (w 0x2c44117822916e5 0xeac1d281790792 0x2a7a69fcbd3073a 0x350e5868a9f8b4a) (w 0xd9408c811f16e5 0xbac11885f7068e 0x1c241148bbc8bef 0x17dc11287671a02))))) (q (q (q (q (w 0x201c4378d43078a 0xbac69f826b04da 0x21dc6368b910fd2 0x20fc415887905c6) (w 0xad469942e38fd2 0x8a41c886f90e02 0x1ebc1588231045e 0x27447482ab055e)) (q (w 0x201c437886102f2 0xabc19f81d28bef 0x34bc2fb83ab013a 0x20fc4158bd3073a) (w 0x17de0ba8d10873b 0x103c3e682491a39 0x47c0ea81db126e 0x21841d181d3039e))) (q (q (w 0x189a5c8c80710de 0x176437985ff0ce2 0x1da438087650636 0x47c12786f90e0a) (w 0xe445c883470682 0x23a415687af0562 0x1b24403886f10c2 0x8c466a826b04da)) (q (w 0x20ac69b8873013a 0x339a5c8c2690d16 0x1be420787010562 0x46408f81d50722) (w 0x23a40e981cf0f5e 0x274403886f10c2 0x33561dc83c50742 0x9b4697882b1722)))) (q (q (q (w 0xe7641f839d04d6 0x8a45c8c5f70e01 0x2f4c58883c9045e 0x1bd25e9c3ab074a) (w 0x17dc380831b153e 0xd1c156824f023e 0xbac5e9826b177a 0x255c430886f100e)) (q (w 0x335c5254a9f8fd2 0x34e45af87050ece 0x27454f8231045e 0x9ac136895702ea) (w 0x201c3f482eb17a6 0x9ac66a886110de 0x21dc1758bd304da 0x21bc43082e3073a))) (q (q (w 0x34bc41f882b100e 0x46469142e38fd2 0x8bc1148936873b 0x1732525c26b04da) (w 0xc5c37a4a9f8ad2 0x339e15c8b4899ab 0x344638087210449 0x84411286b10d2d)) (q (w 0x166432b4d1d8eca 0x25c04887049a47 0x34de13582a89a5f 0x284a69cccb10fd1) (w 0x20fa69fc5ab02fa 0x343a68ac7e91a2a 0xf045468d0f8566 0xdbc403886f10c2))))))) (q (q (q (q (q (q (w 0x20fc43c87e903ca 0x351667b8b6c9a87 0x34fa68acd431a29 0x15ba69fc17d1026) (w 0x194a6a1c71d0ebe 0x2af26a3c28b052e 0x2af634386890cd2 0x2af461dc4cf1875)) (q (w 0xb4c166871e9a93 0xe9406c8b149a97 0x279c55a4b158752 0x10c425e84ae956b) (w 0x35363ab874908ee 0x214441f83c114b1 0xf041ab83fc94b3 0x12d26a8c83f1a9f))) (q (q (w 0x35342388b5f0872 0x2740e781791a4e 0x16942d585b30b5e 0x29646a88d33156a) (w 0xf04403886f10c2 0x1fa44288d15107e 0x214441f83c1199e 0x23ba52cc85119ea)) (q (w 0x1040b14ab5825a 0x18ac26886889a2b 0x18bc2be86e69a4f 0x2bfc3434d33870a) (w 0x354604e88d295ff 0x1a0a6a9c37918a1 0x1ab43ec4bd597aa 0x355e1b187c49aab)))) (q (q (q (w 0x2212398c73105e9 0xaec4a74d598b56 0x1bfc38a81849ab7 0x357626d8be4830b) (w 0x357e2c186371069 0x1cc26b0c4c30f11 0x1002398c20501b2 0x194a161c35f0586)) (q (w 0x10d445646678cce 0x35961ac87009ac7 0x359e04980990309 0x5326b4c64508b1) (w 0x11626b5c69f0d42 0x14f26b6c29b0526 0x199a6b7c42f0ab6 0x2fd40e84d7184e6))) (q (q (w 0x1ca41374d738fca 0x35de23680469aeb 0x35e626184c10f31 0x1e9a6bdc07f0855) (w 0x1eaa5aac94516aa 0x1e824b1c94512c6 0x35f62988cb1022e 0x2f7a6bfc27317e1)) (q (w 0x2c6544d81822a 0x360e1c586e29953 0x2ab26c2c2310559 0xb4c40b4d8784aa) (w 0x22445fe4817859a 0x274e15e89d297fb 0x1e426c4c2bd17e9 0x126426a4d8b8b56))))) (q (q (q (q (w 0x16d42d887489b1b 0xea415188d28b63 0x16d60be83c1151a 0x363e2f485e50da5) (w 0x20b26c8c6290dcd 0x28aa6c9c86d0246 0x28ae37886f5091a 0x16426cac1e50801)) (q (w 0x62c6824d97890a 0x366603e81be9a0b 0x15fa6cdc03f0189 0x33f2491c1011246) (w 0x3465d4d9d9406 0x140cd4cbb800e 0xee414f4d9f8006 0x368e0be88249b43))) (q (q (w 0x12926d2c07f0375 0x2dfc12d4da78cc6 0x14a42de425b894a 0x16e408081ba9b53) (w 0x36b607f815c9b57 0x2b926d7c0d91a5d 0x1c440954ae58702 0x1c4607f81608257)) (q (w 0x1bca6d8c2bd129d 0x1cc0634db38636 0x9cc332829e9b6b 0x96c0df4db780fa) (w 0x36e601f815c84b7 0x60e37f87150305 0x1d6a38ac5d70c05 0x23226ddc131025a)))) (q (q (q (w 0x12f454f4dbd84d2 0x164450b858e953f 0x36fe35e86e2942f 0x8c46014dc18716) (w 0x370e21a86029807 0x6ea6e2c04f0e09 0xf7438f4dc79156 0x355e6ab87da9b93)) (q (w 0x372e2c1836318d5 0x2c003800d0ef1 0x15ec08081608ef3 0x26de2ad89b69b9b) (w 0x2c003800d0ee9 0xbac271869a9b9f 0x202c43188f49ba3 0x21a447a4dd390f6))) (q (q (w 0x20426eac8191116 0xa640dd481184b2 0x12dc065429987ca 0x240e48183769baf) (w 0x1b826ecc6591401 0x137c3a04ddb8d7a 0x14e406b8c869bbb 0x10cc29e4c878a7a)) (q (w 0x7244dc44338a76 0x157404b80910866 0x17340e38d968867 0x157421985a90ba2) (w 0x365e0ed87c88867 0x32a26efc18b1005 0x378e1308de18516 0x1e026f2c1db0f8d)))))) (q (q (q (q (q (w 0x319a3c0c1db03c6 0x32543f94de78482 0x37a60f1878a992b 0x7a63c081e90f05) (w 0x21223c0c09d0fc5 0x76c4d34bb99772 0x37b62f78c4c9bd7 0x84a6f7c08f0f1d)) (q (w 0x78c45b4df188fe 0x7940ef87aa9be7 0x7940f787a09beb 0x2c003880c9bef) (w 0x76c3cf4df9801a 0x79c3df479f83be 0x373a0f3c79f0f42 0x5f4426479f911a))) (q (q (w 0x21f46fc4dcf910a 0x37ee2b6884c9bf3 0x32ea6fec42d0c1d 0xa4452b47958f2a) (w 0x37ec3d44cbb96ae 0xb2416a879e9bf7 0x78c0f687a09bff 0x1e0c0ef877e9c03)) (q (w 0x23c3c84e019c02 0x1f0e44087910f86 0x103a701c5ab13b9 0x2ff2702c1f90592) (w 0xf846fc4e0787c2 0x2dc44f74e0987c6 0xa7c20681c29c17 0x1b2706c3e300ee)))) (q (q (q (w 0xf8c7024e0f8926 0xf8c03b81c09c0b 0x1e2a706ce0d00ce 0x734045879102fa) (w 0xf8c5354e1183a2 0x3856261879a9c27 0x73a70bc9931139 0x386604882af00a6)) (q (w 0x227a70dc5ed0c15 0x7e42074e179c2e 0x9dc32b4e1d87b6 0x2c00382089c3f) (w 0x15342c285528413 0x388630a86d88b0b 0x19da711c1f90379 0x185445f89dd0dd2))) (q (q (w 0xad41084e258982 0xb42a289809c4f 0x38a614b82da8a8b 0x38ae0fb8e13081d) (w 0x38b63e381711081 0x32a717c2530e31 0xbc1224e318146 0x38ce30a867c805f)) (q (w 0x38d64d388b70f9d 0x38de11d82610c19 0x2a223bcc7d30ef1 0x38e621284791436) (w 0x38ee1ed81f7081d 0x38f63dc855f10e9 0x20fa71fc31511b5 0x22fa720c7a90abe))))) (q (q (q (q (w 0x119c0244e438d5a 0x1dd2024c0c50196 0x119e3b0877b1c42 0x1dda637c26518dd) (w 0x80466b47778bda 0x35f619b8d7c99af 0x32726ffc2cf1bfd 0xb346db4c9d8436)) (q (w 0x2476630891c9b6f 0x2b256dc42315b5 0x179c3b940ad8bca 0x19862f386608ee7) (w 0x24da525c2051495 0x88455e4937840a 0x35261108d48957b 0x2f52614c9211851))) (q (q (w 0x39c6454bd598c2 0x36de1ef8db69917 0x352256dc46315b5 0x29a471c4d49859a) (w 0x136621084d89c73 0x2e5651a80291729 0x1fc2148c2911951 0xf842074e45886a)) (q (w 0x392614d8a769c8f 0x226241fc55d107d 0x3552725c6d91326 0x355637b86f30b6e) (w 0x1f1a725ce4b1c2d 0xafc3cb4e4d937a 0x10b450f4e4f912e 0x19f46738676943f)))) (q (q (q (w 0x185445388a90daa 0x208e517882299cf 0x28c2728c4fb0b35 0x1ec2524e538aaa) (w 0x1c7c2ae8c6a80f7 0x227c2ae88749cab 0x20fe41f884c9caf 0x32ce6598cab0fd5)) (q (w 0x2a1272cc2cf081d 0x390c4254a85831a 0x2f1a72dc849108e 0x22c445a87bb0c2a) (w 0x29da458ce4b0ada 0x14942c24bc78416 0x2c6418181370d4e 0x4dc4834e5d89fe))) (q (q (w 0x39862608cf29cbf 0x1dd43d283711199 0xdc43d24e639006 0x37dc3f24e659006) (w 0x9641224e679bea 0x39ae721885c9cd3 0x6be06681af0191 0x36261548d89055d)) (q (w 0x39b63dc8d350f55 0x39ae42c8e6b10b5 0x1ee43db8e430f75 0x39be7258e6b06e2) (w 0x26e44208d3510a5 0x39ce2d285d09ce3 0x249273ac90117c5 0x175424585af0d6e)))))))) (q (q (q (q (q (q (q (w 0x272c36b86d90566 0x21243dc8371151a 0x216c40c8869112e 0x24041f68e751cef) (w 0x39cc2cf4e7587d6 0xfac7338e749cf3 0x39b41e08cf89ceb 0x15b46fd86cf0f56)) (q (w 0x3112458ce6f1162 0xfac4584cf98d5a 0xd3c29486a69163 0x63457b8c8d0b86) (w 0x24544b2859b0ca6 0x39c427d847f194a 0x39747338e631cee 0xfb473a88b107d6))) (q (q (w 0x2a345b08b0e869f 0x2a6454b87490b8e 0x1e8c3d687ab0782 0x37ec45a88b30f66) (w 0xd3c2b685650ad2 0x1fd21a7c3eb07da 0x22c60f287f11c86 0xffa459c1e50fe5)) (q (w 0x33dc50188b596da 0x22cc48ac5d119fa 0x1d2254bc6d30c36 0x2c3440a88671406) (w 0x226430a86210cb6 0xaf433e867b0bca 0x34d2433c5c70b96 0x31e454b48b19162)))) (q (q (q (w 0x22c440c8869112e 0x392c6c7836f06d6 0xfb41f58e5b1cd6 0x1b541138ad89163) (w 0x185448786ad0d32 0x28ba54bc85910ba 0x19e41e0883d0ffa 0x333c368836f06d6)) (q (w 0xaf42b48565119a 0x159454b886715b3 0xb9c6a248678ad2 0x1a640f283ff161a) (w 0x31e444e87f30782 0x2064434888b1092 0x10b426d886710b6 0x296409a85510a9a))) (q (q (w 0x22c42aa855d0ad2 0x219e1f6834f07d6 0xff4458c3c11095 0x216254bc6cf0d5a) (w 0x30bc4234af79c4a 0x333c2e88d350dde 0x2d22617c3eb15ee 0x22fc616867d0992)) (q (w 0xdbc30a88a71152 0x30bc0f287f11c42 0xfb41f58af7057a 0x11fc0c68b08914f) (w 0x2b5448a87750896 0x16943eb8881056e 0x26f44dc8a8d16c2 0x222c43488190ba2))))) (q (q (q (q (w 0x216c4598849111a 0x219c1f683eb114e 0x8cc0bf86f8914f 0x2a64487858f1012) (w 0x214c30a804b0b56 0x200442c883b1006 0x1fc2454c84f10aa 0xaf42e581e51c66)) (q (w 0x15a42b288a915b2 0x154421684db1632 0x296409a854d09f6 0x219c45385550aba) (w 0x22a61f5834f07da 0xa1c244822b1ba9 0x1adc37b860111be 0x265462286cb0d9e))) (q (q (w 0xf0444b85690aca 0x216c44085ab1092 0x136c27d842d1152 0x296409a854d0aa2) (w 0x219c45385550aba 0xd3e1f5834f07da 0x76c3e481871bbd 0x4d455a44898fca)) (q (w 0x1eac09a890690cf 0x15542ae856d14b2 0x3ec0fa815c914f 0x15742a68a589153) (w 0x365c3f248df8aaa 0x39c43387a4920f 0x37ec45b8c1690cf 0x2ad608581350f42)))) (q (q (q (w 0x1efa56cc1f50371 0x241e48381eb03ca 0x241a57bc1e50eb5 0xc8c19281d51a0e) (w 0x7943f84b19861a 0x2bdc4014c1790b2 0x58449f815c985b 0x12240c38af6927f)) (q (w 0x546e24489920e 0x34d442f4af78422 0x227c1f6884d07d6 0x36cc1fe4c2f869e) (w 0x341e19281c098f3 0x2bca6cbca47173d 0x394c2c74af38606 0x7340858db38ba2))) (q (q (w 0x37562aa8a489b8b 0x30bc6efc1e50fed 0xd3e1f5834f10be 0x1424210851b18c9) (w 0xdbc30d8914985f 0x1ab44c98b610da6 0x30be6178b9e922b 0x80c10283ab0ff9)) (q (w 0x1b3c5b6840098cb 0x174c2428a2b0e8e 0x15942d58b61132a 0x237c26d8dfb8ad2) (w 0x26e42b6883f156a 0x20ec421883d0ffa 0x390e1f5834f0cda 0x1fb43f287dd1bf5)))))) (q (q (q (q (q (w 0x136c0be89950826 0x19b455a88df1b66 0x29642b685ab069e 0xfac72189b90aba) (w 0x8345df4ab587da 0x24926d9c20f042e 0x2d8436986f3050e 0x16bc35683c1151a)) (q (w 0x390e2ea85d10916 0x2d8458685691a89 0x392e1e08915151a 0x21ec43183eb10a6) (w 0x220c420887f1016 0x1802729c3ed156a 0x218c4928dd3089a 0xadc58a82a11016))) (q (q (w 0x2d842d783fd0566 0x122c43d83c1151a 0x214c19b85d10baa 0x374e43f868b07d6) (w 0x2db43678cf70de9 0xf045468b6107fa 0x218c4298dd30ad2 0xfac420880b10f6)) (q (w 0x2ad61f68ab51ca6 0x1b4c37986131645 0x1cfc48a87629647 0x24563aa876103fe) (w 0x39926e9c4610891 0x4fc23f8a5909fa 0xb9c2fa83730a72 0x136c39d89410d2a)))) (q (q (q (w 0x18742cf85a10e92 0x16942d985af08aa 0x264c2e885d50da6 0x20ec3568855109e) (w 0x168432c89468beb 0x229c401847f0c9a 0x1ab42ef83370bea 0x35122fac85910ba)) (q (w 0x20544238a8d16c2 0x104422684350e77 0x363c2cf84db0a72 0x29642e885d50b4a) (w 0x13f423f8914928f 0x251c739859f0b42 0xfac55a83ed0bea 0x4d423f87a4922b))) (q (q (w 0x397c2b688df0b46 0x251e2aa855d14b2 0x19642d28a970de1 0x1d8a54bc64d0b42) (w 0x1d540ff873f1c96 0x2a5a6a2c7610ffe 0x296472f8d4508fe 0x177c48a85550aba)) (q (w 0xfac55a83ed0bea 0x245648d82448beb 0x296421a873b181d 0x11fc6d9473b8822) (w 0x17d42cf85a10a02 0x13ec4a3491b956a 0xfb42e8855d14b2 0x246c2d28ab50bea))))) (q (q (q (q (w 0x10c23745f587d6 0x16dc3e440438c72 0x251e13e88da9237 0x1cfc3b081ff1c85) (w 0x1cfe3ff87631006 0xc4c1b786611aa9 0xffc1d383fd04fa 0x246c24583c10752)) (q (w 0x31942e885d51c9a 0x25240b4873f0312 0x82c691473f8bbe 0x29644338e5f11be) (w 0x1cfc2aa855d0ada 0xfac1f68e531292 0x177c2fa834f0cda 0x2164577885c8e7f))) (q (q (w 0x7f60fe80828ec3 0x166a433c91506a9 0x3bc35449158b4a 0xd5c4334a9781da) (w 0x31962ea86d7096e 0x2a4a691c0ef173d 0x363c2cd89b70e76 0x29642ae85d10b4a)) (q (w 0x26de29189c48e77 0x13ec2cd85c30842 0x63432986630e76 0xfb46d9806900ce) (w 0x1cfc1a785f507d6 0x1aac632473b956a 0x3bc0c886a711be 0xfac39d80ed01ce)))) (q (q (q (w 0x2ad439f85f5069e 0x17d667a88508323 0x1cee0f2876110a5 0x1fac3f88aef0fe9) (w 0xf04622473b8e76 0x1fd43f287e3127a 0x157439d473f8fd6 0xfac0c885f50e77)) (q (w 0x30cc0f28c048beb 0x4d4617476183e2 0x33e44294a939cce 0x33840f283b910ba) (w 0x241c0f881d50e7e 0x2a4c1f680fb1232 0xfac73389070bea 0x62c24445f58322))) (q (q (w 0x1cec52c4489920e 0x348c549473b8912 0x17d4733873b026a 0x307a2fac19107d6) (w 0x17f429c8cc70c36 0x1c143b285d9181e 0x5f40e9811b0242 0x20ec42987e50866)) (q (w 0x12c345884f1002 0x10ce52c855d1b1e 0x1dcc11982b31a6d 0x123421a8a9f190e) (w 0xf0462286f70d6a 0x15740258c270b9a 0x1f8c3ee87e70fd6 0xcdc52c843303ca))))))) (q (q (q (q (q (q (w 0x305c733813f0cda 0x16ac6cb443387d6 0x214c3f2817d0e77 0x1c54326473f9076) (w 0x265c23882330872 0x2e7c26d8a9f0b1a 0x1bdc0bf86b50cb2 0x309c1e0873b188a)) (q (w 0x1f8c3ee87ed0fd6 0x4d439f871583ca 0x399c1a78c2d0866 0x1cfe1f58191182e) (w 0x2a4e52c855d1521 0x3ec07984db09fe 0xfb439f8303025a 0xfac7338907182e))) (q (q (w 0x214a39fc5f50322 0x1c5409a83eb0e76 0xd3c6168433026a 0x122460b8e6702d2) (w 0x1b5a219c3eb0322 0x57238ac3571656 0x237c38a83551cd2 0x3b407380e101de)) (q (w 0x1cfc73384890866 0x6440ea83eb0bea 0x22ec23d8b0881c3 0xf1458644338aee) (w 0x94c30d837319fa 0x1cdc35689930da6 0x2aec09086fd0e0e 0x29642ae8c0f0a7a)))) (q (q (q (w 0x200442a884f0096 0x1d821b9c83b10ba 0xd543448379059a 0x2b9447382451782) (w 0xdcc09a84330aa2 0xd3c19b88570fca 0x7547338c17027e 0x30b41f68b19120e)) (q (w 0xfac0c880e103e2 0xfe434686d686e7 0x5411982ad0c06 0x10d429e8539190e) (w 0x1f743f3804b0aba 0xde4619448983ca 0x9145e083550d12 0x10cc2a88ae511ce))) (q (q (w 0x1fd42448a59026a 0x2c641b981e50fde 0xd3c19b8c2d07da 0x4fc48381f103aa) (w 0x6440708c171cce 0x2e4591424587d6 0x6f40dd83b90176 0xd5c4548041154a)) (q (w 0x217445386ad1326 0x4b40f881d510ae 0xfb44838e6701f6 0xd3c0c880e1048a) (w 0x9ec626437387d6 0x16bc2d986590ee6 0xf0430d8b0d0de6 0x1f9c336893d0da6))))) (q (q (q (q (w 0x2962219c55d0fc6 0x7943fa84331742 0x91409683ed06e6 0x305c733834f0bbe) (w 0x9161f5819101c2 0x25dc26d84fb1525 0x4b45434373982e 0xdcc61685010606)) (q (w 0x241c733824507da 0x9161f5819101c2 0xdce0c681891859 0xfac0708907048a) (w 0x261c2de40e18322 0x26b424289248323 0x1b6435b86b50b9a 0x215a122c5ab0dae))) (q (q (w 0x3772219c7ef03ca 0xf0469f448989ce 0x17d609b8cc089cf 0x1aa230dc0051729) (w 0x168a346c30309fe 0x17bc34047158a8e 0x4dc5d0473b8bda 0x1d8622f84488e7f)) (q (w 0x2552453ce1b1665 0x11fc2cd48df89fa 0x25566be8d3891cf 0x286a543c2cb1951) (w 0x25c64c389ef12e2 0x20d444b823111b9 0x83c10a8bc69527 0x2c665da88f6956b)))) (q (q (q (w 0x88c10e83951241 0x2c8e3148ac4872b 0x41a595c45b0a91 0x2b6c4d4410781ca) (w 0x105e20b8a0c9667 0x15424b1c963104d 0x163a506c029004a 0x7944294b9582fa)) (q (w 0x5dc2764ba18fd6 0x204e4098a1289db 0x2ed620f84210b79 0x343a5e0c6bd13c5) (w 0x1f743fb8a8d056e 0x2f1e1e087ed0fce 0x2a562e88a951a2d 0x642632c231055d))) (q (q (w 0x64654085dd093e 0x12e425e8b650d71 0x31144dc85d30a2e 0x18dc3328c008d73) (w 0x1ae2643c6890d0e 0x16943f38bc70d92 0x204a35cc3c10d16 0x169435c8bc782fa)) (q (w 0x92c49c46b98782 0xfec2ff8439050e 0x1b2c36785d70bfa 0x12dc24c85cd13f2) (w 0x1adc37b865912d6 0x204c622818102fe 0x1fb41e085a50fee 0x1fc43f787dd0fce)))))) (q (q (q (q (q (w 0x30cc57083ee9273 0x16f424c8c869a1f 0x27141f7851d15c2 0x2ed41cd89391a1e) (w 0x2f1c35c81f10322 0x271235cc5a50782 0x2ed42d28b9509b6 0x1ae43f289398322)) (q (w 0x2f1e1ab8c888d73 0x126440f4c899a2e 0x2a546448884903f 0x1fac4298ba10782) (w 0x36fa35cc5a50d72 0x32261658bfb1846 0x343e24c849f12d5 0x348e2de851d1389))) (q (q (w 0x64469ccbb51a1e 0x207c6914d458fde 0x1ae45da8d451912 0x153a49cc9390322) (w 0x207a2a7c00501d2 0x21f469c4c8985aa 0x2aaa43ec9390322 0x130c58b87910cb2)) (q (w 0x174425b84b9097a 0x2aae43d88630ba6 0xe446448da90dc5 0x77c0f187b10f22) (w 0x1fac43e86c91556 0x1a2c2d286b91272 0x21f631b89d08d73 0xdfc371854f11d5)))) (q (q (q (w 0xdfe28e85290d4e 0x5ce1e581731025 0x243a2a7ca9f1691 0x1f742a74235846a) (w 0x1f922a7c17d0fce 0x5f43f9854f1516 0x153e40986f70dea 0x159451786eb1481)) (q (w 0x13044ee8a9f135e 0x213c42d88590c2a 0x153c1e083c51002 0x217c27387f68a9f) (w 0x16940c8854f1027 0x8b41a2454f8d72 0x10e411a422d86ca 0x389454f8565132e))) (q (q (w 0x1fb43f887dd0fc2 0x163c2c6817f0fe6 0xfac4e284db172a 0x6445da854f0b4a) (w 0x2e543fb42358d72 0x169411a89c509b6 0x1b5211ac191176a 0x2d2451786f50632)) (q (w 0x1c842ec85ff0496 0x2a7c33e85651012 0x2a642608e25135e 0x21ec431868b0b4a) (w 0x64443f86151016 0x8d444286b91102 0x31143558974846b 0x2e543f287ef0782))))) (q (q (q (q (w 0x27145da85a509b6 0x8d435c8191176a 0xd2e074834a8497 0x1a8a2a7c5f112e9) (w 0x30aa36fc6df0c0a 0x232c4e247ef83be 0x10ac24f84930a9e 0xe6c0c88bb506fe)) (q (w 0x8d412585f10d72 0x16945d085d28497 0x1ae412588810982 0x271434e8a1a8497) (w 0x124c35c88cb8a9e 0x2ed40c8837f0b7a 0x8d61cd82350496 0x389442d84e70fe5))) (q (q (w 0x204c4b589b9182e 0x127c24c84270aaa 0x92c5d085d08497 0x16f45da85550b4a) (w 0x92e0c882350a46 0x92c2bc8e670ba1 0x92e11a85550b4a 0x22021bfc08f001d)) (q (w 0x35040e944e78982 0xf2423a84a9048a 0x5f469f89eb078a 0x20644348897106a) (w 0x27743f9889f1116 0x277444042458b9a 0x15541f5896b048a 0x322470085d0848b)))) (q (q (q (w 0x1fca35cc5550b4a 0x27743dc881383be 0x15e435c89398ba2 0x64412285a50aaa) (w 0x16f42138499093e 0x169411a8523176a 0x10fc4c242358496 0x2e6c07486a8848b)) (q (w 0x4bc0af424b8a9a 0x13043f946b981f6 0x27461b5870092eb 0x1fc2545c2bd07f5) (w 0x2a663fb87f313aa 0x216a555c1eb0fad 0x2d5420048cf919e 0x216463288269693))) (q (q (w 0x33c46104c8997ea 0xb341698bb699e3 0x153426d858c9a47 0x20ec0f287e29a73) (w 0x46408f81849a83 0x27470c8bdf039e 0x67411887eb1742 0x83a431c80b10c6)) (q (w 0x38ea6a2c18b030e 0x175c5804d55871a 0x15942768dfa9b2f 0x174c2e88dc50972) (w 0x1ff429887e303ca 0x2a7c41d883d1086 0x1a2c336884d0b4a 0x130471944ed846a)))))))))) (q (q (q (w 0x13b442482bd1b53 0x213441d8191108e 0x14744db44ed846a 0x159415a8d0c936f) (w 0x13044ee8e3319ce 0x126424f896b1092 0x2a7c4db85bd0906 0x64442383eb104a)) (q (w 0x20f442684ed176a 0x169442287fd1086 0x79461544ed846a 0x21161b1897e907b) (w 0x2ed44db8d0f0b79 0x32e43f8497f8322 0x32e61a183410462 0x32e43d38b5b1395))) (q (q (w 0x258c4ac49cb96aa 0x272e4e58859104e 0x32fc44b8c170ce9 0x2d6e2aa834112b2) (w 0x1f82673c9dd113d 0x335241ec835107a 0x272e4e58731079e 0x104c398831519a9)) (q (w 0x7144664cd580aa 0x335454983630686 0x15442168a99115e 0x15400889cb19b2) (w 0x16342c78ab50826 0x1a2c4e284db09fe 0x8af907a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,79790875162158180539179022),(23,126457193234599),(26,8966144564796388343986),(33,4888595568657767060404891605606545),(36,435805674616520401644369838214),(43,508955142243352590),(55,12953460790),(56,44531004028663239178086170507574640650),(61,71334740861516989502693515),(65,544755279439118145865691332752),(68,2951695242168969003015),(79,1179791),(80,6912925713),(85,7121262966551994310710),(86,297137347494716228791800496162),(110,102158511920029105136517204),(112,1117019163707097209),(126,64383048328715367900954771),(130,100059182276625),(131,954879131560116373),(132,121508719665298),(149,118477903405421912725274630),(166,1121530463943147702),(181,123615100178952994481725446),(185,1094425293093298205),(193,1338782645162543749576811622776838),(194,1825580289944514897476308764278790),(200,133606166733018),(202,102265051635847),(203,119859250954395),(204,7822338331537795268742),(207,75263159357832243644145800),(215,62871116281940435107168392),(235,265742616665235481),(243,10470228001),(244,10470162465),(248,12886081569),(254,4462635250374772020399927075176592),(255,80273610948643),(260,1026919682631073959),(261,94018043199622),(262,98416089710726),(263,124804368777350),(264,14905419600110310195234),(265,92918531571846),(266,95117554827398),(267,99515601338502),(274,23757373539),(278,544992183451983894),(282,1094496220117393467),(283,10847144912192706764806),(286,15503081502),(288,100066833784966),(289,126456052383911),(290,8412683683695116361863),(291,126456052375686),(293,73450582442805770187129014),(301,39216688545572550453213186462837874828),(311,1342104577746755594),(316,102266125508746),(327,1085497817962438868),(328,1067478468093370536),(332,4462605538907061055616509398958228),(353,292764215100571665),(366,131954281685136),(367,136903694680169),(369,117660227911766),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(384,1044953873154768926),(387,837769598330101906),(388,1089973376620331187),(389,1089971177462849682),(390,1089973376486105234),(391,1089973376620322962),(421,102266997989527),(422,1121529914053157080),(423,1117024664419754118),(441,8080538681735304495137),(446,869296444452053046),(447,657604719695413263),(449,1121521114201645228),(458,1121522214183026840),(460,1116994424628682904),(462,117570471175457090184601610),(517,614088687900872197106937569428),(523,3763581666092763922438),(526,14794739153262386675778),(537,15369502753),(541,12027736550504451858438),(544,1044936274593112094),(556,1121528814205984944),(563,614090803520885369427733446712),(571,1486237360156401674),(580,19109680895795185690677187267669344262),(619,16107839632),(620,14295900304),(622,2028466291749516060052333485178886),(627,131956025802833),(629,12470404365078758055954),(630,74962366929142210520105051),(631,12470512453668838203410),(674,14564253847),(677,68916704763853643288092819),(679,9187577558973267247304),(689,1121530463943147701),(704,136354006220952),(705,819754099772031030),(706,9150553451042148909206),(728,15052993575241854238749),(730,409863304178303007),(735,14832844956),(736,119861331779735),(743,265729972281516046),(748,23757471843),(749,15838961803),(751,16242229475),(760,16711983320),(762,73450656243292862095245459),(763,117570471193471488694116358),(781,8929206034601757237383),(785,13282160193960348811304),(786,1121523863249158325),(787,108807751488354105707266086),(798,1117024664621465800),(799,1080992019110232232),(800,134706416558269),(801,1117024664621220008),(804,11326751249810657181730),(816,33853944681719847509622818),(819,112713499254954),(821,131957301805228),(826,4464621020978478514208),(838,1094498968694874259),(860,65289927079803932852248712),(865,136355885498580),(866,134706416484532),(867,136355885252788),(878,35737819283481),(879,75264635376620353927921863),(892,14351864145614343323654),(893,16443613244),(894,14499438098204019736582),(895,14647012050793696149510),(896,14315123789751604543522),(897,2312442300355490579888528234397714),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,3350793),(904,65288783476248604570755222),(906,8080642289268698595479),(908,2028399433919380983149711151349784),(909,14647165183078376472610),(910,14499591248083033849922),(911,963869287847886934),(912,3187043),(913,990912324880752787),(915,3186987),(918,3186995),(920,282270278373146871828672757766),(921,3350835),(925,16175112400),(926,3350845),(927,8486488680434569994374),(928,2028448957264014187361744988487686),(929,3219787),(930,3318091),(931,14942313105852063088706),(932,15052993570294320398402),(935,36271648796553706417479720),(936,3318099),(938,80273610948709),(940,3187027),(941,80273610948638),(944,128108541304966),(945,1089951383434608754),(952,1094507216106086601),(953,33853944717761840547381292),(954,1080944184179867760),(955,1094502817254269082),(956,810742502202245148),(957,1116972981198831736),(958,2147737626),(960,12482723855),(963,3357699279667662995487),(970,810742502202146832),(975,1080962878159519856),(978,684627416971264024),(993,1080983767000760358),(1007,1117024664621293736),(1015,62128581238809),(1021,819735405792378934),(1023,837749804301860922),(1025,864771402066083904),(1026,63228025987101),(1028,14315123807345938333762),(1030,981864992377716826),(1032,15436406921),(1033,131948911796249),(1035,8892357563211104788625),(1037,292766415130460189),(1039,132505983885488),(1041,1293597046426616812937545711566062309217730594),(1054,1080963972301594678),(1055,1117010367815032890),(1058,73446708122085550532780070),(1073,65893541425843366875578423),(1075,596756619844855431290793672838),(1086,1121528812863414441),(1092,1035926881885814886),(1100,9150675058121249792105),(1105,105562780868657),(1106,7583907910),(1107,9150666051479267909830),(1108,55616380669045303061651592),(1109,125359158403281),(1110,56631426072631),(1111,12455259608283228969451670358726244776815693974673845870141498),(1112,1089973372055986237),(1113,131948912058401),(1114,122105197422659253173501984),(1115,409860003831472150),(1116,133606233923782),(1117,1026940026482163865),(1118,48383880863775),(1119,544999334170386520),(1120,8486484160886587252763),(1121,131951059673118),(1122,74962256293719262832951494),(1123,1026940026280878283),(1124,56628540211242),(1125,5050921702712394304942402755444936),(1126,62126769504288),(1127,8855301932278463569979),(1128,1040450275608043655),(1129,409860003831472142),(1130,409863304178294798),(1131,4464621016580431937568),(1132,1094477525801844870),(1133,282280554095039643588122443794),(1134,544971292731129894),(1135,990912328974688403),(1136,136355885252793),(1137,66527701721141),(1138,118211527385238),(1139,120960977617035),(1140,30238650343438),(1141,837771247731761298),(1142,1121523864993988761),(1143,963850593868234838),(1144,55314591967526261657600136),(1145,707150362641645626),(1146,2028448957264014187371642338213922),(1147,1094495120471548102),(1148,9150548936445525671993),(1149,1117010367546597430),(1150,75263602133733207933354120),(1151,1121530462063755417),(1152,136353804386393),(1153,2434136759790973803798492227059736),(1154,16309330098),(1155,12886179873),(1156,133606502359210),(1157,9187528005075795230806),(1158,35737349390365),(1159,544997684231585830),(1160,614054529363309102598229131288),(1161,66196252509633430609363084),(1162,120410617757789),(1163,972895731307430035),(1164,118211795427475),(1165,105563586011200),(1166,9150670557827942449320),(1167,1035930179346415643),(1168,16711983288),(1169,614091105273031192835504939157),(1170,2454431560583041301546289728946210),(1171,13557538989),(1172,131957301846188),(1173,35737886261265),(1174,6494024117452704669832),(1175,8080646800016091431062),(1176,1116998273120780461),(1177,1035947773277192231),(1178,65289669010057027776749704),(1179,2028404386284037923462673126735878),(1180,131951596634200),(1181,544998782736703544),(1182,136347294523422),(1183,455612715245090992391564951686),(1184,66528171671602),(1185,121510196510876),(1186,1116976274834137143),(1187,2312442299146564760276648040136722),(1188,15167873163),(1189,1085497266260017296),(1190,15167774859),(1191,544971292731113504),(1192,864757652734271518),(1193,7969930299079226622057),(1194,963870386016411671),(1195,517946946456313882),(1196,56628607377458),(1197,132506722107441),(1198,108807788399861599707005000),(1199,128100017651782),(1200,131951059542065),(1201,9150449851754151936057),(1202,1094495120404332698),(1203,864776894657568827),(1204,1026942225639637192),(1205,74962293209726508034818248),(1206,8080646800015419990166),(1207,13557383277),(1208,74962367014716101736767688),(1209,616567288431679170618536394952),(1210,16106790942),(1211,120410617364619),(1212,58337054090517623562469515),(1213,1121529363693240532),(1214,1049464071731683532),(1215,74962367019219701028569303),(1216,119311374540934),(1217,1094495120471548054),(1218,8412683683694915035271),(1219,133605831188693),(1220,1094498968963555482),(1221,136905573990569),(1222,118211594494102),(1223,819734300642762767),(1224,120410617782426),(1225,66528171720760),(1226,6107578442),(1227,247615514018863101733507317766),(1228,134156727935186),(1229,35737886261277),(1230,1085497268139204777),(1231,109412682498185),(1232,1121528813870252208),(1233,132502963167313),(1234,133605831123122),(1235,265729972281516054),(1236,68916704768357243251392650),(1237,515043509127709532471063355532),(1238,6107512858),(1239,7584186472),(1240,391843406298734618),(1241,396364600662482975),(1242,1085494518957400233),(1243,1035949424760234184),(1244,6107627552),(1245,126455716831366),(1246,5905842205),(1247,15052993570294655942722),(1248,55616491349509745386070151),(1249,117657945710681),(1250,1035946675981140168),(1251,544983387359035417),(1252,118761685926023),(1254,1121530462130856089),(1255,1012661248707141040763291418634),(1256,960678044181140015910979174434),(1257,7584186433),(1258,544997684231815238),(1259,1121523315976634537),(1260,1121523315976364201),(1261,1121529913046130869),(1262,7584055384),(1263,1094502268303753416),(1264,1044962122311319752),(1265,1121530463808970968),(1266,1080992019110232231),(1267,16442425404),(1268,1121529911972389045),(1269,414381198463688735),(1270,120960977617101),(1271,1117026313418997970),(1272,9187514494833447813320),(1273,1121530461929537689),(1274,120410617634955),(1275,73752592536779443454320793),(1276,129757540466892),(1277,9039940542243771400392),(1278,132506990280809),(1279,62129319895114),(1280,1121528814205984976),(1281,15089887047995372142626),(1282,9187573055923462799573),(1283,2028456387322249135360833805762570),(1284,133055739748507),(1285,83571004612638),(1286,118761685377159),(1287,123616539322239865447612450),(1288,12507189738243388162054),(1289,8965919311140156309530),(1290,127558852591655),(1291,284756435575738605669514952710),(1292,517964540253012019),(1293,131956563747018),(1294,1094506666350182602),(1295,118761684787223),(1296,544999332492271641),(1297,247615514129584100224161562642),(1298,9187523502575880781906),(1299,134705409056850),(1300,2434166482744992868098160277864488),(1301,287235942726920625486041776194),(1302,2271889873848535090615370251567138),(1303,279807395206457740615961870370),(1304,118761685434451),(1305,544757697290793403921059741836),(1306,118211594018951),(1307,14462706768234112671750),(1308,124802287943730),(1309,70427898814747242860322966),(1310,14563549276),(1311,35738154893337),(1312,544999334170198057),(1313,8929206035155875692742),(1314,8929264583050610270409),(1315,116004651491354),(1316,118761685925911),(1317,30225580726326077035995175),(1318,1121523315976626377),(1319,129757540466889),(1320,132506990485680),(1321,1085495067505336465),(1322,9150679562278284198098),(1323,133606502359242),(1324,117660630597718),(1325,972895730301067417),(1326,1044962121573015718),(1327,6241755206),(1328,123615616849935886723506194),(1329,102158438020457321854566470),(1330,120960977428619),(1331,120960977182859),(1332,132506319544525),(1333,68915893012521213693763723),(1334,968389381894381703),(1335,1486237360424845382),(1336,62871706699349633019265160),(1337,118207567044679),(1338,8892199941622528737425),(1339,131956563345578),(1340,70124486732194071539032209),(1341,127008761258150),(1342,136355885162676),(1343,136355885252797),(1344,1094504467327066330),(1345,1040450275608019079),(1346,1094495120403964043),(1347,72846193216372715340259496),(1348,8929215044004330766538),(1349,62126769537080),(1350,35738087718944),(1351,134704335896755),(1352,56630755123282),(1354,4464526432741584273439),(1355,133605830647955),(1357,118761684885527),(1358,116006262300722),(1359,8120926281),(1360,120960977158219),(1361,5368971293),(1362,1026942225773822109),(1363,247615211787430718275924312130),(1364,896308694488260742),(1365,1080949679992610849),(1366,1044962122311057576),(1367,1121523315238314134),(1368,136901546647641),(1369,136905572950073),(1370,131951194357894),(1371,1026941125792456904),(1372,132506722082961),(1373,517961790601289747),(1374,9187564032779745624237),(1375,1121521666105204940),(1376,102266125508763),(1377,5839167568),(1378,1044962122311344342),(1379,1121521666105114777),(1380,9187568547375831818456),(1381,75264561580636860640370904),(1382,1121529364297220297),(1383,1062960575217500315),(1384,1121523865061171353),(1385,35738087784480),(1386,1094495670428213395),(1387,1121528813870399704),(1388,56825306493165181198278796),(1389,136905439715529),(1390,2332732147272075922218301071310879),(1391,120410281820243),(1392,1121529912375042229),(1393,134706416484541),(1394,65288746528717261354746001),(1395,75263602025646816876478609),(1396,864788446711185552),(1397,972895730300936330),(1398,15839084643),(1399,517970588104065111),(1400,544999333566095415),(1401,1094498968963309715),(1402,1121514518809747640),(1403,16616688715104353277841031299877453839),(1404,8412701700842472407194),(1405,53199119357155448965939336),(1406,129755929460835),(1407,8892357580805237178544),(1408,124258371453066),(1409,1121515068766748853),(1410,1103507267192979656),(1411,1121530463204868153),(1412,8412701696994047139994),(1413,63228495716405),(1414,66528171753532),(1415,123616834470152191827386402),(1416,2029367051181713776667),(1417,391843406298734606),(1418,2312442300960211771139970346336296),(1419,2434171435411844410366175868420162),(1420,601708682971479263127449272524),(1421,1121529913046376658),(1422,7583907854),(1423,1085495067505270953),(1424,136354006221005),(1425,9187564043226314383574),(1426,1117020815256895700),(1427,851282596369686674),(1428,1085497268072095913),(1429,972895731106586825),(1430,98414009008210),(1431,1044962120432017543),(1432,1089990971155439762),(1433,5050919223204984827975908843937930),(1434,1121523315305160857),(1435,100067437764751),(1436,517963990832963606),(1437,58337349238422802915295372),(1438,1121523865061171361),(1439,72846340947973834312122568),(1440,1121523865061171369),(1441,134706416525492),(1442,9187568547375093317812),(1443,1117024664621359281),(1444,9150404799259365212192),(1445,111611974123661),(1446,74962367014717751138255046),(1447,116009685147786),(1448,100059920646177),(1449,7748452263954849112118),(1450,1116992773347090489),(1451,133606166577322),(1452,59379802398749),(1453,41210936217155277842278201469859979314),(1454,299615645683329272013247643682),(1455,123615100291544634567647238),(1456,66524815990816),(1457,50581561876533),(1458,50581897388064),(1459,14315123796898967068706),(1460,122407096840658888262115334),(1461,292766414929133593),(1462,14905419607257672720418),(1463,100059182276633),(1464,133605831155925),(1465,29922832695026112912244742),(1466,133606166700245),(1467,120960977551507),(1468,5906112541),(1469,132505111470256),(1470,7121294492848293650486),(1471,8117414157133615882380),(1472,35738087735338),(1473,8966158076695654613196),(1474,601707171482019217629267410998),(1475,1121529913046163637),(1476,544994935586914384),(1477,255045873673483131460744527882),(1478,409845160357371918),(1479,1049465171511795922),(1480,16616688732437931716369072554770653190),(1481,8412701705241055789210),(1482,414381199000559647),(1483,98416425255046),(1484,1094498968695120058),(1485,8966135548799832473746),(1486,1035946125889290383),(1487,1035946125889290374),(1488,119859653066785),(1489,1094498968963571890),(1490,1094498968963571893),(1491,16616688737389691836617105506075492358),(1492,73450582456316567458594962),(1493,292764215570333721),(1494,1040455772025569414),(1495,65288783381671362860073107),(1496,131957301944492),(1497,8412701704141543784598),(1498,14832845001),(1499,837768498281513018),(1500,1080966174814453809),(1501,11031603344631304355874),(1502,517946396499173414),(1503,1117026313418735794),(1504,9187573055923462799541),(1505,1017933926067683482),(1506,127008760782983),(1507,1121515060645560377),(1508,69823878784448976383066262),(1509,1040450275608436886),(1510,9150666052579047956630),(1511,1089992620221554834),(1512,1121528813870399654),(1513,247607957310063222529049509919),(1514,1121528813937164464),(1515,9187577545770603921478),(1516,15168282794),(1517,869283249037123614),(1518,1179663),(1519,2147737622),(1520,981890277789138976),(1521,7584022560),(1522,396364601467789343),(1523,62871706577752443885592712),(1524,63777848959005),(1525,14362001423),(1526,119856968712225),(1527,1080966175620202523),(1528,132506319167658),(1529,869298643206905886),(1530,12885426191),(1531,62871226962395530910769183),(1532,83015275634702),(1533,1085473625149415454),(1534,1089970077414260850),(1535,120406858768467),(1536,98967590600734),(1537,57181517570103),(1538,864790096045736000),(1539,131956563386538),(1540,66524144877609),(1541,1040455773099180166),(1542,133606166544550),(1543,1035945574924869696),(1544,133606233923750),(1545,995415378779332754),(1546,65289410570967669760229511),(1547,126456722931745),(1548,8966153565944704819334),(1549,9187505475537685807239),(1550,14631010397),(1551,247615514129579596624601300998),(1552,7969961829223346929810),(1553,1121502422503882782),(1554,132504708554922),(1555,14630494238),(1556,75264561576132708304060583),(1557,7584055328),(1558,864771402066083873),(1559,73148498570861897797746822),(1560,1085494518957547689),(1561,1085466478122246174),(1562,65289410570967669760229521),(1563,65289410719586457463455889),(1564,914332989407846546),(1565,1085492868750647441),(1566,990912328639144093),(1567,599232500292505206097327055048),(1568,1117024664621359272),(1569,133606166700233),(1570,7785373756),(1571,7651246110),(1572,1080963972033069088),(1573,508955142243352607),(1574,129757540204716),(1575,6715123797972520190000),(1576,65288783476248604570755208),(1577,85214298890254),(1578,1876186),(1579,12214255631),(1580,7584153648),(1581,131953609809974),(1582,6936804533563976482933),(1583,14832836721),(1584,16175112368),(1585,2080587798),(1586,56628540162062),(1587,9150666051479267508390),(1588,1094504467326779569),(1589,1116991675178483832),(1590,1089988765688963158),(1591,128103306305670),(1592,8412701705241055862938),(1593,9150675030637351862389),(1594,124806650757288),(1595,134706416476340),(1596,486424497910882336),(1597,1116992770998689846),(1598,544999334170386488),(1599,1099011914909573335),(1600,1094495120471548039),(1601,1012654900665982928595003260938),(1602,990912328102273181),(1603,9187564030578843320350),(1604,1035933479625818154),(1605,85222285762590),(1606,8412710711340798935190),(1607,20106946725783877926627040471493705762),(1608,136903225057464),(1609,968374535332282392),(1610,131951059410974),(1611,698140964632444958),(1612,8080367522406791356466),(1613,1121529363692978356),(1614,1121529363625943209),(1615,20106926475568271488631507921637015586),(1616,9187577554575019221164),(1617,517946396499173398),(1618,1094495120404078731),(1619,810742502202212376),(1620,1026919682631098536),(1621,981870484633411611),(1622,8043483010116975058958),(1623,9187564043226314096808),(1624,963870386016215063),(1625,119857236893723),(1626,6862891406993494630427),(1627,963872585039691799),(1628,1035911480937472050),(1629,133606166577325),(1630,66526628151321),(1631,1117019163639873575),(1632,8966144560948835467414),(1633,4966629407),(1634,1094495120404390089),(1635,56630687907871),(1636,391843957598109727),(1637,7969961829223145488518),(1638,11476008998),(1639,62126769537056),(1640,132505849667754),(1641,265742617134940179),(1643,1819518574713471015),(1644,968367938397724810),(1645,1121523315305357481),(1646,3221536799),(1647,136355885498585),(1648,539805937133561809179447034001),(1649,13282160193960348950568),(1650,17594266599441),(1651,1117024657037033560),(1652,131954281414705),(1653,1080969476101775532),(1654,837769598330101899),(1655,594274090083926924079702065292),(1656,7969961829223347151000),(1657,56630687957006),(1658,117653516066849),(1659,1824012830908153922),(1660,66528171745340),(1661,1342104578015199270),(1662,1837523629790265410),(1663,8120770592),(1664,123617129618052973334986786),(1665,963885782534955094),(1666,7896048723000072126550),(1667,66497856869826268782346380),(1668,544997684231815223),(1669,1040455773099180175),(1671,74962293182703810289180872),(1672,30831298194872739230449698),(1673,1121530463808970936),(1674,65289410679054060817121425),(1675,35738154893343),(1676,18136064266755552825303066),(1677,270248416590946333),(1678,8194393096125162813400294109806626),(1679,247616118039010507887974088738),(1680,1121529912375124149),(1681,8892168412026620747834),(1682,64684246671374755394920582),(1683,1085494517279621265),(1684,134704335314994),(1685,66498926925102680015872140),(1686,30238717501447),(1687,14942159955973921456143),(1688,1121528813869506649),(1689,1121523314298642585),(1690,62126769528864),(1691,32438814613542),(1692,7969961796231957798986),(1693,960678044181094977166329085986),(1694,72846525428928117055299752),(1695,1094424741257109535),(1696,105565598990369),(1697,2434136767347830231678982132613144),(1698,1022419930287661190),(1699,13557440685),(1700,1121528812594897041),(1701,8892294512816187121750),(1702,1010190205586479565911896899594),(1703,101709188128800),(1704,50031738748959),(1705,65288746582760457151651976),(1706,7121285482350571135129),(1707,9150404801458388541468),(1708,136354072559709),(1709,544971292730982417),(1710,950307905725718559),(1711,75264229273503114548084790),(1712,100065222467638),(1713,56631426211895),(1714,960671696029278924051612762146),(1715,1825580289944514910987658006249487),(1716,9187564043226381377712),(1717,1121529912039489715),(1718,1121528813870096557),(1719,5839069206),(1720,112713499369645),(1721,105557411495958),(1722,1819486138248028170),(1723,1049431081818857606),(1724,16107307089),(1725,8412670170694258139277),(1726,83568722632727),(1727,132506319282349),(1728,47830903545881),(1729,1121530462130839705),(1730,56628540211214),(1731,8560329705972183736487),(1732,105560699912230),(1733,119856431865872),(1734,121510062260368),(1735,8121000024),(1736,1121528813870317752),(1737,8043744286519219970071),(1738,35737886392351),(1739,111063157784675),(1740,66497856833787026402918545),(1741,53198971783200660266270860),(1742,247616118039010515035940519970),(1743,119859250946183),(1744,8707655931444491026493),(1745,6863008500583537827867),(1746,66498483964537087903039633),(1747,8892321549808993648780),(1748,66528037625904),(1749,66196547657538609962229900),(1750,55617266144289887205113992),(1751,122406174435901208373977103),(1752,544997681681326112),(1753,1117026308049682566),(1754,62870046285209169762017416),(1755,1085470326144606353),(1756,55616823422429918951276689),(1757,824242854582894622),(1758,94015156838448),(1760,1121529912375025817),(1761,56631426211878),(1762,7932514332890752081946),(1763,564566249851307184059699069068),(1764,64684505060910222651138134),(1765,74960116241692341310070841),(1766,75263491412736369298186390),(1767,9150566947541339070491),(1768,4243192539750297198647),(1769,126457192980614),(1770,118211593576471),(1771,6493974569610265067601),(1772,1121528813870252141),(1773,1121529913448792245),(1775,136347495440417),(1776,1026919682966642856),(1777,1049464069583937707),(1778,837755296490463263),(1779,74962256293718160368271494),(1780,837748699420696607),(1781,32437673631766),(1782,125909249507500),(1783,117657408552975),(1784,986399930166952070),(1785,409860003764289553),(1786,105563317084191),(1787,10201079841),(1788,981883686357368922),(1790,127558852329543),(1791,869293696008462448),(1792,10201727009),(1793,7584047192),(1794,869295894763380881),(1795,73147133381172415805235314),(1796,8043649714780571410522),(1797,1117026313419038930),(1798,584374196584054767858239045771),(1799,66800715464475091397607563),(1800,8043618164835040354326),(1801,8412584596254762442891),(1802,133050571571281),(1803,9150675063618673508408),(1806,7121285486749087408273),(1807,124258371461259),(1808,544997684231733304),(1809,66498041368780108440174737),(1810,66528037625944),(1811,122105677195626758332022818),(1812,1080994214576455824),(1813,564558995374124356240726499467),(1814,8043618171433854951451),(1815,2129900615736198756450881027457048),(1816,62870636594530327215554694),(1817,544997684231667760),(1818,8043483010116975058966),(1819,1040455771018895529),(1820,1089995369336193229),(1821,7121285486749087408281),(1822,1080981568514555993),(1823,282280554353303067819310907410),(1824,963872585039945786),(1826,126449676247070),(1827,7121271974300937879709),(1828,1080994217864962218),(1831,1080990364070625329),(1832,1094495670428688586),(1834,9150548929847785488473),(1835,1117024663345430617),(1836,7121289990348245041297),(1840,62129319895054),(1843,12886147105),(1849,14831779872),(1852,986403777450541088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c02a80110e61 0x13fc2c6858f156a 0x1aac18b86a709b6 0xd8c36b8b5b0d16) (w 0xec4457855519ce 0x25c432985d704ee 0x17fa18bc5a5107a 0x1854118826915fa)) (q (w 0x216442f88271912 0x127c249831710b6 0x13b411a89b70b7a 0xfa44bf8191176a) (w 0x10a42de431789da 0xfb418b483d884e 0x333218bc4ed107a 0x207c32984ed8562))) (q (q (w 0x30aa457c493093e 0x8c445788491a82 0x8d441288470b4a 0x2ed40c889b70b7a) (w 0x33840ea8400915f 0x25c664483570656 0x15542bc8df70ba1 0x1af464489710dc6)) (q (w 0xebc1da8ae91952 0x194c158863704d2 0x169440f86811ae2 0x124c24f8499107a) (w 0x8c441a49718b7a 0x1a742a7497f912e 0x15e449c469d938a 0x1694326869d0aaa)))) (q (q (q (w 0x127c18b85bf12e2 0x26dc2de88af0926 0x36f2457cbb50322 0x127c40f86530562) (w 0x155446549398926 0x209449c884913ba 0x124c11a85a5108e 0x2ed40c889b70b7a)) (q (w 0x22be45783e9062e 0x16f455f85290a9d 0x219a2a7c83d176a 0x27a457080030b82) (w 0xe0c5db827905f2 0x19343298d470c6e 0x127c249881f0d02 0x8d44db85bd0932))) (q (q (w 0x22bc0c88bb5062e 0x1e0413482aa8707 0x212415e869d0caa 0x212441d85a5147a) (w 0xe0c2a7849f0926 0x6445da8317046a 0x22bc1f588af07da 0x644431887e862f)) (q (w 0xc5c41682350b7e 0x8d418b884107d2 0xc5c11a884107da 0x8d60a481b88323) (w 0x30fa18bc2d1150d 0xe0e0c889c5136e 0x2c0a2a7c6371681 0x2d142a745c18712))))) (q (q (q (q (w 0x1a7610d8637071e 0x20f665889550fc1 0x2af21a4c34911d5 0x207c21548638596) (w 0x73445b8cb490cf 0x186e012861a915f 0x31da465ca1f0965 0x24e64f18d91065a)) (q (w 0x1d224aac0730375 0x37f24b8c5670ad6 0x12ca4e5c4b3044e 0x4dc48b4a1f9bfa) (w 0x1b8c31a8b04922f 0x2742594a3d8dce 0x1ee334807a950f 0x1b8c1aa83ed151d))) (q (q (w 0x12e42d485d2951f 0x2a6624884d29527 0x1c1a574c10d0e0d 0x174c2588cfd00aa) (w 0x2c0e0f287f495fb 0x1d0628880db0e81 0xa7a582c24d0551 0x9345d34b4180ea)) (q (w 0xaac06980530032 0xc640e881cf055a 0x1c245018c78968b 0xe0453c4b5b99fa) (w 0x2fa253cc23b0c5a 0xa5c4d04ba78b6e 0x199422c4be99402 0x2b612980ac98f3)))) (q (q (q (w 0x2d162008b4507fd 0x1b9c22f89e5151d 0x15e41c285510a9a 0x279625b85cc88bf) (w 0x318a644c55d0b99 0x32d60b487f50216 0x31470282cf17f9 0x33360a3814901fe)) (q (w 0x33561c6838717f9 0x167c44185ab0b99 0x118c2bf851b19cf 0x12dc0b38555158e) (w 0x224400f8133019a 0x12dc2aa8ce69a1b 0x1d8c066816701d6 0x6dc5fe8d0d007e))) (q (q (w 0x1cc20783e10362 0x339e03e8cd500fe 0x155445d8c4b10ed 0x2e444e8bfd18a2) (w 0x339c15882d5059e 0x224403e807f19aa 0x366a625c7d90fea 0xf8c1f08bfd059e)) (q (w 0x1f646258ccd0372 0x6ec45581669897 0x1944948652999b 0x1d8c61d80631253) (w 0x33c66680df0202 0x74a673c0251122 0x167c4418d0d82fa 0x1640db876301d6)))))) (q (q (q (q (q (w 0xf845fe803f19ce 0x42c70e840f1096 0x16666a8025010a 0xb3c5fe80ff1675) (w 0x381202cc0590162 0x16403e83e3046a 0x1e6c3ec8cb51896 0x77c0f181db0f76)) (q (w 0x2c0c42e81d50fea 0x2394644887680b3 0x33c25b84990856 0x169429581551142) (w 0x38140df81b90722 0x2244164807d07c6 0x22747018882846b 0x118c4638c3b15f2))) (q (q (w 0xfc0b280cf0aaa 0x40407f8bfd059e 0x2cee11a8cd51122 0x5740dc803f1c0d) (w 0x2cee11a8cd51676 0x3fc0d88e5917f9 0x391c5fe4c4b99aa 0x312c0ae803f0172)) (q (w 0x8d611a8cd51676 0x78c0ed879b0fb2 0x2c0c42e81d50fea 0x2e40ae4b3b80b2) (w 0x312e0d481a3081e 0x183c2ae88990db1 0x2834014802710ee 0x33c03087df0ec6)))) (q (q (q (w 0x55407d8159018a 0x1f7e450889d06ae 0x22660af88ab019d 0x279406580610145) (w 0x56c2a688770aba 0x16945048899006e 0x33a4f2c8910386 0x55408087df1876)) (q (w 0x38141c888a113ca 0x864164807d07c6 0x36e45fe47df9122 0x279666a83e1034a) (w 0x3fc0b08c5f0385 0xb54167889d17fa 0x335462589e5081e 0x76c3cd87d90fbe))) (q (q (w 0x2c0c42e81d503c6 0x1663fa8b3b00b2 0x1643dd81df0fe9 0x1f7e05f81c280b3) (w 0x323a4f2c16903a5 0x126c3294b038c3e 0x6ec0ab80ce9677 0x190a62fc07f1897)) (q (w 0xa0c3844c8f8436 0x335659c8852996b 0x163a673c0e110bd 0xe144134d9b89c6) (w 0xa2414083a89b73 0x258e5aa89629b7f 0x377602e806b0949 0xd1a6c0c1dd1b01))))) (q (q (q (q (w 0x30fc2814dfb85d6 0x30fe31489e08a07 0x34926fec4710969 0x99c0b381650056) (w 0xb4c1c9803f11da 0x14fa43ec63710fa 0x22bc4204d2589c6 0x12444fc48af9c6a)) (q (w 0x116c3054e078c9a 0x16b40b94e1993c2 0x74c29b84b482e7 0x74c256853e8a6f) (w 0x1dbc67144ad8b26 0x16b650189930daa 0x12dc3f481e50ba5 0x1fa46f781ce99c7))) (q (q (w 0x38d61f582e29c37 0x33d667a885107d2 0x23c252cce3514b1 0x26e2478c03b0262) (w 0x42c0e64e358aaa 0x391e67a8e349c87 0x392e43a8d4b019d 0x1002726c2bd10e9)) (q (w 0x33d4721816506ae 0x391c682803702d2 0x29640c7886d0fd2 0x30ec7264e5390a2) (w 0x21c408081a3019e 0x39361588d05006e 0x29640c78e4710d9 0x391c721815e9c8f)))) (q (q (q (w 0x33d44288e531c9a 0x341401b81690fd2 0x341652c83e914b2 0x34126e4c3df1b91) (w 0x2cc6e34e4383ea 0x33d45fc815e8167 0x21d26e3c0850fd2 0x21e4723cc3b1b62)) (q (w 0x1cc1c9825d019e 0x21c409e821302ca 0xfa4428882b19ea 0x371c07d810105c6) (w 0x35ea726c1f5007e 0x21e472380cf08de 0x5941c9825d04c6 0x40472680250052))) (q (q (w 0x20ac67a88711b8e 0xfa4428803f03ea 0x21bc5a24d7b85c6 0x214467a8861100e) (w 0x1a226e3c2e307d2 0x133c0674e478c5a 0x40461d4e4d80fe 0x1b62059c1f50166)) (q (w 0x23e405986890c26 0x21c47268ac710f2 0xb8c1f4803f03ea 0x2ce6bd85551c86) (w 0x21e447c8cf50ce9 0x2144438807f158e 0x35ec2aa82e307d2 0x22f2059c0b310ea))))))) (q (q (q (q (q (q (w 0x2cc0678675896e 0xfa4428803f03ea 0x1fa46bd855505c6 0x35ee07d81ba8167) (w 0x21405982b11b8d 0x33d45f140b38fd2 0x233437388f89b8f 0x332729c85119ea)) (q (w 0x371c43a8d4b0cea 0x214401f821b03ea 0x2cc3f482e307d2 0x6f42d285d28ceb) (w 0x33425b83fd0772 0x33d40b3835704ba 0xfa4428803f03ea 0x15540598e4305c6))) (q (q (w 0x116c0184dc78cea 0x1cc03f82130856 0x52412e8257018a 0x3ec080803f03ea) (w 0x99c03f897c9cb3 0x984729497d818a 0x59409e802b12fa 0x21c461d88751cb2)) (q (w 0xfc17183e903ea 0x40433a85550166 0x11ba4becdc701f6 0x594109842b005a) (w 0x974130807300fe 0x3ec4be80cd018e 0x19d42aa8dc70202 0xfc0fa88710166)))) (q (q (q (w 0x30ec61588748167 0x10ac02080c70ceb 0x23bc138806d0926 0x6fc08080fb0b4a) (w 0x33d4438807d0372 0x341417180b31b92 0x15542e8497d83ea 0x332729c5a51b8f)) (q (w 0x23e420082b119c6 0x12842d28cf5033e 0x6e41f48851037a 0x7d4682871f01fe) (w 0x25f417180b31b92 0xcd40a780f299c7 0x10421585290a3a 0x1cc47782fb19c6))) (q (q (w 0x3fc0de81b90942 0x3724438897d0e3e 0x7d468282e30166 0x1fa467a8bde92fb) (w 0x169433a4ce38216 0x1c7c03e81bf018e 0x33d4438810101fe 0x394c0af467583ea)) (q (w 0xdc6718675037a 0x2cc6e48cf512fa 0x19d60fa8d0505c6 0x2143f48cf517f1) (w 0x371c0af497d8cea 0x6f40dc85a5015e 0x2cc6e481f519ea 0x25f64be867505c6))))) (q (q (q (q (w 0x2fe625b84c11c95 0x219a671ccf50ba5 0x2fe443a80b50082 0x6fc2d28ce30982) (w 0x40407f871f00fa 0x372433a8e4312fa 0xb8c43881f50166 0x189619486248167)) (q (w 0xb6233ac0b30f5d 0x376a433c21b043e 0x2b144eb497d8712 0x2fe61f482e2958b) (w 0x10043e683610ce9 0x19d64158cf5121a 0x1fa467a883d03a1 0x21bc5f58b44921b))) (q (q (w 0x1fa467a8861100e 0x2fae5fc8851057a 0x2f7a671c3e910a1 0x341667a87e9107a) (w 0x1c0a6edc0d50e05 0x9445164e43862a 0x1b2447c86d484a3 0x344c5a18d90945b)) (q (w 0x39661b183fc9c97 0x270c0598d5b0f1d 0x20ac1b18cf50dae 0x1f346368bf910a2) (w 0x31b45fc8851174e 0x2e9e495878e9387 0x396e5fc885119ea 0x1a5437884db1a05)))) (q (q (q (w 0x352c22c86590c8a 0x177c2eb88771cb6 0x270c43c8beb10ea 0x396e25b85d49a07) (w 0x2e9c67a8d4b1342 0x340c35589e30aaa 0x270c43c8e4b06ae 0x177c5f5887519ea)) (q (w 0x24325d3cbf910a2 0x18a45ea838b1bde 0xb5c2ef8beb10ea 0x2fe45d3821f0436) (w 0x24346ad8878921b 0x21444158cf50f1e 0x270c43c490d97f2 0x2fe433a88509387))) (q (q (w 0x15542ea490d921a 0x12dc19689e31a07 0x2434158868917aa 0x177c5d389c30c52) (w 0x24365f5887519ea 0xd844b88a03147d 0x16dc3e680b30f5e 0x2184403886f0b66)) (q (w 0x174c33a82b71056 0x338c25b8cf50baa 0x1b7400949c385c6 0x214438582bb0586) (w 0x121c22783e90e92 0x12cc2e985d50a2a 0x270c3c7808f0962 0x33d4430886f05c6)))))) (q (q (q (q (q (w 0xaaa009c4b71056 0x31b451642c39bde 0x1ebc01b80308e17 0xd041a383610216) (w 0x2dcc06882ed11de 0x23c15b82b30f1e 0x17fc04280950136 0x111412183110552)) (q (w 0x18d438f823118ca 0x21e431b890b0c52 0x21d441586130e16 0x90e428887717d6) (w 0xac4161c6750585 0xfa442882430d12 0xb8c134827704e6 0x11160098beb10ea))) (q (q (w 0x40c36085bf0a5d 0x1c7c21580b3158e 0x32431b863518de 0x11fc02f88790a16) (w 0x1c2c0018009129a 0x1a243c786130486 0x21c416182b10576 0x2fac43a8bf10026)) (q (w 0x24342228bd90cae 0xfcc1a0410390a2 0x122c37886f70d1e 0xa8c5b684b10e8e) (w 0xb0e6f78d848487 0x143421882430cea 0x10ac18886010bfe 0x242c31a871f0462)))) (q (q (q (w 0x184c38588790c6e 0x20ac430880710de 0x21dc5f5887510e2 0x2d143f4424390a2) (w 0xac433a878f011e 0x214408182430d12 0x33d4430880710de 0x2fac43a8bf10026)) (q (w 0x196432b847117b2 0xfa448684450c9e 0xecc2cf401385c6 0x3bc282408f8d3e) (w 0xff2081c51d0b2e 0x33d431b824391f2 0xfce4288beb10ea 0x1f344288cf51335))) (q (q (w 0xebc66844459b92 0x155456389b910da 0x23e41b086e30f5e 0x21441f9844506ae) (w 0x21d4438882b19ea 0x2fe41dc82e317d6 0x33d41218850875f 0x2af2121c3b917f2)) (q (w 0x10ac14989270922 0x18dc31a86bb0e3e 0x2fac43a88710486 0x90e1d783310026) (w 0x7340e88daf0685 0x20f45b08b4916da 0x33d4430880710de 0x23e442888791056))))) (q (q (q (q (w 0x266c3e643af8fd2 0x33d4495878f0166 0x2fe447c8851075e 0xfce23c8c84875f) (w 0x534222c5d70bfd 0x184c1d7890b0462 0x14164158beb0026 0x199455e849d053d)) (q (w 0x1aec38f842b04e6 0x4c28288710d7a 0x18d431b824305c6 0x90e5f583af10ea) (w 0x1112282c445170d 0x1c7c6f08bf10462 0x20ac48582310a0a 0x184c171801310e2))) (q (q (w 0x2fac43a824304c2 0x17745564243875e 0xebe121801310e6 0x86c10f867505ad) (w 0x11165fc88510562 0x33d41db81691c35 0x21d46a582b11b7a 0x177412a860c8a0b)) (q (w 0x90c0098873075e 0x14141dc83fe875f 0x111442882b119ea 0xebc5fc82e317d6) (w 0x205c16144459056 0xac41d7844505fa 0x21d400988711056 0x3412161c2e317d6)))) (q (q (q (w 0x37bc15640b38166 0x8c4059878f0576 0x30ec34440b39056 0xaec370878f0d76) (w 0x266c1ff835711f2 0x214405987cd07a6 0x21d4009887119ea 0xfa4161824317d6)) (q (w 0x11c425840b385c6 0x177422d803485c7 0x177470c40359172 0xb0c05988730d12) (w 0x2fac43a80130486 0x155c2ad87488027 0x12fc25d87488167 0xb0e21a853c8487))) (q (q (w 0x1bc217ec3c10ded 0x137429c43af8d5a 0x131c2658808888b 0x166c61c859e898f) (w 0x14160ec881a8997 0x142e1bc83810f3d 0x4de09b81390ee9 0x165e42683631075)) (q (w 0xb6610a821305b1 0x20dc3fa80591625 0x22040be88488b7f 0x1a3e24786608ceb) (w 0xeaa34fc2691701 0xaf4154470b85d6 0x1e3e61d8afe8e3f 0xffa3d7c4791611)))))))) (q (q (q (q (q (q (q (w 0x1f3615e80591162 0xd7c1de8b91039d 0x10041ff811f06b2 0xeec380480783a2) (w 0xeee0e5839d074e 0x7341a185f71ac9 0xbf21ddc9370776 0x112c528865916b6)) (q (w 0x16440e888f10d6 0x10bc4e789be9037 0x26a425884b510ee 0x1434533859f08e2) (w 0x1e3c5528b09084a 0x5e43cd87d91036 0xaec441816902de 0x73c15882b3056e))) (q (q (w 0x21ac04e8b451aa2 0x164448881d111e 0xeea3c7c89d0fea 0xef41af80930132) (w 0xeee1ff8401100e 0x1e3e42587cd0f1d 0x2a1c2ea844f15f9 0x1f640fb82351c2a)) (q (w 0x1eec0e7816902de 0x42c0898119023e 0x2074447886b17be 0x2741f5883700b2) (w 0x212c3c7885d0fea 0x1e3e2488a70846b 0x30d2391c0e70e45 0x107c12247cd83ea)))) (q (q (q (w 0x18ce319846e848b 0x5740b0846b12d1 0x206e0c381b8900f 0x15423efc0c30fbd) (w 0xe4063482b8af2 0x212e0fd80ce8073 0x21862d089430b45 0x21b63f881df0f6d)) (q (w 0x21be2e88bff0a75 0x2142438c4351a49 0x124459d487399aa 0x1b8c28f850890f3) (w 0x11f4329451f9662 0x7c40c589549163 0x1fc2477c1d5120e 0x119454c48f9813a))) (q (q (w 0x75406281f09217 0xc03a8048921b 0x1d62ee8a968093 0x2b24a1c4c50965) (w 0x1af4689496988aa 0x45c29e437b86f6 0x3b410549bf8abe 0x28b62ae85d09387)) (q (w 0x103a148c5ef0521 0x8d251fc2cf071a 0x7ec51f4a7187d2 0x1cfe002873e947f) (w 0x12253cc2d314f1 0x1cec4b540498432 0x2a662f88ac88e77 0x343a4dbc421136d))))) (q (q (q (q (w 0x17941284abd883e 0x10e210804284a3 0x1d0243ec1f510f9 0x7d462f4741882a) (w 0x105620a84889593 0x2cca244c5f112e5 0x1b2407045f18922 0x916211824481c3)) (q (w 0x10a211c4271579 0x4d422f404389a2 0x117e2bc8c80884f 0x25ce1c68387000d) (w 0xc255ec62917a9 0x25443f04031813e 0x2bfe159825092a3 0xb1a598caa10961))) (q (q (w 0x1a1a163c71b0e56 0x3914487471b8cd2 0x1fa43fb87f30fe2 0x12603080488e57) (w 0x1b7a1a5c34b0d4d 0x378c34046df8d76 0x2f643318e070d0e 0x1ec4089882c9667)) (q (w 0x65c02d81c29677 0xa640de41978336 0x5840fd80468533 0x33b413c416382c6) (w 0x13fc18286a89693 0x2e1e030819a96b7 0x174a5d3cc270ba5 0x241a5f5c1e30986)))) (q (q (q (w 0x217a5f8c1d5037e 0x25443fb4bf99bbe 0x165e2cb882497ff 0x20d442d8363113d) (w 0x1fc463e87f6986b 0x317e332891c9873 0x31b65ee8ce90555 0x2c3a637c5250d8d)) (q (w 0xd8c5694b0f86b2 0x338e09788a899ab 0x1fca676c8bb0d71 0x4bc0794d05813a) (w 0xf041e987c69a1f 0x65e0cb81bc9a4b 0x352e28083050d4d 0x2f3e2d08bcf0b45))) (q (q (w 0x356e32682910cad 0x32c06481f5133d 0x20cc09187f0933f 0x36be5638ad09acb) (w 0x2cfe29188ab167d 0x216a6dec1651079 0x13044244dc98982 0x17744eb8d5a9bc7)) (q (w 0x158e35e85629bdf 0x2e5c073820f0d51 0x272423f854d0b3e 0x2a9a70ace5109f6) (w 0x386e25784870826 0x3592725c5631ab5 0x397629d8539086a 0x17442ea84bd19f9)))))) (q (q (q (q (q (w 0x2d9414387009cbf 0xffc1fe824f0dee 0x1e841b887f69cc7 0x3e414281a086e3) (w 0x10743a4870f0e12 0x272464b854c81f3 0xa1621685388343 0x2bea387c0fb1035)) (q (w 0x2cfc565481b806e 0x18245474c978c52 0x4d41c285510a9a 0x1a2430986d48c13) (w 0x39a632c86869ccb 0x57a735c387081d 0x38b2736c1650656 0x10b45434cab9956))) (q (q (w 0x39be03284a49c5b 0x2d126d1cda31059 0x21a4674879903c2 0x78642d88191116) (w 0xb72434c2bd0cf5 0x16c216ec295018e 0x39c62e988bd0ab6 0x306273ac9650321)) (q (w 0x1a2c5664c19800a 0x2d9c69b8700959b 0x319269bc35906be 0x334a73bc26d012a) (w 0x9342ff4cd3823a 0x126c4d04e7b84a6 0x15cc2a64e7d88b2 0x2bac53d4e7f89e6)))) (q (q (q (w 0x3a062ee843d1886 0x13cc4d28b711995 0x2cce5348b3296e3 0x200a665c55d0ba9) (w 0x12d2741c12f0266 0x5f46ba4e85981e 0x74c13e817b16d2 0x20ea743cc651b0a)) (q (w 0x74c413817d07da 0x3a1e400884f1d0e 0xeac11582831c7d 0x8ae1d482af0556) (w 0x11cc25e85cb0889 0x9b46078e8519e6 0x20ec0be88d30456 0x48c08d882707da))) (q (q (w 0x215434580851d0e 0x214c3f280111002 0xa4606885910a2 0x714743422b804e) (w 0x44042885317c2 0x942a885550fca 0xa460688590456 0x16ac2c74445804e)) (q (w 0x136c429844517c3 0x28d2115c22b146a 0x2140e7444589f6 0x2cc5484e3f8fca) (w 0x3a1c25c8cf29d0f 0x209c1f6883b16be 0x200442788551626 0x136c6fe85a29d0f))))) (q (q (q (q (w 0x21471f81691d0e 0x216442887e50022 0x30341158445181e 0x2a4271fc0270052) (w 0x166c67984db0b96 0x21644288e8508e2 0xa4606822b088a 0x3a1e71f8085004e)) (q (w 0x48c0b28db910bd 0x2a4429f85550aba 0xb341bc8c049b73 0x37245fb880711e2) (w 0x33cc0d581a7096e 0x215c74284710b46 0x16ec0ea885910a2 0x14f42e58cf28357))) (q (q (w 0x136c0d588270246 0x399c6078e871b72 0x38fc0ea81f1120e 0x1f94115844510a2) (w 0x740148c0d10b2 0x760428025004e 0x6ae03081891005 0x168c23880851d09)) (q (w 0x2ca0d5c01d0356 0x2a4425c85cb139e 0x213c42a808519e6 0x200c02587e51002) (w 0x740d584db0a02 0x173a0d5c5f30a62 0x8ae3e487e5120e 0xfb441389071625)))) (q (q (q (w 0x1f94042822b1076 0x89c1a341ab8356 0x302c17081230457 0x140457986a9104e) (w 0x21642ee894d1006 0x1f9400e85310356 0x3a403a8cc08357 0x17744a68ba31006)) (q (w 0x6ac428801d10ae 0x3a0c73381d0909f 0x33044b2810b00ca 0x21443f28857010a) (w 0x39c5ce48578356 0x7442b80611006 0x213c0d5885109f6 0x12cc22785cc803b))) (q (q (w 0x6ae25e85d3038e 0x10aa427c2651aed 0x3222428cb751886 0x7b42ea48578b56) (w 0x22c5a241ed8986 0x146c0af4b9d8576 0x310e7198c1697ef 0x35de4598ddf057a)) (q (w 0x30e06180bf0371 0x3244371852d0855 0xff41588da09b73 0xde46d64da18802) (w 0xa7c24f81be86f3 0x14845fb4dad8102 0xbe017855097ef 0x377e24c849f0d09))))))) (q (q (q (q (q (q (w 0x2a342e9867305f9 0x19ce15e88d685fb 0x38fe2d7856513b9 0xff42e886cf1889) (w 0x382e70589c89d0b 0x3a1e306826318cd 0x190a6e9c0231ba5 0x3472236c46d04ca)) (q (w 0x1b444114e898e8e 0x2502411c36b06de 0x19bc1d74e8b89b6 0xf243e34e8d8b9a) (w 0xc643e4870907d2 0x1f4433786f31406 0x32d2337c2530f82 0x32d6379867b0632))) (q (q (w 0x19745ae83131a39 0x33f467b866f196a 0x22fc36982530c3e 0x1ab43e587c10fa2) (w 0x34043e2466f8b5e 0x1f2432e8e8f87d6 0x33f44118a41196a 0x1f4433785690b8a)) (q (w 0x16bc35687cb0f82 0xf2474787c88cdf 0x1f043e887c71a4a 0x32d64c987da9483) (w 0x1d6463e822501b9 0x15a467b88090eca 0x16cc3378cb50aba 0x1f2c3e885ab0b5e)))) (q (q (q (w 0x347206ec7db0d5a 0x31f43108b5d062a 0x19be32e86ad0daa 0xc64520839b07ad) (w 0x1d1c39e866f1046 0xebc32e865b0e92 0x1f2c3e087d1161a 0x1f6c2b285690d5a)) (q (w 0x3a3436943d781ba 0x1f6c35680dd07ae 0xf5e724864e81bb 0x19be1048c7517a1) (w 0x1aec2a6834b0dc5 0x2c7c373434b89e6 0x13cc4e2473d8c6e 0x27123e5c4210ae2))) (q (q (w 0x2c9c6834a419656 0xf8c0064b1f860e 0x18141254b2b87c2 0x3a42a94cb58a92) (w 0x341e35186a70c0a 0x152465a860516b5 0x22265acd070db6 0x21c2fb40338066)) (q (w 0x2e42043c1d1039a 0x44c5ef408996d6 0x392628984ee9723 0xfb43fa8b91106d) (w 0x29c442e81ef046a 0x12f43a442358f76 0x25c42e885d50b4e 0xdb420047bb9526))))) (q (q (q (q (w 0x2a8458e436d856e 0x2745a248378b4a 0x223c435881d057a 0x3a36538885d00b2) (w 0x2c92747c3b907f9 0x23c41c082670202 0x33c1bc807d17fa 0x8d40fa8037004e)) (q (w 0x312e0fa8c4a9d23 0x55c3b18e910199 0x3a4611a81f501f6 0x1043a3850d0855) (w 0xd5c1b5815d16da 0x3a440de83b91a2e 0x22842df8c4b00e6 0x2b2445d8ac710ee))) (q (q (w 0xac45ef810b1122 0x223c40e886b168a 0x7d404e81cf02d2 0x12f425c84b7046a) (w 0x1642e885a50baa 0x3a3a2dfca7110ba 0x21de0b081bd06ae 0xa403e804317f9)) (q (w 0x393406680cf0856 0x10e0fa8891006e 0x10ac5fe86690949 0x33c0328041007e) (w 0x10c3b180730196 0x21dc07d810101fe 0x174425b85a50b7e 0x3a3444e88910baa)))) (q (q (q (w 0x2d141588bdf0216 0x5a4447881d10d6 0x217402c809d039e 0x16fe11a81f514e2) (w 0x2ff46d681b500f5 0x194020803f0856 0x1cc06580cf00c6 0x3fc61d80430ec6)) (q (w 0x7d444880fb0202 0x338428687488087 0x6ac1dc84b91406 0x169455283fd0ba6) (w 0x1f340b0887706ae 0x7d42df85550086 0x3a3444e82351122 0xadc1588bdf0216))) (q (q (w 0x223c40e886b168a 0x16404e81cf02d2 0x1c2021ca7110ba 0x2db438680f7079a) (w 0x1c1437c87490b62 0x113400d84b902d6 0xacc04e8cc30962 0x3e2038c16d01a6)) (q (w 0x2d941e986f50a2e 0x17442e981ab0972 0x1c423885a10b4a 0x10c3ec81711106) (w 0x73c15b816901a6 0x207404e8bdf168a 0x16409f888f10d6 0x29411a8a7110ba)))))) (q (q (q (q (q (w 0x10d42ae853c8087 0x1ee17185a280e3 0x20745ce40f798a6 0x217402c80430f36) (w 0x10e435888f14e2 0x94c22b86d11451 0x10e02187f480b3 0x12b207cc4c11545)) (q (w 0x12ca0b5c4e50236 0x5b65f184c10a6a 0x6ae5f486291c31 0x396211acae912e1) (w 0xc7447a43cd9406 0x1b5414184530aca 0x183a256c3fd0db2 0xd0a272c26104aa))) (q (q (w 0x16fe0e683fd073e 0xf92368c6cd07f9 0xf2c586470d9ada 0xf045e38ad28ec7) (w 0x2344658ce48f37 0x17745348b82811b 0x255c2c486988fb3 0x162635682eb161a)) (q (w 0x16423facc0d0085 0x202240ec4af0b92 0x173242ec5a70b52 0x10aa2d4c5a90972) (w 0x2f4a435cabf0696 0x1ecc23f806d04d2 0x253243bc7a30f5a 0x136c17588771472)))) (q (q (q (w 0x4ec6608bb30086 0xc0048073031a 0x1ea41f587a70f6a 0x2afa43bc7a107d2) (w 0x1a6c3de85d71786 0x28d450684db1282 0x375a441c0a30f6a 0x11c40dc84b1080a)) (q (w 0x13f45d985a301be 0x16e446380c6880b 0x168c2cf8c21003e 0xe44d4401f9766) (w 0x175c5808bc30be2 0x136c4a0869b0f7a 0x27420287a5003e 0x1e9c3d482eb1106))) (q (q (w 0x1ed41f4804307d6 0x28f453b401f8f42 0x1ef42eb85751836 0x13c44a0869b0856) (w 0x1e9c17587b509b6 0xe61f487a907d6 0x101658e8a530f71 0x2a942dc88c708d2)) (q (w 0x168c2cf8c2108e2 0xfac3da80050072 0x1ee201cc7a1013a 0xd0c58e835714ea) (w 0x167c0858471036e 0x1e9427e8bb30b46 0x7c03e807f0072 0x9a443b87b5013a))))) (q (q (q (q (w 0x1ecc02182eb17a6 0x1e8c3d683e90f52 0x7e3d083eb0f4e 0x2a942168dfd0b35) (w 0x74c085898d0aa6 0x1a6a01cc7b5013a 0xe426d85991b2e 0x10c175801f02d2)) (q (w 0x1e843d483eb0f4e 0x319200fc3e910ee 0x2741a381d30746 0x180c21685530216) (w 0x175c2ee87b70462 0x1ea43d380051752 0x274202403989f6 0x1ddc5528471198a))) (q (q (w 0x1e940c48ad512ca 0x7c1f587b50072 0x7e43b87a107d2 0x385201ccba30085) (w 0x7c700440590a2 0x7546fb87ab03ce 0x15945ae8b88803f 0x264c36a85cb0b8e)) (q (w 0x34fc02145f18d5a 0x1fdc0f1879c8f4b 0x1ee408b88348f5b 0x21de0018bac8f6b) (w 0x1a4c354c6a90085 0x1832349c4db0bae 0xb9c1d348839b0e 0x2a0402143c38786)))) (q (q (q (w 0xfa42ee8c4c911f 0x22761f48c4c9123 0x228610f8d210bbe 0x232e0ea8a751c01) (w 0x10a47ac09d1a19 0x2aac1ff4a299832 0x29c6424885b119e 0x28661d38a190b1d)) (q (w 0x12fc33e83f90db1 0x37dc3d544bf8c3e 0x6fc13a819a94eb 0x1982540cb7f053e) (w 0x12740414ae9850e 0x2e0e19583290386 0x2e8e1028201068d 0x2f0e27186ad0d29))) (q (q (w 0x164e0bd84750b25 0x12c20b5c17702d5 0x2745438a239446 0x295435f8998978f) (w 0xbac15383468d7f 0x242402149998e16 0x2ff61648bdc9213 0x31322b1c5dd0ac5)) (q (w 0x1b8435586970bae 0x19f433d86130cb2 0xe2404e87f312ea 0xfa43c08c5705d6) (w 0x2ff415882d507d6 0x1fda5fecbdd0086 0x13ec0214a0b9416 0xc36345830c89f7))))))))) (q (q (q (q (q (q (q (q (w 0x10a17cc2f90085 0x1af402142ff85fe 0x1a9635280428d7b 0x10a351c6a30085) (w 0x177402146a78d4e 0x1b0e34586c28bbb 0x10a362c68b0d89 0x1a8402148d991b2)) (q (w 0xc2e345830a8d43 0x10a284c68b0a11 0x13dc02144f389e6 0x141e345850689ef) (w 0x10a280c5010085 0x1a2c18744ff89fe 0xc263458308861f 0x10a35dc6bb0085))) (q (q (w 0xc0c0214305860a 0x25964b280428607 0x25ea2efc68b0bbd 0x2624021497b8d16) (w 0x27be4f780429313 0x10a4f4c9e90085 0x1a2c5214a5594aa 0x281650280429487)) (q (w 0x10a3b8c7710085 0x261c02148b99172 0x26964d28042930f 0x10a565c68b1595) (w 0x295c021434d869a 0x29163458a4494af 0x2a2247bc8f70085 0x1a2c56d4a898d16)))) (q (q (q (w 0x2b86570804295b7 0x10a5a6cb4d0085 0x2b540214b7596ea 0x2ea65d4804295ab) (w 0x10a5d2cba50085 0x2874021414d829a 0x12263458488943b 0x10a571c68b15c5)) (q (w 0x1a2c54c4b85970a 0x190634586409533 0x30a2504c68b1411 0x2efc0214c0d8d16) (w 0x277e4ef8042977f 0x10a60ccc810085 0x1a2c6394c1b98fe 0x2e665cc80429843))) (q (q (w 0x10a614c68b1939 0x32940214b9b9736 0x284e509804298e7 0x10a3bbc7770085) (w 0x33040214c7f998a 0x2d0e3458b429903 0x10a634cc690085 0x2d5c02149db93b6)) (q (w 0x327665d804296af 0x38e2652c68b1c2d 0x1a340214cbb8d16 0x2bce57980428d1b) (w 0x10a30dc68b0c35 0x1a2c6174cc19b66 0x17d62fa8042985f 0x10a54bca970085))))) (q (q (q (q (w 0x92c02141918322 0x331672880428497 0x10a5e0cbc10085 0x21140214b199632) (w 0x5ce0b98042908b 0x1a7269fcd6b0085 0x1a2c49c469d8d16 0x140e34585029273)) (q (w 0x31da690cd210085 0xd40214c778d16 0x30466088042806b 0x10a4bec97d0085) (w 0xdec021408f811e 0x337e3458cde86f7 0x147a64dc68b1935 0x117c021451f8d16))) (q (q (w 0x2416482804288bf 0x10a36fc6df0085 0x1a2c5e74b1b9636 0x35ae70a8042979f) (w 0x10a6c3ce750085 0x2a140214d979bde 0x2d6e5ad8042950b 0x10a6a5cd4b0085)) (q (w 0x3a040214db39c96 0x325e3458c969baf 0x10a03ac0750085 0x21440214d079a0e) (w 0x7600e804290a3 0x10a1a5c34b0085 0x260c0214b7196e2 0x37be73f80429307)))) (q (q (q (w 0x10a6fbce0b0085 0x32d402147cb8f96 0x11162228042996b 0x10a3ecc7d90085) (w 0x1014021486b90d6 0x22464488042880b 0x10a6e0cdc10085 0x158c02146bf8d7e)) (q (w 0x158e3458bfc8087 0x2122345c8a30559 0x15f468a48a3919e 0x2ff60fa8912919f) (w 0xff268ac60911d9 0x230c33d4dfd86c2 0x66c0df48c38fe6 0x25a433c4e0b96fe))) (q (q (w 0x2f8c42449698cf6 0x385e04c81d29c2b 0x1f8271cca9f142d 0x16dc3b14e4b83b6) (w 0x109423c8a888ec7 0x39d61f488269ca3 0x39fe2cd851b1511 0x1f142aa8e4b1379)) (q (w 0x1be037840e9d03 0xfa4746c9631325 0x3942838abf1072 0x20c40df81bd092e) (w 0x146c740818f0aaa 0x155474688389d1f 0x4c658886e9d1b 0x3a3424b8abe9963)))))) (q (q (q (q (q (w 0xf6c1ee81070376 0x321461e851b1d1e 0x39cc740818f1062 0x15543d381df1962) (w 0x1eba642ce81031e 0x63c41888bb0aee 0x264a3d7cc851d02 0x3ec235815d06ae)) (q (w 0x30f428d85070afe 0x174443785a50216 0x4c740818f0aaa 0x79473a446b9072) (w 0x11ae3d78c8508d6 0x2c2428384971af5 0x15f42bd89910b76 0x32143d7846b158e))) (q (q (w 0x11ae7408831031e 0xfa441381e51371 0x141e41687e10aaa 0x141a3d7c157018d) (w 0x1ba235c7e108d6 0x7943d388270722 0xfc425450783be 0x6dc1f08b7d0156)) (q (w 0x141c3d388270f12 0x394c0ef81e503c6 0x20c445587e11d02 0xf241e28718987b) (w 0x264c58686d304a6 0x15543fc882f18f6 0x77c0f287199072 0x15542d28c3d0ba2)))) (q (q (q (w 0x30f623588250fc2 0x15542e881df0e31 0x19741738e888e33 0x20d45ae88bf0c3e) (w 0x2df43798659133a 0x1fe4417806f0772 0xd5c12986131052 0x264c2d985af0da6)) (q (w 0x1554413871918f6 0x3122037c8391d02 0x1ab4369465d8aaa 0x2d762aa88390e33) (w 0x1d241de8a0f0801 0x1abc35886d10d9a 0x1fe44178d1e8d63 0x256c1ff46cd9052))) (q (q (w 0xdbc32e86cd077a 0x115435886d706d6 0x12dc2458b5d0c26 0x1bc0f288bd0ba2) (w 0x20a43fc882f1072 0x11ac41287e10aaa 0x30a4679883280df 0x295c41944558026)) (q (w 0x124404e845519e6 0x4c42584b70936 0x20c4563857900fe 0x103c5be803f0fc2) (w 0x24b432944558722 0x126c24880250ff6 0x40442580c50856 0x59c31d80df0362))))) (q (q (q (q (w 0xfc22a86e702ca 0x1f840ed87c516fa 0x7544188391081e 0x11565b787a681bf) (w 0x1e22235ce4b0f89 0x14ac4034105820a 0x313c41a452b884a 0x4c5a8882705aa)) (q (w 0x20c40b385551176 0x209a32ec2b103aa 0x1b3605586b196a2 0x1fc32e86d181fe) (w 0x11ac0ea80c7019a 0x6c420786b08cbb 0x31c245ec46b03aa 0x209c416840f0352))) (q (q (w 0x10ac5a888570a36 0x2b1c23180131072 0x20c445e81671176 0x11ac24e84b703aa) (w 0xf8405540bf817e 0x22ac3ef86b10353 0x11ac0ea883102ce 0x197405f80c50da2)) (q (w 0x18f2231c46b03aa 0x594232806f169a 0x9c014802504ce 0x103c2358b7d1062) (w 0x18f60ea8b51104e 0x16ac0be8b0d1425 0x1fec03285a1105a 0x209459388390c7a)))) (q (q (q (w 0x37c1dc81b5034a 0x2d44413840f1c3a 0x40407d8c3b0fc2 0x7542358463016e) (w 0x943fd40b79062 0x57431ec06101ce 0x20c405f80b7199a 0x2de231846b03aa)) (q (w 0x75406781a915b1 0x1bc3d240bf88d6 0x20b406f87e103aa 0xee40db88250b3e) (w 0x2fc058840f1c3a 0x3ac0738b51104e 0x59c05b846b0ff6 0x118c0ea815d004a))) (q (q (w 0x6ec61e8d868163 0x1cc0328061027a 0x57401280b10012 0x118c23581d502ce) (w 0x75445e80ce8163 0x3fc36680b1016e 0x70a058c46b0162 0xe340558b7d1132)) (q (w 0x11ac0ea8831070e 0x33aa05bc15902a6 0x2fe06280c71876 0x1ac41be807d016d) (w 0x1ac205bc0b108d6 0x2c4235807d06fa 0x6de14983e48353 0x2df4062863d0371))))))) (q (q (q (q (q (q (w 0x7541c3838d0156 0x6a4358814908d6 0x16cc58143e58162 0x322436c86d70572) (w 0x1fe441780571c7e 0x283400988fb1052 0x9ec1c8883906ae 0x21425b80b106fa)) (q (w 0x33c61d8835018a 0x39b45a888270156 0x57c08088310352 0x11ac05b81d507ca) (w 0x2394644801280af 0x36b40df842b0b4a 0x15c3fd806300c2 0x2df406780c5096e))) (q (q (w 0xe341be80ab1072 0x3ec5a888270722 0xf940af8e6d0202 0x20c405880b70352) (w 0x36b202bc46b03aa 0x3ec21587fb00c6 0x75441881b90202 0x2df435840b188d6)) (q (w 0x2c623580b1016f 0x3fc56c83e10d61 0x2c623580b10b06 0x15345a988fb0dad) (w 0x2df4207835702b6 0x209c07380ef01da 0x2c40308b510ff6 0x10423581d51072)))) (q (q (q (w 0x2bc05a803f006e 0x37c35840b180ae 0x2c602b80b50162 0x11aa05ac329072d) (w 0x2de02b803f016e 0x6e40b48c5703a5 0x53c0a3840f0172 0x1f845a888270216)) (q (w 0x15c23580b703aa 0x12dc47d85cc81bf 0xdf416480cb0a9a 0x2c461e8a0902c2) (w 0x1f842838b51104e 0x11ac0dc80df0b4a 0x23aa0d4c1d5016e 0x261c3538d4501da))) (q (q (w 0x32c24c842b0a52 0x754418837d0592 0x14ac2bf439788d6 0x20c4081839702c6) (w 0x6440ea846b0372 0x2c401f80370352 0x2dc0ea87e10a0e 0x11ac5528b51104e)) (q (w 0x37c02b80411062 0x1f41be88068163 0x75441880b100fe 0x37c5a8882708d6) (w 0x554055840e8163 0x2ae23581d501fe 0x1f405c837d081d 0x209c05580b10386))))) (q (q (q (q (w 0x75402b80b716a2 0x1a9a02bc10508d6 0x15c22a40ab85c2 0x2c64128ad300af) (w 0x367205bc5ab0ba5 0x12dc34240df84a6 0x5a44ab4103895e 0x22e0458d84820b)) (q (w 0x5c60ec81710ef9 0x33a0d4c65f0ded 0x59a0ecc2cd00fa 0x2a129c973006e) (w 0x3a1bec387071a 0x26640e9400f83c6 0xf960ed87ce872f 0x1c0411482b90559))) (q (q (w 0x1a5a22ac1c9073a 0x2162231c22519ae 0x1a2c4a185f90c1e 0x19b4674867d0c26) (w 0x3202235c78d098a 0x2ea401c8a9701d2 0xe40478c1a898b 0x1fea047c831098a)) (q (w 0x264455f8c1913ea 0x131401c830509f6 0x371c60c43059062 0x27bc1828193170a) (w 0x20c426284fb00ae 0x23e04789870b4a 0x12dc260896b1069 0x11e43228abf0baa)))) (q (q (q (w 0x15c2a9843f0886 0x331404784fb1062 0x1f820c9cc190aaa 0x64c0858057039a) (w 0x64e27d859f02d2 0x1a9c22e8525156d 0x39c07685531306 0x167c03481930ff6)) (q (w 0x64e27d8831198a 0x1742055c6ab0155 0x64c2d2855500ae 0x1f844d387c4860b) (w 0x1fec4fa8a85104a 0x42c60c805701ce 0x39e27d83051306 0x174461585671455))) (q (q (w 0x20a4417845d8ba6 0x112c0c985a500ae 0x1e9c47b85dd0892 0x1aac047820f025e) (w 0x259423f8b970d4e 0xc1460c898301ce 0x297c553408f89f6 0x17542ab855b0ba6)) (q (w 0x161c02b8829105e 0x39e260808f0026 0x6ac6c882570b05 0x298a0c9cbc117a2) (w 0x16bc0d5c8090eb2 0x28b467f85d50916 0x161c02b8829105e 0x20e447d808f0026)))))) (q (q (q (q (q (w 0x20c42ee87d90326 0x12e40d54193811e 0x20e447d8ccb19fe 0x161c02b8829105e) (w 0x2f5a0d5c08f0026 0x2c6c35d83058bae 0x143427b81ab0af6 0x12ca245c08f107a)) (q (w 0x1a0425b84cf131e 0x198c2eb85fd0c26 0x1444548450794d2 0x20e447d81ab145a) (w 0x6ae047801300ae 0x36bc3738d4f104d 0x18d44188ac700ae 0x122c283842b0356))) (q (q (w 0x64c419883d1062 0x209404780e7106a 0x64e02b8be281cf 0x4c29a81ab906a) (w 0x2eb2245c0e7011e 0x10ac27b8b9b000a 0x22e42458a690c56 0x10b421a88330bba)) (q (w 0x23c009883101ce 0x122e5da8b3e81cf 0x396a283c76d12b9 0xb0a295c55500ae) (w 0x4c2bdc833107a 0x1004413457f8aaa 0x344c15882d506ae 0x10ac292857f1342)))) (q (q (q (w 0x20c45638abf0a56 0x130c3c484c1106a 0x14962aa80570baa 0x209c1ff836d1b39) (w 0x20bc4d08a530562 0x15ec02b88290ff2 0x20d43c4852508d2 0x14ac26084c3097a)) (q (w 0x155402b85d50ba2 0x2b1c3d38abf0026 0x146434a45259062 0x31ec283451989be) (w 0x20e4414882f19ee 0x14ae0fc8d608a0f 0x3a322bdc9b91059 0x20c445d806f0a56))) (q (q (w 0x15542ea85251d02 0x1494037452b80ae 0x15fc0fa8d608aff 0x1754740852b0b02) (w 0x1496292855500ae 0x369a0c9c5550325 0x130c3c4807f08f2 0x169425b8193106a)) (q (w 0x26e42e885d5105a 0x149474080570aaa 0x149621689428327 0x264a295c3230611) (w 0x2ce4442857f86ce 0xcec34c4117822e 0x138c59c86ad1326 0xcee3d387b10f7a))))) (q (q (q (q (w 0x2b3201dc03b02b9 0x259a2c0cc3f1646 0x1bb434c45f99a4a 0xbac27189571b36) (w 0x18f630e86d48bfb 0x193a32ec28104dd 0x24142f785eb0762 0x13b423881028763)) (q (w 0x1544216864f1ab6 0x155472a83450216 0x2ab444489930462 0x17b42f588951b96) (w 0xfb44188c050bde 0x88c110821d0762 0x30c1dc83fa8207 0x88c10e8c0505ae))) (q (q (w 0x1f4c0c782b10442 0x15540ac835716f2 0xe54490868118c2 0xec41f6810312f6) (w 0x30142f785ed0852 0x31541118221043a 0x30e2f582211bda 0x30aa081c38511d9)) (q (w 0xb5e061888d0866 0x21a433c84c901bd 0x219440785e10dde 0x30144668ccf057a) (w 0x10cc1108223043a 0x30e16b80c3111a 0x8842f785eb1139 0xac46c240c38186)))) (q (q (q (w 0x22e15f808a81bf 0x21408589e51915 0x1fdc2ae853a843b 0x184c33e42218fd2) (w 0x17c03481ba8447 0xafe0fa895480bf 0x20ea16bcccb10bd 0x2ee21cac5f91a4a)) (q (w 0x6ea1d8cc951a1a 0x32ac2c7442983ee 0x3c3ad4433983a 0x1f8c0ef87a8801f) (w 0x17860f18ce489db 0x17c48345eb8f2e 0x2e543c8405f83aa 0x2ffc46645ed8f16))) (q (q (w 0x1e5a2f7c7f30fca 0x1fc443f88471be6 0xd1c1758de88bf3 0x17ac70880570462) (w 0x1f8c1188dfa8bd7 0x17ae2f587f10fc2 0x15c41688b71049 0x29fc353465f8fc2)) (q (w 0xfac0c88197164e 0xb3c53581968d17 0x381406380c50932 0x62c0c6806100f2) (w 0x127c45846b18186 0x74c3f146cd80ce 0xee4368cbdd12ae 0x1a2c03786cd032e)))))))) (q (q (q (q (q (q (w 0x62c0c6816907d6 0x15cc2bc81f70d62 0x1732037c0c31176 0x16942aa868b9af2) (w 0x30c45d80790852 0x1ac4167884a8d63 0x33341f083e30016 0x22ec03c806f0372)) (q (w 0x150c0a5815302a2 0x4ec0fb813d0216 0x1be06183eb0006 0x10b42a1cbdd0965) (w 0x35e4366c5490d63 0x2c2848167007e 0xf841f1819106fa 0x1e448981b90852))) (q (q (w 0x1bb606181f7084a 0xfac2a3860f0bd5 0x2712366c6cd0216 0x1b34279824b0bba) (w 0x1bc09e86ed0856 0x30c1f580030276 0x13c455288e68d9b 0x10ac71d8d790d9a)) (q (w 0xfc132825904be 0x4f403786ed008a 0xfac001813b029e 0x30c70946cd8186) (w 0xc3c36183348ddb 0x14240c846c391ee 0x1dc03982da8ddf 0x1b3471586ed0372)))) (q (q (q (w 0xc09d81f7029e 0xdf2366c0c307d6 0x7dc366816712f2 0x1bc1f580030276) (w 0x29142f546cd8186 0xfac0c883e90bd7 0x1b4249842b08fe 0xa2c702809f037e)) (q (w 0x30c0fb840f00ee 0x1f3e0018df08517 0x11ba3e9c1b314cd 0x6fc55284d70e2a) (w 0x28fc0a387cf0fa6 0x103c07f800b04c2 0x1c5606181f70292 0x1f3e03c8e0f037d))) (q (q (w 0xfa43e785eb0855 0x42c1f582ab04d2 0x12ca2f5c0c303ee 0x35e4215846f085a) (w 0x6440df807909ae 0x27c5ee87150bd6 0xa2c0058a3f04c2 0x4f4085840f0562)) (q (w 0x51c0a4806f03ee 0x4ec366810101fe 0xa2e06183eb0006 0x361411883b10f85) (w 0x299c32f83b18bf2 0xf6c5ee810b07d6 0x11bc21e863288df 0x2312237c4d70dda))))) (q (q (q (q (w 0x1b425286470d62 0x135c04f8cdb08fa 0x197c1d880c31af2 0x2f74237842b14ce) (w 0xf6c376810b07d6 0x51c037813d0186 0xfac001813b0202 0x1b3414581b1036a)) (q (w 0x314494884a813f 0x6c404f82cf125a 0x51c14583e30dda 0xc09d81f70d9a) (w 0x309c509409f87d6 0x2f7436881d30fd6 0xdf40b3803f0cbe 0xf8c59386ed034a))) (q (q (w 0x5a40fb83eb0772 0xa2e061818b031a 0xec63f0805703a1 0x11be0e98d850fe1) (w 0x35e41f583b1143e 0x17ae20782b117ba 0x28fc207826104aa 0x18ce0b481f7071a)) (q (w 0x74c1a182eb0fc5 0x524706865f8322 0x6340b4810b06ae 0xb6c71485eb0316) (w 0xc120816903ee 0xb6e1f5810b0c66 0xd5c0a4865f032d 0xb6c20745eb8216)))) (q (q (q (w 0xa2c0b481f70bd6 0x1bc04f818d0316 0xfac001813d0276 0xfac08583b10216) (w 0x10ac5228c9c85b7 0x2c23784d7094a 0x59c62881a70202 0xac402d82db109e)) (q (w 0xec42f5840f1c52 0x18cc0fb816917ba 0x42c145813d00d2 0x1bc04f818d0316) (w 0x30c1f580030276 0x304628800a834f 0x30c0fb840f1c0a 0x53c20380c48183))) (q (q (w 0x10ac24f865285b7 0x64418783350a52 0x31c07f8041032e 0xb6c70280c10016) (w 0x16c03081f7034e 0x62c033828b0c66 0x1bc04f8069031a 0xfac001813d0276)) (q (w 0x2efa037c0c30216 0x18dc476409f8bba 0x13cc022842a8183 0xd41238a4104ce) (w 0x135201ac0c31176 0x29120d3c045007e 0x6d4123842b14ce 0x69c0b382670202)))))) (q (q (q (q (q (w 0x1a2433188bb006a 0x103c00183eb133a 0x30c0fb838d05a2 0x27142908166806b) (w 0x69e06188bb0856 0x9a41d88c650bf1 0x198c23e8a670ca6 0x39345ee81b58846)) (q (w 0x18b431c8265034e 0xfa418380c1006a 0xfac10d838d05a2 0x176c0dc403583ee) (w 0x19fc62888bb00f2 0x30c07f8003109e 0x2cfc03c81c2834f 0xc0238c511176))) (q (q (w 0x1bba123c0c301fe 0x59c23085490d86 0x107c21085770106 0x3fc0d388ed048e) (w 0xfa416a82cb0016 0x1bb40fb83eb1c56 0x19c61240838186 0xdf403b81b900d2)) (q (w 0xd437680830292 0x4f409d81f700de 0x30c08583eb0006 0xe40c88196806b) (w 0xfa41a487ff1946 0xfac3fd820f06ae 0x42c09981f70806 0x252a034c149006a)))) (q (q (q (w 0x252a037c081053a 0x1bc0e1881f0cca 0x944b983e315f6 0x7dc1f58069027a) (w 0x101c061814f0292 0x1a60998214804b 0x1be21285bb0ddd 0x2cca03bc6631239)) (q (w 0xb2c38d40838186 0x45c02b857a834f 0xc5a08bc9010676 0x207c21186531142) (w 0x91e06186630926 0x20420783911465 0x228418b8ca907c6 0xa2e0618663084a))) (q (q (w 0x2224003837f1b09 0xa760618583001a 0xb5414e83e11c15 0x124434388630562) (w 0x3344329849708fa 0x10941f5854f0516 0x6fa145c2470cc6 0x127410f83e11582)) (q (w 0x107c4b584910ca6 0x36f214ec0c30cc6 0xd40da87610aa2 0x9e45ee80030012) (w 0x1a0c10c826504c6 0x194c14e8317123a 0xa2c4b584cf0922 0x198c20f83eb048e))))) (q (q (q (q (w 0x12d20dac0c307d2 0x124434382d506fe 0x1844328842d08e2 0x8240068c75000e) (w 0x198c5948ca90016 0x2a0c72842478186 0x9d410a802514ae 0x2dfc51984911502)) (q (w 0x69c40f840f053e 0x91c16583e30102 0x198c0da83e9084a 0x103c2678b82848f) (w 0xf8410f881f0d0e 0x126456781be8517 0x87c3318491093a 0x125c705429d87c2))) (q (q (w 0x198c13c8cd10ca6 0xa7c6ee88b0853f 0xa7e1f0821f0cc6 0x45e52181170025) (w 0xfa4123829d053d 0x45e2128116853f 0x45c3028ac10ca1 0xfac1c3832b0372)) (q (w 0x24fa16dc3e1043e 0xc004803501fe 0x194c3028279022e 0x128424982db113a) (w 0xa74340829f0b76 0x87c14582d51122 0x2ca41f483eb048e 0xd3208bc663036a)))) (q (q (q (w 0x6d408b862912f6 0x30c2154117884a 0x91e06188c6836b 0x152a145c0c31175) (w 0x30c4c2429d8186 0xb6e06189a8853f 0x3218bc0c314a9 0x30c005400d8186)) (q (w 0x1e06180068017 0x2afa19dc0c31595 0x30c455437f8186 0x108e0618aa48763) (w 0x2d32215c0c3158d 0x30c5d9446f8186 0x12860618af8892f 0x2f2226ac0c31725))) (q (q (w 0x30c64644d78186 0x153e0618c808a97 0x2c222bdc0c31951 0x30c2fa45838186) (w 0x17d606188168bd7 0x30ea2fcc0c31631 0x30c44c46338186 0x19460618a3c8c73)) (w 0x201a32fc0c31bc1 0x6818186 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413281),(9,14362787926),(14,986393881107906624),(15,986406526094942232),(18,72844901908246112658186386),(23,8486475169634681413782),(24,7305658333200162816135),(25,2951695242169505947655),(26,869281049879920779),(28,1017933926738837618),(29,55616823422429918951276679),(33,136904701288562),(36,53199119357154349924098187),(43,12214255649),(44,277330306792439746886575341625),(47,8117481728719608438817),(52,7932879158553416450186),(55,8154429270511741804690),(56,66527366406166),(58,127003996086386),(59,9150670554527729844392),(61,986403777450475534),(65,132506319429812),(67,963137300016918435932225585169),(68,1115127105272572521701011130259565042148253702),(69,508963386432938001),(70,7969961757745023803409),(71,986406528108871734),(79,1117019713261944946),(80,6912925713),(85,115456573587507),(86,297137347494716231541116469282),(88,837769590611574838),(89,15052993573043837698114),(90,9150449855604658192552),(91,6107562016),(95,37887298226130970783032197216444973192),(96,9187564034427402395801),(97,229),(110,1116978477213294620),(111,97313691721742),(112,126456119214201),(115,66195551632414175236710423),(123,8080619704189144260622),(124,7583563805),(126,64383048328715367900954771),(129,1121523864993980569),(130,698121168188039223),(131,954879131560116373),(132,121508719665298),(139,8892303533760411074717),(149,118477903405421912725274630),(155,8855405529915917942896),(166,1121530462801936498),(177,4381495708741934918596408827347078),(181,50033617788947),(182,508954588796346382),(184,50032141393949),(185,62678270173213),(193,1338782645162543749576811622776838),(194,1825580289944514897476308764278790),(200,121510666362994),(201,119309226369078),(202,102265051635847),(203,544759510679549847462585991314),(204,7822338331537795268742),(207,75263159357832243644145800),(208,7969961829221534875678),(211,1085481873164476589),(212,50582702751789),(213,131953609867318),(215,62871116281940435107168392),(218,14228750536),(219,864795044787683505),(235,265742616665235481),(236,72845455256526777952116872),(240,8855301925681393557518),(243,10470228001),(244,10470162465),(246,5905784849),(248,12886081569),(254,4462635250374772020399927075176592),(255,80273610948643),(260,1026919682631073959),(261,94018043199622),(262,98416089710726),(263,124804368777350),(264,14905419600110310195234),(265,92918531571846),(266,95117554827398),(267,99515601338502),(270,10403111055),(272,1117010360835227670),(273,128100688592944),(274,23757373539),(277,91812912316438),(278,544992183451983894),(282,16617155269953007911884985071055224838),(283,10847144912192706764806),(286,15503081502),(288,100066833784966),(289,15053052125886106181698),(290,118210990121095),(291,119311240405195),(293,68312278770055771986509938),(296,277330306866150144393750085666),(297,4624924238066569337966006432309383),(301,39216688545572550453213186462837874828),(311,1342104577746755594),(316,102266125508746),(322,109407313256530),(325,119311441690777),(327,1085497817962438868),(328,130304208887976),(332,544751652587908354480348020884),(334,7933045819780329840787),(335,968386083359498375),(351,66496713050082214595928203),(353,56630755123222),(355,2271877482961575959455378239143952),(363,9150449799522517778464),(364,8855301943825617993862),(365,7933050323380293140618),(366,594274090083949449225671131272),(367,136903694680169),(369,13623754766),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(380,100617462112370),(382,508957339790303264),(383,99517816004722),(384,1044953873154768926),(385,100617327632498),(386,9187577551825501216838),(387,837769598330101906),(388,837769598330101875),(389,819754100241612915),(390,837768498751094899),(391,837769598262722675),(395,1117019715409690738),(413,9187564043225978830963),(420,102266997989522),(421,9187451444438664429682),(422,1121528813870317682),(423,1117024664419754118),(438,35736879628313),(440,1116976274834137118),(441,8080538681735304495137),(444,55315034689386229911437448),(445,9187564043223428407410),(446,8412584594056007590027),(447,136903762043084),(449,8486497689285307326664),(458,105565599793213),(459,4243016879569862082582),(460,1116994424628682904),(462,117570471175457090184601610),(471,66528171884636),(472,14832836817),(477,2028404388097574244853803695472671),(481,517946396297633818),(486,1012671525831125986356962279456),(491,131956563484842),(498,981870486713802783),(505,990912328303599773),(514,69823878788954775369646194),(517,614088687900872197106937569428),(522,2332724718724998253256490438705158),(523,3763581666092763922438),(526,14794739153262386675778),(529,121510733349021),(531,9187559539076192723097),(532,66498041229166870657138828),(533,136903761952921),(537,8043618171436069961759),(541,12027736550504451858438),(544,1044936274593112094),(546,986406525491798130),(554,153824246536986719896847381567367289167882),(556,1121528814205984944),(558,35062538532009740542935065),(559,9187464955233519591538),(561,1000362545920833692255079727143),(563,614090803520885369427733446712),(565,59848912368325159180304398),(566,136355549880457),(567,9150666051477522923634),(571,1486237360156401674),(580,75264487744112722489966707),(581,8892375604000712245465),(587,986406529988247702),(592,986403230916870298),(598,1349336658592734821139891561664246735689760800),(607,4464621020979015458849),(610,68917110632761708053446770),(611,14315123807346273828881),(613,8117553796211801292946),(618,986407629500252314),(619,8523382168583801094294),(620,14295900304),(622,2028466291749516060052333485178886),(626,127006882013353),(627,131956025802833),(629,12470404365078758055954),(630,102264782405665),(631,12470512453668838203410),(633,118211795902578),(635,120410819158130),(637,120410953375858),(639,118211661160562),(640,120410684416114),(641,69521278381151396816289907),(642,292766415130451997),(643,5030488226640663987570376501166134),(644,981901281160478835),(645,8855270421928506237040),(652,517967839459205205),(655,9187460449436949430387),(658,109408990404622),(661,851282596369686643),(667,3210107308278544547854),(673,9664331846),(674,14564253847),(677,995413729243398294),(679,986406526230118514),(689,9187347842953120735247),(701,98967590625448),(703,544998782736457753),(704,9187564043226314358899),(705,986399382491603098),(706,9150553451042148909206),(708,4464630029826665177143),(713,50033282244619),(715,9150449853955188408377),(724,6107627597),(726,164715941728427531416470480890161688543266),(728,15052993575241854238749),(730,409863304178303007),(735,19647221536770239666315286),(736,1121515068766822581),(743,265729972281516046),(748,23757471843),(749,15838961803),(750,15504007282),(751,15436898419),(752,2080555025),(757,8080642278820318175346),(758,65893320006361639354097680),(759,9150666030035836862494),(760,299616250293637376137941499937),(762,1085466478256726161),(763,117570471193471488694116358),(764,69823546729544850863652978),(766,4243161012352003268634),(772,75264229494199290384801945),(781,981902925864427635),(785,13282160193960348811304),(786,136904768463029),(787,108807751488354105707266086),(793,132505379938449),(796,4482848325663525781442146834940040),(798,544999333498912809),(799,1080992019110232232),(800,134705007009907),(801,1117024664621220008),(804,11326751249810657181730),(808,9187564034978970435768),(814,1342132616232787978),(815,98967926169768),(816,33853944681719847509622818),(819,112713499254954),(821,131957301805228),(823,75264524642111064458494120),(825,544997682688040992),(826,8855419042361449373723),(832,66800678634040638034854036),(837,131951059763288),(838,1017931725567844466),(839,33853944758281041174921250),(841,97863179329587),(846,1121528811319795827),(847,94012606734386),(848,124808731189362),(849,134155586912370),(850,134155586650226),(851,134154512908402),(852,124258908258418),(860,65289927079803932852248712),(861,136905641074802),(862,136905640812658),(863,9150625517432280096882),(866,134704402956403),(867,136355885252788),(878,35737819283481),(879,75264155639667351533183090),(886,869298643206905995),(887,8154442783510117376146),(892,14351864145614343323654),(893,16443613244),(894,14499438098204019736582),(895,14647012050793696149510),(896,14315123789751604543522),(897,2312442300355490579888528234397714),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,517946396431958042),(902,75264524642091273853288628),(903,56826413324833400894414988),(904,65288783476248604570755222),(908,66528171851864),(910,14499591248083033849922),(911,62126769389606),(912,3187043),(913,120960977133715),(915,3186987),(917,9150666050928705323038),(918,3186995),(920,282270278373146871828672757766),(921,3350835),(925,9150670557827942711496),(926,1121528812863619241),(927,1035948325248360595),(928,2028471242300489109506482273075206),(929,3219787),(930,3318091),(931,14942313105852063088706),(932,15052993570294320398402),(935,36271648796553706417479720),(936,3318099),(938,80273610948709),(940,3187027),(941,80273610948638),(944,128108541304966),(945,66528171483165),(952,1085494518219350130),(953,33853944717761840547381292),(954,1080944184179867760),(955,1049459124130234482),(956,810742502202245148),(957,1116972981198831736),(958,2147737626),(960,12482723855),(963,3357699279667662995487),(967,7564079388915934544008),(970,810742502202146832),(973,9187451376808766169120),(975,1080962878159519856),(978,513460389326315551),(982,136349106503713),(983,537328847096122236276697055372),(986,8855256894083166822423),(989,15052993574141939679257),(997,1121522765482598514),(998,65289410557456870878118033),(1004,72846304054484587716984946),(1015,62128581238809),(1018,127006881923186),(1021,819735405792378934),(1023,837749804301860922),(1025,864771402066083904),(1026,63228025987101),(1028,14315123807345938333762),(1030,981864992377716826),(1032,15436406921),(1033,131948911796249),(1037,435807185773817442327222927495),(1038,409868252718833690),(1039,132505983885488),(1041,164715941687832997718625112885712858325026),(1045,1121514518004048022),(1051,986372988373540878),(1054,117659959230487),(1055,1117010367815032890),(1058,36574212369422328770519078),(1063,128102769434758),(1064,1040456872812445810),(1067,66526561099856),(1070,14315123812294747291714),(1072,986400482137440410),(1075,131954281717937),(1076,62129655382081),(1077,75264044954694361174982770),(1078,126454038577185),(1079,8080367507011749019670),(1080,517970588104056854),(1081,65894353240215193989414934),(1083,1040455772025569419),(1084,14027432106),(1086,75264524574524632911257745),(1089,1044962122311057585),(1092,1035926881885814886),(1095,1062976520485290098),(1096,1062976518605865074),(1102,129757540262060),(1105,8855301948774091194429),(1106,7583907910),(1107,9150666051479267909830),(1108,55616380669045303061651592),(1110,56631426072631),(1111,8043618171432110120982),(1112,129756130787467),(1113,131948912058401),(1114,122105197422659253173501984),(1116,127558852591730),(1119,544999334170386520),(1120,8486484160886587252763),(1121,1080943082654269470),(1124,56628540211242),(1125,8892199941622528671777),(1126,62126769504288),(1127,75263048690874751508447377),(1128,1040450275608043655),(1129,409860003831472142),(1130,409863304178294798),(1131,4464621016580431937568),(1132,842271545871089778),(1133,282280554095039643588122443794),(1134,544971292731129894),(1135,990912328974688403),(1136,136355885252793),(1137,66527701721141),(1138,118211527385238),(1140,30238650343438),(1141,837771247731761298),(1142,1121523864993988761),(1143,8117432186374928293921),(1144,6752269527285920596103),(1145,707150362641645626),(1146,50031738740758),(1147,986407080079966322),(1148,15435874319),(1149,1117010367546597430),(1150,75263602133733207933354120),(1151,1121530462063755417),(1153,2434136759790973803798492227059736),(1155,12886179873),(1156,129757875617906),(1157,131957033410763),(1158,7084342435913606955041),(1159,544997684231585830),(1160,614054529363309102598229131288),(1162,120410617757789),(1163,972895731307700371),(1164,118211795427475),(1165,105563586011200),(1167,1035930179346415643),(1169,614091105273031192835504939157),(1170,2454431560583041301546289728946210),(1171,13557538989),(1173,35737886261265),(1174,6494024117452704669832),(1175,8080646800016091431062),(1176,1116998273120780461),(1177,1035947773277192231),(1178,65289669010057027776749704),(1179,2028404386284037923462673126735878),(1180,9187564043225643245683),(1181,544998782736703544),(1182,136347294523422),(1183,455612715245090992391564951686),(1184,66528171671602),(1186,1116976274834137143),(1187,2312442299146564760276648040136722),(1188,15167873163),(1190,15167774859),(1191,544971292731113504),(1192,864791192133902366),(1193,7969930299079226622057),(1195,517946946456313882),(1196,56628607377458),(1198,108807788399861599707005000),(1199,128100017651782),(1200,131951059542065),(1201,1116998272919207993),(1202,986406529451376754),(1204,2434168959531839468935591106019362),(1206,8080646800015419990166),(1207,13557383277),(1208,15052993573043099418649),(1209,8412584594056007590023),(1210,16106790942),(1211,120410617364619),(1213,1121523865061326963),(1214,1121523863517569138),(1215,1080990366620844071),(1216,119311374540934),(1217,986407080079573106),(1220,1017933926604423282),(1221,136905573990569),(1222,118211594494102),(1224,120410617782426),(1225,66528171720760),(1226,6107578442),(1227,247615514018863101733507317766),(1229,35737886261277),(1231,515043206896254627164032450700),(1232,1121528813870252208),(1233,132502963167313),(1234,124259109585010),(1235,265729972281516054),(1237,515043509127709532471063355532),(1238,6107512858),(1239,7584186472),(1240,391843406298734618),(1241,396364600662482975),(1242,1085494518957400233),(1243,126458670014677),(1244,6107627552),(1245,126455716831366),(1246,5905842205),(1247,47833453879321),(1248,55616491349509745386070151),(1249,806238351946498182),(1250,1035946675981140168),(1251,544983387359035417),(1252,118761685926023),(1253,1044962112511991822),(1254,1121530462130856089),(1255,1012661248707141040763291418634),(1256,960678044181140015910979174434),(1257,7584186433),(1258,544997684231815238),(1259,1121523315976634537),(1260,1121523315976364201),(1261,1121520564311597170),(1262,7584055384),(1263,1044962121505898610),(1264,1044962122311319752),(1265,1121530463808970968),(1267,16442425404),(1268,1121511768218574962),(1269,414381198463688735),(1270,120960977617101),(1271,1117016966630621298),(1272,9187514494833447813320),(1273,1121530461929537689),(1274,120410617634955),(1275,73752592536779443454320793),(1276,129757540466892),(1277,9039940542243771400392),(1278,132506990280809),(1279,62129319895114),(1280,1121528814205984976),(1281,15089887047995372142626),(1282,9187564043225643262066),(1283,2028456387322249135360833805762570),(1285,136349643120670),(1286,118761685377159),(1288,12507189738243388162054),(1289,6567554351181762887706),(1290,127558852591655),(1291,284756435575738605669514952710),(1292,4243165518150721036314),(1293,131956563747018),(1294,1080990917853790322),(1295,1044962118283689998),(1296,544999332492271641),(1297,2028466291749552971554329658015758),(1298,9187523502575880781906),(1299,134705409056850),(1300,1035946121862733938),(1301,287235942726920625486041776194),(1302,66526628208672),(1303,279807395206457740615961870370),(1304,118761685434451),(1305,544757697290793403921059741836),(1306,118211594018951),(1307,14462706768234112671750),(1308,124802287943730),(1309,70427898814747242860322966),(1311,869298093518168209),(1313,8043753311868605218931),(1314,8523377665534265466995),(1315,116004651491354),(1316,118761685925911),(1317,30225580726326077035995175),(1318,1121523315976626377),(1319,129757540466889),(1320,132506990485680),(1321,1085495067505336465),(1323,129757875880050),(1324,14362820694),(1325,972895730301067417),(1326,1044962121573015718),(1327,6241755206),(1328,123615616849935886723506194),(1329,102158438020457321854566470),(1330,120960977428619),(1331,120960977182859),(1332,132506319544525),(1334,968389381894381703),(1335,1486237360424845382),(1336,8855301948774091194416),(1337,118207567044679),(1338,105563317084184),(1339,131956563345578),(1340,8892371075658583056529),(1341,127008761258150),(1342,136355885162676),(1345,1040450275608019079),(1346,986406526431354994),(1347,5369282591),(1348,8117553798412569755763),(1349,62126769537080),(1350,35738087718944),(1351,75263602214811197378969750),(1352,56630755123282),(1353,6107537440),(1354,4464526432741584273439),(1356,1121523865396904051),(1357,118761684885527),(1358,116006262300722),(1359,8120926281),(1360,120960977158219),(1361,5368971293),(1363,247615211787430718275924312130),(1364,896308694488260742),(1365,1080949679992610849),(1366,1044962122311057576),(1367,1121523315238314134),(1368,136901546647641),(1369,136905572950073),(1370,131951194357894),(1372,132506722082961),(1373,517961790601289747),(1374,1121528813870055600),(1377,5839167568),(1378,9187523510829668024489),(1380,4462667441652123926058495919726737),(1382,1121528812863561843),(1384,1121523865061171353),(1385,35738087784480),(1386,990912325082046578),(1387,1121528813870399704),(1388,56825306493165181198278796),(1389,136903225057395),(1390,2332732147272075922218301071310879),(1391,120410281820243),(1392,1121515066753458290),(1393,134704403030131),(1394,65288746528717261354746001),(1395,75263602025646816876478609),(1396,33853944681719847845167138),(1397,972895730300936330),(1398,15839084643),(1399,517970588104065111),(1400,544999333566095415),(1401,1017933924591100018),(1402,1121514518809747640),(1403,16616688715104353277841031299877453839),(1405,53199119357155448965939336),(1406,16616972718363054732572632045404143622),(1407,277330306866150151540777033762),(1408,124258371453066),(1410,31339302961193),(1411,1121530463204868153),(1413,63228495716405),(1414,66528171753532),(1415,1012669107979486758199131250722),(1416,2029367051181713776667),(1417,391843406298734606),(1418,2312442300960211771139970346336296),(1419,2434171435411844410366175868420162),(1421,1121520566325100658),(1422,7583907854),(1423,544749839051600474697813344396),(1424,136354006221005),(1426,1117020815256895700),(1427,851282596369686674),(1429,8412584596254762442899),(1430,98414009008210),(1431,1044962120432017543),(1432,990912324880171022),(1434,1121523315305160857),(1435,100067437764751),(1436,517963990832963606),(1437,8043600154838469697559),(1438,1121523865061171361),(1439,8892375604000712237256),(1440,71333560125763489681776779),(1441,134704738500723),(1442,247607957531392617419408400398),(1443,1117024664621359281),(1444,6863008549520195027115),(1445,111611974123661),(1447,116009685147786),(1450,1116992773347090489),(1451,127007150391410),(1452,59379802398749),(1453,1017931725836279922),(1455,123615100291544634567647238),(1456,66524815990816),(1457,50581561876533),(1458,50581897388064),(1459,14315123796898967068706),(1460,122407096840658888262115334),(1461,292766414929133593),(1462,14905419607257672720418),(1464,8338896712343852466290),(1465,29922832695026112912244742),(1466,127008157376626),(1467,120960977551507),(1468,5906112541),(1469,132505111470256),(1471,8117414157133615882380),(1472,35738087735338),(1475,981886983751221391),(1476,544994935586914384),(1477,255045873673483131460744527882),(1478,409845160357371918),(1479,1049465171511795922),(1480,30238717501465),(1482,414381199000559647),(1483,98416425255046),(1484,1017931727581429874),(1485,8338874179505261527154),(1486,30225580753336128652959761),(1487,1035946125889290374),(1488,119859653066785),(1489,3691274262),(1490,1017933926738862194),(1491,119852136398878),(1493,292764215570333721),(1494,1040455772025569414),(1495,65288783381671362860073107),(1496,131957301944492),(1499,837768498281513018),(1500,1080966174814453809),(1501,11031603344631304355874),(1502,517946396499173414),(1503,1117016964482875506),(1505,544998783407841367),(1506,127008760782983),(1507,247615514129584102970457579538),(1509,1040450275608436886),(1510,9150666052579047956630),(1511,8080637785666051260531),(1513,247607957310063222529049509919),(1514,1121528813937164464),(1516,15168282794),(1517,869283249037123614),(1518,1179663),(1519,2147737622),(1520,6107578394),(1521,7584022560),(1522,396364601467789343),(1523,62871706577752443885592712),(1524,1121528813870252205),(1525,6174269457),(1526,119856968712225),(1527,1080966175620202523),(1528,8117432186925086769185),(1529,869298643206905886),(1530,12885426191),(1531,7859263322892843270280),(1532,136352327729185),(1533,1085473625149415454),(1534,542279700448223087761007190156),(1535,1116998272918429726),(1536,98967590600734),(1537,57181517570103),(1538,864790096045736000),(1539,131956563386538),(1540,66524144877609),(1541,1040455773099180166),(1542,75264487744095128156168307),(1543,1035945574924869696),(1544,127558852329586),(1545,995415378779332754),(1546,65289410570967669760229511),(1547,126456722931745),(1548,986407080079450226),(1549,1099002568590942322),(1550,14631010397),(1551,247615514129579596624601300998),(1552,9150395803062139527283),(1553,1121502422503882782),(1555,14630494238),(1556,1121523313761656947),(1557,7584055328),(1558,864771402066083873),(1559,69521278376613707965841523),(1560,1085494518957547689),(1561,1085466478122246174),(1562,9150666030035837517881),(1563,65289410719586457463455889),(1564,9150620952253490987038),(1568,1117024664621359272),(1569,69520318722563164701327393),(1570,7785373756),(1571,7651246110),(1573,4462667441651053929332178511077516),(1574,129757540204716),(1577,85214298890254),(1579,12214255631),(1580,7584153648),(1581,131953609809974),(1582,6936804533563976482933),(1583,9150670554525783662760),(1585,2080587798),(1586,56628540162062),(1587,9150666051479267508390),(1588,1062976518136143986),(1589,1116991675178483832),(1590,131954281414698),(1591,136355885293748),(1593,986406527370879090),(1594,124806650757288),(1595,134704335847539),(1596,1121528813869990061),(1597,1116992770998689846),(1598,544999334170386488),(1599,986406529921523826),(1601,1012654900665982928595003260938),(1603,9187564030578843320350),(1604,66526628208720),(1607,1117024664621220021),(1608,136903225057464),(1609,968374535332282392),(1610,131951059410974),(1611,75264524642111067210186867),(1612,8080367522406791356466),(1613,1121523862913581171),(1615,20106926475568271488631507921637015586),(1616,9187577554575019221164),(1617,517946396499173398),(1618,9150665987699942031416),(1619,810742502202212376),(1621,981886983817388059),(1622,8043483010116975058958),(1623,9187564043226314096808),(1625,119857236893723),(1626,616564568016476080483823935602),(1627,963872585039691799),(1628,1035911480937472050),(1629,1017933926671949939),(1630,66526628151321),(1631,1117019163639873575),(1632,1116972981198831730),(1633,4966629407),(1634,990912328974811250),(1635,56630687907871),(1636,391843957598109727),(1637,66526292607008),(1639,62126769537056),(1640,132505849667754),(1641,391845606865551379),(1642,544971292999606304),(1644,968367938397724810),(1645,1121523315305357481),(1646,3221536799),(1647,136355885293683),(1648,539805937133561809179447034001),(1649,64986551913254707258335368),(1650,17594266599441),(1651,9150620994039631102016),(1652,131954281414705),(1654,564565645203929936007949082760),(1655,594274090083926924079702065292),(1656,7969961829223347151000),(1657,56630687957006),(1658,14362001441),(1659,1824012830908153922),(1660,66528171745340),(1661,1342104578015199270),(1662,1837523629790265410),(1663,8120770592),(1664,123617129618052973334986786),(1665,14563278880),(1666,16107044879),(1667,73753072219680453824766066),(1668,544997684231815223),(1669,1040455773099180175),(1671,64987511238522682488291475),(1672,30831298194872739230449698),(1673,1121530463808970936),(1674,75264155639668449299849369),(1675,35738154893343),(1676,18136064266755552825303066),(1677,270248416590946333),(1678,8194393096125162813400294109806626),(1680,1121515067424546930),(1681,8892168412026620747834),(1683,1085494517279621265),(1684,134704335314994),(1685,66498926925102680015872140),(1686,30238717501447),(1687,14942159955973921456143),(1688,1121528813869506649),(1689,1121523314298642585),(1690,62126769528864),(1691,960671696029287932351117312034),(1692,7969961796231957798986),(1693,960678044181094977166329085986),(1694,72846525428928117055299752),(1695,1121512317907263602),(1696,105565598990369),(1697,2434136767347830231678982132613144),(1699,13557440685),(1700,1121528812594897041),(1701,1098998718152204402),(1702,1010190205586479565911896899594),(1704,50031738748959),(1705,65288746582760457151651976),(1706,7121285482350571135129),(1707,9150404801458388541468),(1708,136354072559709),(1709,124258371403944),(1710,950307905725718559),(1711,75264229273503114548084790),(1713,56631426211895),(1714,1035927976699158551),(1715,1825580289944514910987658006249487),(1716,9187564043226381377712),(1717,990912329042026610),(1718,1121528813870096557),(1719,5839069206),(1720,112713499369645),(1721,105557411495958),(1722,1819486138248028170),(1723,74962256289195862197280801),(1724,16107307089),(1725,66496823744058005826723980),(1726,83568722632727),(1727,132506319282349),(1728,47833118138393),(1729,1121530462130839705),(1730,56628540211214),(1731,995413728706117746),(1732,105560699912230),(1733,119856431865872),(1734,121510062260368),(1735,8121000024),(1736,1121528813870317752),(1737,8043744286519219970071),(1738,35737886392351),(1739,9187518998982092554354),(1740,66497856833787026402918545),(1741,517964540790104090),(1742,247616118039010515035940519970),(1743,119859250946183),(1744,71333006696401531641987104),(1745,8043618185727237677083),(1746,66498483964537087903039633),(1748,66528037625904),(1749,66196547657538609962229900),(1751,9187523509178924015769),(1752,544997681681326112),(1753,1121520565586559090),(1754,62870046285209169762017416),(1755,1085470326144606353),(1756,75264044959200709849841813),(1757,824242854582894622),(1759,59927343505434),(1760,1121515066619011186),(1761,56631426211878),(1762,7932514332890752081946),(1764,131954280898624),(1766,75263491412736369298186390),(1767,9150566947541339070491),(1768,4243192539750297198647),(1769,15436669065),(1770,118211593576471),(1771,1040449724912582770),(1772,1121528813870252141),(1773,2312442300355490579888528234397719),(1775,1085495068377850032),(1777,131953878245434),(1778,837755296490463263),(1779,74962256293718160368271494),(1780,837748699420696607),(1781,32437673631766),(1783,968391028141899890),(1786,105563317084191),(1787,9150602992287317287026),(1788,981883686357368922),(1789,517946396431925270),(1790,292766964819165209),(1791,869293696008462448),(1792,10201727009),(1793,7584047192),(1794,869295894763380881),(1795,129757540466897),(1796,8043649714780571410522),(1797,544759510679549847462585925770),(1802,1080966171056357408),(1803,17044175241223),(1804,1044962122311319761),(1805,30226576990133590665265222),(1806,7121285486749087408273),(1807,124258371461259),(1808,544997684231733304),(1809,66498041368780108440174737),(1810,66528037625944),(1811,122105677195626758332022818),(1814,13355319327),(1815,2129900615736198756450881027457048),(1816,62870636594530327215554694),(1817,544997684231667760),(1818,14563368992),(1819,1040455771018895529),(1820,299616249814139143052050251782),(1822,1080981568514555993),(1824,963872585039945786),(1825,2312442301262406305528384630046738),(1826,126449676247070),(1827,1085494517749383337),(1828,12470525977662262501394),(1830,72845344589573134576918664),(1831,1080990364070625329),(1832,990912328907726963),(1835,1117024663345430617),(1836,544971293066715168),(1838,1035927975759634514),(1839,1837523629454671904),(1840,62129319895054),(1841,117269494265800675729621024),(1842,8892267489015641309240),(1843,12886147105),(1844,132505111232621),(1845,7121289988699447361689),(1846,7969808679346279465096),(1847,71334740861516985543000203),(1848,8275470732594826961968748109750301),(1851,56628808704011),(1852,986403777450541088),(1853,56631425966121),(1854,1121528813870227632),(1855,8117553800061971415155),(1857,7932964726946336424000),(1858,4464526447035571208224),(1859,9150666051479267647654),(1861,116006597845042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ca104c0c30411 0x30c6d746b18186 0x1b360618b3e8d87 0x2142368c0c3192d) (w 0x30c33747158186 0x1c6e0618b2a8cdf 0x10123e1c0c31b71 0x30c43544058186)) (q (w 0x1afe06186be8f9f 0x2fa3e9c0c30fb1 0x30c67640bf8186 0x94e06182528fb3) (w 0x13121bec0c306f9 0x30c24544c58186 0x122e19e86d48187 0x143c06d8a1109dd))) (q (q (w 0x26421a82c30a7e 0x36e0e881cd009a 0x307c25381250a79 0x172425e858f0b22) (w 0x13be51184b2894f 0x6f23efc33d0801 0x330a403c4230312 0x1012208c4130822)) (q (w 0x29a460d81b50a52 0x1f9a202c5dd0ee2 0x1f4c1a644118822 0x1dc62aa879a8827) (w 0x167a3f3c3bf1a35 0x277a16dc47905b6 0x190e33582190c86 0x177410d82f91559)))) (q (q (q (w 0x356c11d830685f3 0xbe62ee8c1105f2 0x203e049817b039d 0x436208810d1905) (w 0xd0c59c86ab1565 0x18cc34348178d32 0x20c636081b49053 0x212e15982b70e11)) (q (w 0x167a428c4790369 0x2e42431c4f1136e 0x16542a541dd83ba 0x3f627a80fc90cb) (w 0x16f62de851d0a95 0xdb415983150e11 0x1b743dd834307fa 0x7be20881ef06c2))) (q (q (w 0x1b760da87151795 0x214c41683630db1 0x2242435c9b9110a 0x7c20d3c663034e) (w 0x69c43581d50f1e 0x11bc3318a571c0e 0x69e45c86130bba 0x13ec0d386db0299)) (q (w 0x1fd42a9823f0042 0x375c2aa87151172 0xc5418443178a 0x2dc418b40218bba) (w 0x69e2ee800909fe 0x11be1838c8f05f1 0x11bc5df821b1bcd 0x13cc36e841f092a))))) (q (q (q (q (w 0x840d385dd1736 0x1b74279854c88df 0x387c23746db8e2a 0x17743318ab5092a) (w 0x11be01081a70db6 0x38dc13280c918d9 0x25345df800b05f2 0xaba064c3eb0bba)) (q (w 0x86c6338227013a 0x198c237823d0192 0x9dc52b849b00ba 0x69c105806b04ea) (w 0x1b6c5ec82690042 0x276c005406b8bba 0x2102064c5dd13b2 0x34120d3ccad0b1e))) (q (q (w 0x32ac0d38bf5199e 0x8f460e8907072a 0x348435e86a5163e 0x2e6c2a084db1b2e) (w 0x193433180c9175a 0x11f413a82771b0e 0x84004894900ba 0x1ac2ee86db17b2)) (q (w 0x90410c8b4880bb 0x32d43548c1105fe 0x82c27f8b5b0d1a 0x2f64010806b00ba) (w 0xe202ec5dd0db6 0x174639854f1386 0x177401086db17b2 0x333c61a83fc80bb)))) (q (q (q (w 0x1f7c4178b4480d7 0x2f7c04e82ad0402 0xaf45ff80c98822 0x1be20d3c3f1119a) (w 0x82e208809b012a 0x10443be80530739 0x82c15787f305f3 0x253c06a831516ce)) (q (w 0x227c61a83450682 0x222c40c883512fe 0x1ae1f8806b034e 0x2b8c21084f113f5) (w 0x16342e284ae834f 0x81c6e1881485ff 0x332c3fb43158402 0x203c1ce885c88df))) (q (q (w 0x10442ea85d1097a 0x1bf425e8a36892b 0x74408f84b1096a 0x1044503458d8822) (w 0xac22187f48d1b 0x78c3f940218042 0x22cc42d402b8f32 0x1b760e787f28db7)) (q (w 0x21ae3eb81db0fe5 0x223642d88a307f9 0x9f41278af70b9d 0xea44468a7105ce) (w 0x222c40c81cd074e 0x228c3eb88490fe6 0x2236208885b1556 0x1fcc448c1690ef9)))))) (q (q (q (q (q (w 0x2c5244ac18910d6 0x22661ff83fd049e 0x6d4225881308b9 0x1ee435386ab0a52) (w 0x222c2a7812f01d2 0x22542cf85a51322 0x21ba22ec4110a02 0x21d444a87b51c7a)) (q (w 0x21c26347b588ba 0xa543cf40878822 0x31c0cf816704ba 0x1e640fa8041019a) (w 0x2fbc21180fb010e 0x73425b8557010a 0x20642e985d103a2 0x10ac42485a51116))) (q (q (w 0x21d43f981230fe6 0x22544c8859f08ba 0x21e41a87b50a02 0x1e6442d804111f9) (w 0x10ac07d81e303ca 0x21ac40984230f72 0x264404381d50fe6 0x21e28088950b3e)) (q (w 0x59c07488e10d4d 0x10407d81f90f9a 0x1e7c03e8638898f 0xe1c1c681531bfe) (w 0x31bc35347b583f2 0x1bd41e486609143 0x1b5c378848d06ca 0xf8419a86ab1912)))) (q (q (q (w 0x1a0407488a10622 0x3ec02084c70f6a 0x7e444f85a51032 0x48c409886e81d3) (w 0x17843cc448d8fe6 0x108c24687b901d2 0x22542cf89910b72 0x1fcc09188490a02)) (q (w 0x3a622e8e5710ea 0x12363eb886b134d 0x1fcc091884901d2 0x3352074c45d10ea) (w 0x1fcc074885b03ca 0x279a074c89f1092 0xc0c42d86a70782 0x3a2181c50107d6))) (q (q (w 0x2122043c835010e 0x22542cf85a50606 0x6ba043c501010e 0x1042e180f7096e) (w 0x1b6c1ff82b112c2 0xee442d81dd0f72 0xedc68281b507d2 0x192c05185290fe6)) (q (w 0x20d42cf89911a96 0x1446c86a907da 0x225428085a3010e 0x1dbc31140878012) (w 0x6be03f8ad881d3 0x77629e84ab0ba9 0x1ee408a81d11c7a 0x227a181c1e510ea))))) (q (q (q (q (w 0x16ec3408b0d070a 0x7d414c83c10b4a 0x34140f087e70fae 0x38c17088950fe6) (w 0x21240028009172e 0xfac42d82f7010e 0x1fcc0918ce488bb 0x143cc893f03aa)) (q (w 0x269c3eb44ab906a 0x1232263c1d503ea 0x131c0ae8041100e 0x140048b9701c6) (w 0x12ac3f981230fe6 0x140048b9701c6 0x86c29588351092 0x117404383090642))) (q (q (w 0x11a426a40e390ea 0x271c44f86e10dc6 0x1ee407882e1112a 0xc8443a80e3106a) (w 0x1fca22ec0870612 0x11741f5885b1b02 0x117643a80e30f72 0x245cb84d70e7d)) (q (w 0x11a644a80f1000a 0x2e5c44a849708b9 0x3c607880050012 0x11763f98d051625) (w 0x1b72246cbef1119 0xc9c18444ab97de 0x152a078c08701e2 0x22cc22e4309825e)))) (q (q (q (w 0xfa442d83ed106a 0x42c5ef44c790ea 0x13f424b88b309ab 0xfa43f9885b098e) (w 0xac406744c7912a 0x38c18144d7896e 0x3c41f5846910b6 0x23a2071c7f3098e)) (q (w 0x216c1f5883503ba 0xc0c71e811503be 0x3c643a87f30f72 0x1732181c3b90749) (w 0x10bc20a84b919fa 0x222c40c853d0a76 0xc443cf44698822 0x395c2ae8cdb06ee))) (q (q (w 0x2d7c39a84690aaa 0x5e4117897f0bee 0x1e647028d0503a6 0x2f7c0f281e310b6) (w 0x37ac1a387d7049a 0x4fc40c834306ae 0x2124175833701e2 0x21d40918087098e)) (q (w 0x6d2234c4110fe6 0x108c2cf8e5109f2 0xac457d850a8a03 0x2d140fa80411152) (w 0x140518d0503c2 0x1fcc44588190012 0x10441f5885b025a 0x78403f8bfc8a17))))))) (q (q (q (q (q (q (w 0x13e428581b51a0a 0x79424680fb01e6 0x20d41f5812d10b6 0x225406880f108d2) (w 0x38c3f98087098e 0x2409b849681e7 0x4de07984fd112a 0x227c57a84230b3d)) (q (w 0xd0c3eb835706ce 0x1fcc3dc811303ae 0x1df20ebc83505d6 0x343c07d886b17de) (w 0x212444a813703ae 0x38c3f98087098e 0x16d2043c0f309fa 0x4bc2a640e383ca))) (q (q (w 0x4de27f8d0e81e7 0x20ebc4110dfd 0x104438240018822 0x1236208870688d3) (w 0x107224bc411139d 0x10443a3441d8822 0x13e62088808898f 0x1c72285c4110e91)) (q (w 0x104437c45298822 0x152e20886fc8a57 0x2c5a2f0c41114c1 0x104456e464b8822) (w 0x1be62088aa68dbb 0x2da237ec411145d 0x10445af46ff8822 0x1c1e2088b8a8e0b)))) (q (q (q (w 0x1dca38ec4111249 0x104464f47358822 0x1d1e2088cf68e7f 0x35323a4c41119f9) (w 0x10445e947738822 0x1ed62088d2e8f33 0x24da1cec4110739 0x10442fb47e78822)) (q (w 0x20262088a4a8bef 0x6122d8c4110b61 0x104451541858822 0x1cc620887309027) (w 0x60a43ac4111acd 0x10445a241838822 0x22562088970911b 0xeea450c41115f9))) (q (q (w 0x10446a143bb8822 0x2ce20880b29147 0x397a121c4110485 0x104473848ab8822) (w 0x22de2088b9c9167 0x1eea411c4111045 0x104402c47bb8822 0x226208808880b3)) (q (w 0x3672256c4110959 0x104442e48bb8822 0x8d6208823490bb 0x11522f8c4110be1) (w 0x104406d44558822 0x155427d8e7881b7 0x1f5a208c1e51832 0x216c208818f16f2))))) (q (q (q (q (w 0x1fcc60c855507d2 0x10444fa87748823 0x1122208c08709f6 0x1aa45ec55100ba) (w 0x25ba1a7c85b069e 0x11c4239864b04ee 0x1b2426d888b132a 0x10f41a789b90b56)) (q (w 0x22043ba88bd0896 0x153427f83e90db6 0x2f7a1a7c4110aa2 0x1fcc6c28b67073a) (w 0x16ac05b8b650952 0x222c4dc82ff08ea 0x1b6c440885b1032 0x20d4208889707d2))) (q (q (w 0x136c1a7802107da 0x38d42a8854d085a 0xfa436d84111102 0x1b5c055834285ff) (w 0x1b6c5ef87f28157 0xbfe17f810b07d2 0x16201ac0090069 0x1bbc60940598bca)) (q (w 0xe861d082aa869f 0x11ce0e7841187fe 0x1bbe41d8957104d 0xd1a45ecaa30f7d) (w 0xa0c12848c585da 0x345c20084bd063a 0x79466586d70db2 0xc7627d859e8507)))) (q (q (q (w 0x1e3a463cb5b0989 0xb545bd48e7806e 0x10b448744cf899e 0x110c59748e991ee) (w 0x23f60c6858291ef 0x14d42f08a5f0165 0x1a441a14901823a 0x21d2348c3630dae)) (q (w 0x241643884351576 0x243e1d28053074d 0x59407d80370ee9 0x1bda489c1f502c2) (w 0x215a48ec3c91b7e 0x14ac38044a7894e 0x35c08f83651243 0x1b64471891d08ea))) (q (q (w 0x5f44f588f5172a 0x1e8427686130cb2 0xb541f486890d0e 0x173425b84c30efe) (w 0x1e8c3d989dd0f72 0x16ac53a80570f7a 0x34f463444758f62 0x17745cd477f8bba)) (q (w 0xe4c2158166923b 0x21f4360866e924b 0x130407b46c193c6 0x24de08583469253) (w 0x265a4a1c5c71b35 0x5ac3c3855b0aae 0x1e1e21a8aef09c6 0xc024a5c4350969)))))) (q (q (q (q (q (w 0x235c1ab85550c26 0xc062008be30cfa 0x2f8c18c84570159 0x278a056c3ff0802) (w 0x364246bce7d06fe 0x235a4aace7d06fe 0x1b524aac955065a 0x5a42c7425184a2)) (q (w 0x2640bb848c92b7 0x1eec08681d1039a 0x43640787f9105e 0x12e425884870ba5) (w 0x25861698e468f77 0x259e0e78099142d 0x19f433d82890159 0x214c0be883a92d7))) (q (q (w 0x25c615880c892df 0x5c227852b10b9 0x5dc2c584af0962 0x152c0954017901e) (w 0x162e2d583ae8257 0x25ce27c85650ba1 0xe7424a856509f1 0x198c0da4979901e)) (q (w 0x4cc01b8e6c92ff 0x261e6f287e2930b 0x263e3de81df0fed 0x26661f5857f00ad) (w 0x25642c28b7510d9 0x2ac1708cf10216 0x161602b84fb0d4e 0x32f425b8a5312e9)))) (q (q (q (w 0x1aac3098585184e 0xd9c7008a210db2 0x77c4c78a0b1332 0x21b22c2c3eb00ae) (w 0x9b44904959847a 0xd2e2b8834a9243 0xbac5de8141068d 0x1aec31d81b48283)) (q (w 0x348437186e71802 0x184c50f498f86fe 0x8f431f49998cfa 0x308c4c7897d083e) (w 0x89c4cc499d9802 0x158c6c2886d055a 0xac43f98975133a 0x2fcc600840f1196))) (q (q (w 0x7540f383eb00ae 0x158e2c281df1846 0x30a43f882310281 0x1bca4ccc3eb00ae) (w 0x2ae435587f30ce2 0x175c2ff86130dc2 0x3614632826917b2 0x1aac622499d8462)) (q (w 0x331437087eb134f 0x31424c849104ca 0x26744ac42658196 0x1fc0ea8265010a) (w 0x26644c781e71c02 0x158c167840f0772 0x13b41f580571846 0x7542c28e0107d2))))) (q (q (q (q (w 0x3064718426583be 0x108c1bf8c7f150a 0xd2c51981910b76 0x14842b881a08697) (w 0x6fc0e18a330092 0x26ac25b85cd0b4a 0x504118886d155e 0xd2c651810b0286)) (q (w 0x1f41648e0506ae 0x99410f821907c6 0x38040f383e909da 0x15c0ea81df0b0a) (w 0x9b422a404987d6 0xe5c4ab870b078a 0x1a1a0a1c3eb00ae 0x31e433285df1c0e))) (q (q (w 0x1ea40be81430f72 0x1ecc13d83e90592 0x232a0d0c7b10f46 0x1a74653838907c2) (w 0x50c1e4895683bf 0x103a0a1c3eb00ae 0x50a132c2cf071e 0x1ee41f487a902fa)) (q (w 0x1ecc0d081df071f 0x1e8470087b10f46 0x15d4021863e8343 0xf844be8d211196) (w 0x79c0d0821b0712 0x1ea20efc049003e 0xfa422ac3b90f4a 0x7540ef8ca704ca)))) (q (q (q (w 0x6843d08e010f62 0x77e024801f03ce 0xf8c03e82c90695 0x6840ef821f07d2) (w 0x79c700801f03aa 0xe6470241a18092 0x115420741df87d6 0x9963d882cf1c3a)) (q (w 0x19ec238865914ad 0x1edc04e84c1163a 0x1ee420782b11b52 0x99465383e11196) (w 0x75400f87a10f7a 0x79c70081a103be 0xc8435342658092 0x175c6844321865a))) (q (q (w 0x6f426d895a8697 0x3382190c32b0642 0x13cc083858f02d2 0x29f4353410789b6) (w 0x30440838cf1138a 0xc84653826304ae 0x7540c884750aaa 0x79c0d081df07d6)) (q (w 0x1ec42d582651c02 0x9942018049003e 0x1ea40be8956820f 0x328a0efc3b907b6) (w 0x1e8c3d98e39023e 0x13b2131c17d0f7a 0x232c1c7426587d2 0x1e840ef87a30f66)))))))) (q (q (q (q (q (q (q (w 0x77e1f5805703ce 0x15c3d085ab04c5 0x41c0ef835707d6 0x12400f87b10342) (w 0x17a4380401f84ca 0x9ac13686970a56 0x19ea024c20305d6 0x1bec35241078dfa)) (q (w 0x177455641a1913a 0x98e06e87d683bf 0xe5c132c78103a5 0x4cc01a82128643) (w 0x84c49688b08657 0x126c24884a10c36 0xa2c03f80c5019e 0x1732109c03f0aee))) (q (q (w 0xe740e9438f9ab2 0x389452b887e8733 0xe3c2e685ab1102 0x124431984a10426) (w 0x15dc14584b70936 0x6c462585550af2 0x6940b281010212 0xe34671832b02ba)) (q (w 0x7c1678a3f007e 0x23940cc41b183aa 0x3341be86b100fe 0x5540a48afb018a) (w 0x66620781970202 0x6fc7058b7f00c2 0x103c1c38df900fa 0x75400f85ab1c12)))) (q (q (q (w 0x2832109c5a50362 0x1f410a81c302b2 0x18cc7438466859f 0x70c0808155019e) (w 0x8740af438f86ae 0x1fc05781a30516 0x31d43588209071e 0x103c1c38391059e)) (q (w 0x25b2057c18d0312 0x946688b010516 0x1d540ff81430eea 0x1ac45db857b098a) (w 0xe1c1f58c0118ea 0x6340c48169003e 0x68c40d82148347 0x6240c685c7015e))) (q (q (w 0x103c10985a50362 0x332057c01f03aa 0x6d42a8845b0146 0x5640aa81490d62) (w 0x1fc03e80730202 0x103c05781bf1c46 0x2be2d281d5003e 0x1a620a4c2810cc1)) (q (w 0x31dc47f82eb1842 0x4142cf41a389b6 0x2edc26284030346 0xee41f083e318ea) (w 0x15c2d28213015e 0x2be0d8801f07d6 0x23fc55a866f034d 0x31aa0d1c0070722))))) (q (q (q (q (w 0x31d426281a3161a 0xf841f186ed0e36 0x6c41f5801f0772 0x155454d41a3815e) (w 0x1ab436b83430d32 0x31ac2628bb705d6 0x6c41f5805718ea 0x103c1c3839106ae)) (q (w 0x69e00f81d50346 0x91457d8423059d 0x33a109c215006e 0x6e4211815511ca) (w 0x84c01a818d037e 0x103c00f81a700fa 0x30da0aac1d50346 0x4bc07d88070aee))) (q (q (w 0x75400f81a302aa 0x3bc0ad854c82ab 0x1f47058ad90c72 0x2409780fb001a) (w 0x153428e834e8347 0xec45f341a7832e 0x65c0d3828b02b6 0x2e1c6cc8c7482b7)) (q (w 0x14241a78199177e 0x56c08081590a9a 0xe1c0d188eb0722 0x92a0adc3eb081e) (w 0x1e7c0be8143148e 0x1d6c107875503fe 0x54c40682150ffe 0x56c0998035004a)))) (q (q (q (w 0x7c20783870346 0x2bc0d881d507d6 0x5f450c415382aa 0x2c9c5db817d1426) (w 0xf8c5f9871b1c12 0x5540a983b907c2 0xfa40d883eb015e 0x54e09989c0815f)) (q (w 0x3b419a8cdf0321 0x15e44038b7f0372 0x338c0b080410172 0xcd205cc0ff025e) (w 0x6340c8830f19be 0x5840dc81c30af2 0x2e410b803500e6 0xfac1c380ff02a6))) (q (q (w 0x31d432f8c068173 0x7c1f480b902ab 0xb2416a81b103aa 0xf840aa40b9815e) (w 0x2bc16a82c90172 0x76c60040af8362 0x24b45a040b98ef2 0x2e240a780690cb2)) (q (w 0x1b546f785cb0b8e 0x1a9c35588e10dae 0x328a0a7c35703aa 0x53a0aac9931baa) (w 0x47c490414f8692 0x2ac3cc8c090d6e 0x1a9c2aa82e10dae 0x246409786c70a9a)))))) (q (q (q (q (q (w 0x15c0aa814f01a2 0xe441ab827b07d6 0x7c0ea82c9081e 0x1ab417586988157) (w 0x13ec21983e482ab 0x2ac26d815502b7 0x1f6c3e887c100ae 0xb24207839107d6)) (q (w 0x2e40ea83e90f8e 0x76c057801f147e 0x6662e386d68157 0x38843f5855511d1) (w 0xf5458641a382e6 0x68a0d3c5b70be2 0x69c11e87f10462 0x1efc1ab81a38fba))) (q (q (w 0xe443fb83eb00ae 0xfa44c382c9081e 0x7c51f80b903aa 0x1a0a0d3c0ab015e) (w 0x1aac62f814f1a0e 0x2d6437a84fb0cb2 0xf2c3b181730fd6 0x261c0d387f30b6e)) (q (w 0x2ac3df87f707d2 0x2e4164840f0722 0x2bc00f81d5147e 0x1fda05cc4030157) (w 0x31dc2a4414f961a 0x15e456888ff0c0a 0x53e32785df029e 0x2c9c48c84ff13dd)))) (q (q (q (w 0x4bc2a741a7977e 0x1aac3538b2701da 0x5cc3f586f509f6 0x16dc0a781b18772) (w 0xf64146829b130e 0x2ac1dc801f07d6 0x2e605c80af0f7e 0x2e40a7c3e907cd)) (q (w 0x2aa05cc0ab015e 0x249a0a7c0af029e 0x261c4ab81c705c6 0x2e41dc8687096e) (w 0xf6416483eb00ae 0x2ac0a780af0536 0x24642658caa83ff 0x2b8c63b86410286))) (q (q (w 0x98c3eb839111fe 0x76c4c387c10fa2 0xf6405c80af003e 0x53e0ff80ab029e) (w 0x10b43ed85790a91 0x175c2ff86030c2a 0x1e941f284c509f6 0x15c48487d50462)) (q (w 0x76c3eb801f07d6 0x261c1dc828d0536 0x2e405580af07ce 0x271205cc3e9029e) (w 0x13cc5cc85490c0a 0x294434386330ae6 0x53c055829b0d06 0x7c05c83e905aa))))) (q (q (q (q (w 0x2bc05583e907ce 0x1a242ee840a8157 0x1a9435384f30c66 0xa3c20540b991fe) (w 0x23fc31986870d12 0x103c10d8331065e 0x75400f838705aa 0x13c4297414f8156)) (q (w 0x1f6a0ffc5a5183a 0x7fc58687f703b6 0x23fc05c814f0ae6 0xee4198832f0646) (w 0x2bc0ea82d5081e 0x7c05583870436 0x13ec3d283e48173 0x76c4c382630d4e))) (q (q (w 0x16dc3b181b0829f 0x53c3df87e30fee 0x23fc1dc801f07d6 0x75420783310646) (w 0x7c0558387015e 0x136c0ad414f8172 0x6c61a587d482b7 0x1f6c0ad86bf0d46)) (q (w 0xfac02b88ff04c6 0xe1c0ed80b910d6 0x7fe057801f0156 0x56c35f81b10d51) (w 0x21ac02b82630fb6 0x2b7c0da415b83b6 0x10434c81691956 0x1af40b382eb0286)))) (q (q (q (w 0xccc0ad85790b82 0x15c0ff86ab064e 0x261c05c886b07d6 0x2bc0ed87d10f82) (w 0x75400f80ab070e 0xd9426486fc8287 0x1fc435a81a31c66 0x1d8c11e86f70dea)) (q (w 0x16dc1e587dd0fee 0x56c4f388fe82b7 0xfac02b83cb0b6e 0x1f8c00f83870622) (w 0x53c15881430f7e 0x2bc05c886b0156 0x302468886968157 0x2ae1f480aa815f))) (q (q (w 0x8bc38085f70731 0xab4136826b0452 0x1e143c580b98556 0x31720a1c1e30f26) (w 0x8940688697061e 0x1c2438087670a56 0x8f4114822f1012 0xaac156826d04d6)) (q (w 0x1fb43ee87e30fe2 0xc4402b8d850286 0x3fc1f583e917ba 0x7a41f0840f0562) (w 0x75400f83870156 0x1ac401d80068287 0xd4007403b8266 0x2ac0f4801f025e))))))) (q (q (q (q (q (q (w 0x56e1f48d9e829f 0xe340ae825f081d 0x1f64554829c8347 0x3bc0d1800d0102) (w 0x16c0ad814f001e 0x7c0ea81bd0386 0x16e0a180ab03d2 0x68e5a584a30ca5)) (q (w 0x2c344ab8de9184d 0x3bc07686a70363 0x1eb40d181bb02d2 0x5842bc828b18de) (w 0x2438d8279071a 0xf6c1dc83eb00ae 0x16c1f1803b029e 0x7c0a180ab03d2))) (q (q (w 0x6c450941a383aa 0xf6c1dc87eb184e 0x6c61f5805703d2 0x1e2c3c889570f49) (w 0x6ec0b481b103c6 0x15e414587ad00f2 0x3c593837d02c2 0xee41f580570346)) (q (w 0xf8c01d814f07b6 0x50c05581e900b6 0x3a02dc1d5003e 0x1e60f4818d0312) (w 0x1e42148b4b0b05 0x100c49f815d008a 0x7541f1803b029e 0x50c05581e9003e)))) (q (q (q (w 0x24bc0da404580b6 0xa2c0af803d0046 0x1e4099803b0102 0x16c02281bd0386) (w 0x2ac0f4801f03aa 0x4cc60a403d8286 0x11842a840458aee 0x1140a7815f00b7)) (q (w 0x7c0ea84230aee 0x1e601e80ab03d2 0x1a2a02dc57700b5 0x1a042aa8ddf0b4a) (w 0x11c1c6825f02c2 0x7c0ea884f00b6 0x16e0a7803d0156 0x1a140c889dd1949))) (q (q (w 0x15541ab80790b4a 0xa2c1c8849f0762 0x16c0ae803d02be 0x20600f81d5029e) (w 0xe3404086871881 0x127c1d8815d0722 0x75402d815f0516 0x101c01e801f029e)) (q (w 0x7540a7805b02ba 0x56c0dc405b803e 0xec1f18079052a 0x2ac0f481d50286) (w 0x1e5a040c01f00b6 0x2a0c61c8c7d03c6 0x169401589dd0aaa 0x1e40c886ad06ae))))) (q (q (q (q (w 0xe443d68133007a 0xec1f18081081e 0x7540f4814300b6 0x39920adc0ab003e) (w 0x644356815b1b1a 0x103c1ab83910f5a 0xec02283e30102 0x75401e807900b6)) (q (w 0x50c05581e9003e 0x91403b81b48077 0x103c1c681591506 0xee437a403d8266) (w 0x4040ea803d008b 0x2ac0f4801f0076 0x45c0da403d8d92 0x114207815911ca))) (q (q (w 0x404732803d029e 0x7a400f803b03aa 0x78c3ca403d8156 0x11616882cb17f6) (w 0x16e003800b001d 0x50c02281990079 0x78c6c5403d8156 0xc1c35384fb184e)) (q (w 0xec07d83eb07d2 0x50c05581e9003e 0x17342aa811680ef 0x294434381b5096e) (w 0x20621e81b480f3 0x31d462f85510cd2 0x103c1c6802502b2 0x1e432c86f70772)))) (q (q (q (w 0xfa41838101177e 0x3ec1f581d5008a 0x2ac0f4801f0076 0x1ab403b86c90286) (w 0x404363803d004b 0x2ac0f4801f0076 0x9201ec1430d92 0x7c01d81010d8e)) (q (w 0x2ac0f481430d92 0x19644fe86d2804b 0x9437a86f30b8e 0xf41ab840f0772) (w 0x7540558143008a 0x103c1f1805a804b 0x943d683910182 0x3ec0a181d5008a))) (q (q (w 0x2ac0f4801f0076 0xe441958a3a804b 0x213a01ec57915a2 0x1160b285510046) (w 0x16c022803500d1 0x15e41c88ad1007a 0xec07d814303aa 0xd605581e9003e)) (q (w 0xf600f8133029d 0x160a022cd8b0bd9 0x78c022406988f6 0x175c01589d5188e) (w 0x6940348509034e 0x11c12f8d55081e 0x136c2168461036a 0x4040a1854d0aa2)))))) (q (q (q (q (q (w 0xfac01a87ad004a 0x3c0ea803d02ca 0x7a400f803b01f6 0x8c2a840458156) (w 0x7c0ea8165008a 0xf1418f4023807a 0x89c01840458d6e 0xc61588bdd055a)) (q (w 0x10b4023cd790a85 0x8c0ab803d0062 0xf8c0ea840f004a 0x50c01d80fb00b6) (w 0xc600f80ab03d2 0xc4007847d1a8d 0x75402d83e3081e 0x7a401d80fb0286))) (q (q (w 0x2ac00f80230516 0x20241ae8044801f 0xab43c1878b0172 0x1832018c2ab0406) (w 0x8f437486970bae 0x1fc446185cd1012 0xc40f184cd0fc6 0x2f746c282ab055a)) (q (w 0x98412a8d8f0056 0x1162aa87ad0562 0x89c266822304cd 0xac6c782ad0062) (w 0x27a018c3eb00ae 0x184c5e686d30d5a 0x1ab402e8e4e80b7 0x84203bc6d30bfe)))) (q (q (q (w 0x19c447186f70e8e 0x29dc2eb80770c3e 0x99c11382af04d2 0xad43c9878500b6) (w 0x86401e802b03c6 0x325420783b90492 0xc1c02280311772 0xfac02b814301f6)) (q (w 0x1eb4011855502ae 0xfa401d80f5006a 0x7c00780ab03d2 0x2ac5ee802503aa) (w 0x2ac0128046801f 0x3c0ac8551085a 0x3e01e801f0076 0x7e107820d177d))) (q (q (w 0x8e00087130251 0x96066849d0189 0x399c0f888e70515 0x306400781d5198a) (w 0x15dc733402b888a 0x241c60c802b0846 0x914211402b801e 0xc60078e67120e)) (q (w 0xc30785df1601 0x28d42cc8029004e 0x1fc063818f0056 0xdc0ea89070516) (w 0xae00781f11cce 0x1294015867f168d 0x15e40188a350b32 0xa2c03f80c7019e))))) (q (q (q (q (w 0x399c01b81d5120e 0x241a015c00f03e2 0x3fc0db800f07e6 0x33c0158bfd037e) (w 0xc40ea828b00fe 0x399c0f88037120e 0xa4c003402b801e 0xc606781bf04ba)) (q (w 0x6d4003843f1269 0x31a01ac07f00fa 0x40401a803b941a 0xac4c2815f02ca) (w 0x241c0f88133006e 0xae00781d51cce 0x7c40ea80370075 0xee0078e67001e))) (q (q (w 0xd201ec00f1ccd 0x26140b2815f0202 0xf409981f1006e 0x241c00781d50076) (w 0x2d40e14035801e 0x1c07f837902a6 0x15e409981d905a6 0x1fc0ea8037019e)) (q (w 0xd40f889070516 0x1a845ec4007801e 0xc4149835504f2 0xc1f6819b1c16) (w 0x33c4338027000a 0x241c03f81d5018e 0x2146c2402783e2 0xee02e8c168063)))) (q (q (q (w 0x1c01380570062 0x1451a861b00de 0x33c15881330056 0x1fc0ea8037018e) (w 0x3c0f889070516 0x1e0078e67006a 0x399a013c00f03e1 0x9e0078027006e)) (q (w 0x197c24d878f0ca5 0x944c2816504ba 0x4045068245036a 0x399c013813302be) (w 0x3c0f88007120e 0xac4719402b83aa 0xa42218025182e 0x2fe401384b703aa))) (q (q (w 0x18cc36d828b0af2 0x7c4733802b0ae6 0x399a012c00f000e 0x3892013c00f14da) (w 0x1b6c2bc8bf90aaa 0x399c01585730c66 0xd6007800703e2 0x305c2b9850900b9)) (q (w 0x940138005006a 0x3c73381330056 0x1a542eb88a6808b 0x305c0228cc50d5a) (w 0x9401384db006a 0x91c2bc8bf90762 0x399c01585730c66 0x1e007800703e2))))))))) (q (q (q (q (q (q (q (q (w 0x1672012ca67120d 0x30b2013c4fd0312 0x241c003802714ce 0x18ac52e4027801e) (w 0xac459b8d85182e 0x18cc06380cf010a 0x1c616807303aa 0x7c47338041120e)) (q (w 0x254a015c337001e 0xac4259867d085a 0xd606380cf010a 0x36141568a15182d) (w 0xa8449b4045801e 0x200442a87990aa2 0x1b2023c2bd0fca 0x1140428bf50d3e))) (q (q (w 0x7c44838073008e 0xd4232845b001e 0xbac01586db0982 0x30b40398d4103aa) (w 0x399c0208907000e 0x33a015c00f03e2 0x2b94472800b1a8e 0xac02b813506f2)) (q (w 0x16ec14585b903aa 0x399c211804100e6 0x6340138d8703e2 0x3c4838007185a) (w 0x108c14587cc8057 0x16ec015812f01f6 0x7c44838e67004e 0x3fc0db4027801e)))) (q (q (q (w 0xae03982bf037e 0x16ec21180410fb1 0x6f41918298808b 0x3ec27e8d0f008a) (w 0x1c0ea847f185a 0x3c0f889071cce 0x3c483802706e6 0x135c1564027800e)) (q (w 0x26340da40458966 0x16e6598956808f 0x1be4ab83f51945 0x126424e8d7b0a11) (w 0xafc6164077884a 0x6d42de89170202 0x241c00381d500ee 0x3c733813503e2))) (q (q (w 0x2c345438c2680f3 0x1094269893917f2 0x17403c80ef0a12 0x9c6a084b70782) (w 0x116c0038449085a 0x15040078e67026a 0x1741e08cf880f3 0x1e42a6857917f2)) (q (w 0x2e846a08e67026a 0x1c224800f004e 0x162402e407988b6 0x399c2bc854517f2) (w 0x3c22d80070892 0x17426d81548157 0xf042c440b58a9a 0x2d40978547123a))))) (q (q (q (q (w 0x9c5d08d411cce 0x1b0205ac00f00ae 0x126c0da84d30cca 0x1b4408082be81eb) (w 0x51c48641298c66 0x21e415f802b00c6 0x176c09484d30932 0x241c0398e6703aa)) (q (w 0x151c616891d03e2 0x2d45fc80f5025e 0x1e402b83c10156 0x11246a080271742) (w 0x241c0f8845b000e 0x142207ac00f1cce 0x109403bc07701de 0x153402e893909a6))) (q (q (w 0x75405a8bf901ea 0x1c22489071cce 0x15c1e080ab08b6 0x35040138ba100f2) (w 0x389401d4079801e 0x15e45fc85550db6 0x154c03b800f1cce 0x7c4319890703aa)) (q (w 0x3c733828b0ae6 0xfec158890c8077 0x6ec1b183b9170e 0x4bc0a58057032e) (w 0x75401d8151026a 0x2fe403c8907004e 0xa2c24e83b10af2 0xfba01dc00f1cce)))) (q (q (q (w 0x3c01d8e6714b6 0x19c5ab403b80f2 0x6ec077854c80cf 0x1f3405d81b50932) (w 0x3ec09781d50d72 0x1f9425b8e2c80ef 0x3bc2a9800f0076 0xa2c1d8849d0376)) (q (w 0x75409780fb00ee 0x3c0f889071cce 0x9c7018ba080ef 0x18cc42d800f0aaa) (w 0x1e600781f10076 0x42c09a832100ad 0x9c4b785090a9a 0x295c055c00f0fca))) (q (q (w 0x11240da84910936 0x1dc01d8e6708b6 0x1de03c800f000e 0x25bc05acbf503a5) (w 0x3c01d87e5004e 0x1dc03c85510216 0x241c1819680ef 0x3c013890703aa)) (q (w 0x30b427a829c80f3 0x296c37783b900f2 0x9c4b780070892 0x15cc21284210fca) (w 0x3c4838e670202 0x15a470b899680f3 0x17345fc810b09d2 0xcec2de8b950b22)))))) (q (q (q (q (q (w 0x2ee0078ba10b4a 0x136c2a681350ddd 0x1f946a08e67172a 0xee42d580f5801e) (w 0x25bc5d081d5032e 0x3c48387e5004e 0x21544008d410176 0x3c3f2802712de)) (q (w 0x143421280791232 0x241c73381010ae6 0xee44d34079801e 0x13cc48c819713ee) (w 0x40426980790322 0x1dc21084250ae6 0x399c4838ba10076 0x12dc013800f03aa))) (q (q (w 0x30b466c8bae8077 0x19344fc864f08fa 0x31f41ab858b0cb2 0x177c01e800703aa) (w 0x305c0138ba1120e 0x1de0078bf90d5a 0x1dc36d8a4f0e75 0x162c32c85df0076)) (q (w 0x3c0138ba117f2 0x1a141668c4c80ef 0x1b4c45f86130db6 0x177c01d80770aaa) (w 0x162c32c86ad03e2 0x9c5d08c1717f2 0x1c242854077801e 0x2ee0978a2880f3)))) (q (q (q (w 0x12943318e250db5 0x15541458bf908fa 0x3c0f88073182e 0x31c5c3802a8253) (w 0x11242308143819e 0x754094814f8aa2 0x1cc01381910076 0x1c01e80bb185a)) (q (w 0x3c0f88077120e 0x31c15880308253 0xc60398147019e 0x3c5d084db17c1) (w 0x54c0a889c482a7 0x5a45c380c70082 0x4d402b80310376 0x305c61680730252))) (q (q (w 0xec00381d503e2 0x9c0c8800f120e 0xf601e80770176 0x4d41ab8ca300ad) (w 0x1d8461786e70216 0x107c0208a430fb2 0x1c0c88383136e 0x399c2bc81f1120e)) (q (w 0x23b203bc00f03aa 0x328c1ab851f171e 0x30bc085813500ae 0x140a094c579000e) (w 0x3ec48c8b9f0f9a 0x241c0038129025e 0x3c733857903e2 0x6d40778da48253))))) (q (q (q (q (w 0x4bc07d89190a9a 0x3c0948d4082a7 0x32a094c027007a 0x65c15f81b7170e) (w 0xc402b415580e6 0x5540a781d5026a 0x370405d8c2d00e6 0x9c00380770252)) (q (w 0x305c6a081f1120e 0x75401d8e670af2 0x50a01ec03d001e 0xa34329407780e6) (w 0x3bc0dc8329001a 0x1ae42a68161007e 0x4a607d812f03aa 0x2fd436980b91c5d))) (q (q (w 0xf141e087e51002 0x2c3415885e70512 0x28c0658993075e 0x15542bc8bf90d5a) (w 0x127c24981910252 0x7540da8d4100fe 0xec0138007001e 0x169448c8009027e)) (q (w 0x4a62bb87cc8173 0x15a0a1c6590b15 0x11c440e414f92ae 0x10b403a8143094a) (w 0x3bc5d08bf90aa6 0x54c0dd857902d2 0x4a40da80b900fe 0xec013800f03aa)))) (q (q (q (w 0x3ec01e8919025e 0x3c483800f03e2 0x2a64304814e8173 0x4a65868bf881df) (w 0x16945d0817d01de 0x9c0c88d410782 0x19f2077c00f007a 0x2a64309814f857a)) (q (w 0x2fe436886db12ea 0x35041e080ef161a 0x9c0c88a450b4a 0x74a077c00f007a) (w 0x163c04c84db1492 0x20043f28bf91c72 0x19520a9c00f10aa 0x152423886590c0a))) (q (q (w 0x9a426d85910cee 0x182402b870b0b1e 0x1b6c6e48a990c26 0x1f944b781530da2) (w 0x16940c88a4501de 0x3c0138ba11a82 0x40405540ef807a 0x75407a83b90386)) (q (w 0x2e461680731742 0x3bc0f88907000e 0x3c3f2802712de 0x3d61c28d148157) (w 0x9c5d085ab0155 0x40428440ab801e 0xee408581c30a9a 0x1be0ea895700de))))))) (q (q (q (q (q (q (w 0x142403b81470a99 0x1bc0b482bf0202 0x75407a80570156 0x1cc6a0803b004e) (w 0x241c00380b9185a 0xf400780ef03e2 0x80400c802280ef 0x2374651817d02fe)) (q (w 0x2ac175836300de 0x350409f853100ae 0x2e461680730096 0x3bc0f88907000e) (w 0x8e00780271742 0x5840cb832902a9 0x4d42a685090202 0x241c01d802703aa))) (q (q (w 0x1c05c8c2d03e2 0x2fe2025c0ef001e 0x12c00780770046 0x6ec02f80668047) (w 0x30b4039803d03aa 0x7c448380070172 0x12e01180ef001e 0x31c032806316ad)) (q (w 0xf401d81d5028e 0x1c05c8c2d00e6 0x241c025802303e2 0x9740b24023801e) (w 0x32a033c03f019e 0x2c0db829b1cde 0x154421e81b500ce 0xf401d81d50046)))) (q (q (q (w 0x1c05c8c2d00e6 0x40407f80ef03e2 0x8e00789070096 0x2c0da829704b5) (w 0x31c065803f0082 0x4040118bf1170e 0x1cc077804b01fe 0x75448381f1185a)) (q (w 0xec0138007001e 0x2e1c3d740238172 0x241c0ea8bf10386 0x12f4409404b83e2) (w 0x13843f28a870982 0x2c342c785e70782 0x6e42168169075e 0x7540a881570aa6))) (q (q (w 0x2fe448386ad0b4a 0x112037c00f0af2 0x25bc6318e390032 0xf0421687e51002) (w 0xebc58685530bce 0x2145c381b90296 0x6441a7806f018e 0xec0ea804b0b4a)) (q (w 0x9c5d08d410ae6 0x30b4039857917f2 0x7c448380070172 0x2c32022c00f0046) (w 0xac564404b8b4a 0x7c448381d50096 0x18c5c38b570057 0x9c01e803b00ca))))) (q (q (q (q (w 0x2fe42b98577036a 0x1c05c8c2d0af2 0x1141dc800f0046 0x1cc02f84a480c7) (w 0xaa02fc1f1120e 0x1740a1805f035a 0x18c063815102ae 0x2fe403980450772)) (q (w 0x7c45d08c2d036a 0x15cc2bb8579120e 0x3c0ea80b90046 0xf401d8027000e) (w 0x36d2011c00f1cce 0x30b40208c7f00ca 0x25944c883090846 0x7540c784fb063a))) (q (q (w 0x7c44838e67000e 0x6fa013c023001e 0x7540c580730322 0x3ec09b402b8046) (w 0x1c61688d9030e 0x3c4838e670046 0x27c62186da8077 0x1f0c31982b117f2)) (q (w 0x31c05f80c5096e 0x19a01ec1f103aa 0x19ac60b86330062 0xf4032865316ae) (w 0x15c03981d50516 0xfc0c888ef07da 0xac1ef83dd0016 0x241c0f88e67004e)))) (q (q (q (w 0x8c01d8277001e 0x305c06f80ce8063 0x1b45ab849b010a 0x754018847d0ca6) (w 0xfb402b827700e6 0xf74005803f0316 0x9c01d802b07be 0x7c47338023120e)) (q (w 0x136c4ca4031801e 0xac1d68030807b 0x241c01d81f1004e 0x23ba015c023001e) (w 0x399c01581010322 0x241c01d8023004e 0xf740dc4027801e 0xc2c1db402b81fe))) (q (q (w 0x62c138803187da 0x1f41ef870f185a 0x8c00381d5043e 0x3c0f889071cce) (w 0xac018403b804e 0x2e82018c1d50046 0x2fe403488b10286 0x9c2bb85790516)) (q (w 0x241c0118e670316 0x19643794045801e 0x2fe202fc6ad1162 0x2c013805f1316) (w 0x1094362800f0076 0x404477405f804e 0x241c73386410d8a 0x24942d2812880c7)))))) (q (q (q (q (q (w 0x399c01f81d511de 0x16ac5d0406583e2 0x3c0138025161a 0xe4c31d86e4804b) (w 0x4240da802517f2 0x17c03180650202 0x9c01883b9008a 0x62c015800b0012)) (q (w 0x8c0078e67120e 0x8c13b803b03aa 0x338c12e8638804b 0xac0dd800d007e) (w 0x30b40c3812f01f6 0x8c00381d5004a 0x3c0f889071cce 0xbec07e40258076))) (q (q (w 0x1f3401f81b5001a 0x1f640c3812f01f6 0x1cc03f8c2d0516 0x241c0f8803b004a) (w 0x1c00781d51cce 0xc8c0dc40078046 0x3e15e888c801b 0x34ea011c3911b21)) (q (w 0xf0c02783c7073a 0x173c0b7870b12ae 0x11da012c2eb1bd6 0x1072013c1d70ea6) (w 0x240c39c83c90352 0xc645b1402b86ee 0x155c29d402b8056 0x264382403189be)))) (q (q (q (w 0x17544d186d88077 0x17e0bb81cc808b 0x18e6c8832d13c5 0x1782032c24f1609) (w 0x257a033c11b0a6a 0x366c429406d8bae 0x36c43f406f92de 0x131c3b240779016)) (q (w 0xd1c17086928157 0x221205cc2311ac6 0x7740e840bf9672 0x32e722853c818b) (w 0x14ea067c2c310b1 0x2bfc36940df8d22 0x3d627b8b1a81df 0x1faa07ec8bb1bf9))) (q (q (w 0x4263f487f115de 0x12f4531875909f1 0x17442ea8a5f0b5e 0x28142918d2a8253) (w 0x4d603e8d491ada 0x252a065c0c50195 0x105404981cf00aa 0x48452f84bd1522)) (q (w 0x10d416185d10baa 0x50e1c58710826f 0x2fe43980df017d 0x1b7206fc1231bf5) (w 0x30ac260843514be 0x51e2ae8e571136 0x4da0a5c31517c6 0x52c0a388971116))))) (q (q (q (q (w 0x20fc09b4147862a 0x29643f188430ffa 0x48c3fc81368297 0x4da0a8c123105e) (w 0x5440654153862a 0x1e34292846a8197 0xab411381e1111a 0x145c4cb415199d2)) (q (w 0x80c10082ae82ab 0x56647d81aa82af 0x4a20adc12301cd 0x36c44d415d8aba) (w 0x57e062855d1042 0x2ca0bfc82f0251 0xacc44c418780ce 0x176424687668313))) (q (q (w 0x6466c788928317 0x25e20cbc17b09b9 0x210c426882519fe 0xf4412841999526) (w 0x2362aa808c8337 0x280c0d1c5650a15 0xadc2d589b91d0a 0x21345498cff111a)) (q (w 0x1df4469896f1086 0x2f0a0d2c09d02ae 0x4842468767044a 0x138c0b588f50b26) (w 0x1c67a8d4117f2 0x2740ab85f3034a 0x1abc5788236834b 0x1dbc28587250c46)))) (q (q (q (w 0xadc00c848d0a96 0x11dc00d8cc28033 0xe8c68e874508d2 0xadc1598019055e) (w 0x2f7c208817902ea 0x221467f87bb0efa 0x21ec5d0884110a6 0x17cc04e8157034a)) (q (w 0x235442f40198cda 0x26e402e883e834b 0x645ef8d510216 0x163c54f8c1e8033) (w 0x7942d589ad10aa 0x55c090800719ea 0x2fe40be809d11ea 0x640038cf51a82))) (q (q (w 0x69e3a38b6c8033 0xf0454a8cff16c2 0x21044298885151a 0x64405887b1742) (w 0x6a61468e0a8033 0x42c091805d14b1 0xdc075813c835b 0x264a075c16702c2)) (q (w 0x2a3209ec84d0b2e 0x130433941898312 0x6de42688490363 0x1df20dcc4c1016d) (w 0x19d43be41bb92de 0x2b433e41bd8032 0x5c2e940ad8982 0x1ff4260877d17c6)))))))) (q (q (q (q (q (w 0x221200bcd511086 0x6f400b84e70ce6 0x179c33c40178032 0x5c0dd41bd8bca) (w 0x6fe07f82be802f 0x14f20ebc1e5002d 0x13bc0e480930d1a 0x15742d485cd0b4e)) (q (w 0x1c67a816b0982 0x216c42988551002 0x5c0eb885f0032 0x12e42d985d2802f) (w 0x5ae44a88aa8033 0x75e00c83690e12 0x22aa0f0c3691169 0x78456941e9846a))) (q (q (w 0x7861e0811108d2 0x2db43308747075d 0x1eec15b82b316c2 0x213467f8781111a) (w 0x7fe33688430ffa 0x1acc1738c9916c9 0xacc56981e11222 0x2f7c04e8473056e)) (q (w 0x1df40b4817902ea 0x78619b88931042 0x1bca109c2a30751 0x1ab45b08b0d0d1e) (w 0x104415b82b30782 0x2a3210ac09d02ae 0x8540e783c10426 0x5c0ff81e10427)))) (q (q (q (w 0x11a439441ff8cda 0x23604685d4842b 0x66a10bc94f1099 0x4f41fe8569079e) (w 0x213435685970ffa 0x19b42f98825042e 0xbe469b413d83fe 0x2f7c1fe8b81067a)) (q (w 0x208441c82eb0782 0xb6c2c1419b9126 0x84c0cd421794ce 0x19b40ff813d0337) (w 0x227a0dbc1b7027b 0x2744498821001e 0x7fc0d8821283ff 0x3a09ec1b7027a))) (q (q (w 0xdac0d341b1813a 0xa0c2e884bd111a 0x210c3c085f31996 0x20fc336884d0ffa) (w 0x4f400b840514b2 0x210c3c0800e836f 0x6dc109c8490ffa 0x2184039899e836f)) (q (w 0xaec23f894d0f3a 0x8fc1ff8cc10562 0x18ac53d88b91c32 0x2bcc5348989036a) (w 0x224420285dd136a 0x17dc4e8421d8782 0xacc0c881570506 0x1df42398121056e))))) (q (q (q (q (w 0x6462ae809d018a 0x19b40db85f3043a 0x4f400b840514b2 0x8d600c80b2843b) (w 0x3140e680990e0a 0x224c410823783a2 0x9142ae80c4848b 0x101452c821d02b6)) (q (w 0x8760db813d002e 0x29642ae8be30321 0x13ec5cc83168323 0x17cc0ff81910bba) (w 0x8740db813d002e 0x30444a48776827b 0x8401c8351172e 0x204a0c8c5dd00ba))) (q (q (w 0x17442e985650d5a 0x5a42d08cff0b4a 0x5c42f88550efa 0x1a520dbc13d0cda) (w 0x89421d86af09be 0x1c143b3874d0a16 0x1eec67f8cc30036 0x20045fa877d17be)) (q (w 0x13f4401421d90aa 0x6dc238821c848b 0x4f442f883b0be6 0x5d42d7868c836f) (w 0x1eec2e8812902f2 0x21544008bf50efa 0x6dc2028a590aba 0x217c41d80170b0e)))) (w 0x1b7827a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,1761313),(5,98967590600843),(6,54710497992602620552970380),(7,34155844045680685720264718),(9,14362787926),(11,9150625511933514039327),(12,630816),(14,986393881107906624),(15,9150395788766475239538),(16,127008022519922),(17,9187564043225643098265),(18,2454456318476210212643944649711645),(19,27203635184217025241235462),(21,163352153338187453136410934093309165191192),(23,8486475169634681413782),(24,63227757764630),(25,2951695242169505947655),(26,4381515518199529576604588309356624),(28,1017933926738837618),(29,15089702383366206349327),(30,14160715850),(33,136904701288562),(34,8892123343588780605472),(35,968390482211733654),(36,2332719758501327248662525311598598),(37,121504155983932),(43,12214255649),(44,4132543599405718667321),(45,8043483040905179914295),(46,127008022642802),(47,409845160357314579),(49,1121528813870317749),(50,3825549353),(51,123615948967898103742193687),(52,8080597252170094690443),(53,9150666050926558060576),(54,128108339191878),(55,539799892430474062016878739487),(56,66527366406166),(58,127003996086386),(59,569518308734706944346763288598),(60,247613398103517349159771635746),(61,986403777450475534),(64,1040449725651321031),(65,132506319429812),(67,131956093378672),(68,136123747942612255256235573757687325990918),(69,508963386432938001),(70,968317902497505297),(71,986406528108871734),(79,1117019713261944946),(80,6912925713),(85,1598832848935682120),(86,297139765346323930653735010336),(87,20106926480517916505073437250716794914),(88,837769590611574838),(89,1837523629521952844),(90,864726314907811862),(91,6107562016),(92,463918595945455638),(93,1035946122064060530),(95,5030577388247358108008081149845526),(96,9187564034427402395801),(97,1085495068377956569),(98,396364598112149526),(100,819690869530820639),(101,569507428439282448180212662303),(103,8486367013419199496214),(109,282281462117727544507394940950),(110,1116978477213294620),(111,4243142982560062423071),(112,126456119214201),(113,50032141623327),(115,66195551632414175236710423),(116,15053047625036465766440),(117,4381530376503201160564180564213905),(119,20106926473090275826715866172917948450),(120,131955757875312),(121,972895731106128019),(122,1121520566727778418),(123,8080619704189144260622),(124,7583563805),(126,2028471238975537200638735772024857),(129,1121523864993980569),(130,698121168188039223),(131,279799839272511188897093713954),(132,8486484176280622923806),(134,6715024700085329190937),(139,8892303533760411074717),(148,34458075613204024203460640),(149,212942008510136900825406062598),(154,616566985867926131068355354738),(155,284757342565237719268203954207),(158,74961924076662450043486239),(160,4243016879570331901977),(161,75263602079690012673384598),(163,5030631862445601599939036141846559),(164,33853944681719847442513954),(165,74961296860303316042072096),(166,1121530462801936498),(167,62129386946625),(168,594269252609436706036898848782),(169,569487178489068534573624983583),(170,2373289539141448770144299003297798),(171,286734),(172,1117024663346004022),(173,66195551632414177451302935),(174,36574212351400784911974432),(175,614087776926439478130655879190),(177,4381495708741934918596408827347078),(181,1837523628649087001),(182,508954588796346382),(184,50032141393949),(185,62678270173213),(191,450644632006547734863142109216),(193,143611321533501596293037899782),(194,222846737750257574251306500102),(195,247614909666656279058337488919),(196,282280554500904046405469159456),(197,4206303523861793161222),(200,1040451924875731058),(201,119309226369078),(202,102265051635847),(203,16617195862012035563948715911994892294),(204,5030498150409710787715695613566999),(205,614073269853596657826964701215),(207,75263159357832243644145800),(208,8338797613912878366780),(209,15053088154683460649032),(210,74960484906313300322803726),(211,30226576909058350132895778),(212,4462669910881929874801519177597066),(213,131953609867318),(214,8523233494260357783575),(215,61964384938171274156474513),(216,4169414556357505581087),(218,14228750536),(219,74962293187187616357023775),(220,7584047136),(221,8043645209524696252447),(222,7584129072),(223,66497598507309101627875467),(235,247607655004771797482921525273),(236,72845455256526777952116872),(238,396364598112075791),(239,1044962119358152818),(240,5030579854755605245595994405732383),(243,10470228001),(244,67792656214168237706712326983376781318),(246,5905784849),(247,30226503090551359136800790),(248,12886081569),(254,4462635250374772020399927075176592),(255,9150665990445566525471),(260,98967590600871),(261,213857293451279),(262,98416089710726),(263,124804368777350),(264,14905419600110310195234),(265,8855274860649296166943),(266,1346594981489491974),(267,8117553798961519894682),(272,1117010360835227670),(273,128100688592944),(274,23757373539),(277,91812912316438),(278,544992183451983894),(282,1837523629521952800),(283,30226355489565626689904662),(286,15503081502),(288,100066833784966),(289,1837530777085706321),(290,66196621674217726175920192),(297,534848433988481306033139097735),(306,837701418608705558),(311,1342104577746755594),(322,109407313256530),(325,119311441690777),(327,1085497817962438868),(328,130304208887976),(332,544751652587908354480348020884),(335,968386083359498375),(353,56630755123222),(355,2271877482961575959455378239143952),(363,9150449799522517778464),(364,8855301943825617993862),(366,594274090083949449225671131272),(367,136903694680169),(369,13623754766),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(382,508957339790303264),(383,1080982120619196528),(384,4169324484365897695262),(385,103907808657450),(386,9187577551825501216838),(389,819754100241612915),(390,837768498751094899),(394,15435751459),(395,1117019715409690738),(398,990912328974418034),(400,6862706739615751159830),(413,9187564043225978830963),(422,1121528813870317682),(438,35736879628313),(440,1116976274834137118),(444,55315034689386229911437448),(445,9187564043223428407410),(447,136903762043084),(458,105565599793213),(459,4243016879569862082582),(462,14351814606019314769930),(464,274752016084066318),(471,66528171884636),(477,247607655078608317771707318303),(486,1012671525831125986356962279456),(491,131956563484842),(505,990912328303599773),(514,1085494518487900274),(520,2398342468350683340814),(521,9187564043225844596850),(522,2332724718724998253256490438705158),(523,3763581666092763922438),(529,121510733349021),(531,9187559539076192723097),(533,136903761952921),(541,12027736550504451858438),(544,1044936274593112094),(556,1121528814205984944),(558,1080925489058996256),(559,9187464955233519591538),(561,1000362545920833692255079727143),(564,1823976541990764550),(566,136355549880457),(567,1116940541712662558),(569,2398342468350683373582),(571,1486237360156401674),(580,75264487744112722489966707),(581,4464634540572782419991),(582,1841990940500246534),(586,247615514166346961439781281815),(587,123615874942204640172818442),(595,2454419177556018612385790269071386),(597,8855274910680699109390),(598,164713947582120949846141235124074658938912),(607,4464621020979015458849),(610,8338914727845095194738),(611,1824012830304206920),(615,132504910045329),(618,10133700639),(620,14295900304),(626,127006882013353),(627,131956025802833),(629,12470404365078758055954),(630,102264782405665),(631,247615514129584102970457473038),(635,120410819158130),(636,1747451636638908488),(637,120410953375858),(640,66196584731170742476103795),(641,69521278381151396816289907),(642,292766415130451997),(643,5030488226640663987570376501166134),(645,1837523629186318408),(652,517967839459205205),(655,9187460449436949430387),(660,1769969634775760968),(661,1751918947952836614),(667,3210107308278544547854),(679,986406526230118514),(701,98967590625448),(703,544998782736457753),(704,9187564043226314358899),(705,986399382491603098),(710,16949401416715341221958710562371256330),(715,9150449853955188408377),(726,164715941728427531416470480890161688543266),(728,1837523629790265373),(730,409863304178303007),(735,19647221536770239666315286),(743,265729972281516046),(748,23757471843),(750,15504007282),(751,15436898419),(757,8080642278820318175346),(759,9150666030035836862494),(762,1085466478256726161),(763,14351832620417824284678),(764,69823546729544850863652978),(766,4243161012352003268634),(785,13282160193960348811304),(786,136904768463029),(787,108807751488354105707266086),(793,132505379938449),(798,544999333498912809),(799,1080992019110232232),(801,614090803779522634214134055026),(804,11326751249810657181730),(805,297140067799297413374777327688),(808,9187564034978970435768),(814,1342132616232787978),(816,33853944681719847509622818),(819,112713499254954),(823,9187564043223227007144),(826,8855419042361449373723),(838,247614305093047990154204168202),(846,1121528811319795827),(852,124258908258418),(861,136905641074802),(863,1117019715275235442),(865,1121523864255864985),(870,1085495068377948360),(872,9187564043225978699891),(877,131954281152545),(878,284757342196298330348913442847),(879,75264155639667351533183090),(892,30226466282645351352041542),(895,14942272545964605792262),(896,14315123789751604543522),(897,2312442300355490579888528234397714),(898,15089702383366206349318),(899,31133529438102815655477258),(900,15089887040847405711394),(902,75264524642091273853288628),(906,127008157302898),(908,66528171851864),(910,299613227610234533879222730786),(911,62126769389606),(912,3187043),(913,120960977133715),(915,3186987),(917,9150666050928705323038),(918,3186995),(920,34456525915544701768908806),(921,3350835),(922,4132561611054912176172),(925,9150670557827942711496),(926,1121528812863619241),(927,2454458798287142515702087429718050),(928,2028471242300489109506482273075206),(929,3219787),(931,222657816272968),(932,224307083714632),(935,36271648796553706417479720),(936,3318099),(940,3187027),(941,80273610948638),(944,128108541304966),(945,66528171483165),(952,9186892928805704785952),(953,123314234080380806385729546),(954,1080944184179867760),(957,1116972981198831736),(958,2147737626),(959,72846303865313059717578866),(960,12482723855),(963,284757342565251230067086057478),(967,7564079388915934544008),(973,9187451376808766169120),(986,1823976542863245327),(989,5167644686),(997,1121522765482598514),(999,9187446934790850691186),(1001,8892371095453014081650),(1007,2398324453952643661847),(1011,247605841542286926641138581510),(1015,62128581238809),(1018,127006881923186),(1021,819735405792378934),(1023,837749804301860922),(1025,864771402066083904),(1026,63228025987101),(1031,50029926801419),(1032,15436406921),(1033,35062981289907302915776584),(1035,616528899539132577154924429334),(1039,132505983885488),(1041,20106926475565551479324354600239570978),(1044,1085497266796888209),(1045,1121514518004048022),(1048,1121531011081502901),(1051,986372988373540878),(1054,117659959230487),(1055,1117010367815032890),(1058,36574212369422328770519078),(1061,15089887047994768236578),(1064,120410751983816),(1067,66526561099856),(1070,1747451637243011144),(1073,1035948325248606362),(1074,8154447287109207810198),(1075,131954281717937),(1076,62129655382081),(1078,126454038577185),(1079,8080367507011749019670),(1080,517970588104056854),(1082,222846737750271085600548470799),(1083,1040455772025569419),(1084,14027432106),(1086,75264524574524632911257745),(1089,1044962122311057585),(1092,1035926881885814886),(1094,30225543783286787568558094),(1095,1062976520485290098),(1096,10402136095),(1104,2028439052533371979029079073603590),(1105,297135835857889432578000748568),(1106,7583907910),(1108,55616380669045303061651592),(1109,224307083673632),(1110,56631426072631),(1111,8043618171432110120982),(1112,129756130787467),(1113,1010189298412454462578980282397),(1115,3689641567411534815249),(1116,127558852591730),(1118,85767275937822),(1119,544999334170386520),(1120,8486484160886587252763),(1122,517944196267687955),(1123,8338914727844826472562),(1124,56628540211242),(1125,8892199941622528671777),(1126,62126769504288),(1127,75263048690874751508447377),(1128,1040450275608043655),(1131,9187577559523090161840),(1132,842271545871089778),(1133,282280554095039643588122443794),(1134,544971292731129894),(1135,990912328974688403),(1137,66527701721141),(1142,1121523864993988761),(1144,6752269527285920596103),(1145,707150362641645626),(1146,50031738740758),(1147,1044962121572868231),(1148,15435874319),(1149,1117010367546597430),(1150,986399382491603083),(1152,247616118666294397380174561303),(1154,19109741743016439309604697009566171151),(1155,12886179873),(1157,131957033410763),(1158,7084342435913606955041),(1159,32989308665867),(1161,4868313150589752855071399657685104),(1162,120410617757789),(1165,105563586011200),(1166,8523341620242357043314),(1167,1035930179346415643),(1169,614091105273031192835504939157),(1172,8080619722331086118926),(1173,35737886261265),(1176,1116998273120780461),(1177,1035947773277192231),(1180,9187564043225643245683),(1181,544998782736703544),(1182,136347294523422),(1184,66528171671602),(1185,4243161013453393764378),(1186,1116976274834137143),(1187,2312442299146564760276648040136722),(1188,15167873163),(1189,56630687907854),(1190,15167774859),(1191,544971292731113504),(1192,864791192133902366),(1194,9187564043225575891120),(1195,517946946456313882),(1198,108807788399861599707005000),(1200,1085494517749325969),(1201,1116998272919207993),(1202,986406529451376754),(1203,2332724720236450657644666895458330),(1204,2434168959531839468935591106019362),(1205,2434168957717639118808148944896032),(1208,819752443322826783),(1209,117270269065095413030780960),(1210,16106790942),(1211,120410617364619),(1213,1121523865061326963),(1214,1121523863517569138),(1215,132507057684680),(1216,119311374540934),(1217,986407080079573106),(1219,102265050841121),(1220,1017933926604423282),(1222,118211594494102),(1224,120410617782426),(1225,66528171720760),(1227,247615514018863101733507317766),(1229,35737886261277),(1232,1121528813870252208),(1234,124259109585010),(1239,7584186472),(1240,391843406298734618),(1241,396364600662482975),(1244,6107627552),(1245,126455716831366),(1246,5905842205),(1247,47833453879321),(1250,1035946675981140168),(1252,118761685926023),(1253,1044962112511991822),(1254,1121530462130856089),(1257,7584186433),(1259,1121523315976634537),(1260,1121523315976364201),(1261,1121520564311597170),(1262,7584055384),(1263,1044962121505898610),(1264,1044962122311319752),(1265,1121530463808970968),(1268,1121511768218574962),(1270,120960977617101),(1272,9187514494833447813320),(1273,1121530461929537689),(1274,120410617634955),(1276,129757540466892),(1279,62129319895114),(1280,1121528814205984976),(1281,15089887047995372142626),(1285,136349643120670),(1292,4243165518150721036314),(1293,131956563747018),(1294,1080990917853790322),(1298,9187523502575880781906),(1299,134705409056850),(1302,66526628208672),(1304,118761685434451),(1308,124802287943730),(1318,1121523315976626377),(1321,1085495067505336465),(1323,129757875880050),(1324,14362820694),(1325,972895730301067417),(1327,6241755206),(1330,120960977428619),(1331,120960977182859),(1332,132506319544525),(1335,1486237360424845382),(1337,118207567044679),(1339,131956563345578),(1340,8892371075658583056529),(1341,127008761258150),(1345,1040450275608019079),(1346,986406526431354994),(1347,5369282591),(1348,8117553798412569755763),(1349,62126769537080),(1350,35738087718944),(1351,75263602214811197378969750),(1352,56630755123282),(1353,6107537440),(1354,4464526432741584273439),(1358,116006262300722),(1360,120960977158219),(1361,5368971293),(1366,1044962122311057576),(1367,1121523315238314134),(1368,136901546647641),(1370,131951194357894),(1372,132506722082961),(1373,517961790601289747),(1374,1121528813870055600),(1377,5839167568),(1378,9187523510829668024489),(1382,1121528812863561843),(1384,1121523865061171353),(1385,35738087784480),(1386,990912325082046578),(1387,1121528813870399704),(1389,136903225057395),(1392,1121515066753458290),(1394,65288746528717261354746001),(1395,75263602025646816876478609),(1396,33853944681719847845167138),(1397,972895730300936330),(1398,15839084643),(1401,1017933924591100018),(1405,53199119357155448965939336),(1408,124258371453066),(1411,1121530463204868153),(1413,63228495716405),(1414,66528171753532),(1415,1012669107979486758199131250722),(1416,2029367051181713776667),(1417,391843406298734606),(1422,7583907854),(1424,136354006221005),(1426,1117020815256895700),(1430,98414009008210),(1432,990912324880171022),(1434,1121523315305160857),(1436,517963990832963606),(1437,8043600154838469697559),(1438,1121523865061171361),(1441,134704738500723),(1447,116009685147786),(1450,1116992773347090489),(1452,59379802398749),(1453,1017931725836279922),(1456,66524815990816),(1458,50581897388064),(1459,14315123796898967068706),(1461,292766414929133593),(1462,14905419607257672720418),(1465,29922832695026112912244742),(1467,120960977551507),(1468,5906112541),(1472,35738087735338),(1478,409845160357371918),(1479,1049465171511795922),(1480,30238717501465),(1487,1035946125889290374),(1488,119859653066785),(1489,3691274262),(1490,1017933926738862194),(1491,119852136398878),(1493,292764215570333721),(1494,1040455772025569414),(1496,131957301944492),(1499,837768498281513018),(1501,11031603344631304355874),(1502,517946396499173414),(1507,247615514129584102970457579538),(1511,8080637785666051260531),(1514,1121528813937164464),(1516,15168282794),(1517,869283249037123614),(1518,1179663),(1519,2147737622),(1521,7584022560),(1522,396364601467789343),(1524,1121528813870252205),(1525,6174269457),(1526,119856968712225),(1527,1080966175620202523),(1529,869298643206905886),(1530,12885426191),(1531,7859263322892843270280),(1532,136352327729185),(1533,1085473625149415454),(1535,1116998272918429726),(1536,98967590600734),(1537,57181517570103),(1538,864790096045736000),(1541,1040455773099180166),(1542,75264487744095128156168307),(1543,1035945574924869696),(1544,127558852329586),(1547,126456722931745),(1548,986407080079450226),(1555,14630494238),(1556,1121523313761656947),(1557,7584055328),(1558,864771402066083873),(1560,1085494518957547689),(1561,1085466478122246174),(1570,7785373756),(1574,129757540204716),(1577,85214298890254),(1579,12214255631),(1580,7584153648),(1581,131953609809974),(1585,2080587798),(1586,56628540162062),(1587,9150666051479267508390),(1594,124806650757288),(1595,134704335847539),(1596,1121528813869990061),(1597,1116992770998689846),(1603,9187564030578843320350),(1604,66526628208720),(1608,136903225057464),(1609,968374535332282392),(1610,131951059410974),(1613,1121523862913581171),(1616,9187577554575019221164),(1617,517946396499173398),(1621,981886983817388059),(1623,9187564043226314096808),(1627,963872585039691799),(1628,1035911480937472050),(1629,1017933926671949939),(1631,1117019163639873575),(1632,1116972981198831730),(1633,4966629407),(1634,990912328974811250),(1635,56630687907871),(1636,391843957598109727),(1637,66526292607008),(1639,62126769537056),(1640,132505849667754),(1641,391845606865551379),(1642,544971292999606304),(1645,1121523315305357481),(1646,3221536799),(1651,9150620994039631102016),(1652,131954281414705),(1655,594274090083926924079702065292),(1657,56630687957006),(1658,14362001441),(1661,1342104578015199270),(1663,8120770592),(1664,123617129618052973334986786),(1665,14563278880),(1666,16107044879),(1669,1040455773099180175),(1673,1121530463808970936),(1676,18136064266755552825303066),(1681,8892168412026620747834),(1683,1085494517279621265),(1684,134704335314994),(1686,30238717501447),(1688,1121528813869506649),(1689,1121523314298642585),(1690,62126769528864),(1692,7969961796231957798986),(1695,1121512317907263602),(1696,105565598990369),(1700,1121528812594897041),(1704,50031738748959),(1705,65288746582760457151651976),(1707,9150404801458388541468),(1709,124258371403944),(1710,950307905725718559),(1711,75264229273503114548084790),(1713,56631426211895),(1714,1035927976699158551),(1716,9187564043226381377712),(1717,990912329042026610),(1719,5839069206),(1720,112713499369645),(1721,105557411495958),(1722,1819486138248028170),(1723,74962256289195862197280801),(1726,83568722632727),(1727,132506319282349),(1729,1121530462130839705),(1730,56628540211214),(1732,105560699912230),(1736,1121528813870317752),(1737,8043744286519219970071),(1738,35737886392351),(1741,517964540790104090),(1744,71333006696401531641987104),(1745,8043618185727237677083),(1749,66196547657538609962229900),(1752,544997681681326112),(1753,1121520565586559090),(1755,1085470326144606353),(1757,824242854582894622),(1759,59927343505434),(1760,1121515066619011186),(1762,7932514332890752081946),(1764,131954280898624),(1766,75263491412736369298186390),(1767,9150566947541339070491),(1768,4243192539750297198647),(1769,15436669065),(1772,1121528813870252141),(1773,2312442300355490579888528234397719),(1777,131953878245434),(1783,968391028141899890),(1786,105563317084191),(1787,9150602992287317287026),(1788,981883686357368922),(1790,292766964819165209),(1794,869295894763380881),(1796,8043649714780571410522),(1802,1080966171056357408),(1804,1044962122311319761),(1805,30226576990133590665265222),(1807,124258371461259),(1808,544997684231733304),(1811,122105677195626758332022818),(1814,13355319327),(1824,963872585039945786),(1825,2312442301262406305528384630046738),(1826,126449676247070),(1828,12470525977662262501394),(1830,72845344589573134576918664),(1832,990912328907726963),(1836,544971293066715168),(1838,1035927975759634514),(1840,62129319895054),(1841,117269494265800675729621024),(1843,12886147105),(1844,132505111232621),(1845,7121289988699447361689),(1846,7969808679346279465096),(1851,56628808704011),(1853,56631425966121),(1854,1121528813870227632),(1855,8117553800061971415155),(1857,7932964726946336424000),(1861,116006597845042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91210ece2d14b5 0x299c741854d1506 0x87441380250f92 0x15b42d28a590f56) (w 0x2f8c2e982d70aaa 0x20ec42a8801002e 0x6dc42d8dc910be 0xb5c52c4025827a)) (q (w 0x372400b8191043b 0x916012813d036e 0x177412284c50439 0x5c0db8dc9004a) (w 0x8646264025827a 0x8fc53d8c670c86 0x6445808ab508f2 0x247209ec5dd15e6))) (q (q (w 0x17744c484f700ea 0x14ec2ac868c80eb 0x5d42cf84db0a7e 0x6de631816902f2) (w 0x6dc0b484bb1661 0x794012421d98c6 0x91e01b8bf6848b 0x1a5c28c82e70e7d)) (q (w 0x137c29d424b8d5a 0x32241bc88130216 0x277442a8a79180a 0x3222128c6ad0aba) (w 0xc412ac6ad1026 0x76412880570246 0x112c02086db09a2 0x7542d2842313ba)))) (q (q (q (w 0x15740f88e6710aa 0x952018c00719ea 0x94620c841b0b66 0x1a5473f84710a6d) (w 0x278408085d702c2 0x13440ec4101836a 0x4040208379180a 0x9440db810b038a)) (q (w 0x264c36983570c26 0x75453c8bf50d5a 0x7c473388551002 0xc47288cf50aba) (w 0x91441d885f120e 0x19b40128007002e 0x48c12881b68203 0x33d4336810100ae))) (q (q (w 0xc442a8801000e 0x91441d885f120e 0x30b2080c017004a 0x2a245bb859b048e) (w 0x874258810b08e2 0x215440081d517ea 0x1c67a81f11cce 0x299c080885b1b92)) (q (w 0x241c41d80170062 0xc6012824510be 0x287414782851171 0xc5c26d859514ae) (w 0x33d42ae85b90b76 0x3012080c85f000e 0x354c04f85f515f6 0x357448e409f94f2))))) (q (q (q (q (w 0x1f4c04f81b780ae 0x1c67a855d03aa 0x30b401b801d10be 0x241c0808ad514ce) (w 0x7c400b8031048a 0x6da00ec0251cce 0x299c56a801d027a 0x157448380170202)) (q (w 0x217c012800719ea 0x213200bc031048a 0x2cc455401d945a 0x232018c497004b) (w 0x179c4d7408d8986 0xa1c39a409f8bca 0x159445541018b5e 0x4f600c8cff0a16))) (q (q (w 0x5bc1df8d190a09 0x834107803882df 0x7162a78a58836f 0x8360e6816910dd) (w 0x83e100871f1031 0xee0e8803b0399 0xec08f81190919 0x8761d183468077)) (q (w 0x10440ab85f716cd 0x21ec3804245839e 0x28c2123c17d0bee 0x24c0e742558516) (w 0x51e0a38a5884b7 0x5e40ba8b6b0255 0x2f7c682877d048a 0x206419b80e10022)))) (q (q (q (w 0x51c03585311116 0x1594409406b802e 0x16ac05b89b919fe 0x2104122c6ad028f) (w 0x221212ec843109a 0xdbc0a4425f8b6a 0x2d8437987050752 0x6409e83c115a6)) (q (w 0x3544405887b0d5a 0x97c07080110cda 0x20b20a4c66d04ba 0x52412f8d5119aa) (w 0x52600b866d04ba 0x34c2cf82f11d15 0x21945ef877d02d2 0x38400181391602))) (q (q (w 0xf32001c5df066e 0xc41285970c7a 0x1ab409e8b610e66 0x1ff442688470296) (w 0x1bca001c0171086 0x404379414b95d2 0x641e08a8d0dea 0x7843368cff0d5a)) (q (w 0x29a433680030336 0xe00b85df0292 0x1b52080c5f70e01 0x22fc2b285691046) (w 0x212442386150d5a 0x52642187fd109a 0x66e2da8d351101 0x161c0ff8d3500d5)))))) (q (q (q (q (q (w 0xc00b81490336 0xdac1b7814a8007 0x2a3454a83fd0b66 0x12c2cf406b8782) (w 0x1a5434b84db073e 0x167a025c1690d5a 0x1bcc2d2839f1d16 0x5260b486ad075e)) (q (w 0xec0088ce7104d 0x5e40ba813d091a 0x217c41d88551002 0x296a0a5c0170006) (w 0x9344138601085a 0x1d243d582111a02 0x15a42b68a590e8e 0x1b5436985550aba))) (q (q (w 0x16cc2d783c90e3a 0x20041d786f311c6 0x66e356883b10aa 0x4f404982ef0919) (w 0x196432782690756 0x7340e780150336 0x215440085df0296 0xc42f88591076)) (q (w 0x114c4094003802e 0x36a0a5c5d30ba2 0x36a0cdc8390246 0x3820f0c94b0396) (w 0x7120ffc54f0272 0x73a0e2c10b0246 0x48c038424d8f02 0x976494889e80e3)))) (q (q (q (w 0x30ac2aa85a51ad5 0x2740d2425f97c6 0xff20d2c84d110a 0x1232131c8391a32) (w 0x9c6070813d0022 0x1ff4420817b02ee 0x21ec13842799086 0x5f40bc81751016)) (q (w 0x5c0d2877d04f2 0x8b436584ac84f3 0x26e405b81470032 0xd8c4a781990372) (w 0x335442087fd1086 0x368c66a88471b46 0x5c13c81a50efa 0x6e62d58dc4834b))) (q (q (w 0x2a42116c1ff1099 0x742d2859f09b6 0x29640b48847107e 0x16941e98e62803b) (w 0x4842d0852b030a 0x36c238805501a6 0x7860b4858703c2 0x6940b4822d0039)) (q (w 0x7612680170006 0x12d42428055004d 0x11fc3bd402799e6 0x153c4b2813903fe) (w 0x9a09cc1690bd6 0x57c21a81cb0242 0x5d42c3889b1042 0x1aa0ffc13914b2))))) (q (q (q (q (w 0x9f410885e91a6a 0x11a439782f31702 0xc540af81210002 0xff41b58a8d049e) (w 0x5e42c383370782 0x4e40ff8a5902ea 0x17a42f386f280d7 0xc00b806a8273)) (q (w 0x330a035c01d034a 0x10b4662815f88e2 0x26342a981950846 0x734085854f173e) (w 0x4e446d419589f6 0x93c08d831304fa 0xff40e683a70752 0x1ac0ca8a59151a))) (q (q (w 0x5c19b801d0782 0x21d200ec1a50006 0x1ae1a181d101b2 0x20943fe85c3033a) (w 0xc744c888630216 0x161c00b84fb0a9e 0x742cb8003034a 0x20fc106419582d2)) (q (w 0x6540ffca590246 0x73400e8825034a 0x33142dd87c6832b 0x1554145847916f2) (w 0x42c08989830f52 0x20940d28003032a 0x69441281ff003a 0x4bc3bd4195803a)))) (q (q (q (w 0x5a4542854f0266 0x5bc66a8d191aae 0x4be1e083fd011e 0x161c410819b1135) (w 0xff44b1812f14b2 0x5c00e81950782 0x14e20cdc003034a 0x125c26d8749089a)) (q (w 0x21bc2d281cb0b3e 0x1fe447d8a2d1996 0x5a40bc819b19aa 0x258c0978a590272) (w 0x740ca83c107fa 0x251a097c003034a 0xea40e6836b01aa 0x4bc1318d19074e))) (q (q (w 0x2a341fe824f0272 0xc00e81950782 0x9c401d88268007 0x20040bc8175027a) (w 0x217c3be883b10aa 0x794001c003002e 0x33d42b084be803b 0x2c94133403b800e)) (q (w 0xe0411c8ae50a4e 0xde460288f105a6 0x12dc6e4803703b2 0x72402b8cf319ce) (w 0x75416189b30216 0x15740f88e6710b2 0x1c6078cf510be 0xc00e8017120e))))))) (q (q (q (q (q (q (w 0x1364681897a8007 0x7f200bc629096e 0x30c2158b430666 0xee41ca86e71a26) (w 0x198c20083ff06ae 0x2fa44d08a010562 0x5e0018629002e 0x198c337837f00c5)) (q (w 0x765f48a0112c2 0x4542158a8d0f51 0x10041ab8bdf0dce 0x74158866314b2) (w 0x7631489a11402 0x5a414c80bd0381 0x14b40e688af0e1a 0x36444f1810b065a))) (q (q (w 0x18cc2b889390a9a 0x18e0018adb0da2 0x138c05ec3c11081 0xd5c35583fd0d2a) (w 0x175c6818d9113c6 0x12dc0318a591c32 0xc3148017003a 0x275c3328208802f)) (q (w 0x3044041871513f2 0x7631480430bba 0x223200bc003002e 0x3544424406382ae) (w 0x1002061c4e70982 0x2dc05e4115858a 0x30c3be8675199e 0x113c5374017802e)))) (q (q (q (w 0x45205ec7430a52 0xf44e240c386be 0x21c40e88a590952 0xf64dc8555016e) (w 0x11242868011132d 0x27142a88d390a06 0x29640908786822b 0x5dc01e810b022a)) (q (w 0x12f42aa8967159a 0x211c2d580b71372 0x286201ec8430ffa 0xf40be83c10b56) (w 0x348c343403d8006 0x192c3c58ae10cb2 0x12dc25c84bd0aaa 0x16ac05b89b917d6))) (q (q (w 0xf46a886c91086 0x154201ec003002e 0x40c2bc80110ec2 0x42c0eb87b10256) (w 0x2f7c159817902ea 0x202c19b85310efa 0x2b4c546824f10f6 0x17143cd41039082)) (q (w 0x29640a986dd0aaa 0x21ec40588410206 0x5c001887f0032 0x18d43e74103807a) (w 0x45634386890cc6 0xaec08a86330f21 0x21043e58a8d0562 0x484013877c8257))))) (q (q (q (q (w 0x296403b84350236 0x202c43f809d0256 0xf400180170206 0x5c6a88212802f) (w 0x202c43d81b0804f 0x5e00b80271102 0xfba013c17d0371 0x15d419d4017802e)) (q (w 0x11e41bf403d8da2 0xf42cf85a11272 0x40e0018c5300ef 0x32dc15883851579) (w 0x210c0818bdf00c6 0x64420941038006 0x40e00187810206 0x235c1bf8c770a99))) (q (q (w 0x40c109411b9cfa 0xd5c55e4103802e 0x2a34569812b8562 0x40c0a9c003025f) (w 0x65621184aa8323 0x6542558c53042d 0x16820cac09d0c5e 0x13040a7419b9436)) (q (w 0x6560018613032a 0x299c21184d5155d 0x21c3ba809d0956 0x70647b84c1034b) (w 0x69600188f70349 0xaf40a785e500c5 0x6540e081a5013a 0x53e00b81910006)))) (q (q (q (w 0x72c215891302a1 0xe1423c847f0216 0x3c45f78bcf046e 0x5a404388191116) (w 0x34d40018a590efa 0x53c0c88103002e 0x6d427b86de81e3 0x2ad411f87f514f6)) (q (w 0x11e423f8715069a 0x276457989db1ab6 0x63403441038bba 0xc078810280d3) (w 0x2b340da40f1802e 0x177c534886306fe 0x5463be8169029f 0x1aac36e85c51025))) (q (q (w 0x155c720855b139a 0x54452c81370aaa 0x210c3fe88470032 0x546001866d0b0e) (w 0x2b320c6c4f113e1 0x29a40da41918aea 0x177c0c8818d032b 0x5c0788003034b)) (q (w 0x7263b885d08383 0x4da012c8870049 0x2a844a541378166 0x960e480250b4a) (w 0x1eec0b48179092e 0x296418a809d0efa 0xc00b81510382 0x444044415181e2)))))) (q (q (q (q (q (w 0xadc159888b0f72 0x2f7c0ab8473057a 0xc213809d0efa 0x22607881510426) (w 0x4da0b6c16d03a1 0x5b409087051116 0x7063dd81d1039e 0xf0400c8139026d)) (q (w 0x70404c8093091a 0x225a04cc4351576 0xc5404c88870362 0x544109808914b2) (w 0x348c08a408981e2 0x212425b84c30f16 0x13ec4f4892901ee 0x29640f0877c8133))) (q (q (w 0x210c3fe88470132 0x13542a74099813a 0x9207bc09d18a6 0x5a409083150e0a) (w 0x29643be8bdf0f76 0xc04e809901ee 0x9600b808901e2 0x2a8c035c06b0399)) (q (w 0x46c25b83570216 0x25c44d08abd12aa 0x167a044c8250ffa 0x7742aa833b1272) (w 0x26c40918b1302d2 0x161c412808914b2 0x2e3a044c1530006 0x22ca04cc6e70ca2)))) (q (q (q (w 0x241424684150972 0x156c55d853f0126 0x48c58989b11a5a 0x211c41280cb086a) (w 0x8da049c8430ffa 0x3c609183c10272 0x484382825b0919 0x6411b80b31576)) (q (w 0x20cc41780cb086a 0x2964049831501e2 0xc04481a50127 0xffa044c025002e) (w 0x136c51240cb92d6 0x3de317843d0a92 0x2244128d351069 0x42c5414115804a))) (q (q (w 0x85c0b488f3039a 0x30ac3e385a501ee 0x385442480f90aaa 0x16fa07bc5d70b0e) (w 0x15240858605160e 0x11e448a41218a9a 0x4842aa837f0ba2 0x1a5c34d86ab09b6)) (q (w 0x3de07b85d705d6 0x412090c0890425 0x1f5c21182170782 0x4840b78a4d1a6a) (w 0x5c044811501ee 0x640c340f78006 0x1fe40d58c5b046e 0x2ca082c82f104a))))) (q (q (q (q (w 0x64065806b161e 0x1ff44248de301f2 0x3c2035c1231086 0x31403580df0402) (w 0x3dc52c81050246 0x161c00186c90be6 0x1ae0448025002e 0x112c1d38169042d)) (q (w 0x75c1ba856f05ce 0x169416087370ebe 0x16bc05e824f0f8a 0x3e417e8a8d0032) (w 0x2c441a8c5b0782 0x20bc41287f90356 0x2c629885870d92 0x32e28a80fd1145))) (q (q (w 0x32c225818d0911 0x642aa80c31856 0x210c3fe8e151092 0x32e05885310d92) (w 0xd7c1ac827d0201 0xf045698b8112ae 0x34b440c888b0776 0x2c40658d3505d6)) (q (w 0xc044806b0126 0xfba035c025002e 0x56c06d4089804a 0x20cc3fc808f14b2) (w 0x26e459d40938b0e 0x2f7a058c5550af2 0x6b45ef40cb8246 0x3c66d1877c81b7)))) (q (q (q (w 0x2cea06dc3eb01b6 0x1aac3718391004e 0x2c42a684db0d32 0x48c52c810b07d6) (w 0x2c606d82eb17be 0x2a0c0b180e50a3d 0x2abc1c88cdb0a9a 0x125452c87a90aaa)) (q (w 0x2f7c08581230226 0x2c442187fd1082 0x2f8c4ae40b181b6 0x1dbc28585650d5e) (w 0x2743be87bb0e0a 0x2214405887b19fe 0x48c08f8a59004e 0x2c406d85f317be))) (q (q (w 0x14ac42e8972804f 0x34b4407819900be 0x21344208cff1526 0x2c401388430ffa) (w 0xfac078402787d6 0x18a4529878880bf 0xfac25b8c5b0986 0x9e013805e8163)) (q (w 0x5e43ab84770b19 0x55c3be87bb0e0a 0x17e2c385f3013a 0x36e08f81190246) (w 0x294c15786130915 0x123425b8de300a6 0x210c09e86ad1142 0x1e043be8cff0ffa)))))))) (q (q (q (q (q (q (q (w 0x47c08c808d0f16 0x48c52c80db109a 0x13c4040408d804e 0xa2c040c54d0aa2) (w 0x6b40468bde81b7 0x34b402f408d97be 0x15446f18e2c80bf 0x1ea41c885791b22)) (q (w 0x4640898a5900be 0x234013810b0246 0x16ec2d0405f97be 0x1df42e781690f8a) (w 0x13f43fd847b18ae 0x64c54180810a9a 0x141a046c10b07d6 0x56447d8a2d0cda))) (q (q (w 0x9c2f9808d14b2 0xfac41c8cff104a 0x1542046cbdf00be 0x142a072c0b11c5a) (w 0x156c29a806714be 0x29642e985d50aae 0x1fe4417810b01ca 0xfac04680b10326)) (q (w 0x39c033cbdf00be 0x3141f5802700be 0x19c0478a5911f6 0x2361f5802700be) (w 0x17545ef87bb030d 0x296404680b118ae 0x20bc3fc8067011e 0x9e1f5802700be)))) (q (q (q (w 0x77a02fc6bb13e5 0x1c52033c62b1862 0x1b34728408d9642 0x2b44058c42b0afa) (w 0x3962bc8ad0818b 0x39e00e84050825 0xdc130890b0199 0x342c3068c670b06)) (q (w 0x122078ca7b1816 0x103a024c2ab044a 0x3de15882a10606 0x124112831b0d2d) (w 0x8a4382876701ee 0xd5c5d180df045e 0xc841a181c702ea 0x48c0ea85f305d6))) (q (q (w 0x1c67a83eb00ae 0x121c3a04049804e 0x2774217843717ca 0x1a6207ec0551366) (w 0x61437182ed0d56 0x20fc29984370722 0x15407e8a870aaa 0x76c2768321163a)) (q (w 0x1ff442487810982 0x15c09180491086 0x9c0038cf507d6 0x5dc2ab84ee8203) (w 0x1ff43c08de31672 0x12408083211086 0x33d41f580570246 0x118a080c027000e))))) (q (q (q (q (w 0x1c1413584690ece 0x255c48783a502ea 0x416117820105d6 0x4141cb81c70741) (w 0xd0c1ab80df01ee 0x1c67a812303aa 0x4161f5805705d6 0x37e47048e6b17d9)) (q (w 0x94a08ac1d502fa 0x146c2908dab00fa 0x14042cf81b50ffe 0x318c0b48a671ca2) (w 0x13b409181d50846 0x78c3c582d51a4e 0x33d402489870202 0xfac0138057000e))) (q (q (w 0x1554011883e80fb 0x1f459c88408047 0x33d41f580570246 0x40402484ed0046) (w 0xaba024c027000e 0x29ec11383470746 0x71c0cd8479036a 0x1c67a812302d2)) (q (w 0x33d42ee812318c6 0x9c03a8057000e 0x2c0203ec3eb0092 0x2a1c238842d10ee) (w 0x5f433a84e7163a 0x15c0918c63038e 0x9c0038cf507d6 0x1f603e80490bba)))) (q (q (q (w 0x652033c5dd00cd 0x27e203ac5dd00ea 0x32ac08a81170cca 0x18b43bf8c6303aa) (w 0x1d400e89df011a 0x15c09185dd00ce 0x9c0038cf507d6 0x2b4203ec07d0092)) (q (w 0x160c2aa883f0c5e 0x33d458e847101fa 0x210c1f58057000e 0x1f427689870ffa) (w 0x48c0e98169004e 0x1c67a83eb00ae 0x1f44248781004e 0x2f1c2ab80fc8203))) (q (q (w 0x48c0e98177163a 0x21043c08de3022b 0xfac02b88490202 0x1ff4421800719ea) (w 0x1a32080c02700fa 0x5ec0bb84b90a1a 0x129c42b81b51366 0x210400e884d099e)) (q (w 0x8c16a8d2700ea 0x15c0038cf50202 0x1ff4421804907d6 0x9c27681e30f16) (w 0x8c406f402380fa 0x1c67a8057020a 0xad43f3402787d6 0x144c27540498572)))))) (q (q (q (q (q (w 0x1ee203ac69b0d2e 0x330c58e842d1056 0x1eec382875708ee 0x72c08f811302ae) (w 0x97203ec1790216 0x2dcc1ae831b153a 0x36145de826b049e 0x1d4112823118ca)) (q (w 0x1c1403e87670eba 0x5e40ba81cb02ae 0x48c52c811f0b0e 0x1f63be82eb17be) (w 0x361415883d7081d 0x2cec134835703f6 0x2c445de87910396 0x19d4499808b068e))) (q (q (w 0x177c1f5817d1182 0x1f43be82eb0046 0xe8c02488c880fb 0x5a40e28bde8093) (w 0x184c072408b8efa 0x17641ae85ff1b9e 0xae43b38341048e 0x361438283a304d6)) (q (w 0x47c6c98b3b18ca 0x8c49988c10396 0x37e0be880b07d6 0x7441a380970091) (w 0x19d4499887b01be 0xfac0be81791182 0x81c0c540498046 0x22c024877c81bf)))) (q (q (q (w 0x20dc615404980fa 0x1df40b48da318ae 0x12602483eb106a 0x226c2ae80fd1639) (w 0x1f64438815112e 0x10464881b30069 0x16842c1855501d6 0x2c7423880fd0b46)) (q (w 0x247c3cb83910982 0x754443889710da 0x1c0f1805719ea 0x71c0b4802307d6) (w 0x8c410e8c64806b 0x33d401a807c8083 0x8c1f5800700ae 0x71c5d18041038e))) (q (q (w 0x1c02b8cf50246 0x318a01ac3eb0092 0x33d401a807d8246 0xfac0248057000e) (w 0x48c0e38040806b 0x2302045c00719ea 0x33d409181c70082 0x124003803500ae)) (q (w 0x33d403e802307d6 0x1241f58057000e 0x714632887e806b 0x1742020c1690396) (w 0x13ac28780498a22 0x93c108831b0d32 0x31946c28bbd04d6 0x1d42f182250462))))) (q (q (q (q (w 0x1c1423487670eba 0xbac08f81cb02ae 0x48c0ba817902fa 0x189a072c77d17be) (w 0xd0473d821106ba 0x37c1d1826b0ed2 0x21ec020839d08d2 0x714499880b10fe)) (q (w 0x4640b4817d02f2 0x191439d4041823e 0x17542d284b7198a 0x13ec2aa898d0ba2) (w 0x1df2075c4c51306 0x19b401183eb0082 0x10601a80e517be 0x196400d815f0c99))) (q (q (w 0x39609e81490e0a 0x53c52c8497026d 0x2f7c3dd80e51072 0x5a40bc8da318ae) (w 0x20cc2ef87f9105e 0x56c5ef40e58efa 0x3946d1808f14b2 0xfac01180350082)) (q (w 0x9e01380418efa 0x20a4072c63512fd 0xb541c8805f17aa 0x1d74724895c81fb) (w 0x10bc2fb87050ed2 0x14ec0ba817d086e 0x3f444d855d1366 0x2e8c045886d0f2e)))) (q (q (q (w 0x1c67a81230cda 0x8c0f183eb00ae 0x9e0208035004e 0x15c003807d19e9) (w 0x9e020802707d6 0xd1c1a283130e61 0xd60268231012e 0x14c13e86ff1ae9)) (q (w 0x7146328d851082 0x47c3be81690396 0x209401188470ffa 0x742020c02707d6) (w 0x211c01ac1cd006a 0xfac01388250046 0xae432440418082 0x31946c282f504fa))) (q (q (w 0xc4c13281c701b2 0x210c1188347068a 0x33d409188470ffa 0x21240208825000e) (w 0x13601183eb004e 0xee40d085d71ac5 0xb841ab8e05081e 0xb541188347068a)) (q (w 0x261c091878b009a 0x7540038cf503c6 0x209401188470082 0x35d2020c02707d6) (w 0x3614029827d08d2 0x46408f81cb18ca 0x211c3fe824d009b 0x9c1f588250046))))))) (q (q (q (q (q (q (w 0x22e246877280fb 0x9c03e878103a1 0x33d43c08e6080fb 0x211c424807d000e) (w 0x213204bc0270046 0x1bcc5db86ad0d3a 0x31341dc83e10cb2 0xd141ab8e05081e)) (q (w 0x48c3c582d50462 0x1c67a81e3130e 0x177c04b807d03aa 0x209401188470082) (w 0x3742011c02707d6 0x3da013c125082e 0x386a020c34306ae 0x13046158435013e))) (q (q (w 0x154203ec55b0aae 0x1e8452c81651ba6 0x2f8c2aa814500fa 0x25e1ab810b0fe2) (w 0xd9c4a082550f41 0x1fdc1bf8098813f 0x22aa04fc357013e 0x494309848d0882)) (q (w 0x27c52c8cd31806 0x161c04b87f314d2 0x39dc3ee87ed0bbe 0xd5c17583470216) (w 0x1fc411887e3177a 0x25d45d340978046 0x300206cc023013f 0x1e8434e81431c0a)))) (q (q (q (w 0x5143fb87bf0f06 0x91440284c30aaa 0x3643368ba71372 0x42c1ab80970fd6) (w 0x8c41758347177a 0x8c3f687e30fe2 0x3664ba846e812f 0x2522079c4fd01e5)) (q (w 0x166c2d084db1472 0x309c079875b08fe 0x3645058a5911a2 0x2f8c2aa87e305d6) (w 0x8c3f98c2b0b4a 0x13f4391854c81b3 0x136c51c861081ef 0x2ad422189c915d6))) (q (q (w 0x3de45e8a6701ee 0xd1c56880410445 0x1fb42af89010f42 0x309a07ec5550fba) (w 0x36407e8a5901ee 0x2f8c61585550b4a 0xbac04b87f312ea 0x174206cc0230fc6)) (q (w 0x1d943a384c70a1e 0x24f44a08697044a 0x643f687f719fe 0x32842038c7881ef) (w 0x175c34b86ab1a26 0x3dc6148629195e 0x17cc3f182eb01b2 0x25e01183eb012e))))) (q (q (q (q (w 0x1f612f807d14b1 0x49405cc0b90a7d 0x358c73b8cd301be 0x1f206cc231086a) (w 0x25d45d38be3016e 0x8c11e87f10fe6 0xba421c848c80fb 0x42c2eb8347115a)) (q (w 0x39dc11880eb098a 0x2964722815c81d7 0x1fb43fb813d01d6 0x8f43f887e30fba) (w 0x3ae01183eb0b0e 0xdfc5fd881f13d9 0x10b4309854912fa 0x13ec2eb88ad0bfe))) (q (q (w 0x3ac06c8a59098a 0x1fc411883eb0fc6 0x2aa075c023047a 0x17fc37885d90a2e) (w 0x294c34386130cb2 0x114c261878305aa 0x2e9c61389b9096e 0x1f407587eb1526)) (q (w 0x1fb411e87f10462 0x25e04b807d8046 0x1f82055c9b90251 0x25e01183eb012e) (w 0x10ea075c5b716b1 0x32545ee80331b0a 0x157c2b5874b0df2 0x7e43d080bd0f06)))) (q (q (q (w 0x22f45ed80b70b66 0x174c28a87ed012e 0x8c3f98be312ea 0x26f455886f48067) (w 0x39a205ec5b70796 0x1efc45e80eb096e 0x15fa07bc2d503f2 0x3f63d087f71416)) (q (w 0x26653484090131 0x1b8c2068389190d 0x2e9c0a584b70d56 0x15542b38099184e) (w 0x296401187ed0cda 0x1e8407e81ed0abe 0xcc3f180f70f06 0x2662ef8023012e))) (q (q (w 0x2640fb84c31179 0xcc3f180f70f06 0x1f603e8023012e 0x7b431485551679) (w 0x3dc3c187a101fa 0x8f404b80330fc6 0x1fda04cc02300fa 0x1d8c07584b71bb2)) (q (w 0x2640fb87bf117a 0xcc04b807d047a 0x5ca019c0230fc6 0x1efc1e587eb00b6) (w 0x1f60038cf480b7 0x1fc400382310e55 0x22a04bc0330046 0x39dc06b84df024a)))))) (q (q (q (q (q (w 0x24f412886990586 0x1fb43ee87e305d6 0x19b43fb855d0fe2 0x37a045c0230b0e) (w 0x35c0928d631cee 0x1f8c1f58e5d0586 0x22c3fb855d0fe2 0xcc03e8023012e)) (q (w 0x2a405382ac8117 0x294c3098c028133 0x12dc11880990f06 0x25c04587eb10ae) (w 0x1fc4019807d0fee 0x10ac16f408b8046 0x25e1ab87a11806 0x185c24687490055))) (q (q (w 0x26c5de8cd30c32 0x2b0c02882311806 0x25d473089ff137e 0x1fb43ee83f11c8a) (w 0x1fcc03e86c90fe2 0x8c3f887e301b2 0xae045803300fa 0x2ef40a08a69012d)) (q (w 0x8c403e87e30bbe 0x1fc4019808b0056 0x1f8c03e80d90046 0xae01980230fe2) (w 0x14ac38b80a103e5 0x5041a38181024a 0x1f741f882eb0bfa 0x1fac3f8823119a6)))) (q (q (q (w 0x1f8c015805b033a 0xae011803300fa 0x362028c6350369 0x1f8c019807d0056) (w 0x205a015c0230fe2 0xf241d2405b89c6 0x264c1ae80af04d6 0x1fdc2ae893d05d6)) (q (w 0x1f742f9803300fa 0xac11e87e30fda 0xac433e408b8046 0xe44361840f0c26) (w 0x1041ad8106812f 0x504651842f0452 0x7543d08d7d137e 0x1f456182eb0fba))) (q (q (w 0x25c2dd8e508083 0x7545f989750082 0x1fcc11e87e3000e 0x11e421540418046) (w 0x9a435586530dc6 0xe4432c83a50dea 0x79c2db8b590796 0xbac02080978f7e)) (q (w 0x8f401987e31852 0x106015808b0046 0x35f446583571945 0x2fcc0208629018a) (w 0x30a41758007012e 0xac11e808b0fc6 0x106019807d0046 0x17f408e8181004d))))) (q (q (q (q (w 0x1f402087eb00b6 0x22c17587dd0be6 0xcc01587e3047a 0x8c1f587e10046) (w 0xf4415983fa8047 0x1b8c6948b8e804f 0x2b9c600402b8dce 0x15e401540338286)) (q (w 0x9bc06a82148057 0x13c00a820304fe 0x23245de8341068a 0xb6200ac2311b0a) (w 0x2a2a020c16701f6 0x1f8a02dc2bd002a 0x22e011883b00d6 0x25e6e480b710a5))) (q (q (w 0x26e204cc3050299 0x1b9a053c5ab0ee2 0x146215805f00a2 0xdfc566818d0369) (w 0xcdc01183ee8153 0x20a40728688815f 0x15744c940c58c66 0x304412c8aac81b3)) (q (w 0x822072c5dd08da 0x594736893104ae 0x3de3188ac481d7 0x22e0118d410115) (w 0x3f649c833b0b35 0x1ba080c42b1b05 0xe2c337406f8b56 0x4162158d91166a)))) (q (q (q (w 0x25ea083c9390a99 0x18a40828579084a 0x4860118088822f 0x24f2079c57901e5) (w 0x83a094c0230006 0xf444b441378406 0xaf44668ccf06b2 0xadc6ed41399b62)) (q (w 0x10041a08345079e 0x280c074414187fa 0x51601181ba81d3 0x5261bf84f10a91) (w 0x6220a5ca8f0a99 0x2243f0414d8782 0x2260578023104e 0x1554216855114b1))) (q (q (w 0x2f8c543816d0216 0x8c5fa87e51ae6 0x53e011885b1b92 0xc020a8c9cb0559) (w 0x943f984c1057a 0x2260118089029e 0x1f9404489751aed 0x92a0a7c0230006)) (q (w 0x14e4216860b0bae 0x54404a809b082a 0x19f424786130c42 0xec64482bd13a6) (w 0x1fb43ee87e3047a 0x15744ba80230fca 0xc3fb808900fa 0xc3f9814f0046))))))))) (q (q (q (q (q (q (q (q (w 0x26ec486414f8046 0x136c4bb41539022 0x10d4438853f1742 0xc94006415980fa) (w 0x5640858355061a 0x7544a4894d02a6 0x399c1c28c17120e 0x30b42ef80af00ae)) (q (w 0x241c61680730046 0x30341aa400d8046 0x4c401b8379061a 0xe1448381d5001a) (w 0x22402b80231cce 0x326a006c14f015e 0xfc1aa863f05ee 0x3ec45488cf1022))) (q (q (w 0xe14483800d025a 0x22402b80231cce 0x2a1a006c14f015e 0x54e01187e51b92) (w 0x175c32a865913a5 0x10d46c4860304d2 0x39820acc07d0046 0x56e1708b81054e)) (q (w 0x136c373806d0d51 0x42c161853f0aaa 0x1f20aec43506aa 0x564113815d02b6) (w 0x340a989ff08e2 0x350460b8385086a 0x15c03e80231cce 0x360a780af0112)))) (q (q (q (w 0x2240a9c02303e1 0x5a42388bce82b3 0x23d46318b1d1742 0x350400387e517ea) (w 0x175c596415b8046 0x6fa0aecc0b06aa 0x2ec4677820900c2 0x9a445888790cce)) (q (w 0x574113823b1b12 0x11f40348ba109c6 0x1c0ea8dcd036a 0x15c699807d070a) (w 0x53c36d800d015e 0x22448380731cce 0x3162030c1590046 0x56c30782bd0c26))) (q (q (w 0x30b4030810b06a6 0x2bc02b8d33088e 0x5640a786db001a 0x22400380231cce) (w 0x138c2808ba080c3 0x1c1aa815d01da 0x4b403e8385120e 0x8c73380af00ae)) (q (w 0x1b8410f8b4280d3 0x2f6443c860719de 0x1a41138d8904d2 0x37340b081b500fe) (w 0x2409680fb0146 0xe1448381d500c2 0x3405780571a66 0x399c0ac814f0db6))))) (q (q (q (q (w 0xc32004c0890046 0x4c401b835506f2 0x15c0ea8005047e 0x5640068009015e) (w 0x399c1c286db120e 0x2bc04480570046 0x9d40d44005829e 0x2764148857b111e)) (q (w 0x40c2ee804317b2 0x1fc057805703aa 0x14699805f036a 0x15c7338907070a) (w 0x53c36d800d015e 0x160ac80230112 0x2d841e081a71619 0x1fb43ee87e3151a))) (q (q (w 0xc3fb8cff0fca 0x37bc52c40098046 0x1425b86331996 0x23c414f8922801b) (w 0x334600802915ca 0x3934004800d03b2 0xdc09883791866 0x1f843fb800501c2)) (q (w 0x3605780230006 0xc00680090479 0x282c02240098046 0xdc43fb84010562) (w 0xc006c0050fca 0x32004c0090046 0x8c001800903ea 0x15a42b280788013)))) (q (q (q (w 0x17541b5836f077a 0x1fdc49587bb07fe 0x130c15d87ed0fba 0x1f943f1878317ba) (w 0x2600480230006 0x174c2e884b90345 0xacc3848cff0b62 0xff41ff836b06de)) (q (w 0xefc3f687dd0fee 0x8c00187e30fca 0x8c00180090f7e 0xfdc02a83a88013) (w 0x9b404a82ab1296 0x35c09387130002 0x1f405782c31522 0x1fdc070855d0022))) (q (q (w 0x1f743f180af0fc2 0x1fc4004807d0fca 0x399c09f80230006 0x1fda000c0230012) (w 0x36011800301b2 0x36fc62685d70095 0x309c330865904f6 0x4a458682510de6)) (q (w 0x19b4006836b06de 0x1fb43ee87e30fee 0x8c001807d0fca 0xfd406c400d800a) (w 0x1fdc03e87e5001a 0xc11e80230006 0x600080090046 0x9400b806b0125)))))) (q (q (q (q (q (w 0x52a001c0af0046 0xe142bc80c1005e 0x142c0248a908013 0x33cc24b84bd0166) (w 0x42c0bc800914b2 0x145ef877d0f76 0x21544138bf510b2 0x8c001883b1002)) (q (w 0x7a2006c001015e 0x1eec08881790e0a 0x200441d8d730efa 0x8c3d58bf510aa) (w 0x22001c003001a 0x75a004c7a11926 0xdb45468ad30566 0x1f943f687dd0fc6))) (q (q (w 0x2bc3f080090046 0x2600280010006 0x6d45338dbb1b99 0x10ac3cd8acd0b4a) (w 0x7d456983571976 0x75c05e87a10f7e 0x1fac15982b706ae 0x177c0538a8d15a6)) (q (w 0x1fb43ee87e3000a 0x8c05787e10fca 0x1fc400080a10f06 0x36001800914b2) (w 0xa842ab80590c01 0x5340558ad30032 0x19b4057800d151a 0x1f943f687e3000a)))) (q (q (q (w 0x8c52c8e450fe2 0x2962001c0030012 0x5a40bc80770062 0x143be87bb028a) (w 0x2fd401188551002 0x4001808b0046 0x400280e70242 0x4bc00240098006)) (q (w 0x1f943f180010006 0x2e82001c0090046 0x26011807d00de 0x2c042158acd11f9) (w 0x36002800114d2 0x345d080e30011 0x350460b8cc708e2 0x1f42ef8e67120e))) (q (q (w 0x6d2004c0230006 0x11fc5668dbb1b9a 0x754534800d0856 0x15c73383850bbe) (w 0x8c0018907015e 0x3600280010012 0x2e840848ab11889 0x15c7338385000e)) (q (w 0x1f943f183c1015e 0xc004800d0046 0x1fc0e140098002 0x1b44215862501fe) (w 0xe146998d911936 0x7540118e67120e 0x18a4057800300ae 0x2600080050012))))) (q (q (q (q (w 0xdec09a8a790cdd 0x2ae40368c4c801b 0x17c02886631a92 0x3460b8435070a) (w 0x241c05780571cce 0x401181530012 0xc03e800503aa 0x2001c39b0003)) (q (w 0xf74000400587d2 0x3613980008013 0x2008c2770001 0x63c000401791b2) (w 0x961db80008047 0xbc2014c00304dd 0xfb4000402f8006 0x10e1d980008063))) (q (q (w 0x2022c3b50001 0x2994000404987be 0x1664fa80008097 0x202fc00319f5) (w 0xc0c240619ae2 0x1ae6db800080d3 0x2036c0030305 0x237c000406f9c3e)) (q (w 0x226001870280f3 0x2045cd7f0001 0xc32e409396b6 0x28e1f980008143) (w 0x132000c2ff0001 0xc721404d8006 0xd60018034814f 0x7a001c0030281)))) (q (q (q (w 0x13ec4638ba51bee 0x2ffc2ae8e20803f 0x2ae3f987f10fee 0x2be62d80b71059) (w 0x2ce3f0894f0fc9 0x217c413807110b1 0x2f605987f680e3 0x25443f2899b0f7d)) (q (w 0x2c4c41340d78fee 0x3860098bf50fca 0x209c2ae8123017d 0x23e205fc01310be) (w 0x38e15e82ab1192 0x39e0e8804d039d 0xb8401240ed97ea 0x3b43f240fb8772))) (q (q (w 0x1441388591002 0x44615e80c88207 0x2eec02f41218206 0x2324061805f84fe) (w 0x4843f887e10462 0x333c4668319026e 0x30e08182bd037a 0x2861408bbb0141)) (q (w 0x1fcc40c8d0501cd 0x30c44b88350207 0x3b640080ec8187 0x315c007412190b2) (w 0xd641a0400f904e 0x1ed4713412785ca 0x8c463282a900ca 0x9a41eb802480cb))))))) (q (q (q (q (q (q (w 0xb8417682e500ca 0x21541188cc9068e 0x48c2ef88591002 0x19602b807d03ca) (w 0x28443485c90ded 0xab41fa835f009e 0x16c15e81270e3e 0x1fb43f887e50462)) (q (w 0x1b6c02b80650fba 0x30202dc0050186 0x1edc00980658726 0x3060ab80e68143) (w 0x115c07440c3813a 0x396412485ac81cf 0x216444486ad06c6 0x30c40a88871136))) (q (q (w 0x177c02d808b0cda 0x39c36b40e9800a 0x39e1b18e590daa 0x94134820b18c9) (w 0x2374094c2e105da 0xacc1dc83cf0e02 0x8c405983fd0492 0x1fdc4a887e51802)) (q (w 0x3a43ee87ed0fe2 0x142ef805b0116 0x17ec02a8cc281d3 0xa2096c82f0e0e) (w 0x4b4097c2af00a6 0x1c9c396802f0d2e 0x18c06982b316ce 0x20bc3fc81d1039e)))) (q (q (q (w 0x2d84017cc57104e 0x1f84413883918f6 0x3a600280e91066 0x1db43ac86ff09d5) (w 0x143c22b86230ed2 0xcfc4c986d50d32 0x47c3568229067a 0x4c62f286d4825b)) (q (w 0x74458981130141 0x22c0618889013a 0x2862ef805b01d2 0x321c32b84b705c5) (w 0x361463282b104d2 0x240400941358fe2 0x2e9c2e985d50152 0x2f746198c87096e))) (q (q (w 0x4d43f687dd0106 0x177c02d80e90142 0x2f746198bd4827f 0x4d409f834506ae) (w 0x1fc460082310c6e 0x3a42ef808b0142 0x6c45040a180b6 0x1a2425b8a870862)) (q (w 0x73c06980630562 0x1fe4417882703a2 0x357c0028c570037 0x20cc3f0866d0116) (w 0x16c2ef80e90142 0x9f442a82c68143 0x361463283f9049e 0x7c4052809d01d3))))) (q (q (q (q (w 0x8141a2866d000a 0x1f4091834705ca 0x16c05080570462 0x4d40028c16826b) (w 0x29407441358142 0x296336800503e2 0x1fdc002895101b1 0x10ac43e40e980fa)) (q (w 0x140f889071cce 0x22c60080e90106 0x16c05081350bbe 0x28610f8a768107) (w 0x225a071c0e30241 0x28413480e30206 0x28600280830bbe 0x23341af805f0e3d))) (q (q (w 0x8c402fc2bd199e 0x1fb43f887f30fca 0xc4400280a10fba 0x1400740a18106) (w 0x1fe441787e1106a 0x2b3441840a18142 0x216406487f081c7 0x1bfc03a40e9800a)) (q (w 0x2c4c0e78119067e 0x1d4411782a503a2 0x1ed41ce88c480eb 0x89403a82af0122) (w 0x3a45b68b670e42 0x221c40a80830622 0x1d600288590fe2 0x24621580e30201)))) (q (q (q (w 0x44c5d582a303a1 0x9a45ec80910f6e 0x28404185df00ea 0x1d600288590fe2) (w 0xa602982150051 0x216403a894f1135 0xadc0734053800a 0x28433686ad00a6)) (q (w 0x1442c8887102a 0x30c029c0751136 0x2f6404887a080eb 0x2324200826906c2) (w 0x37f407d8cb881c7 0x2f6404887a106c2 0xac3d040e98bbe 0x47408783570026))) (q (q (w 0x82c17683470682 0x2d9c074826918ca 0x20c18885df01c6 0x1f7402982310142) (w 0x1403a87e50fda 0x240948b668057 0x1fdc06b80bd11ba 0x1f743f687e50056)) (q (w 0x14041831100ea 0x18a015c0530462 0x20bc002882718ae 0x252c00940538fc2) (w 0x1544168a690152 0x177c11987070dfe 0x4bc419882f0ff2 0x315c0e881cf01a6)))))) (q (q (q (q (q (w 0x2db45b382b30e4e 0xc440298005104e 0x20bc3fc80a10106 0xba029c02b0fc2) (w 0x31ec3f08311000a 0xac419808300a6 0xbe00288268057 0x14e60b809d1b09)) (q (w 0xfea03ac0911ccd 0x2f6403a8bff002a 0x1fc43f288c904d2 0x1402b85df00a6) (w 0x29200ac0830056 0xd1c1fc820517ea 0x48c60b82311992 0x1402b807d0622))) (q (q (w 0x50a029c0830056 0x3fc3fb81af0856 0x20f448380d90012 0xfe43c183450216) (w 0x1fc43f282310576 0x754041800500a6 0xac02b807d000e 0x1f82004c05b002a)) (q (w 0x1ab407340158efa 0x14e44880088057 0x8c00980a901ad 0x195c23884811296) (w 0x2524632826917b2 0x143f885df0012 0x8d4455405b80a6 0x1fb43ee811d091a)))) (q (q (q (w 0x1fc472280b900eb 0x195c05484808107 0x177c4a4804517b2 0xd0417684688123) (w 0x24405e8bff16da 0x25404d80830026 0x1f94118812700b6 0x14c3ee87ed0fe2)) (q (w 0x5a400a80050012 0x49c02f40158012 0x1fc43f287f30462 0x1402987dd0fda) (w 0x3c41a4053802a 0x3e3fc882f0fc2 0x56002801500a6 0x194a029c7df0559))) (q (q (w 0x4a02dc47f0022 0x44458405f9626 0x1684041cbb10023 0x3cc23c80611006) (w 0x5a42bc88d101b6 0x42c089877d0f56 0x24602f800503a2 0x244050c005012d)) (q (w 0x184041804a8123 0x234406d877508f2 0xaf404387b90af2 0x744085811300a6) (w 0x2db41128b0a80c3 0x2204041c6ff0eca 0x14c0e782bd1116 0x1840e8811f026e))))) (q (q (q (q (w 0x17cc0488b130026 0x160c07c80dc80c3 0x1eac06d841f08f2 0x73c0b4800510b6) (w 0x17c0e8810b0226 0x21e050801500c2 0x4dc445802b113d 0x21c06482bd056e)) (q (w 0x18600a85f300c2 0xce41348aed0d2d 0x196437582ab055a 0x4e415e88cd199e) (w 0x21c00287e4810f 0x17cc03087dd0fe6 0x15e40834061802a 0x1eac08581230026))) (q (q (w 0x46a043cb9103a2 0x14c048c2b112aa 0x3682050c1d10216 0x343328c79052a) (w 0x296476811706ae 0x138c59c8d310d29 0x21c050805e8153 0x9f40144087800a)) (q (w 0x47c09682ad055e 0x1df46b980d30246 0x17cc002885f1002 0x5403080870cda) (w 0xabc19f869a8053 0x26442eb826909b6 0x1ef2050ca6919a2 0x36c2aa89451326)))) (q (q (q (w 0x28608580a10102 0x20e44980831109 0xd8c35681310055 0x5a405082b70106) (w 0x47c0e7805302ae 0x19b42f981d10226 0xaa02fc08700be 0x17c014402b856e)) (q (w 0x6d2014c061002a 0x1d6c66884430292 0x1dc03c804b008a 0x7ba01ec191007a) (w 0x292025c7ed0fba 0x42c048405f8c52 0x1e841b0804b0802 0x1f9401e87eb00be))) (q (q (w 0x9201ec015000a 0xb8422c80230c8e 0xd0c1dc82b10f7e 0xd846fe84011336) (w 0x412025c0050fca 0x1de035805f9572 0x24ac4cd87830f7e 0x1e600287e50c52)) (q (w 0x1e41ab80b11b21 0x12e314804b0f42 0x1fa402580a90fd5 0x4ac03c404b8bae) (w 0x16040258d7d00a6 0x143f2803d0fd2 0x14e014801500c2 0x1f743f2802b0179)))))))) (q (q (q (q (w 0xae00287f70fda 0x184336802900a6 0x274014c0150be6 0xaf41e880ac80a7) (w 0x1b2400287e5199e 0x17ba030c7dd0be6 0x546828061000a 0x160403a804a80c3)) (q (w 0x26c04a803d0fd2 0xa40298061002a 0x14c030866d0056 0xa600a85f30052) (w 0x155456b8a2713c5 0x18a015c4e31672 0x144178827057a 0x443fd403d906a))) (q (q (w 0x2a0c04084fd0cc6 0x3f2008c1930a9a 0x3ba025c5811ad2 0x31ec47d8b6119fe) (w 0xac4008804b1072 0x17cc5ef80c90216 0xbc33687f90326 0x1ac314805e8023)) (q (w 0x1f1441c8789005f 0x2e341228beb0f4e 0x16ac336882f021a 0x4601e8011105a) (w 0xf60648b611095 0x1f8400a8c570021 0x42c53940118052 0x13045ef8be3150e)))) (q (q (q (w 0x460188010802b 0x75c1fe8a0302d5 0x1c6442f40198032 0x2f3c06880688053) (w 0x2a1c2388055086e 0x241c0ce84c1163a 0x161c400807d000e 0x1f409181d302d2)) (q (w 0x90c277404b8022 0x1d9411286950a2e 0x14fc21b8469091a 0x138c59c817702f6) (w 0x2154025885303a6 0x1f40918bf51002 0x1436d81e50022 0x12e2f9801100ae))) (w 0x29c007017d 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131955824672880),(1,2312442302471258356181117341810720),(2,193),(3,1761313),(4,126456052269171),(5,98967590600843),(6,1417387),(7,1080969475899441184),(8,942112),(9,14362787926),(10,118205083549727),(11,98415552807026),(12,30225543765275687728185369),(13,4888635176693435408864321997103118),(14,1121528813870334066),(15,74961739730834853658181746),(16,127008022519922),(17,14698127515),(18,103366039781530),(19,4362534957),(20,9150449814917291376704),(21,75264524642048936078139414),(23,9187564043221683347601),(24,183),(25,5050854833395951128523527764975646),(26,4206321549806114430998),(28,1017933926738837618),(29,544997682218278945),(30,1012689962724795992031791153183),(32,326706965294665376989856950464351613026438),(33,1466523),(34,1400987),(35,968390482211733654),(36,12684992669),(37,1080990916376682527),(38,3800276995857451278359),(40,9187564028380088311922),(41,614084153027087056302850187295),(43,12214255649),(44,14698561675),(45,15839486091),(46,127008022642802),(50,1121528812796190873),(51,1085494517279670386),(53,132502762266769),(54,10276976397484404739489798),(55,15168258187),(56,74961887183172105077784607),(59,75264524646616311809646737),(61,986403777450475534),(62,704545),(68,282280554021248159845097685010),(69,16175087789),(70,1117019715745267826),(71,986406528108871734),(73,124259243548786),(75,1080983770221772832),(76,75264635254996219108057158),(79,131956025327646),(81,120960977576093),(83,282280554353289553171869614098),(85,74962256289195869042565150),(87,1080983769550602272),(89,7084369445960324218910),(90,864726314907811862),(91,6107562016),(92,463918595073040406),(93,1035946122064060530),(96,463901000336662542),(97,56628540080159),(98,1121528812594921617),(100,819690869530820639),(101,47832447057951),(103,8486367013419199496214),(108,66528171712568),(111,513464784553852934),(112,963875885587890208),(114,9150666051476314464370),(117,5030572429837740257951814373261448),(118,7084013630254150320159),(120,2765619114076084115617645876430410069222563985),(121,1121516718168154259),(122,1121520566727778418),(123,1121523315976618153),(132,8486484176280622923806),(134,6715024700085329190937),(136,819717258950737951),(138,2292159900726768323980867448070158),(158,224308493058080),(163,4464634544973849255968),(168,1044962112512065550),(170,2373289539141448770144299003297798),(184,50032141393949),(191,450644632006547734863142109216),(203,16617195862012035563948715911994892294),(205,1080988170081353882),(207,75263159357832243644145800),(218,14228750536),(219,8080642258478279213170),(220,968323949811458074),(239,1044962119358152818),(248,12886081569),(260,98967590600871),(261,213857293451279),(272,1117010360835227670),(277,91812912316438),(286,15503081502),(288,100066833784966),(366,594274090083949449225671131272),(389,819754100241612915),(395,1117019715409690738),(398,990912328974418034),(514,1085494518487900274),(521,9187564043225844596850),(533,136903761952921),(558,1080925489058996256),(559,9187464955233519591538),(595,2454419177556018612385790269071386),(598,164713947582120949846141235124074658938912),(626,127006882013353),(631,247615514129584102970457473038),(636,1747451636638908488),(637,120410953375858),(640,66196584731170742476103795),(660,1769969634775760968),(679,986406526230118514),(748,23757471843),(750,15504007282),(764,69823546729544850863652978),(785,13282160193960348811304),(805,297140067799297413374777327688),(816,33853944681719847509622818),(852,124258908258418),(861,136905641074802),(863,1117019715275235442),(877,131954281152545),(911,62126769389606),(926,1121528812863619241),(931,222657816272968),(935,36271648796553706417479720),(941,80273610948638),(967,7564079388915934544008),(989,5167644686),(997,1121522765482598514),(1015,62128581238809),(1054,117659959230487),(1058,36574212369422328770519078),(1064,120410751983816),(1067,66526561099856),(1070,1747451637243011144),(1075,131954281717937),(1086,75264524574524632911257745),(1089,1044962122311057585),(1092,1035926881885814886),(1096,10402136095),(1106,7583907910),(1110,56631426072631),(1115,3689641567411534815249),(1126,62126769504288),(1134,544971292731129894),(1149,1117010367546597430),(1155,12886179873),(1165,105563586011200),(1172,8080619722331086118926),(1181,544998782736703544),(1185,4243161013453393764378),(1191,544971292731113504),(1192,864791192133902366),(1210,16106790942),(1216,119311374540934),(1220,1017933926604423282),(1224,120410617782426),(1225,66528171720760),(1234,124259109585010),(1241,396364600662482975),(1244,6107627552),(1257,7584186433),(1293,131956563747018),(1332,132506319544525),(1341,127008761258150),(1366,1044962122311057576),(1372,132506722082961),(1377,5839167568),(1437,8043600154838469697559),(1447,116009685147786),(1450,1116992773347090489),(1458,50581897388064),(1468,5906112541),(1478,409845160357371918),(1480,30238717501465),(1488,119859653066785),(1491,119852136398878),(1494,1040455772025569414),(1511,8080637785666051260531),(1518,1179663),(1519,2147737622),(1522,396364601467789343),(1530,12885426191),(1532,136352327729185),(1535,1116998272918429726),(1536,98967590600734),(1537,57181517570103),(1538,864790096045736000),(1544,127558852329586),(1547,126456722931745),(1548,986407080079450226),(1555,14630494238),(1557,7584055328),(1579,12214255631),(1581,131953609809974),(1594,124806650757288),(1603,9187564030578843320350),(1604,66526628208720),(1631,1117019163639873575),(1632,1116972981198831730),(1640,132505849667754),(1646,3221536799),(1652,131954281414705),(1655,594274090083926924079702065292),(1657,56630687957006),(1695,1121512317907263602),(1711,75264229273503114548084790),(1713,56631426211895),(1714,1035927976699158551),(1717,990912329042026610),(1719,5839069206),(1730,56628540211214),(1738,35737886392351),(1741,517964540790104090),(1753,1121520565586559090),(1760,1121515066619011186),(1764,131954280898624),(1786,105563317084191),(1804,1044962122311319761),(1838,1035927975759634514),(1840,62129319895054),(1843,12886147105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568132 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x18a448380771be9 0x322202ac01103e2 0x1dac2d285290972 0x136c26f86230b3e) (w 0x2f94014845106ca 0x217c2ae89b31326 0x21540e9816900aa 0x4403e812317ea)) (q (w 0xa6002866d0be6 0x2e84029802b00f9 0x12c014807d0246 0x794002801100ae) (w 0x48c05a40298022 0x4403e805703ca 0x14014800902d2 0x12401240298062))) (q (q (w 0x112c27c400d801a 0x8c06885010416 0xb742728c74804b 0x822015c0cd1106) (w 0x1d3c307800d0492 0x67c452830b085a 0x2f3c01b84710f1e 0x54404280250eb6)) (q (w 0x1f400381d50d92 0xa43f687dd0022 0x362012c6130046 0x16c01287f717fe) (w 0x2b0c4e986590cb6 0x241c0f8807d0cfa 0x1f9415e80111cce 0xbb40aa40258052)))) (q (q (q (w 0x1a6c29c84af0896 0x175c21684470d2a 0x138c1208aad0c1e 0x260403980408093) (w 0x7540158cef019a 0x309c6cd4041800e 0x175c34d82ed00da 0x138c3ee80071c32)) (q (w 0x4403e80290fd6 0xe4c01f80408097 0x1c024821b0432 0x241c0f887ed0fba) (w 0x12c04287eb1cce 0x184c0a880950136 0x9415e807d0cfa 0x7ac3f9805712ea))) (q (q (w 0xfe01487e50022 0xac215802d0065 0x31c43382dd00fe 0x12c01f8037019a) (w 0x399c48381f103aa 0x254042805703d6 0x19f430981510136 0xaf44ba8011004a)) (q (w 0xae01487e50fe6 0x47442e820b09dd 0xec2ae8c891276 0xac3fb8bff0442) (w 0x15c01287eb09c6 0x1f74008807d000e 0x25d43f987e50fda 0x422012c0310052))))) (q (q (q (q (w 0x5a401187eb1286 0x22015c07d000e 0x26483802b0062 0x9601280290022) (w 0x15744c9803112a1 0xa403e802f0fee 0x44733890703e2 0x440148009004a)) (q (w 0x10d405c4009800a 0x174049813a8023 0x209a012c0210bba 0xa63d587e51722) (w 0x20f4015cbdf0479 0x967338009004a 0x2142015c0090055 0x3dc0ef8db30c5e))) (q (q (w 0x399c4668028805b 0xc72017c0090002 0x169448d80970046 0x399c3f287ab0fde) (w 0x201bc0090002 0x1f8201dc0090222 0xec01fc7a106c2 0xbe733802f006e)) (q (w 0x1eda014ce670051 0xee08980378182 0x1e9c047810d1675 0x2f7c04e80090076) (w 0xaec06287888077 0xadc00c40418562 0x10043f687dd0566 0x334200cc03b0f42)))) (q (q (q (w 0x13ec2a78047008a 0xde1b080368077 0x2cec01b810d0f4d 0x245ef810b0076) (w 0x2d543e5803f013a 0x399c004802f0032 0xd1200cc0250052 0x2f7c3f087f10462)) (q (w 0xbc5ef803e805f 0x399c0148019107a 0xacc0014019804a 0x62012c4010007) (w 0x25406f40198062 0xbe02681b88053 0x1fb43ee80030165 0x24a2001c7e10012))) (q (q (w 0x6201bc7f1013a 0x2401a4019800a 0x17e42498a1a806b 0x642bc8d6b080a) (w 0xb400485dd01ea 0x242ee803101ea 0x8402c8016805b 0x242ee84fb0072)) (q (w 0x262402189a4802f 0x1f1447d8b788073 0x8f40158123104e 0xae00b80130012) (w 0xe453480670369 0xab201fc0090bba 0x3ac0fa8bdd19d2 0x6d453d8227169e)))))) (q (q (q (q (q (w 0x8c0cd847f08f2 0xfc072802b062e 0xb400b808d0072 0x6400480310bba) (w 0x35ac2d28c2a802f 0x2400c85790002 0x1d943a38c2a8057 0x1fc46b78d630bb2)) (q (w 0x4c0048bdf0fda 0x358a021c0170056 0x4944ba8cf30052 0x10c0918d65023a) (w 0xac00980170012 0x10e2dd80a28053 0xac009802908b9 0x1640db400f801e))) (q (q (w 0x6422f84fb01e6 0x32c00940298012 0x174a023c0290057 0xffc1588c87096e) (w 0x646e083d30b6e 0x130c03d40498012 0x1ac69f8bdd0f06 0x1441c98c01001a)) (q (w 0x1243df80230086 0x246e080470fca 0x10e018800f0032 0x1144c884db1cb9) (w 0x642aa842b19a2 0x11601880290026 0x11e00486bb0131 0x10d402380410191)))) (q (q (q (w 0x10c3f088271066 0x3c0148013008a 0x22b2007c0170062 0x175c0998553085a) (w 0x16401b801f1982 0x2427d80010176 0x7e00b800f0032 0x36541b18cbf19b9)) (q (w 0x117405580e1057a 0x3c00b801f0026 0x316c6798012803f 0x7c047883318ae) (w 0xea00fc0170012 0x330460c81330ae6 0x2427d80bb00b2 0x7c01580298032))) (q (q (w 0x9201bc017001e 0x1f945ff87f10462 0x2401b87dd0fda 0x5fa01bc017001e) (w 0xdc47d8833086a 0x161c00480290026 0xc400f800f002e 0x4e23f806e801f)) (q (w 0x27c00480150001 0x401580ae8003 0xd2000c00f013e 0x226c4108885005e) (w 0x60188000802b 0x5e42c80ed104d 0x21fa00ec0090039 0x343ea401f8186))))) (q (q (q (q (w 0x3045c688891122 0x153469f801f013a 0x1946e08bdf0216 0x7400480190af2) (w 0x36015800f0002 0x1e243e2806b1abd 0x22dc0b8801b1b82 0x20cc62b89b90aaa)) (q (w 0x343fc882f105a 0x5c33680190012 0x360078001003a 0x120c13d86610c95) (w 0x370439e80511802 0x114c5b2835706be 0x8c42e880250aaa 0x2e9c3f88c27096e))) (q (q (w 0x1f743f687e50fc2 0x24364801d001a 0x4336800f0032 0x18b41158c10801b) (w 0x1afc354800b05c2 0x42c5d68cc10a8e 0x22c02e80210126 0x401580090bba)) (q (w 0xadc256400b801a 0x3243dd86cf0d96 0x315c05b81471372 0x20bc413882d1072) (w 0x19b4007800b0ff2 0x4f2000c00d0002 0x221c40a800b807a 0x179410280a68037)))) (q (q (q (w 0x6c118884511ba 0xff408c82b3056e 0x541b18bdf129e 0x2c41c40158012) (w 0xaa005c7f9105e 0x3c00b800b002a 0xa000c00d0002 0x8f43f887f70462)) (q (w 0x43f287e117fe 0x60188009001a 0x1f46e48bf50229 0xe5d088551002) (w 0x402b86db005a 0x2c209801c8017 0x2e00080070012 0x3c418b8b4f01d5))) (q (q (w 0x6401180130072 0x24072808d0bba 0x1c0ea86db0006 0x2c02b81f1120e) (w 0x10dc0cb40038002 0x26cc29d84b9097a 0x200409184a710ae 0x2e8403e855d10aa)) (q (w 0x2c5fc8003007e 0x3982001c00100ae 0xc60b807d17ea 0x370460240078002) (w 0x2e00c800910fa 0x1ac0058555019d 0x7c448380070db6 0x402b807d0246))))))) (q (q (q (w 0x1c403e40078006 0x79400180070002 0x47406f40038002 0x240088d630136) (w 0xaf438f8d85009e 0x10aa003c23100fa 0x42c30980331572 0x1fc400c80111806)) (q (w 0x1fcc0358009047a 0x7c448381d5000e 0x1f94000807d00ae 0x24001823d0fe2) (w 0x3540138088800f 0x187435b88dd068a 0x2ffc2ae86d90dae 0x1fc4118800717f2))) (w 0x1f743f687e5047a 0x1f400480570006 0x280310002 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h39 h48 h55 h59 h61 h62 h79 h95 h97 h103 h112 h117 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3987,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z833 1) 18),(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨Z293,Z4129,Z293,Z293⟩,(R u18 Z1083 18),(R (R Z1900 u97 97) u103 103),(R (R Z2906 u119 119) u128 128)⟩,⟨Z498,Z1274,Z2109,Z3323⟩,⟨Z638,Z1428,(R Z2272 u112 112),Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z912 82),(R u98 Z1736 98),Z2665⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4165,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R u23 Z1130 23),(R u98 Z1949 98),Z2958⟩,⟨Z530,(R u82 Z1316 82),(R u98 Z2152 98),Z3495⟩,⟨(R Z697 u142 142),Z1455,(R (R Z2326 u111 111) u125 125),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,(R Z964 u87 87),Z1782,Z2697⟩,⟨Z398,Z1197,(R u48 (R u39 Z2019 39) 48),Z3007⟩,⟨Z571,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2198,Z3632⟩,⟨Z722,(R u62 Z1504 62),(R (R Z2379 u112 112) u126 126),Z3941⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1009 82),(R u98 Z1829 98),(R Z2776 u53 53)⟩,⟨(R u65 Z437 65),Z1235,Z2070,(R (R Z3119 u123 123) u128 128)⟩,⟨Z614,Z1400,Z2231,Z3756⟩,⟨Z785,Z1538,Z2541,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z859 65) 82),(R u95 Z1638 95),Z2630⟩,⟨⟨(R u39 Z307 39),Z4142,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u18 Z1094 18),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128)⟩,⟨(R Z510 u66 66),Z1283,(R Z2115 u97 97),Z3328⟩,⟨Z651,Z1433,Z2283,Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z922 23),(R u98 Z1742 98),Z2678⟩,⟨Z373,(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151),(R u39 Z1962 39),(R (R Z2964 u123 123) u125 125)⟩,⟨Z534,(R u82 Z1325 82),(R u98 Z2160 98),Z3524⟩,⟨Z705,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 Z2331 48),Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4061,(R Z191 u66 66),(R Z191 u66 66)⟩,Z970,(R (R Z1795 u97 97) u103 103),(R u117 Z2736 117)⟩,⟨Z402,Z1222,(R u48 Z2028 48),Z3071⟩,⟨Z594,(R u95 Z1368 95),(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨Z729,(R u62 Z1509 62),(R u48 Z2450 48),Z3946⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,(R u98 Z1839 98),Z2795⟩,⟨(R u65 Z446 65),Z1247,Z2083,(R u62 Z3194 62)⟩,⟨Z618,Z1406,(R u48 Z2240 48),Z3793⟩,⟨(R u48 Z792 48),(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2561 18) 34),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u23 Z314 23),Z4148,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1109 82),(R u98 Z1932 98),Z2922⟩,⟨Z517,Z1288,(R u34 Z2122 34),Z3424⟩,⟨Z663,Z1439,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3908⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u23 Z935 23),(R u39 Z1752 39),Z2682⟩,⟨Z382,Z1182,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2969⟩,⟨Z546,(R u82 Z1332 82),Z2170,Z3560⟩,⟨Z714,(R u95 Z1484 95),(R u48 Z2342 48),Z3930⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4068,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z983 18),(R u34 Z1802 34),(R (R u117 Z2749 117) u119 119)⟩,⟨Z406,Z1226,Z2056,Z3091⟩,⟨Z600,Z1381,(R (R Z2221 u111 111) u123 123),Z3663⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u62 Z1515 62),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3953⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4117,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1057,Z1852,Z2872⟩,⟨(R u65 Z452 65),Z1256,Z2091,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z622,Z1413,Z2252,Z3813⟩,⟨(R u48 Z797 48),Z1606,(R u98 (R u82 Z2587 82) 98),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z906 82),(R u34 Z1719 34),Z2654⟩,⟨⟨(R u39 Z318 39),Z4155,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1119 82),(R u98 Z1942 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z524,(R u18 Z1299 18),(R u34 Z2134 34),Z3488⟩,⟨(R Z668 u79 79),Z1444,Z2320,Z3914⟩⟩,⟨⟨⟨Z174,Z4048,Z174,Z174⟩,Z951,(R u39 Z1765 39),Z2692⟩,⟨Z391,(R u23 Z1189 23),(R u48 (R u39 Z2013 39) 48),Z2989⟩,⟨Z558,Z1343,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3585⟩,⟨Z718,Z1500,Z2362,Z3936⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4073,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z999 82),(R u34 Z1814 34),Z2753⟩,⟨(R u1 Z423 1),(R Z1230 u87 87),(R (R Z2062 u103 103) u112 112),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z607,Z1395,Z2226,Z3697⟩,⟨Z780,Z1528,(R Z2511 u53 53),Z3958⟩⟩,⟨⟨⟨Z282,Z4122,Z282,Z282⟩,(R Z1070 u87 87),(R u117 Z1886 117),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R Z483 u2 2),Z1265,Z2097,Z3317⟩,⟨Z632,Z1423,Z2259,Z3854⟩,⟨Z817,Z1623,Z2604,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3988,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z836 1) 18),(R u95 Z1633 95),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z296 u66 66),Z4130,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1087 18),Z1905,(R (R Z2907 u119 119) u128 128)⟩,⟨Z501,Z1277,(R Z2111 u97 97),Z3324⟩,⟨Z639,Z1429,(R Z2274 u112 112),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z914 82),(R u98 Z1737 98),Z2670⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u23 Z1132 23),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨Z531,(R u82 Z1319 82),(R u98 Z2154 98),Z3496⟩,⟨Z702,Z1464,(R (R Z2328 u111 111) u125 125),Z3920⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,(R Z965 u87 87),Z1792,Z2699⟩,⟨Z399,Z1199,(R u48 (R u39 Z2020 39) 48),(R Z3012 u126 126)⟩,⟨Z572,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2200,Z3633⟩,⟨Z723,Z1506,(R (R Z2381 u112 112) u126 126),Z3942⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4083,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1011 82),(R u98 Z1836 98),(R u117 Z2782 117)⟩,⟨(R u65 Z440 65),Z1236,Z2076,(R (R Z3120 u123 123) u128 128)⟩,⟨Z615,Z1401,Z2233,Z3765⟩,⟨(R u48 Z786 48),Z1540,(R u34 (R u18 Z2551 18) 34),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3997,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z862 65) 82),(R u95 Z1640 95),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u23 Z308 23),Z4145,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1103 82),(R u34 Z1916 34),Z2912⟩,⟨Z512,Z1285,(R Z2116 u97 97),Z3359⟩,⟨Z652,Z1436,Z2285,Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 Z924 23),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679⟩,⟨(R Z377 u136 136),(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151),(R u39 Z1965 39),Z2965⟩,⟨Z536,(R u82 Z1328 82),(R u98 Z2161 98),Z3547⟩,⟨Z706,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u62 (R u48 Z2332 48) 62),Z3925⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,(R u18 Z971 18),Z1799,(R u117 Z2745 117)⟩,⟨Z403,Z1223,(R u48 Z2029 48),Z3085⟩,⟨Z595,Z1370,(R Z2218 u111 111),Z3644⟩,⟨Z735,(R u62 Z1510 62),(R u48 Z2453 48),Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1025 23),(R u98 Z1840 98),(R Z2805 u126 126)⟩,⟨(R u65 Z447 65),Z1248,Z2086,(R u62 Z3195 62)⟩,⟨Z619,Z1407,(R u48 Z2241 48),Z3794⟩,⟨(R u48 Z793 48),(R u127 (R u95 Z1586 95) 127),(R u98 (R u82 Z2577 82) 98),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z901 82),(R u34 (R u1 Z1666 1) 34),Z2647⟩,⟨⟨(R u39 Z315 39),Z4149,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1113 82),(R u98 Z1936 98),Z2932⟩,⟨Z518,(R u18 Z1290 18),(R u34 Z2125 34),Z3427⟩,⟨Z664,Z1440,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3910⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,(R u23 Z936 23),Z1754,Z2683⟩,⟨Z383,(R u23 Z1184 23),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R u62 Z2972 62)⟩,⟨Z547,(R u82 Z1334 82),Z2172,Z3561⟩,⟨Z715,(R u95 Z1485 95),(R u62 (R u48 Z2343 48) 62),Z3932⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4069,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z985 18),(R u34 Z1810 34),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨(R u1 Z417 1),Z1227,(R (R Z2058 u103 103) u112 112),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z601,(R u95 Z1384 95),(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u62 Z1516 62),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3954⟩⟩,⟨⟨⟨Z275,Z4118,Z275,Z275⟩,(R u117 Z1058 117),(R u39 Z1854 39),Z2875⟩,⟨Z455,Z1259,Z2093,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z628,Z1415,Z2253,Z3816⟩,⟨Z798,Z1617,Z2594,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z907 82),(R u34 Z1723 34),Z2655⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z4156,(R u39 (R u23 Z319 23) 39),(R u39 (R u23 Z319 23) 39)⟩,(R u82 Z1120 82),(R u98 Z1943 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z525,(R u18 Z1303 18),(R u98 Z2145 98),Z3489⟩,⟨(R Z670 u79 79),Z1447,(R (R Z2323 u111 111) u125 125),Z3915⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,Z952,Z1770,Z2693⟩,⟨Z392,(R u23 Z1190 23),(R u39 Z2014 39),Z2994⟩,⟨(R Z559 u79 79),Z1344,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3587⟩,⟨Z719,Z1501,Z2364,Z3937⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4075,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1000 82),(R u98 Z1826 98),(R u62 Z2767 62)⟩,⟨(R u1 Z424 1),(R Z1231 u87 87),Z2064,Z3111⟩,⟨Z611,Z1397,(R u48 Z2228 48),Z3704⟩,⟨(R u48 Z781 48),Z1529,(R Z2513 u53 53),Z3959⟩⟩,⟨⟨⟨Z283,Z4125,Z283,Z283⟩,Z1076,Z1887,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨Z486,Z1267,Z2102,Z3318⟩,⟨Z633,Z1424,Z2265,Z3866⟩,⟨Z820,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2610,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z838 1) 18),(R u95 Z1634 95),Z2623⟩,⟨⟨Z300,Z4131,Z300,Z300⟩,(R u18 Z1088 18),(R u34 Z1906 34),(R Z2908 u119 119)⟩,⟨Z504,Z1280,(R Z2112 u97 97),Z3325⟩,⟨Z643,Z1430,(R Z2275 u112 112),Z3898⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1739 98),Z2671⟩,⟨Z353,(R u23 Z1135 23),Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨Z532,(R u82 Z1322 82),(R u98 Z2157 98),Z3500⟩,⟨Z703,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2329,Z3921⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,(R Z966 u87 87),(R (R Z1793 u97 97) u103 103),(R u117 Z2732 117)⟩,⟨Z400,Z1200,(R u39 Z2021 39),(R Z3016 u126 126)⟩,⟨Z575,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2205,Z3637⟩,⟨Z725,(R u62 Z1507 62),(R u48 Z2446 48),Z3944⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4088,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1012 82),(R u98 Z1837 98),(R u117 Z2783 117)⟩,⟨(R u65 Z441 65),Z1239,Z2077,(R Z3121 u123 123)⟩,⟨Z616,Z1403,(R u48 Z2235 48),Z3773⟩,⟨(R u48 Z787 48),(R Z1548 u126 126),(R u34 (R u18 Z2557 18) 34),(R Z3966 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z864 65) 82),Z1649,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u39 Z309 39),Z4146,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1107 82),(R u34 Z1917 34),Z2920⟩,⟨Z513,Z1286,Z2117,Z3372⟩,⟨Z653,Z1437,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,Z1746,Z2680⟩,⟨(R Z378 u136 136),(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151),(R u39 Z1971 39),(R u62 Z2966 62)⟩,⟨Z541,(R u82 Z1329 82),(R u98 Z2163 98),Z3553⟩,⟨Z707,(R u95 Z1474 95),(R u62 Z2339 62),Z3926⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z972 18),(R u34 Z1800 34),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨Z404,Z1224,(R u48 Z2031 48),Z3086⟩,⟨Z597,(R u95 Z1372 95),(R (R Z2219 u111 111) u123 123),Z3651⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1512,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3950⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,(R u23 Z1037 23),(R u98 Z1841 98),Z2859⟩,⟨(R u65 Z449 65),Z1251,Z2088,(R u62 Z3196 62)⟩,⟨Z620,Z1411,(R u48 Z2242 48),Z3799⟩,⟨(R u48 Z795 48),(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2583 82) 98),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),Z2652⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z4150,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,(R u82 Z1114 82),(R u98 Z1937 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z519,(R u18 Z1293 18),(R u34 Z2128 34),Z3445⟩,⟨(R Z665 u79 79),Z1441,Z2307,Z3911⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4046,(R Z165 u2 2),(R Z165 u2 2)⟩,Z937,(R u39 Z1763 39),Z2690⟩,⟨Z385,(R u23 Z1186 23),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R u62 Z2977 62)⟩,⟨Z548,Z1337,Z2179,Z3581⟩,⟨Z716,(R u95 Z1487 95),(R u48 Z2344 48),Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4071,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z997 82),(R u34 Z1811 34),(R (R u117 Z2751 117) u125 125)⟩,⟨(R u1 Z420 1),Z1228,(R (R Z2059 u103 103) u112 112),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z605,(R Z1391 u123 123),Z2223,Z3668⟩,⟨Z777,(R u62 Z1519 62),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3955⟩⟩,⟨⟨⟨Z276,Z4120,Z276,Z276⟩,(R u117 Z1059 117),(R u39 Z1867 39),Z2878⟩,⟨Z459,Z1260,Z2094,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z630,Z1418,Z2257,Z3823⟩,⟨Z814,Z1618,Z2597,(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),Z2656⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z4162,(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,(R u82 Z1121 82),(R u98 Z1944 98),Z2946⟩,⟨Z528,(R u18 Z1306 18),(R u98 Z2148 98),Z3491⟩,⟨Z671,Z1452,(R Z2324 u111 111),Z3916⟩⟩,⟨⟨⟨Z176,Z4051,Z176,Z176⟩,Z953,Z1780,Z2694⟩,⟨Z394,(R u23 Z1191 23),(R u48 (R u39 Z2016 39) 48),Z2995⟩,⟨(R Z564 u79 79),Z1349,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3604⟩,⟨Z720,Z1502,(R (R Z2376 u112 112) u126 126),Z3938⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4076,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1007 82),(R u98 Z1827 98),(R u62 Z2768 62)⟩,⟨(R u1 Z426 1),(R Z1232 u87 87),Z2065,Z3117⟩,⟨Z612,Z1398,(R u48 Z2229 48),Z3706⟩,⟨Z783,Z1532,(R u117 Z2525 117),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,(R u18 Z1077 18),(R u117 Z1888 117),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨Z489,Z1268,Z2103,Z3319⟩,⟨Z634,Z1426,Z2269,Z3868⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z840 1) 18),(R u95 Z1637 95),Z2624⟩,⟨⟨Z305,Z4141,Z305,Z305⟩,(R u18 Z1089 18),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128)⟩,⟨(R Z509 u66 66),Z1282,(R Z2114 u97 97),Z3327⟩,⟨Z650,Z1432,Z2276,Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,(R u98 Z1740 98),Z2673⟩,⟨Z362,(R u23 Z1141 23),(R u39 Z1959 39),(R (R Z2961 u123 123) u125 125)⟩,⟨Z533,(R u82 Z1323 82),(R u98 Z2158 98),Z3517⟩,⟨Z704,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2330 48),Z3923⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4059,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z969 u87 87),(R (R Z1794 u97 97) u103 103),(R u117 Z2733 117)⟩,⟨Z401,Z1208,(R u48 Z2026 48),(R Z3017 u126 126)⟩,⟨Z593,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2211,Z3639⟩,⟨Z726,Z1508,(R u48 Z2448 48),Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4091,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1021,(R u98 Z1838 98),(R u117 Z2789 117)⟩,⟨(R u65 Z443 65),Z1242,Z2080,(R (R Z3122 u123 123) u128 128)⟩,⟨Z617,Z1404,(R u48 Z2236 48),Z3774⟩,⟨(R u48 Z790 48),(R Z1551 u126 126),(R u34 (R u18 Z2560 18) 34),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4002,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z866 65) 82),(R Z1658 u128 128),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z4147,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,(R u82 Z1108 82),(R u34 Z1922 34),Z2921⟩,⟨Z515,Z1287,(R u34 Z2119 34),Z3417⟩,⟨Z654,Z1438,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z934 23),(R u39 Z1751 39),Z2681⟩,⟨Z380,(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2968⟩,⟨Z542,(R u82 Z1331 82),Z2166,Z3559⟩,⟨Z711,(R u95 Z1475 95),(R u62 (R u48 Z2341 48) 62),Z3929⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4065,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z981 18),(R u34 Z1801 34),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨Z405,Z1225,Z2053,Z3087⟩,⟨Z599,(R u95 Z1379 95),(R Z2220 u123 123),Z3661⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u62 Z1513 62),(R (R u48 (R Z2457 u47 47) 48) u176 176),Z3951⟩⟩,⟨⟨⟨Z247,Z4116,Z247,Z247⟩,(R Z1048 u53 53),Z1850,Z2871⟩,⟨(R u65 Z450 65),Z1254,Z2089,(R u62 Z3197 62)⟩,⟨Z621,Z1412,Z2247,Z3800⟩,⟨(R u48 Z796 48),(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u98 (R u82 Z2586 82) 98),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4006,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z903 82),(R u34 (R u1 Z1669 1) 34),Z2653⟩,⟨⟨(R u23 Z317 23),Z4154,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1115 82),(R u98 Z1938 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z522,(R u18 Z1297 18),(R u34 Z2131 34),Z3469⟩,⟨(R Z667 u79 79),Z1442,Z2309,Z3912⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,Z941,(R u39 Z1764 39),Z2691⟩,⟨Z389,(R u23 Z1187 23),Z2011,(R u62 Z2978 62)⟩,⟨Z554,Z1341,Z2185,Z3582⟩,⟨Z717,(R Z1498 u125 125),(R u62 (R u48 Z2345 48) 62),Z3934⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4072,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z998 82),(R u34 Z1813 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨(R u1 Z421 1),(R Z1229 u87 87),(R (R Z2061 u103 103) u112 112),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z606,Z1394,(R u48 Z2224 48),Z3670⟩,⟨Z778,Z1521,Z2488,Z3957⟩⟩,⟨⟨⟨Z281,Z4121,Z281,Z281⟩,(R u117 Z1069 117),(R Z1877 u53 53),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨Z478,Z1264,Z2096,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z631,Z1420,Z2258,Z3848⟩,⟨Z815,Z1620,Z2598,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z910 82),(R u98 Z1735 98),Z2664⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4163,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,Z1126,(R u98 Z1948 98),Z2948⟩,⟨Z529,(R Z1311 u154 154),(R u98 Z2151 98),Z3493⟩,⟨(R Z694 u142 142),Z1453,(R (R Z2325 u111 111) u125 125),Z3918⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,Z963,Z1781,Z2696⟩,⟨Z395,(R u23 Z1192 23),(R u39 Z2017 39),Z3001⟩,⟨Z565,Z1355,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3613⟩,⟨Z721,Z1503,(R (R Z2378 u112 112) u126 126),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4077,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1008 82),(R u98 Z1828 98),(R u62 Z2773 62)⟩,⟨(R u65 Z434 65),(R Z1233 u87 87),Z2067,(R (R Z3118 u123 123) u128 128)⟩,⟨Z613,Z1399,(R u48 Z2230 48),Z3726⟩,⟨(R u48 Z784 48),Z1534,(R Z2538 u97 97),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,(R u18 Z1081 18),(R u117 Z1898 117),Z2898⟩,⟨Z497,Z1271,Z2106,Z3321⟩,⟨Z637,Z1427,(R Z2270 u112 112),Z3895⟩,⟨Z830,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
