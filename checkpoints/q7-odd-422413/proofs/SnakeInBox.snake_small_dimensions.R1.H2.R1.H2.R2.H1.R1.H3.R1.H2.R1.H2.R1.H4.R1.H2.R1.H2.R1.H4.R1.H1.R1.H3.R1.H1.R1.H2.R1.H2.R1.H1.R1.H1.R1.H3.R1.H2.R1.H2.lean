import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1679555) (lf 3490145) (lf 9518817198302440800262)) (node (lf 100615582834823) (lf 1540279456911376406) (lf 126454307012636) (lf 100615582834823)) (node (lf 8486322021408760414342) (lf 127558852821190) (lf 12214640694) (lf 8486322021408760414342)) (node (lf 828762948696850582) (lf 1121530463204868280) (lf 1876074) (lf 828762948696850582))) (node (node (lf 13356032135) (lf 8486430125394151096454) (lf 3408241) (lf 13356032135)) (node (lf 50029859676187) (lf 136904298930391) (lf 827422) (lf 50029859676187)) (node (lf 11879686315) (lf 8855486620552901755048) (lf 126456722931776) (lf 11879686315)) (node (lf 136901614297257) (lf 3277083) (lf 16107143280) (lf 136901614297257))) (node (node (lf 112161729912970) (lf 15906480331) (lf 3187075) (lf 112161729912970)) (node (lf 123708011454617) (lf 53332555817045) (lf 1335386) (lf 123708011454617)) (node (lf 96218677297294) (lf 202317723697256) (lf 16643981379) (lf 96218677297294)) (node (lf 1548349) (lf 3522863) (lf 1548349) (lf 1548349))) (node (node (lf 14161436819) (lf 63228026200147) (lf 123155503644696) (lf 14161436819)) (node (lf 1876137) (lf 106994141370980030466244642) (lf 123156980039726) (lf 1876137)) (node (lf 1482805) (lf 68727597867061) (lf 15033172058) (lf 1482805)) (node (lf 175926223011896) (lf 3359063) (lf 175926223011896) (lf 175926223011896)))) (node (node (node (lf 1597575) (lf 1745101) (lf 3408231) (lf 1597575)) (node (lf 819738705199775878) (lf 972895731106496662) (lf 10469998620) (lf 819738705199775878)) (node (lf 15637749927) (lf 127008761233574) (lf 131953610063926) (lf 15637749927)) (node (lf 100617260679318) (lf 1711436585126035516) (lf 1876092) (lf 100617260679318))) (node (node (lf 5033385995) (lf 15638143177) (lf 3359091) (lf 5033385995)) (node (lf 10537361555) (lf 136904298930377) (lf 16107044894) (lf 10537361555)) (node (lf 15906250925) (lf 1630362445917470794) (lf 136352327729216) (lf 15906250925)) (node (lf 106115288604825) (lf 3359007) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 113259295359110) (lf 1695823) (lf 3441021) (lf 113259295359110)) (node (lf 352291) (lf 68725718605853) (lf 16107462768) (lf 352291)) (node (lf 132503030849705) (lf 16175169712) (lf 123159127523406) (lf 132503030849705)) (node (lf 12953559221) (lf 3375425) (lf 12953559221) (lf 12953559221))) (node (node (lf 117110136348821) (lf 116562394103954) (lf 136349643374616) (lf 117110136348821)) (node (lf 1026919682631073954) (lf 958565) (lf 11677810734) (lf 1026919682631073954)) (node (lf 16443154611) (lf 134705476960436) (lf 16107044954) (lf 16443154611)) (node (lf 106115490054320) (lf 3490135) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 1335443) (lf 56630687948871) (lf 3539303) (lf 1335443)) (node (lf 5972893717) (lf 1777753) (lf 12214255646) (lf 5972893717)) (node (lf 1400875) (lf 66527500754985) (lf 12885450816) (lf 1400875)) (node (lf 66524279021593) (lf 3326211) (lf 136354877866086) (lf 66524279021593))) (node (node (lf 11476770955) (lf 58829979607051) (lf 3506547) (lf 11476770955)) (node (lf 1279072875734867994) (lf 51133398278219) (lf 11678277678) (lf 1279072875734867994)) (node (lf 166029410254886) (lf 1941613) (lf 1597530) (lf 166029410254886)) (node (lf 9150449853405299277976) (lf 3178789) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 3422724115) (lf 13893157006) (lf 3383707) (lf 3422724115)) (node (lf 1400995) (lf 123160135041180) (lf 16644333688) (lf 1400995)) (node (lf 1080961229026328744) (lf 1666395641519685682) (lf 131955220676686) (lf 1080961229026328744)) (node (lf 12684992669) (lf 3547567) (lf 12684992669) (lf 12684992669))) (node (node (lf 17044108140551) (lf 16443416787) (lf 95667980976156) (lf 17044108140551)) (node (lf 127005338443943) (lf 2007269) (lf 11677958190) (lf 127005338443943)) (node (lf 16443220149) (lf 1693419988130136120) (lf 15369764960) (lf 16443220149)) (node (lf 680003) (lf 3440987) (lf 680003) (lf 680003)))) (node (node (node (lf 11208351879) (lf 113812943986823) (lf 3457387) (lf 11208351879)) (node (lf 119309428072601) (lf 66526426865689) (lf 13825064990) (lf 119309428072601)) (node (lf 783720904639398026) (lf 136904835915977) (lf 12885639232) (lf 783720904639398026)) (node (lf 106115288719529) (lf 3547567) (lf 16643981418) (lf 106115288719529))) (node (node (lf 11476885643) (lf 1679437) (lf 3424633) (lf 11476885643)) (node (lf 8117414155484147122316) (lf 1558296054712647706) (lf 12886237248) (lf 8117414155484147122316)) (node (lf 792729753094504590) (lf 132507057627309) (lf 1597546) (lf 792729753094504590)) (node (lf 1466539) (lf 3244331) (lf 1466539) (lf 1466539))) (node (node (lf 12013723795) (lf 925775) (lf 100065759117336) (lf 12013723795)) (node (lf 1384611) (lf 15101296856) (lf 13087653934) (lf 1384611)) (node (lf 100617462112403) (lf 66528306159701) (lf 15369683030) (lf 100617462112403)) (node (lf 450607) (lf 3342661) (lf 450607) (lf 450607))) (node (node (lf 47830836371475) (lf 16443416725) (lf 113260167282716) (lf 47830836371475)) (node (lf 127005875364007) (lf 1612345848116297766) (lf 113261912113206) (lf 127005875364007)) (node (lf 101717107957927) (lf 136905574121688) (lf 15033319520) (lf 101717107957927)) (node (lf 1728707) (lf 3318163) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1138823) (lf 1745091) (lf 3514795) (lf 1138823)) (node (lf 118209782161559) (lf 1540278906820018198) (lf 131951865233436) (lf 118209782161559)) (node (lf 3825541159) (lf 127558852821158) (lf 15369420854) (lf 3825541159)) (node (lf 101167352135846) (lf 1711436585663037532) (lf 16108003440) (lf 101167352135846))) (node (node (lf 204807) (lf 8486466154191170060422) (lf 3441009) (lf 204807)) (node (lf 50029859659787) (lf 136903762043081) (lf 1875998) (lf 50029859659787)) (node (lf 12684992683) (lf 9150634525732254580904) (lf 12885770304) (lf 12684992683)) (node (lf 136901614297241) (lf 3375389) (lf 16643981426) (lf 136901614297241))) (node (node (lf 113811198697611) (lf 15906611405) (lf 3375485) (lf 113811198697611)) (node (lf 105563922071704) (lf 53332555817037) (lf 15033720928) (lf 105563922071704)) (node (lf 106114751783085) (lf 132507057856689) (lf 16644595832) (lf 106114751783085)) (node (lf 68723839311901) (lf 3277107) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7748434236364146507923) (lf 63228026216531) (lf 15369175064) (lf 7748434236364146507923)) (node (lf 1482925) (lf 125359560868002) (lf 11677769774) (lf 1482925)) (node (lf 4094107701) (lf 136905641074869) (lf 1876058) (lf 4094107701)) (node (lf 106115557171361) (lf 3408215) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 1204363) (lf 1876181) (lf 3424615) (lf 1204363)) (node (lf 963853893275631750) (lf 118761685926038) (lf 286750) (lf 963853893275631750)) (node (lf 12416589993) (lf 1908841) (lf 12214747190) (lf 12416589993)) (node (lf 1515577) (lf 3162371) (lf 15435907174) (lf 1515577))) (node (node (lf 5033517067) (lf 1663051) (lf 3391859) (lf 5033517067)) (node (lf 10537361547) (lf 136904298930329) (lf 933918) (lf 10537361547)) (node (lf 15906349229) (lf 1630362445917470762) (lf 12885917760) (lf 15906349229)) (node (lf 136902151184553) (lf 3408159) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 113261375774858) (lf 183623744045126) (lf 3473789) (lf 113261375774858)) (node (lf 417827) (lf 68725987057693) (lf 933923) (lf 417827)) (node (lf 132504104607919) (lf 16175136944) (lf 15369617486) (lf 132504104607919)) (node (lf 12953559213) (lf 3440961) (lf 12953559213) (lf 12953559213))) (node (node (lf 954848893111279762) (lf 117661905731730) (lf 10201563160) (lf 954848893111279762)) (node (lf 1368103) (lf 1876195) (lf 131953073193006) (lf 1368103)) (node (lf 12685090997) (lf 2039929) (lf 933978) (lf 12685090997)) (node (lf 106115490054304) (lf 3539287) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 1597587) (lf 56630151012359) (lf 3359083) (lf 1597587)) (node (lf 10330573028832560988180) (lf 66526963769431) (lf 12885426206) (lf 10330573028832560988180)) (node (lf 10994466657705893576714) (lf 66528037642281) (lf 13087801408) (lf 10994466657705893576714)) (node (lf 106115288719541) (lf 3350935) (lf 15436054630) (lf 106115288719541))) (node (node (lf 10403045515) (lf 113813212455051) (lf 3252619) (lf 10403045515)) (node (lf 1279072875734867988) (lf 51133398212635) (lf 12214255651) (lf 1279072875734867988)) (node (lf 97318524510375) (lf 68727060930667) (lf 15033983072) (lf 97318524510375)) (node (lf 12685041835) (lf 3309861) (lf 12685041835) (lf 12685041835))) (node (node (lf 1812127763) (lf 113813011087502) (lf 10200793112) (lf 1812127763)) (node (lf 1466531) (lf 121510263619740) (lf 1335420) (lf 1466531)) (node (lf 1466419) (lf 1666395090623021106) (lf 136353267253326) (lf 1466419)) (node (lf 532535) (lf 3178821) (lf 532535) (lf 532535))) (node (node (lf 47830836387863) (lf 14832836821) (lf 100066027552796) (lf 47830836387863)) (node (lf 100616656707719) (lf 1892455) (lf 105565330604086) (lf 100616656707719)) (node (lf 16443154581) (lf 1693419987324829752) (lf 126458870415456) (lf 16443154581)) (node (lf 811075) (lf 3473755) (lf 811075) (lf 811075)))) (node (node (node (lf 13355835527) (lf 127008023060679) (lf 3506539) (lf 13355835527)) (node (lf 972878685320454294) (lf 66526963769369) (lf 14362001438) (lf 972878685320454294)) (node (lf 1417261) (lf 136905372803273) (lf 123158187999296) (lf 1417261)) (node (lf 106115288719513) (lf 3383707) (lf 1015914) (lf 106115288719513))) (node (node (lf 13624369291) (lf 6241755211) (lf 3449251) (lf 13624369291)) (node (lf 157232243359766) (lf 1558296054712582170) (lf 1597603) (lf 157232243359766)) (node (lf 96768768688294) (lf 131957302001868) (lf 16107724912) (lf 96768768688294)) (node (lf 1466523) (lf 3309867) (lf 1466523) (lf 1466523))) (node (node (lf 14161207443) (lf 925773) (lf 105563317338136) (lf 14161207443)) (node (lf 1482915) (lf 15101296800) (lf 113261375242286) (lf 1482915)) (node (lf 12148170899) (lf 68727329415253) (lf 14362230870) (lf 12148170899)) (node (lf 450591) (lf 3408207) (lf 450591) (lf 450591))) (node (node (lf 47830836371463) (lf 1761367) (lf 10469720092) (lf 47830836371463)) (node (lf 127005338427527) (lf 1612345848116068390) (lf 117659958689846) (lf 127005338427527)) (node (lf 101717107957911) (lf 136905574121656) (lf 136354475212896) (lf 101717107957911)) (node (lf 1859779) (lf 3375457) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1204359) (lf 1679561) (lf 3162467) (lf 1204359)) (node (lf 118209782145171) (lf 119311441649815) (lf 10469916700) (lf 118209782145171)) (node (lf 11879653543) (lf 1044962122311188646) (lf 126456051843126) (lf 11879653543)) (node (lf 101167352135830) (lf 1711436585663037500) (lf 1876082) (lf 101167352135830))) (node (node (lf 335897) (lf 14564270279) (lf 3457393) (lf 335897)) (node (lf 10404098780955983101962) (lf 136903762043033) (lf 15435874334) (lf 10404098780955983101962)) (node (lf 12685025453) (lf 9150666052578913616040) (lf 131954281152576) (lf 12685025453)) (node (lf 106115288703129) (lf 3490077) (lf 1015922) (lf 106115288703129))) (node (node (lf 113811198697607) (lf 14832738445) (lf 3391869) (lf 113811198697607)) (node (lf 123156108116120) (lf 68725987057755) (lf 15436374118) (lf 123156108116120)) (node (lf 132503030849709) (lf 16175169768) (lf 1597564) (lf 132503030849709)) (node (lf 68723570810909) (lf 3326259) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 15944596496403) (lf 63228026183699) (lf 126454038577176) (lf 15944596496403)) (node (lf 1876141) (lf 827491) (lf 15369355310) (lf 1876141)) (node (lf 12416622771) (lf 136355885383892) (lf 15435874394) (lf 12416622771)) (node (lf 106115557105825) (lf 3424599) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 1335435) (lf 1026937276964864194) (lf 3457383) (lf 1335435)) (node (lf 1253401) (lf 118761685827734) (lf 1335326) (lf 1253401)) (node (lf 15637815465) (lf 66528037642343) (lf 136351656640566) (lf 15637815465)) (node (lf 66524279136281) (lf 3260675) (lf 131956831289446) (lf 66524279136281))) (node (node (lf 9597722763) (lf 58829979623499) (lf 3424627) (lf 9597722763)) (node (lf 85772310036618) (lf 9150562459341049888920) (lf 16643981342) (lf 85772310036618)) (node (lf 8707709976289488486540) (lf 1630362445917274154) (lf 13826023502) (lf 8707709976289488486540)) (node (lf 136902151184537) (lf 3440927) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 113261375774854) (lf 13893189830) (lf 3506557) (lf 113261375774854)) (node (lf 811043) (lf 123709890928797) (lf 1335410) (lf 811043)) (node (lf 132504104607917) (lf 1666395641519816786) (lf 126457662455886) (lf 132504104607917)) (node (lf 12953559197) (lf 3473729) (lf 12953559197) (lf 12953559197))) (node (node (lf 954862087519248530) (lf 14564368595) (lf 10469228572) (lf 954862087519248530)) (node (lf 100617059377319) (lf 1908965) (lf 11677876270) (lf 100617059377319)) (node (lf 12416622741) (lf 1693419988130267224) (lf 16643981402) (lf 12416622741)) (node (lf 106115489988768) (lf 3359067) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 873787397950750854) (lf 56630687883271) (lf 3391851) (lf 873787397950750854)) (node (lf 101715631349911) (lf 53332287348761) (lf 548894) (lf 101715631349911)) (node (lf 11745468587) (lf 136905372803303) (lf 113262583201856) (lf 11745468587)) (node (lf 101717107974297) (lf 3449251) (lf 16107044970) (lf 101717107974297))) (node (node (lf 11476787339) (lf 113263389532354) (lf 3375481) (lf 11476787339)) (node (lf 6936696433977169445004) (lf 50033349713947) (lf 12215148598) (lf 6936696433977169445004)) (node (lf 97318524477583) (lf 68726792478797) (lf 1876163) (lf 97318524477583)) (node (lf 1548467) (lf 3326245) (lf 1548467) (lf 1548467))) (node (node (lf 10134659219) (lf 647245) (lf 10939990040) (lf 10134659219)) (node (lf 1859747) (lf 1843297) (lf 100067235512366) (lf 1859747)) (node (lf 11289650596080848748562) (lf 2007157) (lf 13825441870) (lf 11289650596080848748562)) (node (lf 532527) (lf 3227973) (lf 532527) (lf 532527))) (node (node (lf 30238247673863) (lf 16443449557) (lf 105563585773596) (lf 30238247673863)) (node (lf 127005875314855) (lf 57731273482311) (lf 12214362166) (lf 127005875314855)) (node (lf 9002857885867424759956) (lf 136905641238745) (lf 15033253984) (lf 9002857885867424759956)) (node (lf 1630403) (lf 3490139) (lf 1630403) (lf 1630403)))) (node (node (node (lf 11208417415) (lf 127008023109831) (lf 3285391) (lf 11208417415)) (node (lf 972878685320454292) (lf 123709622509781) (lf 737310) (lf 972878685320454292)) (node (lf 4094009387) (lf 136905372803241) (lf 12885729344) (lf 4094009387)) (node (lf 136902151184567) (lf 3490073) (lf 16107061360) (lf 136902151184567))) (node (node (lf 13624500363) (lf 7315628109) (lf 3473785) (lf 13624500363)) (node (lf 106113677893785) (lf 1558295504352788506) (lf 13825761358) (lf 106113677893785)) (node (lf 96768768688270) (lf 130307430383788) (lf 933955) (lf 96768768688270)) (node (lf 1400987) (lf 3408175) (lf 1400987) (lf 1400987))) (node (node (lf 12013756563) (lf 925793) (lf 13087473688) (lf 12013756563)) (node (lf 1417385) (lf 15101264032) (lf 117659421818926) (lf 1417385)) (node (lf 12282388627) (lf 68727329415221) (lf 136353804124246) (lf 12282388627)) (node (lf 385055) (lf 3440975) (lf 385055) (lf 385055))) (node (node (lf 100615582834835) (lf 1540279456911474758) (lf 123155772080156) (lf 100615582834835)) (node (lf 127005875298439) (lf 1612345298024710182) (lf 12214550582) (lf 127005875298439)) (node (lf 101717107859607) (lf 136905573990584) (lf 15033401440) (lf 101717107859607)) (node (lf 1459221260487196738) (lf 3408225) (lf 1459221260487196738) (lf 1459221260487196738))))) (node (node (node (node (lf 1335431) (lf 1745097) (lf 3359079) (lf 1335431)) (node (lf 118209782145159) (lf 118761685926086) (lf 136349911810076) (lf 118209782145159)) (node (lf 12416524455) (lf 127558852591782) (lf 12214681654) (lf 12416524455)) (node (lf 101167352037526) (lf 1711436585662906428) (lf 16644874360) (lf 101167352037526))) (node (node (lf 1138699) (lf 15638012103) (lf 3482023) (lf 1138699)) (node (lf 10404368998033136959498) (lf 136904298930389) (lf 868382) (lf 10404368998033136959498)) (node (lf 11879686285) (lf 59930565173323) (lf 12885835840) (lf 11879686285)) (node (lf 136902151184565) (lf 3522845) (lf 16644014200) (lf 136902151184565))) (node (node (lf 95667109314694) (lf 1062970472097464460) (lf 3416479) (lf 95667109314694)) (node (lf 123158188531868) (lf 53332555816989) (lf 1335402) (lf 123158188531868)) (node (lf 106114751783081) (lf 132506990739632) (lf 13825163342) (lf 106114751783081)) (node (lf 68723570745373) (lf 3350935) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 46731190542357) (lf 118211795902611) (lf 10201481240) (lf 46731190542357)) (node (lf 1876149) (lf 860261) (lf 126455514972206) (lf 1876149)) (node (lf 12685058227) (lf 136355885383860) (lf 868442) (lf 12685058227)) (node (lf 106115288670369) (lf 3473751) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 1597579) (lf 1630279) (lf 3506535) (lf 1597579)) (node (lf 1677910037) (lf 118211594469526) (lf 11677319198) (lf 1677910037)) (node (lf 15637881001) (lf 62129454243881) (lf 12214829110) (lf 15637881001)) (node (lf 66524816023577) (lf 3293443) (lf 15435972710) (lf 66524816023577))) (node (node (lf 10403029131) (lf 58829979639883) (lf 3473779) (lf 10403029131)) (node (lf 1286173) (lf 9150593986187708924056) (lf 1015838) (lf 1286173)) (node (lf 1433647) (lf 1630361895557480490) (lf 14362894422) (lf 1433647)) (node (lf 9150418326558640242840) (lf 3522847) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 1204243) (lf 13893189774) (lf 3539325) (lf 1204243)) (node (lf 1368227) (lf 123160135106716) (lf 16643981347) (lf 1368227)) (node (lf 132504104607913) (lf 1666395641519816754) (lf 13825294414) (lf 132504104607913)) (node (lf 12685058205) (lf 3522881) (lf 12685058205) (lf 12685058205))) (node (node (lf 1237015) (lf 14832804051) (lf 10940022812) (lf 1237015)) (node (lf 96218610196615) (lf 1941733) (lf 136351119769646) (lf 96218610196615)) (node (lf 16443187381) (lf 1693419988130267192) (lf 1015898) (lf 16443187381)) (node (lf 106115221553312) (lf 3391835) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 10134610055) (lf 118211393167559) (lf 3441003) (lf 10134610055)) (node (lf 119307817394327) (lf 66526426882073) (lf 1597470) (lf 119307817394327)) (node (lf 11745452171) (lf 132506789404841) (lf 117660629778496) (lf 11745452171)) (node (lf 136901614297269) (lf 3482023) (lf 933994) (lf 136901614297269))) (node (node (lf 13624270987) (lf 112163810721930) (lf 3408249) (lf 13624270987)) (node (lf 8117414157133615939732) (lf 1558296054712647754) (lf 12885426211) (lf 8117414157133615939732)) (node (lf 96218744414351) (lf 68726792478765) (lf 15436636262) (lf 96218744414351)) (node (lf 1548459) (lf 3162411) (lf 1548459) (lf 1548459))) (node (node (lf 10403111059) (lf 794703) (lf 95667712540696) (lf 10403111059)) (node (lf 10773348927599370633250) (lf 193520556802136) (lf 105564793733166) (lf 10773348927599370633250)) (node (lf 12282405043) (lf 68727597867123) (lf 123159664394326) (lf 12282405043)) (node (lf 532511) (lf 3293509) (lf 532511) (lf 532511))) (node (node (lf 47832447000599) (lf 16443482325) (lf 13087506460) (lf 47832447000599)) (node (lf 100617059360903) (lf 1612345848116297798) (lf 13087719478) (lf 100617059360903)) (node (lf 3691405335) (lf 136904835801273) (lf 131956428636256) (lf 3691405335)) (node (lf 1663171) (lf 3539291) (lf 1663171) (lf 1663171)))) (node (node (node (lf 13355901063) (lf 118211393151111) (lf 3375473) (lf 13355901063)) (node (lf 1269787) (lf 123709622509769) (lf 15033171998) (lf 1269787)) (node (lf 7315234859) (lf 132506789159081) (lf 15369502784) (lf 7315234859)) (node (lf 101717107875993) (lf 3522841) (lf 136355548954736) (lf 101717107875993))) (node (node (lf 112160656171146) (lf 14832738507) (lf 3539321) (lf 112160656171146)) (node (lf 123708011454621) (lf 1810525) (lf 14362632278) (lf 123708011454621)) (node (lf 96768768655502) (lf 1974385) (lf 1597554) (lf 96768768655502)) (node (lf 103366039781530) (lf 3440943) (lf 103366039781530) (lf 103366039781530))) (node (node (lf 14161240211) (lf 1728595) (lf 117657945423896) (lf 14161240211)) (node (lf 1482921) (lf 63229100089443) (lf 11677679662) (lf 1482921)) (node (lf 819754100241744018) (lf 68727597867093) (lf 14362312790) (lf 819754100241744018)) (node (lf 1581121) (lf 3457359) (lf 1581121) (lf 1581121))) (node (node (lf 118207768879251) (lf 1540279456911474710) (lf 15369207836) (lf 118207768879251)) (node (lf 8486285992611741450374) (lf 128108608413863) (lf 123157516910646) (lf 8486285992611741450374)) (node (lf 100617327796375) (lf 136904768684216) (lf 15436914790) (lf 100617327796375)) (node (lf 1646787) (lf 3440993) (lf 1646787) (lf 1646787))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2d4c451080d 0xe5c21e45ab806a 0xf3a21ec40d06de 0x10ec1d643cf8732) (w 0x10ec21c43ad8816 0x10e421d84228817 0x10e421d83fe8b5b 0x16c6186836c8b5f)) (q (w 0x16ce1ca843906e1 0xbdc2dac5a90869 0x12a22dbc30d0b62 0xe5c20645b984ba) (w 0xbe22ddc2fd081b 0x83c126443d887a 0x16fe10e824c8b7b 0x107a2e0c1090649))) (q (q (w 0xcc12745c388a2 0xebe1cc83ae8b8b 0x171e2cf825d0af5 0x172604080f7030d) (w 0x124a2e5c25d0a49 0xc8a279c4f303b6 0xd022e6c22705fe 0xccc18683730b5a)) (q (w 0x174607c83028b9f 0xff22e9c1a501d1 0x522eac445088e 0x110a297c52f097e) (w 0x100c200439b8736 0x6b415583808803 0xe0617682f10b0e 0xfb22ebc14f03dd)))) (q (q (q (w 0x17661fd83ed88a2 0x130629884c10029 0x52298c3ed0885 0x522a2c4d30a8a) (w 0x5225cc5130972 0xf62261c4c30a66 0x14ce1da81fd0726 0xf922e9c1a90ba5)) (q (w 0x11441f043e58876 0xea22edc43507c3 0x12d400a43a98b86 0xe641e045c389ee) (w 0xf060a181ec8733 0x13fc27d82930a19 0x177e22384448bbb 0x17860e4814701d1))) (q (q (w 0x49428184b509aa 0x12fc2f084dc8bc7 0x3a22f0c1250ab2 0x162426984f10286) (w 0x12d40e585d28bcb 0x51c27844b58a06 0x12fc07445d38bca 0x134c07444bf8ab2)) (q (w 0xe4c1da44d38b12 0x10c0a0439381ae 0xcc0a043b5822e 0x17960e984908ab3) (w 0x179e06780d30311 0x17a60fa81f9051d 0x11922f5c14b03d1 0x111c1f7446585be))))) (q (q (q (q (w 0x12722f7c3e30bdb 0xf9a2f8c4ab04c6 0x43407445f3881a 0x4941be837f02e2) (w 0x33c06981828beb 0xdac15583810bea 0x66c06081eb03de 0x93401b80468703)) (q (w 0x7d4111404784a2 0x8ce119824e8beb 0x502183c0f9060d 0x88c01e85f781f2) (w 0x17e60218251049e 0xed624b83b50029 0x17ee28c82630a4d 0x17f624981d5091d))) (q (q (w 0x17f40eb81dd09ad 0x7d40fd83088bfb 0x180618682fa8bff 0x12c625884d90029) (w 0x179e2f485e70029 0x12f629684bd0029 0x14b625582df094d 0x180e02181170279)) (q (w 0x3fa302c1450695 0x4241a540ff819e 0xbb4178837a8c0f 0x1f40ae81848c13) (w 0x1836114834a8c17 0x15821cbc3970849 0x109623e857d0592 0xd2a209c4510825)))) (q (q (q (w 0x38c0d7447d8616 0x10ec21641af81ba 0x183e2288428885b 0xd2a308c3310691) (w 0x183c20f4613821e 0xe6e1cd84288c2b 0x1122214c43506e5 0xe5621c8387072a)) (q (w 0x94230bc2ef0679 0x177c21b4619803e 0xdbc30ec3830c37 0xe2e220838a8c3f) (w 0xdc2310c35906e1 0xd5c25646238536 0x189e223842a8c4b 0x1022314c60f0869))) (q (q (w 0xbf4215c42b088e 0x1894257462b86a6 0x16ce2d984488c4b 0x942316c5df0841) (w 0x634311462f8042 0x18c616583828c47 0x1542319c2590aed 0x15262a4863584ba)) (q (w 0x4f220cc4270831 0x4f2091c123024a 0x111c20a4637820a 0x18e61998388882b) (w 0xa2c10b829d0419 0x85c146463b851e 0x9bc16c463d853e 0x18ec106826d0c7f)))))) (q (q (q (q (q (w 0x964292463b8c7a 0x190610e82528c7b 0xbf2061c0c305b5 0xde4294464385be) (w 0xc8a322c35506ae 0x191e1a28349021a 0x832324c28f0a2d 0xa3a325c29d053e)) (q (w 0xaa4106464d843e 0xd3431483708553 0x194606e81b08c9f 0xde41bf816f06d1) (w 0x194e14b837082df 0xc8232ac24f0a29 0xde61bc837d021e 0x115622e84550029))) (q (q (w 0x11760f7816b03d9 0x7f4000838b07a5 0x19432bc0230717 0x52033c09300ce) (w 0xab416e40d981b2 0x35a32cc2050412 0x82416845338a66 0x96427542cf859e)) (q (w 0x2c232dc4db05a3 0x111c1d543a38746 0x70c05083a28757 0xcf6121833c8747) (w 0xca232ec26309f5 0x2f40f5465f8666 0xeae1d583ee8cc3 0xaea154c2a70551)))) (q (q (q (w 0xd021f7c22f0142 0x11462288663883e 0x11a31bc6370281 0x1712332c2510032) (w 0x176416b45c58076 0x95c27046678572 0xf661ec81fc8cd3 0x111422383fd05ad)) (q (w 0x111e0e68660888b 0xfa226ac1db09a9 0x114420343e98806 0x109c1ef824a880f) (w 0xa1c00f828a87bf 0x93c00d824c884f 0x87c00b825288a3 0x43c0f7421f8c9a))) (q (q (w 0x19ae06081ea8c9b 0x19b621c843b07e1 0xa1a337c29105b1 0x88a338c20f0522) (w 0xde2111c24d08a2 0xa8416c44518542 0x61400e80fe8ce7 0x96426d46758306)) (q (w 0x13ac12e84e08cef 0x101422083d28cf3 0xc3417b43d383fa 0xffc1f2827e880b) (w 0x19f607a83028cf7 0xe0a1eac3d503f9 0x1704184467f8c5a 0x6740c345c18602))))) (q (q (q (q (w 0x1a0e0ce84d68d03 0xaba342c1090641 0x1a1e143828f0106 0xfd20fec3d703f9) (w 0x3042fe43d78806 0xb141ff82d687eb 0x139c20284ea8d13 0x135626a848e8d17)) (q (w 0x10e621c843b0d11 0xb7221dc1c103d1 0x87414346898522 0x1a3e07582f88d1b) (w 0xd92348c19d06f9 0xbc41b4436585e2 0xb8e06a82e286d3 0x9a20afc0d302bd))) (q (q (w 0x34408c426983f2 0x9ae0fc826a8233 0x1732080c0cf0201 0x7d411045cd85da) (w 0xbc617883668443 0x8d211bc1f7046d 0xbb419041f783ee 0xc861768324846b)) (q (w 0xc8a192c2ef0675 0x77c2fe432385da 0x32e06581548677 0xb82089c0c90225) (w 0x66c25a40cd819a 0xb8624683b482ab 0x18ea1b3c00f0bf1 0xe3c00043b58bd2)))) (q (q (q (w 0xe461c88000871f 0x35a000c38d0001 0xecc06b438d8762 0xe76201839c81af) (w 0xe7a1d2c4030749 0xf441d3439f87a2 0xec622083b6874f 0x21d9c43307a9)) (q (w 0xfe41c74001883a 0x7f61fc81fc871f 0xe421dbc3c70789 0x33c00a4391878e) (w 0x36e06d8014819f 0x5206ac0d50029 0x34c00a40d181a2 0xf16246801481a7))) (q (q (w 0x521e3c4c50029 0x132400a43d1899a 0xfe6237801487ab 0x52201c4d10029) (w 0x1c0744015898e 0x3600680e8800f 0x3a2008c01101d1 0x7cc06640e98976)) (q (w 0xbac17140cd85ca 0xb8e08485cc83e7 0x3a206ac1fb01a9 0x125c1e240e98a6a) (w 0xf1e29b83c6878b 0xf521e8c53f07a1 0x11dc1fc43d58a76 0x100e2a1840287f3))))))) (q (q (q (q (q (q (w 0xd9a00ac5390029 0xfd422b43678006 0x17b41ed441d852e 0x374191834a87b7) (w 0x10ce32386170252 0x1106006800701a5 0x2c2237c2bf05b5 0x14ca23bc44f074e)) (q (w 0x176c13f43118622 0xf7c1f9448d86e2 0x93401b823687bf 0x4a430b403784a2) (w 0x14ca25ac3450696 0xb241f743138626 0x131631683848977 0x8ac11785bf09b5))) (q (q (w 0x4400384b0898f 0x5dc1a844c9801a 0xe6c1c141778506 0xd5c16f8333069a) (w 0xf6e1ed82b6899b 0xe0c268c5df0811 0x14d616f83330d16 0x9fa298c5310571)) (q (w 0x1cc29bc2b90bde 0x123229cc263052e 0xf5c207448d80ee 0x8bc10882f7056e) (w 0x133626684e88a77 0x139c27583570a69 0x1374143820f09d2 0x13ac27384cd04c6)))) (q (q (q (w 0xf8420e827c899b 0x17041c1820f0886 0x98c27481f30666 0x13bc1ab84e509b2) (w 0x196a20ec4eb09da 0x133420e84dd0d1a 0xafc27684ef05ba 0x13c426f826f04e6)) (q (w 0x107626c84e5041a 0x12d419e80dd0645 0xcf620e84e50c8e 0xadc1a683270705) (w 0xfb430783278bbe 0x13361ab8435086e 0xe8c05083ed0571 0x115c06084d7091e))) (q (q (w 0xc2c266836d052e 0x98c27482dd096a 0x11c413982bf09ba 0x13bc1ab84df059a) (w 0x139410684f109da 0x12ea1d1c41d09b2 0x13a4117848f07be 0x1a3414384db041e)) (q (w 0x9bc139833d0746 0x13c426f82cd08e2 0x9be26c84e5041a 0xb3622783cf03c1) (w 0xdf419d868309a9 0x834139827704de 0xb64137c4d909ca 0xcee050853884e7))))) (q (q (q (q (w 0xb6a19ec019019d 0x634246426f84de 0xe561ca83708747 0xf3e1ab82c90386) (w 0xcea20ec6270699 0x11c4247848d8592 0xfd422b85fd017e 0x135e086864c899b)) (q (w 0x542266c4cd09e1 0x14d60f781eb024a 0x137a29fc153069d 0xa7426e826f099a) (w 0x1364272820d04e6 0x7b2137c4ed09de 0x13360a6829d8396 0x12ec1d5c3ab0175))) (q (q (w 0x173610882f68a87 0x83413782a704e5 0xae2137c4d909ca 0x1982139c0a10592) (w 0x83c14742a78336 0x17a605f85fc89b3 0xe0a264c4e50991 0x16c13445f98666)) (q (w 0xca2316c28d050e 0xe1a11dc23d0476 0xd5c2fc423d888a 0xc2411383028bf3) (w 0x193633d82d68c77 0x86e103821b0c59 0x26c04e805500d9 0x1b60ce81e880ab)))) (q (q (q (w 0xdf204ec5d50711 0xc6c10645d58522 0x19861b4837c8cb7 0xe361c683b10225) (w 0xda21d8c15d0311 0x824137467b82e2 0x8fc3394683840e 0x8d406f83688d17)) (q (w 0xb5c2ec82ba8d27 0x3361e980cc8bb3 0x16f21e9c1cb03d1 0x8ac12646958456) (w 0x9f434a82b68d2f 0x8d234cc3e107da 0x874180469b821a 0x3fa34fc4e70d3b))) (q (q (w 0x18b2350c31d062a 0xe1a10bc207042e 0x16bc16b46a386ae 0x1a6613186988b5f) (w 0x12d21e1c3c30195 0x9b413444b58616 0xa3402d868c8d4b 0x8a42e046a7843a)) (q (w 0xfa421846a98602 0x86610c82508d57 0x9f2356c26304fd 0x19b41b746af84c6) (w 0xd5c13183a28cdb 0xadc2f782828747 0x1ac60a981828bdf 0x7aa1dbc3b707b1)))))) (q (q (q (q (q (w 0x10741f146b38392 0xb2c04e82d6883b 0x1ad613a8368813b 0xb2c11e46b786f6) (w 0x37c0718150847b 0x1aee08281508d73 0x13521cac3570729 0x16c06746bd8336)) (q (w 0x95c27c405b803a 0x96427c46bf89fe 0x1b0e12b84fe8d83 0x170a362c29b0a19) (w 0x1b1e2818011001a 0x199a364c3570699 0x1c36346cb858e 0xd2c084813a8d8f))) (q (q (w 0x1b3e0a2813c8d9b 0x1b4631b81010281 0x10dc2ef86110705 0x10a61f084288c23) (w 0xbea363c5030d8d 0x4022dac3730b6a 0x102c2d846d38212 0x3c6078813a8dab)) (q (w 0x1b5e0e581c90d8d 0x1b660d281a90d8d 0x12a436dc25d093d 0x5bc34983788dbb) (w 0x1a4e215834c86f3 0x16c14646df85fa 0x5141a446e1850e 0x10ae215834e8dc7)))) (q (q (q (w 0x18a62d886290699 0xa32203c40705f1 0x16406946e58d4a 0xa2c11282208dcf) (w 0x102c1b74225851e 0x1bae18a86d28dd3 0x1b42376c0f9030d 0x944127821d007a)) (q (w 0x1bc610e83088ddf 0xd02379c20f05f9 0xdf41858355098a 0x18242c346f586fe) (w 0xbb434e857e8def 0x5341e946f985d6 0x8a4113828c8df7 0xcbc20a84088dfb))) (q (q (w 0x11dc1c446ff85fa 0x6400d83088713 0x8740f983088e03 0xabe157828a8e07) (w 0xe12382c36906f5 0x16cc2fc461b8c36 0x1c1e0f983028b67 0x32384c2270be9)) (q (w 0x764248470b825a 0xe3c1dd470d83ba 0x1c1e8438f8226 0x1a1ddc585001a) (w 0x1102387c1470286 0xf02388c1470286 0x55427f86d90182 0x420aac19b03b6))))) (q (q (q (q (w 0x34409d43c18946 0x33c074800d000e 0x128c36cc00d000e 0x6a40d2871381d2) (w 0x1b6607486d88e2b 0xf040ec87150991 0x6a40cd86c703b6 0x1c26041d9834a)) (q (w 0xd242844715801a 0x30414e471784b2 0x76c38941d983b2 0x1b1c0ed83c10d8e) (w 0xb5c2008430853b 0x126c2f8829306a2 0xb2c31280610516 0x54c25784ab02be))) (q (q (w 0x199a1e0c4ad037e 0xb242f887138526 0x1a9c24e849b095e 0x40401983c50092) (w 0x27c09e813b0032 0x127c256846d0782 0xcc19e43c1822a 0x45419ec13d0276)) (q (w 0x199a38cc1db09ee 0x1c6e27d85dd04c6 0xa2c287850b058a 0x27c38c805f09fa) (w 0xa2c38d471983b6 0x13f416580610142 0x6fc287850b02be 0x76c0aa84730e32)))) (q (q (q (w 0x25405e80990782 0xa740e5811503da 0x6a40d681a50336 0x1c3435e406183b2) (w 0xf12030c0610336 0x128c387800d0022 0x66c0a186c703b6 0x18603081a9034a)) (q (w 0x6fa04ac70d09a9 0x18404a409982be 0x4436c40618336 0x13cc0eb85e482ab) (w 0x69612c849882bf 0xa760a081d9808a 0x128c003800d0789 0x76417081a48783))) (q (q (w 0x12a40bc81d98282 0xf040908145037e 0x57409081be89ab 0x135625184d50022) (w 0xf0625180110781 0x70c16482cd0c71 0xf1407b829c859b 0x1274166846d0156)) (q (w 0x11b214ec4af094e 0x129c24e80a9059a 0x12a414e84af09e7 0x484092814509aa) (w 0xa7226ac3c10316 0xf0408a81bf09e6 0x96c19980cc853b 0xdbc1a0862506be)))))))) (q (q (q (q (q (q (q (w 0x16a4205839705f2 0x7841e483cb079a 0x128424a829d0382 0x3e4252830d01d6) (w 0x12b41e081150276 0x14b4312843c819b 0x12ba0f0c4ad0956 0x17c415c40cd819a)) (q (w 0x110c14583ed0936 0xb240e183850522 0x12742368625079e 0xcf4054805f0956) (w 0xcc409581bf013e 0x12bc06684a90692 0x135409d817d02f2 0x45425684970316))) (q (q (w 0x186c1b740cd8782 0x17f40668492853b 0x57c0cf81a3032a 0x4425c40cd80c2) (w 0x45408b80070793 0x96428a43cb8a3e 0x1c00683c8879b 0x51419e43c98a3e)) (q (w 0x3dc0408188879f 0x112418686e8887b 0xb2407c83830a42 0x2ac01984750282) (w 0x14640dd843d0972 0x148c199852706ae 0x11402184b8887b 0x5e40a082590a2a)))) (q (q (q (w 0x14a40c5843d037e 0x67c2fe83cb0346 0x184295815f032a 0x6fa21ec0cd03ae) (w 0xf3c24bc13b02f2 0x144c21e8525028a 0x75c1e485fd0796 0x57c0ca819f019a)) (q (w 0x83c324443d80c2 0x16a413982fd04c6 0x1b8a26ac1d707da 0x17e41c185250662) (w 0x148416f84d50886 0x3ac07c83570592 0x148c293851908ea 0x6fc02f80a90312))) (q (q (w 0x14a421e807d02ba 0xf242fe83cb0346 0x14ac0af8195033e 0x10f606681d700c2) (w 0x1494199830d0539 0x3e41ab85210692 0x14a409d85230a4e 0x10f40e081250256)) (q (w 0x75c1e583c90a56 0x6540d1819f019a 0x1840c585fd02be 0x33612b851a80c3) (w 0x1b7a0cac1b70275 0xdc20cfc21104c6 0x84428b41a38b5e 0x41c09d429d8a42))))) (q (q (q (q (w 0x98c389443d8216 0x154c12c859e89ab 0x42c083813889e7 0x179612b86348b5f) (w 0x122616282c70911 0xc8a30dc0f70281 0x3dc0c446358dfa 0x69c0d580068c93)) (q (w 0x15242f286328d7b 0x1a9c1bb869c8a93 0x1a9e0dc81888c67 0x6c36cc6e5051d) (w 0x82413482ae8dcb 0xf6c12542af840a 0x1ba61ab84ec87b7 0x122423d82cb0add))) (q (q (w 0xa6c1ab81a288f7 0x15be08c81be8913 0x14da1d1c2970745 0x262386c2c904c6) (w 0xaea389c1bf00b2 0x178c0f743df87be 0x116403085e383d6 0x1840f7815e8e33)) (q (w 0x50c35983c08e37 0x114c030871b028e 0x1c62359c15f012a 0x4bc0af86b303b6) (w 0x6dc21e46b3812a 0x170c0ed83c48e33 0xf040ed86c68e37 0x2dc12280408d8f)))) (q (q (q (w 0x81c1694041816a 0x11ec21240b5840a 0x2d605a82da816f 0x91624f81db09fd) (w 0x109628481db0951 0x57a284c25d0489 0x18940d1471d83da 0x1c7e25684ab0536)) (q (w 0x7ba390c2c909f9 0x72436380950e32 0x1c760af871d0396 0x10600580a90081) (w 0x129c24e82c90bf1 0x127a391c4370bbe 0x1c8c31183710d12 0x12ac312804108da))) (q (q (w 0x62c0d3816d095a 0x7ac25781c90286 0x7240a584250d66 0x12440a181470d8e) (w 0x188e04a815f0e3a 0xc34148868d0a09 0xd041b8825f09f2 0xe5c20582730976)) (q (w 0x110c225844907da 0xb2429c838309f6 0x141c27e83330142 0x104285847306ae) (w 0x62c0d3816d0a1a 0x143c0e484250d66 0x51c363862303b6 0x57c38e81430296)))))) (q (q (q (q (q (w 0x188c0ed85e3012a 0x1060af8095025e 0x57c04a812f0bc5 0xafc2d9462383b6) (w 0xd5c16e82db0522 0x142c12e84ff05b7 0x69c286818b0a0e 0x2540af814b084a)) (q (w 0x7b431181db0a1e 0x1b0216ec15f0392 0x4fc08b80d1008a 0x109427b8041087a) (w 0x1b5c083810f0696 0x76c04a815f03da 0x57c04a812f0bc6 0x51c363404183b6))) (q (q (w 0x25416e80410286 0xb6c255404182be 0x129c12e849f0316 0x7ac0d384ad095e) (w 0x50c0a386c70392 0x2540af814b084a 0x109c04442dd8082 0x1c641e044278516)) (q (w 0x7b40f781cb0392 0x2540af804105ba 0x5c00e813e85bb 0x5240a283c089ef) (w 0xdf411486848b67 0x1a141bf45e386f6 0x178c1b48275040e 0x1a1617c84a48c47)))) (q (q (q (w 0xd02344c1330305 0x95c24c46b3861a 0x5942f580948e33 0x8bc24e416582ae) (w 0x1c8e1a484a88e3b 0x110c1f0860f02ed 0x1a4c17b41778706 0x43c114832085ef)) (q (w 0x964254469386ee 0x9601285328e4b 0xa44149837f0959 0x1ca60ce83d28e4f) (w 0x88c2fa823f006d 0x1cae0ce81828447 0x11622f7c2630bdd 0xd22396c50d052e))) (q (q (w 0x6741bf472f8256 0xa4c14b84608e63 0x11a414a857a88c3 0xa6c22f429588c2) (w 0x5fc0a0445f8aae 0xa5422f855c88c3 0x117e2f3852e852b 0xe122f3c0850789)) (q (w 0x3dc045439b8736 0x1cd620682f88e67 0x134417c4737885e 0x1ce601a813a89a3) (w 0x4fa377c0430ddd 0x5341e047398e72 0x69c1e0473b829e 0x17cc17c473d8356))))) (q (q (q (q (w 0x60c03780eb0d5a 0xa441858377030a 0x60a39fc15f0a5a 0x65404a4741836a) (w 0x1aac1a947438e82 0x4fa355c2630d5a 0x9423a2c10d0212 0x8dc12747478e12)) (q (w 0x76c2534749840a 0x6b60d6866a8e97 0xa1e143822706fd 0x64c0aa8115092d) (w 0xa0a24bc1e90332 0xb7c13182fd0be6 0xd3414b84648be7 0x110c1f0860f0d5a))) (q (q (w 0x119613183570d46 0x16a0f9c1fb03e5 0x44220405b83f2 0x1106043864883f7) (w 0x1bba143c2a3050d 0x3241c746498006 0x178e30485e2871f 0xc42335c0130e05)) (q (w 0xc02642e785ce 0x3a40fd404b8096 0x7ee1518216809b 0xf4a0b2c16702c9) (w 0x1b2a0b3c129035e 0xbfc369421784c6 0x55426442a38042 0xd2c1a482ed0256)))) (q (q (q (w 0x1b2e0c981e88623 0x1bbe0cc819302a9 0x1352381c2050c2d 0x64c264474d858a) (w 0xbbc1a3474f8332 0x88414642ed85da 0x4ae09586e285df 0xc8a371c017030d)) (q (w 0x3e42f147038e06 0xc0c31d83208ea3 0x153612c854c8643 0xa022a9c2590aa5) (w 0xc342d342818852 0x1d3c0f544298b26 0x1d4e0f983008c77 0xdea3aac1050e81))) (q (q (w 0xb1c2ec4757862a 0x11402183c48bb3 0x1d6e33f83408eb3 0x60a30cc0450c31) (w 0x5a40c2475d8dce 0xdec256475f86f6 0x168a3b0c30b061a 0xf1a2c7c58f061a)) (q (w 0x50c387800d0022 0x14840c9870f828e 0x4420147638afe 0x1d962c38007001a) (w 0x42c0a18193033a 0x156c1ab855e8ecf 0x157e117832e8ab7 0x3e4252847d03c1))))))) (q (q (q (q (q (q (w 0x67408a813b01d6 0x52c176818b0dde 0x4ec0d9818088fb 0xf4c0e4815501da) (w 0x52c176847d0bd6 0x52c0ca85ea8ed3 0xf4c0e481550c0e 0x1dae0a582ed0bd6)) (q (w 0x4ea38cc6030e31 0x6be08a81af0dd6 0x12bc24e82c50e3d 0x1c7e0d7834a8dd7) (w 0x114c0c586eb0e7a 0x1db6122814b00c2 0x38c08a83cf0131 0x1baa3b7c009000a))) (q (q (w 0x62c3b6876f0e7a 0x9140f1806108a6 0x1c7e3b7871e8edb 0x1894164861106dd) (w 0x12bc25684ab093a 0x62c308c34b0616 0x1c7c39e80bf08da 0x1da403081e30eda)) (q (w 0x1bba38fc76b0296 0xbb416e81ef099a 0x1cf430847698296 0x2fc236814b0316) (w 0x18463b4847d0eda 0x1dbc38980570111 0x11f430880e3022a 0x1da438f806103c6)))) (q (q (q (w 0x18460db86cc88fb 0x4223ec47d0ed5 0x125c0e581c90c22 0x185a366c14b05da) (w 0x15c36642418482 0x17ac30886d68c2f 0x187a366c14b0c23 0x143c286872106ae)) (q (w 0x6bc363850b034e 0xcc4366818b021e 0x52c1a583490616 0x13dc060847d03b6) (w 0x27230fc6170296 0x1b5c287831d0bba 0x18403f85eb0382 0x1b1404e407f89fe))) (q (q (w 0x70436b850f063a 0x122428645dd8bd6 0x69c287847b0913 0x43c0d786c70a16) (w 0x1fc22c85dd0316 0x13fc1a583490662 0x11f40ed84730c3e 0x1fe30b814b09ee)) (q (w 0xb1436381a70911 0xd2c28784fd021e 0x13fc0c5850b022a 0x2fc2f581bf08b2) (w 0x185c03f81cd017a 0x15c23e81db0296 0x4ac377407f80b2 0xbb40f781ed0082))))) (q (q (q (q (w 0x45409d40418296 0x52c17686ef02fa 0x6bc09585ea835f 0xc5c10084328257) (w 0xd2c06c831f063a 0x7240aa80ed0e72 0xbb40d785eb0256 0x10403f814b09ee)) (q (w 0x30435f412b88fa 0x4ac2e180890c06 0x76c0a584f700fe 0x184203fc47d0082) (w 0x52c23e81db00c2 0x6560a581948257 0x3bc0ca86130bd5 0x1b6427d40ef8296))) (q (q (w 0x13f20cac0050e5a 0x1c5a0d7c507045e 0x104c0d7832d0662 0xc2c0ca8373086a) (w 0x44400d85070696 0x62c03f813b027e 0xbb43b786bd0a1a 0x1b5c2f5812b0296)) (q (w 0x6e23e81db01de 0x6560a587030691 0x6c07d814b0696 0x52c176876f0d7a) (w 0x76c07786d70bd6 0x864191401b88fa 0x11409f80fb0696 0x1dbc35e801b09f2)))) (q (q (q (w 0xbb407786d70bd6 0x6e23e81db0296 0x3be09f82e304a1 0x9fc04f825f00c5) (w 0x10d41d783e10176 0x1cb40398373087e 0x3bc09b866b09f6 0x1fc1a5830b032a)) (q (w 0x5b40b2812b08b2 0x440d3850d0316 0x45c38d814b05da 0x1b5c2f581150036) (w 0x1b32077c47d03b6 0x52c077834b021e 0x12ea077c47d03b6 0x143c27e83570cda))) (q (q (w 0x14340c5850b03b6 0x40436b83150bd6 0x52c024813f0e8a 0x11f40ed84f90036) (w 0x11f40ed84730616 0x45c283814b0696 0x3ee23e81db01de 0x13e407d80bf0d85)) (q (w 0x11f40ed804101de 0x2640b281be8083 0x902077c00b0066 0x1b4c18a824d02ce) (w 0x52c1a583490546 0x3bc30386d681f7 0x4f409d847d03b6 0x3ec024814b0082)))))) (q (q (q (q (q (w 0x52c020813b027a 0xc4200dc01b0256 0x1060a5812f0392 0xc8c1718205006d) (w 0x3b40a5804100da 0xcc024403781f2 0xbb40208037092e 0xde07b80ed0296)) (q (w 0x1061e8874d0a89 0x4ec09e80370695 0x55201bc14b0036 0x602077c1cb0392) (w 0x17ac0d980ef01da 0xbb401b81150dde 0x6e00d807f0296 0x19ea01bc14d0e51))) (q (q (w 0x1b4398837b04ea 0x13403fc14f063a 0xdc0ce860902ca 0x1322077c01b012a) (w 0xdc07dc73b03ba 0x74350834b029e 0x67407781850306 0x15ba095c01b012a)) (q (w 0x1d4a0b3c00b00ae 0x25c0b3808b050a 0x3fc09581c903d6 0x1a84398834b029e) (w 0x3bc0c28183003a 0x6c04a819d006e 0x4ae0ee83c481df 0x1a0c13b80b90189)))) (q (q (q (w 0x3120b9c17306ca 0x19a2034c68300d2 0x5d4034806b0bd2 0x1a60ee84db02e6) (w 0x5ce14c81910a65 0xd14185836d06de 0xcb41988337066a 0xef41df84150816)) (q (w 0x1274312822f0262 0x12bc22984a7095a 0x128424784ab0932 0x190403484950916) (w 0x16ac01e80390062 0x22c07581610222 0x7407f80e302ce 0x37c04a8183030a))) (q (q (w 0xdbc08f81728063 0xc2c098838306da 0xc041cc840b0886 0xfdc1f883ed04aa) (w 0xb241ef82bb041e 0x12742368625045e 0x12bc22984a7095a 0x128424784ab0932)) (q (w 0x1a60f984950916 0x1a0c035836502e9 0x1904062806903ba 0x27c019803b0156) (w 0x3ac0b08031037e 0x59c04580df01fe 0x6140c1801d01c6 0x4ac2584031812a))))) (q (q (q (q (w 0x7ac077803080d3 0x59c0c1801d00d2 0x72404a8193030a 0xc600d80e302ca) (w 0x138426e80a109a9 0x13b427784df08e2 0xa4c326406b83ba 0x127424f849b04c6)) (q (w 0x2dc03584ab095a 0xc41fa8083017a 0x594077818500de 0x2540c981c903d6) (w 0x20c0c240318036 0x5340a780fa80d7 0xf0205bc0310036 0x3fe3a780fb83ba))) (q (q (w 0x2540f784cd0332 0x4ae05b80310036 0xc400d80ff0129 0x9bc30682d881ff) (w 0x1a0c1a4833905a6 0x13c2098c1dd017e 0xd2c18583730872 0x62c09884e10536)) (q (w 0x77422b84df09de 0x2dc077801b00c2 0xdba098c0ff0256 0xe0c224840b096a) (w 0x12bc25684ab0c4a 0xcc419c84af0592 0x2dc05f846d0692 0x3bc07f812b0316)))) (q (q (q (w 0x127a07fc131093a 0x4c422980ff0dd6 0x3be077818b00c2 0x3bc1e980fb0991) (w 0xc605b80310036 0x7a41a581090e85 0x6c04a80310332 0x774273401b816e)) (q (w 0x7742784031894a 0xfd424f40b7895e 0x3be14b829308a6 0x3ee14d82cb0345) (w 0x136c185830d0d3d 0xfb420583ef06de 0xe0c26e84430892 0xccc16480a10a72))) (q (q (w 0x3fe27481f309be 0x13aa095c31306dd 0x123c05b801b01fe 0x3fe27680bf08e2) (w 0x13ac27482db09d9 0x3fe05b80ff0036 0x13b4148846f0729 0x7040e481cd00aa)) (q (w 0x1a0c03083f503d6 0x15407f845680ab 0xea405d4055816e 0xb24185875a81ff) (w 0xda426f833306f6 0x7ac05f847109d2 0x1a0c27580e30396 0x4343824131833a))))))))) (q (q (q (q (q (q (q (q (w 0x4c40a8814d81be 0x1c32098c19d0d06 0x1d020a7c4df0142 0x1a0c1b4837b0212) (w 0x72426481c9033a 0x4c6098806d0e52 0xe120a8c3ad0175 0x59619982df09a2)) (q (w 0x3d4018830d09d2 0x25405b84eb01d6 0x1d0427681c109de 0x7a41e981c90992) (w 0x4c427780550316 0x5ce00d8095016e 0x4940e487550991 0xaea0c8c09502eb))) (q (q (w 0x110c26e83ed098e 0x28416483830a72 0x13a427684df0666 0x6440f580bf08e2) (w 0x13bc247801b09d6 0xfd40ba81ea8323 0x5d604a819108ae 0x6461a682b10bf1)) (q (w 0x104c30785df0652 0xb7c1a0841f0842 0xc3427484df0666 0x5cc0ba803109da) (w 0x4c427780550316 0x2dc00d84eb012a 0x7b40e5874e8063 0x1ba4277405583de)))) (q (q (q (w 0x4c20b9c19d0263 0x1540b98535029a 0x1374039814e80ab 0x13bc34882910542) (w 0x2fc238835506ae 0x1a0c02a80c108ae 0x2dc247803109da 0x1622018c01b012a)) (q (w 0x1562c3858506ae 0x100c2a283570775 0x154003800d0022 0x1c4118838e816f) (w 0x105405d82bb0656 0x103c20483af07ae 0xfc09640718822 0x7f411c803f864a))) (q (q (w 0x1c417c830f01ae 0xccc164859105be 0x16642b680eb01f2 0x5740df809f0276) (w 0x45408d8403009e 0x121c2a084cf0b3e 0x72c0a1849681af 0x3c005833c825b)) (q (w 0xd841af80248263 0x14f426585a308ce 0x35c234402585d2 0x18941ab835b06ba) (w 0x3dc01f8239004a 0xba4030801b0276 0x4c40f680bf0236 0x72c08a8055025a))))) (q (q (q (q (w 0x6740cc80b70286 0x156a012c0310326 0xdcc03982910516 0x16a41d784350176) (w 0x166c16f82f90822 0x5f402f84290b26 0x4ec2a280eb01f2 0x169c04f818b008a)) (q (w 0x35e030846b0b4a 0x168406b82590aa9 0x4c409e8025095e 0x2dc0a18115025a) (w 0x6740c9801b00aa 0xcf2012c0310332 0x4f402480050012 0x454072812d0262))) (q (q (w 0x187206bc0310286 0x15ac1b783330592 0x163c2cb85a5090a 0x12020a6c59d0b46) (w 0x16d40a7c5650592 0xa44156828f041e 0xaea0b9c2bf05b2 0x162c2b386010d2a)) (q (w 0x10d42d483ed0bf2 0x53a0bac4370bbe 0x88a0a7c173061a 0x5d20b9c2d90516) (w 0x190c2ca414f829e 0x53c2c941758b1a 0x10d42d481750c02 0x1c417e414f86e2)))) (q (q (q (w 0x15b416482df0666 0x11a424385910b32 0x12b42cf85410b4e 0xab4147820f029e) (w 0x17c0a681730522 0x82410080ad009e 0x3e40be803f040a 0x35c022813b01d6)) (q (w 0x4f404f8131017e 0x72c08a812d03da 0x6c072811b0286 0xc40ce80610316) (w 0x1d9c3774071804a 0x197a06bc19d0b0e 0x104c30785df0322 0xb7c1b78435086e))) (q (q (w 0x158c2bf8581061a 0x46e2c185850b12 0xeec1ea82db0029 0x3400881e70ba6) (w 0x6c08d86ef000e 0x6640c980250316 0x96018807101ae 0x1c006801101a9)) (q (w 0x3e419040d585d6 0xc400d802501af 0x66403880d5033a 0x55c02640258326) (w 0x3400880ce8063 0x50c1e9407181d2 0x46e138836881ab 0x4b62d083570b39)))))) (q (q (q (q (q (w 0x71c098c4770c71 0x53e3a58506829b 0x12bc25583a30959 0x5ce0ed849d08a6) (w 0xc341a786150681 0x4741c6417585be 0x11b40ed8472823b 0x6c12e84248323)) (q (w 0x57c05f8245032b 0x7f60c881af85ba 0x76c27e4201838e 0x76c3604205893a) (w 0xb241024219834a 0x1092120c1fd0447 0x8660af801b0432 0x95628583570a19))) (q (q (w 0x9540ed86250955 0x6ac0a381e884ab 0x954345849a8357 0xadc1c180a10be2) (w 0x104c1eb84430576 0x45c19682370836 0x9040fe80950222 0x53c19982050456)) (q (w 0xab60af801b084a 0x284169c5f10935 0x1ab2171c2bb056e 0x1244255849b00ee) (w 0x1cc35642e988a6 0x76c22c850b09f6 0xb8c1f883e505d2 0x63409542eb840a)))) (q (q (q (w 0x124425584ad04c2 0x7c406482e508a6 0xadc196865f0142 0xfb4209840b0576) (w 0x9541c184430892 0xb6414882eb0d16 0x7141008239047e 0x8ac060824103fa)) (q (w 0xb740a78333040a 0x7c60af801b084a 0x110c1be82550705 0xb8c17583ed0522) (w 0x6fc0738169076a 0xec044809903ce 0x8dc001800b0c06 0xccc15681f103ee))) (q (q (w 0x254115814f040a 0x7f40e0801b084a 0xb740af80c10482 0x13e40ed84988113) (w 0x76c0b9849a8133 0x143419d84fa82e7 0x5cc24884590a16 0x96c09541f1840a)) (q (w 0x12b40c683710532 0x122c25084530922 0x30400d8425092a 0x1012095c2dd02be) (w 0x16fc107850505be 0x142c27c850d049a 0x7c409581db07de 0x11241f685a90816))))) (q (q (q (q (w 0x80412a83830886 0x30412081fd038a 0x53c19982050112 0x57c00d842505ba) (w 0x1904380871a8257 0x6c1be84510c66 0x1b1a0e2c2a102be 0xde40df8363022a)) (q (w 0x1a3400986e700ae 0x97c10f84270516 0xe0c22183ed04e6 0x22406081c506aa) (w 0x7040d5833303e6 0x7ec1508503012a 0x7f40ed82590132 0x90416e814f040a))) (q (q (w 0x4ac0af801b084a 0x10c32086d08357 0x2540d58003022e 0x109412c80990112) (w 0xae204cc15f0036 0x13ec03982630756 0x28422c850b0132 0x30412081fd03b6)) (q (w 0x26610282dd02be 0x8b4118835b0cad 0x13c03b85ef02ee 0x17c412787590b7a) (w 0xccc10280890482 0x25400d8425029e 0x114c250848b092a 0x12440af82dd0182)))) (q (q (q (w 0xde203bc0990956 0x2242df867304ee 0xa84251815f0036 0x26403b849b03f6) (w 0x10c32041778256 0x7ec0bb8451038a 0x6c04a80770936 0x4ac0f9808902be)) (q (w 0x2640d280990946 0x1de0af801b084a 0x126c252852d0b99 0x12940ed85048113) (w 0x9cc32e850a8133 0x5de0ca815e8257 0x53a03bc077048a 0x57c00d84250666))) (q (q (w 0x6ae1648388832b 0x14b416f81db0a15 0x76c28641c5829e 0x16a417c830d0ec2) (w 0xbc416483830886 0x188c0e2820504aa 0x64407080f10132 0x72c0e481cd0d8e)) (q (w 0x6c21282dd03c6 0x4ec075819502be 0x76c09540e1812a 0x8240b7829105d2) (w 0x69c36380e5007e 0x1840f9869d03e2 0x4ec0f481070202 0x110c1f683e1015e))))))) (q (q (q (q (q (q (w 0x38410282c90c72 0x254301813d008a 0x6c2128077029e 0x1a5c171403f82be) (w 0xfc34982a30dc2 0xb2431c844307da 0x53c03b801b084a 0x57c0f480130276)) (q (w 0x11438d80e1040a 0x4e04a8603027a 0xfe0c880bf0a11 0x6c21282dd0026) (w 0xc3c04c401382be 0x13ec1ec83930d3a 0x2841318261029a 0x7cc285820504e6))) (q (q (w 0x76c28084b309ea 0x53c31c844307da 0x57c00d842500ee 0xe5c1a0825b0616) (w 0x53c03b86390896 0x51c0a186c702c2 0x65400981af0322 0x57c04a801b084a)) (q (w 0x2660d781910446 0x1d640a0862f0e35 0x19240b940e1812a 0x56c0b480e106f6) (w 0x304058809f037e 0xd0412e830b048a 0x113c22583a7072e 0x26424882410c72)))) (q (q (q (w 0x79436381af0322 0x4c0f38143028e 0x6c21282dd012a 0x53c0ca807702be) (w 0x41d040138432 0x2841024095814e 0x6c21282410262 0x644248814f00ee)) (q (w 0x57c0bb8245017e 0x90431c409985ba 0x1dc0af801b084a 0x88c05840a7829e) (w 0x97412280bf0322 0xb74053844f074e 0x1dc0af801b084a 0x1dc04780b281c3))) (q (q (w 0x23e053844f074e 0x109416e80c10a11 0x292078c15f0036 0x2541d082b3011e) (w 0x3c422980750002 0x110c209832d0052 0x6540708053014e 0x1254009814f0222)) (q (w 0x14e04c81db0916 0x63425682a10de9 0x9fc033849b0316 0x65403b801b084a) (w 0x14c250848b092a 0x2640ed83e9073a 0xb74057808d018a 0xe94059405382be))))) (q (q (q (q (w 0x8b415a80530122 0x18e42218413065a 0x57c00d842500ee 0x4c0a781950222) (w 0x14e03b83a50162 0x125402980950161 0x76c03b83a50916 0x19405940538132)) (q (w 0x14e03b83a500a6 0x14a014c0290161 0xcb41d280290046 0x1dc31c84430826) (w 0x4440af801b084a 0xfc009814f032a 0x57c00d842505ba 0x4e0d781910446))) (q (q (w 0x4c22682230c71 0x6c21281af0322 0x4e0a7807702be 0x76c00980f108a5) (w 0xa9404440138132 0xdf407c84990616 0x189409d8603068e 0x1840ab84ab0b66)) (q (w 0xd5400d85fd022e 0x17c432640298026 0x1ac0c2849b00de 0xfec19885a90052) (w 0x4c16b809d047a 0x6c24981c300c2 0x8441b384988053 0xe1c22185a905f6)))) (q (q (q (w 0xc2c18d837d06aa 0xa4c39384a5095a 0x60c24d80eb01f2 0x6c2fe806100d6) (w 0x26a01fc0130522 0x16cc09d817f018e 0xa4148803f02ae 0x2bc0308013022e)) (q (w 0x17f424981c3093e 0x17241e240298036 0x17f4014803f8c16 0x4c36d84a90036) (w 0x1c62014c45300c2 0x6c2dc40538b66 0x73c0ab81be80cb 0x127c02986dc80cf))) (q (q (w 0x2ac2fe811700ce 0x11b424f80650026 0xfc00940658052 0xfe032845300c2) (w 0x11b401f84470bf9 0xa622980610052 0xfe2fe801b0db9 0x734032c0a9037d)) (q (w 0x1de00f818680eb 0x7407980310309 0x23e1dc81128113 0xf0401881970305) (w 0x6c39240918946 0xdec0cb85b2812b 0x96425483150696 0x6fa04cc0950bfa)))))) (q (q (q (q (q (w 0x1d640ae83b100ae 0x45409d8141024a 0x1262052c1a50137 0xbfc07e8047012a) (w 0x11e1bd801b0bc6 0x17f204ac5f104fd 0x22a053c01b0b66 0xc2400f80af850a)) (q (w 0x1262058c09703e6 0x7aa04cc0990136 0x8d404c85fd0162 0x4340488125014e) (w 0x8a40c3815d02ae 0x6740f4818306fa 0x12a405285fd0396 0xcac20986628133))) (q (q (w 0x129c199852d061a 0x2c60ae81828137 0x17fc380810f01b2 0xa5c14040b38606) (w 0x214256806f0936 0xf1410780910762 0x1c0418480b30616 0x184229818b0606)) (q (w 0x9fc312841c8167 0x21424d85f1052e 0x62403784f7078a 0x18422984a30062) (w 0x2cc252852d0956 0x45408b813f03e6 0x31e25685fd02be 0xcc418683470951)))) (q (q (q (w 0x106421a832b06e6 0x25425683e707c2 0x214037849b052e 0x62c25381110762) (w 0x1294296806108a6 0x45c09f81f30166 0x12b42fe815f022a 0x127a04ac0c7021e)) (q (w 0x6e422040b384ae 0x57c2fe8117078a 0x62c312837081c3 0xd641db40f1895a) (w 0x32e1a9834d0196 0x8ac38e82530931 0x104c17e832f041e 0x4dc07884350b52))) (q (q (w 0x444070809501d6 0x1292079c5fd094e 0x7cc0af80f30ba2 0x16a434240f38bfa) (w 0x31c21a80eb01f2 0x57c185810f06e6 0x3cc256818b0bfa 0x45407683c1032e)) (q (w 0x57c07c84a50a5a 0x189c06540c78bfa 0x1bfc24e8409045a 0xa2c107825f05fa) (w 0x12b40638291051a 0x13c0b081970a5a 0x5f41e283c1094a 0x3ac07b80ed01f2))))) (q (q (q (q (w 0x124c0e984a1092a 0x129c08b81150222 0x382063c15f0bfa 0x242065c0c7012a) (w 0x31c06580e18342 0x31e2fe811502be 0x2541e284f70d4d 0x45c08a815f01c2)) (q (w 0xcc439140958bfa 0x104c17c832b061a 0xa5c07884350b52 0x12940cb852d095a) (w 0x3ac07680f90782 0x454088815f012a 0x18422985fd094e 0x17f204ac0c70936))) (q (q (w 0xb6a063c199087a 0xb14236849f017e 0x10dc2ef85f90592 0x9a2065c01b0952) (w 0x6fc145805f0c7e 0x1294190817902fa 0xa6c186849b093e 0xdc41b78291052e)) (q (w 0x12bc312849d0196 0x62c25584a703e6 0x6c254806108a6 0xf040e5819d095a) (w 0x8740d240e18326 0xa5c18583010936 0x26c1b8836f094a 0x12ac24e83570196)))) (q (q (q (w 0x114c0c581f3095e 0x12b400d84a900c2 0x67407084a70222 0x124c166849c8137) (w 0x12a2065c1d108da 0x49425380cb0622 0x7540c5816b0782 0xd22065c09b0926)) (q (w 0xf12070c0e30b66 0xb3423680a90156 0x62c07b8179037e 0x17f408a80cb0926) (w 0x29424e84a70136 0x26c2fe80e10952 0x11b40e181aa814b 0x27c01983c50152))) (q (q (w 0x4f407b8179037e 0x29419881290276 0x26c2fe81150926 0x1ab2052c49d0196) (w 0xcc2fb40e1852e 0x2141e28117037e 0x10d41f080e10936 0x1bc185801f06de)) (q (w 0x3e40c483030612 0x3c603084530316 0xf1408b8559037d 0x3ce220817d010a) (w 0x62414780eb0de5 0x97c2f8849b01e6 0x12ac2d4860f069a 0x97c36f41018a5a)))))))) (q (q (q (q (q (q (w 0x624145820f01d6 0xa5c24d80f3051a 0x40421a83710522 0x189407884a50a5a) (w 0x12b425581f3093a 0x29401883c1032e 0x114c0c584a30196 0x26e04d85fd00c2)) (q (w 0x12ba04ac0950955 0x25409d409b8136 0x6642fe810b020e 0x11042f340958136) (w 0x29600984ae8137 0x3c1e24095812a 0x6437140098012 0xa84155808a8033))) (q (q (w 0x22c3af86b48197 0x3c615082ab06f6 0x1262079c15706d1 0x8bc142810184a2) (w 0xa404685d90116 0x2ac01982c508da 0x6fc253849d013e 0x3cc0c286b502e2)) (q (w 0xa44257837b04ea 0x294078849f078a 0x2240c14029812a 0x9d435a80f301c6) (w 0x254251802906f6 0x6c2fe4029814a 0x3c607b80fd0bc6 0xf04086874103d1)))) (q (q (q (w 0x55c2fe801b0132 0x2541ba80f10306 0x29c34d4099814a 0x55c04c85f70272) (w 0x25400c80f10306 0xa41148375014a 0x3c62d9813a8133 0x26417084990e4a)) (q (w 0x29404a818302ae 0x3f4065803e81fb 0x2640528095030e 0x25402385fc81fb) (w 0xa407e8375014a 0xaa419c8348808f 0x16cc30184990166 0x128c0c281570062))) (q (q (w 0x2ce00480a5012a 0x19a083c719093d 0x14b417c41138156 0xb2c16b83fb0b52) (w 0x127c029811308da 0x3e42528291095e 0x11c1ba80950ea2 0xc2c04c83c501d6)) (q (w 0x32c07e80a50052 0x42402387510166 0xdd404c83c501fa 0xa605280950052) (w 0x127415f853b0931 0x14b416c8367094e 0x129418d830b0be2 0x254014837f062a))))) (q (q (q (q (w 0x6fa023c49b014a 0x5fc07840998622 0xf042d983cf0132 0x266052812f0012) (w 0x6fc31685c50441 0x55c0b88363008e 0xdfc18a831b06fa 0xf1405280950052)) (q (w 0x2ce21582f8808f 0x6140a984ab0a5a 0x11c078809901d6 0x12941be83550616) (w 0x254014837f062a 0xbc1234047814a 0x8341a182cf0076 0xd8c0838113037e))) (q (q (w 0x127c029815702e2 0x2425183c5008e 0xa41bf837d0636 0x186a017c0a5012a) (w 0x25401780478032 0x254023402f814a 0x1d640d24047814a 0xda410382350bee)) (q (w 0x294071802f0952 0xdf404a802906fe 0xdf2029c0950052 0x67c24c4099812a) (w 0x89c143824d0936 0x9a41bf849d0076 0x6fc25583790a5a 0x2641aa817106c6)))) (q (q (q (w 0xc407580f9094a 0xf1402983c10122 0x254251802f008e 0x12a2017c029014a) (w 0x29407680f103b2 0x1b2017c02f01be 0x254084810d0e82 0x29401785fd0e62)) (q (w 0xb2433f40478052 0x2e4199846d0682 0x49c0dd84a7093a 0xf4c0e5827704f2) (w 0x2540c1809101e6 0xd5400d84a9095e 0x17f4398830b0d22 0x11c01480a5005e))) (q (q (w 0x183c2f8835080a7 0x5fc144841f0936 0x9c417f834102a6 0x72c1b48623037e) (w 0x12a404a84a301c6 0xc2c34883550036 0x29401785fd0e62 0x6fa048c4ab0052)) (q (w 0x2441e080310392 0xbc2fe80a50946 0xb241c14047808e 0x108405585df08da) (w 0x61400e8341078a 0x127419980470376 0x12a42578095094e 0xc2c34883550036)))))) (q (q (q (q (q (w 0x29401785fd0e62 0xf02014c0530052 0x72c0e4862301ea 0x29404a84a30036) (w 0xdf439f837a805f 0x17f407c84a5093a 0x11e04a80a50306 0xdfc217830b0e69)) (q (w 0xd540b886b5069a 0x3e4252852d008e 0x17c4255802f0bfa 0x21402b849b037e) (w 0x5740c1818501d6 0xa605280950052 0x14b42f8841d01c1 0x21431284a50936))) (q (q (w 0x127422980f900de 0x182c0c181850956 0x2940ae84ad012a 0xb2429886a280a7) (w 0x26601480528123 0x5740df80570309 0xb24232849a8173 0x127407a806f010a)) (q (w 0x182c0c284a70956 0x2940ae80950e82 0x98c04840e18382 0x72407083c081fb) (w 0x11b425780b90396 0x57404c85fd00ea 0xa425680a5012a 0x38619981748133)))) (q (q (q (w 0x1294083c30d02c9 0x72425483c101ea 0x704052801b0396 0x41a093c35701d6) (w 0xb4c1a6410786ae 0x1024229862700d6 0x3ac0f082f9031e 0xd5c04a80a50306)) (q (w 0x14b425684ab095e 0xecc047832e8253 0xe1411d82b1066e 0xd5c20a85df0d46) (w 0x19c417e408f84c2 0x23c21b840906e2 0x126c0358453031e 0x128424a825f0be2))) (q (q (w 0x60c075849d094e 0x12bc1ab8095014a 0x23e29681d50956 0x11b41a481cf014d) (w 0x1a8c1c282c90662 0x23c1a6860f0886 0x129429681070952 0x49c24985fd01f2)) (q (w 0x741ab83c5004e 0x12bc255849d01d6 0x6d40c18185094e 0x12b405280950382) (w 0x602053c0990052 0x3c40a08157002e 0x17f4052809501ee 0x24424e412b8036))))) (q (q (q (q (w 0x6fc236809f0386 0xa425681570226 0x124c05280a70956 0x26409583c50036) (w 0x83c36c849a8123 0x6fc17e821102fe 0x180c19e80eb0932 0x2405285b301e2)) (q (w 0xf1400d85fd014e 0x23a098c0990256 0x11b425780910386 0x124c05281570226) (w 0x4ac1e280270036 0xa4256830d0952 0x54c215408f8132 0xcf429681bf0262))) (q (q (w 0x17f404780918b66 0x12b418684a90036 0x12ac04c80090052 0x24048408f814e) (w 0x17f405384ab0132 0x55c09440098036 0x29400d84930012 0x101a004c08f0052)) (q (w 0x14b425780eb0666 0x29404a8183094e 0x129c07084ae8123 0x54c2558029095a) (w 0x23c00484a90122 0x126c07786988013 0xc2c12c84990d3a 0x110c22583970682)))) (q (q (q (w 0x17a423682c90bf2 0x2542fe81eb007e 0x12942558029095a 0x127405381f30012) (w 0xfe25384af0666 0x174409d810d0641 0xa419f803f01f2 0x2940f98009094a)) (q (w 0x3c40ab8182807f 0x25400d85fd01f2 0xfc254408f814a 0x189400484a5011e) (w 0xc2004c0290956 0x3dc00c81830e8a 0xd5439b834c8053 0x129402385f10a5a))) (q (q (w 0x3ac07c80530936 0x5740c181850136 0x128c1858029078a 0x45c08a80a5012a) (w 0xa625580090bfa 0x17cc10782110201 0x4dc037849b093a 0x60c0c2809b01d6)) (q (w 0x45c052809502ba 0x60a01fc009094e 0xfc1e280f70372 0x25401485d1094a) (w 0x7cc2558117014a 0xd2a014c0090bfa 0x3f8e06 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(4,1392670),(6,1026919682631073931),(8,1026919682631073939),(9,1491069),(10,80273610948714),(12,101167351849095),(13,1974465),(18,1013416031447081006),(20,1572894),(23,1121502422772277278),(24,1026921332368310440),(27,1121528811319910573),(31,74962293214230104172232872),(32,361520204356380145618564866074),(37,13825851535),(38,1026919683100868776),(42,16644874357),(45,116009685147786),(48,1515673),(50,846774597890318483),(51,824258249020907674),(52,95667310641286),(53,968375087236792473),(54,1121502422705299632),(56,8412526040113757872262),(58,869292596027170963),(59,896317493198766215),(63,9187564022332774604969),(68,8412544060559849742471),(74,1515550),(78,4612172460519363936285),(82,1490974),(87,8006783227888810475654),(88,101167352037523),(89,35063091988392191935791142),(90,123708548317340),(91,1116991675178483829),(92,846777897297723539),(97,1013430875323596952),(99,101717107884201),(101,9187491977930661314694),(102,123158187860032),(103,873790146729820294),(104,873792345753075846),(105,873796743799586950),(106,106115221545133),(107,74962256293718160435437736),(108,873791246241448070),(109,873797843311214726),(112,309521584107551012444667961394),(116,107214464712872),(121,134704402981043),(125,37783396497493886268317721),(126,309521584070549423609386082330),(127,202861975912470),(131,309521584070648513799190446118),(137,824258249020907659),(140,95669055742090),(141,16443400372),(142,247606445894493750965576155146),(145,103915594293390),(147,477901983070909114440150245406),(150,131949516464240),(168,197364417773590),(170,8412526042313250930856),(175,1573046),(179,6936777508117518934163),(183,1121523865866666196),(186,299616552599090953863553671218),(209,4464634536726975152184),(214,1121520015226929305),(249,227),(253,136903627759817),(267,34760196392146838866862106),(269,127008090284233),(274,8486470663288824971398),(281,113813211955339),(282,1080992019110232232),(286,4612208489316382900253),(308,14228807826),(309,14363025554),(311,1013422079767593006),(313,12765709898993713274909),(323,1121514518809747640),(330,1117015867252736089),(334,8486466149785069477952),(339,869298094457725081),(343,74961665925838660739186834),(360,131953072922670),(371,2454431560583041301546289728946210),(374,16175112368),(375,69521204589668203077222534),(379,35063091988392191936053318),(387,1044962120432017583),(400,9150666051479267508390),(402,16108069068),(403,69293514628534381390676508779802746962),(444,75264487744119319828267208),(448,1121520015226888345),(453,247613398103490317664657686534),(455,19948973322278186973741062),(456,15089733908562725388294),(461,1670904189016703036),(463,3547417),(471,3547423),(472,100616455241875),(477,810742502202163314),(481,1801469541252227090),(483,1035908187906162790),(484,864790096045736000),(485,7084360468456138932288),(486,113262583488576),(487,72844938756707061037490322),(490,1080944184179867760),(491,3514715),(492,1837523629186318402),(493,3394610782213927157830),(496,3383639),(498,3449175),(500,3514711),(502,3383643),(506,123706736386201),(508,702641815480746012),(512,3514721),(513,1116972981198831736),(517,3449209),(518,3481959),(521,3383659),(524,3481963),(534,3449203),(541,106115221553213),(544,968374537145409671),(546,209463475404888),(554,684627416971264024),(558,106115020226720),(559,6752183951195412414550),(560,6752314571529672384654),(573,10469777501),(582,309521584070549423607439925273),(600,783706608773414958),(604,864771402066083904),(605,104576695564619044209549341),(606,927821796849270862),(607,963869287847886934),(608,80273610948698),(609,1008886590141939808),(610,1661896989761962044),(612,810743601982406702),(614,132504104575136),(617,98967590600828),(619,128106058031264),(620,118211594076231),(633,136355549659256),(635,96768768532615),(663,963850593868234838),(666,8855306451275415355552),(667,27808651554922487624187926),(671,1666430276203339874),(673,309517351944682982885281710102),(676,16107962574),(678,126457662546022),(681,136353267253361),(687,13355924648408021327914),(724,3383655),(726,3088753),(727,833262149740863630),(728,13872496542763753201752),(730,36573843430029008950460454),(731,36574286196931022469922886),(733,1914086473058533414),(735,127008023109834),(736,74962256293719262832951494),(738,13892804747),(739,136355549806712),(741,131954281029696),(743,37783396483988588098945080),(744,1044962122311065775),(745,869293696008290350),(746,136905573728345),(747,1085473625417785504),(749,3088727),(751,3416445),(752,7896075762191498395694),(753,9187577558973266985127),(754,16107815009),(757,1085473625686343855),(758,3416411),(762,1035945575462789254),(763,1040432130981970062),(765,105558955417664),(766,1573038),(767,15503745190),(769,113811266068619),(770,132506721837229),(772,16711983288),(775,3383667),(780,113811198763143),(781,824254950485901447),(784,13872496542212319518776),(785,75264487744119317680521383),(787,3416435),(788,299616552599090951114170499154),(789,34760417784597621097512998),(792,14020088509751603503133),(794,9150634525731381903510),(795,96218677321870),(797,58337607596431973335433262),(798,131954280882240),(802,70125667395848190443806784),(803,9150670557827942875336),(805,8412728726839155589314),(806,3579082729849721864214),(807,36574286205935472274456632),(808,9150449853405299318936),(809,13872496542762007986201),(810,909832687375204416),(812,9150598488137598763160),(813,75264524651118265860980930),(815,13356005721448725102666),(816,1121515068699639988),(818,113812742455463),(819,3579082731499056414746),(823,15101296729),(826,8486331036855090659496),(827,113261375529006),(828,131956429144110),(830,1044962122311065769),(832,1121502422369616022),(835,614085967264501865862003212471),(836,6789226075725338370219),(838,1040450275608510671),(839,1612380482799722594),(840,1121530462130938039),(849,14020088512500852293692),(850,14564352146),(852,74962256293719262833090758),(853,34760233285634986286137366),(854,12618090910408166268950),(855,12618090910408166268998),(856,101167352037427),(857,1657391190910009447),(858,16443449524),(859,1121523865128206516),(860,131953543487662),(861,1080961229026328743),(868,13651153631026661310546),(869,869298094457921712),(871,1085463729074946190),(874,15532703509397612847192),(880,7969961822627082592394),(882,968356393055805575),(883,873796744135131270),(886,1040432681274695830),(888,1040455773166624934),(891,15369437304),(892,125908511481958),(893,132504104665261),(894,128107534688406),(896,127008760782983),(899,127558852559014),(900,1049465171377447046),(901,4787213223945863495938016134922379),(903,69521647212432485109850214),(904,564559297937638673671957897362),(906,8412526040113757700186),(917,1121502422369714342),(919,132503836164269),(920,1121523865061171383),(921,64684283645935392755212434),(924,96768768655499),(928,103916198355110),(930,128104850071694),(931,8597218683924583137414),(932,113812943519882),(935,7121276478999942758446),(936,75264635363083714307678375),(939,1121530463808970936),(942,58639691477378641496719494),(945,69520060747404500412448832),(946,1116991675178483832),(947,7121276479000144109688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1319549,get4 s1319549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1319549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa2023c0850309 0x4cc08c402f805e 0x25401781e90242 0x1aea017c0290012) (w 0x14e0f481210266 0xa400d8009012a 0x12bc09384a6811f 0xa401784ad011e)) (q (w 0x29404a81830956 0x1262017c0090372 0x6c2548259049e 0xbc01a803d0052) (w 0x3d401840098012 0x7a2014c185030e 0x1adc398402f8366 0xdec35a837e807b))) (q (q (w 0x6a406081ee811f 0x2561cd834e8123 0x118c006801108a9 0x5204cc463000e) (w 0x1604008800d000e 0x4400380d0802b 0x3400384bc8137 0x60a053c54b0022)) (q (w 0xbb40aa40ef82b2 0x4400384c281e3 0xf1a080c571001a 0x15fc0068011000e) (w 0x48600883ba8233 0x22093c1d70011 0xb4385412983ba 0x38c328402d806a)))) (q (q (q (w 0xd2c19c865a806b 0x13dc37340e38692 0x3e437681830e72 0x178c0b486228257) (w 0x53603e852e8263 0x61a087c10f0cf9 0x10c31b414f80de 0x566162838682ab)) (q (w 0x143a0adc0450281 0x4e00980a503b6 0x26e074800d0135 0x60a052c5850241) (w 0xb142b44121819e 0xc541bf41658b42 0x5ce018867482d3 0x130a090c0d30241))) (q (q (w 0xdf20bbc0ab0152 0xccc2a840f381e6 0x49439741818a9e 0x1c00883f8831b) (w 0x441ea418f801a 0xf62003c00d000e 0x159a0c8c2c30582 0x18aa0cac59b058a)) (q (w 0x19120cfc21105be 0x8c415e41a58616 0x4438a40a38146 0x1e2c18006834f) (w 0x5920d3c563034d 0x43401e416584ba 0x175a0d4c19901be 0x1bdc02641ab8332))))) (q (q (q (q (w 0x7a40e680c4835f 0xa3c01082248377 0x86c2e04021830e 0xbcc10e86f90d52) (w 0x182401b81728387 0x8a43304173833a 0x55c01e8235040e 0x15fa0e2c19d0cea)) (q (w 0x1d9401880b70b62 0x1d020e7c157000e 0x66403f41d381ea 0x7560da81e880ff) (w 0x7a20ecc1f30de1 0x7860c18675020a 0x1a0b9c07f02e5 0x43418141f184ba))) (q (q (w 0x11fc0c740f581ea 0x276199809c831f 0x59a0fbc57f0e1d 0x4a4012416780b2) (w 0x326064811c804b 0xf2071c0e501c5 0x1824311403d833a 0x4c63048130823b)) (q (w 0x2dc0c783330c61 0x7f600a800709a6 0x8062f68627064d 0x1abc1b682f50699) (w 0x11241f0860f0816 0x1d2102c2630886 0x7243b2407582ba 0xc1427342098396)))) (q (q (q (w 0x54c0458175003e 0x60c0c383f502ba 0x13bc27483570666 0x43427684eb0cf2) (w 0x37c0a385d3020a 0x1d0206fc1f30332 0x7a433c820d81da 0x8660cc812901be)) (q (w 0xb7c07586b10129 0x139c08383570666 0x13ac27784e909e2 0x64045409589da) (w 0x61c0d980590272 0x24404a80ed0306 0x37c0f481c10432 0x7a40e981990252))) (q (q (w 0x660cc812901be 0x16635985ad0b61 0x11c426f80a101f9 0x812048c4ed09e2) (w 0x2940d381fd0526 0x50c0fb84bf016e 0x50c01881570ae2 0xcc127854881bf)) (q (w 0x2e40df80ad0076 0x79c2e380df0d12 0x60c399818481bf 0x73c07ec6890172) (w 0xa5416b83ff0816 0x160c070857e834f 0xc402a85890b0a 0x65407e805582a6)))))) (q (q (q (q (q (w 0xd5c02c40e1834e 0x15dc2ba85730666 0xa54070857d0af2 0x79c06f80bd0b8e) (w 0x97409640bd8286 0x18a206fc1650346 0x15841ab826305be 0x15e42bb85750ae6)) (q (w 0x37e06f857d0aae 0x98c03982c50c99 0x169c25684690ada 0x37c2d1857b0aba) (w 0x7a40c5819b052a 0x4a433c8019017a 0xc402a8580817b 0x26407d818e80ab))) (q (q (w 0x2f206fc0b709a6 0x19e400c81f301ae 0xa5c02c40bd8252 0x139c22b83570666) (w 0x13bc27484f109ba 0x1aca02cc4ed09d6 0x41e140e181fe 0x35402a80fc8003)) (q (w 0x4a402c802503d2 0x3ee05e80c10032 0x7a406a803101f9 0x16407d80250b0e) (w 0x2f406080190252 0x11c424684de80b3 0x13bc24784ed09e2 0x7cc06b84dd08ae)))) (q (q (q (w 0x2f405f80c100b2 0x8f202cc0190252 0x12fc05b84d30526 0x7240e58101031e) (w 0x642e381c1039a 0x16c408c40bd80b2 0xa5c1c284490816 0x134c00380990666)) (q (w 0x72c00a84bf016e 0x82407dc1c10392 0x7240e584c881fb 0x3e42ff812a81ff) (w 0x2f406080fd01fe 0x6402c81e303ca 0xfc1a440198252 0x6600d8018807f))) (q (q (w 0x1d9c02cc0df0201 0x51c0f5818b0326 0x2f60a380fd0286 0x66408080df0ec9) (w 0x7b40f781cb0316 0x1b5205ec0bd08ba 0x2dc0fb84490526 0x1c08081fd0eca)) (q (w 0x3540a381c90bc2 0x2f40cd81ef03d6 0x135c19040bd8cf2 0x3e42ff81f30e0e) (w 0x1c2e780148183 0x50c3b182950ba6 0x62c0c9810b0ece 0x7340f581ed054e))))) (q (q (q (q (w 0x640ef80c1017a 0x9ba05ec1290cf2 0x196409480b5816a 0x173a06fc019017a) (w 0x26400384bf052e 0x1d9c3b180150ba6 0x77c0f5818b0326 0x51c07e8143028e)) (q (w 0x37e00c812901be 0x196406f80c10169 0x2d605e80190252 0x4a42778091091d) (w 0x640cd81eb0382 0xccc26286b28123 0x1c0e081f7002a 0x37e09281c9028e))) (q (q (w 0x51c10480b70182 0x7242f085d30122 0x2d40cd81eb024a 0x7aa048c0190252) (w 0x6404881cd004a 0x30407d4091817a 0x66c0cc874f0eca 0x11740f681ef0396)) (q (w 0x24600c81290122 0x3c205ac0ff0c75 0x6ac05a814b08ba 0x4a400c8091099a) (w 0x16a434781828033 0xd040ba841f02a6 0xc341ab82df0666 0x13c427384ed09d2)))) (q (q (q (w 0x79c09484eb09de 0xac0b180c88123 0xcac1c2836f0206 0x177c20582f90652) (w 0x108421185a90826 0xb7c1ab8341083e 0x13b4274830d0666 0x138c27784f109ce)) (q (w 0x252015c12909d6 0x80c34340958876 0x16c3a480b583ea 0x4cc0df80ab0242) (w 0x6140238183026a 0x1540d7405b8882 0x794062805b02ae 0x16e06a81bb028e))) (q (q (w 0x4cc0df85e502ed 0x13cc02a84410306 0x3540a381e5018a 0xac00c81bb00b6) (w 0xccc070854c80b7 0x2f412c854e817b 0x93c2aa40bd849e 0x154205ec0bd04b2)) (q (w 0xbf410782530a86 0x120c2b482df02a2 0x16742d085950b1a 0x27c056803b017a) (w 0x3ac09a8133037e 0x614023818300de 0x154a02ac00900aa 0x4cc0df803b049e))))))) (q (q (q (q (q (q (w 0x11c0c18403026a 0x161c2cf80310882 0x640a381e500aa 0x16c05f802b01aa) (w 0x41c2bf800c80ab 0x3a400a80a50242 0x11c0c180eb01da 0x16e0e081b50882)) (q (w 0x16e02d820d09a5 0x16e02d820d000d 0x72402d820d0411 0x35400c805503d2) (w 0x2dc06f40558056 0x7240a385d30412 0x35402a81eb03de 0x173a02ac02b025e))) (q (q (w 0x1c04c81010536 0x1d8c3b385d3002a 0x62c09781df0286 0x40202dc1990326) (w 0x5f422f409983e2 0x2b630180450276 0xabc02483250059 0x2b409d80f702fa)) (q (w 0x64c13d80c500ea 0x4f407281ed0332 0x64c04c802d822a 0x126012805b0332) (w 0x1240e581cd00b1 0x940cc81930316 0x82401687648093 0x664012805b0092)))) (q (q (q (w 0xac00c80550326 0x2440828534804b 0xac09480948057 0x940cd8083030e) (w 0xb7c059402b8032 0x2dc018857f061a 0x1d9400a80a5000e 0x54c01580d501da)) (q (w 0x20c0c380eb02ae 0x64012819b00d6 0x70c0948676800f 0x5600c800703e6) (w 0x5600a812909d5 0x17fc0cc80f50255 0x7cc00a80f901ae 0x4a433c4007800e))) (q (q (w 0x1e00d8006802b 0x26a00cc15d008d 0x7e405a4025822a 0x3b439c402b83fe) (w 0x11e0e881be805b 0x1c00481d70b95 0x156041845e8093 0x166162844502b1)) (q (w 0x145c22d806100d5 0x53202dc2930536 0xe440c8406b8106 0x15c035845480eb) (w 0x15602a845480d7 0x36406d808d0361 0x9ec01580550242 0x81c13682ee8057))))) (q (q (q (q (w 0x28410b408d84d2 0x149c28b84750526 0x1d416b409183ae 0xa4c356807b00f2) (w 0x147425b85270a2e 0x1d620083e90a22 0xb7c29584310d91 0x145c291807504c6)) (q (w 0x1c0eb85210a4e 0x146203ac009004e 0x2403cc00703ae 0x17f203ac07500f7) (w 0x14fc0df4095800e 0x1641fd81c10c1e 0x16ea02cc2c505ae 0x61c217820f01d6))) (q (q (w 0x184041834f051a 0xa6c02d845b02a6 0x14ac1ab80590522 0x1484293852305be) (w 0x1d4004800703ae 0x2403c8095022e 0xb5c10083fc80b3 0x14ac02d826306ae)) (q (w 0xb1429385170a46 0x49c25c852b02ba 0xfa03ac059000e 0xf240b581bf0266) (w 0x3b4030803503ae 0xec40ae80190012 0x1c03a802b010a 0x12404a805905aa)))) (q (q (q (w 0x234112403f80f6 0xb60a4802c80b3 0x1d60a480ed0275 0x49c00480910a31) (w 0x98411682e680f3 0xaec0b0836d038e 0x11d41ab86a30cce 0x146429585230792)) (q (w 0x144425b85210a4e 0xff42ef83fb07da 0x11ec16b83ff0816 0xf3c00481d700f7) (w 0x2c01c80ab005a 0xfc04f8007001e 0x14ba046c049012a 0x1e2020c4c10082))) (q (q (w 0x10604f80410152 0x49c030803500f5 0x2a400c818901da 0x104015805d00ae) (w 0x27c16a8007011a 0x116a015c095007e 0xa2c004808303ae 0xfc00380ab00f2)) (q (w 0x176015829b0522 0x174020806b0515 0xa4c148803f000e 0x16a020c02b0536) (w 0xb41e78031024e 0x9a402a820b0072 0x1040fc805f04d6 0x1c01582930536)))))) (q (q (q (q (q (w 0xae0248095007e 0x92016c5c500b1 0x9609f81410216 0x1b9201cc1f30611) (w 0x16fc3234005800a 0x197a01fc23f0486 0x6041c14041845e 0xfcc20c80408093)) (q (w 0x2ac05484bc8083 0x16e116838a80ab 0x624220808501a1 0x1ae00b861a80bb) (w 0x440e485eb02cd 0x61439580890116 0xdc03f86090062 0x7cc0874011833a))) (q (q (w 0x1bb40c480350062 0x1bf411a403781f2 0x1960ae806480f3 0x9f203dc731000d) (w 0x92c1ee83e50cde 0x84411780cd057e 0x1fe108822f07b6 0x16a041c22f0a45)) (q (w 0x28c310802300a2 0x17b421a8093065e 0xf8c1f0839f0832 0x1ab435583eb07ce) (w 0x2ea011c07304c6 0x8c28c4051875e 0x149c16f81410222 0x12dc28e81970a52)))) (q (q (q (w 0x62c291815f0a22 0x18422d85fd0a42 0x17f428f80250926 0x14a40cb80248047) (w 0x17f428f8023052e 0x8e030845b02be 0x4940b780e300f1 0xa2c02f8267037e)) (q (w 0xf240ae80f90a3e 0x33c00c81970796 0x17f4076851301ee 0xc3417b405b82be) (w 0xd2c1ab82df0a4a 0x6fc099852b0a46 0x18d4107825f00be 0x5ac29386e10516))) (q (q (w 0xa4402d85290362 0x57407c852101da 0x3dc067801900c2 0x1e60af85130bfa) (w 0x83c29282df0b6d 0x18d41a5852306ae 0x6fc29381330dc2 0x16c29481b102d6)) (q (w 0x6403080f90a42 0x33c0ae852b00f2 0x57c076851301ee 0xb7c32740858bfa) (w 0x149c12f852306ae 0x65c0b6852900c6 0x18e0c5815f02ba 0x149423a809d0a45))))) (q (q (q (q (w 0x181428d81c103a2 0xf2c1508377037e 0x21403183c90362 0x3e429080ed0a56) (w 0x33c00c806102ba 0x57c28985fd01ee 0x136417e408580f2 0xfec2d4852305be)) (q (w 0x146c29382c705ae 0x3ac01a805b0542 0x146403c80f90a42 0x6403080a908ea) (w 0x144c067808500be 0xd62fe815f01ee 0xa7c325803f0185 0x149414585130a3e))) (q (q (w 0xa3c10785b5061a 0x3e429080eb044a 0x1840c580a900f2 0x65c294808500be) (w 0x6407680350792 0x144c2fe80f7019e 0xac28d403f82be 0xf240cb8529007e)) (q (w 0x144c0678019006a 0x17f407680f901ee 0xc1c14e402b82be 0x51431e4035841e) (w 0x92a02dc13b007f 0x53c141405f8106 0x98c02f83dd07ca 0x57c2fe80ed0a4e)))) (q (q (q (w 0xd4086812a80bf 0x145c02f8513053a 0x2e201ac15f0bfa 0x56c0aa84b90e82) (w 0x17e0af85fd01da 0x57c02280b10971 0x17d203cc5fd022e 0x1d2412885d100ee)) (q (w 0x45c0f980790e8a 0x3b401a851500be 0xd628c815f0bfa 0x1d429281550799) (w 0x12e40af85fd022e 0xd400c8187010e 0xd60af85fd01da 0x84c08f8265071d))) (q (q (w 0xbf42af832906a6 0xfc42068419085a 0x148407584bb07e6 0x2ac2fb814108ea) (w 0x4a424985110066 0x17f408b802702be 0x2842a14027845e 0x6fc0bf805a80bf)) (q (w 0x11d408983c903a2 0x14ac28c802700be 0x45c01a815f0926 0x9e03785270bfa) (w 0x44c05580470791 0x14ac02f8518808f 0x9c0a9804708ea 0x45c01a815f0926)))))))) (q (q (q (q (q (q (w 0xc2013c06f0bfa 0x3e40958183007e 0x147c01382df0a42 0x17f401a815f0a26) (w 0x12ea013c5230a4e 0x8428b40418082 0x145c0cf825f04c6 0x16428c852301d6)) (q (w 0x14840c28153030e 0x57c29380270dda 0x17f400580030492 0x9e131807e8043) (w 0x6428b805b8a46 0x3dc07c84b90a42 0x149c010815f0bfa 0x6404384b880ef))) (q (q (w 0x9c18485208033 0x149c00f852303e6 0x1dc00c85170eba 0x86010815f0a26) (w 0x61a013c0270a2d 0x14640af802100ee 0x8430c85148043 0x4cc07740778bfa)) (q (w 0xd42fe83cb02be 0x1c2409b825080f3 0x8428a834b0306 0x144c0af85fd0256) (w 0xd4c10a80008107 0x146413180a30506 0x106c1f2842d07ae 0x1494199832b082e)))) (q (q (q (w 0x4ac29082df0106 0x4441e5816100f2 0x57c28884b70a26 0x145c293849303b6) (w 0x14ac25c804f0a46 0x472000c5fd006a 0x41c29485e302e2 0x70429585270a4a)) (q (w 0x14da027c52101d6 0x28416485290baa 0x19c0b88475091a 0xf22033c15f0926) (w 0x3e40278067031a 0x2e42fd81830a32 0x1f422d852b0002 0x1dc25c86e700ae))) (q (q (w 0x1bc01a85130a46 0x6428b85fd0a4e 0xec0df400182be 0x200cc04f049e) (w 0x13e01085150b8a 0x1a8c185837b0a51 0xfb4206844305f2 0x93c11582bb07e6)) (q (w 0x13c0df81c102e2 0xb2400c81450792 0x149c28c82df0142 0x11c29584750a46) (w 0x17dc075817f0a42 0x45c30180430282 0x57c2fe84930002 0x60108515006a))))) (q (q (q (q (w 0xccc294835702e9 0x1494291852b0262 0x6140a980310d9e 0x148401a851f0a4e) (w 0x5040af80010dda 0x17f408b85150086 0x57406740198042 0x640c3818501ee)) (q (w 0x57c2fe85130002 0x6f4031852a8003 0xf2c0cb8529052e 0x3b4000806108b6) (w 0x57c2fe80f90a42 0x146424684748033 0x6c40b580650a4e 0x116c0af849306d6))) (q (q (w 0xd32010c00100c2 0x103421682f9034a 0x14dc1f983f10522 0x17ec05082c904e6) (w 0x148c29382df0a32 0x13e0e88064806b 0xf24027803508e9 0x14ac0108529032e)) (q (w 0x148428b80730032 0x3e4076802b019e 0x144c0c480eb01ee 0x116c0af85fd0926) (w 0x194a00cc00100c2 0x1fc29140218bb6 0x1452015c5fb0a32 0x8c022851900b6)))) (q (q (q (w 0x40bc85fd0a42 0x149c0ae851301a6 0x7cc380402382be 0x144c0698023004a) (w 0x640ab817902ba 0x147c2fe815f0002 0x55c0bc80248047 0x17f40af80010032)) (q (w 0x8c28b80050a3e 0x144c00c815d01a6 0x164013400582be 0x147c01b85210a32) (w 0x1454005800302be 0x18400285fd0086 0x6629185270002 0x148402c802b0a2d))) (q (q (w 0xf2401f873901f2 0x145400c81970342 0xc000815f0086 0x662fe80050016) (w 0xec16f80410ca9 0x48c29281bf0a4e 0x17dc29084930d9e 0x5e4295804708ea)) (q (w 0x642d7815f0282 0x17f400281170002 0x123401685168047 0x65c0df85290a4e) (w 0x1464011800d02d6 0x18422d84930a3e 0x11d42fb800b0006 0x5040bc852b008e)))))) (q (q (q (q (q (w 0x400c85af02be 0x148c2fe8005022e 0x2e09283c8800b 0x10c23a805f0a29) (w 0x1bc2fe8493008e 0x57c002817b0a56 0x5ac005400d8002 0x3425c8057037e)) (q (w 0x31c0a0813b0a32 0x5ec0be85fd00d6 0x148c000815f000a 0x194c2ed86ac8017) (w 0x149c1ab82970a32 0xf2c0cb852b0a52 0x1bc030845b0316 0x5ec0be805d0a2e))) (q (q (w 0x45c0af85130002 0x82006c0050bfa 0x149c295827f06ae 0x14037818b0bf6) (w 0x4030845b052e 0x145c00681a10a52 0x140bd817d00ba 0x45c0af85130002)) (q (w 0x609385fd0016 0x163ab86b502d1 0x612005c19d000d 0x400580070262) (w 0x1a04003400b81f2 0x178c003400b8016 0x4340ea400d8326 0x5200cc73102f6)))) (q (q (q (w 0x714346808b035a 0x72c37d804b0236 0x1a4400c804d01aa 0x182400b815702ba) (w 0xe40e2401982f6 0x14d404b808b050a 0x57402680d50df6 0x182400b817f02ae)) (q (w 0x75200bc01902f6 0x5e00b817b0352 0x8a407940198002 0x55c0478235040e) (w 0x4ec0a2804c8043 0x1a2011c15700ea 0x6e40a0402582ba 0x9600c817f004a))) (q (q (w 0x9e388802f0271 0x82015c17b03a9 0x4401581a90072 0x7c043808102fe) (w 0x46000817b004a 0x200fc1170045 0x7c0ab800502e6 0x5fc008817b0c12)) (q (w 0x4408b8460800b 0x9c413440198032 0x136c00282d0803f 0xdf200cc1290032) (w 0x5200fc6a5003e 0x840ec808b0702 0x23c0da81e9021a 0x9c00c80050006))))) (q (q (q (q (w 0x440078609002e 0x5740ab817b02fe 0xc7404740038002 0xa409840058342) (w 0x1340d08005030e 0x9ba002c00302ae 0x144227400f8466 0x15423c82c90092)) (q (w 0x6fc1aa8547013e 0x35405381c9001a 0x136c2aa80f901da 0x24000801b03ba) (w 0x25c0578250801b 0xde40fd87468023 0x3e409a801100f6 0x1d441b18007003a))) (q (q (w 0x7ac0f480070d72 0x5f400d80e70392 0xcc00740118002 0xc6407c86790962) (w 0x44003803d023a 0x400d81dd00ae 0x5fc0be800d0012 0x3fa006c06f003a)) (q (w 0xf408e810901f2 0x340df81c9000e 0x24000801b03ba 0x6dc006c17d02fe) (w 0x6c0be800d00a6 0x1cac003400d8002 0xc003400f8002 0x3400740118002)))) (q (q (q (w 0xc2006c0130022 0x61c0c280d501da 0x3400d800a801f 0x4a005c0010026) (w 0xf2008c001000e 0x37433281c505fe 0x61c0c28157000a 0x136c2728011033a)) (q (w 0x3400d81dd0016 0x1600480010026 0x1b40f081a90041 0xa1c1bc4009833a) (w 0x2e4065801f0116 0x72436583630266 0x1d4407b80f900e2 0x3c001818301da))) (q (q (w 0x674304838101aa 0x60c00181868017 0x3600d80008007 0x12007c2590009) (w 0x16007857704ae 0x3e4094800f09d5 0x3e003819d0006 0x3c003800b0011)) (q (w 0x240e4811c8013 0x1c0ce8003001e 0x4009800d000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h79 h93 h95 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1731 98),Z3762,(R (R u1 Z18 1) u2 2)⟩,⟨Z546,(R (R Z2195 u47 47) u59 59),Z3955,Z546⟩,⟨Z967,(R (R Z2641 u119 119) u123 123),Z4042,Z967⟩,⟨(R Z1388 u95 95),(R Z3123 u128 128),(R Z4144 u117 117),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1795,Z3827,(R u65 Z130 65)⟩,⟨Z622,Z2255,(R Z3973 u79 79),Z622⟩,⟨(R u82 Z1103 82),Z2696,Z4073,(R u82 Z1103 82)⟩,⟨Z1429,Z3446,(R Z4164 u126 126),Z1429⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u98 Z1937 98),Z3866,(R (R Z296 u66 66) u72 72)⟩,⟨Z822,Z2330,(R Z3998 u109 109),Z822⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4099,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1500,Z3543,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z452 65),Z2070,Z3931,(R u65 Z452 65)⟩,⟨(R u82 Z909 82),Z2513,Z4025,(R u82 Z909 82)⟩,⟨Z1288,Z2978,(R Z4124 u109 109),Z1288⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z3716,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1739 98),Z3786,(R u65 Z27 65)⟩,⟨(R Z559 u79 79),(R Z2218 u111 111),(R Z3960 u126 126),(R Z559 u79 79)⟩,⟨(R u82 Z1000 82),(R (R Z2646 u119 119) u123 123),Z4046,(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3201 u61 61) u64 64),(R Z4152 u126 126),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1839 98),Z3833,(R u1 Z212 1)⟩,⟨(R u93 Z650 93),Z2266,(R Z3977 u79 79),(R u93 Z650 93)⟩,⟨(R u82 Z1115 82),(R (R Z2721 u55 55) u61 61),Z4077,(R u82 Z1115 82)⟩,⟨Z1437,Z3460,Z1437,Z1437⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1958,Z3876,(R (R Z348 u72 72) u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2339,Z4010,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1215,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4105,Z1215⟩,⟨(R u93 Z1527 93),Z3614,(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩,⟨⟨Z504,(R (R Z2115 u109 109) u121 121),Z3938,Z504⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2561 18) 34),(R Z4029 u117 117),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1323 82),(R (R Z3016 u121 121) u126 126),(R Z4129 u109 109),(R u82 Z1323 82)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3722,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1763,Z3792,(R u65 Z31 65)⟩,⟨(R u4 Z580 4),Z2223,(R Z3964 u79 79),(R u4 Z580 4)⟩,⟨Z1023,Z2656,Z4065,Z1023⟩,⟨Z1414,Z3327,Z4156,Z1414⟩⟩,⟨⟨(R u65 Z226 65),Z1872,Z3840,(R u65 Z226 65)⟩,⟨(R (R Z695 u6 6) u16 16),Z2281,Z3982,(R (R Z695 u6 6) u16 16)⟩,⟨(R (R (R Z1152 u7 7) u24 24) u55 55),Z2753,(R Z4084 u109 109),(R (R (R Z1152 u7 7) u24 24) u55 55)⟩,⟨Z1446,Z3488,Z1446,Z1446⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3881,(R u1 Z414 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2379 u109 109) u126 126),Z4014,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1231 u72 72),(R (R Z2935 u59 59) u61 61),Z4110,(R Z1231 u72 72)⟩,⟨(R u93 Z1534 93),Z3620,(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩,⟨⟨Z517,(R u98 Z2151 98),Z3943,Z517⟩,⟨Z950,(R u98 (R u82 Z2587 82) 98),(R Z4033 u126 126),Z950⟩,⟨(R u82 Z1332 82),(R (R Z3094 u59 59) u64 64),Z4134,(R u82 Z1332 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3737,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1779,Z3806,(R u65 Z126 65)⟩,⟨Z610,Z2239,(R Z3969 u79 79),Z610⟩,⟨(R Z1072 u117 117),Z2681,(R Z4069 u109 109),(R Z1072 u117 117)⟩,⟨Z1425,Z3339,(R Z4160 u117 117),Z1425⟩⟩,⟨⟨(R u65 Z237 65),Z1905,Z3860,(R u65 Z237 65)⟩,⟨Z722,(R (R Z2299 u47 47) u61 61),Z3988,Z722⟩,⟨(R Z1176 u95 95),Z2795,(R Z4094 u117 117),(R Z1176 u95 95)⟩,⟨(R u125 (R u93 Z1491 93) 125),Z3521,(R u125 (R u93 Z1491 93) 125),(R u125 (R u93 Z1491 93) 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u40 (R u8 Z2021 8) 40),Z3923,(R u65 Z446 65)⟩,⟨(R u82 Z901 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4021,(R u82 Z901 82)⟩,⟨Z1264,Z2968,Z4117,Z1264⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3641,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z525,(R u98 Z2163 98),Z3949,Z525⟩,⟨Z961,(R (R Z2616 u55 55) u59 59),Z4038,Z961⟩,⟨Z1369,(R (R Z3118 u123 123) u128 128),(R Z4138 u121 121),Z1369⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3756,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1732 98),Z3763,(R u65 Z24 65)⟩,⟨Z548,(R (R Z2196 u47 47) u59 59),Z3957,Z548⟩,⟨(R u18 Z972 18),(R (R Z2642 u119 119) u123 123),Z4043,(R u18 Z972 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3198 u61 61) u64 64),Z4146,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1796,Z3828,(R u8 (R u4 Z146 4) 8)⟩,⟨Z633,Z2257,(R Z3974 u79 79),Z633⟩,⟨(R u82 Z1107 82),Z2697,(R Z4074 u117 117),(R u82 Z1107 82)⟩,⟨Z1430,Z3451,(R Z4165 u121 121),Z1430⟩⟩,⟨⟨Z342,(R u98 Z1948 98),Z3873,Z342⟩,⟨(R (R Z824 u72 72) u79 79),Z2331,Z4000,(R (R Z824 u72 72) u79 79)⟩,⟨Z1210,Z2898,Z4100,Z1210⟩,⟨Z1516,Z3559,Z1516,Z1516⟩⟩,⟨⟨Z455,Z2076,Z3933,Z455⟩,⟨(R u82 Z910 82),(R (R Z2539 u117 117) u121 121),Z4026,(R u82 Z910 82)⟩,⟨(R u18 Z1299 18),Z3007,(R Z4126 u109 109),(R u18 Z1299 18)⟩,⟨Z1644,Z3718,Z1644,Z1644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1742 98),Z3787,(R u65 Z28 65)⟩,⟨(R Z560 u79 79),(R (R Z2219 u111 111) u123 123),(R Z3961 u79 79),(R Z560 u79 79)⟩,⟨(R u82 Z1007 82),Z2647,(R Z4047 u121 121),(R u82 Z1007 82)⟩,⟨Z1394,Z3317,(R Z4153 u117 117),Z1394⟩⟩,⟨⟨(R u1 Z213 1),Z1852,Z3835,(R u1 Z213 1)⟩,⟨(R u93 Z652 93),Z2268,(R (R Z3978 u79 79) u121 121),(R u93 Z652 93)⟩,⟨(R u82 Z1120 82),(R (R Z2722 u55 55) u61 61),(R Z4078 u126 126),(R u82 Z1120 82)⟩,⟨Z1438,Z3462,Z1438,Z1438⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3877,(R (R Z350 u72 72) u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2345,(R Z4011 u121 121),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1217,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4107,Z1217⟩,⟨(R u93 Z1528 93),Z3616,(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z2116 u109 109) u121 121),(R Z3939 u126 126),(R Z507 u66 66)⟩,⟨Z917,(R u98 (R u82 Z2577 82) 98),Z4030,Z917⟩,⟨(R u82 Z1325 82),Z3071,(R (R Z4130 u109 109) u121 121),(R u82 Z1325 82)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3724,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1765,Z3801,(R u65 Z32 65)⟩,⟨(R Z588 u16 16),Z2229,(R Z3966 u79 79),(R Z588 u16 16)⟩,⟨(R Z1044 u29 29),Z2665,Z4066,(R Z1044 u29 29)⟩,⟨Z1421,Z3328,(R Z4157 u126 126),Z1421⟩⟩,⟨⟨(R u65 Z231 65),Z1882,Z3854,(R u65 Z231 65)⟩,⟨(R (R Z697 u6 6) u16 16),Z2285,Z3983,(R (R Z697 u6 6) u16 16)⟩,⟨Z1156,Z2755,Z4086,Z1156⟩,⟨(R u93 Z1478 93),Z3495,(R u93 Z1478 93),(R u93 Z1478 93)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2010 u111 111) u119 119),(R Z3919 u79 79),(R u1 Z417 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2380 u109 109) u126 126),(R Z4016 u126 126),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,(R (R Z2938 u59 59) u61 61),Z4112,Z1235⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3632,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨Z519,(R u98 Z2154 98),Z3944,Z519⟩,⟨Z951,Z2594,Z4035,Z951⟩,⟨(R u82 Z1334 82),(R (R Z3096 u59 59) u64 64),Z4135,(R u82 Z1334 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3738,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1780,Z3808,(R u65 Z127 65)⟩,⟨(R Z616 u68 68),Z2242,(R Z3970 u79 79),(R Z616 u68 68)⟩,⟨Z1076,Z2690,Z4070,Z1076⟩,⟨Z1426,Z3341,(R (R Z4161 u117 117) u126 126),Z1426⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1910 34),Z3861,(R u65 Z238 65)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R (R Z2300 u47 47) u61 61),Z3992,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2800 u117 117) u126 126),Z4096,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u125 (R u93 Z1492 93) 125),Z3524,(R u125 (R u93 Z1492 93) 125),(R u125 (R u93 Z1492 93) 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u40 (R u8 Z2027 8) 40),Z3925,(R u65 Z447 65)⟩,⟨(R u82 Z903 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4022,(R u82 Z903 82)⟩,⟨(R u93 Z1267 93),Z2971,(R Z4121 u121 121),(R u93 Z1267 93)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3682,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z530,Z2170,(R Z3951 u109 109),Z530⟩,⟨Z962,(R (R Z2619 u55 55) u59 59),Z4039,Z962⟩,⟨Z1370,(R (R Z3119 u123 123) u128 128),Z4139,Z1370⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3758,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1735 98),Z3765,(R u65 Z25 65)⟩,⟨Z554,Z2205,(R Z3958 u121 121),Z554⟩,⟨(R u82 Z997 82),(R Z2644 u123 123),Z4044,(R u82 Z997 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3199 u61 61) u64 64),(R Z4148 u121 121),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u98 Z1827 98),Z3829,(R u8 (R u4 Z158 4) 8)⟩,⟨(R Z639 u29 29),Z2259,(R Z3975 u79 79),(R Z639 u29 29)⟩,⟨(R u82 Z1113 82),Z2699,Z4075,(R u82 Z1113 82)⟩,⟨Z1432,Z3456,(R (R Z4166 u121 121) u126 126),Z1432⟩⟩,⟨⟨Z345,(R u98 Z1949 98),Z3874,Z345⟩,⟨(R (R Z825 u72 72) u79 79),Z2332,Z4006,(R (R Z825 u72 72) u79 79)⟩,⟨Z1212,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4102 u126 126),Z1212⟩,⟨Z1519,Z3561,Z1519,Z1519⟩⟩,⟨⟨Z460,Z2083,Z3934,Z460⟩,⟨(R u82 Z912 82),(R u34 (R u18 Z2551 18) 34),Z4027,(R u82 Z912 82)⟩,⟨(R u82 Z1316 82),(R (R Z3012 u121 121) u126 126),(R Z4127 u109 109),(R u82 Z1316 82)⟩,⟨Z1646,Z3719,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 (R Z1745 u66 66) 98),Z3789,(R u65 Z29 65)⟩,⟨Z565,(R (R Z2221 u111 111) u123 123),(R Z3962 u79 79),Z565⟩,⟨(R u82 Z1009 82),Z2652,Z4048,(R u82 Z1009 82)⟩,⟨Z1404,Z3323,Z4154,Z1404⟩⟩,⟨⟨(R u65 Z221 65),Z1860,Z3837,(R u65 Z221 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2273,(R Z3979 u79 79),(R (R Z666 u79 79) u109 109)⟩,⟨Z1126,(R (R Z2724 u55 55) u61 61),Z4080,Z1126⟩,⟨Z1439,Z3463,Z1439,Z1439⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3878,(R (R Z351 u72 72) u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2368,(R Z4012 u121 121),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1223,(R (R Z2933 u59 59) u61 61),Z4108,Z1223⟩,⟨(R u93 Z1529 93),Z3617,(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2145 98),(R Z3940 u79 79),(R Z510 u66 66)⟩,⟨Z948,(R u98 (R u82 Z2583 82) 98),(R Z4031 u121 121),Z948⟩,⟨(R u82 Z1328 82),(R (R Z3092 u59 59) u64 64),(R Z4131 u109 109),(R u82 Z1328 82)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3733,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1766,Z3803,(R (R u65 Z34 65) u66 66)⟩,⟨Z597,Z2230,(R Z3967 u79 79),Z597⟩,⟨(R u93 Z1051 93),Z2678,Z4067,(R u93 Z1051 93)⟩,⟨Z1423,Z3333,(R Z4158 u117 117),Z1423⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1899 u109 109) u117 117),Z3858,(R u65 Z232 65)⟩,⟨Z718,Z2294,Z3984,Z718⟩,⟨Z1161,Z2761,Z4090,Z1161⟩,⟨(R u125 (R u93 Z1480 93) 125),Z3496,(R u125 (R u93 Z1480 93) 125),(R u125 (R u93 Z1480 93) 125)⟩⟩,⟨⟨(R u65 Z434 65),(R u40 (R u8 Z2015 8) 40),Z3921,(R u65 Z434 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2435,Z4017,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1256 u29 29),Z2965,(R Z4113 u126 126),(R Z1256 u29 29)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3635,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨Z520,(R u98 Z2157 98),Z3946,Z520⟩,⟨Z952,Z2597,Z4036,Z952⟩,⟨Z1337,Z3111,(R Z4136 u117 117),Z1337⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3739,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1789,Z3823,(R u65 Z128 65)⟩,⟨(R Z617 u68 68),Z2250,(R (R Z3971 u79 79) u109 109),(R Z617 u68 68)⟩,⟨(R u18 Z1081 18),Z2691,Z4071,(R u18 Z1081 18)⟩,⟨Z1427,Z3437,(R Z4162 u121 121),Z1427⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1922 34),Z3862,(R u65 Z239 65)⟩,⟨Z815,(R (R Z2302 u47 47) u61 61),Z3994,Z815⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2804 u117 117) u126 126),(R Z4097 u121 121),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u125 (R u93 Z1493 93) 125),Z3538,(R u125 (R u93 Z1493 93) 125),(R u125 (R u93 Z1493 93) 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u40 (R u8 Z2031 8) 40),Z3927,(R u65 Z449 65)⟩,⟨(R u82 Z906 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z4023,(R u82 Z906 82)⟩,⟨(R u93 Z1273 93),Z2972,Z4122,(R u93 Z1273 93)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3683,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨Z541,(R (R Z2191 u47 47) u59 59),Z3952,Z541⟩,⟨Z963,(R (R Z2620 u55 55) u59 59),(R Z4040 u109 109),Z963⟩,⟨Z1375,(R (R Z3120 u123 123) u128 128),(R Z4140 u126 126),Z1375⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3759,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1736 98),Z3784,(R u65 Z26 65)⟩,⟨Z558,(R (R Z2217 u111 111) u123 123),Z3959,Z558⟩,⟨(R u82 Z998 82),(R (R Z2645 u119 119) u123 123),(R Z4045 u117 117),(R u82 Z998 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3200 u61 61) u64 64),Z4150,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R u98 Z1828 98),Z3830,Z194⟩,⟨(R Z644 u29 29),Z2261,(R (R Z3976 u79 79) u117 117),(R Z644 u29 29)⟩,⟨(R u82 Z1114 82),Z2706,(R Z4076 u121 121),(R u82 Z1114 82)⟩,⟨Z1433,Z3458,(R Z4167 u126 126),Z1433⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z1955 u104 104),Z3875,(R (R Z347 u72 72) u79 79)⟩,⟨(R (R Z827 u72 72) u79 79),Z2333,(R Z4008 u117 117),(R (R Z827 u72 72) u79 79)⟩,⟨Z1213,(R (R Z2907 u119 119) u128 128),(R Z4104 u109 109),Z1213⟩,⟨Z1520,Z3613,Z1520,Z1520⟩⟩,⟨⟨Z472,Z2094,(R Z3937 u121 121),Z472⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2557 18) 34),Z4028,(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),(R (R Z3013 u121 121) u126 126),(R (R Z4128 u109 109) u117 117),(R u82 Z1319 82)⟩,⟨Z1649,Z3721,Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1746,Z3791,(R u65 Z30 65)⟩,⟨(R u4 Z567 4),(R (R Z2222 u111 111) u123 123),(R Z3963 u79 79),(R u4 Z567 4)⟩,⟨(R u82 Z1011 82),Z2654,(R Z4049 u126 126),(R u82 Z1011 82)⟩,⟨Z1413,Z3325,(R Z4155 u121 121),Z1413⟩⟩,⟨⟨(R u65 Z225 65),Z1866,Z3839,(R u65 Z225 65)⟩,⟨Z671,Z2275,(R (R Z3980 u79 79) u126 126),Z671⟩,⟨Z1129,(R (R Z2726 u55 55) u61 61),Z4082,Z1129⟩,⟨Z1444,Z3467,Z1444,Z1444⟩⟩,⟨⟨Z406,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3879,Z406⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2378 u109 109) u126 126),Z4013,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1226,(R (R Z2934 u59 59) u61 61),(R Z4109 u117 117),Z1226⟩,⟨(R u93 Z1532 93),Z3619,(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩,⟨⟨Z512,(R u98 Z2148 98),Z3942,Z512⟩,⟨Z949,(R u98 (R u82 Z2586 82) 98),Z4032,Z949⟩,⟨(R u82 Z1329 82),(R (R Z3093 u59 59) u64 64),(R (R Z4132 u109 109) u126 126),(R u82 Z1329 82)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3735,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1777,Z3805,(R u65 Z125 65)⟩,⟨Z598,Z2233,(R Z3968 u79 79),Z598⟩,⟨(R u93 Z1063 93),Z2680,Z4068,(R u93 Z1063 93)⟩,⟨Z1424,Z3335,(R (R Z4159 u117 117) u121 121),Z1424⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1903 u109 109) u117 117),Z3859,(R u65 Z233 65)⟩,⟨Z720,(R (R Z2297 u47 47) u61 61),Z3987,Z720⟩,⟨Z1167,Z2762,Z4092,Z1167⟩,⟨(R u125 (R u93 Z1482 93) 125),Z3517,(R u125 (R u93 Z1482 93) 125),(R u125 (R u93 Z1482 93) 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u40 (R u8 Z2020 8) 40),Z3922,(R u65 Z443 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4019,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u93 Z1262 93),Z2966,Z4115,(R u93 Z1262 93)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3639,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨Z522,(R u98 Z2160 98),Z3948,Z522⟩,⟨Z960,(R (R Z2615 u55 55) u59 59),Z4037,Z960⟩,⟨(R u31 Z1353 31),Z3117,Z4137,(R u31 Z1353 31)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3741,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1790,Z3826,(R u65 Z129 65)⟩,⟨Z618,Z2254,(R Z3972 u79 79),Z618⟩,⟨(R u18 Z1083 18),Z2692,Z4072,(R u18 Z1083 18)⟩,⟨Z1428,Z3439,Z4163,Z1428⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u98 Z1936 98),Z3864,(R (R Z295 u66 66) u72 72)⟩,⟨Z819,Z2329,Z3996,Z819⟩,⟨(R (R Z1180 u95 95) u119 119),Z2859,(R Z4098 u121 121),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R u93 Z1494 93) u95 95),Z3539,(R (R u93 Z1494 93) u95 95),(R (R u93 Z1494 93) u95 95)⟩⟩,⟨⟨(R u65 Z450 65),Z2064,Z3929,(R u65 Z450 65)⟩,⟨(R u82 Z907 82),Z2499,(R Z4024 u109 109),(R u82 Z907 82)⟩,⟨(R Z1285 u121 121),Z2977,(R Z4123 u126 126),(R Z1285 u121 121)⟩,⟨Z1606,Z3684,Z1606,Z1606⟩⟩,⟨⟨Z542,(R (R Z2193 u47 47) u59 59),Z3954,Z542⟩,⟨Z966,Z2630,Z4041,Z966⟩,⟨Z1381,(R (R Z3122 u123 123) u128 128),Z4142,Z1381⟩,⟨(R u98 Z1730 98),Z3760,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
