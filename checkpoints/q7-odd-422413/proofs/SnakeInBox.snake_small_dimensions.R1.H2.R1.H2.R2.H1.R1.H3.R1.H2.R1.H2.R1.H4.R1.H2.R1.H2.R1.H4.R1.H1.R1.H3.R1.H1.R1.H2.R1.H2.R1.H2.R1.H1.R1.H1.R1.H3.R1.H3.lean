import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14832738507) (lf 3260709) (lf 9518817198302440800262)) (node (lf 120407060603019) (lf 12765570287955624935450) (lf 3375473) (lf 120407060603019)) (node (lf 11611234445) (lf 128108608430249) (lf 286750) (lf 11611234445)) (node (lf 11658900734476825231388) (lf 139104933028083) (lf 15704342586) (lf 11658900734476825231388))) (node (node (lf 5033517067) (lf 63227757764691) (lf 3522871) (lf 5033517067)) (node (lf 157236471259158) (lf 139103053766869) (lf 3187075) (lf 157236471259158)) (node (lf 63225878454323) (lf 129758144512170) (lf 376867) (lf 63225878454323)) (node (lf 811075) (lf 1693423836756508728) (lf 128656685744206) (lf 811075))) (node (node (lf 82814444134824463330082835) (lf 1745107) (lf 3244363) (lf 82814444134824463330082835)) (node (lf 1482925) (lf 1810593) (lf 10200834072) (lf 1482925)) (node (lf 9002857885867424759956) (lf 132507057627309) (lf 16912769148) (lf 9002857885867424759956)) (node (lf 127008023109831) (lf 139104060407996) (lf 133055537627226) (lf 127008023109831))) (node (node (lf 47832447049751) (lf 1761493) (lf 3490139) (lf 47832447049751)) (node (lf 15637815465) (lf 1612345848116297766) (lf 10469269532) (lf 15637815465)) (node (lf 16711622837) (lf 1666395641519816786) (lf 13825065014) (lf 16711622837)) (node (lf 120410416455883) (lf 3383707) (lf 133057014022256) (lf 120410416455883)))) (node (node (node (lf 1204363) (lf 1062970472097464460) (lf 3162411) (lf 1204363)) (node (lf 51131384569877) (lf 120960977617050) (lf 3359091) (lf 51131384569877)) (node (lf 12684992653) (lf 1080992019110232232) (lf 475166) (lf 12684992653)) (node (lf 1135011022027194524) (lf 139104664576181) (lf 16912449594) (lf 1135011022027194524))) (node (node (lf 13624254603) (lf 63227757748243) (lf 3440955) (lf 13624254603)) (node (lf 1319065) (lf 16980353237) (lf 3416479) (lf 1319065)) (node (lf 133602810945683) (lf 68727060930667) (lf 1335354) (lf 133602810945683)) (node (lf 1745101) (lf 70926889558077) (lf 138552290541646) (lf 1745101))) (node (node (lf 12013756563) (lf 2007253) (lf 3178833) (lf 12013756563)) (node (lf 56628540153895) (lf 106993846205060452603936802) (lf 10201096216) (lf 56628540153895)) (node (lf 1396146674501828646) (lf 1135039063399170220) (lf 13825065006) (lf 1396146674501828646)) (node (lf 1035945575865450695) (lf 8658067569) (lf 16107044965) (lf 1035945575865450695))) (node (node (lf 1269787) (lf 1761433) (lf 3162467) (lf 1269787)) (node (lf 58827026571307) (lf 127558852821190) (lf 10469457948) (lf 58827026571307)) (node (lf 33539064422427) (lf 134706483716307) (lf 15435874358) (lf 33539064422427)) (node (lf 120410282221707) (lf 3424537) (lf 138554706460786) (lf 120410282221707)))) (node (node (node (lf 581639) (lf 1504253957890457670) (lf 3457327) (lf 581639)) (node (lf 103914654638235) (lf 68725718605909) (lf 3342709) (lf 103914654638235)) (node (lf 20267261990) (lf 59930564976683) (lf 14630469662) (lf 20267261990)) (node (lf 1515681) (lf 139104664330421) (lf 15704342595) (lf 1515681))) (node (node (lf 11476885643) (lf 133604958691475) (lf 3277117) (lf 11476885643)) (node (lf 811043) (lf 16980353181) (lf 3408255) (lf 811043)) (node (lf 1482805) (lf 139104396091627) (lf 14631067738) (lf 1482805)) (node (lf 47834057990151) (lf 14020102025498824769596) (lf 128657222615126) (lf 47834057990151))) (node (node (lf 29139004497941) (lf 52232641470487) (lf 3408215) (lf 29139004497941)) (node (lf 127004935774343) (lf 133056612294818) (lf 10201374744) (lf 127004935774343)) (node (lf 1515577) (lf 16175169768) (lf 15435874350) (lf 1515577)) (node (lf 15638012103) (lf 3187075) (lf 131956831289446) (lf 15638012103))) (node (node (lf 50029859676187) (lf 2040009) (lf 3424615) (lf 50029859676187)) (node (lf 58827831861259) (lf 1908841) (lf 119857237147676) (lf 58827831861259)) (node (lf 1414162721943142426) (lf 134156727763122) (lf 16643981366) (lf 1414162721943142426)) (node (lf 129206509461643) (lf 3522845) (lf 129206509461643) (lf 129206509461643)))) (node (node (node (lf 11208417415) (lf 925775) (lf 3359031) (lf 11208417415)) (node (lf 157232243359766) (lf 14832853205) (lf 3424633) (lf 157232243359766)) (node (lf 131953275011240) (lf 1630361895557480490) (lf 16107044894) (lf 131953275011240)) (node (lf 103366442483872) (lf 2039929) (lf 117661569302606) (lf 103366442483872))) (node (node (lf 9597698182) (lf 981902380739747986) (lf 3227973) (lf 9597698182)) (node (lf 1859747) (lf 6376087583) (lf 3539327) (lf 1859747)) (node (lf 12416622771) (lf 139104127639725) (lf 16107462768) (lf 12416622771)) (node (lf 118211393167559) (lf 139104127525053) (lf 138552827412566) (lf 118211393167559))) (node (node (lf 47830836387863) (lf 12617996332616565440534) (lf 3539287) (lf 47830836387863)) (node (lf 7046897705) (lf 1892455) (lf 133051108442136) (lf 7046897705)) (node (lf 66524279136297) (lf 132506990739632) (lf 16643981358) (lf 66524279136297)) (node (lf 58829979639883) (lf 3449251) (lf 131957099724906) (lf 58829979639883))) (node (node (lf 32437673615379) (lf 1794139) (lf 3441003) (lf 32437673615379)) (node (lf 4094009387) (lf 136905372803303) (lf 131951865233436) (lf 4094009387)) (node (lf 33539064438813) (lf 66528306159701) (lf 14362001466) (lf 33539064438813)) (node (lf 1053962173263995018) (lf 3490079) (lf 1053962173263995018) (lf 1053962173263995018))))) (node (node (node (node (lf 1138823) (lf 15906480331) (lf 3309861) (lf 1138823)) (node (lf 85772310036618) (lf 120410684874907) (lf 3441009) (lf 85772310036618)) (node (lf 15906218155) (lf 136905372803273) (lf 1335326) (lf 15906218155)) (node (lf 16980091061) (lf 136905641320661) (lf 16107044922) (lf 16980091061))) (node (node (lf 1197998185629564939) (lf 63228026200147) (lf 3211577) (lf 1197998185629564939)) (node (lf 1288081172555055126) (lf 121510733455517) (lf 3219847) (lf 1288081172555055126)) (node (lf 32439284424723) (lf 129758144315562) (lf 1335342) (lf 32439284424723)) (node (lf 1459221260487196738) (lf 16712114409) (lf 131955220676686) (lf 1459221260487196738))) (node (node (lf 12013707411) (lf 14832804051) (lf 3293515) (lf 12013707411)) (node (lf 98967590600866) (lf 1802400) (lf 10200924184) (lf 98967590600866)) (node (lf 31339772796967) (lf 139104127393965) (lf 442414) (lf 31339772796967)) (node (lf 118211393151111) (lf 1056863) (lf 136354072559706) (lf 118211393151111))) (node (node (lf 117657945956498) (lf 14430150809) (lf 3539291) (lf 117657945956498)) (node (lf 15637881001) (lf 1612345848116068390) (lf 10940022812) (lf 15637881001)) (node (lf 16711622825) (lf 1666395641519816754) (lf 14362001462) (lf 16711622825)) (node (lf 129206509478091) (lf 3391755) (lf 136355548954736) (lf 129206509478091)))) (node (node (node (lf 1335435) (lf 1695823) (lf 3359023) (lf 1335435)) (node (lf 1279055281468424212) (lf 120960977551514) (lf 3391859) (lf 1279055281468424212)) (node (lf 15906349229) (lf 1117020816129196200) (lf 548894) (lf 15906349229)) (node (lf 1548465) (lf 134706483601589) (lf 13825065027) (lf 1548465))) (node (node (lf 10403045515) (lf 120410953392339) (lf 3473723) (lf 10403045515)) (node (lf 319523) (lf 14832803997) (lf 3441021) (lf 319523)) (node (lf 98968060313746) (lf 68726792478765) (lf 13825761358) (lf 98968060313746)) (node (lf 14228750536) (lf 70926889361469) (lf 119861129461846) (lf 14228750536))) (node (node (lf 14161240211) (lf 16443482325) (lf 3211601) (lf 14161240211)) (node (lf 30239724199943) (lf 133606435250403) (lf 113259898847256) (lf 30239724199943)) (node (lf 1396146674501828630) (lf 1974385) (lf 14362001454) (lf 1396146674501828630)) (node (lf 963883583378350214) (lf 8658034801) (lf 16241279077) (lf 963883583378350214))) (node (node (lf 17044376608787) (lf 14430052505) (lf 3309923) (lf 17044376608787)) (node (lf 32438747488267) (lf 127558852821158) (lf 10469531676) (lf 32438747488267)) (node (lf 1414163272303001642) (lf 134706483716275) (lf 15704342582) (lf 1414163272303001642)) (node (lf 129206375243915) (lf 3490073) (lf 138555109113976) (lf 129206375243915)))) (node (node (node (lf 4765048839) (lf 13893189830) (lf 3506479) (lf 4765048839)) (node (lf 8117288054694580748428) (lf 51133398294557) (lf 3252619) (lf 8117288054694580748428)) (node (lf 166029410254886) (lf 1630362445917470794) (lf 827422) (lf 166029410254886)) (node (lf 1450145) (lf 1135043461982863540) (lf 16107044931) (lf 1450145))) (node (node (lf 13624369291) (lf 133605361377491) (lf 3547567) (lf 13624369291)) (node (lf 1368227) (lf 9298154428528259072156) (lf 3441023) (lf 1368227)) (node (lf 3825639475) (lf 132507057873101) (lf 15436374118) (lf 3825639475)) (node (lf 56630151012359) (lf 14020102025498287898684) (lf 131955757547606) (lf 56630151012359))) (node (node (lf 46731190542357) (lf 1540282755446358086) (lf 3424599) (lf 46731190542357)) (node (lf 92370185240710) (lf 827491) (lf 126454038577176) (lf 92370185240710)) (node (lf 31339772813337) (lf 132506990739632) (lf 15704342574) (lf 31339772813337)) (node (lf 1908937) (lf 3293443) (lf 133056342933606) (lf 1908937))) (node (node (lf 32437539397651) (lf 1646745) (lf 3457383) (lf 32437539397651)) (node (lf 90067113590792198824411146) (lf 66528037642343) (lf 10469810204) (lf 90067113590792198824411146)) (node (lf 1548349) (lf 133605831098546) (lf 16912449590) (lf 1548349)) (node (lf 129207314768011) (lf 3408159) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 13356032135) (lf 184725470298188) (lf 3408183) (lf 13356032135)) (node (lf 1288081172555055126) (lf 14832853197) (lf 3449251) (lf 1288081172555055126)) (node (lf 1466419) (lf 130307900334283) (lf 16241279006) (lf 1466419)) (node (lf 581699) (lf 1693423836756607080) (lf 119860592590926) (lf 581699))) (node (node (lf 13825597578) (lf 1089988771796639890) (lf 3293509) (lf 13825597578)) (node (lf 10773348927599370633250) (lf 6376054863) (lf 3309953) (lf 10773348927599370633250)) (node (lf 12685058227) (lf 130307900154029) (lf 16241279011) (lf 12685058227)) (node (lf 127007486189767) (lf 139104597410012) (lf 126458467762266) (lf 127007486189767))) (node (node (lf 47832447000599) (lf 14430134471) (lf 3359067) (lf 47832447000599)) (node (lf 11879653543) (lf 57731273482279) (lf 136349643374616) (lf 11879653543)) (node (lf 66524279136281) (lf 1990771) (lf 16912449582) (lf 66524279136281)) (node (lf 50033081278475) (lf 3482023) (lf 133056611369066) (lf 50033081278475))) (node (node (lf 32437673615371) (lf 51133398278171) (lf 3457387) (lf 32437673615371)) (node (lf 7315365933) (lf 132506789404873) (lf 133051376877596) (lf 7315365933)) (node (lf 68723570860077) (lf 66528306159669) (lf 14630469690) (lf 68723570860077)) (node (lf 1679437) (lf 3522847) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1204359) (lf 15906611405) (lf 3326245) (lf 1204359)) (node (lf 1286173) (lf 120960977617098) (lf 3457393) (lf 1286173)) (node (lf 12685025453) (lf 136905372803241) (lf 376862) (lf 12685025453)) (node (lf 16980091053) (lf 136905641320629) (lf 16241279034) (lf 16980091053))) (node (node (lf 9597722763) (lf 63228026216531) (lf 3359035) (lf 9597722763)) (node (lf 10805813401) (lf 139103053766861) (lf 3375485) (lf 10805813401)) (node (lf 63225878470707) (lf 129207784521898) (lf 442403) (lf 63225878470707)) (node (lf 1679561) (lf 136905574121656) (lf 133054732320846) (lf 1679561))) (node (node (lf 14161191059) (lf 16443416787) (lf 3457359) (lf 14161191059)) (node (lf 1368103) (lf 1859683) (lf 10200989720) (lf 1368103)) (node (lf 31339772698647) (lf 1080994218401956012) (lf 475182) (lf 31339772698647)) (node (lf 127007486173319) (lf 25636634718) (lf 138553095848026) (lf 127007486173319))) (node (node (lf 117657945956486) (lf 1761481) (lf 3318163) (lf 117657945956486)) (node (lf 1400875) (lf 1612345298024710182) (lf 10469359644) (lf 1400875)) (node (lf 33539064487979) (lf 1666395641519685682) (lf 14630469686) (lf 33539064487979)) (node (lf 113813212455051) (lf 3391763) (lf 138554572243056) (lf 113813212455051)))) (node (node (node (lf 1335443) (lf 5302214727) (lf 3408175) (lf 1335443)) (node (lf 1279072873654468628) (lf 120410617757850) (lf 3424627) (lf 1279072873654468628)) (node (lf 166029410254886) (lf 1117024664621220008) (lf 13825064990) (lf 166029410254886)) (node (lf 1548449) (lf 139104933028053) (lf 14362001475) (lf 1548449))) (node (node (lf 11476787339) (lf 133605092925651) (lf 3506491) (lf 11476787339)) (node (lf 352291) (lf 16980353229) (lf 3359103) (lf 352291)) (node (lf 133052988022946) (lf 68727060930637) (lf 14362001443) (lf 133052988022946)) (node (lf 1630279) (lf 14020102025498824900700) (lf 14362124374) (lf 1630279))) (node (node (lf 14161436819) (lf 16443416725) (lf 3293521) (lf 14161436819)) (node (lf 56628540203047) (lf 128658297348258) (lf 117657945423896) (lf 56628540203047)) (node (lf 1396146674501730326) (lf 1657395039200706664) (lf 14630469678) (lf 1396146674501730326)) (node (lf 1035945575462789254) (lf 1729453183732744304) (lf 16912449637) (lf 1035945575462789254))) (node (node (lf 17044376608779) (lf 2040021) (lf 3342691) (lf 17044376608779)) (node (lf 58827831894059) (lf 127558852591782) (lf 113260167282716) (lf 58827831894059)) (node (lf 1414163272303001626) (lf 134156727894226) (lf 16107044918) (lf 1414163272303001626)) (node (lf 129207314800843) (lf 3391773) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 11208351879) (lf 13893189774) (lf 3522863) (lf 11208351879)) (node (lf 8117414157133615939732) (lf 68725718605853) (lf 3375481) (lf 8117414157133615939732)) (node (lf 16174686381) (lf 1630362445917470762) (lf 15435874334) (lf 16174686381)) (node (lf 12685090993) (lf 1117027414004367540) (lf 16241279043) (lf 12685090993))) (node (node (lf 13624500363) (lf 133605092909203) (lf 3178821) (lf 13624500363)) (node (lf 1400995) (lf 6376087639) (lf 3473791) (lf 1400995)) (node (lf 4094107701) (lf 132507057873069) (lf 15704809578) (lf 4094107701)) (node (lf 12027664488512300269574) (lf 14020088509751603462204) (lf 133055269191766) (lf 12027664488512300269574))) (node (node (lf 1237015) (lf 1540282755446358038) (lf 3473751) (lf 1237015)) (node (lf 126455112851618) (lf 860261) (lf 128653061865496) (lf 126455112851618)) (node (lf 66524279136309) (lf 16175169712) (lf 16107044910) (lf 66524279136309)) (node (lf 1663051) (lf 3350935) (lf 136354877866086) (lf 1663051))) (node (node (lf 32437539397643) (lf 2039961) (lf 3359083) (lf 32437539397643)) (node (lf 129204227498123) (lf 66527500754985) (lf 126454307012636) (lf 129204227498123)) (node (lf 33539064504349) (lf 2007157) (lf 548922) (lf 33539064504349)) (node (lf 981897982156300426) (lf 3440927) (lf 981897982156300426) (lf 981897982156300426)))) (node (node (node (lf 891803995751956615) (lf 1728595) (lf 3424567) (lf 891803995751956615)) (node (lf 1288081172555055126) (lf 16980353243) (lf 3473785) (lf 1288081172555055126)) (node (lf 32439284441139) (lf 130307900137643) (lf 16643981342) (lf 32439284441139)) (node (lf 614467) (lf 13872528070710125199416) (lf 13825253454) (lf 614467))) (node (node (lf 13825597574) (lf 6241820755) (lf 3342661) (lf 13825597574)) (node (lf 1417385) (lf 6376054815) (lf 85772107743256) (lf 1417385)) (node (lf 16443154611) (lf 139104396091597) (lf 16644333688) (lf 16443154611)) (node (lf 127008023060679) (lf 139104597409980) (lf 128657491050586) (lf 127008023060679))) (node (node (lf 30238650327059) (lf 14430134423) (lf 3391835) (lf 30238650327059)) (node (lf 12416524455) (lf 57731273252903) (lf 138548666662936) (lf 12416524455)) (node (lf 66524279021593) (lf 64329148424243) (lf 475190) (lf 66524279021593)) (node (lf 58829174300683) (lf 3514795) (lf 136355146301546) (lf 58829174300683))) (node (node (lf 50031738740763) (lf 12765570287955625001034) (lf 3539307) (lf 50031738740763)) (node (lf 11879686315) (lf 132506789404841) (lf 136349911810076) (lf 11879686315)) (node (lf 68723570860061) (lf 68727597867093) (lf 827450) (lf 68723570860061)) (node (lf 630859) (lf 3178789) (lf 630859) (lf 630859))))) (node (node (node (node (lf 1335431) (lf 15906480269) (lf 3326247) (lf 1335431)) (node (lf 51129237069845) (lf 990912328639266970) (lf 3482023) (lf 51129237069845)) (node (lf 15906250925) (lf 132506789159081) (lf 442398) (lf 15906250925)) (node (lf 16980091037) (lf 139104664576213) (lf 16643981370) (lf 16980091037))) (node (node (lf 11476770955) (lf 50033618214931) (lf 3391803) (lf 11476770955)) (node (lf 1319069) (lf 121510733389981) (lf 3391869) (lf 1319069)) (node (lf 63225610002451) (lf 1941613) (lf 1335350) (lf 63225610002451)) (node (lf 1745097) (lf 2072701) (lf 136353267253326) (lf 1745097))) (node (node (lf 12013723795) (lf 1810645) (lf 3490127) (lf 12013723795)) (node (lf 30239724216359) (lf 63229100089443) (lf 10201022488) (lf 30239724216359)) (node (lf 30239992635415) (lf 1135037413930401964) (lf 548910) (lf 30239992635415)) (node (lf 127008023044231) (lf 8658067577) (lf 15704342629) (lf 127008023044231))) (node (node (lf 1261038683667218452) (lf 2040023) (lf 3514795) (lf 1261038683667218452)) (node (lf 32438747504683) (lf 128108608643271) (lf 10469425180) (lf 32438747504683)) (node (lf 33539064487963) (lf 1666395090623021106) (lf 827446) (lf 33539064487963)) (node (lf 129207314784459) (lf 3522835) (lf 136355683172466) (lf 129207314784459)))) (node (node (node (lf 89070240874630) (lf 52232104534087) (lf 3440943) (lf 89070240874630)) (node (lf 1279072875734867994) (lf 1810525) (lf 3539315) (lf 1279072875734867994)) (node (lf 20267261994) (lf 1925227) (lf 14362001438) (lf 20267261994)) (node (lf 1515697) (lf 139104933028021) (lf 15435874371) (lf 1515697))) (node (node (lf 13624270987) (lf 133605361361107) (lf 3522875) (lf 13624270987)) (node (lf 417827) (lf 14832738461) (lf 3383707) (lf 417827)) (node (lf 133052920774802) (lf 68727060930605) (lf 14362632278) (lf 133052920774802)) (node (lf 56630687948871) (lf 14020102025498824900668) (lf 126458199326806) (lf 56630687948871))) (node (node (lf 15944596496403) (lf 1761367) (lf 3359063) (lf 15944596496403)) (node (lf 88858040197222780681601030) (lf 133056343859362) (lf 119856968712216) (lf 88858040197222780681601030)) (node (lf 1396146124410372118) (lf 132507057856689) (lf 827438) (lf 1396146124410372118)) (node (lf 1646791) (lf 3162371) (lf 128658296356966) (lf 1646791))) (node (node (lf 32437673631771) (lf 1745049) (lf 3359079) (lf 32437673631771)) (node (lf 58827026554891) (lf 127008761233574) (lf 117658213859356) (lf 58827026554891)) (node (lf 1414163272302936090) (lf 134156727894194) (lf 16241279030) (lf 1414163272302936090)) (node (lf 120410416439435) (lf 3490077) (lf 120410416439435) (lf 120410416439435)))) (node (node (node (lf 13355835527) (lf 13893157006) (lf 3391797) (lf 13355835527)) (node (lf 8117414155484147122316) (lf 68725718556701) (lf 3408249) (lf 8117414155484147122316)) (node (lf 16174686377) (lf 1630362445917274154) (lf 15704342558) (lf 16174686377)) (node (lf 12685025441) (lf 1135043461982617780) (lf 16912449603) (lf 12685025441))) (node (node (lf 112161729912970) (lf 133605361344659) (lf 3195205) (lf 112161729912970)) (node (lf 1466531) (lf 6376087631) (lf 3506559) (lf 1466531)) (node (lf 93091568025198314593337364) (lf 139104127639757) (lf 16107044899) (lf 93091568025198314593337364)) (node (lf 12027736550504384708614) (lf 139104664527037) (lf 136353804124246) (lf 12027736550504384708614))) (node (node (lf 30238650343447) (lf 1540282755446259734) (lf 3490135) (lf 30238650343447)) (node (lf 3825541159) (lf 958565) (lf 131951596797976) (lf 3825541159)) (node (lf 31339772715033) (lf 16175136944) (lf 16241279022) (lf 31339772715033)) (node (lf 50033081294923) (lf 3416479) (lf 138553901154406) (lf 50033081294923))) (node (node (lf 50031738724379) (lf 1117010369560772760) (lf 3391851) (lf 50031738724379)) (node (lf 94569476931722) (lf 66528037642281) (lf 128653330300956) (lf 94569476931722)) (node (lf 68723570860085) (lf 68727597867123) (lf 13825065018) (lf 68723570860085)) (node (lf 1053955576194228362) (lf 3473695) (lf 1053955576194228362) (lf 1053955576194228362)))) (node (node (node (lf 204807) (lf 50033618231379) (lf 3506487) (lf 204807)) (node (lf 157236471259162) (lf 14832853149) (lf 3539321) (lf 157236471259162)) (node (lf 63225610018867) (lf 129758144512202) (lf 16912449566) (lf 63225610018867)) (node (lf 680003) (lf 1693423836756607032) (lf 126457662455886) (lf 680003))) (node (node (lf 1204243) (lf 7852433491) (lf 3211591) (lf 1204243)) (node (lf 1482921) (lf 6375989279) (lf 10200793112) (lf 1482921)) (node (lf 16443220149) (lf 139104396091565) (lf 16912449571) (lf 16443220149)) (node (lf 127007083520135) (lf 139104597278908) (lf 131956025983066) (lf 127007083520135))) (node (node (lf 30238650327047) (lf 118211594469526) (lf 3440987) (lf 30238650327047)) (node (lf 15637749927) (lf 1612345848116297798) (lf 10469228572) (lf 15637749927)) (node (lf 11511025036863824265240) (lf 63228563054643) (lf 548918) (lf 11511025036863824265240)) (node (lf 99739700883462732043010058) (lf 3547567) (lf 138554169589866) (lf 99739700883462732043010058))) (node (node (lf 120407060603027) (lf 12765570287955625000986) (lf 3285391) (lf 120407060603027)) (node (lf 12684992683) (lf 136904835915945) (lf 138548935098396) (lf 12684992683)) (node (lf 11658900734477227950124) (lf 112434676557187076642734132) (lf 15435874362) (lf 11658900734477227950124)) (node (lf 761933) (lf 3195173) (lf 761933) (lf 761933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a2f6c4af08dd 0x17c623885ef8936 0x8222f9c02d0429 0x1f404e41018202) (w 0x17de24d84988beb 0x120e24c849b0905 0x6aa24cc2cb05d1 0x12bc205426b84d6)) (q (w 0x17e6179839a8817 0x17ee1f084ad0789 0x12b22fec4af0929 0x17b424a45ff895e) (w 0x109625784248c03 0x1252301c3db08e5 0x18161e285ff8bfe 0x17f420c46078bf2))) (q (q (w 0x18260f682848bfb 0xc32305c1c10425 0xac10a460d81be 0x183e0f7828b0057) (w 0x27c308c3df07f5 0x1856066810c8c27 0x85a30bc40b0901 0x12dc1e24619802a)) (q (w 0xf141ef84b88c37 0x121c1fb43fb87f6 0x334088461d8822 0x188603e809e8c3f) (w 0x1424311c0ed021d 0x120c1a646258a0a 0x120e19482f30742 0x4e40954627878e)))) (q (q (q (w 0x18ae20781108c53 0xb0a316c33106a1 0x14bc007462f8152 0x18ce1f084a48c63) (w 0x111a222c4870889 0x18d6209844788ce 0x14421ecc3d90839 0x2040074637856a)) (q (w 0x12bc22d408180fe 0x18e61ee842c88b7 0xfcc31dc4a9084d 0x18e631c84608c7b) (w 0x1292298c531001d 0x14a4007463f88b6 0x10f61ea843c8a53 0xf12320c4050346))) (q (q (w 0xab416146438966 0x9cc13781ab0c8b 0xab415481aa8c8f 0xa940f0828a8c93) (w 0x98e131826a8c97 0x1042135c29d0585 0xaf42dc464d87b6 0xaf42cc464f8a3e)) (q (w 0xaec28745998a1a 0x5b22ccc599057e 0xf7420f46518236 0x114a329c3f9029a) (w 0x19561fa84538936 0x12bc227465784ae 0xf641fa444f892a 0x149e293800e8cb3))))) (q (q (q (q (w 0x104432dc4870969 0x1052208c111078a 0x1976088841587be 0x129a32fc2a50355) (w 0xf741fc46618952 0x198e323857287bb 0x30a04dc6570135 0x10d40d1452f8a5e)) (q (w 0x15062a080c28ccb 0xf5605d83d50809 0x106a202c1ef0515 0x199e0a7816d0c76) (w 0xc82334c38106dd 0x12a422e466b8596 0x19be1e3851e8cdb 0x85a338c6590131))) (q (q (w 0x184404c46738382 0x19de22283f68ceb 0x19e62d982f90b5d 0x115233dc33d06a9) (w 0x17bc20e467d8c06 0x135a2f7c111083b 0x152a33fc4dd0792 0xe2340c505057a)) (q (w 0x1a0e10b8213005e 0xb0c10982010355 0x195e32b80a08d0b 0x1412343c5050a96) (w 0x143a344c549057e 0xae42d546378c6e 0xa1231bc637057a 0xae42e1468b83de)))) (q (q (q (w 0xbcc171468d8a3a 0x147415f85a68d1f 0x147415e85b68d23 0x1a56291800e8d27) (w 0x282295c52b001d 0xd5a34bc1110c3a 0x13d234cc0db01be 0x1a6e2bf851500de)) (q (w 0xfe425bc467096d 0x1a7e1fd80a08d3b 0x1212350c1d306ad 0x42c19143db87b6) (w 0x12bc23a448581fe 0x5ba351c49508eb 0xd32352c17d01da 0x126c24646178c2e))) (q (q (w 0x1aa625784888d4f 0x85a355c0e306ad 0x3342dd41c38386 0x12a420d46ad8aca) (w 0x18ce31984888d5f 0x44a358c4950741 0x12841e7441d883a 0x2ec00083fd0d67)) (q (w 0x1ade07480ef0d6b 0x147235cc2f10739 0x12a424546bb86ee 0x1af635484948917) (w 0x12241f08495073d 0x17f41cf44898786 0x12241b282510296 0x3b408942518786)))))) (q (q (q (q (q (w 0x1afe19383508913 0x147a360c3dd0131 0xf3c00046bb8d76 0x10640a543cf87a2) (w 0xf4624a811b07c2 0x10321f0c37706c9 0x1b0e21384198952 0x156206ac0b301a9)) (q (w 0x5c2362c58701da 0xf7c21746c7824a 0x10be06682e487bf 0x1292167c0b9059d) (w 0xddc1284425884a 0x1ac617986b08d93 0xc82365c2f30741 0xdd41dd46cd8662))) (q (q (w 0xdd40b983be8d9f 0x1b4e19883ba8da3 0xa1432fc2a10cbd 0x1b5e12483948dab) (w 0x56c02b86710295 0x11ee243847a8db3 0x4fc1dd442b8856 0x4940b646db8782)) (q (w 0x1b7e07683168dbb 0x106c370c4a908ed 0x123424d84788dc7 0x1b961ef816a891b) (w 0x11da373c2fb06a1 0x92c1e044198832 0x1ba61ba839e88ef 0xf5e1eb840d021d)))) (q (q (q (w 0x1b2a375c1ed0519 0xca41d946cb8786 0x1bbe0e781aa8ddb 0xa32378c2410355) (w 0x126c23846f38466 0x185e30b81108deb 0xa1237bc29b0355 0xa6c14246f98532)) (q (w 0x6400d825e8df7 0x1bf612381aa8033 0xa2237fc2650355 0xc2a380c1ab0532) (w 0x1c0e1a8835501c2 0x53237fc2610dfd 0x9c40d54705883a 0x1abe357845c8e0f))) (q (q (w 0xa221ebc3d7084d 0x90c0d544278402 0x1c2e14d86fe8e13 0x127a37bc2990ded) (w 0x1bd4315470d8cba 0x1c3e326810e8c57 0x1c36066870d0d95 0x68c00086b30869)) (q (w 0x14c027801f086b 0x48c35a46b380ce 0x6a413b4711823a 0xbc41d24713834a) (w 0x1c5e36186c68e2b 0x5ba320c6410175 0x9241dd471987ae 0x152415d854a8e37))))) (q (q (q (q (w 0x107620e814e8e3b 0xad42a6471f819a 0x8642aa47218a96 0xdb2392c5490e47) (w 0x7b410947278496 0x1cae14e83be8e53 0xa32396c1cf04bd 0x1240414427884e)) (q (w 0xaf402c809c8e5f 0x1cce25483f28e63 0x1cd60b6863d013d 0x1cde1e285ff073d) (w 0x19b4258473986ee 0x1cf61e2827d0e77 0x49413f86af0295 0xb2c1b646af844a))) (q (q (w 0x1d0631e816e8e7f 0xa24142803303ed 0x52c32c80a08e87 0x1d1e10283468e8b) (w 0xc4a1a9c11706a5 0xbe41ab47498652 0x1cce399845c8e97 0x1f4140874d8bea)) (q (w 0x89c10f84348e9f 0x9cc13781aa843f 0x1d461368706886b 0x1d4e0ec80710501) (w 0xd5c1a881070e8d 0x12bc240834c8eab 0x1d66037809c8eaf 0x1a0a3adc1c104bd)))) (q (q (q (w 0xaa3aec217002a 0x1a7404f402b8066 0xcdc18f469d878a 0x196632c814a8ebf) (w 0xcc42ad4761813a 0x1d8e1e583c70aaa 0x1d9612a86550141 0xfe623383f90145)) (q (w 0x13923b3c2fd05d5 0xebc14a8173012e 0x12dc22b4769875a 0x17d225bc257078a) (w 0x12c41e243fb87f6 0x129c25484b08ed7 0xeb43b6c3c50963 0x1dc625283ae8edf))) (q (q (w 0x30c1a480d10ecd 0xf1432d847281a3 0x1554179865b85be 0x1dd605486468ee7) (w 0x84a3bbc1a90dfd 0x115a3bcc777039a 0x18425b445788ce 0xf1425883b2896f)) (q (w 0x150c25b85048963 0x15442a481af056e 0xb7c3ab846e896f 0x12dc2a5446f85e6) (w 0x1d5e2a6877904c2 0x1de6095800901ed 0x5c43bdc3df0971 0x10941d9477d878a))))))) (q (q (q (q (q (q (w 0x46c2a2817d02da 0x148c04084e500d2 0xa84125855b06e2 0x1d5c1468285051e) (w 0x181c2aa4081864e 0xa86124836c8497 0x206040831b8636 0x12e4210c4330841)) (q (w 0x56c3abc3c50296 0x5f4272477f80b6 0x1e0e0be84b08f03 0x1e1610a80170425) (w 0x12da3c3c26d0ab1 0x15343bb854b0f0a 0x5b2040c31b0102 0x1be404044b782fa))) (q (q (w 0xb2c15040818636 0x1d8c3c340818102 0x1e140e640818102 0xb407b431b8426) (w 0x99c2378558805b 0x148c0168325058a 0xc6c0d685510aaa 0x15541e48213042a)) (q (w 0xccc19d87250ab6 0x2040d58203066e 0x8642a4446f864e 0x1dde01880f68df3) (w 0xdcc192813d0ef1 0xcec23782cb06da 0x148c04081ab0406 0x11be030809c8103)))) (q (q (q (w 0x84a3bcc7310a09 0x1e1e2aa86f904b6 0x80c3c3831b0df1 0x20237cc5550102) (w 0x1bc237cc6f90de2 0x1be604086f90666 0x9523c3c2f305bd 0x3dc192478988a6)) (q (w 0x80c19d80090f17 0x1bc23c6c1ab0472 0x1ddc145478f866e 0x80c102833b064a) (w 0xb2c19dc22f0356 0x148c122878c8eef 0x99c13c86f90596 0x90411c478d8102))) (q (q (w 0x9e43c6836f009a 0x20413386f90596 0x1e3419d854c8f1b 0x1be416580810a46) (w 0x10e621c81a28677 0x1e36175801b0395 0xb410a479185d2 0xba430682ee8f27)) (q (w 0xdbc1ba87688c1b 0x12c02680450ab6 0x8e419b8205040e 0xb2c04083270356) (w 0x2023b4c2790df2 0x1144129479584b6 0x1da4253c4a70952 0x152c0d68081043a))))) (q (q (q (q (w 0x18343ca82790e42 0x90419d86f90596 0x1ddc2a642798102 0x1be4040852304f2) (w 0x7c43c9832484f3 0xbba19dc2cb001e 0xb2c19d81c50c32 0x18660fa878a8677)) (q (w 0xc0e580d305dd 0xb2c3c882fd0c32 0xcd4291833a8c33 0x8c4117822d0c32) (w 0x9e419a83330356 0x8c637c80810a46 0xf242aa83330ea1 0x1d8c2ac878f0ab6))) (q (q (w 0x130a040c0810462 0x8c62a1815b0152 0xc8a13cc3810775 0x1f40b8433b8be6) (w 0x156c32482788c33 0x78c18d42798792 0x99c39286f98356 0x1da60f386fa8ec7)) (q (w 0x16426147778a9a 0xa023c5c27504ae 0x10ec0d1478f80fa 0x1e4e15c83c48877) (w 0x14143c986fb0a99 0xb7c2398487096a 0xc7c10982c5035a 0x155417983cb03c6)))) (q (q (q (w 0x17fc1d046fb8aa2 0xdb22ffc15b0f26 0x17e416f8375058a 0x12bc24d849508e2) (w 0xbcc1e584ad0966 0xdcc09e83968f2b 0x1e541e2479786da 0x15442aa85590796)) (q (w 0x68c21e84068f2b 0xb841be815d019e 0x125423885f90742 0x12b425984af0936) (w 0x151c28285ff0f26 0xbcc1e5854f0a42 0xe9c3cb82c50ab2 0x57630283a0819f))) (q (q (w 0x6cc067437d82b6 0x15442aa82b70f2a 0x152413484c30eee 0x6ac0fd80810df6) (w 0xf12067c7630ab2 0x6bc32d41b3896a 0xf2c15a86f90a92 0x15442aa855905e6)) (q (w 0x1d8c1d38797058a 0x6ac3bb80cf0a96 0x85401280f6819f 0x78c19184850412) (w 0xadc302839a804b 0xf041ba80250a92 0x20429186490776 0x156417983cb0356)))))) (q (q (q (q (q (w 0x156c2a885550ec6 0x79c36a4025819e 0x101c012854c880f 0x960d580cf0ab6) (w 0x8541aa80fd0059 0x3da016c1e30646 0xc7c19081eb01fa 0x11543c58504819f)) (q (w 0xb1416f8473090e 0x99c2a581af019e 0xadc1a8835505e2 0x204291802d0a92) (w 0xb601281ab0aa2 0xb401280810e05 0x3dc07e8354805b 0xc8c29184270062))) (q (q (w 0x94016854d03ce 0x1182012c0810356 0x6a43a8402d88ce 0x1dec1e240cf804a) (w 0x10f6030814a880f 0x1542230c7030aa9 0x92c2a844718ee6 0x11ce12480248497)) (q (w 0x150a243c2610049 0x9bc26184ad8efe 0x121c2a583710236 0x94067855908e6) (w 0x12be03b8544890f 0x1cba203c40702d9 0xa8c191828d0062 0x1c72259c60903da)))) (q (q (q (w 0x98439044b584c2 0xdc424384b50966 0x11ce012808108e6 0xc8418f803503e9) (w 0xcee0f8833a890f 0xe1c259c2a90775 0x14861e3855b096b 0x11ca2ffc0610a85)) (q (w 0x9406785590a42 0x1cec13f40258102 0x91c16140cf878a 0x148632483ba88e7) (w 0x1e42302c0ff01ed 0x1e5c32dc2670746 0x6ac10081e30782 0xd4302836d0542))) (q (q (w 0x9433582cb063e 0xd42012c5230102 0xfcc04f42a185f2 0x27a22ec45d0952) (w 0xf2c2ac452380e2 0x1bc4012427984f2 0xb3605c82cc8c0b 0xb42069c0b301a5)) (q (w 0x2d407b42d18172 0x4be05b812e81ef 0x4aa096c0b70259 0x2dc314412b816e) (w 0x17e61e585f88c53 0x77a0dbc19b036d 0xb5c1bf41df833a 0x3ce05680f286ff))))) (q (q (q (q (w 0xb220dac19b0369 0xae42fa42c98162 0x1ade05686b68beb 0x1a1210fc19f043d) (w 0x1a0434346fb834a 0x34600380d08d0f 0x8a000c3d30001 0xf94020402387c6)) (q (w 0x1061f3804087a7 0x2ea1f1c3fd0175 0x100405d43e587fe 0x2ee20180ba87cf) (w 0x68a09bc417026d 0x12e41e241a3886e 0xf3625d83cc878b 0x8a1f6c4a907d9))) (q (q (w 0x12a41e940238952 0x4de254813687a7 0xfaa1f4c49b07d1 0x119c1f743eb88ce) (w 0xfc621983f087df 0x11a2020c4330081 0x128420443fd8942 0xf9625183e487ff)) (q (w 0x10e20d1c4a30345 0x11fc1f344018926 0x100e232844287cf 0x2204c4650899) (w 0x119421d400188ca 0x2ce059800e882f 0x3a05cc0b9001d 0x2dc00740b5816a)))) (q (q (q (w 0x10ce281800e816f 0x3a21bc533001d 0x138c00744398a72 0x110e29e800e8877) (w 0x30a007c535001d 0x2c0614007800e 0x3600680c28017 0x30e16981a10591)) (q (w 0x1d3a164c2bd08dd 0xad4357444d8572 0x119e33e82de88cb 0x11a6321845304a5) (w 0x32237c025043a 0x62c0c781150282 0x3841d182790aaa 0x1554381835106aa))) (q (q (w 0x15240d7846f04f2 0x8e437c8045009a 0x9404087210a96 0x11be30281a90aa2) (w 0x150a067c4af019d 0x124e1d0847f82b6 0x17dc24982f308c1 0x9a42ac84c30c86)) (q (w 0x1186040855104ce 0x1184249c2b90a09 0x1554133870288c3 0x204237846104f2) (w 0x40407b44618a9a 0xc8c14d828b0062 0x1814040846103ce 0x1186060812a8203)))))))) (q (q (q (q (q (q (q (w 0x184a237c04d01ee 0x1414272849f095e 0x9dc17880a50736 0x15642a482b70f22) (w 0x12860c983548937 0x196c24d825b0c1a 0xb0c237836f06ea 0x8040f181a9006a)) (q (w 0x19ac37881e70a9a 0x204165831f004a 0x71c11c446f8202 0x155224dc04d016e) (w 0x11bc13c84a38942 0x9437882010586 0x40404082cb063e 0x2f418583568203))) (q (q (w 0x1c0c237c347020e 0x12de03b84b68953 0x12e608082cd06d9 0xd3225dc1ab0492) (w 0x6341df44e387b6 0x14ce1e3855b0a07 0x12ee0d582410975 0x14d60058007016d)) (q (w 0x130c282807d0e61 0xabc29cc2c3014a 0xf7431d84b709ca 0xb0a29ec61b0ed6) (w 0x12dc2728605855e 0x1522309c76b0c76 0x15340d482b70d0a 0x184c322855a8cb7)))) (q (q (q (w 0x153412d865b0a8a 0x6a402682390236 0x1d5c02b85048c27 0x124c08d85430462) (w 0x8e430982690986 0x404166836f009a 0x12e42a684bb0352 0x1341b746138ab2)) (q (w 0x1a16133867d8472 0x6a416686130972 0xd5225cc1010976 0xcf42904613840a) (w 0xf2c2ad85550d5f 0x15c3a246f1878e 0x1bc434285588e77 0x6a416684b906da))) (q (q (w 0x23a25cc1010976 0x124c12543f187e2 0xcf438146858a9a 0xb343cb86850de3) (w 0xdd408084bb0352 0x1902342c4b90ab2 0x14f42a2475785ea 0x46c133854b0e42)) (q (w 0x153425d82cd06e6 0x1a141c0855b0202 0x1e041d8453d8972 0x1d8e14782af0d0b) (w 0x196a3b9c169062d 0x12942fd872104b6 0xb04324855b0ec6 0x1254118839e8cb7))))) (q (q (q (q (w 0xb0c24985590bf6 0x153425d85450cb6 0x196e25c853d06ea 0x9543b1c0590a09) (w 0x130c30d84570eef 0x9d42a587210ef7 0x14f410e865b04ce 0x151403e87348a7b)) (q (w 0xf0408d81730a0a 0x1554156833d06e6 0x15641e383cb0ab6 0xf0c08084bb059a) (w 0xa0418883b48cb7 0x18ec336866102de 0x1c861d18754876b 0x1cd62ad83c90aaa))) (q (q (w 0xa540be83b507e5 0x130c272807d0e62 0x152c05480a70a0a 0x151439a82670586) (w 0x154c32d83810ab6 0x196e1e183750202 0xf2c2ad86f10aa9 0x95239ac559078e)) (q (w 0xa540be83b508a2 0x130c272807d00b2 0x152c05480a70a0a 0x151439082670586) (w 0xe042ad83c90aaa 0xf0c32d821d0e6a 0x154c25c83750a7a 0xed62a684bb0202)))) (q (q (q (w 0x1e5c1e080910105 0x1de225cc3730092 0x130c29ec61b07ba 0x99c13a854b0e3a) (w 0x78410182c30972 0x109c142806903d2 0x196e14d81a9059a 0x113e1cf844f04a9)) (q (w 0xc6a38ec06f02d9 0x6bc2a4872183c2 0x87430d845704a6 0x196c2a882330a96) (w 0x1a0408084bb076a 0x40425d865b0466 0x7a425c465b876a 0x9dc1198427050a))) (q (q (w 0x155419e82c30152 0x15641e383cb0ab6 0xa6c0d48101059a 0x12e632d84bb076a) (w 0xd6408a8117000d 0x80c05b82790aaa 0x1241c283a303d2 0x109c1b68373050a)) (q (w 0x1cd602c80a0816f 0x116430883c30a0a 0x130c05b821d0eee 0x12e413382750a96) (w 0x404166865b0786 0x2de25d83b50536 0xdca121c2430e4d 0x15621dac36f048a)))))) (q (q (q (q (q (w 0xe1c1c1855b078e 0x12ee03087448973 0x196e1088677013d 0x19de05384e500e2) (w 0x186c01684af0501 0x27c282472783b2 0xbe01781f88eef 0x15623bcc2170426)) (q (w 0x1d442a584c3095a 0xdc408d826104de 0xd1a256c1ab0492 0x1e061a88357020e) (w 0x20a3c5c18d0585 0x4ec0954793814e 0xefc08583448f2b 0x90425644b38966))) (q (q (w 0x98434044ad8356 0x12b60d584ad0f33 0x87a3cdc2950ea5 0x29c161421f8362) (w 0x186a3cfc2af0f3b 0x1e8602c83f987f2 0x150c2a2806107f5 0xb0a3d1c54b0a0a)) (q (w 0x15c1fd47a58326 0x130c28285430a8a 0x1a521fdc7a304d2 0x1e8e005800d000e) (w 0x1a723d3c21d06e1 0x56c39b47a980e2 0x1eb60c683c08f57 0x1c439847af867a)))) (q (q (q (w 0x29c26184e50f63 0xca425847b38152 0x1d52258c5530aaa 0x1e241fa47b585f2) (w 0x17fe2ff85048f13 0x80c2a482190945 0x9dc119828503c2 0xa6c16181a90152)) (q (w 0x128e25683fb0a9a 0x1a7a3dbc19306ad 0x141426187b980b2 0x1eee14d82c30152) (w 0x153425182670a96 0x15321fdc4ad07f6 0x71c12f44938926 0xa140f086888947))) (q (q (w 0x124c14d86810466 0xb0a1fdc4ad07f6 0x12e413685590a66 0x12b61fd81ab048e) (w 0x15541e387b50ab1 0x81432482790ab6 0xfec25680b70202 0x155419e84a08203)) (q (w 0x9e61e383cb0ab6 0xf242ad83810a05 0x40416182790ab2 0x1eda25cc3fb095a) (w 0x156425c855505f2 0x12b405b82c304f2 0xec2080c10107f6 0x18fc13f42798eda))))) (q (q (q (q (w 0x12b6257827e87f7 0xeb41628327090d 0x116c35384a506c2 0x113a22dc27f08be) (w 0x1ccc13f444f80b6 0x141426180710e62 0xfec1d8445f8152 0x9fa1fdc17d00ee)) (q (w 0x19b41d884b706ba 0x17ec3b584a50c76 0xd521aec07702fa 0x4943b044af866a) (w 0x150c118854500ae 0x8c605485050986 0xc9425cc1030691 0x1ecc02c87888a67))) (q (q (w 0x130c31fc505044a 0x1bf416147318152 0x113e0ad844e8ec3 0x9842a587310ec1) (w 0x1d8608085570356 0x1d223c4c0590ec9 0xddc16385f90d46 0x1ece0d7809a8d47)) (q (w 0xa0c01587850d29 0x130c3c485048507 0x1eac2a146958152 0x1a429e47ab86ee) (w 0x8c4161453d8512 0x130a118c28900d2 0x904137854b0a7a 0x6ac3b0854d04c2)))) (q (q (q (w 0x1d860d587990dfa 0x1394282806f013d 0xf143088799814e 0xfee14a83fa8f6b) (w 0xcb6197832d0c81 0x9fa320c7990a89 0x14123dec071052a 0x4fc1e045238a46)) (q (w 0x2943c484c28f7f 0x1f0609f83948f13 0xabc272835d0a89 0x155c3b082c3051e) (w 0x1f041e047c38202 0x19143b047c18776 0x19162a687c30ab6 0x1cf23e1c1d904f9))) (q (q (w 0x87413e473d83b2 0x1c6e123871a84fb 0xca41d647c58f82 0x6f417d82e88f8f) (w 0x1f2e17886be8f93 0xc7a3e6c2cb0f2d 0x8b41b647cf8596 0xe241b747d1870e)) (q (w 0xd8416282e88fa7 0xccc0f3831e8fab 0x1f340d380248faf 0x1f1e1bb87c6804b) (w 0x20408181a50691 0x20616587cf064a 0x1f6617781d105d5 0x121a3edc0610141))))))) (q (q (q (q (q (q (w 0x1f7616587cf0402 0x8ea3efc1d30c59 0x1da43f0c28b0096 0x1f8e0d4829b03ce) (w 0x9e2118c2310ab1 0xa3c14f84e502fa 0xb0a13cc55906ee 0x8c410e854b0d2a)) (q (w 0x8c62ad855704f2 0x89416187890a09 0xfec272854b0a9a 0x1534112855b06ee) (w 0x141213cc5590a96 0x8941bb845b00fa 0x9e414782af0a9a 0x153411283fb09ca))) (q (q (w 0xddc2a5820b0462 0x8c62ac855b0aae 0x1a1213cc7b50585 0xddc13c828f053e) (w 0x1dac33085590aae 0xa3c29c84e488b7 0x1534112873d07f6 0x154c1e2861108b6)) (q (w 0x155c1bb854b0462 0x1e02118c5590ab6 0x8c42a243fb83a6 0xdc403486508463) (w 0x17fc3ac445b8512 0x6bc23845398a0a 0x184429c44718aa2 0x9e414f84e5078a)))) (q (q (q (w 0x126213cc5450a96 0x40417d8539839e 0x95c3b184c28ca3 0x6bc321845304e6) (w 0x4042a586510aa2 0x6941fd46518462 0x194632882310202 0x20401281d504f9)) (q (w 0x206193834c804b 0x11c417982c5090e 0x156410580250aa2 0x8c408081a50a96) (w 0x1dac33682790a9a 0x19442aa81b307b6 0xca43b98280804b 0x942a984b103b2))) (q (q (w 0x9e42a685450ab6 0x15543b586e10cda 0x2411c40258ca2 0xa3c161423183ea) (w 0x18443cc802504f3 0x9da012c545078a 0x6bc129427d8152 0x12c63dc850488e3)) (q (w 0x156c13987ab0985 0x1f5410e853c8ca3 0x73c0e9824b0986 0xddc32186a704e6) (w 0xb0413286448a7b 0x69417d87808c8b 0xa2410e83648d0b 0x186c1ee86408e7b))))) (q (q (q (q (w 0xa6c32246418586 0x99401287610c82 0x30c1b04025804a 0x12b633684ac8c83) (w 0x152a067c225019d 0x13942a680cf04ca 0xa3c32482b1053a 0x33e2ab80250586)) (q (w 0x186c03483dd0eed 0x1f04101828b0c8b 0x1f023b1c1a9004a 0x148c2724773867a) (w 0x186c1ee8523814e 0x33c3b087630a9a 0x12c0fb828a8ec7 0x1dde3a1823b0012))) (q (q (w 0x1f043bb83310e45 0x69c0d280250416 0x1cc42a647898ec6 0x33c2ab854b0f12) (w 0xb3a067c76304ca 0xcc4316848705f6 0x139414787268ec7 0x33c14e854d0562)) (q (w 0x1d8c3914727804a 0xab414e87270aa6 0x9410580cf0c92 0x33e258854a804b) (w 0x40413984c304ca 0x6aa012c0250963 0x12e2151c2a70546 0xa9e18f8325040a)))) (q (q (q (w 0xeea00dc01b01a5 0x6c17444b9867a 0xccc18f401b85d6 0x1e2618181aa8e4f) (w 0x1e6617481cf0f21 0xa123d5c33306a1 0x12141e047b58fc2 0xcdc0d544858672)) (q (w 0x1d7e0f3875e8f73 0x3ce1f183ff01e5 0xffe32186a706c1 0x152c2a687bb0ea1) (w 0x1d823ddc02504ce 0x11c23eac1a70352 0x9d43bd4471844a 0x1dee133854b044a))) (q (q (w 0x1eee3dd8557004a 0x2723f0c10b077d 0x80c14247e580ae 0x180c16f47e7840a) (w 0x19f633e836c8fd3 0x943dd82710201 0x1eee0f18212804b 0x182630482410f69)) (q (w 0xc6a3f5c1c105d1 0x1ed23f6c213039e 0x78c0d547ef83c2 0x1fce08180f68fe3) (w 0xa2a3fac3390779 0xcdc3e047f78546 0x17cc19247f98356 0x6ec10941f183e2)))))) (q (q (q (q (q (w 0x1c9e0f187268be7 0xec2141c04b0505 0x68c21f47fb86ee 0x6140c187a28ffb) (w 0xbd406482e08fff 0xbd60c383be8193 0x34a400c7ff077d 0x80437e4803802a)) (q (w 0x186c0168280900b 0x20261018350900f 0xcc43ef871b0355 0x182c01782168e37) (w 0x6e43bc402f8382 0x11ba406c1a51017 0x20243c0446f8406 0x11be23787029013))) (q (q (w 0x1c221a9c2fd06a5 0x36c17647098402 0xba40e9860c901f 0x1dce0d487729023) (w 0xa12409c0db01a5 0xa0e0f0864b0506 0x94a325c22504a9 0xddc1254815844a)) (q (w 0x1641128764902f 0x1640d686868ecb 0x99c0f0854b0426 0x1ac240cc5050ea2) (w 0x33c26146b18bf6 0xabc067c6ff086a 0x78c168481b8f3a 0x20760d2860d0426)))) (q (q (q (w 0x7042ac8703102d 0x205e012854904ce 0x89440a84ad08a1 0x8140d688170a96) (w 0xb0c15981a50df6 0xa5401285490faa 0x206c272855b0a9a 0x92c0e0881c88a3)) (q (w 0x92e2ac80250a92 0x11bc168875d05dd 0x1dba256c21303c6 0x92c2568817064e) (w 0x99437f855906ee 0xd6c012854904ce 0x13942ad854d052a 0x89422f424b9036))) (q (q (w 0x153414a824b0a96 0x114440d84e50ab6 0x114631c816e8497 0x84c12d8645050d) (w 0x152437f829b03c2 0x19442ac4287804a 0x92c14d87610ea2 0x9d440c84c288bf)) (q (w 0x19160128549095b 0x9f63ea81a504f9 0x156413e853d0ec1 0x152c22f82c30c8a) (w 0x9f62ad824b050e 0x74c0e787290f01 0xa6c3f7445f8ec2 0xa1c13e845f0a7b))))) (q (q (q (q (w 0xd6c01285490faa 0x12c42ab424b8496 0x1d94282424b8496 0xa1e32487f884fb) (w 0x9cc13ec27d0985 0x1f5414382650a96 0x117e2ab877b0496 0x92c32485230585)) (q (w 0x1de2258c3c50c22 0x12c40d28523839e 0x1534012854908be 0x73c3ef877888bf) (w 0x11fc2ac44b1834a 0x40413984c304e2 0x12642a882f302ba 0x69401285490ef2))) (q (q (w 0x15640e781d30aaa 0x11fe22f810104e2 0x11fa226c44d0a89 0x152422f81010962) (w 0x33a22fc24b004a 0x92c22f829d0506 0x2002012c0250a92 0xefa067c3050746)) (q (w 0x45c3d187ff071e 0x33c1a88357067e 0x9d413e854a819f 0xbe405b855704ce) (w 0x15541e385590606 0x1e9205bc0250792 0xf1c2ac8751040a 0x153405b835106ae)))) (q (q (q (w 0x942ad83c90aaa 0x92e1388648816f 0xcdc1dd427d8586 0x117e3a883a30582) (w 0x6bc23882c708cd 0xbe422f85510aa6 0x152c2ab835105e2 0x1d441338101067a)) (q (w 0x15242a6827d04e2 0x10fc00881b688bf 0x19dc14082930346 0xfcc0ec82d90cda) (w 0xcf404f85530e06 0x1bfc038828703f6 0x152c28284e504c2 0x155c1618731014e))) (q (q (w 0x153c0e981010c92 0xe241df40118a8e 0xb0c3988557036f 0x14142ff844c8527) (w 0x1e8c2a58293051e 0x45c0ec86ff0ffe 0xd5c2a9833d067e 0x46008862d06a2)) (q (w 0x42149c3890779 0x2dc2a4854d08be 0x11743cd40118e4a 0x11361ef816e887f) (w 0xd4222ec4210299 0x119222fc1ab040a 0xa843f6446580b6 0x18fc1614467840a))))))))) (q (q (q (q (q (q (q (q (w 0x19242a584c30aae 0x9c413382750202 0x1bfa238c0b70a9a 0x155c398854b0ee6) (w 0xb0c05b854d0202 0x11c42ac83cb0aaa 0x15542588649004a 0x9423885590796)) (q (w 0x1d0a008c0b70022 0xcc405bc1ab0482 0xbe41744471867a 0x1a1c0d681af0aa2) (w 0x130c168850500b2 0x9d4080854b0fc6 0x1564138875104ce 0x11fe1e483c70aaa))) (q (q (w 0x156c14e80cf0e45 0x94008854908fe 0x40423887c4819f 0x87434a4471853a) (w 0x9943ef87430a96 0xf2c2aa8471034a 0xa7416180cf0ab2 0x942a4847f0ab6)) (q (w 0x12b400840cf8022 0x7343414471819e 0x20c1ab800505fa 0x1a2c14487ff032e) (w 0x6ac12482410e56 0xa0c37f82c3014e 0x64c3504197853a 0xa7416181970507)))) (q (q (q (w 0xf1c1e5855b0aaa 0x9406784710ab2 0x41c1de40118022 0x2fc0608118804b) (w 0x46603b827e819f 0x15ba0cbc2cb0c19 0xb2c192447186e2 0xbde17b832c88ff)) (q (w 0xcb61ba837708e1 0x6aa238c1d90ac9 0x149a155c2af0556 0x204a256c00d0016) (w 0x1c25644e5802a 0x924120836c895b 0xa122a2c2cb0a4f 0x195a2a4c28b0096))) (q (q (w 0x1eac3a8454d80b2 0xe8430082e28a9f 0x1f3c16585328aa3 0x154e0e981aa8a67) (w 0x24c04a8109006d 0x24e03b86a4806f 0x25603882b9013d 0x10b2084c2050645)) (q (w 0x109437645578d82 0xa222acc17d0d4a 0x4941b1455b8cbe 0x74c3ae82ec8bff) (w 0x138e1e184e28c5b 0xc5431fc4190219 0x33431582e48c8b 0x194620a81128c57))))) (q (q (q (q (w 0xdcc1b6813d0255 0xcae19583ae8caf 0x1c0233bc23306e5 0x37c0694687884e) (w 0x5ba345c2e905de 0x1c5c08746958d86 0xc943f9831e8d83 0x106620c83168d87)) (q (w 0x74c17646ed821e 0x1c5e39686868e03 0x1a2a391c1c105dd 0xb1c1b047258382) (w 0x1cc609283648e5b 0x6d60cd87fd0369 0xd92300c6010d95 0x4940a443658916))) (q (q (w 0x68416986b48ec3 0x5400b82ee8d6b 0x97c0de8686802f 0x1b2609286c88d0f) (w 0x5aa3bdc2f905d5 0x10d23d1c11d02ee 0x6ec38047d58c0a 0x1fbe0dd86488e03)) (q (w 0xd8a0e6c1cf0399 0x154c1d247f9858e 0xdbc1b6804d0c52 0xef23fec3810aa7) (w 0x1ff23ffc3370f2a 0xdb402687ff0a4e 0x154a3fec38106de 0x80c19245538a4e)))) (q (q (q (w 0x96c0e547ff8642 0x200600181f10d16 0x694199830901ee 0x1ffc09580c1017e) (w 0x7ac07b4309809a 0xe94184831f1027 0x1ffc09586290182 0xdbc1b6804d0aa6)) (q (w 0x154e03082548613 0x160c28c806f09f1 0xcd619a8320902b 0x14a2372c6e50789) (w 0x14a6006800b000e 0x10ca40bc2190a19 0x206600680070016 0xbaa40dc2cb05dd))) (q (q (w 0x6b4177481d8596 0xe5623b8394903f 0xe4a23bc7e10775 0x109c0fb4393872a) (w 0x80c37f428d851a 0x1f861c083bc872b 0x15a2410c1af0ac1 0x8141a24823858e)) (q (w 0x209610c84d6868b 0x166a3d3c3750f4d 0xaca413c5bf0432 0xb0c414c1a5034e) (w 0xef41a283be9057 0x20b6179834c868b 0x662417c25f0b31 0x1b4a06ec0dd01b6)))))) (q (q (q (q (q (w 0x20a369c3310f7e 0x1abc3a840838066 0x1d42357c3030746 0x1abe3578351067a) (w 0xa023dfc1d90a21 0x3b418a483183b2 0x14e60e985389067 0x20d609580090d85)) (q (w 0xb2c1b68373070a 0x20064008432906f 0x200411b863708d1 0x143c1658837043a) (w 0x1f3c19b851f0792 0x14642a281ab03c6 0xb2c2a281ab0e4e 0x6ec0e281c1035a))) (q (q (w 0xa5425383ac88d3 0x144431b809709be 0x87428782370096 0x129e0f884328097) (w 0xdd41cb813f0095 0x129c11b80450cfa 0x81c19b851f0f2e 0x1f3c1e58327040a)) (q (w 0x6a439381e30a32 0x25a025c51d0596 0x20d204bc4df02e6 0x149c0d5413f8596) (w 0x7140dd84690096 0x12e0d682cb0382 0x1e5a103c03501ed 0x1f740fa83c10352)))) (q (q (q (w 0x6c0e881cb0d0e 0x11c10380bd01fe 0xb2c002804d0092 0x11a601a831d0096) (w 0x1e5c33e83890255 0x71c0fa81a90936 0x12c01a84690866 0xe2c095449b8596)) (q (w 0x79c0d5822f06da 0x11a421981bf0936 0x8e2234c0350596 0x10ca24dc1cb000a) (w 0x126a253c1c7046a 0x10ca0f3c1ab03ce 0x6940df8487046e 0xdcc1da84a703ce))) (q (q (w 0xb2c18e803508d2 0x7cc21941bf8096 0x4420f3c231046e 0x14140ea82110c6a) (w 0x6f43ec8599018a 0xb2c025850d035a 0x11c34381ca8463 0xc32234c0050092)) (q (w 0x3443c880bd066a 0xe1c2348433038e 0x7cc117836d0716 0x6ac1da83210096) (w 0xb2c0df87ff0462 0xebc14a809683e7 0xf1c2fd84a5075a 0xdb428f8375049a))))) (q (q (q (q (w 0xcc0e5822d0fa2 0x7d415b80030052 0x6ac12181f30a22 0xc843ff83270462) (w 0x12c28682cb037e 0xe2c09f40298a3a 0xb2c1da822d06da 0x4fe12d8796812f)) (q (w 0x72c04b81ab066e 0xa43e7804b0006 0x1ee43cb41bf8596 0x1f3c16584a7012e) (w 0xcdc3cb40978052 0x151416581ab0936 0x1f3c02581bf012e 0xe1c06841bf8052))) (q (q (w 0x6a4117836d0716 0x7ce10c851881a3 0x72c06881ab0fae 0x1f3c081804b0a1a) (w 0x6fc1658029064a 0x1bcc018809681a3 0xa419281bf01a2 0xd5c28c40298596)) (q (w 0x73c01440318432 0x2f41d1801a8053 0xe0c0d587ff01ee 0x25e0e782cb0052) (w 0x4aa068c2cb0611 0x25c06841bf809a 0xb2c3fe40978052 0x241c2812a81a3)))) (q (q (q (w 0xb2c1848029012e 0x36c01841cb8052 0xc628681031032 0x1ffc0d581bd03cd) (w 0x25c001804b064a 0xb2c0e583b506e6 0x1f3c02580308207 0x206417f82eb006a)) (q (w 0xe1404b810301ea 0xb2c01481cb06de 0xccc17d81aa8053 0xb2c001868a8063) (w 0x25e3f9804b8052 0x12e02580c101ed 0xe5a07ac5f70735 0x6fc1b783b50746))) (q (q (w 0x1264165804b074e 0x1434541038052 0x1dd425f41bf8256 0x103c2fb839d02b6) (w 0x14641e58507021a 0x147c1c0851d06aa 0xdbc1b983750206 0x206407e8505037e)) (q (w 0xbc407280970096 0xb2c17780df018a 0x2042025c0290932 0xc8401480d10662) (w 0x185a04bc2cb0096 0xbbc062849905e2 0x12c19083270052 0x14641e485050596))))))) (q (q (q (q (q (q (w 0xc204bc0970a3e 0x126404b80df8a8a 0xb2c02583210052 0x12e03b88068053) (w 0xeba04bc10b06a9 0xa428d41038c66 0x6fe18283568053 0x12b20e5c80508cd)) (q (w 0xf020f3c117022a 0x201408441f5866e 0x394076856b0586 0x27c1fb864d021e) (w 0x141c2a1819300de 0x139a084c1a50aba 0x1d440c981090c0a 0xaf413385628213))) (q (q (w 0x8c60728322845b 0x422126c10f0ad6 0xb0a084c507045a 0x1594273822d853e) (w 0xbbe04f862100de 0x158c2b2870b0585 0x1ea219ac2bd0572 0x15cc2b284e7078e)) (q (w 0x1bfc32486f70c0a 0xcd4084857104ca 0x15aa1c5c1930a0e 0x15bc1ef87cf0126) (w 0x15941e3835d078a 0x81418d866309ce 0x80438986050536 0xd761478571034a)))) (q (q (q (w 0x1bc1e385590ad9 0x139c2b9856b0f02 0x159414f829d0e52 0x16410981d50e9e) (w 0x6ac26281cf03a6 0xe2c2b1835d086a 0x4242b8855d0a86 0x91c1478507066a)) (q (w 0x1e84262435d8326 0x10d403783c70ac6 0xa6c27385730dfe 0xe2e2b8829f053a) (w 0x114c13f821f04ad 0xfd40eb81db0cda 0x164051874f07e6 0x75e03e85670a4a))) (q (q (w 0xec408d821d0659 0x19b433084b704fe 0x5f417783f30c76 0x18142b984e7078e) (w 0x158c13286ff0c92 0x1f4147857103ae 0x75e19a838b0aca 0xf140ec84150499)) (q (w 0x139c2b983c70096 0x80430282ad040a 0x15940eb84c5086a 0x150c1ae85610716) (w 0xcd408485710aba 0xb0c14781930a0e 0xae43c7404b8326 0x75e00685348213))))) (q (q (q (q (w 0x154a0edc3c70ff5 0xad4325421f857a 0xad615b8752849b 0x27a177c2b90f79) (w 0xadc3cd432d857e 0xd7615c8620866b 0x1ad21c5c2bd0fb5 0xf2c41640b18162)) (q (w 0x119e0d486fa872f 0x1ce2234c3cb0c0d 0x69439044a7878e 0xbde16a82f6895b) (w 0x1d5a292c2b90ec9 0xaf42a6453585aa 0x153615d87b28a87 0xee01d80030079))) (q (q (w 0xf6031800500c9 0x1d8a031c3cb0f8d 0xb2c3c64065834a 0xb1c17045538932) (w 0x159e0f682148ab3 0xc32171c1af05c5 0x57a186c2eb0fb2 0xc7a0afc3e50846)) (q (w 0x3da103c321040e 0x19ac3e7803501fa 0x3f60be81da806b 0xd2619087ff0691) (w 0x1c005800d0885 0x16d41bb85b887cb 0x110e0ec83188847 0xd52302c1ed0f09)))) (q (q (q (w 0xabc37f46078662 0x178410c85a48c2f 0x2c00680b88c43 0x340594633800e) (w 0x3ce07c80f28c6b 0xdb2325c1e10ea1 0x73c37e46638466 0x41c190425f84be)) (q (w 0x1db40ed43498692 0x1e9c1d841db878e 0x17ec01684a504fe 0x45c1ab46878c36) (w 0x1bce0d7850c8d6b 0x52a37dc1630749 0x40c1b146fd824a 0x1bec0b086328207))) (q (q (w 0xae425f46fb874a 0xaf425f4721899e 0x1c2c2674727899a 0x12fc15e82b9099a) (w 0x1d3e13286488e73 0x340058007001d 0x167c0668560801f 0x1d5e20a86228ea7)) (q (w 0xd743b1c06f09e1 0x10643114765813e 0x12341b1441981da 0x123609282c71066) (w 0xfd23b6c2f90035 0xe041d247818d4e 0x1d8e03e87628f1b 0x13323c7c11506a9)))))) (q (q (q (q (q (w 0x15aa3c8c06100ae 0x137a3cdc55d01da 0x14323d0c07700fa 0x13a23d3c2b70572) (w 0x1642bc47a980e2 0x158a3d9c4c70a12 0x1e463c884c500b2 0x2c0068007086d)) (q (w 0x15c0668696886f 0x1ee6263857f0a12 0x1ef606686510789 0x1f9232dc2bf0cb5) (w 0x1c3c1fb47c780de 0x1f4639982ee8e1f 0x1d82398c2250e61 0x1254210839d05b6))) (q (q (w 0x173a16dc5fb078a 0x444311856b019a 0x1fce12482768fb7 0x114414047fb8d42) (w 0x1bbe377821288a3 0x1ff60ac815507a9 0x17fa400c7d90355 0x15222ffc5b50846)) (q (w 0xb2c3b3480783da 0x1d9e06280cd0b5e 0xe92419c07b079d 0x19e41ab483585f2) (w 0xb9c10b48378b66 0x11341e2483986ae 0xc6c0d386ee889b 0x20ee0f183228ddf)))) (q (q (q (w 0x20f62cc81ed0c6d 0x16ac31b807d080d 0xed411c483f8a1e 0xc44140484186e6) (w 0xa7c3ce43118766 0x210e03784ef0767 0x26229ec1a90a79 0x18f405148458f22)) (q (w 0x210c2d5484782de 0xbec1ab484380fa 0x212e11686369093 0xd5a35cc3750d71) (w 0x1ccc15a484d860e 0x213642681aa909f 0xdfa0fac1f50355 0x1a439e423f847e))) (q (q (w 0x20fc3b584070916 0x4ec09e83be86ff 0x20fe14e86368e7b 0xe72181c30306ad) (w 0x20b417983270d9e 0x20b61c083be8d9f 0xcb2428c17907c5 0x61429748538c22)) (q (w 0x1a8410281aa90ab 0xbe42a7485786aa 0xd41a7801a90b3 0x188c2d840358596) (w 0x1e4091877c90b7 0x32c06380b08247 0x5ac03d817b0226 0x10543d181230efa))))) (q (q (q (q (w 0xdfa03dc3c507be 0x2c2091c1db051e 0x53c0ac805d00be 0xf1421080cd05b6) (w 0x31c3b0405d824a 0x30c23687fd07aa 0xc3c091817700ba 0xf14210852d0b5a)) (q (w 0x49403d80e701d6 0x51c051405d8a1e 0x1e4419405f8226 0x1ee066841080f3) (w 0x32c063807907c5 0x5ac3d1811302f6 0xf141ef84150efa 0x210c38c854a8163))) (q (q (w 0x17a091c5790a1e 0xf143be83dd082a 0x210c2a585630c36 0x16e42db83c70a1e) (w 0x13bc053884b0af2 0x16e42bc812302fa 0x210c1e3869c80bf 0x11fc25686ee8247)) (q (w 0x48c2cc8637107a 0x17c07280ed0b62 0x143c2dc854b0b6e 0x9d43c8405f8af2) (w 0xf740acc0a30247 0x43c16dc41302ef 0x1a521bfc50f1086 0xecc277810f02fa)))) (q (q (q (w 0x143c421837f0c6e 0x32c063871086ff 0x444208c0e701d6 0x158c29685ad0b1a) (w 0x12be08a84ae8d3b 0x210c0b681770859 0x5dc16d869c82ef 0x1d9c01a41779086)) (q (w 0x3342d985af106e 0xf6430d814f0792 0x48c05183f507ba 0x210c2b1817702ca) (w 0xdfc07685b10a1e 0x152c2bc85b900be 0x28e2568750806b 0x166431b883d08fe))) (q (q (w 0x39407685b1006a 0x16e42a5805f06fe 0xf5c0b840358af2 0x158c092850f1086) (w 0x1a9c2ff405f8b6a 0xf1c2da864300ba 0x182202ec4230b72 0x40c0be84ef053e)) (q (w 0xc8c1928327058a 0x1742cc8637107a 0x4942dc83c70846 0x210c203405d8b6a) (w 0x5a40ac41038a1e 0x143c30d83dd0206 0x40e2b185b5024a 0xd8c16287ff0ea1)))))))) (q (q (q (q (q (q (q (w 0x18ec245816d0752 0x40c421809f07e6 0x16dc2da81250b72 0x16c42b180e500ba) (w 0x152c287805f01da 0x18dc3f187508207 0x16c402e85b70206 0xd402f80e501da)) (q (w 0xd62a585630af2 0x1d4202ec0ed0dc9 0xd9a02fc2c3055e 0x12440618363047e) (w 0x40e1f183d507fa 0xb2c1b786b905d5 0x21520acc85b0247 0xd342d941698306))) (q (q (w 0xbac366832705e2 0xd8a0bbc2cb0cd6 0x11ac05d80c306f6 0x46c0a18158847f) (w 0xefa0acc0c50b5e 0x1d7c32f81ab070e 0x1f64287807d0b56 0x5cc3be885b0596)) (q (w 0xabe1e284150b5e 0x39407681770b61 0x10542d78159055e 0x120432185f7078a) (w 0x6aa0acc0c50bf6 0xe1c40041778a72 0x1e4428742af8596 0x5bc421850e85b7)))) (q (q (q (w 0xd36089840d0c76 0x6ac2fd875f0c6d 0x48c3ec83b5092a 0x31406685af0596) (w 0x2a416d437b8b6a 0xce41db852f01ba 0x48c33587d306de 0x17dc2d7814d0596)) (q (w 0xf14321807b0842 0x3762b1837b0b6a 0x45c0b482930a5d 0x48e1988607022a) (w 0xdfe24084950d9d 0xdfa1ebc40b0c3d 0x48c2d983d7107e 0xdfe09285b50b62))) (q (q (w 0x16d42d7883d08fd 0xd3407280dd06fe 0x49408d85b106f6 0x3b41a640dd8ac6) (w 0x210c2ab816e869b 0x3b41a681470a1e 0x215a06ec56301ba 0x210c423437b848e)) (q (w 0x3b41a681470a1e 0xf2c2d981230b62 0x4942da80dd0786 0x1dd43c840dd8ac6) (w 0x48e2b187050a1e 0xd3631b86e90e55 0xdfe328849f078a 0x143c1a68675093d))))) (q (q (q (q (w 0xdfc0668159028e 0x5940b381730b6a 0x5662b1812501ba 0x6ac29782fb0d69) (w 0xcfc19e83870712 0xbb21a6c3c1077e 0x192417d837f839e 0x31406685af069a)) (q (w 0x5641e585b30246 0x16dc06e817302ca 0x3762b181250b6a 0x3740ad87750999) (w 0xd42a585630af2 0x1b6426640dd8b6e 0x143c421850f0eea 0x15e406e85b70ac6))) (q (q (w 0xd0c3a840dd806a 0x58c0b4852f0fc2 0x8dc095412382c2 0xb34334867d06da) (w 0xcdc0c1816905fe 0x9b41568521105a 0x48c3c6875104e2 0x48e06e80350702)) (q (w 0x1bf20acc0a904f9 0x158c0ac87910ce2 0x21120b1c50f1086 0x1b74216877507ba) (w 0x59628788430ac6 0x39c0a780cd0205 0x1b0424583d901da 0x49404c83f307ea)))) (q (q (q (w 0x564266879102ae 0x16b40b18165026a 0x158c1cc83a70a5a 0x48c2da850f1086) (w 0xd42a5857901ba 0xd5c1a08788806b 0x3b40b5409986aa 0x5cc14783be81bb)) (q (w 0x56619b82ae8247 0x19220b1c1d90dbd 0x1b5c395406580ca 0x3b434a862282cb) (w 0x28430e811282d3 0x66c0cf825882d7 0x18432c82c8855f 0xd0e0d7842e8593))) (q (q (w 0x12fa1a6c6110129 0xf5e127879100b6 0x20ea205c3810cf9 0x1954126442f866e) (w 0x178c19885dc88d7 0x124632a838a88ff 0x133627c80710b7d 0x101a296c84f0129)) (q (w 0x1dc276452f8236 0x4f40eb454b8b36 0x16b636285dc8b57 0x27a17ec2fd06ad) (w 0x49420345b78e1e 0xb8e06682e28b73 0x2c003800d0875 0x1c00684388877)))))) (q (q (q (q (q (w 0x8941b344398016 0x189428b4367824a 0x18263ff81aa8bff 0x207a30ec3850749) (w 0x3b430c461f818a 0x156606685588c33 0x17721a6c34d08c5 0x18962ef85d90d5e)) (q (w 0x19460eb800d1081 0xbfc0c281830c65 0x13f404985c285ff 0x24e2c385dd0bd6) (w 0x13f428e806f0d49 0x176232ac5870bd6 0xcd232cc58301da 0x1bc1964335869a))) (q (q (w 0x197e37382ce865b 0x14c2334c1170c0d 0x14c6006800b000e 0x1d621a9c33106a5) (w 0x25427f467180b2 0x1a7619882068d2b 0x204232ac6550bb9 0x3b42ef46b58382)) (q (w 0x1c31a46b98b12 0x941a240078016 0xe4c0c287f4804b 0xbf21c9c1850672) (w 0x80c3bc4635822e 0x1b060e0860b06aa 0xc92362c3290edd 0x3041c940b5816a)))) (q (q (q (w 0xe4e15484b2864b 0x12ea079c0ad01e5 0x2bc20844b3857a 0xaee15d87348823) (w 0x1a7a057c0af0e21 0xadc41844bb857e 0xe4e1c38392856f 0x1452366c3b706dd)) (q (w 0x11cc13b46cf8de6 0x1b7e03b84fe8daf 0x1a5628f86950b89 0x148e38985230dad) (w 0x137236bc2af0b19 0x19c428a46e586ee 0x16bc2bf84d309ea 0xb8400981b48dd3))) (q (q (w 0x1bce1bc81b48ddf 0x1c1611987690dfd 0x1c72388c2330509 0xa5407e471382fa) (w 0x15ec04a84e881fb 0x1c660b485ce812b 0x144238ec2b10585 0x13d239ac7a10ec6)) (q (w 0x6623b3c5150eb2 0x1bc40d543498692 0x69410187028f13 0x118a3c6c7790426) (w 0x1aca3d1c2b710a6 0xaf42d846b383f6 0xafc2cd45b18a2e 0x1c722cdc7a70a22))))) (q (q (q (q (w 0x7843c247a7814e 0x1276271849c8fa7 0x138e28a82bf0b3d 0x146428b84830a3d) (w 0xafc2d144838786 0xafc265459f8a32 0xae428a47f5897e 0xae428f48018b76)) (q (w 0x189c2e2481f8b8a 0x1482418c5bf0b7a 0x14aa419c1a5066e 0x16a2295c433057e) (w 0x146241bc51f057e 0x5a241dc5bf0572 0x99c3cb41698f42 0x145c0b48508907f))) (q (q (w 0xae424141698a22 0xaf421944839062 0xaf428a44338c62 0xaf428c45af8b5e) (w 0x3d425546318b66 0x145a07ac2f30786 0x1f12255c5bd0572 0xa7412e86ff0fce)) (q (w 0x18e07a806284bb 0x169207ac1e90509 0xafc2d041e9857e 0x7a428d48318a2e) (w 0x1cb435e85f883d3 0x1af6133869106ee 0x146a031c37700c5 0x1ed2420c5c10572)))) (q (q (q (w 0xfea3dac1a90406 0xb0c3f686f7107a 0x1e221fdc637095a 0x1e26133826104ca) (w 0x210e109825b0509 0x6e438182050951 0x74c40441b98f1a 0x12a63f681ed08de)) (q (w 0x8cc12d82d10c19 0x15dc15f8508908b 0x3d607a8742908f 0x15e62bc82bd0a11) (w 0xbc41cd8757093d 0xddc1e186890036 0x212e2cc82670d22 0xafe28382bf0ac1))) (q (q (w 0x20dc41886351095 0x1bfc0f48773108e 0x212e168859904ce 0x1bf40be805709bd) (w 0x3d4295884700fe 0x183442281c7084e 0x127c21086ff04ca 0xe7c24b8661075e)) (q (w 0x166413487f502b6 0x167c4188329057e 0x20dc34883770786 0x1f0442287e680ff) (w 0x7a4168884b00fe 0x99c37f826504c2 0x1f5c408407f8b32 0x12543548361058a))))))) (q (q (q (q (q (q (w 0x87412d8377073e 0x1fc1438769106e 0x99413081e90786 0x9a43fa815b0dfe) (w 0xafc2cc82670d22 0x874237828480ff 0xe7c24a86a90e5a 0xf0c3b9883706ee)) (q (w 0x1fd40ad86ff04ca 0x1664133869104d2 0x138c0f48831057e 0x8f42ce81b481eb) (w 0x18c35e86a3041a 0x4c37f81fb049e 0x12542f682e10f0e 0x9a43fa815b0d96))) (q (q (w 0xb1c17982bf0b32 0x1bca0dac1e91062 0xc4c396820f05ae 0x1f044178327043a) (w 0x4c0da883704ba 0x1aa43c382e1035a 0x1b2c24a85ed08ea 0xb1c07a859f05e6)) (q (w 0x98412781e91062 0x1fd40ad86ff03f6 0x1664133869104d2 0x4e03f84e3057e) (w 0x1aa41f08125108d 0x8742cf86cb092a 0xa1c3b487d7106e 0x1fc27182cf0026)))) (q (q (q (w 0x99437f87f502b6 0xafc0f4826904c2 0x4e2cc82670d22 0xafc0ad80a90fe9) (w 0x3d60f086fe80ff 0x1b240ad80a9097d 0x210a0dac2bd0a0e 0x158a0e3c01301ea)) (q (w 0x146a0f4c507057a 0x6d428d420f857a 0xb0c01a8579057a 0x14f43a886930c9e) (w 0x1b720dac1c70026 0x106c1df863b02e6 0x56c128814b06ea 0xf5c28d84bf024a))) (q (q (w 0x1a401a8579057a 0x1a4c21a81e90512 0x71c29e8751036a 0x73c34141b58026) (w 0x90411d8277000a 0x14f421a8751036a 0x83a009c013038e 0x6d6327842306ee)) (q (w 0xbc10184e506a9 0x71e30587230ce6 0x83e28382b90ac9 0x8416a80cd01e5) (w 0xb7c17283af0626 0x32418a8125023e 0xb1c3fc81ad064e 0x71c400878d0e06))))) (q (q (q (q (w 0x17b423a86a90cc2 0x56c1cf8495092e 0xf0c13482650e42 0xddc107859b0c6e) (w 0x4c25588410d1a 0x12742fc40c985a2 0x20ec179832906ee 0x32435a88411002)) (q (w 0x12ac346859b0c6e 0x1bfa064c2d10026 0xccc37f40f383c6 0x994079860b0e06) (w 0x906079860a8477 0x1a3c128c0cd0925 0x84c24a81ad0bda 0x83c31b80f30bf2))) (q (q (w 0x20ec12088010b36 0xddc2cd86370476 0x207c06488410d1a 0x1bfc31b40c98026) (w 0x56c054872084bb 0x99c06442b9841e 0x1ad2064c0130c6e 0x1f120e3c2d1038e)) (q (w 0x6b43bc82130406 0x1b2c24a85ed0f0e 0x200416387891076 0x18dc16182b9038e) (w 0x12ac064859b1082 0x18dc13380130d1a 0x99414341c78026 0x3240e3826704c2)))) (q (q (q (w 0x128a009c0130c6e 0x1240a5852b00aa 0xe7c1ba83710236 0x11f423c84210bee) (w 0x9a43fa815b0786 0x128416140c9857e 0x3243a4859f038f 0xa24142803303aa)) (q (w 0xb1416680130466 0x1d0c0d487e70f2e 0x8cc4188691106e 0x8cc14280f50026) (w 0x2a439340c98026 0xc4a15cc1e902b6 0xe84162849508ea 0x20240d582f10a4e))) (q (q (w 0xf0c14287e703aa 0x1f4c21942bd864e 0xaf411782370356 0xae42d886850942) (w 0x4c2cc860f0586 0x9dc0e7862c857b 0xf5c0a542bf8b32 0x46c23e80350842)) (q (w 0x92416283710626 0x78421a82bf0a4e 0x1664009828503aa 0x92634982b903d2) (w 0xafc21987d30869 0xca4124822f046e 0x4c30782bd0c62 0x193c34985b10b32)))))) (q (q (q (q (q (w 0x18c211bc2c30192 0x8dc2d784a90c4e 0x16c42cc82c30572 0x326064864f0d26) (w 0x183c2a487850865 0x1b8c18942378b32 0xba406282c5029a 0xaf60e981cf0e02)) (q (w 0x211c34480ed0631 0x125433b8475058a 0xdd4048839f0e5e 0xb0c1dd83c100fe) (w 0x20c434887430fce 0xcc0ea80c90786 0x4c1198289050a 0x4c119828501ea))) (q (q (w 0x8bc19382488067 0xb0c00982bf0942 0x149c14181aa80ff 0x78421a807f059a) (w 0x16c42cc8013046e 0x1a0203fc0330586 0x7a415f85af0e1a 0xe4c21a86310572)) (q (w 0x1a4c161823703c2 0x4c03f80330b32 0xf5c16d40338192 0x1664325823680ff) (w 0x4a019c03304ce 0x8da048c0330e0a 0xce0198091107a 0x1282048c6271001)))) (q (q (q (w 0x3d630580c98406 0x1e243c6825b107d 0x98413380f5059a 0x1d6a07ac2c30dfe) (w 0x2cc0a6823500aa 0xbc417680c5002a 0x11e421085f70742 0x560e083c308fa)) (q (w 0x543a487ad103d 0x75410181e5058a 0x182c0e086731022 0x56c37f80130b36) (w 0x99c34682690e42 0x20ec161820f0c6e 0x33408040158066 0x166c10981ad0d1e))) (q (q (w 0x12542f682650026 0x9a4390815b0d96 0x83c31b82670d1a 0x120c40041e58066) (w 0x56c07a84ab002a 0x1a3410782690e42 0x166c31b801304ce 0x79410187ad0066)) (q (w 0x200441d82c30dfe 0x18dc2cd80f5002a 0x4e01984ab0026 0x6b417982510aa1) (w 0x182c109815b1002 0xf0c13480f30e42 0x8ec41d868d041e 0x18dc2cd82670026))))) (q (q (w 0x5638580138066 0xca438083fb0c61 0x19840a683ad018a 0xe7c24f84970842) (w 0x1fc394815b0b62 0xb0421a81cf0e72 0x193c0f4828f0786 0xa6c0d58599053a)) (w 0xce00a80130532 0x54009829d036a 0x1e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,98967590600871),(5,98967590600843),(6,98967590600851),(7,1053941280395296874),(8,770094),(9,1802335),(10,14698602591),(11,127008760782983),(12,118211594215559),(13,127558852821160),(17,1878041729362509835),(18,9335151511563211866289),(20,129208119345182),(21,13892804747),(22,3514715),(23,8634116677871190270156),(24,8892398125847945208020),(25,120404644364383),(26,1753174),(27,66498447071048940483936394),(29,1687695),(30,14362542231),(32,130869245464505973024653331),(37,1450038),(46,38689574254271261716135983),(47,16711418013),(49,309521584070648513799190732892),(50,76473487400253688368545998),(60,117570471193471488694116358),(61,576517383460937775),(63,117657945169943),(64,1657454963591094376),(65,111610900471954),(72,569518309140674939855506759736),(73,777502516148493557004636192815),(74,1288149350664847391),(75,132503836164269),(76,1121528812594921645),(77,3468379737509964496918),(81,1121522765751042255),(87,2028404386284037923462673126735878),(88,1427417850506677007530128195947216313386287135),(89,91819019944070),(90,8670987639219748421766),(91,8634067138824441004232),(92,124804368777350),(93,14905419600110310195234),(97,194620672491619),(100,132504910127265),(103,16107610289),(104,1139547611231772903),(105,11275657350),(106,15436415143),(110,11585037196439035723823),(111,8966203117640938758375),(121,133055604793439),(123,11544125578),(126,114852565094406981922807837),(128,16309092398),(129,4125806661722910743014263376384913609589063714),(132,12765561280205473407007),(140,104575551798932480008347677),(145,139104596238397),(149,12081062034),(150,16241819827),(151,16241811602),(155,126034796609696959604080660),(159,76171477315281166639202503),(172,76473598089726430331855014),(174,576527279736995896),(175,247605237042488134778759692312),(177,109411771653779054783848495),(178,9335169527060226343092),(180,8634058096980770807838),(181,3468199578132176691222),(187,1094503917571178700),(203,74962367014719950362837190),(209,1769969634775760962),(217,28455207006),(219,1139544311153000629),(220,5111781311226121239408386097471695),(223,136905372336297),(225,118211392684167),(227,16175169756),(229,75264524597067373415604424),(230,126458200121478),(235,98968060395688),(237,4612231017210527318076),(239,12175256455500821782538),(243,132503232192566),(244,14362075190),(248,129207784562827),(249,16106774558),(250,9335110968169972957372),(259,129758144512172),(263,14630510646),(271,1540278906819895327),(278,14698152093),(280,129758144315435),(285,1117025214511374543),(287,549957784193497929607120731413282958934050),(288,129208120172751),(289,133605831188693),(293,16980582621),(294,1540294300586926102),(302,14631403615),(303,995413729243398294),(305,14430077081),(309,16980336800),(316,1310813),(318,16980582560),(323,9335169527061300281544),(326,8634062630277010899082),(329,1139544312226742453),(336,136905372827879),(337,121510733349021),(339,9298240006267967611082),(341,14832697501),(343,1540282755446235158),(346,104576031414278396255133725),(347,12765628834750780792858),(349,1288077327485624345),(350,4685749186372307429646506394050582),(356,3209985700644520189978),(358,15705358563),(359,16242229475),(360,16242262243),(369,108202698242195238399959087),(375,12765709898993713274909),(378,139104597278877),(379,2535600816102142132265419658395682),(382,132506654736553),(383,9335174025712857014461),(385,136905372541104),(388,1121530463943221474),(390,9150666051479267508390),(392,517286689427102108695301729244003095109658),(397,1035945575932575944),(402,1139547061408850093),(405,114852675792886373519163437),(406,1288072928096935965),(410,4612167953620597465117),(413,129758144356491),(417,108202661326189092844003375),(418,9335151511563211866284),(420,623994324019996167825358405792),(422,190771374579741),(425,1139543212648358057),(430,157236270161951),(434,1878064824006098994),(435,111829881506892948957519927),(445,16175046832),(446,4722911475605470371865),(447,127558852616358),(453,157236001693727),(458,15906562251),(459,1657391190910009447),(473,1794205),(474,133605831123122),(482,28992077918),(486,1819525176280154224),(487,14351864145614343323654),(488,1697955469567909910),(489,126033542186047456325828627),(490,15089887040847405711394),(492,3449143),(493,3481969),(494,3514655),(495,3547451),(496,13651153631026661179442),(497,14315123789751604543522),(498,1116991675178483832),(499,14794739135668052885538),(500,3449113),(501,3514649),(502,3416349),(503,3514653),(504,1950109220213071898),(508,576512431430516758),(510,3187043),(511,4722888963654916227154),(512,1787984033285242946),(513,3318091),(514,990912328437547147),(515,4722789854223926706202),(516,3318097),(517,76473745663672971553325268),(520,247607957310063223079140941863),(522,3547439),(523,1824012830304206914),(524,486447588594638895),(526,2029367053930761338902),(528,3547447),(530,3121467),(533,2974011),(535,1139539912234213546),(538,1671321),(539,1035926881885814886),(540,1080962878159519856),(541,810742502202245148),(542,11437373169657520209951),(543,309517352055417516911480774682),(545,13355924648408021327914),(546,3481935),(547,3514703),(550,4722789854223926640666),(551,316949224343168704206558650393),(552,232760536037143348928926007322),(553,3449175),(555,3514711),(557,777500098112323837167787278395),(558,1950089428668301334),(559,1085495068377907400),(560,12013904018),(562,2332704912893443004169322554933273),(563,113813212414112),(564,544999334170386526),(565,1292596321081548822),(567,76171477306278366437531848),(568,981843547941068854),(569,1745056),(571,139104597278893),(573,3481963),(575,9335169524304802873450),(578,1139539913106604205),(579,8707921672962785788108),(580,1360145915297783846),(581,3416435),(582,287236849716500806075570118703),(584,188572083085343),(588,1094503917638443206),(589,65894353330339971014918343),(592,16175169697),(595,563016481593081912),(596,76171477306276166676168911),(597,128657491050591),(598,1035948325181448397),(599,16175161517),(600,1139543211507310793),(601,391843957598208031),(602,139104530301141),(603,11585118278274758623261),(604,1139544862318362829),(605,70374046031894),(614,8855419025868774957083),(626,11879637135),(641,139104597278881),(656,139104597409992),(657,74962034874235885305725080),(658,517963990765395993),(659,16309305557),(660,98967590600762),(662,3948017612972643049501),(663,6604510890821396422682),(664,981883686357368922),(665,76171292834334579537576138),(666,2454431560583041301546289728946210),(668,133606435250377),(672,1135006073687965820),(673,47833453682713),(674,133606435250389),(676,120960977551507),(677,8043708243427744768027),(678,3800421135784538750998),(679,136905372819688),(681,73450914556265487358607560),(683,173175161962518),(684,108203104088588605979025455),(685,1139531116342476954),(691,129207314800782),(716,14362984543),(717,14631419999),(725,134702188298408),(726,136355146301483),(727,126458199326815),(728,128657222615135),(731,423364206314905626),(732,38689869402176441069002778),(759,20871241766),(760,2941231),(761,127007486197961),(762,1288079525166702614),(765,27717009502),(766,3088695),(767,20268793886),(768,13245307242607689850936),(769,3481959),(770,129207314800775),(771,139104396075184),(772,1058470171474722986),(773,127008023109834),(775,120960977592459),(776,3547423),(777,132505983885488),(778,1360143716006092842),(779,14832820381),(780,94904624852840169098043423),(781,28723642462),(782,1121529913448792245),(783,127008760193063),(784,133057014775922),(785,166033436925999),(786,1053910490579599466),(788,12416606354),(789,463924642386993199),(791,1802393),(792,131955757547615),(793,124806650757288),(794,16175128745),(795,14631485535),(796,2842939),(797,3416379),(798,2580767),(799,199564514902054),(800,111838699131638170830815314),(801,28186771550),(802,3984978658960616013862),(803,16979853465),(804,16980353224),(806,3481903),(807,138552827412575),(808,73450582451812417672675496),(809,1292563883072208918),(810,94909975115782900746747951),(811,133605831098514),(812,1080992560945946667),(813,355825057190371354),(814,29058523174),(815,1090003616814358729),(817,1099011914909573335),(818,1747451636638908482),(819,18136064257745605194104854),(820,139104396075177),(821,1094504467595583658),(822,3416411),(823,138547123134494),(824,86441664482177448642060313),(825,127008023109774),(826,238046348001302),(828,9187528005075795230806),(829,139104395829424),(830,9003105606939157643476),(831,1135039057694302232),(833,13893156998),(834,1135039612953878729),(835,4929066279031579845472555744329754),(837,127008761233542),(838,136354072559711),(841,136353804124255),(842,1288168046524072060),(843,423364206046470166),(844,16174620839),(845,126454307012635),(846,1139543212648317100),(847,70375052664854),(848,16174882992),(850,94905289007684416478355482),(851,3449203),(853,132503567728809),(854,1035947767102824487),(855,16980582641),(856,4722911480553876996152),(857,46527137994048761343358327244930072586),(858,9150666051479267893455),(859,2170465435547780508135207559380998),(860,1135035757279698987),(861,1135043453391888414),(863,16175136877),(864,72846414748459278966317232),(865,129207784521866),(866,38690238436166247341867100),(867,11585073224686030372890),(869,13872496541113814605880),(870,9335147006313780191410),(871,1035941169831927838),(872,139102985822269),(873,1139543212648267957),(874,1139531116342493384),(875,1540348726613663766),(876,4464359791307088150553),(877,139104060407989),(878,11585073225236054728730),(879,9297861642867312123931),(880,3416427),(882,9297843626821280489496),(883,132506990731465),(884,86446682568575984750870622),(885,1058466323049865370),(886,486447588594540586),(887,59485062437019639940397353020015870023),(888,9335169526511208865992),(890,3449191),(891,14832853192),(892,8671005660219757420744),(893,1121530463204958380),(894,11437499272096421175318),(895,1761484),(897,1117025214578606280),(898,133606435152087),(899,16711844044),(900,121510196502728),(903,19260629034),(904,1094495670428688586),(905,11585118260681968443421),(906,136905573728361),(907,986406529988247702),(908,70730646409129864414486554),(909,139104396075212),(910,16979853469),(911,3800277004654618165270),(913,1040455773166624934),(914,1040455773166624902),(916,129207314800838),(917,139104597270716),(920,111829918476942290041921591),(921,2842911),(922,119857236893723),(923,576527280542302264),(924,121506236194840),(925,3468240117676453912601),(926,139102986346675),(927,1099011915513651410),(928,1292566082363932698),(929,8634067138824709456076),(930,3468240117676453912598),(931,1135037413930541228),(932,13356005721448725102666),(933,136905372786864),(934,12802463775551140388886),(935,16980353239),(936,2040012),(937,1035941169227751463),(938,1135039612953886941),(939,238051448545327),(940,10551960980964509982742),(941,1040449725517127830),(942,13893157031),(943,1139539913509396685),(944,11437499272096421175334),(945,981870484633411611),(946,10552519480648845975583),(947,86446682307337515656765462),(948,129207314825421),(949,27918336094),(950,1121528813870399656),(951,4722929496601989464156),(952,15200693646216236204092),(953,9335169527061703000269),(954,2072729),(955,599233709292125307270466224332),(956,1053962173465329862),(957,1121528813870399654),(958,4722789853673566847002),(959,38690090763120168722120729),(960,3039519),(961,38690238400127003955519517),(963,13208413754460270772294),(964,139104396034263),(965,1802429),(966,74962293200719308108980422),(967,16175169709),(968,117657944973335),(969,88521089106058),(970,12685041810),(971,9298276039463033012434),(972,1044962122311319758),(973,128646484713515),(974,1802397),(975,1679517),(976,85768014356507),(977,3948017612972643049498),(978,1802417),(979,2072733),(980,702611573541429275),(981,132506923630797),(983,1139543211641512097),(984,10551947485558790660121),(985,117657945194519),(986,8929291605748087439565),(987,16175136929),(988,8486186872730693328943),(989,129206509478086),(990,4722830405312002252842),(991,981843547941068830),(993,104576031423286146071412815),(994,1139547061408858332),(995,86441664356074460052430873),(996,1085494518957662409),(997,16174129257),(998,76171477315286115515269330),(999,1094504467595583690),(1000,10588994098295986184221),(1002,10738704537),(1004,127008761258150),(1005,1360215745761861679),(1006,73450951463264434129682638),(1007,139104396075209),(1008,1139547611231781052),(1009,1090000317138518221),(1010,10551960978765486702617),(1011,130306826453197),(1012,1914087023150121030),(1013,1044962122311327951),(1014,126458200187082),(1015,1139537714150498503),(1016,1058462474557808840),(1017,1117027412125221016),(1019,986399382491603098),(1021,9150688574974157258904),(1022,123617129618052973334986786),(1023,129207784546474),(1024,126458467762271),(1025,11275657359),(1026,14832722120),(1027,1058466873409659027),(1029,8634058129426230116553),(1030,1053962174002225353),(1031,1044962120431968425),(1032,1117024664487215302),(1033,1058458625998422187),(1034,131951865233435),(1035,13825351710),(1036,98967590600734),(1037,1094503917571063974),(1038,1094503917638443174),(1039,138553095848031),(1040,927798153926205494),(1041,1035891143395270710),(1042,131951596527640),(1043,131956026753114),(1044,1135028616763613340),(1045,1135026966354985116),(1046,1139547611231649980),(1049,139104597401805),(1050,1121530463808970936),(1052,8892371099850389192846),(1053,131956025983071),(1056,133055537627231),(1060,132506654941360),(1062,1085484072120484009),(1064,960671695881713977011655163933),(1068,136905372819687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c07987510d25 0x1ce2079c013002a 0x4c14d815b086a 0x12a207ac01503d2) (w 0x6d60e787290d0a 0x73c10981d50579 0x1b2c1e8836e83cb 0xca40f285af059a)) (q (w 0xdd42d881b50c62 0x73c019807f0e52 0xa7432781e9086a 0xa6414d81ab0b32) (w 0x1a4c07a80f30026 0x4c14d8751002a 0x182c100802e802b 0x18dc00981b90067))) (q (q (w 0x2002079c0150b36 0x3cc41d86b500c6 0x1a3414784ab05a2 0x994324881f1082) (w 0x5400986370b36 0x814305870280c7 0x18dc07ac6ff0402 0x6d600a859b0026)) (q (w 0x4c3248201054d 0x6d412082cf0dfe 0x18dc2cd826500c6 0xab44054063802a) (w 0x18dc00980f30c92 0x242079c0150b36 0x201439c860b02b6 0x1a34107859b04d2)))) (q (q (q (w 0x3cc41d84ab0c6e 0x540098649103e 0x542cd8637101a 0x1e5c38482a68123) (w 0xb0400940f38486 0x56c3008786836b 0x9742338739035a 0x83c31b801304d2)) (q (w 0x200400a859b0d1a 0x20ec07982c50596 0x4c32481b501ea 0x166c04880630c6e) (w 0x5431b8265002a 0x4e00a863704ce 0x561308705050d 0x18e0d4822f0e85))) (q (q (w 0x1e6200fc01f079d 0x36c0df409185f2 0x3ce3b682f905d6 0x9c407ac6f70585) (w 0x6e637b8062836b 0x146028811d026d 0x4761e583c70bc9 0x177c2d482b70b89)) (q (w 0x6fe36f85c4826f 0x178a0f2c3f108c5 0x1a7a0f4c3c70792 0x1f413f420f8026) (w 0x1d5c231422f8026 0xf1c0be844c846b 0x169c276854b01da 0x8de00985a10b52))))) (q (q (q (q (w 0x4c03b817d08a1 0x12f41be84e68493 0x922128c01309fa 0xdf42b2424983b2) (w 0x94412485c3099e 0x92427e425d8026 0x92612e83c70b86 0x16fc27883290f05)) (q (w 0x1a1a12ec01303d2 0xaca141c0130a5e 0x1f7416582050486 0xa6e03b82828533) (w 0x8d63d08235056d 0x17740be83c70505 0x8d63d0823509ee 0x1c0a141c0130f79))) (q (q (w 0x5f414d42a7840a 0xade053805e8537 0x4215cc11d0bd5 0x1d5211ac013046a) (w 0x3b412e824905e2 0xa6411b82350b7a 0x441348267051e 0x1c0c27c42358026)) (q (w 0x13f427a825105e6 0x1c0c0f442378536 0x1c0c2df4237846e 0xf1c2b2815b0d62) (w 0x8dc2e184cf0b76 0x185c37f8235040a 0xa3c133826904ca 0x1f0c28b42358026)))) (q (q (q (w 0x118c3088694846f 0x15ca09bc1bf026e 0x4742f286b102b6 0x4dc14c82a70bae) (w 0x185c37f85eb09ba 0xa3c133826904ca 0x17ea08ec013046a 0x8bc11b41378026)) (q (w 0x194c04e41bf8026 0x18f40b8422f8026 0x169c1e585a2846b 0x17741e585d8846f) (w 0x170c1e585be8493 0x14741e5851884a3 0x4c3a681be84bb 0xaf63ef8648837f))) (q (q (w 0xafe2ea83cb0ba1 0x47216ac7a102d9 0xa9c37f411d8e9e 0x19b415a850885b7) (w 0x15dc2bd828f0ed6 0x4c08e84e90b02 0x4742c48587078e 0xd361a682ee8627)) (q (w 0x131a15cc1e90571 0x4c13486b102b6 0x161c2bf85830aba 0xa6408e82db0572) (w 0x10fa08ec8290626 0x4c2ec8519099a 0x185c133811c8533 0x1efc28b411d8e9e)))))) (q (q (q (q (q (w 0x3f421284b685b7 0x276009809c81fb 0x94a050c0130141 0x4c04f42538026) (w 0xa060098280813f 0x95a13fc01304fd 0x4c12c42578026 0x956009825484b3)) (q (w 0x1a5a108c0130421 0x4c3a243138026 0xe4e00984a686fb 0x1dfa1e1c0130eb1) (w 0x4c39b43d18026 0xf1600983c487af 0x1daa1f8c0130c85 0x4c30d43fb8026))) (q (q (w 0x6ce00981b28847 0x1df2212c013089d 0x4c1fc44278026 0x46009801087f3) (w 0xffa08cc0130231 0x4c23443ff8026 0x10fe00987e48867 0x1d92227c0130edd)) (q (w 0x4c3dc44518026 0x76e00981da88d3 0x1f1a203c013080d 0x4c18844758026) (w 0x176009805c8623 0x1ea058c0130161 0x4c226407b8026 0xabe00982ae889b)))) (q (q (q (w 0x16e223cc0130e75 0x4c2db447d8026 0x124e00986c48907 0x1ba20b5c01302d5) (w 0x4c33844978026 0x576009815c893b 0x26a24fc0130dad 0x4c3b3409b8026)) (q (w 0x128e06683128027 0x1ec40ea87330501 0x1c42da831b094f 0x99c0e587508637) (w 0x12a62a1851a8397 0x12ae1018213035a 0x146c27d82950635 0x170435780a70bd2))) (q (q (w 0x136425582a1095a 0x1d4416185b504ea 0x72e13881cb04ce 0xb4204dc0590135) (w 0x174c17c82e90a9e 0x16942a1854d035a 0x2a426c80590396 0x161428d806f0a36)) (q (w 0x12ae13385b48637 0x6bc254431b8636 0x81426c82a10ba6 0x1694161875104ea) (w 0x72e18d81cb0956 0x72e0e582b709f5 0xccc16682f90df5 0x9c191431b8682))))) (q (q (q (q (w 0x7405c81eb0412 0x4a406a803b007a 0x1be40e4811503ae 0xa841a882cd060a) (w 0xdb43a8831b06aa 0x9d4138826706e2 0x1e4403f8506803b 0x134c15d8514804f)) (q (w 0xc8c0ea8211035e 0x43c08880e50ea6 0x115420a8611088a 0x19e201dc25508b2) (w 0xec28785630946 0x99c1a58101004e 0x1be4199827504e2 0x9c413382cd0a9e))) (q (q (w 0xd0437d403d8ea2 0x1d4401e82a105f2 0x2ca01ec01d043a 0xbac174860f038a) (w 0x1fe13382f90122 0xb0a048c2670145 0x1412051c7510192 0x141c28a850d05c6)) (q (w 0x11543088603013a 0xd4013825508b2 0x1a431483a505e2 0x87413a80a30516) (w 0xdbc026807f0122 0x99c01e867d003a 0xf631e809e803b 0xd5a03fc4690ab9)))) (q (q (q (w 0x7600e83a30f4a 0x1942048c1150131 0x7204cc67d070a 0x116200ec1cb04da) (w 0x141c12c80cd08ba 0x15fa051c5150d9e 0x13a2059c4f502fa 0x15ec2bb85810a5a)) (q (w 0xf7406680128193 0x43c08d8413083a 0xc8c10e80e506e2 0xe8c03f82cd0076) (w 0xa841a880990fda 0xdec10281170096 0x9c15580910356 0x72c0088805006a))) (q (q (w 0x9d4138826704da 0x7413886f7003a 0x284108850c8027 0x116422a8611088a) (w 0xc0c07a401d84ae 0x1fe0c5818d0077 0xb041aa87b50355 0x64c07a40998332)) (q (w 0x9b413382710132 0x1fe009835b00fe 0x1fc0c8818f0075 0x1a6c38c857e8077) (w 0x79408c407f8166 0x8943d0829502fa 0x144426f851f0a12 0x1b742b240998d5e))))))) (q (q (q (q (q (q (w 0x12740be83f30c76 0x1abc27885c5099e 0x2a400980990ec6 0x1ea2059c03b014e) (w 0x264235809d0bea 0x26605380130076 0x2ce01d80b30af5 0x93c05980270131)) (q (w 0x99c01a40998152 0x8941a640998132 0x16fc27c85190b66 0x8642f040b38792) (w 0x40602a80a081ab 0x6aa094c37b0585 0x1c5c3fb822b0406 0xd7403480550b82))) (q (q (w 0x27a02ac09f0142 0x71628d819180de 0x1d2a0e4c70f0141 0x532083c2a1020e) (w 0x104408841cb8822 0x7ae076842683cb 0xb22104c0590141 0x962150c12500de)) (q (w 0x184404f42bb8922 0x6b42a142c188c6 0xb8e3f787788593 0x842174c29d0eed) (w 0xa740324303888e 0xc16092847880cb 0x1f6c2bf807b0ab9 0xd061ed81b28637)))) (q (q (q (w 0x96214dc2950535 0xd941fd434d88ae 0xdbe038843e86cb 0x18721bdc2ab0585) (w 0x11ec0d9416182c2 0xf2409b8770870b 0xe3c1a243a58652 0x2124324438f8182)) (q (w 0x29605287d487b7 0x120a21fc66f0a39 0xcb4273444580de 0x77a196c0a70a0e) (w 0x1d3c3e241df83fa 0x8c60ea823088ab 0x2012227c377089d 0x85410b82c3039e))) (q (q (w 0xac402f82b8842f 0x9c415c445d8586 0xae2234c29d0dee 0x119a235c2670e9e) (w 0x9d43a884d70592 0x135c25382128593 0xae43248775039e 0x16fc26685b30592)) (q (w 0xa3c234846b09f2 0xa02164c2c308ba 0xa3c14e85bf099a 0x8341f9866d0586) (w 0xb242d185430142 0xa0622e80590572 0xb0c15c82730c91 0x1742140c28109ae))))) (q (q (q (q (w 0x150c2f081af0fba 0x135c10280b30532 0x11a413a87510b7e 0x13e413e85e50586) (w 0xa0412782c90b46 0xb0a059c28100be 0x2cc28c41af88d6 0x722059c1af0b66)) (q (w 0x15c36c822f0822 0x15542c1881502b6 0x14642e485930ada 0x561328014835f) (w 0xa22117c4830aa9 0x178a041c2850106 0x2a426b80a7035e 0x8f404641af8166))) (q (q (w 0x9540fd841700a6 0x99c2d9875100b2 0x164c1d38281879a 0xe6405484d70b92) (w 0x114c1f983ed035e 0x13e4036809f07ea 0xa160598519014e 0xa66047817d0b05)) (q (w 0x160a164c0a709f2 0x8743b485d901e2 0xa542df875104aa 0x13e428c806d0592) (w 0x99c2d98059014e 0x16628c80a909ae 0x114c02c82850bc9 0xfcc1fa83ed0046)))) (q (q (q (w 0x13e428c806d013e 0x8e0d780b3014e 0x13e42e485930501 0xe6405484d7014e) (w 0x114c1f983ed035e 0x2cc28c809f07ea 0xa5c029808c80b3 0x135c05384f900a7)) (q (w 0x27c1f983ed0152 0x99c2d9406d8a32 0x22a140c1af01e3 0xf3c027808d0756) (w 0x86c32d82810362 0x164c0d186650896 0x29c27c85c90a6e 0xfb401180a909ae))) (q (q (w 0x1b428c809f07e6 0xa62011c0b300b2 0xfb402c802303fe 0x13e428c809f07e6) (w 0x1122011c0b3014e 0x2054011401f803e 0x2052011c0b3014e 0x16ca02cc0b3014e)) (q (w 0x135c10682670136 0x16401181af0152 0xbba036c0b30a32 0x102400f83cd044e) (w 0x1b40ef80f10436 0x29c27c85370b26 0x6bc1cc80a909ae 0xfcc336802303fa)))))) (q (q (q (q (q (w 0x2cc28c8059013e 0x164c0298400803f 0x135c05384f90b92 0xfb401181fd0152) (w 0x146402c809f07e6 0x100c1e684410166 0x8ba029c1af0732 0x8c010851900b2)) (q (w 0xc6200fc053003e 0xee43a34021870a 0x49421340238216 0x1663e8836e80a7) (w 0x11d4036c63d0e25 0x3fc190408d824a 0x1541e0409b8782 0x13ec0b985e90546))) (q (q (w 0x1bc3ec80dd0162 0x27c06281470b82 0x174c2da811306ba 0x18420a861107be) (w 0x165425d83c50506 0x3b428d853b0b96 0xc5a02ac30f05a2 0xf04057832703ba)) (q (w 0x5cc0bc80c70196 0x19340b781710226 0xfcc1fb863b0dc2 0x1e9c27d806f013e) (w 0x3b428d85cb0b2a 0x179a058c56f0022 0xf241e385e10026 0x1bc3d185c08167)))) (q (q (q (w 0x2c427d828f053a 0x15405985e90f4e 0x156008851b0ade 0x2c610580650c41) (w 0x35435783310f89 0x15602a85db0162 0x1bc161829f09f5 0xd7404f80a90b82)) (q (w 0xf1402b861109b2 0x1542f480b30976 0x170202ac56f0a36 0x27c28d807d045a) (w 0x7142c2409f8a36 0x27a058c3c50c22 0x184405884fb014e 0x120a04fc585078a))) (q (q (w 0x56c0a5814d0822 0x172c2ca86af0bce 0xf6403780570022 0x1dd426c847507ea) (w 0x1e9c27d856f0a36 0x176c21787508163 0x44087862301ca 0x136423a83f70c9a)) (q (w 0x13ec2b7851b0eea 0x17841e585e70f4e 0x27c05985e90162 0x1562c280550b4a) (w 0xe204fc0570141 0x9cc14340b18012 0x18415d40b384de 0xa7415681f881ab))))) (q (q (q (q (w 0x3c60e4851481bb 0x9207fc05b04ad 0x1b41e1410b8702 0x12f410484ee80db) (w 0xf2c1f2414789be 0x9ac12841a38872 0xf941e385408363 0x1ecc0c88146838b)) (q (w 0x12c432441dd8142 0x6aa0efc26b0586 0xa943b941f98d42 0x7fe10287b483fb) (w 0xa9a028c17500a1 0x9d40594209834a 0x83600186828167 0x14210dc3c90925))) (q (q (w 0xf1c227405182a6 0x561338014845f 0x95e1df82050fc1 0xa2a137c17b0655) (w 0xa0614e8455072a 0x1d02142c63f062d 0x6ba14cc19100de 0x1bc2c341af8432)) (q (w 0xa8e40a83cb09fa 0xa9e2e183c70b89 0x16220dbc183036d 0x13e215dc587078e) (w 0x161a164c4fd0796 0xb52177c5830796 0xb5612e87a10aae 0xc8627f83c909f1)))) (q (q (q (w 0x1422195c11d0cf9 0x1cf40eb436f8192 0x9fe160827e870b 0x1142160c15b07ad) (w 0x2521cac7630e82 0x994381409588a2 0x15a403085148757 0x91e123845e8773)) (q (w 0x94c10f88210771 0x94e12986cf04aa 0x10fa023c047025d 0xbe412342558026) (w 0xf3614d85088773 0x147c37b851104aa 0xd6c15584df0c92 0x46431c86dc84ab))) (q (q (w 0x3f21f2c17d0f42 0x89421240fd824a 0x141c07e85088803 0x137c28f86f70a22) (w 0x146c324851d0556 0x8941f285088807 0x144414782670a1e 0x137c324851f0dee)) (q (w 0x141c201851b0556 0xb143f481b287cb 0x95612a83e48807 0x137c37b83cd0a21) (w 0x147c28c83c90556 0xf361f282550c92 0x15ec03887a109d1 0xcfc37340718ec6)))))))) (q (q (q (q (q (q (q (w 0x1026076844c87cb 0x18ec36e86d10e61 0x1bbc16f44258916 0x12f40ad84e685bf) (w 0x36406b82e0884f 0x26e19c809a81af 0xa94100860b0239 0x472152c33d0782)) (q (w 0x64069402f805e 0xe241df802f0466 0xf9417686990c66 0x1c6c0de82fb0f92) (w 0x15aa00cc2a50356 0x15c189402f9046 0x206a0dec0cd01a7 0xa960dd87790eba))) (q (q (w 0xc2a0bbc54502ed 0xe0412b42e183a6 0xf960f186c284af 0xca61948341072d) (w 0x38e17580e30619 0x8fa1a0c21d07c1 0x1da413141338266 0x88c11084f109de)) (q (w 0x11b406183ff043a 0x4d419782f707aa 0x138427981db045e 0x86c27b83cb09d6) (w 0xe6c06c842706ee 0xddc21983cb073e 0x88609b84948437 0x86e27e83cb0436)))) (q (q (q (w 0x86e10d80a904f1 0x13f410d84270725 0x8fe33a848e8437 0x1bea131c74f0585) (w 0xefc23b82cd05fe 0xe04156840b1066 0xb0a13cc75104da 0xe0637f82ff8f5e)) (q (w 0x31407287d90c11 0x1c319877a872f 0x1c9440181c2800f 0x14e440241c38e46) (w 0x4740e082130066 0xe7e02b81c88067 0x111207ac27301e9 0x6441fb864d03ca))) (q (q (w 0x9ce063811083cb 0x203a1f0c15b0299 0x694378440b81c2 0xa1c3728432885f) (w 0x1e5a21cc4db06b6 0x3da201c3a70806 0xcdc24283230676 0x15420184dd0c92)) (q (w 0x96c26982f30872 0x78c3dd860b035a 0xf2c13086ff04ca 0x3de265826709b6) (w 0xdd424080810a41 0xf2c1328433026e 0x136c3c484d705e6 0xca2040c4d304ce))))) (q (q (q (q (w 0x99c26d84d5078e 0x78c38184d683c7 0x1bfc13282670406 0x78e04084dd09a6) (w 0x984265813f0425 0x78c1338081059a 0xde430182de8103 0xf2c17984330366)) (q (w 0x1bfc0fd824f09a2 0x4fe02a826709b6 0xc5409a80f90a69 0x129423d839b075e) (w 0x4dc0d9823d092a 0xf1c1c9822f07fe 0x1c0c26e832706ee 0x7ec26484c10de2))) (q (q (w 0x3e626982c709b6 0xb1c07c813f09ad 0x994269808100aa 0x20626a86ff04ce) (w 0x1ad439184e50d81 0x19cc133835b05a2 0x132c040860b03c2 0x1e9436040f98dfe)) (q (w 0x20430581e10402 0x1d6a09fc6ff0996 0x137429083690202 0x20441628749097e) (w 0x184423d813f09ae 0x99413383c50366 0x80c0ea81c109aa 0x1bfc26580810c16)))) (q (q (q (w 0x1b0207cc0f900aa 0x137426b83c10316 0x3e426d83c70796 0x182c0f082010406) (w 0x132c13386ff0102 0x8ec07b84d68103 0x20613384cb0102 0xccc1d540f78432)) (q (w 0x1bfc13380f709ae 0x406110839a81f3 0x4fe37f8333038d 0xf1c02a83770201) (w 0x192437b84dd0066 0x9943d582f1027e 0x3e413384db0dfe 0x76c0be84c68203))) (q (q (w 0x137425e87dd00aa 0x192415586f7040a 0xff4320413f851e 0x3ec17b83e30446) (w 0x5ec26340fb86ee 0x8bc14884170176 0x1324260813501f6 0xf2c1f886a709a2)) (q (w 0x105c09940fb81b2 0xebc148832f05ee 0x132426080fb0762 0x4dc252837709a2) (w 0x3641e583f10d4e 0xd84162881081b3 0x133c3b4821d04b6 0x1254353839b01b2)))))) (q (q (q (q (q (w 0xddc1c9813707e2 0xc3c37f81fb00aa 0x136c1e580f905b2 0x36608084d704ce) (w 0x3640cb825b0f99 0x9841328267074e 0x204a06cc10101f2 0xb2c18f866b0136)) (q (w 0x36426e8287066e 0x82c07c813f04c2 0x1bfc13384db0102 0x8cc22d409b84ca) (w 0xbc435f84d681b3 0x3e61cd83a5075e 0xdd41bb80d900a9 0x131c13384db01f2))) (q (q (w 0xf141ef82650dee 0x135409b84a5092a 0x1e7c25e40d98136 0x131c37f80d902fa) (w 0xa04119855a81b3 0x1c4207cc26504ce 0x5cc02a83c10406 0x130c076840900a6)) (q (w 0x137407c8069098a 0x131c26a86ff01b2 0x14e13286f70136 0xf2c26e82ff09ad) (w 0x99437b8053078e 0x14e13384db0dfe 0x1bfc04082ff1049 0x12fa06cc2650c92)))) (q (q (q (w 0xb0c05384bd066a 0x20402984cf01f3 0x36426e809b09aa 0x4060be81da81f7) (w 0xaac01984bd00aa 0x136c13280fb051e 0x137402984c704ce 0x3dc26b403381b2)) (q (w 0x494090815e80a7 0x1a9c13780d706c6 0x4dc1f884a50dea 0x13741e3839306ee) (w 0x130402a82c7085e 0x35e26d84d309a2 0xa5c16180a70979 0xc9c38140d9851e))) (q (q (w 0x3de26d83c7075a 0x131406c81550a69 0xf5c1cd826f01ee 0x14c0fd84c90982) (w 0x129424a82650dfe 0x135426383c7026e 0x136c01984d30136 0x47407c40d984ce)) (q (w 0x3641ba8663099e 0x35c166820b09ba 0x2040198053098e 0x99c37f809b09aa) (w 0x99c01986ff085e 0x5f4203403380a6 0x9ec1b240538792 0xddc09281db08fa))))) (q (q (q (q (w 0x26e12b80548103 0x111206bc29d05c5 0x139c2b5855d01da 0x2a43fd40d98022) (w 0x20b412482c30326 0x10940b98055077e 0x18ec01a807d02da 0x20c10e821e81ef)) (q (w 0x10c401f8181010a 0x4d405d83e70002 0x2b41fa8453074e 0x29c27b403f8b8e) (w 0xfc0b6806f0586 0x18ec01a80f70b7a 0x171c07380af07e6 0x44075879b01da))) (q (q (w 0x1840658312807f 0x9ca041c011006a 0xfa07bc3f70c9a 0x440768591053a) (w 0x6040448118807f 0x4218822707a6 0x5b409a80bb07ce 0x10f401f85bd00fa)) (q (w 0x39c05683a7015e 0x3b42c885c701d6 0x19b431d824f0022 0x3dc1fa83d907e6) (w 0x72c36c403f8022 0x20b2057c06f02b6 0xfc02a80350e9e 0x3341cc86b90206)))) (q (q (q (w 0x18ec0b681730916 0xf8c03c809d07e6 0x32c05680e7018e 0x3b42c885c70822) (w 0x4a07cc0110f36 0xf241d4865906c6 0x18ec245816d01f2 0x1e4061809d07e6)) (q (w 0x2b41ea83e308da 0x33406580c701ce 0x3b42c885c70822 0xd207cc0110f36) (w 0x5f4133866700b6 0x33402f84f700ee 0x16f407984d50b9e 0x4940da82d104ea))) (q (q (w 0x4c04c862506b6 0x3ee2ec856b0732 0x56c28b83050ad5 0xf6405741218ad6) (w 0x145c23a805707ea 0x171c2b580a709ee 0xfc04e40af8b22 0xd42b5807d0106)) (q (w 0xd42de805b0a2e 0x15ac057826304d6 0xfc3ba84d4807f 0x3ec2d683c70d72) (w 0x54c07c403f8b02 0x15c0f2831308f2 0x29c26a84f70a2e 0x16442e3856b0152))))))) (q (q (q (q (q (q (w 0xfc1a582490b02 0xf2412485df04fa 0xaea01fc03f0696 0xfc076864704ea) (w 0x16411280348107 0x15ec02f84e904ce 0xf242c181b50026 0x14243cd86b90576)) (q (w 0xfc0768083098e 0xa74158836e80b3 0x9f402c4083851e 0x77c04182c2813b) (w 0x3b402c809d05de 0x47c35b4059807e 0x52c06380cb024e 0xf242b64083829a))) (q (q (w 0xf2400f409d8ae6 0x1ac0bf808a803f 0xf9c35b8431009e 0xf242e6406b82a6) (w 0xf2428c408b8b92 0xf2c2b840af8a3e 0x1ac23c40f98ada 0xf2407480ed015a)) (q (w 0xfb418980cb018e 0x1ae02b80a107e6 0x1ac0a186b30ea1 0x28418983f507d2) (w 0x131c274850900ae 0x196417780a9014e 0x2b43cd857d0aea 0x16401f80ef01da)))) (q (q (q (w 0xe1c426852880d7 0xf041df833f067a 0x64c0c683db036e 0x20c06680550afe) (w 0x2841fa83d9029a 0x131c2d682bb02b6 0x15f42ba80a90132 0x1ac02c803f01da)) (q (w 0x13741e384da80d7 0x131a074c0a90107 0x157403580570152 0x16601f80ed00b2) (w 0x16401f80ed0a11 0x18542f88558807f 0x3c2035c71500b3 0x33432481cf05da))) (q (q (w 0x9a077c41d018a 0xd3c0778263086a 0x75c156813d077a 0xfc0c9804b070a) (w 0x3be08a81170236 0x3c62b983c70ae1 0x47e21f81c900ae 0x12f2093c09901d2)) (q (w 0x8b432a842708f2 0x1bc03e82a701ea 0x43c206863b02e2 0xfc093843f0576) (w 0xb0c0e482548267 0x9d41338271004e 0x3bc093804b0266 0xd2077c11b007e))))) (q (q (q (q (w 0x104c13383dd0716 0x2bc15c809d021e 0x4fe077803f0267 0x50e05384450591) (w 0x1c74151803d02e1 0x4b408582ef04ba 0x4fc0c98025027a 0x9608d803f01de)) (q (w 0x31406680e3057d 0x5c421483d90292 0x66438e81510546 0x50c07c825d05de) (w 0x16aa01ec2ef04ba 0xd5419f833d109a 0x46c1b58387007a 0xc542158618807b))) (q (q (w 0xbbc124825d04a2 0xb14166832707b6 0x1cac1b683bd077e 0x4b4095804d007a) (w 0xf6012811b007e 0x744166878d0655 0x38e154864907b6 0x3be03882350129)) (q (w 0x3bc283871f0a29 0x9c0e8821306de 0x97c32483db01ba 0x4bc0238009009a) (w 0xac4054835701c6 0x664395828f0c26 0x4e409e873d068a 0x46c01f803d0182)))) (q (q (q (w 0x95c3a8403d804a 0x1abc1c7812d008f 0xcb42ae403d807a 0x3a423c80f081bb) (w 0xdac16840e3887e 0x4b2074c0f3106a 0xd1c0d580c10a4e 0x1a1441c82150406)) (q (w 0x2c6058812e8217 0x6ac102862f04ed 0x70c00b80b10a4e 0xd1c00284608163) (w 0xb9c10982030d06 0xd5c1aa810b0162 0x3ba058c6850c6a 0x4ba085c6f70556))) (q (q (w 0x80c13b804d0e22 0x3bc05b81a90fce 0x42c16180a9014e 0x10fc08d86850162) (w 0x4aa058c3550576 0x11bc07780bf0a92 0xb0c0e980a70616 0x2de15d843f0236)) (q (w 0x4b4095804d0f2d 0x1d1c08580c1034e 0xd5c05882cd016e 0xaec21f811b06aa) (w 0xd6c09c812c8163 0x2c404c80130332 0x15c01980268163 0x27405481c9016f)))))) (q (q (q (q (q (w 0x12cc01a40ef815e 0x3bc0cc815104ce 0x2c415c809d015e 0x46c01f8025007a) (w 0x9741ca82ee804b 0xf41338278807b 0x61c01c8217051a 0x24024804d0266)) (q (w 0x6343ca812d000a 0x9409d8173007e 0x175c1e485d0807b 0x4c1ad812c8163) (w 0x3be01e80250276 0x9409d80970389 0xda04bc0ef007a 0x29c3cb82430352))) (q (q (w 0x24024804d0086 0x2f409d87950312 0x25c0128635059a 0x4ec09680ef007a) (w 0x1ac21b4009804a 0x3c2d5801301d2 0x41408b81e7038a 0x4ec01f8009032a)) (q (w 0xa22004c03d004a 0xfc2414037853a 0x13401b803d80e2 0x243ca8049030e) (w 0x61c0b98169004a 0x1e54024804d006e 0x1752004c009004a 0x49a012c5d7078e)))) (q (q (q (w 0x1fa01bc129007e 0x175c01f812700be 0x4c1ad82d101e6 0x10c066804a8087) (w 0x84c2b04049806e 0x15940ea81d9035a 0xbc0da831905ca 0xbe009856b0ad2)) (q (w 0xc52025c0fb0b01 0x4c16380590f96 0x10c086840d0dc2 0x1b8437a802f0096) (w 0x124086840d081e 0x4c1ad82d101e6 0xbe01f81270696 0x10e17087550585))) (q (q (w 0x10a024c37300a9 0xdc01f8127022e 0xf1c34a4037805e 0x104c31d83dd0126) (w 0x1bdc155810f081a 0xbc01b86850586 0x1eda017c03f024e 0xa740ef877903a2)) (q (w 0xde01782ad0c92 0x1432021c39f0a19 0xdc2768577088a 0xde01782b1007e) (w 0x12e01787b703bd 0xb0c05480430995 0xfc02580438ac2 0xfc021404b806e))))) (q (q (q (q (w 0x1fcc2814043806e 0x77c3ba81d30702 0x1abc01b804b0086 0x45c1aa4037805e) (w 0x33416386448087 0x1360ec86ec8097 0x10ec29484451031 0xa4c1588355022a)) (q (w 0x1e4c14540598782 0x764298829d04d6 0x2c29481f70832 0x2e105800f001a) (w 0x8e4022818f0281 0x1cac154811d06e2 0x240058389036e 0x16419e833f064e))) (q (q (w 0xbc01f80370416 0x3240df86ac801b 0x54401380a302d6 0xf6c21a80450282) (w 0xd41b8821d0472 0xa3c15482b1023a 0xfc1c481b70e56 0xbc01b820b0012)) (q (w 0x18cc1da81f8801f 0xcfc19e800d001e 0xbc004803f00b2 0x11fc09084d48013) (w 0x3601786af0696 0x1594267809f0a21 0xf7421a800d02c6 0x43c20684130dc2)))) (q (q (q (w 0xc9c02a8037007e 0x36004802f067a 0x1cac37f839105d1 0x1604026857a801f) (w 0xcf4005800f001a 0xbc01f8327067e 0x2600480370416 0x74c1ee809504a9)) (q (w 0xa74158810f0826 0xfc00483c106a2 0xa6440c4009805e 0x6140c1843b0a52) (w 0xfc0048173030e 0xc1c1ac4009805e 0x2408b80230c92 0x18d42bf400b805e))) (q (q (w 0x15ec0ec8285019a 0xdc01f85810aba 0x1b3c00e400d8012 0xe5401a802705b6) (w 0x82c31a843504c2 0xdc01f800d03f2 0x61c0b98009022e 0x2c1dd83270972)) (q (w 0xedc021400b805e 0x2e01780090016 0x3e04f803303b9 0xbc005818d04d5) (w 0x75436a84708017 0x7e418b81a7048a 0xf041df867b064e 0xad42b2401d822e))))))))) (q (q (q (q (q (q (q (w 0x1b8400e828f053a 0x37427383f30cda 0xfc2b58129014e 0x2408b802f006e) (w 0x1aac0cc401d8016 0x1b1c0064023822e 0xe1c3a1805500e2 0xaa431d83bf048a)) (q (w 0x19ec42683f3064e 0x45c105800f06aa 0x2c01180a70152 0xfc01780370012) (w 0x6e402a400b803a 0x12c0d38511001b 0x1424193884d02c6 0x145c10583550cf6))) (q (q (w 0x334089840d0dc2 0xbc01b86350a2a 0x2408b800b0a0e 0x6bc11b4009807e) (w 0xb141af80488017 0x1dc0d8400f843a 0xac414e803c803b 0x99c01381c88047)) (q (w 0x1072017c03f04ea 0x123428a82eb018a 0xbc0138509024a 0xdd413a82670746) (w 0x92c1e083bf064e 0xfc023805505a2 0x7fc15b803c805f 0x9c41c681ab04ce)))) (q (q (q (w 0x145c02383c1077e 0xbc28b8023005e 0xbe04280d88047 0x8c01787a709cd) (w 0x9f40c680230a0e 0x1c7415184828047 0x974177803f0286 0x68a011c0230012)) (q (w 0x4ca017c1850306 0x2601f80090046 0x5b416581730691 0xf8c081807900aa) (w 0x10441be815102a6 0xc3c073801f0b2e 0x18ec04583990012 0x39405683f30916))) (q (q (w 0x2c406580c7073e 0xfdc3268111019a 0x27405780570142 0x160c1e48588803f) (w 0x31c0ab814c8047 0x19fc00f8022806f 0xccc103401f84fa 0x11cc35780910566)) (q (w 0xd6c41583b9059e 0x4c01d82c300be 0x4e004801f0d5e 0x5b402a81350205) (w 0x79407380d10296 0x18ec24583d900de 0xfcc1fa84c709a6 0xe2c1e480c7019a))))) (q (q (q (q (w 0xd401381c90626 0x12f425f84d70cfe 0x132426880330982 0xe64004830f098a) (w 0x7e0098099014e 0x402782290081 0x2ec247865d0196 0x6004830f0206)) (q (w 0x144c1b1878108e9 0xce09282d705a6 0xee06385ef006d 0x66c0cf80d50a15) (w 0x3ac000c03b0002 0xe9c16c8399015a 0x34402a8033024a 0x1a9c081403b8012))) (q (q (w 0x5c428080c70852 0xcc01d81c9083a 0xe64187817902ea 0x15409283a705b2) (w 0x40a01dc00901a2 0x3dc24580e702a6 0x137c1f981c906fa 0xc3c27084f3028e)) (q (w 0xf609280270012 0xa3c01fc27103e9 0x1b7421683ef011e 0x34402a80350076) (w 0x1f8c383403b8012 0x1dc03785110083 0x29c1cc803d0076 0x6341d382d9003e)))) (q (q (q (w 0x9b400480d100aa 0x15ea01dc013004e 0xec28480410a4a 0x240688055003e) (w 0xee133803504da 0x14fc0a981790205 0x49404682a10dba 0xe5c0a7403d80de)) (q (w 0xe0c0f280090392 0xf402a82cb0612 0x99c0118035093e 0x122c1ec8453006e) (w 0x2841f983f50c76 0x22c19080af00ae 0x2418782d90076 0x4c04c80a70732))) (q (q (w 0x6f40584023803e 0xf943a84037815e 0x63402382cf03e2 0x26400f80370012) (w 0x125a01dc0230026 0xf6308865d019a 0x89401e845904a5 0x29c1338827006a)) (q (w 0xdc0c6804700aa 0xec04c801f0046 0x1d7c383403b8026 0x9b402382cf0076) (w 0x240118037031a 0x7e00f80130132 0x634136824b007d 0x264004801f013a)))))) (q (q (q (q (q (w 0x34c07840138026 0x7e0098083087e 0x2430380d301f1 0xde303825c8047) (w 0x181c01dc3cb09ad 0x2401b802309b6 0x197c324403d8026 0x1a7419886d30526)) (q (w 0x4c26d83cb09ae 0xfe0c180090182 0x10600482bd0da5 0x7c01e80cf003e) (w 0xc8c072811e803f 0x20c00486e7100a 0xc1421f403d8026 0x152021c0f10576))) (q (q (w 0xf401240458fba 0xf600980f1019a 0x71a023c2cb040d 0x10c02a403d807a) (w 0x56c066802502ee 0xccc009808301e2 0x4a201ec009007a 0xdfc1234043869e)) (q (w 0x10401e801e8093 0x31402482c2807b 0x7c07880cd004a 0xaea024c0130082) (w 0x29c27e843f011a 0x3c404180490097 0x4c01e80410bd6 0x12402580428093)))) (q (q (q (w 0xf42f5808301e2 0x2072021c0130082 0x24021805501be 0x3c40668025018a) (w 0x10e0208013003e 0x13f421f814500d9 0x17ac07880a701c6 0x2341bd84fc8093)) (q (w 0x20c078843f0026 0x49402480130bd6 0x11c02a82fb0576 0x30407880cd004a) (w 0x10c1a880130012 0xf600f8041007a 0x39c01986d90205 0xfcc31d848b02e2))) (q (q (w 0x1e9c16482a30786 0xb2c02b8055024a 0xafc177830d04ba 0x3e401f80c7019a) (w 0x2ac01e82b903d2 0xc3c098801f018a 0x1f7200fc0090026 0x8c4089403d854a)) (q (w 0xfdc231864d0212 0x974004835d0cba 0xf407c82bf019a 0xab4147832505de) (w 0xf0414e82510c92 0x2400f81a30672 0x1a72017c013005e 0x181a01ec0090c66))))) (q (q (q (q (w 0x24017803d022a 0x12bc0e2402f803e 0x2400f802f0572 0x6f4012401f8026) (w 0x4c04180f1087e 0x7c15c811705fa 0x98414340258026 0xbe176881b0602)) (q (w 0x9401b80c50045 0x2a011c0090026 0xd4c017800b8382 0x24009801f004a) (w 0x9fc1478424805f 0x594128807d044a 0x87439f403d80aa 0x81c0d6815904b2))) (q (q (w 0xd401e82cb1036 0xfd42298023005e 0x2fc02b80a107e6 0xdc1a982ef017a) (w 0x24009801f004a 0xbe01d84da8047 0x941a980f90046 0x8e0098009003e)) (q (w 0x39c0ba80010069 0xb5400580ab01d6 0x34c0e486d90066 0x9743d082c900ae) (w 0xb641d387a70816 0xbbc02a8125005e 0x20740b2825101f2 0x8c05f80db01c2)))) (q (q (q (w 0x7c01283530026 0x1b3433540018012 0x5b402a811b0596 0xfcc072863b0dba) (w 0x7402b80a10532 0xbc177818d04ba 0x61c164817301f2 0x941a980130002)) (q (w 0x972000c009003e 0x4c15f80f9037a 0x94334802f0002 0x60048013003e) (w 0x2e00087750571 0xd9a009c7750001 0x76030807d047e 0x15400e82690069))) (q (q (w 0x81c023843f058a 0x3d415382bb01e2 0x4c00480010152 0x10d2009c00b0f1e) (w 0x2400080130666 0x82421a40098016 0x2400580010c5e 0x6008800104ea)) (q (w 0xab406b4009841e 0x4e11980548017 0x15200ec36d00a9 0xd6c168401f8596) (w 0x9600083a08047 0xeba017c0010739 0x41e840338002 0xee25a8054806f))))))) (q (q (q (q (q (q (w 0x15201ec7cd00a9 0x409b403f8932 0x10e00083c48083 0xfea023c00107e1) (w 0x421140498002 0x13600083f88097 0x152027c7cf00a9 0x149c02a4057832e)) (q (w 0x1ae184805480b3 0x152036c53300a9 0x195c02a406f8aa6 0x1f6000831080f3) (w 0x1ea02ec00100b9 0x423e407b8002 0x20e1ad832480ff 0x7f2042c00102b9))) (q (q (w 0x47402a408b86b6 0x23e0008282811b 0xa6a031c06300a9 0xc6a048c0550002) (w 0xd6c03240938002 0x2560b0805480cb 0x2ca010c0010041 0x40f5409786b6)) (q (w 0x27600082c08133 0x15204fc0010801 0x14e402a40198032 0x1560bb80548143) (w 0x5ba000c0010101 0x1dc14a817d00fa 0x1f6092809880ef 0x2061268453008d)))) (q (q (q (w 0x26628380270011 0x264051c6170f39 0x6442734099814a 0x2b61a6804a8157) (w 0x24e02184150125 0x1741e7817510a1 0x1f4092807500e6 0xf8202ec0c70196)) (q (w 0xbb428a405b80b6 0x3140d682dd05e2 0x56c02d80ff010a 0x115c0218421097e) (w 0x73202dc50f0096 0x3b4010407384b6 0x15d40d0819d0022 0x18424882ae8043))) (q (q (w 0x66c181804a80eb 0x1632057c58b033a 0x842c880750482 0x151a010c50b015e) (w 0x163c0d0819b0c56 0x1e2010c55f0042 0x16203ac01f000a 0xc42504079803e)) (q (w 0x23405080570586 0x1d403c82390ce6 0x1400f8017007e 0x141d1806a800b) (w 0x152002c03f003e 0x7c34540178ffe 0x7c00b4005800a 0xc619b8054802f))))) (q (q (q (q (w 0x1fc201fc25b0935 0x1e2c1e040558376 0xec0278055008a 0x1ba018c0050062) (w 0x7401e82670746 0xc4002801f007e 0x15424381a5003b 0x1640278005003e)) (q (w 0x1e400e403b803e 0xd5c06d801a803b 0x6943ec81d100da 0xc740188005003e) (w 0xf92002c0170076 0x7400f81ab03e2 0x6aa002c079000a 0x56c04240178456))) (q (q (w 0x7601082f68037 0x83200fc02100b9 0x84a010c6f70376 0xc0f7802100e6) (w 0x1bac0494003880a 0x101401080110006 0x201c05a40038056 0x152400180b90006)) (q (w 0x4e00982888043 0x8630281ed0041 0x86a015c3750139 0x1cd403f403181fa) (w 0x21c04486dc8077 0x106c1f5863b00ce 0x3a01ec6fd083e 0x3341a1814f0236)))) (q (q (q (w 0x942fe8760801f 0x1c8c3f580c505e2 0x842f986f6804b 0x5c3a1402183da) (w 0x5e01187c90116 0x26405280b70011 0xd413480b6807f 0x59c1a08288808b)) (q (w 0xddc1178033051e 0x1f7c381403380d2 0x2a407a404f8662 0x294053852280ab) (w 0x16601180f280af 0x1162ae80610089 0xc30280390acd 0x2dc055855c8007))) (q (q (w 0x12c1ee80550012 0x114402240098766 0x1c4025804d07ba 0x17c05180568073) (w 0xfc01c4045814e 0x23c28a40098012 0x1ff41c9403981da 0xd8c0bd80c308da)) (q (w 0x49416c83770002 0x1d42000c0470d4e 0x141201fc18d0136 0xe600485090072) (w 0xbe404a8107000d 0x6c25f400780b2 0x145417980090eea 0x6e004851d0a32)))))) (q (q (q (q (q (w 0x144401d81230231 0x1ec282404d89be 0x24202bc0090a2a 0x137c0be85110076) (w 0x2401c85168077 0x6d441583cc8073 0xea02cc05f0586 0x29c28f85090006)) (q (w 0xe00486af00b2 0x1b3c056800f0a09 0x1bd41338035004e 0x143402180470842) (w 0x145402c80a90006 0xe01c86af0012 0x1474131809700b5 0x137a007c0090052))) (q (q (w 0xb0c147829f0202 0xe600485090052 0x28c25f809f0069 0xe42888031014a) (w 0x1424007851f0d76 0x24014851d0a32 0xdc00a8034801f 0x12fc2848029024a)) (q (w 0xba00ac0090152 0x14414b8033003a 0x14c24a84a50d4e 0x10402380490202) (w 0x140400a851f0d76 0x142401481250a32 0x12fc0ad80a709be 0x2428e800f0152)))) (q (q (q (w 0x9c01e8464802b 0x12fc0ad8509006a 0x205a00ec0090a3a 0x144439a801d0482) (w 0x2a405384df002a 0x142402b8029001e 0x17fa007c0090a32 0x560048043082a)) (q (w 0x1aec398400f801e 0x15c0108014803b 0x13415882f4802b 0xea010c04b005a) (w 0x8428f801d056e 0xd4398822506ea 0x2428485110482 0x15c00280470d4e))) (q (q (w 0x9c0404005802a 0x16a00ec267006a 0x7428e815b004a 0xefa00ec4bf0046) (w 0xfc0c6851d0056 0x12fc00e800b0586 0xf7c03b400b8eea 0x10c26f84a5005a)) (q (w 0x147c02280410096 0x142428b85110016 0x15c00280150012 0x2e027801a800b) (w 0xd4c03286db1031 0xa4041800f0662 0x2e00480050016 0x15425f815b0725))))) (q (q (q (q (w 0x15c01480010a22 0xc3c28e800b0a3e 0x2428985010a12 0x143400481f28003) (w 0x2164005c009000a 0x187a000c00100ae 0x110c2448211058a 0x4428882db01da)) (q (w 0x1054025844704d6 0x15c02486e10086 0x143400085170a12 0x9a00ac0050012) (w 0x7e200bc6fd002e 0x5c03181930cf6 0x10c2108005053a 0x142402b800f0002))) (q (q (w 0x5405484bf02b6 0x4200bc0090a3a 0x98400c401b80fa 0x1cd402d801b031a) (w 0x5405380a9002e 0x2428485170a3a 0x5600780570002 0x18ba00bc0090a11)) (q (w 0x3c3428009079a 0x6602b8001002a 0x10843b0801f0021 0x1a400982768037) (w 0x6c008800d0d4a 0x56c16180a709be 0x145c28e851f097e 0x10c1ef85010a26)))) (q (q (w 0x2400286850dee 0x15c0008015001e 0x137a002c019002e 0x95428880770f3a) (w 0x10425285170a3e 0x10c1ef804b005a 0x3c3428017000a 0x5402b80010012)) (q (w 0xc31a8006800b 0x141c00280010016 0x12 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h96 h97 h108 h112 h114 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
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
  have u68 := (R u4 Z141 4)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1936 98),Z3493,(R (R u1 Z18 1) u2 2)⟩,⟨Z653,(R Z2300 u61 61),Z3826,Z653⟩,⟨(R u82 Z1108 82),Z2683,(R Z3961 u79 79),(R u82 Z1108 82)⟩,⟨(R Z1526 u32 32),Z2992,(R Z4060 u93 93),(R Z1526 u32 32)⟩⟩,⟨⟨(R u1 Z213 1),Z2067,Z3579,(R u1 Z213 1)⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z2361,Z3866,(R (R (R Z749 u7 7) u16 16) u31 31)⟩,⟨Z1242,(R (R Z2748 u119 119) u125 125),(R Z3981 u87 87),Z1242⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3096 u44 44) u59 59),Z4109,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z429,(R u108 (R u98 Z2145 98) 108),Z3665,Z429⟩,⟨(R u82 Z910 82),(R u112 (R u108 Z2474 108) 112),Z3920,(R u82 Z910 82)⟩,⟨Z1337,Z2795,Z4016,Z1337⟩,⟨Z1789,(R (R Z3227 u125 125) u128 128),Z4130,Z1789⟩⟩,⟨⟨Z531,(R u112 (R u108 Z2250 108) 112),Z3739,Z531⟩,⟨(R u82 Z1009 82),(R (R Z2616 u55 55) u59 59),Z3941,(R u82 Z1009 82)⟩,⟨(R u96 Z1433 96),(R (R Z2933 u59 59) u61 61),(R Z4038 u91 91),(R u96 Z1433 96)⟩,⟨Z1880,Z3341,Z4162,Z1880⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1955 u104 104),Z3517,(R u65 Z28 65)⟩,⟨Z690,(R (R Z2325 u111 111) u125 125),Z3833,Z690⟩,⟨(R u82 Z1119 82),(R Z2696 u114 114),(R (R Z3965 u79 79) u93 93),(R u82 Z1119 82)⟩,⟨(R Z1551 u93 93),Z2998,(R Z4064 u93 93),(R Z1551 u93 93)⟩⟩,⟨⟨(R u65 Z227 65),Z2080,Z3593,(R u65 Z227 65)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2367 112),Z3875,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1271,Z2755,(R Z3986 u93 93),Z1271⟩,⟨(R u98 Z1739 98),Z3190,Z4113,(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u108 (R u98 Z2157 98) 108),Z3689,(R u65 Z449 65)⟩,⟨Z926,Z2511,Z3926,Z926⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2805 u114 114),(R Z4022 u87 87),(R (R Z1363 u31 31) u59 59)⟩,⟨(R Z1793 u97 97),(R u63 Z3266 63),Z4145,(R Z1793 u97 97)⟩⟩,⟨⟨Z618,(R u112 (R u108 Z2256 108) 112),Z3765,Z618⟩,⟨Z1027,(R (R Z2641 u119 119) u123 123),(R Z3945 u93 93),Z1027⟩,⟨Z1455,Z2946,(R Z4044 u91 91),Z1455⟩,⟨Z1887,Z3434,Z4166,Z1887⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1984 u7 7) u55 55),Z3540,(R u4 (R u1 Z92 1) 4)⟩,⟨Z700,Z2335,Z3849,Z700⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2710,(R Z3971 u79 79),(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z3010,Z4093,(R u96 (R u95 Z1638 95) 96)⟩⟩,⟨⟨(R u65 Z237 65),Z2100,Z3602,(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2371 112),Z3882,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1288,Z2781,Z3998,Z1288⟩,⟨Z1764,(R Z3200 u61 61),Z4119,Z1764⟩⟩,⟨⟨Z471,Z2183,Z3718,Z471⟩,⟨Z953,(R (R Z2539 u97 97) u114 114),Z3932,Z953⟩,⟨Z1394,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4028 u87 87),Z1394⟩,⟨(R u98 Z1828 98),Z3318,Z4154,(R u98 Z1828 98)⟩⟩,⟨⟨Z622,(R u112 (R u108 Z2266 108) 112),Z3787,Z622⟩,⟨Z1043,Z2647,Z3951,Z1043⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),(R Z4048 u91 91),(R (R Z1473 u31 31) u61 61)⟩,⟨Z1894,Z3458,Z1894,Z1894⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u40 (R u8 Z2021 8) 40),Z3572,(R u65 Z128 65)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u112 Z2356 112),Z3860,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R (R Z1231 u72 72) u87 87),(R (R Z2726 u55 55) u61 61),(R Z3977 u79 79),(R (R Z1231 u72 72) u87 87)⟩,⟨(R (R u96 Z1658 96) u128 128),Z3071,Z4103,(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z2112 u97 97),Z3635,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u63 Z2398 63),Z3886,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1316 82),Z2788,Z4010,(R u82 Z1316 82)⟩,⟨Z1777,Z3223,Z4123,Z1777⟩⟩,⟨⟨Z519,(R Z2196 u59 59),Z3724,Z519⟩,⟨(R u18 Z985 18),Z2594,Z3937,(R u18 Z985 18)⟩,⟨Z1403,(R (R Z2911 u104 104) u128 128),(R Z4032 u87 87),Z1403⟩,⟨Z1866,Z3333,Z4158,Z1866⟩⟩,⟨⟨Z630,Z2276,Z3805,Z630⟩,⟨(R u18 Z1081 18),Z2678,Z3957,(R u18 Z1081 18)⟩,⟨Z1508,Z2968,(R Z4054 u93 93),Z1508⟩,⟨(R Z1903 u97 97),Z3465,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1937 98),Z3495,(R u65 Z24 65)⟩,⟨(R (R Z665 u79 79) u93 93),Z2320,Z3828,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1109 82),Z2690,(R Z3962 u79 79),(R u82 Z1109 82)⟩,⟨(R u96 Z1539 96),Z2994,(R Z4061 u93 93),(R u96 Z1539 96)⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),Z2070,Z3582,(R (R Z218 u6 6) u7 7)⟩,⟨(R (R Z750 u7 7) u31 31),Z2362,Z3868,(R (R Z750 u7 7) u31 31)⟩,⟨Z1247,(R (R Z2750 u119 119) u125 125),(R Z3982 u87 87),Z1247⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u108 Z3111 108),Z4110,(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2148 98),Z3668,(R u65 Z440 65)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R Z3922 u87 87),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1343,Z2799,(R (R Z4017 u87 87) u91 91),Z1343⟩,⟨Z1790,(R u63 Z3235 63),Z4131,Z1790⟩⟩,⟨⟨(R (R Z561 u79 79) u91 91),(R u108 Z2253 108),Z3741,(R (R Z561 u79 79) u91 91)⟩,⟨(R u82 Z1011 82),(R (R Z2619 u55 55) u59 59),Z3942,(R u82 Z1011 82)⟩,⟨(R u96 Z1438 96),(R (R Z2934 u59 59) u61 61),(R Z4039 u91 91),(R u96 Z1438 96)⟩,⟨Z1881,Z3363,Z4163,Z1881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1958,Z3536,(R u65 Z29 65)⟩,⟨(R (R Z692 u6 6) u16 16),(R (R Z2326 u111 111) u125 125),Z3835,(R (R Z692 u6 6) u16 16)⟩,⟨(R u82 Z1120 82),(R Z2697 u114 114),(R Z3967 u79 79),(R u82 Z1120 82)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z3001,Z4079,(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨(R u65 Z231 65),Z2091,Z3594,(R u65 Z231 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2368 112),Z3876,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1282 u91 91) u93 93),Z2762,Z3994,(R (R Z1282 u91 91) u93 93)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3193,Z4114,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2160 98),Z3690,(R u65 Z450 65)⟩,⟨Z934,Z2525,Z3928,Z934⟩,⟨(R (R Z1364 u31 31) u59 59),Z2859,(R Z4023 u87 87),(R (R Z1364 u31 31) u59 59)⟩,⟨(R Z1794 u97 97),(R u63 Z3269 63),Z4147,(R Z1794 u97 97)⟩⟩,⟨⟨Z619,(R u108 Z2258 108),Z3773,Z619⟩,⟨Z1037,(R (R Z2642 u119 119) u123 123),Z3947,Z1037⟩,⟨(R (R Z1469 u31 31) u61 61),Z2947,(R Z4045 u91 91),(R (R Z1469 u31 31) u61 61)⟩,⟨Z1888,Z3437,Z4167,Z1888⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3542,(R u1 Z104 1)⟩,⟨Z719,Z2336,Z3854,Z719⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2721 u55 55) u61 61),(R Z3973 u79 79),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z3013 u114 114),Z4095,(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨(R u65 Z238 65),Z2102,Z3620,(R u65 Z238 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2380,Z3883,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1290 18),Z2782,Z4006,(R u18 Z1290 18)⟩,⟨Z1765,(R Z3201 u61 61),Z4120,Z1765⟩⟩,⟨⟨Z472,(R (R Z2191 u44 44) u59 59),Z3719,Z472⟩,⟨(R (R Z964 u87 87) u91 91),(R u34 (R u18 Z2551 18) 34),Z3934,(R (R Z964 u87 87) u91 91)⟩,⟨Z1397,(R (R Z2907 u119 119) u128 128),(R Z4029 u87 87),Z1397⟩,⟨(R u108 (R u98 Z1839 98) 108),Z3325,Z4155,(R u108 (R u98 Z1839 98) 108)⟩⟩,⟨⟨Z624,(R u112 (R u108 Z2267 108) 112),Z3789,Z624⟩,⟨Z1044,Z2652,Z3953,Z1044⟩,⟨Z1500,(R (R Z2964 u123 123) u125 125),(R Z4049 u91 91),Z1500⟩,⟨Z1898,Z3462,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u40 (R Z2032 u36 36) 40) u48 48),Z3574,(R u65 Z130 65)⟩,⟨(R (R Z746 u7 7) u16 16),(R u112 Z2357 112),Z3861,(R (R Z746 u7 7) u16 16)⟩,⟨Z1235,Z2732,(R Z3978 u79 79),Z1235⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3092 u44 44) u59 59),Z4104,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z2114 u97 97),Z3639,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 Z2399 63),Z3891,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1319 82),Z2789,Z4011,(R u82 Z1319 82)⟩,⟨Z1778,(R (R Z3224 u125 125) u128 128),Z4127,Z1778⟩⟩,⟨⟨Z522,(R u108 Z2198 108),Z3733,Z522⟩,⟨(R u82 Z997 82),Z2598,Z3938,(R u82 Z997 82)⟩,⟨Z1404,Z2912,(R Z4033 u87 87),Z1404⟩,⟨Z1867,Z3335,Z4159,Z1867⟩⟩,⟨⟨Z632,Z2283,Z3806,Z632⟩,⟨(R u18 Z1094 18),Z2679,Z3958,(R u18 Z1094 18)⟩,⟨Z1509,Z2969,(R Z4055 u93 93),Z1509⟩,⟨Z1905,Z3467,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1948 98),Z3496,(R u65 Z25 65)⟩,⟨Z671,(R (R Z2323 u111 111) u125 125),Z3829,Z671⟩,⟨(R u82 Z1113 82),Z2691,(R (R Z3963 u79 79) u87 87),(R u82 Z1113 82)⟩,⟨(R u96 Z1541 96),Z2995,(R Z4062 u93 93),(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z221 65),Z2076,Z3589,(R u65 Z221 65)⟩,⟨(R u112 Z816 112),Z2363,Z3873,(R u112 Z816 112)⟩,⟨Z1248,(R (R Z2752 u119 119) u125 125),(R Z3983 u91 91),Z1248⟩,⟨(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),Z4111,(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z2151 98),Z3684,(R u65 Z441 65)⟩,⟨Z917,Z2488,(R Z3923 u91 91),Z917⟩,⟨Z1349,(R Z2802 u114 114),(R (R Z4018 u87 87) u93 93),Z1349⟩,⟨Z1791,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4132,Z1791⟩⟩,⟨⟨(R (R Z563 u79 79) u91 91),(R u112 (R u108 Z2254 108) 112),Z3756,(R (R Z563 u79 79) u91 91)⟩,⟨Z1023,(R (R Z2620 u55 55) u59 59),(R Z3943 u87 87),Z1023⟩,⟨Z1452,(R (R Z2935 u59 59) u61 61),(R Z4040 u91 91),Z1452⟩,⟨Z1882,Z3403,Z4164,Z1882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u40 Z1959 40),Z3538,(R u65 Z31 65)⟩,⟨(R (R Z693 u6 6) u16 16),(R (R Z2328 u111 111) u125 125),Z3837,(R (R Z693 u6 6) u16 16)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2699 u114 114),(R Z3969 u79 79),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z3003,Z4081,(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨(R u65 Z232 65),Z2093,Z3595,(R u65 Z232 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2369 112),Z3880,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1283 u91 91) u93 93),Z2767,Z3995,(R (R Z1283 u91 91) u93 93)⟩,⟨Z1746,(R Z3198 u61 61),Z4116,Z1746⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2163 98),Z3694,(R u65 Z452 65)⟩,⟨Z935,(R (R Z2537 u97 97) u114 114),Z3929,Z935⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2881 u24 24) u55 55),(R Z4024 u87 87),(R (R Z1366 u31 31) u59 59)⟩,⟨(R Z1796 u97 97),(R (R Z3290 u32 32) u48 48),Z4151,(R Z1796 u97 97)⟩⟩,⟨⟨Z620,(R u112 (R u108 Z2261 108) 112),Z3774,Z620⟩,⟨Z1038,(R (R Z2645 u119 119) u123 123),Z3949,Z1038⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2959 u123 123) u125 125),(R Z4046 u91 91),(R (R Z1470 u31 31) u61 61)⟩,⟨Z1892,Z3452,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3543,(R u65 Z126 65)⟩,⟨Z720,Z2339,Z3858,Z720⟩,⟨(R u96 Z1223 96),(R (R Z2722 u55 55) u61 61),(R Z3975 u79 79),(R u96 Z1223 96)⟩,⟨(R u96 Z1643 96),(R Z3015 u114 114),Z4097,(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z239 65),Z2106,Z3632,(R u65 Z239 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u63 Z2394 63),Z3884,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1299 18),Z2783,Z4008,(R u18 Z1299 18)⟩,⟨(R Z1768 u36 36),(R Z3202 u61 61),Z4121,(R Z1768 u36 36)⟩⟩,⟨⟨Z512,(R (R Z2193 u44 44) u59 59),Z3721,Z512⟩,⟨(R (R Z965 u87 87) u91 91),(R u34 (R u18 Z2557 18) 34),Z3935,(R (R Z965 u87 87) u91 91)⟩,⟨Z1398,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4030 u87 87),Z1398⟩,⟨Z1852,Z3328,Z4156,Z1852⟩⟩,⟨⟨Z626,(R u112 (R u108 Z2268 108) 112),Z3801,Z626⟩,⟨Z1059,Z2656,Z3955,Z1059⟩,⟨Z1506,Z2965,(R Z4051 u93 93),Z1506⟩,⟨(R Z1900 u97 97),Z3463,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z2064,Z3575,(R Z139 u68 68)⟩,⟨(R (R Z747 u16 16) u31 31),(R u112 Z2358 112),Z3862,(R (R Z747 u16 16) u31 31)⟩,⟨Z1236,Z2736,(R Z3979 u79 79),Z1236⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3093 u59 59),Z4106,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R u34 Z2122 34),Z3641,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u82 Z906 82),(R u63 Z2401 63),Z3918,(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z2793,Z4014,(R u82 Z1323 82)⟩,⟨Z1780,(R (R Z3225 u125 125) u128 128),Z4128,Z1780⟩⟩,⟨⟨Z524,(R u108 Z2200 108),Z3735,Z524⟩,⟨(R u82 Z998 82),Z2604,Z3939,(R u82 Z998 82)⟩,⟨Z1414,Z2922,(R (R Z4034 u91 91) u93 93),Z1414⟩,⟨Z1868,Z3337,Z4160,Z1868⟩⟩,⟨⟨Z634,(R Z2297 u61 61),Z3809,Z634⟩,⟨(R u82 Z1103 82),Z2680,Z3959,(R u82 Z1103 82)⟩,⟨Z1510,Z2977,(R Z4057 u93 93),Z1510⟩,⟨(R u40 (R u34 Z1906 34) 40),Z3488,(R u40 (R u34 Z1906 34) 40),(R u40 (R u34 Z1906 34) 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1950 98),Z3506,(R u65 Z26 65)⟩,⟨Z678,(R Z2324 u111 111),Z3830,Z678⟩,⟨(R u82 Z1115 82),Z2692,(R (R Z3964 u79 79) u91 91),(R u82 Z1115 82)⟩,⟨(R u96 Z1542 96),Z2997,(R Z4063 u93 93),(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z226 65),Z2077,Z3591,(R u65 Z226 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2364,Z3874,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1251,Z2753,(R Z3984 u91 91),Z1251⟩,⟨(R u98 Z1736 98),Z3177,Z4112,(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u108 (R u98 Z2154 98) 108),Z3686,(R u65 Z446 65)⟩,⟨Z922,Z2499,(R Z3924 u93 93),Z922⟩,⟨Z1355,(R Z2804 u114 114),(R Z4020 u87 87),Z1355⟩,⟨Z1792,(R u63 Z3265 63),Z4143,Z1792⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R u112 (R u108 Z2255 108) 112),Z3763,(R (R Z588 u16 16) u44 44)⟩,⟨Z1025,Z2623,(R Z3944 u91 91),Z1025⟩,⟨Z1453,(R (R Z2938 u59 59) u61 61),(R Z4042 u91 91),Z1453⟩,⟨Z1886,Z3410,Z4165,Z1886⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1969,Z3539,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z695 u6 6) u16 16),Z2329,Z3841,(R (R Z695 u6 6) u16 16)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2700,(R Z3970 u79 79),(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z3004,Z4091,(R u96 (R u95 Z1637 95) 96)⟩⟩,⟨⟨(R u65 Z233 65),Z2096,Z3596,(R u65 Z233 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2370 112),Z3881,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1287 u91 91) u93 93),Z2768,Z3996,(R (R Z1287 u91 91) u93 93)⟩,⟨Z1763,(R Z3199 u61 61),Z4118,Z1763⟩⟩,⟨⟨Z460,Z2170,Z3716,Z460⟩,⟨Z938,(R (R Z2538 u97 97) u114 114),Z3930,Z938⟩,⟨(R (R Z1367 u31 31) u59 59),Z2898,(R Z4026 u87 87),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u108 (R u98 Z1827 98) 108),Z3317,Z4153,(R u108 (R u98 Z1827 98) 108)⟩⟩,⟨⟨Z621,(R u112 (R u108 Z2262 108) 112),Z3784,Z621⟩,⟨Z1039,(R (R Z2646 u119 119) u123 123),Z3950,Z1039⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),(R Z4047 u91 91),(R (R Z1471 u31 31) u61 61)⟩,⟨Z1893,Z3456,Z1893,Z1893⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3564,(R u65 Z127 65)⟩,⟨Z722,Z2348,Z3859,Z722⟩,⟨(R u96 Z1226 96),(R (R Z2724 u55 55) u61 61),(R Z3976 u79 79),(R u96 Z1226 96)⟩,⟨(R u96 Z1646 96),(R Z3017 u114 114),Z4101,(R u96 Z1646 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z2109,Z3633,(R (R Z296 u66 66) u72 72)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z2396 63),Z3885,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1311,Z2787,Z4009,Z1311⟩,⟨(R Z1770 u36 36),Z3221,Z4122,(R Z1770 u36 36)⟩⟩,⟨⟨Z518,(R (R Z2195 u44 44) u59 59),Z3722,Z518⟩,⟨(R u18 Z972 18),(R u34 (R u18 Z2561 18) 34),Z3936,(R u18 Z972 18)⟩,⟨Z1402,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4031 u87 87),Z1402⟩,⟨Z1854,Z3331,Z4157,Z1854⟩⟩,⟨⟨Z628,(R u108 Z2273 108),Z3803,Z628⟩,⟨(R (R Z1070 u87 87) u93 93),Z2665,Z3956,(R (R Z1070 u87 87) u93 93)⟩,⟨Z1507,Z2966,(R Z4053 u93 93),Z1507⟩,⟨(R Z1901 u97 97),Z3464,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z2065,Z3578,(R u8 (R u4 Z146 4) 8)⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u112 Z2359 112),Z3864,(R (R (R Z748 u7 7) u16 16) u31 31)⟩,⟨Z1239,(R (R Z2747 u119 119) u125 125),(R Z3980 u79 79),Z1239⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3094 u44 44) u59 59),Z4108,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z406,(R u34 Z2125 34),Z3644,Z406⟩,⟨(R u82 Z907 82),(R u63 Z2402 63),(R Z3919 u79 79),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z2794,Z4015,(R u82 Z1332 82)⟩,⟨Z1782,(R (R Z3226 u125 125) u128 128),Z4129,Z1782⟩⟩,⟨⟨Z529,(R (R Z2222 u111 111) u123 123),Z3737,Z529⟩,⟨(R u82 Z1000 82),(R (R Z2615 u55 55) u59 59),(R Z3940 u79 79),(R u82 Z1000 82)⟩,⟨(R Z1415 u32 32),Z2932,(R Z4036 u91 91),(R Z1415 u32 32)⟩,⟨Z1874,Z3339,Z4161,Z1874⟩⟩,⟨⟨Z651,(R Z2299 u61 61),Z3823,Z651⟩,⟨(R u82 Z1107 82),Z2682,Z3960,(R u82 Z1107 82)⟩,⟨(R Z1522 u32 32),Z2991,(R Z4059 u93 93),(R Z1522 u32 32)⟩,⟨(R u40 (R u34 Z1916 34) 40),Z3489,(R u40 (R u34 Z1916 34) 40),(R u40 (R u34 Z1916 34) 40)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
