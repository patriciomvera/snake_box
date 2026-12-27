import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568861 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1450033) (lf 118761685827734) (lf 3211569)) (node (lf 9346855575561) (lf 1396146674501730326) (lf 123709890978005) (lf 3285391)) (node (lf 50029859659787) (lf 1581239) (lf 68726792478765) (lf 10603487262)) (node (lf 1026919682631073954) (lf 6241787981) (lf 1693419987324829752) (lf 131953610063926))) (node (node (lf 4765048839) (lf 132503030849681) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 14161207443) (lf 66524816023605) (lf 8265136760400524181660) (lf 3187075)) (node (lf 10478164998020038606860) (lf 175926222979120) (lf 7584161873) (lf 138549069316126)) (node (lf 3288670217) (lf 1728595) (lf 139104597410012) (lf 12885450816))) (node (node (lf 2885787659) (lf 133602945179827) (lf 136903761928345) (lf 3342667)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 958565) (lf 9664544784)) (node (lf 15100797085) (lf 1876181) (lf 134706483585203) (lf 1876131)) (node (lf 58827831861259) (lf 133605092909203) (lf 3547567) (lf 16643981379))) (node (node (lf 1171471) (lf 7852236853) (lf 120960977551514) (lf 3539291)) (node (lf 118209782145159) (lf 68723570860061) (lf 16712081641) (lf 133051108442136)) (node (lf 319523) (lf 5436416009) (lf 139104933028083) (lf 11677769774)) (node (lf 15906218125) (lf 16443416787) (lf 3440927) (lf 133055537627226)))) (node (node (node (node (lf 1204363) (lf 16912449642) (lf 1204363) (lf 1204363)) (lf 62126769446959) (lf 48934106603545) (lf 3309875)) (node (lf 11879456909) (lf 12282388647) (lf 139103053766869) (lf 3506547)) (node (lf 102814874558611) (lf 1532079) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 10846892702916925472774) (lf 15906480331) (lf 136905573990584) (lf 105565599039546))) (node (node (lf 11208351879) (lf 132503030800529) (lf 123709622509769) (lf 3506497)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 53332555800657) (lf 3416479)) (node (lf 157232243359766) (lf 1581233) (lf 16175169768) (lf 12215148598)) (node (lf 11879653543) (lf 50033618214931) (lf 1139544861982818492) (lf 12885729344))) (node (node (lf 2885902347) (lf 133603213598867) (lf 9150593986187708924056) (lf 3293523)) (node (lf 30238650327059) (lf 12685107379) (lf 2007269) (lf 86871619387416)) (node (lf 15101075615) (lf 14430052551) (lf 1099011914909499570) (lf 16107462768)) (node (lf 3288703019) (lf 1089990970819895442) (lf 3178773) (lf 14362124374))) (node (node (lf 25840603750411) (lf 16443154611) (lf 53332555817037) (lf 3408225)) (node (lf 10330573028832560988168) (lf 68723839311901) (lf 16712016041) (lf 10940022812)) (node (lf 1368227) (lf 15638143177) (lf 139104664576181) (lf 133052584837166)) (node (lf 3288719399) (lf 16443482325) (lf 3195173) (lf 15033253984)))) (node (node (node (node (lf 1105927) (lf 136355683172466) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 66526426882121) (lf 3506487)) (node (lf 1812127763) (lf 35737953558581) (lf 139103053766813) (lf 3342709)) (node (lf 120407194820755) (lf 1433759) (lf 1080994217999302828) (lf 119857371365406)) (node (lf 11745419399) (lf 13624729743) (lf 1711436585663037532) (lf 123157785346106))) (node (node (lf 13356032135) (lf 1466419) (lf 119311441666201) (lf 3195205)) (node (lf 10182981059645553156114) (lf 136901614280857) (lf 15101305049) (lf 3383707)) (node (lf 1302683) (lf 811075) (lf 16175136944) (lf 12886237248)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 3227907) (lf 133053792796736))) (node (node (lf 10403045515) (lf 8929061901273685835922) (lf 1558296054712647706) (lf 3424599)) (node (lf 47832447049751) (lf 1548349) (lf 15571108038) (lf 105563317338136)) (node (lf 12953297041) (lf 14430036103) (lf 66528306159701) (lf 16912769148)) (node (lf 4094042157) (lf 7852433491) (lf 3490073) (lf 133055269191766))) (node (node (lf 11745239183) (lf 16443220149) (lf 68725718605853) (lf 3539297)) (node (lf 32437673631771) (lf 139100906021021) (lf 9150666052578913616040) (lf 105563585773596)) (node (lf 434221) (lf 12175328511995280900106) (lf 9298276040563618513076) (lf 105565330604086)) (node (lf 3154436111) (lf 12617969311018801217558) (lf 3326245) (lf 868453)))) (node (node (node (lf 2617368583) (lf 132503030849709) (lf 53332287332377) (lf 3391803)) (node (lf 12013707411) (lf 66524816023607) (lf 123709890863261) (lf 3424633)) (node (lf 1286173) (lf 1441187618913452080) (lf 876591) (lf 10604068894)) (node (lf 3288670247) (lf 53331750395921) (lf 139104664527069) (lf 131953878499386))) (node (node (lf 756688309946753158) (lf 63225878470707) (lf 136903762026649) (lf 3342661)) (node (lf 99516339626131) (lf 9150449853405433594008) (lf 133056209641634) (lf 105562780467216)) (node (lf 10671579279) (lf 11953940565911115726914) (lf 1666395641519685682) (lf 14630469667)) (node (lf 32438747504683) (lf 133605361361107) (lf 3326211) (lf 14630469699))) (node (node (lf 13624500363) (lf 7852171315) (lf 120410684874907) (lf 3359067)) (node (lf 118207768879239) (lf 68723839311931) (lf 15168225446) (lf 123155503644696)) (node (lf 15101075609) (lf 5436416071) (lf 68727597867061) (lf 11677491246)) (node (lf 15906218155) (lf 6241820693) (lf 3490077) (lf 14630559834))) (node (node (lf 11745222791) (lf 30239992635415) (lf 53332555702301) (lf 3211625)) (node (lf 50031738724379) (lf 139100905971869) (lf 7181459499) (lf 10469851164)) (node (lf 1876137) (lf 119860459298954) (lf 2039929) (lf 123157516910646)) (node (lf 11745452199) (lf 119311441748167) (lf 3424553) (lf 16241279077))))) (node (node (node (node (node (lf 1138823) (lf 16107044970) (lf 1138823) (lf 1138823)) (lf 35737416622125) (lf 118211594469526) (lf 3244337)) (node (lf 44533509398543) (lf 1396146124410372118) (lf 123709890977997) (lf 3359091)) (node (lf 50031738740763) (lf 1581231) (lf 68727060930637) (lf 10940039198)) (node (lf 1368103) (lf 7315529805) (lf 13872496542763149099064) (lf 133053121708086))) (node (node (lf 9597689991) (lf 132504104607917) (lf 123709622509781) (lf 3375425)) (node (lf 12013756563) (lf 66524816023593) (lf 9298154428528259072156) (lf 3219847)) (node (lf 12684861595) (lf 1581245) (lf 7584161841) (lf 11677319203)) (node (lf 7046832169) (lf 63227757764691) (lf 139104597409980) (lf 117660629778496))) (node (node (lf 1812062219) (lf 133602810945683) (lf 9150593986187843240136) (lf 3211601)) (node (lf 30238650343447) (lf 1414163272303001626) (lf 1876195) (lf 131951059927056)) (node (lf 12953313433) (lf 125358554317000) (lf 134156727894226) (lf 868387)) (node (lf 90068884478223274941366282) (lf 133605361344659) (lf 3383707) (lf 16912449603))) (node (node (lf 17043571204107) (lf 12416622771) (lf 120410617757850) (lf 3244381)) (node (lf 7895918115861830975622) (lf 68723839311925) (lf 16175145161) (lf 136349643374616)) (node (lf 352291) (lf 7047028745) (lf 136905641320661) (lf 15369355310)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 3490079) (lf 136354072559706)))) (node (node (node (node (lf 1335435) (lf 133057014022256) (lf 1335435) (lf 1335435)) (lf 62125695688721) (lf 53332287348809) (lf 3359031)) (node (lf 1204243) (lf 12282290327) (lf 121510733455517) (lf 3539315)) (node (lf 120407060603027) (lf 1532063) (lf 139104396091597) (lf 105563719991326)) (node (lf 11745435815) (lf 13758980237) (lf 136904768684216) (lf 12482797626))) (node (node (lf 13355835527) (lf 132504104607889) (lf 136904298930391) (lf 3522881)) (node (lf 15944596496403) (lf 136901614297257) (lf 193520556802136) (lf 3441021)) (node (lf 157232243359758) (lf 581699) (lf 132506990739632) (lf 12482723875)) (node (lf 12416524455) (lf 63227757748243) (lf 3162371) (lf 15369502784))) (node (node (lf 5033385995) (lf 6863008549520194945170) (lf 1794139) (lf 3342675)) (node (lf 47830836371475) (lf 12685107355) (lf 15638225095) (lf 95667712540696)) (node (lf 10537345169) (lf 1646791) (lf 133605831098546) (lf 16241279011)) (node (lf 4094009387) (lf 1744981) (lf 3277077) (lf 15369683030))) (node (node (lf 9961448974183116652550) (lf 12685090997) (lf 68725987057755) (lf 3440993)) (node (lf 12416393353) (lf 139101174472891) (lf 136905372803273) (lf 95667980976156)) (node (lf 1400995) (lf 15638012041) (lf 139104933028053) (lf 136351119769646)) (node (lf 3288719375) (lf 9003002018649834406036) (lf 3227941) (lf 131956428636256)))) (node (node (node (node (lf 1006706695) (lf 138554706460786) (lf 1006706695) (lf 1006706695)) (lf 62126769446953) (lf 48934106505241) (lf 3522871)) (node (lf 5570224147) (lf 66524279136309) (lf 139103322218709) (lf 3252619)) (node (lf 120407194820747) (lf 864793395251757214) (lf 1135037413527748780) (lf 123155906297886)) (node (lf 12282290311) (lf 1654982) (lf 1711436585663037500) (lf 12483076154))) (node (node (lf 7305658333200028598407) (lf 32439284441139) (lf 136903762043033) (lf 3227973)) (node (lf 86321931657363) (lf 136902151184537) (lf 15101296856) (lf 86871082516496)) (node (lf 10671546511) (lf 598083) (lf 1990771) (lf 548899)) (node (lf 15637881001) (lf 120410953392339) (lf 3260675) (lf 136352327729216))) (node (node (lf 11476787339) (lf 1482805) (lf 1558296054712582170) (lf 3490135)) (node (lf 47832446984199) (lf 35738222026805) (lf 15571108006) (lf 10201096216)) (node (lf 15100780689) (lf 1630343) (lf 66528306159669) (lf 100067235512366)) (node (lf 3288702989) (lf 7852466261) (lf 3522841) (lf 136353804124246))) (node (node (lf 10671480971) (lf 9002857885867424759956) (lf 68725987057749) (lf 3162467)) (node (lf 50029859676187) (lf 139101174472885) (lf 7315742795) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 14698520779) (lf 9150688575524852891828) (lf 12214362166)) (node (lf 11879702695) (lf 1540279456911474710) (lf 3162407) (lf 1876074)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 66526963769417) (lf 3440955)) (node (lf 14161191059) (lf 66524279136297) (lf 139103322218653) (lf 3449251)) (node (lf 51129237069845) (lf 1441187618913452080) (lf 1974385) (lf 131951999451166)) (node (lf 3825541159) (lf 53331750363153) (lf 139104664527037) (lf 133053390143546))) (node (node (lf 900812294115631238) (lf 63225610002451) (lf 136904298930377) (lf 3162439)) (node (lf 99516339658901) (lf 9150449853405433495704) (lf 827491) (lf 9664225296)) (node (lf 10671546511) (lf 1679561) (lf 1666395090623021106) (lf 14631067738)) (node (lf 58827831877675) (lf 120410819158163) (lf 3350935) (lf 868419))) (node (node (lf 1155085) (lf 3825639445) (lf 120960977617098) (lf 3391835)) (node (lf 118209782161559) (lf 68723570860085) (lf 1908841) (lf 15369175064)) (node (lf 864778000343957648) (lf 7047028807) (lf 112434528969722038816768052) (lf 117659421818926)) (node (lf 12685025453) (lf 7852433429) (lf 3522845) (lf 15369715802))) (node (node (lf 11745353871) (lf 11437233557518980268054) (lf 68725987057693) (lf 3309929)) (node (lf 32437673615379) (lf 139100905906333) (lf 7181262891) (lf 131951865233436)) (node (lf 1482925) (lf 5436448843) (lf 1693419988130267224) (lf 12214640694)) (node (lf 11745452175) (lf 118761685926086) (lf 3244331) (lf 16242221170))))) (node (node (node (node (node (lf 1204359) (lf 16241279082) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 1777753) (lf 3162419)) (node (lf 9731956873) (lf 12416639155) (lf 139103322218715) (lf 3391859)) (node (lf 85232590957988797898440714) (lf 1581215) (lf 68727060930605) (lf 95668115193886)) (node (lf 30239724216359) (lf 5436448781) (lf 136905574121688) (lf 136351656640566))) (node (node (lf 11208302727) (lf 132503030833297) (lf 136903762043093) (lf 3408193)) (node (lf 14161240211) (lf 66524816023577) (lf 9298167940976408625308) (lf 3375485)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 7583965233) (lf 11678277678)) (node (lf 7046897705) (lf 63228026200147) (lf 139104597278908) (lf 119859653066816))) (node (node (lf 2885804043) (lf 133603213631667) (lf 8265118743802991411352) (lf 3162451)) (node (lf 47830836387863) (lf 1414163272302936090) (lf 1908965) (lf 133050571571216)) (node (lf 15100797081) (lf 1630279) (lf 134156727894194) (lf 1335402)) (node (lf 837764100167843978) (lf 981902380739747986) (lf 3211535) (lf 119861129461846))) (node (node (lf 17043571204103) (lf 12685058227) (lf 1810525) (lf 3318163)) (node (lf 1253401) (lf 35738221912093) (lf 16175145129) (lf 138548666662936)) (node (lf 417827) (lf 14564270279) (lf 136905641320629) (lf 11677810734)) (node (lf 1433647) (lf 16443449557) (lf 3522847) (lf 138553095848026)))) (node (node (node (node (lf 1335443) (lf 136355548954736) (lf 1335443) (lf 1335443)) (lf 35737416605713) (lf 66526963769431) (lf 3408183)) (node (lf 1812111379) (lf 828762948696850582) (lf 139103053766861) (lf 3277173)) (node (lf 120407060603019) (lf 1499311) (lf 139104396091565) (lf 10603749406)) (node (lf 12282306727) (lf 15906611405) (lf 2072701) (lf 117660227125306))) (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 123709622509721) (lf 3547567)) (node (lf 46731190542357) (lf 136901614297241) (lf 193520556802128) (lf 3506557)) (node (lf 157232243326990) (lf 614467) (lf 132506990739632) (lf 12483584058)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3187075) (lf 12885770304))) (node (node (lf 5033517067) (lf 8929061901273753084066) (lf 51133398278171) (lf 3359063)) (node (lf 30238650327047) (lf 12550824091) (lf 15638225063) (lf 100065759117336)) (node (lf 12953297049) (lf 14430052551) (lf 2007157) (lf 16643981347)) (node (lf 3020251149) (lf 5973385299) (lf 3375385) (lf 14362165334))) (node (node (lf 9731956875) (lf 16443187381) (lf 53332555816989) (lf 3490145)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 136905372803241) (lf 100066027552796)) (node (lf 1466531) (lf 1044953874296258696) (lf 139104933028021) (lf 138550143057966)) (node (lf 3154468903) (lf 1761367) (lf 3260709) (lf 136354475212896)))) (node (node (node (node (lf 2617319431) (lf 138555109113976) (lf 2617319431) (lf 2617319431)) (lf 62126769446929) (lf 66526426882073) (lf 3211577)) (node (lf 3422773267) (lf 35737953558569) (lf 123709890928797) (lf 3375481)) (node (lf 120409073868947) (lf 1581121) (lf 925803) (lf 10604027934)) (node (lf 6715398561535624495238) (lf 1654926) (lf 1711436585662906428) (lf 15369453626))) (node (node (lf 84122371432583) (lf 63225878454323) (lf 136904298930389) (lf 3260741)) (node (lf 99516071190675) (lf 136901614182553) (lf 1859683) (lf 95667175669776)) (node (lf 1302679) (lf 630857) (lf 64329148424243) (lf 14362001443)) (node (lf 15637749897) (lf 133605092925651) (lf 3285391) (lf 138551351017536))) (node (node (lf 13624270987) (lf 3825639475) (lf 1558295504352788506) (lf 3539287)) (node (lf 118207768879251) (lf 35738222026797) (lf 127558517047462) (lf 117657945423896)) (node (lf 15101075613) (lf 14430036103) (lf 68727329415253) (lf 102266258800686)) (node (lf 7315267629) (lf 5973385237) (lf 3244315) (lf 138552827412566))) (node (node (lf 11745222795) (lf 1499191) (lf 53332555767837) (lf 3342691)) (node (lf 50029725442067) (lf 139101174472877) (lf 7315742763) (lf 119857237147676)) (node (lf 1482915) (lf 13758980235) (lf 9298262528114529304756) (lf 117659958689846)) (node (lf 97318524477583) (lf 1540279456911376406) (lf 3211559) (lf 16107044965)))) (node (node (node (lf 2617434119) (lf 132503030849705) (lf 53332287234073) (lf 3506491)) (node (lf 10403111059) (lf 66524279136281) (lf 139103053717661) (lf 3506553)) (node (lf 51131384569877) (lf 175926223011896) (lf 7584194641) (lf 133051511095326)) (node (lf 7046766631) (lf 62128917192721) (lf 139104664395965) (lf 136351925076026))) (node (node (lf 1138699) (lf 92487031301390908245950482) (lf 123709622395033) (lf 3211591)) (node (lf 117108525703317) (lf 1531963) (lf 860261) (lf 117657408552976)) (node (lf 10671595673) (lf 1745097) (lf 134706483716307) (lf 15033172003)) (node (lf 32438747488267) (lf 133605361377491) (lf 3449251) (lf 16107044931))) (node (node (lf 42333143965709) (lf 7852204085) (lf 990912328639266970) (lf 3440987)) (node (lf 118208171532435) (lf 33539064438813) (lf 13282196226605860028488) (lf 10201415704)) (node (lf 1008911880251736208) (lf 5973352521) (lf 112434676543674628493180980) (lf 119858445107246)) (node (lf 15906250925) (lf 14564368595) (lf 3359007) (lf 14630600794))) (node (node (lf 6420178585566483398790) (lf 1396146674501828646) (lf 105181121517887267174711324) (lf 3244397)) (node (lf 50029859659795) (lf 7084401006900703232156) (lf 1941613) (lf 136349911810076)) (node (lf 1876141) (lf 6241755211) (lf 1693419988130267192) (lf 15369420854)) (node (lf 11745419407) (lf 972895731106496662) (lf 3309867) (lf 16643981413))))) (node (node (node (node (node (lf 1335431) (lf 16643981418) (lf 1335431) (lf 1335431)) (lf 35737416622097) (lf 53332287348821) (lf 3277107)) (node (lf 11879456911) (lf 12416639143) (lf 123709890977949) (lf 3424627)) (node (lf 120407194837147) (lf 1532087) (lf 68726792233005) (lf 100066161770526)) (node (lf 30239724199943) (lf 14832738507) (lf 136905574121656) (lf 138550679928886))) (node (node (lf 10134610055) (lf 132504104607913) (lf 119311441764505) (lf 3440961)) (node (lf 14161436819) (lf 94300641436780481642561560) (lf 1843297) (lf 3391869)) (node (lf 1302559) (lf 1581241) (lf 132507057856689) (lf 12214255651)) (node (lf 89464347826477860678582280) (lf 63228026216531) (lf 139104060407996) (lf 123158187999296))) (node (node (lf 5033287691) (lf 133602945163411) (lf 9150562459341049888920) (lf 3277139)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 1941733) (lf 136349106503696)) (node (lf 15100797073) (lf 1468213065706651654) (lf 134156727763122) (lf 16107044899)) (node (lf 1417261) (lf 1089988771796639890) (lf 3244303) (lf 123159664394326))) (node (node (lf 25840603766799) (lf 12148170901) (lf 53332555817045) (lf 3375457)) (node (lf 10330573028832560988180) (lf 68723839311917) (lf 16712016073) (lf 86871887822876)) (node (lf 811043) (lf 15638012103) (lf 139104664576213) (lf 131953073193006)) (node (lf 3288719403) (lf 14564368533) (lf 3178789) (lf 15369764960)))) (node (node (node (node (lf 89070240874630) (lf 138554572243056) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446957) (lf 53332287348761) (lf 3424567)) (node (lf 3422724115) (lf 1515577) (lf 121510733389981) (lf 3309941)) (node (lf 120409073885339) (lf 1499295) (lf 132507057627309) (lf 117658348077086)) (node (lf 12282355879) (lf 15906480269) (lf 68727329235005) (lf 119859250413626))) (node (node (lf 13355901063) (lf 8855301943827363070096) (lf 136903762043081) (lf 3178821)) (node (lf 10182981059645284720658) (lf 136902151184565) (lf 193520556769360) (lf 3539325)) (node (lf 1288046537603203086) (lf 680003) (lf 16175169712) (lf 12885426211)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 3195139) (lf 131954281152576))) (node (node (lf 13624254603) (lf 8929061900174174208146) (lf 1558296054712647754) (lf 3408215)) (node (lf 47830836371463) (lf 846779546229620890) (lf 15637995687) (lf 102264782405656)) (node (lf 15100780697) (lf 1761479) (lf 68727597867123) (lf 16644333688)) (node (lf 7315234859) (lf 6241820755) (lf 3424537) (lf 131955757547606))) (node (node (lf 9731956871) (lf 12685058197) (lf 51133398229021) (lf 3514795)) (node (lf 1269787) (lf 139100906021037) (lf 132506789159081) (lf 102265050841116)) (node (lf 1859747) (lf 1663051) (lf 139104664330421) (lf 102266795671606)) (node (lf 3154468879) (lf 1540279456911474758) (lf 3309861) (lf 138553498501216)))) (node (node (node (lf 1543626759) (lf 91882494582086001678942224) (lf 66526963769429) (lf 3359035)) (node (lf 5570256915) (lf 35737953558553) (lf 139103322218701) (lf 3408249)) (node (lf 6862900449933387776138) (lf 35738222010417) (lf 925743) (lf 15369224222)) (node (lf 1384489) (lf 1622158) (lf 1711436585126035516) (lf 12483117114))) (node (node (lf 110512261243017) (lf 32439284424723) (lf 123709622493337) (lf 3293509)) (node (lf 117108257235091) (lf 7084382990303170461848) (lf 13060772240729089523746) (lf 100065222246416)) (node (lf 1302671) (lf 696393) (lf 1666395641519816754) (lf 14362632278)) (node (lf 1400875) (lf 118211795902611) (lf 3293443) (lf 14362001475))) (node (node (lf 13624369291) (lf 4094074931) (lf 121510733439179) (lf 3293529)) (node (lf 100615582834823) (lf 35738222026781) (lf 15570878630) (lf 119856968712216)) (node (lf 15100747921) (lf 1646665) (lf 68727597867093) (lf 105564793733166)) (node (lf 7315365933) (lf 7852499029) (lf 3391773) (lf 123159932829786))) (node (node (lf 10671480967) (lf 31339772796951) (lf 68725987057741) (lf 3178857)) (node (lf 32437539397643) (lf 139101174472861) (lf 59930564976683) (lf 123155772080156)) (node (lf 1482921) (lf 14698504331) (lf 9298276040562678857908) (lf 119858981978166)) (node (lf 11879702671) (lf 1540278906820018198) (lf 3309863) (lf 16108003440)))) (node (node (node (lf 4764917767) (lf 132504104607919) (lf 66526963769369) (lf 3522875)) (node (lf 12013723795) (lf 35737953542169) (lf 139103053652125) (lf 3539321)) (node (lf 10478164998020038606868) (lf 175926223011888) (lf 7584194609) (lf 136350046027806)) (node (lf 3825606697) (lf 12396716465226405969936) (lf 139104127525053) (lf 138550948364346))) (node (node (lf 1006739467) (lf 92487031319405306755432466) (lf 136904298930329) (lf 3342663)) (node (lf 1237015) (lf 33539064487963) (lf 893029) (lf 123154966773776)) (node (lf 12953313437) (lf 1745101) (lf 134706483716275) (lf 15033720928)) (node (lf 58827831894059) (lf 120410953375891) (lf 3514795) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 4094074901) (lf 120960977617050) (lf 3490139)) (node (lf 118209782145171) (lf 68723570860077) (lf 13282160193960214593576) (lf 131951596797976)) (node (lf 1008911880251703440) (lf 7047094345) (lf 112434676557187076642734132) (lf 123156980039726)) (node (lf 15906349229) (lf 14832804051) (lf 3408159) (lf 131956025983066))) (node (node (lf 1187857) (lf 1396146674501828630) (lf 105181121531399715324264476) (lf 3309933)) (node (lf 32437673615371) (lf 1581243) (lf 68727060930667) (lf 138548935098396)) (node (lf 1876149) (lf 7315497035) (lf 1693419988130136120) (lf 12214681654)) (node (lf 792729753094504590) (lf 118761685926038) (lf 3326251) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82e10582150ead 0x82c35a82090d71 0x1ad635885dc8417 0x206609488178c46) (w 0xc7a40dc6b10c45 0x107c36f481d902e 0x4a240fc80d0fd6 0x1c41ca48218206)) (q (w 0x18ae2e0862a9047 0x16fc31448258642 0x1a62413c5e30642 0x20ae31388298d36) (w 0xd0a416c3210afa 0x1a6c335482f8862 0x12bc34cc6991063 0x1ad433348338afe))) (q (q (w 0x1a5241bc12d106b 0x1ac433348398d62 0x20f641a84ae9077 0x199c30bc6b10c2d) (w 0x18dc33285ee907f 0x210e19c884182e6 0x182a41ec83d0251 0x6b427848399072)) (q (w 0x211e1de845a908b 0xd0a424c027072d 0x17042f2484b86ea 0x2136081812b0bcb) (w 0x213e3ef846d0df5 0x1bea428c0d11041 0xd141cb485385ae 0x215e1ce84ae90ab)))) (q (q (q (w 0x3a42cc1030255 0x181242dc16d0492 0x8f42f386058d42 0xa6413e423d82e6) (w 0x217e16c831a90bb 0x188a430c0c30259 0xc7416088638c2e 0x1784096486585b2)) (q (w 0x1e9c24287b490cf 0x1a4c31948698f4a 0x151a435c3390cc6 0x205c096486d8ac2) (w 0x1aa4334486f863e 0x21ce25688718d4e 0x21d618283030e09 0x1a9243bc737001d))) (q (q (w 0x19bc33648798b86 0x12b443ec62910f7 0x16f62de860e90ff 0x21e42ee48818502) (w 0x21e641a84ac8bbb 0x220e35386a90c49 0x1ac432c4885863e 0x1872444c667110f)) (q (w 0x1aa430c488b8b7e 0x197a446c5df0c33 0x1cec007488b9116 0x223e44386a48e77) (w 0x3a3a8c751001d 0x1cfc00747318e62 0x1cb6396800e8e7f 0xd0a448c34f0725))))) (q (q (q (q (w 0x1182449c4970926 0x20ba44ac48d06e6 0xef41fd482f884e 0x226643e831e912f) (w 0x1d061a18741001d 0x15fa44dc6b10c15 0x226c311489d9056 0xb0a450c281113f)) (q (w 0x16fc30848a38462 0x229e2f18281114b 0x22a626384c90b41 0x1784455c69b0ca1) (w 0x1932457c3f5115b 0x22c634a864d8d62 0x3a459c5bd0bc1 0xa643e947298e52))) (q (q (w 0xd0a45ac7a30eea 0x10343c248b7891a 0x1a9a45cc7790eea 0x16fc2f148bb8d52) (w 0x1e9c14c87ec8b7f 0x1a8c2f445e38ef2 0x181a30ac1730c2a 0x16d62f6823f0b6a)) (q (w 0x1cde3e587370301 0x168a45ec62f0671 0x137a45fc4c70992 0x16ec2f848c18a2e) (w 0x96c42045bb82e6 0x15842c4425b8672 0x210628585288be3 0x196a461c5610a89)))) (q (q (q (w 0x231e32788c58d52 0x1612464c349072d 0x13843e748cb8ac2 0x233e285852e919b) (w 0x62c468c4e509ad 0x183c34d886691a7 0xe4c02a807c8c1f 0x22bc0964867872e)) (q (w 0x235e382875b11ab 0x1c6246cc37708b5 0x1bfa46dc71b0a2a 0x1db246ec2d905ae) (w 0x202246fc6eb05d2 0x4b2470c6f905d2 0x1c9400748e3904e 0x6a40d685308e4b))) (q (q (w 0x239e1b4853091cb 0x23a640185190ecd 0x23a428b85150ec9 0x1d6c206876a91d3) (w 0x23b628c87e891d7 0x138c1b648ef8ebe 0x23ce1a9839691e3 0x5de15d81770571)) (q (w 0x1a0a15cc69b0d0d 0x6bc11642bb8d62 0x1ac6441831c8d0f 0x1a5a47ac4c70a25) (w 0x218c16148f79176 0x23ee35085aa91f3 0x23f60b980010bce 0x15fa47fc4db0af9)))))) (q (q (q (q (q (w 0x107c2bf49018aa2 0x1a1635486849207 0x14da482c2010a5d 0xc7a341c5c30d06) (w 0xa643d649078c46 0x16ac0004909900e 0x182c13f45ab8b5a 0xbc1cb45ad8b86)) (q (w 0xa0441c85808b87 0xa5c14c86e29217 0x243e43182c4921b 0x24463ce81bf0ed5) (w 0x244e3a982990ead 0x240a2e0c5c10c3d 0xa64190461f853a 0x153416885a49207))) (q (q (w 0x245e14c870a922b 0x15ca244c489116d 0x227c13f48b787ca 0x9a42d24919863a) (w 0x11942a685a49237 0x247e08a845e923b 0x24862d382710b41 0xf1a491c2390585)) (q (w 0x138c294492587c2 0x24a627e8528924f 0x169a495c2010a61 0x1a84322492d87d2) (w 0x1c92497c62f0c8b 0x1602498c07700f6 0x81c361493389b6 0xa0249ac20b0ece)))) (q (q (q (w 0xa743d949378306 0x24ee1a583969273 0xffc1a484230685 0xd24200493d8806) (w 0xef4231493f8852 0x250e24183429283 0x100a4a2c2e10de1 0xd0a4a3c02d0062)) (q (w 0x1ec1ca494987c6 0x25361a483929297 0xd0a4a7c38708bd 0x10a41a1495186e6) (w 0x76c17e49538846 0x255e1a8840292ab 0x25661a183e308bd 0xd0a4adc43b0685))) (q (q (w 0x9b42ba495d87be 0x250a2bac5850b16 0x23ec317495f8902 0x23f2317c3390002) (w 0x15da47dc233046e 0x16824b0c59d04e2 0xa5c365496387ca 0x226425549658ea6)) (q (w 0x259e1f485429133 0x16924b4c40f0955 0x6cc2c4496b890a 0xd941ff41b38b0a) (w 0x16943b6496d8806 0x16d62da817292df 0x12aa4b8c8ad07e5 0x25d60948973906a))))) (q (q (q (q (w 0x4a24a7c94f08c5 0x1aa42ef4977818a 0x25ee446812a92f3 0xb124bec2d90586) (w 0x183c13f497f911a 0x2606174831c8c1f 0x144a44ec89d0639 0x15342bd4513871a)) (q (w 0x1384298498389b6 0x196e4bc865a930b 0x25e608184531042 0x10f621e84370685) (w 0x8044c3c4db0a61 0xc844c5c5811313 0x10d44ad498d854a 0x14a40ee851292b7))) (q (q (w 0x3c409445138a62 0x31420788ae931f 0xd3c201499192ee 0x265623584529327) (w 0x265e1cb802910cd 0x15c4ccc0510729 0x222644484aa9337 0x1884320499d88a2)) (q (w 0x267e00083710b72 0x26863ab89130639 0x9fa452c8a50ca5 0x22cc13f49a38462) (w 0x12aa4d3c129134b 0x4b2328c6511062 0x4a2418c3f3115a 0x134a457c0d1115e)))) (q (q (q (w 0x12aa4d4c18d09ca 0x1a9e35386a90cd2 0x1db44d5c2f10dd5 0x11ac4b7846b08da) (w 0x18e419c496f88ca 0x26b623284aa8c73 0x182a4d7c0db0d95 0x220c2cb460b9076)) (q (w 0x220e03083949077 0x26c63ab82d90ea9 0x26ce38288750616 0x2602329c66f0ca5) (w 0x184a4dac6710c56 0x55c03e46138c5a 0xfec01783fe936f 0x26e61a28392805f))) (q (q (w 0x26ee1ca802b0725 0x26c618383011361 0x16924dac9b50955 0x1ab42cb49bd9126) (w 0x12ca336c66d0cde 0xe7425646ad8856 0x21ce4398596937f 0x12ca4e0c0d10251)) (q (w 0x199434749c3871a 0x271619c855d0c6e 0x162a4e3c8ab07e5 0x272627484d30356) (w 0x272e274818d09a5 0xce24e6c3891121 0x199c25546338c66 0x2746444844e939f))))))) (q (q (q (q (q (q (w 0x13624e9c35309b1 0x12ca422c4d1108a 0x13842c249d5880a 0x2766014839693af) (w 0x244c14e81590d95 0x15842d049db8ea6 0x277e2a6859493bb 0x9062b282410a8d)) (q (w 0x114a4f0c2ad0889 0x36c22449e38206 0xce206dc3fb0806 0x9a42bb46378c6e) (w 0xc724f2c5430a96 0x26ac3aa49e7854a 0xce24d5c10301e6 0xc7c3ab492f925e))) (q (q (w 0x27ae21c858893d3 0x1c1232fc66f0cbd 0x19624f6c7550616 0x34413f46599036) (w 0x3cc07c89ec9037 0x2f605e83ea93db 0xb0a029c0530729 0x20fe08184ab107e)) (q (w 0x1d5c48982a5135d 0x27be24985a0935f 0x11ac4f8c5a10ed9 0x3443a949f388ca) (w 0x27de0a786ea93eb 0x1d5a4fcc8930b41 0xd3c1fd497d92fa 0x27f6270852893f7)))) (q (q (q (w 0x93a4ffc3dd0965 0x5a40ca424f82da 0x15ce2648572832b 0x71225cc16f0971) (w 0x5b412841c582d6 0x15c6264857084a3 0x92a126c16d0499 0x13242bb424b82da)) (q (w 0x144626385108aef 0x24d2278c4c509e1 0x1cc4984315862a 0x22de26488b69263) (w 0x70a49ac3e912c1 0x12f426e41c382c6 0x137e25e84de89bb 0xdc22aec4c10ab9))) (q (q (w 0x13042af4371865a 0x156e260855a8abf 0x142211fc165047d 0xcbc1d84509897e) (w 0xeb619783ac8763 0x6221d7c32f075d 0xcac1a3418982c2 0x12de0b384b6868f)) (q (w 0x23c2460c4bd1181 0x59411e48f18696 0x2586196899e847b 0x22dbc5b70001) (w 0x16bc00045b98b72 0x16c62d880008b5f 0x5ca000c5b30001 0x17a40b945b38bce))))) (q (q (q (q (w 0x17a62f581728bcf 0x5ca2f5c5ed02e5 0x17e40d341738bde 0x17b63188338834f) (w 0x175a19cc6350671 0x1a6c2e745d78d52 0x69e34d81a68b9f 0x17622e8c66f0ba1)) (q (w 0x18b42e945d98cde 0x176e31685da8ba7 0x18ea2f7c6a10ce5 0x1a842f945f98d42) (w 0x16be35185ae8be7 0x17b22f3c6a30bcd 0x1a4c2d845ed8d46 0x17a634985e88b63))) (q (q (w 0x2316c6930c65 0x1a042f540018d02 0xce634083388bd7 0x195a318c6650c91) (w 0x19942db46338cca 0x18d633286368b6f 0x16e22ffc6210bfd 0x5a400745b98c42)) (q (w 0x5d60ba800e82d3 0x3a0b7c16f001d 0x5b4007416b82d6 0x1886381800e82db) (w 0x3a31bc749001d 0x1d3c007463b8dd2 0x3e3a2800e8c93 0x602003c0070301)))) (q (q (q (w 0x340c0400b8016 0x12ec19884b6801b 0x12de26184b88303 0xb0a25cc4c91269) (w 0x1c0b646578c32 0x40c4bb46658016 0x53c0a086cb0e0a 0x19ce16b831c8cdf)) (q (w 0xc7a340c2a50641 0x196c09546938c56 0x18262db86088d37 0x1a862bf88b107e5) (w 0x160232bc6570bbd 0x2702351c5e11052 0xf7c4b346a981e6 0x15141f0854a8dd3))) (q (q (w 0x1c0e463845487c3 0xde23a2c12b0e09 0xe5c1c9874980aa 0x144c49ac4cb0e9f) (w 0x124c374876311d2 0x77447a46e98902 0x24d44b3c5290a62 0x112c2c688e9126b)) (q (w 0xc7440b866e933f 0xc8c3ab82fd054a 0xb240ef82650eaa 0x1db44f785a505a2) (w 0x1d6c365876b133e 0x12cc211843712b6 0x151c3b183430dd2 0x45c0aa897c8cdf)))))) (q (q (q (q (q (w 0xe5c09880610e0a 0x45a4bec75501de 0x994125830f0246 0xd4c4be876d0b4a) (w 0x236416680a302da 0x8c4337875d08be 0x1d8c1a186e90a8e 0x25f61f284b28cdf)) (q (w 0x1d8c1a186e90cde 0x19bc4be85428cdf 0x19be3b183430dd2 0x14424bec65b08a9) (w 0x27bc4cfc5a503be 0x1ba44ff866e93df 0x16e2337c7630686 0x1ba609680cf0196))) (q (q (w 0x114a4ffc2e70b75 0x11c407c8597111e 0x158c4eb4a0185c2 0x279e16c89e69407) (w 0x2792502c4151319 0x23a429484e10996 0x177c46284510742 0x4dc4f687050256)) (q (w 0xe541c986eb00c2 0x11941c683870932 0x163419f87630966 0x281e41d831e93cb) (w 0x4aa4f2c9e50cdd 0x165a2eec5970bba 0xbfc352875705d2 0x28042298755110e)))) (q (q (q (w 0xb12504c47113da 0x1d5408182d912f6 0x235c0688753060e 0xe4c030834509f6) (w 0x1c143ad836f072a 0xc84415858092f7 0x14a410084db1417 0x28244fb4a0d8a5e)) (q (w 0x6ec11e49f789fa 0x4a416282c30196 0xc7c31186b50c2e 0xc1c3aa810305b2) (w 0xa8c48982990542 0x27dc2978a0d0402 0x1c140ac875712f6 0x5143ad85330ec2))) (q (q (w 0xcfc3b2876b088e 0x238a4bdc66f080a 0x1b2c06289651106 0xb6440e88209107) (w 0x31444183070eaa 0x4dc1ca48838d96 0xca43ab88830e0a 0x14a429883890402)) (q (w 0x1d6c4bd84e1087e 0xca429741378cde 0x2832194c8910712 0xe245064883939a) (w 0x1d5c152888292f7 0x10b43b586cb0652 0x23a420281370856 0x1c9209bc66f13ca))))) (q (q (q (q (w 0xca6005800d000e 0x273626d818309ad 0x125c25949e5868a 0x76c18382fc93ef) (w 0x169c29789db0ad2 0x23a42858a0d13f2 0x111c0a781590eae 0x1d8c3b589f7080a)) (q (w 0x1db43378497067e 0x142c47449f7826e 0x1db424b89f713ba 0x169a4fbc66f026e) (w 0x125c44883890646 0x2826030812a8647 0x136c18e882b0b05 0x169c294854d05a2))) (q (q (w 0xa94474850b13f2 0x10b436583230eae 0x1d8c3b584b3080a 0x19bc09b876d092e) (w 0x125c4fb86ad13ee 0x4de33781370eda 0x1b2c37580f312ed 0x14a2191c15902aa)) (q (w 0x80434945839306 0x1a4e27e852f0cc2 0x281a4c1c4e10a25 0x14a429884fd0402) (w 0x10544e349f789c2 0xc044fa49c78bc2 0xdcc22d49f590ea 0xcfc0ac8447077a)))) (q (q (q (w 0xfca503c4830966 0x14403e4a0f8742 0xdcc1ca89bb08c2 0x13940ed822c80a3) (w 0x142c294852f0b4e 0x5140ab80509423 0x120c259833f088e 0x14633781370eba)) (q (w 0x1d5c3b58a0d11d1 0x1b2c22d82a50712 0x1d5c028842d077a 0x120c2598405140e) (w 0x1dac33781370eba 0x281e1b9839480a3 0x178445589b907e1 0xe8407780c512ee))) (q (q (w 0x4c4382845b08c2 0x1384294838908c2 0x101421f86cb11d2 0x1ab2098c4830966) (w 0x4c43ad43f18906 0x4dc3ae805107e2 0x10d450140518cde 0x4de44784508263)) (q (w 0x31422888c707e5 0x11421f8c3a7082a 0x26bc18e466f93da 0xb8435285948d5b) (w 0xbfc2288755110e 0x27ec3ad49af93da 0xffa4d7c9af074e 0x19bc1d3875b0d5a)))))))) (q (q (q (q (q (q (q (w 0x1abc352862b110e 0x26bc3ab88df0b2a 0x11943b6854f0dd6 0xf8c02887690ed6) (w 0x12043ae849507be 0x19be3b183430926 0x1142350c0c70d41 0x1d5c4f689810cb2)) (q (w 0x19661d3828f064e 0x1d5c38288191301 0x2fc4f68327026a 0xa3c32c875b127a) (w 0x119402887690b12 0x1db4240875d07be 0xf8c24a86eb0926 0x19bc3b1834307d2))) (q (q (w 0xc9e32d8450826b 0x1c1436580f312ee 0x165232cc14902b2 0x4de17080f9026e) (w 0x1d52337c8170639 0x4d425946ad860e 0x26be11c89a69303 0x11c417488850b29)) (q (w 0xbc42d248858a9e 0x271e06289c685e3 0x52438283a70646 0x5a2191c1590d96) (w 0xa7435049ed8052 0x1d4c16c86ac8d43 0xa942a786a1113a 0xc7448a857e8d5b)))) (q (q (q (w 0x1954326862b0d2a 0x142431a867e922b 0x19e426f4a1383ae 0x1cc1bc4a158bce) (w 0x3141c983970e0a 0x24541f783f3068a 0x1d5c15286ad0eda 0x1d6c36583a70646)) (q (w 0x26042028423086e 0x4d43b183430896 0xc8e02887690ed6 0x2152356c0550e49) (w 0x28661fa8a1780c2 0x11644cd89bb0e49 0x9fc29a857e88b3 0xfcc3a989db1437))) (q (q (w 0x16f445588290602 0x1c1406289770bc2 0x188c4c649db8292 0x28762f086b51052) (w 0x24c450fc8f30e49 0x28744bb87050222 0x15c47489db0eae 0x116c22f86cb01de)) (q (w 0x108c1ee84370eb6 0xc8c3ae8981080a 0x1dac09a87630686 0x4da02bc0510ed2) (w 0x140c421413788e2 0x44439243238a0a 0x18fc1a341138226 0x4d421a84b2886f))))) (q (q (q (q (w 0x15e3b1834300ae 0x15ac09ac99f0b41 0x140e077845e886b 0x1416079847108a1) (w 0x26062a6854f13e1 0x1d5c10586810d95 0x15ca105c155029e 0x54c105468184e2)) (q (w 0x267e01584028417 0x15ec4edc4db0a51 0x1976227865d1052 0x1a062d086810b4d) (w 0xca232ec36f0cb9 0x139429443298ec6 0x169c2b482fb0652 0x1bac232850b13e6))) (q (q (w 0x22643ab49f188da 0x8040ed832905e6 0xb44294852f09ca 0xeba4f9c50b0b46) (w 0x69426f43af925e 0x1d5411c8752834b 0x127c1a1492f861e 0x1bac2d3849f893a)) (q (w 0x26ae3b180f31356 0x1a044b1c3e312c5 0x288e45d85909443 0x10041fd80a10791) (w 0x19f633e8508944b 0xd34513c4e309a1 0x164426d89289453 0xe8422849298af6)))) (q (q (q (w 0xcf41a68a249457 0x28b60c684d6944b 0x28be19d84e312cd 0xfbc1fa80930761) (w 0x15ec0d2857e9463 0x11f20d2c5ed0cf2 0xfba23ec62d0cc6 0x1a9c2ca462d8ca2)) (q (w 0xc7443e84aa8cc7 0x25b414584d68d4f 0x622519c34d09c6 0xd9c2694a358bee) (w 0xb2c2d34a3789b2 0x28ee16b88989473 0xbae16882eb1341 0x1c9243cc8790251))) (q (q (w 0xf1a4d0c0d901aa 0x27a251ec461014a 0x3bc4514a3f8602 0xfd2520c45f0a8e) (w 0xe8429c4a43818a 0x22ec4148928948b 0x291e28586809253 0x2926247848b0685)) (q (w 0x17ee2f485fb0385 0xc3c01888e50329 0x292e27084d109a6 0x1682018c0310329) (w 0xc2c4974a4d8a16 0x134c01884d0925f 0x37606e87248063 0x27242c582870061)))))) (q (q (q (q (q (w 0x10941a14a4f89a6 0x139c2684425885e 0x294e4e0875294a3 0x295622084390685) (w 0x13844eb83e90ae9 0x28f651e845a8aeb 0xc7252bc2b30b15 0x296e3ab8a5985b2)) (q (w 0xc7a52ec10b08bd 0x13845274a5f85b2 0x15b4154858694c3 0x299617685a494c7) (w 0x17d40c44a678ada 0x29a617d85a68beb 0x29ae19e833f00ad 0x29b617c82fb0651))) (q (q (w 0x16524d5c9ab0e09 0x27240184a6f8d62 0x29c61e1854a9393 0x27da539c3a113a1) (w 0x29b43754a7585b2 0x29de232846d0b4a 0xca253cc1df0b49 0x30c0944a7b8a1e)) (q (w 0xe341c4845a94fb 0x2a0624689dc94ff 0x2a041de8a7f0849 0x14342d14a81884a) (w 0xd0c28589dc9507 0x2a1e1b789b8950b 0x193444383ef089e 0x10144e7c9cf1513)))) (q (q (q (w 0x23a2545c75b074e 0x4e43a24a8d89c2 0xfbc1d0846301de 0x19c433385e50c9a) (w 0xe541a280610956 0xd3c2684a8f8726 0x18b61d3862c9523 0xe842948a7f12cd)) (q (w 0x12ac333864d07de 0x18b43ae8345080a 0x134454883450eb6 0x1d7c54684b711d2) (w 0x23a2316c4050ed2 0x1d8c2128a8d1082 0x1da43af8a8b0c5a 0x18449887449083))) (q (q (w 0x19c42f283971517 0x3bc1df83f90956 0x12341b9889508b6 0xfe62028763084a) (w 0xd0c549c3731479 0x2a5622084390912 0x292c1a28a430e09 0x12dc54688e909a2)) (q (w 0x12ac333864d0eb6 0xfe454a86cb080a 0x1d7c3b188410eba 0xcd41a343f98c5a) (w 0x2442dc89610c7e 0x113c228801f0096 0x1d12025c3f307de 0xe8423180ef0226))))) (q (q (q (q (w 0x26ec1a2806107de 0x1c12048c393072a 0x66442140dd81ba 0x85c2f38600866b) (w 0xd4442484008c03 0xa1e14381948c5b 0x1d162c582ad1391 0x2a4a21ac4350685)) (q (w 0x122421a8841867e 0x12dc52784e709c2 0x12dc5468a4e9087 0x1ab41cb43f987f2) (w 0x1ab61a788910c5a 0x11824e4c12d0e09 0x4b406e4a959492 0xd1a06ec0bf004e))) (q (q (w 0x2a5e1f983ef003e 0x10024e7c3a7139d 0x27ec1a786ad0142 0x2fc09d89c88d5b) (w 0xe9c025413b80c2 0x19a4494866a8097 0x1d6a4e4c4ab1253 0x26843654a8f951e)) (q (w 0x2a66202841f0802 0x2a6e2c085230641 0x165222cc0a508b1 0x260432e487190e2) (w 0xe241c380db0742 0x21141bc8195067e 0x10141b480550052 0x1d8c3568891072e)))) (q (q (q (w 0x6b43b483f90ed6 0x12dc548834f09b2 0x37c4c94a9d8eba 0xd0c39281950766) (w 0xda41b983770052 0x1d8c3568891072e 0x2a7454fc1ad069e 0x12dc1a78a9109b2)) (q (w 0x273e4e7875c953b 0x2a863b6854f1391 0x1da43ad8a8f139d 0x3bc05b80a8951f) (w 0x1c144c6812b0d96 0x18ac2f288290eae 0xa2c1448301061e 0x654338866b0776))) (q (q (w 0xa425583430e4a 0xe5c0d684e300c2 0x2de3b184d909a2 0x8d40e9803f11f9) (w 0xb0c090831d033e 0x33c3ab82d71476 0x1704094812b13ea 0x19c431585e50bb6)) (q (w 0x1bac3aa87050956 0x3bc08581150222 0xeec550848908be 0xd2c39283430116) (w 0xddc47480b706a6 0x1d843b18a8f06e6 0x1d6c4e787230eb2 0x2a744758769096e))))))) (q (q (q (q (q (q (w 0x2de1fc876b0ebe 0xca211ac6990955 0x16ea144c2f505e6 0x187a107c20f0426) (w 0x14d413f428b846a 0xfe6068812c85eb 0xe842edc4f90a75 0x8f612a823c8d33)) (q (w 0x156a4e7c0290329 0x2522547c6350d1e 0x27342c04949870e 0x9143a9891310ba) (w 0x117a4e6c7570462 0x2a3a54ec5470146 0x165c2c8826107a6 0x2a8e1c485289543))) (q (q (w 0x1094552c4e11122 0x24dc26b4aa78ec6 0xfd42c38345051e 0x1b2c22280c70ac6) (w 0xa142a349378eb6 0x158c1ee87530b0e 0x19c43098445126e 0x1d4a49bc6670c9a)) (q (w 0x26c44d9806107f2 0x13f41c48597072a 0x24dc21c83430a52 0x19c433485e51176) (w 0x2a9c3ad87630956 0x23a405b84e10ebe 0x24de474876d145e 0x2a9e1a184eb12cd)))) (q (q (q (w 0x259c2b281af14f5 0x275c2c585290a62 0x2dc49b8a7b89c2 0x101453d493791d2) (w 0x1dac05b89370ed6 0x27cc212493791d2 0x19c2554c4050ec6 0x25a43ab8825904a)) (q (w 0x804365828f064a 0x13ac47384410b0e 0x25a60d78530864b 0xca4555c4e10b0e) (w 0x16942a3850d04ca 0xd0c1f183dd12c6 0x1584202876313e6 0x1584554875b064a))) (q (q (w 0xc942b089d6864b 0x2dc3af876b126e 0x1d241cb432591d2 0x264a3a4c34f1122) (w 0xdcc4d0875d14e6 0x1014448836f06ea 0x1d7c19d833f0892 0x264a49bc3250af2)) (q (w 0x1543a483bd01ba 0xd3c448839700c2 0x24dc25586710bca 0x37620280b70ebe) (w 0x24de19d833f0885 0xc842d781990be9 0x244c01e80d310ba 0x1d64183885b0ea6))))) (q (q (q (q (w 0xf63ab82310e46 0x287a2fac44b1269 0x117c07780a31516 0x151c2fa875d11b2) (w 0xf941f183dd0a86 0x17d451784428beb 0x37449b88e9016e 0x19c42f283250af2)) (q (w 0x376202875f0956 0x20822fac2ff1399 0x1c1249ac87513ea 0x244c16c830f107e) (w 0x26ca41fc9350eae 0x290407789b114a6 0x20fc52d49a188be 0x8c44d0875d126a))) (q (q (w 0x206c382483f8a8e 0xbfc18587531226 0x8c441f8755048a 0x13d416042458a8e) (w 0x92a41fc2d90b2e 0x27d4096491384ca 0x1d5441f875710ea 0x15342a382310bea)) (q (w 0x170430985e51252 0x20a433488bb0ce2 0x1d941cb80610cd6 0x144a2fac4ab0eda) (w 0x15342a182450996 0x18ac3b687631252 0x19c42e086130bca 0x242122c5f50956)))) (q (q (q (w 0x2a243ae83b912a2 0x179432682450742 0x1d8c25586710cce 0x144e5518966848b) (w 0x15e447582450eb5 0x17d650c812c848b 0x91243ac87513ea 0x4ba122c6ad145e)) (q (w 0x4be08184530cb6 0x2dc3af80dd0489 0x26aa06ec32511d2 0x1d744988a8b0a16) (w 0xed41de83c10686 0x19c42f2813b0806 0xe4c02a8a990956 0x9161a78763072e))) (q (q (w 0x23ac285858313e5 0x28c54543b58af2 0x122422f854701de 0x159c1cb874f0772) (w 0x16922c1c7630686 0x28ec16886eb093a 0xf41008755063e 0x151c26583530a62)) (q (w 0xfd41d080930a86 0x159c2c1834507de 0x21d43ab83b50686 0x1794315875b0ec6) (w 0x199c32686710c26 0x23ac255866b1052 0x1d3a01ec579048a 0x179409d896d077a)))))) (q (q (q (q (q (w 0x15454c84ab0ce2 0xcec1a483970726 0x90c2a34093807a 0xa419487250ad2) (w 0x14a426b850d11ca 0xe4c02a813b89c6 0x1ba421b4245872e 0x1d4c183875501fe)) (q (w 0x2a2c00f870501a2 0xf0c1f783f31262 0x1843a782450742 0xcec3918759072e) (w 0x1794333864d06ae 0x23ac01e84ab0ce2 0xd2c049875b0af2 0x23a419280dd007a))) (q (q (w 0x257200fc0b70ebe 0x221c025403d870e 0x12e25586670c9a 0x12ba049c69b08a1) (w 0x138454840b7881a 0x184503896681bb 0x1362122c3ed11ae 0xd3c192ca91153e)) (q (w 0x1d7c00f846b0eba 0x2a4a1dac75b0eda 0x3143658a550872 0x13445278345048a) (w 0x12dc093876309c2 0xd7c0d2424587da 0x1a5425781a58af6 0xeec22f45838cce)))) (q (q (q (w 0xd0c095872501de 0x136427180610052 0x1a6e3b184d1072e 0xfbc39283a114b9) (w 0xdcc34d834506a6 0x1bac232809106ee 0x1ad4235875d08f6 0x146c2a785830c9a)) (q (w 0x1d7c00f847308ee 0x9143b587610eb2 0x7c235875d08ca 0x1db425b83b50ebe) (w 0x23aa048c76911d2 0xfb4048840514c2 0x1d7c47484b7076a 0xd0c49888c88123))) (q (q (w 0x117c3b183b3077e 0x1c14083846106e6 0x119423d86eb0122 0x7c3b6846b0eba) (w 0x24bc29c42458ebe 0x1dac2a785830576 0x12dc3ac87611496 0x117c1d088e90a36)) (q (w 0x1c143ae8465020e 0x11ec37587690122 0x7c235847308ee 0x23a2083c75f0eda) (w 0x91408388eb1496 0x1d7c0488705096e 0xd4442489568123 0x236422f810b0e4a))))) (q (q (q (q (w 0x11ec3758465077a 0x1db4235875d0122 0x274a083c75f003e 0xf0c52e42458326) (w 0x64c1a984d686a3 0x138c4ec84d6876b 0xee4392834306a6 0x118422f837706e6)) (q (w 0x163c52046e98ec6 0x13843b585830a9a 0x177c35a84d70c32 0xe5c22c8a8b0052) (w 0x3bc28d87590ec2 0x1c941a9810f0eaa 0x11dc47486e9021a 0x1bac048835108e6))) (q (q (w 0x1db4235875d08f6 0x212600f84650ebe 0x10144758a7b11d1 0x1d7c04881071092) (w 0x264c1ee83c88123 0xe5c02a8725004e 0x41e1a788910d5a 0xd3c20080a113f5)) (q (w 0x23260d484d69093 0x4940ca809b01b5 0x41c1c58029067e 0x6b444883970e92) (w 0xd3c25b84d109b2 0x37451481ad14da 0x23a425b84d909a2 0x11b4375809108ca)))) (q (q (q (w 0xd3c3af801f0eba 0x2744c940db8eb6 0x36c08380dd814a 0xda442240db8eb6) (w 0x17e454b410789a2 0xbdc4f445f9917a 0x298c0ca492f85a2 0x14a40d481dd0652)) (q (w 0x134426983530a62 0xcfc523493189c2 0x255e272892a926b 0x15342d28a77125e) (w 0x1954326862b0b06 0x24d43a7834507de 0x1bac23287590ec2 0x24c43b5851b08da))) (q (q (w 0x7c234846711d2 0x1da43ae83a7096e 0x26863af809101b6 0x169c2b7850d0651) (w 0x138c5368a770686 0x1bac232876309ca 0xad42c549ab88da 0x2a343a249b189d2)) (q (w 0x23ac20786cb096e 0x36c1f689a1080a 0x12dc19240db8ebe 0x2942192c0db069e) (w 0x239414347458696 0x1344269858706a6 0x10d41a184e10ad6 0x14d416142878e8a))))))))) (q (q (q (q (q (q (q (q (w 0xb5c23c86190b06 0x1d5437585df0d6a 0xc1c085812b0eae 0x65439287050602) (w 0x1d8403080290272 0x1d6c1d1875f0eb2 0x3bc46c8769064a 0xdcc143876b08be)) (q (w 0x7c23283a108b6 0x244474851b0ec6 0x134426c81ad01b6 0x23f209cc397096e) (w 0x67c12a81c90382 0xc7c18e82c3058a 0x4a43ab80cf05ae 0x17942e0864d10ea))) (q (q (w 0x1d8433886670c56 0x22724d0c7230eb2 0xa34161828f0a6a 0x21d43ab831305ae) (w 0x1d5435a86170c9a 0xa34144831290eb 0x16042a6828f0b4a 0x133c43a86950b06)) (q (w 0xe8c3ac876109b6 0x3bc3b483250eb6 0x12dc1b982870ed6 0x116c474851b0ec6) (w 0x28c04e81150226 0x1c9408586eb08f2 0x117c46c813906a6 0x36c04884650742)))) (q (q (q (w 0x692144c01f0ebe 0x185c41482c30a6a 0xb5c51f86230c4e 0xc410083010eae) (w 0x1d643b082890a62 0xdcc143876b0746 0x23a428d8763096e 0x1d544d084af08f2)) (q (w 0x1c9408586eb022a 0xd4c089870511b2 0x117c077845b0272 0x24400f84650742) (w 0x1d6c3b487650756 0x44e3af80db064a 0x44c27288e509a5 0x17e2089c4b711d2))) (q (q (w 0xfbc25783590702 0xd0c45586670796 0x1a6c27185e10d6a 0x654187870511d2) (w 0x136426881ad0052 0x1d7c3ac87610ec6 0xc943ad801f08ca 0xddc1cb8113096e)) (q (w 0x4e606d839306e6 0xb020d2c1a90329 0xbac3aa82390bb6 0xa32143c75305a2) (w 0x1bac132898f017e 0x133c2728a6d0652 0xc74100828f0a62 0x1c143aa8757063e))))) (q (q (q (q (w 0xa1c18783070602 0x26042d2850d05a2 0xd0c1e585830a9a 0xe04498876b126a) (w 0x19ac25788e90a2a 0x18ac2f285c10d0a 0x195432788ab0c9a 0x4e41a2834b07de)) (q (w 0x1d7c3ac87610ec6 0x1d6c048801f08ca 0x1da43b284b7064a 0x210c47541138226) (w 0x1d8c1928113080a 0x36e06d80910ebe 0x44e27482ab0b0d 0x7c47489f10e91))) (q (q (w 0x1d7c3ae809101b6 0x113445185468273 0x185c32683ef0742 0xb4449787550c46) (w 0xd0c2b385a512de 0x14c41a2834b0402 0x1bac23287630e9e 0x23a44f889ab08da)) (q (w 0x7c048875d01b6 0x4e609c875b0ebe 0xa1e2b081b314ed 0x101414386ad11d5) (w 0x7c04880db0eba 0x116a09cc75f0272 0xa1e1b9889508b2 0xa261a9819311a1)))) (q (q (q (w 0x994392824b0652 0x117c2a382cb0146 0x116437442eb91b2 0x169428682eb0786) (w 0x14f409d42eb8b42 0xe4c1cb84d106ee 0xa1c1a1834b09c6 0x23a417585670ec6)) (q (w 0x24400f84650277 0xfca00fc0db0272 0xe9c1f74091874e 0x4e62a7889c81b7) (w 0xbae1a483c107f5 0x111a192c153003d 0x29ac1cb8365069e 0x2a342944329803e))) (q (q (w 0x15c1c4832911d2 0x7c1ca839706ca 0x3141d388308653 0xa9444188e888b3) (w 0x1d6c21589530ed6 0x10143b1801f08b2 0x160e1b2874e88b3 0x1da402885db8676)) (q (w 0x1d74194806108b2 0x235a22cc6cb003e 0x1d6c1c980c5068a 0x1d8c4ad842b06e6) (w 0x15a2fcc705080a 0x1d9c100837311ce 0x43c105832108c2 0xb6434f87550c56)))))) (q (q (q (q (q (w 0xa942a781390afe 0x12cc20285f90ed6 0x1b2c0aa87570282 0x259c474420b829e) (w 0x1da4028833b06d2 0xca4030820b0bf3 0x53c3ab870508b2 0x7c25981550282)) (q (w 0x24ec02b420b8eda 0xf241fe4329803e 0xd244338005004e 0x113c54383f68793) (w 0x177c2f088c51156 0x1d6c06283a7025a 0x7c53585330792 0xf2603087050eba))) (q (q (w 0xff61a4862d10cd 0x183c18e82e3047d 0x43a989650c0e 0x1d541d48101060e) (w 0x444bc844f08a6 0x1d641c9886706de 0x188c2ef88c50e46 0x1b2c062812d0d6a)) (q (w 0xff43ad834b0e0a 0x1b2c19480610792 0x5540a0814f0eae 0x121c02b875d0962) (w 0x7c10584650932 0x2112105c3250eda 0x1d8c1a7833b096e 0x265c0998992864b)))) (q (q (q (w 0x14bc26c83a1010e 0xe4c1c484b70cba 0x153c192834f072e 0x7c21589530ed6) (w 0x1d7423885330ec6 0x101410586eb0eda 0x13f429788e88267 0x237c18f85970402)) (q (w 0x2a243ab86230d4a 0x4cc3ad83a70cb2 0x1d74238801f080a 0x4ce10586eb0eda) (w 0x128c192c3871121 0x29ac09984b30416 0x8044424329803e 0x23a42ba852f0ed6))) (q (q (w 0x1d6c1d386590eae 0x12cc25189c30652 0x29ac3ae84710266 0x82c3758763003e) (w 0x2242099c76d0a66 0x7c4a9832986e6 0xda44b343a98ec6 0x120c54943c980ae)) (q (w 0x29ac1d488e90792 0xea60998533003e 0x7c2418a2f00ad 0x15c51788e88793) (w 0x4cc1d484b30906 0x160c2594133803e 0xcec1058a6b0946 0x7c099876900a2))))) (q (q (q (q (w 0x7c09985f88417 0x82c1e488e88267 0x4ce00f81330966 0x27f2105c4831479) (w 0x1d8c4ad83a98a16 0x24d21e4c01f0266 0x4cc3b180571126 0x23a42ed83c9003e)) (q (w 0x113e1a5874e87fb 0xff42598893092e 0xff600f81330ec6 0xff4028833b089d) (w 0x265c26a4051803e 0xe5c0438369096e 0xa1c02b88e706ca 0x14424284b311d2))) (q (q (w 0x13521fec01f0266 0xff40a4822d0352 0xd944738397010e 0x1a0402b850d06d2) (w 0x12dc47483c9050e 0x4cc02884850966 0x121409d801f14d6 0x7e00f813300a2)) (q (w 0x1692028c0c30c1d 0xe3429440578ad2 0x121425941338686 0xa1e1c5805e8277) (w 0x5a21c5c0f908a1 0x96a016c02d0142 0x67c0e9838507aa 0x26d212dc121023e)))) (q (q (q (w 0xa943c243c988f6 0x113e16b831e87fb 0x165a22cc2e90f0d 0x20ec52f44b185c2) (w 0x17e628a877e8b07 0x16e2303c5190efd 0x165232cc0fb01fe 0x976171831d04ba)) (q (w 0x197610182050b65 0x1a0616c890f14bd 0x125624c84950685 0x11b451d469b8966) (w 0xb4c14f831c8d5b 0x80c1028172853f 0x3400587288407 0x116437642058efa))) (q (q (w 0x1d4a22cc499092e 0x692365c51703fa 0x1e020d2c02903ea 0x135c0d285310d96) (w 0x1b2e1b28369072e 0xf8c1f283dd1539 0x1362374c33f0e9e 0x14643a984b703fa)) (q (w 0x14ba375c77f072e 0xd0c1c4872383ee 0x1e439486eb0dd2 0x1df41c9839700aa) (w 0x1e0428c87530d96 0x2722374c77f0a2a 0x2672375c54f08d6 0x1c102472588da))))))) (q (q (q (q (q (q (w 0x1d7603083968eab 0x150a3afc3870725 0x11523b0c3e507ba 0x20823b1c3a712c2) (w 0xb1a3b2c3a712e2 0x1d41ca476789f6 0x1dae48985a48ed3 0x259a3b6c7610f05)) (q (w 0x12dc2a383090ed6 0xe9c381476b8996 0x1dbc3c1810301b6 0xc4418487610e0e) (w 0x1dac3748345080a 0xf8c1b780090dd2 0x1b2c1a183dd07ca 0x1dfc28a87810efa))) (q (q (w 0xdd43bb834f0eea 0x1c0e374876906ee 0x1c0e38186070ea5 0x1e1436689e70ee1) (w 0x1dd452186cc8ed3 0x10143be8953087a 0x12aa3b5c6e9068a 0x82c1a1483b88d6)) (q (w 0x1dac45689768417 0x117c07781110e0e 0x10f41f183dd0d9a 0x1dd4365877d0686) (w 0x1ba41a98729069e 0xf0c22d48438e06 0xcfc1b984830416 0xd3c365877d1086)))) (q (q (q (w 0x1c0c37483530e52 0x210e27a85928417 0x1e0a43ac3e31285 0x12ac2a489290a9e) (w 0x1e1c4b3847b0996 0x133c29381fe9107 0x87c110815c910b 0x14340e288850a62)) (q (w 0x29543c2888312c6 0x1c1c37689910d9a 0x3bc088810b0146 0x1d4c1a2840508be) (w 0x1dd428a87810a32 0x1dfc1a98729069e 0xe4410587790e06 0xd0c1ee83e50dd2))) (q (q (w 0xe463be86cb06e6 0xe42438c54f10e1 0xdcc1a183dd123e 0xd4c39486cb0efa) (w 0x116a1c8c7030dd2 0xe4422dc461014a 0x1c0c37483530e52 0x12244c184428723)) (q (w 0x1df4105839107c6 0xd3c28a87810d96 0x241a105c6e90efe 0x4ac3b886b508b2) (w 0x184100821f01e6 0x12641ca852f0dda 0x252c38389fd0886 0xf8c1a1838d070e))))) (q (q (q (q (w 0x14643a986cb0efa 0x1dfc1a785150f02 0xe4610587770dd2 0xe842a682430a91) (w 0x36c1f7857b0f06 0x188c313864d1052 0xba42d3878688b3 0x81422c831f05a2)) (q (w 0x139426582010432 0xd14294852f09b6 0xba423885dc88b3 0x142c1ca878700c2) (w 0x3cc22c84fd0712 0x53c38387710dda 0x24dc223814502b2 0x1d4c3658405067e))) (q (q (w 0x1dd428a87810a32 0x1dfc1a98729069e 0x82c3bb87030dd2 0x281222cc7850722) (w 0x1934366862b0d2a 0x1df43b5843d0caa 0xd3c3ba85150f02 0xde44a587070dd2)) (q (w 0x14643a9820b0e06 0xbe42d244998efe 0x1bb428682050a93 0x1776235846d0f0e) (w 0x199c32680db0ed9 0x139426585dd0956 0xc7c10085dd8a62 0x14543c08345080a)))) (q (q (q (w 0x1dfc1a7877506a6 0xe4410587770dd2 0xb0c3b7476b87ca 0x11342a382310492) (w 0x36c1f784ab0f06 0x18a430b864d10f6 0x1dac482444d8c46 0x12643bc844d063e)) (q (w 0x14543c08345080a 0xd4c394834f0eea 0x1ddc38186e90efe 0xd0c1ee83e50416) (w 0x1772226c77d0d96 0x14543c08345080a 0x1dfc1a7877506a6 0xe4410587770dd2))) (q (q (w 0x169447a45dd87ca 0xf941c885dd0432 0x1e043be86cb0686 0x1dfc28c87530a2a) (w 0x1bac12187828bbb 0xa3c3c3820504e6 0x28342d484e50432 0xb442ee85290a5e)) (q (w 0x101424c844d0ef2 0x82c3bb83530e52 0xd0c1f283e70722 0xc0c3b8877d0d96) (w 0x14643a985150f02 0x116437487030efe 0x9ac2ee43e78f0a 0x15b44ad85870ef2)))))) (q (q (q (q (q (w 0x8144fe877d0a16 0x8643748353043a 0x1d4c1f384e10a62 0x1dfc28a87810a32) (w 0x1bb40848124889b 0xb4417480b50ede 0x11ac4fb844514ea 0x1ca41a786cb094e)) (q (w 0xe4410587770e06 0x1ba41a9821d040a 0xe3c19f87870432 0x1dc44fe844d12ce) (w 0xf9c2708531043e 0x14543c085190ea6 0x31446a40b58efe 0x10fc1ca86cd00c2))) (q (q (w 0x252c38380b50ef2 0x27f422689670712 0xd3c3ba83e709c2 0x146428a87530f02) (w 0x1ba41a284050efe 0x4260c584d2816b 0xa94102c2d90271 0x115446383ee8417)) (q (w 0xf9e3be87548723 0xfbe0ed81dd0b4d 0x4aa226c1db0a5d 0xd2c1a1445981e6) (w 0x117a2eec8950933 0xddc1c946cb8912 0xfec01684008dd3 0x136c0c1890a87f7)))) (q (q (q (w 0x2562375c4d109b2 0x243c18f4703929e 0x1d5614b89188ea7 0x5b23b5c8a10641) (w 0x9a4125476d813e 0x152a441c54b0a86 0x9a42a54885877a 0x152a450c3bd0a86)) (q (w 0x22861de88a10496 0x6523b5c2970ed5 0x228e26884d9035a 0x1c0a463c36909ad) (w 0x1362381c3ff12da 0xd341a148d1869e 0x228e1a788a291af 0x9f246fc2390a71))) (q (q (w 0x131454848eb8472 0xd3c1cb49058986 0xcc425d88fc920f 0x242e1a784d68977) (w 0xae014802b09b1 0xf1a47bc8f70b25 0xee436543c787be 0x138426943df8686)) (q (w 0x8cc16d82c0921f 0x1de03b88f29227 0x224a463c34b118d 0x2ac08f49298696) (w 0x3441f940ab81ea 0x1c6c07886fa81eb 0x344307492f8f32 0x2c003872c8c1f))))) (q (q (q (q (w 0x1882498c00d0f2a 0x3438b80070016 0x23dc2be49438e2e 0x2c006873091ef) (w 0x4da3d5c7ab000e 0x8d42bf41378a9e 0xce1a98032846b 0x16822b9c92d0ae5)) (q (w 0x15cc2b8492d94f2 0x1e4423686ee8ae3 0xede1db83428ae7 0x2424acc5610b45) (w 0xe3428846518ca2 0x250a4b1c5a30b4a 0x14aa4b2c21d0432 0xbb42d1496d89c2))) (q (q (w 0xf8c4eb496f8ada 0x464253844b0942 0x128444987128943 0x122424f87110dce) (w 0x15b438b853109d6 0x12864b78a67071a 0xabc38588250955 0x16142c38405051e)) (q (w 0x1612412c4650ada 0x209438988930876 0x25bc25082010a4e 0x128638b856d14ce) (w 0x14a24b7c4ed12d1 0x13b44b785870b32 0x1c5c473834292df 0x259428c870492e3)))) (q (q (q (w 0x14a4285871912e2 0x1c162768aab0ad6 0x1c144b2c9690b15 0x1284382c94309da) (w 0x12dc0d584d28943 0x275c2b084ed0b16 0x25c62b6858492d3 0x2b41ae840f075d)) (q (w 0x12b42558239070a 0xe2c0558121023e 0x221c2eb887b0586 0x188c31286290c2e) (w 0x1b9c16b80f9063a 0x1194244849f0e22 0x1c1c4de87130b4a 0xac4154870b0d92))) (q (q (w 0x1c5c147826b055e 0x13ac2b687150e1a 0x250c2b689710b12 0x2ae250870912d2) (w 0x2092056c59f0a51 0x256c38985310402 0x2b42d187170a16 0x25bc4a140ad8ada)) (q (w 0x2ae27080ab015a 0x161a056c56d0b41 0x1c142b685a504d6 0x134a055c4e10156) (w 0x1054350438589d2 0x1e7420a86ce8943 0x1e1420a86cc89d7 0x103420a86d88d43)))))))) (q (q (q (q (q (q (q (w 0x1b8c20787ec8e0b 0x107c36a47058e0a 0x29c12747178f8e 0x1f4a127c2690a82) (w 0x1b722a0c7050e2e 0x17a382c7e9081e 0x13b42984717871e 0x17fe2ff8640904b)) (q (w 0x21d22b7c56f0685 0xcfc22244298852 0x13c14346418676 0xa1e0068664809f) (w 0xeba0b3c1670975 0x130454743af865e 0xc8e25f83228977 0x19962d885c700d5))) (q (q (w 0x15123cac7951261 0x267a2bbc3e10aee 0x119422f4875804e 0xd141b783909263) (w 0x28dc278496f872a 0x9c42c344f189a6 0x1e403a862092e3 0x264603c85c29303)) (q (w 0x1c005800d0c91 0xe3c4b347ff8ffe 0x223c2ca438f8a52 0x15c454145058a0a) (w 0x340b745718a1a 0x130e26180070016 0x1f8a447c00d02d1 0xba4cfc6fd08e2)))) (q (q (q (w 0xe84498402f877a 0x21c643884aa9263 0x130a4d0c23904fd 0x3a4d5c2a90556) (w 0x1fcc006800b000e 0x34003816a9367 0x26d607886f482d7 0x1782018c4e10061)) (q (w 0x15842c349bd8572 0x272628c87969387 0x1b524dac1031369 0x1cea4e6c0d10186) (w 0x276631d873f08da 0x2c00680070e7d 0x3e408186e693cf 0x27c607986ee93d3))) (q (q (w 0x273436680c50ee9 0x1f9e3f389e693e7 0x1c0a4f3c06710b1 0xda444b4703877a) (w 0xddc0b6436786ce 0xfa40178547013e 0x25041b383431292 0xef422f894f0e06)) (q (w 0xd9e0688280805f 0xc724fac0f114f9 0x7b41404a05852e 0x178430c85bd058a) (w 0x19c4714a078bbe 0xe9c46f4a19840e 0x1324262858491bf 0xba42388504943f))))) (q (q (q (q (w 0x28de1f284468a0b 0x28f63ba89f3135d 0x1f3451fc5150f9d 0x18d2523c50d1487) (w 0x141c2cb4a4b88e6 0x27fe17189fe8a0f 0xc6e2c0882b0635 0x18e2527c62314bd)) (q (w 0x292a528c47708e6 0x6444e94a4b88ee 0x294e0a586bc93a7 0x296e14d82930b75) (w 0x247a52ec36f13c5 0x1bc479491f8786 0x1ac6358859294c3 0x17ce2d985f30311))) (q (q (w 0xd443794a67803a 0x1194235847b0f8a 0x29b62dc8a5094d7 0xb243bc9bb10ed) (w 0xddc1ca402d86ee 0x1f1a53bc06d14e7 0x3fc2d54a79829e 0x2a1e270858694f7)) (q (w 0x161a544c43f0b11 0x219445a8515119a 0x6409648658f46 0xb1432c80cd0502) (w 0x294435a889b0c2e 0xc74537841b0c46 0x1edc3e988b5113a 0xb643ba87350f92)))) (q (q (q (w 0x62c1c24a6f8f46 0x19f62f4867c870b 0x21da545c4cb072d 0x11945358461021a) (w 0x217a43bc46b0f8a 0x29ae31585310402 0x2a2e29487231515 0x2a3628a87cf09fa)) (q (w 0xee4517895110ed 0x11ac23d87c50de6 0x15342a38a8d0b2e 0x1f3c16c858d0f96) (w 0x13d453748778a2a 0x25463d182d90b26 0x21de2a688770a89 0xc7431288bb12a2))) (q (q (w 0xe524a8c7a305b2 0x1bcc1c480f11412 0xf74223814f0686 0x2572504c7cb0966) (w 0x25763e58a09071a 0x23dc35784db14d5 0x25742a3854d0b26 0x23de3e982d909fa)) (q (w 0x152c18d803d13a9 0x2a2c10084db072a 0x23dc29785290e46 0x1ad44a887c7145e) (w 0x1e8c16c858d0f96 0xf63e985150f9e 0x164a18dc4fd13f9 0x1f3c16c831b10ee)))))) (q (q (q (q (q (w 0x7dc1ca431b8a2a 0x2a9c29889fd0712 0x233418d87c70262 0x188c312803d1176) (w 0x1f3c16c87cb063a 0xf62c687a30a2a 0x14c4287821d0e6d 0x15942b18aa713fa)) (q (w 0xa3c45a8a87119a 0x1f2c28a87cf007a 0xf63e6870f0b1a 0x14ec32585550759) (w 0x13e408186590a6e 0xb0416180c9019a 0x226c30b82bb1342 0x8e416c831d0c46))) (q (q (w 0x134c0f985308263 0x1f3c09888b5119a 0x1e8c39a87b70a2a 0x4c625b87750fa2) (w 0x1c3c3c687cd007a 0x152c1f083c4807b 0xf6188803c8637 0xeb62cb84f708a5)) (q (w 0x12ea01ec3030079 0x16541c1835d07b6 0x12ac2cb84ad023e 0x13cc4b043c588f6) (w 0x324066804706f6 0x21644ca84ad0b2e 0x197c43d86a51042 0xb0c30e86170b7e)))) (q (q (q (w 0x1f3225dc46b0206 0x22402744f7907e 0x5ec1328267024a 0x11941a884610496) (w 0x3bc31288bb09ee 0x3c437981030f8a 0xc7c31186170586 0x8c43d182d90402)) (q (w 0x1c3a027c78d007a 0x13c044c7cd0262 0x1f32027c70f0f1a 0x106c536413190ca) (w 0x20fc2c080c9019a 0x185c45d882904fe 0x188c31286271136 0x23343e988b5063a))) (q (q (w 0x1edc28d853109b6 0xb643ba87350f92 0x70451f87cd0f46 0x9a413181310f9a) (w 0x28bc3e741318462 0xd4452487cd0a2a 0x16343e581310496 0x1e8c16c84bb0f8a)) (q (w 0x1cd43c687750462 0x2332098c14f0f8e 0x10fc35e858b042a 0xa441e287c702ae) (w 0xc7c14788b50532 0x21ec31186a5063a 0xb0c30e86170bb2 0x1edc09886f301e2))))) (q (q (q (q (w 0x1e8c16c82310eea 0x1d52098c5330f1a 0x98e3ba86d513e6 0x1c3c131804f0261) (w 0xf411887a305b2 0xf63c680890f1a 0x7fa027c0cd0b55 0xc4401e4089836e)) (q (w 0x40c2358878807b 0xf6181803c8263 0x290a0dbc5150f99 0xbec39b4267843a) (w 0x13b43e743c585f2 0xe7443f83208977 0x143429744f7842a 0x151a287ca4309f3))) (q (q (w 0x40c31188871456 0x124414787c50642 0x2ec2d2827308ca 0x80410c87370ad2) (w 0xeba05dc267078a 0x1aa139c3cd06f6 0x270a03fc1e500fe 0x155614788b509c2)) (q (w 0x1f54352c2670789 0x158430f87d28eab 0x12443aa85a50a9a 0x1ad441488210f8a) (w 0x1f1c19086230c4e 0x1d5610082970faa 0x7742b482670e6d 0x1a9635285a70b4a)))) (q (q (q (w 0x1d563ea87550936 0x1ad453e483f8eea 0xb5c07883190c46 0x1c3c100883f0de6) (w 0x27d218cc775052e 0x20fe16b82970cde 0x29f435a86231409 0x1e3405d8a4290cb)) (q (w 0x1c3c3d1803d0faa 0x239c01b88f08177 0x16841c483430a22 0x136c08440378f96) (w 0x158429e87d30afa 0x117c1dc80370a9a 0x3bc08187c508c2 0xb140308088806f))) (q (q (w 0x22630b86b50256 0x40c01b84910f89 0x188c31388290112 0x62c17d87a3063a) (w 0x13a44e14037878a 0xf1401b828f116a 0x117c29e84d2806f 0x22407781030f8a)) (q (w 0x1cdc2be818b09b6 0x15342b085690fa6 0x32413945118b4a 0x40c410845113c6) (w 0x12ac25687c506ae 0x14442328491093e 0x1ad4443882910f6 0xc7431186270c52))))))) (q (q (q (q (q (w 0x143c29987cb0f92 0x1694220849e84e7 0xa3c45a85610b12 0x1dd43e5803704e6) (w 0x13bc29840378f46 0x9ce3e5850b0686 0x15a4277c7371486 0x14462d285a70ace)) (q (w 0x4ac256808314a5 0x18ac2f286670642 0x290a041c661110e 0x22d229ec5990a5e) (w 0x1014041828f0b12 0x151c1d0899d08a2 0x12443e281030a7a 0xb44287851108ca))) (q (q (w 0xde53c87a3006e 0x3bc08184610f89 0x1e3405d80368107 0xde01e87d50e1e) (w 0x2ee3ba87550e1d 0x1840ff80590389 0x1ad404488610106 0xf14502818b0c46)) (q (w 0x1f543c682d105f6 0x20e3ba86d5007a 0x20c287c50f0a21 0x27cc05d803d0faa) (w 0x1e3401e86d50e1e 0xe8443685408107 0x231433384510956 0x40c41085df0d6a)))) (q (q (q (w 0x124424d87c50f8e 0xdc4f9808308ca 0x1f5438787a30f1a 0x25740ae4037807a) (w 0x149c1cb89c30696 0x16bc2e2807f045e 0x9ac06480cd008a 0x151c4c7812b058a)) (q (w 0x248435a86170b4a 0xc7c39b86230ad2 0xb5c39a87b704ce 0x1c3c37980f10f46) (w 0x1dd41f781f70402 0x1e3401b803d0faa 0x2ee236838a8107 0xd0c0aec4e30a61))) (q (q (w 0x2ea117c7cb0a16 0xee431187c5110e 0x1f3c2aa822f063a 0x151c2d083a1036e) (w 0x47a05dc7a305ae 0x172445e80af08f2 0x33411980450b56 0x4ac16182c50192)) (q (w 0x1ad430b85d7131e 0x106c20b86230c4a 0x1f4c45a889d063a 0x1edc05d854d0ac2) (w 0xb5c3ba87350f92 0x2ee07280f10f46 0x1f3c285843d0965 0x8be3e585a1036e))))) (q (q (q (w 0x1f4c45a89d51139 0x1f1c117854d0ac2 0x1bcc3d182d70176 0x20c3c6803d0faa) (w 0x69a041c70f006e 0x1af444e808109ba 0xcdc1ea83db0a2a 0x171405781c300fe)) (q (w 0x172433b85b30bfa 0x7342d585b70b5e 0x9e4022823304ee 0x48408f80c9019a) (w 0x263c09582c3058a 0x189c35a86170bae 0x1edc18f86230c4a 0xb5c0f287350f92))) (w 0x1e8c3ba820101e2 0x3fc4650e1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948714),(15,1425454),(21,15167774855),(22,986404330495336599),(23,8966167083895043580058),(24,9187564040474582171816),(25,747680011046158471),(27,40379641283047197948538549767498866774),(30,7896044233145682206806),(37,2332739577028116335812482997698594),(39,963137299869344482792256454666),(40,2066283061724846432270),(41,13557391499),(43,1139544311153000629),(59,1302663),(63,300845173101670155778068519615644534284312),(65,330791018757947352051214058528147894378582),(68,1022591671642895207076158758938),(72,12618090910408166268950),(73,3394610782210705539086),(85,9335174030106943537182),(86,1139547610761887925),(90,14564114486),(91,1585333595798167632),(94,73752592536779443454320793),(109,12618090910408166268998),(110,14429675667),(122,12617969311018801094687),(131,9150666049830000468166),(132,127558516859049),(137,136905573720233),(151,27808651491856696255627278),(152,37782510941179011878084630),(153,8892375604000712196296),(154,1139544862251253964),(155,37783396492986989851140125),(156,37783396492985339442855992),(157,139103322202328),(174,16174882992),(179,29922832695026112912244742),(180,91819019944070),(181,8412526040113959207050),(182,98416089710726),(183,124804368777350),(185,14905419600110310195234),(186,99515601338502),(187,1116998273120780440),(192,23757406307),(196,1324083581899038726),(202,819750800968704134),(210,100067437764751),(217,136905573990569),(219,14362222678),(225,10994736874783114616842),(226,102266125508746),(257,122105197422654854925770786),(258,37783396492985339442847800),(261,37783396492985339442847769),(263,123616834470152191827386402),(282,4464634536726975152184),(286,282280554205729115229634494482),(287,11289920815357093109778),(288,1121529911972389045),(290,15168102535),(293,837769598330101906),(294,1089973376620331187),(295,134704335896755),(296,1089973376620322962),(301,25942769225122153660684405521167855167062856146970),(302,14020966716625669070901),(305,529893348547132766998086696991),(313,626470506403754778325362745430),(323,1026919683100868776),(324,132503433453703),(325,36574286124867380446683161),(335,1441187618846318617),(348,3449203),(349,3383667),(373,1094493471136882835),(376,1139544860908806301),(378,93696068076206599713513494),(394,1080959577744744497),(396,2709831853571082358954767767955136454525657110),(397,8966135553199758000274),(401,2535581007851665260734022372622370),(402,14832820429),(403,1292583676697788442),(404,14698602701),(410,16617053857906804222948496783695994914),(412,14794739153262386675778),(419,179225227747334),(424,1094495670428213395),(435,11437373169657520111647),(440,1486246156249423882),(450,136904365695145),(453,12765561280206010277917),(455,138554640236685),(456,27506309415048039130251290),(468,139104932995277),(470,7708172341677700124820318760296474),(471,282280555275775397087943393298),(472,12470512453668838203410),(474,15570755719),(475,8412683687543608770707),(482,9335016375532414804054),(483,1089992620221554834),(484,4612122915974116999197),(495,76473524235186243397812378),(496,133605831123122),(499,819754099772031030),(504,299616249518986732073845473305),(508,1288077325875011598),(509,972895730300936330),(510,9150404751430072582169),(530,1121521666105204940),(532,8412728729038447386839),(538,76473745650163272316977352),(539,224305204486150),(542,1026944424662892697),(550,132506990387373),(551,1441187618846277661),(556,1288079523287638030),(557,120960977551507),(574,2515266406971510306941989988876316),(580,1139536064883155144),(586,1026944424931295389),(588,125358554316999),(591,1139536064882999453),(592,4464634531228745654297),(600,14020088505352482938909),(603,1982691),(604,136355885326525),(605,9187528005079620517974),(609,124806650757288),(623,1621357445551554600),(629,9150422813659485626426),(631,626469296629375911514107904086),(632,1117024664151195814),(635,4169401060404111015953),(636,139104395591853),(641,120960977616923),(642,37783211917454912755327005),(643,14020088496555383291949),(644,13429734148749316948012),(647,76473524199154696525840470),(649,138554640236747),(676,1139544860908757149),(682,626471111014238527234912206905),(685,13724918087124272185396),(686,13724936101522781667380),(687,13724936103172250435636),(695,9335156008563756302517),(696,76473708765689468830515373),(697,8264979100320718872634),(698,76171514204273961640632536),(699,9298276039463032750258),(705,37782916774043986845720624),(725,14351864145614343323654),(726,1860017436120989718),(727,14499438098204019736582),(728,14647012050793696149510),(729,14315123789751604543522),(730,2312442300355490579888528234397714),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,3449143),(735,3514655),(736,3547451),(737,10134601863),(743,3449113),(744,3514649),(745,3547417),(747,3416349),(748,3514653),(749,14631510217),(750,9335079442422825541786),(753,9150593972441799458873),(754,3547423),(755,14499591230488700059682),(756,14647165183078376472610),(757,14794739135668052885538),(758,14499591248083033849922),(759,3187043),(760,1139547611231617208),(761,247603725590029680316829155334),(762,12618861024295111614486),(764,12214738998),(765,2150183021712667094620374800023562),(767,2711851),(768,2271877479334687806636249575604240),(770,3186995),(771,12214255663),(772,11326598117525976858630),(773,2892087),(775,3209985700644520189966),(777,3547447),(778,11548112178695171801122),(779,3383611),(780,3416379),(783,13872496542762679066649),(784,711649014735487006),(789,3547457),(790,14497276039),(791,2028448957264014187361744988487686),(792,3318099),(793,3318105),(794,14942313105852063088706),(795,1080944184179867760),(796,15052993570294320398402),(797,702641815480746012),(800,1008925627905581208),(802,3187027),(804,1116972981198831736),(806,3383639),(808,34760196396652087829258262),(809,3514711),(811,1292566082363998234),(812,123615100291544634567647238),(813,2842911),(814,117269494144196338226946082),(815,3514715),(817,4612208489316651565116),(818,163421989087055435124835434502),(822,1589839395187032124),(823,157784281153592),(825,1441187618846343197),(830,2271899778577775211286597128749090),(832,4611978784841981575194),(833,1860050425496748082),(834,3416435),(835,7084382987553988771984),(841,1562881569164107836),(844,13651540937295543025707),(845,1026944424595751069),(848,9150404799260976144438),(849,1292599620488855608),(850,626471110239475267892304650326),(851,3579082729848245289016),(852,10551947485560401289245),(854,29319808829428677921341469),(856,4612208495362153349176),(858,3383583),(869,9335079442422691332250),(884,14698463371),(885,68311614263863674535338006),(897,8966144560948835467414),(898,1008889886528970839),(907,1067447679351627914),(913,132506990272655),(914,3579078226249758515226),(916,819735405792378934),(918,837749804301860922),(920,864771402066083904),(923,963869287847886934),(925,981864992377716826),(927,1008886590141939808),(928,7822338331537795268742),(930,16711958729),(932,14631493836),(935,14631403718),(936,1134987379708313724),(937,2398346977998698528794),(942,1622031),(943,14832738502),(944,133605831155925),(945,470969905621178990970151087914569603039238),(946,34759975017706603835285526),(947,11585037204685372932122),(948,792356585627828945952193339446),(949,2398324453952576495638),(950,98416425255046),(970,837768498281513018),(981,864790096045736000),(1011,1008905284121591904),(1023,1116991675178483832),(1035,2629919),(1036,176473696845846),(1037,11437373169657520209951),(1038,157784281153584),(1039,9150666047626010296409),(1040,1288079525166702614),(1041,13557424273),(1042,136905372336297),(1043,157784281120816),(1044,3449209),(1045,3088705),(1046,4464634540573453647920),(1047,1026940026482163865),(1048,3247018815222519611406),(1049,4464634536726706651192),(1050,2892063),(1051,194065882857486),(1052,3088695),(1053,1585335794821455960),(1054,3579064711049407315990),(1055,2398342472198906945561),(1056,1089992070801309901),(1057,14020088509751536091179),(1058,9150666049830000328902),(1059,1094495670428688586),(1060,14497276051),(1061,1026937276897755275),(1062,1950108670390165518),(1063,8855419025868775497821),(1064,10551947485560669921311),(1065,8855139778499468304443),(1066,1163335),(1067,1585329197751664657),(1068,1288079525166702606),(1069,1094477525801844870),(1070,11437526296992653131814),(1071,11806479192865622130736),(1072,1288059732078305294),(1073,2629947),(1074,2398346975798534291481),(1075,891808394335355014),(1076,8154325639884241059904),(1077,12876277769596593307714),(1078,1139547611231568050),(1079,2398346971950243561486),(1080,37783396492990289057349692),(1081,4612172460519632535612),(1082,118211594018951),(1084,3579082725447916797974),(1085,3514721),(1086,2892097),(1088,1896046233139855382),(1089,8966135548799832473746),(1090,1094498968963571890),(1091,3383643),(1092,190771777732696),(1093,2842939),(1094,2580767),(1095,68915413320611904489603206),(1096,1761482),(1097,1139536065151606984),(1098,139102919434394),(1099,1094495120471548102),(1100,3579082729848245289008),(1101,3383607),(1102,4464634531777360658488),(1103,2629943),(1104,73450582456316567458594962),(1105,1017931725500956806),(1106,2810167),(1107,1292563883072208918),(1108,16980418780),(1109,3449175),(1110,2810143),(1111,3247018808627060531226),(1112,3088727),(1113,2547999),(1114,9150548936445525671993),(1115,1117027414004408500),(1116,9150593984536427307062),(1117,3416445),(1118,14315123807345938333762),(1119,16980418748),(1120,1621353595046060072),(1121,1139547611231699122),(1122,3416411),(1123,14564270246),(1124,127556637827241),(1125,1139547611231748312),(1126,1121524414682103894),(1127,139104395829424),(1128,15168364710),(1129,132504440135849),(1130,3247018808625449844750),(1131,1026938926769209543),(1132,120960977617035),(1133,16107421726),(1134,1134992872366907451),(1135,111829918476942290041921591),(1136,1134992875118403645),(1137,2398328957551734079502),(1138,16174620839),(1139,132505715417264),(1140,1966254),(1141,11437499272096421175334),(1142,15033172015),(1143,15033811040),(1145,1163399),(1146,138554371571884),(1148,1445688469694595098),(1149,16616688732438838669006218255830958086),(1150,2028404384168011861222355525255174),(1151,1693481561117065272),(1152,13872496542212319518776),(1153,1441218405574565936),(1154,1876183),(1155,1761422),(1156,1116998267818156087),(1157,15571017894),(1158,1116976274834137143),(1159,136905372745894),(1160,9150422825756194070571),(1161,11585118260682304167978),(1162,103674724075314193145274424),(1163,7084261359569871495198),(1164,2398346976349900914710),(1165,1139531664621740211),(1166,139100838338653),(1167,1094495670428459155),(1168,139104060407989),(1169,11585073225236054728730),(1170,1103514963975757970),(1171,16175169737),(1172,1139536065151606983),(1173,16175136817),(1174,139104597278893),(1175,8855274911783164182555),(1176,120406858768467),(1177,1693481561116835896),(1178,9335169527061703000269),(1179,1117015867454570701),(1180,9150449786876590481433),(1181,1646734),(1182,8412728725739308417174),(1183,123709488177302),(1184,1094495120404332698),(1185,810742502202261534),(1186,7084252354570109820987),(1187,118211594215559),(1188,1026942225639629000),(1189,13557424287),(1190,14430060745),(1191,120410617782426),(1193,1026944424662982860),(1194,7084401006900703273116),(1195,16174620721),(1196,1139547611231781052),(1197,1121521666642092236),(1199,1026944424931451080),(1200,32039338462675541940060166),(1201,1139544862250991788),(1202,1121528813937426601),(1203,138554640236748),(1204,1139547611097399465),(1205,1139544861244612796),(1206,136905372827824),(1207,60149298811020685395771418),(1208,1121523863249158325),(1209,157786428899416),(1210,3579082729845963309078),(1211,1288077324264357913),(1212,3394610777814538117142),(1213,72845344711148879408013368),(1214,1292583126337929242),(1215,1292566082363932698),(1216,788216806007496734),(1217,1135044011470127325),(1218,16712081584),(1219,16174678121),(1220,16174096433),(1221,13873036977466138624049),(1222,113650834045416353091297305),(1223,1288061931101593622),(1224,11745288327),(1225,14430126230),(1226,12765709902292852490266),(1227,891808394939449488),(1228,13557260427),(1229,1269899),(1230,3579082731499056414746),(1231,9150566931049000927325),(1232,11437499272096421175318),(1233,1396214294534086678),(1234,1292563883072307222),(1235,2066283061724846440470),(1236,132506319249577),(1237,1121521114201645228),(1238,193528878342232),(1239,34758794281953104282992662),(1240,136903694557337),(1241,98967590600810),(1242,981870484633411611),(1243,68008497531913405362946182),(1244,1654855),(1245,1654919),(1246,3039519),(1247,1585329197751697425),(1248,1288077325875011610),(1249,1139547611231748280),(1250,2515308503280075497729613917339700),(1251,10588976081698453446681),(1252,12482723887),(1253,136904365760681),(1254,963853886832238615),(1255,819750800968704143),(1256,3579082731499056414794),(1257,15168036999),(1258,15101296729),(1259,136905574195416),(1260,67707889381477186628796509),(1261,16175169641),(1262,1139547611231781084),(1263,1711502556964552764),(1264,616561847416868611005405929655),(1265,12765561280205473407007),(1266,7047012391),(1267,10551947470166701629457),(1268,711654509138894875),(1269,1121530461929537689),(1270,91819019985034),(1271,76473561182720885954093260),(1272,6862891406993494630427),(1273,963870386016215063),(1274,10551803352778528759833),(1275,9187563984943204278332),(1276,9335151509363786260680),(1277,14497276114),(1278,16712081644),(1279,123617277192009961460531234),(1280,4612172457219889520669),(1281,1121529914053034197),(1282,1441187618913443865),(1283,710595718614070529746301829142),(1285,4464580488581832179760),(1286,8892393559566422908984),(1287,1540347076943732758),(1288,76473450412173454153728144),(1289,2271899778577775247328590166507581),(1290,277330306792363168098576302114),(1291,581647),(1292,2398328957001978265617),(1293,7626953570371634206016490371997718),(1294,10589516532345838510105),(1295,16711983320),(1296,9335169527061367455961),(1297,1878069771875745884),(1298,1089990971088363721),(1299,132506319397062),(1300,132506319511753),(1302,127556637876393),(1303,16913408201),(1304,846853145309220565352855535686),(1305,1085485721790783671),(1306,1819479540909793286),(1307,9150688561780017922200),(1308,1139540462862295195),(1309,29319845722916825340444701),(1310,4340886311299181632979644197363738),(1312,777500098112323837167787278395),(1313,16107880534),(1314,1666447868389384242),(1315,1139541012215341142),(1316,1026942225773822109),(1317,122408351372412926619615298),(1318,1139544862318362829),(1319,1855551770315939888),(1320,123315045737123898500644930),(1321,963856642188427280),(1322,1121521666105114777),(1323,1121523865061171353),(1324,1441220604597854264),(1325,123617129618052973334986786),(1326,12766061180315008196639),(1327,1441220604597854256),(1328,1187975),(1329,1139547610493149365),(1330,1139544860908806325),(1331,247603725590029680316829155351),(1332,1139540462862180509),(1336,1094498968963268755),(1337,14698004619),(1338,9187563984943204278331),(1339,14698029195),(1341,963137300016918435382201303046),(1342,1288059732078313497),(1343,130306826453197),(1344,76473745663674071132086487),(1345,1139544862318100653),(1346,626472924476876542457211945160),(1347,136905574195384),(1348,1121530462734844057),(1352,15571108055),(1354,8412701696994047139994),(1355,12619041168280206852168),(1357,113650833504979999760326712),(1360,517249969341432039186687935647780430217282),(1362,136905372655821),(1363,9298280541963282972876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568861,get4 s2568861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c05783d50955 0x1f142d584850b92 0x324066803f0466 0xb0c1c58121023e) (w 0x175c43d898f0256 0x18a435a8617110e 0x155418e86230c4a 0x151c1d081b70f9e)) (q (w 0xb5c3ba87350f6e 0x119407280f10f46 0x1cdc02d81e28103 0x175c0fc818b0242) (w 0xc7431186250112 0x15a425c8599116a 0x1e8c16b80810ac2 0x20c03f846501e2))) (q (q (w 0x1c3c01e87d501ca 0x16e3c680370de6 0x1bcc02d883f0da9 0x1e8c3ba878d006e) (w 0xf442af40378e1e 0xb442d287d480b7 0x26840ce8a6680ff 0x1f4c45a857d10ba)) (q (w 0x1f4411c87350f92 0x1e8c16982d50eea 0x134c0db88cc8103 0x4aa041c4b50306) (w 0x59c07f82c7008a 0xa54057c0c9019a 0x20404188eb0506 0x20a403f854d0a6e)))) (q (q (q (w 0x1ad444d86170576 0x1f4411c86230c4e 0x1e8c16982d50eea 0x20c057828280ff) (w 0x226c30b82bb0a6e 0x20e3e882390d6a 0x1af4057c40510ad 0x6c410d87cf0b16)) (q (w 0x290a05dc7c7043a 0x2ec39b411f8432 0x15b40418667023e 0x22d414a85a50a9a) (w 0x1dd403f8321051e 0xb4410087d503ca 0x1fe3d182d305aa 0x1f32041c70f029e))) (q (q (w 0x40c3e2845f0d32 0xb0c05dc2c101de 0xc7c31186170576 0x1c3c3d180830402) (w 0x20e3ba87d10472 0xf142cd84ed0a55 0xaec05d8088823f 0x2263e882390c2e)) (q (w 0x22d42c381b70975 0x224311831d051e 0x1dd42d283c50316 0x117c3e240898f46) (w 0x14e407781030742 0x2ee30b82bb0586 0x169c27c82730e6d 0x15ac0db87cf023e))))) (q (q (q (q (w 0x188c18e88b50ada 0x1f54044854d0176 0x1f4411c87a3007a 0x1a0a044c78d0eea) (w 0x15f433a86950302 0x22d41908523041e 0x1e8c39a87c90fa6 0x14540c040bb8a2a)) (q (w 0x16cc13985ef0f9e 0x15b42b58737032e 0xaec41485370102 0x1f2431186271136) (w 0x1f4411c81e50e6a 0x1e8c16982d50eea 0x6642f940818a9a 0x8e442e89a1003a))) (q (q (w 0x15f200ec2d305aa 0x7444d8695130e 0x22d405d83210f9e 0x8e439a87c90fa6) (w 0x1e8c16987750fa2 0x7616885a50a9a 0x742b6856b09dd 0x16942d38a470102)) (q (w 0x7943c6808905a2 0x162a00ec03d0faa 0xad428584ed14aa 0x1e34041801c8103) (w 0x7601b870f007a 0x12bc28585250f9d 0x16243e3840514aa 0x2ee3e585a11512)))) (q (q (q (w 0x18c3e68515042d 0x71c2f481670c06 0x1cd43e485a705fa 0x2042868736823f) (w 0x19d40c040818f96 0x2043e78515041e 0x15342b68537023e 0xa4406480cd0176)) (q (w 0x4ac14788b5052a 0x1f2418e831f131e 0xf43ea81e50e6a 0x188c30d82b910f6) (w 0xb0c30e85bf0c2e 0x3c43ba87d10472 0x1e343d186f305ae 0xdc387801d023f))) (q (q (w 0x1bcc3528082803b 0x188c30b82c301e2 0x1e8c3ea8201063e 0xbe412540838e1e) (w 0x40c3e2850f06a2 0xc7431186170586 0xf43ea878d116a 0x290a0b3c2310f46)) (q (w 0x27742d282f90102 0x1f5404481670ac2 0x158405d4081807a 0xc7418f828f116a) (w 0x187430b887b0c46 0x1bcc08f80f10586 0x1f543c680830102 0x8c438787a3007a)))))) (q (q (q (q (q (w 0x99448d4081803a 0x16a40a587168107 0x2640bd8269024a 0x94412680090146) (w 0x52c0f087168113 0x240518099024a 0x169c29f824f1106 0xb5c37980890b4a)) (q (w 0x1e3400e808105a2 0x763d1803d0faa 0x8c411c80370fa1 0x1c3a01bc7750f1a) (w 0x195c4fa408184c6 0x1534522408981e2 0x1a143e2896b08be 0x28f430680ef0206))) (q (q (w 0xc643e8807f1342 0xa5c38789f30faa 0x20416887750daa 0x143c3ea407f8f46) (w 0x1fc3d1808105a2 0x1e3401e8037003a 0x1f142818a3c80ff 0xe8430885bf1042)) (q (w 0x1834342854d0a72 0x1e343ba89f31342 0xb4403f87d10b4a 0x7436a82970102) (w 0x1e8c01e87d50eea 0x18ba00ec0370e1e 0x11c03fc3cd06f6 0x12ac25680c9019a)))) (q (q (q (w 0x208442c89e308a2 0x18742df865f10f6 0xd5c3e381030586 0x124424f849b0f8a) (w 0x1cd43e587c90f6e 0x23e2040c4650e1e 0xfc2d5409981e2 0x263c09580c9019a)) (q (w 0x4840e985b301e2 0xb0c30e85d90b7e 0xc7c18e82950522 0x1dd439a87c90f6e) (w 0x26407884650f46 0x1c3c3ba80810de6 0x334022807e807f 0x114425584ad0192))) (q (q (w 0x4a409582c713c6 0x1ad430b888710f6 0x1fe08186230c52 0x11c163888b13c5) (w 0x32406685ab008a 0x11e08181290256 0x114425583a50841 0x177c35a88c50cce)) (q (w 0x18cc2f887d1008e 0xa5422085b302e6 0x1edc14788b50532 0x3943ba87350f92) (w 0x2063d1810306ae 0x11c2d9821114a5 0x11e39a87c90f6e 0x83c3218211073d))))) (q (q (q (q (w 0x18d431c85ed02e6 0x12ac25683cd06f6 0x231433389e308a2 0xc8402385df0d6a) (w 0x1f1c081807f0102 0x127c24d87c506ae 0xb5c16986f30922 0x1f243db803f05aa)) (q (w 0x1e8c3ba87350f96 0xcd201fc4650e1e 0x9ec25582d5079a 0xa7c190837b08a2) (w 0x23142de8667140a 0x178435a807f10f2 0x40c41089790bbe 0x126c3e283570f8e))) (q (q (w 0x1f243db8491093e 0xa5c23287350f96 0x1bcc16b8088808f 0xfc36a89f3008e) (w 0x1dd43c68037003a 0x1c3c3d1803d0faa 0x15842d2401d8622 0x188c30b8922806f)) (q (w 0x76181801c807b 0x1d6c01fc5190f99 0x9f200ec01d008f 0x29ea03fc29b030a) (w 0x324027408181f6 0x61c0c288fa809f 0x602044c1b9037a 0x2ee2d980998bde)))) (q (q (q (w 0x14ea064c50b0685 0x1a440c0853700b6 0x16e2d985bb0bde 0x1692072c0a70495) (w 0x27cc387411f8ace 0xb0404a823c82cf 0xc343ad4181858a 0xda424f4185803a)) (q (w 0x61e2f889c3006e 0x15f42c083d30ab9 0x6de2b68962834f 0x29c201fc03f0309) (w 0x25cc4f34185848e 0xa6418e41b988d6 0x74e14c86ec837b 0x1f8a0f1c609047d))) (q (q (w 0x15fa0fcc81508d6 0x85e34a831d0b1e 0xd9a10dc4db0d45 0x1394298422f9166) (w 0x1be428a86fa847b 0x16c42ea81048497 0x93e28c8806820b 0x1fa4128c5150fd5)) (q (w 0x99e40b812a84c7 0x9ce195832f07ed 0x2560b2809503c5 0xc820f1c5150fbd) (w 0x1c6213bc2950422 0x146400f42798a32 0x3444d289c084f7 0x188c06885ac853f))))))) (q (q (q (q (q (q (w 0xc66033886e8573 0x25b2195c64d01e9 0xfe219ac1df03b6 0x14543d7438b92e6) (w 0xe9613d87ac873f 0xc621e2c5150fd1 0xc0c00f4319840e 0xf4e20684aa87a3)) (q (w 0xea1eac5f90f01 0x3cc4ba403b86d6 0xe74206880c86d7 0x135a1f7c4ad0956) (w 0xe2c05a441789d2 0x14643d6438b880a 0xf8c1b484448837 0x19421b4c5890b0e))) (q (q (w 0x8a4298442188d6 0x145436f444589da 0xff436644b98dba 0x24e436843fd921a) (w 0x31c36444bb921a 0x5aa26ec3ed13e6 0xac42c4416b8016 0x11b44b944ef8ada)) (q (w 0xd1406d45038d52 0xdae236836a8a1f 0x144636382990d6d 0x148e37d82e9101d) (w 0x149e37d80f30fbd 0x14e623c84750c71 0x14f614181ed058d 0x188c16281e7063d)))) (q (q (q (w 0x79e2ef86b50c32 0x150620682990d4d 0x21640f581ef0d01 0x155616c810303ce) (w 0x7ac0f7c1ef0ea5 0x15f60f3812b0abf 0x130626084bd0af5 0x162a2ccc2d703cd)) (q (w 0x3443bb459b89c2 0xe0c50945a98f8a 0xd9a2c8c5910b2a 0x22022d6c321113e) (w 0x1d422e2c5e103d2 0x64c01945d588d6 0xce01a80d700de 0x201a01ac1030edd))) (q (q (w 0x8a411e40d79222 0xac42b285888327 0xa6420685808bb3 0x74e0e986fc8bd3) (w 0xf9e1f382990ffd 0xad615a84e90b0d 0x2c003800d0c6d 0x202423587dc8bdf)) (q (w 0xa9e30a82a68be7 0x18ba2fcc5650b0d 0x53437c43a38746 0x180e078812a8bfb) (w 0x1e5c38c89e70d81 0x185611184c28c13 0x186e0bd82f312c5 0x1f7218dc2870635))))) (q (q (q (q (w 0x16f429e46098c12 0x14f62ef85e10c32 0xc6e00684c30635 0x3400580070e75) (w 0x17be3fb85ee8c67 0x4b2319c7db0c65 0xd1c1fa464380ce 0x195e14388c28ca3)) (q (w 0x1d2444883890a5d 0x1002115c22b0cc3 0x7944744401820e 0x19de03088368ceb) (w 0x5ba224c33f0891 0x201a340c0df01c2 0x241420046838a2a 0xb44484401869e))) (q (q (w 0x41c42289fb144a 0xb6278834f120a 0x223a278c4c509a1 0x1e3a348c00b000e) (w 0x89c11e45738ae6 0x1a6628c86dc844f 0x1a8e0c681b109a5 0x1a9636f840f0f9d)) (q (w 0x3a353c7050f99 0x1ec4c046bd8a32 0xbe262802e8dab 0x27ba26ec27509b9) (w 0x5ec2b844938926 0x12fe25f867c8ae3 0x23ea044c1650111 0x159c249416582ca)))) (q (q (q (w 0x5ae0ec816a8927 0x1e3233ec0f90e49 0x105436e44eb89d6 0x10343c846f38f9a) (w 0xc3400f47058f1a 0x1fbc20687d48e1f 0x1c9603386c08e2f 0x234420081ad0059)) (q (w 0x3c4161402d9522 0x1faa200c2e1035b 0x1cd640687cf081a 0x1c4239bc7050f39) (w 0xc8a39dc9e9136a 0x2a52191c7430f76 0x20a454d410d821a 0x1d56338866b0c56))) (q (q (w 0x12bc29285211415 0x124422f45218eaa 0x14e02c80528eab 0x216202cc13d0db9) (w 0x167c297475b92fa 0x1dd61008a5e8b3f 0x1e363da847b0de1 0x152a3d1c06108b1)) (q (w 0xd0a2a5c0a3014a 0xeac1d147c587ba 0xeae1b9895a8747 0x24f23e4c055072d) (w 0x25aa1dbc93f076e 0x28840bd81df116e 0x131c29447cb890a 0x170416244c5898a)))))) (q (q (q (q (q (w 0x41e27881068fa7 0x21241fd816f11a1 0xdcc4a943fb869e 0x59e26e816689e3) (w 0x6523eac0bf1325 0xdb447281f3004a 0x96271853109ae 0x1f6e44883870e91)) (q (w 0x5ba191c4ff0645 0x235c44b44ff80ee 0x20fe2628aa6906f 0x138426981a91049) (w 0x12ec3b840318062 0x12ee14e86dc8353 0x196c228c10308a1 0x1554387465b9042))) (q (q (w 0x21162b289d68aab 0x7a3e9c7d30d5d 0x22244f148498622 0x78e0f187dc90ef) (w 0x16ca43fc8a70251 0x19bc4c748818542 0x1464401466f85ae 0x214e42987ae9113)) (q (w 0x222e3cb85150f31 0x13620c5c18b082d 0x195a0c8c3550322 0x60c0ff44178986) (w 0x4b4140820100c2 0x18ac2f286130642 0x223e1fc871c8caf 0x1c1a44bc8a91509)))) (q (q (q (w 0xfda0b3c9f302ce 0x20844f848a7915a 0x9b415b48ad8252 0x216440b8a589167) (w 0x188c35a898e916b 0x3c4133844e916f 0x1b6036839684cf 0x38a227c09b0249)) (q (w 0x18ba071c0030012 0x18ba466c3cf012e 0x264a1ecc3d9011a 0x1434226462f877e) (w 0x235e2b589d6889b 0x7764fe81dd1309 0x23c604085bf0251 0x304073808d0251))) (q (q (w 0x20a44ed8580811b 0x1a3c2ae40c18c4e 0x23de28c88048abb 0x136247cc19913fd) (w 0x3c414f418f831e 0x8e414f48fb8472 0x57e222815e920b 0x1152222c65301b5)) (q (w 0x53c372490d874e 0x246e494874e9223 0x11fe209886b08fd 0x113e085844f08bd) (w 0xb12435c087072d 0x6a20e7c1d7039e 0x143453441a987fa 0x1d6e081875a83af))))) (q (q (q (q (w 0x1c28587450e81 0x27f4261800d0016 0x25a4264856d03ba 0x1692264c9d711ae) (w 0xeec1f548d78912 0x1bda137c26f02ea 0xfae3d387910ce6 0x70e1b885ff0385)) (q (w 0x11540e5804d06fa 0x197c16382c308a2 0x14ec34586890b82 0xc2400f404d8206) (w 0xdc613589708397 0x162a228c2af0bf1 0x17c222ac5851166 0xdcc24c45f994aa))) (q (q (w 0x6da24cc395072e 0x68c50a41b782f6 0x76184801c8bff 0x14a410084db1059) (w 0x6941cb465f8a5e 0x11a459c4d5105b 0x239c064401d803a 0x151c0d783dd0a56)) (q (w 0x158427689c31196 0x165c2798452808f 0x101c20586388193 0x188c34a898c8a57) (w 0x24a64a984b28c73 0x4c0e8825f11f9 0xc8404680e70342 0x22020d0c12d01d2)))) (q (q (q (w 0xc7c18e820d0422 0xe641cd88bc84bf 0xe5c1b289489103 0x3ac01c48fd872a) (w 0xe5c0d580850046 0xd2c2c5836d09ae 0xc72011c43b09ce 0x206418e40398342)) (q (w 0x37c0708636810b 0x3ae1d389c681c3 0x68640484710df1 0x36c1fa85a90e21) (w 0x1e7414c878881b7 0xdb644787828357 0x20663ef81030f31 0x186445d88430581))) (q (q (w 0x100644684009087 0x223e1fa88a51341 0x227c52c4939818e 0x1c4483489f9342) (w 0x14c0ec81c4927b 0xf341d8405383fe 0x166a0ecc3f507ee 0x23dc00f41ff8566)) (q (w 0x1f4247bc311079b 0x2144030893f920e 0x254647b871d10b2 0x14a4aec5151009) (w 0x14c42978397099e 0xf34029c22100e2 0x166a110c95d1016 0xa64370881114aa)))))))) (q (q (q (q (q (q (q (w 0x133e3fd828f052e 0x2042370c0d1127d 0xa6426788130752 0x21bc47182d90ff7) (w 0x204e47b871d0dc2 0x24fe14c89851021 0x136c27081a71021 0x69e2f584d30d1a)) (q (w 0xc7414082d30306 0x16f4311893f14b2 0x4b42f086b51052 0x1c743a587f90dc2) (w 0x804108820d11ee 0x84625b880b1026 0x17ae52f87fb0641 0x23441a281d90fa1))) (q (q (w 0x133c140818309b2 0x19641ca864b06e6 0x254409487e101f6 0x1efc35a889b0c9a) (w 0x23dc38e86e10e96 0x184447885b2899f 0x59418e827f05a6 0x17ac100820d127e)) (q (w 0x1b84267862304ee 0x1efc108806500c6 0x23dc38e874b0ff2 0x4aa108c4b71016) (w 0x69a066c0cd0102 0x296418e820d05a6 0x12dc3a587f90642 0x33432b41a784ee)))) (q (q (q (w 0xb4c34f85b30bca 0xc8418e81a7041a 0x1fe43df8277127e 0x1e0c47b871d0e96) (w 0x23443e840cd861a 0x33431186b506da 0x1840fb81fb03fa 0x9ec18687830422)) (q (w 0x1e6c47b84b7100a 0x884362895d1016 0x1ec418183cc819b 0x52c02f40cd819a) (w 0x30c47141a7889e 0xa5c02841fb852e 0x34445383f883fb 0x88635287ea8423))) (q (q (w 0xdb61548565150d 0x113e156843f0b15 0x103c267c0c707e9 0x12961f484a489b3) (w 0x100a200c401131d 0x17ae1a783c101be 0x12ca346c48d1081 0x24d2362c34311ce)) (q (w 0xe8410846e1891a 0xcf41d986ca8e3b 0x5ae263816a867b 0xece2b383b90a8d) (w 0xcaa036c06d10cd 0x15842a1432b8742 0x124e19f8492898f 0x17ea19ec3410679))))) (q (q (q (q (w 0x12f42ff416382c6 0xe001806c8683 0x2332036c27104dd 0xfb406d426f865e) (w 0x9c619783a281b7 0x4aa023c179008d 0x5e60338207103a 0xe8e3f481590de5)) (q (w 0x130a25ec40d0469 0x2562176c2ef05da 0x1c1a177c5a5071a 0x21f41e94543922e) (w 0x17ee3858713063a 0xb2e165859d08bd 0xae451802b120d 0x167630180f112fd))) (q (q (w 0xa1a02bc2f300ad 0x1f4c2cb42f38106 0x150e2a1871e8bff 0x20320d5c1ab0edd) (w 0x1d2e3c087af0532 0x27723c1c14d0dbd 0x29620efc03703be 0xb64432479b8532)) (q (w 0x1bbc174879e8f63 0x15a42a447bf91ba 0x11841e384628a93 0x7d42668530878f) (w 0x160e16c8582899b 0x295a086c3770219 0xf8c09947d194aa 0xf8e21983fe8267)))) (q (q (q (w 0x21b23e9c21d1049 0x151a3f0c0a50146 0x1f162b480830f8a 0x130c00683e10e81) (w 0x1f140058287000e 0x9740ea85b2800f 0xc7c18e819f0b2e 0x1240e481628017)) (q (w 0x96a006c2c30582 0x1f244a6404986ba 0x142c2d341638692 0x96e24f83430393) (w 0x97627081330ae9 0x12821a4c30d04f5 0xab454443e1874e 0x12861868780855b))) (q (q (w 0x1eb43bf8903100d 0x197e14c865e8aeb 0x1e3c07989e90ddd 0xc9c09440f3936a) (w 0x1d062868926864f 0x6ca3e2c4e71125 0x10fc2cd47c98ac2 0x1fee20a86388ff3)) (q (w 0x20163d98a050dc5 0xfea01ac0350eed 0x18b4448839700aa 0x12b402484aa80ab) (w 0x188c333831f063a 0xb5c2ef86b50bae 0x226c17a83f28093 0x9ac20b42f58c9a)))))) (q (q (q (q (q (w 0xdc2f887c9143e 0x47e24e811e8c5b 0xc9628583250b4d 0xef44a38a330329) (w 0x135c47281f30e92 0xd0c1a684e311ce 0x18520cac8bf064a 0xa7c3894325844e)) (q (w 0xd841ec449d8ef2 0x35406c87308c2b 0x20461de88749017 0xda2316c1df0c59) (w 0x15842fc85f112b6 0xee0da803a86d3 0x1b720dac54f11bd 0x17e63e6871912ee))) (q (q (w 0x1c6a179c8a905e5 0xbba409c6c300ce 0xc3447442ef8ac2 0x1fce28a87f2903b) (w 0x1c6c40c89770dbd 0x207427083b4904b 0x296440b88209083 0x9e01385c290eb)) (q (w 0xbf62d2892d05f9 0x85a2e1c40d0a41 0x85e32a864d0c56 0x147e28f852510e5) (w 0x1eb2439c87d14b1 0x243a43ec6c1042a 0x2342454c6910986 0x2592416c34f105a)))) (q (q (q (w 0x30c41044ed89da 0x23360c188d0917f 0x35e38f831101ad 0x4b409480650101) (w 0x33618480cc91bb 0x30c53e829d1349 0x239e0f885ac91bf 0xa02066c0cd0799)) (q (w 0x1740e143cd853a 0xb1422981cd0082 0x175c30c88c50242 0x17620a84ce8083) (w 0x1784455885507e9 0x11cc44084ae8243 0xb64314889910f6 0x6c446441c394be))) (q (q (w 0xc0418687568363 0x10561cf87ac839b 0x2832239c3490db9 0x198410f86d10352) (w 0x146428a801f0dbe 0x22441b9838908e6 0x1b8c4a984050dba 0x114a239c6db0856)) (q (w 0x11c450080f90d26 0x252c0ad44cf85b2 0xd3c02a45d7843e 0x12cc24287da80ab) (w 0x11ce23980548d27 0x1b6e31687c51195 0x1d5e23384691179 0x20da177c2ef0199))))) (q (q (q (q (w 0x1f16247848b084a 0x246a42ac8850199 0x30c2394881890a 0x2326242845e910b) (w 0x13840188451096d 0x19c2ce44518602 0x23c606186ce8b3b 0x2732436c86d0199)) (q (w 0x1a0c4064885910a 0x220624b888091ef 0x21160ee88451151 0x32646288bb0191) (w 0x1c223e9c7d3003d 0x217e385872110be 0x240e08182d90585 0x67c11c82910019))) (q (q (w 0xef61de80cc801b 0x332121c2430199 0x15a406645658aca 0x15162a280cc8ad3) (w 0x3322a3c5470199 0x14cc25b485b90b6 0x14fe29f80cc896f 0x3322b0c5610199)) (q (w 0xee406645678ace 0xf0e1e180cc8773 0x9321e0c3c10199 0x158c066424d8a66) (w 0x92612480cc8ac7 0x332123c2470199 0x14cc49249179282 0x24964ee80cc9237)))) (q (q (q (w 0x332120c2410199 0x280c06644938926 0x24b654080cc924f 0x24d249fca410199) (w 0x1d8406649358a66 0xbae17580cc8ec3 0x3321a8c3510199 0xf7c06648a19142)) (q (w 0x230e46180cc87bf 0x15c22bbc5770199 0x256406645718a66 0x251e4e180cc9283) (w 0x332441c8830199 0x1c0c066402f805e 0xde01b80cc8e07 0x3322f8c5f10199))) (q (q (w 0x247c0664187830e 0xb6299802c923f 0x1b820c2c1850199 0x14cc3e546e18a66) (w 0x152e2a580cc8f97 0x332423c8470199 0xc6c0664837906e 0x131e26380cc8637)) (q (w 0x332465c8cb0199 0x11c0664897912e 0xdb61b680cc808f 0x332346c5330d19) (w 0x17ac06643b38766 0xf1e29983c68bd7 0x3320efc1df0199 0x105c06647e18fc2))))))) (q (q (q (q (q (q (w 0x15e02b80cc882f 0x3322a4c5490199 0x1c06647c98f92 0x6560ca80cc800f) (w 0x33208fc11f0199 0x14cc12e436986d2 0x14ce31680cc84bb 0x332316c8110199)) (q (w 0x1f1406646db8db6 0x204642280cc8f8b 0x1ae2066c5d90199 0x214c3cc45118a22) (w 0xb841d682c48bb3 0x26821d6c0f908e2 0x253631188459136 0x169c2d2850b0add))) (q (q (w 0x10343f1417f82fe 0x2e4092456f8fae 0x25460ac88848173 0x24da075c0eb12ed) (w 0xcec2244937892e 0x33621f80cc8893 0x72a4acc0b500a9 0x25640b3895d9432)) (q (w 0x29741ca49598e0e 0x22d43118061110e 0x1c1c4ac876f0ed2 0x121c3c387770282) (w 0x54c35b84650936 0x12ca3b4c1a90ee2 0x5543b44959816a 0x53c011876992b2)))) (q (q (q (w 0x1df605a877d0d36 0x1eb23b4c14f0ed1 0x7c28c88070cbe 0x153429782230432) (w 0x76c2cf42238ac2 0x167e28681df1282 0x5f60be87410911 0x14340be844d0b4d)) (q (w 0x197e226857082fb 0x1e4438285030e11 0x9d400e86ef0f1e 0x19cc16b803c8e0b) (w 0x1be43d6879701f2 0x178c1f540f98fba 0x197c28689fc87d7 0x13e40ed85a30446))) (q (q (w 0xc4413d41db8a1a 0x141a27cc7e90447 0x18f42f685e705be 0x6741ad8021068e) (w 0x141e06c873e86b7 0x21542a5809f0e05 0xef44fd454b9142 0x99412645a3816a)) (q (w 0x110e4c284428cbf 0x166c4eb826d1151 0x1152136c21d0432 0x7e43f6445592d2) (w 0x1d0614b84b883f3 0x1454404851f0fd1 0x23fe2a788fe9143 0x25163df89450f69))))) (q (q (q (q (w 0x170a3f9c7f30fed 0x13143f945c38532 0x1fce4588580898b 0x212c1c947f787e6) (w 0x25f20b1c4c502c6 0x5ba425c8210206 0x9ec3ee4027804e 0x256613d87969163)) (q (w 0x1eb43cb85990df1 0x9ec392459984f6 0xc5418f4725803e 0x1c6432186c092c7) (w 0x1c5e38b88148c87 0x1efe4a287bf0f11 0x224a1a1c4c50685 0x13144174893898a))) (q (q (w 0x12262628488905f 0x256a4a2c4c512a5 0x131421e4953898a 0x256e2628982887b) (w 0x10924b2c4c513f1 0x131421a4425898a 0x24b6262892c886b 0x29524b4c4c51491)) (q (w 0x131434d496b898a 0x127e262849e8d37 0xf7a143c4c5050d 0x131436543df898a) (w 0x177626285dc8d97 0x1c0a4a4c4c51291 0x13140c34703898a 0xede26283b6830f)))) (q (q (q (w 0x13c21d5c4c50755 0x131441b44f1898a 0x257e262895e906f 0x235a24ac4c50929) (w 0x131418d48d7898a 0x23f626288fc8637 0x1f42348c4c50d21 0x131420b47d1898a)) (q (w 0x96e262825a882f 0x432099c4c50265 0x131424c410d898a 0x1e26280068933) (w 0x9721b4c4c506d1 0x1314454425d898a 0x1b6e26286da9153 0x1f12362c4c50d89))) (q (q (w 0x131440847c5898a 0x220626288809023 0x152a494c4c51251 0x1314214454b898a) (w 0x9b6262826c8853 0x19ba1e6c0c70799 0x13e438944c581a2 0x25c61d0886c8cdf)) (q (w 0x60c062887f0ef1 0x1d1446386d91356 0x25ac081828f0f8e 0x138454187db0266) (w 0x1fac2648713150e 0x25041c6851509f2 0x1fa43eb8561006e 0x62c15b438d8f22)))))) (q (q (q (q (q (w 0x11041b2827b0606 0x25ac0af44418fd2 0x4cc19a8a4d0fce 0x145427c83030fd6) (w 0x15842c287e904f6 0x9ac2b085850882 0x57c270825082bf 0x1314337415f8fd2)) (q (w 0x161422082af0f4e 0x124424486f709ce 0x15840af8037071a 0x57e15e828f0ef2) (w 0xe04073861501d1 0x9ae13d871884a3 0xeb439d82e10081 0xc2413d42af88e2))) (q (q (w 0xe36181827a866b 0x2a94220c42500a9 0x161616881bc89f3 0x34430ac3110e19) (w 0x14ec344865304e6 0xcc619783310472 0x28144bb82bf1035 0xafc18e466f852e)) (q (w 0xafe3d0881b1382 0x28bc3e187750885 0x2a1c2cd894707ca 0xa643e084e10ff2) (w 0x19bc36982bf051e 0x195431585e50c26 0x88c38680d104e6 0xe343d083ed0662)))) (q (q (q (w 0x9ce19a827b0f16 0xca4030875b0f71 0xcbc196882f072e 0x1f0215fc055069e) (w 0x26141a088290b02 0x8cc100820d0bc2 0x7f40fd88610d76 0xccc399806100e2)) (q (w 0x154202827b0a36 0x1edc15f86d3052e 0x1e8419a878b04e6 0x1edc1a78397071a) (w 0x1eec13d861504e6 0x17432687fa83f7 0xafe215805484e7 0x7ec3de85150f75))) (q (q (w 0xcb613d87ba83f7 0x12ca197c30d0eb1 0xb5c0d643319102 0xcbc0f2832c835b) (w 0x12ca0fdc1fb0ee6 0x209c095432d92be 0x15fc2a98340865f 0x116c08b43338b02)) (q (w 0x25fc094411788c2 0x11a423389c4866b 0x37c317434183f6 0x79413d880881bf) (w 0x20343cd879887cb 0x110e40787af0f02 0x226c1b389070039 0x7c40f583210c46))))) (q (q (q (q (w 0x1714471445b80c2 0x17141fc4467825a 0x116e068845b11c6 0xd74203855b0b21) (w 0x22ec33384ad1076 0x7ec23585df0d6a 0x154e0c3880e86bb 0x156e23285330be5)) (q (w 0x1eba2c8c2d10585 0xd3c08345c592c6 0x154219802c820f 0x1ebc2ec88648c2b) (w 0x1aee38d83030d13 0x19cc3e783e30e95 0x185c2df86231382 0xc0c3d781ad0c3a))) (q (q (w 0x27407786bb0dbe 0x1bec088871b014a 0x4543cc82390216 0x27043e743e38f02) (w 0x79c2af86028da7 0x1bec3cc871b01de 0x4443d781150bb2 0x6f22afc01f0216)) (q (w 0xc0c40687af0bb2 0x1e0408581150fc2 0x13d4162470d861a 0x1c3440782e10b26) (w 0x1ad430c88bb0c46 0x15343c089c10bbe 0x18bc2a3830d0f9e 0x274077880311d2)))) (q (q (q (w 0x44438d80a50146 0x42c37d81150f32 0x29618683e28147 0x8e4068853d1381) (w 0xc0431787810f9e 0x3bc052801f0abe 0x1e64088871b013a 0x60204ec0a3022a)) (q (w 0x170418f831d033e 0xa2c3f540a38c56 0x10142178429101a 0xfa41a182eb08ca) (w 0x27c36f85470a9a 0x117c4a7870301aa 0x23a2052c3c3013a 0xc0c47441118622))) (q (q (w 0x18ac33787af022b 0x60633886130bca 0x12ac0c081110e35 0x117c23286df0d4a) (w 0x1f3c3cc83c3013a 0x25a20c0c781014a 0xfe449780611276 0x16220cfc71b1382)) (q (w 0x1ebc1598369094a 0x1d1c37d892f0092 0x1fac3cc84650fea 0x52c145c1fb12d6) (w 0xf0c04e894f08be 0x27040a5892e85d7 0x2943e7871b05d6 0x1ebc16c800a85d7))))))))) (q (q (q (q (q (q (q (q (w 0x237440784e70fa2 0x179445d875512d2 0x19c4334892f0c56 0x1fd43a384ad10f2) (w 0x7ec38d879908ca 0x244c13b81728017 0x18d427a85010f5e 0x139c2038aa10fa2)) (q (w 0x1d544b484ab101e 0x186445d86230cce 0xe642ef86b50516 0x200c005839b033e) (w 0x1c6c06882eb0d86 0x1d1c3f581810222 0x117c232894f0fea 0x1f3c3cc83c3013a))) (q (q (w 0x7ec2bc8781014a 0x22ec4ef85468017 0x263c20085df0462 0xada0c0c2e101a2) (w 0x6cc1218149028a 0x17120cfc5470b12 0x1abc31583050622 0x51c0cf854d0b2a)) (q (w 0x203c17081810e36 0x121c46489530df6 0x117c232894f0016 0x1f3c3cc83c3013a) (w 0x1602005c781014a 0x20a41e683f506b6 0x1564309864d1176 0x199c334866b0aae)))) (q (q (q (w 0xa741e984bd0ce2 0x34423287f50e8e 0x10da0a3c1fb0e36 0xfe41fa80650cb2) (w 0x199c2f2864d1382 0x54436183ef0ce2 0x11943a3896906ae 0x1e641e1809d08be)) (q (w 0x1fac3e7871b01a2 0x67e0fd80a50e6a 0x263c0d9c83507a5 0x11943f5819f0df6) (w 0x1e641e1809d08be 0x1f3c38d80d1101a 0x604407419f814a 0x119424388c90df6))) (q (q (w 0x203a0c0c71b0f32 0x15042ec82d90eaa 0x6043f5819f0f5e 0xf0c04e845f08ca) (w 0x203405287cf0f32 0x15043aa85d8814b 0x18ac3c087af0886 0x60640683d30ce2)) (q (w 0x1e0400581110149 0xc24474400b903a 0x53437d400b8016 0x206c41c857e814b) (w 0x67e20086fa829b 0x14004876d0c5d 0x1d5430d85d88487 0x20340a387828517))))) (q (q (q (q (w 0x121c3a287eb0e6a 0x1c6a0a3c7cf12d2 0x6043f5419f833e 0x25a424381470e8a) (w 0x117c2328799033e 0x20743c0871b01a2 0x1d2c04241478f9e 0x186c145892f0f5e)) (q (w 0x51c4078755036e 0x7c188871b01a2 0x1e0432f824d1112 0x27425b8231103a) (w 0x90c3e7800b014e 0x12d40c184d4814f 0x3b429d82830076 0xd1420286850b7a))) (q (q (w 0x84441885df0bc2 0x2c00280d107f2 0xefc3e7809b0742 0xee05083110e36) (w 0x20c420284b30441 0xa3c307409b8f9e 0x3441d0809b0076 0xefc3e783110e36)) (q (w 0x26e03884988077 0xec22b89b90421 0x1c6c1df87cf0742 0xee1dd809b0622) (w 0xd0a050c4570729 0x28423083731276 0x2741dd803b00c2 0xc243cc403b8942)))) (q (q (q (w 0xec18687810472 0x117a01dc8e90016 0x9d43a5874512d2 0x203c3d784b7113e) (w 0x2c05f87990eaa 0x227a050c09d0076 0x9a412640ed8186 0x3b2053c00b014e)) (q (w 0x2cc36f80ed852e 0x2c3d780a10152 0x29c088871b0f32 0xec3aa880f04ea) (w 0xee4748303013a 0x1b4a04ec92f0d75 0x6b430e86150b7e 0x27436f83030f5e))) (q (q (w 0x1c6c01d86fb125e 0x2c25b82390222 0x1e02005c8e90f32 0x23a4184800b103a) (w 0x263c44681ac8017 0x2764a686728077 0xffa050c2970ce5 0x1f3c06a83c1085a)) (q (w 0x6f440b83f8814f 0x51e0bc870e8153 0x606088871b05b2 0x604407849b03bd) (w 0xc1c2f787991032 0x1c6c00582a90556 0x1b0c0aa87af0222 0xb44432418182a6)))))) (q (q (q (q (q (w 0x158417885a51032 0x1ebc0a786df0936 0x20643d8419f82aa 0x203c18482438f32) (w 0x221450c801f033e 0x1c6c00581810f02 0x1ebc0a786df0222 0xa3c0a986c302aa)) (q (w 0xc54033832e8303 0x20640cfc30d003e 0xa3c0c08177060e 0x53c088871b0016) (w 0x54c36181550f5e 0x2034152819e82ef 0x1c6c40c86c30dbe 0x154a0c0c00b0222))) (q (q (w 0x51c0cfc2d105b2 0x2c3cc88190302 0x1ebc0a781110e36 0x5dc0a986c302aa) (w 0xa5c4ae4181860e 0x1b0c0aa87af0dbe 0x6043c0888502a6 0x936088871b029e)) (q (w 0x16942a689d50afd 0x67c24d8829101a 0x219440785e105a2 0x1e6440c8243117e) (w 0x6043c08297049a 0x55436f87af02ee 0x1c6c00587df029e 0x15543cc41778222)))) (q (q (q (w 0x4440c0c71b0fbe 0xc1c18087af0016 0xc54409832e833f 0x241a126c71b003e) (w 0x444002830d00fa 0x102423f42698012 0x212c455837d07e6 0x209406285e10cb6)) (q (w 0x1c6c3ef87f5074e 0xa2e0fd86df0f32 0xa2c3e7815304d1 0x46425381110016) (w 0x53c0cf830702ee 0x1e6440c89ae8233 0x54c4ae86c2833f 0x5543d78297033e))) (q (q (w 0x1e040a788850dbe 0x44438d81770232 0x214c49141198016 0x149c18487990606) (w 0x2c088871b0232 0x149c09485df0c32 0x44438d800b0232 0x10b41fd417791d2)) (q (w 0x3443e78009110a 0x14088871b02ee 0x1ebc0c0880e82ef 0xc1c00581110602) (w 0x1c3a0c0c1770f02 0x31436f81571026 0xe9c38d83270126 0x51e2ec81468127))))) (q (q (q (q (w 0x5dc3c083010f5e 0x1b0c00581190a4e 0x1c6c06286df02ae 0x5dc3c083070222) (w 0x22ac4ea809084d3 0x119413481290bc2 0x1c6c29387df0126 0x4640bb87810016)) (q (w 0x12dc08340938222 0x41e04987cf0856 0x240708497076d 0x5dc3c080930f9e) (w 0x24e08384b30302 0x4642938307028d 0x1ebc00581110e36 0x188c13b85b481c3))) (q (q (w 0x21435a825705ca 0x34435484c5134e 0x1fd43a387810e96 0x564070c0e10f5e) (w 0x10fc3e781570d86 0x1f7c04584b3085a 0x1c6c08c85270df6 0x41e049800b0222)) (q (w 0x11640a3c0c90bbd 0x148c47e80611006 0x10fc21e8937101e 0x119429386fb0fbe) (w 0x384361418187da 0x1bec3ef808b02ae 0x29c005871b0a4e 0x38608c81110126)))) (q (q (q (w 0xa3c134c0d10109 0x9de15685890f02 0xe1c2f287a30729 0x158c2ca84a30d5e) (w 0x203c29182770a9a 0x119429386fb0fbe 0xc242ec428b8302 0x15841478277049a)) (q (w 0x38414581570be2 0x29c3d781810a4e 0x1c6c08c8093020e 0x24e0ac800b0222) (w 0xc343c083090d11 0x45436f852711d2 0x464005871b0126 0x1d2c13440938222))) (q (q (w 0x25c2053c7af0f02 0x1e6416180f50462 0x14cc17882d1080a 0x11ac4078561006e) (w 0x18643ef8465109e 0x3862f088ab0bbe 0x6641d0865b0b69 0xc74190886d04ae)) (q (w 0xa7c3d781c70462 0xa3c15985ef06ce 0x1d1c3e485f109de 0x17842de80d10fea) (w 0x41e4e086b50c46 0x1a3c284817106b9 0x2a8431a84f30cfe 0x41c407899506f6))))))) (q (q (q (q (q (q (w 0x1014110840b080e 0x199c07084ab10f2 0x177c35a88c51176 0x1fac3ef87f51382) (w 0x7ec2bc87cf01a2 0x24c005808b01c3 0x44438d881d0f02 0x20ec12c8340820f)) (q (w 0x20a4333857f0956 0xa7c2f086b506b2 0x3444e088af107a 0x1cd428180a48233) (w 0x1f7c04987eb020e 0x1f3c40e87810016 0x462052c1110e36 0x20343c087f50e96))) (q (q (w 0x1b7c14e811882e3 0x203439a8171014a 0x1f7c3fa87cf020e 0x1fac088871b0016) (w 0x29640e87810126 0x20ec12c835f0681 0x199c2bf85810956 0x269c2f086b51052)) (q (w 0x1e62083c129107a 0x8c442d82610586 0x15341af85470682 0x199c2bf8581095e) (w 0x178435a86191052 0x1fd400480050bbe 0x11ac40680a50782 0x2c3ef80930fd6)))) (q (q (q (w 0x4ac0308906800b 0x294088871b000a 0x17943ea8128800b 0x44438d84ab0ce2) (w 0x1e0a0c0c0930fd6 0x213c002874b053a 0x24c3f5800b0302 0x203405283c10f02)) (q (w 0x3541ff4005903a 0x14202881f0303 0x1605283c10126 0xebc462837b08a5) (w 0x4a419388790bbe 0x203c20c841d08d6 0x27c06a886d0dbe 0x22c20283ff017e))) (q (q (w 0x44438d87df0fea 0xf041f680930fd6 0x27e002800b014a 0xb4417b88650f5d) (w 0x20ec232880f006e 0x1ad437d86670956 0x666061812906d6 0x66436f84330301)) (q (w 0x2941e08005013e 0x2c3ef881d0f02 0x24c3f581110e36 0x24e0fd85b0800b) (w 0x16da000c1fb0001 0x7ec2dc409f83f6 0x4460fd847c814b 0x18d20c0c1fb0671))))) (q (q (q (q (w 0x7ec45e419983f6 0x9360fd85ec838f 0x16ba12bc1fb0b55 0x7ec025426183f6) (w 0x9a60fd86588097 0x294213bc1fb1495 0x7ec027428b83f6 0x5960fd8164809f)) (q (w 0x222040c1fb0101 0x7ec29c408983f6 0x4160fd81048553 0xf6204ac1fb0129) (w 0x7ec01c42ad83f6 0xade0fd852a8073 0x122172c1fb0cc9 0x7ec46e404983f6))) (q (q (w 0x70e0fd81c285d7 0x942178c1fb0ead 0x47425541fb83f6 0x1ad42e7866701ce) (w 0x30c4328a7d0bc2 0x1d44744251852e 0x241c4c983c10c6e 0xc4603a863685ef)) (q (w 0x14a15ec2bd007d 0x49c07940538612 0xc561bb899881e7 0x1be4360820704cd) (w 0x7c135827b0f2e 0x1bc40df859c8673 0x1ae43d6870b0f12 0xd2c08687bf0672)))) (q (q (q (w 0xc3c18383010bba 0x118c1dc839314ee 0xe5403a801f00c2 0x1eb2086c31506ee) (w 0x5e638c86c102f2 0x1ba218ac30d12b1 0x266c1e34339869e 0x4341bb80090672)) (q (w 0x43603a8a728013 0xd0606888a71381 0xd6e2a185fb0e3d 0xd7646d80d107a9) (w 0x1eb43cb879b100d 0x1dfa1bdc8090efe 0xd1413d826b0422 0x1cc030810d0726))) (q (q (w 0xce4004801d14e6 0x26641bb84630742 0xef422f400986ee 0x8ec12b81c680e7) (w 0x286a086c27f1202 0xf418f42118532 0xa5c061819e807b 0x212c30c8766833f)) (q (w 0x27041d3823b8bbe 0x12dc30a801d01a2 0x9ae11c82751006 0x18521bbc907007d) (w 0xfc0cf86df096e 0x1e6411c8819053e 0x13e031804e833f 0x73e16f81cf0b2d)))))) (q (q (q (q (q (w 0x21ec1f989310955 0xdf631186290c9a 0x3a404680130209 0x11a4156408d8086) (w 0x12ac25783610026 0x174443d80e901ce 0x9fc4d380430c22 0x7ea028c0c300a2)) (q (w 0x12ac25780130202 0x21ec074812910c2 0x4e06185d10b7e 0x40423485351339) (w 0x181412b8181047e 0xf6c05885c90b96 0x39c1b18015011e 0x252047c25901d2))) (q (q (w 0x64234835f021a 0x218425584af0202 0x174c35a86710252 0xa0412c808f0b9a) (w 0x1a74308861f0b02 0x107c06180510026 0x23e1a580248027 0x2a4204ac1d50145)) (q (w 0x226c34a858109b6 0x218c0de40b1896e 0x127c0bf41059246 0x80c387410d85f2) (w 0x75606a85068303 0x14da101c4730db1 0x15da03fc07f0176 0x15205dc16f02da)))) (q (q (q (w 0x5dc31b423f880a 0x66e0cd82a682ef 0x2ea12cc071003d 0x14c440140bb82ea) (w 0x201a0bac2010412 0x1543e6840d03fe 0x10cc02a41ff880a 0xae181802a8413)) (q (w 0x1e5a153c4b70602 0x15c4d942ad85fe 0x15e180877f03b6 0xce431680d502dd) (w 0x152c1de89071326 0x6e440443398602 0x89c10f8057003e 0x8ac20286c10cc2))) (q (q (w 0x1f740a1871900aa 0xce408a82a70fb6 0x45617f8797054e 0x3443ee836b0bf9) (w 0xc043bf81150f9a 0x288a0dcc1430e32 0x214409885df0a3a 0x200c40482ad01a2)) (q (w 0x156c2cd85f10a9a 0x103440382b30b12 0xc043bf81b9080a 0x4543e681430e32) (w 0x11b42fe41318fba 0xe9c17f87970cb6 0x1f3406887dd0262 0x1c64180877f022a))))) (q (q (q (q (w 0x7b41e841318286 0x18642de82c70506 0x3444e085df0bc2 0x50c38c81150f9a) (w 0xc043bf87970472 0x6e407885fc8373 0x6e63cb81430e32 0xa0c1e982db0335)) (q (w 0x16f43338923039e 0x178435a86191176 0x3444e0829f0bbe 0xd14447419b8472) (w 0x4820f6c4a9072e 0xd64257421f80c2 0x11dc14582b707ea 0x6e617f81b88457))) (q (q (w 0x226c1fc80190505 0x17f2153c0d10d6a 0x89c02b42b388f6 0x11940dc82c791d2) (w 0xace18182b31012 0x7fe18181ff11d1 0x191c1d883370ca1 0x25c13080010c7a)) (q (w 0xfcc1fa80430036 0x179432683f91382 0x1d0c25586710cce 0x1dfc08a87cd01a2) (w 0x112c0a187190602 0x7fc15981310372 0x10e4d185468003 0x12f4338854d0c26)))) (q (q (q (w 0xc944c240978956 0xc0c474803108a2 0x8e408341158602 0x30c00980510206) (w 0x1fc43a1813f0e32 0x107c180877f053a 0x436e8115100e 0x163c08840518df2)) (q (w 0x12ac1eb835f0702 0x20a4333861f0b02 0x2242f086b5066a 0x20f44d3887f0252) (w 0x226061841f053a 0x7ea098c1510c85 0xa0425784ab002a 0x173c2de866701d2))) (q (q (w 0x107c14e85e10d6a 0x1d0c04480ff0262 0x201c181801f0fe2 0x30c02886f9022a) (w 0x1b74180877f0e32 0x1be409f82ad0002 0x30c1828718802b 0x436e83010efe)) (q (w 0x22633d88c080a3 0x119423d82c71011 0x172074c0150606 0x242c26b87cd068a) (w 0xa042c0818309b6 0x19ac309864d1052 0x3a425586710cce 0x201c028841f053a)))))))) (q (q (q (q (q (q (q (w 0x1dfc00086dd022a 0x23343e640e98602 0x199c30982f50502 0xa7425582350ce2) (w 0x4544038051083e 0xc043bf80010dba 0x248a098c0e9096e 0x1864073811b023a)) (q (w 0x2684308860d0ba2 0x1440748131055a 0x201c14e841f002a 0x1dfc00086dd022a) (w 0x16142d240018602 0x19c42a6862b002b 0x15d2028c4af1066 0x39e31186951316))) (q (q (w 0x15e413a89a11136 0x43d685211006 0x15e400080e681d3 0x874460801e81cf) (w 0x67426f411b832e 0x26cc532879711d6 0x76c33d85310236 0xd7c1c088090332)) (q (w 0x12bc2a6854f09b6 0x21ec2bf85811202 0x189c314889b1052 0x200c23287f10c46) (w 0x46e00087ad0a42 0x5fa073c89b01cd 0x1eb4290880302ba 0x118208ec2010002)))) (q (q (q (w 0x43c50688f50712 0x4742f988e106f6 0x1484401846502f6 0x15d43d681bd05a2) (w 0x42bc82750236 0x5ac11882ce823b 0x7c15d8a0d00fe 0x43c2bf83090d2a)) (q (w 0x23841bd854f05c6 0x26cc0ed88090be6 0x74416887f10e86 0x15e408d8575037a) (w 0x1eb4290880301ce 0x1fe08e82750002 0x15e413a89570ae9 0x1484401807f0002))) (q (q (w 0x1fe00087ad0236 0x1222073c2390505 0x46e29988cb09ce 0x47642889bd0369) (w 0x442098c18b003d 0x2341fc413f8702 0x21cc41d408d9382 0x41c41484c08287)) (q (w 0x54641081030bc2 0x16f4455821107e5 0x10843cf415d9052 0x40401c416b8f1e) (w 0x17942e9829712ee 0x1e2439587930c56 0x2443b286550ede 0x188c01c4091818a))))) (q (q (q (q (w 0x226c07f85d10b7e 0x8e44d089a70c22 0x1e943bb878f052e 0x31404887390fb2) (w 0x28c432281c68073 0x4060b587908123 0x320b5c14b0dd9 0x9a2006c9a1062e)) (q (w 0x297c01e8623054e 0x5ee16c8239041e 0xc9a080c7370201 0xe9c08187fd05e2) (w 0x15bc206840b01a2 0x297a0c5c2bd1172 0x18ac30985c1001a 0x160441c88ea801b))) (q (q (w 0x344073419789b6 0x6d6005863681cf 0x1e5a0dcc0d10ec9 0x7463ee877f10a2) (w 0x1f943c388510f3d 0x4143be86ec83f7 0x54209bc2d9026e 0x3440e986fd081a)) (q (w 0x1f8c14c84c483ff 0x199a108c7770dea 0x41a04bc0970656 0x2142083c0d10532) (w 0x9ba0d9c46b0366 0xa0425783590042 0x226c43d83f501ea 0x18a410b847701fe)))) (q (q (q (w 0x1e6c2a080850c46 0x4fa010c29905b2 0x202209fc359079e 0xd6a130c80f0a2a) (w 0x1c4c38582d708da 0xa0e33683d284df 0x1baa010c40d0041 0x8bc1fc42ad868a)) (q (w 0x97e12b825e845f 0x248a159c4c10ff9 0x1ecc3c2881505b2 0x233c49089548577) (w 0x2514508850b02a6 0x1a4c1868423032a 0xb1e0a786dc857b 0xb3e1a7886b0cc1))) (q (q (w 0xd3c3308087132d 0xfa16dc90711a2 0xb3c433423f847e 0xd3c0c7834f024e) (w 0x143c1c9418f848a 0x1d6c2f0836f1156 0xe42167c3a710b2 0x1a43ae8961068a)) (q (w 0x32c0678469059e 0x1d0c2068765133a 0x7c477827b100e 0x63c01f83a7061a) (w 0x1a625b83150206 0x55c0a785990c11 0xfc08180eb0dba 0x9ec16d8797100e)))))) (q (q (q (q (q (w 0x1a425b830d003e 0x53c4564069824e 0x63e416866081d7 0x189c26d892b0641) (w 0x1e7439b815d0fee 0x1b3a16dc03f01a2 0x57401c85e101d6 0x34416d8331080a)) (q (w 0x6ac0c7803f074e 0x1a43c4879d0ede 0x12dc0c74039896e 0x8e4068823a81d7) (w 0x40c3c2880710a2 0xa6424e423b874e 0xb6e45c840d0472 0x184171c96f072d))) (q (q (w 0x40c09382db059e 0x10340dc42f1874e 0x8ec17887710f4e 0x10140dc80b48477) (w 0x3ac01f823b0662 0x202201cc0690072 0xd24075c7ad0aaa 0x53c080423b862a)) (q (w 0x34428286cf0dde 0x63c01f83a707c2 0x1dbc3cf854f096e 0x1a401c87890f3a) (w 0xbd603083768203 0x18742df885910a2 0xaee08187850576 0x1e1c11c8299053d)))) (q (q (q (w 0xe9c08182f1026e 0x1dc408e87b4826f 0x217208ec03f026e 0x1a7a058c2990162) (w 0x241c2bd8061109a 0x136c05887b50a9e 0x8e44688a910306 0x15420280b5096e)) (q (w 0x1a408082bb023a 0x152426140398072 0x1394516406983ae 0x75c2a487948163) (w 0xdac1d087d48203 0x3cc2b986ef133a 0xaf43c880b10202 0x15420287db069e))) (q (q (w 0x1c2858920823b 0x234c0ed818f0986 0x176c08e83130ede 0x49c02a834f0fb6) (w 0x176c047411d8072 0x8742984137893e 0x4dc080818f89ca 0x56c0e4843c8203)) (q (w 0x21419882d11102 0x34408080f30e0a 0xc4c3b781ab00a6 0x1e7408e803f062a) (w 0x40601c81270f12 0x1cfc4ec8a3b0c75 0x1984508806f0402 0xd3c3a48003072e))))) (q (q (q (q (w 0x234208ec055080a 0x1bc03481c982d2 0xc1cb811d1422 0xc343ed82bd0e92) (w 0x4761a780b10bd6 0xe5c508806f0e61 0x1f6c08e87490006 0x1be186834f0bd6)) (q (w 0x1ab208ec75f0e9d 0x1be4206885903d6 0x14644778599100e 0x4741a5849f043b) (w 0xfc00f81031102 0x2484112831a857b 0x1d3c2858a110a5e 0x872112c30d0162))) (q (q (w 0x87601f801f0206 0x166430481570bf1 0x7c081821d0a32 0x49c080806f061a) (w 0x6fc0bc421d8072 0xd0c08f82d10ea6 0x64c11e8a110402 0x87408681d70636)) (q (w 0x40c15e82250696 0x404037830d003e 0xc341d28039024e 0xe5c0fb866080df) (w 0x1034457411f869e 0x64e403877f0fd2 0xfac16282d703fd 0x25e430c862309f6)))) (q (q (q (w 0x214406885df0d6a 0x83405141bf8206 0x1ab4051c4fb0ce2 0x1bb443b84ab05ae) (w 0x1de43bd88b90d6e 0x4741a28193037e 0x40c23281371102 0x47c01f80530202)) (q (w 0xe403781270626 0xe5c285872283ef 0x11b40ff421d8e9e 0x6fc35a862307d6) (w 0x28c43b41bf90a2 0x11b416b86ad07a6 0x1e1445c86b70dda 0xfc0df87790ef6))) (q (q (w 0x28e01f81030326 0xcc420288af0169 0x14c08081030146 0x8741a2811f007e) (w 0xe4093806f0626 0x4340eb831a8147 0x8741a5818f0146 0x49c189811f03ee)) (q (w 0x1e9a051c03900de 0x22bc202840d0662 0x1dc43d9821d068a 0xc4c08f803f0146) (w 0x49c080810300de 0x1e4439b883a80df 0x406037823a8147 0x136c1c983890a59))))))) (q (q (q (q (w 0xc842c0882f0402 0x4c31588290d9e 0x20ec1e486710cd6 0x4e3958793080a) (w 0x1e44494897b0725 0x1e7c3b781ab0026 0x4e20287890f3a 0x3540ea85d513c5)) (q (w 0xe842ef8993118a 0x18403c875b10b2 0xe5c224837506de 0xd3c02a87491122) (w 0x6a4100832e837f 0x241c216866100c2 0x7560818055037e 0x6a4289821b117d))) (q (q (w 0x129c21683930406 0x7543b887b3037e 0xd3c3ed84050026 0x4e080806f00aa) (w 0x206c2f481a30b69 0x184c41482e70642 0x150407e85590c56 0x46425e86710cd6)) (q (w 0x1e4439b80a308d6 0x1e743958793007e 0xe242028a0c8147 0x4741c9874f0966) (w 0x3cc3df808481fb 0x53c13986ce81e7 0x28c07e834501e6 0x1e7c3b781ab01a2)))) (q (q (q (w 0x1bc01c87890f3a 0x1e1a051c101007e 0x200438b87ef020e 0x22d44ca85e2820f) (w 0x23144f181f9020e 0x1841b788590bbe 0x46608183970726 0x2142083c1071029)) (q (w 0x40c3c281f9028e 0x20ec06486688347 0x40c45c877908d6 0xa640688874837f) (w 0x41c16c81a3037e 0x40c08c83450326 0x1ecc0d987a6820f 0x41e08387710f6a))) (q (q (w 0x3443fd891101e5 0x7ec3c386b50532 0x13ec2ff40f3902a 0x1bb423884cf09e6) (w 0x46616c877f0efa 0xff4064814f133d 0x177c43a89090532 0xb6408c885101a2)) (w 0x64c10301e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12952879201),(1,108863329386635),(2,1080944732324888602),(3,626464158805286995980201558130),(4,1794187),(5,131956093378672),(6,71947000857817277339220382600986476566),(7,80273610948714),(9,5030634334698939952173799606804511),(10,96723400720670894487773239),(14,14362787926),(15,1425454),(16,170161290062386625613588299056110062788630),(17,16711950537),(18,1085486270942593206),(19,124804704387210),(21,124259243925686),(22,1117024664151580787),(23,1049459124130234482),(24,1121528813534494894),(25,100615582785671),(26,8043618185727237677083),(27,1139547609687883890),(28,614091105309825607285860950047),(29,2398342469450127876118),(30,34759015660898587941142554),(31,14362820694),(32,69288159443515199456957111334787563537),(33,93700753977060328970051606),(35,9335174030107346280562),(36,5821299173575732107058574642094106),(37,284758249148939982398984740898),(38,2332739577330310856679650824142879),(39,117570065252510226595323919),(40,5131994359914743292633194414145591),(41,16174669969),(42,1769687),(43,76473450412166855472857194),(44,87421711368216),(45,503638508511097502809284319162434658304034),(46,12618117929805699014681),(52,76473450443706896271777906),(54,544759813944144032382082695302),(55,626472622171531059920158547999),(57,990912328974418034),(59,1302663),(63,299616250035522591037837475895),(64,14351832620417824284678),(65,139102986346675),(66,2398346976348290105366),(68,1819511978650361896),(70,26127463994133959314335415796021730887707568316438),(71,132505648308406),(72,56826809262115181792102282274938617926),(73,1787947744971800582),(74,71946777736454542019397130780798230570),(75,480498808978236240255315277816162028871702),(76,26106216547),(77,120410751754385),(78,34759015656393339046174742),(79,1823976541990764550),(80,11806208973589176360985),(81,5030634334698903058685646550286367),(82,1841990940500246534),(83,5030631850959625708466891609333786),(84,36573216069578322816000014),(85,9335174030106943537182),(86,1139547610761887925),(87,1585386373430124561),(88,132504440201385),(90,14564114486),(91,1585333595798167632),(92,66497856869814173953056908),(93,9298275986130812846194),(94,73752592536779443454320793),(96,11843895192582221398072),(100,23021416408435929430184434874881182338750773420063),(102,1121520014421336178),(107,1116994970222682142),(109,846816880043695580120248672326),(110,14429675667),(111,120410953146515),(112,338961118836927814842548535442753395572754),(113,963857191877664907),(114,950361788171845811),(115,93695994163116321102151711),(116,2454456320291001043248023547076630),(117,76169411009662954506772511),(118,37783174906860529969782809),(122,12617969311018801094687),(124,539799892430658722247259652151),(126,72846082648508155612897336),(128,614091105309825607290424352799),(130,36574249087246450819522586),(131,2810231492345650063956868644035847131075403807),(132,127558516859049),(134,1139543210299138205),(136,307039356319764441765379637276),(137,136905573720233),(138,2040001),(139,66499000662538279307149450),(141,1139547609621004402),(142,14832844998),(143,132505782640815),(144,1292611164287197206),(151,27808651491856696255627278),(152,136902486597678),(153,1085495068377948360),(154,1139544862251253964),(155,9335137990317895499933),(156,37783396492985339442855992),(157,139103322202328),(159,307039356319764441215959359516),(161,37782510941183410327478328),(163,86745039725303814443991066),(166,299616551602849651702133833759),(168,20106885871129542798751118058454245398),(174,1042382087327481035551121268758),(175,5132066191570108750079871444246587),(177,118211728687243),(178,247605841542286926641138581510),(179,963870386419859479),(180,91819019944070),(181,819739254552182812),(182,98416089710726),(183,124804368777350),(184,2765619107595204950145381918234197714673066010),(185,14905419600110310195234),(186,1044893392028704815),(187,72543850833281343355224119),(188,58034269161206117088747546),(189,4560672553392917500983468777805583707694972959),(190,139104395944109),(191,9335137989766931775669),(192,122108259739804224696229922),(194,1017933924591100018),(195,9335174000970690699378),(196,1324083581899038726),(197,528159444072965385446566491709793819385887),(199,16174669993),(200,124259243778183),(202,76473450398668154172047474),(203,576916632556178036795283791910),(204,1824012830304206920),(205,11419263970625660083318307997484852527579122581528),(207,4868318102952823195203302299459615),(208,1134992875118633051),(210,100067437764751),(211,4462672392202728040652061640122506),(212,1116998272919207993),(213,9150449853955188408377),(214,11584848044704326213661),(216,13289005225),(218,1080984316354281584),(219,1139547611030061237),(220,34759975017706603835482143),(222,1441218405574606903),(225,7869884441453394024628792597020689),(226,102266125508746),(227,1747451636638908488),(228,1017931723084742790),(229,1531950),(230,12281446446),(231,114859537981668596111482906),(232,86446239720631716719288351),(233,9150404801458388541468),(236,846853145309220564801958363154),(237,139104395567159),(238,16712081581),(239,1139547609687761010),(241,16107913306),(243,10588723865274370351130),(246,23596129642475155042909435547246583830),(247,19647258443765338683424783),(254,2398324455051618361358),(258,37783396492985339442847800),(260,16711868569),(261,37783396492985339442847769),(263,123616834470152191827386402),(264,5030577378574623272927198748041247),(267,103670001262959567227592760),(271,1292581477405605903),(272,8855446079355061403737),(273,1302635),(275,16174817449),(277,8276094731445308154166524626264086),(279,3209985700643714883598),(282,4464634536726975152184),(286,16174678185),(287,12482977878),(288,1121511768218574962),(289,4868318102953192130084776423186457),(290,15168102535),(291,100617327632498),(292,102816350888050),(293,16107405340),(294,1769969634775760968),(295,16643981359),(296,240186966387719739778397323289),(299,1751918947952836614),(300,9731956782),(301,9335137985368885264541),(302,9298280541962813112435),(303,53171574250566331883680793861755584518),(304,16913399932),(305,16107962464),(307,2398342468350616248334),(308,15089702383366206349318),(309,4868157149289172022564564527996954),(310,1121528812863365295),(311,41210611604507597074152476932716085277),(312,2332724718724998253256490438705158),(315,14942425704640249831496),(316,10603585566),(317,1425515),(321,37783396461465091665748028),(323,98968060395688),(324,132503433453703),(325,15053106169082507141192),(335,3209985700644520189978),(339,15237402448291596328967),(340,15052993577442286829597),(342,68308773316648189712326678),(343,38094624035527350563450348921659253937490962391057),(345,206724829847640),(346,136905573605529),(347,15052993577442018517068),(348,11843201539279130345503),(349,41875712380231752462088505148624560159),(351,16711950551),(355,123705595084824),(357,9335156003616356540603),(359,34759975017706603835285518),(365,2765597333179099107433683117026167507101638682),(369,5239285192883954139162),(370,13903901385238838151036934),(373,117578587760863920896786449),(374,1139535512979595432),(375,1139547608681250930),(377,1139531664017686696),(378,12482953231),(379,8855405511772835037296),(382,76473561092630749182853276),(392,8855225365589321105520),(394,12483747898),(396,2398346971400487747601),(397,8043744285425212391538),(401,37783101318056363772248104),(404,14698602701),(406,123709756735688),(407,2398328957551734112270),(408,16980386008),(409,62476170258213150084138149229938180130),(410,2213875024314985824278),(414,1139531116678127770),(416,3210102802481504575514),(417,14228750536),(419,179225227747334),(420,1499243),(424,990912325082046578),(430,1080963976730959895),(435,11437373169657520111647),(436,76473745564587181741637746),(438,1121528810648805490),(440,136904768463029),(445,96723363845181756778397802),(446,97024377391585950889074710),(450,136904365695145),(453,65590940765836210233139214),(454,1581163),(455,138554640236685),(463,131954281111616),(465,7896075724803338403929),(468,139104932995277),(469,1121520016971997387),(470,940939013525403961419945697309),(472,12470512453668838203410),(473,1139531116543623282),(474,15570755719),(476,120410819158130),(478,120410953375858),(481,120410684416114),(482,15033311328),(484,4612122915974116999197),(486,11437526309087280939033),(489,1585333595798208599),(490,16107618358),(495,9335038901779036323954),(498,16912449583),(499,74960116241692341310070841),(501,792356586808465621361402019936),(504,299616249518986732073845473305),(508,1288077325875011598),(510,1116992773347090489),(512,4611951758295274070038),(522,16107700288),(523,9335173996571838972018),(525,12885426223),(530,136903762043084),(532,1013431426891849943),(538,9335174029560409325768),(542,123709622419609),(544,16711868620),(546,15827824379233628250182),(548,1117015867454496920),(550,139104395698349),(551,1121523865665069209),(554,626472924403049027166778343576),(557,55009334818699218707144735),(563,19647110851797799667941390),(580,139103053766856),(585,1139542662221308018),(586,123709890822301),(588,14698578062),(590,554652149554246349471216975898),(591,139103053611165),(600,14020088505352482938909),(603,1859699),(604,16107372568),(605,684613670927802423),(607,277331515939561726010775109666),(609,124806650757288),(610,26296534919090934823247901),(611,1139547610090717298),(612,139104932995288),(614,1085492316511461519),(620,12618009843414642122777),(622,711652309847171095),(629,9150548933144977547322),(630,136905372663977),(632,1013430327245988043),(635,4169401060404111015953),(636,16712081623),(639,124805241258122),(648,9150449851753615007760),(649,138554640236747),(655,4612194978517769224241),(656,4464621025927824416824),(665,1139547609688113266),(671,134705409581170),(672,36573585126071831024336951),(673,9150449851754554531870),(674,134155586650226),(675,134154512908402),(676,1139531664151781490),(677,8338914727845095194738),(686,14905527722240192970804),(688,139104933027954),(689,136905641074802),(690,136905640812658),(691,139104664330354),(692,139104664068210),(695,9150593986729276547159),(696,9335169526508390031475),(698,11807033205447031865392),(702,2398346977998631329818),(705,4612172457769041354800),(712,1414234190802993178),(717,136905372663992),(719,1139547611097047154),(721,986406528108871734),(724,8043744286519219970071),(726,26296534905579585715617823),(729,14315123789751604543522),(733,15089887040847405711394),(734,3449143),(735,3514655),(736,3547451),(737,4464621025927757307959),(745,3547417),(747,72845233913620538217136272),(749,14631510217),(750,1139531116476686490),(753,9150593972441799458873),(754,3547423),(755,14499591230488700059682),(756,113643491624268673533354039),(761,1135026959979126877),(762,12618861024295111614486),(764,10552501467353740820506),(768,2271877479334687806636249575604240),(769,1288061931101593614),(771,12214255663),(773,2892087),(775,3209985700644520189966),(777,3547447),(778,1080988169812516979),(779,3383611),(780,3416379),(784,711649014735487006),(789,3547457),(791,120410952876179),(792,3318099),(793,981883686357368922),(795,1080944184179867760),(796,15201202550773226414105),(800,1008925627905581208),(801,10552249258074939187222),(804,1116972981198831736),(806,3383639),(809,3514711),(811,1072108970797933207916078424086),(814,117269494144196338226946082),(816,132505782640816),(817,4612208489316651565116),(825,1441187618846343197),(826,1966127),(827,194073399123990),(830,3579078226249758760989),(832,1022435325195247754),(833,16643981425),(834,3416435),(835,7084382987553988771984),(838,1139531116610953331),(840,98967590600871),(844,10200932376),(845,123709555277981),(848,9150404799260976144438),(849,124257096310953),(851,1008923974476578905),(856,4612208495362153349176),(858,3383583),(862,80273610948655),(866,8892344074404670046384),(869,1139531116342476954),(874,96217066496030),(877,1139547610023657586),(880,9335169526510470668403),(885,68311614263863674535338006),(889,963853891262038105),(903,1499182),(910,7784917850759610228750),(914,95667175546895),(916,819735405792378934),(918,837749804301860922),(920,864771402066083904),(922,9150666047630171045977),(923,9150593984536695742522),(927,1008886590141939808),(928,1080947477815173175),(930,16711958729),(932,14631493836),(933,9150666030035837517881),(935,14631403718),(936,1134987379708313724),(937,2398346977998698528794),(938,1139531116342124698),(942,1622031),(944,124259378307186),(945,470969905621178990970151087914569603039238),(946,34759975017706603835285526),(948,1117016414861107254),(949,2398324453952576495638),(958,123707273224246),(966,9298023790046486437952),(973,11806479223652350386231),(981,864790096045736000),(991,1135012671697158205),(994,9187473964635958517874),(997,76473708689116182483411059),(1001,136905372278830),(1005,14832845015),(1011,1008905284121591904),(1017,1544801199621603384),(1021,15201202550773159305241),(1023,1116991675178483832),(1026,96723216019005593306497079),(1029,7932964726946336424000),(1032,1121528812863291506),(1036,8855419042361449373723),(1037,11437373169657520209951),(1038,1966263),(1040,1288079525166702614),(1041,13557424273),(1044,3449209),(1045,3088705),(1047,119311441690777),(1048,3247018815222519611406),(1051,8080646800016024371314),(1054,3579064711049407315990),(1055,1135044011469996236),(1056,16711606407),(1057,126035128903319903525101618),(1058,15237528551280588808214),(1059,990912328974811250),(1060,1302574),(1061,3357676757270472679446),(1064,10551947485560669921311),(1065,8855301932278463569979),(1066,1017933926738837618),(1067,1585329197751664657),(1068,1288079525166702606),(1071,792357794553666578273781809182),(1074,2398346975798534291481),(1076,8154325639884241059904),(1078,1139547609016713330),(1079,2398346971950243561486),(1080,37783396492990289057349692),(1082,37782289463144991978414102),(1085,3514721),(1086,864770300876505137),(1087,2066283055127776673814),(1088,16980386013),(1089,8338874179505261527154),(1090,1013393482733314071),(1091,3383643),(1093,16107651130),(1094,2580767),(1095,284752808613717738307371589654),(1096,1761482),(1097,139103322218696),(1098,139102919434394),(1099,76473745654662473360932978),(1100,3579082729848245289008),(1101,3383607),(1102,4464634531777360658488),(1103,37783174906860530037088278),(1104,9298167881594726481969),(1105,1017931725500956806),(1106,2810167),(1108,1121528810447405224),(1109,3449175),(1111,3247018808627060531226),(1112,14631157850),(1113,1044959371652939953),(1115,1445687918059560982),(1116,9150593984536427307062),(1117,3416445),(1120,1621353595046060072),(1121,1139547610090455154),(1122,3416411),(1123,14564270246),(1125,1139547610493419634),(1128,15168364710),(1129,132504440135849),(1130,3247018808625449844750),(1131,1139544860841803964),(1132,120960977617035),(1133,16107421726),(1135,4464359791307088150553),(1136,1134992875118403645),(1138,16174620839),(1139,215421213946507966182945185807),(1140,1966254),(1141,11437499272096421175334),(1142,15033172015),(1143,15033811040),(1144,6862873374452841963543),(1145,1163399),(1147,16644964472),(1148,1012672734756945604285275889698),(1149,34759827313132582266462237),(1150,14832836750),(1151,13873000950870357991480),(1153,94905288935630121780789279),(1154,34759827313132582266462234),(1155,1761422),(1156,1116998267818156087),(1157,15571017894),(1158,12765664862997775466522),(1159,136905372745894),(1162,103674724075314193145274424),(1163,986406529451376754),(1164,2398346976349900914710),(1165,1103499570611110003),(1166,139100838338653),(1167,990912327095312498),(1169,11585073225236054728730),(1170,1139547610761887858),(1171,1121528812863660146),(1172,123709823836364),(1174,9335174018015335997554),(1177,1693481561116835896),(1178,9335169526510537777267),(1180,284752808613717738307371589657),(1181,1646734),(1182,14429839505),(1183,777500097263769101223275757627),(1185,810742502202261534),(1187,1139547610493157490),(1188,121510599155912),(1189,13557424287),(1192,1013416022721683479),(1193,136904298930380),(1197,138555177181405),(1199,123709890977992),(1200,32039338462675541940060166),(1202,1139544861982859464),(1203,138554640236748),(1204,121510733349021),(1205,136903761952921),(1206,136905372827824),(1212,3394610777814538117142),(1218,16712081584),(1220,16174096433),(1222,113650834045416353091297305),(1223,1288061931101593622),(1224,11745288327),(1225,14430126230),(1232,11437499272096421175318),(1235,2066283061724846440470),(1236,132506319249577),(1238,193528878342232),(1240,136903694557337),(1241,98967590600810),(1243,68008497531913405362946182),(1245,1654919),(1247,1585329197751697425),(1248,1288077325875011610),(1252,12482723887),(1253,136904365760681),(1255,819750800968704143),(1256,3579082731499056414794),(1257,15168036999),(1258,15101296729),(1259,136905574195416),(1264,616561847416868611005405929655),(1266,7047012391),(1269,1121530461929537689),(1270,91819019985034),(1275,9187563984943204278332),(1278,16712081644),(1282,1441187618913443865),(1283,710595718614070529746301829142),(1286,8892393559566422908984),(1287,1540347076943732758),(1288,76473450412173454153728144),(1291,581647),(1294,10589516532345838510105),(1299,132506319397062),(1300,132506319511753),(1303,16913408201),(1306,1819479540909793286),(1307,9150688561780017922200),(1308,1139540462862295195),(1318,1139544862318362829),(1319,1855551770315939888),(1324,1441220604597854264),(1325,123617129618052973334986786),(1327,1441220604597854256),(1328,1187975),(1329,1139547610493149365),(1338,9187563984943204278331),(1343,130306826453197),(1347,136905574195384),(1352,15571108055),(1355,12619041168280206852168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc079c3450e9d 0x1a6c368844700ba 0x22ac1d686f1029e 0x178430c88c51176) (w 0x1ecc3d688510bbe 0x28bc06487710f6a 0x40401f806f020e 0xc4c01c80130146)) (q (w 0x22c2009c101024e 0x15ea01cc013061a 0x80426d8a5f1056 0x1be2a7852f0a52) (w 0x20a452f89890af5 0x164c35786ab0c56 0x153c16c806f09fa 0x10140c1819680df))) (q (q (w 0x28e02a88d11522 0x17a405b835f0665 0xa6439c87d70ade 0x1fec36b40c98fc6) (w 0xc8416a80c9029e 0x21ec3118695037a 0x84440d86111136 0x146c25b80a3007e)) (q (w 0x8e43d287e30532 0x4c3c780390eee 0x15240c786328193 0x47c01f8211026e) (w 0x1e3c09381db0626 0x4c01c87770f4a 0x7d429641018192 0x1d2444883970712)))) (q (q (q (w 0x1f7426d827b1216 0x1541a784050b02 0x192c1a281d8820f 0x643eb826901fa) (w 0x27041b3802101f6 0x41c01f85a90152 0x1ad444d864d1052 0xb643cd86230c4e)) (q (w 0xa6406481010fca 0x1e943f180390eee 0x4c39c87d90f1e 0x101402a87368027) (w 0x103402a803e8043 0x3262908039880a 0x67a080c0131039 0x40400987810e96))) (q (q (w 0x6ac2908790820f 0x208208cc0210f3a 0x1a2c2f28859009e 0x13e11c85b300b6) (w 0xa5414f82f5065d 0xf416a82d3009e 0x13e11c8103042a 0x6e402680990315)) (q (w 0x8e43f6803f074e 0x1b1c03889070f0a 0x1e1415d858d009e 0x7c28a87fd0e9a) (w 0x40408381190a2e 0x11a44438762809b 0x199c03280630196 0x2dc16787650096))))) (q (q (q (q (w 0xe7402a803f1172 0x178c2888727016a 0x12e08c81030532 0x170c04cc23f0a41) (w 0x1de208fc6b70d7e 0xfc16d80d110ae 0x1ad443d8821120e 0xcbc311862900c2)) (q (w 0x12c08f82150642 0x12e08c8103024e 0x22e41d3867d02d5 0xff42f18907007e) (w 0x14843bc411f8532 0x241c01f82db0372 0x1340258071023e 0x145400f81190206))) (q (q (w 0x40409381070a2e 0x170c14c80988097 0x1f8c3ef87d70eee 0x12e08080130096) (w 0x1d343fe8515009d 0x269a026c7850f3a 0x55c0d48099910a 0x8e42c6804d0d8e)) (q (w 0x1e743c282bb0206 0x466009888a809b 0x13408fc29907a9 0x10b411c8098809b) (w 0x258204cc055016a 0x221c020890d08de 0x18c31186250196 0x99c190808500ca)))) (q (q (q (w 0x1adc376821505ae 0x241408187270efa 0x14540268099007e 0x1a82020c1030a2e) (w 0xe9c171834102ae 0x241c1cb803f068a 0x10428b801f00e2 0x4c08381190206)) (q (w 0x4c0f1804b0202 0xada020c013082a 0x22e4290404b8b76 0x1e417b404d8ef2) (w 0x10140a88397017e 0x1fac4068055069e 0x18e33a801f0f02 0x18c01f873502e1))) (q (q (w 0x10400987eb0e96 0x18e08c81030202 0x101408f85210789 0x170c1e2407180aa) (w 0x1c401f811f009a 0x40400980630d06 0x18e03c8310809b 0x53c2d288c7146d)) (q (w 0x203c0c1849b0662 0xb4442982d910fe 0x241c01f80a701a2 0x1d2c33a801f00c6) (w 0x10400980050f02 0x13408c81030202 0x145449e887c8083 0x18428b832f003e)))))) (q (q (q (q (q (w 0x1c60818907023e 0x188c0a9887d0641 0x131428a86b50496 0xfc08f83d510a2) (w 0x134020868300e2 0x78c08080130232 0x4e00984150026 0x1fbc020c0d1113d)) (q (w 0x1c6068815c809b 0x1bb40e980410dfd 0x21a420086f08083 0x266253844b090e) (w 0x29e3ce83d30f21 0x2446880df02d1 0xa6405140cb848a 0x201a06fc055016a))) (q (q (w 0xd5c46041018692 0x153433c810d0af6 0x16942f386f91366 0xb4416a82d70ae2) (w 0xd0c2ee8a26820f 0x1be4088810b0796 0x180a086c58d0896 0xc7c31186b503de)) (q (w 0x6640c0811981e2 0x914007810d08ea 0x7ac08c411f8012 0x42c0f3812b0df2) (w 0xd0c1dd86cb01de 0xe04083811f06ae 0x1a7c1e980b708ca 0x3c20689a90ce2)))) (q (q (q (w 0x1b8400484b7048a 0x4b40678080820f 0x47e32e81eb0256 0x15c437c8491034d) (w 0x47c18f82d105ae 0x1b84083862b0bca 0x2425b8245001e 0xd7c13b8088820f)) (q (w 0x19c434f80b70af6 0x47c52f4089881a 0x21c4044862b0bca 0x41c40482d90a9e) (w 0xc3400f827b0dba 0x103415182a50542 0x22625b80cb007e 0x43410082d70231))) (q (q (w 0xe0426d835f0a62 0x1a7c1e980b70b02 0x47a083c40d0ce2 0x179418e832105a6) (w 0x202437081070c56 0xc3400f827b001e 0x9140048089040a 0x32c01f840d062a)) (q (w 0x1fc2044c101096e 0xd243a141078692 0x23ba044c1070112 0x20740448107861a) (w 0x6a444f88148113 0x37405f80d50d96 0x6440b4862f077e 0x1e140048a2911a2))))) (q (q (q (q (w 0x138c4598530821b 0x1d541dd83430bba 0x274c324412b8216 0x2425b86e10256) (w 0x27c51a80e682a3 0x188c07f889b054e 0x39e11c831f007a 0x165c1c185010095)) (q (w 0x12e3578671095a 0x57610680530d8d 0x199c115804b0955 0x178435a85e51156) (w 0x16ec2d9860105d6 0x1d343fe851b02ba 0x205416c80d1100e 0x12e3c28291052a))) (q (q (w 0x12c01e80fb01cd 0xb643c2874d052a 0x54440a889f102a 0xfc068803b0dfa) (w 0x146413d8239021a 0x1e743f688070f0a 0xf60098089096e 0xd3c41788f10dd5)) (q (w 0xb4448e410d80aa 0x1a7c0de80a70afe 0x1c432b86270cd6 0x714086803f01a2) (w 0x2425b86e102fa 0xca408640a78042 0xd9c47c822a821b 0xc84086803f01a2)))) (q (q (q (w 0x85c315861310f6 0x15fc11a869f0d3a 0x29c3cf854f0272 0x843b781ab04f6) (w 0x1e4c39587910f2e 0xf40098089096e 0x4ac4e987288043 0x2425b82d70dda)) (q (w 0x5c30140a78dc2 0x1ad40b9809f131e 0x1d4c31181bb0382 0x5fa00bc0f1063e) (w 0x138c1f3834300da 0x63c29785310a1a 0x1b600483d308ca 0x33c022825f05c9))) (q (q (w 0x17044c78603058a 0x1b4338862b0bca 0x1bb407880170402 0x24394808b0256) (w 0x1c9c3bd82a10546 0x9ec05389d30532 0xa643bf80b50a32 0x8406f803f0bc6)) (q (w 0x1b8425b803d0112 0x34407440458026 0x1b63f4877f081a 0x6b431e8535152d) (w 0xd7c1c08111049a 0x21ec2c083d3016e 0x154430b864d1052 0x227431186270c52))))))) (q (q (q (q (q (q (w 0x112c3bd80a7063a 0x37c01f840d0b1a 0x7b405b40a7896e 0x183c335806107a6) (w 0x33e11c80d100e2 0x37c01f840d014e 0x246c00a40a7896e 0x124409587550c46)) (q (w 0x206c37b80ef1136 0x1de411c88fb093a 0x9ea00ac0df024e 0x1140368015014e) (w 0x8406f803f0dc2 0x12dc01e80130112 0x10340378786802b 0x37c01f85e30532))) (q (q (w 0xf400980890042 0x1e1a022c015096e 0x29e2068205019e 0x114053804d0ef1) (w 0x8406f803f002a 0x4c04484b7007a 0x1b428a81b4802b 0xfc4e988f70532)) (q (w 0xf54016888b11d2 0x2425b8089002a 0x14640e640158026 0xca441740218f5a) (w 0x18bc40581a8807b 0x1dc43d980090146 0xb7452d82a8808b 0x1864333892307a6)))) (q (q (q (w 0x20f42ef86b506b2 0x3c447d898f115e 0x4aa026c0d1081a 0xa9c040406d8dc2) (w 0x8e4255819b0cce 0x8640f0852e8113 0x1194092814b00be 0xb4416f85b30112)) (q (w 0xa6c085840d0012 0x1bc4059829d0526 0x17e39787a9009a 0x3fc00d835f04e1) (w 0xfe405b80f507ea 0x193c23b857b1382 0x21c434b85df0cd2 0x34420682391086))) (q (q (w 0x18438e401b8a9e 0xe4c1ca845d068a 0x6a2044c373091e 0x1bc4085808900be) (w 0x1cbc3d487b3009a 0x153c00d814d0ee2 0x134378806d0f6a 0x1cc4022803f081a)) (q (w 0x1dc411c827b13a6 0x4c00484b70042 0x1ecc3c487a90e5e 0xe7c00a87a70f5a) (w 0x264a00ac0150f5a 0x241de80cb0d02 0x94401e86e28037 0x13602a840501e2))))) (q (q (q (q (w 0x124418988d300d1 0x19c4315880480bf 0x11944b484ab0862 0x264413d40a3880a) (w 0xb6405183510c92 0x13437e805f102a 0x1541a783bd1326 0x201c3ce81270a96)) (q (w 0x1363c280130012 0x18c415b83b11061 0x5940b985bb00ca 0x5c23c84750c02) (w 0x12414a81bb0382 0xcd428c82370466 0xb5c01d898f098a 0x234a00bc0d101e2))) (q (q (w 0x1ffc32480a386a6 0x12442a4831306a2 0x21ba053c00902fa 0x60c030822f0096) (w 0xd2c27184d7072e 0x205416c878501a2 0x2ce03c88f28097 0x12c4b483510c92)) (q (w 0x1bf4053851904f6 0x146c026803f002e 0x1d343fe844b024e 0x243c288070f3a) (w 0xd1c0ec404b8026 0x40402588f6809b 0x2152025c0150fda 0xd4446c816d02de)))) (q (q (q (w 0x9205bc3bd0922 0x17a012c34d032a 0x17e2a580b706aa 0x199c2f2864d0be9) (w 0x5d408c40b78ce2 0x122437c84e305ae 0xed400740cf8922 0x117c1ef83c309c6)) (q (w 0x2c2080c009112a 0x159c1a189b30696 0x1694285850d0ad2 0xb442be40b18b4e) (w 0x33c08080ef0162 0x2c6186801f04f6 0x19c42ac85e5023d 0x10341e986631132))) (q (q (w 0x298436040cf85b2 0x40613d801f0632 0x5e410380810385 0x31436e80330d82) (w 0xd4400780110202 0x33c232847b0df2 0x1fc43a1880905b2 0x2c4186801f04f6)) (q (w 0xfc004840d062a 0x41c00981270036 0x4640e804b002a 0x1694286856907cd) (w 0x26b404140338b4e 0x15a432b85470ce2 0x264c26181c5017e 0x1014469829902fa)))))) (q (q (q (q (q (w 0x1541a785a3077a 0x151a040c0090a96 0x11942a688d305e6 0x12ac2bf83450742) (w 0x19c434f83f507e6 0x3440e286570caa 0xc4c3b781ab02fa 0x20e20681270026)) (q (w 0x1694376856704b5 0xd0a058c2d105ae 0xf9c1d98569149a 0x63c019844d05e6) (w 0xee449f40338912 0x153428586170686 0xc7444e8a0d0c46 0x23c24480b10066))) (q (q (w 0xacc09f4033816a 0x3d41fa84af0956 0x195c32a86710d3e 0x5f406884c5038a) (w 0x103404180330532 0x16341898081007e 0x4c00481270896 0x19c427a80948067)) (q (w 0xb641e982831132 0xd4405987288103 0x204232847b0dda 0x22e43c3803f04f6) (w 0x168c3b7877b0efe 0x37401340818012 0x1cc5178948804f 0xef44c98027122e)))) (q (q (q (w 0x20e004854b00aa 0x344206809707a5 0x3bc09089c0812b 0xe84396845f00f2) (w 0x85c37780f506a2 0xa64004879f0792 0x25e23280d1081a 0xb6403c83510ea1)) (q (w 0x270404281210f7e 0x1d42058c0d10012 0x117c52c83c30166 0x25c05880ef06fa) (w 0x34420682990012 0x116c00f409788ca 0x20c01f8095012e 0x4401980810532))) (q (q (w 0xce00980150096 0xfac37b80bf116d 0x49c1de805f1326 0x1e4400880150026) (w 0x28c3f340818066 0x12441a885490e7e 0x20401f84c50dee 0x54093817d0626)) (q (w 0x1de43c880130012 0x20600880330bc6 0x15fc05f854d0085 0x1541de84051326) (w 0x67420885808087 0x17dc0ec8189068e 0x9a404f863f0c96 0xd9c00c80ff01f6))))) (q (q (q (q (w 0xfc06880a91382 0x226c32688290086 0x1e6c31186270d6a 0x20428c87ef05b2) (w 0x1e4439e87790bc6 0x4422580330fd2 0xce00980150096 0x60c255860b0501)) (q (w 0xbc039890b08ca 0xa644c980bf004e 0x1542d183bd080a 0xf52040c0090a96) (w 0x23ca041c0110066 0x170c005863700c6 0x20401f808311d2 0x5402580110012))) (q (q (w 0xcc13180330026 0x23f2019c0210023 0xbc039890b099a 0xd3c1de8403004e) (w 0x9ec004854b00aa 0x5401985150f5e 0xbe00887ad0026 0x23c1cb80610715)) (q (w 0x12e23284890696 0xbcc3d585690a8d 0x3bc457834511a6 0x23ca040c17d08be) (w 0xf0c418873100c2 0x202041c0090742 0xf4a025c7710096 0x23e2068465016e)))) (q (q (q (w 0x12ac39883510f19 0x1ad4090866700f2 0x23c22f80ef1382 0x103406880830096) (w 0x14543d7802f007e 0x1eb43d9801504f6 0x4401987710f4e 0x20da008c0130012)) (q (w 0x5624084830852 0x190c017c1530df1 0x201c0628a1d131e 0x49c28c86990f2e) (w 0x1014186801f007e 0x32c346813b087a 0x106c0098011096e 0xc34474830d003e))) (q (q (w 0x111c4db83948067 0x12e004833f06e6 0x1e5c403820b1011 0x12c21e85190d32) (w 0x32c122830d003e 0x257c2598405096e 0x49c0098033145e 0x8640e80210022)) (q (w 0xecc36280870931 0x56c530816f048e 0x2408b8373087a 0xa240b74033890a) (w 0x24019835100d2 0x91435e4033890a 0x12142598033030a 0xc3400f81270012)))))))) (q (q (q (q (q (q (q (w 0xce00980210022 0x3c421e81e70bf1 0x49c08b86f906e6 0x12e28c87970012) (w 0x1c940628a1d0259 0x12c0a781530d32 0x1e5c403880905b2 0x257c25984050a32)) (q (w 0x6c01f8033145e 0x84008830d003e 0xc3400f841b0026 0x7cc463401b903a) (w 0x8625986c50686 0x189c32b869f1319 0x1e5c367807104f6 0x285c30740338f3a))) (q (q (w 0xcc11c804b911e 0xfc0e281a9110a 0x2d420287cb087a 0x24370813b1252) (w 0x6c0088013090a 0x15d203cc88b0067 0x14540a9862310fa 0x26840bb824b1136)) (q (w 0x23a414c89d311f6 0x1e41ea80d111ee 0x12dc019802d007e 0x4400d80130012) (w 0x56c1b9843c8067 0x283a03cc009022e 0x6a44428883122a 0xd4403480a7007e)))) (q (q (q (w 0x1e43b4805f029e 0x12cc2028053031e 0xcc1898013090a 0x17e00d81270022) (w 0xe5a034c4f1108d 0x111c1a588c713da 0x1e40a7835100d2 0xc4c02f84930136)) (q (w 0x49c24280330966 0x4c004801b0022 0x1b3c2e9808c8067 0x3440a7869f0bc2) (w 0x1efc174857f00e2 0x43409c854f007e 0x1cac3ce81ab0f3e 0x2d420284b70896))) (q (q (w 0xcc517895f0966 0x17e00d80110026 0x1c60d488851231 0x1041a280f1115d) (w 0x10b41b9803f0726 0x10143df8071087a 0x12cc05a805f0472 0x4c0198a2f12be)) (q (w 0x1b92020c01b0022 0x227c44d88150c72 0x53c0d4888504fe 0x2d402f82390082) (w 0x28bc4af84b3080a 0x6c01980110026 0x10400d83d48083 0x1c6020888a80bf))))) (q (q (q (q (w 0x2363a582990d05 0x1c4046889f04c1 0xb401f805f01a2 0xcc00d84b70082) (w 0x1d84059816e805b 0x1a40a78351088e 0x257c02984b300f2 0x1060048a2f0626)) (q (w 0x6c019802d07aa 0x17e09380130022 0x5602a801500d1 0x21444580f10495) (w 0x10441a340698f7e 0x9a407a83f70c7e 0x117c0b080190742 0x226c32680ef06ce))) (q (q (w 0xb6431180850152 0x222c47b82610f36 0x3440468069090e 0x10402f8015007e) (w 0x4c0938033005a 0x12a00cc01b0022 0x10f401f81a9110a 0x1b8409d8929080a)) (q (w 0x643b887890472 0x4c00884850036 0xb600c87ad073e 0x10140d482ad111d) (w 0x34425b84b3029e 0x34404c84010de2 0x274c3988045007e 0xb43da8519003e)))) (q (q (q (w 0x2400884b70472 0x1eb43d987890026 0xb600d80190ee2 0xe7c06880830101) (w 0x121425984050626 0x5401f87ad024e 0x1041cf40338ee2 0x643d6802d0066)) (q (w 0x6c0088013024e 0x4e27e86b08023 0x208a00cc9d500dd 0x3bc1be401b86de) (w 0x7cc116402d810a 0xce0ee898511ca 0x6bc4638133000d 0x7744c283a90066))) (q (q (w 0x1e27089471196 0x161a019c4ed1021 0xc4a022c5650562 0xd0a025c53f051a) (w 0x84c190405f8ad6 0x44c454406f852a 0x1c61b685610b3e 0xb0a03cc92d0235)) (q (w 0x177c107861904aa 0x20f40948085056e 0x1534009896c8103 0x275c13682d9051e) (w 0x4e05a87870b36 0x722041c5150e85 0xd5c1a1408d82de 0xdcc1d083b9152e)))))) (q (q (q (q (q (w 0x9a4230845f0c7e 0x158c4f5408f81de 0x12ac33b8906812b 0x24013807308ca) (w 0x264c05f8055080a 0xe340004027877a 0x26618188ee812f 0x1c9204fc4bb100d)) (q (w 0x24ca017c27b005e 0x273c0ac84d7013e 0x1dfc1fa8345072e 0x23a411388070602) (w 0x22ac41480010fd2 0x28e00083a2813f 0x17841fc898f005d 0x34418180a3013e))) (q (q (w 0x1dfc00088070fd2 0xbe01f838d0602 0xbe017838d0f2d 0xc0401784b70055) (w 0x5401380988057 0xc04017802b0a96 0x35406c808c8057 0x5641f886cc805f)) (q (w 0x154259803f08ca 0x1e143bc8777006a 0x1a6201ac301016a 0x8e408188df02b2) (w 0x23bc3cb88070fba 0xac01a827b003e 0xa6c25f4035812e 0x73c1198a0706fe)))) (q (q (q (w 0x100417084b112f2 0x40c3a188090342 0x1be42ef88bb0c32 0x89c4408056811b) (w 0x344046885080af 0x201c3cb803f02aa 0xdbc097408d8fba 0x22443ae81a112a2)) (q (w 0x15c046834f02aa 0x145c47787970fba 0xd43bf88e9003e 0xc04015809704f6) (w 0x25e400d86c08057 0x92c1578471075a 0x18640f181e5024e 0xaa00dc8bb118a))) (q (q (w 0x206a015c1150606 0x43f44035851e 0xa2c4df806a8003 0x15e04980a50b8e) (w 0x172000c38d0001 0x1b3c275829d0fe6 0x151a01fc03f0f3a 0x252c00f406b87d2)) (q (w 0x24e4e98636811b 0x25e46180e5098d 0x266403805d0db9 0x8b203ec1e500f9) (w 0x794189409f83ca 0x1d603a801e8147 0x1a1a03dc07b003d 0x208c00f40a583ca))))) (q (q (q (q (w 0x2a60f28a10814f 0x7a058c1e51145 0x79401840b38daa 0x2de1c2801e8063) (w 0x7a029c053003d 0x79400140c58212 0x32e2eb801e8007 0x1c92067c9d3003d)) (q (w 0x79402540d583ca 0x18e031801e8097 0x7a06cc18f003d 0x4c00f40938126) (w 0x86010801e8027 0x7a04dc09b003d 0x17c2c4401b8036 0x15400e401f89ce))) (q (q (w 0xf3202fc405081e 0xe3438c40dd93ca 0x600081490056 0x188c1eb864d0121) (w 0xa640de8541113a 0x2460a786c88057 0x396428888d1205 0x100207ac2b90639)) (q (w 0x2124385410181a2 0x4264528280820f 0x162a02dc06f00b5 0x1c2200fc96b003e) (w 0x11ac53a406f9092 0x26c415888a8821b 0x1be2088c96b0b36 0x1052050c6dd0142)))) (q (q (q (w 0xdbc05341158002 0x4663468434822f 0x4408fc84911b5 0x7f425c41218002) (w 0x241c030807b11b6 0x16a092c4b70c2a 0xb4c16a86850c46 0x206c07a860d1136)) (q (w 0x45c360405b8472 0x78c1d3804f1096 0x236c2bc858d0d1a 0x484092801d06ba) (w 0x9d408a888b0472 0x13e28a87430fe2 0x13c14b801f0db9 0x1fc43a1805b051e))) (q (q (w 0x742bc858d0a2a 0x222c11c8121024a 0x7e46d8275022a 0x20640dc826b0441) (w 0x92c24f811903c6 0x236c1ae801f0076 0x49400e84b70e8a 0x45444582390242)) (q (w 0x6e201dc84904ea 0x224c00481e313aa 0x1d1446d801f02ee 0x49400e84b7019e) (w 0x45444582390242 0x7e424803b04ea 0x19c4073822b1141 0x340bd808b0caa))))))) (q (q (q (q (q (q (w 0x14543f887e9001e 0x3d414a82910106 0x24a006c23905b2 0x3201dc0090016) (w 0x2401d8515058e 0x404072824b03c6 0x494076801d06ba 0x12dc13a88db019e)) (q (w 0x222c11c801f04c2 0x19d44248001082a 0x25c13281b6801b 0x7e00682751186) (w 0x11041b480350039 0xd613a803705de 0x1fa201bc07b120d 0x23dc28a82990192))) (q (q (w 0x212438d404f822a 0x19d4000801100b7 0xe24053404f809e 0x24ec24f81350b42) (w 0xe241ca409384b2 0x21ec0578532812f 0xc8427b862908ca 0xbec17c89b2815f)) (q (w 0xa3c4a3818709d2 0x1454360887d015e 0x342b080010126 0xc7c29280808127) (w 0x1ad4024862308f2 0x82400e80d11382 0x3c416b88650dba 0x145412587f10e86)))) (q (q (q (w 0x13c44582750126 0x12608f83c5022a 0x241c40c800500c5 0x16424871b00f2) (w 0x18c49280970269 0x1e62b0800b0922 0x18642de85910069 0x3842ef85e1046e)) (q (w 0x222c0f1881910a2 0x212438d8005003a 0x9d4006804f0092 0x1e400b86fa806b) (w 0x1d1c44580350896 0x1400e88030fea 0x1c6c00087af0fd6 0x3402780491092))) (q (q (w 0x2f2002c67504ea 0x158c24584390772 0x1413040178136 0x30c43a81e2806b) (w 0x1b741948719052e 0xde1048441006e 0x1b041fc806500ad 0x3fc00b86b510f6)) (q (w 0x1a4311862901f6 0xb640008a59010a 0x3443f880050106 0xd428a8037003a) (w 0x34445804f022a 0x25424c401784ea 0x9a44e0404984b2 0x188c032828b0d6a))))) (q (q (q (q (w 0x1b0452f886f0b06 0xa54191804910fa 0x102c2038017051e 0x1fc404182d90002) (w 0x145401b801d01a2 0x222c0278115006a 0x296202bc275001a 0xbaa016c2d9005a)) (q (w 0x1b0443781c3043e 0xb4147804910fa 0x5a024c7f105b2 0x12420580570522) (w 0x7406880830002 0x45401a8515006e 0x9d4006888b009e 0x1ad428f8a4e802f))) (q (q (w 0xb6413a81d10be6 0xa5c01640498a2a 0x12400b86a70dba 0xdc00e800501a2) (w 0x13c08a80350a2a 0x1c62002c2751116 0x1628a80051092 0x2403188f30c6d)) (q (w 0x11ac0a3400b8016 0x2c0f1881910a2 0x13c13a8209003a 0x454445803505b2) (w 0x72005c0051006 0x17c01d802d004e 0x1b7c14b80c30486 0x222c00682750016)))) (q (q (q (w 0x16c0028035022a 0x1633a8263000a 0x78a005c3ab0965 0x4c41a288af0206) (w 0x48c46d84c308c2 0x5e0ef88490a92 0xe2400b80a702b5 0x74449896505de)) (q (w 0x10ac21d843f12a6 0x158436d8849080a 0x9d40008121003e 0x5e002888b001a) (w 0x1b7404c80dd0b01 0x7e13a801d0de6 0x263c2ef832d0035 0x98421f814f0496))) (q (q (w 0x104c026401b8046 0x9a4047863f0c96 0x3ec03281e30c9a 0x219443788750c46) (w 0x21f43608297140a 0xb6428a80830dba 0x2c230402784c2 0x1b7c121886501de)) (q (w 0x40a98495004e 0x6c13082d90046 0x9d415f801d06ba 0x45400b812111b6) (w 0x2e006888b000a 0x6c005874100d1 0x236c15f801d06ba 0x1444582750002)))))) (q (q (q (q (q (w 0x21240908017022a 0x4408340058cea 0x1eb428c800b8002 0x44037400d8002) (w 0xd7c0e340178002 0x20a402882570b02 0x119423c83d701ee 0x41444e862701a6)) (q (w 0xb5c339809d0a82 0x1884045806d0dce 0x150c0028009019e 0x7401c87150e02) (w 0x1c7c00684b701be 0x9d400b80010022 0x24d407980da8037 0x150c0028137122a))) (q (q (w 0x12dc06f801d0072 0x4008871f001a 0x1b9c00d8275002e 0x7400d871104de) (w 0x9d4389871f01be 0x12dc00680010022 0x18e200dc849002e 0x10f43648167108a)) (q (w 0xcc42028a0d0a16 0x12dc002800d01be 0x9d42a1801b002e 0x212400080110e3e) (w 0x152406c89428037 0x124409b402383b6 0x8e13a8023004f 0xbf40cc82530ab9)))) (q (q (q (w 0x11941eb84790736 0x153443d84ab095e 0xb5c339889d0c52 0xe435980230dce) (w 0x150c38f871500a6 0x163413a87090e26 0x1400680010022 0x82011c8490036)) (q (w 0x15a42a3850b07ba 0x10144a182f3141a 0x1c7c440833101b2 0x400881db0a86) (w 0x9d4011801b001a 0x9e200dc849000a 0x8600d80010022 0x37c00e80c700b1))) (q (q (w 0x8e13a84b701d2 0xd1400e813d0131 0x8f447281b11216 0x152448a89b309ca) (w 0x76c13a8023004e 0x3a011c8071212 0x1dc004893f0786 0x1194236807f0fba)) (q (w 0x153430b887b0956 0x19cc44e86230c52 0xe401186f905ae 0x23b43cb8909100e) (w 0x3400280010a32 0x7a007c0210036 0x1934414850b1252 0x188c31380c11136))))) (q (q (q (q (w 0x220419880a1080a 0x14643cb81450282 0x8400d800d0532 0x6c1278005001e) (w 0x23ac1478a86801f 0x134c45481830ada 0x13840ed84b7016e 0x31c08484d88037)) (q (w 0x1b5a010c7910d9e 0x6c49c8611088a 0x142c212801d0042 0xac446b8133015a) (w 0x2a1c2028365051e 0x22a42b6837113ae 0x13440628183068a 0x9d425b84d30062))) (q (q (w 0x1400784e103b6 0x1e02980068037 0x6c00087970a32 0x1a010c005001e) (w 0x3c002801b0002 0xf740998896800f 0x8c40c1886d118e 0xa3c465881b06ce)) (q (w 0x13e400e84e1128e 0x136434c402384ea 0x188c526864d0222 0x231c19083450266) (w 0x76c0c181e909ae 0x251c14788cb0ac2 0x9d427c801d09c2 0x11c1588416804f)))) (q (q (q (w 0x9f406382310dba 0xb614781db0502 0x226c31181750641 0x14643d68027005a) (w 0x13e400e815f000e 0x6c4a3828f0042 0x1413a800109c2 0x44422a4007801e)) (q (w 0x1c27083a912a6 0x140ed82750002 0x4cc5264007801e 0x88c384400f8676) (w 0x6e00080110f2e 0x134a010c8490e41 0xb040c180d711fe 0x226c30b882911d6))) (q (q (w 0x4452c86230c4e 0xb6411c84b70002 0x9c4248542804f 0x84000801104ea) (w 0x340008011000e 0xe410240278036 0x23b440488071212 0x3400d80270a32)) (q (w 0x82006c0070002 0x6e0008011000e 0xd441a280b3072d 0xe041af84650056) (w 0x10c25784ab003a 0x21ec38886e70b02 0x50c1e4889b1052 0xe431186270c52))))))))) (q (q (q (q (q (q (w 0x1c7c38a871314b2 0x400882750a86 0x5c00d82d9001a 0x2ea005c8490016) (w 0x1194004835100ee 0xf2425587dd0df2 0x18a401c887b0286 0x20241bd88071212)) (q (w 0x23b413c87ad0f2e 0x1c13a800b0a32 0x2e00680010022 0x51428984db007d) (w 0xe5c4838395068a 0x44003870900f6 0x36002800b0002 0x74373805d0121))) (q (q (w 0x22ec1a2834f075a 0x3f430b864d110e 0x10431186250e22 0x1c2c38c872114b2) (w 0x1c13a85430e3e 0x2c0008011000a 0x36424800d004e 0x28bc07c895f0031)) (q (w 0x1e5c00087ad000a 0x3f200bc0071012 0x7a00ac015069e 0x20a400b8015028a) (w 0x189c0a0889b0c9a 0x1c6440389090c46 0x3428c87ad06f6 0x2c000801104ea)))) (q (q (q (w 0xe52005c005000e 0x13844c28513034a 0x5623d89f6801b 0x1c25b800d121d) (w 0x5e13a80050016 0x660b78169121d 0x259c45480450c81 0x13840ee80330fa6)) (q (w 0x2c00384f9002e 0x13fc0514017800a 0x11ec00486f906a2 0x29d425b87dd08ca) (w 0x1eb43cb8809021a 0x5c28c88ed0062 0x2c00382750002 0x22bc42f4017800a))) (q (q (w 0x1954077828f0c56 0xdc41fa80b9150e 0x22a426e816f0aca 0x1f4c065808d00ea) (w 0x13e400e81dd0002 0x10144dd8201071e 0xe5404384b3087e 0xe4c1a2853112b6)) (q (w 0x243c25b84e10a26 0x9d40038017001a 0x1ac200dc00b000a 0x2a1c16c82970a9a) (w 0xf943d687970dba 0x21c00d8519014a 0x12cc27e8395087e 0x14c44fe895b0a26))))) (q (q (q (q (w 0x1384003800103ba 0x1600b80050016 0xf52003c8490e0d 0x1a005c70f000a) (w 0x132400940078022 0x1dc40058007016a 0x1c3c002876f0002 0x40088279000f)) (q (w 0x14303400b861e 0x2e0058005800e 0x4600380010145 0x4e12383c310d9) (w 0x4c0b7816d0a89 0x4e2b088410012 0x251c0ef84cb0239 0x21b41208285050e))) (q (q (w 0x15840898013098e 0x5e33a80068027 0x243c4e581dd0d21 0x6e2708a63096e) (w 0x2e200fc9c9000d 0x7741c788a906e2 0x29d423d86f90216 0x146447687ad1012)) (q (w 0x1d140b4825d003e 0x2425b890f1396 0x1c00d84e11082 0x40058011002e) (w 0x146407587dc8043 0x6c010801f803e 0x1c008800b0002 0x29fc4fe4021802e)))) (q (q (q (w 0xf0c2a38563107e 0x2400c8071048e 0xf744f040279082 0x132400989470bb6) (w 0x7c01384f909c2 0x8400880270002 0x4e00b800b000e 0x9e200fc5130729)) (q (w 0x27a009c0070026 0x12dc3518395010e 0x7744c2801b0a26 0x1c008800109c2) (w 0x12a00dc0170016 0x634089807d01c6 0x22a404389a90556 0x113c4a98389072a))) (q (q (w 0xcc4fe898506da 0x6c27084f903ba 0x1c00888410002 0xc3c00b80130016) (w 0x7740554001800a 0x1e0878000800b 0x2005c3070001 0xc2c00040118396)) (q (w 0x5e16680008027 0x200dc2ff0001 0x92400040218592 0xae51c8000804f) (w 0x2016c91f0001 0xbb400040358596 0x24242d6801c8003 0x1d743d68031069e)))))) (q (q (q (q (q (w 0x14640f881eb0cea 0xde00d84b70022 0x2c201cc6750021 0xa648388d10052) (w 0x242423380d1003a 0xc400d85190f5a 0x12dc00880370072 0x44303801104f2)) (q (w 0x1b1c53086488063 0x1eb44848466806f 0x24242d6403b8a32 0x7c40f587ad007f) (w 0x74068803b0a32 0x4c00580308083 0x10e20d80108063 0x2fc13c875d08cd))) (q (q (w 0x442d183bd1326 0x1d241a780310016 0x13e40d484490086 0x11e01c80550016) (w 0xde405480870cc1 0xe5c023888109e2 0x1541a788910006 0x17d2001c0390022)) (q (w 0x101430885bf0ca6 0x11c01180b4808f 0xc4005801d0016 0xc0b384c9000a) (w 0xeca002c0390016 0xc41a183df002e 0x142c01588948047 0x239a011c4890046)))) (q (q (q (w 0x44233802b83d6 0x9e400580110c0e 0x59c00e80110086 0x2c00180050352) (w 0xb44dd80188007 0x28bc270895f0a26 0x2352002c0090062 0x135c2028061068a)) (q (w 0x13840068033003e 0xc400584f9003a 0xe427c816704f2 0xe001800b0022) (w 0x119c0f581f10ed5 0x1d740618466801b 0x2c1a786dd0efe 0x1dfa00cc0110a32))) (q (q (w 0x59c28c86dd001a 0xc0d480110032 0x4413c80430016 0x55c001c01b0026) (w 0x1584007896a801b 0x138400180310236 0xc43e28072801f 0x238400a4019800e)) (q (w 0x4428c83e50df2 0xe4476800f002b 0x249c41f401f8022 0xc018808912d6) (w 0x7401c800f000e 0x1e021801f0032 0x181a007c14b0005 0xc6a003c011000e))))) (q (q (q (q (w 0x158427c81db056a 0xc01884e1008a 0x7e10480028033 0x64021801511d9) (w 0x5600880070072 0x119c1c5828f0b35 0x146447680d50be6 0x740688015001e)) (q (w 0xe400c8043003e 0x42003c0070022 0x9e4003877f0a32 0x9436540078022) (w 0xef400b8021067a 0x12342d3400f8062 0xd40ca88370a16 0xef400783b30a8e))) (q (q (w 0x24ec011400f8062 0x74068803b00c2 0xe40038011001e 0x411480a8801f) (w 0x20bc21381950cc2 0xc008802900aa 0x3c01c80310fb6 0x7c40f5803e8003)) (q (w 0x74068803b0a32 0x1c00880430002 0x152000c0110c0e 0xb2007c003007a) (w 0x126401383c300d6 0x260048031006e 0x2414c802b0021 0xec03080670086)))) (q (q (q (w 0x44007801d01a2 0x260088607000e 0x14643ee85f313a1 0xbc4c983a111da) (w 0x109c1c9816306de 0x4402a834f080a 0x10400080090006 0x4430380070022)) (q (w 0x6005801104f2 0xc018843f0db5 0xc2168054800f 0x35401d40098002) (w 0x44004801d01a2 0x4003800302ae 0x4413c80110c0e 0x440028674800f))) (q (q (w 0x2002c001000e 0x77433a4007801a 0x26c4002801f0636 0xc008843f019a) (w 0xea000c0310002 0x146406a877f01a2 0x4004801d000e 0x2c00882790022)) (w 0x1b0026 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h80 h95 h97 h103 h104 h115 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1182,(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨Z354,(R (R Z1366 u31 31) u59 59),Z2356,Z3823⟩,⟨Z633,(R u127 (R u95 Z1586 95) 127),Z2762,Z3961⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),Z4046⟩⟩,⟨⟨(R u1 Z104 1),Z1218,Z2247,Z3613⟩,⟨(R u65 Z447 65),Z1407,Z2377,Z3866⟩,⟨(R Z695 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u55 Z2865 55),Z3980⟩,⟨(R u18 Z982 18),Z2064,(R (R Z3224 u125 125) u128 128),Z4065⟩⟩,⟨⟨(R u1 Z200 1),Z1265,Z2269,Z3670⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),(R Z3913 u117 117)⟩,⟨(R u80 Z807 80),(R u98 Z1742 98),Z2948,Z4004⟩,⟨Z1043,Z2106,Z3339,Z4099⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3741⟩,⟨Z558,Z1510,(R u115 Z2678 115),Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),Z2992,Z4026⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3463,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4161 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1191,Z2227,Z3560⟩,⟨(R u80 Z393 80),(R u95 Z1378 95),Z2361,Z3840⟩,⟨Z650,(R u127 (R u95 Z1594 95) 127),Z2776,Z3965⟩,⟨(R Z940 u51 51),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),Z4050⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2254,Z3618⟩,⟨Z455,Z1424,Z2446,Z3875⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u95 (R u80 Z1640 80) 95),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3984⟩,⟨(R u82 Z997 82),Z2077,(R Z3229 u128 128),Z4071⟩⟩,⟨⟨(R u1 Z211 1),Z1280,Z2275,Z3704⟩,⟨Z524,(R u95 Z1474 95),(R u98 (R u82 Z2587 82) 98),Z3919⟩,⟨(R u80 Z813 80),(R u103 Z1777 103),(R Z2962 u123 123),Z4010⟩,⟨(R u18 Z1077 18),(R Z2115 u97 97),Z3412,Z4116⟩⟩,⟨⟨Z314,(R u82 Z1323 82),Z2331,Z3759⟩,⟨(R Z590 u16 16),Z1516,(R u115 Z2682 115),Z3942⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2998,Z4031⟩,⟨(R u55 Z1136 55),(R u98 Z2160 98),Z3489,(R Z4136 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4165,Z88,Z88⟩,Z1199,Z2231,Z3578⟩,⟨(R u1 Z417 1),Z1395,Z2365,Z3849⟩,⟨Z657,(R u127 (R u95 Z1599 95) 127),(R Z2802 u117 117),Z3971⟩,⟨(R u115 Z962 115),(R u103 Z1997 103),(R (R Z3198 u61 61) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2258,Z3633⟩,⟨(R Z484 u2 2),Z1436,(R u80 Z2474 80),Z3881⟩,⟨(R u95 (R u80 Z753 80) 95),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3988⟩,⟨(R u82 Z1009 82),Z2089,Z3321,Z4076⟩⟩,⟨⟨(R u65 Z231 65),Z1287,(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z531,Z1500,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3925⟩,⟨(R u80 Z817 80),(R u103 Z1790 103),Z2968,Z4016⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3437,Z4121⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1332 82),Z2339,Z3764⟩,⟨Z621,Z1536,Z2699,Z3946⟩,⟨(R u18 Z894 18),(R Z1875 u39 39),Z3013,Z4035⟩,⟨(R u55 Z1148 55),(R Z2192 u47 47),Z3496,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1212,Z2236,Z3591⟩,⟨(R u65 Z440 65),Z1401,Z2370,Z3860⟩,⟨Z671,(R (R Z1627 u16 16) u31 31),(R u63 (R u55 Z2821 55) 63),(R Z3976 u117 117)⟩,⟨(R u18 Z971 18),Z2026,Z3220,Z4061⟩⟩,⟨⟨(R Z188 u66 66),Z1248,Z2265,Z3641⟩,⟨Z491,Z1443,(R (R Z2539 u97 97) u117 117),Z3903⟩,⟨(R u95 Z764 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨Z1025,Z2096,Z3327,Z4083⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),Z2320,Z3733⟩,⟨Z547,Z1504,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3931⟩,⟨(R u80 Z822 80),(R u34 Z1800 34),Z2978,Z4020⟩,⟨(R u82 Z1109 82),(R u34 Z2135 34),Z3456,Z4125⟩⟩,⟨⟨(R u103 Z345 103),Z1355,Z2344,Z3794⟩,⟨Z628,Z1545,(R u55 Z2713 55),(R Z3956 u117 117)⟩,⟨(R u82 Z909 82),(R (R Z1903 u97 97) u117 117),Z3071,Z4041⟩,⟨(R u95 Z1166 95),Z2198,Z3510,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4158 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1184,(R (R Z2222 u111 111) u123 123),Z3547⟩,⟨Z363,(R (R Z1367 u31 31) u59 59),Z2357,Z3833⟩,⟨Z634,(R u127 (R u95 Z1588 95) 127),Z2767,Z3962⟩,⟨Z917,(R u34 Z1917 34),(R Z3097 u64 64),Z4047⟩⟩,⟨⟨(R u65 Z115 65),Z1223,Z2250,Z3614⟩,⟨(R u65 Z449 65),Z1412,Z2380,Z3868⟩,⟨(R u80 Z700 80),(R u95 (R u80 Z1635 80) 95),(R u55 Z2866 55),Z3981⟩,⟨(R u18 Z983 18),Z2067,(R (R Z3225 u125 125) u128 128),Z4068⟩⟩,⟨⟨(R u1 Z205 1),Z1271,Z2270,Z3690⟩,⟨Z518,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨(R u80 Z809 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2959 u123 123) u125 125),(R Z4007 u117 117)⟩,⟨Z1046,Z2109,Z3341,Z4101⟩⟩,⟨⟨Z302,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨Z560,Z1513,(R u115 Z2679 115),Z3938⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z2994,Z4027⟩,⟨Z1126,(R u98 Z2154 98),Z3465,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4162,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1192,Z2228,Z3572⟩,⟨Z406,(R u95 Z1384 95),Z2362,Z3841⟩,⟨Z651,(R u127 (R u95 Z1595 95) 127),Z2793,Z3966⟩,⟨(R u115 Z950 115),(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128),Z4051⟩⟩,⟨⟨(R u65 Z127 65),Z1228,Z2255,Z3619⟩,⟨Z460,Z1429,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3876⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),Z3985⟩,⟨(R u82 Z998 82),Z2080,Z3317,Z4072⟩⟩,⟨⟨(R u1 Z212 1),Z1282,Z2276,Z3706⟩,⟨Z525,(R u95 Z1476 95),(R u115 Z2623 115),Z3922⟩,⟨(R u80 Z814 80),(R u115 (R u103 Z1778 103) 115),(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨(R u18 Z1081 18),Z2117,Z3417,Z4117⟩⟩,⟨⟨(R Z323 u39 39),(R u82 Z1325 82),Z2332,Z3760⟩,⟨(R u80 Z608 80),Z1530,Z2690,Z3943⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z3003,Z4032⟩,⟨(R u55 Z1139 55),Z2166,Z3491,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4166,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1200,Z2232,Z3579⟩,⟨(R u1 Z421 1),Z1398,Z2367,Z3854⟩,⟨Z659,(R u95 Z1600 95),(R Z2804 u117 117),Z3972⟩,⟨(R u115 Z963 115),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),(R (R Z3199 u61 61) u64 64),Z4057⟩⟩,⟨⟨Z139,Z1236,Z2259,Z3635⟩,⟨Z486,Z1439,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3897⟩,⟨(R u80 Z755 80),(R u34 Z1714 34),Z2912,Z3989⟩,⟨(R u82 Z1011 82),Z2091,Z3323,Z4077⟩⟩,⟨⟨(R u65 Z232 65),Z1288,(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z532,Z1501,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3926⟩,⟨(R u80 Z818 80),(R u115 (R u103 Z1791 103) 115),Z2969,Z4017⟩,⟨(R u18 Z1088 18),(R u34 Z2131 34),Z3439,Z4122⟩⟩,⟨⟨(R u103 Z341 103),Z1337,Z2341,Z3765⟩,⟨Z622,Z1539,(R u55 Z2703 55),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1880 103),Z3015,Z4036⟩,⟨(R u95 Z1160 95),(R (R Z2193 u47 47) u59 59),Z3498,(R Z4144 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,Z2240,Z3593⟩,⟨(R u65 Z441 65),Z1403,Z2371,Z3861⟩,⟨Z678,(R (R Z1628 u31 31) u64 64),Z2859,Z3977⟩,⟨(R u18 Z972 18),Z2029,Z3221,Z4062⟩⟩,⟨⟨(R Z190 u66 66),Z1251,Z2266,Z3642⟩,⟨Z497,Z1445,(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨(R u95 Z767 95),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨Z1032,Z2097,Z3328,(R Z4093 u117 117)⟩⟩,⟨⟨Z247,(R u18 Z1302 18),(R (R Z2323 u111 111) u125 125),Z3735⟩,⟨Z548,Z1507,Z2647,Z3933⟩,⟨(R u80 Z824 80),(R u34 Z1802 34),Z2989,Z4023⟩,⟨(R u82 Z1113 82),(R u34 Z2137 34),Z3458,Z4126⟩⟩,⟨⟨(R u103 Z346 103),(R Z1362 u31 31),Z2345,Z3799⟩,⟨Z630,Z1546,(R u55 Z2716 55),Z3957⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64),Z4042⟩,⟨(R u95 Z1169 95),(R (R Z2217 u111 111) u123 123),Z3521,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4159 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,Z2223,Z3553⟩,⟨(R u80 Z384 80),(R u95 Z1368 95),Z2358,Z3835⟩,⟨Z643,(R u127 (R u95 Z1589 95) 127),Z2768,Z3963⟩,⟨Z922,(R u34 Z1918 34),(R (R Z3118 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u65 Z117 65),Z1224,Z2252,Z3615⟩,⟨(R u65 Z450 65),Z1413,Z2381,Z3873⟩,⟨Z722,(R u95 Z1637 95),(R u55 Z2869 55),Z3982⟩,⟨(R u18 Z985 18),Z2070,(R (R Z3226 u125 125) u128 128),Z4069⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2271,Z3697⟩,⟨Z519,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨(R u80 Z810 80),Z1746,(R (R Z2960 u123 123) u125 125),(R Z4008 u117 117)⟩,⟨(R Z1074 u117 117),(R Z2112 u97 97),Z3384,Z4114⟩⟩,⟨⟨Z305,(R u82 Z1319 82),Z2329,Z3756⟩,⟨Z565,Z1514,(R u115 Z2680 115),Z3939⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2995,(R Z4029 u117 117)⟩,⟨Z1129,(R u98 Z2157 98),Z3467,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4163,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,Z2229,Z3574⟩,⟨(R u1 Z411 1),(R Z1391 u123 123),Z2363,Z3847⟩,⟨Z653,(R u127 (R u95 Z1597 95) 127),Z2794,Z3967⟩,⟨(R u115 Z952 115),(R u98 Z1948 98),Z3177,Z4054⟩⟩,⟨⟨(R u65 Z128 65),Z1229,Z2256,Z3620⟩,⟨Z472,Z1430,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3878⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2908 u104 104) u119 119),Z3986⟩,⟨(R u82 Z1000 82),Z2086,Z3318,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1283,Z2283,Z3716⟩,⟨Z529,(R u95 Z1485 95),(R u115 Z2624 115),Z3923⟩,⟨(R u80 Z815 80),(R u115 Z1780 115),Z2965,Z4013⟩,⟨(R u18 Z1082 18),(R u34 Z2119 34),Z3432,(R Z4119 u117 117)⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1329 82),Z2333,Z3762⟩,⟨Z615,Z1533,Z2691,Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1850 u104 104),Z3004,Z4033⟩,⟨(R u55 Z1142 55),Z2170,Z3493,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4167,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1202,Z2233,Z3582⟩,⟨(R u1 Z423 1),Z1399,Z2368,Z3858⟩,⟨Z663,Z1606,(R u63 (R u55 Z2808 55) 63),Z3973⟩,⟨Z964,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4058⟩⟩,⟨⟨Z172,Z1242,Z2261,Z3637⟩,⟨Z488,Z1440,Z2488,Z3900⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1719 34),Z2922,Z3995⟩,⟨(R u82 Z1012 82),Z2093,Z3324,Z4078⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z542,Z1502,(R (R u115 Z2643 115) u119 119),Z3929⟩,⟨(R u80 Z819 80),(R u115 Z1792 115),Z2971,Z4018⟩,⟨(R u18 Z1089 18),(R u34 Z2132 34),Z3445,Z4123⟩⟩,⟨⟨(R u103 Z342 103),Z1341,Z2342,Z3774⟩,⟨Z625,Z1541,(R u55 Z2704 55),Z3951⟩,⟨(R u82 Z903 82),(R u103 Z1882 103),Z3016,Z4039⟩,⟨Z1161,(R (R Z2195 u47 47) u59 59),Z3500,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1215,Z2241,Z3595⟩,⟨(R u65 Z443 65),Z1404,Z2374,Z3863⟩,⟨Z690,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 Z2862 55),Z3978⟩,⟨(R u18 Z974 18),Z2031,Z3222,Z4063⟩⟩,⟨⟨Z194,Z1259,Z2267,Z3644⟩,⟨Z498,Z1447,(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R u80 Z804 80),(R u98 Z1736 98),Z2946,Z3999⟩,⟨Z1037,Z2102,Z3333,Z4095⟩⟩,⟨⟨Z262,(R u18 Z1303 18),(R Z2324 u111 111),Z3737⟩,⟨Z551,Z1508,(R Z2668 u51 51),(R Z3935 u117 117)⟩,⟨(R u80 Z827 80),(R u34 Z1810 34),Z2990,Z4024⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3460,(R Z4128 u117 117)⟩⟩,⟨⟨Z347,(R (R Z1363 u31 31) u59 59),Z2354,Z3813⟩,⟨Z631,Z1547,Z2753,Z3959⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64),Z4043⟩,⟨(R u95 Z1172 95),(R Z2218 u111 111),Z3524,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4160 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1190,Z2224,Z3559⟩,⟨(R u80 Z387 80),(R u95 Z1372 95),Z2359,Z3837⟩,⟨Z648,(R u127 (R u95 Z1592 95) 127),Z2773,Z3964⟩,⟨Z934,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z125 65),Z1226,Z2253,Z3616⟩,⟨(R u65 Z452 65),Z1420,Z2435,Z3874⟩,⟨Z724,(R u95 (R u80 Z1638 80) 95),Z2898,Z3983⟩,⟨Z995,Z2076,(R (R Z3227 u125 125) u128 128),Z4070⟩⟩,⟨⟨(R u1 Z207 1),Z1277,Z2273,Z3703⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3916⟩,⟨(R u80 Z812 80),(R (R Z1769 u39 39) u51 51),(R (R Z2961 u123 123) u125 125),Z4009⟩,⟨Z1076,(R Z2114 u97 97),Z3385,Z4115⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2330,Z3758⟩,⟨(R Z588 u16 16),Z1515,(R u115 Z2681 115),Z3940⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2997,Z4030⟩,⟨(R u55 Z1133 55),(R u98 Z2158 98),Z3488,Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4164,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1197,Z2230,Z3575⟩,⟨(R u1 Z414 1),Z1394,Z2364,Z3848⟩,⟨Z654,(R u127 (R u95 Z1598 95) 127),Z2795,Z3970⟩,⟨(R u115 Z961 115),(R u98 Z1950 98),Z3196,Z4055⟩⟩,⟨⟨(R u65 Z129 65),Z1234,Z2257,Z3632⟩,⟨(R Z483 u2 2),Z1433,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3879⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3987⟩,⟨(R u82 Z1007 82),Z2088,Z3319,Z4075⟩⟩,⟨⟨(R u65 Z227 65),Z1286,(R (R Z2297 u47 47) u61 61),Z3718⟩,⟨Z530,(R Z1498 u125 125),(R u115 Z2630 115),Z3924⟩,⟨(R u80 Z816 80),(R u115 (R u103 Z1789 103) 115),Z2966,Z4014⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3434,Z4120⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1331 82),Z2338,Z3763⟩,⟨Z618,Z1535,Z2692,Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z3010,Z4034⟩,⟨(R u55 Z1145 55),(R (R Z2191 u47 47) u59 59),Z3495,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1205,Z2235,Z3589⟩,⟨(R u1 Z424 1),Z1400,Z2369,Z3859⟩,⟨Z665,Z1617,(R u63 (R u55 Z2815 55) 63),Z3974⟩,⟨Z970,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z3201 u61 61) u64 64),(R Z4060 u117 117)⟩⟩,⟨⟨Z187,Z1247,Z2262,Z3639⟩,⟨Z489,Z1441,(R Z2511 u51 51),Z3901⟩,⟨(R u95 (R u80 Z758 80) 95),(R u34 Z1720 34),(R (R Z2934 u59 59) u61 61),Z3996⟩,⟨Z1023,Z2094,Z3325,Z4081⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1293 18),Z2307,Z3730⟩,⟨Z546,Z1503,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3930⟩,⟨(R u80 Z821 80),Z1799,Z2977,Z4019⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3452,Z4124⟩⟩,⟨⟨(R u103 Z344 103),Z1344,Z2343,Z3793⟩,⟨Z626,Z1542,Z2710,Z3952⟩,⟨(R u82 Z907 82),(R u103 Z1893 103),Z3017,Z4040⟩,⟨(R u95 Z1163 95),(R (R Z2196 u47 47) u59 59),Z3505,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1217,Z2242,Z3596⟩,⟨(R u65 Z446 65),Z1406,Z2375,Z3864⟩,⟨(R Z694 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u55 Z2863 55),Z3979⟩,⟨(R u18 Z981 18),(R Z2034 u39 39),Z3223,Z4064⟩⟩,⟨⟨(R u1 Z195 1),Z1260,Z2268,Z3651⟩,⟨Z512,Z1453,(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨(R u80 Z806 80),(R u98 Z1739 98),Z2947,Z4000⟩,⟨Z1038,Z2103,Z3337,Z4097⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3739⟩,⟨Z554,Z1509,(R Z2670 u51 51),Z3936⟩,⟨(R u80 Z828 80),(R u34 Z1811 34),Z2991,Z4025⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3462,Z4129⟩⟩,⟨⟨Z353,(R (R Z1364 u31 31) u59 59),Z2355,Z3816⟩,⟨Z632,(R u127 (R u95 Z1583 95) 127),Z2755,Z3960⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64),(R Z4045 u117 117)⟩,⟨(R Z1178 u119 119),(R (R Z2219 u111 111) u123 123),Z3525,Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
