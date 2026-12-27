import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2521582 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12953518256) (lf 8657838145) (lf 141838208024582)) (node (lf 48930482233367) (lf 62128917192783) (lf 3285391) (lf 48930482233367)) (node (lf 58827831894059) (lf 53332555767837) (lf 131954281152576) (lf 58827831894059)) (node (lf 1396149973103820838) (lf 13429788193594314162220) (lf 1396149973103820838) (lf 1396149973103820838))) (node (node (lf 7305658333200028598407) (lf 14564270279) (lf 3195173) (lf 7305658333200028598407)) (node (lf 14698111115) (lf 14698586323) (lf 3416479) (lf 14698111115)) (node (lf 12685025453) (lf 139103053652125) (lf 138554572243056) (lf 12685025453)) (node (lf 11584834534455804051482) (lf 13577380161132188991536) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1171471) (lf 120410416439435) (lf 3440955) (lf 1171471)) (node (lf 35736342732825) (lf 1630359) (lf 1917034) (lf 35736342732825)) (node (lf 1450033) (lf 15101296848) (lf 1450033) (lf 1450033)) (node (lf 95509714816837451367415836) (lf 958517) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 12013723795) (lf 15906611405) (lf 3490127) (lf 12013723795)) (node (lf 11275657350) (lf 12765570287955625001034) (lf 131951865233436) (lf 11275657350)) (node (lf 3959857203) (lf 15638003880) (lf 3959857203) (lf 3959857203)) (node (lf 532543) (lf 139104597410012) (lf 532543) (lf 532543)))) (node (node (node (lf 9799024774) (lf 1745101) (lf 3219847) (lf 9799024774)) (node (lf 7969822186296669536392) (lf 132505178595533) (lf 3482023) (lf 7969822186296669536392)) (node (lf 129205167055019) (lf 123709890977997) (lf 128656685744206) (lf 129205167055019)) (node (lf 1515577) (lf 139104127639757) (lf 1515577) (lf 1515577))) (node (node (lf 109962438312073) (lf 15638077641) (lf 3359023) (lf 109962438312073)) (node (lf 1286173) (lf 14564368595) (lf 3441023) (lf 1286173)) (node (lf 26941189349391) (lf 6510338139) (lf 26941189349391) (lf 26941189349391)) (node (lf 846779546229620890) (lf 132506990739664) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 11745222791) (lf 1053955576194228362) (lf 3408193) (lf 11745222791)) (node (lf 160532187676712) (lf 53332287332377) (lf 105563317338136) (lf 160532187676712)) (node (lf 62126769446957) (lf 7047012391) (lf 62126769446957) (lf 62126769446957)) (node (lf 139101174472891) (lf 16913440948) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 14161436819) (lf 12322848423588720590862) (lf 3375457) (lf 14161436819)) (node (lf 11879653543) (lf 121510733373595) (lf 123156980039726) (lf 11879653543)) (node (lf 483379) (lf 1630361895557480490) (lf 483379) (lf 483379)) (node (lf 516143) (lf 1139544861982818492) (lf 516143) (lf 516143)))) (node (node (node (lf 4765048839) (lf 1468216364308684806) (lf 3416479) (lf 4765048839)) (node (lf 50031738724379) (lf 132506252353741) (lf 3252619) (lf 50031738724379)) (node (lf 1053937981860438154) (lf 139103053766861) (lf 128657491050586) (lf 1053937981860438154)) (node (lf 4362543129) (lf 139104127393965) (lf 4362543129) (lf 4362543129))) (node (node (lf 10403045515) (lf 1663051) (lf 3522863) (lf 10403045515)) (node (lf 990878240020267148) (lf 14832836821) (lf 1245208) (lf 990878240020267148)) (node (lf 11142112670088899674126) (lf 53332690051161) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 102816283967642) (lf 7852417075) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 927837190347636870) (lf 7315529805) (lf 3195205) (lf 927837190347636870)) (node (lf 12081004712) (lf 14564368537) (lf 128653061865496) (lf 12081004712)) (node (lf 106114751783081) (lf 196819158614054) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472885) (lf 1693423836420833336) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1237015) (lf 113813078204559) (lf 3457383) (lf 1237015)) (node (lf 15637815465) (lf 120960977551514) (lf 123157785346106) (lf 15637815465)) (node (lf 12685058227) (lf 129758144315562) (lf 12685058227) (lf 12685058227)) (node (lf 96718788228421268288241712) (lf 1056893) (lf 96718788228421268288241712) (lf 96718788228421268288241712)))) (node (node (node (lf 11208351879) (lf 5973286983) (lf 3547567) (lf 11208351879)) (node (lf 14698127515) (lf 1728595) (lf 3187075) (lf 14698127515)) (node (lf 7315365933) (lf 139103322218701) (lf 131956428636256) (lf 7315365933)) (node (lf 105565532881048) (lf 1974385) (lf 105565532881048) (lf 105565532881048))) (node (node (lf 13624369291) (lf 120410416455883) (lf 3424567) (lf 13624369291)) (node (lf 1261718) (lf 14832803989) (lf 1572928) (lf 1261718)) (node (lf 96768768688294) (lf 106390194929471083827036192) (lf 96768768688294) (lf 96768768688294)) (node (lf 35738222026781) (lf 203416228479026) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 10134659219) (lf 15906480331) (lf 3162439) (lf 10134659219)) (node (lf 3154436103) (lf 123709622493337) (lf 105563585773596) (lf 3154436103)) (node (lf 132504104607913) (lf 860201) (lf 132504104607913) (lf 132504104607913)) (node (lf 139100905971869) (lf 14020102025498824900668) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 10268893319) (lf 114363102445710) (lf 3178861) (lf 10268893319)) (node (lf 32438747504683) (lf 53332555817037) (lf 113262583201856) (lf 32438747504683)) (node (lf 12416622741) (lf 68727060930637) (lf 12416622741) (lf 12416622741)) (node (lf 106115557171377) (lf 1056881) (lf 106115557171377) (lf 106115557171377))))) (node (node (node (node (lf 1138823) (lf 178126521466952) (lf 3162371) (lf 1138823)) (node (lf 828746454143238280) (lf 62128917192781) (lf 3375473) (lf 828746454143238280)) (node (lf 58827026554891) (lf 53332555702301) (lf 138551351017536) (lf 58827026554891)) (node (lf 1396149973103820822) (lf 139104396091627) (lf 1396149973103820822) (lf 1396149973103820822))) (node (node (lf 92919001325703) (lf 15638012103) (lf 3260709) (lf 92919001325703)) (node (lf 14698373275) (lf 120410819158163) (lf 3359103) (lf 14698373275)) (node (lf 15906250925) (lf 8265136760400524181660) (lf 15906250925) (lf 15906250925)) (node (lf 11584834534455803985946) (lf 13577380161132188794928) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 11745222795) (lf 129206509461643) (lf 3522875) (lf 11745222795)) (node (lf 53328528777241) (lf 118761350283414) (lf 1966192) (lf 53328528777241)) (node (lf 35737416622125) (lf 15101264080) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115557187765) (lf 8389566517) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 14161207443) (lf 15906480269) (lf 3391835) (lf 14161207443)) (node (lf 1384489) (lf 12765570287955625000986) (lf 138548935098396) (lf 1384489)) (node (lf 434227) (lf 1925227) (lf 434227) (lf 434227)) (node (lf 4362592303) (lf 139104597409980) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 1105927) (lf 14228750536) (lf 3285391) (lf 1105927)) (node (lf 972878684850667656) (lf 123709085573321) (lf 3359091) (lf 972878684850667656)) (node (lf 129204361715851) (lf 139103322218715) (lf 131955220676686) (lf 129204361715851)) (node (lf 4362543145) (lf 139104127639725) (lf 4362543145) (lf 4362543145))) (node (node (lf 5033287691) (lf 14027399305) (lf 3408175) (lf 5033287691)) (node (lf 121506572230805) (lf 14832804051) (lf 3473791) (lf 121506572230805)) (node (lf 26941189316623) (lf 6510338127) (lf 26941189316623) (lf 26941189316623)) (node (lf 103366643826858) (lf 132506990739632) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13892706439) (lf 1053962173263995018) (lf 3522881) (lf 13892706439)) (node (lf 1417385) (lf 6510288969) (lf 113259898847256) (lf 1417385)) (node (lf 62126769446953) (lf 196819561496646) (lf 62126769446953) (lf 62126769446953)) (node (lf 139100906021045) (lf 16443408564) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 99516339658901) (lf 12322848423038629232654) (lf 3490145) (lf 99516339658901)) (node (lf 12416524455) (lf 120410684874907) (lf 105565599039546) (lf 12416524455)) (node (lf 417811) (lf 130307900137643) (lf 417811) (lf 417811)) (node (lf 1581121) (lf 1056863) (lf 1581121) (lf 1581121)))) (node (node (node (lf 9597689991) (lf 13893165191) (lf 3449251) (lf 9597689991)) (node (lf 10537361555) (lf 132506252353737) (lf 3375481) (lf 10537361555)) (node (lf 1053944578930204810) (lf 139103053766813) (lf 131956025983066) (lf 1053944578930204810)) (node (lf 106115288703129) (lf 1080994218401956012) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 11476787339) (lf 58829040082955) (lf 3211569) (lf 11476787339)) (node (lf 990895282651873420) (lf 16443449557) (lf 1277980) (lf 990895282651873420)) (node (lf 11142112670088899641358) (lf 106390194929471084095537232) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1548349) (lf 203417436569682) (lf 1548349) (lf 1548349))) (node (node (lf 1204243) (lf 7315628109) (lf 3227973) (lf 1204243)) (node (lf 1368103) (lf 15101272265) (lf 131951596797976) (lf 1368103)) (node (lf 132503030849705) (lf 1908841) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115557073053) (lf 1693423835615526968) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1677910035) (lf 114363102478534) (lf 3391851) (lf 1677910035)) (node (lf 12416524425) (lf 120410617757850) (lf 128655343566906) (lf 12416524425)) (node (lf 12148170901) (lf 15772237994) (lf 12148170901) (lf 12148170901)) (node (lf 96718788228421268288241696) (lf 8658067569) (lf 96718788228421268288241696) (lf 96718788228421268288241696)))) (node (node (node (lf 13355835527) (lf 7047028807) (lf 3383707) (lf 13355835527)) (node (lf 12550627475) (lf 6107603027) (lf 3219847) (lf 12550627475)) (node (lf 11879686315) (lf 123709890863261) (lf 138553498501216) (lf 11879686315)) (node (lf 101716906541208) (lf 62129722695729) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 13624500363) (lf 129206509478091) (lf 3522871) (lf 13624500363)) (node (lf 1261710) (lf 1777875) (lf 1687630) (lf 1261710)) (node (lf 96768768688270) (lf 123709890961617) (lf 96768768688270) (lf 96768768688270)) (node (lf 68723839311931) (lf 2007157) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10403094675) (lf 14832771277) (lf 3211591) (lf 10403094675)) (node (lf 385063) (lf 123709622395033) (lf 113260167282716) (lf 385063)) (node (lf 864788446912544936) (lf 7584161865) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139100905906333) (lf 14020102025498824769596) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1253527) (lf 113813011087502) (lf 3244397) (lf 1253527)) (node (lf 58827026571307) (lf 68725987057755) (lf 119859653066816) (lf 58827026571307)) (node (lf 16443187381) (lf 68727060930605) (lf 16443187381) (lf 16443187381)) (node (lf 106115490054320) (lf 1056865) (lf 106115490054320) (lf 106115490054320))))) (node (node (node (node (lf 1204359) (lf 1679561) (lf 3187075) (lf 1204359)) (node (lf 972861642219094152) (lf 62128917192777) (lf 3408241) (lf 972861642219094152)) (node (lf 58827831861259) (lf 68725987057693) (lf 119860592590926) (lf 58827831861259)) (node (lf 1396149973103722518) (lf 132507057873101) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 110511187370119) (lf 13490512009) (lf 3309861) (lf 110511187370119)) (node (lf 120409073868947) (lf 14698569875) (lf 3383707) (lf 120409073868947)) (node (lf 15906349229) (lf 9298154428528259072156) (lf 15906349229) (lf 15906349229)) (node (lf 11584834533905444192282) (lf 13577380161131920359472) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 13892706443) (lf 129207314768011) (lf 3277117) (lf 13892706443)) (node (lf 53330676293661) (lf 1777753) (lf 2064508) (lf 53330676293661)) (node (lf 35737416622121) (lf 123709823844560) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115557187757) (lf 8389566549) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 12013756563) (lf 1695823) (lf 3490139) (lf 12013756563)) (node (lf 3288670247) (lf 12765570287955624935450) (lf 113261375242286) (lf 3288670247)) (node (lf 3557187603) (lf 1630362445917470794) (lf 3557187603) (lf 3557187603)) (node (lf 516155) (lf 139104597278908) (lf 516155) (lf 516155)))) (node (node (node (lf 4764852231) (lf 1630279) (lf 3293443) (lf 4764852231)) (node (lf 972878684850651272) (lf 132505178595529) (lf 3391859) (lf 972878684850651272)) (node (lf 129205167022219) (lf 123709890977949) (lf 138552290541646) (lf 129205167022219)) (node (lf 532537) (lf 139104396091597) (lf 532537) (lf 532537))) (node (node (lf 2885902347) (lf 15638143177) (lf 3440943) (lf 2885902347)) (node (lf 121508719730837) (lf 16443416787) (lf 3506559) (lf 121508719730837)) (node (lf 25841409253391) (lf 6376087631) (lf 25841409253391) (lf 25841409253391)) (node (lf 103366643826842) (lf 132506990543024) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 113811198697607) (lf 5436448843) (lf 3547567) (lf 113811198697607)) (node (lf 1482921) (lf 6510288921) (lf 119856968712216) (lf 1482921)) (node (lf 11216124826914795126824) (lf 196819561496614) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139100906021037) (lf 7852597305) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 954862087250813074) (lf 114912858300559) (lf 3514795) (lf 954862087250813074)) (node (lf 12416589993) (lf 120960977617098) (lf 113262180548666) (lf 12416589993)) (node (lf 12081062034) (lf 15839617226) (lf 12081062034) (lf 12081062034)) (node (lf 35738222010417) (lf 778303) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 13355786375) (lf 113263121064070) (lf 3482023) (lf 13355786375)) (node (lf 10537361547) (lf 1080978823360118984) (lf 3424633) (lf 10537361547)) (node (lf 1053944579064422538) (lf 139103322218709) (lf 138553095848026) (lf 1053944579064422538)) (node (lf 106115288604825) (lf 1135037413930401964) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 13624270987) (lf 58829979639883) (lf 3359031) (lf 13624270987)) (node (lf 990895282651824268) (lf 14564368533) (lf 1425454) (lf 990895282651824268)) (node (lf 11142112669538808283150) (lf 106390194929471084095537184) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 35738222026805) (lf 203417436569650) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 3422740499) (lf 14027432139) (lf 3293509) (lf 3422740499)) (node (lf 3154452519) (lf 15101272217) (lf 138548666662936) (lf 3154452519)) (node (lf 132504104607919) (lf 925801) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472877) (lf 2072701) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1252013892092182534) (lf 936862535504150670) (lf 3441003) (lf 1252013892092182534)) (node (lf 15637881001) (lf 1810525) (lf 131953878499386) (lf 15637881001)) (node (lf 16443154611) (lf 1941613) (lf 16443154611) (lf 16443154611)) (node (lf 96718788228421268288176160) (lf 8658067553) (lf 96718788228421268288176160) (lf 96718788228421268288176160)))) (node (node (node (lf 11208417415) (lf 5973352521) (lf 3277079) (lf 11208417415)) (node (lf 14698111123) (lf 5704933395) (lf 3375485) (lf 14698111123)) (node (lf 12684992683) (lf 139103322218653) (lf 131957099724906) (lf 12684992683)) (node (lf 105565532782744) (lf 62129454063665) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 112710479093899) (lf 129207314784459) (lf 3359035) (lf 112710479093899)) (node (lf 1228942) (lf 1777863) (lf 1785946) (lf 1228942)) (node (lf 96768768655502) (lf 123709823844560) (lf 96768768655502) (lf 96768768655502)) (node (lf 68723570860061) (lf 1024117) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14161191059) (lf 15906513101) (lf 3260743) (lf 14161191059)) (node (lf 319495) (lf 52233044189259) (lf 119857237147676) (lf 319495)) (node (lf 1080961229026328744) (lf 7584161833) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9298010295745849426076) (lf 14020102025498287898684) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1237139) (lf 1712209) (lf 3309933) (lf 1237139)) (node (lf 58827831877675) (lf 53332555816989) (lf 123158187999296) (lf 58827831877675)) (node (lf 12685058197) (lf 13429734148749316948012) (lf 12685058197) (lf 12685058197)) (node (lf 12953551032) (lf 1056833) (lf 12953551032) (lf 12953551032))))) (node (node (node (node (lf 1204363) (lf 1745097) (lf 3195139) (lf 1204363)) (node (lf 972878684850667668) (lf 123709085573325) (lf 3457393) (lf 972878684850667668)) (node (lf 129204361732267) (lf 123709890978005) (lf 123159127523406) (lf 129204361732267)) (node (lf 1396149972701069334) (lf 132507057873069) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 109962438189190) (lf 14564335817) (lf 3326245) (lf 109962438189190)) (node (lf 8043618171440365453450) (lf 119860996235410) (lf 3408255) (lf 8043618171440365453450)) (node (lf 1433647) (lf 9298167940976408625308) (lf 1433647) (lf 1433647)) (node (lf 103916399583387) (lf 132507057660081) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 113811198697611) (lf 981897982156300426) (lf 3375425) (lf 113811198697611)) (node (lf 53330676293657) (lf 6510288981) (lf 102264782405656) (lf 53330676293657)) (node (lf 62126769446959) (lf 876643) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557187741) (lf 8389566517) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 14161240211) (lf 12322848423588720623630) (lf 3318163) (lf 14161240211)) (node (lf 7046832169) (lf 121510733439131) (lf 119858445107246) (lf 7046832169)) (node (lf 3959840787) (lf 1630362445917470762) (lf 3959840787) (lf 3959840787)) (node (lf 4228341807) (lf 139104060407996) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 4764917767) (lf 5302181895) (lf 3350935) (lf 4764917767)) (node (lf 1269787) (lf 132506252353743) (lf 3424627) (lf 1269787)) (node (lf 837765199746654346) (lf 139103053766869) (lf 123159932829786) (lf 837765199746654346)) (node (lf 466969) (lf 139104396091565) (lf 466969) (lf 466969))) (node (node (lf 9597722763) (lf 14564270217) (lf 3457327) (lf 9597722763)) (node (lf 846763051944411276) (lf 14295916693) (lf 3539327) (lf 846763051944411276)) (node (lf 11142112670088899674150) (lf 1843297) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 103366643761306) (lf 132506722107568) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13892968591) (lf 7315497035) (lf 3178821) (lf 13892968591)) (node (lf 1482925) (lf 15101272277) (lf 123155503644696) (lf 1482925)) (node (lf 106114751783085) (lf 196819561267238) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557138589) (lf 1693423836420964408) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 954862087519248530) (lf 114912858267791) (lf 3424615) (lf 954862087519248530)) (node (lf 11879653513) (lf 120960977617050) (lf 119859250413626) (lf 11879653513)) (node (lf 12416622771) (lf 15839617194) (lf 12416622771) (lf 12416622771)) (node (lf 35738221944865) (lf 210015311609918) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 10134610055) (lf 5436416071) (lf 3514795) (lf 10134610055)) (node (lf 12550643867) (lf 1080987069898653896) (lf 3449251) (lf 12550643867)) (node (lf 7315267629) (lf 123709890928797) (lf 128657893703776) (lf 7315267629)) (node (lf 105565532881064) (lf 1135039063399170220) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 11476885643) (lf 58829174300683) (lf 3408183) (lf 11476885643)) (node (lf 10403111055) (lf 16443482325) (lf 1523770) (lf 10403111055)) (node (lf 97318524510351) (lf 106390194929471084095471648) (lf 97318524510351) (lf 97318524510351)) (node (lf 35738222026797) (lf 203417436438578) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 5570224147) (lf 14832738507) (lf 3342661) (lf 5570224147)) (node (lf 335911) (lf 14564270233) (lf 102265050841116) (lf 335911)) (node (lf 132504104607917) (lf 860233) (lf 132504104607917) (lf 132504104607917)) (node (lf 139101174472861) (lf 14020102025498824900700) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 10268893331) (lf 114363102478478) (lf 3457387) (lf 10268893331)) (node (lf 1400875) (lf 53332555817045) (lf 138550948364346) (lf 1400875)) (node (lf 12685090997) (lf 68727060930667) (lf 12685090997) (lf 12685090997)) (node (lf 96718788228421268019740704) (lf 8658067521) (lf 96718788228421268019740704) (lf 96718788228421268019740704)))) (node (node (node (lf 13356032135) (lf 14027399367) (lf 3178789) (lf 13356032135)) (node (lf 12550627467) (lf 6107586579) (lf 3391869) (lf 12550627467)) (node (lf 15906218155) (lf 139103053717661) (lf 138554169589866) (lf 15906218155)) (node (lf 11584834534455804051498) (lf 13577380161132188991568) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 112161729912970) (lf 129207314800843) (lf 3391803) (lf 112161729912970)) (node (lf 10335993998) (lf 1728663) (lf 1835104) (lf 10335993998)) (node (lf 96218677297294) (lf 15101296856) (lf 96218677297294) (lf 96218677297294)) (node (lf 68723839311901) (lf 958549) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403111059) (lf 14027432077) (lf 3457359) (lf 10403111059)) (node (lf 11678318759) (lf 52233044189211) (lf 123155772080156) (lf 11678318759)) (node (lf 1466419) (lf 16108036264) (lf 1466419) (lf 1466419)) (node (lf 9298023808193998979228) (lf 139104127525053) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 1237127) (lf 53331750412361) (lf 3342701) (lf 1237127)) (node (lf 32438747488267) (lf 68725718605853) (lf 128655746220096) (lf 32438747488267)) (node (lf 16443220149) (lf 13429788191944845393964) (lf 16443220149) (lf 16443220149)) (node (lf 12953551024) (lf 8657969249) (lf 12953551024) (lf 12953551024))))))
set_option maxRecDepth 65536 in
private def p2521582 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148e25a81470971 0x9da292c2270415 0x10b2293c27b043e 0x12942234529892e) (w 0x146416684d28a57 0x112e20c844a8a5b 0x1252297c2cd0961 0xb5c1054495892e)) (q (w 0x18400b80088a63 0x106c25183ee8a67 0x124a29bc4930a6b 0x12942514539894a) (w 0xce429dc3ef08d2 0x14fe252843c8a7b 0xd44238c41508e1 0x150e29584288a83))) (q (q (w 0xbb221ac5390869 0x9542924539847e 0x128c25284828a8b 0x114c248847a894b) (w 0x4ba1bfc20306fe 0x14dc1e8454781b6 0x12b625683ee8a6f 0x3822a4c1b909c1)) (q (w 0x3a609d813f01d2 0x6022a5c0790179 0x6ec0f8454d831a 0x79c0a3812f0a86) (w 0x47408f83e283cf 0x150e1c183a883e3 0xcfc1a082a90a89 0xdb22a7c2f105de)))) (q (q (q (w 0x64c06845518706 0x155616d83428aa7 0x2f22abc28f0685 0x13c05d455980f6) (w 0xb5403d80848ab7 0x157e20d849c8abb 0x158603d82d70109 0x117a2b1c46d08d5)) (q (w 0xa4c1a1445f8912 0x118623684608acb 0x11222b3c4130871 0x22224c49f0942) (w 0x4840ee4569812a 0x115a2b5c1fd0402 0x15b62138203081e 0xc542b7c28b0415))) (q (q (w 0x15c619f83430632 0x222b7c3090add 0x12a41f74573854a 0xc6414383408953) (w 0x15c416d82d90416 0xc6418a820a8aeb 0x15e609181fe8aef 0x154a2bdc1d507ce)) (q (w 0xb442984553832a 0x139c027850485a3 0x24022850489cf 0x15f620a842e8a63) (w 0x15fe00480450a0d 0x2e22c0c0450011 0x13c274458380f6 0x15cc17945858a0e))))) (q (q (q (q (w 0x161e160827a8ae7 0x222c4c2870415 0x14522c5c09d0142 0x12aa2c6c51b0652) (w 0x10be1f7842f0912 0x1064218458f8266 0x7540a781fe8863 0x164e188820a8b23)) (q (w 0xcda2cac4a1093d 0x34220bc41708d6 0x11405d446b82a2 0x3422ccc09f0b2f) (w 0x654068459b829e 0x167e0ea81fe8b3b 0x103e064840f084d 0x2ea213c24105e1))) (q (q (w 0x1dc05c45a18086 0x16960a8859a8b47 0x169e022804309c9 0x16a604f809b0011) (w 0x2e22d5c04f017d 0x27400445ad813a 0x118e25084628b5f 0x13a406885a50b3d)) (q (w 0x14a421c459f8a36 0x7540ab81fe8a53 0xae4056806e8b4b 0x95c10540ad82fa) (w 0x2b22d8c34104e6 0x6e427140ad80b2 0x14ac25145b38376 0x7d60df83ef03ea)))) (q (q (q (w 0x16c15c80ab00dd 0x128e1a385168157 0xeb41d5822906c1 0x89c11683ae8a57) (w 0x105620a84868b6b 0x137c28d82ff0a1d 0x16de12e8396890f 0x6660ce80cd0331)) (q (w 0x67606580cf0335 0x6ac0d7806502d9 0x16ee24b848e8b73 0x4e412e811f0729) (w 0x146427483af0756 0xd4c1aa80d301b6 0x124c21b83cf0302 0x122c246841b0822))) (q (q (w 0xd1c1f683eb076a 0x16f628d83bd0a2e 0x16fe13d82550495 0x25c0ef45c184f2) (w 0x6c40bb81970196 0xdd41d541df8356 0xf3c198835307ae 0x127424983eb07a2)) (q (w 0xeac12e83948663 0x171607a85c3875e 0x81412e8361075d 0x171e2e2852b072a) (w 0x139c282821304f1 0xcac19480a30b52 0x84c2df45c9824e 0x28c2d484e70a0a)))))) (q (q (q (q (q (w 0xdc08881270b92 0x12fc2c1832b0652 0x33c0cb45bf8332 0x95c12445c98196) (w 0x173617782f30b97 0x173e09384e7009e 0x2fa2dfc5c90b7d 0x44c01b803300f6)) (q (w 0x16fe0cc85c90b7e 0x56a2e8c0330175 0x4040f345d381da 0x1434284850b01b6) (w 0xfac27c84e509da 0x86109802083cf 0x77c04d816f02d9 0x17562ac819883bf))) (q (q (w 0x222ebc3290979 0x171c0f345d98096 0x176400480490ba6 0xc425f832b0312) (w 0x17242df81df0baa 0x77c04e85d683bf 0x1f405c41df897e 0xf6c22481f283cf)) (q (w 0x77c2c181988893 0x123425084368333 0xf6c2af848a83bf 0xfac0b481bd076a) (w 0x16fe109827a8abf 0x16022e3c3050abd 0xac416145c98096 0xbbc11c8271064e)))) (q (q (q (w 0x1f404e82a505e6 0x13bc04d80b88473 0xef41a383050abe 0xca411c851109ba) (w 0x8e62e4807d097e 0x1f411c80930171 0x5dc0ee42398b92 0x174e24983d28b93)) (q (w 0xbcc17780330b95 0xa6427680a30362 0xed41d9815f02d2 0x154c0ab83308767) (w 0xb341aa84cb0a16 0x106c24983d1079e 0xef41a383b30916 0xfac11c85050a12))) (q (q (w 0x12fc19583290312 0x1f400441998332 0x22198c07f0473 0x2ec02f80a100fe) (w 0x17560cc85cb817a 0x2f405d807f0b51 0xed40b484ef0bb3 0xf44249841b0916)) (q (w 0x156426685db859a 0x17542888347077a 0xca40c483eb0332 0x1f42d64199897e) (w 0x175602580090b5b 0x14342e585dd808a 0x12fc19581990b1a 0x177e08d80d08333))))) (q (q (q (q (w 0x40409a85290301 0x442294c3ed02d2 0x6b40d885e1823a 0x11402585a90bc7) (w 0x6c401985e08bcb 0xcb428745e1835a 0x126420145e78a0e 0x324000841f0bd3)) (q (w 0x3ee07d81030bd7 0x80c16483bf07a1 0x1d408183690466 0x113c203841d0002) (w 0x117420284090816 0x3c108845908b6 0x6141a683510436 0x124c239843908de))) (q (q (w 0x10b420d84110826 0xfb41f584290856 0x12f203ac3470656 0xca425b81b10146) (w 0x13b42ee84ee8467 0x8ca164c32b0652 0x5ac03a813501ee 0x57c02083ed0a52)) (q (w 0x17942794075897e 0x145c19581690a12 0x1d60af812700ea 0x10b409981410b79) (w 0x1d40c084390826 0x2e2119c3ed0082 0x6bc0b8816d00c2 0xefe02585a90362)))) (q (q (q (w 0x14141de83470765 0x104424683bf0a1a 0xcac19480f7086e 0x104c21681350466) (w 0xfb403a81810872 0x130408084b70082 0x10e4209842d026a 0x1041f680750302)) (q (w 0x8ce250848c80eb 0x2741d9c2a50b99 0x10c024850f0012 0x16142748265065a) (w 0x27415285ce877f 0x139c27280490012 0x139c2d385d50b4e 0xefe1df83290656))) (q (q (w 0x77c0c1407580ea 0xefa0efc3ed076a 0x133a03ac07501b6 0x221e8c583031e) (w 0x16ba023c04d008e 0x171c26d404d8062 0x28c04c804b0592 0xad403742c98656)) (q (w 0x20c04581c3056b 0xb24026440783fa 0x8bc013404d897e 0x16c041808701de) (w 0x2dc02580090402 0x13428284fb099a 0xcac19481990062 0x1d40c7818d097e))))))) (q (q (q (q (q (q (w 0x1142c184ca809b 0x2e2117c1e70012 0x13411782c9802e 0x1d40c784bf0656) (w 0x1774286404d868e 0xcac02680758b1a 0x1774288404d897e 0xef403a44098a12)) (q (w 0xcac204804d00eb 0x2026c4bf0652 0x2ea201c4050806 0x165424244058132) (w 0x4f408d81128813 0x1342e5411b827e 0x8411580288817 0x7740fd402181be))) (q (q (w 0xa606580cd02b2 0x37e286832b0a35 0xafc004803b05e5 0x2fc03f807d083b) (w 0xca419585048853 0x63c2ed442d8bce 0xef41f58559099a 0xca428883470652)) (q (w 0x6ec0fe84fc8873 0xb7c0d0445d8366 0x1274220845d07b6 0x122c247841b0826) (w 0xfb41f58169076a 0x11760b8816c85bf 0x2fc0d781b100fa 0x121c1b4809701ee)))) (q (q (q (w 0xef416f84f105ba 0x6642878517068e 0x134205858d0872 0x1c41e881de85bb) (w 0xa2412541df817e 0x27c109827b04f2 0xddc28c81df0b52 0x127423a82dd07ae)) (q (w 0x122c247841b0826 0xb7c27883eb076a 0x143c28b8347077a 0x163421684390332) (w 0x17020efc04d0816 0x16a404f82dd8426 0x11d601d800887a3 0xb0403f807d04f6))) (q (q (w 0x57c1e880bf0362 0xef416f84f103be 0x10e428b850f068e 0x664205858d085a) (w 0xa34105404d809a 0xfb40b481a48333 0xa3606d813483bf 0xf6a16fc4190885)) (q (w 0xc140de83d1877a 0x242df80df09b6 0xcac1f5809d0132 0x24c0de84dc8817) (w 0xef41ba800907b2 0x10b413d836d0426 0x1341f5840b0b1a 0x6f41ed440b8652))))) (q (q (q (q (w 0x2f220cc3eb060a 0x110e004843980fe 0xef420c84dd0126 0x106c24e83290b1a) (w 0xef420c4485887a 0x8fc04c80df09b6 0x13401b840b090a 0x10f420d849d0656)) (q (w 0xa3427340df8176 0x8ba205c04107da 0x8fc272818f0092 0x1d41db829905e6) (w 0x15ca03ac32b009a 0x2e2117c23f0096 0xfb403a818300e2 0x104c247843702d2))) (q (q (w 0x10ac06f840b0882 0xcac07b843f0822 0x12c27240758652 0x1d404e80090092) (w 0x10ac06f840b0066 0xcac07b843f0822 0x3dc1f6828d0652 0x10421f84110856)) (q (w 0x5c11c407581be 0x37e21480330172 0x2e4019804b0471 0x23c06f842d0176) (w 0x1d607b807503be 0x8bc276810900a1 0x14003807d017e 0x37e03a832b009a)))) (q (q (q (w 0x37c05c807f0839 0x8fc02585be81bf 0xdc04e84ed0012 0xcac02680df0146) (w 0x1c405f407580ea 0x1d603a85d681bf 0x12ea117c0db06a1 0xdcc14cc23f0656)) (q (w 0x1272026c04d00ea 0x12c05e40758a7e 0x12fc02685d6876f 0xdc01c8372809b) (w 0xcc01a83728817 0x10661c1836e8827 0x12fa14cc299097d 0xa6614c841b8bae))) (q (q (w 0xf9220ec3bb07c1 0xf82214c3bb0366 0x12400444378706 0x28c04e810f087b) (w 0x172c01983310172 0x11061b9836d0716 0x164a242c0370ba1 0xa94179430f861e)) (q (w 0xfb4146448b814a 0xa64220804c851b 0xf2c0f842998836 0xacc1e5441b819e) (w 0x6bc0e5816c8883 0xeec1f241cb8bc2 0x294177448d85ea 0x11de2448476814b)))))) (q (q (q (q (q (w 0x122608d8037027d 0xf2a247c2c10179 0x136e1f383e102fe 0x92c104825704b2) (w 0xe42e58299009a 0x128423944e58176 0x9ec2e5842c88e7 0x67a247c48f09ca)) (q (w 0x16a405c44e585be 0x2742d484ee89cf 0x13a6002832903ce 0x1427484e709e1) (w 0xcac27844e780fa 0xc402281cb09da 0x123c14c804d0012 0x15fc194853089d3))) (q (q (w 0x10b621682650096 0x13a4195804b09d9 0x72a274c48f09e2 0x13421684e90146) (w 0x139c0e5c48f0532 0x3dc08084e7824e 0x77a274c2990982 0xa342158411087e)) (q (w 0x1040f3808f03bf 0xa3627384e9091e 0x106c208c2b707cd 0x44408e81f1023e) (w 0xa640268007051a 0x33c0b6404d824e 0x45408880a30bc2 0x23c05c41158066)))) (q (q (q (w 0x104004807f03be 0x123c21681150396 0x2e208ac1270532 0xc401a82f3057e) (w 0x1342168115091e 0x12d2026c48f09d2 0x1341df4115809e 0x1432026c48f0532)) (q (w 0xc1c2b741cb877a 0x7c619f834303bf 0x130a146c04b0a95 0xddc1d14299828e) (w 0x106e24b846e877f 0x1362215c3090415 0xac4105442d837a 0x11be0278276887f))) (q (q (w 0xea41d680f106c1 0xb3c169820a891f 0x139e183842a892f 0x1622274c34709fd) (w 0x4942bc45098516 0xcb425e45118b6e 0x8040bb81fe8a53 0x334067815d0a63)) (q (w 0x14a629484ba8a7f 0x80c00085e9089d 0x5840b385ea889f 0x7f4076819a82c3) (w 0xa4c105416783fe 0xd0c12d833e8a97 0x15ce02f80bc8adf 0x15b406445798176))))) (q (q (q (q (w 0xd04113833e8adb 0xace15983e08b0b 0x1626179825705dd 0xcd22c6c3bd0a6d) (w 0x118c25345938a76 0x922170c3ef05c2 0x92617782ed0072 0xe522cac1750795)) (q (w 0xb6410545a784c2 0xa442a545af85b6 0xe401882768a97 0x8ec1c4836c8073) (w 0x9fe13f83388477 0xfba2dbc1d703f9 0x47c08745bd894e 0x172e17d85928b8f))) (q (q (w 0xfbc24f84a1094d 0x115e22b8202893f 0x694250c2df095d 0x113421d41a587de) (w 0xfbc0c184af0877 0x9dc00d8272889b 0x173e0de81a0894f 0xcf22eac43b030d)) (q (w 0xfba2ebc26104ba 0xd541a544a5894a 0x114e22982028bb7 0x17761cf840907ad) (w 0x178611e830905d9 0xdfa22ac4550405 0xa44247437f822e 0x119623684648bcb)))) (q (q (q (w 0xa52236c4a107dd 0xec12344a18412 0x6822f3c36f06da 0xac41a1446d88da) (w 0x15dc1f045e98682 0x17b6030800887c3 0x17be05c80310179 0x172a2a6c1e10a99)) (q (w 0xfdc0fa43298652 0x6206800083eb 0x322206c41f0191 0x108c064441f8842) (w 0x32621280c88843 0xfba101c4510405 0x12ac1f74423895e 0x109624c845887df))) (q (q (w 0x80a20fc49b083d 0x124422942038936 0x1086240842088a3 0x1152000c4670001) (w 0xab42ca445388ce 0xca61fa832888ab 0x7ca22cc0910b9d 0xdc08844678372)) (q (w 0x1c03385e28903 0x126629a84468923 0x123a24dc4a50745 0xd412544ab871a) (w 0xe52257c27904e6 0xe561d483af0246 0x25405d802f0161 0x118e23185bc875f)))))))) (q (q (q (q (q (q (q (w 0x2cc02c817d00d9 0x7da02cc0b90162 0x1405340b18932 0x57406681dc8933) (w 0x126e1bb849a8b2b 0x7f2176c25505d9 0xec417145cb8312 0xe5a171c3db08b2)) (q (w 0xe0c2f343b1823e 0x114e229847c8b9f 0x2208cc11906fa 0xe61758039094e) (w 0x53620f84330299 0xde61bd83790ad9 0x55c1bdc1c503fd 0x107e252839e86fb))) (q (q (w 0xb8e17f809105c5 0xdb20bfc17f07cd 0x8d4170443384ae 0xc7c190820a85c3) (w 0x11f6207847e8643 0x136c159c2b10565 0x12961bb83d688ff 0x88e111821f0751)) (q (w 0x8a61d682290755 0xe7c1d2825306fd 0xef4252425386aa 0x129612282f086ff) (w 0x6ba253c1c9035d 0x150a2b6c1b108ba 0x7da113c227045a 0x152c1a045f1888e)))) (q (q (q (w 0x1a603484908be7 0x7f404580ad0119 0x17cc167833e811b 0x12461138564815b) (w 0x10a629b842903e5 0xdb41b982610761 0x105e20b84ac8763 0x1496158825b0a49)) (q (w 0x82a2fac1bb03e5 0xe3c1f145f784b6 0x17ee0e281fa8bf3 0xf8a171c1bd05c5) (w 0x58c1da45fd8716 0xe2426d43c38786 0x19c01c43898416 0xe611f853905e2))) (q (q (w 0x80c008845b0421 0x52c2074011869a 0x35c1a642038292 0x8341a540d786b2) (w 0x10fe12b843e86b3 0x66222dc2590751 0xacc10541998512 0xe52113c383044e)) (q (w 0xa8c177428988b6 0x41608283688547 0xace104838d09b5 0xce41e9839d03ed) (w 0x14d42b18495088e 0xe2219cc4ad0952 0xb7c0d143898aee 0x82c13083a88347))))) (q (q (q (q (w 0x334067815c871b 0xd6c1ae8378872b 0xc6c18b820a86b7 0xde6128838086bb) (w 0x3260a181450191 0x10aa0b8c17107c9 0xaa417743d38562 0x964123442b8562)) (q (w 0x80222dc37306de 0x64c0fe4495832a 0x6aa2ffc1cf0a73 0xeb2032c1af00ca) (w 0xc3c17746018242 0xbc415585f685df 0x47c06842f185e6 0x6c40e1816c8bef))) (q (q (w 0x171c1b641b1835e 0x87c17845c786e6 0x4ba178c27b04ee 0x5a40c0412f8862) (w 0x55e0ab85fa8303 0x12da1cbc125072d 0xd1c1da45b38b66 0xdbc12c83728bf7)) (q (w 0x10be21781348c07 0x6ba302c1bf09bd 0xe5e301836f072e 0x2f2272c4e50845) (w 0x182603c86078092 0x12da305c09d0b45 0xdec068460d83ca 0x10f21bdc1950326)))) (q (q (q (w 0xdec306443d8086 0x6540c9859a86f7 0x7a425a437b86f6 0xa9a1bdc37b0b37) (w 0x12e2307c2e70556 0x5dc0d5437b86f6 0x3b407581388c23 0x104620883ca8c27)) (q (w 0xfa1bdc1e106f5 0x5bc308403f84c6 0xf2620883c88c23 0x104617d82fd09c5) (w 0x13321c3c3870a55 0xbf426b44cd859a 0xe0c1d544e389e2 0x185604981e68757))) (q (q (w 0x79a30bc5d90c19 0x10f430b41e78136 0x12e2306c60d03ce 0x10f42ec461783c2) (w 0x78c25c443d83ce 0x186e00d80088c33 0x1452306c60d0b35 0x104620884dd060a)) (q (w 0x6ba26ec3bd0989 0x187604f80bb0066 0x14ce05d85330359 0x14ca30fc0ed0bbd) (w 0xad404145338c3a 0x8e03c80230116 0x42415ac2610725 0x5ec30883e507c6)))))) (q (q (q (q (q (w 0x187607780828213 0xeca00ec01d0179 0x81c19243b3800e 0x4dc0ff4621840a) (w 0x104620884868c47 0xf92243c6210b09 0xad60bd83e3056a 0x4260e1810903f9)) (q (w 0x96c2bb830f0645 0xcda0e1c2b70642 0xcc08943238502 0x32c3098113827a) (w 0x10da075c0ed01d6 0xf9a0bfc38302fe 0xb920e1c3e30386 0xddc20f4613846a))) (q (q (w 0x4041b3441f87e6 0xd1c2a083ee8c43 0x81e10384a08a83 0x12860a781d503f5) (w 0x1592312c22b004d 0x153a313c2050b5e 0x125c1a1454f861a 0xf4e16983d28c53)) (q (w 0xefa307c0670c1d 0xfc41e843bf87e6 0xc8e1ff832287a3 0xe1a084c0cf0211) (w 0x33401143878196 0xece04e83b28047 0x17722c6c3f10b19 0xfdc22445dd87e6)))) (q (q (q (w 0xc8e19583228893 0x8a1bfc3f906fd 0xcb41704023800a 0x94e1fc825285c3) (w 0xd32224c1bf0891 0xc24c434d868e 0x18ae04a80ba8933 0xe2316c2fd0979)) (q (w 0xec087403984fa 0xf42317c36f06da 0x8fc2934631837a 0x8d41b44297852e) (w 0x18ce02f81ac8a4f 0x17e61c783c90bf1 0x148231ac31b092d 0x10842224637877a))) (q (q (w 0xf3e1aa83ce8843 0x115a1dfc409077d 0x33c15a42038406 0x10261e483e2856b) (w 0x111622a860f07c9 0xf461f8849f07a1 0x6aa0c1c1690305 0x3dc09c44558392)) (q (w 0xfec20b449f81a6 0x30e06184b08c73 0x108a0c0c1e50301 0x794236412f825e) (w 0x18ee06d84b488db 0xa6614c85230a01 0x15a2058c18d0161 0x14cc05c45238c12))))) (q (q (q (q (w 0x91612283728a67 0xf6213fc2cb04fd 0x168a1d0c3a1079a 0x11dc1b340938126) (w 0x68e0d18422879b 0x8f61c2823d06e1 0x7fc10081d30b39 0xa0c10141d38bfe)) (q (w 0xa0e114830e8407 0x16ba187c1e50a69 0xeac075456984ba 0x98410540f581ea) (w 0x5821d5c3ad0b6a 0x3e407f80d901aa 0x79408084e48b3b 0x168e1c183ac89cb))) (q (q (w 0x11fa1d5c2b10755 0xc2c1a0833f0ad2 0x16d62bb833e8ad3 0xdcc209803705e1) (w 0x17fe080819e86e7 0x3d231ec17707c5 0x5ec31e40f582a6 0x94e165825282a7)) (q (w 0x12d223ec47d0701 0x34c095813d827a 0x12f2095c1410082 0x10840e0463d85f6) (w 0x10860df84b28383 0x18fe25983050989 0x190625d82810985 0x190e0c6818f0991)))) (q (q (q (w 0x7ca2c7c0db0b1d 0x18f42624645831a 0xc0c18084568c7b 0x6e60dc84b28603) (w 0xf5c1ed82510231 0xff40a380b08233 0xc0e1ad83a4828f 0x12ca1adc16908d9)) (q (w 0xddc2ee40c5818a 0xf6e17e84d887af 0xd3222bc0f10bbd 0x5ac07d45dd81b6) (w 0x191e1e7851c8bbf 0x14e21e7c3cf09e9 0xb34265453983a2 0x14be29783348997))) (q (q (w 0x12ca316c62d0965 0xb3426a40c38186 0x192616684c689ab 0xcdc26582810a59) (w 0xcbe29d832f066a 0x2bc05982b900d9 0x2ce11f85c680db 0x14f2265c3830c5d)) (q (w 0x14d42e9452d8502 0x174e0ea85fc8a77 0x9222fec3550a75 0xf9c1e58391055a) (w 0xf242e9439187ca 0x13ba1c5c1d50716 0x48c0ae43c989c6 0x57618183a28247))))))) (q (q (q (q (q (q (w 0xc0e28e86370bf5 0x43a1d1c0950b2d 0xc40534485890a 0x165e02280be89c7) (w 0xa622e9c0130c49 0x7940d04299824e 0x67e0f2819e8343 0xad222cc1e508b1)) (q (w 0x33c1c5417782ee 0xe2e0308632856b 0x17e213fc32b04fd 0x7a42c7432b819e) (w 0x51e0f481468b1f 0x2c20d2c1e50349 0x7940d140b183c2 0x7860f282e28347))) (q (q (w 0x572171c3f50b25 0x7940c1415d87e2 0x9fe1fd827e8307 0x17fa196c32d0c25) (w 0xff405845f983ca 0xfce1f9849a8163 0x126e04b81c70a65 0xdfa299c3770a2d)) (q (w 0xbfc26b43bf877e 0xc402845ff89de 0x1896183854a8c27 0xf42317c2ff0965) (w 0x17ca319c51b0822 0x2e2325c33f05b2 0xf92309c0bd0c26 0xd021f2c33f0882)))) (q (q (q (w 0x4842ca44418616 0x18c617f86308b2b 0x802089c1130271 0x244196415182a2) (w 0xc740eb83e48123 0x193606384b887cb 0x9120c8c1910961 0xf6c27d42458216)) (q (w 0x12ae255820a87b7 0x132c20c811d0655 0x81412c848e8997 0x10a212cc4af04e6) (w 0xa0a139c535088e 0x5d40b8428387be 0x884112808882e3 0x31e06384b082eb))) (q (q (w 0xe42062c0c50971 0x136c1c980cf024a 0x13418582490542 0xa8e04e82a28443) (w 0x2921c8c0a1084d 0x97423f40a5854a 0xe4e19f82a5892e 0x882124c2ed0491)) (q (w 0x88602684db0bae 0xbb603881890305 0x1782110c54b0441 0x1321efc4970576) (w 0x109e02682cf0a12 0x12e215ec2bd0b61 0x63c0c684b1011a 0x82c115833b0312))))) (q (q (q (q (w 0xc2602683070612 0x60a0efc1df0099 0xb3c1c44429886a 0x12be1a0804c886b) (w 0x12bc29483d30099 0x136e0b1854c895f 0x139c257833d0099 0x2e219ec529009a)) (q (w 0x30425944af8c1e 0x16c60f380088183 0x1341a185e90579 0x112425942bd867a) (w 0xcf61f684dd098a 0xfb6109807f0585 0xaf402682d30685 0x112605084a4857b))) (q (q (w 0x174a146c28d0011 0x15642ae808701e6 0xaf4026833b00f6 0xcec25782c281e7) (w 0xcfa19dc2bd009a 0xcf2252c04d05aa 0x174e0c6833d8182 0x132213c4270579)) (q (w 0xd7419f45d7867e 0x1341458287092e 0x15c402645e1857a 0x17a615e8287092e) (w 0x79c327c5810175 0xfb42af84f50b52 0xbd415585210c6e 0xd1c2eb857109c2)))) (q (q (q (w 0x147428484970bc2 0x13415e828f050e 0x131426e83d68abf 0x13041aa82bd04fa) (w 0x109c2eb82f50abe 0x125c2b843d78a52 0x14a414383d70abf 0x2b21ebc2bd009a)) (q (w 0xaf4026829309ce 0xaec12445e18986 0xf5a31bc33f0577 0xaec2eb45e18bc2) (w 0x1ec2e984b08577 0xc34273821f0676 0xf5c15e804d05ea 0xf5c15e804d0c6e))) (q (q (w 0x7fc0ce85c88ba7 0x10a432345c98402 0x17240a083bf09e6 0xe6415e827d07d6) (w 0xd42e643bf877a 0xf5c05185d905e6 0xaf418483be806b 0x1341eb830d05ea)) (q (w 0x1c403d82bf006a 0xaf4273821f0676 0x1342e984b90bc2 0xf5c15e82bb07ae) (w 0xa941104035898a 0xd418582490542 0xd61eb82bd009a 0x220efc1df0579)))))) (q (q (q (q (q (w 0xa841c8842707da 0xa2c143820b0546 0xd40ef82bd009a 0x1fc23a403587ae) (w 0x12c417a833c83bf 0x14a4026830d031a 0xdbc0ef83b08443 0x144401a85ad0676)) (q (w 0xaf4273854b043e 0x88425c804d060e 0xf7c2eb41df8a52 0x77c2948035009a) (w 0x88620980ba83bf 0x92603f804b017d 0x9b412182390179 0x142415583b107da))) (q (q (w 0x1341478035067e 0xaf41438497057a 0x77e0ef8239809a 0x3ca121c07f076d) (w 0xaf42a580ad0572 0x91c1d840f3809a 0x2e401884a50ade 0x13416a8035017a)) (q (w 0xd60ef80f300f6 0xb0a079c4a503bd 0x2e401882e70c36 0xb5403d860b017a) (w 0xd40ef80f3009a 0x22c0bc806e806b 0x8e401a40f3810a 0x1341c982bc806b)))) (q (q (q (w 0x13401a830b006a 0x17a401a41df8a52 0x12c201ac04d03be 0xd429a404d8182) (w 0x143419685148183 0x63c26841df8a3e 0xa2e0f285f48473 0x12fa150c03508c5)) (q (w 0x36c21740c7818e 0x98424742a3806a 0x121212dc25b0557 0xd418742b9823a) (w 0xaf629985188577 0xafe28282810a25 0x164a0a8c19502a1 0xb9e01a850f099a))) (q (q (w 0x12e2114c3830451 0xfe42614307818e 0xc3e16985768613 0x12e219dc5490a01) (w 0xcf616a804d809a 0x14721c8c0970b05 0x9ac13482350502 0xaf428d43b1806a)) (q (w 0xede01a84a8857b 0xcba1dfc3fd0971 0x14fc0b3432f806a 0x18c403a845887af) (w 0xcd601a833480eb 0xcda172c03505c9 0xd41994337806a 0x99e01a82668667))))) (q (q (q (q (w 0x9aa134c03504d1 0xd40fa426b806a 0xf7e01a859283eb 0x11321f5c0350b19) (w 0xd429b43ed806a 0x108e01a84228827 0x12b2213c0350b79 0xd41f74429806a)) (q (w 0x69601a81a487df 0x14f20f0c03503c1 0xd420f442f806a 0x113601a8540883f) (w 0xf4220bc035082d 0xd423643d1806a 0x2c601a80b088b3 0x1392231c0350c71))) (q (q (w 0xd41f9446d806a 0xb8e01a82e287e7 0x163a097c035025d 0xd40d14475806a) (w 0x129601a852e8347 0xd6a0a3c035028d 0xd42fe435b806a 0x12b601a86328953)) (q (w 0x14b2266c0350a75 0xd419c44e5806a 0xd601a82728673 0xd0a00cc01901c1) (w 0xe3c30042738756 0xcfc05580848757 0x144612e83708a1b 0xb0a28ac1010349)))) (q (q (q (w 0xa442554215842a 0x91a255c2050412 0x18442dc424784ae 0x14a6232832c8a33) (w 0x16d2296c31d067d 0x3042f8452f8aca 0x13c423384de8a67 0x111a29ac3bf09fa)) (q (w 0x70a29bc1f30182 0x9542f341c38706 0x10541f7453b86da 0xbce11f82f2882b) (w 0x192a29ec20700b1 0x65a29fc62706ba 0x11dc1f7419782f6 0x4ec00c81388a83))) (q (q (w 0x146408f84088033 0x4ee0a98408823f 0x54e0d684810355 0x6ae0ff861f03f9) (w 0x6b61fa8305082d 0x10d2240c04f01d1 0x15041b4443585a6 0x15060c684ea86d3)) (q (w 0x6922a4c5d50845 0x63c25841a582d2 0x14c408483948a97 0x146407685f68213) (w 0x7fc0fe81090276 0x8fc1b940ed8392 0x168c07885428213 0xb6416d838881e3))))))))) (q (q (q (q (q (q (q (q (w 0xb6e32084be8277 0xe921b9c2550a21 0x18642144389882a 0x181427e4395877e) (w 0x105621084c4877f 0x108602785730ab5 0x95613d825504f1 0x12fa1f8c3f10989)) (q (w 0xa9422043fb87f6 0xe2c05f42a5867e 0xace18882b28717 0x151a145c3f70515) (w 0x794233431183d2 0x96e102825a87ef 0x191210ac07b0429 0x100419c41e383c6))) (q (q (w 0x47e0e6811e8673 0xd2200c1e90181 0xfe4254403587fa 0xa8e0f482a287f3) (w 0x47a1fec3ff09c9 0x26405c411f819e 0x1b6017806c87ff 0xea2220c63f07bd)) (q (w 0xe1429d83ad08ae 0x63c20943858c06 0x41e08380188753 0xa2a1c2c3850b9d) (w 0x8341a74413831a 0x36c020839d04ea 0x9d613e82a30622 0xd3e15885250719)))) (q (q (q (w 0x13d2062c0c5097d 0x4c05e438d8502 0x5a403a445780f2 0x119e00185c080eb) (w 0xcb21e5c3cb07c5 0x8d413342a18542 0x22c0bc808484cf 0x13960eb81668953)) (q (w 0xf7a008c0110695 0x9441b2434b8c5a 0xd1c279424d849a 0x3a400f846684a3) (w 0xc4200fc04f027e 0x4dc25a413f8202 0xd961ae83408623 0x3c62d180f102b5))) (q (q (w 0x56e1c184330b9d 0x149c016820f089d 0x93410b829f0536 0xb841a3832d04d6) (w 0x11dc22f823504ce 0xb6214846507de 0x68a10bc3550bb9 0x101211ac4590b3a)) (q (w 0xd62135c0990592 0xaa4042429b86a6 0xd841168556810b 0xabc042422d86be) (w 0x18c02f82f2810b 0x18e23282e480bf 0x141a145c28b0989 0x105a14fc5170542))))) (q (q (q (q (w 0x18a2150c3f505f6 0x2ba154c0ad0c4a 0x6cc2e540af82f2 0x189c273864a855f) (w 0x2ce08480b28593 0xd02084c0990b05 0xeac195427384e6 0x2542d040f181e2)) (q (w 0xa0e141843685c3 0x17020e1c2290385 0x168a172c27b0076 0x15941ae41c38386) (w 0x1b603680ba85e7 0x11440b2829d0771 0x11f423c847b0806 0x45c073839b0702))) (q (q (w 0x4bc10d802b001a 0x108c218834d026a 0x109c11983ef08e2 0x361a38369049e) (w 0x12d2015c1bd07a1 0x127c0cf40e78236 0xc3c05641658302 0x58c07d41bd8a5e)) (q (w 0x54013421b82d6 0x56161808902ea 0xc241f881bd07f5 0x15e405380ba8113) (w 0x8ce05085a082eb 0xe22127c0c70991 0x4b42a4429d8112 0x2240f481a502d2)))) (q (q (q (w 0x2ec05e808f00e2 0x1042ec84b70082 0xea424683de83d3 0x7da184c089059a) (w 0x22419a41f78112 0xcd6044839e861f 0xf621acc08907b9 0x22419b435f8112)) (q (w 0xcce0448332866f 0xe920f9c08903e5 0x2241ef43618112 0xe0604483ec86d3) (w 0x108a060c0890181 0x2241db43898112 0xe960448426873f 0xfba1d5c0890851))) (q (q (w 0x2240f043b78112 0xaee04482ba83c3 0x11321ecc089085d 0x22423643dd8112) (w 0x4be044812e87bf 0x4621f6c08908e9 0x2240d141198112 0xfbe04484a48347)) (q (w 0xd6a1e7c089079d 0x224266435b8112 0xfd6044840087e3 0xb9a151c0890545) (w 0x22429942e78112 0x69604481a487f7 0x78a1fbc08907ed 0x22422041e38112)))))) (q (q (q (q (q (w 0xd2e044834a8803 0x9d2197c089065d 0x22429b42758112 0x105e0448514880b) (w 0x8d21d4c0890751 0x22414f42358112 0xb6044802c853f 0xe82006c0890019)) (q (w 0xcec27a40898112 0xe8602484388677 0x12b21edc3db0659 0x32c2e244238c1a) (w 0xbfc29483aa884f 0xe8400444298c1a 0x10c08580e8885f 0xd1c1e640438006))) (q (q (w 0xf7427940e9876e 0xf361aa834c8217 0x80a219c5dd09e5 0x177427f4203850a) (w 0x13c41fe84ec886f 0x5a41c0444189ea 0x113e0b48416889b 0xd7a228c60f0585)) (q (w 0x1621afc1b306ea 0xb3c12fc20b04be 0x26418685850682 0xb0c02e80f288b3) (w 0xc5410f822b0ac2 0x1ec292852d0aee 0x8ae04c854e80bb 0x102222fc08f06b5)))) (q (q (q (w 0x3120e6c0cf039a 0xc64105446783b6 0x6f40ea846688db 0x118c25f44678656) (w 0x76e0ed832a88eb 0x15040d9840509d5 0x119c1c7832b039a 0xfda0e6c5a50c2e)) (q (w 0xe242258467031a 0x12e42d281cd0c2e 0x63420241cd8b4a 0x73426c832b0366) (w 0x169430b81db08ce 0x35c10d854c839b 0xd4410780db068e 0x10ec1a380db0a4e))) (q (q (w 0x11dc1cf841b0712 0x193427e41db876e 0x12d2107c31d049e 0x116c0bb421b87da) (w 0x86c0aa8047026e 0x75c0b381410082 0x18540eb81ff0886 0x1b2023c5b70626)) (q (w 0x254315802f015e 0x75c30a85b7008e 0x11c063820e808f 0x1b60268047863a) (w 0x5a41fc80810701 0x152c07684b703ca 0x12c403681bd0986 0x1b406184be80db))))) (q (q (q (q (w 0x47c2a94047808e 0x1b627881c903fa 0x167c15a844f0a2d 0xf540ca819301a2) (w 0x344055861c8103 0x7f410081d503a2 0x2e4047806d0102 0x12da036c04700f6)) (q (w 0xeaa040c08f06b6 0x11416d83330ac6 0x2e405d80770012 0x166c04682c50102) (w 0x8c0a880ef02b2 0x7540e481d101a2 0xbd40fe82010366 0x1b6062806d008e))) (q (q (w 0x13cc06a80d901f5 0x614098816302d6 0x1c402083810306 0x10ec21880b90176) (w 0x105c26040778712 0x1dc04784b702d2 0x47c0ff84b50282 0x3440ea8591056a)) (q (w 0x6240ca819306f6 0x1b602380c500da 0xc54236805d0aa9 0x2202ec04700da) (w 0x744235406d8c2a 0x59203bc1fd0402 0x6340f9408182d2 0x2ae28c81fc811b)))) (q (q (q (w 0x140a057c16f03f5 0x118a063c5b3085a 0x5041f640d58406 0x6240d9808081b3) (w 0x31c2d984ea8103 0x3b612082f0818f 0x22077c0db025d 0x3dc151411f8746)) (q (w 0x8141ae85f2825f 0x3ac06841518412 0x1da075c5310402 0x6cc04440778942) (w 0x62410081fd0282 0x59610f82948113 0x41a0b3c17102d9 0x44c25a41078196))) (q (q (w 0xbf40f780d482df 0x3560a4814b0382 0x14c410080f501a1 0x55411585c881eb) (w 0x56e0ad817e82e3 0x10620bbc43d0969 0x18341d5410d821a 0x746306838882ff)) (q (w 0xe120f2c60d07b1 0xd1c28e415b82b6 0x85411282c283df 0xd020f9c2d50aba) (w 0x4ca0fdc6290632 0x183409841338c1a 0x4d630681348263 0x6120fbc60d03ed))))))) (q (q (q (q (q (q (w 0x18340c341858c1a 0x7d630681f4830f 0xfaa101c60d06d1 0x183419442058c1a) (w 0x83e30683808413 0xe7a060c60d0181 0x18341d242258c1a 0x90630683b68457)) (q (w 0xf72127c60d083d 0x183423142f18c1a 0xc4e30683d085fb 0xb8a18ac60d07e5) (w 0x18341fc42e38c1a 0xca630683f08633 0xce2195c60d07f9 0x183401a43338c1a))) (q (q (w 0xb9e30682e6806b 0x14d219cc60d07f5 0x18340d643518c1a 0xda63068400835b) (w 0xcba1a5c60d0695 0x1834202432f8c1a 0xe0630683a886f7 0xb214fc60d053d)) (q (w 0x183414e402d8c1a 0x36306800c853b 0x3ba184c60d0611 0x18340ed40ef8c1a) (w 0x236306808c83b7 0x1132015c60d0055 0x183423a43858c1a 0xe3e30684408713)))) (q (q (q (w 0x3a2150c60d0541 0x183408540e98c1a 0x35630680d48217 0x2321cfc07f0171) (w 0x13ca1d2c1d10896 0xea628f84ff0826 0xa2076c04501d9 0x2840764029884e)) (q (w 0xd34238824081db 0xa2e14584b6869b 0xe9e14783a70a75 0x160a082c2370209) (w 0x14c03984d30a46 0xcec0da840d0806 0x22029c1eb09ea 0x34074401d803a))) (q (q (w 0x2ec0d98622801b 0x6940b4808f033e 0x4ac016407381ee 0xce425c402d869a) (w 0xec415f82688257 0x6dc072814c833f 0x234058854d036a 0x2d401f83e881cb)) (q (w 0x6740bc817b075e 0x11c2db81d709ca 0x13741668380807f 0x83a01fc0c3007e) (w 0x30e0b4835b055e 0xfe25f803f0961 0x12da0a6c0710185 0xc405e80710186))))) (q (q (q (q (w 0x152c1c240c3811e 0x30c05c8071096e 0xb3c31a80588187 0xd3c0ac822c80b3) (w 0x155c056827305a6 0x152c18c4159851e 0x3620bcc343058a 0x7c40ba85c90082)) (q (w 0x142414382cf0abe 0x63c18c40d982f2 0x56406c84c282f3 0x131206cc0c3007e) (w 0xcfc17a805d0056 0xf5c2ca85c882f7 0xf841dd8380833b 0x125c0ce81fb04ba))) (q (q (w 0x12cc0bd82c505a6 0x12dc01f81270732 0x1494155417b8962 0xe7a0cec2d3092e) (w 0xaa40ba80510932 0x130c056819d0ade 0x49c01f80d902f6 0xf140ae40d98186)) (q (w 0x8d427b84f5078e 0x2421c80410266 0x30424182010282 0x5820aec1d10862) (w 0x6840d180f901fe 0x2c25b81d105be 0x5740cd80e30012 0x49c1eb81b30702)))) (q (q (q (w 0xf5c04781d7039e 0xd940a8827d04be 0xb3c16984970c6a 0x2e30a8127058a) (w 0xa9c10f83310585 0xd0c18b835d061a 0x36430a800b067e 0x2e01f84b10186)) (q (w 0x6cc25e862f0625 0xf5c0e381c9098a 0x22061c00b024e 0x6c206cc0a3073e) (w 0x28c05d80d90066 0xc4c26240d983ce 0x57c0d481b301c7 0x1c417a8033041e))) (q (q (w 0x184c0de80ad0176 0x49c0018599013e 0x14405d40f9831e 0xb1410240ff873e) (w 0x14405b801b0586 0x131422180b7824e 0x79c09380ff0c1e 0x5640de80ad031e)) (q (w 0x36425880c301f2 0x10ba005c03f0016 0x12ca061c2e10c2a 0x12dc02384c50056) (w 0x2c25a843d0186 0xae01f833f05ea 0xf4c25e80750965 0x12dc0fd8341098a)))))) (q (q (q (q (q (w 0x12d401580c3087a 0x532023c03f0016 0x2ec05e8075811e 0x2c25a843d096e) (w 0xb1420e838081b3 0xc541b884c081f3 0x13142e48141026e 0x97426180d901f2)) (q (w 0x9f414885250a8a 0xac1678497008e 0x10f401f84b10186 0xf2a005c00b096a) (w 0x1872015c1ff0246 0x16c0688495032a 0x1564018828c807f 0x16dc01140478b06))) (q (q (w 0x11c028855301a2 0x1564018807b007e 0x11e2bd80238b06 0x7542d2831f0055) (w 0x11c011805d0196 0x22011c00b0a72 0x1644304802b807e 0x1564018807b0046)) (q (w 0x8e00585390b06 0xae2ac80310055 0x20c16b8457004d 0x1ec0fe817d010e) (w 0x2c013c193019a 0x804090802a808f 0xae2c1807b03fa 0x7fc0a0814f0435)))) (q (q (q (w 0x17fc1bf84f2810f 0xfd41ad849d09ee 0x14ac1b784b50986 0x7e4092811d0272) (w 0x24c06880870366 0x38400481e70b5a 0x23c2ac80310082 0x11c01581950b06)) (q (w 0xf3a015c00b0046 0x7e4092852b06b6 0x124c04381890366 0x23c02083bd0182) (w 0xb5428640878ad6 0x32e01184c48127 0x74a068c2b90355 0x12d402083ed0282))) (q (q (w 0x2aa06cc5590092 0x101c2a981c50356 0x1ec2c180d90932 0x3662ac8013000a) (w 0x15ac0ca80870aa5 0x15642c180a30132 0x11c01580cb01b2 0xa9a005c00b0046)) (q (w 0x2dc2624023810a 0x2c25c818d0046 0x12d403f80050006 0x2e402580130c12) (w 0x2c062807f07fe 0xae02083ec8047 0x12e4023c1db0981 0xa64233810f0832))))) (q (q (q (q (w 0x12d425d80030056 0xe44011800b097a 0x2c04980c507fe 0x2e402580130c12) (w 0x98c1f4408580fe 0xc840418197016a 0x314011806b03b2 0x12a416b82d105aa)) (q (w 0x1fc0058085019a 0x8e03f80bd0026 0x1fc16184af067d 0x10fc130836c80d7) (w 0x116a042c49705a6 0xdcc1a040878006 0x2b414c813101ee 0x1040e88431010a))) (q (q (w 0x2160058307092e 0xa64024802b0969 0x12d416984e7015a 0xc1c00d806b0092) (w 0x12f2015c00b0046 0xac25c84bb008e 0xc1c25a806b010a 0x2c024801b0096)) (q (w 0x8e03f80bd0046 0xae1868459067d 0xac023c00b0099 0x8c2c580b900f6) (w 0x2c08483068093 0x12400580c50092 0x1ae00580c48093 0x2e2042c02300d9)))) (q (q (q (w 0xc1c03d8085012a 0xa62035c06b0016 0xc4a049c141075a 0x12dc17a84c50376) (w 0x25401e8058816b 0x18541a2800905aa 0xcf201ec0230636 0x3161a180b78016)) (q (w 0xf6062803d0c51 0x3162c180ad0a79 0x14b406280b50971 0x18ac2c1802f00b2) (w 0x2c04280950746 0x9bc0f9400b807a 0x29c033805b0586 0x1ec2ac80b90062))) (q (q (w 0xf400580b7008e 0x2e03580490046 0x2a017c08f0349 0x15b2011c0230b62) (w 0x8c04f80bb0066 0x41a005c00b03ce 0x6cc22f4023829e 0xf614281e48063)) (q (w 0x13c2023c16901c9 0xbba024c5410666 0x8a41058283055a 0xc4a02cc2b30386) (w 0x13dc26b80c7060a 0x1ae18582a480b7 0x352042c29f0a1d 0x2341e782c70782)))))))) (q (q (q (q (q (q (q (w 0x1262a080490162 0x25624182c704a5 0x111c27a804909dd 0x462024c0c10926) (w 0xa84104827f058e 0x13bc27683bd05f6 0x30424e846909ee 0xb1c1658118814f)) (q (w 0x127417d82a10412 0x45c1b340b58182 0xb1c22940b781fa 0x80c126821d06f2) (w 0xb1401a40c585fa 0xcac04a82fc806b 0x52c0fb40958182 0x13bc15084f68197))) (q (q (w 0x3661c684ec81ab 0xa52065c18b0195 0xf2070c3410b0a 0x63c0c2403d8596) (w 0x3e60aa85c881cb 0x3f627a8179098d 0x27402fc05f0171 0x108400e8488813b)) (q (w 0x7f200ec55b009e 0x23c0d980b905da 0x3fe0b4844f0bf2 0x41e02182430011) (w 0x7400180370901 0x41e2ad8421020e 0x2e205ac3bd0169 0x62403881fd0062)))) (q (q (q (w 0xc60b48181030e 0x4260e8843b01b6 0x41c087c4b5096e 0x7c01b801c820f) (w 0x10c004401d8ab6 0x55407a40378842 0x36404a40f58996 0x45e1ea84ed09ea)) (q (w 0x10ba08cc2db05f9 0xc431d82450b5a 0x74421d81170243 0x162a08bc10706c6) (w 0x1c4091c0b90c0e 0x12d403b8189041e 0x74421d803101b6 0x1de08b84f102d2))) (q (q (w 0x12cc16d81ad0989 0x1dc2d6800904d6 0xbd41974077820e 0x1dc05084490b06) (w 0x9ac0044077820e 0x74421d8120822f 0x3d203bc07709e2 0x45c0ee40f5839a)) (q (w 0x8c0aa853103fe 0x6c1614023848a 0x2f416282eb022f 0x9ac03f83690172) (w 0x16b401185c70012 0x284110412181ea 0x16b401140a18242 0x10ec01880db096a))))) (q (q (q (q (w 0x3d405084f103a2 0xbc05c402380ee 0x46430a807d0792 0xe8422d80f70012) (w 0x33c242402f8086 0x102c110407781a2 0x346324838e8143 0x28603b80a108b5)) (q (w 0x1dc22d402f805e 0x41c011802e81eb 0x35606c80d4805f 0x12fa090c043085d) (w 0x204053402f805e 0xd8c0aa820103fe 0xb7c21d815b0732 0x12d2040c0a103a2))) (q (q (w 0x137c06d86150242 0x10ec16f81e10062 0x5fc0e8849d08ca 0x13c4287851b0576) (w 0x8c017815b0102 0x48c25a4023820e 0x3441e6807b01b6 0x8cc217402f89ea)) (q (w 0x10ec01780ff096a 0x89420d81d105be 0xecc08380230982 0x2060838023005f) (w 0x34413380410ab1 0x28627784ed01b2 0xbe417b803d0021 0x1414285834706aa)))) (q (q (q (w 0xd82008c2250836 0x1040a0819f0692 0xa04069811b0226 0x304241817f08c2) (w 0x1d42d0403d8986 0x464008803d0bde 0x3fc01884b50b22 0x10ec0bf84610142)) (q (w 0x20426081d105be 0x17ea008c023020e 0x18f4191403d8396 0x3540b48303007a) (w 0x158c2608011005e 0x41c11285bb02fe 0x8cc00440118046 0x12fa017c3a10b5a))) (q (q (w 0x55407540118022 0x7fc08e8138807b 0x12d40698155007a 0xb7c25b80ff0062) (w 0x8c26081d10876 0x138c2ac40118022 0xa5c23740238b06 0x104201ec23f009e)) (q (w 0xc3c0f282f50072 0x6201cc17f0ac6 0x40425a81550052 0x1ec01f401981ee) (w 0xf94014c0230b06 0xfe15a85690a72 0xcfa027c23b0abd 0x179a03ac30b086a)))))) (q (q (q (q (q (w 0x15bc13e833506ea 0xd5418c82c50686 0xfc258818f0986 0x1d40608483009e) (w 0xb142b8403f8022 0x12d42ba810901fa 0xa7200ec06b003a 0x13b42798355005a)) (q (w 0xd541b0402d89de 0x1cc06981390282 0xb7c21d802d0062 0xb6060848303a2) (w 0x138428580910a39 0xbd401684f50a26 0x9f4035817f08ca 0xe4c0fd402d83f6))) (q (q (w 0x7600e80c3005a 0xb627a83550865 0x13e112841b0212 0xfc027801d0969) (w 0xbc31d401d8022 0x74421d84b70062 0x90c01b810e805f 0xd0c0b284508063)) (q (w 0xb542c1833f0ade 0xb141a1403780f6 0xd84194827d007f 0x3042418355031e) (w 0x12c406185c90282 0x39201bc4c3006e 0x1c403d84b101b6 0xdc25a80f50bde)))) (q (q (q (w 0xbc01881d10876 0xc62017c011003a 0x93c044827d007e 0x120c1aa84c506ee) (w 0x130426180c1093a 0x7600e8011005e 0x14bc24885e5044d 0x6f4008402f8706)) (q (w 0x8f41544031803a 0xde164817100ee 0xe1c2e485310051 0x18a4149835d074e) (w 0x4401b80ad04b6 0x131a014c031003a 0x61411c818f0032 0x10409680bd00e2))) (q (q (w 0x17240a080ef07da 0xb240b8802b096a 0x85200cc1d10876 0x160c16a800500ce) (w 0x56429f86270046 0x18d417940198032 0x3e40874023815a 0x4401480190046)) (q (w 0x3ca008c031003a 0x14200cc079004a 0x49c088401d824e 0x860938020804b) (w 0x12d2014c12700d1 0x49c265402b8b56 0xde09380b28063 0x54a01fc1270bc5))))) (q (q (q (q (w 0x49c078404f824e 0x7e00f84b480a3 0xf5a033c2e10969 0x10c25a4069824e) (w 0x14e02984b48087 0x12d2035c3a10969 0x2c008403d807a 0x8ec01b803c8023)) (q (w 0xf600884b8806f 0x126008804909e1 0x34c06d81150279 0x2c421d81410a9a) (w 0x2c024816903a2 0xde01b83d5007a 0x130c25f80950975 0x2c1ea836305b6))) (q (q (w 0xcc405e4037806e 0xdc0188043022a 0x16418880be8093 0x12dc19881a5011e) (w 0x10c07b804902b6 0xc601b80310832 0x131425b81bb06f5 0xc601e818d0062)) (q (w 0x10ec0608447008d 0x2c018403783a2 0x14b418e80348063 0x63401ac3f70966) (w 0x12dc01880110972 0xa2a018c0c1088e 0x111c018803d031a 0x1b2018c00b0182)))) (q (q (q (w 0xd6a021c06b00ce 0xac04780990372 0x39c069818700e2 0x10ec00884b901da) (w 0x4540b4803103a2 0x23c160802a808f 0x7c07b82e5034a 0x7e0188115008e)) (q (w 0x15c0a481b50bd5 0x60c19c837b01ba 0x32c0e8843b0302 0x12da015c0c1088e) (w 0xc4260401f803e 0x8640828210808f 0x176c18c802b01ba 0x1034212818d079a))) (q (q (w 0x32c11584730836 0xd1c1dc80c1088e 0x6d40b482250b76 0x12e402383a5036e) (w 0x14a015c011096e 0x1534082818301ba 0x2dc06b818d011a 0x1474058850b03de)) (q (w 0x111c00884b90056 0x106c0e8843b0182 0xc41158473044a 0x2c00f84b702d2) (w 0x89420d802c803f 0x1882015c01f0062 0x13a421b813f0736 0x1472016c50109fe))))))) (q (q (q (q (q (q (w 0x7c015802d028e 0x89420d822b08e6 0x4401881d10862 0x4fc0f68180808f) (w 0x1260b483df01b6 0x44015802d008e 0x106c0e8843b0862 0xc41158473044a)) (q (w 0x2c200fc00b003e 0x5040b7402b8532 0xc42a680b101a6 0x74421d803d039a) (w 0x2c00f84b702d2 0x70406d84da805b 0x11c06d8180808f 0x10ec0c6837b07aa))) (q (q (w 0x2c40a2814303a2 0x11e054803d005a 0xc0407d80c501d1 0x58c2078357001e) (w 0x135c219810b00aa 0x6142a684f304a2 0xe6401880db0302 0x74421d818d003e)) (q (w 0x8ac23982250836 0xd4405881450286 0x440c683d5008e 0xf401680c1088e) (w 0xd425b402d8016 0x63401680c1088e 0x16a016c00b007a 0xb400884f10086)))) (q (q (q (w 0xd401b84b8806b 0xd6008801f0732 0xd425b80490971 0x30422380110752) (w 0xb40e8843b0862 0x31a018c00b0062 0x7c00883a50046 0x2c01e8031005a)) (q (w 0x7e14482768023 0x42011c2bd01d1 0x27c008402d8146 0xd604b80108063) (w 0x4201bc09b0021 0x724008403d835e 0x11e0e280108087 0x42024c1a70021))) (q (q (w 0xdf400840538b52 0xa6014801080ab 0x4202bc0650021 0x6c40084059872e) (w 0x196253801080b7 0x42033c1e70021 0x55c008406b88aa 0x1c624d801080db)) (q (w 0x4201fc03f0021 0x16e400840738a32 0x13e027801080eb 0x4203bc0a50021) (w 0x15b4008407b8716 0x2260bb80108103 0x42046c0ab0021 0x43400840918916))))) (q (q (q (q (w 0x7c14d82788023 0x2bc0b6401f868e 0x10a4281409588ba 0x13fc27c84fb09b2) (w 0x146c1df8422812f 0x26e06d81348133 0xbc204fc2170a3d 0xd7c01e400d801a)) (q (w 0x15f4098403d86de 0x88c13c80410482 0xadc0a0820b0332 0x70c1748257048e) (w 0x3dc02483e707c6 0x10641c180110aa2 0x25403540118112 0x4cc09a814101ee))) (q (q (w 0x25407b8056812b 0x15e02180db0546 0xef406b85df0769 0x8942dd83c30546) (w 0x1b2050c24108e2 0x3c2e181850312 0x159c1f680a10282 0xd4c06d82f1044a)) (q (w 0x1b612084710bba 0x36c00681290161 0x5ac00780008143 0x3240c6854d030a) (w 0x10c426d80a10266 0x3408181d10876 0x72000c0db05e2 0x3605d80b9002e)))) (q (q (q (w 0x2040b680cf0049 0x884004400f807e 0x22401584b88143 0xdd404940a38016) (w 0x12cc0df81f506b2 0x127420882fd04fa 0x7405f40938182 0x2200ec00700fa)) (q (w 0x7404080a58ba2 0x10404d40a78112 0x36001800c8137 0x142053c0a70112) (w 0x1f405f855104da 0x28c05380a10112 0x13ec05a850280a3 0x2d425e40a989fa))) (q (q (w 0x17c02884bf098a 0x29c05183990142 0x146053824906c6 0xfa02fc03b0b0d) (w 0x2ae04480ed0bda 0x193c0038061007d 0x2e405380510112 0xc002800e800f)) (q (w 0xe0448051000e 0x1044054841501c5 0xb401a83990022 0x161b180a30006) (w 0x13e427d83db09fd 0x4268400789fa 0xdec0d98308807f 0xfe1ea8643007e)))))) (q (q (q (q (q (w 0x111406681730029 0xb14027807500e6 0xfc0f1834b0366 0xb40e8844b006a) (w 0x56018802500fe 0x73400a80010a2d 0x1194003805307aa 0x23c016803502fe)) (q (w 0x77c04980848003 0x119400380010822 0x23c016803502fe 0xc0518089000a) (w 0x1602980028003 0x4420883370131 0x5fc125827d0ac6 0x84c12a827b04f2))) (q (q (w 0xd401880050096 0x28c0008003005a 0xe01980808003 0xe22000c00b0001) (w 0x16a002c2db0822 0x22400e8001014a 0x14c003c089001a 0x3bc0a081fe801b)) (q (w 0xc422d80f70092 0x4003802d0112 0x7a406d80948023 0x22a00ac1d10862) (w 0x156402a80130aa6 0x21417182c507de 0x54208800503be 0x5fc23285630022)))) (q (q (q (w 0x23c000808900fe 0x1c0168037006a 0x10c402b4005801a 0x1e05f804103a2) (w 0x1352006c12f00b1 0xb9c1b18039016a 0x3dc01e40118822 0x4428d83bd0546)) (q (w 0x341cc80c1093a 0x2fc0208007013a 0x224050807100fa 0x1412480010b06) (w 0x165c022805e800f 0x1ea006c0650012 0x19407b800d0136 0x74421880050086))) (q (q (w 0xb0a006c0010112 0x162419382710856 0x2fc01480770122 0x3b405580710012) (w 0x130a008c2490112 0x3dc01182fd04ea 0x2404084110076 0x106c0e8843100e2)) (q (w 0x1404484c1044a 0x1c00680110002 0x2600080050492 0xbf413e8581003d) (w 0x39200ac2250836 0x15fc06d84cf01be 0x47c2088009002a 0x13040e8843b04ca))))) (q (q (q (q (w 0x924044800d0022 0x400280070b06 0xbf41ce85dc8013 0x130c06d8133097e) (w 0x89420d81d10862 0x83411740158822 0xbf413e8259068e 0x7626082250836)) (q (w 0x7428d84a300d9 0x104405f8041002a 0x44004861500fa 0x92400384c1001a) (w 0x1e00280010112 0x10c035836b0811 0x5fc03182e68013 0x3340b680090822))) (q (q (w 0x16fc13c82310042 0x12c03f82130ab2 0x14000808900a6 0xb401b8035011e) (w 0x12c16e4001800e 0xc4016800100a6 0x3a000c005000e 0x2c00040038006)) (q (w 0x1603380a08003 0x12e4003c41506f5 0x64400340098c86 0x2ec00b8004801b) (w 0x1f400140058172 0x1404480bb0172 0x4aa002c0530007 0x224017800f8532)))) (q (q (q (w 0xc01a804d0002 0x13400740118c86 0x22007c643006a 0xc0088035009a) (w 0x13c17a81668013 0x12f40d9832d039a 0x12e41bd84c10976 0x190c1ca8465001e)) (q (w 0x240168037011e 0xc01a804d0112 0x1340068096801f 0x3c047802d006a) (w 0xa52004c0030012 0xd0c00282070032 0xd409d852f0ade 0x40048003006e))) (q (q (w 0x1e0c68006801b 0xd4006800b0972 0x12ac2d7400d8006 0x382007c0010a5e) (w 0xcfc1a0847f04ba 0xd425c802b00ba 0x3c00080890006 0x2c00340098012)) (q (w 0xb401a808f012e 0x1e001800d0012 0x22402181bd00d1 0x21a004c001000e) (w 0x2e01680690092 0xc9415881170179 0x2b403f860f04b6 0x40018035005a)))))))))) (q (q (w 0x2404480050016 0x1482005c003000e 0xbfc189400d813e 0x12cc0d984bd001a) (w 0x36112841b00d2 0x169c2288525091d 0x6c0068055015a 0x2c029807f017a)) (q (w 0xd40448009090e 0xc0038001005a 0x11c0d5808c8013 0xb6403780830aa6) (w 0x1e405e80130a1a 0x1c004802700a6 0xc01b80350002 0x412180048003))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2521582 : (runProg 5 (evenMask 217) (s2521582,get4 s2521582 0) p2521582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h79 h80 h95 h107 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z3901 u8 8) u72 72) u91 91)
  have u51 := (R (R (R Z3912 u8 8) u72 72) u115 115)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521582 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3274 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z572,Z2019,Z3823,Z572⟩,⟨Z1038,Z2342,Z4075,Z1038⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z2779 u50 50),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩⟩,⟨⟨Z139,(R u98 Z1827 98),Z3489,Z139⟩,⟨(R u79 Z659 79),(R u107 Z2091 107),Z3875,(R u79 Z659 79)⟩,⟨(R u82 Z1113 82),Z2375,Z4164,(R u82 Z1113 82)⟩,⟨(R Z1470 u61 61),(R Z2881 u55 55),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z300,Z1893,Z3593,Z300⟩,⟨Z789,(R u123 (R u107 Z2216 107) 123),(R (R Z3913 u8 8) u72 72),Z789⟩,⟨Z1182,(R (R (R Z2485 u80 80) u111 111) u128 128),Z1182,Z1182⟩,⟨Z1525,(R u60 (R u57 Z2969 57) 60),Z1525,Z1525⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1948 98),Z3686,(R u65 Z446 65)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R Z2297 u61 61),Z3957,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R u27 Z1236 27),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u27 Z1236 27),(R u27 Z1236 27)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z3224 u125 125) u128 128),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1739 98),Z3320,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z615,Z2040,Z3830,Z615⟩,⟨Z1064,Z2357,Z4109,Z1064⟩,⟨Z1394,Z2787,Z1394,Z1394⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R u98 Z1837 98),Z3536,(R (R Z193 u66 66) u72 72)⟩,⟨Z671,(R u98 Z2145 98),Z3883,Z671⟩,⟨Z1132,(R u63 Z2385 63),Z1132,Z1132⟩,⟨(R Z1494 u95 95),(R (R Z2906 u119 119) u128 128),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1901 u97 97),Z3615,(R u79 Z343 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2236,Z3925,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1197,(R u51 Z2604 51),Z1197,Z1197⟩,⟨Z1530,(R (R (R Z3013 u114 114) u121 121) u124 124),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z452 65),(R Z1983 u55 55),Z3758,(R u65 Z452 65)⟩,⟨(R u82 Z997 82),Z2311,Z4025,(R u82 Z997 82)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z2726 u55 55) u61 61),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z3229 u128 128),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1768 u33 33) u43 43),Z3331,(R u1 Z104 1)⟩,⟨Z628,Z2051,Z3854,Z628⟩,⟨(R Z1072 u81 81),Z2363,Z4128,(R Z1072 u81 81)⟩,⟨(R u60 Z1413 60),Z2799,(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨(R u65 Z231 65),Z1852,Z3543,(R u65 Z231 65)⟩,⟨(R Z719 u80 80),(R u98 Z2154 98),(R (R Z3895 u8 8) u72 72),(R Z719 u80 80)⟩,⟨(R Z1153 u55 55),Z2436,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u57 Z2922 57),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z349 u72 72),(R u34 Z1917 34),Z3633,(R Z349 u72 72)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u107 Z2253 107),Z3935,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1213,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1213,Z1213⟩,⟨Z1539,(R u60 (R Z3094 u59 59) 60),Z1539,Z1539⟩⟩,⟨⟨Z512,Z1997,Z3789,Z512⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z4056,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1628,(R u63 (R u60 Z3265 60) 63),Z1628,Z1628⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1801 34),Z3339,(R u65 Z126 65)⟩,⟨(R u79 Z648 79),Z2064,Z3866,(R u79 Z648 79)⟩,⟨(R u18 Z1094 18),Z2369,Z4137,(R u18 Z1094 18)⟩,⟨(R (R Z1443 u91 91) u124 124),Z2859,(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z1880,Z3575,(R u65 Z238 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z2161 98),(R (R Z3903 u8 8) u72 72),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2460,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1503,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1937 98),Z3642,(R u65 Z434 65)⟩,⟨(R u27 Z934 27),Z2262,Z3946,(R u27 Z934 27)⟩,⟨Z1226,(R u60 (R u51 Z2656 51) 60),Z1226,Z1226⟩,⟨Z1545,(R Z3199 u61 61),Z1545,Z1545⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z2009 u111 111) u119 119),Z3810,(R u79 Z543 79)⟩,⟨Z1025,Z2331,Z4067,Z1025⟩,⟨(R u82 Z1328 82),Z2767,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1643,(R u63 (R u60 Z3269 60) 63),Z1643,Z1643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3317,(R u65 Z24 65)⟩,⟨(R Z612 u80 80),Z2025,Z3826,(R Z612 u80 80)⟩,⟨Z1039,Z2344,Z4078,Z1039⟩,⟨(R (R u27 Z1364 27) u59 59),Z2781,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩⟩,⟨⟨Z175,(R u98 Z1828 98),Z3493,Z175⟩,⟨(R u79 Z660 79),Z2097,Z3880,(R u79 Z660 79)⟩,⟨(R u82 Z1115 82),Z2377,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1471 u61 61),(R Z2883 u55 55),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u79 Z340 79),Z1894,Z3596,(R u79 Z340 79)⟩,⟨Z790,(R (R u107 Z2218 107) u111 111),(R (R Z3914 u8 8) u72 72),Z790⟩,⟨Z1184,(R (R (R Z2486 u80 80) u111 111) u128 128),Z1184,Z1184⟩,⟨Z1527,(R u57 Z2972 57),Z1527,Z1527⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1950 98),Z3735,(R u65 Z447 65)⟩,⟨Z970,(R Z2299 u61 61),Z3960,Z970⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2700,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u63 Z1562 63),(R (R Z3225 u125 125) u128 128),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨Z88,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3324,Z88⟩,⟨(R Z616 u80 80),Z2042,Z3833,(R Z616 u80 80)⟩,⟨Z1065,Z2358,Z4110,Z1065⟩,⟨(R u27 Z1399 27),Z2788,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1838 98),Z3538,(R u1 Z207 1)⟩,⟨Z704,(R u98 Z2148 98),Z3884,Z704⟩,⟨Z1135,(R u63 Z2390 63),Z1135,Z1135⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1903 u97 97),Z3619,(R u79 Z344 79)⟩,⟨(R u82 Z906 82),(R u60 Z2240 60),Z3928,(R u82 Z906 82)⟩,⟨Z1200,(R (R (R u51 Z2615 51) u55 55) u59 59),Z1200,Z1200⟩,⟨Z1533,(R (R (R Z3015 u114 114) u121 121) u124 124),Z1533,Z1533⟩⟩,⟨⟨Z497,(R Z1984 u55 55),Z3762,Z497⟩,⟨(R u82 Z998 82),Z2320,Z4050,(R u82 Z998 82)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2736,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1606,(R u63 Z3235 63),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u107 Z1790 107),Z3333,(R u65 Z115 65)⟩,⟨(R u79 Z645 79),Z2054,Z3858,(R u79 Z645 79)⟩,⟨(R Z1074 u81 81),Z2365,Z4129,(R Z1074 u81 81)⟩,⟨Z1432,(R Z2802 u114 114),Z1432,Z1432⟩⟩,⟨⟨(R u65 Z232 65),Z1862,Z3546,(R u65 Z232 65)⟩,⟨(R Z721 u80 80),(R u98 Z2157 98),(R (R Z3896 u8 8) u72 72),(R Z721 u80 80)⟩,⟨(R Z1154 u55 55),Z2456,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1500,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1500,Z1500⟩⟩,⟨⟨Z406,(R u34 Z1922 34),Z3635,Z406⟩,⟨Z917,(R u107 Z2254 107),Z3936,Z917⟩,⟨Z1215,Z2647,Z1215,Z1215⟩,⟨Z1540,(R u60 (R Z3096 u59 59) 60),Z1540,Z1540⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z2005 u111 111) u119 119),Z3803,(R u27 Z515 27)⟩,⟨(R u82 Z1010 82),(R (R Z2328 u111 111) u125 125),Z4060,(R u82 Z1010 82)⟩,⟨(R u82 Z1322 82),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1629,(R u63 Z3266 63),Z1629,Z1629⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1802 34),Z3341,(R u65 Z127 65)⟩,⟨(R u79 Z656 79),(R u57 Z2070 57),Z3868,(R u79 Z656 79)⟩,⟨(R u82 Z1103 82),Z2370,Z4140,(R u82 Z1103 82)⟩,⟨(R (R Z1444 u91 91) u124 124),Z2872,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z1881,Z3579,(R u65 Z239 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u123 (R u107 Z2199 107) 123),(R (R Z3906 u8 8) u72 72),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2472,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1504,Z2965,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1942 98),Z3644,(R u65 Z437 65)⟩,⟨(R u51 (R u27 Z935 27) 51),Z2267,Z3949,(R u51 (R u27 Z935 27) 51)⟩,⟨(R Z1229 u72 72),(R u60 Z2664 60),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨Z1546,(R Z3200 u61 61),Z1546,Z1546⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R Z2010 u111 111) u119 119),Z3813,(R u107 (R u79 Z545 79) 107)⟩,⟨Z1027,Z2332,Z4069,Z1027⟩,⟨(R u82 Z1329 82),Z2768,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 (R u60 Z3270 60) 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1735 98),Z3318,(R u65 Z25 65)⟩,⟨(R Z613 u80 80),Z2028,Z3827,(R Z613 u80 80)⟩,⟨Z1043,Z2345,Z4104,Z1043⟩,⟨(R (R u27 Z1366 27) u59 59),Z2782,(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩,⟨⟨Z176,(R u98 Z1829 98),Z3495,Z176⟩,⟨Z663,(R u107 Z2103 107),Z3881,Z663⟩,⟨(R u82 Z1120 82),Z2380,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1473 u61 61),(R Z2884 u55 55),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u79 Z341 79),Z1898,Z3602,(R u79 Z341 79)⟩,⟨Z793,Z2223,(R (R Z3917 u8 8) u72 72),Z793⟩,⟨Z1187,(R (R Z2487 u80 80) u128 128),Z1187,Z1187⟩,⟨Z1528,(R u60 Z2977 60),Z1528,Z1528⟩⟩,⟨⟨(R u65 Z449 65),Z1958,Z3739,(R u65 Z449 65)⟩,⟨(R u18 Z971 18),(R Z2300 u61 61),Z4022,(R u18 Z971 18)⟩,⟨(R u57 Z1245 57),(R (R Z2721 u55 55) u61 61),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R Z3226 u125 125) u128 128),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1746,Z3325,(R u1 Z101 1)⟩,⟨(R Z617 u80 80),Z2043,Z3835,(R Z617 u80 80)⟩,⟨Z1069,Z2359,Z4113,Z1069⟩,⟨(R u60 (R u27 Z1401 27) 60),Z2793,(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1839 98),Z3539,(R u1 Z211 1)⟩,⟨Z716,(R u98 Z2151 98),Z3885,Z716⟩,⟨Z1141,(R u63 Z2396 63),Z1141,Z1141⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z345,(R u34 Z1906 34),Z3620,Z345⟩,⟨(R u82 Z907 82),(R u60 Z2242 60),Z3930,(R u82 Z907 82)⟩,⟨(R Z1205 u8 8),(R (R (R u51 Z2616 51) u55 55) u59 59),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z1535,(R u60 Z3086 60),Z1535,Z1535⟩⟩,⟨⟨(R Z509 u66 66),Z1988,Z3763,(R Z509 u66 66)⟩,⟨(R u82 Z1007 82),(R (R Z2323 u111 111) u125 125),Z4053,(R u82 Z1007 82)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z2747 u113 113) u119 119) u125 125),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩,⟨Z1617,(R u63 Z3246 63),Z1617,Z1617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1795 u97 97) u115 115),Z3335,(R u65 Z118 65)⟩,⟨(R u79 Z646 79),(R Z2060 u72 72),Z3860,(R u79 Z646 79)⟩,⟨(R Z1075 u81 81),Z2367,Z4132,(R Z1075 u81 81)⟩,⟨Z1437,(R Z2804 u114 114),Z1437,Z1437⟩⟩,⟨⟨(R u65 Z233 65),Z1866,Z3572,(R u65 Z233 65)⟩,⟨(R Z723 u80 80),(R u98 Z2158 98),(R (R Z3900 u8 8) u72 72),(R Z723 u80 80)⟩,⟨(R Z1155 u55 55),Z2458,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨Z1501,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1501,Z1501⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1932 98),Z3639,(R u1 Z420 1)⟩,⟨(R u27 Z922 27),(R u107 Z2256 107),Z3939,(R u27 Z922 27)⟩,⟨Z1217,(R u60 (R u51 Z2652 51) 60),Z1217,Z1217⟩,⟨Z1541,Z3177,Z1541,Z1541⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),(R Z2006 u111 111),Z3805,(R (R Z534 u15 15) u43 43)⟩,⟨(R u82 Z1011 82),Z2329,Z4061,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z2753,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1630,(R u63 Z3267 63),Z1630,Z1630⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1810 34),Z3427,(R u65 Z128 65)⟩,⟨(R u79 Z657 79),(R u57 Z2074 57),Z3873,(R u79 Z657 79)⟩,⟨(R u82 Z1107 82),Z2371,Z4158,(R u82 Z1107 82)⟩,⟨(R (R Z1445 u91 91) u124 124),Z2878,(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩⟩,⟨⟨Z282,Z1886,Z3589,Z282⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u123 (R u107 Z2204 107) 123),(R (R Z3908 u8 8) u72 72),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2482 u111 111) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1510,(R u60 (R u57 Z2966 57) 60),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1943 98),Z3647,(R u65 Z441 65)⟩,⟨(R u51 (R u27 Z937 27) 51),Z2278,Z3951,(R u51 (R u27 Z937 27) 51)⟩,⟨(R Z1231 u72 72),(R u60 Z2665 60),(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨Z1551,(R Z3201 u61 61),Z1551,Z1551⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z2011,Z3816,(R u107 (R u79 Z551 79) 107)⟩,⟨Z1032,Z2333,Z4070,Z1032⟩,⟨(R u82 Z1331 82),(R Z2776 u50 50),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 (R u60 Z3271 60) 63),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1736 98),Z3319,(R u65 Z28 65)⟩,⟨(R Z614 u80 80),Z2039,Z3829,(R Z614 u80 80)⟩,⟨Z1053,Z2356,Z4105,Z1053⟩,⟨(R (R u27 Z1367 27) u59 59),Z2783,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u98 Z1836 98),Z3496,(R (R Z190 u66 66) u72 72)⟩,⟨Z669,(R (R Z2115 u97 97) u121 121),Z3882,Z669⟩,⟨Z1129,Z2381,Z1129,Z1129⟩,⟨Z1481,Z2901,Z1481,Z1481⟩⟩,⟨⟨Z342,(R Z1900 u97 97),Z3614,Z342⟩,⟨Z796,(R u60 Z2235 60),Z3924,Z796⟩,⟨Z1191,(R u57 (R u51 Z2499 51) 57),Z1191,Z1191⟩,⟨Z1529,(R u60 Z2978 60),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z450 65),(R Z1982 u55 55),Z3756,(R u65 Z450 65)⟩,⟨(R u18 Z983 18),Z2309,Z4024,(R u18 Z983 18)⟩,⟨(R u27 Z1247 27),(R (R Z2722 u55 55) u61 61),(R u27 Z1247 27),(R u27 Z1247 27)⟩,⟨(R u63 Z1568 63),(R (R Z3227 u125 125) u128 128),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u51 Z1765 51),Z3328,(R u1 Z103 1)⟩,⟨Z618,Z2045,Z3837,Z618⟩,⟨(R Z1070 u81 81),Z2361,Z4124,(R Z1070 u81 81)⟩,⟨(R u60 (R u27 Z1404 27) 60),Z2794,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1840 98),Z3540,(R u65 Z221 65)⟩,⟨(R Z718 u80 80),(R u98 Z2152 98),Z3886,(R Z718 u80 80)⟩,⟨(R Z1151 u55 55),Z2435,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1911 34),Z3632,(R u79 Z346 79)⟩,⟨(R u82 Z910 82),(R u107 Z2250 107),Z3931,(R u82 Z910 82)⟩,⟨Z1210,(R (R (R u51 Z2619 51) u55 55) u59 59),Z1210,Z1210⟩,⟨Z1538,(R u60 (R Z3093 u59 59) 60),Z1538,Z1538⟩⟩,⟨⟨(R Z510 u66 66),Z1991,Z3787,(R Z510 u66 66)⟩,⟨(R u82 Z1008 82),(R (R Z2325 u111 111) u125 125),Z4055,(R u82 Z1008 82)⟩,⟨(R u82 Z1316 82),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1620,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1800 34),Z3337,(R u65 Z125 65)⟩,⟨(R u79 Z647 79),(R Z2063 u72 72),Z3861,(R u79 Z647 79)⟩,⟨(R u18 Z1089 18),Z2368,Z4136,(R u18 Z1089 18)⟩,⟨(R (R Z1442 u91 91) u124 124),(R Z2805 u114 114),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z1868,Z3574,(R u65 Z237 65)⟩,⟨(R u79 Z761 79),(R u98 Z2160 98),(R (R Z3902 u8 8) u72 72),(R u79 Z761 79)⟩,⟨Z1158,Z2459,Z1158,Z1158⟩,⟨Z1502,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1502,Z1502⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1936 98),Z3641,(R u1 Z421 1)⟩,⟨(R u51 (R u27 Z926 27) 51),(R u107 Z2258 107),Z3945,(R u51 (R u27 Z926 27) 51)⟩,⟨Z1223,(R u60 (R u51 Z2655 51) 60),Z1223,Z1223⟩,⟨Z1542,(R Z3198 u61 61),Z1542,Z1542⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2008 u111 111) u119 119),Z3806,(R u79 Z539 79)⟩,⟨Z1023,Z2330,Z4064,Z1023⟩,⟨(R u82 Z1325 82),Z2755,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1631,(R u63 Z3268 63),Z1631,Z1631⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1826 98),Z3488,(R u65 Z130 65)⟩,⟨(R u79 Z658 79),(R u57 Z2083 57),Z3874,(R u79 Z658 79)⟩,⟨(R u82 Z1109 82),Z2374,Z4161,(R u82 Z1109 82)⟩,⟨(R Z1469 u61 61),(R Z2880 u55 55),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1892,Z3591,(R (R Z296 u66 66) u72 72)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u123 (R u107 Z2212 107) 123),(R (R Z3909 u8 8) u72 72),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1516,(R u60 (R u57 Z2968 57) 60),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1944 98),Z3684,(R u65 Z443 65)⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2280,Z3952,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨Z1235,(R (R (R Z2695 u114 114) u115 115) u124 124),Z1235,Z1235⟩,⟨Z1552,Z3223,Z1552,Z1552⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z2016,Z3817,(R u107 (R u79 Z556 79) 107)⟩,⟨Z1037,Z2339,Z4074,Z1037⟩,⟨(R u82 Z1332 82),(R Z2778 u50 50),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3272 63),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2521582 ok2521582)
