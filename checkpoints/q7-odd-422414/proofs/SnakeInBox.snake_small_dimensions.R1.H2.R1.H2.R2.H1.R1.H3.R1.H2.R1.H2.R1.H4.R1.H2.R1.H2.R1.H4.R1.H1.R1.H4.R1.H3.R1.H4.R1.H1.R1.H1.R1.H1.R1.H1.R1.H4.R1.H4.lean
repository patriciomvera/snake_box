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
private def s2521575 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1745101) (lf 1056865) (lf 141838208024582)) (node (lf 50029725442067) (lf 62128917192783) (lf 3490139) (lf 50029725442067)) (node (lf 129204361715851) (lf 120960977617098) (lf 128653061865496) (lf 129204361715851)) (node (lf 1396149973103722518) (lf 13429734148749316948012) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 13356032135) (lf 13490512009) (lf 3547567) (lf 13356032135)) (node (lf 1286173) (lf 6107586579) (lf 3178861) (lf 1286173)) (node (lf 15906349229) (lf 123709890977997) (lf 138550143057966) (lf 15906349229)) (node (lf 11584834534455804051498) (lf 62129454063665) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 11745222791) (lf 129207314800843) (lf 3211569) (lf 11745222791)) (node (lf 1417385) (lf 16443482325) (lf 3424633) (lf 1417385)) (node (lf 35737416622125) (lf 1843297) (lf 128656685744206) (lf 35737416622125)) (node (lf 68723570860061) (lf 2007157) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1237015) (lf 15906611405) (lf 3473729) (lf 1237015)) (node (lf 15637749927) (lf 15101272277) (lf 1425454) (lf 15637749927)) (node (lf 434227) (lf 860233) (lf 434227) (lf 434227)) (node (lf 516155) (lf 14020102025498824769596) (lf 516155) (lf 516155)))) (node (node (node (lf 9799024774) (lf 13893181639) (lf 3162371) (lf 9799024774)) (node (lf 10537361555) (lf 132505178595533) (lf 3440993) (lf 10537361555)) (node (lf 1053944578930204810) (lf 1810525) (lf 105563585773596) (lf 1053944578930204810)) (node (lf 4362543145) (lf 132507057873101) (lf 4362543145) (lf 4362543145))) (node (node (lf 5033287691) (lf 15638143177) (lf 3375385) (lf 5033287691)) (node (lf 1269911) (lf 120410819158163) (lf 3285391) (lf 1269911)) (node (lf 11142112670088899674126) (lf 121510733389981) (lf 123157785346106) (lf 11142112670088899674126)) (node (lf 103916399583387) (lf 132507057660081) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 1204243) (lf 1053955576194228362) (lf 3473719) (lf 1204243)) (node (lf 1368103) (lf 1777863) (lf 3375485) (lf 1368103)) (node (lf 62126769446953) (lf 12987084341976450662480) (lf 128657491050586) (lf 62126769446953)) (node (lf 106115557187757) (lf 8389566517) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 10268893331) (lf 12322848423588720623630) (lf 3178821) (lf 10268893331)) (node (lf 8560118009301034123400) (lf 14564270233) (lf 1785946) (lf 8560118009301034123400)) (node (lf 102816485367955) (lf 1925227) (lf 102816485367955) (lf 102816485367955)) (node (lf 35738222010417) (lf 139104597409980) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 4764917767) (lf 113263121064070) (lf 3285391) (lf 4764917767)) (node (lf 120407060603019) (lf 132506252353741) (lf 3359079) (lf 120407060603019)) (node (lf 4094042157) (lf 51133398229021) (lf 128653330300956) (lf 4094042157)) (node (lf 4362543129) (lf 139104396091597) (lf 4362543129) (lf 4362543129))) (node (node (lf 11476885643) (lf 58829979623499) (lf 3309861) (lf 11476885643)) (node (lf 1286297) (lf 7852433491) (lf 3482023) (lf 1286297)) (node (lf 97318524510351) (lf 139103053717661) (lf 113262583201856) (lf 97318524510351)) (node (lf 103366643826842) (lf 132506722107568) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10403094675) (lf 7315497035) (lf 3440955) (lf 10403094675)) (node (lf 96218610196615) (lf 1630359) (lf 3383707) (lf 96218610196615)) (node (lf 106114751783081) (lf 123709823844560) (lf 131956428636256) (lf 106114751783081)) (node (lf 139100906021021) (lf 1693423836420964440) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1237127) (lf 113813078204559) (lf 3162439) (lf 1237127)) (node (lf 58827831894059) (lf 52232909905995) (lf 2064508) (lf 58827831894059)) (node (lf 12685058227) (lf 1630361895557480490) (lf 12685058227) (lf 12685058227)) (node (lf 11806492703664705568816) (lf 1056831) (lf 11806492703664705568816) (lf 11806492703664705568816)))) (node (node (node (lf 11208351879) (lf 5973352521) (lf 3416479) (lf 11208351879)) (node (lf 14698111115) (lf 1080987069898653896) (lf 3391851) (lf 14698111115)) (node (lf 12684992683) (lf 68725987057693) (lf 113261375242286) (lf 12684992683)) (node (lf 105565532881064) (lf 1135037413930401964) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 1215997189164187654) (lf 58829174300683) (lf 3408175) (lf 1215997189164187654)) (node (lf 1843353) (lf 16443416787) (lf 3424627) (lf 1843353)) (node (lf 96768768688270) (lf 9298167940976408625308) (lf 131954281152576) (lf 96768768688270)) (node (lf 35738222026805) (lf 203417436569682) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 14161240211) (lf 14832738507) (lf 3350935) (lf 14161240211)) (node (lf 7046832169) (lf 53332287332377) (lf 3506559) (lf 7046832169)) (node (lf 132504104607913) (lf 196819561267238) (lf 138554572243056) (lf 132504104607913)) (node (lf 9298010295745849426076) (lf 2072701) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 12416393353) (lf 114363102445710) (lf 3162451) (lf 12416393353)) (node (lf 102816082665643) (lf 12765570287405265141786) (lf 105563317338136) (lf 102816082665643)) (node (lf 16443187381) (lf 129758144315562) (lf 16443187381) (lf 16443187381)) (node (lf 106115490054320) (lf 8658067569) (lf 106115490054320) (lf 106115490054320))))) (node (node (node (node (lf 1138823) (lf 14228750536) (lf 1056833) (lf 1138823)) (node (lf 32437539397643) (lf 62128917192781) (lf 3318163) (lf 32437539397643)) (node (lf 129205167022219) (lf 120960977617050) (lf 131951596797976) (lf 129205167022219)) (node (lf 1396149972701069334) (lf 13429788191944845393964) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 7305658333200028598407) (lf 14564335817) (lf 3383707) (lf 7305658333200028598407)) (node (lf 14832345243) (lf 1522266157712302098) (lf 3244397) (lf 14832345243)) (node (lf 1433647) (lf 139103322218715) (lf 105565599039546) (lf 1433647)) (node (lf 11584834534455804051482) (lf 13577380161132188991568) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 13892706439) (lf 120410416439435) (lf 3359031) (lf 13892706439)) (node (lf 1482921) (lf 9003002018649834406036) (lf 3449251) (lf 1482921)) (node (lf 35737416622121) (lf 53332690051161) (lf 131955220676686) (lf 35737416622121)) (node (lf 68723839311901) (lf 1024117) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1677910035) (lf 1695823) (lf 3506497) (lf 1677910035)) (node (lf 12416589993) (lf 14564368537) (lf 1523770) (lf 12416589993)) (node (lf 3557187603) (lf 860201) (lf 3557187603) (lf 3557187603)) (node (lf 4228341807) (lf 14020102025498287898684) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1105927) (lf 113812943986823) (lf 3187075) (lf 1105927)) (node (lf 12550643867) (lf 123709085573321) (lf 3473761) (lf 12550643867)) (node (lf 1053944579064422538) (lf 68725987057755) (lf 113260167282716) (lf 1053944579064422538)) (node (lf 4362543129) (lf 132507057873069) (lf 4362543129) (lf 4362543129))) (node (node (lf 10403045515) (lf 14564270217) (lf 3178789) (lf 10403045515)) (node (lf 1269903) (lf 14698569875) (lf 3375473) (lf 1269903)) (node (lf 11142112670088899641358) (lf 139103053766813) (lf 128655343566906) (lf 11142112670088899641358)) (node (lf 102816351084699) (lf 132506990739664) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1812127763) (lf 1053962173263995018) (lf 3522871) (lf 1812127763)) (node (lf 335911) (lf 14564253847) (lf 3391869) (lf 335911)) (node (lf 11216124826914795126824) (lf 12987084341976316444752) (lf 131956025983066) (lf 11216124826914795126824)) (node (lf 139101174472891) (lf 139104664330421) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10268893319) (lf 114912858300615) (lf 3227973) (lf 10268893319)) (node (lf 1400875) (lf 1794139) (lf 1835104) (lf 1400875)) (node (lf 12081062034) (lf 1630362445917470794) (lf 12081062034) (lf 12081062034)) (node (lf 96718788228421268288241712) (lf 139104597278908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)))) (node (node (node (lf 11208302727) (lf 1646665) (lf 3293443) (lf 11208302727)) (node (lf 12550627475) (lf 132506252353737) (lf 3424615) (lf 12550627475)) (node (lf 7315267629) (lf 68725718605853) (lf 131951865233436) (lf 7315267629)) (node (lf 106115288703129) (lf 139104396091565) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 13624369291) (lf 58829040082955) (lf 3326245) (lf 13624369291)) (node (lf 1581213) (lf 6241853525) (lf 3539313) (lf 1581213)) (node (lf 96218744414351) (lf 139103053652125) (lf 119859653066816) (lf 96218744414351)) (node (lf 103366643761306) (lf 7852548179) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 10403111059) (lf 7315529805) (lf 3473723) (lf 10403111059)) (node (lf 11678318759) (lf 118761350283414) (lf 3408255) (lf 11678318759)) (node (lf 132503030849705) (lf 876643) (lf 138553498501216) (lf 132503030849705)) (node (lf 139101174472885) (lf 1693423836420964408) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10330573028832560988180) (lf 114363102478534) (lf 3211591) (lf 10330573028832560988180)) (node (lf 58827026554891) (lf 12765570287955625001034) (lf 85772107743256) (lf 58827026554891)) (node (lf 12148170901) (lf 130307900137643) (lf 12148170901) (lf 12148170901)) (node (lf 12953559225) (lf 778303) (lf 12953559225) (lf 12953559225)))) (node (node (node (lf 13355835527) (lf 14027399367) (lf 3449251) (lf 13355835527)) (node (lf 14698373275) (lf 1728595) (lf 3441003) (lf 14698373275)) (node (lf 15906218155) (lf 68725718556701) (lf 119858445107246) (lf 15906218155)) (node (lf 105565532881048) (lf 1135039063399170220) (lf 105565532881048) (lf 105565532881048))) (node (node (lf 11745222795) (lf 120410416455883) (lf 3440943) (lf 11745222795)) (node (lf 1843393) (lf 14295916693) (lf 3252619) (lf 1843393)) (node (lf 96768768655502) (lf 6510338139) (lf 138551351017536) (lf 96768768655502)) (node (lf 35738222026797) (lf 203417436569650) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 14161436819) (lf 15906480331) (lf 3375425) (lf 14161436819)) (node (lf 7046766601) (lf 6510288969) (lf 3539327) (lf 7046766601)) (node (lf 864788446912544936) (lf 196819158614054) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9298023808193998979228) (lf 68727329366077) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 14564139161) (lf 113813011087502) (lf 3342675) (lf 14564139161)) (node (lf 129205167038635) (lf 121510733439131) (lf 113259898847256) (lf 129205167038635)) (node (lf 16443220149) (lf 15772237994) (lf 16443220149) (lf 16443220149)) (node (lf 178126521466952) (lf 8658067553) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 1204359) (lf 1630279) (lf 8657969249) (lf 1204359)) (node (lf 50029725442059) (lf 62128917192777) (lf 3375457) (lf 50029725442059)) (node (lf 837765199746654346) (lf 120960977551514) (lf 138548666662936) (lf 837765199746654346)) (node (lf 1515577) (lf 13429788193594314162220) (lf 1515577) (lf 1515577))) (node (node (lf 109962438189190) (lf 15638077641) (lf 3211535) (lf 109962438189190)) (node (lf 14832345237) (lf 14698586323) (lf 3309933) (lf 14832345237)) (node (lf 26941189349391) (lf 139103053766869) (lf 113262180548666) (lf 26941189349391)) (node (lf 11584834534455803985946) (lf 13577380161132188794928) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 13892968591) (lf 129206509461643) (lf 3408183) (lf 13892968591)) (node (lf 1482925) (lf 14564352199) (lf 3187075) (lf 1482925)) (node (lf 62126769446959) (lf 12987084341976450695256) (lf 138552290541646) (lf 62126769446959)) (node (lf 95509714816837451367415836) (lf 958549) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 1677910023) (lf 52232104534087) (lf 3522881) (lf 1677910023)) (node (lf 15637815465) (lf 15101272265) (lf 1572928) (lf 15637815465)) (node (lf 483379) (lf 132506789159081) (lf 483379) (lf 483379)) (node (lf 516143) (lf 139104127525053) (lf 516143) (lf 516143)))) (node (node (node (lf 4764803079) (lf 13490512007) (lf 3195139) (lf 4764803079)) (node (lf 14698127515) (lf 132505178595529) (lf 3490145) (lf 14698127515)) (node (lf 3288703019) (lf 53332555816989) (lf 119857237147676) (lf 3288703019)) (node (lf 532537) (lf 139104127639757) (lf 532537) (lf 532537))) (node (node (lf 11476787339) (lf 1663051) (lf 3195173) (lf 11476787339)) (node (lf 1237135) (lf 119860996235410) (lf 3441009) (lf 1237135)) (node (lf 11142112669538808283150) (lf 139103322218709) (lf 131953878499386) (lf 11142112669538808283150)) (node (lf 846779546229620890) (lf 132506990739632) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 3422740499) (lf 5436448843) (lf 3359035) (lf 3422740499)) (node (lf 385063) (lf 1728711) (lf 3416479) (lf 385063)) (node (lf 106114751783085) (lf 15101305041) (lf 138553095848026) (lf 106114751783085)) (node (lf 139100906021045) (lf 16913440948) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1253527) (lf 114912858300559) (lf 3293509) (lf 1253527)) (node (lf 58827026571307) (lf 52233044189259) (lf 1917034) (lf 58827026571307)) (node (lf 7852171285) (lf 1630362445917470762) (lf 7852171285) (lf 7852171285)) (node (lf 11806492703664705601592) (lf 139104060407996) (lf 11806492703664705601592) (lf 11806492703664705601592)))) (node (node (node (lf 13355786375) (lf 5973286983) (lf 3326211) (lf 13355786375)) (node (lf 14698111123) (lf 1008921229322191048) (lf 3457383) (lf 14698111123)) (node (lf 7315365933) (lf 53332555767837) (lf 138548935098396) (lf 7315365933)) (node (lf 106115288604825) (lf 139104127393965) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 13624500363) (lf 58829979639883) (lf 3309867) (lf 13624500363)) (node (lf 1843357) (lf 14564368595) (lf 3359091) (lf 1843357)) (node (lf 792729753094504590) (lf 8265136760400524181660) (lf 123158187999296) (lf 792729753094504590)) (node (lf 102816283967642) (lf 7852417075) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013723795) (lf 7315628109) (lf 3522875) (lf 12013723795)) (node (lf 11275657350) (lf 1777753) (lf 3441023) (lf 11275657350)) (node (lf 132504104607919) (lf 196819561496646) (lf 131957099724906) (lf 132504104607919)) (node (lf 139101174472877) (lf 1693423836420833336) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10330573028832560988168) (lf 936862535504150670) (lf 3260743) (lf 10330573028832560988168)) (node (lf 58827831861259) (lf 12765570287955625000986) (lf 95667712540696) (lf 58827831861259)) (node (lf 16443154611) (lf 15839617226) (lf 16443154611) (lf 16443154611)) (node (lf 12953559217) (lf 210015311609918) (lf 12953559217) (lf 12953559217)))) (node (node (node (lf 11208417415) (lf 14564270279) (lf 3482023) (lf 11208417415)) (node (lf 120409073868947) (lf 6107603027) (lf 3457387) (lf 120409073868947)) (node (lf 12685025453) (lf 68725718491165) (lf 123156980039726) (lf 12685025453)) (node (lf 101716906541208) (lf 1974385) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 13892706443) (lf 129206509478091) (lf 3457327) (lf 13892706443)) (node (lf 123158188490904) (lf 14832836821) (lf 3375481) (lf 123158188490904)) (node (lf 96218677297294) (lf 6510338127) (lf 119860592590926) (lf 96218677297294)) (node (lf 35738222026781) (lf 203417436438578) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7748434236364146507923) (lf 14832771277) (lf 3408193) (lf 7748434236364146507923)) (node (lf 11879653543) (lf 6510288921) (lf 1245208) (lf 11879653543)) (node (lf 1080969475564863656) (lf 1908841) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 532543) (lf 14020102025498824900700) (lf 532543) (lf 532543))) (node (node (lf 7969822186296669536392) (lf 1712209) (lf 3359067) (lf 7969822186296669536392)) (node (lf 102816082649227) (lf 121510733373595) (lf 119856968712216) (lf 102816082649227)) (node (lf 1396149973103820838) (lf 1941613) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1679561) (lf 8658067521) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1204363) (lf 1468216364308684806) (lf 8657838145) (lf 1204363)) (node (lf 50031738724379) (lf 123709085573325) (lf 3408225) (lf 50031738724379)) (node (lf 1053937981860438154) (lf 120410617757850) (lf 102265050841116) (lf 1053937981860438154)) (node (lf 466997) (lf 139104396091627) (lf 466997) (lf 466997))) (node (node (lf 109962438312073) (lf 14027399305) (lf 3277079) (lf 109962438312073)) (node (lf 14832607389) (lf 14295916691) (lf 3342701) (lf 14832607389)) (node (lf 11142112670088899674150) (lf 139103053766861) (lf 119859250413626) (lf 11142112670088899674150)) (node (lf 11584834533905444192282) (lf 13577380161131920359472) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 927837190347636870) (lf 981897982156300426) (lf 3424567) (lf 927837190347636870)) (node (lf 12081004712) (lf 1777875) (lf 3219847) (lf 12081004712)) (node (lf 62126769446957) (lf 12987084341976450695248) (lf 123159932829786) (lf 62126769446957)) (node (lf 106115557187765) (lf 958517) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1252013892092182534) (lf 12322848423588720623686) (lf 3547567) (lf 1252013892092182534)) (node (lf 15637881001) (lf 15101272217) (lf 1687630) (lf 15637881001)) (node (lf 417811) (lf 15638003880) (lf 417811) (lf 417811)) (node (lf 1581121) (lf 139104597410012) (lf 1581121) (lf 1581121)))) (node (node (node (lf 4764852231) (lf 13893165191) (lf 3219847) (lf 4764852231)) (node (lf 120407060603027) (lf 132506252353743) (lf 3514795) (lf 120407060603027)) (node (lf 7315234859) (lf 51133398294557) (lf 123155772080156) (lf 7315234859)) (node (lf 466969) (lf 139104127639725) (lf 466969) (lf 466969))) (node (node (lf 13624270987) (lf 50033081294923) (lf 3260709) (lf 13624270987)) (node (lf 10335993998) (lf 1744981) (lf 3457393) (lf 10335993998)) (node (lf 97318524510375) (lf 139103322218701) (lf 138550948364346) (lf 97318524510375)) (node (lf 103366643826858) (lf 132506990543024) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 5570224147) (lf 6241755211) (lf 3391803) (lf 5570224147)) (node (lf 319495) (lf 1728663) (lf 3359103) (lf 319495)) (node (lf 132503030849709) (lf 15101272273) (lf 128657893703776) (lf 132503030849709)) (node (lf 139100906021037) (lf 16443408564) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1237139) (lf 114912858267791) (lf 3342661) (lf 1237139)) (node (lf 58827831877675) (lf 52233044189211) (lf 1966192) (lf 58827831877675)) (node (lf 12416622771) (lf 1630362445917274154) (lf 12416622771) (lf 12416622771)) (node (lf 11806492703664705601584) (lf 1056863) (lf 11806492703664705601584) (lf 11806492703664705601584)))) (node (node (node (lf 10134610055) (lf 7047028807) (lf 3350935) (lf 10134610055)) (node (lf 12550627467) (lf 1080978823360118984) (lf 3359083) (lf 12550627467)) (node (lf 11879686315) (lf 53332555702301) (lf 102266258800686) (lf 11879686315)) (node (lf 864792845361676440) (lf 1080994218401956012) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 1171471) (lf 50033081278475) (lf 3359023) (lf 1171471)) (node (lf 1581209) (lf 14832804051) (lf 3391859) (lf 1581209)) (node (lf 96768768688294) (lf 9298154428528259072156) (lf 128655746220096) (lf 96768768688294)) (node (lf 1548349) (lf 6644457523) (lf 1548349) (lf 1548349))) (node (node (lf 12013756563) (lf 14027432139) (lf 3277117) (lf 12013756563)) (node (lf 3288670247) (lf 6510288981) (lf 3473791) (lf 3288670247)) (node (lf 132504104607917) (lf 196819561496614) (lf 138554169589866) (lf 132504104607917)) (node (lf 7084401006900703232156) (lf 1693423835615526968) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 12416393367) (lf 114363102478478) (lf 3359055) (lf 12416393367)) (node (lf 10994520702001000833034) (lf 12765570287955624935450) (lf 102264782405656) (lf 10994520702001000833034)) (node (lf 12685090997) (lf 15839617194) (lf 12685090997) (lf 12685090997)) (node (lf 12953526449) (lf 1056893) (lf 12953526449) (lf 12953526449)))) (node (node (node (lf 13355901063) (lf 15638012103) (lf 3514795) (lf 13355901063)) (node (lf 8043618171440365453450) (lf 5704933395) (lf 3506539) (lf 8043618171440365453450)) (node (lf 15906250925) (lf 123709890978005) (lf 128654538260526) (lf 15906250925)) (node (lf 105565532782744) (lf 62129722695729) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 113811198697611) (lf 129207314784459) (lf 3522863) (lf 113811198697611)) (node (lf 160532187676712) (lf 16443449557) (lf 3408249) (lf 160532187676712)) (node (lf 1450033) (lf 6376087631) (lf 123159127523406) (lf 1450033)) (node (lf 68723839311931) (lf 203416228479026) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 15944596496403) (lf 15906513101) (lf 3440961) (lf 15944596496403)) (node (lf 12416524455) (lf 5973286937) (lf 1277980) (lf 12416524455)) (node (lf 1466419) (lf 925801) (lf 1466419) (lf 1466419)) (node (lf 4362592303) (lf 14020102025498824900668) (lf 4362592303) (lf 4362592303))) (node (node (lf 1269787) (lf 53331750412361) (lf 3391835) (lf 1269787)) (node (lf 129205167055019) (lf 120410684874907) (lf 123155503644696) (lf 129205167055019)) (node (lf 1396149973103820822) (lf 68727060930667) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1745097) (lf 1056881) (lf 1745097) (lf 1745097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156e270814509c9 0x9da2aec2230405 0x10ea2afc27b0436 0x134422d45618986) (w 0x154416e85028ac7 0x159e08180088acb 0x1372232c42108c9 0x130c260456985ba)) (q (w 0x12b22b6c45f0ad7 0x80a2b7c4c10986 0x134421b42e985d2 0x130426184888ae3) (w 0xf422bac3490ae7 0x133c1fa43d186be 0x15e625e85778846 0x133a2bdc4d10979))) (q (q (w 0x15f61fa848509a2 0x1344226457f8692 0x160e261845e8b03 0xd6c2c2c41d0929) (w 0x16262b184368b0f 0xc022bdc57b0885 0x95c2ae458b8482 0x11ac25d84a28b1b)) (q (w 0x4f21c1c1fb0706 0x334093458f81fe 0x152c18685128b23 0x15e62bc83d48b27) (w 0x144a26cc4d907e9 0x37406a4595837a 0x5f22cbc139027a 0x6fc0f54599831a)))) (q (q (q (w 0x78c0a281270b12 0x844144820283c7 0x46c1f441eb8436 0x160422d45898232) (w 0x16761c383aa8b37 0x31a2cfc38706e9 0x108c26441938326 0x168e247848c8b43)) (q (w 0x11722d2c41b088d 0x222d3c4cb099a 0x11f2047c08f0122 0x11f6242809189a2) (w 0x10cc0fd841708dd 0xc8414582028b53 0x16b615580088b57 0x80a26ac4d507e9))) (q (q (w 0x64a196c32f065a 0xb8c1744193832a 0x146c022853c832b 0x2401e853c85c7) (w 0x16be20e843c85d3 0x16c6004803d0a7d 0xb4a2d9c03d0011 0x11428e45b584e2)) (q (w 0x16b418345b78a7e 0x16e6168827a8b5b 0x222ddc2870405 0x15322dec0950132) (w 0x110a2dfc5530676 0x15b41ea45c189a2 0x17162e0845a8b87 0x12c426b45c78302))))) (q (q (q (q (w 0x4ac21ec3f5087a 0x10fe210843e8b93 0x132a2e5c3270405 0x63429a45cd899a) (w 0x107c24683468b9f 0x12360a680c6883f 0x10ca2e8c0450271 0xc1220bc0bf082e)) (q (w 0x54424644338486 0x12360e581b082a3 0x14622e9c09b015d 0x222eac03d0076) (w 0x2ba2ebc0970126 0x14c22ecc0970076 0x11405745db8b66 0x177e0aa81f88bbb))) (q (q (w 0x11fa23bc4d108ed 0x1584223447f899a 0x6fc0de85148ac3 0x7bc2b184ce8bc3) (w 0x133e0e181ef87ea 0x4e22f1c3530a9d 0xec22f2c03f01fa 0x8941b341eb83d6)) (q (w 0xec22f3c3af075a 0xa62114c2230452 0x9e413d822304ae 0x17a620e84ae8447) (w 0x143c2a983130a8d 0x46409083788bd7 0x17be12f839a8bdb 0x17c60ff82010531)))) (q (q (q (w 0xf5a2f9c4d1092d 0xfbc1af83a30ade 0x30c0cd456f86fe 0x3140ce419b833e) (w 0x15c0b5419f8182 0x12e22fac1af0366 0x46c1cc45f78986 0xec41d6813704be)) (q (w 0x32406685510a3a 0xf4c0be835d06be 0x108c20c84bd088a 0xfbc1dd84b5096e) (w 0xf0c2a7835307e6 0x95c12545f98aa6 0x17f613c85fb84f6 0x3342a881550a39))) (q (q (w 0x11141e9817d06be 0x12dc2118419097a 0xfbc1dd85f9096a 0xf0c2a7835307e6) (w 0x134425a45ff8aa6 0xeec300c45b09a3 0x30404581da8c07 0x6bc0da81770332)) (q (w 0x181e1be83ac8c0b 0xf4c1a1835d07ba 0x132425e83ef07aa 0xeb412f83988c13) (w 0x1836073860b8762 0x97c307c3670761 0x18462f3839903fa 0x83c13c46138c1a)))))) (q (q (q (q (q (w 0x175c171853d0c2b 0x48c19e833b0136 0x14f410785fa8c2f 0x185c04d85d705c6) (w 0xcec01881070246 0x158c24b4617867a 0x2c40ed449783da 0x13ac30b81b102ee)) (q (w 0x3140cc45638336 0x96412446198182 0x187618183070c37 0x48c171861f808a) (w 0x37c083813b0c43 0x6ac0cc800701c6 0x158c0b7816b00b6 0x1864275833d0676))) (q (q (w 0xb403680ae8333 0x18640cc81090062 0x1dc0cd41998336 0xd4c3014077815e) (w 0x15040f883c302ca 0x9ec29885250a8a 0x8404f82d305fe 0x37c09f80d5000a)) (q (w 0xfcc1f7813d0272 0x38c0ad41ab830a 0x33407881e28ac7 0x14942a285410a86) (w 0x78e1f785310a32 0x8a311c0df01a5 0x2542744625841e 0x78c31186250012)))) (q (q (q (w 0x6140d585630c26 0x664275833d0676 0x1ec05880790c32 0x5aa03cc19b00da) (w 0x6ae302809302de 0xf0c0b2860303d9 0x14cc29381c306a6 0x2642df85490a1a)) (q (w 0x66c05881ab00f2 0xcec0c283f307de 0x13a203cc19909d6 0x10c00446038676) (w 0x158c30981e28c0b 0x61430280090082 0x1e401584eb067a 0x1e630c81990356))) (q (q (w 0x13ac03c80950c05 0xc1c03d85b480f3 0x18140cd806f0556 0x1de03c8077007a) (w 0x1e61f085a703d9 0x142c03dc3190386 0x15140cd80b10786 0x6141f983ef0a62)) (q (w 0x1dc2744199867a 0x1de275833b0332 0x9c40ccc19505a5 0xaac03483070476) (w 0xfcc1f7807a80d3 0x12dc266844480f7 0x3ac0af81ae8357 0xf84096817d036e))))) (q (q (q (q (w 0x10642648439088a 0xfbc25a84b70846 0x168425a41e387e6 0x5940e083bb07c2) (w 0x83c13d456387de 0xd2a2d3c0090b43 0x10c2d945738ae6 0xce415e82d28b6b)) (q (w 0xc1c181823b04e2 0x181603780950556 0x7cc0af8107035d 0x78c05b83bb033e) (w 0xd4c18c85630a4e 0xb8c28680cd0786 0xcec0c286050a92 0xdc03b84eb067a))) (q (q (w 0x2cc2da8045007a 0x12f41eb41e380ee 0xc0c016861a8b6b 0x149404d81b5060e) (w 0xee40af81650536 0x55c30446138776 0xd7c27d85430326 0x12f41ea83d305ba)) (q (w 0xd4c30984b50846 0x78c29e85410786 0xcf419d818507de 0x6c20c9c07709d6) (w 0x594292809b03e6 0x108c25a83bb02be 0x13ec16e83d5097a 0x15041e18353016e)))) (q (q (q (w 0xcec0c283ef0a7a 0x1bc00441e3867a 0x90c30cc0710c13 0x9e230dc307015e) (w 0xc64107834b04fa 0x25404c85070012 0x59414d861b0136 0xfbc1a983bb0772)) (q (w 0x106c25a848909da 0xf5425e84c10846 0xa241cc462387de 0xe62313c3b1075a) (w 0x189c1b385e703fa 0xf0c31146278c1a 0x64c0f180b3030a 0xb740c9c4eb00ee))) (q (q (w 0x5dc0d8462389d6 0x173425f462982de 0xdfc315c3d307ba 0x189c1a1856506be) (w 0x67c1e181f70326 0x6141f786230a02 0x2dc275807703c6 0x185c0d7419380ee)) (q (w 0x59429381f30362 0x108c25a83bb02be 0x67c16e83d5097a 0xd4c1e180b709fa) (w 0x6141f781930a92 0x64e03b84eb0676 0x324066813b0a41 0x12f4211849106ae))))))) (q (q (q (q (q (q (w 0x189c2ac835f07ae 0x67c28281f705ba 0x15140c283ef016e 0x78e2ab8353067a) (w 0x10c00480b30c09 0x15140f18343807a 0x13ac19e81930b7e 0xb3c30d407780ee)) (q (w 0xbfc1694193815e 0x24107827b0446 0x45c06341e38152 0x7b42cd81a28923) (w 0x15862b0817c8c2f 0xfcc0b280f1025a 0x188e08c81068c37 0x175c313c1b1036a))) (q (q (w 0x188a316c03d0086 0x188e0d881b5005a 0x18be29f833f0a8d 0x10ac318c4c50811) (w 0x3cc319c0bf0002 0xf141ea40ed81da 0xdc411981fb05b2 0x109c000806701e6)) (q (w 0x103c2088469081a 0x11c423984750816 0xd6c10b8011040e 0x111c249818106ae) (w 0x106420d84bd0932 0x10dc21c843b0846 0xd4c19e83f307de 0x6d404d84e880cf)))) (q (q (q (w 0x4b4075833b09c6 0xfcc30d816700ce 0x19e275815f006e 0x5942a0862d0a55) (w 0x48c033854f067a 0xb741ea406782be 0x4ac09f85f88467 0x5f4223841b0876)) (q (w 0xb661f9803700ce 0x102c21583c7017d 0xac406c82a308f2 0xd4c1df83bb06ae) (w 0x6cc0b8816b0092 0x12602185d7036a 0x14f41e183530c25 0x106425b80490a8a))) (q (q (w 0x112420e8495088a 0xcec095810d01d6 0x10ec09682d9067a 0x19c0be84470836) (w 0x3c4271803707e6 0x106c21d812d09da 0xfcc033817d088e 0x133425b4049806e)) (q (w 0x254155861c80cf 0xec02085470012 0x16dc28e8263067e 0x25415586208563) (w 0xb8c28c80410012 0x15ec0be42d98baa 0x17416e815f07aa 0x1a418180a509ea))))) (q (q (q (q (w 0x25403782ab0c0a 0x10c29080090786 0xb8c2ea82d9008a 0x124158833b067a) (w 0x12f2024c3f307de 0x57c1ea83bb09a2 0x29427a805d05ba 0xaac30280690606)) (q (w 0xd4c1e1809500de 0x10c28f85210012 0xb8c2ea82d9008a 0xfbc158833b067a) (w 0xeec0d5817e80bb 0x33402e40a587e6 0x63c27f40498092 0x13f202ec5cf016e))) (q (q (w 0x2dc05984fb0c0a 0x14cc03484f88357 0x13ea0d5c1ab0a62 0x176c01e83c5816e) (w 0x14c20d5c1ab0012 0x6ac02183c5878a 0x13ac19e833b0156 0x126024818f031a)) (q (w 0x16fc2a283430a75 0x21a1c3c3031a 0x9e2204c40b0812 0xf0c1de440f803e) (w 0x45e08b81088823 0x15ba213c13d0276 0x14ec29c84f9031e 0x166c0d244738a6e)))) (q (q (q (w 0xfcc1f781bf03da 0x141c1e1807a834b 0x125c1b84475834a 0x14542978353037a) (w 0x11cc0c684750aae 0x1542239c3f307de 0x154c2a785cf0ade 0x46c2f381f908e6)) (q (w 0x3ac08481170232 0x554111411780ee 0x34408b8139017a 0x9f416982d5084e) (w 0x9ec13c822d05fe 0x2540468009041e 0x2a403f80990136 0x9a08bc0490326))) (q (q (w 0x9e0698625044e 0x30c0ac81d903f1 0x1c401340d38182 0x24107827901a6) (w 0x1dc04c809b012a 0x1de02480b3022e 0x78a069c0490325 0x34c04c809500ee)) (q (w 0x23405e40778092 0x1de024819300ee 0x9ec11d82ff0331 0x26404a8009041e) (w 0x12403b806d015e 0x142c0c6807a80ef 0x34e1e1833d0a62 0x45e2a2833d0aa5)))))) (q (q (q (q (q (w 0xc24294809b0605 0xee41f081650536 0x106425a84cb0776 0x7b422d845d0846) (w 0x173c28783530386 0xfbc069854f0a6a 0x2920acc3c307e6 0x14a41a9819982ca)) (q (w 0x6620ecc54f0b9e 0x14c42928353031a 0x6cc0ec833d0a82 0x29c1948249006a) (w 0x1841678303060e 0xf0c0ac808d015e 0xd409e8518814f 0x2418380c9019a))) (q (q (w 0x1c403782cf0302 0x108c057844300c2 0xf5429284bd0136 0xc640c782dd0ac6) (w 0x150428584fb06a6 0xf0c1f983ef067a 0x2401a830682b3 0x1c40378199859e)) (q (w 0x26c0da81d9815e 0x17fc0af81650a52 0x2dc0ac84ff031e 0x1dc08b80a70166) (w 0xcf429e40778092 0x175a053c62f0676 0x9f40d88279041e 0xc641f0834b036e)))) (q (q (q (w 0x59429380b30a1a 0x132c24483bb02be 0x108c20c841b096a 0xf5425e84bf0982) (w 0x2dc27e818f05ba 0x56619d83c307de 0x240af80350369 0x1c403780a504f6)) (q (w 0x22c057806105a2 0x1fc22881a283c7 0x18425c80af0836 0x5940df80a50776) (w 0x1ec28681e30a4e 0xf0c0ac8533031a 0xfcc19d854906a6 0x143c059853480f7))) (q (q (w 0x68a0acc1c1037e 0x11440ac83e105de 0x12e4211841b0992 0xfbc0b283bb096a) (w 0x5c40b5415987e6 0x6cc0da806f03c7 0xdc404580eb015e 0x56429482ed0bd6)) (q (w 0x151c2a783530786 0x1dc2df80a700f6 0x17405242238092 0x92a113c0af00c2) (w 0x83c13d82790512 0x154411385d7012e 0x126c11183dd06fe 0x12e4211841b0992))))) (q (q (q (q (w 0x14a41f783bb096a 0x153c1a983c302b2 0x16fc053807b0a8e 0x17f2111c04900ee) (w 0x175c04b8227841e 0x9ec01a800885db 0x6d4168807100de 0x88c0af82ed015e)) (q (w 0xd4c1e181590a52 0x29c03d854f0a8e 0x12602480770b7e 0x69a03bc28d0405) (w 0x4b203dc3f302ca 0x108422a4159819a 0xbb61e183e08447 0x45c28583190382))) (q (q (w 0x25404680090b42 0x1432177c33d07de 0x241ef80890382 0xdd410783c306fa) (w 0xbbc2df80a704f6 0xbbe19d804907de 0xfbc18c81c107c1 0x13f40c783d48653)) (q (w 0x83c16980b105aa 0x1434044800900e2 0xf0c1de829b0652 0xcec1f785bf014e) (w 0x108c26484bd02ca 0x114420d84b9089a 0x10861e183288113 0x90404681170a16)))) (q (q (q (w 0x12401882ef0112 0x113421184c9067a 0xbbe0c9850a8113 0x2cc0c9818d0a61) (w 0x10840c9854488ab 0x108619e845505de 0x1084036818f09f9 0x224057806102fe)) (q (w 0x13240b2833b07e6 0x1064222844d0846 0x5641714089889e 0x6aa171c03707e6) (w 0x6340c781ab8082 0xa6c18382410a32 0xcec0248343077a 0x6940d54343867a))) (q (q (w 0xcf419d81170a32 0x90402185ac834b 0x6941e182328357 0xfbc1a181ab022e) (w 0x108c25e81650092 0x114420d84b9089a 0x10e404482e3005a 0xcf4075844f0832)) (q (w 0x10c28c41a58676 0x69404a80090082 0x10e404482e3005a 0xcf4075844f0832) (w 0x3ac1f981590676 0xdc22784190872 0x63c11941a58112 0x2c41a1c4fb0467)))))))) (q (q (q (q (q (q (q (w 0x45c1e183290a16 0x694171807f0356 0x132421c8089005a 0x113c2118419097a) (w 0xcec02483ef089a 0x14c2044c0eb067a 0x7040df850b0166 0x12401681ab022e)) (q (w 0x14ca0d2c1d9067a 0x7040df850d0166 0x1fc19d81a50b7e 0x594044807b0342) (w 0x11a044c0eb07e6 0x2bc0d5852501fe 0x124002800700de 0x34a0d2c089067a))) (q (q (w 0x8cc27d80b70162 0x4b421b8423097a 0x1041e18519019a 0xb40d58009022e) (w 0xfcc1f780af006e 0x694075833d0092 0x34c038819881a7 0x10c2d040d3834a)) (q (w 0x25429280090482 0x124069809b0062 0x8ca044c089067a 0x2ba069c2dd0ae6) (w 0x224301411780c2 0x666066835a8113 0x696120833d09cd 0x180c024808906f6)))) (q (q (q (w 0x22620e84488093 0x57c0b281b50a51 0x12602484ea83b3 0xb8e018803306f5) (w 0xdea194c24104f5 0x7c21dec02d005e 0xd7c1eb4421831a 0x11561c38376886f)) (q (w 0x11820d2c1a509d5 0x180c2754473883a 0xf9a0d2c1a508eb 0x3ac09e44798782) (w 0x5f40d384978192 0x11361f98443089a 0xfcc1f781bd0c2d 0x12fe07f81388937))) (q (q (w 0x11340be80cd0a39 0x113622183f302ca 0xfaa239c473095d 0x8cc0d183c1036e) (w 0x108c20c84bd089e 0xfcc1f78443088a 0x13061c383e6895f 0x13f227ac1650935)) (q (w 0x6340c78533016e 0x64c01e81aa8a43 0x14f610780088357 0x6aa2b1c0410011) (w 0x172a0d5c4750156 0xb34180856f864a 0x9ec2b9c2770436 0x69402481ab0af7))))) (q (q (q (q (w 0x16f418341a588ea 0x13aa0d5c2cd041a 0x6960d284e7067a 0x83617d82cf015d) (w 0x11d604e82ab060d 0x16220acc3f302b1 0x5fa2cdc0c5079e 0xc0a2d6c1ed0b8a)) (q (w 0x186a047c32b011e 0xdf423c432b819a 0x16f60e6816a88f3 0xfaa2dfc6230366) (w 0xc0a2e2c3090782 0x12c424e409d813a 0x1ec1b884530963 0x175629485cb81e2))) (q (q (w 0x176e1f6817b07cd 0x17e608d811f0271 0x17fe08c811d0271 0x4e2302c5f907da) (w 0x7406a461381ba 0x37609c813d01ba 0x185e21380310279 0xd6c0be80890929)) (q (w 0x185c28e408987e6 0x22430dc0c9019a 0x14a41a9805d02ca 0x15cc2eb86030a9e) (w 0x8140d28049041e 0x80a2b9c2d1015e 0xc0419283270356 0xb340248573014e)))) (q (q (q (w 0xf9c0bd83ce8357 0xc9612d82cd87da 0x29c12482fd0402 0x15ce01981a50092) (w 0x92c10082590649 0x15ca192c1a50092 0xcc19280950a7a 0x6ae16880af0356)) (q (w 0x31c1e081d307d5 0x181425e80d107aa 0x147421185350c2e 0x175422684f505aa) (w 0x18641a9805d05a6 0x153c29480090a1e 0x1fc0d581a507de 0x12404680950136))) (q (q (w 0x11360b281a287ab 0x4e420e851708a6 0xdac08483a9093a 0x6dc1be8121072e) (w 0x163415f83eb07ce 0x6941f9807105a6 0x8ec024809b00fe 0xbf417f857304f2)) (q (w 0x6ac1168033064a 0xcc19280950012 0x114c2e584e288a7 0xcc192809b00fe) (w 0x4e428f4453845a 0x5f408483a9019a 0x63c2578121072e 0xafc28083eb07ce)))))) (q (q (q (q (q (w 0x59416981950b1a 0x114c24ec52b0c32 0x26c03f81a507e6 0x15cc13c823b0092) (w 0xc9417e82ff07aa 0xd4c0d5822d0066 0x1fc0d283f3093a 0x9e411d80490136)) (q (w 0xbf417f83d50ae6 0x6ac1168033064a 0xdac1848478864b 0x12f424c834b0466) (w 0x11142118419090a 0x33413e81810886 0x146c13c835305ba 0x29c2a4852109fa))) (q (q (w 0x69402483f307de 0x3b21a5c33b0356 0x5b402f80db001a 0x8cc1eb837106b6) (w 0x126424a807300ea 0x106420e8429097a 0x110c22284490846 0xb740c780cd0302)) (q (w 0x150427d851906a6 0xd2c0c9808f05de 0x1241f983ef067a 0xb3c030822d034a) (w 0x2401a80dd00da 0xc94057807100de 0x14a42de81b4801b 0xdc41be80f107d2)))) (q (q (q (w 0xf0420c849906d6 0xd4c0bf80a5088a 0x153c0ec805d0a3a 0x2401a80dd001a) (w 0x8b40d2804907e6 0x2bc038806f00c2 0x133424c400d864a 0x2bc167830680bf)) (q (w 0xd8c07780be80e7 0xf5c03d842b078e 0x12f4227840b0466 0x81c211841908e2) (w 0x5f40448443088a 0x8ac0c780230192 0x65410184fb0426 0xb4c15e832705aa))) (q (q (w 0x2c1f983ef0602 0x59413d833d06a6 0xf0405b83428047 0x6dc0de83eb0a62) (w 0x106c25e84510346 0xefc25a84b90846 0x594011829b041a 0x1504292850b06a6)) (q (w 0x1241f983ef067a 0x23404d807f034a 0x26404a800900e2 0x3413d80a700e6) (w 0xf041f440238356 0xdac1dd81b706fa 0x113c24c84b70346 0x22422282650832))))) (q (q (q (q (w 0xd4c0b2861b02fa 0x153c02e853f0a52 0x1cc03f809b0046 0xfcc006827b014e) (w 0x360d581a50092 0x5aa011c28d04f1 0x88c0d0407582ea 0x106c223817c8113)) (q (w 0x2f40348602811f 0x187405340a5801a 0x74402d81cb014a 0x69402486270366) (w 0x29627180070246 0x29404a85d70a4d 0x7b2052c0050676 0x5f429a84470b06))) (q (q (w 0x76402e81b70396 0x29429485d70366 0x1241f983ef019a 0xcf429440a5800a) (w 0xac01e85bf0a4a 0x340d280490012 0x16c419d82e881b7 0x29e05382630086)) (q (w 0x36c19e80430a49 0x16fa06dc00d0a52 0x12405380db0136 0x29406dc00d034a) (w 0x3ac07880a58246 0x23a06ec1a509da 0x594280843b031e 0xfcc0348159019a)))) (q (q (q (w 0x964124800d006e 0xc1c00381a50606 0xd4c1b840698556 0x56421c84190932) (w 0x3411680dd006e 0xcaa047c2ab060e 0x23c034416d80ba 0x1484195406981ba)) (q (w 0x3401b816d0676 0x153c19d8548811f 0x1a60d28069011e 0x10e420c844f00f5) (w 0xdc034807f02b2 0x1a605280dd001a 0x166c047c2c107d9 0x41c08c85890236))) (q (q (w 0x694024800700d2 0x3140b540498246 0x42c083809b0c46 0x10c2a04069805a) (w 0x2962a7833d0012 0x6340c7833d0789 0x10c195810b80ba 0x36c01b80a50012)) (q (w 0x69400680a700d2 0x3342b040a58246 0xf40b2810b02b2 0x294006803707e6) (w 0x124053806901b6 0x340d2812301ba 0x1a602284e08093 0xac419d833d05b2))))))) (q (q (q (q (q (q (w 0x3600681a50092 0xfaa024c31f0b55 0x51427740a58396 0x36e2ad84ee814f) (w 0x6d206ec3ef086d 0xdfc1d2410b81d6 0x5b6261849282b3 0x14220c9c3210405)) (q (w 0x11413b41958382 0xebc0728366834b 0xb9410141ab8756 0x64a106c2e103b3) (w 0xd4c29b4213863e 0x996258836e8457 0xf9c1f58121072d 0xb6614585ba8563))) (q (q (w 0x13a2174c04504f5 0x11a2177c4e7067e 0xc960fd80010c62 0x2fa149c2930405) (w 0xafc1f3432b8b52 0xac00c8008857f 0xd2e12082728687 0xc0a1adc32307d5)) (q (w 0x15e21b3c30704b2 0x15f41a243c58786 0x102e23f84d287ab 0x8be11782370649) (w 0xc0c18080330491 0xff40e181ec846f 0x10660ba83ce8493 0x106e20185c303d9)))) (q (q (q (w 0xa4a20ec37f06d5 0x15d41eb42918522 0x4f2149c35f05ba 0xac13b44238c26) (w 0xe341ba402b8066 0xd221c6c23d0067 0x134c1fa427f84fe 0x10de08d81048853)) (q (w 0x134a21cc30b07a9 0x10ee1fa84cb099a 0xdea221c46f03f5 0x136a222c39b0236) (w 0xfd40d384478446 0x112e233844a8893 0x6e13b801b04e5 0xd42227c47d068d))) (q (q (w 0xd52228c26104be 0x11ac0fd445386be 0x8fc190830088cf 0x7ee23681fa8643) (w 0x12021c1c1130705 0x111c1fa4469891e 0x11ae1008296888f 0xddc1ba8035048d)) (q (w 0x68e22381a288db 0x102e1fa840b05e9 0x36a223c0550011 0xffc1e840db83ce) (w 0x8ce200823287a3 0x34a237c1dd0b31 0xcec21c40d38802 0x10e61fe84ce8677))))) (q (q (q (q (w 0x2149c4010525 0x105400044138826 0x62068000882b 0x2fa206c42b017d) (w 0x10bc05f442b885a 0x2fe21880be885b 0xfd2217c4db07e9 0x131423843f589ae)) (q (w 0x626380008863 0x119a215c4c70855 0x12a421644678976 0x104e2418412885b) (w 0x10520fdc48303f5 0xae420c441588b2 0xcee1fd833a8833 0x183a22cc0210011))) (q (q (w 0x6ac1cc811f0182 0x11e60de81ec88e3 0xcae1b083630655 0x189a240c031020d) (w 0x116a241c00700b2 0xe440d5448f8aee 0x9cc017824a8927 0x47c1cc402f84f2)) (q (w 0x221ccc3ab0762 0x11fc2144495812e 0x1266016810688ff 0xc0a247c48f03e1) (w 0x95c180449d8536 0x8be150822e8953 0x11b2150c44506e9 0x7ec2524445870e)))) (q (q (q (w 0x45608a838103f7 0xbfc015801b0011 0x10ac220814a8037 0x52e12082a08057) (w 0xa860f88473074d 0xdd20bdc17b07d9 0xccc101438184b2 0x105c25343318662)) (q (w 0xb3415e82be8667 0x87c10d83aa857f 0xebc11283ac8857 0xe2411f8374844b) (w 0xe9c12a83828883 0xdaa1c1c35f0746 0x6ca127c255049e 0x78c0d942558396))) (q (q (w 0x7c2239c1b5074f 0x16c24144a588b6 0xdd407d839a8907 0x73c06340fb86f6) (w 0x107e20f84d8894f 0x1572257c38906e9 0xfb225ac2bd04ba 0x7b225bc38f0bda)) (q (w 0x8fc01944b9837e 0xe3c0e783ec8067 0x8be14e822e847f 0x12ee130825b0601) (w 0x80a24fc5a3093d 0xe4c1f444c384ba 0x131e0e481f8898b 0x132e16082b90b15)))))) (q (q (q (q (q (w 0xf261e481610775 0x6a257c23d095d 0x9042c5830500b2 0x13360ff83348037) (w 0x133e0a38149082d 0x32e1b180cb06ad 0xeaa1aac20506a9 0xa2403b436384b6)) (q (w 0xa261b1839880ef 0xdc2154c2a90605 0xe4416640f581ea 0x8041cb43638402) (w 0xf5c1d081f08723 0x168c2b5845b0692 0xd2626c84d50aee 0xfa21ccc09105ed))) (q (q (w 0x71c06343d7823e 0x15ac1e183d089a7 0x7041f143d18912 0x122608181b48383) (w 0x2fa26bc2530709 0x6d205fc1410286 0x4da26dc1b302e2 0x3fc0d9451782aa)) (q (w 0x146e0b883ea8a33 0xc020c9c2bd0325 0xc0a28ec30500b2 0x9e215ac2bd056a) (w 0x14862fd851f808a 0xdec1bb825b048d 0x158607080d48abb 0x6ba269c1c909a5)))) (q (q (q (w 0xeba2b9c1b300ae 0x15bc181411d823a 0x3040a785e68aeb 0x107620e8552829f) (w 0x160e0378095015d 0xfcc1f7818b0b59 0x5c60b881da8b17 0x7c20edc1bd0b15)) (q (w 0xadc261458b8b8e 0x422261c307060a 0x109c2cb80d50182 0x11ca2c6c5970062) (w 0x55405e459981fa 0x9dc01a85968b37 0x6d40e3816a8b53 0x33409541c78366))) (q (q (w 0xdec21b83748b57 0x9dc10d84c2886f 0x98419a44c384f6 0xee22d6c3eb07d2) (w 0x10fc09343b986a6 0x16f60b2817c8b77 0x13920abc157098d 0x4841cd45bf83da)) (q (w 0x171e2f084e28b87 0x76a011c20b0045 0xd4c1dd41db82ca 0xddc12d837a8417) (w 0x10f621e812c8b97 0x13822eac1c30a1d 0xa0413445e183ca 0xddc2e181b28bdb))))) (q (q (q (q (w 0x22421745c38b96 0xc3422782f68113 0x10d2227c3f307e2 0x6d207bc0f70826) (w 0xd0c09b44358136 0xec2b143438272 0x6cc2b983428ac7 0xab2301c0f90bf7)) (q (w 0x139215bc2fb056e 0x5dc0d742fb816e 0x38c06f81368c0b 0x23e04783ce8c1f) (w 0x6ca0a7c393029d 0xbea2ffc0f90bfe 0x5bc30242fb83ba 0x38c06f81348c0b))) (q (q (w 0x23e04783cc826b 0x1456185830d0a29 0x13f2309c2dd09e5 0x784271461785ba) (w 0x14a418685068c37 0x188e1c383ac8c43 0x6b2133c23504cd 0x7dc0cb816f02ee)) (q (w 0x2407e81350272 0x186c17d80710152 0x77427241358ac6 0x121411a839882ef) (w 0xb74290834509ce 0x3fc276813b0042 0x25c03f83f307e2 0x13a404584df061a)))) (q (q (q (w 0x137427581390136 0x240bb81f70176 0x4d4057809705f6 0xdc209ac61b0ac6) (w 0xc3411a8345093e 0x13a20cbc3f307e2 0xb741a981970c3a 0x3fc27681b100b6)) (q (w 0x137c27581b301d6 0x139405981f30176 0x11426e84e703ba 0x1c049806f015e) (w 0x4d630d82fb026a 0x65e0388041015d 0x24155861f0b05 0x3fc07e809b032e))) (q (q (w 0x7de1e180d283e7 0x6ca17dc1df09c9 0x5ac0d843998136 0x4d42f043f18c52) (w 0x143418c854c826b 0xf0c278449f8a2a 0x145613083968a1b 0xdea2aec0ff0ab9)) (q (w 0x774299458381fe 0x18960ee853a8c3f 0xcde0fe81ff066d 0xfaa24fc49f0bd5) (w 0x4ea28ac3e90a2a 0xcd200ec017003a 0xcc412e832d0ade 0x47c301425d8582))))))))) (q (q (q (q (q (q (q (q (w 0x80414a43358242 0x17ae14083468403 0x180e09d802d0211 0x38c06f80c10c1e) (w 0x38e0e581f881bf 0x5ee1c3817b0981 0x9761f4825d07d9 0xdb2307c23505ed)) (q (w 0x161c1fa462d81e2 0x7fc235458786a6 0x18be11a855688d7 0x4ea2d4c03f0b51) (w 0x111a070c0e501c2 0x18c60d881b301fa 0xada31ac2e50325 0xfe40ac42b780b2))) (q (q (w 0xbb61fb82ec82b3 0x16a22f5c4050bd5 0xfdc1e245a98006 0x1e61fe8078878b) (w 0x17aa2f6c33d0bd9 0x1c2cc45eb867a 0x18de0fe84448b33 0xe0a290c0450a41)) (q (w 0x67c263438387fe 0x131e0e18078833f 0xd5a31cc0e1018d 0x904261435786a6) (w 0x18f618684e88c77 0x41231fc27d0035 0x19061bb8375006a 0x157a011c0430045)))) (q (q (q (w 0xe6a2afc2990482 0xbe21cdc3770b96 0x8d41b84643846a 0xb2616482728c8b) (w 0x1312029c0530361 0x1562262c393011e 0x10b422b46478786 0x115e1af83d2885b)) (q (w 0x22267c4cf0885 0x23c1f4401d803a 0x106415b83ea8c93 0x19241c883ce8833) (w 0x192e0bc83918a2a 0x19361cd811f06ed 0xfde1fb843b05d9 0x6c20bfc16502fd))) (q (q (w 0xfbc2c5443b839a 0x3e42b9458b87e6 0x14fc11a85468c9f 0x194e0e581ae8ca3) (w 0x16f232ac401083d 0x42409c45bd83c2 0x10ba32bc0030032 0x7840d145bb8b76)) (q (w 0x29c2ad85388347 0x123e0c6848e8ab7 0xdb213fc2db04fd 0xd7430346598962) (w 0xa8e15183be8c0f 0x15ba141c283099d 0x642b044cf844a 0x196e1e084c08033))))) (q (q (q (q (w 0x75a226c1e10899 0x188c06f465d8232 0xc3420f40df81ce 0x984101465f83c2) (w 0x222114c3af0452 0xeba044c1e101e2 0xaf41144661870e 0xaf614783b08453)) (q (w 0xdec1de80310985 0x37e0a980de877b 0xe12331c2db0705 0x4ec27043338666) (w 0x199e07f84ec8ccb 0x712334c30b09d1 0x70c28541c5885a 0x19ae0e184de885b))) (q (q (w 0x19b626f831909e1 0x19be273828109dd 0x13e21fcc3f90aa1 0x172227cc18d031e) (w 0x6340f645c9819a 0x19a633484f08ce3 0x19ce28981c30ab1 0xc5618b83150885)) (q (w 0x137a221c6690689 0x94c08a4675837a 0x123a08ac3dd07c2 0x68a0a2c403028a) (w 0x421241a382ca 0xbdc11782f48003 0xeb4090860a845f 0x19de1868508884b)))) (q (q (q (w 0xd5a33cc0e50921 0x754262467b819a 0x19f60b380ec83ab 0x145222bc4570a59) (w 0x156233fc0c503a6 0x13ba340c40507f6 0xb7427d4683874a 0x15a62b483448d0b)) (q (w 0x110a31ec63d09bd 0xb74282444385d6 0x1a2616e84f68d0f 0x1a2e28583190a89) (w 0x1a362ac83190a25 0x110c2b4830b0d0d 0x1a1414085648887 0xd061a08345068e))) (q (q (w 0xf442a5457d8afa 0x90421b43d18a9a 0x75606281d4886f 0x15fa320c3870c81) (w 0x19a42b4468f8502 0x16d62bb85b48d23 0x16d21ebc3d70a29 0xae411b469386be)) (q (w 0xfac1f683cf072a 0x18863108526872b 0x1a562aa86470415 0x1a5e34383190c25) (w 0x156a34cc03d015d 0x7840d3455b8246 0x6860f081a0834f 0x14a133c33f04cd)))))) (q (q (q (q (q (w 0xcf413f405380aa 0x9fe06284c480ab 0x51219ec1e50b91 0x784224414583ca) (w 0x123e0ee848e8893 0x1520bfc1e102fd 0xcfc30740558802 0x123e201848e898b)) (q (w 0x802117c33f045d 0xdfc2a7420183fe 0x17261918350867f 0xfda307c31309bd) (w 0xe6a34dc553093e 0x180c09b469d8242 0x17ac23e84c48c07 0x17ba23ec087061a))) (q (q (w 0x4e41bc8277023e 0x47e0808245007e 0x14ca34fc19109b9 0x190c29846778cee) (w 0x80a321c5370a66 0x46413f44938926 0x6aa08cc64108aa 0xbc13981fd04b6)) (q (w 0x9ce1f284ce84b7 0x1f21f2c1750a35 0x10da10ec21d0442 0x64415044cf8006) (w 0xa861f983ef06be 0x146e006832d06a1 0x19060f6867509c5 0xe52350c50d07a5)))) (q (q (q (w 0xb341cb80c50242 0x341918237054a 0xfbc0c886a08243 0x254154419186be) (w 0xaa604c8432812b 0xe561f983ef0c81 0xa3c17082e50925 0x6ac1308470872f)) (q (w 0x146a130c25b0412 0xe5e006828f072e 0x842219c1c30835 0xaac04e421f843e) (w 0x83412f82be813b 0x124e254823688e3 0x3416684510241 0xafc16384ba8243))) (q (q (w 0x48215fc00d041a 0x72c2df41218522 0xf4c1e083eb036e 0x12cc25684650ad6) (w 0xfb2228c3f307de 0x12ce1bb84a98352 0x3211dc23b0419 0x16fe00682e105b2)) (q (w 0x162e0c680cd0b15 0x32106c23d0419 0xfbc31540498092 0x13c421984de847b) (w 0x139405a83f30a1a 0x106a219c00d0176 0x2d41f986470ce6 0x106e00680bb09ca))))) (q (q (q (q (w 0x106c06e856d0729 0x3405d84e5016a 0x3405d809b09f2 0x144c27a852c8c57) (w 0x3405d84e5016a 0x1a86066846e8c83 0x12ec15f81ab0c55 0x3417382d5046e)) (q (w 0x7620d5c2c70606 0xb1c17081ab0642 0x320d5c2ef001a 0x6ae0d582ef0c6a) (w 0xf4a0ecc0bb0019 0x11ba11bc3ef0786 0xd4400642bf82c2 0x6ae00682130356))) (q (q (w 0xbba109c5c90019 0x63412441ab8356 0xd7c11e424987e6 0x70c339851106fe) (w 0x13c41f9850d00f2 0x63405a830904c2 0x1e600680bb09ca 0x2ec272818d0865)) (q (w 0x1e41a882d5001a 0x37203cc1ab001a 0x36c0f8845f0ad6 0x163206ec3f307de) (w 0xb2c00485dd0126 0x11428f85a9041e 0xe5c0c684ef01ba 0x146c16a80bb09ca)))) (q (q (q (w 0x1e603c81ab001a 0x143427884c709bd 0x1c416940dd87e6 0xc2406e423d841e) (w 0x764272818d016a 0x98628d800d06a2 0x340d5820d0591 0x9d203cc07904c2)) (q (w 0xc0418282c50156 0x6ac006823b0326 0x129a03cc26100f2 0x4641b281b10876) (w 0x16ac27041938b3a 0x7c422d857107e6 0xab402d819301b6 0x2ac0c6833705a6))) (q (q (w 0x139405a8037015a 0xd4428f802f04f2 0xfbc172820903b2 0xbbc0ff81fd07e6) (w 0xf82017c079001a 0x64e2ac86730c8e 0x3720d5c1db0a59 0x13940c680b50426)) (q (w 0xb941a8830903b2 0xbe03c802f001a 0x116c23d84d10545 0x21c04181ed082a) (w 0x13d40de806300ca 0xfcc1f7816503b6 0x6f615382d280f3 0x34177828f09dd))))))) (q (q (q (q (q (q (w 0x63406e41db805e 0x13a430784f081bb 0x37600680b501ba 0x1e2104c5bf005d) (w 0x13b426f84e306a6 0xdc203cc00d016a 0x82c178815f0216 0xd4c2f984d10772)) (q (w 0xdf402281390952 0xe8c09f80db097a 0xd7c150845107a6 0x9f41f784ed09d2) (w 0xa1c14782b10782 0x1e4006802f05de 0xb6415781db031a 0x34017834d01ba))) (q (q (w 0x3405c84dd05de 0x37605d84e480f3 0x165a03cc00d00f2 0x1804124410b81fa) (w 0x155428986470772 0x124c14d82a50522 0xbc006834d016a 0xa9424941db80f2)) (q (w 0x76c2ac8291063e 0x37403c802f001a 0xd7c11b41db801a 0x137c124845f0ad6) (w 0x82e00680b5031a 0x8361cc81e30369 0x3406e820b03b5 0x76e0ec84e481bb)))) (q (q (q (w 0x48206ec0dd09e1 0xc8c24982a508e2 0x1e4017800d01ba 0x126024802e81bb) (w 0xaa4104823d0011 0xa1c1018095054a 0x124017800d0516 0xba024c07901ba)) (q (w 0xc9203cc00d069a 0xc6c18e82df00ca 0x144c0d5804b0106 0x2d432081930836) (w 0x7b422e85cd001a 0x6441f983ef037e 0x6fc0f6845f0ad6 0x12e0c683f307de))) (q (q (w 0xa94181807f0899 0x116c2c0804b0522 0xfcc1f781bf03da 0xbc0c6807905de) (w 0x76c27884e3001a 0x1fc24e84108097 0x13cc22d849b09a2 0x6340df80b503da)) (q (w 0x59400683f307de 0x12c28284f703b6 0x6d2025c07905de 0x19602481e30ace) (w 0x116c2b8812909c1 0x3fc01b80db03e2 0xb3c2e185d301d6 0xbc1f983ef0522))))) (q (q (q (q (w 0xa94024800d0136 0x3405d84e5031a 0xbbc03c809b0606 0xe94320404b8096) (w 0xdf40f884610bd2 0x9142cb837901b6 0x1fc04f80ab0062 0x12413e83f307de)) (q (w 0x139405a802f051e 0x162a018c00d0176 0x2bc27080db00c2 0xa3c024803d023e) (w 0x2ec272802f0096 0x12c0188009001a 0x3405d84e5031a 0xdd406285ee8063))) (q (q (w 0xb4c161826b079a 0x27c054805100b2 0x2d41a6828f0092 0x166006802f069e) (w 0x1c4041c043015d 0xb4c13780ae812b 0xc406ec06f054e 0xbc1a7804b012a)) (q (w 0xb8c02c4031801a 0x80c024804b0062 0x34025828b050e 0xa1c024814b005e) (w 0xbc006804b051e 0x16603781bc8063 0x47e07f864d097d 0x9b408f80cd09c1)))) (q (q (q (w 0x124018828701f6 0x34017804b051e 0x30401380088243 0x170c1cd80930152) (w 0x15c4090812701d6 0x138406d81f108b6 0x6341368245023e 0xa1c1f983ef01f6)) (q (w 0x3405d84e5051e 0xc4024804b005e 0xc0a018c00d0172 0x3419180a9059e) (w 0x53c0eb404b8062 0x5ec1c38119011e 0x23e02480310982 0xdec075807b09c5))) (q (q (w 0xe5422d82ff0b02 0x2ec272804900fe 0x1a0a07dc00d016a 0x36c0f884610bd2) (w 0x3ec15580af0ac6 0xb3410d837d05a6 0xfbc047846b052e 0xbc238827d07e6)) (q (w 0x13940c68033016a 0x124191804b0176 0xce177800d0062 0xaac16683730419) (w 0x26c1828303054a 0xbbc19180490066 0x32019c031001a 0x1ec22b404b816a)))))) (q (q (q (q (q (w 0x116c22f85810ad6 0xcc14783ef072a 0x3ac00680b5005e 0x9ac161837b0782) (w 0x27c153805900a2 0x2d416c807f05c6 0x11c40ec84e5031a 0x1e40198049005e)) (q (w 0x1972028c00d0062 0xf9c1f683770796 0x2203dc0490062 0xb64135824500b2) (w 0xbc02484710066 0x23e03c800d0062 0x27e01980ad0b71 0x2bc2ee803d0209))) (q (q (w 0xe3c047837b013e 0xb64028809500f6 0x1e401780b503b2 0x3401980310092) (w 0x124259803080a3 0x108c06d868280f7 0x7b423085e9018e 0xae41f581b7039a)) (q (w 0xfbc1bd826b05a6 0xb64147827d07e6 0x11c40ec84e5031a 0xbc05480ab047e) (w 0xcc018807b06fa 0x169a047c049001a 0x24c03d808f06e6 0xcc02482e30156)))) (q (q (q (w 0x194135805880f7 0x12401781b306f6 0x2202cc033012a 0x25402c810301ba) (w 0x11c416c805100f6 0x12403c8033005e 0x133a028c00d0062 0x24010815d0276)) (q (w 0x2ac0eb83290186 0xb6426581d906b6 0xc1425b82a90136 0x904191804b0a3a) (w 0xc4019828f00a2 0x36006802f0092 0x13142a6402f8aee 0x12e2018c5570a8a))) (q (q (w 0x3423f403383c2 0x34066843c8093 0x14619f85508097 0x342a3861707a9) (w 0x1961c3822480b3 0x14e203cc1fd0999 0x340f7407b8b2a 0x27e2168544811f)) (q (w 0x65a028c0510aa5 0x6dc2fd40ad8116 0x154a06dc1ed027e 0x135206ec68107f2) (w 0x100c27240fb801a 0x36e06d81f0820b 0x67a090c00d0af9 0x49e0e5851507ae))))) (q (q (q (q (w 0xd120c8c00d0815 0x3417b4193801a 0x6ae00682f4833f 0xd1a0dec00d05e5) (w 0x3417c41cd801a 0x766006826883af 0xf520edc00d0871 0x341e241ef801a)) (q (w 0x826006829283fb 0x10ba105c00d0af1 0x34214420d801a 0x86e00684d88427) (w 0x1122112c00d07e9 0x342bf4237801a 0x8f600685868477 0xfda11fc00d083d))) (q (q (w 0x342474245801a 0x98600686548493 0x197a044c00d0111 0x342dd4269801a) (w 0x9be006833c84d7 0x110a143c00d0ad1 0x341a0428b801a 0x51600681448523)) (q (w 0x1a4a0d1c00d0345 0x3434d4293801a 0xa860068690852f 0x190a151c00d0b69) (w 0x3434742a5801a 0x360068348854f 0x6609b80190271 0x122208ec3930239)))) (q (q (q (w 0x3ac0d64137812e 0xaa60788236835b 0x3f42ff8423018d 0x54e0a984e081fb) (w 0x17d2157c259048d 0x4f427042c38c0a 0xb1e23484c4858b 0xcb2164c32f06c5)) (q (w 0x1292165c3230c6e 0x11e428742cd805e 0xb3e08285350a52 0xb660f6802f08b5) (w 0x11b212ec38704b9 0x151216fc37504ae 0xdf41e083db07d2 0x90418342e1836e))) (q (q (w 0x996132822485cb 0x3e40e4814d0bf5 0x7262588224829b 0xe42173c30d033d) (w 0x3e607c851502ea 0x6ba132c23504c9 0x8fa177c1b10902 0xb9a178c3fb0632)) (q (w 0x7241b842e7810e 0xbce0c685228393 0x4de09b8103074d 0xbd606083930bcd) (w 0x137211bc165046d 0x132c26042f7831e 0xa3614680770ade 0x167217cc2410779)))))))) (q (q (q (q (q (q (q (w 0x822072c66101ca 0x17b42a242098502 0x12d411442ff8aa6 0xc0633784ea8453) (w 0xbee08282fb0435 0x13c2181c5d50a69 0x3fc1bb43058cd6 0x182400f810a860f)) (q (w 0x14f200fc045003e 0x7c05785d90126 0x7e30d82e9008a 0x2a605480710c61) (w 0x2a200ec5e50039 0x1394037801d03ea 0xf94326401d83ba 0x55407f81af02a2))) (q (q (w 0x5540fa829900f2 0x17f412b80ff0ba2 0x24c004820f0a3e 0x7405785d90136) (w 0x77427280b30176 0x139c00f861b008a 0xea40ae401d8bc2 0x9ec12b8278803f)) (q (w 0x14e02980ae80f3 0xca054c32706c5 0x7942c8403387fa 0x7760f0847882bb) (w 0x3f20f0c335060d 0x77c33840fd812e 0x4de003813683bf 0x3e2006c4070019)))) (q (q (q (w 0xffc14940f981fe 0x12e0f2804a84af 0x3f2149c405054d 0x21c28740fd8076) (w 0x75c1db86448533 0xa9e33681ee83af 0xeaa174c64d0271 0xe2416f83af0cf2)) (q (w 0x63c10542df8b96 0xc76317854c8637 0x14fc2a7805104c9 0xbfa06ec0dd0a8e) (w 0x9962a28559063a 0xca17fc2df0889 0x63c1044033831a 0x9d410283588413))) (q (q (w 0x57406680370742 0x116213ac27d0096 0xb1218fc58f0126 0x17f2162c0c9019a) (w 0x108429b43218006 0x41416685328647 0x12602484c4864b 0x14ca193c23503b1)) (q (w 0xdaa194c4fd0316 0x14dc11a82250962 0x7ba196c1050a66 0x49407b432f8c7a) (w 0x3c0428081021a 0x99c262836f02b2 0x11dc04885f30bd2 0xdfc2f584850916))))) (q (q (q (q (w 0xc6413184ef0602 0x7ba07bc23509d6 0x13ac18c83fb05ba 0x11dc193410d89ba) (w 0x17ac23e848501ee 0xc6413184ef0602 0x2dc08640f789d6 0x3c0008038821b)) (q (w 0x121423b81d904ce 0x113c0e680850102 0xecc1ee4001846a 0x17cc2e681bd06d6) (w 0x8d424284870122 0x9f41d7837d0516 0x17840aa80b70002 0xfec1ec810d03ca))) (q (q (w 0x2ec07b84eb0632 0x934129836a8003 0x20622082de8073 0xc82042c3530a55) (w 0x11409e85970042 0x436078815c81ef 0x56a098c13109c1 0x1112072c66101ca)) (q (w 0x19ea0acc3870702 0xd741aa415b86be 0x153c2f1841c82bb 0x5c20741bd8aa2) (w 0xc01f810a802f 0x42e234819e807f 0xe6a0f2c69d06ed 0x55417441e183c2)))) (q (q (q (w 0x1572126c0ff097e 0xbac30d824d0076 0x5dc00e826307b2 0x4276424d8bc2) (w 0x137c0bb824d003a 0x14fa000c1770166 0x8fa024c54f0092 0x78211fc3fb0616)) (q (w 0xbe421b41e181fe 0x39408e827e849b 0x4762cd813a81cb 0x1302129c28105e1) (w 0x19412e426784e6 0x9ec01a85fc84e7 0x9ce13986608517 0xa7c1df42df836e))) (q (q (w 0x128c204846702c6 0xe7c1c283330942 0xa4007811301b2 0xd5c096826b042e) (w 0x8942c2820d087e 0x724128821300ce 0x427e400f86a6 0x109c27040298a0a)) (q (w 0x3660c3832a80cf 0x14520b1c13f0579 0xc7c13c41878c96 0xabc05585ad0be2) (w 0xb8c05d858305fa 0x2940e585190146 0x2ae31e81928147 0x13aa03ac05700e9)))))) (q (q (q (q (q (w 0x5401241c98802 0x56169807d043a 0x9608280bb0391 0xbba082c1cb05dd) (w 0x16c21a41c983aa 0x17140f742178c3a 0x87601282dd0636 0x137416e81fd09e2)) (q (w 0x48c2f084eb05ee 0x9460fa80b70176 0x64a0f8c02503e1 0x941e94193804a) (w 0xaf601283a4853f 0xf7a171c02507c5 0x940e642e9804a 0x7b601281ec839b))) (q (q (w 0xba0f7c02503dd 0x94105402f804a 0x836012820c8417 0x84a07dc02501f5) (w 0x9410d4213804a 0x89601282248437 0x8f211dc0250475 0x94044423d804a)) (q (w 0x23e012808e8113 0x9aa134c02504d1 0x94137426b804a 0x456012811484df) (w 0xa42143c025050d 0x9422b4291804a 0x68e01281a285d7 0xa8a150c0250541)))) (q (q (q (w 0x940e042a3804a 0x12e012804a8383 0x36a02cc02500b1 0x940c840db804a) (w 0xb3601282cc8323 0x77211bc025046d 0x940ef41dd804a 0xa9e01282a683bf)) (q (w 0x482178c025065d 0x9413a4121804a 0xb6601282d884eb 0xc8a154c0250551) (w 0x9402442f7804a 0x3e012800e8093 0x1392012c0250155 0x1ec29640ab831a))) (q (q (w 0x187c000862480f7 0x164130804885f3 0x151c00085528637 0x13f4104854a863f) (w 0xa4424280910356 0x27c14086728357 0xbe406e82d904c2 0x83c290409f893e)) (q (w 0xd4c32240dd8006 0xa4629985310413 0x116c25882f70492 0x4fc06e802f044a) (w 0x4f409d858f01d6 0x65c04d81770082 0x75e11a81d685ef 0xd5c188830f0655))))) (q (q (q (q (w 0x44427481d70a16 0x8c4195829e83af 0x6440cf829d076a 0xbc25e81d709d2) (w 0x12c42c2821b08d2 0x13b4088c111044a 0x36c16682d901d6 0xbc22d80c900fe)) (q (w 0xcb4087832a8323 0xa4414e84c5049e 0xa94298835306ae 0x5840c885330a6e) (w 0x2b405c84f902fa 0x11a417b80c900fe 0x89425885850436 0x3740bb80fb0b4a))) (q (q (w 0x1312087c1970136 0x14d429881918cee 0xab20ebc0db064a 0xb54169807d0576) (w 0x61427c85cf05e2 0x4e409f81d680fb 0xb3408882d88273 0x1fc09c80eb0522)) (q (w 0x86c234802f08b6 0x5f40b082250962 0x4c06e810f00fa 0x1c405680410042) (w 0x26c07d85a5000a 0xbdc0648177032e 0xc3402a822e8027 0x153c2a485110a82)))) (q (q (q (w 0x2c06e810f0026 0xbc242807f015a 0x26c0bb821b08d2 0x17e400f400b832e) (w 0x12fc2ae83070a3e 0xbdc01080d10016 0x1040cb809b0006 0xadc11482d28017)) (q (w 0x31c0718179014a 0x3440cb81550c22 0x2c0388021029a 0x61c24f831a8027) (w 0x26c03f81f9026a 0x2b405b83430352 0x4c1808005029a 0x2ec0cb809b01ba))) (q (q (w 0x41e8401f8016 0xb4c04882d50062 0x6ac150829b090a 0x127c18d801d063e) (w 0x4bc0d78075024e 0x4c180801f03ea 0x26c06e807f0042 0x2c05d80b7032e)) (q (w 0xf42009c0ad00e2 0x24401880010c2e 0xc6c18f82a1090a 0x13aa00fc301093e) (w 0x8ca010c30101a6 0x164c15e84ad0ad6 0xc241f6837d09d6 0x49c26e83c10042))))))) (q (q (q (q (q (q (w 0x6a409f8301003e 0x4c09e813b023a 0x26c03f80ad01ba 0x2c05b80bb032e) (w 0x1d405140138082 0x7d40aa81af023e 0x2c00980ff097e 0xce2005c1970082)) (q (w 0x15741d8809d0402 0x174405d80090ac2 0x7840aa851701fa 0x175c12a84db0b96) (w 0x4e00580ff0166 0x121c2e682e309e1 0xc7c14b401f8542 0x9f418e81d88043))) (q (q (w 0x17341d7801d05da 0x121c1be8477005e 0x84150801f090a 0x6401b81f3093e) (w 0x6dc269842501c2 0x2dc05d80b302aa 0x30430640198026 0x7e0228294803b)) (q (w 0x177c00e86290339 0x55400980b70032 0x8041e785ac8033 0x2ec07385dd0762) (w 0xfc40f980c700de 0x72c07182f50c52 0x55400c80b304aa 0x72c07c848c8033)))) (q (q (q (w 0x6f200ec01904aa 0x12c4090854f0ca2 0xfc3044041844a 0x85a01fc00b0bba) (w 0x4c0f981c70b32 0xdc0fb826480eb 0x2bc2cc861880fb 0xa84242847700fa)) (q (w 0x127c020831f0052 0x4c01f830100ea 0x2dc059801d0032 0xb1c10d40138176) (w 0x1252000c0010626 0x4c00cc0930016 0x7600580088027 0x4c0bb818d05b1))) (q (q (w 0x6dc00984e50053 0xfe333801d0ae6 0xb62020c3c3053d 0xb841b640758316) (w 0x82c27483530c8a 0x27a03ec2250962 0x3a40cd80b10172 0x8840f580c70722)) (q (w 0xb54169821103fe 0x3ac099816900fa 0x36c09f81b10c9e 0xa40c68249036e) (w 0x2bc005861d09ca 0x1bc2ee802f08b6 0xfc1b48019003a 0xa201fc01302ee))))) (q (q (q (q (w 0x16c27281b1036e 0x74009803f0053 0x4c014403f8032 0xb5415140298032) (w 0x139410f82d3031a 0x177400981770016 0xfc014835d0032 0x642cc801d00de)) (q (w 0xec08085968017 0xd4c32c40138006 0x8f42954019844a 0xa61af8356803b) (w 0xa0a01dc67b0a55 0x18840f7403f850a 0x19ec29b405b8a52 0x14a4149852480fb))) (q (q (w 0x594154409f8a5a 0x6dc1be82e88147 0x148c17982d8814b 0x2243508536815b) (w 0x83422580ad02ca 0x5dc0a7811909c2 0x9fc0e781b703aa 0x30614c8546815b)) (q (w 0x63414f856d03d9 0x3460aa8272818f 0x7e2069c18d03d9 0x65429d40db82de) (w 0xfc13040dd8b8e 0x3742e38522807f 0x13ac33481cc81bb 0x38e12184c281c3)))) (q (q (q (w 0x12a073c0cd04d5 0x12bc04040e981d6 0x34c09f82de8103 0x31a07cc18d03e2) (w 0xd740db83310cb6 0xe1c1d6827300ca 0x3f6120857a818f 0x7ba07fc3e502d5)) (q (w 0x180c270410185ba 0x714186803e821f 0x186a01fc1470292 0x5ea088c5e10016) (w 0x2c270411d82b2 0x40e08184548017 0x83208fc1110435 0x44411d41218222))) (q (q (w 0x47608e82fe824f 0x155203ac11100e9 0x6b4096412f86a6 0x83416c843f036e) (w 0x44409541338222 0x4a608881288257 0x7c2096c1110259 0x4440c041358222)) (q (w 0x4ee088817c8273 0x76a09ec1110305 0x4440f7414d8222 0x56608881fc829f) (w 0xba0b4c1110675 0x44407d402f8222 0x5be088821281f7 0x8f20bbc1110449)))))) (q (q (q (w 0x44413041798222 0x606088824482fb 0x95a047c111011d 0x44414941838222) (w 0x36088800c830f 0xb3202cc11100b1 0x44416741958222 0x66e08882a6832f)) (q (w 0xb620cec11105e1 0x44402441ab8222 0x6b608882528093 0x872007c111001d) (w 0x44407341af8222 0x34e08880d281cf 0x27a02dc11100b5 0x44411f409f8222))) (q (q (w 0x660888018837b 0x3e200ec1110039 0x44406340f98222 0x4060888100818f) (w 0x4e201fc111007d 0x44606681210896 0x7220e7c6570c05 0x119406941c98396)) (q (w 0xcc29541d58242 0x38a019c5570a6e 0x5da04cc099007a 0x3d2071c3570b0a) (w 0x2c428140f58472 0x6e4206840900c6 0x18e0f3852d00f6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4612167953620597448730),(5,1531950),(6,508960090112925752),(7,37480722280185769044033574),(9,15772016779),(10,65289742720455634127601812),(11,114363102060679),(12,7248633898),(13,1058466873409667279),(14,1053944572084174886),(15,8265082709507608797327),(16,9298167939323382202428),(17,132505044328583),(18,1585386926071619672),(19,517521504752677637928898379911),(20,196820165550118),(21,4132304886632685076520),(23,413),(24,856730678146176996341057290266),(25,11807051242935957274730),(28,1630361895557537869),(29,13208922701350404833327),(31,20605326087139282451872693515876466737),(32,206716575481912),(36,70730425516595134570651674),(37,3154460686),(40,9298240005718076661856),(41,846779544618819726),(42,193520556695625),(44,1008926173499719770),(45,8265123232005696979002),(46,15033172025),(47,3416427),(49,39880612679051971493007942666588078086),(50,1139543212648112304),(51,8633913987295756763182),(52,13892706350),(57,120410080493710),(58,4362567705),(59,132505379938511),(60,113813212414094),(62,13208922704648939765807),(64,132506923409588),(65,113809789468807),(66,128655343509562),(68,481918149437308975),(71,4362567728),(72,3383643),(74,13892796551),(76,14698537099),(78,120960977428627),(79,8855446074959296397370),(81,58827831894042),(82,1711498163213279348),(83,131945757810735),(84,139104395944141),(85,1572921),(86,16980517037),(95,1819489987075645487),(96,8265123215508995792923),(99,9335137998011658117185),(101,24025776169),(104,9335137998012799221935),(105,21475369020),(108,472924145463009324),(109,869298094323687600),(110,1135012671697158205),(111,9335137971074227364009),(112,1585405622333685840),(113,7181500454),(114,9335137998013805887662),(115,3221610538),(116,11476000782),(118,32340684347767820887670790),(122,13355924648407215857675),(123,1053962173465092266),(124,1441290985154633793),(125,420),(126,1139539913039536270),(127,139102986330258),(128,6510313497),(129,1139543212647997579),(130,76473192036149335736828076),(133,1932094823784333338),(134,1360145915297792047),(135,8633913992795328397358),(136,3758481430),(138,7707625169460437423097580949741640),(139,10335928343),(140,1139543212647989422),(142,1139543212648251598),(143,428),(144,432),(147,6510280784),(148,1360113478899417102),(149,1360113478899384334),(150,1360112928808026126),(151,131957099724899),(152,97318255845422),(153,463043377573595013278347870222),(154,175926222979120),(155,129205166882955),(156,170428060712982),(157,170428060811302),(158,170427658059798),(162,7583834159),(165,9298240006267497734348),(166,68723839205405),(167,6510313560),(168,106114953126063),(169,132503030800430),(171,1085473625619234989),(172,8389328952),(173,196820165550127),(174,196828219367522),(177,1085495068646301745),(180,68725987041368),(182,3449191),(183,416),(184,9298023808193931870364),(187,424),(188,7181221926),(189,1139543212648267957),(190,6510313552),(191,170428262187030),(192,8389361724),(193,7584022584),(195,62128917250127),(200,57493532858407334707833202927762669594),(201,193520556802136),(202,4362534960),(203,96722330575308749361905720),(204,196819158614063),(205,138548934877272),(206,119857237205080),(207,1558296054712582170),(208,1414163272303001642),(209,4027015194),(210,114363102478511),(211,1414162721943142426),(213,4362567736),(214,563012082338488349),(215,139100838174745),(222,68725987041360),(224,14020088505352482938909),(226,37478951172067865624117276),(227,869297543829471378),(228,76473450475217251531636910),(230,193520556802128),(231,8633913992795529773191),(234,532540),(238,1441187618846343197),(239,175926223011887),(241,12685041810),(242,1135039063264829610),(253,200666509836360),(260,1630361895087759402),(273,3547451),(275,8634058125023820988551),(277,128655746162752),(283,3959767066),(292,532528),(294,1058466322848366766),(296,12953460783),(298,1139516821147566234),(301,8892384605701536342214),(302,9335137998013873062076),(307,76473561187229983072297136),(308,436899197003194397),(311,3221610510),(313,1139543212648005808),(314,886456349665575017098789642282),(319,139104395690157),(323,193524247830620),(324,9298244509318241714379),(325,8634058125027579355278),(326,9335137998014544224463),(328,109415830383387161211174954),(343,995415378242396298),(344,9335151511563212128460),(346,120411087610010),(351,170428664815654),(353,103366643884202),(354,11409670183),(356,139104395993293),(357,9335137998014946975950),(369,1711436585126035516),(370,1058466323049865370),(371,12765583798203610259485),(373,13873032509602518220856),(375,8633923006042299809964),(377,105565598990393),(381,28724166703),(384,131956429406289),(385,8265006121920630620221),(386,138548934615101),(394,1837521980522823709),(404,981890282084319289),(421,1058466322915647686),(435,120410617782426),(449,911161349783889529181959749704),(454,139103993192653),(456,9335133493863080427692),(484,203418040549429),(518,213308745809960),(521,222652312666118),(523,224853617901608),(524,1139526716819398811),(533,132506990485703),(536,3187015),(543,3547439),(547,98416425255046),(549,3547447),(553,196820165476422),(554,139104396075178),(562,3547457),(564,3514715),(567,170428664791078),(569,102815746965650),(570,120410080764051),(574,34156102444244244965580829),(577,1053958323832209555),(582,1139516821147631770),(584,98967926169768),(587,96216797241383),(588,1053937981860438159),(591,1135030266030686301),(605,130306826453197),(610,12765628834750780792858),(619,13429788193594314203180),(621,102816485294234),(636,12886147129),(685,131954280636463),(687,594282251514012639668725186702),(688,15637733510),(690,1080987066072694873),(695,139103053766856),(697,103366643761299),(698,1139531116342476954),(704,3383611),(706,3481959),(708,139104596893867),(719,139104396075210),(720,113813010628743),(721,3514721),(722,3449143),(727,3481903),(728,8264798949191549976654),(729,113809252540550),(731,1008884938055467054),(732,113813010702478),(734,170428262187046),(736,3383607),(737,9298240006265349947546),(744,113811266068650),(747,12550627462),(749,139104060407989),(750,113811198787734),(751,1085473625686343855),(753,128657893646432),(757,1585329197751697487),(762,103366643843242),(763,3449203),(769,8633913992795529773222),(771,132502963200105),(773,9298244509318241452204),(777,702645111263797276),(778,114363101986951),(779,981868288160776281),(780,1237130),(784,8265123232005697019962),(785,1139543212648366256),(787,8633918497494601515146),(790,13355929156955920621615),(793,1918659564040838266886),(796,1049437680969285774),(797,1058466322848104590),(799,1058466873409658961),(804,139104060145844),(809,1139516821147631786),(816,1139543212648169648),(817,7464233777429623041077961185460304),(818,96768164479022),(820,138553095626845),(826,85766269542459),(829,196819762872367),(830,32340684365784418621915142),(831,9335151511563211907253),(834,927825092632322126),(835,1134990677303369817),(836,837753100084912186),(837,9298086840441269624910),(838,9298239962829606887517),(842,13651725653608265285682),(843,9297861658260877844569),(844,113809789468811),(847,10201079865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521575,get4 s2521575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x69a007c00f0031 0x14ba03dc46f092e 0x5ee184830b02f6 0x6e40dd80d70055) (w 0xae069824908de 0x35e297818f02b1 0x156a0d3c0610271 0x4e20ebc13f075e)) (q (w 0x57c09d41d98316 0xae0b2802a83b7 0x56617981590a5d 0x36179800d0a51) (w 0x80c13382b90ae9 0x2a6054827300ca 0x141c06e83190301 0x2ac0ca41e18a5e))) (q (q (w 0xa342b7801a8157 0x12602485468037 0xbac16b83c7007d 0xbcc006824901a6) (w 0x17042c0807a801b 0x12ac16b8662807f 0x15416b838280f7 0x15614081870bd6)) (q (w 0x116c296800d0a4d 0x452006c02f097a 0x6f40b482d705b6 0x45601784c90616) (w 0x44e077811306d9 0x86426b82d703f5 0xe60be814f0072 0xbc0c3807b02f9)))) (q (q (q (w 0x6240a4813480f7 0xac425d83e6826b 0xeec1df83c10536 0x53e0c781388293) (w 0xd2a08ac3c30229 0xa3400d83870856 0x27e344809e8037 0x16a073c13f01cd)) (q (w 0x11407e405b8d12 0x157c0d240fd849a 0x1a2406b4045808a 0x97c0d240d789ee) (w 0x90412683750296 0x90402240fd81fa 0x8b4075837a808b 0x185c04382e7046e))) (q (q (w 0x16c08f84690c26 0x2dc08f85a3004a 0xb120a5c0fd0166 0x1742de80cd0b6e) (w 0x3ac090844b0a52 0x3041318529046e 0x52c29480b301fa 0x3f618c81c08183)) (q (w 0x1742084c5890211 0xe7c086414b82a2 0x52c270862d0cf6 0xeec1e0867f0212) (w 0x5b4090843f06a6 0x5bc02f80fb0bee 0x13b427781650132 0x1382084c0c109c6))))) (q (q (q (q (w 0x9f4051822d034a 0x184c134808705ce 0x47c234805b0c2e 0x47c2d18109004a) (w 0x2cc05b80c109da 0x13c41bf80fc804b 0x137c06b81650d2a 0x3ec2fb802f0992)) (q (w 0x2dc06084ed004a 0x1592012c4eb0166 0xf641b4868500aa 0xbc255811f0b46) (w 0x9405b8301024e 0x137c0d6868680ab 0x5f402dc68b0d1a 0x2cc05b80550336))) (q (q (w 0x15627580250602 0x11f430b83530291 0x184c342856502ca 0x13b405980b7013e) (w 0xc2409380fb0bee 0x94180805502fa 0x2dc0be812700b6 0x13ac01283010166)) (q (w 0x18e4040801e804b 0x74c33080650c46 0x2b408c80d102aa 0x18fc24f401f804a) (w 0x168c0c981270612 0x1a5c1434055823e 0x47c2d1805b8336 0x7c05980b700cb)))) (q (q (q (w 0x6409f8606803f 0x206078810d0cf6 0x3bc071831701b1 0x49c0d086130566) (w 0xec42ef827d036e 0x3542b085bd01be 0x55430181cf0192 0x112c05680b309da)) (q (w 0x168c14381210446 0x942718165023e 0x1382043c01f016e 0x10fc27680870102) (w 0x138c07d816d0242 0x2cc032801f004a 0x11a00fc4eb016e 0x48c08340258246))) (q (q (w 0x9e0918026808f 0x1382032c1230905 0x48c24c40818bba 0x27e0918118810f) (w 0x189a051c1230499 0x48c17740c18246 0x35609180e481a3 0x72206bc0f709c1)) (q (w 0x48c08240d98246 0x4e00984e081bf 0x1382022c04509c1 0x2ec00f403f807e) (w 0xe340518044803f 0x28e00f84e4808b 0x3600f800d0a51 0x32406680690cc9)))))) (q (q (q (q (q (w 0x924225813f08de 0x28c00681650242 0x139a006c04507b2 0xc0427784eb00f6) (w 0x3600683d906d2 0x1a24248817b0325 0x168c06380b102a6 0x6c29380f908c6)) (q (w 0x1ee03f8080808b 0x188405e819f00da 0x7c2948527008a 0x3e422d80910036) (w 0x167c11684550146 0x1ea00dc00d013e 0x5940bf803f00c2 0x3e422d85c10036))) (q (q (w 0x27c0518069031a 0x4c4057401b801a 0x186411b807f0152 0x3ac00d811d09c6) (w 0x3404f84550026 0x4e0db808e801b 0x13c427181bf0355 0x36051818d001a)) (q (w 0x112c017845b0055 0x2d426f401b8242 0x13940c6802b83ba 0x116c271800d003e) (w 0x37403a400d805e 0x7c05c80b50a0a 0x11614780d4807f 0x1fc04686750345)))) (q (q (q (w 0x32409e80610102 0x7c272809900ce 0x59400681210896 0xb44040406780d2) (w 0x3ac145823700fe 0x34034806701ae 0x51c0dc863280cf 0x6540d580cf009e)) (q (w 0x48422585bd02fe 0x13e017845b026a 0x13b2033c06709c5 0x3d41034069801a) (w 0x60c02780cf042a 0x10c40c6802908a6 0x5bc02f816d081a 0xefc017845b026a))) (q (q (w 0x59407d85f706a6 0x1a40ea81bb0372 0xa600f84e309ca 0x3d40bf80cf00c5) (w 0x32c0c680d308de 0x9242a1812f0226 0x7c27280290aaa 0x484225802f08b6)) (q (w 0x5bc02f80fb02da 0x19c2718165001a 0xec1af852c8053 0xa400680fb02da) (w 0x4341cf862c809f 0x14e429b822b00fa 0x18c0a2855480c7 0x5bc02f8029009e))))) (q (q (q (q (w 0x48421f80fb02da 0x16f2033c01f001a 0x224066810d03d2 0x18c033806982ca) (w 0x112c21f801f009e 0x17c07d816d0242 0xa6014800d02de 0x924064813f021d)) (q (w 0x28c056800d08de 0x138c0b281210896 0x33415f404f8052 0x3342de4063838a) (w 0x6340d583d900c6 0x50c0a081210896 0x284051804f0492 0x3b401c801880c7))) (q (q (w 0x105c1b08011062a 0xec00e804d02c2 0x11bc29580850a0e 0x3406685bd0272) (w 0x112c0c68029073a 0x17c07d816d0242 0x9240a1814102de 0x6341ec8063032e)) (q (w 0x13c017845b003e 0xac271401d8146 0x63400e802f08b6 0x2c40f0401d8146) (w 0x7c0ac85290d12 0x6c272402b803a 0x7c014839d0056 0x138c03484e48037)))) (q (q (q (w 0x116c00f80330036 0x484225843f005e 0xfa006c00d003a 0x138c00e81d5037e) (w 0x9da006c0a3001a 0x14400c401b8512 0x3200ec54f0033 0x25c006401f8136)) (q (w 0xae045800c8053 0x32019c0930019 0x6c400640398366 0xfe0e8800c8077) (w 0x32026c1b50019 0x6a4006404f8396 0x18e2eb800c80a3 0x32032c0650019))) (q (q (w 0x170c00640678ae6 0x1d60e3800c80d3 0x3203dc2550019 0x55c006407d8ca6) (w 0x216060800c8103 0x32044c2c30019 0x344006408b8bea 0x23e09b800c811b)) (q (w 0x32048c09d0019 0x11cc006405380a6 0x25e246800c8127 0x3204dc0d90019) (w 0x37c006409d89b6 0x2e005800c813f 0x32050c4750019 0x4cc00640a38206))))))) (q (q (q (q (q (q (w 0x6c0ae8278801b 0xa4429b401b86a6 0x78c06d816a8153 0x1424000853a8163) (w 0x629b85310a66 0x862a983030041 0x4ea060c0cd0259 0x46c1c840c7819a)) (q (w 0x56c29b40c98c92 0x3e0078178819f 0x2961bb80a50071 0x31404f81750cfd) (w 0x5dc2d78128813f 0x34e0f2808a81a3 0x9e4068c03701a1 0x4fc10180770856))) (q (q (w 0xbf412c82af0582 0x1441f683e904e6 0xe1c051859f01d6 0x1f203bc00b08aa) (w 0x4b409f80eb0162 0x3ac03340a38256 0x13c066804b0146 0x32c33e83ba80cf)) (q (w 0x17dc1e4804b0786 0x28e0bb858501f6 0x182c09c81850101 0x9bc051813f0022) (w 0x3340bc80fb0b4a 0x5dc2c2867b06ba 0x15c12880b08103 0x49412440578136)))) (q (q (q (w 0x104a051c0cd001e 0x11bc09c81670022 0x28c09580bf031a 0x484225843f057e) (w 0x3340bc800f01e6 0x9422380ae801f 0x3ac06840118016 0x11a051c03900a6)) (q (w 0x214049816b018a 0x2403780ae817f 0x316047800b004a 0x4600580110109) (w 0x442047c08f0011 0x156c05540cb89f2 0x34600580ab89ca 0x35e06681d909f5))) (q (q (w 0xca40c582090a01 0x112c06b80cd0272 0x35e0b7805f0242 0x534171837d03ad) (w 0x5f413e84df0386 0x36601784c9093e 0x1c0378025015d 0xd40168072804b)) (q (w 0x35a039c0930012 0x2a4057806100da 0x24c00480eb005a 0x5bc02f808f0016) (w 0x17e005802500e6 0x12a039c0370181 0x2c03880af006e 0x2a6002809301d6))))) (q (q (q (q (w 0x604278405f80be 0x36e15582e481af 0x2bc2cf826d01a9 0x17c047800b00de) (w 0x45429d40d581a2 0x57c06340dd8a66 0x6dc051803b03d2 0x484225846503be)) (q (w 0x31e06e85348077 0x13a2009c0130145 0x35427584f1022a 0x3441ce808f01b6) (w 0x97206ac36900be 0x47c2d180e1007e 0x1ac00b827d017a 0x8c02180830c76))) (q (q (w 0x5e068805f01aa 0x1a64011c0350b71 0x9fc01c8047010e 0xe627281df036e) (w 0x264272803b017d 0x19a4080403b8016 0xec03684eb09ba 0x2c09084650072)) (q (w 0xee02f801701a2 0x7a406681db0019 0x6dc05181210896 0xdc00484e503be) (w 0x119401d8699015e 0x3602f800b0242 0x2c04c84470109 0xc00280be8077)))) (q (q (q (w 0xe0058017001a 0x127c063830501ad 0x7c015839d00ee 0x161b480d10006) (w 0x14c429981910a6d 0x3c280400d8a6a 0x6ac0db81ae802f 0x5e1ec84f9002e)) (q (w 0x106406181730029 0xb54046808b0112 0x5c0ef819d036e 0x7c09084650056) (w 0x56014804700e2 0x2b400a800f0a9d 0x11a4006806307b2 0x1fc00f802b023e))) (q (q (w 0xc406c8048801f 0x11a4006800f093e 0x1fc00f802b023e 0xc068800b000a) (w 0x360318002800b 0x1dc24f81cd0041 0x47c125827d0b46 0x83c03c827b04f2)) (q (w 0xac014800d0086 0x3440028003003e 0x1601680928007 0x3604f816b012d) (w 0x2cc075805b0039 0x47c2d180b700ea 0x3140058003001a 0x2c407580e6801b)))))) (q (q (q (q (q (w 0x3e005809b00f6 0x2bc066805d034d 0x2cc004802d00b6 0x112c08f85a300ea) (w 0x3c00580030242 0xc05b80c5001a 0x36054800b004a 0x13ac274830d02f9)) (q (w 0xac08e830109be 0x13aa007c00d003e 0x3c24f80b7050e 0x7c08f85a30056) (w 0x22a007c003001a 0x15c027809f0192 0x12405b8286802b 0x168c0078015093e))) (q (q (w 0x1fc001800b023e 0x36006801f0056 0xdc090843f00cd 0x904050400f815e) (w 0x5e0748068802b 0xda402a81150d0d 0x29200ec49f00b2 0x154c1e1804b01d6)) (q (w 0xe7401784c9003a 0xdc0078015002e 0x23c059806f015e 0x25400180b70016) (w 0xf4011400f801a 0x5603d80090d32 0x3ac00a807300a5 0x10fc006804f00f6)))) (q (q (q (w 0x56001800b0242 0xce413882b505a5 0x19404880a106ce 0xec0598009015e) (w 0x5e04a800b0132 0x640be827509dd 0x24c24f803501d6 0x48421f80b30012)) (q (w 0x2c27680fb02da 0x5400b8003001a 0xc0068095001e 0x9f42d9801a8013) (w 0x6607d816d02fa 0x33427f8117029d 0x127c00480190b62 0x48422582630166))) (q (q (w 0x2c00a801709da 0x3400780b7012a 0xe8433d40098006 0x33409584eb02fa) (w 0x5b4090843f09de 0x66200cc49f01f6 0x9f412d8353040a 0x13b407d816d02fa)) (q (w 0x154c2f180808037 0x2bc01b80190036 0x24059806f093e 0x3c2768015002e) (w 0x34001800b012a 0x1f41b986488013 0x42c02c400f809e 0x5ac007849f023e))))) (q (q (q (q (w 0x9e411680270186 0x1c410780b70b42 0xc00580630086 0xcc015807f001a) (w 0x89a001c009003e 0x7c00180630086 0xe00680090052 0x4a002c005017d)) (q (w 0x2c2728045014e 0xe2c0b840098006 0x134045837701a6 0x3ac060400d813a) (w 0x48421f8009001a 0x1bc05780370016 0xc05a80c5011e 0x2bc03080ca8013))) (q (q (w 0x160058009000a 0x14ea006c3050355 0x34272400f8082 0x1c008401589f2) (w 0x32003c009000a 0x4c06740118d3e 0x119401c84ef0ab6 0x4e07d816d0242)) (q (w 0xd74277816304dd 0x13e4006800f019e 0x3ec25e816d0026 0x2bc05a8037005e) (w 0x1c004800b00de 0x1605480050006 0x1600280b90005 0x1600280bb0005)))) (q (q (q (w 0x1441bc400780c6 0xb2c12385db0c92 0x2c05582c9070e 0xc002801f0052) (w 0x2401580148013 0xc2407f4009800a 0x6dc26280ad011a 0x6ac27684e709d2)) (q (w 0xbec23480ab09ca 0x7c019807f09f2 0x2e002800b0012 0x7c01580110001) (w 0x14004800b00fe 0xc05d80030172 0x1c02186148003 0x400180d1051e))) (w 0x30176 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2521575 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1739 98),(R u63 (R u60 Z3270 60) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z625,Z2019,Z3739,Z625⟩,⟨Z1065,(R (R Z2323 u111 111) u125 125),Z3935,Z1065⟩,⟨(R (R u27 Z1366 27) u59 59),(R Z2776 u50 50),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1829 98),Z3339,(R u65 Z130 65)⟩,⟨Z671,(R u57 Z2083 57),Z3810,Z671⟩,⟨(R u82 Z1120 82),Z2357,Z4033,(R u82 Z1120 82)⟩,⟨(R Z1469 u61 61),Z2878,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 Z343 79),Z1892,Z3546,(R u79 Z343 79)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3860,(R u82 Z906 82)⟩,⟨Z1184,Z2435,Z4109,Z1184⟩,⟨Z1510,Z2965,Z1510,Z1510⟩⟩,⟨⟨Z512,(R u98 Z1948 98),Z3617,Z512⟩,⟨(R u82 Z1000 82),(R u107 Z2250 107),(R (R Z3900 u8 8) u72 72),(R u82 Z1000 82)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u60 (R u51 Z2655 51) 60),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z3200 u61 61),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u107 Z1777 107),Z3317,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z645 79),Z2040,Z3760,(R u79 Z645 79)⟩,⟨(R Z1074 u81 81),Z2329,Z3946,(R Z1074 u81 81)⟩,⟨(R u27 Z1399 27),Z2782,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1839 98),Z3432,(R u1 Z207 1)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2097,Z3823,(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1153 u55 55),Z2364,Z4056,(R Z1153 u55 55)⟩,⟨Z1481,Z2901,Z1481,Z1481⟩⟩,⟨⟨Z406,(R Z1901 u97 97),Z3577,Z406⟩,⟨Z917,(R u123 (R u107 Z2204 107) 123),Z3873,Z917⟩,⟨Z1200,(R Z2460 u16 16),Z4128,Z1200⟩,⟨Z1528,(R u57 Z2972 57),Z1528,Z1528⟩⟩,⟨⟨(R u107 Z542 107),(R Z1982 u55 55),Z3632,(R u107 Z542 107)⟩,⟨Z1021,(R u107 Z2258 107),(R (R Z3908 u8 8) u72 72),Z1021⟩,⟨Z1267,Z2700,Z1267,Z1267⟩,⟨Z1617,(R (R Z3225 u125 125) u128 128),Z1617,Z1617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1795 u97 97) u115 115),Z3324,(R u1 Z103 1)⟩,⟨Z653,Z2051,Z3784,Z653⟩,⟨(R u18 Z1087 18),Z2338,Z3956,(R u18 Z1087 18)⟩,⟨(R u60 Z1413 60),Z2793,(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨(R u65 Z237 65),Z1860,Z3495,(R u65 Z237 65)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z2125 34),Z3830,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1158,Z2374,Z4067,Z1158⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1911 34),Z3593,(R u65 Z437 65)⟩,⟨Z949,(R u123 (R u107 Z2216 107) 123),Z3881,Z949⟩,⟨Z1213,(R (R Z2482 u111 111) u128 128),Z4137,Z1213⟩,⟨Z1536,(R u60 (R Z3092 u59 59) 60),Z1536,Z1536⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z1997,Z3642,(R u107 (R u79 Z556 79) 107)⟩,⟨Z1038,Z2287,(R (R Z3917 u8 8) u72 72),Z1038⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z1631 u16 16),(R u63 Z3236 63),(R Z1631 u16 16),(R Z1631 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1810 34),Z3331,(R u65 Z126 65)⟩,⟨(R u79 Z659 79),(R Z2063 u72 72),Z3803,(R u79 Z659 79)⟩,⟨(R u82 Z1107 82),Z2345,Z4022,(R u82 Z1107 82)⟩,⟨(R (R Z1442 u91 91) u124 124),(R Z2804 u114 114),(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z1868,Z3538,(R (R Z321 u8 8) u15 15)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z2151 98),Z3837,(R u80 (R u79 Z810 79) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2381,Z4075,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1501,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1501,Z1501⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1936 98),Z3613,(R u65 Z450 65)⟩,⟨(R u18 Z983 18),Z2236,Z3885,(R u18 Z983 18)⟩,⟨Z1226,(R (R (R u51 Z2619 51) u55 55) u59 59),Z4164,Z1226⟩,⟨Z1551,Z3177,Z1551,Z1551⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z2009 u111 111) u119 119),Z3697,(R u80 Z608 80)⟩,⟨Z1051,(R Z2302 u61 61),Z3925,Z1051⟩,⟨(R u82 Z1329 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 Z3266 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u60 Z3271 60) 63),(R u65 Z24 65)⟩,⟨Z626,Z2025,Z3756,Z626⟩,⟨Z1069,(R (R Z2325 u111 111) u125 125),Z3936,Z1069⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z2778 u50 50),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨Z139,(R u98 Z1836 98),Z3341,Z139⟩,⟨(R u80 Z701 80),(R (R Z2086 u33 33) u43 43),Z3813,(R u80 Z701 80)⟩,⟨Z1129,Z2358,Z4050,Z1129⟩,⟨(R Z1470 u61 61),(R Z2880 u55 55),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u79 Z344 79),Z1893,Z3572,(R u79 Z344 79)⟩,⟨(R u82 Z907 82),Z2166,Z3861,(R u82 Z907 82)⟩,⟨Z1187,Z2436,Z4110,Z1187⟩,⟨Z1516,(R u60 (R u57 Z2966 57) 60),Z1516,Z1516⟩⟩,⟨⟨(R u27 Z515 27),Z1958,Z3618,(R u27 Z515 27)⟩,⟨(R u82 Z1007 82),(R u107 Z2253 107),(R (R Z3902 u8 8) u72 72),(R u82 Z1007 82)⟩,⟨(R u57 Z1245 57),(R u60 (R u51 Z2656 51) 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z1568 63),(R Z3201 u61 61),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨Z88,Z1779,Z3318,Z88⟩,⟨(R u79 Z647 79),Z2042,Z3761,(R u79 Z647 79)⟩,⟨(R Z1075 u81 81),Z2332,Z3949,(R Z1075 u81 81)⟩,⟨(R u27 Z1400 27),Z2783,(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1840 98),Z3488,(R u65 Z231 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u107 Z2103 107),Z3826,(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1154 u55 55),Z2365,Z4060,(R Z1154 u55 55)⟩,⟨Z1490,(R (R Z2906 u119 119) u128 128),Z1490,Z1490⟩⟩,⟨⟨(R u1 Z417 1),(R Z1903 u97 97),Z3579,(R u1 Z417 1)⟩,⟨(R u51 (R u27 Z926 27) 51),(R u107 Z2205 107),Z3874,(R u51 (R u27 Z926 27) 51)⟩,⟨(R Z1205 u8 8),(R Z2461 u16 16),Z4129,(R Z1205 u8 8)⟩,⟨Z1530,Z3010,Z1530,Z1530⟩⟩,⟨⟨(R u79 Z543 79),Z1985,Z3635,(R u79 Z543 79)⟩,⟨Z1023,Z2276,(R (R Z3909 u8 8) u72 72),Z1023⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R Z2721 u55 55) u61 61),(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩,⟨Z1628,(R (R Z3226 u125 125) u128 128),Z1628,Z1628⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1799,Z3325,(R u65 Z117 65)⟩,⟨(R u79 Z656 79),Z2054,Z3787,(R u79 Z656 79)⟩,⟨(R u18 Z1089 18),Z2339,Z3957,(R u18 Z1089 18)⟩,⟨Z1432,Z2794,Z1432,Z1432⟩⟩,⟨⟨(R u65 Z238 65),Z1862,Z3496,(R u65 Z238 65)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 Z2128 34),Z3832,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1167,Z2375,Z4069,Z1167⟩,⟨(R (R Z1497 u95 95) u125 125),(R u57 Z2920 57),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1917 34),Z3594,(R u65 Z443 65)⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),(R (R u107 Z2218 107) u111 111),Z3882,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨Z1215,(R u57 (R u51 Z2499 51) 57),Z4140,Z1215⟩,⟨Z1539,(R u60 (R Z3093 u59 59) 60),Z1539,Z1539⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z2005 u111 111) u119 119),Z3644,(R Z588 u16 16)⟩,⟨Z1039,(R Z2297 u61 61),Z3918,Z1039⟩,⟨(R u82 Z1322 82),Z2736,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u80 Z1644 80),(R u63 Z3246 63),(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1826 98),Z3333,(R u65 Z127 65)⟩,⟨(R u79 Z660 79),Z2064,Z3805,(R u79 Z660 79)⟩,⟨(R u82 Z1109 82),Z2348,Z4024,(R u82 Z1109 82)⟩,⟨(R (R Z1443 u91 91) u124 124),(R Z2805 u114 114),(R (R Z1443 u91 91) u124 124),(R (R Z1443 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z1880,Z3539,(R u79 Z340 79)⟩,⟨(R u80 (R u79 Z813 79) 80),(R u98 Z2152 98),Z3854,(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2385 63),Z4078,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1502,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1502,Z1502⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1937 98),Z3614,(R u65 Z452 65)⟩,⟨(R u18 Z986 18),(R u60 Z2240 60),Z3886,(R u18 Z986 18)⟩,⟨(R Z1229 u72 72),(R (R (R u51 Z2620 51) u55 55) u59 59),(R Z1229 u72 72),(R Z1229 u72 72)⟩,⟨Z1552,Z3195,Z1552,Z1552⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z2010 u111 111) u119 119),Z3706,(R u80 Z610 80)⟩,⟨Z1058,Z2309,Z3928,Z1058⟩,⟨(R u82 Z1332 82),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3267 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1746,(R u63 Z3272 63),(R u65 Z25 65)⟩,⟨Z627,Z2028,Z3758,Z627⟩,⟨(R Z1070 u81 81),(R (R Z2326 u111 111) u125 125),Z3939,(R Z1070 u81 81)⟩,⟨Z1394,(R Z2779 u50 50),Z1394,Z1394⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u98 Z1837 98),Z3384,(R (R Z190 u66 66) u72 72)⟩,⟨(R u80 Z710 80),(R u107 Z2091 107),Z3816,(R u80 Z710 80)⟩,⟨Z1132,Z2361,Z4053,Z1132⟩,⟨(R Z1471 u61 61),(R Z2883 u55 55),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u79 Z346 79),Z1894,Z3574,(R u79 Z346 79)⟩,⟨(R u82 Z910 82),(R u107 Z2198 107),Z3866,(R u82 Z910 82)⟩,⟨Z1191,(R Z2458 u16 16),Z4113,Z1191⟩,⟨Z1525,(R u60 (R u57 Z2968 57) 60),Z1525,Z1525⟩⟩,⟨⟨(R u27 Z520 27),Z1969,Z3619,(R u27 Z520 27)⟩,⟨(R u82 Z1009 82),(R u107 Z2254 107),(R (R Z3903 u8 8) u72 72),(R u82 Z1009 82)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2692,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3223,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u107 Z1781 107),Z3319,(R u1 Z92 1)⟩,⟨(R u79 Z648 79),Z2043,Z3762,(R u79 Z648 79)⟩,⟨(R u18 Z1077 18),Z2333,Z3951,(R u18 Z1077 18)⟩,⟨(R u60 (R u27 Z1401 27) 60),Z2787,(R u60 (R u27 Z1401 27) 60),(R u60 (R u27 Z1401 27) 60)⟩⟩,⟨⟨(R u65 Z232 65),Z1852,Z3489,(R u65 Z232 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2115 u97 97) u121 121),Z3828,(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1155 u55 55),Z2367,Z4061,(R Z1155 u55 55)⟩,⟨(R Z1494 u95 95),(R (R Z2907 u119 119) u128 128),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1906 34),Z3589,(R u1 Z420 1)⟩,⟨(R u51 (R u27 Z935 27) 51),(R u123 (R u107 Z2210 107) 123),Z3875,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1210,(R u80 Z2476 80),Z4132,Z1210⟩,⟨Z1533,(R (R (R Z3013 u114 114) u121 121) u124 124),Z1533,Z1533⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z1988,Z3639,(R u107 (R u79 Z545 79) 107)⟩,⟨Z1027,Z2278,(R (R Z3913 u8 8) u72 72),Z1027⟩,⟨(R u18 Z1308 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z1629 u16 16),(R (R Z3227 u125 125) u128 128),(R Z1629 u16 16),(R Z1629 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 Z1801 34),Z3327,(R u65 Z118 65)⟩,⟨(R u79 Z657 79),(R Z2059 u72 72),Z3789,(R u79 Z657 79)⟩,⟨(R u18 Z1094 18),Z2342,Z3960,(R u18 Z1094 18)⟩,⟨Z1437,Z2799,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z239 65),Z1866,Z3524,(R u65 Z239 65)⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z2145 98),Z3833,(R u80 (R u79 Z807 79) 80)⟩,⟨(R Z1176 u95 95),Z2377,Z4070,(R Z1176 u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u57 Z2922 57),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1922 34),Z3596,(R u65 Z446 65)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2223,Z3883,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1217,(R (R (R u51 Z2615 51) u55 55) u59 59),Z4158,Z1217⟩,⟨Z1541,(R u60 (R Z3094 u59 59) 60),Z1541,Z1541⟩⟩,⟨⟨(R Z590 u16 16),(R Z2006 u111 111),Z3647,(R Z590 u16 16)⟩,⟨Z1043,(R Z2299 u61 61),Z3922,Z1043⟩,⟨(R u82 Z1323 82),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u80 Z1646 80),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1827 98),Z3335,(R u65 Z128 65)⟩,⟨Z663,(R u57 Z2070 57),Z3806,Z663⟩,⟨(R u82 Z1113 82),Z2349,Z4025,(R u82 Z1113 82)⟩,⟨(R (R Z1444 u91 91) u124 124),Z2859,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z1881,Z3540,(R u79 Z341 79)⟩,⟨(R u80 (R Z829 u72 72) 80),(R u98 Z2154 98),Z3858,(R u80 (R Z829 u72 72) 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2390 63),Z4104,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1503,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1503,Z1503⟩⟩,⟨⟨Z455,(R u98 Z1942 98),Z3615,Z455⟩,⟨(R u82 Z997 82),(R u60 Z2242 60),(R (R Z3895 u8 8) u72 72),(R u82 Z997 82)⟩,⟨(R Z1234 u72 72),Z2647,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z3198 u61 61),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩,⟨⟨Z615,Z2011,Z3733,Z615⟩,⟨Z1063,Z2311,Z3930,Z1063⟩,⟨(R (R u27 Z1363 27) u59 59),Z2753,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨(R u98 Z1735 98),(R u63 Z3268 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1768 u33 33) u43 43),(R u63 Z3274 63),(R u65 Z28 65)⟩,⟨Z628,Z2039,Z3759,Z628⟩,⟨(R Z1072 u81 81),(R (R Z2328 u111 111) u125 125),Z3945,(R Z1072 u81 81)⟩,⟨(R u60 (R u27 Z1398 27) 60),Z2781,(R u60 (R u27 Z1398 27) 60),(R u60 (R u27 Z1398 27) 60)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R u98 Z1838 98),Z3427,(R (R Z193 u66 66) u72 72)⟩,⟨(R u80 Z713 80),(R u107 Z2094 107),Z3817,(R u80 Z713 80)⟩,⟨(R Z1151 u55 55),Z2363,Z4055,(R Z1151 u55 55)⟩,⟨(R Z1473 u61 61),(R Z2884 u55 55),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R Z349 u72 72),(R Z1900 u97 97),Z3575,(R Z349 u72 72)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u123 (R u107 Z2199 107) 123),Z3868,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1197,(R Z2459 u16 16),Z4124,Z1197⟩,⟨Z1527,(R u60 (R u57 Z2969 57) 60),Z1527,Z1527⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),(R Z1979 u55 55),Z3620,(R (R Z534 u15 15) u43 43)⟩,⟨(R u82 Z1011 82),(R u107 Z2256 107),(R (R Z3906 u8 8) u72 72),(R u82 Z1011 82)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1606,(R (R Z3224 u125 125) u128 128),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u107 Z1790 107),Z3320,(R u1 Z101 1)⟩,⟨Z651,Z2045,Z3763,Z651⟩,⟨(R u18 Z1083 18),Z2336,Z3952,(R u18 Z1083 18)⟩,⟨(R u60 (R u27 Z1404 27) 60),Z2788,(R u60 (R u27 Z1404 27) 60),(R u60 (R u27 Z1404 27) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z1854,Z3493,(R u65 Z233 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2117,Z3829,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1156,Z2369,Z4064,Z1156⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1910 34),Z3591,(R u1 Z421 1)⟩,⟨(R u51 (R u27 Z937 27) 51),(R u123 (R u107 Z2212 107) 123),Z3880,(R u51 (R u27 Z937 27) 51)⟩,⟨Z1212,(R u80 Z2479 80),Z4136,Z1212⟩,⟨Z1535,(R (R (R Z3015 u114 114) u121 121) u124 124),Z1535,Z1535⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z1991,Z3641,(R u107 (R u79 Z551 79) 107)⟩,⟨Z1032,Z2280,(R (R Z3914 u8 8) u72 72),Z1032⟩,⟨(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z1630 u16 16),(R u63 Z3235 63),(R Z1630 u16 16),(R Z1630 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1802 34),Z3328,(R u65 Z125 65)⟩,⟨(R u79 Z658 79),(R Z2060 u72 72),Z3801,(R u79 Z658 79)⟩,⟨(R u82 Z1103 82),Z2344,Z4018,(R u82 Z1103 82)⟩,⟨(R Z1441 u91 91),(R Z2802 u114 114),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z300,Z1867,Z3536,Z300⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z2148 98),Z3835,(R u80 (R u79 Z809 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2380,Z4074,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1500,(R u57 Z2932 57),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1932 98),Z3602,(R u65 Z449 65)⟩,⟨(R u18 Z971 18),(R u60 Z2235 60),Z3884,(R u18 Z971 18)⟩,⟨Z1223,(R (R (R u51 Z2616 51) u55 55) u59 59),Z4161,Z1223⟩,⟨Z1547,(R u60 (R Z3096 u59 59) 60),Z1547,Z1547⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z2008 u111 111) u119 119),Z3680,(R u80 Z597 80)⟩,⟨(R Z1044 u17 17),(R Z2300 u61 61),Z3924,(R Z1044 u17 17)⟩,⟨(R u82 Z1325 82),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u80 Z1649 80),(R u63 (R u60 Z3265 60) 63),(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1828 98),Z3337,(R u65 Z129 65)⟩,⟨Z669,(R u57 Z2074 57),Z3808,Z669⟩,⟨(R u82 Z1115 82),Z2356,Z4029,(R u82 Z1115 82)⟩,⟨(R (R Z1445 u91 91) u124 124),Z2872,(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩⟩,⟨⟨Z342,Z1886,Z3543,Z342⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2157 98),Z3859,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R u63 Z2396 63),Z4105,Z1182⟩,⟨Z1504,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1504,Z1504⟩⟩,⟨⟨Z460,(R u98 Z1943 98),Z3616,Z460⟩,⟨(R u82 Z998 82),(R u60 Z2243 60),(R (R Z3896 u8 8) u72 72),(R u82 Z998 82)⟩,⟨Z1235,(R u60 (R u51 Z2652 51) 60),Z1235,Z1235⟩,⟨(R u63 Z1562 63),(R Z3199 u61 61),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z618,Z2016,Z3735,Z618⟩,⟨Z1064,Z2320,Z3931,Z1064⟩,⟨(R (R u27 Z1364 27) u59 59),Z2755,(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩,⟨(R u98 Z1736 98),(R u63 (R u60 Z3269 60) 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
