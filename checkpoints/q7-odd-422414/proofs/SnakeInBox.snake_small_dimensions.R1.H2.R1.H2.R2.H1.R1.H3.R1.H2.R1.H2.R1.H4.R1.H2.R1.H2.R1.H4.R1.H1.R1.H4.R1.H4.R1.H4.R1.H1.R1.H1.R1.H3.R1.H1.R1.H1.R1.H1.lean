import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2550660 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7084401006900703232156) (lf 3391773) (lf 141838208024582)) (node (lf 117108525703317) (lf 123709085556881) (lf 1245208) (lf 117108525703317)) (node (lf 1482921) (lf 139103322218715) (lf 1482921) (lf 1482921)) (node (lf 106114751783081) (lf 139104396091627) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 110510650499207) (lf 1745097) (lf 3375425) (lf 110510650499207)) (node (lf 102814874558611) (lf 16443416787) (lf 119859250413626) (lf 102814874558611)) (node (lf 102816082665643) (lf 9298167940976811278492) (lf 102816082665643) (lf 102816082665643)) (node (lf 1482931) (lf 1657386792527921232) (lf 1482931) (lf 1482931))) (node (node (lf 86321394720907) (lf 15638012041) (lf 3473761) (lf 86321394720907)) (node (lf 121508719763613) (lf 53332287332377) (lf 138554169589866) (lf 121508719763613)) (node (lf 12684992683) (lf 1013431976714764496) (lf 12684992683) (lf 12684992683)) (node (lf 1458326) (lf 16376283314) (lf 1458326) (lf 1458326))) (node (node (lf 7674566190327676371080) (lf 15906513101) (lf 3252619) (lf 7674566190327676371080)) (node (lf 53330676293657) (lf 1558296054712582170) (lf 53330676293657) (lf 53330676293657)) (node (lf 131403384971431) (lf 15638012073) (lf 131403384971431) (lf 131403384971431)) (node (lf 68723839311925) (lf 1711436585663037500) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 9799024774) (lf 9298010295745849426076) (lf 3359023) (lf 9799024774)) (node (lf 10268893331) (lf 132505178546321) (lf 119857237147676) (lf 10268893331)) (node (lf 11745435815) (lf 139103053766861) (lf 11745435815) (lf 11745435815)) (node (lf 132503030849681) (lf 139104127639725) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 900812294652502150) (lf 13490512007) (lf 3522881) (lf 900812294652502150)) (node (lf 120409073885339) (lf 16443482325) (lf 138550948364346) (lf 120409073885339)) (node (lf 129205167038635) (lf 1843423) (lf 129205167038635) (lf 129205167038635)) (node (lf 1466515) (lf 132507057856689) (lf 1466515) (lf 1466515))) (node (node (lf 95118293082253) (lf 120410282221707) (lf 3359083) (lf 95118293082253)) (node (lf 8117414157133615939732) (lf 14564368537) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 1013430876934635680) (lf 15906250925) (lf 15906250925)) (node (lf 35737953443865) (lf 204517015191604) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 3422773267) (lf 8707854109071898132620) (lf 3416479) (lf 3422773267)) (node (lf 106113677893777) (lf 999920078253867162) (lf 106113677893777) (lf 106113677893777)) (node (lf 1071953480082833550) (lf 1630361895557480490) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 106115557187741) (lf 139104597409980) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13355786375) (lf 1441187618913386528) (lf 3162419) (lf 13355786375)) (node (lf 1237127) (lf 1794259) (lf 1523770) (lf 1237127)) (node (lf 3825606697) (lf 123709890928797) (lf 3825606697) (lf 3825606697)) (node (lf 106114751733905) (lf 139104127393965) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13624254603) (lf 14564270279) (lf 3490127) (lf 13624254603)) (node (lf 981886983818403986) (lf 14967054487) (lf 138551351017536) (lf 981886983818403986)) (node (lf 129204361715851) (lf 1585320401323098144) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852204085) (lf 1085498367919390896) (lf 7852204085) (lf 7852204085))) (node (node (lf 1171471) (lf 128656552321162) (lf 3375473) (lf 1171471)) (node (lf 1318945) (lf 1777865) (lf 1318945) (lf 1318945)) (node (lf 1433647) (lf 860199) (lf 1433647) (lf 1433647)) (node (lf 103366643826858) (lf 16980549813) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013723795) (lf 1712209) (lf 3383707) (lf 12013723795)) (node (lf 123705863905425) (lf 68725987057755) (lf 123705863905425) (lf 123705863905425)) (node (lf 35737416622121) (lf 1071986469458690218) (lf 35737416622121) (lf 35737416622121)) (node (lf 103916399599773) (lf 1949918) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 11208417415) (lf 106115489988768) (lf 3473723) (lf 11208417415)) (node (lf 972865490711134344) (lf 7852433491) (lf 1917034) (lf 972865490711134344)) (node (lf 15637815465) (lf 139103053652125) (lf 15637815465) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 16175194287) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 11476885643) (lf 15638077641) (lf 3539291) (lf 11476885643)) (node (lf 85837127663781805736280084) (lf 118761350283414) (lf 138553095848026) (lf 85837127663781805736280084)) (node (lf 1053944578930204810) (lf 123710025179345) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443220149) (lf 16443531443) (lf 16443220149) (lf 16443220149))) (node (node (lf 79174434898054) (lf 14832738507) (lf 3506545) (lf 79174434898054)) (node (lf 53328528777233) (lf 123709622395033) (lf 53328528777233) (lf 53328528777233)) (node (lf 1360112928808026126) (lf 1908841) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1548349) (lf 1999064) (lf 1548349) (lf 1548349))) (node (node (lf 7748434236364146507923) (lf 6510223377) (lf 123154966773776) (lf 7748434236364146507923)) (node (lf 1008911880453030032) (lf 68725987057741) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 62126769446929) (lf 1941613) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115557073053) (lf 3514795) (lf 106115557073053) (lf 106115557073053))))) (node (node (node (node (lf 1138823) (lf 9298023808194401697964) (lf 3178789) (lf 1138823)) (node (lf 810733705035423890) (lf 132505178579089) (lf 123155503644696) (lf 810733705035423890)) (node (lf 1482925) (lf 123709890977949) (lf 1482925) (lf 1482925)) (node (lf 132503030849705) (lf 132507057873101) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110511187370119) (lf 1745101) (lf 3408193) (lf 110511187370119)) (node (lf 120407060603027) (lf 14832836821) (lf 123157785346106) (lf 120407060603027)) (node (lf 96218878664843) (lf 9298154428528259072156) (lf 96218878664843) (lf 96218878664843)) (node (lf 12550840499) (lf 1657386792527724592) (lf 12550840499) (lf 12550840499))) (node (node (lf 95117487743115) (lf 1663051) (lf 3490145) (lf 95117487743115)) (node (lf 121506572181645) (lf 53332287234073) (lf 121506572181645) (lf 121506572181645)) (node (lf 11611234445) (lf 1013431976714764448) (lf 11611234445) (lf 11611234445)) (node (lf 1360022) (lf 134155586912434) (lf 1360022) (lf 1360022))) (node (node (lf 7674638247921714299016) (lf 15906611405) (lf 3187075) (lf 7674638247921714299016)) (node (lf 53330676293649) (lf 121510733439179) (lf 53330676293649) (lf 53330676293649)) (node (lf 792729753094504590) (lf 131957033337000) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 68723839311901) (lf 1711436585662906428) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 9597689991) (lf 9298023808193998979228) (lf 3408175) (lf 9597689991)) (node (lf 10268893319) (lf 1008921229187940496) (lf 123155772080156) (lf 10268893319)) (node (lf 11342766215) (lf 121510733389981) (lf 11342766215) (lf 11342766215)) (node (lf 106114751766673) (lf 139104396091597) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1812062219) (lf 13423403142) (lf 3293509) (lf 1812062219)) (node (lf 120409073868939) (lf 9003002018649834406036) (lf 119859653066816) (lf 120409073868939)) (node (lf 129204227498123) (lf 1827035) (lf 129204227498123) (lf 129204227498123)) (node (lf 12550824083) (lf 132506789224625) (lf 12550824083) (lf 12550824083))) (node (node (lf 112710479126669) (lf 129206375243915) (lf 3457387) (lf 112710479126669)) (node (lf 8117414157133615939724) (lf 15101272265) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12684992653) (lf 1859683) (lf 12684992653) (lf 12684992653)) (node (lf 1414163272303001642) (lf 2072821) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 5570256915) (lf 183623811153990) (lf 3473789) (lf 5570256915)) (node (lf 123705863938193) (lf 999920078253801626) (lf 123705863938193) (lf 123705863938193)) (node (lf 1071952929991475342) (lf 131407546245347) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 139101174472891) (lf 139104597278908) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 10134610055) (lf 106115557105825) (lf 3326259) (lf 10134610055)) (node (lf 1253401) (lf 14698569875) (lf 1572928) (lf 1253401)) (node (lf 11879653543) (lf 139103322218701) (lf 11879653543) (lf 11879653543)) (node (lf 132504104607913) (lf 1135037413930401964) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 10403045515) (lf 15638012103) (lf 3359067) (lf 10403045515)) (node (lf 981886983818403978) (lf 14967005335) (lf 123159932829786) (lf 981886983818403978)) (node (lf 129205167022219) (lf 1585320401323032608) (lf 129205167022219) (lf 129205167022219)) (node (lf 12685058227) (lf 1085498367650955440) (lf 12685058227) (lf 12685058227))) (node (node (lf 1140973575) (lf 1679437) (lf 3408241) (lf 1140973575)) (node (lf 35736342732825) (lf 14564270233) (lf 35736342732825) (lf 35736342732825)) (node (lf 1360113478899417126) (lf 811079) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 103366643826842) (lf 16443580633) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161207443) (lf 6510223437) (lf 83572547584016) (lf 14161207443)) (node (lf 123708011454609) (lf 53332555816989) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416622097) (lf 1071986469458493610) (lf 35737416622097) (lf 35737416622097)) (node (lf 139100906021021) (lf 3227907) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13355901063) (lf 12953452704) (lf 3506491) (lf 13355901063)) (node (lf 1269787) (lf 7852466261) (lf 1966192) (lf 1269787)) (node (lf 15637749897) (lf 9298167940976811344076) (lf 15637749897) (lf 15637749897)) (node (lf 1466419) (lf 16040943791) (lf 1466419) (lf 1466419))) (node (node (lf 13624369291) (lf 14027399305) (lf 3318163) (lf 13624369291)) (node (lf 103914654638235) (lf 122060287819926) (lf 128657893703776) (lf 103914654638235)) (node (lf 1417261) (lf 123710025113761) (lf 1417261) (lf 1417261)) (node (lf 1098981675319574676) (lf 16443400371) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 95667109314694) (lf 15906480331) (lf 3539313) (lf 95667109314694)) (node (lf 53330676293661) (lf 1794139) (lf 53330676293661) (lf 53330676293661)) (node (lf 97318524510375) (lf 16175145161) (lf 97318524510375) (lf 97318524510375)) (node (lf 35738222026781) (lf 1900760) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1220629) (lf 7583965201) (lf 128652524994576) (lf 1220629)) (node (lf 434221) (lf 68725987057693) (lf 434221) (lf 434221)) (node (lf 106114751783085) (lf 68727060930667) (lf 106114751783085) (lf 106114751783085)) (node (lf 139101174472877) (lf 3547567) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 1204359) (lf 9298023808194401697948) (lf 3227941) (lf 1204359)) (node (lf 954862087250813074) (lf 132506252353737) (lf 1277980) (lf 954862087250813074)) (node (lf 12081004712) (lf 139103053766869) (lf 12081004712) (lf 12081004712)) (node (lf 106114751783057) (lf 132507057873069) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 92919001391241) (lf 14228750536) (lf 3473729) (lf 92919001391241)) (node (lf 102814874558603) (lf 16443449557) (lf 128655343566906) (lf 102814874558603)) (node (lf 129204361732267) (lf 9298167940976408625308) (lf 129204361732267) (lf 129204361732267)) (node (lf 12550824083) (lf 1657386792259289136) (lf 12550824083) (lf 12550824083))) (node (node (lf 95118293049483) (lf 7181393995) (lf 3514795) (lf 95118293049483)) (node (lf 6936696433977169445004) (lf 15101272277) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 1013431976714698912) (lf 15906218155) (lf 15906218155)) (node (lf 11946737814) (lf 15168323762) (lf 11946737814) (lf 11946737814))) (node (node (lf 7674638256168252850316) (lf 14832738445) (lf 3375485) (lf 7674638256168252850316)) (node (lf 88521223381137) (lf 999920078253867210) (lf 88521223381137) (lf 88521223381137)) (node (lf 1071953480082866342) (lf 1925227) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 106115557187765) (lf 1711436585126035516) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 10134560903) (lf 1581121) (lf 3506479) (lf 10134560903)) (node (lf 1253527) (lf 1728595) (lf 138548935098396) (lf 1253527)) (node (lf 11745419399) (lf 139103053766813) (lf 11745419399) (lf 11745419399)) (node (lf 132504104607917) (lf 139104396091565) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 10403029131) (lf 5973352521) (lf 3342661) (lf 10403029131)) (node (lf 837755303000948874) (lf 14967054547) (lf 123158187999296) (lf 837755303000948874)) (node (lf 102816082649227) (lf 1843297) (lf 102816082649227) (lf 102816082649227)) (node (lf 3825639475) (lf 1085498367919587536) (lf 3825639475) (lf 3825639475))) (node (node (lf 112711552966797) (lf 129207314768011) (lf 3244397) (lf 112711552966797)) (node (lf 8117414155484147122316) (lf 1843417) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 1917155) (lf 15906349229) (lf 15906349229)) (node (lf 1414163272303001626) (lf 2007253) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 12013707411) (lf 183623811153934) (lf 3506557) (lf 12013707411)) (node (lf 123708011454621) (lf 999919527894007962) (lf 123708011454621) (lf 123708011454621)) (node (lf 1450033) (lf 131407411962027) (lf 1450033) (lf 1450033)) (node (lf 103916399665309) (lf 139104060407996) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 11208351879) (lf 12953551024) (lf 3359035) (lf 11208351879)) (node (lf 7969714099905612644488) (lf 1728659) (lf 1785946) (lf 7969714099905612644488)) (node (lf 11342766217) (lf 123709890863261) (lf 11342766217) (lf 11342766217)) (node (lf 132503030800529) (lf 1135039063399170220) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11476787339) (lf 13490512009) (lf 3391835) (lf 11476787339)) (node (lf 981886983751221386) (lf 122060287918278) (lf 128657491050586) (lf 981886983751221386)) (node (lf 837765199746654346) (lf 1585320401054597152) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12148170901) (lf 1085497268139327664) (lf 12148170901) (lf 12148170901))) (node (node (lf 3154255887) (lf 7315529805) (lf 3457393) (lf 3154255887)) (node (lf 53328528777241) (lf 1777817) (lf 53328528777241) (lf 53328528777241)) (node (lf 1360113478899417102) (lf 811047) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 103366643761306) (lf 16376463576) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013756563) (lf 6510223433) (lf 1179664) (lf 12013756563)) (node (lf 864779649611399312) (lf 68725718605853) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 62126769446959) (lf 1062978719843958954) (lf 62126769446959) (lf 62126769446959)) (node (lf 106115557138589) (lf 3350935) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 13356032135) (lf 178126521466952) (lf 3522875) (lf 13356032135)) (node (lf 50031738724379) (lf 14564368595) (lf 2064508) (lf 50031738724379)) (node (lf 1400875) (lf 8265136760400524181660) (lf 1400875) (lf 1400875)) (node (lf 168228769128466) (lf 131957436268718) (lf 168228769128466) (lf 168228769128466))) (node (node (lf 13624500363) (lf 15638143177) (lf 3375457) (lf 13624500363)) (node (lf 121506840682651) (lf 122059885166742) (lf 131956428636256) (lf 121506840682651)) (node (lf 7315267629) (lf 123709890896033) (lf 7315267629) (lf 7315267629)) (node (lf 12013854871) (lf 16376414418) (lf 12013854871) (lf 12013854871))) (node (node (lf 1187857) (lf 13758980237) (lf 3309941) (lf 1187857)) (node (lf 35736342700049) (lf 1558296054712647754) (lf 35736342700049) (lf 35736342700049)) (node (lf 97318524477583) (lf 16175145129) (lf 97318524477583) (lf 97318524477583)) (node (lf 68723839311931) (lf 2072701) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 86321931657363) (lf 62128917192721) (lf 131951059927056) (lf 86321931657363)) (node (lf 160532187676712) (lf 123709890978005) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524526737) (lf 68726792233005) (lf 97318524526737) (lf 97318524526737)) (node (lf 139101174472861) (lf 3383707) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 1204363) (lf 9298023808194401632412) (lf 3326245) (lf 1204363)) (node (lf 954862087519248530) (lf 123709085524113) (lf 102265050841116) (lf 954862087519248530)) (node (lf 1368103) (lf 121510733455517) (lf 1368103) (lf 1368103)) (node (lf 132504104607919) (lf 139104127639757) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 110511187435657) (lf 1630279) (lf 3506497) (lf 110511187435657)) (node (lf 120407060603019) (lf 14564368533) (lf 131953878499386) (lf 120407060603019)) (node (lf 102815948431499) (lf 15101321435) (lf 102815948431499) (lf 102815948431499)) (node (lf 1532083) (lf 132507192074449) (lf 1532083) (lf 1532083))) (node (node (lf 112711552835723) (lf 129207314784459) (lf 3539297) (lf 112711552835723)) (node (lf 8117288054694580748428) (lf 1777877) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685025453) (lf 1013431976446263456) (lf 12685025453) (lf 12685025453)) (node (lf 35737953542169) (lf 2007157) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 7674638256168252833928) (lf 15906480269) (lf 3391869) (lf 7674638256168252833928)) (node (lf 106113677893785) (lf 8191345281055680184474) (lf 106113677893785) (lf 106113677893785)) (node (lf 1071953480082866318) (lf 1630362445917470794) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 106115557187757) (lf 139104597410012) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 11208302727) (lf 1441187618913452064) (lf 3522863) (lf 11208302727)) (node (lf 1237139) (lf 1745107) (lf 1425454) (lf 1237139)) (node (lf 95668787273862) (lf 139103322218709) (lf 95668787273862) (lf 95668787273862)) (node (lf 132503030833297) (lf 132507057627309) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 11476770955) (lf 14027399367) (lf 3359055) (lf 11476770955)) (node (lf 981870491076804746) (lf 14564352151) (lf 128655746220096) (lf 981870491076804746)) (node (lf 129205167055019) (lf 1585320401323098192) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852171315) (lf 1085498367919587504) (lf 7852171315) (lf 7852171315))) (node (node (lf 918828891648401546) (lf 119860459298954) (lf 3309933) (lf 918828891648401546)) (node (lf 8117414157133615890572) (lf 15101272217) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 860231) (lf 15906218125) (lf 15906218125)) (node (lf 1414163272302936090) (lf 2007221) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 10403111059) (lf 183623811121166) (lf 3539325) (lf 10403111059)) (node (lf 106113677861009) (lf 1810525) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737416622125) (lf 1071986469458690250) (lf 35737416622125) (lf 35737416622125)) (node (lf 139100906021045) (lf 1958111) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 13355835527) (lf 12953551008) (lf 3391803) (lf 13355835527)) (node (lf 972861642219094152) (lf 14698569875) (lf 1835104) (lf 972861642219094152)) (node (lf 15637749927) (lf 139103053717661) (lf 15637749927) (lf 15637749927)) (node (lf 132504104607889) (lf 16175194347) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 13624270987) (lf 14564335817) (lf 3490139) (lf 13624270987)) (node (lf 1286173) (lf 122060287918230) (lf 131956025983066) (lf 1286173)) (node (lf 1053937981860438154) (lf 123710025212121) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443154611) (lf 16443531475) (lf 16443154611) (lf 16443154611))) (node (node (lf 96216999387275) (lf 14027432139) (lf 3482023) (lf 96216999387275)) (node (lf 35736342732817) (lf 123709622493337) (lf 35736342732817) (lf 35736342732817)) (node (lf 1360113478899384334) (lf 581671) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 102816283967642) (lf 1999080) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 7584096337) (lf 102264245534736) (lf 14161240211)) (node (lf 1008894837687255184) (lf 68725987057749) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 62125695688721) (lf 1071985919098699946) (lf 62125695688721) (lf 62125695688721)) (node (lf 139101174472885) (lf 3482023) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 84122371432583) (lf 1679561) (lf 3350935) (lf 84122371432583)) (node (lf 10404224881745549475850) (lf 14832804051) (lf 105565599039546) (lf 10404224881745549475850)) (node (lf 58827831894059) (lf 9298167940976811344028) (lf 58827831894059) (lf 58827831894059)) (node (lf 12550840499) (lf 1974385) (lf 12550840499) (lf 12550840499))) (node (node (lf 7453250302387237781643) (lf 14564270217) (lf 3408225) (lf 7453250302387237781643)) (node (lf 121508719730843) (lf 1777753) (lf 138553498501216) (lf 121508719730843)) (node (lf 11879686315) (lf 123709622460577) (lf 11879686315) (lf 11879686315)) (node (lf 1458342) (lf 16376414386) (lf 1458342) (lf 1458342))) (node (node (lf 6493974569610265067656) (lf 14832771277) (lf 3342709) (lf 6493974569610265067656)) (node (lf 53328528744465) (lf 1558296054712647706) (lf 53328528744465) (lf 53328528744465)) (node (lf 131403519221927) (lf 132506789159081) (lf 131403519221927) (lf 131403519221927)) (node (lf 68723570860061) (lf 1711436585663037532) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 99516339658901) (lf 132506252353741) (lf 138548129792016) (lf 99516339658901)) (node (lf 1417385) (lf 123709890977997) (lf 1417385) (lf 1417385)) (node (lf 132503030849709) (lf 13429734148749316948012) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100905906333) (lf 3244315) (lf 139100905906333) (lf 139100905906333))))))
set_option maxRecDepth 65536 in
private def p2550660 : Prog := (q (q (q (q (q (q (q (q (q (w 0x892261c2910569 0x11c421044c5846e 0x10a61fd8428898f 0x1052264c2d30449) (w 0x131c204441588e2 0x131e14882e48813 0xaea265c2570989 0x47c0aa44cd8116)) (q (w 0x13462478491099f 0x10420d5c1ab0011 0x3f40ce840308c6 0x104600e810e8807) (w 0xdca231c22f0455 0xe14269c167006e 0x108226ac12502fe 0xb541ed44d7882a))) (q (q (w 0x119c234843e89b3 0x110a26ec33309b7 0x138621384df888a 0x64c10d44e38666) (w 0x139e142834689cb 0x9bc20684450861 0x11a4211443182ae 0x29c00444e988ce)) (q (w 0x11c421944eb8146 0x106a277c43d09db 0x11a420b43f987f2 0xfe61fc843689e3) (w 0x10de05080a50011 0x892279c4ed08c9 0x1322187c313061e 0x138410842c98592)))) (q (q (q (w 0x2cc00380b08627 0x2ce1fd840e8163 0x862207c12302cd 0xc2411244c982f6) (w 0x119e234846689c3 0x41227ac2d507b1 0x5ec08244f7822e 0x3f41fa840689f3)) (q (w 0x101e1e583d887eb 0x74227cc18109f1 0x13ee0f38215027e 0xf641ed83cf09ed) (w 0x74c01c81d089ef 0x13fe1e583be89fb 0x10d2217c471085d 0x6cc0df443588d2))) (q (q (w 0xfe058803e8a03 0x140e0ee81db0919 0x742043c1b5010d 0xeca0dac1e5033e) (w 0x1152282c237047a 0xbd4259450787ee 0xdca284c48b097e 0x1122285c141029a)) (q (w 0x47c0e7444988e2 0xd402f447183be 0x13a4107402f805e 0x55420482108a1b) (w 0x114e23384528a1f 0x102e20b84690815 0x85220bc4d7039d 0xfec20e44d78412))))) (q (q (q (q (w 0x10761bc83e487f7 0xdda288c41508c9 0xa2a289c0390076 0x14561d783b10472) (w 0x145e01a803706ed 0xfde22a83f70849 0x112a182c30509c1 0x51c0b3444b88ae)) (q (w 0xfec0e544558282 0x13861bd83e488af 0xe8a28cc29105d9 0xbfc112451b86f6) (w 0x147e15182248a3b 0x148616282cb0449 0x1472291c29f0449 0xf1c1ea42fd85fa))) (q (q (w 0x4641ed451d86b2 0xff423283e48a4b 0x149e1cd834c87fb 0x712142c2850449) (w 0x97c1a14529834e 0x69c0eb452b868e 0x14be0f381d48a5b 0xc82189c3130661)) (q (w 0xcd218fc31f0446 0x111422c432184fa 0x116616484cc888b 0xf52266c2a90779) (w 0x18a298c36105a2 0x22132c25f04ca 0xba2299c08f0122 0xf12176c2ed04b2)))) (q (q (q (w 0xec1284535834e 0xe4a128c2e905ca 0xff4219453784c6 0x39c10b43fd85ba) (w 0x9fe13f82848867 0xecc1d681490a6d 0x1940058028850b 0x13bc198400b80ce)) (q (w 0x1114221453785be 0x11160d383be8887 0xcca29cc2770745 0xb1c1ec453b84ee) (w 0x9dc1d0453d879a 0x1506099852c8a7f 0x43a2a1c1910435 0x10b410e45458226))) (q (q (w 0x151e27483e4885b 0x15260ee80e1041e 0xada2a5c22b0569 0x85200dc2b50036) (w 0xafc1ed454d8326 0x152e00d854a8a9f 0xd022a8c2cd07b1 0x640874553859a)) (q (w 0xfc22aac1bf0382 0xeec0e04557872e 0x156e03981c08ab3 0x15761e781a1077d) (w 0xf9a2afc0910385 0x90c1b945618796 0xb342a54563823a 0x159e0d381c08acb)))))) (q (q (q (q (q (w 0xf122b4c01f00c1 0x45c1b1456b86da 0x15be1e383e28adb 0x15c61e781a10781) (w 0xb9210ec42b0439 0xa0c1d8442b848e 0x15d619583f08ae7 0x6fa2bbc2c50a95)) (q (w 0x21a2bcc1c10032 0xcac28c408780da 0x154e19485528a33 0x226ac39909a9) (w 0x101407e400187e6 0xfce234840081fb 0x3f2000c4610001 0x10ec10e40fd88c2))) (q (q (w 0x100620f8412843b 0xf860e6851107c1 0xef2007c00f021d 0x98c1d84405869a) (w 0x107e14f84cc8827 0x10ee1df82a10789 0x2741f284f305c1 0xf12230c1df05ea)) (q (w 0x3ac1a2434b8696 0xf02234c3150502 0xd2a266c19b051a 0x11821a5c19b051a) (w 0x6fa230c37b048a 0x95c17245118226 0xbfc19385530522 0x15ee214820e85ff)))) (q (q (q (w 0xf8a279c4f305bd 0x9141fe457d89d2 0xca42b243fd86f6 0x13ce27983e28acb) (w 0x113a0a2c1450729 0xe82227c37f043a 0xf1c1ec457f86f6 0x160e06d83128b03)) (q (w 0x892197c4df065d 0xdfa18bc3170632 0x23415d437f889a 0x3a40cb821a889b) (w 0x161e26d83308b0b 0x15ec223458987c6 0x29c28c457b83ba 0x21e04380968b17))) (q (q (w 0x75204bc1db0b05 0x69c0df41db814a 0xc2c18382248b07 0xddc13181448b1b) (w 0x8a415d414586de 0xccc26d83e48b1f 0xf9a26dc2fb03be 0xd6c11243e78716)) (q (w 0xb4416382248b23 0xa8c12f84c48b27 0x16561ad83da898b 0x83a2cbc3870449) (w 0x774108459983ba 0x16761e883d68b37 0x141c1ef851d0741 0x147621f84670882))))) (q (q (q (q (w 0xcca2cfc35d07b5 0xe441f6451d8a3a 0x16860ee83128723 0xf8a2d1c3cf07b1) (w 0xa5c1e2450d8a1a 0x16961828560852f 0x69c2d3c2af0381 0xe741f845a98a6a)) (q (w 0x152c1dd85548b57 0x16be22183328b5b 0xb922d8c3d30809 0x15822d9c26304b6) (w 0x16cc2c943098612 0x152a2d9c2910656 0x74a2dac2b50466 0x9dc2bf45b7834e))) (q (q (w 0x164c2d983088aff 0x16ce0f382148613 0xd8a2dcc1a70aa9 0xe0c11245bb8232) (w 0xe140c783b08b7b 0xe8e22183a28b7f 0xc722e0c0f70435 0x6b420145c38442)) (q (w 0x87422e83c8835b 0x100e12c851e843b 0x117614a808f056d 0x171614783cd0779) (w 0xcd2291c2590a45 0x74a1d0c3a10886 0xfe40e745c78356 0x172e1e883d88b93)))) (q (q (q (w 0x9f613e83a30641 0x1ce00c80730011 0xc4a190c2f10b41 0xe400443a385e2) (w 0xbc4271859a8b43 0x173e12282e08b9b 0x146a2a3c5470b35 0x6c41f145d187ee)) (q (w 0x166a0d8c1e1041e 0x8920f0c1dd082e 0x25a107c3150622 0x5cc2e6409785e6) (w 0x5fc0b3441781c6 0xcc427782dc8ba7 0xdc412d824e89df 0xf3c1df45d586ee))) (q (q (w 0x52c02741a38346 0x1212027c0c70192 0x2cc0aa40d981b2 0x1c400445d7823a) (w 0xadc118822a8bb3 0xa441e245db857a 0x5e42e8859a8bbb 0x17461cc816682f3)) (q (w 0xda2205c40b0395 0x98c18e444b8896 0x177e1f583e9063b 0x16ca204c40902a5) (w 0x5341ca45e1831a 0x56620581588bc7 0x16f2205c1730b35 0xf2c22245bd8a0a))))))) (q (q (q (q (q (q (w 0xdc412d8376888b 0x179602a847484b7 0x11e21d0c2770741 0x78c24545e784f6) (w 0xd1c05e83228917 0x178c0ea45e98682 0x4e22f1c25b06e2 0xe640b245eb8282)) (q (w 0xecc13083928bdb 0x5040e94261875e 0x8c04a439383ae 0xbc4179848c8047) (w 0x16be2d783a4891b 0xa2a2f7c2770669 0x9fc1d942238446 0x9ae122826a8be3))) (q (q (w 0xcd20e2c10d0389 0xe6c2ea45f384f2 0x122417d84b88beb 0xe5c1a64489891a) (w 0xd0c29583228bef 0x17e61e583e88a57 0x17d220ec4670839 0x884191412f825e)) (q (w 0x122428445f5843e 0x14261bd84988913 0xa0614082870449 0xfbc009801902d1) (w 0x17ee0e181bf0bb2 0xf5c1ec823d0ad9 0xbae05382ea8bfb 0x4e2111c2210445)))) (q (q (q (w 0x41209cc169006a 0x2522ffc18f032a 0xec0564601804e 0xf440f783e88c07) (w 0xe041a681a283df 0x9fc1a041ef83de 0x18161ae83d68703 0x1812303c2b10385)) (q (w 0x182608286058796 0x172c08241ef83de 0xc3c1f345cb8b3e 0xe2c2c943e78a42) (w 0xef2306c5610c17 0x14dc1d8828d0bee 0x124c04b80db02da 0x2741c583e903ee))) (q (q (w 0xa8c24a8485044a 0xbbc1828317098a 0x4141f384970c1a 0x12441ae835b07a6) (w 0x25e2e582bf03de 0x25e04b859d0c11 0x8920f7c2450929 0xbc424a42898512)) (q (w 0x81408182068717 0xbec26e83e2840b 0xd8c1d585d0840f 0x7ec10a43ab8472) (w 0xd40b243e782f6 0x14de1cd83f089bb 0x12722e5c22b0571 0x6e408283e7040e))))) (q (q (q (q (w 0x412103c3c703b2 0x18260fc85d183ea 0x134a306c08b0131 0x13740b441318262) (w 0x9b42b1849882d3 0x179413c84d102aa 0x412268c48f08ea 0x16f2269c193031a)) (q (w 0xf6c13083d7054a 0x9861ae826089bb 0x158e15a823307b5 0x16f623a80e3092d) (w 0x1ec0cd83c70375 0x119c05c81cd07c6 0x1ee0ef83f309e2 0x124a05cc32b0985))) (q (q (w 0x2440e241bb8b7a 0x4c61cd8130838b 0x9821f9c2d10ac5 0xf4127426181fe) (w 0x2b2261c36f06e2 0x58a056c003000a 0x137c19844f18bd6 0x7dc10a456385f6)) (q (w 0x11fe13c847e8b7b 0x70a127c257049d 0x119c27045eb8026 0x17f40e1460f887e) (w 0x125c07984748c23 0x9ee13b827b01e7 0xf5a309c2450931 0x17f40df461586b2)))) (q (q (q (w 0xe5230bc1a1079e 0x2ba30cc37104b6 0x904014461b80de 0x187e03781d28c3b) (w 0xfc2310c08d0381 0xc5429046238652 0x189e08985828c4b 0x16ca0cfc19f0209)) (q (w 0x60410a462982f6 0x18b614883bc8c57 0xf62307c60f0a75 0x114c28d456f8ade) (w 0x7c40cf445389c2 0x67a0eac1d703aa 0x742317c18b0322 0x640e04631834e))) (q (q (w 0x702319c1a70b06 0x6600c810b033e 0xadc15e82310a3d 0x5600a85ea8463) (w 0x147e11c823707b5 0x17ae30c814906e1 0x7020bbc17708e9 0x15ac09b408f811e)) (q (w 0xabc29a407380e6 0xfc40398133069a 0x45c08483db0562 0x79c0f281050382) (w 0xf1c2c4849680e7 0xf5c06882bf059a 0x125417a821b07b6 0x75c03780090156)))))) (q (q (q (q (q (w 0x12140ec81c100e6 0x42c0f5849d03d2 0x79408281170226 0x1ce0d381bf03ce) (w 0xf601c803d0a31 0xf5a09bc1090385 0xf2c10a83e90752 0x7dc0fd810483d7)) (q (w 0xf5a0f5c1eb05eb 0xd5c13743a98796 0x7ae30281ea86af 0x12122b5c399091d) (w 0x8c4174409d813a 0x1626195829105da 0x1816119823d0171 0x2e611782370171))) (q (q (w 0x146430284030b69 0x18d6148832b05d2 0xe5231bc1750421 0x100422f463984ce) (w 0x6760d7819d0792 0x862200c1a70781 0x1724170463b8316 0x18f613b851a8b93)) (q (w 0xbde17c82f70859 0x84421285070c79 0x6a42ad83c4884b 0x3f607e837e8ab7) (w 0x91e1c1824706e5 0xdfe14683c709e5 0x10ca279c39907e1 0x8f41b141f583ea)))) (q (q (q (w 0xba231fc3d90c7b 0xd6c2f84641864e 0xd1416b82808be3 0xf2c1f542d78686) (w 0x141413182248c87 0xbc41f145058762 0xd1431283468c8b 0x18961ac83a8868b)) (q (w 0x1412323c3970761 0x9142e445058546 0x4fc0a483728c93 0x7740ba84248c97) (w 0xecc1c78590884b 0xa0c14445918762 0x72a2c8c5910513 0x6bc227864d823e))) (q (q (w 0x95414d821d01f6 0x105423383e507c6 0xc842108423045a 0xbc40ee82110b9a) (w 0x72c03481ac835f 0x12403241ad839e 0x5a60b485fa845b 0x101c1d4823d0b75)) (q (w 0x16741e8863e84ab 0xc8615f84068537 0x14fa211c2ef0a75 0x14841a1453f8c4a) (w 0xb5e07882d68b3b 0x155226ec4dd075d 0x4b40ed45bb830e 0x75c0a0820a83b7))))) (q (q (q (q (w 0xafc18945fb83a6 0x18fe17d84848c4b 0x11f613c827708f9 0x14be2d9813f0a5d) (w 0x1560b980550a1d 0x14ea287c1750a71 0x124a221c50f0886 0x9dc2d7453982ea)) (q (w 0xe2c24e45af82ea 0x193e17783328717 0xeec08b84110571 0x188426c83d90386) (w 0x8b2208c2d5011a 0x67c2aa422d831e 0x6de0db81048ca3 0x1600180050169))) (q (q (w 0x2061838081018d 0xc1e0ff83190721 0x7fe1c481ff0bf1 0xe2627e85790011) (w 0x1821c8c3ef0b7d 0xffc04f45bf8082 0x1752000c06b0002 0xe0c2b9406b87de)) (q (w 0x454007409f87de 0x80c0a580c6801f 0x15ce1e585fc87ff 0x175617783790885) (w 0xf5a329c14d06e1 0x6a400446558772 0x46409f81048caf 0x5de0bb849a827f)))) (q (q (q (w 0x21e04680870c41 0x115e223811f08ad 0x196608081030331 0x11d2327c64f07d9) (w 0x6cc2aa40d981b2 0x56608f81588cb7 0xec20f3c1e70209 0x7940f3441d883a)) (q (w 0x1976070848083cf 0x13f430dc61b0381 0x85c07b862f03a6 0x35424244fd842a) (w 0x65c07b40d58902 0xe220cbc217042a 0x18bc1c4c1c10c3e 0xb1c18e461f842a))) (q (q (w 0xf441ec83eb07d2 0x3dc0c58191020a 0x10441958217042a 0x45c303431d865a) (w 0xbd420383a907a3 0x18ea17ac151063a 0x63428a431d81d2 0xfbc183831d071a)) (q (w 0x2f41f6430783fa 0x85c08281490a5e 0x193a05ec1fd042a 0xcb4183814908fa) (w 0x34410b430783fa 0x2cc21784d0863b 0x5241838447087a 0x3a41f78105017a)))))))) (q (q (q (q (q (q (q (w 0x7f410a816d042e 0xc1e15883da817b 0x2f408981190386 0x196205ec1fd042a) (w 0x85407480bd03d6 0x54417a81fd042e 0x124c17a81fd063a 0xbd623e8334817b)) (q (w 0x11fa1f4c32b0929 0xfae19a833105e2 0xe0c1e3859307b1 0x52424c83df0332) (w 0x124426884cf06f2 0x5442f2849d05e2 0x111c059816d07de 0x10fc233843d085e))) (q (q (w 0x6340db85ba87db 0xe2c19941b787b2 0xafc0db847f88fa 0xfb40dbc2db07d6) (w 0x85c06880e907d2 0x18fc29d43ed842a 0x412267c49d0936 0x27424e848500f6)) (q (w 0x133c21f848d0922 0x65c07b818b07d2 0x85c10a80d107da 0x1ee19681510822) (w 0x126c268837904f9 0x2cc1f7815108ea 0xbd4223843d085e 0x6440c981190a9e)))) (q (q (q (w 0x85c10a80d102da 0x3a427e407b80f6 0x10441f482db036e 0x85c03d832d02a2) (w 0x175c0da418b842a 0x41c2af8008832f 0x14bc0ab81a5014a 0x65c269819909f6)) (q (w 0x104430f85e501ee 0x5b410b80b302a2 0x62c223832d042a 0x189c10a418b80f6) (w 0x1ee18e807b0316 0xccc13883b1099d 0x12620c5c48d07de 0xb8408f82430a16))) (q (q (w 0x13b4248809d039e 0x62c223843d07f6 0x51c0a683e9091a 0xfbc32d810503f2) (w 0x79c03d81d902a2 0x182406a418b80f6 0x1ec0a884110316 0x65e074821a8317)) (q (w 0xf441eb41998322 0x191424e41b587b2 0x11fa0dbc43f08ce 0xfac15f83db06ba) (w 0xb6c0da83c7036e 0x62c0ec819907d2 0x1cc10441b580f6 0x62c07f8101036a))))) (q (q (q (q (w 0x37c240407b80f6 0x6640dac47501bf 0x10440c5807b01aa 0x7e4082407b82a2) (w 0x2f403d84928317 0x2f60cc84d680f7 0x70c15e801d0bb5 0x73e14882e8803b)) (q (w 0x85410480bb0182 0x3fc08081930436 0x8540c880f68177 0x3fc0808209042e) (w 0xf6431e83d681ef 0x5340a4821483cf 0x3da0a4c12b06ea 0xc6a07bc191032e))) (q (q (w 0x1784328419184be 0x101c15783bc84fb 0x44c10a42bd8796 0x106a16dc1bf0aaa) (w 0x182432684850ac6 0x684269821503b2 0x12640a885550336 0xb86106807b0aae)) (q (w 0x7641e381b70be5 0x8541eb8475092a 0x64c1ae80f70176 0x83403d832d05c2) (w 0x2ee24e84910126 0x5b40bb81970909 0x126c1bd851b09b6 0xe941a7826e832f)))) (q (q (q (w 0x5de24d81770bca 0x1764112824b0291 0x41400e83f30122 0xf3c1e683bb0772) (w 0x5dc07b81e70aaa 0xcb40cb849902a2 0x1244049820d00f6 0x141c24d8277093a)) (q (w 0x52621e8441085e 0x2ec24d8277066a 0x85c0cc86088177 0x85c07b860882ef) (w 0x37c23a8093065a 0x24c05d80d101aa 0xd741ad85ac8177 0x126c0a4853a81ef))) (q (q (w 0xafc1ed83d901ee 0x544106807b0176 0x526074817681ef 0x3dc1c582910b69) (w 0x1ec05d82bf07b6 0x52423a40bb841a 0x2ec06fc0d501be 0x2740e640bb8126)) (q (w 0x16941fd849501ef 0xe8419a8379088e 0x7f40cd849104ee 0x8f410a81bf03b2) (w 0x9542b98615057e 0x37c1e583a9080e 0x2ec04981eb0936 0x37e13b849a8177)))))) (q (q (q (q (q (w 0x7440e0806f0b41 0x69c319807303a6 0x7d40c540738176 0xd5c0ab40bb8866) (w 0x116c22880b3085e 0x2ec08c821a8293 0x46426b40bb81ce 0x23400e40e781fe)) (q (w 0xa3c08a8086803b 0x45604682b70386 0xb5400e83bb07b1 0x274324401d8aaa) (w 0x120405d84d882af 0x45400e40bb80e6 0x1ec0a880bb05aa 0x760398481041a))) (q (q (w 0x12da039c1330011 0x8ec01440bb89c2 0x1872032c05f00ca 0x53c31c41158236) (w 0x53e1ae85ba8237 0x17c20b4c3ef02d1 0x63c2c841778442 0x63e0a8839c8317)) (q (w 0x51c0f286270209 0x6e40a783d6832f 0xbc4198414f8366 0x6040bd85d08333) (w 0x13220dbc21b042e 0x5ec10a41d383f2 0x14442aa41e783f2 0x11e023826883eb)))) (q (q (q (w 0x23a09cc13902c9 0x56c0e841a5834a 0x23a0adc19f037e 0x1974249408f8352) (w 0x54e29c8152833f 0x7e617885870c89 0x12120fec4090421 0xba2125c49301b6)) (q (w 0xd442184269861a 0x6a414b426f869e 0xb860bf8104852f 0x1d603a80770789) (w 0x11ca03bc2a30a95 0xc6a070c0e301c2 0x4b40eb42f5883e 0x6fc2fa856c863b))) (q (q (w 0x412196c0ed07b6 0x15421abc4f9081e 0x92417243a1879a 0x8ce119822a87a3) (w 0x1592128c3d104a1 0x8bc15a43d1851e 0x13042e784b887d7 0xb7c05d84b487db)) (q (w 0x2ee233843507da 0x4e00b80130575 0x126424284610935 0xd6c1074017892a) (w 0x9fc1a3833d050a 0x88c0c8433d8622 0x6d60da84968323 0x124a197c32f08d9))))) (q (q (q (q (w 0xcc422384290b36 0x9dc19784e087db 0x126424981dd0936 0x10262b583f0865f) (w 0x12120abc11f02ad 0x10e41fd849908e2 0x2742a5828d05be 0x13cc24782ef0bea)) (q (w 0x155c24e84950652 0x15423a440f8652 0x1264249811f03ba 0x3b4075849d00ab) (w 0xe641a3848f01a2 0xc44194833d04fe 0xc4620783290aae 0xcf610f82210635))) (q (q (w 0x19341b4834b05b9 0x13b420a8245023e 0x6bc25d434b8892 0x7742cd84210696) (w 0x120c06e847886d3 0x15424740e181c2 0x6ec02a440f8732 0x10c62d1810480ab)) (q (w 0x98c1d8811902fe 0xa141a6841f0636 0x123c0c881bb081e 0x123a02ac31100aa) (w 0xec40b6818906d2 0x107c18d825f04c6 0xc441cf82ef069a 0xfec0d6428580aa)))) (q (q (q (w 0xb7421084390b32 0x47c1a5817102de 0x125c24c81af048a 0xe642a5848f051a) (w 0xe7c177828507de 0x12540ee8311067a 0x62420841af8926 0xc6c12f82630762)) (q (w 0x125c0cf834d083e 0x15618881af00aa 0xaec04c80110455 0x34424b819f011a) (w 0x6bc19e805507de 0x107421f40558622 0x9e42e6833302da 0x6440ee849708ea))) (q (q (w 0xaa41ec419185de 0x27c142c31b035f 0x41204fc18909e6 0xecc1d8835d070a) (w 0x97c1424369872e 0x6442d185ff06d2 0x6461888055072e 0x125c0cf809f0821)) (q (w 0xc440c881bb00aa 0x104a02ac4950926 0x646142809f84be 0x123a142c5a309a5) (w 0xa1404f8399003a 0x125c1a6841f0636 0x6421b4c0550622 0xda41cb8055050a))))))) (q (q (q (q (q (q (w 0xd3417a40558622 0x15424e4191813e 0x10bc113826a80ab 0x13841468465056a) (w 0x14ea113c27707fa 0x147c1a34285887e 0xc4619483f285eb 0xa3424c83fd0935)) (q (w 0xbbc00b820f0622 0xdfc1ec401780aa 0xbbc2fa809d0aca 0x166c06882f486d3) (w 0x5141cd848f02ea 0xedc16e849b0486 0x10a42768311051a 0xf1c1f1846f08ca))) (q (q (w 0x83c19482ef07b2 0x15400b83690926 0xc460ee8492802f 0xd4c1b34017802e) (w 0x1194217844904d6 0x126c270837b04ee 0xd4e24b8499048a 0x54c0ba83510749)) (q (w 0xe6c08e8277091e 0x5141ba849b092e 0x18840cf4153876e 0xee424d84970a76) (w 0x54c2a583ef028a 0x964059850709be 0x11bc235846d04c6 0xf1c15483e30636)))) (q (q (q (w 0x15400b8353067a 0xc4424983d905de 0x2ce0ec8216802f 0x126a0a2c61305b9) (w 0x119c1ef81538a12 0x125c23e8333087e 0x83a188c0d101d2 0x121217ac0ed05ea)) (q (w 0xca417a836903be 0x54c28e41df802e 0x34424d849704f6 0x1264059822684f7) (w 0x2ce13d849b092e 0x123c113c01d092d 0x2cc1b7839b04f7 0x2ce1ec854b076e))) (q (q (w 0xf6a17ac5250435 0xc4417a835186c6 0x8621a9c3d9078e 0x79c27b42198c96) (w 0xd9e06081bf05b6 0xbd408286090431 0xdbc1dc83ef06ce 0x96405983ef06a6)) (q (w 0x6bc11283cf04c6 0x77c18f833d07b2 0x125400b805505de 0x1560098568802f) (w 0x123a059c39b091d 0x5c24e41af838a 0x77e29b848e802f 0x125a10cc2cd002d))))) (q (q (q (q (w 0xfe4326432f865e 0xefc146819b05ba 0x11941f183c7077a 0x12ec0ee82450696) (w 0x5121a5c409095a 0xed41e983bd051a 0xfb421e816d09da 0xafc1a5819f0662)) (q (w 0xd34197849505de 0x98c12f82bf05de 0xb5410c82a30636 0xe5c2824145802e) (w 0xdcc0ba80b28697 0x4f40d6811d01fa 0x16640d883e50222 0x10fc21483fb08ce))) (q (q (w 0xd941988313088e 0x964131825303ba 0x67c24982ef057e 0xb540a280b3892e) (w 0x5c15182190636 0x414060862a81fb 0x149c2ae81e7036e 0xc7c00e848f07e2)) (q (w 0x3f607e8219092e 0xeb209ec01d03bd 0x13e410d41458b62 0x1ec1e3848f0622) (w 0x125c1a683bd0aba 0x514197820d063e 0x1314151831b04c6 0xbbc15f83ef055a)))) (q (q (q (w 0x51600b80fd066e 0x18420dbc1a10209 0x8360e081df8772 0xc6c0a282d50165) (w 0x5c15180fd066e 0x137c19884968167 0x123c2f28155081a 0xd2c0da816d030e)) (q (w 0x83415f82ef0b0a 0xdbc1b9811d0166 0x100c13182d5028a 0xc7c19e831b098a) (w 0x3f41f783370562 0x5e24e80170546 0x2ce14380f1068d 0x125a078c22908b1))) (q (q (w 0x22404a40fd8496 0x87c2e1409580fa 0x556048858e828b 0xc3a106c407002d) (w 0x133416f42198596 0x111c1fd809d01ee 0x101204ec43d09da 0xaf40e140f7855a)) (q (w 0x2741984229869a 0xb3415f849701aa 0x12540ec82d50796 0x5c1e582a30bbe) (w 0xc5c10682cd05de 0x5e00b820d05a2 0x124c24080d30909 0xca414f857681a7)))))) (q (q (q (q (q (w 0x13b4232856e841b 0x127c12281e305ba 0x128425284a9090e 0x99408a83b48497) (w 0x3d405780330bfe 0x18842fd85670122 0x68c1918263034e 0x159414682950496)) (q (w 0xf44295827f069a 0xca41778017059a 0x9f2125c5f5063e 0x13cc24883db06ba) (w 0xb3419480170496 0x3fc1a8424b863e 0x2bc01c81d10416 0xf3c16684910bf6))) (q (q (w 0xa5416683d90776 0xc7c2fa80170aca 0xeec19642538496 0x14ac12983d90aca) (w 0xca42fa824b0742 0x155c125c31f059a 0x18da129c31f0652 0x9960f1849b0afa)) (q (w 0x2be09980af0bf5 0x121c24f82650951 0x34400b82ef015e 0xdd41cd832d091e) (w 0xf3c1dd83b706de 0x98c12983d9078e 0xa5429183230a56 0xb341258565041a)))) (q (q (q (w 0x2be2fa831f0652 0x13ca106c1db0b8d 0x14c000424b8652 0x9b416e85cf0056) (w 0xccc21e842f09da 0x22000c24504f2 0x16dc01c802b8142 0x38c00040538c62)) (q (w 0x128c04f818908ee 0x129424f824b0636 0x2bc05b801705de 0x61cc834d083e) (w 0xc6c04f818305c1 0x427981a30652 0x61a6841f0732 0x16da05bc0170921))) (q (q (w 0x9fc27385e90182 0xca418a82cd041e 0x169c2cf85b881c7 0x2dc0c1c1a70a6a) (w 0xb82000c34d0002 0xe641d6809f06ba 0xc6c0c1826304be 0x425081a301c6)) (q (w 0x2bc00b834d083e 0xe6419481908003 0xd1a071c4f3030e 0xca416680ed04fe) (w 0x60c00e84a28307 0x153413e4183891e 0xd3420f818303d2 0x4057801701c6))))) (q (q (q (q (w 0x38e15985288003 0xae0ed802b0419 0x220c1c1530885 0x2fc0eb812d825a) (w 0x16ac0d381c500a6 0x159a0c4c34d0ab6 0x14d40c481918566 0x5c05780010922)) (q (w 0x69c16d4001869a 0x1de14f80768313 0x68e14f82a90801 0x14c05f85410011) (w 0x83c22e8155016e 0x40578329059a 0x152c1db83d880a7 0x2440398374838b))) (q (q (w 0x7162b381c508ba 0xdb431880bf0a59 0x2bc1f881c50b52 0xc6c12c8263067a) (w 0x2be00080530346 0xdcc31981a500e5 0x98c12c80af07de 0x14c05b81a30636)) (q (w 0x35c23a40018002 0x7bc24c4053890a 0x2be166840680e7 0x13ba05bc593080d) (w 0xd341de828d0642 0xf2c177848701b6 0x12842528245093e 0x5c00080af0946)))) (q (q (q (w 0x2fc18c80b6817f 0x86420340bf8002 0xf640ba862481af 0x177c0ec8557094e) (w 0x128c0a280db00ee 0xf2c177848701ae 0x14dc2478017093e 0x10c206bc001017e)) (q (w 0x7fc18b85930a62 0x80206dc3cb0632 0xab42ef850b0ae2 0x5141ec82a30806) (w 0x36c06b83ef0652 0x2fe00083cb017e 0x69c20085a7080d 0x4c41a640d78796))) (q (q (w 0x18440c082bd0a66 0x7dc0fd848f020a 0x128c13185f9003a 0x7ac1ec82190b26) (w 0x41e580d7017e 0x5e17e8001802e 0xaac1e1806d0105 0x20e1e683d880db)) (q (w 0x125424c81570921 0x35e0f183e2817f 0x10b206dc041018d 0x188a098c2c10586) (w 0x159415083d5074e 0xe3c023414584fe 0x55e1cc85d2808f 0x13720d1c0a903a9))))))))) (q (q (q (q (q (q (q (q (w 0xd742cf83af0c16 0x8fc01441a581fe 0x1ee03d84ac8053 0x130a0e2c309080d) (w 0x5a20eac36f04ae 0x49432941698212 0x56c10a41d787de 0x56e0f286290c56)) (q (w 0xd0a059c2d90165 0x180c17441db85fa 0x5c2a941e985ca 0x7de0dc85fc83df) (w 0x65e10b81970435 0x7ee31b83f70a1d 0x18a0ffc0e50c01 0x125a100c1150756))) (q (q (w 0x13a4322420d833e 0x15fc24e42198422 0x167211fc4990936 0x916107846901d6) (w 0x126c24b85af0925 0x125a125c4970716 0x5d410c42538716 0x125c249849d092a)) (q (w 0x122c25642578936 0x11f42f384bc84b3 0x1274129818284bf 0x60e24d84970926) (w 0x98e05580a50911 0xfbc09985130bc5 0xc02180648267 0x996194807a80cb)))) (q (q (q (w 0x56e0ad81090209 0x45c183426d821e 0x13ec0e0857904da 0x2136c1a7037e) (w 0x5a213ec3ef0aea 0x3620c0c1050302 0x74c068821b030a 0xec406f40d981a2)) (q (w 0xfa20e9c3ef04e2 0x74c1998207013a 0x7640f3817b01fe 0x127424882fb029a) (w 0x3640f3848507ce 0x125c0bd826d042a 0x5ee0d081c081b3 0x5ee0bd82b30ae1))) (q (q (w 0x3660bd80d90301 0x44c303418184f6 0x41408481388343 0x86c0a381b68273) (w 0x74e0df8543042e 0x6fa0f3c501042d 0x56e31481a702b6 0x124c12b865d092d)) (q (w 0x8942c98154840f 0x42e085858284af 0x124a134c26901f9 0xcac263405380a6) (w 0xa7e1e583bc84db 0x3c2123c397048d 0x3fc03240f1843e 0x21e16a808680cb))))) (q (q (q (q (w 0xc7203bc22100ed 0x42411440ab8156 0x87e1f38537020a 0xdac2b085a50001) (w 0xfc411e839d057a 0x8860e184070752 0x51c08281f703cd 0xbd20fbc2170436)) (q (w 0x39a0fbc1f7059a 0xf6c11c83630c2e 0x7bc30285f481cf 0xb341ed80e70aa6) (w 0x412073c1f701da 0x7962d9821503ca 0x56e073815b0311 0x45c0c4c2cd07b5))) (q (q (w 0x160c0ad821303ca 0x2be05781f701ce 0x2bc0c085730441 0x2bc2de8181043e) (w 0x2bc13d40e784aa 0x2bc06c8536822f 0x13c410a415b822e 0x160c00a815b09f2)) (q (w 0x1c400481170c2e 0x22038c1bf0386 0xd34038810d0ab6 0x2bc06c8537022e) (w 0x2bc24b4071822e 0x89418585c081b3 0xfcc12884f9011a 0x185c14885c50bb6)))) (q (q (q (w 0xd340388003015e 0x12641a7826a822f 0x10bc283813d047e 0x1254199843d0882) (w 0x45a0adc0e70716 0x56c00e848f027a 0x2bc0c080d908fa 0x123c00e80f281b3)) (q (w 0x45e06c819700ba 0x45c084818503c9 0xfa08bc0d90b06 0x18c26284cb04da) (w 0x10c10083db0052 0xd5c08283cd02c2 0xc2fe81090372 0x8540388057022e))) (q (q (w 0x61410d80ef01d2 0x48c104402981b2 0x3a4014850102c6 0x61402b82150436) (w 0x45c06c807101ce 0x17407981d28053 0x40407f80bc807f 0x7401f810f0a8a)) (q (w 0x36408b8029091e 0x76038800301ce 0x57408981b906ad 0xc2fe854502be) (w 0xbd416a81b48007 0xc0e981e7020a 0x34410b821b028e 0xe03880af003a)))))) (q (q (q (q (q (w 0xc0c68193036d 0x6041138408803b 0x20c13f40298006 0xb340a281ee807f) (w 0xc1cc818702ee 0x53c08240438052 0x85c272821b028e 0x61c0fa405d8006)) (q (w 0xec200ec01d0006 0x7ba038c3ef0676 0x5341da808386b6 0x6cc07681a70412) (w 0x17400e821503d6 0xfc2057c0030052 0x2bc19f83db074e 0x69c104814d00e2))) (q (q (w 0x8540f581b301da 0xc014805d003a 0x1c60c4802880bb 0xd7408281b90aa1) (w 0x854014800300e2 0x10c2aa4003803a 0xe02e800301fe 0x51c1d882cd007d)) (q (w 0x102c23a401d829a 0x1054210849d0053 0x31c04d8491039a 0x3842aa819b01f2) (w 0x123c001807b0822 0x2141448225013e 0x7641e683f10822 0x5340a383b10296)))) (q (q (q (w 0x40c0d4801d040a 0x7600180ff0aaa 0x132a01fc2ad0779 0xfc1a68373058e) (w 0x2d40198064807f 0xb2414582a7018e 0x13140a58147044a 0xc06881bb0506)) (q (w 0x127c22b81988087 0x12c425584ad095e 0x8440b9847880bb 0x105426f8421066a) (w 0x105c25a40658836 0x1934260847b0976 0x12840b983a280e3 0x1c425184a908ee))) (q (q (w 0xfc1f8406580ca 0x5340a383b10282 0x16e41ad801d07b2 0xe9c041401d81fe) (w 0x24408a403f803a 0x8b400780e50386 0x51c02885e500c6 0xd54225400f8296)) (q (w 0x193408f81590832 0x1274014849280a3 0x11c1124029836a 0x18c005805b0182) (w 0x24404681150052 0x41c12184210386 0x19340ac8051082a 0x17dc2e281470922))))) (q (q (q (q (w 0xc102803f001e 0x741d385b9091e 0x3fc2aa819b06b6 0xe5c24c81d90296) (w 0x19402e400b803a 0x131414482e50086 0x8dc13882bf03b2 0x66c00182050996)) (q (w 0x6a41ed82a5076a 0x51c1d7839707de 0xf5c1dd848f029a 0x3fc00585b90aaa) (w 0x2e00583db059a 0x15841ad83050001 0x2e0a6800b0752 0x504265837301ed))) (q (q (w 0xec427983af07a6 0x3e0a681470732 0x88c1e080570cad 0x13cc19c800f053a) (w 0xe641d783d30762 0x17b4086814d028e 0x51c005814102ae 0x761448058801f)) (q (w 0xa615c81bd0789 0x4341ec83cd0039 0xa41598558803b 0x13541a683d909e6) (w 0x4340078463003a 0xec40a081570bda 0x51c0a6800b0732 0x124428180be8017)))) (q (q (q (w 0xc13283290912 0xe3404b400f8656 0x14ec24d801d8ac2 0x14fc24d4029892e) (w 0x190c1bc814d012e 0xa422085070ac2 0x125424b848505e6 0xab420084908053)) (q (w 0x7e41e383d9013a 0xca424b82f30332 0x124c0f1832b092a 0x35a01fc4850006) (w 0x10e21f84670b02 0xd3414783cd00d9 0x11d408283910316 0x126c13882790b3e))) (q (q (w 0x168c021853b0666 0xc249803f057e 0xa424e82f307de 0x125c24280d504fa) (w 0xa619584950652 0x5fc1d8824f06e5 0xfe1c2812509aa 0x130a021c133025d)) (q (w 0x17ac0b34047872a 0x4fc1d640518a2e 0x96c1c181d50762 0x34406480d280b3) (w 0x2c401680ce80b7 0xffc064402d816a 0x12742e6849280bb 0x67a031c4950922))))))) (q (q (q (q (q (q (w 0x19624b80d10436 0x12e025811b0985 0xfbc133825d06dd 0x1c62c983da80db) (w 0x24094810b0209 0xa2041c13300d6 0x1b42898097819a 0xfbc02381350406)) (q (w 0x1044042800304fa 0xcac2e2855b0106 0x50c05a8096808f 0x9f402381410256) (w 0x156c0418411010a 0x25a023c32b0b8a 0xdc42898031029a 0x11c30c806b06ee))) (q (q (w 0xcac1f78411010a 0xc62ad85c504fa 0x80a023c5130169 0x12c066406d83ae) (w 0x214014805d01f2 0x11c2e2827d0652 0x10c03683ef0ab6 0x10e00180310656)) (q (w 0x414092805100d5 0xc4021808d026e 0x1c2018c32b07de 0x4142e2822506be) (w 0xfbc02c84c3070a 0x167a018c32b0062 0xfbc13080438342 0x123c0328182808f)))) (q (q (q (w 0x160c0e18139011a 0xc194832b07de 0x12e018804701fe 0xb6068802d00b5) (w 0x9f419582030306 0xc194848f0822 0x1440c8853480a3 0x156c0848411010a)) (q (w 0x1714018804701fe 0x1460718534808f 0xac41ed81190095 0x11e02381c3008e) (w 0xca407c805d001d 0x2d2007c00304fa 0x60c24740338066 0xcc07c816b0316))) (q (q (w 0x33406780b50072 0xb6001802d07de 0x13407c80b5009d 0x123a01cc049008a) (w 0x51c0a08165040e 0xe401681d90016 0xc413e832907de 0x21402880030656)) (q (w 0xf1c02381050ab6 0x2342e282b3077a 0x70c04680290386 0x6f415983c48017) (w 0x9041dd85ca805b 0x21c31082d509b2 0x1044086802d0b8a 0xa601484f50016))))) (q (q (q (q (w 0x13641dd82330571 0x43427a862105aa 0x116005802d0822 0x33c02e803308a9) (w 0x33409180b48093 0x22025c45502ce 0x5f4025404d80ae 0x12407c804d0072)) (q (w 0xe60018039021a 0x62c02e80d10305 0x123c0878005001e 0xcac1f781050072) (w 0xc194803104fa 0x214014800b008e 0x159c2ad85c5008a 0x101a002c00b005a))) (q (q (w 0x16002829f055a 0x190c2b0814d0209 0x34406580fc8017 0xa61a68004801f) (w 0x7c4285803b0c35 0xcac1f7812903a2 0xd3408281a70726 0x5342b0402d800a)) (q (w 0x13ba018c27d0c86 0xdcc1e482430532 0x6b41fa811d08be 0xe408880628073) (w 0xf1c1bc83d9057e 0x16640d883e307ca 0x10fc21483fb08ce 0x77424a8333088e)))) (q (q (q (w 0xe62488493093a 0x37c13c839108e9 0x125c129803904e2 0x83409d83ef069a) (w 0xc619580310652 0x188201cc1a90c41 0xd3401f808d03be 0xc41f7832b0822)) (q (w 0x14082802d0006 0xc61648094805b 0x158429e85310b2d 0xee016827d0796) (w 0x5a40df81190ca9 0x16002802d0212 0xb41f780430349 0x69c15881c0805b))) (q (q (w 0xd640ba806307b6 0x125c12580df0936 0xec194807b0656 0x1044247820d005a) (w 0xc0148329000a 0x22403c400582f6 0xb60ee85468053 0xf6a01dc24d0b15)) (q (w 0x1bc004403f8a42 0x6c12682b705d2 0x6e002826d0522 0xcc419a827505ed) (w 0xd1414382448087 0x11e15f8198808b 0xbf2024c5190001 0x2cc0ed404b8166)))))) (q (q (q (q (q (w 0x154c12f404d864e 0xb341a3404f84e2 0x15e1f5854a80a3 0x15a02cc0eb0089) (w 0xca41a08381051e 0x165400b4057859a 0x15ba00bc2cd00ae 0xc0c000405783ba)) (q (w 0x18e180864080b7 0xb3c026800105ad 0x34c02980d10652 0x374240404d81fa) (w 0x12c16b406588ea 0x1ae080829a8097 0xd0a036c1470405 0x18c134406f859e))) (q (q (w 0x1e607280da80c7 0x160a03dc163091d 0x400e40198032 0x11e0238056803b) (w 0x16202bc2810aa5 0x18cc21b40598652 0x19603284928107 0x76425f802b04b1)) (q (w 0x12e193804a8057 0x1662042c0890461 0xa2043c2f109c6 0x20c2964095852a) (w 0x52413783a48107 0x2760d38388812f 0x22c04fc01f0131 0xb4c0458022815f)))) (q (q (q (w 0x2c602c80648047 0x4c03040b381a6 0x34400280548027 0xd24078820e80ab) (w 0x34400280550376 0x8400940558006 0x8340328349041e 0xc068800500aa)) (q (w 0xd240aa820e8027 0xc0688005041a 0x83c06180228043 0x27c0dd40238692) (w 0x4c010808b0046 0x14a009c00301a2 0x34400980d3015e 0x832009c2d50006))) (q (q (w 0xc00980d30162 0xb3c10783428027 0x1403281bb00a6 0x4c11d800301a2) (w 0xa0416282ba8043 0x34010801f041a 0x4c00180050022 0x34c0228064801b)) (q (w 0x4e00180b28023 0x4c04582cf0131 0x1832009c00d01a2 0x344001820d001a) (w 0x4c10682d50026 0x28c173400d8006 0x22009c0050526 0x34002801305d6))))) (q (q (q (q (w 0x122009c00301fa 0x3f40068009014e 0x7fa00fc0130006 0x22403e858d0592) (w 0x834009830b003e 0x4e00181bb01fa 0xa4c05180630939 0x7e00180fd000a)) (q (w 0x2418680a7039d 0x34002801f093a 0x1b200fc00301fa 0x10403c80cb00fe) (w 0x8417182b48043 0x9c030805f045e 0x92404082c9044a 0x3440028041006e))) (q (q (w 0xc0dd80fd041a 0x9c018402387ba 0x172018c30b0b1a 0xa401880c90366) (w 0x8c004807d0526 0x3f4106800d01a2 0x13ac1ee80030376 0xc07e8013003e)) (q (w 0x3440374013801a 0x2c400980050606 0x14a00fc0130006 0x7c00180d30096) (w 0x16c1a140138026 0xc02c804c803f 0xb3c068801e8047 0x8c002806500a6)))) (q (q (q (w 0x3411540238006 0xb541064029845e 0x1132018c0230006 0x8c018820d000a) (w 0x142011c0290006 0xcc0104029800a 0x8ac11a806700c2 0x24020808d0576)) (q (w 0x1400084070072 0x6ec07e8013001a 0x8c014820d05aa 0x16fa009c00301a2) (w 0x2401380b9006e 0x146417680850b1a 0x140548291039e 0x3f4106800d01a2))) (q (q (w 0x8600980030376 0x6ac050807d0129 0x834009800d0012 0x1502006c00301fa) (w 0xc07e800d014a 0x20c07e40238026 0x312013c0030026 0x1272014c07f03da)) (q (w 0x7640f9825308a6 0x9c424d8001001e 0xbc030816d032a 0x49c01a8105004a) (w 0xa401184990042 0x3405281bb0082 0x4c001820d01fa 0x42006c02701a2)))))))) (q (q (q (q (q (q (w 0x3406880050126 0x164006400f8006 0x7a008c003009a 0x440298005059e) (w 0x344006800f0902 0xe1c2b0400d8006 0x46090848e801f 0x13ca009c57b0331)) (q (w 0x1429b401f800a 0x8e00285568043 0x9613982f90665 0x71c1fa81310085) (w 0x141f84025804a 0x86010848e804f 0x6a014c0250b31 0x17bc29d82bf05de))) (q (q (w 0x91c03b83248037 0x1c01e803b03d2 0x2da003c0050522 0xabc0e1400f801e) (w 0x101c005829f0212 0xf1c04d83e08017 0xf141de82e90336 0xbb4038402f800a)) (q (w 0xc600282910c6a 0x113a019c0050855 0x16d201ac21d01f6 0x142954037800a) (w 0x1600282568073 0x123a01dc109091d 0x149c247403d821a 0x10e0a885b88083)))) (q (q (q (w 0x123a00fc01f091d 0x54420840458156 0x12e096848e8093 0x123a015c02b091d) (w 0x714000400b8016 0x1194023400f801e 0x11e20d841509be 0xde426f84230ac1)) (q (w 0x13631b81fb084e 0x76432185d50bf1 0x124c24b849b009a 0x760e2801c809b) (w 0x6a028c0030925 0x1734213849509be 0x5d4026849d0b36 0x124424d849704ee))) (q (q (w 0x6e001802100a2 0x1ac005862d0001 0x1061e580270082 0x774148834d005d) (w 0x77430782ef04a6 0x1264020849d02a6 0x1244249849b092e 0x1272017c01b0006)) (q (w 0x125c24c8425009a 0xbc24884930936 0x9a00dc0030036 0xdc01f402f831e) (w 0x6c166829105fe 0xe840008056806f 0x11d40bc8498807f 0x13c24e80510922))))) (q (q (q (q (w 0x1574000803f0016 0xdc00d8021069a 0x179404b400b8936 0x5d4000803f009e) (w 0x6c01b80510936 0x7c000c00d0016 0x6e02484808017 0x1624019830b0159)) (q (w 0x1c0048091000a 0x23c29e8001003a 0x5c401440058522 0x78426f842102de) (w 0x72c04d841b082a 0x177408f819b0062 0x6c002834d0932 0x7424e81dd0016))) (q (q (w 0x124c2488001092e 0x9cc01a40058006 0x152428682c30582 0x1e0ee8013010e) (w 0xb0c160837d0439 0x5bc189802d0432 0xa24323402983ba 0xf9423a816d06f2)) (q (w 0x10a4233840b0b36 0xa40128447087e 0xd9400381c9038e 0x672003c1dd073e) (w 0x774009850d0582 0x71c01481ac8027 0x172403480130392 0x1264039811f0c9a)))) (q (q (q (w 0x12541c58047000e 0x14f424e81dd000a 0x124c2488497003a 0x4005801b0006) (w 0x60068001002e 0x440004005834e 0x2e29a8000800f 0x2008c0430001)) (q (w 0x18c40004013888a 0x962c180008037 0x2014c52d0001 0x114000402d8346) (w 0xce13180008063 0x201ac04b0001 0x20c00040198032 0xae0158000806f))) (q (q (w 0x92000c09d0001 0xa5c01a403b8076 0x841a680070032 0xf400a807a8083) (w 0x82c00ac009028e 0xa5c00d855d0062 0x10401680050026 0xc010834d0076)) (q (w 0x1c00c80348027 0x122405d82848033 0x6c01b809b03b2 0x23c14680190052) (w 0x841a684ff0016 0x7c24d80050026 0xa401983fc805b 0xa3400380090056)))))) (q (q (q (w 0x41424e808f035e 0x12ec2ae84ff0016 0xb42598021069a 0x1401d80030026) (w 0x1e006801f0936 0xa4004c08f0031 0x4e00a801a801b 0x188401f80f50071)) (q (w 0x82c0098031059a 0x13fc21d803700ea 0xd34001801b0aba 0x24003800d0042) (w 0xd842b64007800a 0x7f2004c3db004a 0x82c0ba8037023a 0x3fc08381d90936))) (q (q (w 0x9400080230202 0x1c10684930022 0xb34004400d801e 0x3401180070022) (w 0x1c00e804c8013 0x764000400d841a 0x1c0a9849b03f6 0xafc2cf80108003)) (q (w 0x1254129807309de 0x17dc00585dd051a 0x40028007004e 0x34249849d092e) (w 0xba000c009041a 0x40048007002e 0x286210006 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2550660 : (runProg 5 (evenMask 217) (s2550660,get4 s2550660 0) p2550660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h15 h39 h59 h79 h92 h95 h115 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u51 := (R (R (R Z3975 u15 15) u79 79) u115 115)
  have u60 := (R u63 (R u59 (R u51 Z3023 51) 59) 63)
  have u57 := (R u63 (R u59 (R u51 Z3029 51) 59) 63)
  have u43 := (R u63 (R u59 (R u51 Z3035 51) 59) 63)
  have u27 := (R u63 (R u59 (R u51 Z3036 51) 59) 63)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u107 := (R (R (R Z3970 u15 15) u43 43) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have u124 := (R (R (R Z3979 u15 15) u60 60) u79 79)
  have good : Claims4 f s2550660 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1547,Z3452,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z498,Z2052,(R (R Z3919 u15 15) u79 79),Z498⟩,⟨(R u82 Z907 82),Z2358,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1213,Z2781,Z1213,Z1213⟩⟩,⟨⟨Z174,(R u98 Z1736 98),Z3614,Z174⟩,⟨Z650,(R u98 Z2151 98),Z4055,Z650⟩,⟨Z1051,Z2379,Z1051,Z1051⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2880 u55 55) u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z275,(R u98 Z1841 98),Z3761,Z275⟩,⟨Z713,Z2236,Z4161,Z713⟩,⟨(R u82 Z1107 82),(R Z2482 u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R u121 Z2961 121) u123 123) u125 125),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z401,(R u98 Z1943 98),Z3854,Z401⟩,⟨Z796,(R (R Z2300 u47 47) u61 61),Z796,Z796⟩,⟨Z1168,(R u124 Z2693 124),Z1168,Z1168⟩,⟨Z1513,(R (R Z3199 u61 61) u64 64),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1551,Z3536,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u107 Z542 107),Z2056,Z3951,(R u107 Z542 107)⟩,⟨(R u91 Z948 91),Z2363,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1218,Z2788,Z1218,Z1218⟩⟩,⟨⟨(R Z191 u66 66),(R u107 Z1781 107),Z3619,(R Z191 u66 66)⟩,⟨Z654,(R u98 Z2160 98),Z4064,Z654⟩,⟨Z1058,(R u127 (R u107 Z2414 107) 127),Z1058,Z1058⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2898,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z287,Z1887,Z3801,Z287⟩,⟨Z720,(R u107 Z2253 107),Z720,Z720⟩,⟨(R u82 Z1115 82),(R Z2487 u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1411,(R (R (R Z2989 u50 50) u57 57) u60 60),Z1411,Z1411⟩⟩,⟨⟨(R u1 Z423 1),Z1955,Z3875,(R u1 Z423 1)⟩,⟨Z817,(R Z2325 u125 125),Z817,Z817⟩,⟨(R Z1180 u95 95),(R (R Z2726 u55 55) u61 61),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1529,(R (R Z3225 u125 125) u128 128),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1630 u31 31) u64 64),Z3553,(R u65 Z118 65)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u121 (R u107 Z2102 107) 121),(R (R Z3965 u15 15) u79 79),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u18 Z981 18),Z2368,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1225,Z2799,Z1225,Z1225⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1827 98),Z3686,(R u65 Z227 65)⟩,⟨(R Z667 u79 79),(R u107 Z2203 107),Z4078,(R Z667 u79 79)⟩,⟨Z1065,(R (R Z2458 u47 47) u64 64),Z1065,Z1065⟩,⟨(R u18 Z1303 18),(R Z2909 u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z300,(R (R Z1901 u97 97) u103 103),Z3826,Z300⟩,⟨Z777,(R u124 (R u107 Z2257 107) 124),Z777,Z777⟩,⟨Z1129,(R u59 (R u51 Z2603 51) 59),Z1129,Z1129⟩,⟨(R (R Z1495 u95 95) u125 125),(R u124 Z3004 124),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z2011,Z3881,(R u65 Z446 65)⟩,⟨Z821,Z2332,Z821,Z821⟩,⟨Z1187,(R Z2748 u125 125),Z1187,Z1187⟩,⟨Z1534,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1656 u95 95) u128 128),Z3594,(R u65 Z128 65)⟩,⟨(R Z616 u92 92),(R u34 Z2125 34),(R (R Z3976 u15 15) u79 79),(R Z616 u92 92)⟩,⟨(R u82 Z1009 82),Z2375,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1231,(R u127 Z2841 127),Z1231,Z1231⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1837 98),Z3741,(R u65 Z237 65)⟩,⟨Z694,(R (R u107 Z2220 107) u123 123),Z4132,Z694⟩,⟨(R Z1074 u81 81),Z2466,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u82 Z1332 82),(R u121 Z2947 121),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1936 98),Z3831,(R (R Z348 u79 79) u103 103)⟩,⟨Z792,Z2267,Z792,Z792⟩,⟨(R (R Z1155 u31 31) u55 55),Z2647,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1500,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z1500,Z1500⟩⟩,⟨⟨Z455,(R u39 Z2020 39),Z3909,Z455⟩,⟨(R Z828 u79 79),Z2343,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1202,Z2753,Z1202,Z1202⟩,⟨Z1540,Z3337,Z1540,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1548,Z3488,(R u65 Z24 65)⟩,⟨(R Z506 u66 66),Z2053,Z3931,(R Z506 u66 66)⟩,⟨(R u82 Z910 82),Z2359,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1215,Z2782,Z1215,Z1215⟩⟩,⟨⟨Z176,(R u98 Z1739 98),Z3615,Z176⟩,⟨Z651,(R u98 Z2154 98),Z4056,Z651⟩,⟨Z1052,Z2380,Z1052,Z1052⟩,⟨(R u121 Z1268 121),(R (R Z2883 u55 55) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z276,Z1852,Z3762,Z276⟩,⟨Z715,Z2241,Z715,Z715⟩,⟨(R u82 Z1108 82),(R Z2484 u128 128),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R u121 Z2962 121) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z402,(R u98 Z1948 98),Z3866,Z402⟩,⟨Z797,Z2307,Z797,Z797⟩,⟨(R Z1176 u95 95),(R (R Z2696 u114 114) u115 115),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1516,(R (R Z3200 u61 61) u64 64),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1552,Z3538,(R u65 Z115 65)⟩,⟨(R u107 Z547 107),(R Z2059 u103 103),Z3952,(R u107 Z547 107)⟩,⟨(R u91 Z951 91),Z2364,(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z1222,Z2793,Z1222,Z1222⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3639,(R u1 Z205 1)⟩,⟨Z664,Z2166,Z4069,Z664⟩,⟨Z1059,(R u127 (R u107 Z2420 107) 127),Z1059,Z1059⟩,⟨(R u121 Z1280 121),Z2904,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z288,Z1888,Z3806,Z288⟩,⟨Z721,(R u107 Z2254 107),Z721,Z721⟩,⟨(R u82 Z1119 82),Z2488,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u124 (R u121 Z2992 121) 124),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3877,(R u1 Z424 1)⟩,⟨Z818,(R Z2326 u125 125),Z818,Z818⟩,⟨(R Z1181 u95 95),Z2727,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1530,(R (R Z3226 u125 125) u128 128),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1646,Z3561,(R u65 Z125 65)⟩,⟨Z565,(R u107 Z2103 107),(R (R Z3966 u15 15) u79 79),Z565⟩,⟨(R u82 Z997 82),Z2369,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1226,(R Z2804 u114 114),Z1226,Z1226⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1828 98),Z3733,(R u65 Z231 65)⟩,⟨(R Z668 u79 79),(R u107 Z2209 107),Z4124,(R Z668 u79 79)⟩,⟨Z1069,(R (R Z2459 u47 47) u64 64),Z1069,Z1069⟩,⟨(R u82 Z1319 82),(R Z2910 u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1905,Z3827,(R u39 Z307 39)⟩,⟨Z789,(R u107 Z2258 107),Z789,Z789⟩,⟨(R (R Z1151 u31 31) u55 55),(R u59 (R u51 Z2608 51) 59),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u124 Z3111 124),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u39 Z2013 39),Z3895,(R u65 Z447 65)⟩,⟨Z823,Z2333,Z823,Z823⟩,⟨Z1190,(R Z2750 u125 125),Z1190,Z1190⟩,⟨Z1536,Z3321,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1657 u92 92) u95 95) u128 128),Z3595,(R u65 Z129 65)⟩,⟨Z618,(R u34 Z2131 34),(R (R Z3977 u15 15) u79 79),Z618⟩,⟨(R u82 Z1012 82),Z2376,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1235,(R u127 Z2847 127),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1838 98),Z3756,(R u65 Z238 65)⟩,⟨Z700,(R (R u107 Z2221 107) u123 123),Z4136,Z700⟩,⟨Z1076,Z2470,Z1076,Z1076⟩,⟨(R Z1337 u92 92),(R u121 Z2948 121),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z1937 98),Z3832,(R (R Z352 u79 79) u103 103)⟩,⟨Z793,Z2276,Z793,Z793⟩,⟨Z1156,(R u124 Z2690 124),Z1156,Z1156⟩,⟨Z1503,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z1503,Z1503⟩⟩,⟨⟨Z459,(R u39 Z2021 39),Z3913,Z459⟩,⟨(R u18 Z894 18),Z2345,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1210,Z2755,Z1210,Z1210⟩,⟨Z1541,Z3339,Z1541,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1549,Z3491,(R u65 Z25 65)⟩,⟨(R Z509 u66 66),Z2054,(R (R Z3940 u15 15) u79 79),(R Z509 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2361,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1216,Z2783,Z1216,Z1216⟩⟩,⟨⟨Z184,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3617,Z184⟩,⟨Z652,(R u98 Z2157 98),Z4060,Z652⟩,⟨Z1053,Z2381,Z1053,Z1053⟩,⟨(R u91 Z1273 91),(R (R Z2884 u55 55) u64 64),(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z281,(R u39 Z1866 39),Z3763,Z281⟩,⟨Z718,(R u107 Z2250 107),Z718,Z718⟩,⟨(R u82 Z1109 82),(R Z2485 u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1949 98),Z3873,Z403⟩,⟨Z814,(R Z2323 u125 125),Z814,Z814⟩,⟨(R Z1177 u95 95),Z2700,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1527,(R (R Z3201 u61 61) u64 64),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1606,Z3542,(R u65 Z116 65)⟩,⟨(R u107 (R u91 Z548 91) 107),Z2064,Z3960,(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z960 91),Z2365,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z1223,Z2794,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1810 34),Z3641,(R u65 Z225 65)⟩,⟨(R Z665 u79 79),(R u107 Z2197 107),Z4070,(R Z665 u79 79)⟩,⟨Z1063,Z2435,Z1063,Z1063⟩,⟨(R u18 Z1290 18),(R Z2906 u128 128),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z293,Z1898,Z3813,Z293⟩,⟨Z722,(R u124 (R u107 Z2255 107) 124),Z722,Z722⟩,⟨(R u82 Z1120 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u124 (R u121 Z2994 121) 124),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3878,(R u65 Z440 65)⟩,⟨Z819,(R Z2328 u125 125),Z819,Z819⟩,⟨Z1182,Z2739,Z1182,Z1182⟩,⟨Z1532,(R (R Z3227 u125 125) u128 128),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3589,(R u65 Z126 65)⟩,⟨Z613,(R u121 (R u107 Z2106 107) 121),(R (R Z3971 u15 15) u79 79),Z613⟩,⟨(R u82 Z999 82),Z2370,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1227,(R Z2805 u114 114),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1829 98),Z3735,(R u65 Z232 65)⟩,⟨(R Z670 u79 79),(R (R u107 Z2217 107) u123 123),Z4128,(R Z670 u79 79)⟩,⟨(R Z1070 u81 81),(R (R Z2460 u47 47) u64 64),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1322 82),(R Z2911 u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u34 Z1917 34),Z3829,(R u39 Z310 39)⟩,⟨Z790,(R u124 (R u107 Z2259 107) 124),Z790,Z790⟩,⟨(R (R Z1153 u31 31) u55 55),(R u59 (R u51 Z2609 51) 59),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u39 Z2016 39),(R (R Z3897 u15 15) u79 79),(R u65 Z449 65)⟩,⟨(R Z824 u79 79),Z2339,(R Z824 u79 79),(R Z824 u79 79)⟩,⟨Z1191,(R Z2751 u125 125),Z1191,Z1191⟩,⟨Z1538,Z3328,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3596,(R u65 Z130 65)⟩,⟨Z628,(R u98 Z2145 98),(R (R Z3980 u15 15) u79 79),Z628⟩,⟨Z1023,Z2377,Z1023,Z1023⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R Z2855 u103 103) u115 115),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1839 98),Z3758,(R u65 Z239 65)⟩,⟨Z701,(R (R u107 Z2222 107) u123 123),Z4137,Z701⟩,⟨(R u18 Z1089 18),Z2476,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u91 Z1381 91),(R (R (R u121 Z2959 121) u123 123) u125 125),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨Z353,(R u98 Z1938 98),Z3848,Z353⟩,⟨Z794,(R (R Z2297 u47 47) u61 61),Z794,Z794⟩,⟨Z1161,(R u124 Z2691 124),Z1161,Z1161⟩,⟨Z1504,Z3177,Z1504,Z1504⟩⟩,⟨⟨Z486,Z2031,Z3914,Z486⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2356,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1211,Z2773,Z1211,Z1211⟩,⟨Z1542,Z3341,Z1542,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1550,Z3496,(R u65 Z28 65)⟩,⟨(R Z510 u66 66),Z2055,Z3945,(R Z510 u66 66)⟩,⟨Z917,Z2362,Z917,Z917⟩,⟨Z1217,Z2787,Z1217,Z1217⟩⟩,⟨⟨Z185,Z1746,Z3618,Z185⟩,⟨Z653,(R u98 Z2158 98),Z4061,Z653⟩,⟨Z1057,(R u127 Z2411 127),Z1057,Z1057⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2891,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z283,Z1886,Z3764,Z283⟩,⟨Z719,(R u124 (R u107 Z2252 107) 124),Z719,Z719⟩,⟨(R u82 Z1113 82),(R Z2486 u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1406,Z2965,Z1406,Z1406⟩⟩,⟨⟨Z405,(R u98 Z1950 98),Z3874,Z405⟩,⟨Z815,Z2324,Z815,Z815⟩,⟨(R Z1179 u95 95),(R (R Z2721 u55 55) u61 61),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1528,(R (R Z3224 u125 125) u128 128),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1629 u31 31) u64 64),Z3543,(R u65 Z117 65)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u121 (R u107 Z2093 107) 121),(R (R Z3963 u15 15) u79 79),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z966 u81 81) u115 115),Z2367,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z1224,Z2795,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1826 98),Z3680,(R u65 Z226 65)⟩,⟨(R Z666 u79 79),(R u107 Z2200 107),Z4074,(R Z666 u79 79)⟩,⟨Z1064,(R (R Z2456 u47 47) u64 64),Z1064,Z1064⟩,⟨(R u18 Z1297 18),(R Z2907 u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1900 u97 97) u103 103),Z3816,(R Z296 u66 66)⟩,⟨Z723,(R u107 Z2256 107),Z723,Z723⟩,⟨(R u82 Z1121 82),(R u59 (R u51 Z2602 51) 59),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u124 (R u121 Z2995 121) 124),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3879,(R u65 Z443 65)⟩,⟨Z820,Z2329,Z820,Z820⟩,⟨Z1184,(R Z2747 u125 125),Z1184,Z1184⟩,⟨Z1533,(R u127 Z3260 127),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1655 u92 92) u95 95) u128 128),Z3591,(R u65 Z127 65)⟩,⟨(R Z615 u92 92),(R u121 Z2109 121),(R (R Z3972 u15 15) u79 79),(R Z615 u92 92)⟩,⟨(R u82 Z1000 82),Z2374,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1228,(R u127 Z2834 127),Z1228,Z1228⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1836 98),Z3739,(R u65 Z233 65)⟩,⟨Z671,(R (R u107 Z2219 107) u123 123),Z4129,Z671⟩,⟨(R Z1072 u81 81),Z2462,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u82 Z1323 82),(R u121 Z2946 121),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z329,(R u98 Z1932 98),Z3830,Z329⟩,⟨Z791,Z2262,Z791,Z791⟩,⟨(R (R Z1154 u31 31) u55 55),(R u59 (R u51 Z2614 51) 59),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u39 Z2019 39),Z3902,(R u65 Z450 65)⟩,⟨(R Z825 u79 79),Z2341,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1192,(R Z2752 u125 125),Z1192,Z1192⟩,⟨Z1539,Z3335,Z1539,Z1539⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1735 98),Z3613,Z172⟩,⟨(R Z639 u15 15),(R u98 Z2148 98),Z4050,(R Z639 u15 15)⟩,⟨Z1038,Z2378,Z1038,Z1038⟩,⟨(R u91 Z1262 91),Z2859,(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z244,(R u98 Z1840 98),Z3759,Z244⟩,⟨Z707,Z2223,Z4140,Z707⟩,⟨(R u82 Z1103 82),Z2479,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R u121 Z2960 121) u123 123) u125 125),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z400,(R u98 Z1942 98),Z3849,Z400⟩,⟨Z795,(R (R Z2299 u47 47) u61 61),Z795,Z795⟩,⟨Z1162,Z2692,Z1162,Z1162⟩,⟨Z1510,(R (R Z3198 u61 61) u64 64),Z1510,Z1510⟩⟩,⟨⟨Z497,Z2051,Z3917,Z497⟩,⟨(R u82 Z906 82),Z2357,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1212,(R Z2776 u50 50),Z1212,Z1212⟩,⟨Z1546,Z3445,Z1546,Z1546⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2550660 ok2550660)
