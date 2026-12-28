import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2569883 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132504104607889) (lf 1794139) (lf 3162439)) (node (lf 1543675923) (lf 136902151184567) (lf 132506789404873) (lf 100065222246416)) (node (lf 1286173) (lf 1581121) (lf 1099011914909499570) (lf 1753174)) (node (lf 102816082665643) (lf 7583965261) (lf 3227907) (lf 102816082665643))) (node (node (lf 11208351879) (lf 133603213615283) (lf 120410617757850) (lf 3375457)) (node (lf 10182981059645553156114) (lf 67623924949019) (lf 1941613) (lf 117657945423896)) (node (lf 106113677861009) (lf 1679561) (lf 2040039) (lf 136354072559706)) (node (lf 11879686315) (lf 120410819158163) (lf 3359007) (lf 11879686315))) (node (node (lf 2885804043) (lf 16443154611) (lf 139103053717661) (lf 3244397)) (node (lf 118207768879251) (lf 35738222026797) (lf 62129722499121) (lf 136349911810076)) (node (lf 10846928735012546469894) (lf 7047094345) (lf 1693419987324829752) (lf 10846928735012546469894)) (node (lf 96768768688294) (lf 16443482325) (lf 3359023) (lf 96768768688294))) (node (node (lf 3154239499) (lf 828762948696850582) (lf 1612345848116297766) (lf 3449251)) (node (lf 6107144219) (lf 139101174472891) (lf 64329148555315) (lf 1523770)) (node (lf 7046897705) (lf 14698504331) (lf 14020088513050675347548) (lf 7046897705)) (node (lf 62126769446953) (lf 1777753) (lf 3506491) (lf 62126769446953)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 67626072694811) (lf 3162451)) (node (lf 3422773267) (lf 136901614280857) (lf 132506789159081) (lf 117657408552976)) (node (lf 103914654638221) (lf 175926222979120) (lf 66528306159669) (lf 1982578)) (node (lf 102816082649227) (lf 12396716465226405969936) (lf 3449251) (lf 102816082649227))) (node (node (lf 7305658333200028598407) (lf 1089971177462849682) (lf 8389369947) (lf 3514795)) (node (lf 1237015) (lf 11585104750433446215706) (lf 1639371844329504812) (lf 133051108442136)) (node (lf 1417385) (lf 1630279) (lf 1990871) (lf 136354877866086)) (node (lf 11879686285) (lf 1089988771796639890) (lf 3490079) (lf 11879686285))) (node (node (lf 10403045515) (lf 16443220149) (lf 193520221225040) (lf 3482023)) (node (lf 118209782145159) (lf 68723570860077) (lf 1657386792527724592) (lf 119858445107246)) (node (lf 127005338443943) (lf 15638012103) (lf 8389615707) (lf 127005338443943)) (node (lf 96218677297294) (lf 1761367) (lf 3522863) (lf 96218677297294))) (node (node (lf 79174434898054) (lf 35737953558569) (lf 15504007335) (lf 3375485)) (node (lf 6107127819) (lf 139100906021037) (lf 13651140117479000129586) (lf 131953878499386)) (node (lf 15637749927) (lf 7315529805) (lf 139104664527069) (lf 15637749927)) (node (lf 106114751783081) (lf 5973401625) (lf 3350935) (lf 106114751783081)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 12765696388194831515674) (lf 3424599)) (node (lf 12013707411) (lf 136901614182553) (lf 1117024664621220008) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 869298094524989600) (lf 139104664576213) (lf 126458199326806)) (node (lf 837765199746654346) (lf 1728595) (lf 3383707) (lf 837765199746654346))) (node (node (lf 110510650499207) (lf 4094074931) (lf 8389369933) (lf 3342691)) (node (lf 5838675991) (lf 102816351084699) (lf 16175177901) (lf 102265050841116)) (node (lf 1368103) (lf 118210990497927) (lf 1761463) (lf 138554572243056)) (node (lf 1433647) (lf 5704933397) (lf 3227941) (lf 1433647))) (node (node (lf 13624369291) (lf 31339772796967) (lf 1859683) (lf 3391859)) (node (lf 10330573028832560988180) (lf 35738221912093) (lf 132506990739632) (lf 117659958689846)) (node (lf 1035927981531660455) (lf 14027399305) (lf 8255135803) (lf 1035927981531660455)) (node (lf 35737416622121) (lf 1540279456911376406) (lf 3424567) (lf 35737416622121))) (node (node (lf 114909770817679) (lf 66524279136281) (lf 66527500755017) (lf 3383707)) (node (lf 120407060603027) (lf 106115557073053) (lf 16443662547) (lf 1572928)) (node (lf 15637881001) (lf 14027432139) (lf 139104597409980) (lf 15637881001)) (node (lf 132504104607919) (lf 5973385241) (lf 3473729) (lf 132504104607919)))) (node (node (node (lf 10134560903) (lf 11289920813158069854226) (lf 120410684874907) (lf 3391835)) (node (lf 12013756563) (lf 67624059232307) (lf 15839543466) (lf 100065759117336)) (node (lf 19193315342) (lf 106115221553312) (lf 139104664330421) (lf 138552827412566)) (node (lf 4094042157) (lf 63228026183699) (lf 3424537) (lf 4094042157))) (node (node (lf 1138699) (lf 7852204085) (lf 139103053766869) (lf 3539303)) (node (lf 3691175943) (lf 846779546229620890) (lf 139104396091565) (lf 119857237147676)) (node (lf 30239724199943) (lf 5436416071) (lf 66527500640313) (lf 30239724199943)) (node (lf 1360113478899417126) (lf 14832804051) (lf 3211559) (lf 1360113478899417126))) (node (node (lf 918828892453707914) (lf 1396146674501828630) (lf 16242229475) (lf 3309941)) (node (lf 1269787) (lf 95509714830349899516968988) (lf 1990771) (lf 133053121708086)) (node (lf 1384489) (lf 8560262142083443769480) (lf 68727732019293) (lf 1384489)) (node (lf 62125695688721) (lf 14430134471) (lf 3178809) (lf 62125695688721))) (node (node (lf 7674638247921714299016) (lf 94300641436780481642561560) (lf 13282160193960348811304) (lf 3506559)) (node (lf 120409073868947) (lf 139100905906333) (lf 134706483585203) (lf 131954281152576)) (node (lf 32438747504683) (lf 14027432077) (lf 3129466) (lf 32438747504683)) (node (lf 132503030833297) (lf 119311441764505) (lf 3178821) (lf 132503030833297))))) (node (node (node (node (lf 1138823) (lf 8855301943827497320616) (lf 67626206978131) (lf 3342663)) (node (lf 1812127763) (lf 101717107875993) (lf 132506789404841) (lf 102264245534736)) (node (lf 10478164998020038606868) (lf 35738222010417) (lf 2007157) (lf 1785946)) (node (lf 11745468587) (lf 7583965257) (lf 3293443) (lf 11745468587))) (node (node (lf 13355835527) (lf 102816619585683) (lf 1810525) (lf 3408225)) (node (lf 99516339658901) (lf 67623924883483) (lf 68727060930637) (lf 119856968712216)) (node (lf 88521156264080) (lf 1745097) (lf 2040023) (lf 138553095848026)) (node (lf 12684992683) (lf 133605361377491) (lf 3408159) (lf 12684992683))) (node (node (lf 5033287691) (lf 12685090997) (lf 139103053652125) (lf 3309933)) (node (lf 100615582834823) (lf 35738222026781) (lf 62129454063665) (lf 138548935098396)) (node (lf 10847144907794660253702) (lf 7047159881) (lf 136905641238713) (lf 10847144907794660253702)) (node (lf 792729753094504590) (lf 14832803989) (lf 3440943) (lf 792729753094504590))) (node (node (lf 3154239495) (lf 1515577) (lf 1612345848116068390) (lf 3539321)) (node (lf 50031738724379) (lf 103916399665309) (lf 64329148424243) (lf 117660227125306)) (node (lf 11879653543) (lf 119860459298954) (lf 14020088513050675347516) (lf 11879653543)) (node (lf 62126769446929) (lf 5973401685) (lf 3522875) (lf 62126769446929)))) (node (node (node (lf 1105927) (lf 32439284441139) (lf 12765696388745191374922) (lf 3293523)) (node (lf 5570256915) (lf 106115288604825) (lf 136904835670185) (lf 119856431841296)) (node (lf 121508719763613) (lf 106115557171361) (lf 13724936101522781667380) (lf 2031736)) (node (lf 12550791339) (lf 132505178579089) (lf 3482023) (lf 12550791339))) (node (node (lf 40133852274697) (lf 1089973376486105234) (lf 6241869853) (lf 3539297)) (node (lf 1677910035) (lf 11585104749883086422042) (lf 1639378441399271468) (lf 136349643374616)) (node (lf 1482921) (lf 56630687899719) (lf 1990839) (lf 138553901154406)) (node (lf 15906250925) (lf 5973385299) (lf 3522847) (lf 15906250925))) (node (node (lf 11476787339) (lf 16443154581) (lf 23623073880) (lf 3506545)) (node (lf 963870386017198226) (lf 68723570860061) (lf 1657386792259289136) (lf 102266795671606)) (node (lf 100617059360903) (lf 13490512009) (lf 8389615675) (lf 100617059360903)) (node (lf 1450033) (lf 48934106587159) (lf 3162419) (lf 1450033))) (node (node (lf 95667109314694) (lf 35737953558553) (lf 1044962122311188646) (lf 3391869)) (node (lf 6107389979) (lf 139100906021021) (lf 13651140117478999998514) (lf 133053390143546)) (node (lf 12416589993) (lf 5436448781) (lf 139104664527037) (lf 12416589993)) (node (lf 97318524493969) (lf 66526426882121) (lf 3375425) (lf 97318524493969)))) (node (node (node (lf 4764852231) (lf 63225610002451) (lf 121510733439179) (lf 3490135)) (node (lf 10403111059) (lf 9150418326558640242840) (lf 15906660523) (lf 136349106503696)) (node (lf 1812127759) (lf 106115490054320) (lf 139104664576181) (lf 131955757547606)) (node (lf 1417261) (lf 63227757764691) (lf 3244301) (lf 1417261))) (node (node (lf 92919001391241) (lf 3557187605) (lf 6241755165) (lf 3359079)) (node (lf 47832447000599) (lf 103366643826858) (lf 16980484301) (lf 105563585773596)) (node (lf 30239724216359) (lf 127007083520135) (lf 1117025763931635894) (lf 136355683172466)) (node (lf 26941189349391) (lf 7852466261) (lf 3309861) (lf 26941189349391))) (node (node (lf 13624500363) (lf 31339772796951) (lf 23757373539) (lf 3424627)) (node (lf 10330573028832560988168) (lf 68723839311917) (lf 1085497268139327664) (lf 119858981978166)) (node (lf 1035923583082487942) (lf 15638143177) (lf 2072701) (lf 1035923583082487942)) (node (lf 62125695688745) (lf 14564384979) (lf 3473719) (lf 62125695688745))) (node (node (lf 97317584773257) (lf 66524816023605) (lf 66527500754985) (lf 3408255)) (node (lf 102814874558603) (lf 139101174472877) (lf 16443662515) (lf 117660629778496)) (node (lf 15637749897) (lf 14832738507) (lf 139104597278908) (lf 15637749897)) (node (lf 132503030849681) (lf 8120901705) (lf 3506497) (lf 132503030849681)))) (node (node (node (lf 11208302727) (lf 11289920815357093109778) (lf 120960977617098) (lf 3490139)) (node (lf 14161240211) (lf 67624059232283) (lf 15839346858) (lf 102264782405656)) (node (lf 157231907782670) (lf 630857) (lf 1135043461982863540) (lf 126458467762266)) (node (lf 7315267629) (lf 12470404365078758055954) (lf 3244315) (lf 7315267629))) (node (node (lf 1006739467) (lf 12416622771) (lf 121510733455517) (lf 3211625)) (node (lf 5838659591) (lf 102816283967642) (lf 1135039063399170220) (lf 126454307012636)) (node (lf 56628540203047) (lf 5973286983) (lf 1693419988130267224) (lf 56628540203047)) (node (lf 1360113478899417102) (lf 16443416787) (lf 3162411) (lf 1360113478899417102))) (node (node (lf 1171471) (lf 1396146674501730326) (lf 1892455) (lf 3252619)) (node (lf 1946378259) (lf 106115557187765) (lf 67627817787491) (lf 136351656640566)) (node (lf 3825541159) (lf 1663051) (lf 68727731888189) (lf 3825541159)) (node (lf 35737416605713) (lf 14430134423) (lf 3359035) (lf 35737416605713))) (node (node (lf 7674638256168252850312) (lf 106115288719541) (lf 13282196222757367775272) (lf 3539327)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 16309313747) (lf 133053792796736)) (node (lf 32438747488267) (lf 15906611405) (lf 3162371) (lf 32438747488267)) (node (lf 106114751733905) (lf 119311441666201) (lf 3227973) (lf 106114751733905))))) (node (node (node (node (lf 1204359) (lf 8855234388183685070992) (lf 51133398278171) (lf 3244363)) (node (lf 3422740499) (lf 106115288703129) (lf 136905372803273) (lf 105562780467216)) (node (lf 10478164998020038606860) (lf 175926223011896) (lf 68727597867123) (lf 1884262)) (node (lf 102815948431499) (lf 5436416017) (lf 3326211) (lf 102815948431499))) (node (node (lf 11208417415) (lf 133603213631667) (lf 6241869909) (lf 3440993)) (node (lf 954848893111279762) (lf 11585104750433446281258) (lf 68727060930605) (lf 126454038577176)) (node (lf 105563922071704) (lf 1745101) (lf 2039991) (lf 131956831289446)) (node (lf 15906218155) (lf 120410953375891) (lf 3440927) (lf 15906218155))) (node (node (lf 2885902347) (lf 16443187381) (lf 995415378645057692) (lf 3375473)) (node (lf 118207768879239) (lf 68723839311931) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 100617059377319) (lf 14027399367) (lf 1121530463204868280) (lf 100617059377319)) (node (lf 96768768688270) (lf 16443416725) (lf 3457327) (lf 96768768688270))) (node (node (lf 9961448974183116652550) (lf 35737953558581) (lf 1612345298024710182) (lf 3187075)) (node (lf 3959644179) (lf 139100906021045) (lf 67627683307571) (lf 119859250413626)) (node (lf 12416524455) (lf 5436448843) (lf 14020088513050675216444) (lf 12416524455)) (node (lf 106114751783085) (lf 5973401673) (lf 3178813) (lf 106114751783085)))) (node (node (node (lf 4764803079) (lf 63225610018867) (lf 12765696388745191374874) (lf 3342675)) (node (lf 5570453523) (lf 136902151184553) (lf 1117024664621465800) (lf 126453501706256)) (node (lf 121508719730829) (lf 106115557105825) (lf 13724936103172250435636) (lf 2064508)) (node (lf 11745452171) (lf 132505178546321) (lf 3514795) (lf 11745452171))) (node (node (lf 84122371432583) (lf 1482805) (lf 8389369941) (lf 3162467)) (node (lf 1677910023) (lf 103916399648923) (lf 16980517101) (lf 138548666662936)) (node (lf 1482925) (lf 1468220762355195910) (lf 1892567) (lf 133057014022256)) (node (lf 15906349229) (lf 6241820755) (lf 3178789) (lf 15906349229))) (node (node (lf 13624270987) (lf 9002857885867424759956) (lf 23623073872) (lf 3539313)) (node (lf 963870386017198214) (lf 35738221977629) (lf 132507057856689) (lf 105565330604086)) (node (lf 127005875364007) (lf 14564335817) (lf 8255332443) (lf 127005875364007)) (node (lf 35737416622125) (lf 1540279456911474758) (lf 3309875) (lf 35737416622125))) (node (node (lf 1187857) (lf 66524816023607) (lf 1908841) (lf 3416479)) (node (lf 85232590957988797898440714) (lf 106115557138589) (lf 13651140116928103333938) (lf 136351925076026)) (node (lf 15637815465) (lf 7315628109) (lf 139104127525053) (lf 15637815465)) (node (lf 132503030849705) (lf 66526426882073) (lf 3408193) (lf 132503030849705)))) (node (node (node (lf 2617434119) (lf 63225878437907) (lf 121510733439131) (lf 3539287)) (node (lf 12013723795) (lf 1531963) (lf 15906463915) (lf 138548129792016)) (node (lf 19193348118) (lf 106115490054304) (lf 139104933028053) (lf 133055269191766)) (node (lf 3288703019) (lf 63228026216531) (lf 3244303) (lf 3288703019))) (node (node (lf 110512261177481) (lf 7852171315) (lf 8389369885) (lf 3424615)) (node (lf 3691175955) (lf 103366643826842) (lf 16980484269) (lf 1277980)) (node (lf 56628003282983) (lf 126458200129735) (lf 2039929) (lf 138554706460786)) (node (lf 26941189316623) (lf 7852499029) (lf 3326245) (lf 26941189316623))) (node (node (lf 9887797121270329483274) (lf 31339772698647) (lf 23757471843) (lf 3539315)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 132506990543024) (lf 126456051843126)) (node (lf 1035927981128999046) (lf 14564270217) (lf 68727732084829) (lf 1035927981128999046)) (node (lf 35737416622097) (lf 14564384967) (lf 3506487) (lf 35737416622097))) (node (node (lf 6493974569610265067656) (lf 66524816023593) (lf 66528037642313) (lf 3441023)) (node (lf 120407060603019) (lf 139101174472861) (lf 134706483716307) (lf 119859653066816)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 139104060407996) (lf 8560118009301034123400)) (node (lf 106114751766673) (lf 5973286937) (lf 3522881) (lf 106114751766673)))) (node (node (node (lf 13355786375) (lf 102816619602099) (lf 120960977617050) (lf 3244381)) (node (lf 14161436819) (lf 32439015923739) (lf 129757540335786) (lf 105563317338136)) (node (lf 106113677893785) (lf 696397) (lf 1117027414004367540) (lf 131956025983066)) (node (lf 7315365933) (lf 120410953392339) (lf 3490077) (lf 7315365933))) (node (node (lf 2885787659) (lf 12685058227) (lf 139103053766861) (lf 3309929)) (node (lf 5838921751) (lf 1548349) (lf 1974385) (lf 131951865233436)) (node (lf 56628003266567) (lf 7047028807) (lf 1693419988130267192) (lf 56628003266567)) (node (lf 1360113478899384334) (lf 14832836821) (lf 3244331) (lf 1360113478899384334))) (node (node (lf 1140973579) (lf 1396146124410372118) (lf 57731273482311) (lf 3375481)) (node (lf 1946378251) (lf 106115557187757) (lf 67627817787475) (lf 138550679928886)) (node (lf 3825606697) (lf 181424519471114) (lf 68727329366077) (lf 3825606697)) (node (lf 62126769446957) (lf 14430036119) (lf 3391803) (lf 62126769446957))) (node (node (lf 7674638256168252833928) (lf 106115288719529) (lf 13282196226605859799080) (lf 83572547584016)) (node (lf 837755303000948874) (lf 9298010295745849426076) (lf 16309313715) (lf 136352327729216)) (node (lf 1342097980676988938) (lf 15906480269) (lf 3187075) (lf 1342097980676988938)) (node (lf 132504104607913) (lf 136903762026649) (lf 3293509) (lf 132504104607913))))) (node (node (node (node (lf 1204363) (lf 8855301943827363070096) (lf 67626206978075) (lf 3178833)) (node (lf 5570224147) (lf 136902151184565) (lf 136905372803241) (lf 1179664)) (node (lf 121506840682651) (lf 175926223011888) (lf 66528306159701) (lf 1966192)) (node (lf 12550774955) (lf 7583965201) (lf 3350935) (lf 12550774955))) (node (node (lf 13356032135) (lf 133603213598867) (lf 6241869901) (lf 3490145)) (node (lf 954862087519248530) (lf 11585104750433446281242) (lf 62129722466349) (lf 131951596797976)) (node (lf 160532187676712) (lf 14228750536) (lf 1990887) (lf 133056342933606)) (node (lf 12685025453) (lf 981902380739747986) (lf 3473695) (lf 12685025453))) (node (node (lf 11476770955) (lf 12685058197) (lf 6241853521) (lf 3457393)) (node (lf 118209782145171) (lf 68723570860085) (lf 1657386792527921200) (lf 1425454)) (node (lf 96218610196615) (lf 14564270279) (lf 8389615731) (lf 96218610196615)) (node (lf 96768768655502) (lf 9003002018649834406036) (lf 3506479) (lf 96768768655502))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 15638257891) (lf 3219847)) (node (lf 3959644171) (lf 103916399599773) (lf 13651140117479000129618) (lf 126456320278586)) (node (lf 11342766217) (lf 6241787981) (lf 14020088513050138345532) (lf 11342766217)) (node (lf 132503030849709) (lf 8120901719) (lf 3326269) (lf 132503030849709)))) (node (node (node (lf 1543626759) (lf 32439284424723) (lf 12765696388745191309338) (lf 3359063)) (node (lf 10403094675) (lf 136902151184537) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 8117414157133615939732) (lf 106115288670369) (lf 139104933028083) (lf 119861129461846)) (node (lf 12550758539) (lf 114912656949392) (lf 3547567) (lf 12550758539))) (node (node (lf 92918464454791) (lf 3825639475) (lf 6241820701) (lf 3309923)) (node (lf 3691192343) (lf 103916399583387) (lf 16175177933) (lf 100066027552796)) (node (lf 12081004712) (lf 1468229558448218118) (lf 1892535) (lf 136355548954736)) (node (lf 15906218125) (lf 7852433491) (lf 3195173) (lf 15906218125))) (node (node (lf 11476885643) (lf 1499191) (lf 23623041104) (lf 3359091)) (node (lf 1253401) (lf 68723839311925) (lf 132506990739664) (lf 1490998)) (node (lf 127005338427527) (lf 15638077641) (lf 8255332411) (lf 127005338427527)) (node (lf 62125695688749) (lf 1540279456911474710) (lf 3359031) (lf 62125695688749))) (node (node (lf 97317584773263) (lf 66524279136297) (lf 66528037642343) (lf 3359103)) (node (lf 102814874558611) (lf 139101174472885) (lf 16443662563) (lf 138550948364346)) (node (lf 12416524425) (lf 7315496973) (lf 139104597410012) (lf 12416524425)) (node (lf 106114751783057) (lf 8120901717) (lf 3440961) (lf 106114751783057)))) (node (node (node (lf 9597689991) (lf 11289668611578937106450) (lf 121510733373595) (lf 3359067)) (node (lf 14161207443) (lf 33539064487963) (lf 15839543498) (lf 85772107743256)) (node (lf 19193348110) (lf 106115489988768) (lf 139104933028021) (lf 136353804124246)) (node (lf 4094009387) (lf 63227757748243) (lf 3178773) (lf 4094009387))) (node (node (lf 900812294115631238) (lf 4094107701) (lf 105181121517887267174711324) (lf 3457383)) (node (lf 5838659603) (lf 103366643761306) (lf 139104396091597) (lf 117658213859356)) (node (lf 56628540153895) (lf 1646665) (lf 66528305946681) (lf 138555109113976)) (node (lf 25841409253391) (lf 7852433429) (lf 3162407) (lf 25841409253391))) (node (node (lf 918828891648401546) (lf 1396146674501828646) (lf 16309346531) (lf 3178869)) (node (lf 7969822190145161576584) (lf 95507501207548606221221916) (lf 132506722107568) (lf 131953610063926)) (node (lf 1035927981531652230) (lf 15638012041) (lf 68727732084797) (lf 1035927981531652230)) (node (lf 62126769446959) (lf 14564384919) (lf 3522871) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 66524816023577) (lf 66528037642281) (lf 3473791)) (node (lf 120409073885339) (lf 139100905971869) (lf 134706483716275) (lf 126456722931776)) (node (lf 1400875) (lf 14832771277) (lf 1139544861982818492) (lf 1400875)) (node (lf 132504104607917) (lf 8120901657) (lf 3547567) (lf 132504104607917)))) (node (node (node (lf 10134610055) (lf 102816485367955) (lf 120960977551514) (lf 3318163)) (node (lf 7748434236364146507923) (lf 67623924949035) (lf 15168258218) (lf 1245208)) (node (lf 106113677893777) (lf 178126521466952) (lf 2040051) (lf 133055537627226)) (node (lf 7315234829) (lf 133605361361107) (lf 3522845) (lf 7315234829))) (node (node (lf 1812062219) (lf 12148170901) (lf 139103053766813) (lf 3342697)) (node (lf 100615582834835) (lf 35738222026805) (lf 62129722695761) (lf 133051376877596)) (node (lf 56628540137479) (lf 5973352521) (lf 1693419988130136120) (lf 56628540137479)) (node (lf 1360112928808026126) (lf 16443449557) (lf 3309867) (lf 1360112928808026126))) (node (node (lf 3154255887) (lf 12282290327) (lf 57731273482279) (lf 3424633)) (node (lf 3959660571) (lf 106115557187741) (lf 67627817787443) (lf 105565599039546)) (node (lf 7046832169) (lf 14698520779) (lf 68727329235005) (lf 7046832169)) (node (lf 35737416572945) (lf 972895731106496662) (lf 3440955) (lf 35737416572945))) (node (node (lf 1204243) (lf 106115288719513) (lf 136905372803303) (lf 85771570872336)) (node (lf 981870491076804746) (lf 9298023808193998979228) (lf 133605898215603) (lf 138551351017536)) (node (lf 1342104577746755594) (lf 1712209) (lf 3195139) (lf 1342104577746755594)) (node (lf 132503030800529) (lf 136903761928345) (lf 3342661) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6ea39cc34d064d 0x19c4319473b80be 0x168633885a08c67 0x19842e1473d8bd6) (w 0x1d061fb86a48e7f 0x1a9a3a1c6710bd5 0x4523a2c72f07ee 0x163c2fa474781d6)) (q (w 0x1d063a087288beb 0x16a4184858d0be5 0x1d2e330865e8e93 0xc2429e874d8bde) (w 0xfee1fd83268e9f 0x18923a8c6710b81 0x14ea32fc65f0cc2 0x3ac373475388de))) (q (q (w 0x168431047558e36 0x15e23acc1190eaf 0x19722c8c5910cde 0x19c4310475b8ce2) (w 0x1d7e338866e8ebb 0x113c3b0c5790c42 0x176e33885da8ec7 0x1d9639283870d19)) (q (w 0x19723b3c58b0c6d 0x1da62bc875f8ebe 0x173a2e0c7430b81 0x19c4322475b8eb6) (w 0x163c2d5476b8cde 0x1dbe32d86408edb 0x17ea3b8c4ab0b62 0x12ae18f84ab0ede)))) (q (q (q (w 0x6e23b7c18b0391 0x75c18447738276 0x1dde33c85788eeb 0x16ac2bc858f0cf5) (w 0x171432485a68b57 0x113c29c84ca8ef3 0x17ac31086450612 0x1df611380088ef7)) (q (w 0x16b42e5c6650b95 0x95a10cc1270432 0x13424d477f84da 0x1de408b4781838a) (w 0x68c0d285708f07 0x1e1e2ed85ea8f0b 0x125a3c4c4ad099d 0xa14097478b895a))) (q (q (w 0x19ac33686228f1b 0x1e4631486268f1f 0x1e5622687938be6 0x17423cbc1fd0631) (w 0x1d5c22645898b12 0x19ac33685ec8f33 0x3c407a80088bdb 0x1884338861681eb)) (q (w 0x1b942a486ee8c2f 0x177633685dc8f37 0x2207ac0f50dc9 0x3d43cec0ef01e6) (w 0xc7c2c385fe81eb 0x19d42bc479f8b6a 0x15d40d583168ceb 0xa2c3c647a185e6))))) (q (q (q (q (w 0xfe61fc83fa8f1b 0xc1a1fdc14d0381 0x162c2e247a38f26 0x1e9e2f881bd0f4b) (w 0x14fa3d4c6710b9d 0x1ea42f547ab8e9a 0x17523d6c25b0f53 0x16a412d87af8b1a)) (q (w 0x184633086108f63 0x1ed61e887b38b4a 0x1974307c6710c1d 0x1ee62c485a48f6f) (w 0x1ebe2d487af04b9 0x15e42e286490ced 0x1722324c1bd0b8b 0x79418b45c98b1e))) (q (q (w 0x10f419347bb85e6 0x1b441f386da8f7b 0x1f06336866a8f7f 0x11322d4c58d0b51) (w 0x15922c6c58d0c4e 0x17e418f47c38a8e 0x1f1e145812e8f8b 0x161e09385870b69)) (q (w 0xb7418981a10565 0x1f2617082b48b6b 0x126a3e5c18b0381 0x7c418947cd8316) (w 0x1dc63b881268f9f 0xc1a3e8c4570931 0x19b430c47d38f4e 0x174639f85d08c33)))) (q (q (q (w 0x1cfe17981f7062d 0x1b0a3eac7b50231 0x19ba3ebc2c50586 0x19be2bc83070e86) (w 0x462231c46f08c5 0x8fc05347438e92 0x6f43bc81188e93 0x13441a7848e8fb3)) (q (w 0x7a40e347db89aa 0x37c35d47dd828a 0x18a433c47df8dce 0x1f862d581188cf3) (w 0x1f8e16d821d0565 0xa4a3f2c58b0c8d 0x194a3f3c129025a 0x19c432746538cc2))) (q (q (w 0x19c60b281508c9f 0x1c6a2f6c5ed0609 0x15023f4c6d30276 0x90c15a47eb8cba) (w 0x17440df47ed8476 0x1fbe332857a8ba3 0x1fc609380010b5a 0x19423f9c3f70a7d)) (q (w 0x14ac38a46518cda 0x14a436c47f58da2 0xc1a3fac7f50a62 0x23fbc1bb0b82) (w 0x13aa2bdc57d0af6 0x1d6c2a0457d8a0a 0x9b435547f984b6 0xbf418947fb84d6)))))) (q (q (q (q (q (w 0x1ff6094812b03fa 0x1c2a2c7c58f0bc5 0x1fca2f1c7010a46 0x4ec23247f384e2) (w 0x174e2c585d28fff 0x13c400c051093d 0x13541a7838e9007 0x13424f480589a2)) (q (w 0x12b424c404d8096 0x162e2c585f0900f 0x712404c5030add 0x162c323480b8316) (w 0x140c15e85728b17 0x2036256856e8c8f 0x203e290851f08b1 0x2046295852f08b1))) (q (q (w 0x106c3dec4390f79 0x3e41d284209027 0xc143d48258902b 0x20262508808902f) (w 0x206621185030ae5 0x71240dc0f90839 0x18da40ec1a3034e 0x84415345d38ba6)) (q (w 0x207e21188088c6f 0xea2410c3db0841 0x9f418948238776 0x209e2c782a4904b) (w 0x135a240c481099d 0xf042ba48298396 0x182633286089057 0x15ca416c5050e19)))) (q (q (q (w 0x72c264482f85c2 0x20ce13886fc9063 0x81a31ac6610c69 0x5b42474207825a) (w 0xc9a247c4cf09aa 0xc5a41ac3bf06aa 0x17e241bc3190486 0x17e618f80010fde)) (q (w 0x1fbe105820f0fe1 0xc5c18a816b0525 0x20ee11282ba9073 0x49a41ec2dd056d) (w 0xefc2b7479f8f3e 0xd601a8326877f 0x113a3d1c7a30895 0x18a4325483f870e))) (q (q (w 0x10f41af841e8c97 0x210e1f4844a9083 0x1b16362805f0d01 0x211608a87b3079d) (w 0x452423c7570895 0x1d7c29f48498162 0x212e282875f8af2 0x19ca426c7610895)) (q (w 0x14b422c484f8c32 0x6b42b748518a52 0x9643dc811890a7 0x90427c851c90ab) (w 0x1eae3d5830490af 0x216623685030a75 0xc5242dc1fd09a1 0x924159485d823a))))) (q (q (q (q (w 0x1d5c227485f8482 0x218606f81148eaf 0x218e193839d06c5 0x21962a48429081d) (w 0x189a433c4b3092d 0x1ee412c46278c96 0x21a63d981188c97 0x1d5c08a486b879e)) (q (w 0x1ed63da811490db 0x63c41d486f817a 0x21ce0b1815290e3 0xf442bc86790c25) (w 0x15442d587468cf3 0x21de339857890eb 0x213243cc4351099 0xb7c42e487b8852))) (q (q (w 0x19ac336867290fb 0x158443fc5790ce7 0x17fe2ff831e9103 0x173a43dc54910f5) (w 0x18a430945cf8eba 0x1d762c7867a8c27 0x112a441c5790556 0x19ae335866d0c46)) (q (w 0x19ec2ebc5f70bad 0x158a336c57904b2 0x972339c5790ce6 0x1da43a948858bae) (w 0x221e05e81148ed3 0xf3a3b5c76b0af1 0xc7a444c6250c22 0x3ac20745fb8bf6)))) (q (q (q (w 0xc7e2fe831e9117 0x186a255c19b0955 0x3ec21045fd8c52 0x1d763ae85788c37) (w 0x15ba446c0bd04b1 0x14c1b1488f8872 0xa9a448c499092e 0xaf4189475d8eba)) (q (w 0x15e4427840c9127 0x225616f82b4909f 0x1d2244bc26b0611 0x160c00047498122) (w 0x16162c280008b07 0x22bfc57f0001 0x16b409340018b02 0x16b62d781268b03))) (q (q (w 0x49a2d7c5b1024d 0x19ec2bc41278b66 0x15e633b85788b63 0x16722ccc6610b31) (w 0x17dc2cf459d8c52 0x16ce332862c8b3f 0x16da2fbc6650c01 0x19942dd45b78cca)) (q (w 0x15fe333857e8b77 0x22d6c6670b59 0x196c2d740018cb6 0x17ee32d85fa8b5f) (w 0x160a300c61f0c15 0x187c18f45838c3e 0x179e2f485e6863f 0x215a2c2c5e90b09))))))) (q (q (q (q (q (q (w 0xdec26a45e98776 0x187e19f879e8c17 0x11ce23884730f3d 0x17aa314c0ff0569) (w 0x162c264462d8b22 0x17362c185cc8b17 0x196e29f87b7079d 0x46405d80b70b09)) (q (w 0x199616985868cc3 0x18c2333c2f1062d 0x162c18346778b0a 0x19ee31683088b17) (w 0x1d36184874d0a81 0x135426781cb08da 0x2266170857490af 0x1072449c2631125))) (q (q (w 0xf3c44dc0d90722 0x227e0588844913b 0x22863bb85a90229 0xc1232dc0b30cb5) (w 0x1284418462d8c5a 0x228e1dd85729063 0xc4a452c1a50975 0x22453c1cb04c6)) (q (w 0x9c432d48a98042 0xfb4058886a8cb7 0x22b625688909157 0x674254831f0c85) (w 0x16b431d84788c87 0x1294251879e8b5b 0x7dc16e83168c77 0x22c628a856e915f)))) (q (q (q (w 0x1472459c2490ae9 0x82415a48b58492 0x22d42ba48b781b2 0xdcc24b48b58ade) (w 0x110422183269173 0xefe1de83be8883 0x57429e4443916a 0x12a245dc4770996)) (q (w 0x80418b44a98c82 0x13541a784d08c83 0x22fe10084d6917b 0x14ec2a082390a15) (w 0x17ec30e84368a17 0x139c046839a886f 0xd7c24b45fb89d2 0x80418c461d895e))) (q (q (w 0x12aa461c11f1183 0x11bc26284cb06da 0x23162c3863e8957 0x112a335c66b0ac9) (w 0x232618288c78f26 0x107a465c58d0eed 0x233e07d88cd86c2 0x1472468c4dd0ea5)) (q (w 0x105c15a48d38482 0x235e17082b691ab 0x13e62b984f90569 0x1262444c8890895) (w 0x12b42ba48d989de 0x237607b82b491b7 0x8a246fc4350895 0xaec15b88e1847a))))) (q (q (q (q (w 0x1e663cc811491c7 0xd361a683530f11 0x23960c780f3056d 0x239e20f809b0751) (w 0x1592474c2c50cdd 0x61c15b48eb8a6e 0x153c2c848ed85ba 0x1d7c323830491df)) (q (w 0x127c1bd88a48c8f 0x16f40be48a5892e 0x85427545bd8b5e 0x1e3e3c78566842b) (w 0xc9a478c56d056d 0x1ce21fec3ff07fa 0x106a1dec3bd06ee 0xb1418243ff91ce))) (q (q (w 0x219e1af88668e73 0x239e25a82e90ae9 0x145c479c2e50ae5 0xadc04c822891eb) (w 0x194c27348f78566 0xbe42ba48f98cea 0x159247ec4b511f7 0x61c15945ed8bda)) (q (w 0x2406057811491ff 0xc4a481c4b90ae1 0x8d4286490585ba 0x15c211ac4e709da) (w 0x22c419344e7896a 0x189c264450d8f7a 0x17a62f485769163 0x112a483c5050f85)))) (q (q (q (w 0xc8c222465f8cbe 0x7740f085869213 0x138e271825883bb 0xc52485c0bd0231) (w 0x102408a490d823e 0x7d43c64409879e 0x243e1708315062e 0x12b41a683bf064d)) (q (w 0xefe25084d2869b 0x1962269c48310b5 0xf9c2274659863e 0x244e32e853a9223) (w 0x12de19284b71169 0x113c2a084c30611 0x16443c8874b0bd6 0x132a261c7770cea))) (q (q (w 0x24561c3883f0c4e 0xf3248bc395079d 0x14143d54919872a 0x2c41ca886a9237) (w 0x2476057885490d7 0xaa248fc5130ae1 0x2741d449218b1e 0x24963c7844a9247)) (q (w 0x22c61c388b1107d 0x1152493c0e30819 0x63c15b492989b6 0x24b613b86da9257) (w 0x18ea497c18b0575 0x1b2a498c47508ee 0x9dc46449338a96 0x39c2c248c987ee)))))) (q (q (q (q (q (w 0xb3c182493581ca 0x7442c0493784e6 0x15444454939839a 0x7340e881269117) (w 0xadc11e82ba9277 0x24fe07b82b6927b 0xada4a0c067038d 0x8f42b949438316)) (q (w 0x1f5605887d4928b 0x10ac22586170815 0x185e11082b28817 0x127c24c837506c5) (w 0x142e32c850a928f 0xc6232cc54b11d1 0xc52474c1fb0516 0x199a4a4c2ed050a))) (q (q (w 0xbb418a466783ea 0x75c237874c9297 0x25360b481548e9b 0x7024a7c74b0ea5) (w 0xb6c09741498292 0x264159495185ba 0x69c26a4953856e 0x255e070811692ab)) (q (w 0x256627883bb0a39 0x8a24adc7bd0839 0x79c3ed495d8482 0x17240dd495f8252) (w 0x258e1b8838e92c3 0xc224b2c23d05fd 0x25400447ad8f5a 0x25a60cb87f092cf)))) (q (q (q (w 0x1eb24b5c18911c5 0x4d43f847ad84d6 0x16ec2c04135827a 0x13ae32884ea92db) (w 0x95a4b7c5c90371 0x75c44b49718422 0x17062e081b8912f 0x152482c1f71209)) (q (w 0x12ea02ac0010b26 0x141429e4593835a 0xea41dc841e92e7 0xee41d449758c36) (w 0xc9c1cf895a92ef 0x10e4451895a873f 0x4c40dc48a38646 0x82c16382a492f3))) (q (q (w 0xb1e28287228417 0x133a4bdc23d0455 0xdd424f497d890a 0x17c343497f8932) (w 0x260e43d87029303 0xf3a4c2c87b0de9 0x37c35a4987817a 0x12c424c49898dc2)) (q (w 0x263605e88549317 0xada4c7c1d70de1 0x164e4bf84990b26 0x152c16288270b61) (w 0x26460c681c8904f 0x22624c9c5830b7d 0x4ba4cac4a10846 0x1a24cbc1e903ca))))) (q (q (q (q (w 0x12445449998092 0x254c454c1c50382 0xf0428e499b856e 0x267e2ba899d8ae2) (w 0x14fa4d0c1ab0931 0xf9c379465f8cbe 0x269604e84209347 0x7024d3c2430565)) (q (w 0x239a4d4c16b02ca 0x267617484b5133a 0xe9a4d5c2e911ed 0x20ac28e43a78772) (w 0x20ae25c895e8773 0x60c4d6c4b50931 0x60440e82b6935f 0x269e11d89a6903b))) (q (q (w 0x1c1a1dcc3b90a35 0x10ac361451b870e 0xfdc34b49b18852 0xfdc35149b38d82) (w 0x12b426849b58e42 0xa1c146812e936f 0x1ae421a87229373 0x20b438449bb9362)) (q (w 0x1a542828690905b 0x26fe2878570937b 0x1d403d837900b1 0x270616d831486f3) (w 0xaca4e1c18b134d 0x62c4a349c585ca 0x271e0c5849e928f 0xb7416d89a9025d)))) (q (q (q (w 0x272e14683189393 0x270e16d89c30629 0x14042948415074d 0x10560a38940874f) (w 0x11041bb87bd0889 0x60c4c544418782 0x8dc1b3861e9283 0x1584262819902ba)) (q (w 0x131a30fc4c70ac6 0x273e0eb89cd88de 0xc4a4e8c2eb127d 0x22cc40649d385c2) (w 0x11042ba48b3895a 0x11fc26844418ae2 0x249e2a8892693ab 0x275e28b82e50ae1))) (q (q (w 0x274a4ecc487136d 0x12b42b8428d851a 0x27761c6832693b7 0x10724efc2e513b5) (w 0xfb432d49e181ee 0x278e21185748cb7 0x279637683ed0d35 0x279e34c85310d41)) (q (w 0x1aaa1a7c34f0921 0x1a824f4c3e707d2 0x9f418c49eb87ee 0x27ac38b49ed83d2) (w 0xfa438049ef93d2 0x12c0e049f18d3e 0x14c44d186fc8097 0x6343c049a38a4a)))))))) (q (q (q (q (q (q (q (w 0x12e02581c68f03 0x27ce0b68169038d 0x4ba4fac18b10bd 0x16124fbc1fd03ee) (w 0x25224fcc5ff00c2 0x4844744949823a 0x27ae1f389ea91d3 0x82a288c511111d)) (q (w 0x4b44ce420b8a96 0x32c00280cc911f 0x336003896a8197 0x32a425c5471095) (w 0x1654032496b8242 0x13f422c499d8002 0x13cc46949fb88d2 0xc00280fc91a7))) (q (q (w 0x27f6211841c81fb 0xc4a3cfc19d0f3d 0x4c40e349ff84f6 0xfec4af4a0180b6) (w 0x1f6a501c1ad0346 0x71a502c14d028a 0x25ea503c04b00d2 0x1400f82610a56)) (q (w 0x22a2503ca0712f7 0x60c0e04a09809e 0x1cac23787369417 0x125c0298190941b) (w 0x231423d41918932 0x12644bf84ba88f7 0x1c9c23787328977 0x1c542828718918b)))) (q (q (q (w 0x284620b8496941f 0x277a509c18b1335 0x5143e549df848a 0xdf61be8058942b) (w 0xad250bc4b112bd 0x54c1304a198126 0x48a50dc0050126 0x7f44124a1d81ee)) (q (w 0x12e41dc8902904b 0x287e10e812e9207 0x288639885050e59 0x3fa511c46d0a89) (w 0x28964a982b700a2 0xad2513c46f0a79 0x16124d2c0f9134a 0x107a06dc0dd01b6))) (q (q (w 0xd8430d40dd81ee 0x28a622c85928c37 0xaec15b82e7143d 0x19e03381c885cf) (w 0x17fa515c2250565 0x28ac4474a2d83ba 0x2892515c2dd030e 0x28c624d8a2f882e)) (q (w 0x1dba519c2230565 0x268425d4a35809a 0x27f61c889fc9343 0x21fe2a3887f120d) (w 0x1fe251bc0f91151 0x1fe613883ed0166 0xad251cc21104b1 0x214c2b94a3b85ca))))) (q (q (q (q (w 0x28f60c0895290a7 0x28fe382813b0d9d 0x13524ecc1fd13b1 0x37c35c4a418882) (w 0x276c28b812e8d73 0x290e18981f713b2 0x291617982ef025d 0x1ae24ecc9d91486)) (q (w 0xb8415946b981d6 0x291e17085709487 0x26da4dcc9b913b1 0x2bc35045438a86) (w 0x150c2b846a1817a 0x26e417981f713b2 0x2c43684543895a 0xc52350c6a10d32))) (q (q (w 0x25bc2d846d185de 0x1b6c09d872892df 0x276605e825a9373 0x6f40dc804112d1) (w 0x14f426d84609493 0x26b60c389ac89b7 0xc1a2e9c5d308c1 0xd7c24d4a4b83ae)) (q (w 0x75402f8742949b 0x29460b58202949f 0xc5a529c26d0cf5 0xa440974a5583de) (w 0x7d418b42898512 0x296602f811694af 0xc7a52dc19b0ac5 0xb3c3324a5d885a)))) (q (q (q (w 0x297e020817e8ccb 0x2986218842d0bfd 0x6f2531c361093d 0x297252fc1b914be) (w 0x540a14a5d8862 0x9bc133858694cb 0x29a613a863a94cf 0x25e2535c58514c1)) (q (w 0x39c2bd4a6d82ee 0x12a62d784a894df 0x16c22d7c0df0d6d 0x79c09749219242) (w 0x2932539c1ed14e3 0x94c4504a75895e 0xbc43e342538eba 0x4744a483170632))) (q (q (w 0x1f1c4a489968f8f 0xe1c21a88ca8f8f 0x29e605c857a94ef 0x17e20e1c1770385) (w 0xedc040800f067e 0x11342b2836b0076 0x40c08b81150896 0x16a43c88669020a)) (q (w 0xa9c2f085db0b3a 0x152c16580df086a 0x8f411d87ce8077 0x40e24189b68103) (w 0x135a11ec4ad1179 0x13221a8c35706a2 0xe04516436b870e 0x120e45e87bc876f)))))) (q (q (q (q (q (w 0x16422cec0211299 0x176e2d081150542 0x25360bb81310381 0x18da2dbc5b70b01) (w 0x143c2b946378a9e 0xdc40388804945b 0x18ac2c7863694f7 0x29fe45e8a4094fb)) (q (w 0x2242540c54f0e29 0xcf423e4a838716 0x95a232c46108ca 0x160423ec26f0266) (w 0x3941078882950b 0x6fc089825c841f 0x4e409987f0950f 0xa9407382c9150e))) (q (q (w 0x1724105820f1106 0x152c2d8858f0bae 0x4e60728a6e8267 0x2d453c420b8b02) (w 0x29be1438314841f 0x16ce2c085b308a5 0x49c229850909d1 0x1842c14a798c5e)) (q (w 0x10c2084a8980c6 0x2a2e25684d48823 0x2a363a88645139d 0x26e280809b074d) (w 0x24ea1d3c7790375 0x6ac24d450194ba 0xe2c4ee4a8f8342 0x7fc0fc812e8717)))) (q (q (q (w 0x914121857083f3 0x2a4630e850c93bb 0x1202549c0bf0011 0x67c02a4481871a) (w 0x2ac056836f007a 0x218408282a90ace 0x1db42cf858f0f82 0xb2c2a5862b0c46)) (q (w 0x1414361403d81be 0x261437f40558d7e 0x2b613686ae8157 0x86a082c5470e3d) (w 0x1d64227419f8b9a 0xaa61f3870a8437 0x166c076436f8896 0x1de40df40ed8002))) (q (q (w 0x1e22cdc1190acf 0x17360e5859f86fe 0x29820cfc089033d 0xe16225844f070a) (w 0x188e05e864b110d 0x412201c4031089 0x259415d41058a92 0x19a325c18b056e)) (q (w 0x69c4ea40678316 0x87417f4759835a 0x25962df817e8ef3 0x261635a84350e19) (w 0x146c34349d586de 0x1c8c2a687348a37 0xf9c3974105820a 0x2a56226844b070e))))) (q (q (q (q (w 0x1a622e7c5cf04b1 0x1a7234cc7fb125a 0x262a3fdc7fb1066 0x4c0764833830e) (w 0xf3c1e8808b007e 0x1db430788490232 0x24b6058862b0c42 0x17fa54bc1d70cdd)) (q (w 0xa4406a4a9981b6 0x1dac26542918066 0x2a6e47280088ed7 0x27e2324c13b0c91) (w 0xe641d5836500c6 0x1db4206840f12ae 0x16c44268619067e 0x38421588771196))) (q (q (w 0x7fc09743998a9a 0x255e256868e881b 0x22843098405079d 0x2a2a202c777109a) (w 0x9b434049f986fe 0xc1c18281d50d26 0x2a7e1b0849a953b 0x24ea550c04901fd)) (q (w 0x10bc2ff4aa3863e 0x9cc5514aa58866 0x2a9e2a587229547 0x1b4a554ca8b0d79) (w 0x190a555c70f017a 0x15862b0856506d2 0x100a321c7a913b1 0x190c1844403880e)))) (q (q (q (w 0x156c2aa87aa880f 0x1db43078408955b 0x112a204c62b0c42 0x103a201c4090806) (w 0x21dc465861906ca 0x1407f4365884e 0xe6438a44098006 0x28ea207c70f0d6e)) (q (w 0x2230cc12f143e 0x2ac607d8aaf81f2 0x1c22559c0eb0d95 0xbdc0874ab58a9e) (w 0x154455340a38146 0xbde2938704821f 0x2a0e54584ad1505 0x6fa553c4ad14fd))) (q (q (w 0x75c52945c58b8a 0x17462e8825c956f 0x150255cc2110eb9 0xad255dc26d07ce) (w 0x2b43604abd8442 0x1b3c136870a815b 0xb6643282d8957f 0x2196159820904b9)) (q (w 0x1b7a1c9c3930bf1 0x6840974ac18a9e 0x45a562c16d1587 0x4844c08ac79312) (w 0x2b262d8876d023a 0x812565c2f31205 0x2302566c12b025a 0x153c55c48c18242))))))) (q (q (q (q (q (q (w 0x43e087879a9573 0x1e6e2a7854b0e69 0x1bbc567c5470dd5 0x16bc3714ad18f36) (w 0x2b4e1b080088b5f 0x274a52bc2dd14ad 0x7dc1894ad583fa 0x15342a886ea95af)) (q (w 0x1b942a7871e95b3 0x15343544adb95b2 0x15443654add8d46 0xfa42014adf8da6) (w 0x100e1f480b1080a 0x48a202c4ad09a5 0x134e18a83130402 0x10bc285846f05ed))) (q (q (w 0x1d2c31087091086 0x16841c183810a9e 0x218443688a10b4a 0x1b8435a870b1312) (w 0xbde34f87070162 0x21b634f83f70e15 0x10a43864ae18896 0x1ab41fb873695c7)) (q (w 0x1a7c4c4884895cb 0x2ba621a86c095cf 0x1af2571cae30895 0x1cda575c731086a) (w 0x29643444ae995d2 0x2bbe4c2844a95db 0x47c18c4af193e2 0x1e5e13e879695e7)))) (q (q (q (w 0x159257ac27b025d 0x2bde38c8717141e 0x146a57cc2ed025d 0x1f8257dc1f503ee) (w 0xc4c1008afd9302 0x18c0728a6a95ff 0x1f84450838300c2 0x2be2535c54b0e0e)) (q (w 0x29ac57f8af985e2 0x1b8457880b10a96 0x29ae22780cf0792 0xbc418b811f15f9) (w 0x4bc058854b15f6 0x33c1e486e115e2 0x29ae2278a6b04f6 0x1884370854b0b21))) (q (q (w 0xc42535ca6b15e3 0x227257ec11f03ea 0x2c433a88a10c22 0x1e6e3cd8ace913b) (w 0x29ae5358af10895 0x1d2c44084bf0a75 0x29ac3864acf8cea 0x190608f864094d7)) (q (w 0x86e4c0851b0435 0x29aa486c2f51219 0x26244504a6b87d2 0x2bfe2a786e095e3) (w 0xfa442684231139 0x2c061da850a913b 0x2b2a581c05f10d5 0x12b40c84acb825a))))) (q (q (q (q (w 0x14bc56584590323 0x24343d08af4960b 0x86c17b811f087e 0xfa406781b1160a) (w 0x154c29585250162 0x1ecc3a342f794d6 0x1b843818709122e 0x14ac05883e905ee)) (q (w 0xfa44c1870c85ef 0x260e2a387088f67 0x1ecc295870d113a 0x3dc13d84d28f67) (w 0x2b2c50f82b5025e 0x253a535c2e10a86 0x212444f85a509ba 0x1c2c50f82b501b2))) (q (q (w 0x1c1c29282e1111e 0x1c241f4852f0e0a 0x14ac535889d0a56 0x33e06782f70f66) (w 0x22cc18a810709a5 0x287c15a812f04f6 0xbde17085431596 0x33c269c4030e05)) (q (w 0x108427f88a4819f 0x2bfc44e44dd883e 0x13fe29584d30e12 0x278415a88a31245) (w 0x86a424c0f7087e 0x1ecc4e981fb03fa 0x2c4067827d09fe 0x7ec09140cf87d2)))) (q (q (q (w 0xbf418a83130437 0x2bf227fc1290256 0x2bcc27f47b385e2 0x3ac39144ff83f6) (w 0x47c333489d8dde 0x27bc43d870e8ccf 0x283c3b4489f8e32 0x27bc38987110f36)) (q (w 0x1cb23cdc7190e2e 0x1c32451c7311096 0x1aea452c7091096 0x1c2a491c0550ea6) (w 0x228c39748a5914a 0x1a3c4de8752929f 0x127a3b2c6930eca 0xbcc56b49bd831e))) (q (q (w 0x1fae2c887ea94d7 0xbde17b827d15a9 0x2b2e37080eb0e05 0x1c0a273c2f309cd) (w 0x1faa56ac6e10aa2 0xee42734ad788de 0x1c0257ec2f3096a 0x33e0678b078a62)) (q (w 0x1122584c1cf024d 0x2b3e3bb8791159e 0x19741c083831601 0x16443b1884d0ed2) (w 0x6ac1024b0188de 0x16be2d78aec9617 0x38635880e10dc9 0x1a8c2828429159d)))))) (q (q (q (q (q (w 0x1ab435586a70d52 0x252e4a5812e959f 0x132a576c51b0ec5 0x2c36237838703b2) (w 0x279c4f786610709 0x16a408b80e70a62 0x17c2c887770c42 0x1a6c356867d0a96)) (q (w 0x4ba1c2c0cf049e 0x217418c82f103fa 0x16ba587c11d1292 0x18842d485af93aa) (w 0x2c3c56885910eee 0x5dc4c081ba961f 0x47418c81cb1342 0x18842d485c90b5e))) (q (q (w 0x2c3c2c887770b62 0x14c4295881115a2 0x252a2d7c525070a 0x13fe08f87b309fe) (w 0x1a5a3b5c46f0ed5 0x13fc4f7884d086a 0x262449044ff8d5a 0x2be44d081770dc2)) (q (w 0x230418a8319057a 0x2b4427f812111d2 0x16bc298852b1022 0xe1227fc0cf0a4a) (w 0x9f413d812f0cce 0xe1627f828104fe 0xb2c43f852b0d51 0x1aac1c28697086a)))) (q (q (q (w 0x9fc140869b0d5a 0x19f2165c0cf09fe 0xc4c48681cb0e76 0x33c34f438585ea) (w 0x16be0ec891489ff 0x1c2a333c1fb025d 0x2ad437047b38a4a 0x2bec17786669023)) (q (w 0x1d8c18a83190a36 0x204438083e71592 0xb2c0d88b050a62 0x1ecc29a84ff04fe) (w 0x188457742cb8a56 0x18845704ab58b22 0x25dc30d4ac98b22 0x1c02577c105119e))) (q (q (w 0x2be62c8862113aa 0x1e0c0dd4afb8a6a 0x2bee43e8afa8f07 0x1d8c3b2838715d5) (w 0x1d962c8865d109a 0x1c4c35b8a770e31 0x14d43b283e70d12 0x13fc13f8afa8ecb)) (q (w 0x13fe29887b30596 0x13fc3d9c9830e19 0xb7433344ff8a56 0x199e18a831905b6) (w 0x68444c810711ad 0x14ac17b82051616 0xb8418a812313a6 0x11404180ec85ef))))) (q (q (q (q (w 0x45c08c854d027a 0x1db42c881bd070a 0x2c3432686450b92 0x14bc35285250d56) (w 0x7f429586a70d52 0x19f4080805f05ee 0xa5406781b10246 0xb8418a89d30396)) (q (w 0x2842076c2cb09fe 0x13c45980ff095a 0x290c15a812f1436 0x4f61708905143e) (w 0x68444c8a3111ad 0x116409e82051616 0x274c0d8852b0a5e 0x13fc076887d05c2))) (q (q (w 0xdac39740ed8596 0x260408b413d8d26 0x5dc17bc8d701b2 0x19342e4876d0376) (w 0x72c349813d00be 0xf9c389413d93a6 0xe1622784c906d7 0x168428d87e50c42)) (q (w 0x274c0e582f70b4e 0x1e44322838485ef 0x26040dd85c70ea2 0x4f417b81770a36) (w 0x14c4292899f0942 0x3b409581fd0a56 0x13fc17089d30396 0x48434f40ed8596)))) (q (q (q (w 0xb84067831501da 0x4ba067c4ff0596 0x9ec140827d1456 0x33e16584ff019e) (w 0x3b633f83870d79 0x283434a85af0e61 0x14143b4413d8e62 0x6be0d7837c8503)) (q (w 0x25ea165c12d15f9 0x25450c42f78042 0xe160038aee86fb 0x286a227c12d1205) (w 0x2a6c56c44ff8132 0x199e09086668b5f 0xada33fc2eb1091 0xe145684695945e))) (q (q (w 0x1f8e3f1812e870b 0x1c1c382882d0ea5 0x21f60d2812e9093 0x11141908377091d) (w 0x240e2ba85710782 0x1b42482c46f1229 0x3dc44a46d184f6 0x1a442a7868292f7)) (q (w 0x1b9c46883ce8d07 0x153c4f286ed0dd2 0x1a6e2a7869a8d23 0x2c443048d18d52) (w 0x1fac4258a0c93cb 0x284613e812e941b 0x24fa50cc39113c1 0x6b425d493f85be))))))))) (q (q (q (q (q (q (q (q (w 0x28ae0f486c69437 0x47c0344a2f819e 0x12c0c582fd05ee 0x1b1c0a281c70382) (w 0x9f418981290256 0x18a213eca2f019e 0x1f8a314c261017e 0xf9c37147e38316)) (q (w 0x1d8c08e89ea8dc7 0x2b444f5c51b15f2 0x27a442e8ae8945f 0x1a4c1c387631196) (w 0x2b4451787170e5e 0xc4c0f281ef0fc6 0x28bc08f8ab493d3 0x284c568827f13de))) (q (q (w 0x1b1c13e89e9061e 0x231213ec70b019e 0x12ea3f5c7eb141a 0x1ab24f4c2dd0316) (w 0x16a4491887913ca 0x248e2c887770cba 0x1af421a803d0895 0x1b8449187310d4e)) (q (w 0x27bc3cd8a2f00da 0x4844f5403d95a2 0x28ba01ecad1007a 0x27a4385803d023e) (w 0x33c363852f08b2 0x12c4097403d84fa 0x1f3c0f8827b0fb6 0x33c01e88250d8e)))) (q (q (q (w 0x28544a8427d8a5e 0x9f418680cf0d8e 0x1cdc57489248963 0x19a402a85628f37) (w 0x1284568859110f2 0x1f6c250879b0e1a 0x27bc568830d057a 0x9f418584b10ffa)) (q (w 0x281c3ee4055807a 0xbc43cdc12f028a 0xc3402a811f05da 0x33c25886c70a5e) (w 0x2ad202ac27d0616 0xbdc549482595a2 0x12e0e3804b04c2 0x35217bc351006d))) (q (q (w 0x12c0a582f704be 0x204123882507c2 0x1ff43ed81ad05fa 0x14bc02a8121023a) (w 0xc2c18684b10d8e 0xf601e80cf04fa 0x12e0f281e90fc5 0x116402589e9062d)) (q (w 0x33c01e852f0d8e 0x7940f48af48097 0x1c2c568876480ab 0x1262040c1ef0a5e) (w 0xfec0d181ad08b2 0x20dc18b82fd0346 0x1544a540818102 0x1560f281e90102))))) (q (q (q (q (w 0xc5c18c82f11421 0x12c0408055106e 0x12e01e80cf0d8e 0x253a02ac2bd120d) (w 0x20dc09740818fd6 0x97e3cb86c703e2 0x7dc18b8a030d8d 0x33c01e804b04be)) (q (w 0x12e1f38718807b 0x1cc201ec52b0079 0xf213ec72d0a8e 0x18ec30f403d8a62) (w 0x33e06786c685e3 0xb2c3f181e91429 0xbde295803d019e 0xbf637385510e35))) (q (q (w 0x1b9a185c2ef13fd 0xd4637686e9120a 0x153c39688c51229 0x1742c2435186a2) (w 0x45c05d80b7154a 0xf9406f8861152a 0x1c5c37686c10d26 0x16a4573870080bb)) (q (w 0x1a4438443fb8eee 0x4642d2874b0c22 0x234405887dd00b6 0xbbc1fd812f0e02) (w 0xb2c09181ef0626 0xfee01e82f7019e 0x1a0a258c9ef15d9 0xc4c0e584b106a2)))) (q (q (q (w 0x27bc1fd890d05ea 0x28421fdc03d05ee 0xf416583fb04f6 0x9ec0908aec84f7) (w 0xc4c177879a87f7 0x1a0c16583510396 0x48413f80cf07f6 0x9fe01e82f704f6)) (q (w 0x1a241c384ab1195 0xfbc1f983e70e22 0x1ddc3c885a900ba 0x1cba02ec5790fca) (w 0x153c37642cb86d6 0x1b8a1b5c73306a3 0xdae1b583e71502 0x47413f82cb00ba))) (q (q (w 0xbdc2a9827b0242 0x1b8c376405d807a 0x176295805c84f7 0x33c3dd89ed025d) (w 0x14c401e805d0da2 0x2a2c53d849680bb 0x97c22c87dd095a 0x20ac185852b025e)) (q (w 0x17406781b103e2 0x1baa01ec52f007a 0x1bbc37486e70502 0x11bc4b9405d95a2) (w 0x2b943a2865d0d52 0x2042c883f70e82 0x97e13b874c819f 0x2422c818f1341)))))) (q (q (q (q (q (w 0xbde33786f084ff 0x112c379892d0d39 0x100440d84230f46 0xbfc08082f7020a) (w 0x68415e82030256 0x25c04982bb056a 0x21cc13f822304c2 0xa544f7803d0396)) (q (w 0x54e0b381528407 0x9fe37f82810df5 0x63c51480f31569 0xc2e4f78009070a) (w 0x4f428d89830ec5 0x100c37a413d8d8e 0x27bc44f8acf04ee 0x1ec084807887f7))) (q (q (w 0x9840358ab502a6 0x3e440d82b5012e 0x21341bf842307f6 0x1c10180810ec6) (w 0xc2c4f78223027a 0x1d2c4244109807a 0x108c2258625027b 0x25e08280971036)) (q (w 0x170a0a9c98f0371 0x9840988153027a 0x3e415d8177012e 0xf4084810504fa) (w 0x27bc18586c70446 0x1bdc13f86f8812f 0x1a9414086a88213 0x80e13b86a70d5a)))) (q (q (q (w 0x9fe56880810212 0x9fc04b82631149 0x164a04bc9ef007a 0x21ec351427f8316) (w 0x42406782770d5a 0x25d2140c9ef020a 0xa04004830b86c2 0xa0407d800887f7)) (q (w 0x6b44a943fb87f6 0x24bc07c8280835b 0x25c01e83fb0446 0x27bc10180ce812f) (w 0x2b4401e89ef0212 0x25e298852b012e 0x1bfc37d85470211 0x164432e8848819f))) (q (q (w 0x28ca101c3850213 0x98c15e826114da 0x16c40408a970b92 0xa0611186c703ae) (w 0xaf4183813d0bdd 0xa0408280f9056a 0x80c0048223017e 0x33c0eb8531012e)) (q (w 0x19ba04bc6c7007a 0x298452e86651276 0x14ec09ec471109a 0x164413a82730cba) (w 0x1c9413e8a211146 0x33c36380970e62 0x200c2c94097807a 0x9f622c82038312))))) (q (q (q (q (w 0x42408280f904fd 0x25c22c827d0012 0x12ec0d68008812f 0x426101818b0932) (w 0x1dd449b8a69139d 0x14c44d1804b0e22 0x17ac1f983ef07ce 0x6b636385910c8a)) (q (w 0x14c43fa85470095 0xf40d64203849e 0x6b429882ca835b 0x42404b83e70406) (w 0x2c1a04bc52b08b2 0x13042b1410987ce 0x1c9c16286590a0a 0xb0433741ad8e56))) (q (q (w 0xc7c2ff812703ba 0xe0c0d68769076a 0x19a413a82730702 0x16440408763109a) (w 0x25c067805d15a2 0x66c33741ad807a 0x10b429d856308e6 0x197433482730862)) (q (w 0x1c942c8808110fe 0x1cc4162872d1442 0x1740d6803d019e 0x14ac084809715a2) (w 0xadc174861880bb 0x25e478849a8103 0x20604081850c31 0x15da067c03d0de1)))) (q (q (q (w 0x1a7a0c2c9cf0942 0x24aa0d6c74d04ee 0x6b43824203857a 0x1c9a0d6c0cf0d8e) (w 0x9f635d871b0732 0x6b41f383f713cd 0xaf43fb41ad849e 0xa062a6870284ff)) (q (w 0xb2e3a98809139d 0x17c4211874b0fca 0xaf418387a30bde 0xe660eb892b070b) (w 0x1c6c2a682030cdd 0x1b1c0eb83990e4e 0x14c4003830a8407 0x33c29582030733))) (q (q (w 0x88c004420380ba 0xb2c38243fb856a 0x17c4211874b0fca 0xaf418387a30bde) (w 0x75c02e820307f6 0x612101c6c7019e 0x213432285030846 0x20020c2c5910ed2)) (q (w 0xb2e295804f08b2 0x1284546449b8406 0x4ac098899f0372 0x28cc27f862902ee) (w 0x3fe0eb80ff0446 0x3fc07785af01e9 0x1b1c3a6818504c6 0x9f207fc52b052a))))))) (q (q (q (q (q (q (w 0x3fa0c2c00901de 0x75c2958185070a 0x80c24d8aaf0d8e 0x3fe0d680cf00ba) (w 0x2a5c0c2c2810e11 0x33c295892b057a 0x14ac1cc42038d8e 0x1d444bc42038406)) (q (w 0xc1c14185eb04c2 0xaf41748177025e 0x88c1fd82bb1476 0x1741018a930012) (w 0x6b436380cf03ae 0x14ac298840e819f 0x3ce36380f301f6 0x14c407c80ef081d))) (q (q (w 0x33c079852b0012 0x33e36380ff07ce 0x1c1a079c5c1060d 0x108c44440cf819e) (w 0xd84210841f0722 0x9d4139879e81ff 0x1dec3ba89cf0702 0x164454b85eb0c8a)) (q (w 0x16443bd41ad83ae 0x141c3b4420383ae 0xe0c0d683ef1602 0x1c220d6c1d70ed6) (w 0x1b842a783858a56 0x153c29586fa8733 0x154c0d687048937 0xf402e86f10d8e)))) (q (q (q (w 0x33e38380cf0732 0x116451a81450101 0x2060c482bb044a 0x161c337819d1399) (w 0x9cc1da85ff03ba 0x191456b876904ea 0xe041c187050b22 0x1bc40848763109a)) (q (w 0x126c36f4189807a 0x5044948460835b 0x161413a85b90c62 0x1d2c3a985410afe) (w 0x11bc31086250c66 0x112c21188cc8283 0x2ec05b814083bb 0x2c1c0ee803901fe))) (q (q (w 0x1c9a07fc1b1049e 0x3fc373854f0a56 0x298a07fc1ad15aa 0x42407f4141831a) (w 0x17401e80810312 0xaea040c2cb019e 0xe6407fc18b0446 0x20406781890012)) (q (w 0x5144d4826083bb 0x254c17282e9025e 0xe6404980990316 0x2040ee81890012) (w 0x107202ec0cf00ba 0xbac1fd4081887e 0x1ba42a8871c819f 0x17602e87068313))))) (q (q (q (q (w 0x1c2a0eec0ff0011 0xf14088405d80ba 0xad4120851d008e 0x108c1758573056e) (w 0x1644310884d15c6 0xadc4c58778808f 0x8960c788070576 0xb2e4388459007a)) (q (w 0x2ec05b832b0bf1 0x2bda1ccc9171232 0x11c1f3804b0852 0x201c15e85910cd2) (w 0x174165818f11ca 0x172023c87108b2 0xf44388459044a 0x1c8c2828672844b))) (q (q (w 0x239440384a1057a 0x1c7c112818f0932 0x1744388459008e 0xe5420540478a62) (w 0x89637d86f30d66 0xb2e37f89a310f5 0xce43378aa30609 0xfec1ca83cd057a)) (q (w 0x109421387190e6a 0x184c426876310f6 0x102e2c885eb0eee 0x126e21485611195) (w 0xfbc1f9804b141e 0x1b1c165840b07ce 0x2aa2165c5910cd2 0x10ac1bf866f0396)))) (q (q (q (w 0x8964268763044a 0xaf411283e7081d 0x125c1ad80cf07f6 0x17425e82cb095a) (w 0x11c29886c708b2 0x14ac02381dd007a 0x14ec13a813c844b 0x1d2c282884b126e)) (q (w 0x4f62c885eb0cea 0x12b445a8323091d 0x108c1bf813d0e46 0x1c3c1f3884d0ec6) (w 0x1c6c02e86c90a62 0x89438f803d0dea 0x11e295804703ba 0x1afc09ec8fd0321))) (q (q (w 0x4f413e42258e6a 0xe411283990e1a 0x10ac21383e708b2 0x21343098423084a) (w 0xf9c363877710f6 0x17402385310e02 0xf9c3b08ae28073 0x63440385310e02)) (q (w 0xe602e84590072 0xdfc40688590f11 0x21343b1874b0846 0x14ac01c413d8cea) (w 0xf9c43d870c8073 0x201c0d1844e844b 0x894380427d8322 0x125c25b8362844b)))))) (q (q (q (q (q (w 0xdcc1b142cb895a 0xb2e24b82cb06b7 0x17401c8225095a 0x19a424d403988b2) (w 0x14c401c42258b22 0x4f439140398a56 0x158c0cd84728817 0xb1432c89370a76)) (q (w 0x19742f5842d0a0a 0x21341b385910cd2 0x1bd4205840f8ec6 0x1c7c372871b007a) (w 0x102e02e870107ce 0x5160f681450381 0x14c402380390815 0x16442f586468073))) (q (q (w 0xe62958038808f 0xa0c4db816904c1 0x1e8c56e81cb017e 0x4bc21582839192) (w 0x88c15e82e50d7e 0x241f383fb019e 0x223c40387f5031e 0x116456c81050df6)) (q (w 0xf4295854d049e 0x412067c03900ba 0xa0e56d82230506 0x27c13b80bf15b9) (w 0x140c4ac83c50f56 0xa0c211880d116a 0xb94387812f07ce 0xfec2988223057a)))) (q (q (q (w 0x223c256818f0012 0x116456d8105100e 0x68c0c842238dea 0x14ac1114191900e) (w 0x17401e8039019e 0x14c00389748073 0x1acc2118a18819f 0x88e43c884d11f2)) (q (w 0x3fe07f830b03b9 0x14ec1c8845d0799 0x108c32e861313c2 0x16443bb82230d66) (w 0x14143798879109a 0x1bdc01c85310df6 0xf437f89a3007a 0x158c23683be8447))) (q (q (w 0x33c15b42838a76 0x20b414140cf87f6 0xdfc32e86690396 0x1c343b185910cde) (w 0xe402e80cf057a 0x141433542838446 0xa0e29882828617 0xaf43e185010cdd)) (q (w 0x33c38a8a0f126e 0x17ac1f983e70096 0x1b1c29885910cd2 0x88e01c82230506) (w 0x88c0ee818b14c5 0x172111c03908b2 0x232a141c223027a 0x9cc2c38aa513f2))))) (q (q (q (q (w 0x7340e885eb060a 0xaf433785910396 0xf9c067867f0d6e 0x1b1c4d1853107e6) (w 0x88c01c803d0506 0x15b4241422380ba 0x108c3d181cb0507 0x14c407f43bf857a)) (q (w 0x22111c0390446 0xf341b08701074a 0x107c1c888f908ba 0x213429d8423083a) (w 0x1b7c477865d0a0a 0x1bfc37b87770c26 0x19ba1e2c6fb1346 0x2984332858714b6))) (q (q (w 0x9cc13a853b0682 0x1d8c425865d0cd2 0x1c242828591109a 0xe4111870d078a) (w 0x2512111c109007a 0x22cc4ac43c58482 0xf9c09e43fb901a 0x17411185310e02)) (q (w 0xd1c1a580d4827b 0xd1e1fd841c8447 0x1ecc09ec52b0279 0x109e1df86f08817) (w 0x33c21383e70e01 0xe401e841d0a62 0x172067c05d0816 0xfee067840b07f6)))) (q (q (q (w 0x33c1fd84130f15 0x102c22c803900ba 0x102c22c805d04fa 0x27c05f88d0819f) (w 0x1d2c29f824b04ee 0x189428188d30772 0x104c1df844b0ae2 0x6b41a384230872)) (q (w 0x50424b836b0012 0x33c29884ad01fe 0x17401e84590816 0xd6201cc039027a) (w 0x1b8201ac489006a 0xe204fc70d0a96 0x10d435940398a56 0x26ec42640bf8dfe))) (q (q (w 0x1164401800901de 0x283c11240cf820a 0xf9c1f783f30e1e 0x41429880cf0096) (w 0x33e01c805d097a 0x3fe2a383e70615 0xe44018aaf019d 0xe5420840cf88b2)) (q (w 0x109439587350732 0x103c07a410590f6 0x41438d871f0e46 0x26ec1b381170156) (w 0x1d8c2d486130bfa 0x2b4406c8777109a 0x65410c40ab8e02 0xf406780aa81eb)))))))) (q (q (q (q (q (q (q (w 0x2ae08485310072 0x200c00480f11049 0x33c055810908b2 0x200c00440ab8072) (w 0x201c1578902819f 0x33c0778459095a 0x2ac01c805d08b2 0x3bc07c80ce81df)) (q (w 0xb2a067c4590072 0x116401c84ad1006 0xbea077c05d0156 0x24459857501e2) (w 0x200c24b895f082e 0x33c07784ad04fa 0x17401e84590156 0xe4a01cc52b0072))) (q (q (w 0xdd41ff40ab872e 0x75c3d340cf864a 0xe9440d40ef8eea 0x4261318a22820b) (w 0x127a09ec75b1471 0x6a402c41ad944a 0x23da03bc07700f6 0xabc24c407b8a3e)) (q (w 0x1fec36641a98aea 0x8961768a6e8433 0x213431687c111d5 0x4ec2e2424b90ee) (w 0x2a3c1bb860a8597 0x1ec408a42ed86e6 0xc861908908864b 0x29521a3c2730b01)))) (q (q (q (w 0x7ec4e54359823e 0x1a3409d868086d7 0x1a7c463889686eb 0xdde37887070d9e) (w 0x266a1c9c11d0525 0xe5e18281cb057a 0xe661bd83730f99 0xee6392813b0dad)) (q (w 0x1c2a1cbc3970611 0x4ec2e843bf905a 0x1c444c686d487f7 0x103e01081548817) (w 0x10460e0859d0389 0x1914226836d0991 0x1d21b6c3810c42 0x3dc1734425824a))) (q (q (w 0xe9e1d3811885cf 0x22c2fc442780be 0x56c4b4445d875a 0x6ec0418045002a) (w 0x172408c8117037a 0x255200ac2370eda 0x58423d40838972 0xc2400a830688e7)) (q (w 0x1c50440158bea 0x120e0ec873a88f7 0x1dba244c1990b0d 0xe54427449b803e) (w 0x90c2b944b18a9a 0x13fe4d388f68487 0x97210cc6990431 0x1dbc36345018422))))) (q (q (q (q (w 0x16762568a908a3b 0x11322d7c4b911f5 0x15ca2e0c79113c6 0xe841e345c58f7a) (w 0x1102123c2470012 0xdc444843a1895a 0x16743814371892e 0x15d21e3c7090a9a)) (q (w 0x12e440382ed0346 0xdfc414867a8883 0x12142a288cb04c6 0x121637884230f7a) (w 0x16764be837f1195 0x14c406848506b5 0x14e40384ad092e 0x108c1b9859d064d))) (q (q (w 0x17460e5866e890b 0x68c0978487136e 0x14542428575057a 0x201c24b80530a2e) (w 0x14e40784ad0de2 0x1702242c4230899 0x6e407985c7057a 0x1b840c586c7147e)) (q (w 0x25f42a781cb06fe 0xf1c3848177047a 0x12b4378851f100e 0x14c2908525101e) (w 0x27c41bb86c680a7 0x151424c82890316 0x4bc24585250a46 0x15c42b782e90846)))) (q (q (q (w 0x219c28689d700a6 0x1bc415e80f28513 0x146c148869e86ef 0x210c4ae8091012a) (w 0x108c20b82b5089a 0x171c3c883770aea 0x1b1c51f81d70372 0x126424b81770316)) (q (w 0x14d409785250bc6 0x275c02987070de2 0x1c0c2a786e10512 0x25628f87090a9a) (w 0xba424e8417056d 0x1c0c04a818711ce 0x1c242a786e10a9a 0x105c24f40958a3e))) (q (q (w 0x15cc292895c8513 0xadc15989530512 0xa4605787ac8513 0x1c0c2a782890dc1) (w 0xa2628f87090a9a 0x5ac0b780790a35 0x131c1bf846d0a8a 0x17c402d87e50992)) (q (w 0x28fc0eb83070fa6 0x1f2a1bbc5250e0e 0x26a42a2816d02d2 0x233c0d783770d8e) (w 0x15ac17582e5025e 0x14c14482bd0ada 0x1b842a687030de2 0x128428f87090a9e)))))) (q (q (q (q (q (w 0x107a0b4c095096a 0xffa144c56d055e 0x1c0c2b985150a46 0x131a1bbc7090a9a) (w 0x17ac32283090212 0x6e42928a3e8213 0xddc2b481090ea2 0x62c36381d70512)) (q (w 0x12840b48177092a 0x153c38186e1012a 0x1bc428f87090a9a 0x148440780530e0e) (w 0x4260108068812b 0x1bc20b4c05106b5 0x13ac43b4289957e 0x266c4e4831886ef))) (q (q (w 0x266a18cc18b03e2 0xb760c082dd03ca 0x7021e3c2870625 0x55a1ffc1c5081e) (w 0x75c14841578042 0x103e1c3844c8523 0x6840d589bf09fd 0x12d60c583968917)) (q (w 0x1322275c80f0931 0x14361c3840f132a 0x1536172885f0ae1 0x267a2b5c18b100d) (w 0x57c2d645c193ba 0x72c236874e82bf 0x1d7a2d6c4d5099e 0x1464523460b84e2)))) (q (q (q (w 0x186650986c68a33 0x11ee0e2847b00d1 0x21c1d580430bf1 0x17f41b289271116) (w 0x1ddc2d48117001e 0x213419f80df1142 0xf942ff40439196 0x5ac561433f87c6)) (q (w 0x22021b2c317062a 0x1f322fcc5470a0a 0x77c1a3461f895a 0x76e183830503b6) (w 0x77e17282e9025d 0x1b7a01ec5250079 0x1ba21a3c6ed04da 0x16c2312c71d01d6))) (q (q (w 0x12e43ed4629910a 0x844441463b8252 0x19ae0eb81b88c8f 0x522199c33308d5) (w 0x124c521467383da 0x13be27784fd148e 0x1ce2341c34d00a5 0xcb2344ca390f52)) (q (w 0x724363433b8676 0x7140b1876e8393 0x26455046918316 0x1a763c6885c8d33) (w 0x1a9e18a823b06c9 0x136a354c1770f05 0x70226dc6390cc6 0x87610e814514e2))))) (q (q (q (q (w 0xf3a31cc65309d1 0x19d4308884d13fa 0x1afe4c787068d6f 0x1262364c1d70cf5) (w 0xd0423946d18316 0xf1408386948683 0x11ce1708a4311ae 0x26aa371c2af146d)) (q (w 0xf9c3a946eb825a 0xc8c28a85c48de7 0x17161f3844a8a2b 0x1bee191839d12b5) (w 0x1c3e0fd828b0621 0x14a388c2eb11b9 0x48438740538a86 0x1c5621e84b68e1f))) (q (q (w 0x1a72067c37b019d 0x149403d437b85be 0x1a0e2a1868280f7 0xd2245c1a70915) (w 0x92412340358646 0xe629a8038848f 0xc2a124c5470af9 0xe3401a430b8a8e)) (q (w 0x20bc277809a806b 0x197a04dc2e1056a 0x7340af438d87ce 0x1a763c985c48afb) (w 0xb3401f8011033d 0x242c44389d9111a 0x17d43b685d7060a 0x252408e8364859b)))) (q (q (q (w 0xd6e20b835a8e2f 0x4ba38cc04d0d21 0x1c644a3471f878a 0x1c9e4d081c48e33) (w 0xdc426a8ac5099d 0x1b4a1b8c97f095e 0xffa257c6a3015e 0x1c03441838306)) (q (w 0x8bc0cf44cf800a 0xd1e1a386ca8e5b 0x1b5c37c826d0e5d 0x15d441883128e67) (w 0x10e21580428e6b 0x1ce239dc3711159 0x1d5c08b474184da 0x15643c8840e8e8b))) (q (q (w 0x19bc183858b0be6 0x21b412f41e383c6 0x1c14383869f0e16 0x1ac416a86ee84bf) (w 0x25dc21042d58fae 0x153c36c4421883e 0x24cc36e45598d96 0x1b6628f88108b17)) (q (w 0x1c2a3a7c9870d9d 0x1c823abc705139a 0x1d8636c86ed0aa2 0xa9402281950b79) (w 0x13e44f042a7854e 0x16f61ca865a89f3 0x196e15b86990565 0x1bc2070c6b901c1))))))) (q (q (q (q (q (q (w 0x18da34cc6b50586 0x168c2ee8a391126 0x1b4a2d1c5a50b12 0x22dc1bb47659566) (w 0x165a258c3950962 0xac050832f0bee 0x34406983b10466 0x22ac2d2808d0b32)) (q (w 0x34a015c3ed0232 0xac2d2800d0b32 0xfb4057891d0232 0xf4359400d84e2) (w 0xae13882770d5e 0x1a5a046c2450485 0x8841b2402b8056 0x2702050c2b5056e))) (q (q (w 0x18741b840d1850e 0x8ce1f3876281a7 0x127a121c7150699 0x1df4497427790a2) (w 0x12b445c88ac865f 0xdc616d8abc869b 0x1e221d8c2db0c2d 0x28140e345978742)) (q (w 0x75402f80148b33 0x13a41ca82c683ab 0x17c34742c789da 0x17de0c28762872b) (w 0x16c20f1c38703c5 0x1cf43a341d583aa 0x14ac11546178e72 0x24bc363422b84c2)))) (q (q (q (w 0x81e09582068a57 0x5ce1ab81730921 0x9cc13a853905e1 0x112425f85f885e3) (w 0xd5e2a385910c42 0x161c33382c90d61 0x158c33282370d66 0x98c25e80ed097e)) (q (w 0x8dc24440ed82c2 0x29e2224c5630992 0x11242528931045e 0x11d45308a5d01da) (w 0x14143b4853b02c2 0x1974322802b085a 0x19d432985910cd2 0x299c357402b8a8e))) (q (q (w 0x1acc25280ed807a 0x298417888bb0892 0x19a401583f3088e 0x151c2c886450cba) (w 0x1aca015c42d0a0a 0x1ac416a82c901da 0x212c36040ed8aa6 0x194c22985fa845f)) (q (w 0x164432e8a270cea 0x29743e2862f0c12 0xac11783e707e6 0x154c4d8842d0862) (w 0xae36085050a8e 0x11dc498823114f1 0x14142a3853d144e 0xa5416b422f894a))))) (q (q (q (q (w 0x8bc178823701da 0x128c2ff831f0bce 0x19143348653094a 0x164433a887f0bf2) (w 0x164432e85470a0a 0x151c36083ef07e6 0xd5c48940ed8056 0x151c01580ed0b22)) (q (w 0x1262015c6c10a0a 0xec422c40ed9436 0x202c0f889970e4e 0x148c380422f8316) (w 0x3b44d08a128463 0xf9c46f42c98316 0xb5e537836485ab 0x19021abc1d9084d))) (q (q (w 0x10fc06e444785be 0x57e0af853c81bb 0x271c47b84731385 0x1dc2224c03d0316) (w 0x9424d436986d2 0x11de138825a804b 0x15d2141c2831019 0x108c426435b86b6)) (q (w 0x8ac1e282608913 0x30e00280c30296 0x5360a5814d0071 0x19a115c2e11425) (w 0xa5c3364491829e 0x104224dc8a10c5a 0x38c35944a3899a 0x25c44a682a4897f)))) (q (q (q (w 0x133610885d70b1e 0x1c2229cc5270e11 0x14a438445e78a3e 0x191c44d83768a53) (w 0x188428645fb8422 0x62c1d8450d8c8a 0x8ac0f481e5025e 0x112617084488457)) (q (w 0x250c02489fb1321 0x126170818b0566 0x146c06a83e10e89 0x1dbc02d80170246) (w 0x1240048025029e 0x254c11f844908b2 0x62c06c81070566 0x8ac170882f1286))) (q (q (w 0x4bc4e1830f03de 0x4bc4fa81f103d2 0x62c27f404983d2 0xb8401e80490626) (w 0x60437540498456 0x12601e822b0092 0x7a638e83570d15 0x8ae01e81870dd5)) (q (w 0x143c1abc7e70625 0xb8401e87850342 0xc5c24588388893 0x4b4170803d062a) (w 0x28b458583568917 0x4a4170803d1132 0xe3431186da86af 0xacc2b882090a06)))))) (q (q (q (q (q (w 0xa3c0d580d90846 0x2843d0836504c6 0xb843808315062e 0x28601e822b025a) (w 0x188c3b686c5022d 0xc5e1f3853f0cc6 0x1c0418b820911fd 0x284090804905c2)) (q (w 0xe3218bc03d04c6 0x235c0d288990846 0x98c380831701b2 0x69428184e6834b) (w 0x276429389b8834b 0x17c08c85a50b12 0x69436d8693017a 0x8ac3808263051e))) (q (q (w 0x484024803d0d8e 0x13dc24e41a58142 0x6ac44c85710d2a 0x6942da89d30342) (w 0x8ac17080a1023a 0xd5c08381228143 0x1244e98a6b03ea 0x284224883d0916)) (q (w 0x143c27341a18456 0x8ac05081a10526 0x28601e812d0252 0x10fc0c284b103d1) (w 0x108c38482e10246 0x1a842a187010d8e 0x7ec0bb85030092 0xd94050812f051a)))) (q (q (q (w 0xb8428f803d11ee 0x146c2fb41a18a2e 0x7ec2a283e1134a 0xa340b5816d092a) (w 0x147c09788f70452 0x2840d08a47007a 0x220b5c54305c2 0xc8419a81a58052)) (q (w 0x12540c782b10842 0x11cc24f40cb8196 0x1cc29081510196 0xc54585811f00de) (w 0x4ac11d821f13a6 0xf4407851f02d6 0xb840d08a470092 0x23c05240cb8a86))) (q (q (w 0xa1c126408f8786 0x4bc10d828c814b 0xb5c083808f014a 0x68406582b50566) (w 0x19f2047c0a105c2 0x5dc0f484270806 0x1b1c17088f511ee 0x1a8450e8543007a)) (q (w 0xd940248701056a 0xb8428f803d11ee 0x4bc14681fb0396 0x296050808f11ea) (w 0x12cc02b81110245 0x257415880070122 0xd9414681fb014a 0x226447a812f11ee))))) (q (q (q (q (w 0xf428f808f105e 0x274a02bc0a105c2 0xf447b84ff159a 0x1624432408f85c2) (w 0x4642cd85a502ee 0x26c29940918276 0xc5441c82450476 0x29602b82e1007a)) (q (w 0x32e28982210135 0x112a083c03d0d41 0x175406d8791154a 0x1ad4238825b064a) (w 0x47c3fc827100c6 0x1a1c382870b0122 0x29436382e1147e 0xf4380805713de))) (q (q (w 0x242088c1070092 0x343ea409180be 0x244394800d80be 0x44403681230202) (w 0x27bc05286c705c2 0x41c024870100ae 0x1b601e86cf0d3e 0x221a048c03d0d9d)) (q (w 0x96410482b501b2 0xf4430a876d0bae 0x1704249846b0652 0x5940b8852709fe) (w 0xb840fd831304c6 0x139442240a5807a 0x1e402d88a110aa 0x4c4235834f02e6)))) (q (q (q (w 0x1644378329064a 0x36402784930966 0xc3c3f689a713ba 0x13e097811f04c6) (w 0x1c7a083c49508e5 0x228406c87c90912 0x87c2104111830a 0x28409780cb0f92)) (q (w 0x97409881a482cb 0xca4422858909ca 0x4543da88a10b4a 0x59406c80fb01f2) (w 0x27bc04887010222 0x15c09780cb0e12 0x235422241118142 0x15c428c83730482))) (q (q (w 0x41e17081071132 0x1cc037896b0221 0x41c384804f13a6 0x1a84052812f0196) (w 0x15c036809113de 0x47c050803d0e02 0x8044ef8312809f 0x1a84052812f009e)) (q (w 0x284170870113de 0x244036803d00ae 0x17c4ab8a46809f 0x1ce2de886b0a06) (w 0x36039800d0d15 0x343498b030e41 0x245c02f8868801b 0x34039c6a30cfa)))))))))) (q (q (q (q (w 0x48c36381010cfe 0x1b422d80490e02 0x27bc25e804f0122 0x36065870900ae) (w 0x2840068405025d 0x3601e86a100da 0x1cc0bb840303d1 0x1c042938709011e)) (q (w 0x15c4f7800d00da 0x124363803d0d42 0x10fc27c400d809e 0x48c006867f01ee) (w 0x221a006c2e1009e 0x3640488701108e 0x91441784230fda 0x15c01e883913de))) (q (q (w 0x36170800d062a 0x13e2568107092d 0x4bc0a8820508d2 0x274c01e837b02c6) (w 0x2843c683150242 0x15e006804905c2 0xdec0fe804f025d 0x2843c6831513a6)) (q (w 0x6b2027c00d05c2 0x1aa44a9849f15a6 0x72c06c86c71302 0x106c2b4854480db) (w 0x33c1d483fd092a 0x2b3428f807b0a2a 0xc54090820502da 0x1e344e9804905c2)))) (q (q (w 0x20ba039c0a1001a 0xccc3de88131046 0x1ee002803d0a66 0x26c4ac85690835) (w 0x2b34158849500f6 0x1024039820502da 0x48402b806d000a 0xc54027837b13a6)) (w 0x12417080a10f1a 0x57801a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,1139528366422450328),(10,1950094376000937998),(18,102816082485383),(21,9150287690829002579996),(26,72845750544066088493457553),(28,126456119214201),(29,68723436568605),(30,1581239),(33,67076316684317),(35,76472675207523408401670200),(36,139101174456495),(37,1135024762164027481),(38,15167774859),(39,9335137993066406224059),(41,139104932995288),(42,14020376745076430102620),(43,626469297072106783629955653787),(46,1117024664419754118),(51,842269348726972551),(59,515044717463179285298995609736),(64,1139531116342124698),(65,1139543210836074669),(70,139102986379445),(71,626470808745795557088709394576),(72,1581110),(74,1139547609419481211),(75,9335047907877907153050),(79,16912957563),(80,1139528366422450349),(81,76472675473257231524511897),(85,34759827421229969580310534),(86,9150404801458388541468),(95,1135012669683376192),(97,626464157661498782072014315655),(102,8929066404873044705419),(104,1121502422638174368),(105,132506319429812),(109,224852074258438),(110,1139531115805499549),(112,119859250954267),(118,1135039062660849834),(119,4169256925423617753102),(121,2398346971951317467174),(122,282266651374322594358569009170),(126,102265051635847),(127,4612231017210393059388),(129,1139543212379472041),(130,990912328974688403),(132,91818885767306),(135,138553096355963),(147,222104838832168),(153,4611951761045328355370),(154,31131758528153741401669642),(156,213858971246598),(158,13909362977973501091862),(160,124259512213643),(162,1085468127255675049),(164,1040428282691272873),(166,100617059360889),(169,11142698173774585741350),(171,1035927981531652239),(175,62476170260689030679217743843805241388),(180,121510666264731),(193,8486322025807343886504),(196,1080983769819603056),(200,9335137993064728445102),(207,34456525915544701768908806),(212,9335115475068671975579),(215,130302598029450),(225,792729752825872427),(228,93469629595694),(234,67074571755537),(237,14316114619604186660881),(238,6899906538516784431238),(239,139100906021032),(241,563012080190849041),(252,132503232192657),(257,4501550551667818635311),(259,1080969475833340048),(261,2176950012070290743302),(263,213858702778378),(266,111830139842387967987900435),(268,1116998272919207993),(270,72844680538322124993282214),(273,7416487435122425118868),(274,1121502422235349149),(279,9298194947179332100238),(280,2039894),(281,67078330179664),(282,7545972485668694533214476157222994),(286,139104395796656),(289,9335169527061702992089),(291,544759813944144032382082695302),(292,13651153631026661179442),(293,4612235524108555132988),(297,4501275802402191499290),(303,9150666050924544794671),(315,14430060714),(317,1117010367815032890),(318,76473708765689471380701358),(319,6973162020229423120398),(320,14630740083),(321,9335151512111961055408),(324,136352328237113),(328,4169256924873861939225),(339,6368978691052274390141319340474408),(340,16643727447),(355,7505115541021876608069090694324274),(356,1135039062660833455),(357,4501469454986473979918),(358,1072090531617024569684957519901),(362,1585335796432035869),(364,57495520284459820070003692962251505690),(366,106115422871725),(371,8080516178031825715357),(374,132505983885485),(376,4237642504136588206037513102334913111650738233),(379,105561304039472),(382,1035947773545898086),(389,4612231017210393067580),(396,1085473625619161248),(399,222656742391880),(400,121510666248348),(407,8965959889170763694214),(413,1468222412562161670),(415,224306345467980),(416,36271648864106050285371436),(419,9150449853955188408377),(422,1139543212044296410),(424,1116994970424639603),(428,869298093920854161),(429,9335115462422140510346),(434,869298094256513184),(436,4575283467173063131176),(437,1121502421430042769),(438,226506979254320),(439,193530690240599),(440,1094480824873951386),(442,8486322008206566809616),(443,549502933931802674),(444,435806883542358030672054009992),(445,869297543963713689),(446,103366643605651),(450,1499250),(453,132505379938449),(454,544999332760969272),(457,614076596982460083579682824349),(458,1080943082922696719),(459,11806758476523107786808),(460,121509793718447),(463,9335146996416699236506),(464,1139543210903273660),(467,216198623455789070),(472,1094480824873951402),(475,34155253821948813988233265),(476,8855473083357954695207),(478,14832836817),(479,138555110080629),(482,139102986346675),(483,1121502422705283248),(508,119311441690777),(509,31131869222130632009891854),(510,136903761952921),(511,8486322025807343861928),(515,3210026233591258021926),(516,119857237680263),(517,69521130654015936266649614),(518,1085466478122467473),(519,193521630543889),(520,8597218666330316988586),(522,792729753027223687),(530,475422173577717847109814812808),(539,37480131907821365445066780),(544,1139543212044165293),(545,9335169527061367455961),(547,1085473625619013777),(551,9335169527061702738093),(558,28110587807869520008265734),(561,13208413754460270542886),(562,891425031574052344718489354278),(571,11437526291493953937430),(573,6494042137349443420294),(574,11437526291494759424041),(576,1085497268072161425),(577,1360149213027319825),(578,23624130640),(583,9150670557827942711496),(584,1040434330005020807),(589,4501298320400261242902),(593,72846525437937515333279914),(596,4132561606655254822952),(597,7464233779847732961745848897241160),(599,981884784526180375),(602,1441254696840339512),(603,9335169527061703000269),(605,1135039062660710570),(607,7084252335878412132379),(609,4501550551668355506232),(614,8782719166170007879066882278883383),(615,9866182799),(617,14630445081),(621,1069617372876151744336341958694),(622,76171292834325781498192026),(625,93696068076206599713513494),(629,16712040618),(631,1139544311622803643),(639,8929070911222122463402),(640,11437499272096353927190),(645,7626493056676983223126425174900808),(646,124528694342105642031251473),(648,1139544312226996437),(653,16107307089),(654,102815478431790),(660,1761394),(661,102816283836462),(668,1892466),(673,139104932995265),(678,1139540460647653546),(684,1089973376619864118),(688,7707625171273973753493712152436808),(691,1292558934397468686),(693,1139543212044017839),(700,3473530),(701,213856219643910),(702,277330306866150151540777033775),(703,216055242899462),(704,213308745809960),(705,222652312666118),(706,224851335921670),(707,224853617901608),(708,3449143),(709,1135009372893569078),(710,28790456400),(711,3547451),(712,3383418),(713,9298240001317547622554),(715,1139543212446777532),(716,74962293209700666021634190),(718,9187564045973414953052),(719,6493907013966452818001),(720,3383583),(721,710635919714376543991970873366),(724,3514655),(725,2351226),(726,72846488431799449416114232),(727,1139543211641249949),(728,3539066),(729,459421591307386920),(731,162181455118376),(733,3186987),(738,193522167414871),(740,3547439),(741,3186995),(742,5350195369497797992497),(743,1589801458478759958),(744,97314966872124),(745,1400676665629884454),(747,3547447),(749,227053110976534),(750,3416379),(753,983126),(755,2039922),(756,76473708738656327737770163),(758,37783433390979285512585272),(762,3547457),(763,133055537414224),(764,563016481593196636),(765,544759810475719256670713864234),(766,3514715),(767,224306009833544),(768,3318099),(773,4501550553317622865945),(775,3383639),(776,3449175),(777,3514711),(779,4612095881731566403606),(780,103366643810350),(781,120410617634955),(782,132506319544525),(783,1139543210433405103),(786,1080983769819512859),(787,3023201),(788,549469394464718870),(790,67074571862072),(793,3383655),(794,3449191),(795,11585073225236054728730),(796,15532708012997374394418),(797,9335169526511208628397),(801,1445703312900284454),(803,4501523500381562552346),(804,4501469454986541129742),(805,76169411027715291604025498),(807,3383667),(808,3416435),(809,3449203),(812,68723839295536),(813,8043627195683057139855),(815,544999332760977464),(816,1842129483595890698),(818,1842040971433844776),(821,11142342363015744405542),(822,549469944556175382),(823,67074571862064),(824,1035929631336022183),(825,1085494515534741673),(826,3440762),(827,195164521971718),(828,549487538889867286),(829,67074571829296),(833,139104932995276),(836,37783174906860530037088278),(840,102816082632846),(842,8154375214670621786268),(844,105563585749051),(845,837753101829955608),(846,176479737184343),(848,117659959230487),(851,869298094189404320),(859,8080367525703514251286),(860,119857236893723),(863,131954280636463),(868,549501281308704815),(872,129757540212911),(876,16711630971),(881,8080525187430506422427),(885,9335142475223409205418),(889,13872496542763753201751),(893,1139531116678127770),(903,869298093518168209),(904,1139531114798792861),(906,9335169527061702992077),(907,869298093652418713),(908,1017933375103951017),(911,1139531664017686696),(918,34456525938062699905761286),(921,9150666030035837517881),(922,911200341589567198147782778960),(924,1441220604597854264),(925,1139543212044271796),(926,2629919),(927,1139543209829310624),(928,11806479223652350386231),(929,292764765326065678),(932,116560246309013),(933,3449209),(934,36574175471422335386845231),(935,1540331134025130066),(936,3383599),(937,13872496542763753201752),(938,1035947773545725979),(939,13577920657409239253040),(940,1121528813870096557),(941,3088695),(942,549472143847866394),(943,549505682778030136),(944,119859250684024),(945,8188002384),(946,981886985562406939),(947,3481959),(948,4501550553319300980824),(950,3547423),(951,102816082608270),(953,11142297321521979711530),(954,1441214007528063023),(955,3506298),(959,11437526296992653131814),(960,129754184671371),(961,216198623455821838),(963,2629947),(964,139104396050640),(965,139104396001482),(966,106115288629401),(967,13023964333069822558268),(968,3514721),(970,21542699088),(972,50582903799830),(974,102814874558598),(978,3481903),(983,1292563332980850710),(987,3088727),(988,2547999),(990,139103053766856),(991,1117010367546597430),(994,213310893555784),(995,106114617417881),(996,1139516821147631770),(998,129755929600175),(999,1085473625686343855),(1000,133606502359210),(1001,2398346971951317434382),(1004,216198623187353614),(1007,1035930179346415643),(1008,8187461646),(1010,3481969),(1012,8486484158686758821927),(1014,102816753819802),(1015,17833685210871661313736710),(1016,1918659564040838266886),(1017,1693419988129865753),(1019,2398346971951317467150),(1022,76171218835662161023672476),(1023,13208332681418425950255),(1025,15167873163),(1026,1085497266260017296),(1027,139104396001450),(1030,139104597450972),(1031,2040035),(1032,16241868923),(1033,1139531116342493384),(1034,986406529451647123),(1035,2398346976349900914710),(1036,139100838338653),(1037,990912328639144083),(1038,842269349196808334),(1039,139096073543773),(1040,986406529451376791),(1043,562985691509047338),(1045,9335169526511208620205),(1047,1139544860908855483),(1049,132506319282349),(1050,134704738697353),(1053,1094477526070542490),(1055,193521630511121),(1056,139102919434394),(1057,193520221216793),(1058,396364601467551766),(1061,563016481593032760),(1062,8188035160),(1064,1859799),(1065,139104597278893),(1067,72846488431799447537066040),(1069,1085497268139204777),(1071,134702725243050),(1073,7933050323380293140618),(1075,139103389311181),(1078,16644243545),(1082,6107389974),(1083,3407994),(1084,68727664738333),(1085,8389353560),(1086,130304208887976),(1091,157236001693722),(1094,1396163716999209010),(1098,869297544366366874),(1100,1139540462862344379),(1102,1135026965348057115),(1104,8187494422),(1107,106115489013809),(1108,792729753094414482),(1110,1139543212044271820),(1111,1085473625619144864),(1112,508966137426739217),(1113,139104395952309),(1114,9335169527061367455956),(1118,132506990485680),(1119,1085495067505336465),(1120,1085473625417654417),(1121,1085473625417687185),(1125,8188035152),(1127,120960977428619),(1129,136355885252787),(1131,1139516821147566234),(1132,134706483789994),(1133,139104395952316),(1136,1089975025887764626),(1137,8929066404872709161106),(1139,139102986395821),(1140,106114214731921),(1142,106115422855322),(1143,27716902971),(1145,1139544860908806325),(1147,8929070911221921120426),(1152,157233853972505),(1157,157236001693710),(1159,9334921798840191492241),(1160,193522167373904),(1162,508963938403483665),(1165,37783396492985339442855992),(1167,1139544312226742453),(1168,549472143847800858),(1175,102816284008602),(1178,224854087524358),(1179,1441220608355999797),(1180,1747432393037717551),(1181,1819489987075645487),(1182,102816485294234),(1183,986394433816969373),(1184,132506319184045),(1185,103366643802266),(1187,1017933375103950986),(1188,106115020071065),(1192,106115557187752),(1193,103366643761299),(1196,136355885244596),(1197,1139531116342476954),(1198,1103514961828012178),(1200,1950085030084952078),(1201,114912589840528),(1202,1819486138248028170),(1203,98416425255046),(1206,164380478373928),(1207,549465545972727846),(1208,11437499272096421175334),(1213,986394433817034909),(1216,9664061455),(1218,16912711773),(1220,12483526683),(1222,391843957598208014),(1225,164378196393990),(1227,106114953126063),(1228,85221816000646),(1230,1697181528371671154694),(1231,9335169527061367193780),(1233,105565397917760),(1234,986399381686542483),(1235,102816753819818),(1238,139103389049005),(1239,139103388950701),(1241,1116978479696125980),(1242,1117012564556595289),(1243,139104396050608),(1244,9150620988537844391975),(1245,138553096110173),(1246,124258371461259),(1247,1139547611231781052),(1250,1139513522210095274),(1251,124258371461295),(1254,13577348635934797389872),(1256,1139531114798727325),(1257,1139516821147680944),(1258,1585405623943790679),(1260,1396163716999208998),(1261,139104597450940),(1264,990912328639144093),(1271,136353804386393),(1272,14362542169),(1273,128104850071694),(1275,132504104632497),(1278,120406858768467),(1280,96768767614991),(1285,96768768712870),(1289,103366643810479),(1291,1117025214175502509),(1295,842273747646120104),(1299,13872496542763753201720),(1301,106114751733806),(1307,8080516174183870578843),(1308,11437499272096421175318),(1309,1139513522210095258),(1310,846779546028318867),(1311,126456051392551),(1312,9335137998563024797872),(1313,1139516821147631786),(1314,139101174472872),(1316,6125438744705404038538038238920710),(1317,1441214007528095791),(1318,129757070598314),(1319,292764765258956817),(1320,8855301948225745174700),(1321,549505679355207728),(1322,869298093920878737),(1323,869297544030847121),(1324,157233317101585),(1327,91284893901607603404111910),(1328,224308761436232),(1330,10847144907794660253719),(1333,1139543209829400749),(1337,132503232192687),(1338,132505849667754),(1342,13023919262985399754778),(1343,1139543212715114672),(1345,9335137993066674520209),(1346,960735166700835019490635145260),(1347,767614100285683728870908674075),(1348,222654258888719),(1349,139104395854000),(1355,549501281308737583),(1356,3099395317539249807366),(1358,96723215973965195295293487),(1359,129757070311563),(1363,139104395690160),(1365,981902378725490711),(1366,37783470306985982367899704),(1367,986391133134340230),(1368,120409073868934),(1370,138548935082072),(1371,4501550551666811920431),(1372,517946946456313882),(1373,13872496536164938293303),(1375,136351656190009),(1376,864793391291850816),(1379,157242646298638),(1380,136349643391068),(1381,14631256091),(1382,1080963428250927248),(1384,138554706968699),(1385,120410147537030),(1386,14631256187),(1387,4501550551669362327608),(1391,981886985562972214),(1392,193530690732124),(1394,1135043455740772441),(1400,102265051365398),(1401,869295894964707473),(1407,12483256435),(1408,37481201958605724205244504),(1412,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569883,get4 s2569883 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569883 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c2798695105d 0xf402b82b311ee 0x1240278acd06f6 0x1e3418a812113a6) (w 0x13e00682e10142 0x105c1b98321064d 0x22642b883c1092e 0xb84050837b009e)) (q (w 0x18ac226404f801a 0x1e244c0896106fe 0x108c42f8acd02ee 0x1b1c44c8571133e) (w 0xc5409089d30396 0x12417080a10f1a 0x124c0474057801a 0x11642338057095a))) (q (q (w 0x48402784ef101e 0xb84050878d062a 0x1432027c00d0092 0xe9a02bc4830ea2) (w 0x15c34080bd1302 0x235c0bb86c7007a 0xe5405e83a680af 0x1b1c01e80570dae)) (q (w 0x15e0e588d702ee 0x15c4fb824113b5 0xc54090804f0f92 0x284006878d13a6) (w 0x3638082e10092 0x354111801d006d 0xe4c39f403787be 0xf4096812914d6)))) (q (q (q (w 0x168c08a40498a86 0x15e296800c809f 0x15ba036c1f1154d 0x2074097407391b2) (w 0x1ee0c5893d0d22 0xa9a047c19b0951 0x26e0ae821104ca 0x18a2050c1e71415)) (q (w 0x2963238211036e 0x1c32065c7d10e11 0x2f411840cf8a92 0x1b644c480a50203) (w 0x34411286cf0dc2 0x148c00640a5807a 0xfd41b68a98820f 0x1644450811187e2))) (q (q (w 0x2bc2091c54710f2 0x48c38681070db2 0x1c1c35a869f015e 0x29408f812100c6) (w 0x72c01e82010d9e 0x2132052c9810e12 0x41e1fb860b1032 0x48e1df89850cbd)) (q (w 0x96c23785d709b5 0x342968a3f0e0a 0x9c409181071022 0x1c2c436869f015e) (w 0x1b3c01e87090e0e 0xc3408f8121007a 0x41e4c08201014a 0x1c22091c3a30e11))))) (q (q (q (q (w 0x115c38441658442 0x5b627b870882d7 0x1c220b8c4fb0e11 0x13d4384417389fa) (w 0x66e26c8228830b 0x1c220d0c4d90a65 0x89c38441a589e2 0x6b626c84588357)) (q (w 0x1c220f4c4d91169 0x136422142058a22 0x88626c84b68437 0x332111c39f0e11) (w 0x136422740cd89b2 0x89e4df8708844b 0x23da114c4d9133d 0x1364568422b89b2))) (q (q (w 0x91626e87088463 0x1c52126c4d904f9 0x1364470427d89b2 0xa3626c83be850f) (w 0x13fa147c83b0e11 0x13644ae429389b2 0xac626c88e2854f 0x156216bc4d90dd5)) (q (w 0xdc4384430d89b2 0xc5e1d88708861f 0x17da192c32f0e11 0x1364121432f89b2) (w 0xcce48f87088487 0x292039c0730e11 0x136408340a589b2 0x2b7c1368760820f)))) (q (q (q (w 0xd3e1f38720866b 0x46a1abc4e10ac5 0xd0426343718f5e 0xe0c1db43418992) (w 0xdee25a86c686e7 0xe4e21485491195 0x1c0438582890719 0x69c2b885030a52)) (q (w 0x12e412788bd03ee 0x18ea1c6c7bd0846 0x12e41c68575034e 0xe342ba81a30196) (w 0x201a1c6c5e70972 0x16743de4395835a 0x1b621cfc4b90846 0xe340d6839f1066))) (q (q (w 0x68c1ca439f8a42 0x12e41cf85750eb2 0x20ac1264395871a 0xe5411282e9035a) (w 0x119c24c439f871a 0x69c0d1839f09a2 0x12e41c68395044a 0x4b41748228871b)) (q (w 0x89c0d6834c825b 0xe3429082f90972 0x17c32442278b5e 0x17cc1bf858c80bf) (w 0x1bc413683090b5a 0x89c55381cb0e16 0x15c428185750846 0x12602484b905f2)))))) (q (q (q (q (q (w 0x12e42ba83211481 0x1241c682f303ee 0x4a40c083fe844f 0xe3422088ac8303) (w 0x12fc37a42f3835a 0x165c190857485f3 0xc8625c847f0eb2 0x14f428184850add)) (q (w 0x17bc2f9874b0f22 0x1bb41a386df060a 0x29f21cac4d108da 0x1bd4359844d01c6) (w 0x1c821cfc795060a 0xbe4056826d01c6 0x1134315858f0c6e 0xe54211824f073e))) (q (q (w 0xaf40d3808306fe 0x124190812d044a 0x12e411382f3071a 0x114431c40e3849e) (w 0x1ae431b88ad0bbe 0xdfc1ca82110502 0x89415e81a70106 0x88425c8227025a)) (q (w 0xe3402482f30642 0x38c4298503049e 0x29fc0d180ca8107 0x179c04184b90c76) (w 0xbb422240838106 0x69c2ba85710782 0x1241c684b90106 0x1f9421187348093)))) (q (q (q (w 0x95a041c5791196 0x206a065c25914ca 0x27cc09740e38ada 0x68e2118ae0825b) (w 0x1a74110c26d0609 0x130a113c557044b 0x232a176c26d07ce 0x76402f42f386e6)) (q (w 0xf3c3db854080bf 0x12e025873683b3 0x25ba17cc61d0501 0x2cc23b4321947e) (w 0xe5612a867a8167 0x8840e582bd154d 0x7721cfc26d0612 0x52c0eec141155e))) (q (q (w 0x116c0d68aff0747 0xaa445843a98502 0x77403386870a4a 0x1b4425085310e02) (w 0x2bfc0c581c10396 0x116c0d682810752 0xea61c584d483bb 0xec608a873d0609)) (q (w 0xac21dbc5470e19 0x137c2e743bf8316 0x9c4057865f0896 0x125420c82b08783) (w 0xc8c19881e907be 0xf0e1408105076e 0x191426385cd0989 0x28fc23784630c66))))) (q (q (q (q (w 0x12b42f187050e0e 0x6a44c0805b0942 0x9c00e876f0d8e 0x27841ef80590652) (w 0xf241e1886312b6 0x148c298835f00b6 0xedc29681ad135a 0xa0457f81050012)) (q (w 0x58c4e98424803b 0x6a6014867102a2 0xbc41a88f3025d 0x16c36389810352) (w 0x4bc38f89c48653 0x125402c83290d22 0xf541e9821b13c2 0x414004801d07f2))) (q (q (w 0x14c4140835f00b6 0x14b40d689ad0a46 0x260200ec3b715fe 0x141df86c70352) (w 0x41c097421b80b6 0x1dc03c812503f6 0xefe02c805b1302 0x5563b7869102a9)) (q (w 0xd5410d83bf0d8e 0x16c1ef83f9077a 0x104c3de84170a62 0x26b400e843f00b2) (w 0xedc57f852d035a 0x3ca10dc28106be 0xad40bb82bd147e 0x1bc406a87490576)))) (q (q (q (w 0x1e409081cb14a2 0x1b1c4c083bf00ee 0xd141a4878902aa 0x86c1ea83310696) (w 0x10fc3de843900b2 0x14c44d6801d082e 0x16c1db852d035a 0x76140835f15fe)) (q (w 0x244e3814f0359 0xef419440778ede 0x6a2079c53107f2 0xf7c1ce80a701aa) (w 0x1c440d7807901e6 0x54409581630336 0x125c4d685310ce2 0x26041db81ad10ce))) (q (q (w 0xa0440a80770d8e 0x9c02d8aff003a 0x204a013c52d0036 0x204a03cc3d90662) (w 0xa40188327073a 0x14b40d6886700f2 0x1b1c4c083b7004e 0x74140881500ee)) (q (w 0x2054004805b15fe 0x761408aff003a 0x97a013c8150011 0x148c1eb83dd006a) (w 0xb94378812f0a5a 0xd64c087bd05c2 0x41406089ad06fa 0x3e449786c710a2))))))) (q (q (q (q (q (q (w 0x259c013835f0012 0x9e00e83b70502 0x1a6c21183f70781 0x31c060841d061a) (w 0xd4400483a50126 0x7401382810db2 0x1de12f86f0804f 0x1da03cc3c50335)) (q (w 0x94363852d0a46 0x24e00e8027018a 0x1d404988b30819 0x1403c8a43024a) (w 0x16c01286c71302 0x740648019018a 0x3dc02c83b7004e 0x1661db88e70502))) (q (q (w 0x1d614084b31499 0x1d402c841704ed 0x1e6202cc281076e 0x108c21e83bf06fe) (w 0x31400c80a9076e 0x7401380250d8e 0x61c14080f701b2 0x125420d401980b2)) (q (w 0x24a03ac89907b6 0x6403a82af11b6 0xa041db801d00b2 0x641ed841c8033) (w 0x208202cc01d0502 0x32400282b1092a 0xa040138019003a 0x15c446982b480eb)))) (q (q (q (w 0xac42918187006a 0x1b1c06280c9000a 0x6442086fb004a 0x9c1db828100b2) (w 0x6657f8075003a 0x63c07d8097119d 0xa0400c836115fe 0x105c2ba4019876e)) (q (w 0x9e0948182803b 0x1cb201ac45d079d 0x242c12e89d9007e 0x1663b685d7110e) (w 0x17ac52587330c59 0xa2436440758b22 0x162049c3010e0e 0x16c433d8063036a))) (q (q (w 0x22ca02cc0bd0fc2 0x63c4034097869a 0x1c2c57f8232814f 0x25e04b873a8183) (w 0x221c02d80d900f5 0x1ee408a40c59216 0x72c3fb40c784b2 0x35631f84788193)) (q (w 0x242a079c75b0a7d 0x284a082c2210e7a 0x1544021412585be 0x4a601e89a28087) (w 0x9720aac0df1241 0x48c20e41638426 0xce41b3845c8307 0x9b4271853e8353))))) (q (q (q (q (w 0xb4c13a85808437 0x17ac49b866f0cf6 0x27f4225425f8b22 0x17cc3078791079e) (w 0x9c434f42778bd6 0x63454f430d8e16 0x62e0c586c6831b 0xca631b87870441)) (q (w 0x704131813104ad 0xaac15e81770626 0x8442ea85e10c6e 0x11e21180468557) (w 0x1fc21a2c0150b61 0x1af21a4c17902f6 0x13a2015c6c30056 0x1b1a1a5c47d0b66))) (q (q (w 0x66c15c434d83e6 0xd160eb834486a3 0x6e60ae815b0371 0x1b1a1aac1e70d8d) (w 0x1a4436342dd85ba 0x11e023884c86bf 0x9662eb85db04b1 0x1b1a0b5c16b012d)) (q (w 0xe5c363437d818a 0x12d439e80c486ff 0x18ac12c8620818b 0x1ee03d86c684b3) (w 0x1624308821b079d 0x774363421b8e96 0xfc1b3803483bb 0x213430983390026)))) (q (q (q (w 0x1ddc33c88a10fc2 0x1d8a01ac281065e 0xfc009884d0352 0x184c1e788a10fc2) (w 0x9a009c6790eee 0x26a013c03d03ca 0x6a651c809b8606 0x1b3a0f2c0bd0a01)) (q (w 0x79c0c0432f817a 0x79e19780128303 0x17ac32c809b0e71 0x26e43b85dd0b22) (w 0xe5e36a8b010db5 0x17120f9c1f30751 0xaa4009439d8f1e 0x32e2db80ca8553))) (q (q (w 0x1c0a1d2c67708a9 0x14b438040cf819e 0x57e169815e877b 0xca2064c2bd0191) (w 0x14a438043bf858a 0x1b3a1e1c0bd0783 0xf16378870b073e 0xa0429785b10bea)) (q (w 0x1b3c3a0870c8793 0xf3e37886e10e16 0x1bb41a3884b0ddd 0x16c42fa83ce87a3) (w 0xf2614083c90a5e 0xf0c30b416b82d6 0x1c3429786cf0512 0x5ac1e486f10dc2)))))) (q (q (q (q (q (w 0xbb41de416b8e06 0x14bc383870b0d9e 0x1bc40b5828105db 0xeec4ad416b8a72) (w 0x2a9c11e83270506 0xa2433d428384fa 0x1b842a7852f0793 0x9f425688050396)) (q (w 0x294c36e43d382d6 0x264c0be43d58cb2 0x1b3c04d870c82fb 0xf4c370854f0a5e) (w 0x26c0ea86868137 0x4ba04dc6e10a9e 0x22cc081c1f90206 0x12b41c684810f7a))) (q (q (w 0x7e652986ec83ab 0x19741f982cf02bd 0xd1c2c883d10c5a 0x1bb437785050462) (w 0x1b2c0ea823103f2 0x14bc25e816b08b6 0xca4367415f8136 0xaf420e80d90e16)) (q (w 0xc9c40685750776 0x9f425684810f7a 0xfcc218845c83ab 0x17b407380b90492) (w 0xefc344864f1236 0x1c342f58211058a 0xf3c3678289051a 0x57c0ea854f0e16)))) (q (q (q (w 0x26e0b5852f0136 0x228404385070429 0x161c09c857b0bfe 0x18416086510b02) (w 0x9d41c0838300c6 0xd1454b887704e6 0x57e2a786c90406 0x1b842a7809b05d9)) (q (w 0xafc0f080ca8137 0x26c29c40cb8582 0xc2c11286dc8137 0x12b40f4416b87ce) (w 0xf9c05e801283ab 0x14bc366852d0e02 0x14e404d8ac10dfa 0x32e06582208137))) (q (q (w 0x7a645080d90d6d 0x7e604d81ad012d 0x16640e586990cdd 0x1ddc2d48ac700b6) (w 0x6b4126854f095a 0x105400442038136 0x2040f6838f01e2 0xc8c1dd812f091e)) (q (w 0x10fc0ea880d1166 0x6344a0827d0406 0x26c0d6824d095a 0x556161815481e3) (w 0xaf404080d91241 0x75440685750776 0x3c40aa86af087e 0x201c0bb86e10a9e))))) (q (q (q (q (w 0x7e404d81ad095a 0x3f412382fa81e3 0x2a9c402838b082e 0x90c2568a8b0506) (w 0x5540e583c882ab 0x3c40248867049e 0x125c04b824d031a 0x153c04d81ad095a)) (q (w 0x140c2fd41558dc2 0x153c0aa843f101a 0x201c04b81770dc2 0x3c6078809b035a) (w 0x1a7a0aac1c30d8d 0x108c05882630186 0xdbc382801315ae 0xe4298870107ce))) (q (q (w 0xbcc1b984aa8073 0x130c15f83ef07e6 0x1b3c1448a530442 0x57c36380390e0a) (w 0x3c438585530e0e 0x23bc32286210bd6 0xe604d86e10a9e 0x294c1368ab70195)) (q (w 0x17ac39286d50422 0x2c633a85890b22 0x158c13a8431011d 0x1ce432c89370aca) (w 0x1c2c386828d058a 0x164433485eb097a 0x23e01c86e10462 0x21ec1f783f30ac1)))) (q (q (q (w 0x164433484290726 0xfcc178853c8187 0x191432e866907de 0x11bc28285910ed2) (w 0x1bb437486ef0dce 0x30438040cb8462 0x19a42b185310982 0xb1438385910cb2)) (q (w 0x32c386870b0a0a 0xe4118808f0136 0x1da41f982f08183 0x1914334842d0e66) (w 0x1644125862d0162 0x1c2c0608505058a 0x8c404d80cb0e1a 0xda201cc08f0072))) (q (q (w 0xc0c4e684cb033a 0x23e237827304ea 0x55201cc0390de1 0x4dc3bf40b18396) (w 0xafc14b80b90416 0x9b4110849b0332 0x16242c885eb14a6 0xe143b240c18cea)) (q (w 0x3ac390871b0182 0x30601c809b0dc2 0xa5c0c181130815 0x9b4110843f0936) (w 0x17ac06c86d50fbe 0x76c1c440cb8b22 0x16041e682c10656 0x107409c83910c0e)))))))) (q (q (q (q (q (q (q (w 0xd9c05d827304ea 0x171435b80470846 0x14a438083e70466 0x17ac06c83850196) (w 0x1ddc30985910c42 0x1c3401c809b097a 0x11e06086e10e16 0x2ee09180810d69)) (q (w 0x1d7c1c283970e65 0xf3419c8437076a 0xd9c05e841d0722 0x8cc2e286b70846) (w 0x100405d870107ce 0x184c2c8862101be 0x364370870b0eee 0x11c04d80390182))) (q (q (w 0x2c04294804a8177 0x11c05d87310e56 0x11e01c809b0e16 0x205a025c0390a51) (w 0xe143b28aab066a 0x1544150829b0096 0x2ee02380390dc2 0xe7a060c0390709)) (q (w 0x1bb405e83e704ee 0x1ac2065c6cb0e02 0x198c1c882cd0102 0x2f41f38abb03b2) (w 0xd1c06586e908de 0x14a438080c10d96 0x26c37686ef0dce 0x32e06c80bb0072)))) (q (q (q (w 0x3c6420823d0445 0x20342ba81850321 0xf0c40b4123895a 0x2b605686af026f) (w 0x1cdc2c5826d026d 0x17d411086ce826f 0x1c2c1f3874f0c2a 0x2040c183910e02)) (q (w 0x3040568137087e 0x32c06f82a10536 0xe406c80470176 0x2b644386ce808f) (w 0x1ddc2d485290e02 0x11c01c83850177 0xec414c80c68197 0x258c091841a818f))) (q (q (w 0x8f454583a90f7a 0x31a091c4ad040a 0x1b3c3708289065e 0x32c02385290e02) (w 0x18b2023c0390182 0x304063c6db04a6 0x1bb4162872101d6 0x32e0238553021e)) (q (w 0x2234074813f033d 0x1b2c1a3888713b2 0xe404d86e70dca 0x248405b80f48137) (w 0x9d43b288a10eba 0xb141ea87390e82 0x162449b80c10136 0x1ddc33a85eb0b52))))) (q (q (q (q (w 0x32c02587010b22 0x11c2a9810f0072 0x15ec49d825e8137 0x17ac49b80611512) (w 0x89c32f40cb8b22 0x1bb413d81e9155a 0xd1c0258701017a 0x30404d80470d96)) (q (w 0x298419c83cc8097 0x44c20e86610722 0x171411986b70846 0x39c38587410f7e) (w 0x16a431085eb01b2 0x1c042c887770c26 0x304025854b0a52 0x26e01c80470136))) (q (q (w 0x2284139808501e9 0x31c129875d1242 0x1964316815d0136 0x304025854b058a) (w 0xe63788039008e 0x11e18d83670955 0xc22025c5210071 0xe204dc26903c2)) (q (w 0xff434f40c18a4a 0x3d62918038818f 0x21d407a832f0e01 0x4de06086e10e06) (w 0x195c1c883e30469 0x44c09c80810026 0x194c37080d91312 0x79a09fc5530cea)))) (q (q (q (w 0x148c380805307c2 0x14e01c86d90182 0x16c0988a3f0161 0x242c0f28659104e) (w 0x1b84367870d0422 0x162402985230e02 0x12c3bb86750b52 0x14e06080390db2)) (q (w 0xcfc0d484a7098d 0x1c1c51f845f0fe2 0x9942c2813f0e0a 0xfc072815b0022) (w 0x242c44381e50936 0x79c37086cf017a 0x16242c780f50e02 0x19d42d886450b52))) (q (q (w 0x14d402585910eee 0x30409b80390db2 0x78c4ce40b180a6 0x28fc01f80e5058a) (w 0x221c38687070022 0x1b8436781e51216 0x16a42c485230e02 0x2c402587770cea)) (q (w 0x30401c86d900a6 0xa0456588a08097 0x2c605e83bc80a7 0x14e048853900a6) (w 0x1060cb804102f9 0x2d43238ab9022e 0x19da060c5a90172 0x4cc274845302f6)))))) (q (q (q (q (q (w 0x194c108870d051a 0x28c09740f58cea 0x260417a843f0e1e 0x16e40c9814301ea) (w 0x15ec2bf811d0b02 0x9bc133830d0022 0xfc06c80e51312 0x1f84450866d04ba)) (q (w 0x84433a85890162 0x116c38586e115fe 0xf9c0f4405380a6 0x14e02985388147) (w 0xee356803b0d2d 0x14e048852100a5 0x1414138813d0fe5 0x12bc39086a30e46))) (q (q (w 0x4ce3e380e081eb 0xdc408d829f0acd 0x74c0e787ee8237 0x13a41d7839a826f) (w 0x103c032413d89da 0x42c2859514c2 0x4fe029870480cb 0x1d8c2fd855f15c9)) (q (w 0xd64564851b0846 0x5dc15282bd0e2e 0xac2d8858f0422 0x192015c0df0a46) (w 0x79c008870d07ca 0xac380890b03ca 0x188407280e70362 0x16243bb85a911de)))) (q (q (q (w 0x9c25d803d0cea 0xae3838053035a 0x3d415282bd0e2d 0x9c25d852302ee) (w 0xf42d8858f035a 0xac070821100a6 0x4403240f581d6 0xd448581e507ca)) (q (w 0x227407a87011556 0x3ac0d8802b0c4a 0x23bc31080e501ce 0x19d42c487770b52) (w 0xae01e86cf007a 0x14a438080bd0551 0x1b3c01580358bce 0x25642b9402b807a))) (q (q (w 0xbd421f80811292 0x232a032c6c10d56 0xecc3e28381008e 0x118c12a8a2715ae) (w 0x83c49a8603065a 0x36405c80af00ca 0x19142a980e701be 0x19d431a85910cba)) (q (w 0x146c1778082808f 0x4c40e381ef132e 0x28e412e805b04c6 0x19d42c480470fc2) (w 0xc9c19b87070422 0x4fc38085230df6 0x6b4015886701b2 0x8b413c404780a6))))) (q (q (q (q (w 0x71c09c89970bb2 0x4c4008815b07d2 0x223405181e900b6 0x11c05e890b03ca) (w 0x1ddc2d483010422 0xf436786750b12 0x4bc14584ae8023 0x108c131808d1472)) (q (w 0x1a2c1c3840f0106 0x189407082f506b2 0x9c01e80110da6 0x164431080eb00a6) (w 0x4601586750b12 0xd436b87bf072d 0x154c00885290bce 0x46029803d0056))) (q (q (w 0x2ae432380b50081 0x16a408b86cf001e 0x6c400888a10eee 0x4401e80bb007a) (w 0xae1e188a08023 0x20417a81a50ae5 0x1c344c48041887e 0x229c12c404781b2)) (q (w 0x1a2c1a7883f122a 0x14a41ac87011556 0x3843b0846f05ea 0x11c17e8189021e) (w 0x1b642a78053007a 0x11e008854b0aa2 0x1d942c580410d5d 0xf406c80df008e)))) (q (q (q (w 0x142a020c0110a9e 0xe0c38283ad08de 0x24442e288450702 0x1c0436c870b07ce) (w 0x1d2c310870700a6 0x2f444385a50b42 0x10436785290e02 0xf4008854f0a96)) (q (w 0x10651f825c8023 0x5743f882670e15 0xb2c324897102f2 0x183409e84530276) (w 0x44c49a85230c62 0x100432980e701ca 0x10405e87010172 0x1b1c33a85890422))) (q (q (w 0x11e01e80530022 0x11f409780a50e15 0x8dc188858103ea 0x25c4090870f04c6) (w 0x18415e8179041e 0x191c51f869f0d0e 0x11c52c81171572 0x1b1c01e8041015e)) (q (w 0x19d42c487770b52 0x11e10880530022 0x72c18882f501d9 0x5dc13181210c92) (w 0x25c43458113095e 0x1fa402f825d150e 0x3ac3aa862501c2 0x19d42c486c7007a))))))) (q (q (q (q (q (q (w 0x14c0d685b10b92 0xd7416c405f8422 0x1cbc390836d0086 0x10c23e83488087) (w 0x179430282370a46 0x6cc2bd800112e2 0x1843808179036e 0x2ae432380b50172)) (q (w 0x17c4508117110e 0x1b1c1808211008e 0x1ddc2fe85a90b22 0x600886750b12) (w 0xa74021c1370ee5 0x18c02087050e0e 0x162407383c30fc2 0x11e2d885c90cea))) (q (q (w 0x16a402388870781 0x1b1c01e80010eee 0x604880530022 0x174a023c3fb0e09) (w 0x1c2c1d2825d08de 0x18c3838705147e 0xf0c15086d9008e 0x153c07380e50546)) (q (w 0x42a783c2808f 0xa7c021870480bf 0x97403180610e0e 0x16942c48a3f0236) (w 0x1b1c08a85a70f4a 0x1b1c01e804700be 0x1b3c00080530022 0x4cc2574001807a)))) (q (q (q (w 0x1e340d1841e8023 0x25c409881c1092a 0x4240e0404384c6 0xaf41528177038a) (w 0x148c40280430f9e 0x8440f8861d0282 0xf405e87010022 0x3ac06c80270002)) (q (w 0x19d42c485910c42 0x14c0d685b10b1e 0x1f84500825c8023 0xea021c6750b12) (w 0xee1ac8a550242 0x98c1ff88c30ff9 0xaf415284cd02ee 0x7c4029803d0076))) (q (q (w 0x25a01dc2110b1e 0x4401d85430506 0x6b41088043015e 0x16c406c800103e2) (w 0x1b2008c03500a6 0x304155403b85ea 0x40f881b1009e 0x244008802b0022)) (q (w 0xeac1d6884c8023 0x49c11c83770736 0x19244b8817902ba 0x4f4229813b0596) (w 0x24d42c186310c1a 0x3ac10880b90226 0x194c2c480e501ce 0x104363402b8cea))))) (q (q (q (q (w 0x10c05e802a8087 0x84436386750b12 0x80454286928057 0x25c413182370626) (w 0x296408b820f036e 0x16240bd8179057a 0x19d43238ab90b52 0x1c0429182110eee)) (q (w 0x1b1c01e802b017a 0x228402980010022 0x14c008803d0056 0x4601e86cf006a) (w 0x7cc07880fd00d1 0xbbc1028781025a 0x12b4036803b136e 0x14c50b81f1013e))) (q (q (w 0x442a78ad50db2 0xccc097402b8002 0x48c0fe81f7148a 0x153c56a809f095a) (w 0x600080110056 0x18c12e872d04b5 0x1b82008c03f0276 0x160c4b240018002)) (q (w 0xb2c3248045032a 0xae05a80b90226 0x175c08a80110231 0x10d457040358eda) (w 0xee55a86b515ca 0x1b1a01fc1b102a1 0x53c36340438296 0x13e0a386c6808f)))) (q (q (q (w 0x1b1a029c1c10d8d 0x7c4363405f83da 0x1ae0d8806a80cb 0x1b1a036c1eb0d8d) (w 0x33436340838f9a 0x2460a486c6811b 0x1b1a04fc8a90d8d 0x250436340a3928e)) (q (w 0x2e651e86c6814b 0x1b1a05dca370d8d 0x6c4566406780ce 0x3360a286c68183) (w 0x1b1a06fc1410d8d 0x104436340e18732 0x39e4a186c681cb 0x1b1a075c3190d8d))) (q (q (w 0x1b4436340ed88f6 0x3d64d786c681e3 0x1b1a07ec56b0d8d 0x6c40ab410987fe) (w 0x44e30f86c6821f 0x1b1a08dc6730d8d 0x87436341238dc6 0x4c638c86c6825b)) (q (w 0x1b1a099ca730d8d 0xb243634137864a 0x4f611786c68273 0x1b1a09fc64b0d8d) (w 0x128c3634025804a 0x50e24886c68283 0x1b1a050c0a10d8d 0x6043634145829a)))))) (q (q (q (q (q (w 0x5261d186c6828f 0x1b1a013c0270d8d 0x3143634125824a 0x52e0328052818b) (w 0x1bc201cc0010071 0x179c01c414d8002 0x4025814c8073 0x12841a040018072)) (q (w 0x12e1b787008073 0x99416986450681 0x75c3648a970b22 0x199406a414d956e) (w 0x1644322808e81ab 0x20a7c0750d92 0x105c03c4151852a 0x235c521809900f3))) (q (q (w 0x127c37880998002 0x40c581ad0272 0x4294800c82ab 0x9120adc6f102af) (w 0x13c09b852b06c2 0x4bc51580530176 0x40c582dd062e 0x5560aa815b0de2)) (q (w 0x1a140e581291229 0x1740a2806700a6 0x1c1c37e86f708de 0x40c58155007a) (w 0x1424283837280cf 0x1f945138757098a 0x11bc2f785f10e96 0x2afc383870b06f6)))) (q (q (q (w 0x40d680f10942 0x48a094c70500ce 0xacc15d82bd0ba2 0xf020a2c0010316) (w 0xc0414486cf018a 0x31438941558002 0xc0436b85290e66 0x554033415b8002)) (q (w 0x1b428d41298252 0x5143228a1f0992 0x40e587070b22 0x1c140ee8706828b) (w 0x3d42508053028a 0x6b407881490272 0x409480670316 0x1b3a033c129070a))) (q (q (w 0xac207ac00106fa 0x38a03cc00100f2 0x403c8953013a 0x17ac2d080f480f3) (w 0xaf409181cb060e 0x1bc403c82b30576 0x127c04c85230e02 0x62c0d680f10272)) (q (w 0x19c2f3800100ce 0x17a2033c0670a4a 0x1c4421f8081092a 0x407b82eb01ba) (w 0x20649f800080f3 0x204cc21f0001 0xb6c00040dd82ca 0x3d6172800081c7))))) (q (q (q (q (w 0x2094c2e30001 0x63c0004145830e 0x5760c5800082ab 0x207dc0fb0001) (w 0x3dc00040f981f2 0x57e156800081ef 0x20b2c2df0001 0xadc00041798566)) (q (w 0x5f615c800082f7 0x20c0c2b50001 0x5440bf41838576 0x6160a8821682ff) (w 0x20c3c2e10001 0xba400041898356 0x63615780008317 0x20c7c8af0001))) (q (q (w 0x20c000419191da 0x64e40d80008107 0x20cac5930001 0x235c000408d811a) (w 0x6764e980008333 0x2051c0a30001 0x2744000419f8a3a 0x6963f680008347)) (q (w 0x20d4c9a70001 0x186c00041ab943e 0x6ce4a880008363 0x297a0e0c9a50001) (w 0x28ec00041c382a2 0x2e605c8000838b 0x20e3ca430001 0x2ac400040bb8176)))) (q (q (q (w 0x75652b800083a7 0x20ecc79d0001 0x38400041db86fe 0x7764de800081c3) (w 0x20f0c28f0001 0x8ac00041e38526 0x39e073800083cb 0x20f3c52b0001)) (q (w 0x153400041e985ce 0x7b644a800083d7 0x2075c0eb0001 0x3f400040f181e2) (w 0x7be30c800081fb 0x2089c1130001 0xdec00041f186be 0x7d616e800083e7))) (q (q (w 0x20efc1df0001 0x4b400041238246 0x7de1588000825b 0x20fcc8330001) (w 0x4c400041fd85ae 0x80632d80008263 0x2101c4470001 0xc5c000420b861e)) (q (w 0x8563e480008423 0x209bc1370001 0x4f400041398272 0x85e4bd8000827b) (w 0x209fc13f0001 0x340004025804a 0x50e0a18000801b 0x2068c0d10001))))))))) (q (q (q (q (q (q (q (q (w 0x51c000421d927a 0x87e4878000828f 0x202bc0570001 0x1ec00041498292) (w 0x1660a8805880f7 0x2053c0a70001 0xd44000422386fa 0x4960928000844b)) (q (w 0x42000c0c50001 0x544015401182a2 0xd60a880348057 0x1941db81cb05ed) (w 0x5e40c182bd0246 0x1f2062c1ad01fa 0x22fc17f810d0216 0x10ec075813e80fb))) (q (q (w 0x59c03e838b00e2 0x4cc097819300a6 0x7dc10e84cf013a 0xea03ec07b01ce) (w 0x16441f08621006e 0x8fc0d083b7156a 0x78c1a6805f004a 0x2ec20c80090336)) (q (w 0x1f407b80f902be 0x37c24f8141018a 0x51c0d680f101fa 0x1b3201bc15d00ce) (w 0x17d43b68307110e 0xec31589d48077 0x17c0ef85290e02 0x3dc09181cb00ca)))) (q (q (q (w 0x5e40c182bd01b2 0x6c40b881dc80bf 0x27c027813715a6 0x624099812f00a6) (w 0x51c01b805f01ba 0x79a01bc15d00ce 0x88a027c15d00fa 0x1b3c37883070e7a)) (q (w 0x4a02fc701057a 0xff4350870d0a8e 0x5e4153854507c2 0x72c032805f03c6) (w 0x50402780f90176 0x57453a84eb01fa 0x203c2918701028e 0xde01b80670bce))) (q (q (w 0x78409681ad0291 0x982027c15d03ce 0x6a400480250086 0x6ac0bc81df05fe) (w 0x3ec07c80bb06aa 0x57406681e9009e 0x960338037007a 0x9401bc08d0145)) (q (w 0x5cc0984043835a 0x17e0ad86f8809f 0x94097804f0305 0x5740bd818b043a) (w 0x5cc09c404f8086 0x10c0ae8183009e 0x13e40180a28087 0x19e0218025035a))))) (q (q (q (q (w 0x1bc203ec2230781 0xd8a04ec2bd0442 0x20c2bb805101c2 0x72c0b687570942) (w 0x17ac04e81ef02f2 0x1f42d385a10fca 0x1b3c0ab804f02ba 0x146385815700be)) (q (w 0x14a44dd86210095 0x28ac08b81250b42 0x9c09e812f00b6 0x9e0ae80d90422) (w 0x14a438082890001 0x14436780270de2 0x9e0338043004a 0x203c01bc04f006d))) (q (q (w 0x9e01380250bce 0x5cc039816903cd 0x201c2568113035a 0x6b401b404382ba) (w 0x12841ce870c806f 0xaf426889bb0e02 0x39409285290e16 0x10c0ae806503de)) (q (w 0x17d40f9404b806e 0x1cdc37f85b104da 0x16ac11140518dba 0x17e01b85290e02) (w 0x30c2fa853703b5 0x1b4c36685b110f6 0x12c028805f0db6 0x12e021815d097a)))) (q (q (q (w 0x1c40b980ed03cd 0x42426b80210262 0x52c09e80eb01ca 0xdc021815d00ca) (w 0x9402580268043 0x9b400083c08097 0x152436987210dea 0xdc021804b0e1a)) (q (w 0x179c01280270042 0x1ea000c025006e 0x6b4051804f009a 0x60008385004a) (w 0x86097818b0171 0xa1c0cd823b0625 0x5c00d819e804b 0x45c00788a0802f))) (q (q (w 0x1cba007c7770b52 0x6e36b86f90442 0x84048806d099d 0x7dc10e807b0002) (w 0x11a4029402182ba 0x874073812f034e 0x40ae80210272 0x8403680908043)) (q (w 0x2340fb800500d2 0x14e40ae800100f6 0x188416a40218002 0x4142d086ff0d66) (w 0x2fc07f40279216 0x190c18240378dfe 0x1efc21a830a8087 0x12e36d86dd0d5e)))))) (q (q (q (q (q (w 0xde4dd816b006d 0x4bc05084690149 0x4010811b043a 0xdc380402182ba) (w 0x45c02d8028806f 0x1ddc45085a90152 0x1460e98020809b 0xec315851b1221)) (q (w 0x79429682bd0e02 0x72c06c8057040e 0x1c2c0a180210176 0xee028800102ba) (w 0x2b42d0862113a9 0xec028c52d0e02 0x8406c800101ee 0x1b44cc81f08077))) (q (q (w 0x11a40cf40538122 0x77c032c20100bf 0x14c0ec803b009e 0x19e000802102ba) (w 0x1a60fa80e3025d 0x12a036c52d0001 0x72402d870b004e 0x1a403684690e02)) (q (w 0x76401d804f057a 0x4010815d00a6 0x40ec806500ce 0x8401d804f02ba) (w 0x8c140804c804f 0x9c02380170392 0x8406c80010076 0x7ac097401782ba)))) (q (q (q (w 0xd540288023895a 0x8406c80f70176 0x40ae80170236 0x8e0fe8022804f) (w 0x6cc15e80370e15 0x76408d802303de 0x57400b80270a5a 0x17a01bc0010042)) (q (w 0x13c01b834d1332 0x5c0008021004e 0xee14082c6806f 0xec32a876d0159) (w 0x1c0409481790412 0x284385852d025e 0x8c01b80470812 0x364013804f08a2))) (q (q (w 0x57400b811b0042 0x14bc00085390002 0x600085210002 0x1d8c4d9842b1369) (w 0x5bc2cf40179196 0x7ec0d7819d002e 0xdd200bc8e9023e 0x26040df83b90906)) (q (w 0x5c010c5790f4a 0x12540e0828100d6 0x5dc000822910fa 0x148c0038005030e) (w 0x340c386a70336 0x47c1b24005842a 0x16c51f81be802f 0x2614564402386f2))))) (q (q (q (q (w 0x1e940118121004f 0xbc011c3b70af2 0x140bb800103f6 0xbe0a2812f02aa) (w 0xba010c3b70041 0x840aa800903da 0x66c0008177000a 0x840b28016805f)) (q (w 0xedc013401782ee 0x7ec00380230066 0x51409780010042 0x14017801702ee) (w 0x27c400940078002 0x148c38086a1076e 0x514097802111d2 0x1c00281770002))) (q (q (w 0x6640d68194800b 0x1d43784005800a 0x75c3fb40078002 0x1c0d086f10032) (w 0x5e0008177057a 0x1d443808019037d 0x1be439985eb0086 0x5c36b83b90036)) (q (w 0x5dc00082bd000e 0x404986f0800f 0x70424a8228802f 0x1400381810336) (w 0x9b40a786d4800f 0x1e9433586c91372 0x154c0bb86f10af2 0x400280070502)))) (q (q (q (w 0x6c04986f88037 0x1c14080050002 0x6e51f866a800f 0x1c00283b7002d) (w 0x1f840158116800f 0x17ac14487748043 0x14378801b0ea2 0x1bc2011c7070002)) (q (w 0x28fc0774027800a 0x792015c00104da 0xac4dc87d3057a 0x101a017c00103ae) (w 0x640db87010512 0x1c0028017005e 0x401381d70046 0x2003c7070d9e))) (q (q (w 0x1fc52440178036 0x8e0bb81b7044a 0xaf42f5809b002e 0x18c54b86c9046e) (w 0x15e43d285b1002a 0x4013859103ae 0x25b40e140178d9e 0x31c04a402f832e)) (q (w 0x414088410522 0x9c0038005147e 0x1e3678001002e 0x1c1a00bca490cdd) (w 0x1e9400d4007800e 0x18c01180278af2 0x26c15e8265068a 0x1bc40eb8a970d92))))))) (q (q (q (q (q (q (w 0x15e43d285910bd6 0x95a011c3b70d9e 0x1c1a019c20d04ca 0x1400080070046) (w 0x6e45448b08800b 0x15e43d282cb12de 0x27dc55340078276 0xa0c5414023830e)) (q (w 0x19bc2f581cb153a 0x1bc40d680010b22 0x8c2568229057a 0x34c3414037800a) (w 0xde00281ad006e 0x1a7c18680af04b5 0xee4c0812f11d2 0x7e4000813b0042))) (q (q (w 0x19d42c487770b52 0x1436781ad0e0a 0x1ddc2d48020808f 0x24e4107825a8043) (w 0x1bc4144803314a6 0x12e03086750b12 0x401080470276 0xd0c06a404d8e16)) (q (w 0x8840ac884b0a7a 0x1bdc097850504da 0x197402687290e56 0xdc25e85910bd6) (w 0x11c0d6800503f2 0x12841ab40478d9e 0x6e4243885b08ca 0x18f415e8177025e)))) (q (q (q (w 0x82454481810306 0x221c4ec825d0112 0x12f42918701017a 0x1ddc2d4813b0a6a) (w 0x1d9c3d285910cd2 0x13633a85890af2 0x162409d810104b9 0x2762027c0010cea)) (q (w 0x119419e832d02c2 0x14609d87ff08c2 0x1bc41348939002d 0x184031804d0af6) (w 0x84c010870d0f4a 0x40412d804f041a 0x4ec33a85890af2 0x7e401b87050002))) (q (q (w 0x1b3c0d68005008e 0x151c011870c802f 0x8a406486f08047 0x201c256828302ee) (w 0xa041db81ad0002 0xdc00c81a0806f 0xbe4341870c806f 0x6b401180370a8e)) (q (w 0x6ea002c005002e 0x6740e58315020e 0x1c1a00bc17701c6 0x95c12e80b5000e) (w 0x1e33a85890276 0x11d41d68367063d 0x132426385f90c5e 0x13a40e784a508a6))))) (q (q (q (q (w 0x191428282490696 0x19d432985890b22 0x240408888788047 0x47c0e586a50d76) (w 0x1ca406883c70242 0x1cac241868d0046 0x164411680070e4a 0x15e43d287770b52)) (q (w 0x2400b800b01c6 0x5dc0aa82090132 0x38c10e81a50302 0x42bc87a5000a) (w 0x1c1c01386f0800f 0x4002821d02ee 0x25ba003c6cf000e 0x72c19040178276))) (q (q (w 0x6040bb8099004a 0x1400080e302f6 0x1441ab86fe804f 0xaf4301863f060e) (w 0x824109817d0b0a 0x5dc24c84a1009e 0x19a42f581ad002e 0x16242bc87670b22)) (q (w 0x8403080630cea 0x10201bc5350002 0x24e4544820f0426 0x8b401b86f11276) (w 0x9c00384bd000a 0x8403086750b12 0x58a01bc0010e0a 0x12c3854041816a)))) (q (q (q (w 0x4ec0138021006e 0x5a013c0010e0a 0x201c55381770396 0x4382802701ea) (w 0x1b3c0038005035a 0x276c12081c4800f 0x1bc014402781ea 0x30419880310152)) (q (w 0xc4c1938009074e 0x264353817702aa 0x8540cc81a50df6 0x210407a8001001a) (w 0xa60d2819c8013 0x2afa013c027076d 0x1c0437883090a46 0x243a880bd0bd6))) (q (q (w 0x4ec1db81bd0fb2 0x252004c2810002 0x1a7c203828907fa 0x3438386f10522) (w 0x210400480190e02 0xa04095803f076e 0x1c1401380010276 0x2a9a004c005000e)) (q (w 0x1bc2013c3b701ea 0x1c1a014c1cb0052 0xedc000802903ae 0x72c0028007004e) (w 0xc4a002c6cf0012 0x5dc0d48315020e 0x407180170c92 0x96c057869e800f)))))) (q (q (q (q (q (w 0x72c1898263050a 0x4ec33a8589000e 0x1b3c07180010e0a 0x40401d4007876e) (w 0x6b400381f90276 0x45c45086750b12 0x438287770b52 0xedc367800501b2)) (q (w 0xdac0ea812e8013 0x1d4c19d8462802f 0x180c00b828d0e16 0x1a1c34f81210b0a) (w 0x2d4382813b0e0e 0x3c0038887015e 0x15e43b385910cba 0x45c0308a591142))) (q (q (w 0x36400487770b52 0xedc3678001000a 0x1bc406585e2800f 0x2f400780210e1a) (w 0x36400088a1016a 0x1b3c00380050e0a 0x6341ad4007876e 0x201c25680a70f16)) (q (w 0x87a007c1ad0013 0x65c0bf40178242 0x5c37881531496 0x1a1c34f8a890b7e) (w 0x45c0308a3f0e0e 0x1e9405780b514b2 0x15e445085a90bd6 0x400787770b22)))) (q (q (q (w 0x3e003800501b2 0x72c0bb8025038d 0x1c1200bc1bd037e 0x169c3d280170276) (w 0x40068019022e 0x3614080f901b2 0x12b43c5818d0039 0xe424c4017900e)) (q (w 0x5dc015826505a2 0x6c3ba8a4b03ae 0x439286f70d76 0x17ac2d387a50fca) (w 0x1afc0de401b8b42 0x400dc01b0276 0xa0400b800d01ee 0x1e940d68007001e))) (q (q (w 0x36438088870b4e 0x104524401d800a 0x292c0eb809b0066 0x18c38386f1147e) (w 0x16243d285eb003a 0x221c2d285a70b42 0x3406c80010e02 0x1c0078281002e)) (q (w 0x6a00ec1ad000a 0x6408b85a70f4a 0x3dc06c8001003a 0x3c1408017001a) (w 0x160d68005000e 0x26c335802f1495 0x14367400783ae 0xe541328a48800b))))) (q (q (q (q (w 0x1afc3ba8a970136 0x228405a86f10e0e 0x17242c885eb00c6 0x6d4529400d8b62) (w 0x3e378870b0096 0x4642d085eb0789 0x5e00280570162 0x276c1d085030b59)) (q (w 0x3d4081401b895a 0x1c2c14484810036 0x400b86f11302 0x12b4024800500ae) (w 0x1f8200bc0050a42 0x14b4002401b8162 0x14f41f5857c803b 0x137c106872f0a7e))) (q (q (w 0x2f44c687430eea 0x16842f585a50e96 0x743808abf1216 0x5c002845b0036) (w 0x1402b86f10002 0x2f41f3821a8037 0x6418487010bde 0x3c35f870b0512)) (q (w 0x1402b801b0de2 0x1200bc001002e 0x1b3c00b80198a42 0x2f41db87e0802f) (w 0x1400b852d0e02 0x94404583768037 0x157409380071512 0x1724252826904ca)))) (q (q (q (w 0x5343648a970bea 0x116c38385b1001a 0x152003c6f10a8e 0x1c340f68181130a) (w 0x19b41338022801b 0x45406c800d0412 0x164433487770b52 0x1c0405e870d0a8e)) (q (w 0x116c38380070a5a 0x1c2c00b870d000a 0x1e00d80010032 0x14b435a82d50e01) (w 0x3c3bb82030f22 0x1c342a38981000a 0x400c870b002e 0x3ca002c0070036))) (q (q (w 0x1e05983ed04e2 0x68a002c0050d9d 0x2dc422400d80f2 0x17fc05580db0b0a) (w 0x2444219842f0706 0x12007c3e706de 0x23c38540178a5e 0x14c400240198e0a)) (q (w 0x7629280048037 0x112c3ab881f0de5 0xf9c315864d0cc6 0x23c313800e8043) (w 0x17d400a8a4b00c2 0xf9c005874d0042 0x1c2c38086b500ba 0x154c00081d70e0a)))))))) (q (q (q (q (q (w 0xf43788281001a 0x6c00b80050e0e 0x6454b400b803a 0x1c1c2c886450d92) (w 0xf42a9800b0de2 0x7400b8001000a 0x1c0414686f28017 0x164432e87050e16)) (q (w 0x7400583b70e0e 0x6fa005c0170036 0x224124400d82fe 0x1f8403180cb0116) (w 0x151c33a86531142 0x2140438376801f 0x6e03180ca8033 0x86002803d0de1))) (q (q (w 0x8e09781ab0389 0x7fc114898104fd 0x5dc0e580230256 0x2425680970506) (w 0x140fc870d100e 0x5c0d6801d0016 0x17e2004c0210002 0xe6c18e83ad0952)) (q (w 0x18042e581850492 0x7340e8893b1272 0x8e2fa8937002a 0x24e409a85bb0019) (w 0x362e48015039a 0x13a41e5845f0a75 0x8c0df81850492 0x24e407480450b96)))) (q (q (q (w 0x16a408b8015001a 0x164432e85c90eee 0x17d449b86750ca6 0x3c2a380190b62) (w 0xa3400780190036 0x12f412787050e16 0x242a385530002 0x1400e80170042)) (q (w 0x59435340058016 0x179a004c2170102 0x141c2400b800a 0x3e0028528801b) (w 0x1da00ac0050a71 0x2c00280010a72 0x66269869e802f 0x1c2c102838b10ad))) (q (q (w 0x1bc452780190d0e 0x3c38086a113de 0x140008017095a 0x141c2800b0432) (w 0x1a7c13586ce802f 0x18ac2ad88428033 0x1c3402c80350086 0x1a7c3678a3f0e0a)) (q (w 0x1a8400c8001000a 0x5c378800f0e02 0x1c12006c00d002a 0x16c40028001006a) (w 0x660028156802f 0x18ac2e2401b801a 0x1c3400380350aaa 0x1451f87050e16))))) (q (q (q (q (w 0xf434f80010026 0x27bc367801b001a 0x3c38086a10016 0x1e00a800d007a) (w 0xa24006ca3f080d 0x1c0400086f103ae 0x2c00a800f0e0e 0x155c38640138d9e)) (q (w 0xaf4331853f154e 0x10c01a83e70396 0x28fc382870b001a 0x1400086f10512) (w 0x3c38080bd002e 0x1b3c00a800b0026 0x221a006c005070a 0x171c2c485a90022))) (q (q (w 0x2f400280010b86 0x2f406780168023 0x4e367800f0e02 0x123200bc0190019) (w 0x7c0ba80d706a6 0xf40038001021e 0x2bcc1bc4019801a 0x1e3409781fb0032)) (q (w 0x340908003005a 0x23a40974003800e 0x1c00281910416 0x4840ea4019801a) (w 0x1dca00dc00d000e 0x1e0c36787050022 0x84418881770396 0x143c6800301c6)))) (q (q (w 0xf400381210002 0x1c0400d81d3001a 0x2c007801901b2 0x63c3c64003802a) (w 0x1c09080031182 0x1db44854003801a 0x47400440058c56 0x2752003c00d000e)) (q (w 0xc4c08017000a 0x2c00787010002 0x3401e86cf000e 0x400b80128003) (w 0x6803d002a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h64 h79 h95 h97 h103 h112 h117 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2569883 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1228,Z2276,Z3642⟩,⟨(R u1 Z408 1),Z1427,Z2679,Z3901⟩,⟨Z671,Z1606,(R Z2963 u125 125),(R (R Z4103 u39 39) u103 103)⟩,⟨Z1051,(R u48 Z2025 48),Z3321,Z1051⟩⟩,⟨⟨(R u65 Z126 65),Z1268,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨(R Z484 u2 2),Z1466,Z2753,Z3929⟩,⟨Z820,(R u98 Z1735 98),(R u127 (R u123 Z3049 123) 127),Z4131⟩,⟨(R u82 Z1103 82),Z2097,Z3460,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1323 82),Z2374,Z3813⟩,⟨Z542,Z1502,Z2875,Z3959⟩,⟨(R Z938 u17 17),(R u34 Z1811 34),(R (R Z3096 u59 59) u64 64),(R Z938 u17 17)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3536,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1388 u95 95),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u15 Z622 15),Z1530,Z2921,(R (R Z4053 u39 39) u103 103)⟩,⟨(R u18 Z985 18),(R u117 Z1898 117),(R Z3198 u64 64),(R u18 Z985 18)⟩,⟨Z1200,Z2223,Z3595,Z1200⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,Z2295,Z3697⟩,⟨(R u1 Z423 1),Z1436,Z2692,Z3907⟩,⟨Z711,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2969,(R (R Z4111 u39 39) u103 103)⟩,⟨Z1063,(R Z2034 u39 39),Z3333,Z1063⟩⟩,⟨⟨Z139,(R Z1285 u81 81),(R u48 Z2332 48),Z3763⟩,⟨Z512,(R Z1471 u31 31),(R (R Z2776 u50 50) u53 53),Z3937⟩,⟨(R u82 Z906 82),Z1746,(R u127 (R u123 Z3056 123) 127),Z4156⟩,⟨(R u82 Z1114 82),(R Z2114 u97 97),Z3465,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3830⟩,⟨Z558,Z1509,(R (R Z2883 u55 55) u64 64),Z4024⟩,⟨Z950,(R u98 Z1828 98),(R u63 Z3127 63),Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2170,Z3543,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1399,(R u123 Z2635 123),Z3873⟩,⟨(R u15 Z633 15),Z1535,(R Z2934 u59 59),Z4061⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z3220,(R u82 Z1000 82)⟩,⟨Z1213,(R u48 Z2230 48),Z3613,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,(R Z2302 u47 47),Z3719⟩,⟨(R u65 Z440 65),Z1440,(R Z2699 u114 114),Z3915⟩,⟨Z722,(R Z1653 u95 95),Z2997,Z4118⟩,⟨(R Z1070 u81 81),Z2064,Z3341,(R Z1070 u81 81)⟩⟩,⟨⟨Z174,(R u18 Z1293 18),(R u48 Z2343 48),Z3774⟩,⟨(R u15 Z519 15),Z1490,(R u117 Z2783 117),Z3945⟩,⟨Z917,Z1781,(R u127 (R u123 Z3063 123) 127),Z4164⟩,⟨Z1129,(R u34 Z2126 34),Z3491,Z1129⟩⟩,⟨⟨(R u65 Z238 65),Z1343,Z2488,Z3835⟩,⟨(R Z588 u16 16),Z1514,(R (R Z2907 u119 119) u128 128),Z4039⟩,⟨(R Z965 u81 81),(R u98 Z1838 98),(R u63 Z3140 63),(R Z965 u81 81)⟩,⟨Z1187,(R (R Z2195 u47 47) u59 59),Z3575,Z1187⟩⟩,⟨⟨Z388,Z1404,Z2655,Z3881⟩,⟨Z651,Z1540,(R u123 Z2941 123),(R (R Z4067 u39 39) u103 103)⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R (R Z3225 u125 125) u128 128),(R u82 Z1011 82)⟩,⟨Z1217,(R u48 Z2236 48),Z3617,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1259 u17 17),Z2320,Z3735⟩,⟨(R u65 Z449 65),Z1454,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3923⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1657 u95 95) u128 128),Z3010,Z4123⟩,⟨(R u18 Z1087 18),Z2083,Z3434,(R u18 Z1087 18)⟩⟩,⟨⟨Z194,(R u18 Z1303 18),Z2361,Z3792⟩,⟨(R u15 Z529 15),(R Z1498 u125 125),Z2794,Z3951⟩,⟨Z934,(R u34 Z1800 34),Z3091,Z934⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3500,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1364 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3848⟩,⟨Z618,Z1526,Z2912,Z4047⟩,⟨Z970,Z1850,Z3185,Z970⟩,⟨Z1192,(R u123 Z2210 123),Z3581,Z1192⟩⟩,⟨⟨Z402,Z1420,(R Z2670 u50 50),Z3885⟩,⟨Z663,Z1546,Z2948,Z4075⟩,⟨Z1025,(R u98 Z1944 98),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63) u64 64),Z1025⟩,⟨Z1224,Z2253,Z3632,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1230,Z2282,Z3651⟩,⟨(R u1 Z417 1),Z1428,Z2680,Z3902⟩,⟨(R Z694 u16 16),Z1617,Z2965,(R (R Z4104 u39 39) u103 103)⟩,⟨(R u117 Z1053 117),(R u48 Z2028 48),Z3325,(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1273,Z2329,Z3759⟩,⟨Z497,Z1467,Z2767,Z3930⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1736 98),(R u127 (R u123 Z3050 123) 127),Z4132⟩,⟨(R u82 Z1107 82),Z2102,Z3462,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),Z2375,Z3816⟩,⟨Z546,Z1503,Z2878,Z3960⟩,⟨(R Z940 u17 17),(R u34 Z1813 34),Z3112,(R Z940 u17 17)⟩,⟨(R Z1178 u119 119),(R u98 Z2161 98),Z3539,(R Z1178 u119 119)⟩⟩,⟨⟨(R u15 Z317 15),Z1394,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z628,Z1532,Z2922,Z4054⟩,⟨(R u82 Z997 82),(R (R Z1900 u97 97) u103 103),(R Z3199 u64 64),(R u82 Z997 82)⟩,⟨Z1202,(R u48 Z2224 48),Z3596,Z1202⟩⟩⟩,⟨⟨⟨Z88,Z1236,(R Z2297 u47 47),Z3704⟩,⟨(R u1 Z424 1),Z1437,Z2693,Z3908⟩,⟨Z713,Z1644,(R Z2990 u50 50),(R (R Z4112 u39 39) u103 103)⟩,⟨(R u117 Z1064 117),Z2053,Z3335,(R u117 Z1064 117)⟩⟩,⟨⟨Z159,(R Z1286 u81 81),(R u48 Z2333 48),Z3764⟩,⟨(R u15 Z513 15),(R Z1473 u31 31),(R (R Z2778 u50 50) u53 53),Z3938⟩,⟨(R u82 Z907 82),Z1754,(R u127 (R u123 Z3057 123) 127),Z4157⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3467,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1334 82),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3831⟩,⟨(R Z561 u79 79),Z1510,(R (R Z2884 u55 55) u64 64),Z4034⟩,⟨Z960,(R u98 Z1829 98),(R u63 Z3128 63),Z960⟩,⟨Z1182,Z2174,Z3553,Z1182⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1400,(R Z2643 u119 119),Z3874⟩,⟨(R u15 Z634 15),Z1536,(R Z2935 u59 59),Z4062⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),Z3221,(R u82 Z1007 82)⟩,⟨Z1214,Z2231,Z3614,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1251,Z2307,Z3722⟩,⟨(R u65 Z443 65),Z1444,(R u117 Z2733 117),Z3916⟩,⟨(R u15 Z735 15),(R (R Z1654 u95 95) u128 128),Z2998,Z4120⟩,⟨Z1076,Z2067,Z3375,Z1076⟩⟩,⟨⟨Z184,(R u18 Z1296 18),(R u48 Z2344 48),Z3784⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),(R u117 Z2787 117),Z3946⟩,⟨Z922,Z1782,(R u123 Z3068 123),Z4165⟩,⟨Z1132,(R u34 Z2131 34),Z3495,Z1132⟩⟩,⟨⟨(R u65 Z239 65),Z1344,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3837⟩,⟨(R Z590 u16 16),Z1515,(R Z2908 u119 119),Z4040⟩,⟨(R Z966 u81 81),(R u98 Z1839 98),Z3177,(R Z966 u81 81)⟩,⟨Z1189,(R u123 Z2199 123),Z3577,Z1189⟩⟩,⟨⟨Z396,Z1407,Z2656,Z3882⟩,⟨Z652,Z1541,(R u123 Z2942 123),Z4068⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),(R (R Z3226 u125 125) u128 128),(R u82 Z1012 82)⟩,⟨Z1218,(R u48 Z2240 48),Z3618,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1260 u17 17),(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨(R u65 Z450 65),Z1457,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3924⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1719 34),(R Z3013 u114 114),Z4127⟩,⟨(R u18 Z1089 18),(R Z2086 u33 33),Z3445,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1316 82),Z2362,Z3794⟩,⟨(R u15 Z530 15),(R (R Z1499 u95 95) u125 125),(R Z2805 u114 114),Z3955⟩,⟨Z935,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),Z935⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3517,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R (R Z1366 u31 31) u59 59),Z2594,Z3854⟩,⟨(R u15 Z619 15),Z1527,Z2917,Z4048⟩,⟨(R u18 Z972 18),Z1852,Z3187,(R u18 Z972 18)⟩,⟨Z1196,(R u123 Z2212 123),Z3589,Z1196⟩⟩,⟨⟨Z404,Z1421,(R Z2671 u50 50),Z3886⟩,⟨Z664,Z1547,(R u123 Z2952 123),Z4076⟩,⟨Z1037,(R u98 Z1948 98),Z3317,Z1037⟩,⟨Z1225,Z2258,Z3635,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1231,Z2283,Z3665⟩,⟨(R u1 Z420 1),Z1432,Z2690,Z3903⟩,⟨(R Z695 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2966,(R (R Z4108 u39 39) u103 103)⟩,⟨Z1057,(R u48 Z2029 48),Z3327,Z1057⟩⟩,⟨⟨(R u65 Z128 65),Z1274,(R u48 Z2330 48),Z3760⟩,⟨(R Z507 u66 66),(R Z1469 u31 31),Z2768,Z3934⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1739 98),(R u127 (R u123 Z3051 123) 127),Z4154⟩,⟨(R u82 Z1109 82),Z2103,Z3463,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),(R Z2377 u112 112),Z3826⟩,⟨Z547,Z1504,(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨Z948,(R u98 Z1826 98),(R Z3123 u128 128),Z948⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3540,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z323 u39 39),Z1395,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u15 Z630 15),Z1533,Z2931,Z4055⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),(R Z3200 u64 64),(R u82 Z998 82)⟩,⟨Z1210,(R u48 Z2228 48),Z3598,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1239,(R Z2299 u47 47),Z3706⟩,⟨(R u1 Z426 1),Z1438,(R Z2694 u114 114),Z3912⟩,⟨Z717,Z1646,(R Z2991 u50 50),(R (R Z4113 u39 39) u103 103)⟩,⟨(R u117 Z1065 117),Z2056,Z3337,(R u117 Z1065 117)⟩⟩,⟨⟨Z172,Z1288,(R u48 Z2341 48),Z3765⟩,⟨(R u15 Z517 15),Z1479,(R u117 Z2781 117),Z3939⟩,⟨(R u82 Z910 82),(R (R Z1768 u33 33) u39 39),(R u127 (R u123 Z3061 123) 127),Z4162⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),Z3488,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1337,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3832⟩,⟨(R Z563 u79 79),Z1512,Z2898,Z4035⟩,⟨Z961,(R u98 Z1836 98),(R u63 Z3136 63),Z961⟩,⟨Z1184,(R (R Z2191 u47 47) u59 59),Z3560,Z1184⟩⟩,⟨⟨Z353,Z1401,Z2647,Z3875⟩,⟨Z643,Z1538,(R Z2938 u59 59),Z4063⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),Z3223,(R u82 Z1009 82)⟩,⟨Z1215,Z2233,Z3615,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1254,Z2309,Z3724⟩,⟨(R u65 Z446 65),Z1447,(R u117 Z2736 117),Z3917⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1655 u95 95) u128 128),Z3003,Z4121⟩,⟨(R u18 Z1077 18),Z2076,Z3385,(R u18 Z1077 18)⟩⟩,⟨⟨Z186,(R u18 Z1297 18),(R u48 Z2345 48),Z3787⟩,⟨(R u15 Z524 15),(R (R Z1496 u95 95) u125 125),(R u117 Z2788 117),(R (R Z3949 u39 39) u103 103)⟩,⟨Z924,(R (R Z1793 u97 97) u103 103),Z3071,Z4166⟩,⟨Z1135,(R u34 Z2134 34),Z3496,Z1135⟩⟩,⟨⟨(R Z270 u2 2),Z1349,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3841⟩,⟨Z615,Z1516,(R (R Z2909 u119 119) u128 128),Z4044⟩,⟨(R Z967 u81 81),(R u98 Z1840 98),Z3183,(R Z967 u81 81)⟩,⟨Z1190,(R u123 Z2204 123),Z3578,Z1190⟩⟩,⟨⟨Z400,Z1412,Z2664,Z3883⟩,⟨Z653,Z1542,Z2946,Z4069⟩,⟨Z1021,(R u98 Z1937 98),(R (R Z3227 u125 125) u128 128),Z1021⟩,⟨Z1222,(R u48 Z2241 48),Z3619,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1262,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨(R u65 Z452 65),Z1464,(R (R u117 Z2751 117) u125 125),Z3925⟩,⟨Z815,(R u34 Z1723 34),(R Z3015 u114 114),Z4129⟩,⟨(R u18 Z1094 18),Z2091,Z3456,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1319 82),Z2363,Z3799⟩,⟨(R u15 Z531 15),Z1500,Z2859,Z3957⟩,⟨Z936,(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),Z936⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3521,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1367 u31 31) u59 59),Z2597,Z3858⟩,⟨(R u15 Z620 15),Z1528,Z2918,Z4049⟩,⟨(R u18 Z981 18),(R (R (R Z1875 u33 33) u39 39) u53 53),Z3195,(R u18 Z981 18)⟩,⟨Z1197,(R u123 Z2216 123),Z3591,Z1197⟩⟩,⟨⟨Z405,Z1425,(R Z2673 u50 50),Z3895⟩,⟨(R Z665 u79 79),Z1551,(R u123 Z2953 123),Z4077⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z1950 98),Z3318,(R (R Z1046 u17 17) u53 53)⟩,⟨Z1226,Z2265,Z3639,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1234,Z2286,Z3689⟩,⟨(R u1 Z421 1),Z1433,Z2691,(R (R Z3906 u39 39) u103 103)⟩,⟨Z701,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2968,(R (R Z4110 u39 39) u103 103)⟩,⟨(R u117 Z1058 117),(R u48 Z2031 48),Z3328,(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R u48 Z2331 48),Z3762⟩,⟨(R Z510 u66 66),(R Z1470 u31 31),Z2769,Z3936⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u123 Z3055 123) 127),Z4155⟩,⟨(R u82 Z1113 82),(R Z2112 u97 97),Z3464,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1331 82),(R u48 Z2446 48),Z3829⟩,⟨Z554,Z1507,(R (R Z2881 u55 55) u64 64),(R (R Z4022 u39 39) u103 103)⟩,⟨Z949,(R u98 Z1827 98),(R u63 Z3125 63),Z949⟩,⟨(R (R Z1180 u95 95) u119 119),Z2166,Z3542,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1398,(R u123 Z2622 123),Z3868⟩,⟨(R u15 Z632 15),Z1534,(R Z2933 u59 59),Z4059⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R Z3201 u64 64),(R u82 Z999 82)⟩,⟨Z1212,(R u48 Z2229 48),Z3604,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1247,(R Z2300 u47 47),Z3716⟩,⟨(R u65 Z437 65),Z1439,(R Z2697 u114 114),Z3914⟩,⟨Z720,Z1649,Z2992,Z4114⟩,⟨(R u117 Z1069 117),(R (R Z2059 u103 103) u112 112),Z3339,(R u117 Z1069 117)⟩⟩,⟨⟨Z173,(R u18 Z1290 18),(R u48 Z2342 48),Z3773⟩,⟨(R u15 Z518 15),Z1481,(R u117 Z2782 117),Z3944⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1769 u33 33) u39 39),(R u127 (R u123 Z3062 123) 127),Z4163⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),Z3489,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3833⟩,⟨Z565,Z1513,(R (R Z2906 u119 119) u128 128),(R (R Z4038 u39 39) u103 103)⟩,⟨Z962,(R u98 Z1837 98),(R u63 Z3137 63),Z962⟩,⟨Z1186,(R (R Z2193 u47 47) u59 59),Z3572,Z1186⟩⟩,⟨⟨Z387,Z1403,Z2652,Z3880⟩,⟨Z650,Z1539,(R u123 Z2940 123),Z4064⟩,⟨(R u82 Z1010 82),(R u34 Z1924 34),(R (R Z3224 u125 125) u128 128),(R u82 Z1010 82)⟩,⟨Z1216,(R u48 Z2235 48),Z3616,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1256 u17 17),Z2311,Z3733⟩,⟨(R u65 Z447 65),Z1453,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3918⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z3004,Z4122⟩,⟨(R u18 Z1081 18),Z2080,Z3412,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1299 18),Z2354,Z3789⟩,⟨(R u15 Z525 15),(R (R Z1497 u95 95) u125 125),Z2793,Z3950⟩,⟨Z926,Z1799,Z3087,Z4167⟩,⟨Z1141,(R u34 Z2137 34),Z3498,Z1141⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1363 u31 31) u59 59),(R u117 Z2525 117),Z3842⟩,⟨Z616,Z1521,(R (R Z2910 u119 119) u128 128),Z4046⟩,⟨(R Z969 u81 81),(R u98 Z1841 98),Z3184,(R Z969 u81 81)⟩,⟨Z1191,(R u123 Z2206 123),Z3579,Z1191⟩⟩,⟨⟨Z401,Z1413,Z2665,Z3884⟩,⟨Z654,Z1545,Z2947,Z4073⟩,⟨Z1023,(R u98 Z1942 98),(R Z3228 u125 125),Z1023⟩,⟨Z1223,(R u48 Z2242 48),Z3620,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1267,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z455,Z1465,(R (R (R u117 Z2752 117) u119 119) u125 125),(R (R Z3928 u39 39) u103 103)⟩,⟨Z817,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u123 Z3045 123) 127),Z4130⟩,⟨(R u18 Z1095 18),Z2096,Z3458,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1322 82),Z2365,Z3800⟩,⟨Z541,Z1501,Z2871,Z3958⟩,⟨Z937,(R u34 Z1810 34),(R (R Z3094 u59 59) u64 64),Z937⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3524,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),(R u123 Z1387 123),Z2598,Z3860⟩,⟨(R u15 Z621 15),Z1529,Z2919,Z4050⟩,⟨(R u18 Z983 18),(R u117 Z1886 117),Z3196,(R u18 Z983 18)⟩,⟨Z1199,(R Z2218 u111 111),Z3593,Z1199⟩⟩,⟨⟨Z406,Z1426,Z2678,Z3896⟩,⟨(R Z666 u79 79),Z1552,Z2958,Z4078⟩,⟨(R (R Z1048 u17 17) u53 53),Z2011,Z3319,(R (R Z1048 u17 17) u53 53)⟩,⟨Z1227,Z2269,Z3641,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
