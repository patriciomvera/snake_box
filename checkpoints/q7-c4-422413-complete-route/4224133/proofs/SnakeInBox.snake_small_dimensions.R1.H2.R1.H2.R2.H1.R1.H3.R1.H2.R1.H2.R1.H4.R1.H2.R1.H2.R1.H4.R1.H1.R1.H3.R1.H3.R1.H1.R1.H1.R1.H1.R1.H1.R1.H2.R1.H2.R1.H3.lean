import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1305403 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62128917192721) (lf 138548129792016) (lf 9518817198302440800262)) (node (lf 14698111115) (lf 139103053766861) (lf 15369715802) (lf 14698111115)) (node (lf 97318524477583) (lf 132506990543024) (lf 97318524477583) (lf 97318524477583)) (node (lf 12617973936) (lf 3440975) (lf 12617973936) (lf 12617973936))) (node (node (lf 900812294115631238) (lf 102157552558725185994768402) (lf 1335382) (lf 900812294115631238)) (node (lf 1228942) (lf 106390194929471083827036192) (lf 16107044966) (lf 1228942)) (node (lf 16174686377) (lf 7852597337) (lf 16174686377) (lf 16174686377)) (node (lf 56630687899719) (lf 3375457) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 11745222795) (lf 12617996333166656897046) (lf 11677769774) (lf 11745222795)) (node (lf 10847144904496058220550) (lf 7584161895) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1515577) (lf 1056831) (lf 1515577) (lf 1515577)) (node (lf 129207314784459) (lf 3482023) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 12013756563) (lf 120960977617098) (lf 138550948364346) (lf 12013756563)) (node (lf 8633859947400709554314) (lf 68727060930605) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102816283967642) (lf 3326245) (lf 102816283967642) (lf 102816283967642)) (node (lf 12322848423588720623686) (lf 3441023) (lf 12322848423588720623686) (lf 12322848423588720623686)))) (node (node (node (lf 1335435) (lf 132506252353743) (lf 10201251864) (lf 1335435)) (node (lf 14698111115) (lf 15101305037) (lf 15369764960) (lf 14698111115)) (node (lf 96218677297294) (lf 1666395641519816786) (lf 96218677297294) (lf 96218677297294)) (node (lf 12617973936) (lf 3277139) (lf 12617973936) (lf 12617973936))) (node (node (lf 10403045515) (lf 6241853525) (lf 1876131) (lf 10403045515)) (node (lf 1368227) (lf 15101264080) (lf 16107061360) (lf 1368227)) (node (lf 1466419) (lf 1693423835615526968) (lf 1466419) (lf 1466419)) (node (lf 13423403142) (lf 3490145) (lf 13423403142) (lf 13423403142))) (node (node (lf 13892968591) (lf 5973401625) (lf 131953073193006) (lf 13892968591)) (node (lf 2751782921) (lf 128108407095464) (lf 2751782921) (lf 2751782921)) (node (lf 1515673) (lf 8658067569) (lf 1515673) (lf 1515673)) (node (lf 981897982156300426) (lf 3375481) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 1253527) (lf 120410617757850) (lf 15369617486) (lf 1253527)) (node (lf 12684992683) (lf 139104396091565) (lf 12684992683) (lf 12684992683)) (node (lf 1548475) (lf 3457327) (lf 1548475) (lf 1548475)) (node (lf 114912858300559) (lf 10939924496) (lf 114912858300559) (lf 114912858300559)))) (node (node (node (lf 1543626759) (lf 132506252353681) (lf 128653061865496) (lf 1543626759)) (node (lf 14832607387) (lf 6510338127) (lf 15033319520) (lf 14832607387)) (node (lf 132503030849709) (lf 2007157) (lf 132503030849709) (lf 132503030849709)) (node (lf 1679561) (lf 3424599) (lf 1679561) (lf 1679561))) (node (node (lf 13624369291) (lf 16443416787) (lf 1335410) (lf 13624369291)) (node (lf 10773348927599370633250) (lf 1908965) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685090997) (lf 14020102025498824900668) (lf 12685090997) (lf 12685090997)) (node (lf 14564335817) (lf 3457383) (lf 14564335817) (lf 14564335817))) (node (node (lf 936845489248256140) (lf 123709622395033) (lf 12482953274) (lf 936845489248256140)) (node (lf 11879653513) (lf 1630361895557480490) (lf 11879653513) (lf 11879653513)) (node (lf 33539064487963) (lf 3162371) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315628109) (lf 3187075) (lf 7315628109) (lf 7315628109))) (node (node (lf 972878684850667668) (lf 68725987057755) (lf 15033172054) (lf 972878684850667668)) (node (lf 15906250925) (lf 62129722695761) (lf 15906250925) (lf 15906250925)) (node (lf 1548469) (lf 3350935) (lf 1548469) (lf 1548469)) (node (lf 113813011087502) (lf 9664380944) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 9597689991) (lf 50033618231379) (lf 11677319203) (lf 9597689991)) (node (lf 120958896783500) (lf 1843297) (lf 16108003440) (lf 120958896783500)) (node (lf 11879686289) (lf 8389566549) (lf 11879686289) (lf 11879686289)) (node (lf 1876173) (lf 3391835) (lf 1876173) (lf 1876173))) (node (node (lf 43433863553039) (lf 14564368533) (lf 113261375242286) (lf 43433863553039)) (node (lf 1482925) (lf 1612345848116297798) (lf 1482925) (lf 1482925)) (node (lf 1515687) (lf 139104597409980) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 3375473) (lf 1663051) (lf 1663051))) (node (node (lf 5570453523) (lf 12765570287955625000986) (lf 12483084346) (lf 5570453523)) (node (lf 58827831861259) (lf 129207784521898) (lf 58827831861259) (lf 58827831861259)) (node (lf 103916399583387) (lf 3547567) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832771277) (lf 3441021) (lf 14832771277) (lf 14832771277))) (node (node (lf 1269899) (lf 123709890977997) (lf 16107044950) (lf 1269899)) (node (lf 34637770743847) (lf 13577380161131920359472) (lf 34637770743847) (lf 34637770743847)) (node (lf 2072765) (lf 3342661) (lf 2072765) (lf 2072765)) (node (lf 53331750412305) (lf 9664512016) (lf 53331750412305) (lf 53331750412305))))) (node (node (node (node (lf 1138823) (lf 123709085573325) (lf 10939990040) (lf 1138823)) (node (lf 12550627475) (lf 16980353243) (lf 128657491050586) (lf 12550627475)) (node (lf 96768768688294) (lf 132506722107568) (lf 96768768688294) (lf 96768768688294)) (node (lf 1540280) (lf 3457359) (lf 1540280) (lf 1540280))) (node (node (lf 900812294652502150) (lf 102158438020455122562727954) (lf 14631067738) (lf 900812294652502150)) (node (lf 10335993998) (lf 123709823844560) (lf 933990) (lf 10335993998)) (node (lf 132503030800529) (lf 7852597305) (lf 132503030800529) (lf 132503030800529)) (node (lf 56630687948871) (lf 3408225) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 13892706443) (lf 12617996333166656798742) (lf 15369355310) (lf 13892706443)) (node (lf 11745435815) (lf 7047274569) (lf 11745435815) (lf 11745435815)) (node (lf 3825541145) (lf 778303) (lf 3825541145) (lf 3825541145)) (node (lf 129207314800843) (lf 3506545) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 14161240211) (lf 990912328639266970) (lf 13825130574) (lf 14161240211)) (node (lf 8633913990596238000266) (lf 139104396091627) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1548349) (lf 3162407) (lf 1548349) (lf 1548349)) (node (lf 12322848423588720623630) (lf 3473791) (lf 12322848423588720623630) (lf 12322848423588720623630)))) (node (node (node (lf 1335443) (lf 132506252353741) (lf 119856968712216) (lf 1335443)) (node (lf 14698373275) (lf 16980386013) (lf 15033221216) (lf 14698373275)) (node (lf 1450033) (lf 1666395641519816754) (lf 1450033) (lf 1450033)) (node (lf 581699) (lf 3342675) (lf 581699) (lf 581699))) (node (node (lf 11476787339) (lf 7852499029) (lf 1335398) (lf 11476787339)) (node (lf 1400995) (lf 63229100089443) (lf 138554572243056) (lf 1400995)) (node (lf 12550840499) (lf 2072701) (lf 12550840499) (lf 12550840499)) (node (lf 99135754527527676485877768) (lf 3514795) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 7600842263877932630150) (lf 6510288969) (lf 11677876270) (lf 7600842263877932630150)) (node (lf 3825606697) (lf 1630362445917470794) (lf 3825606697) (lf 3825606697)) (node (lf 12416622745) (lf 1056881) (lf 12416622745) (lf 12416622745)) (node (lf 1053955576194228362) (lf 3424633) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 1237139) (lf 1810525) (lf 131955220676686) (lf 1237139)) (node (lf 15906218155) (lf 8855504637150434525356) (lf 15906218155) (lf 15906218155)) (node (lf 16980091067) (lf 3506479) (lf 16980091067) (lf 16980091067)) (node (lf 114363102478534) (lf 95667175669776) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 2617368583) (lf 8265082710607389065360) (lf 131951596797976) (lf 2617368583)) (node (lf 14832607373) (lf 6376087639) (lf 138553498501216) (lf 14832607373)) (node (lf 11879702697) (lf 8389566579) (lf 11879702697) (lf 11879702697)) (node (lf 1745097) (lf 3473751) (lf 1745097) (lf 1745097))) (node (node (lf 13624500363) (lf 14295916693) (lf 16912769148) (lf 13624500363)) (node (lf 1384611) (lf 1941733) (lf 1384611) (lf 1384611)) (node (lf 12685058197) (lf 14020102025498824769596) (lf 12685058197) (lf 12685058197)) (node (lf 15638077641) (lf 3359083) (lf 15638077641) (lf 15638077641))) (node (node (lf 936845489248239752) (lf 119311240331416) (lf 119859250413626) (lf 936845489248239752)) (node (lf 15637815465) (lf 129758144512202) (lf 15637815465) (lf 15637815465)) (node (lf 33539064422427) (lf 3326211) (lf 33539064422427) (lf 33539064422427)) (node (lf 14027432139) (lf 3375485) (lf 14027432139) (lf 14027432139))) (node (node (lf 972878684850667656) (lf 68725718605901) (lf 1876054) (lf 972878684850667656)) (node (lf 12684992653) (lf 13577380161132188991568) (lf 12684992653) (lf 12684992653)) (node (lf 16980091061) (lf 3178821) (lf 16980091061) (lf 16980091061)) (node (lf 1712209) (lf 119856431841296) (lf 1712209) (lf 1712209)))) (node (node (node (lf 10134610055) (lf 63228026216531) (lf 11678277678) (lf 10134610055)) (node (lf 10403111055) (lf 53332555735073) (lf 1876082) (lf 10403111055)) (node (lf 16174686381) (lf 8389566517) (lf 16174686381) (lf 16174686381)) (node (lf 125358554317000) (lf 3440987) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 9731956875) (lf 16443482325) (lf 11677646894) (lf 9731956875)) (node (lf 1876141) (lf 1612345848116297766) (lf 1876141) (lf 1876141)) (node (lf 1515671) (lf 139104597278908) (lf 1515671) (lf 1515671)) (node (lf 58829979639883) (lf 3408241) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10134659219) (lf 12765570287955624935450) (lf 128655343566906) (lf 10134659219)) (node (lf 129205167055019) (lf 1941613) (lf 129205167055019) (lf 129205167055019)) (node (lf 103366643826858) (lf 3383707) (lf 103366643826858) (lf 103366643826858)) (node (lf 15906513101) (lf 3359103) (lf 15906513101) (lf 15906513101))) (node (node (lf 1532059) (lf 139103322218715) (lf 933974) (lf 1532059)) (node (lf 11142112670088899674150) (lf 132507057660081) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 16980091061) (lf 3162439) (lf 16980091061) (lf 16980091061)) (node (lf 62127843434513) (lf 128652524994576) (lf 62127843434513) (lf 62127843434513))))) (node (node (node (node (lf 1204359) (lf 123709085573321) (lf 95667712540696) (lf 1204359)) (node (lf 14698111123) (lf 139103322218709) (lf 138553095848026) (lf 14698111123)) (node (lf 96768768688270) (lf 1085497268139327664) (lf 96768768688270) (lf 96768768688270)) (node (lf 1540272) (lf 3490127) (lf 1540272) (lf 1540272))) (node (node (lf 5033287691) (lf 14228807826) (lf 15033172003) (lf 5033287691)) (node (lf 53328528744465) (lf 15101296856) (lf 16912449638) (lf 53328528744465)) (node (lf 16174686353) (lf 1693423836420964440) (lf 16174686353) (lf 16174686353)) (node (lf 47834057990151) (lf 3440993) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 11745222791) (lf 1777753) (lf 11677777966) (lf 11745222791)) (node (lf 11745419399) (lf 7584161865) (lf 11745419399) (lf 11745419399)) (node (lf 1515701) (lf 210015311609918) (lf 1515701) (lf 1515701)) (node (lf 120410416439435) (lf 3391859) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 954862087250813074) (lf 120960977617050) (lf 119860592590926) (lf 954862087250813074)) (node (lf 1417261) (lf 139104127639725) (lf 1417261) (lf 1417261)) (node (lf 12685107381) (lf 3260711) (lf 12685107381) (lf 12685107381)) (node (lf 12322848423588720590862) (lf 3506559) (lf 12322848423588720590862) (lf 12322848423588720590862)))) (node (node (node (lf 89070240874630) (lf 123709085556881) (lf 123155503644696) (lf 89070240874630)) (node (lf 120409073868939) (lf 6510338139) (lf 128657893703776) (lf 120409073868939)) (node (lf 62125695688721) (lf 1666395641519685682) (lf 62125695688721) (lf 62125695688721)) (node (lf 680003) (lf 3359063) (lf 680003) (lf 680003))) (node (node (lf 13624270987) (lf 14564368595) (lf 15704809578) (lf 13624270987)) (node (lf 1466531) (lf 15302680738) (lf 16912449650) (lf 1466531)) (node (lf 837768498751226002) (lf 68727329366109) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027399367) (lf 3359079) (lf 14027399367) (lf 14027399367))) (node (node (lf 97316511015053) (lf 6510288921) (lf 138550143057966) (lf 97316511015053)) (node (lf 11879653543) (lf 1630362445917470762) (lf 11879653543) (lf 11879653543)) (node (lf 12416524441) (lf 1056865) (lf 12416524441) (lf 12416524441)) (node (lf 6241755211) (lf 3449251) (lf 6241755211) (lf 6241755211))) (node (node (lf 1237127) (lf 53332555817045) (lf 138552290541646) (lf 1237127)) (node (lf 12685025453) (lf 9298226494919463764140) (lf 12685025453) (lf 12685025453)) (node (lf 139100906021037) (lf 3522863) (lf 139100906021037) (lf 139100906021037)) (node (lf 114363102478478) (lf 102264245534736) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 4764917767) (lf 8855378520966094717072) (lf 10201481240) (lf 4764917767)) (node (lf 103364428988556) (lf 6376087631) (lf 1876070) (lf 103364428988556)) (node (lf 11879702673) (lf 7852679253) (lf 11879702673) (lf 11879702673)) (node (lf 1876169) (lf 3490135) (lf 1876169) (lf 1876169))) (node (node (lf 1171471) (lf 14832836821) (lf 102266258800686) (lf 1171471)) (node (lf 1417385) (lf 2007269) (lf 1417385) (lf 1417385)) (node (lf 16443220149) (lf 14020102025498287898684) (lf 16443220149) (lf 16443220149)) (node (lf 15638143177) (lf 3391851) (lf 15638143177) (lf 15638143177))) (node (node (lf 3422740499) (lf 1794139) (lf 123157785346106) (lf 3422740499)) (node (lf 15637881001) (lf 129758144512170) (lf 15637881001) (lf 15637881001)) (node (lf 32439015923739) (lf 3350935) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738507) (lf 3391869) (lf 14832738507) (lf 14832738507))) (node (node (lf 1269787) (lf 68725987057741) (lf 835670) (lf 1269787)) (node (lf 15906349229) (lf 13577380161132188991536) (lf 15906349229) (lf 15906349229)) (node (lf 1548461) (lf 3260741) (lf 1548461) (lf 1548461)) (node (lf 53331750412361) (lf 123154966773776) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 11208351879) (lf 50033618214931) (lf 12483584058) (lf 11208351879)) (node (lf 1261718) (lf 106390194929471084095537232) (lf 16913309820) (lf 1261718)) (node (lf 132503030833297) (lf 138554908639412) (lf 132503030833297) (lf 132503030833297)) (node (lf 1630279) (lf 3490139) (lf 1630279) (lf 1630279))) (node (node (lf 9731956871) (lf 14832803989) (lf 119858445107246) (lf 9731956871)) (node (lf 1026919682631073954) (lf 1612345848116068390) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1368215) (lf 139104060407996) (lf 1368215) (lf 1368215)) (node (lf 58829979607051) (lf 3441009) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 10403111059) (lf 12765570287405265141786) (lf 131953878499386) (lf 10403111059)) (node (lf 129204361715851) (lf 68727060930667) (lf 129204361715851) (lf 129204361715851)) (node (lf 103366643826842) (lf 3178789) (lf 103366643826842) (lf 103366643826842)) (node (lf 15906611405) (lf 3383707) (lf 15906611405) (lf 15906611405))) (node (node (lf 1794203) (lf 15101305051) (lf 16912449622) (lf 1794203)) (node (lf 11142112670088899674126) (lf 132506990739664) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 16980091053) (lf 3424585) (lf 16980091053) (lf 16980091053)) (node (lf 62128917192781) (lf 131951059927056) (lf 62128917192781) (lf 62128917192781))))) (node (node (node (node (lf 1335431) (lf 132505178595529) (lf 102264782405656) (lf 1335431)) (node (lf 12550627467) (lf 15101305045) (lf 15033213024) (lf 12550627467)) (node (lf 96768768655502) (lf 64329148555347) (lf 96768768655502) (lf 96768768655502)) (node (lf 1507504) (lf 3162451) (lf 1507504) (lf 1507504))) (node (node (lf 9597722763) (lf 6241820755) (lf 15033720928) (lf 9597722763)) (node (lf 319523) (lf 15101296848) (lf 15704408170) (lf 319523)) (node (lf 8855234388183685070992) (lf 1693423836420833336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 98530627489893313900199942) (lf 3473761) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 13892706439) (lf 6510288983) (lf 128654538260526) (lf 13892706439)) (node (lf 783718705347707014) (lf 7584161833) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1515689) (lf 1056893) (lf 1515689) (lf 1515689)) (node (lf 129207314768011) (lf 3424627) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 1237015) (lf 120960977551514) (lf 123159127523406) (lf 1237015)) (node (lf 11879686315) (lf 139104396091597) (lf 11879686315) (lf 11879686315)) (node (lf 12685107373) (lf 3408175) (lf 12685107373) (lf 12685107373)) (node (lf 12322848423038629232654) (lf 3539327) (lf 12322848423038629232654) (lf 12322848423038629232654)))) (node (node (node (lf 1006706695) (lf 132506252353737) (lf 15369175064) (lf 1006706695)) (node (lf 12684845205) (lf 6510338135) (lf 131956428636256) (lf 12684845205)) (node (lf 11879702701) (lf 1666395090623021106) (lf 11879702701) (lf 11879702701)) (node (lf 11953940565911115726914) (lf 3408215) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 11476885643) (lf 14832804051) (lf 16107462768) (lf 11476885643)) (node (lf 1859747) (lf 1876195) (lf 1859747) (lf 1859747)) (node (lf 12685058227) (lf 14020102025498824900700) (lf 12685058227) (lf 12685058227)) (node (lf 14564270279) (lf 3424615) (lf 14564270279) (lf 14564270279))) (node (node (lf 97316511015049) (lf 123709622493337) (lf 113262180548666) (lf 97316511015049)) (node (lf 12416589993) (lf 1630362445917274154) (lf 12416589993) (lf 12416589993)) (node (lf 1531963) (lf 8657969249) (lf 1531963) (lf 1531963)) (node (lf 6241787981) (lf 3473785) (lf 6241787981) (lf 6241787981))) (node (node (lf 828746454143238280) (lf 53332555817037) (lf 14630469718) (lf 828746454143238280)) (node (lf 11879686285) (lf 9298240007367613317292) (lf 11879686285) (lf 11879686285)) (node (lf 16980091067) (lf 3522875) (lf 16980091067) (lf 16980091067)) (node (lf 114363102445710) (lf 113259361976336) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 4765048839) (lf 1728595) (lf 138548666662936) (lf 4765048839)) (node (lf 120956615032972) (lf 6376054863) (lf 15705350250) (lf 120956615032972)) (node (lf 16174686383) (lf 7852679221) (lf 16174686383) (lf 16174686383)) (node (lf 1745101) (lf 3359067) (lf 1745101) (lf 1745101))) (node (node (lf 43431850270731) (lf 16443449557) (lf 11677491246) (lf 43431850270731)) (node (lf 1482921) (lf 57731273482311) (lf 1482921) (lf 1482921)) (node (lf 12416508055) (lf 139104597410012) (lf 12416508055) (lf 12416508055)) (node (lf 14564270217) (lf 3285391) (lf 14564270217) (lf 14564270217))) (node (node (lf 5570224147) (lf 12765570287955625001034) (lf 15369453626) (lf 5570224147)) (node (lf 58827831894059) (lf 129758144315562) (lf 58827831894059) (lf 58827831894059)) (node (lf 11584834534455803985946) (lf 3482023) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15906480331) (lf 3416479) (lf 15906480331) (lf 15906480331))) (node (node (lf 1269907) (lf 123709890978005) (lf 15704342614) (lf 1269907)) (node (lf 1433647) (lf 13577380161132188794928) (lf 1433647) (lf 1433647)) (node (lf 16980091053) (lf 3293509) (lf 16980091053) (lf 16980091053)) (node (lf 62128917192783) (lf 15369109520) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 13355835527) (lf 63228026183699) (lf 13825761358) (lf 13355835527)) (node (lf 1261710) (lf 106390194929471084095537184) (lf 15704342630) (lf 1261710)) (node (lf 11879653521) (lf 134705476960436) (lf 11879653521) (lf 11879653521)) (node (lf 47834058006599) (lf 3318163) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 13892722831) (lf 12617996333166656897094) (lf 123156980039726) (lf 13892722831)) (node (lf 10846892702916925472774) (lf 1908841) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 101167016493206) (lf 1056863) (lf 101167016493206) (lf 101167016493206)) (node (lf 120410416455883) (lf 3457393) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 12013723795) (lf 120410684874907) (lf 12483182650) (lf 12013723795)) (node (lf 6862972516324592599178) (lf 68727060930637) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103366643761306) (lf 3309861) (lf 103366643761306) (lf 103366643761306)) (node (lf 1695823) (lf 3408255) (lf 1695823) (lf 1695823))) (node (node (lf 14698111123) (lf 139103053766869) (lf 123159932829786) (lf 14698111123)) (node (lf 97318524510351) (lf 132506990739632) (lf 97318524510351) (lf 97318524510351)) (node (lf 4228341807) (lf 3408207) (lf 4228341807) (lf 4228341807)) (node (lf 62128917192777) (lf 9664610320) (lf 62128917192777) (lf 62128917192777))))))
set_option maxRecDepth 65536 in
private def p1305403 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb2257c1b10335 0xb0424543ad87ba 0x12ce03a815c8963 0xef225ac3cd0795) (w 0xe9225bc3cb079a 0xf2e15083cb079a 0xd1225cc2c10649 0xe821adc35b07b6)) (q (w 0xf741ed44bb87ba 0x12fe1a283a1097b 0x12f41e444c18542 0x982261c345097b) (w 0x74c25744c58386 0x13261f28344898f 0x27a265c19d03e1 0x11ba266c0a100ba))) (q (q (w 0x11fa146c28d051e 0xa3614684710526 0xbd2267c0d701f9 0xb741608329096e) (w 0x58c25944d1868e 0x134e17182fc8967 0xa94153822d098d 0x61a263c26704ca)) (q (w 0x82415444d5822e 0x1366210800c89af 0xe0a26dc3ab0751 0x4840c343838782) (w 0x137e10782a889bb 0xdac1c2c3ab0709 0x1fc040800c86d7 0xe5e1ee839689c3)))) (q (q (q (w 0x32211c4230019 0x109c00644e38866 0x107620e800c884f 0xd840c7835506f1) (w 0x9e4102819a86ab 0xf861f0834486c3 0x11ba272c0f10309 0x1192237c295052e)) (q (w 0xda2273c4230086 0xa5c238436986ae 0x12421f44e98522 0x80c0cd44eb88ce) (w 0x10a6214800c8407 0x13b615982b5066d 0xe321c8c3cd0721 0x13be1e4838d87ba))) (q (q (w 0x1ba1e0c3c107c5 0xdb2037c14900d2 0xe441c0436d86b2 0x5dc087818489e3) (w 0xa06140819a89e7 0x28a27ac3d707a9 0x43c05e40a38092 0x13de24e8433089a)) (q (w 0x13de27b81130899 0x108623984210179 0xce227cc373031d 0x2f227dc2b3056a) (w 0x422219c49d0866 0xf5c1cc44fd827a 0x9641c7c38f0733 0x140608d818489ff))))) (q (q (q (q (w 0x1bc047c08f0139 0x1be0a4818300d2 0x44418080eb0205 0x106c00645038412) (w 0x107e20f800c8a0b 0xb22063c0a9018d 0x6ce18082ff0366 0x123a1f2c3ab07c9)) (q (w 0x56a283c34b069a 0xc0a284c1650256 0xefa285c1b1036a 0x91c21d435786ae) (w 0x3a407a82d6877f 0xacc0ed82ee85af 0xece1ee83b28a1b 0x12dc19443dd8792))) (q (q (w 0x144603e809e8a1f 0xf1a289c13b0139 0x1dc04e43c7879a 0x145e15982ec8a2b) (w 0xc9a1a8c3d106a1 0xf5c1e24315862a 0x1466033809c878b 0x27228dc31308f9)) (q (w 0x147e042851d80d6 0x118c021804709b2 0xa46148828f051a 0x10c023851f084d) (w 0xa44274828d08ce 0x6b60d681a88523 0x109a1ddc4f50775 0xa4428844e9810a)))) (q (q (q (w 0x6b40f6428d851a 0x39c07141ad83e2 0x422148c109020e 0xa4614880a90156) (w 0xdba290c1630305 0xc4c199435986b2 0x2bc15782ac86df 0x149602380a08a47)) (q (w 0x149e017803105b1 0xbe2294c311066d 0xb8c19b450f8a1e 0xbc015809e8a57) (w 0x9fe13f82808a5b 0x14a2140c237063d 0x422294c30905b6 0x14c6148852f805e))) (q (q (w 0x8921dac3d70769 0x51c0c042318462 0x14d603e82648a67 0xcf229bc2db05f9) (w 0xf441c345398476 0xaa413b8360870f 0x1242824361854a 0x6dc029453b808e)) (q (w 0x14f616e82f6836f 0x7b21d7c3cd075d 0x34c164453f8092 0x66a2a0c2fd0602) (w 0x9241934543835e 0x14a629482ca8a8b 0x80a2a3c0dd0211 0x1f404e4203840a)))))) (q (q (q (q (q (w 0x143407a84e4840b 0x108c14984d889cb 0x100e201800c8a1b 0x15260c381310309) (w 0x63c000835106e5 0xdce03c809e86a3 0x66a059c0b30019 0xec04f420f841e)) (q (w 0xaa40ec82a48077 0x152e0c8819704a6 0x11bc232829308c5 0x11cc14b846888c7) (w 0x107c14b84d888cb 0xd561aa80b088e7 0x6c615381b10549 0x131a2a6c237066d))) (q (q (w 0xa4c21e454f80fa 0x80415045518876 0xf0e1d583c28aa7 0xc9a2aac27b0675) (w 0xc4c25ec345097a 0x156625f829e8aaf 0xd1412b839907bd 0x98401881ca8ab7)) (q (w 0x77417641cb84ca 0xb440aa830e85db 0x157616e82ca82ab 0x86610e821906a1) (w 0x876128824f0335 0xbb2107c20b041d 0x93e18182fd01e2 0xb0412683cb0651)))) (q (q (q (w 0x14400c802284a3 0xa40f6402380a6 0xf0c1d440538062 0xd4606680c685db) (w 0xe521d4c1790305 0xd121e1c34507ca 0x5bc22643cb87be 0x5a40c1416f84e2)) (q (w 0xf541eb83de87cb 0x63a1ebc34507ab 0xf041d8437986f2 0x112416082b9068a) (w 0xf6c25d829c8763 0xe561d583948783 0x13821edc1f30551 0x12dc17943df8836))) (q (q (w 0x111422482c10972 0x12de016809e8837 0x7aa25dc1f305e5 0xcc200fc1ed003e) (w 0x61a1eac34507aa 0x356090830301aa 0x6a2270c2450549 0x12e20d4c1eb003e)) (q (w 0xb0415c455f8986 0xbee17d81868ac3 0x8041f5803f03d9 0x19c050456383e6) (w 0x70413c82608acb 0xdde1bb818e8acf 0xfaa1e0c3c10689 0x5e419e4569824a))))) (q (q (q (q (w 0xe761d5839c8ad7 0x612046c08d04d1 0x157c22443ab82ea 0xec61d884448adb) (w 0x7222b6c56d0889 0x72616a82d30066 0xaa21f1c3e30689 0x7822b7c2a7046a)) (q (w 0xafc19245718346 0x13be277823e8ae7 0xc7a096c0ad0259 0x2ac06f431f856a) (w 0x38e05580e281bf 0xc72070c0ab01c1 0xacc175431d856a 0xbbe15982ee85d7))) (q (q (w 0x14ea164c2b10591 0xad4140453b8086 0xab605782ac8503 0x2fa15ac34b0971) (w 0x63411140bf814e 0x8860c682208447 0x69a053c0a70181 0x1042a340c18316)) (q (w 0x69e1a785528317 0x9420c6c18d0431 0xd4c0004219869a 0x9461ae80b08003) (w 0x63a058c35f0161 0xdf40d5418f86ea 0xd161f383448357 0xdea0d5c3cd0355)))) (q (q (q (w 0xf441b1434f87a2 0xd761db836486a7 0xdda0c7c3b7031d 0xdc4000435f873e) (w 0x2a6054800c8003 0x32057c0af0019 0x2b400640ab8156 0xd8e215800c815b)) (q (w 0x321b2c4310019 0x10b40064371885e 0x361f4800c86eb 0x2f2003c0070179) (w 0x2c05e40098012 0x2f60ce81ea8017 0x15c21bbc4ef0569 0x82421c837b8376))) (q (q (w 0xb24181437d83e6 0xb2628b80f1016a 0xe7e00480070159 0x3821dbc26b054d) (w 0x12cc12c402f805e 0x54c16743cd8666 0xe641da833104ba 0x54e1ad83cb07a6)) (q (w 0x66a167c34b0891 0xcea143c443050e 0x13c40f343d182f2 0xc0c078851683cf) (w 0x9c04b430385fa 0x6321f3c079013e 0x1d412d825d04e6 0x67c01a8037013e))))))) (q (q (q (q (q (q (w 0x7840f183eb034a 0x110415381f30422 0x4cc03240378832 0x27404b809900b6) (w 0x2c003850480b7 0x52c08d80978012 0x110c0c18185029a 0x6361da82ca8267)) (q (w 0xcba0cfc209054d 0xf4c19941a585b6 0x6ec0c6837e84e7 0x111c15582dd06f6) (w 0x63621e84390392 0xbba1bdc2870549 0xb4c16c837f81d6 0x10ae00e80a887d3))) (q (q (w 0xb4c12081e90ac9 0xb741e48447071a 0x111420d818d056a 0xcac18984e5055a) (w 0x6360f984490886 0x6340f4c3d10899 0xa1c2b7821b04aa 0xdec21d8237048a)) (q (w 0x63622584430336 0x111c0a082fb0391 0xe0c1e4837d064e 0x68c11f8393071a) (w 0x95422182ad088a 0x7a2156c2090872 0xa1c2b782ad0626 0x10ec10d8237048a)))) (q (q (q (w 0xdec22584430336 0xf4050418d831a 0xad41ee855c807b 0x14d20f4c3130556) (w 0x66c156c2a5045a 0x63421e82870886 0x14c00f8504831b 0x68c222425f84be)) (q (w 0x13241c281e105f7 0x6e421c82a703e6 0x14d42a8432b84c2 0x66c0c682a5045a) (w 0xd520c6c2870886 0xbe2143c2e105be 0x50419181870216 0x60c076812685bf))) (q (q (w 0xb7c19442e1830e 0xf2419283b90792 0xc8e03a851885bf 0xd560a085210661) (w 0xdee08d81670309 0xc7a1bec1c307d1 0x5240c14393826a 0x3b4068812687bb)) (q (w 0x1bc0a48183030e 0x106e144818c87d3 0x82c10683e90a95 0x82e0c6841b054e) (w 0xcf2106c1bb0ab5 0xf421c9c3370726 0x110c04b441b84d6 0x9ac0b7833c812f))))) (q (q (q (q (w 0x10b60fb83c082df 0x86c17dc2fb047d 0x10e41f083910876 0x10fc1df843d0896) (w 0x10c611a854c885f 0x476091811d012d 0x972091c4310725 0xb74197415582aa)) (q (w 0xa640ef842e8863 0x5e40c2442f84aa 0x58c09944b38216 0x4940c244b98666) (w 0x2941f5817909cb 0x5340a5809689df 0xb8c17381ca89e3 0x3c05f451783be))) (q (q (w 0x6ac0f282bd0192 0xd740c781f50586 0x3e1d784370882 0x88c18983550aad) (w 0x113413a800f0712 0x9ac21e82db0a2e 0x13241c283cb09ea 0x90c02b8227042e)) (q (w 0x68c1f08391047e 0x73c0e681e0817f 0xbfc08e82128193 0xe4c0c9819705fa) (w 0xc4409a8325057e 0xc1208ec33d066e 0x4d60f981f90ad2 0x78401280110001)))) (q (q (q (w 0x15c09a801183ca 0x68c1df8243047e 0xde421b84190876 0xc4c19282bf0586) (w 0xe24111811d089a 0x15c05f80c9001e 0xe1411f8243044e 0xf842648391096a)) (q (w 0x77c21b84410346 0x10ec135842f0532 0x441c5400f877e 0x8fc12180570446) (w 0x3e00784448023 0xc92012c171012d 0x111202bc2f3065a 0xf8425a80570582))) (q (q (w 0x11240fb83e306ae 0x5cc08f809680af 0x8fc1838010817f 0x11140d182b50762) (w 0x10ec2178419086e 0x12d41c881f7077e 0x1124264838507c2 0x5041d44011801e)) (q (w 0x1134008822b097a 0x3e1df800f00ae 0xc2c18480590441 0x15e09281868023) (w 0x1660e881cd0595 0x5040b181250311 0x3262ab83130666 0xb9c0e5821705f5)))))) (q (q (q (q (q (w 0x324226811d05c6 0x136c14e81f907d6 0x13241c884b509ea 0xa640ef83e10796) (w 0x112421d842f087a 0x113208ec00f085a 0x7e41f580c90506 0x132427a84db053a)) (q (w 0x10bc21e811d0796 0x112c007842d0892 0x3261898430801f 0x892007c3bf001d) (w 0x159c08ec26700c6 0x4d60cb82790382 0x3c21f832b0875 0x9f421f418983be))) (q (q (w 0x110c263418f801e 0x894031800f087e 0x6340c9818f0312 0x4d6007843f026a) (w 0x626007820b087d 0x6220c7c20f054d 0x6ae007843f0362 0xc3412c81510665)) (q (w 0xf2c1e3839909ea 0x86c0d5826b07c2 0xc4c21d8135087a 0x98209ac44d0896) (w 0x74c03f8197044a 0x6c415384c7031a 0x9f4007843f0886 0x112203fc00f087e)))) (q (q (q (w 0x54c13582dd006e 0x10f410d81bb041a 0x13241cc838500fe 0x10fc09a84470796) (w 0x112c189843b001e 0x8fa01bc435089a 0x9f40d8407f8346 0x6c413583cc826b)) (q (w 0x10f410d830d0252 0x3c21f8189026a 0xf841e380370876 0xc4c1e584f50732) (w 0xe4a01bc44d0896 0xa9c0c681db032e 0x10fc01b828b0362 0x7741bf400f801e))) (q (q (w 0xb2a01bc2d305b2 0x85c0dc8309065a 0x4a603e826504ce 0x14a20a8c035013d) (w 0x99413382170372 0x8d40ec84ae82a7 0x47608e82608313 0x6ae17282d70679)) (q (w 0x706172816d0679 0x72e0c981970319 0x25a0e6c52305a5 0x20bdc17b02fa) (w 0x10d40aa80d9043e 0x9bc136816f06f2 0xb4420c84370882 0x15aa06cc2cb05b6))))) (q (q (q (q (w 0x86c03f415585c6 0xb940be833880ff 0xcbc0f9853682df 0x9c41d083d3053a) (w 0x73e174833882fb 0x2f20e8c3df04d1 0xfc04f40bd8372 0x8fc05e825683a7)) (q (w 0x47205ec38d072e 0xde1be8037032e 0x766262822d0239 0xe74120832304b1) (w 0x76e10d84c9072a 0x2941f5807d03a5 0x7ac0d781a883a7 0x6fe0df811c8353))) (q (q (w 0x67411f821703a1 0x6fa00fc1eb003e 0x70c01b41d1832e 0x78617682f6806f) (w 0x5f61e4857302f9 0x97a0e6c1b90399 0x131413381eb80c6 0x14ec26541f58386)) (q (w 0x99c10b8063047e 0x2fa105c1c3098a 0x2fe0c381830232 0x56a0d2c1a50899) (w 0x70c2b1420d82d6 0x76c1d0843d053a 0x84e007843906b6 0x112210bc21b0179)))) (q (q (q (w 0xefc21d844b0426 0x69417e4213887e 0xc940f982bf09a6 0xe841e483d3053a) (w 0x73412b41a586b6 0x7a0e6c3970436 0x10f40e1827f040e 0x110c1d0838d039a)) (q (w 0x7e171844b0872 0x134c18080d302f5 0xce400f829d03e6 0xc4c22682e30a56) (w 0x3c10981a50622 0x10fc1df843b0896 0x34e0a080be803f 0x2c407284f1017d))) (q (q (w 0xc9c1af82c7062e 0xfac06983150652 0x8040fe81ff089a 0x74c14e80c9080a) (w 0xe841e483d3087a 0x11241ad81db0ab2 0x10e420c84370882 0x742058c447001e)) (q (w 0xc9415f8303049e 0x101425c83d9096a 0x1134189844303a6 0x2f40be40bf8896) (w 0x7cc05f843d0436 0xc4c25f829f053a 0x2c40078439089a 0x5ea05ec44b0876)))))))) (q (q (q (q (q (q (q (w 0x7cc202813301aa 0x12fc14f829d09de 0x112c00f80b1017a 0x7e21f83bf0876) (w 0x5e15d80170181 0x27a058c1d705f9 0xb2205ec1f10062 0x2c418140bf83ae)) (q (w 0x2fe05f85408163 0x13bc20281790265 0xe841c6820a8183 0x7d40f9843f0542) (w 0x3c21c801f04d6 0xed41e2812881a7 0x70c22382ab0796 0x10f4135807d04ce))) (q (q (w 0x10e421f801f04e2 0x11342258445001e 0x35420d801e81ab 0x4a4188856c8253) (w 0x35400f826b02aa 0x3640de80008253 0x540d0805506f2 0xf14120823f061e)) (q (w 0xf2c1ca839d076a 0x111c22282ab0992 0x106421b84410252 0x7c136826f01aa) (w 0x112c21d821b087e 0x621f83bf087a 0x112200ac0850a75 0xae415f82f105fa)))) (q (q (q (w 0x7cc0f782db033a 0xebc15080150596 0xf2c1f083a1076a 0x6e422382ab06b6) (w 0x10fc1308265098a 0x3c21c801f04d6 0x5622584450002 0xa840a981f303d5)) (q (w 0xf2c1d083b5078a 0x15622382ab06b6 0x15400080d30875 0x7c135843f002a) (w 0x3c21c800101aa 0xcea00ac44b088a 0x18c06f81590462 0x6ac13382d90a4e))) (q (q (w 0x10e413584c50386 0x148c06a8001001e 0x5c15c4055803e 0xd3c1c380110642) (w 0x10dc220824b09f2 0xf141d78059048e 0xaac1e583e1076a 0x95421f8055088e)) (q (w 0x112c2228001001e 0x600f80150452 0x902008c19705d5 0x86c11f40158436) (w 0x42c16082f8802f 0xd6c1dc8179030a 0x354000829b088a 0x7e224843f003e))))) (q (q (q (q (w 0x7a02ac4c30651 0x35421f80010182 0x72c10182a68003 0x110c00784390002) (w 0x16603b851c803f 0xaa40d781ef0a76 0x80c00f8289031a 0x3c21c80010396)) (q (w 0x5ec0c140018886 0x7e1a6843e801f 0x30622683470001 0xa9a069c2cf0001) (w 0x304000801f0516 0xa1411b83d081ab 0xa141528443041e 0x30406980d5041e))) (q (q (w 0x6000801f0886 0x67a00fc35902ad 0x3c419c40c184f6 0x8040f081a681a7) (w 0x36603480a081ab 0x4c40ba8147012d 0xc6c18c82868253 0xfc06c84048263)) (q (w 0xa1c21c83eb0286 0xca40fb81ff0402 0x10dc22082f905ea 0xca406583410832) (w 0xbe2065c341058e 0x3661a081ff058a 0xc6406c80cb0261 0x12d419983350636)))) (q (q (q (w 0xe8c1d2835709ea 0x106421b8441074e 0x58c0c3810b0682 0x92065c0010306) (w 0xa7410083eb023e 0x61c07683410196 0x98a012c0010306 0xf9c01680650466)) (q (w 0x1474034801b0a0a 0x5c4288807d013a 0x32e1358271087a 0x284068804f05c1) (w 0xefc012407380e6 0x113422481830196 0xc4c2254025887e 0xd041d284b5064e))) (q (q (w 0x51404b40d98002 0x8041f581190263 0x61406780d9053a 0x4a40a080010682) (w 0x3bc026812681b3 0x33c03e85110132 0x9c4065843d030a 0x13622480d904d6)) (q (w 0x13412681490809 0x9621f844d004a 0x412026c07b0139 0x86c27f40cb8222) (w 0x70c0ec4017802e 0x99c031826081b3 0x3be02481ee80c7 0x4ce0d181e700fd)))))) (q (q (q (q (q (w 0x50e12e838f047d 0x52e0b8814b0305 0x150a0a9c1190755 0x5560f681ef03aa) (w 0x56a0abc1710305 0x2b20acc15f00c2 0x6ca02fc05f0036 0x42205ac0b50222)) (q (w 0x2f2088c0ab0152 0x22427440bd8086 0x67e08683ec82fb 0x686036806b09b1) (w 0x234112822f04cd 0x1dc02384e6811b 0x1432023c09d0142 0x11c0d2c06d00d6))) (q (q (w 0x11e149846308de 0x4b20d3c2dd0661 0x10c1b9412f825e 0xb62023c463008e) (w 0xd920d5c2d503ae 0x6be24d8009000e 0x6f6089810f000d 0x115c00480070839)) (q (w 0x2ac0548102839b 0x10aa0e8c009000e 0x41608281030052 0x4120e6c00b0399) (w 0x2c0e8410582b2 0x416082815e82b3 0x74619c823b063d 0x7440e041d3867a)))) (q (q (q (w 0xc7a0b6c16d05ca 0xba405a41c18a72 0x7060e0831c816b 0x7460fc820108d5) (w 0x11540438083084d 0x294100821883ab 0x111421f844903b3 0x27a0edc40507d6)) (q (w 0xac0af41e18a62 0x572043c087013e 0x17e043809f00be 0xbaa0afc1650305) (w 0x2b40b041e783ba 0xce40f3833a815b 0x79e13584e082c3 0x35612680a501a9))) (q (q (w 0xbd2040c08104cd 0x6ec12d41eb8582 0x7be06b82cc83db 0x7c61a3834d0925) (w 0x10ea038c14900e1 0x100a0fac4050492 0x284014804500ee 0x5fc0fa8249013a)) (q (w 0x10403b84d883fb 0x7fe050809d008a 0x62e0c5804103c1 0x7860ff813d0342) (w 0x53c0bf81f50492 0x4f40c5840283ff 0x7fc0fe806b00da 0x5fc0fa814f03c2))))) (q (q (q (q (w 0x7860a281568317 0x7d612382490819 0x7f6238824d0811 0x44c0ffc147030d) (w 0x7d60fa81fc840f 0x7f608781770301 0x1c2015c02b0205 0x9140c18069011e)) (q (w 0x41a038c18b0292 0x87426f402b8056 0xd2429e408f8322 0x646005839e8317) (w 0x52105c34706dd 0x2ec05a40158526 0x1fe14a807e816b 0x5b2012c28d0049))) (q (q (w 0x8d40aa416d8172 0x84e1a5855e82ab 0x50a10cc3470aad 0xa340ed41438526) (w 0x3561a680d483b7 0x32210ec34b05bd 0x6240aa40c98696 0x5e149801682ab)) (q (w 0x85a099c2970265 0xe40f241898526 0x7e614781a303f2 0x5620e6c4570399) (w 0x4ca10fc147028a 0x50419441338376 0x4c60a381308443 0x4a60c381290309)))) (q (q (q (w 0x88e15882b305fd 0x4fa061c0c30365 0x4be002801b025e 0x10a20d9c06b0155) (w 0x107a113c21f008a 0x1ac0d082430346 0xc1c15c41a180ce 0xe441d782b5047e)) (q (w 0x68c0f28381096a 0x13ac248847103f6 0x5fc1a184b107ea 0x7220f2c03500e2) (w 0x89c0cc82b3010a 0x274074821f01c6 0x61c09d8049030a 0x41c081802b0a46))) (q (q (w 0xb04252402b829e 0x28401480a881c7 0x5d421040a9813a 0x4dc28a80a8820f) (w 0xae01580c5030e 0x65c11782150545 0xac09440a98326 0xcc06f402b82fe)) (q (w 0x60a094c2d505a6 0x4640bd81378262 0x4c40ab413b823e 0x5ee08d8121012e) (w 0x64e03883410441 0x6661d483bd096a 0x5ee0bf817b0055 0xb8403080cd027d))))))) (q (q (q (q (q (q (w 0xfc0c9806b0a3a 0x85c0aa83c90a76 0x110c01580710686 0xb0421d844b087a) (w 0x5fc0bd8449088a 0x3c226403f84d6 0xf2408f83130326 0x68c1c683eb06ee)) (q (w 0xfc21c807f03f6 0xd0c0f982a9054e 0x112c10d802b00e2 0x1114160843b087a) (w 0x3e0bf817b0892 0x10e410183b70311 0x3c10e838d00fe 0x110c03883410396))) (q (q (w 0xb0421d844b087a 0x5fc0bd8449088a 0xd040cc82f8801f 0xfaa01fc02b0216) (w 0x9401f82010276 0xac160800f087e 0x5fc0bd8449088a 0x5040a481da801f)) (q (w 0x9409d83a902fe 0xfe0bf817b0056 0x14ec09780270095 0x1444037851d00b6) (w 0x344066827d00fa 0x7840768097023e 0x4d40c6405b8306 0x72c02d81490a96)))) (q (q (q (w 0xac1a0800f007e 0x442007c17f029e 0x28a01fc06b00da 0x124029803309fa) (w 0xfc05040338a7e 0x3c024803300a7 0x8040fb811507de 0xce0f9800f0056)) (q (w 0x3202dc04900a5 0x1fe05084cd00da 0x284266806d083d 0x7ec23340d180b6) (w 0x4f4297413b87ea 0x3c02080a1013e 0x1fc0fd80d0827b 0x1d400b83f280ff))) (q (q (w 0xffc28e80850346 0x7ec00683f107f2 0x1840a2813e810b 0x1ac068c51d0016) (w 0x214234841f00d7 0x9ac03f80450202 0x7cc038805b054e 0x44c0878115027a)) (q (w 0x50a02dc02b001e 0x314298407f8436 0x1fc23f81c302fa 0x6740dc80a300ea) (w 0x4ec077853f007e 0x122c24881e508e2 0x1c40a7811500b6 0xcc0f9800f0056))))) (q (q (q (q (w 0x3740294033827a 0x6ac177403f81fe 0xb04251405385aa 0x4040d0813e80b7) (w 0xd0c02080450092 0x106007802b00e2 0x6f4004800b0221 0x872024c10f0226)) (q (w 0xd8c02082c1071a 0x240c8800b0092 0x55c0198071037a 0xac0078113021e) (w 0xc4c1d484f68083 0xbe41de84b5056a 0x10424a849b0582 0x42c038817f0682))) (q (q (w 0x1060ab80330056 0x6f4004800b06c5 0x143a024c113021e 0xac08580710682) (w 0x51402440338066 0xb040194071892a 0x3c02080710282 0x5423840338056)) (q (w 0x60a020c49108fe 0x146c23d407f82e6 0x4040358370810b 0x43c09e809f008a) (w 0x3c08b84990226 0xdc2035c0330056 0x114080809b01a2 0x45c24c8113021e)))) (q (q (q (w 0x1ac03b8370808b 0xac0078033022e 0x42401f829080ef 0x53c0228077018a) (w 0x1ac019802b001e 0x572007c06b00f2 0x59405c8509005e 0x174063813e8057)) (q (w 0x4842994005800a 0xba40e081ce805f 0x126c189849c8067 0x138c18981ae808b) (w 0x11400380090016 0x2400580ae808b 0x64202ec2af000e 0xc4c254406b8256))) (q (q (w 0x36c08240778956 0x28e1dd818a8137 0xc7a00ac2490029 0x460b081d30022) (w 0x2be00880f103a5 0x84a062c38d0029 0xf5c10540c78492 0xd6c13940d1868e)) (q (w 0x22425b826881bb 0x24005840281ff 0x4062078007081e 0x2c004800706e9) (w 0x1c0554105892e 0x1c20f41098016 0x446234800b0012 0x456000800f0869)))))) (q (q (q (q (q (w 0x1164229813308a1 0x562099c45b08be 0x5dc280413b8446 0x2c0038426827b) (w 0x2400641438012 0x50e2448142801b 0x24005800706c5 0x2c0d74155892a)) (q (w 0x3f41b581e282bb 0x3c1a483e282f7 0x5fe08c818482fb 0x29a02fc05f0139) (w 0xd4c07d80fd0026 0x1e401d401384a2 0x5a403d805e814f 0x7e00f834480f7))) (q (q (w 0x61c0ba814d0841 0x108207dc14b030a 0x3ec0a58113021e 0x65c13c81be81f7) (w 0x41e0b8810681fb 0x53614681f50979 0x10820c4c28b0675 0x7740cd418d82ee)) (q (w 0x6320c9c3010a16 0x844153418d82e6 0x64e11a81928333 0x40a009c0d70025) (w 0x79c10940c38186 0x3c1ad410381a2 0x10840c6817e8337 0x6320d0c145028e)))) (q (q (q (w 0x6840c18187023e 0xfbc0fb83fc831b 0x9c406e41a183a2 0x426004810881bb) (w 0xfca0aec49b02b9 0x320d5c40104e2 0xdc2006c0070016 0x6be00480070016)) (q (w 0x13ec00881210321 0x91c25e401182d6 0x6fe08d83aa837b 0x49a0e4c10d0801) (w 0x117205bc0b70172 0xacc084419f833e 0xaac0f741cb80a6 0x7460b3817e839f))) (q (q (w 0x108a0c0c11b0301 0x76e0058009000e 0x76a0d7c499035d 0x51403f41db8902) (w 0x1ac084820c80ff 0x320f1c4fb03bb 0x5dc0bf400d87ee 0x46409281ae83cb)) (q (w 0x7be0a384dc8233 0x2942058271082d 0x7d40d083c10356 0x8640ae41ab8532) (w 0x26411e806483ef 0x5c40ed4065812a 0xb8c094409582ea 0x7ee09e85230133))))) (q (q (q (q (w 0x84a0fbc1f70865 0x7d423c8475010a 0xae095802a810b 0x582095c1770301) (w 0x7641f640d381a6 0x5ba0c0c45908ba 0x5be0bb82e50382 0x5de0a58175035d)) (q (w 0x4a20e0c0f1024d 0x5c40ba805d0396 0x80408682f88397 0xb740f541d98582) (w 0x80620083fb07fa 0x128c24f8313034d 0xf520d3c4a1094a 0x114094800f05b6))) (q (q (w 0x5d409081cd0866 0x55c0c1818702c6 0x133a101c52301ee 0x2541b68511006a) (w 0x41400780dd068a 0x4840e68433008a 0x61c0b181750216 0x25610181570306)) (q (w 0x130206ac2dd01a9 0x35206ec1a10356 0xfb422d845d021a 0x14b406f40d5880e) (w 0xdc405e846a81bf 0x8040ec81f9033a 0x13d41c881a70486 0xf2c1f083570706)))) (q (q (q (w 0xa640fa808507c6 0x3c06a8460810b 0x1b406f8053010a 0x148c066813f00ce) (w 0x4b40b181750216 0x55c0c1818705c2 0x14e04a80f700b2 0x84a01ec06d0079)) (q (w 0x3c0fa83630626 0xd9420e837109c6 0xa6402b8059014e 0xd42029c053007a) (w 0x61c096813f003a 0x1a405080590296 0x14e07b805300af 0x152042c181080d))) (q (q (w 0x2f61608095801e 0x3561b1841d06e2 0x1074271800f0431 0x3c0fb40df86ca) (w 0x9c0328175039a 0x16406f8079013e 0x12f2086c1f501bf 0x734022800f049a)) (q (w 0x5140a081bf0202 0x60602981470292 0x149404e807d01b9 0x21400780df00da) (w 0x50414c81f50302 0x14c0a38149028a 0x1f401e810c80fb 0x5040a28149028e))))))))) (q (q (q (q (q (q (q (w 0x462029c29900a6 0x3c267407d823e 0x12624a8048810b 0x4ba06ec0b902dd) (w 0xd2c0f5401d803a 0xce05c803281bf 0x12054c22d0151 0x3c00f400580c2)) (q (w 0x1860ca808e803f 0x64a047c29503d9 0xb4046410d8446 0x56c1598190811b) (w 0x6ca08cc50905aa 0x1dc2a2412f80da 0x2b203bc41308f2 0x147400d808d025e))) (q (q (w 0x22e045809f013a 0x56a029c07b00a5 0x74c07880e10022 0x422008c16b0056) (w 0x5b40ee402b81d6 0x6140088147028a 0x5ac27d80870306 0x2ba008c05301ee)) (q (w 0x1a4039408d816e 0x1ce0c3824503ea 0x612056c3a900a5 0x582046c179011a) (w 0x3c0de81790622 0x2340c681e5039a 0x2b40a08147028a 0x236008805301ee)))) (q (q (q (w 0x49c01e80a701a9 0x7d40bc8059030a 0x2b40a081470292 0xa6407b808d01ba) (w 0x212046c01100a6 0x7c1b6807502a2 0x41400780d7068a 0x5cc0858121039a)) (q (w 0x60c095818702c6 0xb6c0e78362803f 0xcdc0058009000e 0xc441da826b09da) (w 0x3c0de83cb0ab2 0x734210815d020a 0x7d40a281470282 0x3dc0fd801f0292))) (q (q (w 0xa640298011011a 0xfe416d81ce800f 0x2940bc833909ca 0xf2c0038311076a) (w 0x414080800f037a 0x4f40e6842102ba 0x5040a381450292 0x3dc04681fb003e)) (q (w 0x1ca003c01100a6 0x7fa008c1f50292 0xadc184401f823e 0xe6c25a83c7064a) (w 0x5e10d8259002e 0xaac16680f90575 0xee41d683b306b6 0x752029c2dd01be))))) (q (q (q (q (w 0x104033809d0a4a 0xf240d1838d08ce 0x11fc10d82b506ee 0x22c008849108e2) (w 0x15a008c48f029e 0x84c0fa80418292 0xc4c0088455001e 0x122c24784910926)) (q (w 0x57a008c00701ee 0xdec0a18057828a 0x55c0a1407383de 0x5040c1818701da) (w 0x7bc2498313029a 0x1c0398455001e 0x1cc02080070922 0x4600380f70022))) (q (q (w 0x94a020c2c100a5 0xdd2029c2a90ade 0x14a039c3630082 0x114a029c54b042a) (w 0x3c1e98407018a 0x2ca046c0d10416 0x6c4129823907ce 0x3c1e140a5854a)) (q (w 0x105c2308485002a 0xda4042408d811a 0x12b425484a702fa 0x10423b40ad88be) (w 0x2ce23e847508f2 0x2b4059827d0119 0x9ac048809f006a 0x4fc033806d014a)))) (q (q (q (w 0xbbc02c812d0252 0x42c07680b7019a 0x60c0c382e102c6 0x1ec00883e90a96) (w 0x322046c0f70a46 0x92400b40918146 0x24424f84110906 0x62c22d40178626)) (q (w 0xc9c25a800f077a 0x9ac15282450432 0x86200bc313002e 0x3c0b180d103ce) (w 0x246085819f030a 0x8640078133089d 0x14941548035048a 0x5c03681f30142))) (q (q (w 0x66c1e4401780e6 0x5a03bc45d00ee 0x144c02c807500f2 0x50403b80910166) (w 0x3dc00883e9011a 0x92404a401780f6 0x1e620b846101c6 0x50403b801708fa)) (q (w 0x3dc1f4807b011a 0x70407382d4802f 0x10ca04ac185024e 0x40400782490432) (w 0x2540ba8107039a 0x148c03d83e9002e 0x5140a3814101ee 0x10422d4017811a)))))) (q (q (q (q (q (w 0xf6c0c5404188b2 0xd5c12282490822 0x104007817d097a 0x10605980790626) (w 0x1dc02080910391 0xdc09a80528083 0x441f480170082 0x504291807b01ee)) (q (w 0x16c02a4017811a 0x117c2548249001e 0x50400b841508f6 0x1ec07b83e9011a) (w 0x240058072802f 0x41412484d1092a 0x1f421981010842 0x260c2817f0216))) (q (q (w 0x17c16a80830155 0x5fc00482ef010e 0x5140ae852302d2 0xf42a583e50282) (w 0x4400b81d1003e 0x28402781868013 0x2e034814900de 0x147401d807306e1)) (q (w 0x29c0394041807a 0x1040028157035e 0x3b4085803d01ee 0x1600f8183030e) (w 0x7c00281570865 0x60c0c380ed002e 0xb741ab80de800b 0x12a425184a702fa)))) (q (q (q (w 0x72c002845f095a 0x42c004801f01ee 0x5c0058183030e 0x3c12484bc800b) (w 0x73408080450842 0x5040a28153007b 0x7c0058009000a 0x19c0264005802e)) (q (w 0x15141e4838d002a 0x40402281db0842 0xf940a0814502ba 0x6400580208013) (w 0x1a4030806f0142 0x22c004400b83de 0x2600581ef06f6 0x5040a2811b0079))) (q (q (w 0x2c0f78183030a 0x5e00880050012 0x27400e80290095 0xa9c03382090142) (w 0x3441ca826b002a 0x73400781630992 0x10cc08081db0842 0x3b400581ef01ee)) (q (w 0x740504015830e 0x55c00a401980da 0x440028009002e 0x540ab815c802b) (w 0x140f7818701da 0x6fc01e4015802e 0x7bc00bc141028a 0x4400280090016))))) (q (q (q (q (w 0x61c0928014803b 0x12a00ac005003a 0x824129823907ce 0x9f415382a50362) (w 0xb4131401d8a22 0x72010c089013e 0x60c0c38019024a 0x5400b800b01ee)) (q (w 0x140f7800b0012 0x51c01e40058022 0xea400240098282 0xac035820c8023) (w 0x13ec0e980af05ca 0xb1c1608012802b 0x154246831706d2 0x39406e814d07c6))) (q (q (w 0x11540a181f5001e 0x10942438491091e 0x12f418881888027 0x4040e68249001e) (w 0xa0419d40178842 0x3740694019854a 0x64142831f002e 0x61408580150026)) (q (w 0x440a081470292 0x5e4002807f000e 0xa2c00c4011800a 0x7bc09e80070286) (w 0x14008817900fe 0xaa40db8022800b 0x4e06d81188023 0x4e009810f0135)))) (q (q (q (w 0x4540b28167012d 0x6bc2688104802f 0x1c40fa84f70026 0x514067810b021e) (w 0x60c0c283dd0282 0x14012852302d2 0x5040a2803c8027 0x84a00ec10f0226)) (q (w 0x6bc0228049001e 0x740c18171039a 0x8e087811303ea 0x12400782470425) (w 0x5dc0e68143008a 0x8c1ee80fb0296 0x22011c113021e 0x61c004c1750292))) (q (q (w 0x4c0118549030a 0x31a009c005004a 0x4040d78045001e 0x5c408381cd0092) (w 0x43c089801d0306 0x76002807b022a 0x1140ae800f0205 0x5dc27b81cd0092)) (q (w 0x43c089801302e2 0x58c002807b022a 0x4e00e81490306 0x6142a4807b0011) (w 0x4da004c013030e 0x152409d4013802e 0x4e0f78013022e 0x45407a80e90185))))))) (q (q (q (q (q (q (w 0x2ec08d837b030a 0x2600280090026 0x15c0c181470029 0x56004816b030a) (w 0xbc019807f03c5 0x56004801502d6 0x1600a80050229 0x6740d180ef0221)) (q (w 0xbe41d781f30ac2 0x3c16083b907c2 0x7340d782ab0336 0x44c0ae8421020a) (w 0x1fc0c380490216 0x1400481fd002a 0xb6c01f82d4802f 0x3c1f1835701be))) (q (q (w 0x42c08981cd035e 0x5c03f81870092 0x240fe80150a46 0x92405e4017800a) (w 0x10840e681af02aa 0x5240a384f30202 0x2400b8141028a 0x4a00ac005002a)) (q (w 0x5400280f7016a 0x5e400c40058012 0x71404040098516 0xc401481ac802b) (w 0x661b0828c802f 0xc23181a50a49 0xc03682048007 0x5e00b809e8007)))) (q (q (q (w 0x9a413382770449 0xd5c25d401d851a 0xad40dc83cf0352 0xb7419f824503d2) (w 0xa042aa40238582 0x9ec09180b901ea 0x9406c82ea804b 0xa3407e827b0246)) (q (w 0xa3413d84ed0032 0x65c0eb811c8033 0x7404484728053 0x147c239401d80c6) (w 0x9401482eb038e 0x9ec00c801d0246 0x9ec1528003051a 0xc4c0114019851a))) (q (q (w 0xdc41ba836306ca 0xdc001851f09c6 0xa9400a85230032 0x56146827d051a) (w 0xec13280a90449 0x542398089051a 0xa3428f827d0006 0x10c0018016802b)) (q (w 0xc02c84d8802f 0x5400bc017008e 0x2c200ac01508c6 0xa3200cc0bf0562) (w 0x2c200ec0150182 0x6a40e18019036a 0x54146820909ae 0xa3200bc017003a))))) (q (q (q (q (w 0x89407f4019854e 0x6413b851f08e6 0x5c14684630006 0x147c01084728033) (w 0x118c13b8003045a 0x83c13b82a5051a 0x5423184650032 0x153a001c017051a)) (q (w 0xd1c255401589da 0xd340a140178696 0x1600180048033 0x5ea000c0030001) (w 0xc003401d8006 0xe0018012800f 0x4e0dd80d70039 0x1a00ec26b011d))) (q (q (w 0x5140a18131069a 0xd2c0d74007828e 0x7c03f81e50043 0x7840044023802e) (w 0x1428380170013 0xa61a38432804b 0xa9c086811b03c2 0x140f8820909ae)) (q (w 0x7c4002402b804a 0x940f7802a805b 0x4f400381828057 0x1fc00c400782f2) (w 0xaa00cc1ef027a 0xac0048025000e 0x4f403f8110800f 0x26003802503de)))) (q (q (q (w 0x11b4015c3470009 0x1354003c0070012 0x4f42364009804a 0x5140a3802b02b2) (w 0x1c08b82230012 0x4e42814009804a 0x88c0a2814702b2 0x4f40f8402b822e)) (q (w 0x51c00281590056 0x61c08b8223028a 0x9400381170012 0x260078012800f) (w 0x3e01680190009 0x3e00785070009 0x6140a2811b0051 0x3a009c0170306))) (q (q (w 0xab40c7401984fa 0xd1c24e8005002e 0xae00c800f000a 0xaa016c34b07f9) (w 0x5600c800f002a 0xa200cc3470801 0x1442a480f302f2 0x7c108812509ca)) (q (w 0x3200fc00f0046 0xc01c801900fe 0x7bc01a801f000e 0x3a40658000801b) (w 0x4f400c80130072 0xd0400381ef001a 0x82006c035003e 0x1fc000820709e6)))))) (q (q (q (w 0x3401680170072 0xd40038341003e 0x24c0084001800a 0x3c10881ef0332) (w 0x4940c3814909ca 0x460b581e2801b 0xd9c15383990039 0x26004808503e6)) (q (w 0x1400484b30051 0x76c0018001000e 0x7bc00a800f03c2 0xa40024001837e) (w 0xc07b80990013 0x7bc0df81e100ba 0x5e401380648027 0x1400d80290096))) (q (w 0x2c02c809f013a 0x4c082800100ea 0x3400381df039a 0x3c0f0800301ee) (w 0x22000c1bf03de 0x6fc0f080010022 0x2503de 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1305403 : (runProg 5 (evenMask 217) (s1305403,get4 s1305403 0) p1305403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h78 h79 h91 h96 h97 h111 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1305403 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2031,Z3917,(R (R u1 Z18 1) u2 2)⟩,⟨(R u78 Z653 78),Z2363,Z4126,(R u78 Z653 78)⟩,⟨Z1161,(R (R Z2909 u119 119) u128 128),Z1161,Z1161⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3683,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R Z190 u66 66),Z2086,(R Z3996 u107 107),(R Z190 u66 66)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2460,(R Z4154 u115 115),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1226 96),(R u60 Z3085 60),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1754,Z3758,Z1754,Z1754⟩⟩,⟨⟨(R u79 Z340 79),(R Z2193 u59 59),Z4026,(R u79 Z340 79)⟩,⟨(R Z941 u27 27),(R u60 Z2652 60),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1394,(R u63 Z3236 63),Z1394,Z1394⟩,⟨Z1886,Z3830,Z1886,Z1886⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2323 u111 111) u125 125),Z4064,(R u65 Z449 65)⟩,⟨Z1072,Z2768,Z1072,Z1072⟩,⟨(R (R Z1499 u95 95) u125 125),Z3496,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z1979 u55 55),Z3883,(R Z1979 u55 55),(R Z1979 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2045,(R Z3929 u107 107),(R u65 Z29 65)⟩,⟨(R u79 Z659 79),(R u78 Z2370 78),Z4134,(R u79 Z659 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2933 u59 59) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3703,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z2128 34),Z4004,(R u65 Z231 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4162 u121 121),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,(R u60 (R Z3096 u59 59) 60),Z1235,Z1235⟩,⟨(R (R (R Z1796 u97 97) u107 107) u115 115),Z3762,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R (R Z1796 u97 97) u107 107) u115 115)⟩⟩,⟨⟨(R u79 Z346 79),(R u60 Z2233 60),Z4030,(R u79 Z346 79)⟩,⟨(R u18 Z973 18),(R (R Z2697 u115 115) u124 124),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R u63 Z3266 63),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z1900 u97 97),Z3858,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u91 (R u79 Z544 79) 91),(R (R Z2328 u111 111) u125 125),Z4107,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u82 Z1107 82),Z2794,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z3540,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z1988,Z3899,Z1988,Z1988⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2057,Z3935,(R u1 Z99 1)⟩,⟨(R u78 Z707 78),(R u63 Z2390 63),(R Z4138 u121 121),(R u78 Z707 78)⟩,⟨Z1212,Z2965,Z1212,Z1212⟩,⟨(R u98 Z1735 98),Z3719,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2151 98),(R Z4012 u121 121),(R u65 Z238 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u82 Z2583 82) 98),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1325 82),(R Z3199 u61 61),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1836 98),Z3789,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z403 u80 80),Z2267,(R Z4054 u107 107),(R Z403 u80 80)⟩,⟨(R u82 Z1008 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1453,Z3317,Z1453,Z1453⟩,⟨(R u34 Z1922 34),Z3866,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R Z614 u80 80),Z2332,(R Z4115 u107 107),(R Z614 u80 80)⟩,⟨(R u82 Z1115 82),Z2871,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3613,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z3907 u107 107),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2065,Z3981,(R u65 Z115 65)⟩,⟨(R (R u78 Z721 78) u80 80),Z2435,Z4146,(R (R u78 Z721 78) u80 80)⟩,⟨(R u96 Z1222 96),(R u60 Z2977 60),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u98 Z1740 98),Z3735,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z310,(R u98 Z2158 98),Z4022,Z310⟩,⟨(R u82 Z910 82),(R (R Z2615 u55 55) u59 59),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R (R Z3225 u125 125) u128 128),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩,⟨Z1852,Z3826,Z1852,Z1852⟩⟩,⟨⟨(R u1 Z426 1),(R Z2299 u61 61),(R Z4059 u115 115),(R u1 Z426 1)⟩,⟨Z1043,(R (R Z2752 u119 119) u125 125),Z1043,Z1043⟩,⟨Z1481,Z3339,Z1481,Z1481⟩,⟨(R u98 Z1942 98),Z3876,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z2357,(R Z4120 u107 107),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1140,(R Z2884 u55 55),Z1140,Z1140⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3641,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2020,(R Z3912 u115 115),Z2020,Z2020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2039,Z3921,(R u65 Z24 65)⟩,⟨(R u79 Z656 79),(R u78 Z2365 78),Z4128,(R u79 Z656 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3684,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R Z191 u66 66),Z2089,Z3998,(R Z191 u66 66)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2482 u111 111) u128 128),(R (R Z4155 u115 115) u121 121),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1227,(R u60 Z3086 60),Z1227,Z1227⟩,⟨Z1763,Z3759,Z1763,Z1763⟩⟩,⟨⟨(R u79 Z341 79),(R Z2195 u59 59),Z4027,(R u79 Z341 79)⟩,⟨(R u91 Z948 91),(R u60 Z2655 60),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u60 Z1414 60),(R u63 Z3246 63),(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨Z1892,Z3831,Z1892,Z1892⟩⟩,⟨⟨(R u65 Z450 65),(R Z2324 u111 111),(R Z4103 u107 107),(R u65 Z450 65)⟩,⟨Z1074,Z2781,Z1074,Z1074⟩,⟨Z1500,Z3498,Z1500,Z1500⟩,⟨(R Z1982 u55 55),Z3884,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2051,Z3930,(R u65 Z31 65)⟩,⟨(R u79 Z660 79),(R u78 Z2371 78),(R Z4135 u115 115),(R u79 Z660 79)⟩,⟨Z1182,(R (R Z2934 u59 59) u61 61),Z1182,Z1182⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3706,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z2134 34),(R Z4006 u115 115),(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2499,Z4164,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u91 Z1262 91),Z3177,(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨Z1824,Z3763,Z1824,Z1824⟩⟩,⟨⟨Z349,(R u60 Z2240 60),(R Z4031 u121 121),Z349⟩,⟨(R u18 Z981 18),(R (R Z2721 u55 55) u61 61),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u96 Z1432 96),(R u63 (R u60 Z3269 60) 63),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z1901 u97 97),Z3860,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z2329,Z4110,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u82 Z1109 82),Z2802,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1530 96),Z3542,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3900,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2059,Z3936,(R u1 Z100 1)⟩,⟨(R u78 Z717 78),(R u63 Z2394 63),Z4140,(R u78 Z717 78)⟩,⟨(R u96 Z1213 96),(R u60 Z2966 60),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u98 Z1736 98),Z3721,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2152 98),Z4016,(R u65 Z239 65)⟩,⟨(R u82 Z901 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u82 Z1331 82),(R Z3200 u61 61),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1837 98),Z3801,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2273 u107 107) u124 124),Z4055,(R Z405 u80 80)⟩,⟨(R u82 Z1009 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1455,Z3327,Z1455,Z1455⟩,⟨(R u98 Z1932 98),Z3873,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R Z616 u80 80),Z2337,(R Z4117 u107 107),(R Z616 u80 80)⟩,⟨(R u82 Z1119 82),(R Z2880 u55 55),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u96 Z1539 96),Z3632,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2011,Z3908,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2076,Z3982,(R u65 Z125 65)⟩,⟨(R u79 Z761 79),Z2450,(R Z4148 u121 121),(R u79 Z761 79)⟩,⟨(R u96 Z1223 96),(R u60 Z2978 60),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3737,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2160 98),(R Z4023 u107 107),(R u79 Z328 79)⟩,⟨(R u82 Z912 82),(R (R Z2616 u55 55) u59 59),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u123 (R u91 Z1377 91) 123),(R (R Z3226 u125 125) u128 128),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,⟨Z1866,Z3827,Z1866,Z1866⟩⟩,⟨⟨(R u65 Z434 65),(R Z2300 u61 61),Z4060,(R u65 Z434 65)⟩,⟨Z1064,Z2753,Z1064,Z1064⟩,⟨(R (R Z1495 u95 95) u125 125),Z3341,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u98 Z1943 98),Z3880,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z2358,(R (R Z4121 u107 107) u121 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1151 u55 55),Z2901,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u78 Z1545 78),Z3642,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2021,Z3913,Z2021,Z2021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2042,Z3922,(R u65 Z25 65)⟩,⟨(R u79 Z657 79),Z2367,Z4132,(R u79 Z657 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2911 u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3686,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3999,(R u1 Z207 1)⟩,⟨Z795,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4157 u115 115),Z795⟩,⟨(R u96 Z1228 96),(R u60 (R Z3092 u59 59) 60),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1764,Z3760,Z1764,Z1764⟩⟩,⟨⟨(R u79 Z343 79),Z2223,(R Z4028 u115 115),(R u79 Z343 79)⟩,⟨(R u91 Z960 91),(R u60 Z2664 60),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z1893,Z3835,Z1893,Z1893⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z2325 u111 111) u125 125),Z4104,(R Z509 u66 66)⟩,⟨Z1076,Z2788,Z1076,Z1076⟩,⟨(R u96 Z1527 96),Z3503,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z1983 u55 55),Z3885,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2052,Z3931,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z664,(R u63 Z2385 63),Z4136,Z664⟩,⟨Z1192,(R (R Z2935 u59 59) u61 61),Z1192,Z1192⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3716,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2145 98),Z4008,(R u65 Z233 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z4166 u121 121),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1286 u121 121),Z3194,(R Z1286 u121 121),(R Z1286 u121 121)⟩,⟨(R u98 Z1826 98),Z3784,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z382,(R u60 Z2242 60),Z4033,Z382⟩,⟨(R u82 Z997 82),(R (R Z2722 u55 55) u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u96 Z1437 96),(R u63 (R u60 Z3270 60) 63),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u34 Z1910 34),Z3861,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z2330,Z4113,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u82 Z1113 82),Z2804,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1535,Z3543,Z1535,Z1535⟩,⟨(R (R Z2008 u111 111) u119 119),Z3902,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2060,(R Z3937 u121 121),(R u1 Z103 1)⟩,⟨(R (R u78 Z718 78) u80 80),(R u63 Z2396 63),(R Z4142 u115 115),(R (R u78 Z718 78) u80 80)⟩,⟨(R u96 Z1216 96),(R u60 Z2968 60),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u98 Z1737 98),Z3722,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z300,(R u98 Z2154 98),Z4018,Z300⟩,⟨(R u82 Z906 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1332 82),(R Z3201 u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1839 98),Z3803,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u1 Z420 1),Z2276,Z4056,(R u1 Z420 1)⟩,⟨(R u82 Z1011 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1464,Z3328,Z1464,Z1464⟩,⟨(R u98 Z1936 98),Z3874,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z618,Z2343,(R (R Z4118 u107 107) u115 115),Z618⟩,⟨(R u82 Z1120 82),(R Z2881 u55 55),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3637,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2016,Z3909,Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2077,Z3986,(R u65 Z126 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2456,Z4152,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1224,(R (R Z3013 u121 121) u124 124),Z1224,Z1224⟩,⟨Z1746,Z3739,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2161 98),Z4024,(R u79 Z331 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2619 u55 55) u59 59),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z3227 u125 125) u128 128),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩,⟨Z1872,Z3828,Z1872,Z1872⟩⟩,⟨⟨(R u65 Z443 65),(R Z2302 u61 61),Z4061,(R u65 Z443 65)⟩,⟨Z1065,Z2755,Z1065,Z1065⟩,⟨(R (R Z1496 u95 95) u125 125),Z3488,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1948 98),Z3881,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R u78 Z2359 78),(R Z4123 u107 107),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1153 u55 55),(R (R Z2906 u119 119) u128 128),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u78 Z1546 78),Z3654,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2025,Z3914,Z2025,Z2025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2043,Z3924,(R u65 Z26 65)⟩,⟨(R u79 Z658 79),(R u78 Z2368 78),Z4133,(R u79 Z658 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2920,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3697,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z2122 34),Z4000,(R u65 Z221 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4159 u121 121),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1231,(R u60 (R Z3094 u59 59) 60),Z1231,Z1231⟩,⟨Z1768,Z3761,Z1768,Z1768⟩⟩,⟨⟨(R u79 Z344 79),(R u60 Z2229 60),Z4029,(R u79 Z344 79)⟩,⟨(R Z966 u115 115),(R u60 Z2665 60),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u63 (R u60 Z3265 60) 63),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z1898,Z3837,Z1898,Z1898⟩⟩,⟨⟨Z512,(R (R Z2326 u111 111) u125 125),Z4105,Z512⟩,⟨(R u82 Z1103 82),Z2793,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u96 Z1528 96),Z3538,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z1984 u55 55),Z3886,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2054,Z3933,(R u1 Z89 1)⟩,⟨(R u78 Z703 78),(R u63 Z2388 63),Z4137,(R u78 Z703 78)⟩,⟨(R u96 Z1210 96),(R (R Z2938 u59 59) u61 61),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3718,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2148 98),Z4010,(R u65 Z237 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2577 82) 98),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1319 82),(R Z3198 u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),Z3787,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z385,Z2262,Z4053,Z385⟩,⟨(R u82 Z1007 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1447,(R u63 Z3272 63),Z1447,Z1447⟩,⟨(R u34 Z1916 34),Z3862,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R Z612 u80 80),Z2331,(R Z4114 u107 107),(R Z612 u80 80)⟩,⟨(R u82 Z1114 82),Z2805,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u78 Z1536 78),Z3596,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2009 u111 111) u119 119),Z3906,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2064,Z3939,(R u1 Z104 1)⟩,⟨(R (R u78 Z719 78) u80 80),(R u63 Z2399 63),Z4144,(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 Z1217 96),(R u60 Z2969 60),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u98 Z1739 98),Z3733,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z304,(R u98 Z2157 98),Z4020,Z304⟩,⟨(R u82 Z907 82),Z2597,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u91 Z1375 91),(R (R Z3224 u125 125) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u98 Z1840 98),Z3823,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2297 u61 61),Z4058,(R u1 Z421 1)⟩,⟨Z1038,(R (R Z2750 u119 119) u125 125),Z1038,Z1038⟩,⟨(R Z1471 u61 61),Z3335,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u98 Z1937 98),Z3875,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z2356,(R Z4119 u107 107),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1129,(R Z2883 u55 55),Z1129,Z1129⟩,⟨(R u96 Z1541 96),Z3639,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2019,Z3911,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2083,Z3994,(R u65 Z127 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2458,(R Z4153 u115 115),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1225 96),(R (R Z3015 u121 121) u124 124),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1751,Z3756,Z1751,Z1751⟩⟩,⟨⟨(R u79 Z335 79),(R Z2191 u59 59),Z4025,(R u79 Z335 79)⟩,⟨(R Z938 u27 27),Z2647,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u91 Z1388 91) u95 95),(R u63 Z3235 63),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z1880,Z3829,Z1880,Z1880⟩⟩,⟨⟨(R u65 Z446 65),Z2320,(R Z4062 u121 121),(R u65 Z446 65)⟩,⟨Z1070,Z2767,Z1070,Z1070⟩,⟨(R (R Z1497 u95 95) u125 125),Z3495,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z1958,Z3882,Z1958,Z1958⟩⟩,⟨⟨(R u78 Z651 78),Z2361,Z4124,(R u78 Z651 78)⟩,⟨Z1158,(R (R Z2907 u119 119) u128 128),Z1158,Z1158⟩,⟨(R u63 Z1568 63),Z3682,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2028,(R Z3915 u121 121),Z2028,Z2028⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1305403 ok1305403)
