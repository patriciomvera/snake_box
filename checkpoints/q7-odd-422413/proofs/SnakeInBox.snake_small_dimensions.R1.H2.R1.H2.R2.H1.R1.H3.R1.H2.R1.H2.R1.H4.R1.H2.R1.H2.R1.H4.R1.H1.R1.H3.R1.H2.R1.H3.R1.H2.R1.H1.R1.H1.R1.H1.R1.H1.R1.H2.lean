import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 1138823) (lf 56630151028807) (lf 136905641107641) (lf 1138823)) (node (lf 120409073868939) (lf 132505178595473) (lf 3473761) (lf 120409073868939)) (node (lf 129204361732267) (lf 139103053766861) (lf 1425443) (lf 129204361732267)) (node (lf 136901614297269) (lf 130307900334251) (lf 1572931) (lf 136901614297269))) (node (node (lf 891803995215036551) (lf 14564335817) (lf 1153060609204256988) (lf 891803995215036551)) (node (lf 352291) (lf 5704933397) (lf 3457393) (lf 352291)) (node (lf 11879686315) (lf 1859683) (lf 16912769148) (lf 11879686315)) (node (lf 12617998490) (lf 9298240007368016167084) (lf 15436636262) (lf 12617998490))) (node (node (lf 96216999387275) (lf 8634004080183119200394) (lf 3522833) (lf 96216999387275)) (node (lf 1368103) (lf 1777753) (lf 3506557) (lf 1368103)) (node (lf 62125695639569) (lf 1892455) (lf 16644423800) (lf 62125695639569)) (node (lf 139101174472885) (lf 1153054011597390000) (lf 131956025983066) (lf 139101174472885))) (node (node (lf 10403094675) (lf 114912858300559) (lf 3293509) (lf 10403094675)) (node (lf 7046832169) (lf 121510733373595) (lf 12886147096) (lf 7046832169)) (node (lf 7852236853) (lf 66527500754985) (lf 16644489336) (lf 7852236853)) (node (lf 1153027619828400288) (lf 139104933028083) (lf 1153027619828400288) (lf 1153027619828400288)))) (node (node (node (lf 1204363) (lf 127008023060679) (lf 1121530463204868280) (lf 1204363)) (node (lf 1279072875734867980) (lf 63228026200147) (lf 3309923) (lf 1279072875734867980)) (node (lf 102816082649227) (lf 1135028616763703500) (lf 1523747) (lf 102816082649227)) (node (lf 101717107875993) (lf 129207784521898) (lf 14631305306) (lf 101717107875993))) (node (node (lf 1138699) (lf 15638012041) (lf 2105567) (lf 1138699)) (node (lf 1400995) (lf 16443416787) (lf 3359091) (lf 1400995)) (node (lf 15906250925) (lf 106994141370980030466244642) (lf 1425475) (lf 15906250925)) (node (lf 68723570810909) (lf 62129722695729) (lf 16644595832) (lf 68723570810909))) (node (node (lf 113811198713999) (lf 100344827939109294114947084) (lf 3260709) (lf 113811198713999)) (node (lf 100616656707719) (lf 53332287348761) (lf 11678122000) (lf 100616656707719)) (node (lf 132503030849709) (lf 1612345848116068390) (lf 1491011) (lf 132503030849709)) (node (lf 106115557171377) (lf 1666395641519816754) (lf 15435874400) (lf 106115557171377))) (node (node (lf 954862087519248530) (lf 999913480378728590) (lf 3457357) (lf 954862087519248530)) (node (lf 11342766217) (lf 999920078253867162) (lf 10201333784) (lf 11342766217)) (node (lf 16443187381) (lf 132506789404841) (lf 13825949774) (lf 16443187381)) (node (lf 1630403) (lf 139104664576181) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597587) (lf 127008023044231) (lf 1711436585663037500) (lf 1597587)) (node (lf 6936696433977169445004) (lf 133605361361107) (lf 3359083) (lf 6936696433977169445004)) (node (lf 6862972516324592599178) (lf 14967070935) (lf 1597603) (lf 6862972516324592599178)) (node (lf 136902151184565) (lf 68727060930637) (lf 15705047146) (lf 136902151184565))) (node (node (lf 13624270987) (lf 58829040082955) (lf 17249050817) (lf 13624270987)) (node (lf 1417379) (lf 1761367) (lf 3424633) (lf 1417379)) (node (lf 97318524510351) (lf 8929278099347788546210) (lf 14631157850) (lf 97318524510351)) (node (lf 106115557187757) (lf 1657386792527724592) (lf 128656685744206) (lf 106115557187757))) (node (node (lf 927837190414786698) (lf 15906513101) (lf 3326251) (lf 927837190414786698)) (node (lf 127005875364007) (lf 136903762043093) (lf 113259361976336) (lf 127005875364007)) (node (lf 132504104607919) (lf 127558852821158) (lf 14631223386) (lf 132504104607919)) (node (lf 106115288670369) (lf 16376553682) (lf 15705350250) (lf 106115288670369))) (node (node (lf 972878684850651272) (lf 62128917192783) (lf 3359067) (lf 972878684850651272)) (node (lf 15637815465) (lf 1810525) (lf 136349643374616) (lf 15637815465)) (node (lf 1507511) (lf 9150634525732254580904) (lf 1523813) (lf 1507511)) (node (lf 11953940565911115726914) (lf 9150688575524852891828) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 13355786375) (lf 7047028807) (lf 141304224653533) (lf 13355786375)) (node (lf 106113677893777) (lf 120410953375891) (lf 3285391) (lf 106113677893777)) (node (lf 3020251149) (lf 1585320401323098192) (lf 15704809578) (lf 3020251149)) (node (lf 136901614182553) (lf 132507057873069) (lf 16913006716) (lf 136901614182553))) (node (node (lf 42333143965709) (lf 129207314800843) (lf 3350935) (lf 42333143965709)) (node (lf 1482925) (lf 122060287959250) (lf 3375485) (lf 1482925)) (node (lf 96768768688270) (lf 1876195) (lf 15436464230) (lf 96768768688270)) (node (lf 103916399599773) (lf 141303419347121) (lf 15369683030) (lf 103916399599773))) (node (node (lf 114909770817679) (lf 1695823) (lf 3277117) (lf 114909770817679)) (node (lf 8486285992611741450374) (lf 1117012018828214424) (lf 10939990040) (lf 8486285992611741450374)) (node (lf 132504104607913) (lf 1908841) (lf 15436529766) (lf 132504104607913)) (node (lf 869298094524989600) (lf 68727597867123) (lf 16913309820) (lf 869298094524989600))) (node (node (lf 102814874558603) (lf 62128917192777) (lf 3318163) (lf 102814874558603)) (node (lf 1400875) (lf 68725987057749) (lf 12886179868) (lf 1400875)) (node (lf 66524279021593) (lf 1630362445917470762) (lf 16107651184) (lf 66524279021593)) (node (lf 1876173) (lf 1693419988130267192) (lf 1876173) (lf 1876173))))) (node (node (node (node (lf 1204359) (lf 56630687948871) (lf 1153058410180968664) (lf 1204359)) (node (lf 981870491076804746) (lf 132505178546321) (lf 3490145) (lf 981870491076804746)) (node (lf 102815948431499) (lf 139103053766813) (lf 1425571) (lf 102815948431499)) (node (lf 106115288719529) (lf 129758144512202) (lf 1597632) (lf 106115288719529))) (node (node (lf 92919001325703) (lf 15638077641) (lf 1153060609204256956) (lf 92919001325703)) (node (lf 417827) (lf 7852433429) (lf 3482023) (lf 417827)) (node (lf 12684992683) (lf 63229100089443) (lf 1491118) (lf 12684992683)) (node (lf 103366643761306) (lf 8855504637150434525356) (lf 15705071722) (lf 103366643761306))) (node (node (lf 113809185431691) (lf 8634058123378647646346) (lf 3522845) (lf 113809185431691)) (node (lf 100617059377319) (lf 53332287348821) (lf 3539325) (lf 100617059377319)) (node (lf 1369121227708629008) (lf 57731273482311) (lf 16912859260) (lf 1369121227708629008)) (node (lf 106115557073053) (lf 1153054011328954544) (lf 136354072559706) (lf 106115557073053))) (node (node (lf 14161191059) (lf 113813078204559) (lf 3342661) (lf 14161191059)) (node (lf 7046897705) (lf 122610245066907) (lf 13087473688) (lf 7046897705)) (node (lf 7852171285) (lf 66528037642313) (lf 16912924796) (lf 7852171285)) (node (lf 581699) (lf 136905641320661) (lf 581699) (lf 581699)))) (node (node (node (lf 1335435) (lf 127008023109831) (lf 1153058409375531192) (lf 1335435)) (node (lf 121506840682651) (lf 63227623530515) (lf 3342691) (lf 121506840682651)) (node (lf 129205167055019) (lf 995415378645057692) (lf 1523875) (lf 129205167055019)) (node (lf 136901614297257) (lf 1941613) (lf 1572960) (lf 136901614297257))) (node (node (lf 5033271307) (lf 1663051) (lf 2097374) (lf 5033271307)) (node (lf 1859747) (lf 16443449557) (lf 3309941) (lf 1859747)) (node (lf 12684992653) (lf 133606435250403) (lf 1597614) (lf 12684992653)) (node (lf 68723570745373) (lf 62129454063665) (lf 16913031292) (lf 68723570745373))) (node (node (lf 113811198697611) (lf 14832738507) (lf 3309861) (lf 113811198697611)) (node (lf 127005875314855) (lf 66526426882073) (lf 12214992912) (lf 127005875314855)) (node (lf 106114751783081) (lf 1612345298024710182) (lf 1597622) (lf 106114751783081)) (node (lf 106115557171361) (lf 134706483716307) (lf 16107044960) (lf 106115557171361))) (node (node (lf 712729) (lf 999913480378695822) (lf 3359055) (lf 712729)) (node (lf 15637749927) (lf 999920078253801626) (lf 15369175064) (lf 15637749927)) (node (lf 16443220149) (lf 136904835915945) (lf 14362820694) (lf 16443220149)) (node (lf 1663171) (lf 134706483601589) (lf 1663171) (lf 1663171)))) (node (node (node (lf 873787397950750854) (lf 7896134315035445444742) (lf 1711436585662906428) (lf 873787397950750854)) (node (lf 8117414157133615939732) (lf 120410819158163) (lf 3441003) (lf 8117414157133615939732)) (node (lf 8633859947400709554314) (lf 14967070927) (lf 14362632278) (lf 8633859947400709554314)) (node (lf 136901614280857) (lf 68727060930605) (lf 16107700336) (lf 136901614280857))) (node (node (lf 11476885643) (lf 58829979639883) (lf 17249018097) (lf 11476885643)) (node (lf 1482915) (lf 1540279456911474758) (lf 3449251) (lf 1482915)) (node (lf 96218744414351) (lf 827491) (lf 1425504) (lf 96218744414351)) (node (lf 106115557187741) (lf 1657386792259289136) (lf 131955220676686) (lf 106115557187741))) (node (node (lf 927837190414786694) (lf 15906611405) (lf 3211569) (lf 927837190414786694)) (node (lf 127005338427527) (lf 136903762043081) (lf 9664462864) (lf 127005338427527)) (node (lf 132503030849681) (lf 1044962122311188646) (lf 1491040) (lf 132503030849681)) (node (lf 141300197695665) (lf 134156727894226) (lf 16108003440) (lf 141300197695665))) (node (node (lf 972878685320454280) (lf 53331750412305) (lf 3391835) (lf 972878685320454280)) (node (lf 12416524425) (lf 68725987057755) (lf 11678220316) (lf 12416524425)) (node (lf 12349530278) (lf 9150666052578913616040) (lf 1876154) (lf 12349530278)) (node (lf 1679561) (lf 9298276040562678857908) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208351879) (lf 14027399367) (lf 141304224522429) (lf 11208351879)) (node (lf 106113677861009) (lf 133605092909203) (lf 3375473) (lf 106113677861009)) (node (lf 4094042157) (lf 193520556802136) (lf 16107462768) (lf 4094042157)) (node (lf 9150418326558640242840) (lf 139104127639757) (lf 14362894422) (lf 9150418326558640242840))) (node (node (lf 95118293082253) (lf 129206509461643) (lf 3482023) (lf 95118293082253)) (node (lf 1876141) (lf 118761685926086) (lf 3391869) (lf 1876141)) (node (lf 96768768655502) (lf 1908965) (lf 15704899690) (lf 96768768655502)) (node (lf 139100906021037) (lf 132507057660081) (lf 136353804124246) (lf 139100906021037))) (node (node (lf 7674638247921714299016) (lf 1504246261309063238) (lf 3350935) (lf 7674638247921714299016)) (node (lf 8486322021408760414342) (lf 1794139) (lf 11678187544) (lf 8486322021408760414342)) (node (lf 1378130076700524562) (lf 66528037642343) (lf 15704965226) (lf 1378130076700524562)) (node (lf 1153027620096901296) (lf 68727597867093) (lf 136354877866086) (lf 1153027620096901296))) (node (node (lf 120407060603019) (lf 62128917192721) (lf 3375457) (lf 120407060603019)) (node (lf 1342096881098178570) (lf 68725987057741) (lf 119857237147676) (lf 1342096881098178570)) (node (lf 1405154423310975000) (lf 1630362445917274154) (lf 16241868914) (lf 1405154423310975000)) (node (lf 1876181) (lf 1693419988130136120) (lf 1876181) (lf 1876181))))) (node (node (node (node (lf 1335431) (lf 98531217785703672605851654) (lf 1153058410180968632) (lf 1335431)) (node (lf 1286173) (lf 1080978823225868432) (lf 3514795) (lf 1286173)) (node (lf 129205167038635) (lf 139103053717661) (lf 1490979) (lf 129205167038635)) (node (lf 106115288719513) (lf 129758144512170) (lf 13825998926) (lf 106115288719513))) (node (node (lf 92919001391241) (lf 15638143177) (lf 1153060609204125884) (lf 92919001391241)) (node (lf 811043) (lf 14564368595) (lf 3506545) (lf 811043)) (node (lf 15906218155) (lf 106993846205060452603936802) (lf 1523886) (lf 15906218155)) (node (lf 12550750362) (lf 9298226494919463764140) (lf 16107724912) (lf 12550750362))) (node (node (lf 96216999387271) (lf 1679437) (lf 3178789) (lf 96216999387271)) (node (lf 96218610196615) (lf 53332287348809) (lf 3383707) (lf 96218610196615)) (node (lf 106114751783085) (lf 1612345848116297798) (lf 1523894) (lf 106114751783085)) (node (lf 139101174472877) (lf 1990771) (lf 138553095848026) (lf 139101174472877))) (node (node (lf 14161240211) (lf 999913480378728646) (lf 3162439) (lf 14161240211)) (node (lf 11879653543) (lf 999920078253867210) (lf 117657945423896) (lf 11879653543)) (node (lf 12685090997) (lf 66528037642281) (lf 1573050) (lf 12685090997)) (node (lf 614467) (lf 136905641320629) (lf 614467) (lf 614467)))) (node (node (node (lf 1597579) (lf 118211393151111) (lf 2072701) (lf 1597579)) (node (lf 121508719730843) (lf 63228026216531) (lf 3359079) (lf 121508719730843)) (node (lf 129204361715851) (lf 1135028616763703452) (lf 1572899) (lf 129204361715851)) (node (lf 136901614297241) (lf 68727060930667) (lf 1876160) (lf 136901614297241))) (node (node (lf 10403045515) (lf 58829174317131) (lf 17249050873) (lf 10403045515)) (node (lf 10773348927599370633250) (lf 14564368533) (lf 3375481) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 8634112179769926238370) (lf 13825851470) (lf 15906349229)) (node (lf 1423171020843745308) (lf 1657386792527921232) (lf 119860592590926) (lf 1423171020843745308))) (node (node (lf 113811198697607) (lf 15906480331) (lf 3326245) (lf 113811198697607)) (node (lf 127004935774343) (lf 66526963769429) (lf 12483428368) (lf 127004935774343)) (node (lf 132503030849705) (lf 127008828350631) (lf 13825917006) (lf 132503030849705)) (node (lf 141300197728441) (lf 134156727894226) (lf 16643981408) (lf 141300197728441))) (node (node (lf 1253401) (lf 999912930287337614) (lf 3490127) (lf 1253401)) (node (lf 12416589993) (lf 990912328639266970) (lf 126454038577176) (lf 12416589993)) (node (lf 12349530278) (lf 136905372803241) (lf 14631256154) (lf 12349530278)) (node (lf 1728707) (lf 139104933028021) (lf 1728707) (lf 1728707)))) (node (node (node (lf 581639) (lf 8486430125394151096454) (lf 1711436585126035516) (lf 581639)) (node (lf 8117414155484147122316) (lf 133604958691475) (lf 3457387) (lf 8117414155484147122316)) (node (lf 1417261) (lf 14967038159) (lf 14631067738) (lf 1417261)) (node (lf 106115288604825) (lf 139104396091627) (lf 16241918066) (lf 106115288604825))) (node (node (lf 13624369291) (lf 99740291179273090748661770) (lf 17249018049) (lf 13624369291)) (node (lf 1417385) (lf 122610110882003) (lf 3187075) (lf 1417385)) (node (lf 792729753094504590) (lf 860261) (lf 1425509) (lf 792729753094504590)) (node (lf 139101174472891) (lf 141303419347177) (lf 138552290541646) (lf 139101174472891))) (node (node (lf 1187857) (lf 14832738445) (lf 3162419) (lf 1187857)) (node (lf 127005875298439) (lf 136903762043033) (lf 15369109520) (lf 127005875298439)) (node (lf 106114751766673) (lf 127558852591782) (lf 1491045) (lf 106114751766673)) (node (lf 141300197695649) (lf 16309305554) (lf 16242221170) (lf 141300197695649))) (node (node (lf 102814874558611) (lf 62127843434513) (lf 3473755) (lf 102814874558611)) (node (lf 15637881001) (lf 53332555816989) (lf 12215091228) (lf 15637881001)) (node (lf 1499302) (lf 1925227) (lf 15436562534) (lf 1499302)) (node (lf 1745097) (lf 66528306077785) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355835527) (lf 15638012103) (lf 139104664527069) (lf 13355835527)) (node (lf 88521156264080) (lf 133605361344659) (lf 3408241) (lf 88521156264080)) (node (lf 4094009357) (lf 193520556802128) (lf 16241680498) (lf 4094009357)) (node (lf 9150449853405299277976) (lf 130307900154029) (lf 14631329882) (lf 9150449853405299277976))) (node (node (lf 918828891648401546) (lf 129207314768011) (lf 3383707) (lf 918828891648401546)) (node (lf 1876149) (lf 122060287959238) (lf 3416479) (lf 1876149)) (node (lf 96218677297294) (lf 1941733) (lf 16107552880) (lf 96218677297294)) (node (lf 139100906021021) (lf 1153054011597586608) (lf 14630518874) (lf 139100906021021))) (node (node (lf 7674638256168252850312) (lf 183623811194954) (lf 3547567) (lf 7674638256168252850312)) (node (lf 1384489) (lf 190221686366290) (lf 12215058456) (lf 1384489)) (node (lf 1482805) (lf 62129454243913) (lf 16107618416) (lf 1482805)) (node (lf 1153027620096901280) (lf 68727597867061) (lf 136355548954736) (lf 1153027620096901280))) (node (node (lf 120409073885339) (lf 132505178595533) (lf 3408225) (lf 120409073885339)) (node (lf 102816082665643) (lf 68725987057693) (lf 15369207836) (lf 102816082665643)) (node (lf 106115288719541) (lf 1630361895557480490) (lf 16644522104) (lf 106115288719541)) (node (lf 1026937276964864194) (lf 1693419987324829752) (lf 1026937276964864194) (lf 1026937276964864194))))) (node (node (node (node (lf 1597575) (lf 113812943986823) (lf 1153058410180837560) (lf 1597575)) (node (lf 1279072875734867988) (lf 1728595) (lf 3162467) (lf 1279072875734867988)) (node (lf 129204227498123) (lf 139103053652125) (lf 1491107) (lf 129204227498123)) (node (lf 136902151184567) (lf 129758144315562) (lf 14362869846) (lf 136902151184567))) (node (node (lf 900812294652502150) (lf 14564270217) (lf 1153060608667254972) (lf 900812294652502150)) (node (lf 1368227) (lf 14832804051) (lf 3539313) (lf 1368227)) (node (lf 12685025453) (lf 106994141352965631956762658) (lf 1573038) (lf 12685025453)) (node (lf 1548349) (lf 9298240007367613317292) (lf 16241942642) (lf 1548349))) (node (node (lf 113809185431687) (lf 5167996941) (lf 3195173) (lf 113809185431687)) (node (lf 127005338443943) (lf 66526963769431) (lf 10939924496) (lf 127005338443943)) (node (lf 97318524526737) (lf 1612345848116297766) (lf 1573046) (lf 97318524526737)) (node (lf 139101174472861) (lf 1666395641519816786) (lf 1876064) (lf 139101174472861))) (node (node (lf 1220629) (lf 936862535504150670) (lf 3162443) (lf 1220629)) (node (lf 12416524455) (lf 8191345281055680184474) (lf 119856968712216) (lf 12416524455)) (node (lf 12416622741) (lf 136905372803303) (lf 1597626) (lf 12416622741)) (node (lf 811075) (lf 139104664576213) (lf 811075) (lf 811075)))) (node (node (node (lf 1335443) (lf 127007486173319) (lf 1711436585663037532) (lf 1335443)) (node (lf 121508719763613) (lf 133605092925651) (lf 3457383) (lf 121508719763613)) (node (lf 129205167022219) (lf 1135028616763637916) (lf 1573027) (lf 129205167022219)) (node (lf 106115288703129) (lf 68726792478765) (lf 15436611686) (lf 106115288703129))) (node (node (lf 11476787339) (lf 58829979623499) (lf 17249050865) (lf 11476787339)) (node (lf 1384611) (lf 16443482325) (lf 3408249) (lf 1384611)) (node (lf 97318524510375) (lf 8929260084949279064226) (lf 14362722390) (lf 97318524510375)) (node (lf 106115557187765) (lf 1657386792527921200) (lf 13825212494) (lf 106115557187765))) (node (node (lf 927820697673220230) (lf 14832771277) (lf 3162411) (lf 927820697673220230)) (node (lf 100617059360903) (lf 66526963769369) (lf 13087408144) (lf 100617059360903)) (node (lf 106114751783057) (lf 127558852821190) (lf 14362787926) (lf 106114751783057)) (node (lf 106115557105825) (lf 16376553698) (lf 15436914790) (lf 106115557105825))) (node (node (lf 828750302635262088) (lf 1712209) (lf 3359063) (lf 828750302635262088)) (node (lf 11879653513) (lf 999919527894007962) (lf 131951596797976) (lf 11879653513)) (node (lf 12349530278) (lf 8855486620552901755048) (lf 1523808) (lf 12349530278)) (node (lf 1859779) (lf 9298276040563618513076) (lf 1859779) (lf 1859779)))) (node (node (node (lf 11208302727) (lf 8486466154191170060422) (lf 141304224719069) (lf 11208302727)) (node (lf 106113677893785) (lf 133605361377491) (lf 3506539) (lf 106113677893785)) (node (lf 4094009387) (lf 122610177982670) (lf 15436374118) (lf 4094009387)) (node (lf 136902151184553) (lf 132507057873101) (lf 16644571256) (lf 136902151184553))) (node (node (lf 13624500363) (lf 129206375243915) (lf 17248952513) (lf 13624500363)) (node (lf 1482921) (lf 122609976631495) (lf 3219847) (lf 1482921)) (node (lf 96768768688294) (lf 958565) (lf 1876142) (lf 96768768688294)) (node (lf 139100906021045) (lf 132507057856721) (lf 14362083414) (lf 139100906021045))) (node (node (lf 1225023082331250700) (lf 15906480269) (lf 3211577) (lf 1225023082331250700)) (node (lf 6715398561535624495238) (lf 136903762026649) (lf 131951059927056) (lf 6715398561535624495238)) (node (lf 132504104607917) (lf 127008761233574) (lf 1876150) (lf 132504104607917)) (node (lf 141300197630113) (lf 2007157) (lf 16644874360) (lf 141300197630113))) (node (node (lf 120407060603027) (lf 62128917192781) (lf 3539291) (lf 120407060603027)) (node (lf 15637749897) (lf 68725718605853) (lf 12483526684) (lf 15637749897)) (node (lf 1515577) (lf 1630362445917470794) (lf 15704997994) (lf 1515577)) (node (lf 1745101) (lf 1693419988130267224) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13356032135) (lf 13490512009) (lf 139104664395965) (lf 13356032135)) (node (lf 105563922071704) (lf 8043744303020015894674) (lf 3441009) (lf 105563922071704)) (node (lf 7315234829) (lf 193520556769360) (lf 16644333688) (lf 7315234829)) (node (lf 12617998506) (lf 139104396091565) (lf 1876163) (lf 12617998506))) (node (node (lf 918828892453707914) (lf 8043708269824413548682) (lf 3457297) (lf 918828892453707914)) (node (lf 1026919682631073954) (lf 122060220809414) (lf 3473789) (lf 1026919682631073954)) (node (lf 1450033) (lf 2007269) (lf 16241770610) (lf 1450033)) (node (lf 106115557138589) (lf 1085497268139327664) (lf 128657491050586) (lf 106115557138589))) (node (node (lf 7674638256168252833928) (lf 183623811194950) (lf 3178821) (lf 7674638256168252833928)) (node (lf 3825606697) (lf 190221686366282) (lf 12483493912) (lf 3825606697)) (node (lf 3825639475) (lf 66527500755017) (lf 16241836146) (lf 3825639475)) (node (lf 1153027620096835744) (lf 112434528969722038816768052) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 120409073868947) (lf 132505178595529) (lf 3440993) (lf 120409073868947)) (node (lf 96218878664843) (lf 139103053766869) (lf 138548935098396) (lf 96218878664843)) (node (lf 101717107974297) (lf 130307900334283) (lf 16912957564) (lf 101717107974297)) (node (lf 1630279) (lf 136905641238713) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177e136821b04d1 0x13b22f0c4c50919 0x178e1ad84ed859e 0x17742e582cf09dd) (w 0x176c27685c889df 0x172625984b089db 0x127e25884b3093d 0x11fa2edc32b069d)) (q (w 0xc7c2f2c4b10966 0xfda2f4c3fb0bcf 0x178425645eb86b6 0x118423c844a8bdb) (w 0x123a2f7c1f1015a 0x39c0b8448f8876 0x42c0cf45f182ea 0x17d607583728be7))) (q (q (w 0x5ca2fbc4c50935 0xcac1ea45f9819e 0x17f613d831e8bf7 0x161a2ffc29b07a9) (w 0x10a416082c70572 0x180e06983548c03 0xfca22ac4b508a9 0x17dc246460582d2)) (q (w 0x4e40188386891b 0x48c09284228c0f 0x182e06883508c13 0x11f2306c18f017d) (w 0xc74307c4bb097a 0x166c28980128c23 0x184e24284828b37 0x4a236c48508d9)))) (q (q (q (w 0x11c203dc07700f6 0x185e23d8615898a 0x159c285807b0ad9 0x167428a801280f7) (w 0x1f403a80790a2b 0x185425c407b80f6 0x14842d580128b3b 0x160c28780128b57)) (q (w 0x159c28580128a1f 0x159e10582648a17 0x4da306c1950c19 0xcfc210461981a2) (w 0x1314237461b867a 0x152c28380128c3b 0x3fe07f81388c3f 0x5d2310c14503bd))) (q (q (w 0xc040fe462381a2 0x153c16385608603 0x187423d46258aa6 0x18a625e84ba8c4f) (w 0x2fa315c0eb017d 0x141c29181af0296 0x141e09385450aae 0x6d42ec85210c19)) (q (w 0x144c05f462d8362 0x117c0f845138b72 0x16e6054819e88bf 0x18be19e833f0845) (w 0x2fa2dcc5b90c1a 0x16e4290c5d90a42 0x11322dcc18f032a 0x67a21cc0ad0872))))) (q (q (q (q (w 0xf94315444d81fa 0x29c203840b067e 0x684019819e8c1b 0x18c605381748c57) (w 0x18ce0f481ed057d 0x76a31ac10b070d 0x10c4215463782a2 0x18ee1f083ce8c73)) (q (w 0x11ec235c4c508d5 0x11ca31fc25f0c7b 0x55c0ef4473897a 0x190e068816e8c83) (w 0x1916281852b0025 0x18cc318c6310025 0xce419f83cc8c67 0x12c08481388c8f))) (q (q (w 0x36605380d88c93 0xf041de822306e1 0x30c0a5813a8c97 0x193e0d7819e8c9b) (w 0x194619d833f0809 0x150221dc43b0941 0xe1a329c52f058e 0x124232ac123025a)) (q (w 0x2e40cd4657898a 0x17dc2484659816a 0x12a626284a88bef 0x17de1d885f706f5) (w 0x6821d2c33d0749 0x18a4257465b82ca 0xab615680688cbb 0x10f621e849106f1)))) (q (q (q (w 0x7f2248c6290939 0xce4197449d84fe 0xd41c4432f8156 0xe541c2465f8066) (w 0xbfe17f83008cc3 0x4e2180c4a30929 0x76a24ac123024e 0x9fc13546638306)) (q (w 0xeee1dd83a284ff 0x1092233c4b508cd 0xe3420a4665836a 0x19a630e849a8ccf) (w 0x9a2335c38d0761 0xafc2c3466d805a 0x19c605a819c8cdf 0xdba339c2a703f9))) (q (q (w 0x19d6201840701ea 0x5d40b880e701b1 0x138c26c80128cef 0x107c0b583f289b3) (w 0x2be0578012883f 0x77c0ee80ed0335 0xcb619c832c89c7 0xc3618681f7061d)) (q (w 0x2fa187c4850949 0x5d40b2810501ce 0x19e60d081a502e2 0x101a33dc2af0799) (w 0x150a33ec40301ea 0x53c09c467f884a 0x59409680be8d03 0x1a0e203867d0842)))))) (q (q (q (q (q (w 0x1a1621b81590779 0x9a343c38d06ed 0x3cc00cc019043e 0x87e313831e81e7) (w 0xb7a313c09703b9 0x5ac0cf46898466 0xb3c2f383fc82d7 0xafa345c35b0bcf)) (q (w 0xb7a346c3150416 0xd4336468f85e6 0x1a4630b831a8cdb 0xc3c241469385ba) (w 0x7d414f83d48d2b 0x149234bc32b0426 0x35c29b85030cf2 0x140c1a7835701d6))) (q (q (w 0x11c434740d78656 0xbcc20784b9098a 0x7f41eb83e70a86 0xadc10483cd0a66) (w 0xe2c29880d70d2e 0x8ec11e8237006a 0x14dc1c483850456 0x35e004832b0a56)) (q (w 0x2fa104c3950a85 0x82429e42378732 0xd6c18783ac8413 0xa0418f853d0906) (w 0x14e4021826704de 0xf8c1e840438a66 0x8f613883ac8477 0xc3e292810f0349)))) (q (q (q (w 0xe9c065836906a1 0x41c1f583e7017e 0x140c19580d7079a 0xf4206bc1f70a6e) (w 0xc5410a82bb0556 0x41e29180d70a56 0xf4206cc0e501b1 0xbcc207869787ae)) (q (w 0xe5424285430982 0x10c18f82850906 0xc4c29881f70716 0x1504329826f0a66) (w 0xb413385330476 0xc5c04085248087 0x41c10b830f0086 0x10e29180d70a56))) (q (q (w 0xbdc0d3809509e5 0xf5204ac40f0822 0x10e02180d786fe 0x12ec25e847d0635) (w 0x8ee179840f020f 0xa1618a82150575 0x9bc0b780d90785 0xc640bb853d06b2)) (q (w 0x11f41fd85eb07ee 0x103c25d84bd095e 0x36629c842905e6 0x14c4176807f0a49) (w 0x14cc2a0865301b2 0xf9c1578543050a 0xf441eb82ab07c6 0xe2c1ea832b0a46))))) (q (q (q (q (w 0x140c29580430026 0x6f4279404381ae 0x19fc17982f50a86 0x8ec2a140d985e6) (w 0x362142c3d707ce 0x6cc31340d985e2 0xfac32a80be861f 0xe041e880c9033e)) (q (w 0x7c218bc3d502ea 0x9c410443eb88c6 0x82618d831f05e6 0x140c29183170a49) (w 0x10e06b80430a6e 0xc5e1d380b506dd 0xaae1e882ab0571 0x8de33e82370ce9))) (q (q (w 0xd12231c4370855 0x9c41a2c3ad091a 0xabc1e8448386b6 0x14ca246c2e5090b) (w 0x127c1d644af8ca6 0x14cc1c58284893f 0x19f60c68408850b 0xa16298828507a1)) (q (w 0x19fe134801d04c9 0x102420383b5062d 0xf8c26d8523031a 0x7dc29b86530592) (w 0x10c155852f081a 0xa1614285330582 0xa142a183e707a1 0xa14021848c850b)))) (q (q (q (w 0x85a021c5fb01ae 0xc6a06bc2650cfe 0x35c15c82178582 0x9c418e42658a56) (w 0x11f4132852d050b 0xf5c20784bb097a 0x944126838b07a2 0x150c17983970a7a)) (q (w 0x14ac02181fd0736 0x85c30642658a6e 0x2fc1f9818302de 0x149429385230c9e) (w 0x11f421485370a06 0xe0420784bb097a 0x9941e883d507ae 0x150c1ce838b05e6))) (q (q (w 0x14ac02181fd0736 0x62c0b842178a6e 0x14ca132c3e5017e 0xd641a24217842e) (w 0xf4413285228557 0xf5419084830a82 0x14bc299852d0406 0x14c417283110626)) (q (w 0x9341c58503042e 0x14e429e839d04a6 0x14ac02181fd072e 0xc72021c5fb0a6e) (w 0x19b433c421784f6 0x35c14d85250026 0x14ac29b85030cfe 0xb9630b831c84cb))))))) (q (q (q (q (q (q (w 0x14b4138831785ba 0xbcc2918265076b 0xa1c1cd82510a86 0xf8e29e82658086) (w 0xaa433a84350a4d 0x14dc1f181fd054a 0x14ca1f1c0430a56 0xaca132c53d04ca)) (q (w 0x9c410183ad0cd2 0x128c240831e8813 0x9bc241c3ad0942 0x194c204852d01ae) (w 0x9940fe828f0a5e 0x14f41f1854106b6 0xa1c1c5852b0a6e 0x99629985390086))) (q (q (w 0x101c11b81910a4d 0x14dc2818433046f 0xbcc137831687c7 0x131423d8208862f) (w 0x14b410182b308de 0xf8c329831701ae 0xa3c15282a90a5e 0xe541cb854303fa)) (q (w 0xa1c295853704ca 0x82629985390086 0x7f4132c2a9079d 0x14dc104837f049a) (w 0xaca104c0430a56 0xaaa10fc271043e 0x664244840b0652 0xf9423080bf08f2)))) (q (q (q (w 0xb0c33a84db03e2 0x1c2155c2c50592 0x444011807d00d2 0x2fc01981990026) (w 0x140c1e583e50712 0xb0412982eb053a 0x80c10f82c909b6 0x9341ce80d70a5a)) (q (w 0x7f412883970a7a 0x14e429b852b0522 0x14c414b852f050e 0x1a629980430412) (w 0xb04034867d0a45 0xd141ac82c909b6 0x118423c84890652 0x87c16282c303e2))) (q (q (w 0xf141ba8529050e 0x9c410185350a02 0x94412280d70a5a 0xe5c29e8533049a) (w 0x14dc295829103fa 0x82429882970a5e 0x1a61c585390086 0xd6c20480d70a59)) (q (w 0x14f403485410ca6 0x7f4126839704a2 0x14c414b82910a5e 0x14ac29b85330412) (w 0x14e402182870716 0x128c240831c80d3 0x15041ad83ad0942 0x184420783d70cea))))) (q (q (q (q (w 0x9c41cd854305e6 0xad4296853103fa 0x14dc18a8311051e 0x14e4021838b0a56) (w 0x35e29e80690852 0x140c29286790a45 0xc4c14f80650a6e 0x35c03480430a56)) (q (w 0xaac329411183ee 0x9c4101821f0582 0x9141ce81110a5a 0x14d428185010a52) (w 0xe2c1ba83c50a6e 0x10a429c8043050e 0x35c297853d00d2 0x66617986928223))) (q (q (w 0x82629381b50a49 0x194c0cc8543084a 0xaa415385310cea 0x4440fe8291054a) (w 0xa1c295853701ae 0x14cc03484290086 0x10a4281823681af 0x7f415482a500d2)) (q (w 0x14dc29580d7072e 0x194c34940698086 0xa1c17980690223 0xe542a182910a62) (w 0x35c1cb81fd051e 0x1a602185370a56 0x14ca06bc18302dd 0x39c205406980d2)))) (q (q (q (w 0xed20ccc36b06a2 0xe7405f42378ace 0x91615483e503fa 0xaae1958199080e) (w 0x109215ac3e5079d 0x7f415282a70d06 0xf3a161c39b07c2 0x10b416142c5848a)) (q (w 0x131423882dc8587 0xe2c1eb840f0972 0xb0c2a182f3050e 0x140c29b852b0086) (w 0x14cc034832b079e 0xd4406680128587 0xe24175836b0066 0xf3c1268253048a))) (q (q (w 0x14c4148829d03fa 0x14ac29b85030586 0x336034832b0086 0xb1211dc3d70475) (w 0x87c0ff834f06d6 0x10c034832b050e 0x91628185370a56 0xaac26d8193017d)) (q (w 0x91416082c90332 0x7f4299852d073a 0xa5c14883130a5e 0x33421482c30a62) (w 0x10c29585370a06 0x33629e80690656 0xcac1e7823b0a85 0x64c11b86528327)))))) (q (q (q (q (q (w 0xe6c128854305e6 0x14ac29b81fd049a 0x1a402182870716 0x84a0c9c0cd0a7a) (w 0xd641a78351003e 0x10c13281928333 0xd5a0c9c0690656 0x25211bc34f0bea)) (q (w 0x18c2a183cf07ae 0xe6c129825700ca 0x14ac29b81fd053e 0x1a419580430716) (w 0x131425c826505b6 0x14bc32982b308de 0x10c1438193056e 0xcac066823703fe))) (q (q (w 0x662031c53700d2 0xf5c00983f70cfe 0xa5c17583cf0066 0xe241288253053a) (w 0xcac14881fd049a 0xc4c10f852c812b 0x11bc26284ad012a 0xa5c29786530566)) (q (w 0x14ac28180630a62 0x150429e8043050e 0xcac066823703fe 0x18e299853700d2) (w 0x2561b384330805 0x25429982f30221 0xa3c15282a90a62 0xe5c2a181fd0522)))) (q (q (q (w 0x14ac29b8063072a 0x10e0348043050e 0x5c2031c18702e5 0x3ac1b74069830e) (w 0x33623081f0812b 0x5c2088c1ff057d 0x149c2918193830a 0x7c62f283f68333)) (q (w 0x87e167819309b5 0xc7211bc42f0855 0x8ee139825d0c7a 0x8fa122c63f063d) (w 0x9961c28383006e 0xc6a148c0c102dd 0x12c425982f308fe 0xa960c18170852f))) (q (q (w 0xaae29181870a4d 0xcba161c187080d 0x2ac19642c583de 0xa7e0f6829e85b7) (w 0xcc2175c33f07e1 0x7a410943178156 0x44e05481128427 0x36a11fc1eb047d)) (q (w 0x7a410a40db814e 0xca619f83ee842b 0xfca196c33f0c09 0x7ac121432f867e) (w 0xcc619e83a28487 0xdca120c1eb0481 0xcf41d343458676 0xdbe19e83a086d7))))) (q (q (q (q (w 0x107a1b8c33b06e1 0x79411a4373855e 0xdfe19b83de846b 0x3ea051c0a302b5) (w 0x78c10240a18142 0x56e052832681f7 0xeea052c0a50649 0x18b42dc4205867a)) (q (w 0xc9e22280ac864b 0x2b21cbc4470159 0x112c05643a18892 0x9262348248815b) (w 0x9221d1c4a3087d 0x117422042498946 0xed622e8442874f 0x11921ddc4b5090d))) (q (q (w 0x12d422743cb896a 0xe5e25b839687bf 0x3321d0c4990741 0x116c22840cd88f2) (w 0x29e053801287c7 0x4a059c0b30025 0x2a400940ab8156 0x2c605880128153)) (q (w 0x4a1f2c5170025 0x146c00943ef8a3a 0xfce28f801287e3 0x4a201c5190025) (w 0x1405f4013898e 0x2e00580be800b 0x2fa007c00f017d 0x79c0ad40bf8a22)))) (q (q (q (w 0x2960f380a482b7 0x2920adc33302b5 0x7bc16d40a58666 0xc5e19c831683cf) (w 0x2aa199c33f06e5 0x167c05f40ab83de 0x8161288204817f 0xfba1b9c5a107c9)) (q (w 0x16941f843e58b4e 0xfc62d483f287df 0x4a1f9c5a30805 0x61c2914013899e) (w 0x102612983c08807 0xd7e1af83610bdd 0x20a20fc0330225 0x11060d0843f8066))) (q (q (w 0xf52221c2a70cf5 0xb7a154c3cf0552 0x70c0ef44458b3a 0x112617b8688888f) (w 0x1912225c4910821 0x113e005800f000a 0x672228c28707a1 0x116e0ba81710196)) (q (w 0xafa22ec1b5084d 0x65c22744618536 0xdaa232c5370322 0x5dc0ed4469824a) (w 0x6c053446f827e 0xe4c1c885ee88e3 0xe3e1c785ee88f3 0x121e0ab81b103bd)))))))) (q (q (q (q (q (q (q (w 0xb72244c38d0759 0x6cc292448d85ee 0x126629b844e8923 0x7f2250c27104b9) (w 0xfe2251c305060e 0x37e1b283b301be 0xf22258c38d081d 0x88c1de44b3814a)) (q (w 0x1a4416f44b58782 0x12ee1958382896f 0xa3e1f3828f0799 0x104a1e6c3e9079d) (w 0xf642584107820e 0x4940f9836a8963 0xcac25d83890086 0xd5c10e83508087))) (q (q (w 0x13160da81a2897b 0x5c2263c0d502e9 0x92c13244cf865a 0x68a132c32b0976) (w 0x140e08784bb80f2 0x14460d881050345 0xe0c1c4825308d1 0x119e233845e88d3)) (q (w 0x145e0c3843503b5 0x7f228cc60f0829 0xba2168c2d305a2 0xfc02d407780ee) (w 0xba61ac834e85a7 0x1222172c2e505bd 0xe7c211448984e2 0x14760d881da8a37)))) (q (q (q (w 0xec228fc39708a5 0x14de18e852b8d2a 0x56159801501f5 0xc6a07dc3d90825) (w 0x7d418542b38bca 0x334255837e8acf 0xa7403f82ee86ff 0x9f613e849c8957)) (q (w 0x1a1224ec1590931 0xc14212459d86d2 0x167e1258672860b 0xb9a2d0c2b307f9) (w 0xb9e18982bf04c6 0xaf203bc29d00ed 0x1a32105c20b062a 0x7c418f45a380ca))) (q (q (w 0x117c1e5801483e3 0xf2e0fb8330802b 0x17f42d2c6950765 0xfb420345a784f6) (w 0x16e623684968b53 0xc6a24ec1570939 0x17f22f2c2fd0a32 0x41a295c27b0a56)) (q (w 0x5c4291410785fa 0x13ca2fac4030bdf 0x28a2fdc2fd0922 0x2941e383c90516) (w 0x10e4193848b08aa 0x55426440a388f2 0x148c0be85fd0932 0x8c405040a581da))))) (q (q (q (q (w 0x114400a423186f2 0x9dc29683150a5e 0xf6c23c83b104e2 0xd941b183d707ba) (w 0x17241fe83fb06b6 0x120423f861d0876 0x1404294853508f6 0x10541d483fc802b)) (q (w 0x6b417d84148517 0x10e423c845907d6 0xf741ed81150742 0xfec24c836506c6) (w 0x17240be818307fa 0x11f423f85230c52 0x21404c84c90bfa 0x5dc28085290a6a))) (q (q (w 0xe8422c81ac878f 0xe8603e81a0835b 0xf261ee83db08f1 0x6a41b283630145) (w 0x103c1fb85eb0356 0x12a41ec84130962 0x172423e862908f6 0x57c25940a388fe)) (q (w 0xe3422f84790776 0x104417c82fb06c6 0x104c1fd83f70bd6 0x18a423d84a907b2) (w 0x57e23f85c908fa 0x5e61b2817907f9 0x8ac02182310a75 0xe60a180390492)))) (q (q (q (w 0x10e13c83630765 0xfec26483c90a55 0x17240aa81790086 0x11fc24c84db0876) (w 0xc6c0be81850902 0x140429485350a46 0x10e076813f02ee 0xf6429f80150855)) (q (w 0x5623f85c907f6 0x77c20180430a81 0x14940d884648087 0x18a42e4828a8463) (w 0x92623e847f002a 0x69c11885410636 0x292021c1770086 0x4fc1558541002a))) (q (q (w 0x14f402185fb03be 0x614291404382ee 0x150416784db014b 0xe2021c0430806) (w 0xfac22983df02b6 0xe5c19385390916 0xd8c1d583db0872 0x14fc07083a906b6)) (q (w 0x28c0d483fd07f6 0x13cc32b85c90236 0x11ec240847f002a 0x14d418d8249078e) (w 0x150c29e85010a52 0x10c201854102ee 0x562a185330bde 0xf1c01cc4030a81)))))) (q (q (q (q (q (w 0x14f400a82fd09e6 0x150c29985ef0086 0x541678038802b 0x14cc2f780a509b6) (w 0x4ec06982da802b 0xee409c40398216 0xe1c2ad4043870e 0x154a118c38b071a)) (q (w 0xb3c2b0424985ea 0xd8c1b2847884f3 0xaae164854e8517 0x1a0216dc2330aa1) (w 0x2c30f43a98216 0x1a4a1d5c557001e 0x141d543bb85ea 0xba619082e8878f))) (q (q (w 0xe241c2824d047d 0xf1e2ab83c68793 0x7720aac155088d 0x17b41a44403837e) (w 0x3ac06d443987fa 0xfd61fa840e888f 0xf1a229c0c7026d 0xea222ac1b1035e)) (q (w 0x37c0af43a98092 0x157c1ec819f034e 0x155428285490656 0x184c252847f0b92) (w 0x57e12e854c81bf 0x8ac34785510472 0x13d222cc61508d6 0xbcc17e855100fa)))) (q (q (q (w 0x116622c847b063a 0x9aa0afc04d02bd 0x192a023c20d008e 0x4f2106c0b50292) (w 0xeba22fc0a9014e 0x101c1ac83d70896 0xf7c19343af8816 0x89410e82bc864f)) (q (w 0x6c00e8356843b 0x104632e841087bf 0xde2103c20704fd 0x9341c4427f8646) (w 0x9c4268444b870a 0x11e6138848288cb 0x1172172c2f505c9 0x141f2445d8862))) (q (q (w 0x12241c5d50016 0x142a252c14b028a 0x12a62b9800b000a 0x1405480a7026d) (w 0x1a4a258c0bf0016 0xb423844b3858e 0x1132264c139026e 0x6141e385398362)) (q (w 0x2960528195031e 0x1512254c00f0951 0xb92052c185014a 0x109c2b145eb8466) (w 0x12c22f6c2f105ee 0xabc17544b1801e 0x199a2fdc4270846 0xfe2302c233088a))))) (q (q (q (q (w 0x3c28744118822 0x3f408480050c1b 0x6240cf86118b1a 0x1594293854702fe) (w 0x2c3064617814a 0x1322306c58d000a 0x6ec0cf461d8292 0x149c2b286110c5b)) (q (w 0x151c0bf81890c1a 0x7fc337463d814a 0x1784246834b051a 0xd6c208463f8c2a) (w 0x180418d4411871a 0x18fc2c582f708f6 0x1fc03284290b12 0x10442c9861d041a))) (q (q (w 0x160c2c683d90646 0xcb2208c58f0b2e 0x1654300c3cf0552 0x5dc1ba81e70822) (w 0x104a208c1a50b32 0xf4417b83d7088a 0xb1403f80650b12 0x18d41c284c90456)) (q (w 0x3440d284110b22 0x4dc2cc85830182 0x49c0dc812d09f2 0x183431e8617034e) (w 0x6340c485650c22 0x294293854702fe 0xf0c12883a4814b 0xbcc3024127877a)))) (q (q (q (w 0x6e615983fa831b 0x67a109c4bd0425 0x39c09b42b382ca 0xa3425943a581da) (w 0x10bc1cf820c8823 0x156407a8352888b 0x4cc1018317078e 0x6942a7810b01fa)) (q (w 0x8ac17784ab0532 0x152c12f825d03fe 0x39c09a42998cb6 0x9ec2d940ed81da) (w 0xbd427f413584e6 0x119418f42ef85e6 0xb3c27343538bfa 0x8741b844658b86))) (q (q (w 0x12ae1398244843b 0x11ea259c27b0d15 0x8cc12d44c9887a 0x139e13882e484b7) (w 0x1227fc0cf02e9 0x1712302c191032e 0xbbe17784fb05fa 0x13ee16783d90371)) (q (w 0x1ba30bc3230ab1 0xcc2039c073055a 0x108c08582ad84a6 0x78231ec2b3084a) (w 0x67a283c1dd0a0e 0x8c039463f825e 0xc0ec81af08aa 0x156416680de8047))))))) (q (q (q (q (q (q (w 0xa2c1c5810b070a 0xecc1d8855b06b6 0xc74240843b0cd6 0x132c039c15d04f6) (w 0x8c09f814f094a 0x15842b1855305fa 0x10dc21a84310aba 0x13d426e80a50a0e)) (q (w 0x155c2a485050aaa 0xd42011c5470a46 0x1cc1d540df86b2 0x52c0a781450996) (w 0x15542828549027e 0x694030806e80e7 0x152c1188031015e 0x15341d484ca80c3))) (q (q (w 0x10ec1d6823d04f6 0xd6c0308415097e 0x4dc22980e90ab2 0x10dc2ae810b0272) (w 0x10c42b184350ac2 0x69c29185070aa6 0x172030c1d908aa 0x15342658049004a)) (q (w 0xc74137827104f6 0x156c33384c10c26 0x7640d3845500c2 0x158c2a982fd00e6) (w 0x10d4218855d0ac2 0x13740528507086e 0x8c291854709ea 0x764098819e8047)))) (q (q (q (w 0x8c29185470366 0x156a012c4dd014a 0x1204085843b0cd6 0xbcc31f831d027a) (w 0x15442ae856304f6 0x9403e84cb0aa6 0x4fc3138431086e 0x8c0d981d9029e)) (q (w 0x151c29184dd014a 0x24c12a803c804b 0x940d0403d8122 0x8e01185470366) (w 0xe22012c10b0791 0xf5c22840618216 0x8cc13a85f680df 0x12842dc837a8123))) (q (q (w 0x11ac03f82988127 0xc7c119847b0aa2 0x15841c682cf0126 0x8c138855b0ac6) (w 0x10c421a842903b2 0x148c0cf810b01f2 0x24e2a381df0aa6 0xde41d6832101bd)) (q (w 0x12042ac86570876 0x17f413d84b308f6 0xe3402482cf0996 0x156c2a685630ac2) (w 0x8c099809301bf 0x7640bb8431086a 0x148c0cf810b01f2 0x77c21b855d0aa6))))) (q (q (q (q (w 0x13ec2af40938a8e 0xf4417785630ac2 0x5a403a806500fe 0x4ec07383c70cb6) (w 0x5dc32c85530126 0x77c0ec84350862 0x151c011806d0a46 0xa7424685508127)) (q (w 0x157c1eb83d1050e 0x185431480fb0826 0xb3c18d847b08fa 0x158c17e8023034e) (w 0x24c0d984f5036a 0x65c0f040e98a8e 0x3a42a9413d886a 0x6bc1e3813d0ac2))) (q (q (w 0x24e2a380930362 0x3a60d0806507a1 0xf600480750079 0x8c621182ad0849) (w 0x67c0ee810b02d2 0x156212ac1af0862 0x12e42d1865704fe 0x244207854f0a9a)) (q (w 0x15441c685ed00d6 0x42c03f855b06de 0xf640cf81a101f2 0xf42af84f50ac6) (w 0x5a40b3856101d2 0x4fc01181d30322 0x95426581af0aba 0x5140a8814b078e)))) (q (q (q (w 0x148c2a38093029e 0x1fc1778072807b 0x6842b0855300ea 0x158c01e8507086a) (w 0x15741e381af04aa 0x24c0a281510296 0xf62a385230006 0x42c31a84590345)) (q (w 0x14ac1c5838d0ab6 0x154c26582cf04f6 0x53c2ae85610ac6 0x10dc21a8431027e) (w 0x8c291850703b2 0xb3c29540738a8e 0x156c1c685530123 0x158401182b30216))) (q (q (w 0x53c265813f0322 0x148c2a381510aba 0x24c31e85628127 0x2e4291815103a6) (w 0x151c0d7807302d2 0x125c30983528127 0xe41bc804d008a 0x154201cc0f90642)) (q (w 0xbcc27a81678742 0x157c1ec81b905fa 0x156c1c68039079e 0x154c30f810b059e) (w 0x18ac0cf855d0ac6 0x24c0ef84370862 0x5dc0c881690ac2 0x8c29181af00e6)))))) (q (q (q (q (q (w 0xe62a5803d0a8e 0x9c41aa868b0ab1 0x42405480df003a 0xe9409d80f90216) (w 0x15842a980e701ea 0x10dc21a855d0336 0x5dc2a5854700da 0xa2c1de855c803b)) (q (w 0x172420a83fd0716 0xf7423e847f0c52 0xbf40dc831b07b6 0x15542828549059e) (w 0x4dc085812680e7 0x158403985528127 0x115427a813d01ea 0x740ef81a70366))) (q (q (w 0x151c011852302ee 0x762068039007a 0x4e409b803108e1 0xe2c2ad810b0c6a) (w 0x11f431484150cce 0x13d416782fd0636 0x6cc2ae85610aa6 0x76421b8435034e)) (q (w 0x8c291801d0a0e 0x762a5803d0a8e 0x158c21881b503bd 0xf1a00ec547003a) (w 0xe400e81450296 0xc2a00ec5470a46 0xabc251824f05fe 0x101c11280948047)))) (q (q (q (w 0x4a409b4031880a 0x6d40ed4039824a 0x1ce127830a807b 0x8e2118023084d) (w 0x108a06fc22b0ca9 0x27209ec3ed036e 0x61c20542258502 0xb1c16584e884ff)) (q (w 0x13c416485cc8503 0xb3c27242818502 0x60c0f042878b6e 0xa1c2dd428b8296) (w 0x18cc2cd42818502 0x5140e281da850f 0xbe01781368533 0x4ea086c10d0c0d))) (q (q (w 0x3ac09d402f805e 0x31c25840f181e2 0x5aa063c33903ce 0xd6c2ac429d8216) (w 0xabe0f78316855b 0x1512102c1290409 0xcec04a42cb803a 0x9fe21a827e812b)) (q (w 0x4f201ec4310079 0x7b42cf413d885a 0xc5e21b8486859b 0x1112023c315008d) (w 0x10dc31b43538176 0xa66218829886df 0x95219bc33706fd 0x194401842558172))))) (q (q (q (q (w 0xd7e19a835e8063 0x146028800100a5 0xe0c1c28037047d 0x14e21a82c2806f) (w 0xcc2106c0bb0419 0x1ac26e42c3824a 0xdfe32c851c8663 0xb8601a82e10485)) (q (w 0xf3a1d2c5730951 0xeea1d4c2a9065e 0x12c424c43ab851a 0xf0c1e0833b025a) (w 0x12c40be81da8777 0x60c0be84b08793 0x101e1798410880b 0xda208c40502e1))) (q (q (w 0x61c0ed4445867a 0x2ec09284950c96 0x3443268139086e 0x5f424c44518276) (w 0xcf41de44598306 0x1641e044718676 0x48c30c820c890f 0x30c3254123825a)) (q (w 0x18a433344a981a2 0x34401844e588fa 0xd12274c1730063 0x5ea25ec351097a) (w 0x12da0bdc39708ae 0x9d42d7439785ea 0x112c1b5427589a6 0x3c22f436b870a)))) (q (q (q (w 0x52c05f84a50016 0x3c1f8444b828a 0x115e2eb80050016 0xdf2109c21306ad) (w 0xf741c7437d8466 0x1054100822d07b6 0x18a412f825d0826 0xc7423d847d08d6)) (q (w 0x6e2100c2fd04e6 0x18740d1438f859e 0xe003800301fa 0xef418e838b0a31) (w 0x9e42f244b784e6 0x69c22a856306da 0x9e60a8836f007a 0xb2c20281870245))) (q (q (w 0x54423881e103be 0x8a401342cb886e 0x153407584b689a7 0xf4a25bc649005e) (w 0x9f42af81e7052a 0x4dc02780fb0216 0xdb407580f10ac2 0xe2c1de83c10b3a)) (q (w 0x11c4209841507ae 0xbf425b861f0022 0xf42b1809709ea 0x2941b781a708aa) (w 0x151404d84cb0aa6 0xa5621b81510596 0x3dc0388067010d 0xc74160826f0786))))))))) (q (q (q (q (q (q (q (q (w 0x13041da86130636 0x13d417e82950986 0x115401e8563012e 0x154c052836f034e) (w 0x10dc0a882cb0a8a 0x1584100855880cf 0xdb41b4855b0a9a 0x4ec049810b009a)) (q (w 0x37403380c5026e 0x13d40d384550ac6 0x147401e84cb0aa6 0x29404d809706de) (w 0x15141658151086e 0x19e2aa85050a92 0x19c16581b30139 0xc0c16d40718a8a))) (q (q (w 0xf5c235842502be 0xb3c18f85e908f6 0x24c1378553013a 0x181407a85610786) (w 0x1534038836f02ee 0x42c02680450ab6 0x2d406281370276 0xb2c21b815108e2)) (q (w 0x1c603384dd0a8a 0x109432d808b0139 0x179a049c1690126 0xd642a980b584e6) (w 0x4ec02284cb0126 0x15840bb84dd0596 0x11c400186050336 0xdbc033843702a2)))) (q (q (q (w 0x1162a2807108aa 0x10942f582ff0aa1 0xf0c093826f0506 0xb4a049c55b08e2) (w 0x24c1b883b703e6 0x11c432584f5013a 0xd0c26440dd8aa6 0x3de13984ab063e)) (q (w 0x26426580b5059e 0x42c2ad855301ba 0x192c09c838b01f2 0x34c00d80170ab2) (w 0x426e82cb008a 0x5a42b08177000e 0x11c400186050336 0xdbc033843702a2))) (q (q (w 0x5e2a2807108aa 0xf0c093830504f9 0xc4c121401b88e2 0xedc0f9820704ce) (w 0x892000c00106e2 0x192c00083c30036 0x4e4069801f0216 0x5c2a6804d0276)) (q (w 0xc302819b02d2 0x1c038845506de 0xb2c21b815108e2 0xfa000c0670a8a) (w 0x12402d400384ae 0x134c001809d000f 0xb2c11283c30782 0x42421b815100ce))))) (q (q (q (q (w 0xe2a280fd0002 0xc00bc0750341 0x1514084861f08aa 0x6cc00b40038002) (w 0x1514084861f002f 0x9e42a9401b8002 0xf0c1e080f50716 0xc00d84f5044a)) (q (w 0x13741658151086e 0x1a22001c54500ce 0x1fc30a85510492 0xb3c1fe865b095a) (w 0x3d400781910ac2 0x3c200dc35902ee 0x9e422a838b090e 0x154c04e801b06de))) (q (q (w 0xb2c21b815108e2 0x187c03384dd0a8a 0x6e27a854d0002 0x7f403f829305d9) (w 0x24c1418551083a 0x11c42a9809d0bd6 0x9bc27a80110ab6 0x49c1de83c304a2)) (q (w 0x9440da82410a8a 0x6c1de83c3024e 0x19c1658151086e 0x42430f80fd0ab6) (w 0xc2a680010a8a 0x1514084861f002e 0xb40d140038002 0x6cc0cf40178a8a)))) (q (q (q (w 0x12404e403f8a8a 0x6c40758126808b 0xb400b84c508aa 0x4e409b8545086e) (w 0xdfa00bc1510006 0xf0c00d844706ce 0x11400b804f00b2 0xc09b8139007e)) (q (w 0xb2c0a884370ab6 0x600080670a8a 0xf0c0cf80eb08a9 0x4dc165843700b2) (w 0x1514000810b0272 0x42c01f809d02a2 0x19c16585450002 0xf9420385aa8003))) (q (q (w 0x6c40d784b08007 0x4dc061819f002f 0x421b815108e2 0xfe061816c8037) (w 0x3f4202836f002e 0x10dc0a884710036 0x11c4208401b8002 0x16e000843702a2)) (q (w 0x12c13e80110a15 0xb542b582030ad2 0x104c1eb805305ae 0x11f42f086290692) (w 0x15bc17e831d08f6 0x30421b815108e2 0x9bc0688575019e 0x13dc02c8359013a)))))) (q (q (q (q (q (w 0x70c1dd857f077a 0x114414c8123025a 0xdbc0d3805b0172 0x6c1658151086e) (w 0x137a008c0010186 0xc4410e405380d6 0x27202dc0530ad6 0x16602d83c300b2)) (q (w 0xddc19186010af5 0x8cc22484750602 0x1142b480590ada 0x15fc052857509ee) (w 0xc9a022c1e70aee 0x3dc2f480a107ba 0x2d4139802906c2 0x15c42848569009e))) (q (q (w 0x15ea02cc2cf099a 0x15fc1eb83d9079e 0x1dc191857a80b7 0x17841ac8313068e) (w 0xbcc25683c30ada 0x6e41fd826f05e2 0x12c285805b0bd2 0x2642b782cf00b2)) (q (w 0xe642bb81e7008a 0x8342be857f0716 0x137c08a845106a6 0x5dc0528405030e) (w 0x33c06885750022 0x54423880c10186 0x6c00082cb086e 0x188c092820c8023)))) (q (q (q (w 0x10dc0a88471080a 0x40a8813702e6 0x400880630022 0x682008c5f50003) (w 0x2e4327801b883e 0x5f40b84045835e 0x16600085230097 0x6e40bb849d03b5)) (q (w 0x150c06c82cf07b2 0x136c2a085310a66 0x149419484370a7e 0x16e02c80110002) (w 0x10dc02d83950bf5 0x1172031c0590022 0x5643314067872a 0x19c1d48339000a))) (q (q (w 0x41404580750c8a 0x140c031819f0342 0x148c21b81b3012e 0x429280590022) (w 0x20c152800e80e3 0x5c203bc105021e 0xce403b819f0396 0x16400885230752)) (q (w 0x1de03880010a4a 0x24e02c80010939 0x144205ac0010bdd 0x60c02d844f00ee) (w 0x148c05a80a50396 0x11c4000852500b2 0x1ca02dc4370126 0x29403183c107ce))))) (q (q (q (q (w 0x8241ca842300ce 0x10dc038805b007a 0x16e00085250126 0x78418b8183089d) (w 0x149421b847100b6 0x24c02c80010a46 0x78418b845880b7 0x42918525086e)) (q (w 0x116429140638126 0xa5c2a140678002 0xf041ac839f07fa 0x4940cf40718786) (w 0xff41ac83bd00e7 0x9bc18f847f0b92 0x10dc29982cf00e2 0x14c42a081cb02ee))) (q (q (w 0x429280a509b6 0x19c03180930022 0x1c428e849880e3 0x1640008525086e) (w 0xc5423140718126 0x1234296828d0a5e 0x104c25c86150892 0x79a03bc2f707b2)) (q (w 0x5bc06cc3a90196 0x150c27980770a7e 0x60c2a0853b0a62 0x76c01e81a70922) (w 0x10dc02d80710306 0x4400085230a4a 0x10aa02cc09300b2 0x1a5c0dc405b8622)))) (q (q (q (w 0x13cc21582fd05c6 0xb3c0bb81a100fa 0x1c605284db0a82 0xf642f4826f0781) (w 0x10dc2a180710a7e 0x5dc02c80930a4a 0x14cc16780630396 0x426d80110a82)) (q (w 0x6e202cc0b5014a 0x146c038c2f107ae 0x14cc1678059084e 0x18c0e58177086e) (w 0x136c008854100ce 0x4605a80a50002 0x16616782fd0371 0x72c03380730021))) (q (q (w 0x42928063016a 0x4619c84048003 0x175c2ea83d90bb1 0x16ac1ec848280c7) (w 0x14005800f07e2 0x3c055406380c6 0x19e19c80050016 0x29a03bc0d10979)) (q (w 0x51428e4093801e 0x129c1d38056816b 0x154c265827b0762 0x6ac08e84f50132) (w 0x151400e811b0726 0x3762a380010aba 0x69c18e82f302cd 0x5840d640f184f6))))))) (q (q (q (q (q (q (w 0xe34335840f0282 0x43e2f9855a81ef 0xe842a882f301ee 0x155428281a70a46) (w 0x18a4240843b04f6 0x26426580f108fa 0x37427a801d0aa6 0x15142a380010aba)) (q (w 0x3c417e855281e3 0x157c1ec856081ef 0x4760a581da8237 0x11341e34123832e) (w 0xfe2093c5230a8a 0x18d42ad414186b6 0x156a0afc38b071a 0x2b42ed80cd045a))) (q (q (w 0xd9408d83db0ab2 0x6a406e856106b6 0x1554282854901e2 0x11f4314840f03fe) (w 0x57c11e821906b2 0x10ec29184a10456 0x11ec235825f0902 0x9c407b8545050a)) (q (w 0x154c2a380010aba 0xec409f81db086a 0x294250822b02be 0x2140d38523013a) (w 0x11ec235827101e2 0x7414284810876 0x42ae80f70a8a 0x50a0afc5530a8e)))) (q (q (q (w 0xec4070c0e10a3e 0x43a0a1c271047a 0x1540a1810f871a 0x148c282855502be) (w 0x3c40d480dd034e 0x151414284810876 0x151c000855d01ee 0x9ec29b41438aa6)) (q (w 0x57e09f814f0996 0x156430f820f0c05 0x158408d835b01d2 0x76c1d6843506b2) (w 0x27426580a504f6 0x19240788085034e 0x42ae855302be 0x15142918547003a))) (q (q (w 0x120421d81430a9a 0x11f4314840f07ae 0x3841d6408581ee 0xcc42a740e18762) (w 0x9bc134831501d3 0x156c1bd822b01c2 0x26c09c80f90216 0x10ec04280550092)) (q (w 0x37423d84810cae 0x155428280f10352 0x157407b855302be 0x148c2a3801d0002) (w 0x1560a1854d0a8a 0x10d4091820b01b5 0xb3c2a78561008e 0x26c09d84dd0592))))) (q (q (q (q (w 0x9bc13d84cb0092 0x15418d831d0582 0x15742a2801d02be 0x3dc0d385470002) (w 0x148c0a1854d0aa6 0x148c2a281a7021e 0x11e2a380010aba 0xcda02ac19f0a89)) (q (w 0xa8c0f1821906b6 0xd2c1a3841302c6 0xed424784b9010e 0xb7c23b84750c2a) (w 0x3042ac82c5078a 0x13d409b845305ee 0x6bc0d981cf078e 0x8e42a880550362))) (q (q (w 0x8ac1c88047003a 0x42c1c283210c6a 0xe342ad85450716 0x148c2a380010aba) (w 0x154c273855080ab 0x31430f81a500fe 0xf1c27a8137021a 0x6c40d781b3039e)) (q (w 0x151c000855d003a 0x151431a822b0216 0x1540cf854d0a46 0xe2c1c6855b0216) (w 0x42ae85450a46 0x9c42a940558a8e 0x2162a380010aba 0xbf420a860f0509)))) (q (q (q (w 0x67c0d984f50aa6 0x402a80470aba 0x3162a685450a8e 0x151c00e81cf033d) (w 0xd7423340db8a8a 0x79411a82a1066a 0xb741a382470056 0x1784044808705be)) (q (w 0x130c25c83b50c2a 0x1fc2a882f7082a 0xc842298559034a 0xdac1e384f50c3e) (w 0x6bc0d9804d0182 0x67c09c81370362 0x31412c80db0c92 0x1514291840d06ea))) (q (q (w 0x11c2a380010aba 0x1941ea40c580aa 0x13430f81a501b7 0x4dc06386490272) (w 0x151c0d881af018a 0x157a063c5230a8a 0xfaa06ec55b0646 0x28419a835d07c6)) (q (w 0xa841bc8119068e 0xb74123802b03ca 0x195c044808705be 0x12e41da86150bc2) (w 0x154417b86670986 0x42ae854500fe 0x69402a80470a8e 0x3142ad80c701ba)))))) (q (q (q (q (q (w 0x13430f81370182 0x6cc27a86490272 0x6bc1e384530ab2 0x148c2a285470362) (w 0x1582015c545033e 0x14ac16782c1075e 0x25c2a984cb09ba 0x15402380010aba)) (q (w 0x148c0e8814f027e 0x151c2a2801d03ae 0x154c17e815e809b 0x151c02a80010aba) (w 0xac02684f50a46 0x1f40c685508057 0x15140d981a30aa6 0x11c2a380010aba))) (q (q (w 0xac2a680c50ab6 0xbf42728284809b 0x153402684f50aa6 0x1574062855b0056) (w 0xae02385470002 0x9a426e83150555 0x9ec26580490136 0xc6c115854d04de)) (q (w 0x184c1bd8285063a 0x199c25c84c10cae 0x151c000855d003a 0x156c07c8055008e) (w 0x148c2a2802b0216 0x15440d983a08057 0xac17e82f309ea 0xae2a985450a8e)))) (q (q (q (w 0x48a023c0a30635 0xf2c175404d886a 0x17a202ac2310bf6 0x15203ec2cf04f6) (w 0x884205408782d2 0x4a41c240898446 0x1bc20940a386d6 0xc54215406f85ba)) (q (w 0x6040c58066818b 0xd4407a816e818f 0x3c26c40dd8196 0x13ac00284eb0016) (w 0x2c00283f281c3 0x2a2078c5d1001e 0xea207bc00f000a 0x43e0c3818300ce))) (q (q (w 0x108a08cc1b5033d 0x1ac2b5411b836a 0x2c009412389be 0x3c00283728027) (w 0x772094c5cf0016 0x3c24141438382 0x586082819e82bf 0x58e0e6817d021e)) (q (w 0x28e1c283b90145 0x77a0b3c16902e1 0x7b41ea416d829e 0x40c0cf417383de) (w 0x10c408d41038362 0x62e05c86708237 0x33201cc0d10071 0x3e40cf418d85f2))))) (q (q (q (q (w 0x68e30081708337 0x12f20c6c2fb0319 0xc6206ec0d101ba 0x10f425641a987ea) (w 0x10602080fe835b 0x1ba07fc3df0425 0x189a037c62908e6 0x108a0c7c1bf031e)) (q (w 0x12ea0dfc16902ca 0x2c31841cb8212 0x73e05f800f000a 0x416082839d070d) (w 0x4d4268827109ad 0x7460158562826b 0x23c0ebc08b0341 0x2fc00580f683c7))) (q (q (w 0x3c005808281ef 0x6240bf81ce8107 0x1ce0dd8072839f 0x10a40db81670845) (w 0x73e0e7817082cf 0x57a00dc01b033d 0x29c0b7415f8baa 0x7f6002800b03cb)) (q (w 0x7e40fd830b0c35 0x169414241fb8852 0x20c0d2420184e2 0x9bc0f8408381ee) (w 0x14007801283e3 0x5fe0bf81708027 0x16ca0e7c161039d 0xfba103c5b1071a)))) (q (q (q (w 0x8260058005001e 0x144a105c2f50d11 0x7f2041c0830622 0x520fec0bf001e) (w 0xfa4118420f8002 0x822109c4290172 0xb3c2be42098ba6 0x18bc07b81188433)) (q (w 0x4e26a8012843b 0x8862b583150ad1 0x119210cc21909bd 0x68a111c2810622) (w 0x6c40b041a38656 0x43e0be810e844b 0xaf20aac09902a9 0x9e01380f3044e))) (q (q (w 0x35e05b80d901ad 0x7540e9802700b9 0x366002867680bb 0x2c05f80050125) (w 0x15e425984cc8127 0x36205fc57d0aea 0x79c30040f38306 0x2fc26f422782c2)) (q (w 0x5cc058810e817f 0x13dc1ec80588163 0x137c2bf857b0afa 0x10dc0e18640845b) (w 0x8e612582e0846b 0x192a020c1470081 0x10c40b1423d88e2 0x9061ad85a682c7)))))))) (q (q (q (q (q (q (q (w 0x50e218817d0285 0x6d431780f302e1 0x10c410e40f38862 0x6d40cf81df0242) (w 0x15ba121c1430862 0x6b2123c56b058e 0x12620d6c38d0646 0x92629281af0362)) (q (w 0x1882116c22d0add 0x16842b742518386 0x1141d442578afa 0xd6c094425983ce) (w 0x97e104806307f2 0x70e0e1814503b5 0x100a133c1830c85 0x60c01f427982fa))) (q (q (w 0x9ee1ad8478807f 0x15f42bc82410ae9 0x9f60c184b08483 0x782123c2470af9) (w 0x60c12142818296 0x5c2121c1b503ba 0x11a141c42b03aa 0xe84298404785fa)) (q (w 0x61426d838f05e6 0x13cc0d9817102ee 0x14a42808535008e 0xf6429984370a7a) (w 0x87c21885430a7e 0x11e21585410a66 0x10c412c816302e1 0x33413b81a882c7)))) (q (q (q (w 0xf741b180ad031a 0x5e41fd83fd07b6 0x172430984b909b6 0x125c32b8177030a) (w 0x4841bc81d90926 0x67c190811501f2 0x9241d48499071a 0x68c06b80450a76)) (q (w 0x14a429e853302c6 0x12bc2a085350a02 0x10ac2188543086e 0x10aa056c0470506) (w 0x29a066c04702c6 0x5d406a834d08c2 0x1141d480670206 0x2b406681a301ae))) (q (q (w 0x10ac218804702e6 0x18fc0b740458a4a 0x14840d6825e808f 0x115c10480f10252) (w 0x67c07c80fd02be 0x5f40c181cd0be6 0x10dc218817102ee 0x43a056c0450856)) (q (w 0x10c40b881cd044e 0x42056c42b015a 0x190c0e981cd089a 0x10ac21b80ad01ba) (w 0x86412040ad808a 0x4342bb40cd899a 0xbe061802e81ab 0x5c40c280ad0245))))) (q (q (q (q (w 0xf640f8805e81af 0x86405f803b06b6 0x15e42ba857b074a 0x10c4013822d0afe) (w 0x5f40bb80ad086e 0x60c0c281d503a6 0x9e21580d702e2 0x1ec02e82e70ad1)) (q (w 0x9c414d84f70ada 0xbc417e82f304de 0x10412b868b0162 0xe9410c80bf06b6) (w 0x15fc2bc857509be 0x2b402284370862 0x614215817d02ee 0x9c06b81710306))) (q (q (w 0x112013c0ad0afa 0x114311802709fe 0x149c013c0ad0ade 0x10601385648077) (w 0x5cc055860103c9 0x4cc1358584808b 0xacc0ff826f04e2 0x5dc0ce84390d16)) (q (w 0x5d40b880c10186 0x163c01384e106b6 0x2940b8405d804e 0x138202ec05d00f7) (w 0x17403dc2cf00f6 0x9c2b2803b004e 0x15aa02ec0270b26 0x2b616082c70572)))) (q (q (q (w 0x176013805d0b2d 0x161c27c82c70755 0x42429340b18b2a 0x196c30640d7834a) (w 0x5c406180a50316 0x10401d802702ea 0xbe0a6802e81bb 0x2a405986610751)) (q (w 0xe6410640b38156 0x2c6058858881e3 0x6ac144822f06bd 0x1a4c16f815d07ee) (w 0x183427c83d901f6 0x16542c485990b22 0x18542c0850d0b1e 0x172423e862908f6))) (q (q (w 0x3ee177831b08fe 0xcc03c802f0c3a 0x374013800d0012 0x166a004c05d0076) (w 0x2c2001c5150006 0x3ea001c00300ea 0x5d406180a50316 0xc319807502e2)) (q (w 0xec06e80270012 0x26020802700f6 0x159403f80810a1d 0x2606e80270012) (w 0xe2415f82630271 0x42c01280650146 0x197c33b86330856 0x2432f80270006)))))) (q (q (q (q (q (w 0x143a001c0dd058a 0x9c32f800300fe 0x159400482c501ba 0x8dc02e4003804e) (w 0x8dc1d440038006 0xa7c319803302d6 0xf541e782a900ca 0x79c00180dd00ba)) (q (w 0x20402240098082 0x3740f380db0082 0x1740048003046e 0xb401980428013) (w 0x98411f400d806a 0x40409c83bf070e 0x19c1b881490732 0xcb406181f503ee))) (q (q (w 0x5c40ba83d102d2 0x34059806501b6 0x19dc215823702e6 0xc004805d01ba) (w 0x17a413783be804b 0x19c1b881490732 0x5a419680c303ea 0x5d405683d702ee)) (q (w 0x1fc06d83d102e2 0x340b980b300ca 0x9433b842b046e 0x17406e80030012) (w 0x2622183088007 0x11a2006c01f0579 0xe0a00fc3d5059a 0x772012c24b04a6)))) (q (q (q (w 0xce4222402f8c0a 0x7cc0fa8308806b 0xcac12980088077 0x93c204400984ca) (w 0x12240ff82e88083 0x195c21d825b06ee 0x9c425c84bf08d6 0x10e1198667071a)) (q (w 0x94403381950501 0x662022c097031e 0xadc1a7405d8c46 0x1e619c833b0c8e) (w 0x20621783950969 0xcac129828f0615 0x7cc2b340a384ca 0x55c1f48066815b))) (q (q (w 0x20401b842302b2 0xd42518431072a 0x5b201bc1c7060e 0x99c03b40818132) (w 0x133c1e740778656 0x19da059c5470163 0x8ea006c175001a 0x188c2a340db8466)) (q (w 0x1d405440dd8a4e 0xce0cf81a10066 0x3740f384430165 0x3ee11d84cc8167) (w 0x3c005804f08bd 0x5340a48153000a 0xad418481f90082 0x10cc06e81e70886))))) (q (q (q (q (w 0x1212002c5270166 0x2ce184800f854e 0x10621b81510082 0x8d2081c0050a4a) (w 0x40c0d9801b03ae 0x1618680050082 0x122200dc1e303bd 0x184c24d84b90352)) (q (w 0x9c41c684970cae 0x16c410383788207 0x34c1ab410d8b6a 0x2a40cf41158422) (w 0x4860e581a100ea 0x32e06380cb02dd 0x282094c4c70065 0xa6c1f1850b0052))) (q (q (w 0x45c1ea81150916 0x1a1c1bd832102b6 0x8cc1c680430206 0x15fc2bc857d0ade) (w 0xf1417885690aee 0x75c0ec40298682 0xd541a2814b01ea 0x6cc090821101a6)) (q (w 0x6cc01940298052 0x1401d80290a4a 0x148a050c30d01ba 0xc3401d8029098e) (w 0xa6050800501ba 0x454190819b06f1 0x40c29881b30242 0x17042e1838d0b7a)))) (q (q (q (w 0x16b42e2856d0b7e 0x1418682f10052 0x20407d402981ba 0x541198043034e) (w 0x15dc2bf85790ade 0xba021c4350ad2 0x1e40d0808b04a2 0x6cc21a842b0242)) (q (w 0x5621a8014805f 0x10e1788043005e 0x10c2b6802f0a61 0x1418680dd0052) (w 0x110c05881d08053 0xa2a017c02903ce 0x70c1d2804d011e 0x15140c382b50a4a))) (q (q (w 0x10e0f38565086a 0x2340d281090151 0x17fc29384ff0066 0xc3401780430a8e) (w 0x6a046c02903ce 0x10d40d98121094a 0xc240fc808d002a 0x141868043056a)) (q (w 0xbc01481e70886 0x560208564800b 0x5c200dc02b0afd 0x11426f868b02ee) (w 0x9c400d80270852 0x242b7801f0aea 0x542bc85650076 0x15a42b98005061a))))))) (w 0x18d2004c5250afa 0x2cc00ac2530496 0x148c00dc009000a 0x3f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1974465),(1,74961887318280646809296993),(2,623995230677444889146438566082),(3,62871780364736984255660168),(4,5111781311830104479823289367675066),(5,1026919682631073931),(6,8486502191785355698350),(7,16309264597),(8,68613661539609205741576364),(9,810742502202146832),(10,1058467422225785007),(11,68915893012529460567990440),(12,109412682498185),(13,5111781311830104479823289367675055),(14,12550848672),(15,5111781311830104479823289367675062),(17,633901773380095464461989068988),(18,129207784677581),(19,136354341593271),(24,633900564749477784462659281063),(25,873801694353531014),(26,1058471821144867020),(27,42041764588989783318394347989927207069),(28,1067480117562171565),(30,1139516821147680944),(31,106115154436265),(35,6936818046012461818031),(37,12953510069),(38,1121502422705234089),(40,113261375783055),(41,12483493975),(42,5192923331157036152180845588152492),(44,37783396497493886268317721),(45,17181663447),(46,15503646873),(48,1058470170803527855),(49,76171477310752275358351477),(51,124806650757288),(52,16711688375),(55,15385679000908868575292),(56,9039899958162292932664),(57,139104127246509),(59,614091710584585833371892375727),(60,1094501718413795543),(61,864791741890043993),(62,36574286196927721115951121),(64,9445602263833211281553),(65,564568062428469947000065065046),(66,12214476879),(67,42540427928839346926844221211933089964),(68,1153058407831904440),(72,36574175493945280184918033),(73,1026919682631073959),(74,1080992019110232231),(81,42041764574133293921150175010570649756),(82,1515673),(83,873790146729820294),(85,124804368777350),(86,121510666248348),(87,873791246241448070),(90,9445602263284059594925),(95,614090803521065521110080823352),(98,17181630671),(99,1121521114201645228),(101,9187519005028131373225),(102,614090803521065521110080823344),(106,8707700969090367709290),(107,105565666885771),(108,69521647167396488634794152),(109,3948040131521341415441),(111,129205301256267),(112,810742502202212376),(116,14362787992),(118,833262149740863630),(120,77380403125893545367822509),(121,626467180234315746476102631596),(123,1026919682631098536),(127,8523413693231168536719),(130,1058458625931436205),(131,4612208489316382900253),(134,896344759624742151614636867626),(135,9298253493974353764524),(136,122060220809287),(137,1053937981860438154),(140,139101174456490),(141,1139544861982597307),(142,9445602263833815408809),(145,14362820760),(147,103366308298920),(148,8523269563748166590621),(154,1080977169931051089),(158,1139547610761617589),(160,13872496542763753201720),(161,1139516820879220896),(170,1153027619090047121),(176,129205234262189),(179,9335115473417189908661),(181,134702725243050),(185,1990851),(189,30225248653401504820248600),(191,12282405017),(197,1116998273120706712),(201,12953510041),(204,1425561),(220,4464634536726975152184),(223,1153060608666968245),(225,9445602261634188157085),(229,846779546028187787),(231,8670996638725173600409),(232,2064566),(241,121508585545885),(243,15705358563),(253,1139536614773178524),(254,8412544060560386654376),(256,4169432588352093806640),(258,130307833077937),(260,1080962878159519856),(261,12765628837499559862301),(263,140754401370286),(265,76473524289237686538436789),(266,1035941177416278150),(267,1585329197751697425),(268,1116994972370608217),(270,633901771793495318041902547112),(272,122608029450318),(273,9150589446846235230297),(274,129205569806509),(280,77380587606847830393061548),(284,128657693171867),(285,436899746692022289),(286,77380403125894095123644584),(287,981897982156300426),(289,9445872482560438100128),(290,436897547735916614),(291,136353804664921),(296,9445602256686251507869),(298,76473413397078220452782240),(314,927820695659610193),(316,9445602261084834889885),(317,36574175493948582008651855),(318,564558995411049376183882211500),(319,1121523865061171383),(322,1585329197751697487),(323,8191178607732460666966),(325,9445602261084432310432),(327,1139544311555875029),(328,12349530151),(332,1139516820946280621),(334,1103511113872875695),(342,1035927977974440041),(343,16242262243),(345,102816753819818),(353,1080994218401956011),(360,9187505488733838868674),(370,436899197003317277),(391,9445602263284059447449),(402,77378373740823565755949180),(407,1135043461982617780),(409,136355885326525),(425,9335169526511208620205),(446,13355924648408021327914),(459,436899197540188189),(465,3481873),(466,102266662387880),(483,100067639132328),(484,5192861417530349358368923378352296),(486,139104530219189),(543,981878737481195666),(544,8043627195683124248722),(549,8412584591307564245134),(550,103366643802285),(556,869296445190422700),(557,9150625497639258849432),(558,1139540462862344379),(566,3514703),(567,1153027620095860785),(568,140753663467696),(582,1558314196654506013),(586,103915594293390),(591,1697919189174255696),(596,5192910949640801699052377146253479),(600,8412526042313250930856),(601,36574175471427282584936465),(606,9150666051479267508390),(610,1139516821147566234),(611,15503646855),(625,633900260636220797006654996632),(628,77380440032895237361164463),(630,1117019161626460249),(631,1117024659184681049),(639,12282355847),(651,1121502422705299632),(661,4169450602750334599185),(668,106115422871725),(723,4169432588351825117201),(724,9445872513348709843125),(740,3449209),(751,999912930287362190),(752,3383655),(753,69518842983037269615321177),(756,4464634536726706651192),(760,1499305),(761,129205234262191),(764,101167352111239),(767,133605831139475),(772,1153060609203740843),(773,1044962122311065775),(774,105565197271208),(776,7084391996402578055336),(777,3514721),(778,3383643),(779,1035927977571737699),(785,15503646895),(786,136353804632153),(789,12617998475),(790,139100771688618),(791,140754468774076),(794,1062978718233223343),(796,16980361409),(797,139104933011682),(801,127005942538415),(811,3383659),(813,102816753819802),(818,9445872510600199282875),(827,126456119541894),(836,1558304301117038671),(837,36574175471427284195803161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x149c112810f02e1 0x14004801b003e 0x6e06381708013 0x94c1258383020a) (w 0x242b2800f0612 0x74403481d1000a 0x8fc31a40058012 0xc1c21581cb0832)) (q (w 0x110408c4009837a 0xa614d801f836a 0xc2a015c10b0231 0x6fa012c28f004a) (w 0x156a017c3cd0702 0xac04282e50466 0x1544291854d0aa6 0x15142a3800509ea))) (q (q (w 0x156c06d84ca8077 0x15342a984c50216 0x22c04c85510a46 0xbc42a3801d0076) (w 0x67a00ec545000a 0xf3c19981a1087e 0x59c22d403b8bfe 0x3c185825300ba)) (q (w 0x1040f3803a8083 0x742b280050856 0xa6c26382868077 0x18ac1e783d103ce) (w 0xac4214841b082e 0x44c0cc818a8083 0x67c31584ff02e2 0x10401d81bd0066)))) (q (q (q (w 0xee00e80050aca 0x582006c2d90019 0x62406c40418376 0x54006817f02e2) (w 0x2b4051830b03f2 0xec0028041001e 0x149a006c01d0aca 0xec2b2800d0012)) (q (w 0x32433b4009800a 0x540b3808302ea 0x7ec051830b04a6 0x74020800f0562) (w 0xbc0ce400d800a 0x5c40ba81cf0192 0x6f401a8033033e 0x24214800d060e))) (q (q (w 0x74002803b0aca 0x13dc0e380808013 0xc6c23d86150416 0x149426681930432) (w 0xbc4119856f0476 0x5ba00ac5690862 0x5441a984a90022 0xa42008c431072a)) (q (w 0xd6c345834702ee 0x15d4008857904e2 0x15a401280a30642 0x86418d847b0bc2) (w 0x15f4292819309be 0x542bb856f0ae6 0x7400480050ada 0x11bc05f401185e2))))) (q (q (q (q (w 0x71c03b8081019a 0x14940c98011006e 0x15b400a85770ade 0x7400480050862) (w 0xd3416c82ba8023 0x17fc0ba818503ce 0x2b400f802902e2 0x78c121400f801e)) (q (w 0x140048431001e 0x3ca007c01d0022 0x340f181290286 0x3c112810b0c72) (w 0x2400881b50232 0x19a004c01d000a 0x18ac0db81bb0196 0xa6c31d84c70156))) (q (q (w 0x6a006c3e107a2 0x18ec00681e70082 0x42748524801b 0xf840068565030e) (w 0x1400e8009085a 0x644258400582e6 0x9c41224009832e 0x3e2188664801b)) (q (w 0x46052806b09c1 0xc54226804f0929 0x1940d240158572 0x604308860d002a) (w 0x160c06780a702e2 0x151c29380c30aca 0x6e30881a4802b 0x30c2b281710302)))) (q (q (q (w 0x17a00ec5470a4e 0x27c10a812b0436 0xae400c8315033e 0x7403a80650576) (w 0x18343088015028e 0x29406180d10302 0x149c06780a702e2 0x562b285470b06)) (q (w 0x542cb807b0b15 0x159200cc5470582 0x5c4061801b0cb6 0x6e2b285470a4e) (w 0x16141a583150221 0x17842c886890646 0x8ac23d81050c2a 0x165417a83970636))) (q (q (w 0x100416883d10b16 0x3042c6818b002a 0x162400c80d10b1e 0x29403a84f900fe) (w 0x6c032856502e2 0x151c0678583014e 0x8cc2c240158a4e 0x165c0018397062a)) (q (w 0xc2f985908007 0x18340c081650b16 0x1d42c484f9002a 0x6400d817100fe) (w 0x33c2b28583014e 0x151c29380c301a2 0x151c00881708007 0x5c42a340118b0e)))))) (q (q (q (q (q (w 0x5d40018010802b 0xb406b40038a8e 0x67a008c5650006 0xc0848011092a) (w 0x2a00cc5270aca 0x3b42c680190566 0xc08480150022 0x972001c5270aca)) (q (w 0x67a005c49708da 0x112c09d4011837a 0x10a40c1811c802b 0x10a402381da8033) (w 0x6cc040401b835e 0x960ca830e803b 0xa605c83ed0461 0x15c18f83a30901))) (q (q (w 0x10a43048230805b 0x5bc29c827c805f 0x10a421a80268067 0x10a400b83c8804f) (w 0x2dc0618032802f 0xce26a8539002e 0xca00dc17d0035 0x6c29c80130296)) (q (w 0xce101800c8037 0xd609a82750b95 0xde214815108e1 0x6c02c801d09f9) (w 0x173c01b85d30966 0x18c2ec84590c16 0x171c27583cf0236 0x2ec19d833d0bae)))) (q (q (q (w 0x1a42148339067e 0x60c0be818502ee 0x7240cf401b82e2 0x5f429c801701ee) (w 0x1c421340178306 0x83c2a082cf0846 0x67c092853309b6 0x6c00b84590362)) (q (w 0x1a40b88177030a 0x8640dc40178852 0x6e14c8177030a 0x6c1d281bf02e1) (w 0x108c1eb8019002e 0x6e214842705e2 0x10a402d80c50009 0x12c40e481fc803b))) (q (q (w 0x7140e083a4806f 0x6e00b801b007e 0x7140e0803f006d 0x2440704037867a) (w 0x53c0c282090026 0x12c40fe813f02a2 0xcf41c580190096 0x137a009c01b006e)) (q (w 0x15e42ba84cd0966 0x6614c8177073e 0x15e410c827b0ad1 0x6402480378aea) (w 0xe409281850272 0x4c14c8145073e 0x4e00b801b0716 0x4c00cc0170af9))))) (q (q (q (q (w 0x9e412883a48027 0x6e29284290516 0x12c01dc03f0749 0x352020c0170a4a) (w 0x1254266804f01b6 0x7840ed809b025a 0x8840c285f9062a 0x10a41638219048e)) (q (w 0x15fc17981450032 0x13a021c013002e 0x4b424a820b01aa 0x7840ed84f70136) (w 0x10a40c285f90386 0x15ac18a8221028a 0xb7c06f8576808b 0x70c0ed84f70416))) (q (q (w 0x11e11081450852 0xe2c01c8399006d 0x15dc1158101070e 0x15e201bc20b05be) (w 0x3442ba80f10d16 0x36c2bb8101026e 0x13dc0aa84cd04e6 0x137c0238177006e)) (q (w 0x15ac1108315008a 0x48a01bc1450852 0xdc158801b012e 0xbcc18d847b0c2a) (w 0x1ba00dc5250afe 0x14c0c281db034e 0x13dc246828d0af6 0x11f40a284290036)))) (q (q (q (w 0xc6c23d8615006e 0x1042bf82f30086 0x5c29280130032 0x91c01985788037) (w 0x8f42ba856b0ad2 0xfc21481db025a 0xc441898145002e 0x15b41888123030a)) (q (w 0x342bc4033802e 0xd541de81ff021a 0x195c2e483fd06b2 0x88c18d847b08fe) (w 0x4040bb81850642 0x4dc0b780ff01f2 0xcc01c80d1002a 0x10a42b683130622))) (q (q (w 0x51405d80b90032 0x137a006c0170026 0x5dc0c281350d16 0x40e181550af2) (w 0x188c18984f70aea 0x15fc006856d05fa 0x10a400980190036 0x1c2b4400d802e)) (q (w 0xa140448229099a 0x9fc3098095042e 0x41c20982c10982 0xbf4018857907ae) (w 0x4ac2bf84f70002 0x70c321816f034e 0x340c385170532 0x15bc0a280170852))))))) (q (q (q (q (q (q (w 0x5c01d4007802e 0x1494003c04b000e 0x1c215400d802e 0x9a41028022800f) (w 0x93416140138bbe 0x684009823908ba 0x6d4218810b0276 0xc31c81d08027)) (q (w 0x137403e85608033 0x76c0bb80a50012 0x155c02481310996 0x12f415685a68013) (w 0x132c15785610c4a 0x53c0a582130052 0x155c09d8015027e 0xf1a00ac5530862))) (q (q (w 0x4bc0ed80e702d2 0xbc1eb8009002a 0x10c4000855d0216 0xc0e88539036a) (w 0x4642a983150a8a 0x15140e8854d0032 0x1a004c0030a46 0x5c2154007804e)) (q (w 0x5e0018009004e 0x149200cc0270855 0xc0048017000e 0x7a40f5826c800f) (w 0x600080028013 0x21400340178aba 0x8e21685a88037 0x1572013c42d0051)))) (q (q (q (w 0x1440104015802a 0x3600680188043 0xcf42ea80050841 0x6d410e4005867e) (w 0xa600680028033 0x342a2800f03a1 0x742007c01d0006 0xbe001800d051e)) (q (w 0x10a40dd8073084d 0xffc0b881d08063 0x3ac0498031065e 0xf3c15b834f06ae) (w 0x1e4017801d07aa 0xce0148544805f 0xa40e8402f805e 0x7a01cc63b006f))) (q (q (w 0xc442148003004a 0x9601985ff006e 0xc4401b801f0005 0x50200fc0330bfe) (w 0x17a427685e3093e 0x13bc2f4403b8ac2 0xee09a803b0bba 0x52c07280ef0041)) (q (w 0xe2c01d85528043 0x840ed81770002 0x2bc00184e30132 0x7c0de84270c56) (w 0xdc017801d004a 0xcc2ff8429062a 0xf5c15b81ed0072 0x7e1ea85f1001e))))) (q (q (q (q (w 0xc407b80110105 0xdc0028033003e 0xc5421483c50562 0x1512002c01d0622) (w 0x2c1bb4011801a 0xc01580328017 0x860068522803f 0x2a00fc01f0006)) (q (w 0x154400d855b0466 0xc4422e838b000e 0xc0068321003a 0xdc0198005003e) (w 0x3c1f481d0800b 0x156a002c029000a 0x342af400b8c2e 0x21c118400f8006))) (q (q (w 0x7bc0f58060803b 0x9629584ca803f 0x10c40da85f30461 0x47c0bd402b82a2) (w 0x6e4071802d0a56 0x14142aa85610996 0x1c00b85530402 0x2740368625001a)) (q (w 0xb6178808b001a 0x189400b80250aa5 0xd4016845d0716 0x5740a7813f001a) (w 0x6841f683d704aa 0x640158151036a 0x4a012c4310296 0x10c40da862f0012)))) (q (q (q (w 0x4c40978025002a 0x64015829d02d6 0x6d421881510296 0xc940744009801a) (w 0x240ed800d081a 0x18b2004c431036a 0x26010800901fa 0x8a009c1c1004d)) (q (w 0x342b0401585a2 0xe6c00a40198006 0x2f4009813d0012 0xf1415740158322) (w 0x961e280548047 0x72002c005001d 0x24001400f878a 0x6d402681268013))) (q (q (w 0x9e291801d8006 0x26019800903a1 0x22015c00d0ab1 0x5a016c003001a) (w 0xc4431c40178052 0x5a400e4029806e 0x67c07e8231001e 0x6d42188001001a)) (q (w 0x4c013400f806e 0x4e0088001001a 0x400e801f0029 0x3400880370026) (w 0xdf2009c00d0a46 0xecc07c849b0cae 0x94118813f02d6 0x156c00580b5007a)))))) (q (q (q (w 0xac2f9835b001e 0x10c40da8001000e 0x154400d8017006e 0x8400c8029001a) (w 0x12f2003c0130022 0xf405b816b025e 0x8c00780250462 0x10c400981b50002)) (q (w 0x8401b80070a72 0x6d401085f30022 0x60168011006e 0x2421880050855) (w 0xc000800d006e 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h13 h15 h16 h31 h55 h64 h89 h95 h112 h119 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u11 := (R (R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47) u143 143)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u75 := (R u11 Z512 11)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1752,Z3113,(R u65 Z24 65)⟩,⟨Z664,Z2047,Z3761,Z664⟩,⟨Z1053,Z2363,(R Z3981 u23 23),Z1053⟩,⟨Z1424,Z2733,(R Z4065 u32 32),Z1424⟩⟩,⟨⟨(R Z139 u75 75),(R u98 Z1836 98),(R Z3224 u125 125),(R Z139 u75 75)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2126 34),Z3829,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1103 82),Z2488,Z4016,(R u82 Z1103 82)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z2801,Z4092,(R (R (R Z1496 u89 89) u95 95) u125 125)⟩⟩,⟨⟨Z329,Z1901,Z3399,Z329⟩,⟨Z917,Z2223,Z3878,Z917⟩,⟨Z1201,Z2594,(R Z4032 u23 23),Z1201⟩,⟨Z1539,(R Z2909 u119 119),Z4129,Z1539⟩⟩,⟨⟨(R u65 Z437 65),Z1988,Z3639,(R u65 Z437 65)⟩,⟨(R u18 Z983 18),Z2311,(R Z3925 u32 32),(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),Z2656,(R Z4048 u27 27),(R u18 Z1306 18)⟩,⟨(R Z1657 u95 95),Z2992,(R Z1657 u95 95),(R Z1657 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1780,(R Z3121 u123 123),(R u65 Z28 65)⟩,⟨(R (R Z695 u13 13) u16 16),Z2070,Z3773,(R (R Z695 u13 13) u16 16)⟩,⟨Z1063,(R Z2376 u112 112),(R Z3985 u29 29),Z1063⟩,⟨Z1428,(R (R Z2752 u119 119) u125 125),(R Z4069 u32 32),Z1428⟩⟩,⟨⟨Z194,(R u98 Z1841 98),(R u127 Z3251 127),Z194⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2151 98),Z3833,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),Z2513,(R Z4020 u23 23),(R u82 Z1115 82)⟩,⟨Z1519,Z2872,Z4100,Z1519⟩⟩,⟨⟨Z336,Z1929,Z3493,Z336⟩,⟨Z951,Z2230,(R Z3900 u23 23),Z951⟩,⟨Z1212,(R (R Z2619 u55 55) u59 59),(R Z4036 u27 27),Z1212⟩,⟨Z1643,(R (R Z2934 u59 59) u61 61),(R Z4135 u112 112),Z1643⟩⟩,⟨⟨(R Z510 u66 66),(R Z2008 u119 119),Z3675,(R Z510 u66 66)⟩,⟨(R u82 Z999 82),(R Z2325 u125 125),(R Z3931 u112 112),(R u82 Z999 82)⟩,⟨(R u82 Z1329 82),Z2680,(R Z4053 u29 29),(R u82 Z1329 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2998,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1792,(R (R Z3199 u61 61) u64 64),(R u65 Z32 65)⟩,⟨Z718,Z2096,Z3801,Z718⟩,⟨Z1070,(R u127 Z2420 127),Z3992,Z1070⟩,⟨Z1433,Z2767,(R Z4074 u32 32),Z1433⟩⟩,⟨⟨(R u65 Z233 65),Z1862,(R u127 Z3294 127),(R u65 Z233 65)⟩,⟨(R u82 Z902 82),Z2170,Z3860,(R u82 Z902 82)⟩,⟨Z1158,Z2539,(R Z4024 u23 23),Z1158⟩,⟨Z1528,(R (R Z2883 u55 55) u64 64),Z4109,Z1528⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1943 98),Z3525,(R Z350 u79 79)⟩,⟨Z961,Z2252,Z3906,Z961⟩,⟨Z1217,(R (R Z2642 u119 119) u123 123),(R Z4040 u27 27),Z1217⟩,⟨Z1649,(R (R (R Z2961 u89 89) u123 123) u125 125),Z4144,Z1649⟩⟩,⟨⟨(R Z615 u75 75),Z2019,Z3733,(R Z615 u75 75)⟩,⟨(R u82 Z1009 82),Z2329,Z3938,(R u82 Z1009 82)⟩,⟨(R (R (R (R Z1390 u75 75) u89 89) u95 95) u123 123),Z2697,(R Z4057 u29 29),(R (R (R (R Z1390 u75 75) u89 89) u95 95) u123 123)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3015,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 Z1802 34),Z3217,(R u65 Z118 65)⟩,⟨Z817,Z2103,Z3823,Z817⟩,⟨(R u18 Z1082 18),(R (R Z2456 u47 47) u64 64),Z4008,(R u18 Z1082 18)⟩,⟨Z1440,Z2783,(R Z4078 u32 32),Z1440⟩⟩,⟨⟨Z262,Z1892,Z3328,Z262⟩,⟨(R u82 Z910 82),(R (R Z2219 u75 75) u123 123),Z3873,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z4028 u23 23),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1534,Z2900,Z4117,Z1534⟩⟩,⟨⟨Z388,Z1958,Z3602,Z388⟩,⟨Z966,(R Z2275 u112 112),Z3921,Z966⟩,⟨Z1226,Z2647,(R Z4044 u27 27),Z1226⟩,⟨(R Z1653 u95 95),Z2966,Z4152,(R Z1653 u95 95)⟩⟩,⟨⟨Z652,Z2028,Z3756,Z652⟩,⟨Z1023,Z2341,(R Z3946 u32 32),Z1023⟩,⟨Z1414,(R (R Z2722 u55 55) u61 61),(R Z4061 u29 29),Z1414⟩,⟨(R u98 Z1740 98),(R (R Z3093 u59 59) u64 64),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1763,(R Z3118 u123 123),(R u65 Z25 65)⟩,⟨(R Z666 u79 79),Z2056,Z3762,(R Z666 u79 79)⟩,⟨Z1057,Z2365,(R Z3982 u23 23),Z1057⟩,⟨Z1425,(R (R Z2747 u119 119) u125 125),(R Z4066 u32 32),Z1425⟩⟩,⟨⟨Z175,(R u98 Z1837 98),(R Z3225 u125 125),Z175⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2137 34),Z3830,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1107 82),Z2499,(R (R Z4017 u23 23) u27 27),(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2802,Z4094,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z330,Z1903,Z3458,Z330⟩,⟨Z948,Z2224,Z3879,Z948⟩,⟨(R (R Z1203 u23 23) u32 32),Z2597,(R Z4033 u23 23),(R (R Z1203 u23 23) u32 32)⟩,⟨Z1540,(R Z2910 u119 119),Z4131,Z1540⟩⟩,⟨⟨(R u65 Z441 65),Z1997,Z3641,(R u65 Z441 65)⟩,⟨(R u18 Z985 18),Z2315,Z3927,(R u18 Z985 18)⟩,⟨(R u18 Z1308 18),Z2664,(R Z4049 u27 27),(R u18 Z1308 18)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2994,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1789,(R Z3122 u123 123),(R u65 Z29 65)⟩,⟨Z701,Z2074,Z3774,Z701⟩,⟨Z1064,(R Z2377 u112 112),(R Z3986 u29 29),Z1064⟩,⟨Z1429,Z2753,(R (R Z4070 u32 32) u112 112),Z1429⟩⟩,⟨⟨(R u1 Z201 1),Z1852,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u1 Z201 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2157 98),Z3848,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1119 82),Z2525,(R Z4021 u23 23),(R u82 Z1119 82)⟩,⟨Z1520,Z2878,Z4102,Z1520⟩⟩,⟨⟨Z342,(R u98 Z1936 98),Z3495,Z342⟩,⟨Z952,Z2233,(R Z3901 u27 27),Z952⟩,⟨Z1213,(R (R Z2620 u55 55) u59 59),(R Z4037 u27 27),Z1213⟩,⟨Z1644,Z2946,(R Z4137 u112 112),Z1644⟩⟩,⟨⟨(R u15 (R u11 Z519 11) 15),(R Z2009 u119 119),Z3680,(R u15 (R u11 Z519 11) 15)⟩,⟨(R u82 Z1000 82),(R Z2326 u125 125),Z3933,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2682,(R Z4054 u29 29),(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3001,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1794,(R (R Z3200 u61 61) u64 64),(R (R u65 Z34 65) u66 66)⟩,⟨Z720,Z2097,Z3805,Z720⟩,⟨Z1072,(R u127 Z2422 127),Z3996,Z1072⟩,⟨Z1436,Z2768,(R Z4075 u32 32),Z1436⟩⟩,⟨⟨(R u65 Z237 65),Z1866,(R u127 Z3295 127),(R u65 Z237 65)⟩,⟨(R u82 Z903 82),(R (R Z2191 u47 47) u59 59),Z3861,(R u82 Z903 82)⟩,⟨Z1167,(R u34 (R u18 Z2551 18) 34),(R (R Z4025 u23 23) u112 112),Z1167⟩,⟨Z1529,(R (R Z2884 u55 55) u64 64),Z4110,Z1529⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1948 98),Z3546,(R Z351 u79 79)⟩,⟨Z962,Z2257,(R Z3909 u112 112),Z962⟩,⟨Z1218,(R Z2643 u119 119),(R (R Z4041 u27 27) u112 112),Z1218⟩,⟨Z1650,(R (R Z2963 u89 89) u125 125),Z4146,Z1650⟩⟩,⟨⟨(R Z616 u75 75),Z2020,Z3735,(R Z616 u75 75)⟩,⟨(R u82 Z1010 82),Z2332,(R Z3943 u23 23),(R u82 Z1010 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z2699,(R Z4058 u29 29),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z3017,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1826 98),Z3219,(R u65 Z126 65)⟩,⟨Z820,Z2106,Z3826,Z820⟩,⟨(R u18 Z1087 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4010,(R u18 Z1087 18)⟩,⟨Z1444,Z2787,Z4082,Z1444⟩⟩,⟨⟨Z287,Z1894,Z3335,Z287⟩,⟨(R u82 Z912 82),(R (R Z2220 u75 75) u123 123),Z3874,(R u82 Z912 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z4029 u23 23),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1535,Z2901,Z4122,Z1535⟩⟩,⟨⟨Z402,(R (R Z1979 u47 47) u55 55),Z3613,Z402⟩,⟨Z967,Z2276,(R Z3922 u23 23),Z967⟩,⟨(R (R Z1256 u27 27) u29 29),Z2652,(R Z4045 u27 27),(R (R Z1256 u27 27) u29 29)⟩,⟨(R Z1654 u95 95),Z2977,Z4156,(R Z1654 u95 95)⟩⟩,⟨⟨Z653,Z2031,Z3758,Z653⟩,⟨(R (R Z1044 u23 23) u29 29),Z2343,Z3951,(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z2724 u55 55) u61 61),(R Z4062 u29 29),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1769,(R Z3119 u123 123),(R u65 Z26 65)⟩,⟨Z671,(R Z2063 u112 112),Z3763,Z671⟩,⟨Z1058,Z2374,(R Z3983 u27 27),Z1058⟩,⟨Z1426,(R (R Z2748 u119 119) u125 125),(R Z4067 u32 32),Z1426⟩⟩,⟨⟨Z184,(R u98 Z1839 98),(R Z3226 u125 125),Z184⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2145 98),Z3831,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),Z2511,(R (R Z4018 u23 23) u29 29),(R u82 Z1109 82)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z2804,Z4096,(R (R (R Z1499 u89 89) u95 95) u125 125)⟩⟩,⟨⟨Z332,Z1905,Z3488,Z332⟩,⟨Z949,Z2228,Z3881,Z949⟩,⟨Z1210,(R (R Z2615 u55 55) u59 59),(R (R Z4034 u27 27) u29 29),Z1210⟩,⟨Z1541,Z2912,Z4132,Z1541⟩⟩,⟨⟨(R u65 Z450 65),(R Z2005 u119 119),Z3642,(R u65 Z450 65)⟩,⟨(R u82 Z997 82),(R Z2323 u125 125),Z3929,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z2665,(R (R Z4050 u29 29) u32 32),(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2995,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1790,Z3177,(R u65 Z30 65)⟩,⟨Z707,Z2076,Z3784,Z707⟩,⟨Z1065,(R Z2378 u112 112),(R Z3987 u32 32),Z1065⟩,⟨Z1430,Z2755,(R Z4072 u32 32),Z1430⟩⟩,⟨⟨(R u65 Z231 65),Z1855,(R u127 Z3291 127),(R u65 Z231 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2158 98),Z3858,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),Z2537,(R Z4022 u23 23),(R u82 Z1120 82)⟩,⟨(R (R Z1521 u29 29) u32 32),(R (R Z2880 u55 55) u64 64),Z4104,(R (R Z1521 u29 29) u32 32)⟩⟩,⟨⟨Z345,(R u98 Z1937 98),Z3496,Z345⟩,⟨Z953,Z2235,(R Z3902 u29 29),Z953⟩,⟨Z1215,Z2636,(R Z4038 u27 27),Z1215⟩,⟨Z1645,(R (R Z2959 u123 123) u125 125),(R Z4139 u112 112),Z1645⟩⟩,⟨⟨Z565,(R Z2010 u119 119),Z3686,Z565⟩,⟨(R u82 Z1007 82),(R Z2327 u125 125),Z3934,(R u82 Z1007 82)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u95 95),Z2691,(R Z4055 u29 29),(R (R (R Z1388 u75 75) u89 89) u95 95)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3004,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z1795,(R (R Z3201 u61 61) u64 64),(R u11 (R u1 Z103 1) 11)⟩,⟨Z722,Z2100,Z3806,Z722⟩,⟨Z1076,(R u127 Z2425 127),Z3998,Z1076⟩,⟨Z1437,Z2781,(R Z4076 u32 32),Z1437⟩⟩,⟨⟨(R u65 Z238 65),Z1875,(R u127 Z3297 127),(R u65 Z238 65)⟩,⟨(R u82 Z906 82),Z2197,Z3866,(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),(R u34 (R u18 Z2557 18) 34),(R Z4026 u23 23),(R Z1176 u95 95)⟩,⟨Z1530,Z2896,Z4113,Z1530⟩⟩,⟨⟨Z353,(R u98 Z1949 98),Z3553,Z353⟩,⟨Z963,Z2259,Z3911,Z963⟩,⟨Z1222,(R (R Z2645 u119 119) u123 123),(R Z4042 u27 27),Z1222⟩,⟨Z1651,(R (R (R Z2964 u89 89) u123 123) u125 125),Z4148,Z1651⟩⟩,⟨⟨Z650,Z2021,Z3738,Z650⟩,⟨(R u82 Z1011 82),Z2333,(R Z3944 u27 27),(R u82 Z1011 82)⟩,⟨(R (R (R (R Z1393 u75 75) u89 89) u95 95) u123 123),Z2700,(R Z4059 u29 29),(R (R (R (R Z1393 u75 75) u89 89) u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z3085,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1828 98),Z3220,(R u65 Z127 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z2109,Z3827,(R (R Z825 u79 79) u112 112)⟩,⟨(R u18 Z1093 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z4012,(R u18 Z1093 18)⟩,⟨Z1446,Z2789,Z4084,Z1446⟩⟩,⟨⟨(R Z296 u66 66),Z1898,Z3341,(R Z296 u66 66)⟩,⟨(R u82 Z914 82),(R (R Z2221 u75 75) u123 123),Z3875,(R u82 Z914 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),(R Z4030 u23 23),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1536,(R Z2907 u119 119),(R Z4124 u112 112),Z1536⟩⟩,⟨⟨Z404,(R (R (R Z1982 u7 7) u47 47) u55 55),Z3620,Z404⟩,⟨Z970,(R (R (R Z2299 u13 13) u47 47) u61 61),(R Z3923 u27 27),Z970⟩,⟨Z1288,Z2653,(R Z4046 u27 27),Z1288⟩,⟨(R Z1655 u95 95),Z2978,Z4163,(R Z1655 u95 95)⟩⟩,⟨⟨Z654,Z2040,Z3759,Z654⟩,⟨Z1051,Z2345,Z3954,Z1051⟩,⟨Z1421,(R (R Z2726 u55 55) u61 61),(R Z4063 u29 29),Z1421⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R Z3096 u59 59) u64 64),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1779,(R Z3120 u123 123),(R u65 Z27 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z2064,Z3765,(R (R Z694 u13 13) u16 16)⟩,⟨Z1059,Z2375,(R Z3984 u27 27),Z1059⟩,⟨Z1427,(R (R Z2750 u119 119) u125 125),(R Z4068 u32 32),Z1427⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1840 98),(R Z3227 u125 125),(R Z191 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2148 98),Z3832,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),Z2512,(R (R Z4019 u23 23) u32 32),(R u82 Z1113 82)⟩,⟨Z1500,Z2805,Z4098,Z1500⟩⟩,⟨⟨Z333,(R u34 Z1912 34),Z3489,Z333⟩,⟨Z950,Z2229,Z3899,Z950⟩,⟨Z1211,(R (R Z2616 u55 55) u59 59),(R (R Z4035 u27 27) u32 32),Z1211⟩,⟨Z1542,(R (R Z2933 u59 59) u61 61),(R Z4134 u112 112),Z1542⟩⟩,⟨⟨Z459,(R Z2007 u119 119),Z3661,Z459⟩,⟨(R u82 Z998 82),Z2324,Z3930,(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),Z2678,(R Z4052 u29 29),(R u82 Z1328 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2997,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1791,(R (R Z3198 u61 61) u64 64),(R u65 Z31 65)⟩,⟨Z713,Z2093,Z3789,Z713⟩,⟨Z1069,(R Z2379 u112 112),(R Z3988 u32 32),Z1069⟩,⟨Z1432,Z2762,(R Z4073 u32 32),Z1432⟩⟩,⟨⟨(R u65 Z232 65),Z1860,(R u127 Z3292 127),(R u65 Z232 65)⟩,⟨(R u82 Z901 82),(R u98 Z2160 98),Z3859,(R u82 Z901 82)⟩,⟨Z1156,Z2538,(R Z4023 u23 23),Z1156⟩,⟨Z1527,(R (R Z2881 u55 55) u64 64),(R Z4105 u112 112),Z1527⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1942 98),Z3517,(R Z348 u79 79)⟩,⟨Z960,Z2242,Z3905,Z960⟩,⟨Z1216,(R (R Z2641 u119 119) u123 123),(R Z4039 u27 27),Z1216⟩,⟨Z1646,(R (R (R Z2960 u89 89) u123 123) u125 125),Z4142,Z1646⟩⟩,⟨⟨(R Z612 u75 75),Z2011,Z3716,(R Z612 u75 75)⟩,⟨(R u82 Z1008 82),(R Z2328 u125 125),Z3936,(R u82 Z1008 82)⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),Z2696,(R (R Z4056 u29 29) u112 112),(R (R (R Z1389 u89 89) u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3013,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1796,Z3215,(R u65 Z117 65)⟩,⟨Z815,Z2102,Z3808,Z815⟩,⟨(R u18 Z1081 18),(R (R Z2430 u79 79) u112 112),Z4006,(R u18 Z1081 18)⟩,⟨Z1438,Z2782,(R Z4077 u32 32),Z1438⟩⟩,⟨⟨(R u65 Z239 65),Z1888,(R u127 Z3299 127),(R u65 Z239 65)⟩,⟨(R u82 Z907 82),Z2207,Z3868,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),(R Z4027 u23 23),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1533,Z2897,(R Z4115 u112 112),Z1533⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u98 Z1950 98),Z3582,(R (R Z377 u7 7) u16 16)⟩,⟨Z964,Z2265,Z3914,Z964⟩,⟨Z1223,(R (R Z2646 u119 119) u123 123),(R Z4043 u27 27),Z1223⟩,⟨Z1652,Z2965,Z4150,Z1652⟩⟩,⟨⟨Z651,Z2025,Z3741,Z651⟩,⟨(R u82 Z1012 82),Z2339,(R Z3945 u29 29),(R u82 Z1012 82)⟩,⟨Z1394,(R (R Z2721 u55 55) u61 61),(R Z4060 u29 29),Z1394⟩,⟨(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1829 98),Z3222,(R u65 Z130 65)⟩,⟨(R (R Z826 u79 79) u112 112),Z2112,Z3828,(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1095 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z4014,(R u18 Z1095 18)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z2794,Z4090,(R (R (R Z1495 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R Z298 u66 66),Z1900,Z3395,(R Z298 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2222 u75 75) u123 123),Z3877,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,(R u98 (R u82 Z2587 82) 98),(R Z4031 u23 23),Z1182⟩,⟨Z1538,(R Z2908 u119 119),Z4128,Z1538⟩⟩,⟨⟨Z405,(R (R (R Z1983 u7 7) u47 47) u55 55),Z3632,Z405⟩,⟨(R u18 Z981 18),(R (R (R Z2300 u13 13) u47 47) u61 61),(R Z3924 u29 29),(R u18 Z981 18)⟩,⟨(R u18 Z1290 18),Z2655,(R Z4047 u27 27),(R u18 Z1290 18)⟩,⟨(R Z1656 u95 95),Z2989,(R Z1656 u95 95),(R Z1656 u95 95)⟩⟩,⟨⟨Z663,Z2043,Z3760,Z663⟩,⟨Z1052,Z2361,Z3960,Z1052⟩,⟨Z1423,Z2732,(R Z4064 u29 29),Z1423⟩,⟨Z1746,Z3112,Z1746,Z1746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
