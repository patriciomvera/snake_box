import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2076487 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564270217) (lf 141838208024582) (lf 141838208024582)) (node (lf 2066179465188917542920) (lf 127558852821190) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 1433647) (lf 16712114419) (lf 1433647) (lf 1433647)) (node (lf 16711622839) (lf 100065759117336) (lf 16711622839) (lf 16711622839))) (node (node (lf 109960827576454) (lf 132505178546321) (lf 109960827576454) (lf 109960827576454)) (node (lf 33537051025429) (lf 4501501008774590709802) (lf 33537051025429) (lf 33537051025429)) (node (lf 106114751783057) (lf 4722911483302723125304) (lf 106114751783057) (lf 106114751783057)) (node (lf 103366643826842) (lf 102266795671606) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11745222791) (lf 16443416725) (lf 11745222791) (lf 11745222791)) (node (lf 35736342700049) (lf 7584211051) (lf 35736342700049) (lf 35736342700049)) (node (lf 133603213631667) (lf 2072701) (lf 133603213631667) (lf 133603213631667)) (node (lf 4362592315) (lf 136352327729216) (lf 4362592315) (lf 4362592315))) (node (node (lf 15944596496403) (lf 139103053652125) (lf 15944596496403) (lf 15944596496403)) (node (lf 127005875364007) (lf 132506990739632) (lf 127005875364007) (lf 127005875364007)) (node (lf 4353710854812276670486) (lf 8658067577) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 178126521466952))) (node (node (node (lf 9799024774) (lf 13691871370) (lf 9799024774) (lf 9799024774)) (node (lf 7969822190145161576596) (lf 1908841) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318524510375) (lf 16712114389) (lf 97318524510375) (lf 97318524510375)) (node (lf 12953526425) (lf 136349643374616) (lf 12953526425) (lf 12953526425))) (node (node (lf 11476885643) (lf 696403) (lf 11476885643) (lf 11476885643)) (node (lf 8117414157133615939732) (lf 129207784521898) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105564995960976) (lf 136904835801273) (lf 105564995960976) (lf 105564995960976)) (node (lf 35738222026781) (lf 128655075131446) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7674638256168252850316) (lf 1777753) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 10805780625) (lf 7449960495) (lf 10805780625) (lf 10805780625)) (node (lf 1548467) (lf 139104597410012) (lf 1548467) (lf 1548467)) (node (lf 4228341807) (lf 1966192) (lf 4228341807) (lf 4228341807))) (node (node (lf 954848893111279762) (lf 138553297830044) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 126455515504774) (lf 4501537042520552914994) (lf 126455515504774) (lf 126455515504774)) (node (lf 100617327796375) (lf 8658034753) (lf 100617327796375) (lf 100617327796375)) (lf 14228750536))) (node (node (node (lf 11208351879) (lf 14832771277) (lf 11208351879) (lf 11208351879)) (node (lf 1946378251) (lf 136905372803303) (lf 1946378251) (lf 1946378251)) (node (lf 96768768688270) (lf 8121147447) (lf 96768768688270) (lf 96768768688270)) (node (lf 1116998273120780440) (lf 1277980) (lf 1116998273120780440) (lf 1116998273120780440))) (node (node (lf 112710479126669) (lf 16242073746) (lf 112710479126669) (lf 112710479126669)) (node (lf 1319063) (lf 68727060930605) (lf 1319063) (lf 1319063)) (node (lf 32439284424723) (lf 136904768684216) (lf 32439284424723) (lf 32439284424723)) (node (lf 12953559227) (lf 138550679928886) (lf 12953559227) (lf 12953559227))) (node (node (lf 10134659219) (lf 119311240331416) (lf 10134659219) (lf 10134659219)) (node (lf 106113677893777) (lf 1974385) (lf 106113677893777) (lf 106113677893777)) (node (lf 2007225) (lf 1056891) (lf 2007225) (lf 2007225)) (node (lf 4722659250934311682080) (lf 131956831289446) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 10268893331) (lf 15705358563) (lf 10268893331) (lf 10268893331)) (node (lf 58827831894059) (lf 134156727894226) (lf 58827831894059) (lf 58827831894059)) (node (lf 100617260679318) (lf 3293443) (lf 100617260679318) (lf 100617260679318)) (lf 14027399367))) (node (node (node (lf 13356032135) (lf 60478508810254) (lf 13356032135) (lf 13356032135)) (node (lf 12550643867) (lf 131957033582792) (lf 12550643867) (lf 12550643867)) (node (lf 35737416622097) (lf 974951) (lf 35737416622097) (lf 35737416622097)) (node (lf 4501284809600976371738) (lf 1425454) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 96216999387275) (lf 14832836821) (lf 96216999387275) (lf 96216999387275)) (node (lf 1237135) (lf 139104396091597) (lf 1237135) (lf 1237135)) (node (lf 16308953267) (lf 1007731) (lf 16308953267) (lf 16308953267)) (node (lf 12953559197) (lf 133053390143546) (lf 12953559197) (lf 12953559197))) (node (node (lf 14161207443) (lf 67075712827418) (lf 14161207443) (lf 14161207443)) (node (lf 30239724216359) (lf 132507057856721) (lf 30239724216359) (lf 30239724216359)) (node (lf 1499191) (lf 1007679) (lf 1499191) (lf 1499191)) (node (lf 106115490054320) (lf 136355146301546) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12282159251) (lf 4353927054535982596134) (lf 12282159251) (lf 12282159251)) (node (lf 129205167022219) (lf 133605831098546) (lf 129205167022219) (lf 129205167022219)) (node (lf 66524279136281) (lf 3326245) (lf 66524279136281) (lf 66524279136281)) (lf 14564335817)))) (node (node (node (node (lf 1138823) (lf 15638012041) (lf 1138823) (lf 1138823)) (node (lf 119307817394327) (lf 127558852821158) (lf 119307817394327) (lf 119307817394327)) (node (lf 4058562945784431853606) (lf 16980549875) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 106115288719513) (lf 105563317338136) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 109961364447366) (lf 131955422757064) (lf 109961364447366) (lf 109961364447366)) (node (lf 121506840682651) (lf 130307900334251) (lf 121506840682651) (lf 121506840682651)) (node (lf 132504104607919) (lf 136905641238745) (lf 132504104607919) (lf 132504104607919)) (node (lf 103366643761306) (lf 105565330604086) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 97316510998665) (lf 64877092290630) (lf 97316510998665) (lf 97316510998665)) (node (lf 10805813401) (lf 7584211047) (lf 10805813401) (lf 10805813401)) (node (lf 133602945163411) (lf 4722929499901061201980) (lf 133602945163411) (lf 133602945163411)) (node (lf 4362592311) (lf 138551351017536) (lf 4362592311) (lf 4362592311))) (node (node (lf 86321931657363) (lf 138553297895628) (lf 86321931657363) (lf 86321931657363)) (node (lf 127005338427527) (lf 132506990543024) (lf 127005338427527) (lf 127005338427527)) (node (lf 101717107957927) (lf 8658067569) (lf 101717107957927) (lf 101717107957927)) (lf 1679561))) (node (node (node (lf 11208302727) (lf 14027432139) (lf 11208302727) (lf 11208302727)) (node (lf 7969822190145161576584) (lf 66528037642343) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318524510351) (lf 8121147507) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711688377) (lf 95667980976156) (lf 16711688377) (lf 16711688377))) (node (node (lf 13624369291) (lf 942163) (lf 13624369291) (lf 13624369291)) (node (lf 10805797007) (lf 1941613) (lf 10805797007) (lf 10805797007)) (node (lf 131953275027600) (lf 136905574121688) (lf 131953275027600) (lf 131953275027600)) (node (lf 68723839311931) (lf 131953610063926) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7674638256168252850312) (lf 8120901657) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953329817) (lf 909415) (lf 12953329817) (lf 12953329817)) (node (lf 1466517) (lf 139104597409980) (lf 1466517) (lf 1466517)) (node (lf 4228309039) (lf 1982578) (lf 4228309039) (lf 4228309039))) (node (node (lf 1237015) (lf 1859683) (lf 1237015) (lf 1237015)) (node (lf 1400875) (lf 4501537041969656250418) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 8657969217) (lf 101167352135846) (lf 101167352135846)) (lf 1630279))) (node (node (node (lf 13355835527) (lf 15906513101) (lf 13355835527) (lf 13355835527)) (node (lf 3959660571) (lf 132506789404873) (lf 3959660571) (lf 3959660571)) (node (lf 96768768655502) (lf 7986896999) (lf 96768768655502) (lf 96768768655502)) (node (lf 1531963) (lf 100067235512366) (lf 1531963) (lf 1531963))) (node (node (lf 112160656171146) (lf 14564368595) (lf 112160656171146) (lf 112160656171146)) (node (lf 1319055) (lf 139104396091627) (lf 1319055) (lf 1319055)) (node (lf 63225878470707) (lf 8389615731) (lf 63225878470707) (lf 63225878470707)) (node (lf 139101174472891) (lf 105565599039546) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10403094675) (lf 67076383981642) (lf 10403094675) (lf 10403094675)) (node (lf 864779649611399312) (lf 4722875450107926216752) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1548437) (lf 1056887) (lf 1548437) (lf 1548437)) (node (lf 4722659250934043246624) (lf 138553901154406) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 10268893319) (lf 16242229475) (lf 10268893319) (lf 10268893319)) (node (lf 102816082649227) (lf 134156727894194) (lf 102816082649227) (lf 102816082649227)) (node (lf 1515577) (lf 3350935) (lf 1515577) (lf 1515577)) (lf 14564270279))) (node (node (node (lf 13745036271623) (lf 1712209) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550627475) (lf 136355080093896) (lf 12550627475) (lf 12550627475)) (node (lf 62126769446959) (lf 974903) (lf 62126769446959) (lf 62126769446959)) (node (lf 103916399583387) (lf 126455514972206) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 96216999387271) (lf 16443449557) (lf 96216999387271) (lf 96216999387271)) (node (lf 87971266216078) (lf 131957302051020) (lf 87971266216078) (lf 87971266216078)) (node (lf 12550824083) (lf 8255332411) (lf 12550824083) (lf 12550824083)) (node (lf 16980123837) (lf 138550948364346) (lf 16980123837) (lf 16980123837))) (node (node (lf 12013756563) (lf 1810525) (lf 12013756563) (lf 12013756563)) (node (lf 30239724199943) (lf 132507057856689) (lf 30239724199943) (lf 30239724199943)) (node (lf 4353710855362368127014) (lf 974911) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 106115490054304) (lf 138554169589866) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 12282159239) (lf 4353927054535982366758) (lf 12282159239) (lf 12282159239)) (node (lf 102266259726474) (lf 68727597867123) (lf 102266259726474) (lf 102266259726474)) (node (lf 66524816023577) (lf 3342661) (lf 66524816023577) (lf 66524816023577)) (lf 15638077641)))) (node (node (node (node (lf 1204359) (lf 1663051) (lf 1204359) (lf 1204359)) (node (lf 6789122479188201341064) (lf 127558852591782) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4058562945784431853582) (lf 139104933028053) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 136902151184567) (lf 1245208) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10403045515) (lf 114912656949392) (lf 10403045515) (lf 10403045515)) (node (lf 121506572230797) (lf 129758144512202) (lf 121506572230797) (lf 121506572230797)) (node (lf 132503030849681) (lf 136905641238713) (lf 132503030849681) (lf 132503030849681)) (node (lf 102816283967642) (lf 1490998) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 6493974569610265067656) (lf 64877092290582) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 10805813393) (lf 925807) (lf 10805813393) (lf 10805813393)) (node (lf 133603213598867) (lf 4722929499900524331068) (lf 133603213598867) (lf 133603213598867)) (node (lf 4362592303) (lf 1884262) (lf 4362592303) (lf 4362592303))) (node (node (lf 10268876947) (lf 121510263619740) (lf 10268876947) (lf 10268876947)) (node (lf 127005875298439) (lf 132506722107568) (lf 127005875298439) (lf 127005875298439)) (node (lf 101717107957911) (lf 8658067521) (lf 101717107957911) (lf 101717107957911)) (lf 1745097))) (node (node (node (lf 13355786375) (lf 14832738507) (lf 13355786375) (lf 13355786375)) (node (lf 7969822190145161560200) (lf 66528037642313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96218744414351) (lf 8121147495) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711622809) (lf 100066027552796) (lf 16711622809) (lf 16711622809))) (node (node (lf 13624500363) (lf 679955) (lf 13624500363) (lf 13624500363)) (node (lf 1319067) (lf 68727060930667) (lf 1319067) (lf 1319067)) (node (lf 131954281685136) (lf 136905574121656) (lf 131954281685136) (lf 131954281685136)) (node (lf 68723839311901) (lf 133053121708086) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 5570256915) (lf 136903762026649) (lf 5570256915) (lf 5570256915)) (node (lf 12953329809) (lf 7449927727) (lf 12953329809) (lf 12953329809)) (node (lf 2007219) (lf 139104597278908) (lf 2007219) (lf 2007219)) (node (lf 4722659250934311747632) (lf 2031736) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 30238247673863) (lf 63229100089443) (lf 30238247673863) (lf 30238247673863)) (node (lf 32438747504683) (lf 134706483585203) (lf 32438747504683) (lf 32438747504683)) (node (lf 101167352135830) (lf 3162371) (lf 101167352135830) (lf 101167352135830)) (lf 843847))) (node (node (node (lf 11208417415) (lf 14027432077) (lf 11208417415) (lf 11208417415)) (node (lf 10537361555) (lf 136904835915977) (lf 10537361555) (lf 10537361555)) (node (lf 96218677297294) (lf 974963) (lf 96218677297294) (lf 96218677297294)) (node (lf 4501284810151336230954) (lf 102266258800686) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 1171471) (lf 14832804051) (lf 1171471) (lf 1171471)) (node (lf 1269911) (lf 132507057873101) (lf 1269911) (lf 1269911)) (node (lf 12550856883) (lf 1024123) (lf 12550856883) (lf 12550856883)) (node (lf 12685107357) (lf 1523770) (lf 12685107357) (lf 12685107357))) (node (node (lf 10403111059) (lf 67076383981594) (lf 10403111059) (lf 10403111059)) (node (lf 19596148776) (lf 4722875450107926020144) (lf 19596148776) (lf 19596148776)) (node (lf 2007229) (lf 1056879) (lf 2007229) (lf 2007229)) (node (lf 106115557171377) (lf 131957099724906) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 12282175639) (lf 16242262243) (lf 12282175639) (lf 12282175639)) (node (lf 129205167055019) (lf 134156727763122) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953558553) (lf 3178789) (lf 35737953558553) (lf 35737953558553)) (lf 15638012103))) (node (node (node (lf 84122371432583) (lf 7583965201) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550627467) (lf 136355549880520) (lf 12550627467) (lf 12550627467)) (node (lf 62125695688721) (lf 2039929) (lf 62125695688721) (lf 62125695688721)) (node (lf 102816351084699) (lf 128654538260526) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11745239183) (lf 16443482325) (lf 11745239183) (lf 11745239183)) (node (lf 1318945) (lf 138554371817676) (lf 1318945) (lf 1318945)) (node (lf 16308986035) (lf 1007723) (lf 16308986035) (lf 16308986035)) (node (lf 139101174472861) (lf 1572928) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14161240211) (lf 8389369885) (lf 14161240211) (lf 14161240211)) (node (lf 56628540203047) (lf 132506789224625) (lf 56628540203047) (lf 56628540203047)) (node (lf 4353710855362368126998) (lf 909375) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 106115489988768) (lf 136355683172466) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 819738705199775878) (lf 4353927053985891008550) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 128654538793098) (lf 139104933028083) (lf 128654538793098) (lf 128654538793098)) (node (lf 12953526455) (lf 3318163) (lf 12953526455) (lf 12953526455)) (lf 14027399305)))) (node (node (node (node (lf 1204363) (lf 876619) (lf 1204363) (lf 1204363)) (node (lf 7969714099905612644488) (lf 127008761233574) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4058562945784431820814) (lf 16980582645) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 136901614297241) (lf 131951596797976) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476787339) (lf 1728595) (lf 11476787339) (lf 11476787339)) (node (lf 8117288054694580748428) (lf 129758144512170) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 132504104607889) (lf 136905641107641) (lf 132504104607889) (lf 132504104607889)) (node (lf 1548349) (lf 126456051843126) (lf 1548349) (lf 1548349))) (node (node (lf 7674566190327676371080) (lf 64877092192278) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953329821) (lf 909419) (lf 12953329821) (lf 12953329821)) (node (lf 1515699) (lf 139104664527069) (lf 1515699) (lf 1515699)) (node (lf 4228341815) (lf 1917034) (lf 4228341815) (lf 4228341815))) (node (node (lf 10537345173) (lf 138553297895580) (lf 10537345173) (lf 10537345173)) (node (lf 100067236438150) (lf 1990771) (lf 100067236438150) (lf 100067236438150)) (node (lf 101717107859607) (lf 8658034801) (lf 101717107859607) (lf 101717107859607)) (lf 1745101))) (node (node (node (lf 10134610055) (lf 15906480331) (lf 10134610055) (lf 10134610055)) (node (lf 1269787) (lf 66528037642281) (lf 1269787) (lf 1269787)) (node (lf 96768768688294) (lf 991351) (lf 96768768688294) (lf 96768768688294)) (node (lf 136902151184537) (lf 105563585773596) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 7453250302387237781643) (lf 14228807826) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10805764239) (lf 68727060930637) (lf 10805764239) (lf 10805764239)) (node (lf 1466419) (lf 136905573990584) (lf 1466419) (lf 1466419)) (node (lf 68723570745373) (lf 136351656640566) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 3025491222364862709779) (lf 136903761928345) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 106113677893785) (lf 909359) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548473) (lf 139104060407996) (lf 1548473) (lf 1548473)) (node (lf 4722659250934311747616) (lf 2064508) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 3691192343) (lf 133606435250403) (lf 3691192343) (lf 3691192343)) (node (lf 32438747488267) (lf 133605898215603) (lf 32438747488267) (lf 32438747488267)) (node (lf 101167352037526) (lf 3187075) (lf 101167352037526) (lf 101167352037526)) (lf 13423403142))) (node (node (node (lf 13355901063) (lf 15906611405) (lf 13355901063) (lf 13355901063)) (node (lf 10537361547) (lf 136905372803273) (lf 10537361547) (lf 10537361547)) (node (lf 1450033) (lf 7986896951) (lf 1450033) (lf 1450033)) (node (lf 4501284810151336230938) (lf 105564793733166) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 3154255887) (lf 16443416787) (lf 3154255887) (lf 3154255887)) (node (lf 1269903) (lf 139104127639757) (lf 1269903) (lf 1269903)) (node (lf 12282388627) (lf 8389615675) (lf 12282388627) (lf 12282388627)) (node (lf 16980091067) (lf 128655343566906) (lf 16980091067) (lf 16980091067))) (node (node (lf 12013723795) (lf 67076383916058) (lf 12013723795) (lf 12013723795)) (node (lf 1368103) (lf 4722875450107657584688) (lf 1368103) (lf 1368103)) (node (lf 1098981675520901268) (lf 1056831) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 106115557105825) (lf 133056611369066) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 100615582834823) (lf 1892455) (lf 100615582834823) (lf 100615582834823)) (node (lf 129204361715851) (lf 1099011914909499570) (lf 129204361715851) (lf 129204361715851)) (node (lf 66524816023607) (lf 3309861) (lf 66524816023607) (lf 66524816023607)) (lf 13490512009))) (node (node (node (lf 110510650499207) (lf 132505178579089) (lf 110510650499207) (lf 110510650499207)) (node (lf 837755303000948874) (lf 4501501009324950503466) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 62125695639569) (lf 4722911483303528431672) (lf 62125695639569) (lf 62125695639569)) (node (lf 103366643826858) (lf 133052584837166) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11745222795) (lf 14832803989) (lf 11745222795) (lf 11745222795)) (node (lf 35736342732817) (lf 138554573168844) (lf 35736342732817) (lf 35736342732817)) (node (lf 102816619585683) (lf 1007675) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980091037) (lf 126456722931776) (lf 16980091037) (lf 16980091037))) (node (node (lf 14161436819) (lf 139103053717661) (lf 14161436819) (lf 14161436819)) (node (lf 100617059360903) (lf 132506990739664) (lf 100617059360903) (lf 100617059360903)) (node (lf 4353710855362368028694) (lf 576527830432464958) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 106115221553312) (lf 138555109113976) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 1253401) (lf 128108608643239) (lf 1253401) (lf 1253401)) (node (lf 128655344099466) (lf 136905641320661) (lf 128655344099466) (lf 128655344099466)) (node (lf 12416639129) (lf 1179664) (lf 12416639129) (lf 12416639129)) (lf 15638143177)))))
set_option maxRecDepth 65536 in
private def p2076487 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4761bf811d0731 0x74a1f0c1f903d1 0x37413e43e38232 0xf1414583cc87cb) (w 0xfa6137828087cf 0xe4e0e281c30725 0x4521f5c33f06bd 0x37408143ed81ea)) (q (w 0xfc60e4839687df 0xfce0e081c30741 0xfd6187831b075d 0xe521fbc0f10209) (w 0x221cac1c50382 0x2c01143f9828a 0xff615982de87f7 0x7421ffc2fd05e9))) (q (q (w 0xcd41dd41d18382 0x100e1b283ce8803 0x254202c0970011 0x7841b9837a880f) (w 0x3840b841e186f2 0xef40bb83cc86e7 0xc3c1e64379874a 0xd0e199834286f7)) (q (w 0xe5a204c2fd065d 0x70c1d243978396 0x48c0ec440b877a 0x103e13782a6881b) (w 0xf32208c3610799 0xae4171441386ce 0xef41b483cc882b 0x105e0a4816a86d3)))) (q (q (q (w 0x106619e833f076d 0xa1220bc0e1082d 0x38408a441b81c2 0x107e199835e883b) (w 0xf22210c0f30221 0x4fc0b644238826 0x7e40ff82e4884b 0xe4412e83ce83f3)) (q (w 0x10a610982be884f 0x73a215c2fb063d 0x4cc0cb442d835a 0x10c6002809e885f) (w 0x10ce0a3814f0341 0x820b0c13302c1 0x21404482018402 0xdbc1b68000886b))) (q (q (w 0x1ec03c800886db 0x7640d3834486df 0xba617d82e8886f 0xe220afc0d702bd) (w 0xc7a1c4c17502ee 0xac154431f82f2 0x32c1c2402b8052 0x5641bc81790873)) (q (w 0x5dc0e94159879a 0x10ee15982a682ef 0x56a0e7c1a9039d 0x5541a4415b8266) (w 0x1bc1c2443d869e 0x11060d9834c887f 0xf02081c0f10205 0xab416a444382f2))))) (q (q (q (q (w 0xa6e14d82de888b 0xcc2223c1f303d1 0x9e2224c32b02a2 0xb4a225c28901ba) (w 0x3dc08a42d38516 0x77c0a781dc889b 0x11460a08170889f 0x692229c28b05ad)) (q (w 0x78406a44558282 0x115e10e82d483c3 0x9a222cc1f303dd 0xbc2133c26703ce) (w 0x6a40e84269847a 0x116e0a082f883a3 0x95209bc13702d9 0x117e19f845d8456))) (q (q (w 0x7c60fd81f10509 0x10b2230c14f065d 0x7dc011442d86ca 0xa44172400d801a) (w 0x118e10382a083ef 0x11960a68155033d 0xbe2233c2cf06bd 0xbca234c2f1029a)) (q (w 0x1bc123446b8272 0x11be06480ba88db 0xcba236c24b08d9 0x6f40ed4471828e) (w 0x11d6165835e88e7 0xd7a23bc13905e9 0xcd41af4479866e 0xc7e125831e88f7)))) (q (q (q (w 0x11f600c801702dd 0x5ac0b6801501d1 0x1206137846888ff 0xcba121c1ed0485) (w 0x1640b644838316 0x11ae180846a890b 0x7ba230c4610699 0xa04243c2830032)) (q (w 0x122e14e82808913 0xd22246c2910655 0xc0423b448f85fa 0xcfc049825688ef) (w 0xa9401682088923 0xa4416f4493854e 0x5b400a816a892b 0x12660c2832e892f))) (q (q (w 0x105a226c03f0899 0xcd412941d583aa 0x107e1b2841e882f 0x224dc31b06bd) (w 0xdd406a400186e2 0x3561bb80d486e3 0x8ba000c37d0001 0xcf41af437580be)) (q (w 0xdf601480fc86ef 0x96207ec0fd0349 0x8d41344259840e 0xbcc11b82f884d3) (w 0x12761638376846f 0x8ba17fc2ff0919 0x1e40b6449f80b2 0x81c20b44a18286)))))) (q (q (q (q (q (w 0x9560498254882f 0xd7a251c33906bd 0x4400444a5858a 0x10ae185842a894f) (w 0xd7a121c22b0485 0xabc0f044a98676 0xce412941e18562 0xac610682a4855f)) (q (w 0x97e12f826103d1 0xbca130c2b30879 0x7d414144ab8606 0x5240d141f5850e) (w 0xdf40d044ad834a 0x12be0a0816a86fb 0x39a258c18503b1 0x6614182810032))) (q (q (w 0x7ce14081f30911 0x93e127824d03d1 0xf82259c18f03bd 0x11221f0c2390422) (w 0x60419644b5852e 0x6dc1a644b7860e 0xa4422444b9860e 0x12f60c0832e8977)) (q (w 0x12fe0da81350341 0x22260c27f02dd 0xca426044c3827e 0x130600b84588653) (w 0x90a262c08f0175 0xc0425e42438626 0x131e0a081a0897b 0x1326180813d05e9)))) (q (q (q (w 0xd32265c14f0695 0xdd417944cd829e 0xad40f4437585e2 0xc26184832e856b) (w 0x62074c29101d1 0xd0a267c331030e 0x794132434385f6 0x134e06881da89a3)) (q (w 0x77226ac18503b5 0x7ac12344d7818e 0x133e14884ce848f 0x91226cc12f05d5) (w 0x6ec0ed44db8456 0x137e183834c89bb 0xcaa270c3070695 0x117a195c34907c2))) (q (q (w 0x8ac129445f8126 0x1396181834a89c7 0xb7a157c22b055d 0xcb2273c1e9042e) (w 0x31c0ed44e982aa 0x9e6135827889d7 0x13b60ed8155065d 0x68a245c26f0915)) (q (w 0x5ec1d744ef81e6 0xebe07a81a482f7 0x786146828f03c1 0x692146c2c10889) (w 0x87c20a428f81f2 0xc4e18984a88583 0xbc220ac22f05e9 0x44a222c23b0466))))) (q (q (q (q (w 0x3d40d144a98076 0x9fc16e811289e3 0x13ce119822e85bb 0x45227ac1490699) (w 0x49408944f781fe 0x127e119849e89f3 0x2227dc13d033d 0x82227ec09d0136)) (q (w 0x13fe15482a7041e 0x14060dc818903b5 0x76a281c1450341 0x3402345058372) (w 0x4f418082f2801b 0x142606681de8a0f 0x142e0d1805b033d 0x95a26dc31509b5))) (q (q (w 0x57c1434257840e 0x14361f382d682bf 0x22287c4d902e1 0x9b413e451180ae) (w 0x144e07984ac84fb 0x34a28ac0e102dd 0x3c41e340d38246 0x74605f81d081e3)) (q (w 0x3c41da45178722 0xd2c10b826481e3 0x37413d4519869a 0x146e01b810684f7) (w 0x460088013050d 0x4e001800700f9 0x5bc0b5807b0a21 0x147e17a83ca8a3b)))) (q (q (q (w 0xb7a15ac1f90569 0xbf41ba42df852e 0xbf41798471088a 0xa9c10782a88a43) (w 0x148e1b18478841f 0xe8a292c44506e9 0xbca1c9c393072e 0x129a1cbc52508e2)) (q (w 0x96088810f004a 0xa32238c09d0345 0x10400444a7843a 0xb9410982bc8a4b) (w 0xfc292452785c2 0xfc61f883b28a53 0xa0a295c1f503dd 0x53c0cf452d84de))) (q (q (w 0x8ac12c452f828e 0x2b40d0425986b2 0x14c60a3814f06b3 0x102a299c235045d) (w 0xfc229ac17f0312 0x71c1d14395872a 0xb821d9c3f30766 0x66c0ee43f18566)) (q (w 0xe640e583a487e7 0x14e617e834a8a6f 0x11402582150065 0xd741ab82d6842b) (w 0x14f60d881da8a77 0x62c29e453f8312 0x15060c581de8a7b 0x3d410bc2170575))))))) (q (q (q (q (q (q (w 0x14bc15dc34d0696 0x51c0cf454382a2 0x151e0d9854583b6 0x6822a4c1b7033d) (w 0x144a2a5c1db028e 0x6c40d0454d813a 0x153e04d80bb00ae 0x68e0ee810b0345)) (q (w 0x152a2a8c0f509fd 0x70c1c7454b8362 0x152c205438d871a 0x15160d88544871f) (w 0x1512154c0f50551 0x102c29b83c701ea 0xdfc25383ce8a8b 0x115a253c3570792))) (q (q (w 0xd2c155835d06ae 0x5441e4837f094e 0x45c2a281b103b6 0x14dc20581230242) (w 0x115c1f9802488af 0x9629b840b071e 0xec21c7c40b0a9e 0x68a1d8c3c30386)) (q (w 0x9429b81b10136 0xbd2012c40b071e 0xd320d1c50300ba 0x76a1c7c34b042e) (w 0x44a1e1c1b10a86 0x88a008c01101c6 0x88e10981fb05b2 0x144400780150225)))) (q (q (q (w 0x97c1088264801f 0x7fc14c4211847a 0xb66196832f047b 0x682112c1e70449) (w 0x5340aa84650052 0x44c01380fe87e7 0x129e0d981d888af 0x8461a58211069d)) (q (w 0x9521a7c29105c1 0x6dc1a54255867e 0xacc1a54503860e 0x104620883ce8a23) (w 0x5aa201c4030779 0x14d40444543830a 0x152e0e383a48a8b 0xe12276c18509d9))) (q (q (w 0x13b42a7c3cd0496 0x7041de854b0492 0x154e0e083bc89db 0x5aa2aac1850a9d) (w 0x5340b64557829a 0x153c24c85598162 0x13b42a582490aaa 0x9c08744ed8aa6)) (q (w 0x15140a5816c804f 0x14d4065824900ea 0x71c0e083bd074a 0x9c08941c789da) (w 0xcb411d82b4804f 0x109215ac3310a4e 0x4ec0d0442580f2 0x274277413b8136))))) (q (q (q (q (w 0x13b60d8813b0012 0x5b2293c4fd0175 0x10942054545826a 0x2b428984ed0012) (w 0x13b627e84330a4e 0xd7a232c0f508c9 0x19c046451387ea 0xb2616483f6811b)) (q (w 0xa32067c0cf0a01 0xd841a1428d86c6 0xd861b0842a8687 0xa8218fc31b063d) (w 0x71408242a1867a 0x10ae0e0847887ef 0x68a0afc31102bd 0xb1c2314145828a))) (q (q (w 0xd961b2842a8347 0x121a215c15103b1 0x10c21f4c3e904de 0x6ec0ec44318006) (w 0x115c087446382fa 0x115e0be81d8821f 0x77a09bc079026d 0x44c2a981670162)) (q (w 0x5240b644798a96 0x11e40be81d9090f 0xe6223cc5530a96 0x11e623c81c98392) (w 0x113c0ec80af090d 0x154c23c854b02fa 0x11e60f683d2815f 0xbe2280c0e105b1)))) (q (q (q (w 0x50c0b8452780ba 0x14040b7414380f2 0xa0c0fa829c8aab 0xa7609c816a8507) (w 0xf7e1e9828b07bd 0xfc08880290175 0x87610e837e8ab7 0x15761e282430795)) (q (w 0x3ea134c26906e9 0xb615382a5005a 0x76a07dc0c708e5 0x157e0dd847382fa) (w 0x31c2824561819a 0x158e148832c8a0b 0x14ea2b2c14908fd 0x2229dc0af022e))) (q (q (w 0xef22b3c51d01be 0x2bc0e0821d0242 0x14040b545698392 0x14322b5c1390602) (w 0x2bc08b835d06ae 0x83c15f450d8ad2 0x15a429d420f854e 0x14ae2958286854f)) (q (w 0x7040be81810781 0x136c1e543c18a96 0x15ac03581c70a77 0xf040e4854b05a2) (w 0x534280456b879a 0x15ac0b7816d079a 0xb440e4854b0782 0xf0418e850c8783)))))) (q (q (q (q (q (w 0x152c0be85150a03 0x114c1df450d8392 0x7041ae83570a2a 0x72405781170a96) (w 0x114e1e0850d0ad2 0xa2c0b880e1077d 0x143422982a7028e 0xf040e4854b0382)) (q (w 0xefc123841a88a7 0xd6c15382890516 0x7241e0806b038e 0x7060e0854b08a6) (w 0x6ec123c0b103b5 0x78611481e08517 0xc740f0828b07bd 0xd5c16b82d5048a))) (q (q (w 0x45c0e3835d06b6 0x70403583c10ad2 0x59c0e480af01c2 0x9d20b3c4530a96) (w 0x24226817d053a 0x7040b385010506 0xc74229807900f6 0x7242a582d10782)) (q (w 0x7060be851c82cf 0x7242a981230791 0x682057c167015e 0xa8c170405580aa) (w 0x71e261816c82cf 0x67a01dc03b0229 0x540b641c98282 0xcba0f0c141095e)))) (q (q (q (w 0xd82114c3050472 0x3840b5424b8496 0xa760db81a08517 0xcb2153c14f02d9) (w 0xb560ec834b05b6 0xb5216bc2910031 0xcb216ac1bb060e 0x72c1d0430585fa)) (q (w 0xcec217431d815e 0xefe0d9819e86c3 0x57216ac18b05a9 0x56a1e0c133062e) (w 0x148a0adc0af062e 0x3340ee43df815e 0x10be05781968837 0xda2229c13d0955))) (q (q (w 0x159a255c403060e 0x5b41f984af80f2 0x71420583b50732 0xef40a8814d015e) (w 0x143616783988a03 0xf3c291c3030795 0xd7c19b833b0a97 0x140425583b50a1a)) (q (w 0xfcc02a80088a03 0x5ac0b6801502aa 0xf2a1f9c14d02a2 0xdec18a85538602) (w 0xf3a1f9c3f30a02 0xf242118363060e 0x55412383f28a03 0x91e0a8814d02da))))) (q (q (q (q (w 0xc441e583010799 0xcd42a54311862e 0x119c1cc43178672 0xe94188853707e7) (w 0x184027454b848e 0x3540008131045a 0x24c03780d901b6 0x41c08280ed01de)) (q (w 0xe141c88037076a 0x2b406585050342 0xd54280812706fe 0x76408b83170a96) (w 0x5440aa814d03b6 0x91c1d285370732 0x12ac18b84668003 0xe9429b83110002))) (q (q (w 0xef2000c399048e 0x13e06580c30a2e 0xbd2030c12103b9 0xb2c10c40d58282) (w 0x3dc08840d983da 0xe601c842081b7 0x8ba076c0af06bd 0x2ea077c2f9046e)) (q (w 0x120a098c071012a 0xbfc0f442198602 0x7dc10f8221049e 0x5240a3840c843f) (w 0x2140058200845b 0x8060a781530112 0x3b211bc0af07d5 0x2bc1b042478676)))) (q (q (q (w 0xc4617e834c85ff 0x65218bc133085d 0x76a0cac133015e 0xcee06381b90316) (w 0xc421b0c26f0a41 0xb8a10bc539042e 0x9bc29544218566 0x5ac013800e8907)) (q (w 0xc4a007c0e10a2a 0x53416c4313815e 0x65c01a84c48957 0x132a01ac0af020e) (w 0x8f4182410782a2 0x5c0f741978812 0xb92262c1f5050e 0x12da110c2930442))) (q (q (w 0xc1c1c742938522 0x12de12f84de85cb 0x132e0a4814f02d5 0xb821fbc03707ed) (w 0xc541ee42b5856a 0x4640bb42e1861e 0x102c1bc842c82ef 0xd0c1e543dd877a)) (q (w 0x10cc0b643438282 0x2c421383dd0686 0x30c1c881ad015a 0xf3c1e683bd017a) (w 0xd0e0f683e4835b 0xea1eec0f50959 0xbbc1cb403b81ea 0x20c19742ed85da)))))))) (q (q (q (q (q (q (q (w 0x61c0d0816d02aa 0xf1a041c0ad026a 0x119c1cc849d07ba 0xc6c2058403015a) (w 0xbbe1e78335074a 0x20e17780830359 0x20a010c2030041 0xd8c1e440838196)) (q (w 0xc6c18c83a6835b 0x8e40ff82508407 0xe02177c32f065a 0xe0a0bdc38902f6) (w 0xcc21c0c3890886 0x63419743838522 0xcf41eb4389860e 0xcf41e343a78672))) (q (q (w 0xf9615b824e87af 0xae4216c24f0711 0x4641fb444385ca 0x119e24e83c687ef) (w 0x4f41e583390935 0xfda280c3a5059e 0xb3c28081a501d6 0x2b406483bd06fe)) (q (w 0x6dc22143f78732 0xdac1e485030566 0x20e1fb8083077a 0xef41bc83e306fd) (w 0xda41cc80bd0192 0xc5425140838106 0x110e08c851a87ef 0x1512280c0b10a89)))) (q (q (q (w 0x20c058851782fe 0xef40e283988107 0x14d428083928a73 0x5dc1e640838106) (w 0xc6c167847a82ef 0x126a1ddc3a10776 0xe9419b8535859e 0xeee20183bb079e)) (q (w 0xed41bf8119009d 0x9ea027c0830732 0xa241e2827b83da 0xacc1fe84950a8b) (w 0xd8417f83ca8a97 0x152c10d80d9078a 0x6a404982c9078e 0xf241c880370232))) (q (q (w 0xdac06183a506fe 0x13c1a98355076a 0x20c1ca83990776 0x5dc1bf404f8192) (w 0xe541cc83a5017a 0x32402783690106 0x24c217404f877a 0x5de06b844281b3)) (q (w 0x3240b7837f059e 0xe541cc81870162 0xfaa10dc04f0106 0x86c1bd83b5059e) (w 0x86e04183950732 0x3240b7817706fd 0xd541b481870162 0x20c1ca83990436))))) (q (q (q (q (w 0x212027c3bd009e 0x4d414e40838296 0x5bc00580828297 0xcc2005c077092e) (w 0x1de12781e9052e 0x136a041c0670109 0xda41af41778492 0xf2410f837e8437)) (q (w 0x87e08b811b0232 0x133a164c2910569 0xf941c441f383e6 0x4f40d043318a06) (w 0xeee16783768713 0xcba1f2c0750a2d 0xf6a1f5c18d0602 0xd0a217c335067a))) (q (q (w 0x7ec10843438636 0x7ee1f884210566 0x1dc19782410111 0xbaa03bc187049e) (w 0xd0a108c1330456 0x51c179424184d6 0xca427982f087e3 0xbf418284090942)) (q (w 0xc12178c075030e 0xb042164329831a 0x4641bf811b0792 0x14e410d81170732) (w 0x4661cc833f059e 0x9ac14483f10609 0xbf4167834304f6 0xb0619f83f28237)))) (q (q (q (w 0xb2081c2cf0205 0x37408183c70566 0x64c1cc83c504e6 0x7ce14881f287e3) (w 0xfc40f9826b0421 0xe921f8c33f0796 0xcac24a411b8236 0xa44246824f0572)) (q (w 0xfc417e811b078a 0xe64160836b0792 0xb3c29c821b074a 0x46e08c833f0732) (w 0x40e1cc8103078d 0x64c08182730059 0x2c07441038572 0x35c1498103060a))) (q (q (w 0x61c1e4816f00ee 0x1d4160836906d6 0x14e402781190236 0xf1417883ca8017) (w 0xc6c18c8315074a 0xd7a005c00b06f6 0xcfc1cc82cf0a72 0xd203bc00b0806)) (q (w 0x5b40b7812f01ae 0xf2c03a8187043e 0xc6418a83a5078a 0x6ac03b837b0636) (w 0x13c19f800b079e 0xf2a005c399059e 0xe9418d82cf0946 0x13e18d83ba806b)))))) (q (q (q (q (q (w 0xd841cb82410789 0xd417e804f078e 0xf3a01ac3a5059e 0xb3c01a804f88f6) (w 0xd61d2831b0732 0x1de167826d0685 0x9c403b84530795 0x9d203bc3c7078a)) (q (w 0x1dc0f982910652 0xdac1e483310732 0xed429c80350806 0xf1a01ac3a50016) (w 0xda418d82cf06ee 0x82c14d4077874a 0xacc24982a503c6 0x9ec13583e70792))) (q (q (w 0x14d419a83cf0686 0x3a618d82cf078a 0x40e1cc85350749 0xce41e5826f08a5) (w 0xed41d280e90206 0xda403b804f0732 0x14e41d2831b006a 0xd60058399059e)) (q (w 0x2c01a83e50769 0x1740d0400b877a 0xcb201ac2f901de 0x78c245404f8602) (w 0x3a606581da80ef 0x21a081c18909b9 0x5541794015802a 0x77a08cc149010f)))) (q (q (q (w 0x1d4243411b8196 0x32c29f419383b6 0xc741cc41f38016 0x87e06580250437) (w 0x80a0c9c0cb0325 0xcb2120c3f50ac6 0x11ec20885630a8a 0x9041d283cf059e)) (q (w 0x87c1cc84dd02aa 0x2a120c00b03b6 0xcfc200426d89ba 0x87c29a839884f7) (w 0xed419b83a50016 0x9b41e483cf06c6 0x62400580cb0482 0x64a0f9c1f30016))) (q (q (w 0x2e00581f30306 0x95a0c1c2ef0699 0x26425f4193867a 0x4e4137847e83e7) (w 0x14040ed421f88d6 0x95e0dc84728483 0x9060d8817d0481 0x8a136c1bd09a5)) (q (w 0x8e022804903fa 0x4c2022c0af0331 0xcf40d140498186 0x15602b80548263) (w 0xf8a0ccc36705a5 0xce410841a3838a 0x84605783c083fb 0x7f20ccc2c30331))))) (q (q (q (q (w 0x79411241fd8636 0x6ec0958456844b 0xa6e12183c48527 0xb0616282cb07a1) (w 0x113a169c2cb0789 0x5aa178c3990246 0xbe607082f3826a 0x69218ec4c30341)) (q (w 0xc7209fc0f5027e 0x17c242431d89de 0xca60a684f480bf 0x69202dc05b0a4d) (w 0x69c06c432b81e6 0xcc6037821081b3 0xe8a19bc2b30925 0xb141ea433d8702))) (q (q (w 0x2bc23d4343858e 0x78c0f2826286c7 0xe14060837e84c7 0xe4410384908183) (w 0xdde16383c686cf 0x1342110c1250441 0xd9c1e3438183c6 0x30606083bc86cf)) (q (w 0x3f21d1c0e30951 0x6b41e740fd87f2 0xeee0c4840c835b 0x72626380290391) (w 0xf621e0c49f02d9 0x62c18443d1858e 0x9161a982448613 0xbde09c83c105ed)))) (q (q (q (w 0x4121e0c06f0489 0xcba082c35706aa 0x11a1eac1810aae 0x2741474047814a) (w 0x5b406f84c2814b 0x2b4256428f82de 0xf8e07184ec87b3 0x4f408c83af04e1)) (q (w 0x2b401243e58712 0x100c270836887cf 0x10f41f0832e87e3 0x100c1b48155029e) (w 0x8ac28f43f187e2 0x96c12a8227844e 0x97c1da83910292 0x100c1a58349036e))) (q (q (w 0xef41b583c905be 0x100c1b4830706d2 0x96c129425587e2 0x51c1a6822705bf) (w 0xf2a113c351029e 0xd3412183498232 0xbbc12483c504e2 0xc1c113832f0ac6)) (q (w 0x81c1b583c900fe 0x10b41c282b3078e 0xef41b583c90572 0x89e1b4840304aa) (w 0xcba121c30708c1 0x822083c307020e 0x8ac1e0420d841a 0x5ee0bd833c84ab))))))) (q (q (q (q (q (q (w 0x52a19ec1330089 0x73c1c8414b813a 0x73e11383bd076a 0x82e152820b0925) (w 0xbd21b4c177065d 0x13a21b5c1550292 0x62c02743c1829e 0xfc60058250809f)) (q (w 0xd21f9c05d045d 0x45201ac13d0232 0xf8c089411987c6 0xbd40a2853287f3) (w 0x4f418181458882 0x8d41f944018366 0x9e613c839687e7 0xe82166c2cd07dd))) (q (q (w 0x13fa1d0c0af004a 0x4ac0ec43ef84de 0x6be0d783708807 0xc72153c135054d) (w 0x37c27e82a701be 0xc7609a8170854f 0x13f419542a7854e 0xa9c03c807b0012)) (q (w 0xdba0b2c2a702ca 0x12bc153432b81e6 0x10cc07d416582ca 0xce41e542a78132) (w 0xdc60a381d88673 0x4aa07cc0f908e1 0x10b60ed8421819a 0x28c0234443894e)))) (q (q (q (w 0x28e214820a808f 0xd7c105c3150795 0x7160e283bc8853 0x128a10ec21d0791) (w 0x82e1e582cf0416 0x484030814f0a11 0xb6405882f080c3 0xb4c1b141218202)) (q (w 0x4841e68411061a 0xf3c145816d078a 0xed40dd814902aa 0xd2a090c24102fa) (w 0xf7c1e7430d8ab2 0xf141618319061a 0x2c428a430d8792 0x48420681db061a))) (q (q (w 0x48612083b502fa 0xb641e281990799 0xf2408b815503aa 0x40417881df03b6) (w 0x4860be81210556 0xc641618413048d 0xf141e485550796 0x1454116814d0272)) (q (w 0x5f409080b102da 0xd8a090c241076a 0xed41e7837b059e 0x90409083990822) (w 0x109c1b383b48333 0x756120817d0a0a 0xe0416d84890ab9 0x4e4194834b04ea))))) (q (q (q (q (w 0x31c0b6854f029a 0x6ec23182d50162 0x48400581d50abe 0x156428841d582fa) (w 0x77e0be855f0376 0x159401682db08ad 0x87c2b1832d04e6 0x2c426a402d82fa)) (q (w 0xb40a6815502da 0x9040ea81df0332 0x992016c17d0242 0xd3413682b70452) (w 0xc1c17282930696 0x48421181ad0376 0x9420eac02d02fa 0x158c1c1823b03f2))) (q (q (w 0x87e15783ca83bf 0x1352114c3e307d9 0x942132c0cd0996 0x8f4027426d8196) (w 0x344201423d8432 0x3460be81b904ae 0x131a0bec0550011 0x6e60a0816d029e)) (q (w 0x5f212bc32b08a9 0x754113417d8392 0x72e0e582cc8393 0x11d20eac30b05d1) (w 0x3d408842b78632 0x75619981d48587 0xd32166c30105ed 0x10bc1d382f507e6)))) (q (q (q (w 0xba62a4842e85b3 0x10bc0cd830305b1 0x10bc14e83a705d2 0x6cc0a2419b8832) (w 0xa760498390828b 0x4840dd80010699 0x158414941998332 0x48406882670242)) (q (w 0x146a068c02d0332 0x11fa08ec37f023a 0x66606881850956 0x70407281370011) (w 0x48406881850332 0xed418983ca8243 0x4de16083c50392 0x6661e783630769))) (q (q (w 0x904068823d026d 0x4ac13280d0826f 0x4ac26584b08257 0x113413a412b81a2) (w 0x4e41ea84c1050e 0x6142a1816f0256 0x48609b812101a2 0xf2416780d70239)) (q (w 0x3841cc83b5015e 0x135208ec1370242 0x6141968155019a 0xb34105412b81a2) (w 0x7241da8185015e 0x48409b80e10732 0x13540aa849901a2 0x474095827f019a)))))) (q (q (q (q (q (w 0x90409b812101a2 0x47615e82e281a3 0xa1a016c02d01a1 0xafc24940d181c2) (w 0x4ae0d684668243 0xdca09bc131076d 0x9ac13982eb025e 0xf84273416f85ce)) (q (w 0xd8414c41858472 0x9ac22541c18782 0xef405f837e8393 0x32c25940bf8722) (w 0x8e60a784088417 0xe5a11ec33f0769 0xacc0e042418602 0xca41e0819b03fe))) (q (q (w 0x706188848f0486 0x1332098c0eb0261 0x84c0fb41ff82a2 0x8e41884213869e) (w 0x16e137805a8473 0x90e15982b1066d 0x52132c1b109f5 0x1640dc4015803a)) (q (w 0x50422d80ef00ba 0x176071828280b3 0xa82122c22b0489 0x3ac103803504d6) (w 0xf8c1ee81150752 0xe4c05680b30162 0xd741d983ad004a 0x4da133c3bd0386)))) (q (q (q (w 0xfc20e80eb01e6 0x9ac057807b0012 0x4de07082750286 0x4dc149c13906e5) (w 0x3d4297413784ea 0x9bc22683b90a3a 0x99c05780e1026e 0x1ec265817c826f)) (q (w 0xa8214cc39508a2 0xd7404e845501d6 0x26c07e42a1840e 0xa6407282a10012) (w 0xe541cf826f073a 0x99c0e2826b026e 0xe5402c839e81fb 0x5c1494059838a))) (q (q (w 0x4de06880e10a56 0x11f400b814706e5 0x34607080d10a56 0x16613380fd00b2) (w 0xa1c29580170639 0xe7200bc0d1072a 0xe2c12e822b082e 0x2404d843281fb)) (q (w 0x58c07e8267814a 0x3441ca801701ca 0x71a00bc1c500b2 0x4d405241c786de) (w 0xa4e07281c7026b 0xa66143847d0a55 0x5c14c829301f9 0x71402c80d1072a))))) (q (q (q (q (w 0x3f626c816c802f 0xe54072816304cd 0xd6c19a80fd0a1e 0x5c115827504d6) (w 0xdba07ec05905ce 0x9d41ca80fd026a 0x3f602c82e7002e 0xd6c19a822b02dd)) (q (w 0xb9c13a844d06de 0x16400b80fd01c2 0x2cc0588118802f 0x130422440fd81ea) (w 0x81c27141198502 0xe3412e80fd0752 0x5c1d980250726 0xef40e1833500b2))) (q (q (w 0x16613a80d0802f 0x4fc226852507d9 0x16412b845081fb 0x3f6070809901fa) (w 0x4d6004804109ed 0x4d401f81310839 0x1640a1813704d6 0x4c605780e1076e)) (q (w 0x5ba09ac26f026d 0xee4068822b06de 0x3f4098844d026a 0x14e41ad80af01c2) (w 0x5e2058017066a 0x13b2068c0af0769 0xc0d2811502d2 0x34207ec0f3007e)))) (q (q (q (w 0x13f2098c40b03e6 0x3f206fc17101be 0x4de0b280fd813a 0xabc1d6413f87ce) (w 0xea410383bd0386 0x4fc1f282730aa2 0x9741de81c3002e 0x5e0988137071a)) (q (w 0x5c001803f09d9 0xed409b80250162 0x14da00bc539015e 0x2ea098c017005a) (w 0x4de02080730862 0x48c107826504e5 0x13c209fc0f50586 0x220a1c0ab0362))) (q (q (w 0x75c07180f90a16 0x50c16183ed027e 0xed4016802501ea 0x4c400b8341015e) (w 0x3e414683c681f3 0x9406682d1043a 0x4fe00b802d01a2 0x6c0404143822e)) (q (w 0x2840d7836d00da 0x94c1a2804d0122 0xe9409f811f0326 0x81c156837f0722) (w 0x3e41ab8335078e 0x31c21380cd017a 0xd0401680d1004a 0xab421b401b802e))))))))) (q (q (q (q (q (q (q (q (w 0xcd400d83c702e6 0x31c21380f906ae 0xd0401680d1004a 0x9200dc143002e) (w 0x5c01680d10872 0x26c20a401b8036 0x10341c4822d02a2 0x89408e404d8362)) (q (w 0x94066804d03ce 0x109c10f8123005a 0x3e41e38207018e 0xb406880250792) (w 0x5c098801b0682 0x6e0c5840c802f 0x13607180410229 0x34a036c36f02e1))) (q (q (w 0x1452040c11309f2 0x48c08d407580ea 0x6d404c84f08123 0xee071803a8143) (w 0xdcc03c85290839 0x1e407b836e80f3 0x51c28e407986e6 0x1e603c80e1089a)) (q (w 0x124a066c02d0779 0x1222069c22305ba 0x12c069c0d302ce 0x6d402a404b87f6) (w 0x924224854e80ab 0x674181814481f3 0x6cc0ec82650866 0x99418182ba8237)))) (q (q (q (w 0x46e0d9811b0246 0x13c4015820d0551 0x13c2015c4410366 0xfb208ec1b3013a) (w 0x47400480e30156 0x3d4285802b04e6 0x46c0d9838f09e2 0xf0a015c1230786)) (q (w 0x6cc0a681a1015a 0x772015c02b0246 0x6cc01581d90a62 0x8fc02980688057) (w 0x1a40c5815680d3 0x1a60d982a70342 0x6cc03481470885 0x12e4015830705aa))) (q (q (w 0xe1c03783aa8057 0x2ae01683a480d3 0x1004015854f0a75 0x14ea015c0ab087e) (w 0x136a08dc38500de 0x624074406980d2 0xae0d9802b023b 0x104208fc53d044d)) (q (w 0x3c4113811f0a8e 0x3ac1ec411f81d6 0x89a078c11f01e2 0x2ac113411f8362) (w 0x1bc07483848157 0x2aa074c0ab044e 0x5342b183c50396 0x89c08b84110316))))) (q (q (q (q (w 0x4fe0a380e88263 0xd4c0ed815902b9 0xb41d2812f06ae 0x3c409882d5028e) (w 0x412097c13f044e 0x62c2164105822e 0x4bc08082270846 0x4bc1b88226825f)) (q (w 0xd440ca412f8292 0x4c404383ca8263 0x69c055812f01e2 0x47c1da827704e2) (w 0xf1414883c0810f 0x9d2043c411010e 0xb414882d7009e 0x13c0e583c4809f))) (q (q (w 0x62c0ec81170202 0x3c411380870822 0x474113404f8156 0xe142a78254810f) (w 0x476113802d074a 0x21e11381bb010d 0x89a09fc1bb044d 0x106c1bf41438056)) (q (w 0xa7a0a2c227006e 0x3c4103835506a2 0x49c1bf4149878e 0xde1138037028a) (w 0x4fc01b80f10209 0x10ac1a54037809e 0xaac01b8227027e 0xefa01bc04f0292)))) (q (q (q (w 0xc94275404f86fa 0x24c1c8838f044e 0x404097804f076a 0x640228037044e) (w 0xed409981cb078a 0x45c078802d06a2 0xdc10b82750796 0x89c080812f009e)) (q (w 0xc4411a85188033 0xcc41e582fd07fe 0x50c1da8227018e 0x7640b9818f070a) (w 0x4bc113801903ba 0x6ec113802d074a 0x6b401b8423044e 0x9141e54019806e))) (q (q (w 0xc2425a81e8806f 0xe0c2238284808b 0x2ac06b80dd078a 0xd5c1aa851a809f) (w 0x116022822681e3 0x3c2082c18b044d 0x45c093837f009e 0xc9c11d8323056a)) (q (w 0x11611382d5008a 0x1140f381e304d9 0x5841da4045844e 0x2ac06e835706a6) (w 0x76c1c183c506b2 0x114113810501d2 0x5540ed83010796 0x1160a68227020a)))))) (q (q (q (q (q (w 0x13e02281050659 0x3741aa835304f1 0x1140828563078a 0x37602782890156) (w 0x37606e81770795 0x13c14b81e707e1 0x93c21f404f8202 0xcbc05580dd009e)) (q (w 0x1082022c045020a 0x13e02282270202 0x76a06ec361032d 0x3ec027839101b2) (w 0x3741e5813306a2 0xac1da8019020a 0xb402283a5035a 0xbfc1d2404f844e))) (q (q (w 0x24c0d3802d01b3 0x13c0ec81bd0722 0x6b401583b5020a 0xf12027c045044e) (w 0xd8429083050392 0xd541a9804f0796 0x6b40168019074a 0x1160228105044e)) (q (w 0x13941e580870239 0x108c09f82b3009f 0x6602284110032 0x153c17a806f006d) (w 0xe14113802d074a 0x8b415c81e9046a 0x89c1dd840d02a2 0x13c21180190732)))) (q (q (q (w 0x48c26b8380806f 0x108c00c8399044e 0x10340a8834d006e 0x108c00c8399044e) (w 0xbba022c105006f 0xdc1a681db0196 0x11401b8307044e 0x104401bc2270376)) (q (w 0x13e113820b008b 0x13c043c1230359 0xdc11380190732 0x640438398809f) (w 0x6b2049c037044e 0x150411340dd806e 0x4440598093008a 0x3a600c83990126))) (q (q (w 0x3c60228219044d 0xf2c08f81310769 0x3a407581a701e2 0x89c06e801b0156) (w 0x6e02280190732 0x8cc082836b03b1 0x6c11381f904a2 0xdc02781ad008a)) (q (w 0x6541da401b8126 0x2ac0ec81a7023e 0x1141138351020a 0x6c1e580e901d6) (w 0x89c00c8399010e 0x6e2898019806e 0x11ea01bc01906bd 0xb6c24940458032))))) (q (q (q (q (w 0xbb4117805d03ce 0x38c07784690a5a 0x1613780050022 0x4613780770241) (w 0x1292027c0190935 0x103c1e540778032 0x24e00c8246810f 0xf2a055c26f0481)) (q (w 0x4f41e540dd8272 0x3be13783ca81d3 0x74a078c2e704e9 0x640e640fb8032) (w 0x47600c8320820b 0xf2a08fc2e70461 0xb9c13941278282 0x4c622883ca825f))) (q (q (w 0xf2a09cc4770795 0x6424e413d8902 0x50600c831e827f 0xf2a076c01901d9) (w 0x12f41e5414386ea 0x52622283ca828b 0x7420aec5070795 0xfa41e541638032)) (q (w 0x59e0f083ca82cb 0xf2a06ac0d50795 0x10241e5416f8992 0x64e00c823682e3) (w 0xb820cac0190345 0x11541e5419785ce 0xd601a83ca8347 0xada0d2c3ef0795)))) (q (q (q (w 0xdac1e541a78032 0xb9c00c8428835b 0x6ce13483ca835f 0xf2a0dac2e70671) (w 0x5f41e541b98372 0x66600c819882fb 0xfda0dec1c10795 0x4d41e541c18032)) (q (w 0x16e02d83ca826b 0xf2a02cc2e700b1 0x6425141c98472 0x72e24183ca8033) (w 0xf2a08dc2e70235 0x141e541cd87d6 0x4600883ca800b 0xda055c0ab0795))) (q (q (w 0x48c16441d1859e 0x4fc1e341d385aa 0xf241628198827f 0x75e00b83b08333) (w 0xef20ecc017079d 0xd0c01b41c38386 0x78600b83da83bb 0x14aa0f3c2c7076d)) (q (w 0x3840f4c0f701e2 0xe01f8003083a 0xc5a099c13303a9 0x18400541a98352) (w 0x75618a809280c3 0xa2401b811d07a1 0x73e1bc81ce823b 0x36a091c12303f5))))))) (q (q (q (q (q (q (w 0x36e00480e70a52 0x592073c1b503a1 0xff4131416583ca 0x84a0e8c3e1030a) (w 0xc6c09541e5824a 0xd0c0e0412b874a 0x1bc0a6836883e7 0x6641c281b10342)) (q (w 0x32c0168315074a 0x158a0a6c18b015a 0x62c0a681d30002 0xc1c0dd81828003) (w 0x6065818b0002 0x70208dc11b0749 0x86c1cc814d859e 0x35c0ad81e68307))) (q (q (w 0x1034040812302e6 0x1a616280688247 0x70403481230749 0xac06380b3005a) (w 0x60c06880cb0a9e 0xb401580010376 0x3c4040828280d3 0x2c4059822907c6)) (q (w 0xe1412583cc8103 0xb41d283cf02b2 0x600080690196 0xbec0a040698a7a) (w 0x117c1da8069079a 0xe941c883cf070a 0x242034c427005a 0x14fc0cc800b0312)))) (q (q (q (w 0x1a6000831500d2 0x1bc19d854f09b5 0x33c01683a5070a 0x40c1c2406980d2) (w 0xe92063c0690002 0x76c0b983b50662 0x4015802d0376 0xf32000c0c700d2)) (q (w 0x5fc0c683a50266 0x2bc0d740698456 0xe1403483ce818f 0xddc0634069876a) (w 0x6d40a781510a22 0x75416283c8818f 0x1a603483b5018e 0x117412d81ff084d))) (q (q (w 0x6d4219808f0132 0xdcc0ce841c8133 0x1a604c8068818f 0xc54000840b027d) (w 0xfb204cc00b00ea 0x2dc04d800901c6 0x153404c80f5095a 0x26603483850016)) (q (w 0xcf2082c3790209 0x6d41da83a5053a 0x2c03a80eb0247 0x4ce03f809900d2) (w 0x58c1c8413f8186 0xef41da837f0283 0x30c09f8111022e 0x2c04c80010166))))) (q (q (q (q (w 0x744054413f80fe 0x158c148838302aa 0xdc1bb812d00ce 0x3640478105036a) (w 0xef41bf8141062a 0x10ec09640d9822e 0x24c0fe837704d6 0x3640d583cf062a)) (q (w 0xe941de83b3027e 0x2641da806900ea 0x24e000800b00fe 0xed206cc1e90011) (w 0xe92082c07f0132 0x6d405d808f067a 0x3ac03f806900ea 0x362085c00b0216))) (q (q (w 0x414085807100e6 0x4fc00580930212 0xe9418a81608127 0x26403580010766) (w 0x35c03f806900ea 0x2c038807301b2 0x1ce03f8099076a 0x156c00480630245)) (q (w 0x1d409f80930112 0x1fc04c80690016 0x7404540d981d6 0x38c08980930192) (w 0x1fc034800b0082 0x14c203809e8117 0xf423780890052 0x362014c00b0192)))) (q (q (q (w 0x22c01480730116 0x1cc03f80690132 0x23c19e83b48053 0xa12029c0eb036a) (w 0xf408680850042 0x2c061804900c6 0x18e01e846e8043 0x4cc2ad80210011)) (q (w 0x14c031813f0126 0xe94039809908b2 0x1a400580750052 0x20c09b402180fe) (w 0x44c04980c9003a 0x1cc010804101c6 0x1fc04c80690016 0x860248404803b))) (q (q (w 0xed41d281a90721 0x23c0108029877a 0xa2010c1b508de 0xa60da83b5053a) (w 0xbc053820505bd 0x5dc04680430012 0x444064822b036a 0x2d401480670016)) (q (w 0x24c010806b00e2 0x403480750222 0x74026807f0132 0x19400440218016) (w 0xf405980b9086a 0x740268021007e 0x7603f800b00d2 0x862a7829101f1)))))) (q (q (q (q (q (w 0x46c01080770791 0x9c0a3806c8043 0x3e1cc80e1001e 0x9e18a81c501cd) (w 0xfe2007c001001e 0xecc01280b30162 0x740da8021004b 0x8600783150002)) (q (w 0xe941bf81750329 0xe6406083bd070a 0x400e800f0042 0xe6429c814c801f) (w 0x408081288043 0x12ec096402f801e 0x7400082490a9e 0xc28e4043801e))) (q (q (w 0x5cc07d400381c2 0x30408d80cd0006 0x10c08b8001003a 0xe007802f0732) (w 0x14e4007c07900b1 0x70c1d280010006 0x202001c0010006 0x31409281b705ca)) (q (w 0x75c1d080250452 0x7400081c30766 0x22012c003007a 0x174004402f8076) (w 0x4ec01780f105ca 0xc092854d036e 0xee0628028805f 0x97c0f8801f008d)))) (q (q (q (w 0x13402e82a3087a 0xf40f9800901c6 0x4940148095012e 0x13200fc0010006) (w 0x97a021c0090546 0x10c27f810903ea 0xb9418384df0696 0x6fc04b8095003e)) (q (w 0xbc01d80bb0052 0x49401e80250002 0x34143401f8006 0x28c09081090062) (w 0x774006c125041e 0xf3c162841e805f 0x49400f83bd0792 0x9418a80030002))) (q (q (w 0x6dc09d8008803f 0xa401c82c30256 0x101c05d4039807a 0xed201dc03d018a) (w 0x1122021c17b02b6 0x34c15e81ff030a 0x7dc1a781df0522 0x11e110811103ca)) (q (w 0x44c06b80430749 0x74001801f007a 0x47424440438002 0x5ec02182c301e2) (w 0xe411080470a9e 0x9400f83a30076 0xc5400e8001036a 0xfea00fc003007a))))) (q (q (q (q (w 0x8c10a803303c6 0x1312012c3a30226 0x42407a803381e2 0x40128029095a) (w 0x2d40588003007a 0x9600e801f0026 0xe92014c0a10065 0xce1da817b0422)) (q (w 0xf241e782c506c9 0x5dc0198107077a 0xe61da83150546 0x340fa81bf096d) (w 0xa407f80390506 0x2c40358001022a 0x9400e801f0026 0x360018125007a))) (q (q (w 0xa54014c1770891 0x6fc183834d04be 0xbc13f80288077 0x1ac18a81b50076) (w 0x12b41d98033024a 0xf4000800d0212 0x2d4058806b0006 0x36012801d003e)) (q (w 0x6fc054834702ad 0x1ac01c8121054a 0x82402b8051016a 0x15407f80230062) (w 0x2c41d1807d004a 0xc01e800d0222 0x740c8801f0026 0x88402540298002)))) (q (q (q (w 0x12da017c1130222 0x48408c81bf052a 0x3fc01780390052 0x1f4011803100aa) (w 0x9400683a30222 0x7c03580b10026 0xc00e8001007a 0x9a001c0010042)) (q (w 0x3c00140018002 0xc00083988007 0xe077815c8003 0xed2006c1490285) (w 0xac1da400f8326 0x7fa009c1d9015e 0x3740b6851f07e6 0x90c130401f8a46))) (q (q (w 0x49c14583988043 0x47c00980d1038a 0x5540be402380be 0x354093816702da) (w 0x8e06880230002 0xa3a012c0130a71 0x9e068802501fa 0x9c068807b038d)) (q (w 0x11e413e83d28053 0x7841ae835b002e 0xa4079814b0346 0x35c01180d1075e) (w 0x5e0138169004a 0x109400b809d0acd 0x34200bc0d1004a 0xdba00bc01705e6)))))))) (q (q (q (q (q (w 0x342011c0d1013a 0x9641e3402789fa 0x9dc0978551011e 0x37a014c0d1013a) (w 0x3440118029024e 0x41cd4023804a 0x960118013038a 0x1ec02080c70789)) (q (w 0x8c012802701a2 0x37c072839a804b 0x49c004836f0262 0x2740e28023004a) (w 0x8e00980d10136 0x8c00b843301a1 0x5c009840a802f 0xda00bc1a70027))) (q (q (w 0x59411740238026 0x13fc088800705b6 0x9e0098044804b 0xe11e800307ad) (w 0x702014c013009d 0x4c0af402b8026 0x660098018805f 0x6a018c0130255)) (q (w 0x4c0e7401b8026 0xce1a180228027 0x2aa01bc30f08d9 0xf5c01140398002) (w 0x60402f84f28077 0x4f2020c1450272 0x740778087004a 0x16a012c03f01ee)))) (q (q (q (w 0x760388063003a 0x5ba01fc1eb006d 0x512021c43307e6 0x10c0b840458492) (w 0x153c0158044808f 0xe9418d8192808b 0x722025c3b5008a 0x9c1e74047808e)) (q (w 0xe9418d8047004f 0x153c124804b008a 0x416940458056 0xf2425d83c4808f) (w 0x153c12482c50596 0x65c00c4045808a 0x114000829a8033 0x660238018808b))) (q (q (w 0x2941b7801f0371 0xdec007401f824e 0x3c00f8026801f 0xdec01d837b0032) (w 0xddc09a850c803f 0x7e00f801905a6 0x82017c0ef005d 0x7b41e2402181de)) (q (w 0xf5c01b81eb005e 0xba01bc06f02f2 0xdc01182d3007e 0xddc1d2817900de) (w 0xf341d280370046 0xe1400f83f50032 0xaa00fc0410033 0xc6c1d2402b808e))))) (q (q (q (q (w 0x7c05583d70046 0x7a011c02b0032 0x10c177401f8056 0x642a9823d037a) (w 0x6401c8376805f 0xbc01440198046 0x641018045004e 0xf1200fc01f074a)) (q (w 0xb4c00f4017802e 0x400140198032 0xe0c382f88003 0x3840bf80dd02d5) (w 0x158a00fc02b0032 0xac00c818d0aa6 0x9e06780188047 0x4a010c02b0041))) (q (q (w 0x4e00c800b003e 0x3b41bb801d01b5 0xf409284f9047a 0x2f405f83b5026e) (w 0x2c00f83f50026 0x43402440138032 0x140e581a50012 0x760158019004a)) (q (w 0x8613d80210831 0x6a00ec01d06ed 0x64010800b003e 0x4c00c800b003a) (w 0x148c0d9834c8027 0x7ba00ec02b0692 0x74008812103c6 0x1601580ef000a)))) (q (q (q (w 0xfd400284190065 0x4c00c800b003e 0x14169800e800b 0x40c0488198800b) (w 0x32c01683f50312 0x1600c800b000a 0x8bc0d682e50061 0x4b401e84f7000e)) (q (w 0xcb4006827f021e 0x6340558023049a 0xac00f81cd0aa6 0x5c00280190016) (w 0x127c21a4007847a 0x76c0e681ad02a6 0x1840c78027026e 0xac00280070196))) (q (q (w 0x52002c0190016 0x24100815309e6 0x2b408a819f0a3e 0x119404d80b7016a) (w 0x9c405283af01ea 0xac00c803501d2 0x66c1bb801a800f 0xd4074801f01de)) (q (w 0x1400c800b0056 0xe941bb80288013 0x2400180010072 0x1c00280190016) (w 0x280190016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076487 : (runProg 5 (evenMask 217) (s2076487,get4 s2076487 0) p2076487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h79 h90 h95 h109 h111 h123 h128 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3436 u212 212)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2076487 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1840 98),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z586 u140 140),(R (R Z2641 u119 119) u123 123),(R Z586 u140 140),(R Z586 u140 140)⟩,⟨Z1129,(R u90 Z2995 90),Z1129,Z1129⟩,⟨(R u90 Z1424 90),Z3923,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z2056,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z677,(R Z2726 u181 181),Z677,Z677⟩,⟨Z1216,(R Z3096 u188 188),Z1216,Z1216⟩,⟨(R (R Z1496 u95 95) u125 125),Z4034,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z2163 98),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z794,(R u63 Z2808 63),Z794,Z794⟩,⟨Z1274,Z3177,Z1274,Z1274⟩,⟨(R u63 Z1557 63),Z4077,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z460,Z2375,Z460,Z460⟩,⟨Z961,(R (R Z2907 u119 119) u128 128),Z961,Z961⟩,⟨(R Z1367 u155 155),(R u63 Z3265 63),(R Z1367 u155 155),(R Z1367 u155 155)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z614,Z2647,Z614,Z614⟩,⟨Z1156,(R u90 Z3007 90),Z1156,Z1156⟩,⟨(R u90 Z1432 90),Z3938,(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u45 (R u43 Z2065 43) 45),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z720,(R (R Z2752 u119 119) u125 125),Z720,Z720⟩,⟨(R (R Z1229 u84 84) u86 86),Z3117,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z1503,Z4045,Z1503,Z1503⟩⟩,⟨⟨Z403,Z2223,Z403,Z403⟩,⟨(R u79 Z808 79),(R u63 Z2821 63),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z3224 u125 125) u128 128),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u63 Z1568 63),(R (R Z4137 u48 48) u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z2379 u109 109) u112 112),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2935 u185 185),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1381,(R u63 Z3271 63),Z1381,Z1381⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1942 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u45 Z627 45),Z2678,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z3025 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1445 u84 84),(R (R Z3952 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩⟩,⟨⟨Z288,(R (R (R Z2116 u97 97) u107 107) u109 109),Z288,Z288⟩,⟨(R u111 (R u79 Z757 79) 111),Z2768,(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1247,(R (R Z3122 u123 123) u128 128),Z1247,Z1247⟩,⟨(R u90 Z1527 90),Z4049,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2271 u107 107) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z817,Z2859,Z817,Z817⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u63 Z3232 63),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z1630 u160 160),Z4154,(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1038,(R (R Z2959 u123 123) u125 125),Z1038,Z1038⟩,⟨(R (R Z1393 u95 95) u123 123),Z3325,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u98 Z1826 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R u39 Z1983 39) u47 47) u167 167),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z647 79),(R (R Z2696 u84 84) u114 114),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1190,(R u63 (R u43 Z3035 43) 63),Z1190,Z1190⟩,⟨(R Z1473 u157 157),(R (R Z4025 u48 48) u112 112),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z329,(R u98 Z2154 98),Z329,Z329⟩,⟨(R u111 (R u79 Z768 79) 111),Z2793,(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨(R u90 Z1265 90),(R u63 (R u45 Z3136 45) 63),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u90 Z1538 90),Z4062,(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R u45 Z2302 45) u47 47) u173 173),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z922,Z2897,Z922,Z922⟩,⟨Z1341,(R u63 Z3240 63),Z1341,Z1341⟩,⟨(R (R Z1654 u95 95) u128 128),Z4160,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z2616 u179 179),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1069,(R (R Z2964 u123 123) u125 125),Z1069,Z1069⟩,⟨Z1404,Z3496,Z1404,Z1404⟩,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1841 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z598,(R (R Z2642 u119 119) u123 123),Z598,Z598⟩,⟨(R Z1151 u151 151),(R u90 Z2998 90),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1426,Z3925,Z1426,Z1426⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z2058 u103 103) u112 112),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z701,Z2733,Z701,Z701⟩,⟨Z1217,Z3111,Z1217,Z1217⟩,⟨(R (R Z1497 u95 95) u125 125),Z4035,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z391,(R (R (R u43 Z2191 43) u47 47) u171 171),Z391,Z391⟩,⟨(R u79 Z804 79),(R u63 Z2811 63),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1277,(R Z3200 u190 190),Z1277,Z1277⟩,⟨(R u63 Z1560 63),Z4078,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z486,(R (R Z2376 u109 109) u112 112),Z486,Z486⟩,⟨Z962,(R (R Z2909 u119 119) u128 128),Z962,Z962⟩,⟨Z1369,(R u63 Z3266 63),Z1369,Z1369⟩,(R u98 Z1735 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1932 98),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z616,Z2652,Z616,Z616⟩,⟨Z1158,(R u63 Z3019 63),Z1158,Z1158⟩,⟨(R u90 Z1433 90),Z3943,(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u45 (R u43 Z2076 43) 45),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u79 Z752 79),Z2753,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z3118 u123 123) u128 128),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1504,Z4046,Z1504,Z1504⟩⟩,⟨⟨Z404,(R u43 Z2233 43),Z404,Z404⟩,⟨(R u79 Z809 79),(R u63 (R u39 Z2823 39) 63),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z3225 u125 125) u128 128),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u63 Z1571 63),(R (R Z4138 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z512,Z2488,Z512,Z512⟩,⟨Z1023,(R Z2938 u185 185),Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3273 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z1746⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1943 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u45 Z628 45),Z2679,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z3029 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1447,Z4017,Z1447,Z1447⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z2145 98),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2781,(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1248,(R u63 Z3125 63),Z1248,Z1248⟩,⟨Z1530,Z4050,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R u45 Z2297 45) u47 47) u173 173),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z829 u112 112),(R Z2881 u184 184),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u63 Z3233 63),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z1631 u160 160),Z4157,(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1063,(R (R Z2960 u123 123) u125 125),Z1063,Z1063⟩,⟨Z1394,Z3328,Z1394,Z1394⟩,(R u98 Z1827 98)⟩⟩,⟨⟨⟨Z146,Z2011,Z146,Z146⟩,⟨(R u79 Z656 79),(R (R Z2697 u84 84) u114 114),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1191,(R u63 (R u43 Z3037 43) 63),Z1191,Z1191⟩,⟨Z1481,Z4028,Z1481,Z1481⟩⟩,⟨⟨Z332,(R u98 Z2157 98),Z332,Z332⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z2802 u86 86) u114 114),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨(R u90 Z1267 90),(R u63 Z3137 63),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u90 Z1539 90),Z4064,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u65 Z449 65),Z2329,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z934,Z2898,Z934,Z934⟩,⟨(R Z1363 u155 155),(R u63 Z3243 63),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4161,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z2619 u179 179),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2966,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1413,Z3641,Z1413,Z1413⟩,(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z612,(R (R Z2645 u119 119) u123 123),Z612,Z612⟩,⟨(R Z1153 u151 151),Z3003,(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1427,(R (R Z3931 u48 48) u112 112),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2059 u103 103) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z706,(R (R Z2747 u119 119) u125 125),Z706,Z706⟩,⟨Z1218,Z3112,Z1218,Z1218⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z4041 u48 48) u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z400,(R (R (R u43 Z2193 43) u47 47) u171 171),Z400,Z400⟩,⟨(R u79 Z805 79),(R u63 (R u39 Z2814 39) 63),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1280,(R Z3201 u190 190),Z1280,Z1280⟩,⟨(R u63 Z1562 63),(R (R Z4135 u48 48) u112 112),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z2377 u109 109) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z963,(R (R Z2910 u119 119) u128 128),Z963,Z963⟩,⟨Z1370,(R u63 Z3268 63),Z1370,Z1370⟩,(R u98 Z1736 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1936 98),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z617,Z2664,Z617,Z617⟩,⟨Z1167,(R u63 Z3023 63),Z1167,Z1167⟩,⟨(R u90 Z1436 90),Z3944,(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u45 (R u43 Z2077 43) 45),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2755,(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z3119 u123 123) u128 128),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z1516,Z4047,Z1516,Z1516⟩⟩,⟨⟨(R u1 Z424 1),Z2265,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u79 Z811 79),(R u63 Z2824 63),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z3226 u125 125) u128 128),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z1628 u160 160),(R (R Z4139 u48 48) u112 112),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨Z520,Z2499,Z520,Z520⟩,⟨Z1025,Z2948,Z1025,Z1025⟩,⟨(R (R Z1390 u95 95) u123 123),Z3317,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u43 (R u39 Z1763 39) 43)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1944 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z645 79),Z2681,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u43 Z3030 43) 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1469 u157 157),Z4018,(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨Z300,(R u98 Z2148 98),Z300,Z300⟩,⟨(R u111 (R u79 Z763 79) 111),Z2782,(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R u90 Z1262 90),(R u63 (R u45 Z3127 45) 63),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u90 Z1532 90),(R (R Z4056 u48 48) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u45 Z2299 45) u47 47) u173 173),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R Z2883 u184 184),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u63 Z3234 63),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1643,Z4158,Z1643,Z1643⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1064,(R (R Z2961 u123 123) u125 125),Z1064,Z1064⟩,⟨Z1400,Z3488,Z1400,Z1400⟩,(R u98 Z1828 98)⟩⟩,⟨⟨⟨Z172,(R u39 Z2021 39),Z172,Z172⟩,⟨(R u79 Z658 79),(R (R Z2699 u84 84) u114 114),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1192,Z3071,Z1192,Z1192⟩,⟨Z1490,Z4029,Z1490,Z1490⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z2160 98),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z777,(R (R Z2804 u86 86) u114 114),Z777,Z777⟩,⟨(R u90 Z1268 90),(R u63 (R u45 Z3138 45) 63),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1542,(R (R Z4070 u48 48) u112 112),Z1542,Z1542⟩⟩,⟨⟨(R u65 Z450 65),(R u45 Z2339 45),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z935,Z2904,Z935,Z935⟩,⟨(R Z1364 u155 155),(R u63 Z3245 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4165,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R Z562 u107 107),(R Z2620 u179 179),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2992,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u90 Z1421 90),Z3756,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u39 Z1866 39) 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z613,(R (R Z2646 u119 119) u123 123),Z613,Z613⟩,⟨(R Z1154 u151 151),(R u90 Z3004 90),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1430,Z3936,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z232 65),Z2064,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z719,(R (R Z2748 u119 119) u125 125),Z719,Z719⟩,⟨Z1228,Z3113,Z1228,Z1228⟩,⟨Z1500,Z4044,Z1500,Z1500⟩⟩,⟨⟨Z401,(R (R (R u43 Z2195 43) u47 47) u171 171),Z401,Z401⟩,⟨(R u79 Z806 79),(R u63 (R u39 Z2820 39) 63),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3220,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u63 Z1566 63),(R (R Z4136 u48 48) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z2378 u109 109) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z964 u81 81) u84 84),Z2912,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1375,(R u63 Z3269 63),Z1375,Z1375⟩,(R u98 Z1739 98)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1937 98),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z618,Z2665,Z618,Z618⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u43 Z3024 43) 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,Z3946,Z1439,Z1439⟩⟩,⟨⟨Z244,(R (R (R Z2112 u97 97) u107 107) u109 109),Z244,Z244⟩,⟨(R u79 Z755 79),Z2767,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1235,(R (R Z3120 u123 123) u128 128),Z1235,Z1235⟩,⟨Z1520,Z4048,Z1520,Z1520⟩⟩,⟨⟨(R Z429 u137 137),Z2269,(R Z429 u137 137),(R Z429 u137 137)⟩,⟨Z815,(R u63 (R u39 Z2826 39) 63),Z815,Z815⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z3227 u125 125) u128 128),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R Z1629 u160 160),(R (R Z4140 u48 48) u112 112),(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨(R u43 Z522 43),Z2525,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1037,Z2958,Z1037,Z1037⟩,⟨(R (R Z1392 u95 95) u123 123),Z3318,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1948 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z646 79),Z2690,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1182,(R u63 Z3031 63),Z1182,Z1182⟩,⟨(R Z1470 u157 157),Z4019,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z2151 98),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2787,(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u90 Z1264 90),(R u63 Z3128 63),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u90 Z1533 90),Z4060,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R u45 Z2300 45) u47 47) u173 173),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z917,(R Z2884 u184 184),Z917,Z917⟩,⟨(R u90 Z1337 90),(R u63 Z3236 63),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1646,Z4159,Z1646,Z1646⟩⟩,⟨⟨Z546,Z2594,Z546,Z546⟩,⟨Z1065,(R Z2962 u123 123),Z1065,Z1065⟩,⟨Z1401,Z3495,Z1401,Z1401⟩,(R u98 Z1829 98)⟩⟩,⟨⟨⟨Z174,Z2053,Z174,Z174⟩,⟨(R Z669 u109 109),(R Z2724 u181 181),(R Z669 u109 109),(R Z669 u109 109)⟩,⟨Z1201,(R Z3094 u188 188),Z1201,Z1201⟩,⟨(R (R Z1495 u95 95) u125 125),Z4031,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2161 98),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z791,(R (R Z2805 u86 86) u114 114),Z791,Z791⟩,⟨Z1273,(R u63 (R u45 Z3140 45) 63),Z1273,Z1273⟩,⟨(R u90 Z1545 90),Z4073,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u65 Z452 65),Z2374,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z960,(R (R Z2906 u119 119) u128 128),Z960,Z960⟩,⟨(R Z1366 u155 155),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4167,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z565,Z2624,Z565,Z565⟩,⟨(R (R Z1074 u81 81) u86 86),Z2994,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u90 Z1423 90),(R (R Z3909 u48 48) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u98 Z1839 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076487 ok2076487)
