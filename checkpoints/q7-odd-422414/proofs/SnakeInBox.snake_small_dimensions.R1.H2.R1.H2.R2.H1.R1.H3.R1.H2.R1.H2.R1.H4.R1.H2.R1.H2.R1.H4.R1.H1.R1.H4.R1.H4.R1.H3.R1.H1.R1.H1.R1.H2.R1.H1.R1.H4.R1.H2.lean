import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 11275468937) (lf 2015470) (lf 11275468937) (lf 11275468937)) (node (lf 132504104607913) (lf 131956831289446) (lf 132504104607913) (lf 132504104607913)) (lf 62128917192783) (lf 16040911023)) (node (node (lf 2214797329) (lf 1245208) (lf 2214797329) (lf 2214797329)) (lf 1107986675685277862) (lf 66526963769369) (lf 139104933028021)) (node (node (lf 126455515512999) (lf 126456051843126) (lf 126455515512999) (lf 126455515512999)) (lf 136902151184553) (lf 135255904018598) (lf 16712130775)) (node (node (lf 4058562945784431820814) (lf 2031736) (lf 4058562945784431820814) (lf 4058562945784431820814)) (lf 516143) (lf 138554573168812) (lf 8389615731))) (node (node (node (lf 13892968591) (lf 8658067521) (lf 13892968591) (lf 13892968591)) (node (lf 12215287987) (lf 136355548954736) (lf 12215287987) (lf 12215287987)) (lf 132506252353743) (lf 4722875450107657584688)) (node (node (lf 6510092321) (lf 138548666662936) (lf 6510092321) (lf 6510092321)) (lf 1515577) (lf 136354006220952) (lf 8121147507)) (node (node (lf 15637749927) (lf 138550679928886) (lf 15637749927) (lf 15637749927)) (lf 67074370453546) (lf 136905372803241) (lf 16577880247)) (node (node (lf 1071953480082866318) (lf 131955220676686) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 4722659250934043246624) (lf 7584210991) (lf 16980549821))) (node (node (node (lf 1474709) (lf 8657969249) (lf 1474709) (lf 1474709)) (node (lf 16443154611) (lf 138555109113976) (lf 16443154611) (lf 16443154611)) (lf 135804250415255) (lf 1990771)) (node (node (lf 1482925) (lf 117659421818926) (lf 1482925) (lf 1482925)) (lf 136901614297269) (lf 6376054863) (lf 7986896999)) (node (node (lf 15637881001) (lf 126456722931776) (lf 15637881001) (lf 15637881001)) (lf 1024061) (lf 1949932) (lf 2039929)) (node (node (lf 106114751783085) (lf 133055269191766) (lf 106114751783085) (lf 106114751783085)) (lf 12953551024) (lf 1974511) (lf 1056863))) (node (node (node (lf 14429905047) (lf 1179664) (lf 14429905047) (lf 14429905047)) (lf 16443220149) (lf 1777753) (lf 16510771378)) (node (node (lf 100617059377319) (lf 1490998) (lf 100617059377319) (lf 100617059377319)) (lf 136901614297241) (lf 4353927054535982366758) (lf 7986798647)) (node (node (lf 15906218155) (lf 1835104) (lf 15906218155) (lf 15906218155)) (lf 138551150149804) (lf 16980517101) (lf 136905641238713)) (node (node (lf 132504104607919) (lf 131956428636256) (lf 132504104607919) (lf 132504104607919)) (lf 15973613775) (lf 1958119) (lf 909375)))) (node (node (node (node (lf 1171471) (lf 8658067577) (lf 1171471) (lf 1171471)) (node (lf 8855234388183685070992) (lf 133056342933606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53331750412305) (lf 16040714415)) (node (node (lf 4362346521) (lf 117657945423896) (lf 4362346521) (lf 4362346521)) (lf 1107986675685277846) (lf 136904298930391) (lf 138554908754100)) (node (node (lf 126456052383911) (lf 131953610063926) (lf 126456052383911) (lf 126456052383911)) (lf 136902151184537) (lf 66528037642343) (lf 16712130743)) (node (node (lf 97318524510351) (lf 2064508) (lf 97318524510351) (lf 97318524510351)) (lf 4228309039) (lf 1957999) (lf 1024123))) (node (node (node (lf 113261375783055) (lf 8658034801) (lf 113261375783055) (lf 113261375783055)) (node (lf 16241819827) (lf 138554572243056) (lf 16241819827) (lf 16241819827)) (lf 123709085573265) (lf 1085498367919587504)) (node (node (lf 35736342700049) (lf 105564793733166) (lf 35736342700049) (lf 35736342700049)) (lf 66524816023607) (lf 2072801) (lf 8121147495)) (node (node (lf 12416589993) (lf 1572928) (lf 12416589993) (lf 12416589993)) (lf 1548349) (lf 131957033582760) (lf 16577781975)) (node (node (lf 1071953480082833550) (lf 138552290541646) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 106115557171377) (lf 7449927759) (lf 16980484285))) (node (node (node (lf 47832447000599) (lf 8657969217) (lf 47832447000599) (lf 47832447000599)) (lf 12685090997) (lf 16510550231) (lf 16510779635)) (node (node (lf 12081004712) (lf 126455514972206) (lf 12081004712) (lf 12081004712)) (lf 106115288719529) (lf 1843297) (lf 7986896983)) (node (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (lf 8389140541) (lf 15973843114) (lf 4722911483303528431672)) (node (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (lf 12953518256) (lf 16175194343) (lf 1056831))) (node (node (node (lf 972878684850667656) (lf 113259361976336) (lf 972878684850667656) (lf 972878684850667656)) (lf 1499191) (lf 66526963769431) (lf 68727597867123)) (node (node (lf 127005875314855) (lf 113261912113206) (lf 127005875314855) (lf 127005875314855)) (lf 106115288703129) (lf 135255904026855) (lf 7986667575)) (node (node (lf 12685025453) (lf 1884262) (lf 12685025453) (lf 12685025453)) (lf 532543) (lf 16175177901) (lf 1121531563521933496)) (node (node (lf 106114751766673) (lf 133055940280416) (lf 106114751766673) (lf 106114751766673)) (lf 13960339598) (lf 1958095) (lf 778303)))) (node (node (node (node (lf 11745239183) (lf 8658067569) (lf 11745239183) (lf 11745239183)) (node (lf 7717969971) (lf 136354877866086) (lf 7717969971) (lf 7717969971)) (lf 62127843434513) (lf 4722875450107926216784)) (node (node (lf 6509830169) (lf 123155503644696) (lf 6509830169) (lf 6509830169)) (lf 1107986675685179542) (lf 123709622509721) (lf 138555110105268)) (node (node (lf 11879653543) (lf 133053121708086) (lf 11879653543) (lf 11879653543)) (lf 9150418326558640242840) (lf 136905372803303) (lf 16577880295)) (node (node (lf 792729753094504590) (lf 123159127523406) (lf 792729753094504590) (lf 792729753094504590)) (lf 4722659250934311747616) (lf 7584211047) (lf 1007731))) (node (node (node (lf 97316511015049) (lf 8658034785) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622771) (lf 136355683172466) (lf 12416622771) (lf 12416622771)) (lf 131955422773392) (lf 1085498367919390896)) (node (node (lf 1417385) (lf 1425454) (lf 1417385) (lf 1417385)) (lf 66524279136281) (lf 2064608) (lf 8121147479)) (node (node (lf 11879653513) (lf 113262583201856) (lf 11879653513) (lf 11879653513)) (lf 532541) (lf 136355080093864) (lf 16577781943)) (node (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 106115490054320) (lf 7449927727) (lf 139104597409980))) (node (node (node (lf 12282175639) (lf 8657838145) (lf 12282175639) (lf 12282175639)) (lf 16443187381) (lf 14497276054) (lf 135256306770098)) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (lf 106115288719513) (lf 4722803383716452892704) (lf 7986896951)) (node (node (lf 11678351531) (lf 1687630) (lf 11678351531) (lf 11678351531)) (lf 139101174472885) (lf 1949866) (lf 4722911483302723125304)) (node (node (lf 106114751783081) (lf 138552827412566) (lf 106114751783081) (lf 106114751783081)) (lf 56630687948871) (lf 16175194319) (lf 1007711))) (node (node (node (lf 972878684850651272) (lf 131951059927056) (lf 972878684850651272) (lf 972878684850651272)) (lf 4353710854812276670486) (lf 53332287348761) (lf 139104933028083)) (node (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (lf 136902151184565) (lf 1108016365787996326) (lf 16712130803)) (node (node (lf 15906349229) (lf 1966192) (lf 15906349229) (lf 15906349229)) (lf 4362592303) (lf 16980484269) (lf 1121531563521802424)) (node (node (lf 132504104607917) (lf 136354475212896) (lf 132504104607917) (lf 132504104607917)) (lf 15973605518) (lf 1958063) (lf 4722915986902753198142)))) (node (node (node (node (lf 13892722831) (lf 8658067553) (lf 13892722831) (lf 13892722831)) (node (lf 133602945179827) (lf 138553901154406) (lf 133602945179827) (lf 133602945179827)) (lf 62128917192721) (lf 4722875450107926020144)) (node (node (lf 6509830161) (lf 136349643374616) (lf 6509830161) (lf 6509830161)) (lf 1107986125593821334) (lf 136904298930329) (lf 2023543)) (node (node (lf 12416524455) (lf 136351656640566) (lf 12416524455) (lf 12416524455)) (lf 67074370535474) (lf 136904835915945) (lf 16577880279)) (node (node (lf 1071953480082866342) (lf 126457662455886) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 4722659250934311682080) (lf 7584211023) (lf 576529479968391228))) (node (node (node (lf 114910844559497) (lf 8658034753) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058227) (lf 138554706460786) (lf 12685058227) (lf 12685058227)) (lf 131956429430928) (lf 1085498367650955440)) (node (node (lf 1482921) (lf 113261375242286) (lf 1482921) (lf 1482921)) (lf 106115288719541) (lf 6510338127) (lf 8121147447)) (node (node (lf 15637815465) (lf 117660629778496) (lf 15637815465) (lf 15637815465)) (lf 8389140541) (lf 136355549880488) (lf 16577650871)) (node (node (lf 62126769446959) (lf 126458199326806) (lf 62126769446959) (lf 62126769446959)) (lf 12953551032) (lf 7449731119) (lf 1056887))) (node (node (node (lf 14429659287) (lf 83572547584016) (lf 14429659287) (lf 14429659287)) (lf 12685058197) (lf 16510541974) (lf 135256306770098)) (node (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (lf 136902151184567) (lf 15101264080) (lf 7986798679)) (node (node (lf 12684992683) (lf 1753174) (lf 12684992683) (lf 12684992683)) (lf 139101174472877) (lf 1941613) (lf 136905775456441)) (node (node (lf 106114751783057) (lf 126458870415456) (lf 106114751783057) (lf 106114751783057)) (lf 4058707078566841466894) (lf 16175194287) (lf 974943))) (node (node (node (lf 1228942) (lf 138548129792016) (lf 1228942) (lf 1228942)) (lf 101717107859607) (lf 66526426882073) (lf 136905641320629)) (node (node (lf 100067236446375) (lf 123157516910646) (lf 100067236446375) (lf 100067236446375)) (lf 106115288604825) (lf 135255501365414) (lf 16712130791)) (node (node (lf 1433647) (lf 1982578) (lf 1433647) (lf 1433647)) (lf 516151) (lf 139104396091565) (lf 1121531562716496056)) (node (node (lf 106114751733905) (lf 138553498501216) (lf 106114751733905) (lf 106114751733905)) (lf 1712209) (lf 16040911055) (lf 2023663)))))
set_option maxRecDepth 65536 in
private def p2400952 : Prog := (q (q (q (q (q (q (q (q (w 0xa4e0b2816704cd 0xa5613b814304f9 0x53a14bc16503f9 0x1bc07442998092) (w 0x8ae070822a81d3 0xa6e0d581ad04dd 0xa6c14281b704e5 0xa7604680888537)) (q (w 0x80214fc15902a1 0x5c00f42a18396 0x39e06d80e68547 0x362152c08101e5) (w 0xa9e07780f300b6 0x3c2154c13104ad 0x91a155c0d700e2 0x8f611f823d0236))) (q (q (w 0x802156c1c90401 0x58c10042af8306 0x81c101827c8563 0x82c108827c8567) (w 0x8cc0a28234856b 0x4604b8010846b 0x25e12d816504b9 0x45a008c0110039)) (q (w 0x5340c5401d839e 0x6dc0d88270856f 0x9e410682888573 0x66c0e942b5856a) (w 0xb401880c483a7 0x31e04280c6818b 0x95215dc09301b1 0x3f4097c259025e)))) (q (q (q (w 0x57402a42bd83fe 0x240ff815502a2 0x57615e812d025e 0x75215ec03700c1) (w 0x13c0ef42bf823e 0x55402c816083bf 0x3e4084816182a2 0x3ea160c12b02f6)) (q (w 0x3f207dc10b000e 0x3e20c1c1830012 0x3c2161c1750212 0x3ba162c0f30126) (w 0xa7614e8089011e 0x7a60f480990349 0x31404a804b0065 0x2560f480f101de))) (q (q (w 0x7fc0f4c1230225 0x65c0e9825e858f 0x88404a829d015a 0x6400b81190472) (w 0x45c13082630226 0x7fc0fb81f10256 0xaa412a4095858e 0x74e05980ee832f)) (q (w 0x7c6079805b01dd 0x2561608095032d 0x7f20fbc17b01f1 0x83c07242a98352) (w 0x50c09081d481cb 0xb060d581fc841f 0x7f20c2c1010309 0x5ec10042c783c6))))) (q (q (q (q (w 0x63c02880f28593 0x61a028c1ff0102 0x10405042cb8202 0x6161088184859b) (w 0x802167c1710401 0x21c0ca42d182f2 0xa640a04195833e 0x1240a5419f8276)) (q (w 0x66404881a48533 0x1c08741a58326 0x5e40e28200800f 0x77605b81dc821f) (w 0x83e0d5820d041d 0x39a0c7c14d031d 0x11405042d3819e 0x1b406580f085ab))) (q (q (w 0xb660ba820085af 0x5cc16dc1cd0401 0xb6e0bc82da85bb 0x20a16fc1e503f9) (w 0xb8607980ef00b6 0xa7a171c1b303f9 0x5c415642e582e2 0xba60e582d085cf)) (q (w 0x802008c01101dd 0x23404541bf837e 0x3ca046c0a7014a 0x2c40ed40a78186) (w 0x59c11a40b18342 0x13c0a541a182d6 0x55402c8054846b 0x1660bd805582a2)))) (q (q (q (w 0x802175c0b701dd 0x68c0ed42ed834e 0xbbe0e182008347 0x7a178c08b0141) (w 0x3417042f3802a 0x3600d801f009a 0x3ba00dc1b105bd 0x57410040bb8176)) (q (w 0xb403982b682bb 0x64c0488088805b 0x5f410040738332 0x504024803e8123) (w 0x5ec097403f8276 0x22c051404982ba 0x234020802f008e 0x28e03780e6811b))) (q (q (w 0x152073c0370271 0x6740c9412f82e2 0xb1a0a0c1bd0277 0x3d407b415d840a) (w 0xb7e08281888327 0x8e2009c0130139 0x604021409d81be 0x272034c06900ca)) (q (w 0x5dc01640df816a 0xbd60bb8066805b 0x1020c2c1430309 0x93a004c01f0012) (w 0x92a020c25101ea 0x57c01640df81be 0x12c023806482bf 0x40c0838268808f)))))) (q (q (q (q (q (w 0x37e06d80de80cb 0x8aa00ec0190039 0x604100410381b6 0x8ae00e809c820f) (w 0x1a2127c1590315 0x6740f64047808e 0xbde06080f280d3 0x62214cc29903b5)) (q (w 0x5cc0c5418982d2 0x83414842f9828a 0x52a159c2b304fe 0x89217dc17502fe) (w 0x9f208fc11b023e 0x47608f8227023a 0x47e13681210445 0x9ca090c0b301e5))) (q (q (w 0x3b208ec11d023e 0xca038c07101ae 0x6f40cc411f80ba 0x8960e381988447) (w 0x89e12181010475 0x68204ac0950091 0x70c05841a182de 0x9f600c82568163)) (q (w 0x772169c20905a5 0x5c412741dd8386 0xbf60e38072849f 0xfa16fc16705bd) (w 0x80c154403f82fe 0xbfe10481e68553 0xb1a180c17b02c1 0x374074430381b6)))) (q (q (q (w 0xfe0e5803e81bb 0xc0a074c1e10551 0x84c06e42a98412 0xbfe06982fe81bb) (w 0x8b208fc11f0319 0xb14059811f02ee 0x27407080f301e2 0x2bc07640ff81fe)) (q (w 0x6360578032823f 0x3fc12543038166 0x36c12540ff81b6 0x3cc04f801e860b) (w 0xc1404e817700d6 0xc12035c0e1045a 0x2dc0794307858a 0x62c01e814d0613))) (q (q (w 0x27402b805d00ce 0x53618283070066 0x2dc0ad82dd0059 0xc1c019814d01da) (w 0x2740908305013a 0x384116402d860a 0xc12016c02d029b 0x64c118415b81e6)) (q (w 0x5d4119822f0456 0xc016817302ee 0x3840fd81f900d6 0xe415b402d81fe) (w 0x272035c177007a 0xf414c40e185de 0xc2404e40ff8386 0x3840be810282e7))))) (q (q (q (q (w 0x53c09e40e182e6 0x3c402b83028207 0xc1404e806702b6 0x50c148413d82fa) (w 0x83c110414f850e 0x5ce12e825b04c2 0x9640868129026d 0x240b9801f000a)) (q (w 0xf405480df0456 0x27c01680e10072 0x53404e813d02b6 0xb60cd81e68013) (w 0x76a04ec18304a9 0x41404e409f8132 0x240a680770432 0x37e002801e813b))) (q (q (w 0x27606d809d0495 0x54206dc0d501dd 0x7cc0c3815703fe 0x274004806d03f2) (w 0x274048814c813b 0x95c13e8116813b 0x27403c825c81c3 0x261828009029a)) (q (w 0x3b204ec1c3059d 0xa82076c0c100ea 0x5f4177410d8302 0x3cc02680108253) (w 0x4f609b8048809b 0x3bc06a80d70065 0x6f40ce81da829b 0x31e0f280c682b7)))) (q (q (q (w 0x5340a48081049d 0x2f40608032829b 0xca0bac14d02e7 0x7641274187817a) (w 0x35c03e814d03da 0x4e20a6c15902ea 0x85a09cc0370372 0x572012c027004a)) (q (w 0x25410040278012 0x57603d80f082b3 0x3de07a816b01ed 0x78c0bac00903f9) (w 0x6760f281748327 0xb4a063c009018d 0x34406341bd80de 0x7660e482b081a3))) (q (q (w 0xb320cac1c30329 0x2400d4087810e 0x1ae03582f48037 0x56a0f3c1a904e1) (w 0x52c05841ed846a 0x52e00482968163 0x28604780930141 0x2dc0a280790599)) (q (w 0x6cc14641f98386 0x16c17c420f835a 0x40410e421780ba 0x9e2032c0650436) (w 0x5b415e421b840a 0x8ae03782ca843b 0x9a2032c0650269 0x39a117c16f02d2))))))) (q (q (q (q (q (q (w 0xec17840e781ea 0x83c0f3827281eb 0x9bc0d9828283cf 0x1740c5420f8572) (w 0x6d40d882408317 0x844103828a8463 0x2ee06a80ba8467 0x20a11ac0150149)) (q (w 0xa2a018c02f0062 0x78c1474083858e 0x5a412e424f83ca 0x57606b815c84df) (w 0xa1a138c0b30549 0x56a139c275036e 0x43c14d427d85f6 0x6a40d58282850f))) (q (q (w 0x6c60d8828c8507 0x3d601781cd01e9 0x6c614181b10509 0x7c403f808701b1) (w 0xb32043c0ef01e6 0x72409d408b8116 0xa0e00c81168277 0x17c09742858392)) (q (w 0xa5e099812c851f 0x62e03e818b01e1 0x984131800901d1 0x73c16740e984be) (w 0x3a613780e88533 0x660e780190119 0x3da046c0090191 0x2fc02640c98262)))) (q (q (q (w 0x3de0a481f8809b 0x872098c16f0455 0x5ac07340e381c6 0x5260d581d481cf) (w 0x41a0d1c0b70345 0x84c0984107839a 0x39e0db80e68263 0x46408e80150019)) (q (w 0x5a40ce400d81e6 0xb940f3825d04be 0xc408f4119852e 0x114019403181aa) (w 0x3cc06a80d705e2 0x46405b81c305d6 0x2d400640d5852e 0x1fc090400d823a))) (q (q (w 0x35e05780da80ff 0xb8401280450469 0x2d401240db81e6 0x34164806501b6) (w 0x4cc06a81c9059e 0x1fc019400d80be 0xa5c06b800d02ba 0x7414b80d50276)) (q (w 0x960a782be801b 0x5d2032c28f01d1 0x9e40d981e102d2 0x34136827b04fe) (w 0xbc02781a281ab 0xb8c12b40db8386 0x8ba074c24f0012 0xb8412f80e901f6))))) (q (q (q (q (w 0x3cc06d805f01aa 0x76a06ac065016e 0x70c047809901ee 0x51404540e9816e) (w 0x36c06a80e90346 0x70c05b82eb01e6 0x962032c05f00ca 0x36e00680d58256)) (q (w 0x414064406580ca 0x53c16f826a8193 0x7f40f180e9843e 0x2408782c90106) (w 0x3bc036818d00f6 0x1940e481d301e2 0x1940ec8065050e 0x1ee03281c9059e))) (q (q (w 0x43c07bc29b004d 0xb2403f80e900ca 0x1b4032810f0392 0x43c14d80090106) (w 0x21c170408380ca 0x17c075810f0106 0x1ee03d80650392 0x3dc13a80250451)) (q (w 0x9c14840258536 0x3cc05a80a9004a 0x194087829b00f6 0x940c9828a804b) (w 0x764032810f0536 0x1940e482cf00ca 0x604081402581b6 0x9a201ec1cd007a)))) (q (q (q (w 0x196149828102d6 0x93c0f3830103fa 0x1d401e407b8012 0x5f40a9403d80f6) (w 0x3c406c805700ba 0x94116803d058a 0x1e41628032807b 0x1aa03dc271045a)) (q (w 0x3c4116805d00ae 0x9401e807b00fa 0x1760be82ac807b 0xf601e8025045a) (w 0x5d2035c2c900c9 0x73c035824f0362 0xf40e781a5007a 0x2cc07a406b85b6))) (q (q (w 0x1ac14c803c80fb 0x8b400c8024807b 0x1ae16a82cc8033 0x6411682850049) (w 0x9740f2814a8033 0x17414d825b04be 0x17412f40258032 0x97a041c1e500bb)) (q (w 0x79413d408783ca 0x1d603a80f28153 0x6401281cf0121 0x17c0af807a804b) (w 0xb6c01e80250032 0x40402c82548033 0x96c03781430312 0x97400c824b045a)))))) (q (q (q (q (q (w 0x96c04b82c0804b 0x98401280830012 0xf6020824c804b 0xb2020c2e70049) (w 0x97c131824b019e 0x941728019049e 0x4ac024402d8082 0x740cb83010083)) (q (w 0x1ec161804880f7 0x1ee0b8807a8107 0x802041c083032d 0x1ee04181cf00f6) (w 0x982041c1cd033d 0x8c07240b58246 0x1ec11c40d381a6 0x7ec069826281b3))) (q (q (w 0x92a069c0490256 0x88405680d302b2 0x36e02480b5024a 0x5540288063031d) (w 0x7c1258161025e 0x7fc0e5811101a6 0x4ac05a80ad01b6 0x36402481250442)) (q (w 0x3e400fc197027a 0x65a00fc01f02f6 0x12400f81370246 0x7d417f401f83ee) (w 0x3c406282ba80a3 0x7a4024406381e6 0xbf40cb40ad8382 0x66c02840b580f6)))) (q (q (q (w 0x2d4130826304be 0x15403c816080a3 0x144125809500c6 0x2b40cb405180f6) (w 0x424180405180a2 0x7c024805100c7 0x49400b811480a3 0x18c0cb80510092)) (q (w 0x7e020801f0092 0x80c145404183fa 0x81414440498416 0x7c01340518406) (w 0x18e04082f6804f 0xbda03dc01f02e9 0xa42040c0c103be 0x2fc03a40498092))) (q (q (w 0x964106826080eb 0x1260288048812b 0x146119821b04fd 0x7b2056c02904f1) (w 0x6d4146404b8096 0x6a412340b5835e 0x4d205ac0b5048a 0x7c00d40bf803e)) (q (w 0x31600f82a88037 0x62006c01f0019 0x7c0164019803e 0x7e00f8024805b) (w 0x9613182090495 0x34e0798079025d 0x2f40eb818b0065 0xb3c0b880d30182))))) (q (q (q (q (w 0x306083822c817b 0x102069c1690081 0x6040df40d982de 0x96410a824a81b7) (w 0x31a012c0250256 0x44c12b40cd819a 0x3940e0825681cb 0x3a60db804081cb)) (q (w 0x3ae00481e50081 0x27a07ac20504d5 0x10c03340938126 0x19e0b580408087) (w 0x6204fc1f10049 0x6d403d40f78386 0x4060a1813881f7 0x10602081b304bd))) (q (q (w 0xbc2081c02500f5 0x3ca025c0450096 0x16c019410580ee 0x42603f80f3020f) (w 0xb82088c0f70591 0x3e2022c0f3008a 0x23c083410b8216 0x2dc17580f300fe)) (q (w 0x23e088825480ff 0x41e06b810905d5 0x2dc134820504d6 0x1ac0bf810a8213) (w 0x70c05b810501e6 0x14405b810680d7 0x146047810900d6 0x1ae12e820b04c1)))) (q (q (q (w 0x23c035807f00a1 0x14401c804480a3 0x13c07940398166 0xbc01c82f102b6) (w 0x9a201cc1c30166 0xe4153404581ea 0x23c03580b3005e 0x13e035808e8073)) (q (w 0x70c0bf827d0115 0x95405b803105de 0x244027803900a2 0xaba018c04f0386) (w 0xc402282e10386 0x14401c804f016e 0x2840774031811e 0xb640184039815e))) (q (q (w 0x3dc16182b2808b 0x11601880450386 0x252027c2b30031 0xb940224051829a) (w 0x92018c2550062 0x84c0514045817a 0x1fe0b9802480d7 0xb2028c0510049)) (q (w 0x6dc033402d841a 0x23e04b807a80cf 0x51c0e1803b027d 0x12603f80488077) (w 0xad2016c1d10059 0x13c00c805180a2 0x4ac1018262809f 0x66130804f0032)))))))) (q (q (q (q (q (q (q (w 0x6405b81c30095 0x56c03e402f805e 0x12e00c80b7028e 0x13e00c81c305a1) (w 0xcc017c04b005d 0x6405b80f301ae 0x6405b809f04c6 0x95a025c25d040a)) (q (w 0xc40d0804b0082 0xe40ca80ff0246 0x2640ee81c30126 0x2dc079805b0066) (w 0x654127801905d6 0x3cc175805b0066 0xe60048019016e 0xc6018806704b5))) (q (q (w 0x95a02dc1e304c5 0x48c01d805b0062 0x640e180390102 0x62018c0090096) (w 0x1c404540398612 0x70c01780b10066 0xe400c80b703da 0x962017c04f0062)) (q (w 0xbc025822d001a 0x3600c81c30122 0x36006809d0031 0x91200cc1570261) (w 0x504043402f83ca 0x3a4128403180b6 0x55201cc009004a 0xbf412f403b83fe)))) (q (q (q (w 0x6ec12b81b50097 0x6e412d404f8136 0x50c105814880e3 0x1fe112825e80fb) (w 0x206131820304c1 0x22e131820504b9 0x92048c19904bd 0x84412c409381e2)) (q (w 0x48c072409784ba 0x7bc009409984ae 0x21401b809903e6 0x88c0bc825f04b6) (w 0x8e402f829d00aa 0x7a2009c025001a 0x4c11040378382 0x82c172825c8027))) (q (q (w 0x97a040c2610102 0x4c0404099821e 0x4400780008027 0x49c053804d026e) (w 0x9400980810186 0x96410382628003 0x25c0008025029a 0x600080950002)) (q (w 0x61a007c12b00a1 0x8b4012800f01da 0xaac01280ef0002 0x3e0128001045a) (w 0x5f400781eb02a1 0x22a007c001045a 0x4116801180f2 0x22a009c00f004a))))) (q (q (q (q (w 0x85c021404d801e 0x3cc078806302e6 0x4c0408025001a 0x4116804d02ee) (w 0x10e07980248027 0x24a022c0450101 0x114021804900ae 0x8b40088013001e)) (q (w 0x600780250002 0x407d400f81b2 0x4e00080ea8023 0x97a012c00100f5) (w 0x405f4043838e 0x1260e2825e808b 0x6a026c2ad04bd 0x1a412f401b8002))) (q (q (w 0x15e0c881e680a3 0x6c2031c191041d 0x404740698322 0x1ee0c880a880f3) (w 0x21a00fc001003d 0x64405a40818322 0x1ce039825e810f 0x19a045c14104bd)) (q (w 0x402040678002 0x64401740418322 0x600080d2805f 0x21e01780870049) (w 0x8e12580230441 0xa613b802904a1 0x90a047c06f0495 0x24033409382ce)))) (q (q (q (w 0x106004804080cf 0x2030c00900c1 0x2400740018012 0x3e006829c8013) (w 0x95a04ac1650201 0x18c01240418082 0x17602e822c80c7 0x25e12a816704b9)) (q (w 0x232024c04900e5 0x124040808500a6 0x8e2024c09b0472 0x952024c04905b6) (w 0x6dc07040098012 0x7c06a405384b6 0x14c06282630116 0x6c039800d0496))) (q (q (w 0x7fc0b1817d025e 0x154029c04904b6 0x1ce02d802480ab 0x15612a818300a9) (w 0x95c01bc03704c1 0x21612d81b70356 0x9840ab818504b9 0x5ac0188151053e)) (q (w 0x1ce0958072811b 0xbb412d805502d6 0x9204dc04900a6 0x26c12c812d011a) (w 0x1540b5805305da 0x22024c04904b6 0x12c0da81e500b2 0x26006805f0472)))))) (q (q (q (q (q (w 0x11a010c0210431 0x340828077000a 0x8b411080210092 0x10c08b40058012) (w 0x31a004c005002e 0xfc12d80e305ae 0xa8c001822d001a 0x3411c82a30016)) (q (w 0xca010c009000a 0x2ec01082ab00ea 0x38c12d4021800a 0x32c07882e900da) (w 0x8b4044807f018e 0x8e405d802101be 0xa8c0018017001a 0x3441314005800a))) (q (q (w 0x3411c80050012 0x260388024800b 0x92c11c80cd0095 0x92002c005003a) (w 0x1240aa401780ae 0xce049823a8043 0x8b201fc1810459 0xbc0124047821a)) (q (w 0x9940b3827880a7 0x15e0c1822c80ab 0x15e02b805f00b1 0x1660d382d10461) (w 0x5ec07c800701f9 0x460408010800f 0x25c008803b0121 0x1e024800f000e)))) (q (q (q (w 0x124007c17102a9 0x12400780068023 0x260b68008800f 0x2a007c17d0459) (w 0x37c116400b80be 0x12606d822c8077 0x95a02fc1290459 0x3c010406d800a)) (q (w 0x1c006823880eb 0x9c13140078256 0x44027825d000e 0x1c0b18020800f) (w 0x902003c00d0472 0x1f4014400d8036 0x46c05680ab000e 0x9e003824a8037))) (q (q (w 0x2ac12e80dd00e9 0xf404a4027804e 0x6c003825104a6 0x1d4013800500da) (w 0xa54073400580ae 0x1413b827904ca 0x1d402b802700da 0x16095801104c2)) (q (w 0x16c12d800900e9 0xc403c4005800a 0x160088071000a 0x1600281790041) (w 0x1ac065801900a1 0x4600282388013 0x92200cc26f0049 0x6e0028243037a))))) (q (q (q (q (w 0x15c0028033010d 0x5c023801e8043 0x19200bc1e50042 0x15c00780170106) (w 0xcc029400f8042 0x8c200bc00500ae 0x5e00780170092 0x3e00b805f001d)) (q (w 0x8fa00bc0150075 0x1ec0208005003a 0x3e02b800f00aa 0x1401780590001) (w 0x86002800f0486 0x15c007822f0025 0x1a416d8020804f 0x740104027804e))) (q (q (w 0x9c01881028043 0x1c01082570366 0x3e02b800f045e 0x42010c01f0021) (w 0x3c010803f009a 0xa0a010c01100be 0x9e007804b0086 0x11400d80090479)) (q (w 0x1c11b823b044e 0x840078057000a 0xe200dc01f004e 0x15c010822f000e) (w 0x6c018802704ae 0x99c0db80008053 0x9ca000c03100ae 0x4004801905a6)))) (q (q (q (w 0x6c018802900de 0x84007802704ae 0x400780988003 0x4a000c25904ba) (w 0x2602b806500d2 0x194002801d0019 0x24018806300ae 0x42004c05700ca)) (q (w 0x98a004c00900ba 0x92c12e81bd0256 0x2600080070012 0x360e68179033d) (w 0x3e00480050472 0x1ac04580cf04c5 0xdc12b80250366 0x25c00781d10062))) (q (q (w 0x8e4125825d0182 0x1400380010012 0x3400f400180ae 0x25c039400984b2) (w 0x240368261035a 0x4002823900ae 0x324060825a8013 0x88417980030016)) (q (w 0x95403682190056 0xc01a80608017 0x5c179808f014a 0x8c0e180b9002a) (w 0x97404b800b0012 0x1c00082390496 0x96a000c057000a 0x95c02b825500ce))))))) (q (w 0xb41308031003a 0xb7412c80050472 0xe00282390002 0x5ac001808500e5) (w 0xb7402b825504b6 0x280010472 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400952 : (runProg 5 (evenMask 217) (s2400952,get4 s2400952 0) p2400952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h97 h109 h111 h117 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u82 := Z884
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u81 := (R u97 Z3992 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u110 := (R (R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111) u125 125)
  have u77 := (R (R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111) u125 125)
  have u46 := (R u110 Z2329 110)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u14 := (R u97 (R Z3948 u78 78) 97)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1226,Z4154,Z1226,Z1226⟩,Z2019,(R u127 Z2850 127)⟩,⟨⟨(R u14 Z788 14),(R u97 Z3927 97),(R u14 Z788 14),(R u14 Z788 14)⟩,(R Z1389 u95 95),Z2242,Z3004⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z4044,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,Z1438,(R (R Z2646 u99 99) u113 113),(R u127 Z3050 127)⟩,⟨⟨(R Z1154 u151 151),(R u97 Z4100 97),(R Z1154 u151 151),(R Z1154 u151 151)⟩,(R u63 (R u29 Z1568 29) 63),(R (R Z2805 u102 102) u114 114),(R u63 Z3125 63)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R u63 Z3268 63),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u93 93),Z4163,(R (R (R Z1282 u73 73) u81 81) u93 93),(R (R (R Z1282 u73 73) u81 81) u93 93)⟩,Z2045,(R Z2884 u184 184)⟩,⟨⟨(R u14 Z793 14),Z3939,(R u14 Z793 14),(R u14 Z793 14)⟩,Z1394,(R (R Z2273 u100 100) u106 106),(R u63 Z3019 63)⟩,⟨⟨(R u82 Z1000 82),Z4049,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R u29 (R Z1473 u13 13) 29) u157 157),Z2691,(R u127 Z3057 127)⟩,⟨⟨(R Z1179 u95 95),Z4110,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R Z1631 u160 160),(R u63 Z2815 63),(R u110 Z3222 110)⟩⟩,⟨⟨⟨(R (R (R (R Z510 u66 66) u73 73) u78 78) u106 106),(R u63 Z3272 63),(R (R (R (R Z510 u66 66) u73 73) u78 78) u106 106),(R (R (R (R Z510 u66 66) u73 73) u78 78) u106 106)⟩,⟨(R u82 Z1323 82),Z4167,(R u82 Z1323 82),(R u82 Z1323 82)⟩,Z2206,Z2912⟩,⟨⟨(R u82 Z910 82),Z4023,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1424,(R u63 Z2399 63),(R u63 Z3029 63)⟩,⟨⟨(R u82 Z1011 82),Z4073,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u29 (R u14 Z1510 14) 29),(R (R u117 (R (R Z2747 u101 101) u113 113) 117) u125 125),Z3071⟩,⟨⟨Z1210,Z4121,Z1210,Z1210⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 (R u117 Z2834 117) 127),(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R u97 Z3905 97),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u82 Z1332 82),Z2223,(R (R (R Z2964 u105 105) u113 113) u125 125)⟩,⟨⟨Z948,(R u97 Z4037 97),Z948,Z948⟩,Z1430,(R Z2619 u179 179),(R u63 Z3036 63)⟩,⟨⟨(R u82 Z1109 82),(R u97 Z4086 97),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R Z1551 u78 78) u93 93),(R u117 Z2781 117),Z3112⟩,⟨⟨Z1217,Z4137,Z1217,Z1217⟩,(R (R (R Z2005 u99 99) u101 101) u111 111),(R u127 (R u117 Z2843 117) 127),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨⟨Z300,(R u63 Z3265 63),Z300,Z300⟩,⟨Z1231,Z4155,Z1231,Z1231⟩,Z2020,(R u127 Z2852 127)⟩,⟨⟨(R u14 Z789 14),Z3929,(R u14 Z789 14),(R u14 Z789 14)⟩,(R Z1390 u95 95),Z2255,(R (R Z3016 u106 106) u114 114)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z4046,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,Z1439,Z2652,(R u127 Z3051 127)⟩,⟨⟨Z1158,(R u97 Z4102 97),Z1158,Z1158⟩,(R u63 Z1571 63),Z2806,(R u63 (R u29 Z3128 29) 63)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u63 Z3269 63),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u93 93),Z4164,(R (R (R Z1286 u73 73) u81 81) u93 93),(R (R (R Z1286 u73 73) u81 81) u93 93)⟩,Z2046,(R Z2907 u128 128)⟩,⟨⟨Z794,Z4019,Z794,Z794⟩,Z1401,(R u110 (R u109 Z2358 109) 110),(R u63 Z3023 63)⟩,⟨⟨(R u82 Z1007 82),(R u97 Z4066 97),(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1500,(R (R Z2696 u100 100) u114 114),(R u127 Z3061 127)⟩,⟨⟨(R Z1180 u95 95),Z4113,(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z1643,(R u63 Z2823 63),(R u110 Z3223 110)⟩⟩,⟨⟨⟨Z522,(R u63 Z3273 63),Z522,Z522⟩,(R u82 Z1325 82),(R (R (R Z2217 u99 99) u105 105) u111 111),(R (R (R Z2959 u105 105) u113 113) u125 125)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z4028,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,Z1425,Z2435,(R u63 Z3030 63)⟩,⟨⟨Z1023,Z4075,Z1023,Z1023⟩,(R u14 Z1516 14),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R Z3094 u188 188)⟩,⟨⟨Z1212,Z4122,Z1212,Z1212⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z2837 127),(R u63 Z3236 63)⟩⟩,⟨⟨⟨(R Z616 u80 80),Z3906,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1341,Z2229,Z2966⟩,⟨⟨Z952,Z4038,Z952,Z952⟩,Z1432,(R (R Z2641 u99 99) u113 113),(R u63 Z3037 63)⟩,⟨⟨(R u82 Z1113 82),(R u97 Z4092 97),(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u63 (R u29 Z1557 29) 63),(R u117 Z2783 117),(R Z3119 u128 128)⟩,⟨⟨Z1222,Z4138,Z1222,Z1222⟩,(R (R (R Z2006 u99 99) u101 101) u111 111),(R u127 (R u117 Z2846 117) 127),(R u63 Z3246 63)⟩⟩⟩,⟨⟨⟨⟨(R u79 Z334 79),(R u63 Z3266 63),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u29 Z1248 29),Z4156,(R u29 Z1248 29),(R u29 Z1248 29)⟩,Z2021,(R Z2880 u184 184)⟩,⟨⟨(R u14 Z790 14),Z3931,(R u14 Z790 14),(R u14 Z790 14)⟩,(R Z1392 u95 95),Z2256,(R (R Z3017 u106 106) u114 114)⟩,⟨⟨(R u82 Z997 82),Z4047,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1444,Z2678,(R u127 Z3055 127)⟩,⟨⟨(R Z1176 u95 95),Z4105,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R Z1629 u160 160),(R u63 Z2811 63),(R u63 (R u29 Z3137 29) 63)⟩⟩,⟨⟨⟨Z385,(R u63 Z3270 63),Z385,Z385⟩,⟨(R u82 Z1316 82),Z4165,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R (R Z2060 u100 100) u102 102),(R Z2909 u128 128)⟩,⟨⟨(R u82 Z906 82),(R u97 Z4021 97),(R u82 Z906 82),(R u82 Z906 82)⟩,Z1404,(R u110 (R (R (R Z2381 u78 78) u102 102) u106 106) 110),(R u63 Z3024 63)⟩,⟨⟨(R u82 Z1008 82),Z4067,(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R u29 (R u14 Z1503 14) 29),(R (R Z2697 u100 100) u114 114),(R u127 Z3062 127)⟩,⟨⟨Z1182,Z4115,Z1182,Z1182⟩,(R (R Z1654 u95 95) u128 128),(R u63 Z2824 63),(R (R Z3225 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u79 Z544 79),(R u63 Z3274 63),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u82 Z1329 82),(R (R (R Z2218 u99 99) u105 105) u111 111),(R (R Z2960 u113 113) u125 125)⟩,⟨⟨Z917,Z4030,Z917,Z917⟩,Z1426,(R Z2460 u176 176),(R u63 Z3031 63)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u93 93),(R u97 Z4080 97),(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,Z1539,(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),(R Z3096 u188 188)⟩,⟨⟨Z1213,Z4123,Z1213,Z1213⟩,Z1763,(R u127 Z2840 127),(R u63 Z3239 63)⟩⟩,⟨⟨⟨(R Z617 u80 80),Z3914,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1367 u155 155),Z2230,Z2992⟩,⟨⟨Z961,Z4039,Z961,Z961⟩,Z1433,(R Z2642 u113 113),(R u127 Z3045 127)⟩,⟨⟨(R u82 Z1120 82),(R u97 Z4096 97),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u63 Z1562 63),(R u117 Z2788 117),(R Z3120 u128 128)⟩,⟨⟨Z1223,Z4139,Z1223,Z1223⟩,(R (R (R Z2010 u99 99) u101 101) u111 111),(R u127 (R u117 Z2847 117) 127),(R (R u63 Z3247 63) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u79 Z335 79),(R u63 Z3267 63),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1265,Z4157,Z1265,Z1265⟩,Z2031,(R Z2883 u184 184)⟩,⟨⟨(R u14 Z792 14),Z3938,(R u14 Z792 14),(R u14 Z792 14)⟩,(R Z1393 u95 95),Z2268,Z3018⟩,⟨⟨(R u82 Z998 82),Z4048,(R u82 Z998 82),(R u82 Z998 82)⟩,(R (R u29 (R Z1470 u13 13) 29) u157 157),Z2682,(R u127 Z3056 127)⟩,⟨⟨(R Z1177 u95 95),Z4108,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R Z1630 u160 160),(R u63 Z2814 63),(R (R Z3200 u46 46) u190 190)⟩⟩,⟨⟨⟨Z398,(R u63 Z3271 63),Z398,Z398⟩,⟨(R u82 Z1319 82),Z4166,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R Z2063 u100 100) u102 102),(R Z2910 u128 128)⟩,⟨⟨(R u82 Z907 82),Z4022,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1421,(R u63 Z2390 63),(R u63 Z3025 63)⟩,⟨⟨(R u82 Z1009 82),Z4068,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u29 Z1504 29),(R (R Z2699 u100 100) u114 114),(R u127 Z3063 127)⟩,⟨⟨Z1191,Z4118,Z1191,Z1191⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z2826 63),(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u79 Z545 79),Z3895,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u82 Z1331 82),(R (R (R Z2222 u99 99) u105 105) u111 111),(R (R Z2961 u105 105) u125 125)⟩,⟨⟨Z935,Z4035,Z935,Z935⟩,Z1427,(R (R (R Z2486 u80 80) u111 111) u128 128),(R u63 Z3035 63)⟩,⟨⟨(R u82 Z1107 82),(R u97 Z4082 97),(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1541,Z2753,Z3106⟩,⟨⟨Z1216,Z4135,Z1216,Z1216⟩,(R Z1983 u167 167),(R u127 Z2841 127),(R u63 Z3242 63)⟩⟩,⟨⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z3917,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,Z1375,Z2233,Z2995⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z4041,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,Z1437,(R (R Z2644 u99 99) u113 113),(R u127 Z3049 127)⟩,⟨⟨Z1129,(R u97 Z4098 97),Z1129,Z1129⟩,(R u63 (R u29 Z1566 29) 63),Z2794,(R Z3122 u128 128)⟩,⟨⟨Z1225,Z4140,Z1225,Z1225⟩,Z2011,(R u127 Z2849 127),(R u127 Z3257 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400952 ok2400952)
