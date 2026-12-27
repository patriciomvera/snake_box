import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1778530 : Store4 := (node (node (node (node (node (lf 1138823) (lf 8255332411) (lf 1138823) (lf 1138823)) (node (lf 35736342732825) (lf 128655746220096) (lf 35736342732825) (lf 35736342732825)) (lf 103366643761306) (lf 8389369885)) (node (node (lf 43433863553039) (lf 778303) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524477583) (lf 1917034) (lf 97318524477583) (lf 97318524477583)) (lf 4228309039) (lf 68727060930637)) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (lf 133603213598867) (lf 423382350740111374) (lf 1990771)) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (lf 66524279136281) (lf 4353854988144777674774) (lf 7986798647))) (node (node (node (lf 10134610055) (lf 2072701) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 138551351017536) (lf 127005875298439) (lf 127005875298439)) (lf 68723839311931) (lf 778319)) (node (node (lf 11745222795) (lf 8658067521) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 2064508) (lf 1450033) (lf 1450033)) (lf 12953551032) (lf 1974479)) (node (node (lf 10470203538) (lf 138548935098396) (lf 10470203538) (lf 10470203538)) (lf 133053390676114) (lf 1712209) (lf 16309174450)) (node (node (lf 10537361555) (lf 113262180548666) (lf 10537361555) (lf 10537361555)) (lf 136902151184537) (lf 118761685827734) (lf 4722911483303528562744))) (node (node (node (lf 13355901063) (lf 2072796) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 128656685744206) (lf 102816082649227) (lf 102816082649227)) (lf 139101174472861) (lf 1769680)) (node (node (lf 13892968591) (lf 3350935) (lf 13892968591) (lf 13892968591)) (node (lf 132504104607919) (lf 133056611369066) (lf 132504104607919) (lf 132504104607919)) (lf 56630687948871) (lf 1925295)) (node (node (lf 10268893319) (lf 1425454) (lf 10268893319) (lf 10268893319)) (lf 101717107957911) (lf 131955422773392) (lf 68727597867061)) (node (node (lf 12550627467) (lf 131953878499386) (lf 12550627467) (lf 12550627467)) (lf 4501284810151336230954) (lf 66526426767385) (lf 2039992))) (node (node (node (lf 10403045515) (lf 1056831) (lf 10403045515) (lf 10403045515)) (node (lf 279249568330498062) (lf 126458199326806) (lf 279249568330498062) (lf 279249568330498062)) (lf 4362592311) (lf 15503769766)) (node (node (lf 936845489248256140) (lf 1179664) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 63225878470707) (lf 138554572243056) (lf 63225878470707) (lf 63225878470707)) (lf 7181295691) (lf 1080992568866095278)) (node (node (lf 14429642899) (lf 117659958689846) (lf 14429642899) (lf 14429642899)) (lf 101167352037526) (lf 14363025554) (lf 8121147447)) (node (node (lf 1261718) (lf 113262583201856) (lf 1261718) (lf 1261718)) (lf 103916399648923) (lf 549490837760393290) (lf 1024123)))) (node (node (node (node (lf 1204359) (lf 1007723) (lf 1204359) (lf 1204359)) (node (lf 160532187676712) (lf 131954281152576) (lf 160532187676712) (lf 160532187676712)) (lf 102816283967642) (lf 16980353181)) (node (node (lf 9731956875) (lf 576527830432333886) (lf 9731956875) (lf 9731956875)) (node (lf 11745452175) (lf 1966192) (lf 11745452175) (lf 11745452175)) (lf 4722659250934311747632) (lf 68727060930605)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (lf 102266796662930) (lf 423381800648753166) (lf 4501537041969656250418)) (node (node (lf 828746454143238280) (lf 136351656640566) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524816023577) (lf 4353854987594686316566) (lf 7986667575))) (node (node (node (lf 11208351879) (lf 4722929499901061333052) (lf 11208351879) (lf 11208351879)) (node (lf 126455515504774) (lf 117661569302606) (lf 126455515504774) (lf 126455515504774)) (lf 68723839311901) (lf 6376054863)) (node (node (lf 13892706443) (lf 8658034801) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688745) (lf 131956831289446) (lf 62125695688745) (lf 62125695688745)) (lf 12953551024) (lf 1974447)) (node (node (lf 1237015) (lf 100067235512366) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 62127843434513) (lf 16309174450)) (node (node (lf 10537361547) (lf 1523770) (lf 10537361547) (lf 10537361547)) (lf 105565532897432) (lf 118211594469526) (lf 4722911483303528431672))) (node (node (node (lf 9664798854) (lf 2072764) (lf 9664798854) (lf 9664798854)) (node (lf 129205167022219) (lf 133054732320846) (lf 129205167022219) (lf 129205167022219)) (lf 105565801365660) (lf 63229100089443)) (node (node (lf 7600842263877932630150) (lf 3326245) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132504104607889) (lf 136355146301546) (lf 132504104607889) (lf 132504104607889)) (lf 127008023109831) (lf 1892559)) (node (node (lf 12282175639) (lf 102266795671606) (lf 12282175639) (lf 12282175639)) (lf 101717107859607) (lf 1728595) (lf 8121147507)) (node (node (lf 837755303000948874) (lf 133053390143546) (lf 837755303000948874) (lf 837755303000948874)) (lf 4501284810151336230938) (lf 16711885015) (lf 16711876792))) (node (node (node (lf 11476787339) (lf 1007679) (lf 11476787339) (lf 11476787339)) (node (lf 279249018239107086) (lf 133055269191766) (lf 279249018239107086) (lf 279249018239107086)) (lf 4362592303) (lf 66528037642343)) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 136355683172466) (lf 102816619585683) (lf 102816619585683)) (lf 1695823) (lf 576522881959002192)) (node (node (lf 118209782145171) (lf 1490998) (lf 118209782145171) (lf 118209782145171)) (lf 100617260679318) (lf 16242073746) (lf 7986896999)) (node (node (lf 1261710) (lf 117660629778496) (lf 1261710) (lf 1261710)) (lf 103916399583387) (lf 549490837760327706) (lf 8389615675)))) (node (node (node (node (lf 9799024774) (lf 8255266875) (lf 9799024774) (lf 9799024774)) (node (lf 56628540203047) (lf 133053792796736) (lf 56628540203047) (lf 56628540203047)) (lf 1548349) (lf 16913244316)) (node (node (lf 9731956871) (lf 8658067577) (lf 9731956871) (lf 9731956871)) (node (lf 11745419407) (lf 1982578) (lf 11745419407) (lf 11745419407)) (lf 4722659250934043246624) (lf 1974507)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (lf 133053390700723) (lf 14027448519) (lf 1990866)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 118761685926086) (lf 2039929))) (node (node (node (lf 13355835527) (lf 4722929499901061201980) (lf 13355835527) (lf 13355835527)) (node (lf 126456052375686) (lf 1687630) (lf 126456052375686) (lf 126456052375686)) (lf 106115557187741) (lf 1802456)) (node (node (lf 11745222791) (lf 8658034753) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446959) (lf 133056342933606) (lf 62126769446959) (lf 62126769446959)) (lf 12953518256) (lf 1925351)) (node (node (lf 47832447000599) (lf 102266258800686) (lf 47832447000599) (lf 47832447000599)) (lf 4353710855362368127014) (lf 16174948559) (lf 68727597867123)) (node (node (lf 12550643867) (lf 126456320278586) (lf 12550643867) (lf 12550643867)) (lf 136351858475160) (lf 1777753) (lf 4722911483302723125304))) (node (node (node (lf 10201669766) (lf 16980345020) (lf 10201669766) (lf 10201669766)) (node (lf 1433647) (lf 136353267253326) (lf 1433647) (lf 1433647)) (lf 138551351550108) (lf 531481387455791142)) (node (node (lf 97316511015049) (lf 3342661) (lf 97316511015049) (lf 97316511015049)) (node (lf 131953275027600) (lf 138554169589866) (lf 131953275027600) (lf 131953275027600)) (lf 127008023044231) (lf 1892527)) (node (node (lf 14429659287) (lf 105565330604086) (lf 14429659287) (lf 14429659287)) (lf 101167352135846) (lf 7718232147) (lf 8121147495)) (node (node (lf 103914386186389) (lf 136351925076026) (lf 103914386186389) (lf 103914386186389)) (lf 4501284810151336165402) (lf 14564384921) (lf 8389615731))) (node (node (node (lf 11476885643) (lf 974943) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 136353804124246) (lf 97318524510351) (lf 97318524510351)) (lf 4228341815) (lf 1925227)) (node (node (lf 10403111059) (lf 113259898847256) (lf 10403111059) (lf 10403111059)) (node (lf 133603213631667) (lf 138554706460786) (lf 133603213631667) (lf 133603213631667)) (lf 423382350740144198) (lf 576522881690370096)) (node (node (lf 12282159239) (lf 126456051843126) (lf 12282159239) (lf 12282159239)) (lf 1515577) (lf 4353854988144777773126) (lf 7986896983)) (node (node (lf 1228942) (lf 1572928) (lf 1228942) (lf 1228942)) (lf 103366643826858) (lf 549490837089239066) (lf 8255332459)))) (node (node (node (node (lf 9597689991) (lf 1007675) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 136352327729216) (lf 100617059360903) (lf 100617059360903)) (lf 35738222026781) (lf 778327)) (node (node (lf 11745239183) (lf 8658067569) (lf 11745239183) (lf 11745239183)) (node (lf 792729753094504590) (lf 2031736) (lf 792729753094504590) (lf 792729753094504590)) (lf 106115557171377) (lf 1974503)) (node (node (lf 14161436819) (lf 1277980) (lf 14161436819) (lf 14161436819)) (lf 133053122240658) (lf 13893165199) (lf 1990834)) (node (node (lf 3959660571) (lf 105565599039546) (lf 3959660571) (lf 3959660571)) (lf 136902151184567) (lf 118761685926038) (lf 66528440393785))) (node (node (node (lf 11208417415) (lf 4722929499900524331068) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 126457662455886) (lf 58827831894059) (lf 58827831894059)) (lf 139101174472891) (lf 1802448)) (node (node (lf 13892706439) (lf 8657969217) (lf 13892706439) (lf 13892706439)) (node (lf 106114751783057) (lf 136354877866086) (lf 106114751783057) (lf 106114751783057)) (lf 178126521466952) (lf 1925327)) (node (node (lf 10268893331) (lf 105564793733166) (lf 10268893331) (lf 10268893331)) (lf 4353710855362368028694) (lf 16174948497) (lf 68727597867093)) (node (node (lf 12550627475) (lf 128655343566906) (lf 12550627475) (lf 12550627475)) (lf 1531963) (lf 66526426882073) (lf 2040024))) (node (node (node (lf 10403029131) (lf 1056891) (lf 10403029131) (lf 10403029131)) (node (lf 279249568330498086) (lf 1753174) (lf 279249568330498086) (lf 279249568330498086)) (lf 4362592315) (lf 15503777959)) (node (node (lf 936828446616682632) (lf 105562780467216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (lf 126457663250566) (lf 1695919)) (node (node (lf 12282159251) (lf 113261912113206) (lf 12282159251) (lf 12282159251)) (lf 101167352135830) (lf 133605092909203) (lf 8121147479)) (node (node (lf 10335993998) (lf 138550948364346) (lf 10335993998) (lf 10335993998)) (lf 4501284809600976371738) (lf 16711884953) (lf 8389615723))) (node (node (node (lf 1171471) (lf 974911) (lf 1171471) (lf 1171471)) (node (lf 11879702699) (lf 1884262) (lf 11879702699) (lf 11879702699)) (lf 4228341807) (lf 68727060930667)) (node (node (lf 12013723795) (lf 1245208) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 138555109113976) (lf 133602945163411) (lf 133602945163411)) (lf 423382350740144142) (lf 16174948529)) (node (node (lf 14429642887) (lf 128655075131446) (lf 14429642887) (lf 14429642887)) (lf 66524816023607) (lf 4353854988144777773078) (lf 7986798679)) (node (node (lf 10335993998) (lf 126456722931776) (lf 10335993998) (lf 10335993998)) (lf 103366643826842) (lf 1810525) (lf 1007731)))))
set_option maxRecDepth 65536 in
private def p1778530 : Prog := (q (q (q (q (q (q (q (q (w 0xb0608d81190495 0xb0e08c80df0199 0x93a04bc085012d 0x46412942c5823e) (w 0x76412e42c7822e 0x78415742c983aa 0x2620f0c2c904c6 0x45c1264263811e)) (q (w 0x30400242af8236 0xb26030807e8183 0x6420f6c19b03d9 0x15403c414d829a) (w 0xb3601480048597 0x7e413b424b8496 0xb460358004859f 0x8cc09782310469))) (q (q (w 0x8c60c38296825f 0x93a089c1130425 0x18a119c279036e 0x12031c0e500a6) (w 0x7d4106423580e2 0xb4e014807a841b 0xb56037804f00f1 0x1fa16bc02b0009)) (q (w 0x9e216cc0710052 0x48412742d785ae 0x1c40378004849f 0x8a4112828685b7) (w 0x8ac117828685bb 0x80c103826e85bf 0xec03a804885c3 0x4a4029806300f2)))) (q (q (q (w 0x41c124403b81ca 0x76c14d40498212 0x5bc0f5406383be 0x77e02c800480eb) (w 0x33a0f5c19f041d 0x6c03d40cf81c2 0x9e401782d68037 0x88410e80ce81c3)) (q (w 0x22c06d40cf810a 0x15c03c8043041f 0x56c06181c6843b 0x6440a281648493) (w 0xa7c06782a6828b 0x5cc11f825104b6 0x1ec16d8249028a 0x12c0d981b70056))) (q (q (w 0xae02c805500c2 0xda02ac1890519 0x4340c24015802a 0xac02a4037821e) (w 0x114002402b83be 0x6402a814702d6 0xae015807d00f2 0x36c0cb80a50115)) (q (w 0x14022804302d6 0x22e03e80790032 0x36a067c0ed0251 0xbc02a4145817a) (w 0x8c4015805f00fa 0x1ec01e807c8057 0x15605e8102805f 0x88a041c12f0105))))) (q (q (q (q (w 0x4cc0b5412f83a6 0x2f605e81c68267 0x1520a3c04b02c1 0x7ec11141618126) (w 0x4f6098813c83bf 0x460b2801102cd 0x46008813702c9 0x1e20aec13102b9)) (q (w 0x7140ac8041008a 0x8c60fc817882b3 0x84a124c1d90585 0x4e409e42c3821e) (w 0xb5e06880c2827b 0x88a171c00b01b5 0x4e40be42e58406 0xba6001807285cf))) (q (q (w 0x8c2175c0b7038d 0x15c00242318272 0x7fc09742ed80ba 0x5760aa815c85df) (w 0x20a178c19f0415 0x4aa041c1a30342 0x1040ad41a18222 0x4aa0b2c16902ca)) (q (w 0x30408141a38166 0x22406480da8183 0x2ec06d40c980ba 0x5760ed815c85e7) (w 0x59a106c1cd0419 0x4ca02dc15700b6 0x57a01ec045007a 0x15c03c404582aa)))) (q (q (q (w 0x7440e780828267 0x57e04881008107 0x7aa049c0930205 0x1b403d416783ee) (w 0x40402180fc839f 0x1160ee80448203 0x95c0e8c13902f5 0xbd601f800483d7)) (q (w 0x5aa0cac1930329 0x16403c42f7826e 0xbe60f882a680b3 0xbee0b5800d026d) (w 0xbd217ec2ed00fd 0x35606c80d500ba 0x35c17ac04300f1 0x5d407542ff80ae))) (q (q (w 0x30c109810f02b2 0x71402381e505f2 0x502023c1ef038e 0x93c12a41418262) (w 0xb5413541e58582 0x956016807c849f 0x6d404642d580a2 0x140488029014e)) (q (w 0x944127826b05aa 0x39412d8121023a 0x96c0908250811b 0x47608e825a849f) (w 0x274080430181ca 0x1de027806f00ee 0x1dc16a82cd00f5 0x27416a8234813b)))))) (q (q (q (q (q (w 0xc04135812700ee 0x1de072824f011a 0x9f2046c02d0009 0xa4046407780ee) (w 0x4061628266813b 0x4ca093c2db00f1 0xa0211ac0db0086 0x4f413d42c58362)) (q (w 0x13c125807a859b 0x46c03c805300a2 0xb6a027c0770232 0x45c160825305aa) (w 0x14602780770232 0x952125c06f04d5 0x1408d825100a6 0x45c125826b00e2))) (q (q (w 0x13e028804f00ee 0x22a028c2af0201 0x47c135407780c2 0x1dc03e802d04a2) (w 0x474135407780c2 0xbda03bc0770117 0x162080c1b5036e 0x46412f405980de)) (q (w 0x17c16d42af8502 0x16404e807d00f6 0x236046807c8583 0x94216ac2c100ed) (w 0x1217bc27d0236 0xbda180c023004a 0x39c127430385aa 0x56a182c30305aa)))) (q (q (q (w 0x13c067816b017a 0x3402c83050606 0x13e03b805f00fa 0x13c07c80db049d) (w 0x17c03e80790016 0x93a027c07705aa 0x14038807900c2 0x1dc02c82d5009e)) (q (w 0x1de10c81bc809f 0x3ee09580fb014d 0x40a16ac09d049d 0x1ea181c06f0146) (w 0xb5403d430580de 0x9fc08c825c85ab 0x9f408c825a84bb 0x90408c8244860f))) (q (q (w 0x86c0db81ea8483 0x1940d882af0442 0x4f412e41eb849e 0x5240db81b504ae) (w 0xabc0f5817f031e 0xb0411082590362 0x52409e41eb849e 0x5ec110817f031e)) (q (w 0x6d4119825d0272 0x9ec04a82210436 0x1940f581190582 0x6c41574095849e) (w 0x25616a824f012a 0x3f204fc09f01f5 0x5640c780c7006e 0x3ec04f80af02a2))))) (q (q (q (q (w 0x6dc03e805f001e 0xb54127802d0356 0xb540388005012a 0xb3201bc305001f) (w 0xc0c007405f8442 0x1e201bc24f006e 0x1bc01b8095807e 0x5540e1400f801e)) (q (w 0x5940018136806f 0x6ac0a8409f82b6 0x29a013c031004e 0x54207dc12d01a6) (w 0x7407d80b1015e 0x1f403d82ed036e 0x5b40c8811d004e 0x17e02f8280804f))) (q (q (w 0x9f2058c0570469 0x47c1288117004e 0x3ee16d82c8804f 0x96a07ec10d0251) (w 0x894106413d81ca 0x596113816682a3 0x572022c1870089 0xc064415d8312)) (q (w 0x4be112812e8193 0x5e20b3c18702f9 0x7d40974179830e 0x5f60c482e4825f) (w 0x5420c3c1db0329 0x6dc12b41518302 0x6560d58250831f 0x1fc018815d04f1)))) (q (q (q (w 0x76e00480d88387 0x1f2099c0690265 0x70c14241eb814a 0x10e04e80bf0086) (w 0xa0408f81390465 0x45c07780510362 0x8360a981c48387 0x1940ae8167050a)) (q (w 0x6d413f80270436 0x47c11980ef00a2 0x51a0aec1c3022e 0x4c40138221043e) (w 0x3bc02881b504fe 0x51e08b811f0466 0x1fc052804301b5 0x474013815d028e))) (q (q (w 0x3bc02881b504fe 0x54c1734027822e 0x21c03f810100ca 0x13c03080d9014a) (w 0x6c4140802704f6 0x47c110821b0466 0x45c0778051023a 0x1ec00e80a6804f)) (q (w 0xbb408e401d8052 0x474058801d011a 0x9e0968026803b 0x7401380d303d5) (w 0x7608f8251023a 0x1da013c11f04a1 0x12021c01d0152 0x1203bc0d5010e))))))) (q (q (q (q (q (q (w 0x23603e802f00ba 0x23404e80a10161 0x236013801d023a 0x9e40a58015046d) (w 0x1f400b8053036e 0xa4000814900f6 0x56013811d022e 0x6dc146814b0471)) (q (w 0x9c0468015015e 0x760218015803a 0x8ca021c0e7054d 0x6d414f81b100be) (w 0x13c00a8027023e 0xbe408e8043022e 0x9c0da829e802b 0x5600a801d0336))) (q (q (w 0xa8a00ec04f01ad 0x5601381ab002a 0xa9c15281cd0551 0x88410f8162804f) (w 0x17e00581da8087 0x3d2046c1730321 0x54131409d802a 0x5409082528143)) (q (w 0x8040fe826e814f 0x34e00a80f2815f 0xada06ac2eb0491 0x9a206bc22f045a) (w 0x5ea079c015001e 0x81c04e40f5840e 0x4060f3820a813b 0x88a08bc01503bd)))) (q (q (q (w 0xfc17a411d802a 0x80408e411f8186 0x2e400a80f0828f 0x20e055808281e3) (w 0xa6a055c13901e9 0x5417740f583a6 0x75c0ee82ba82bb 0x59e08a80fe82c7)) (q (w 0x5ee0fb81f50561 0x61e0428131030d 0xa72069c06701a5 0xad207ac16301ea) (w 0xa9a0b1c1f90406 0xab206fc25b01be 0x18e031829903ba 0xac201bc193006d))) (q (q (w 0x2be0578273040a 0x88a0c9c1fd0569 0x76415341c383c2 0x7ec137413d827a) (w 0x8140fb8276839b 0x9940ec82be83b7 0x7ae10382ce83cf 0x7de10081fb0579)) (q (w 0x7dc13b81f504e5 0x74610181d083eb 0x732097c12f0549 0x64c15e41cd83b6) (w 0x73415a417b82f6 0x65c0b5419383b6 0x9b40ea827482d7 0xaa409782a6832f))))) (q (q (q (q (w 0x7360ea81de825f 0x1ca0edc1d5053d 0x17c00240018002 0xc04030807c80bf) (w 0xcc01e800483bf 0xc10e40338032 0x1e4019807c8007 0x18400e403380c2)) (q (w 0xf6074813c803b 0x502074c01501ed 0x75c03a40f78316 0x48e08d812280eb) (w 0x742073c0e703e1 0x51c152413d8312 0x2a40d0414184d6 0x6417f805e828f))) (q (q (w 0x17e030807900fa 0x6403981110425 0x626030807900fa 0xa941548151054d) (w 0x4a4082810d048e 0xa9c03a829682a3 0x54406e823f004e 0x1f401a812c80eb)) (q (w 0xd602980e50076 0x9ca096c1810485 0xd40094151823a 0x14c01d807d000e) (w 0x574135400780ea 0x3d40a88007054e 0x1e073800703ea 0x1a009c10f0281)))) (q (q (q (w 0x3d400380130426 0x52c07b400781ce 0x1e0ac80068027 0xa8a01ac0bb0009) (w 0xa8401382a905e2 0x17c0034027820a 0xc0ef80b48077 0x9c0954075800e)) (q (w 0xbea013c07502f6 0x18403e805902b6 0x9c0d78059800e 0xa407d4027817a) (w 0x2ec06c8077010e 0x76030801d009e 0x18403e803100b1 0x9e05e8027000e))) (q (q (w 0x64c003804f0445 0xc60ed803b004e 0xa9a02cc1d50239 0x20c0dd40318062) (w 0x5240cd81e9037a 0x7b40b681710322 0x9c203ac23f03aa 0xa7a03bc2ab039a)) (q (w 0x39406e825100ea 0x17c02780770362 0xaa40138031000e 0x13c0974027854e) (w 0x472018c0070076 0x64174403b83a6 0x55c05f81c880eb 0x1f400c8075000a)))))) (q (q (q (q (q (w 0x2f400cc06100f2 0x66203ac0070062 0x1ac0028089026a 0x1de030813300f2) (w 0x9e03a8027000e 0x62019c0c90065 0x16414f401980ee 0x2f40c9826b054e)) (q (w 0x69c0138031034a 0xc61618027804e 0xc400380030311 0x19c09e4003804e) (w 0x9ac02c82a680eb 0x6c4018829f05c2 0xec15240038006 0x1e40ef824b054e))) (q (q (w 0x2bc00380610066 0x9c1618003035a 0x55c0b580b08063 0x1c01880610312) (w 0x6d401380030586 0x13c02f40038006 0x9e01a80fe800f 0xc614082e704f1)) (q (w 0x7ba013c15f004d 0x5cc153403382e6 0x16607581f08077 0x47203bc1d904bd) (w 0xac1114083844a 0x8ac11282b88113 0x340048168815f 0x89411382b68013)))) (q (q (q (w 0x2d60ec817c8163 0xb240b48009026d 0x1dc15940bf80c2 0x326015811680ef) (w 0x7bc15381d50105 0x7ac0d3829f0552 0x322041c02b01de 0x88a064c0830162)) (q (w 0x36601580150162 0xa540ec801904ad 0xac11840e581de 0x1dc07ac20d01d7) (w 0x3bc00c407782fe 0x6606480e500ee 0x5a405f8001026d 0x24168400180c2))) (q (q (w 0x184000807d00f2 0x55c06c81e10003 0x3bc0f58019038a 0x16c00040098106) (w 0x3bc06481ad03c2 0xb5a000c1ef0012 0x6b415a4009807e 0xaa200cc1e702fa)) (q (w 0x2bc15f40018002 0x1de07582a080b7 0xa340e281ad02a6 0x694151408382fe) (w 0x38c0be81ed0542 0x9f414f823f03aa 0xb74041828d054e 0x5d40b9816d002a))))) (q (q (q (q (w 0xc06140838002 0x71c0ab8225015f 0x20c01581c5054e 0xaa400080ef02e6) (w 0x3bc0c181128003 0x19c05540838002 0xb7c06b82828157 0x60c18000817f)) (q (w 0xa82064c1db054d 0xac14682470156 0x55c05740ab82fe 0x714153822b038e) (w 0x2aa057c02b0546 0x69405740018002 0x607780830002 0x5f4150408383de))) (q (q (w 0x5cc00040ab851a 0x7940e140018106 0x8b414440838056 0x5f2057c2dd057e) (w 0x69c0cb81ab00a2 0x146057826904de 0x69c0d580bd0105 0x58c057800100a2)) (q (w 0x16e058805a80a3 0x29a028c03300a1 0x65c0be804f00be 0x94413a8225034e) (w 0x4134826f04ee 0x5d40c8404f8356 0x4ac09481bf01da 0x144027810d017a)))) (q (q (q (w 0x9da027c033030a 0x5fc134826f01ea 0xa3403b801880a3 0x6d4057817f03ca) (w 0x14405e81c502a6 0x2d200cc0330002 0x9d41288253014e 0x14602d826904de)) (q (w 0x3c067803d0155 0x6d4028810d0252 0x13c015805b0006 0xcc0c280190002) (w 0xb405180c08033 0x6e403681cf05a6 0x13c00c800104d6 0xf60d88019830a))) (q (q (w 0x3f2000c00104d5 0x354066827d01ba 0x71c0428121016e 0xa7c12d8251054e) (w 0x400c81ad03c2 0x405e8185007a 0x8b405540198066 0x78401ec2a704fa)) (q (w 0xa9c0ec803c809f 0x13c12d81b503ca 0x49201ec001001e 0x2fc15180ad01be) (w 0xf40d281b104a2 0xb2c11f404f84fa 0x84c0e3808101f2 0x13c13e8019048e)))))))) (q (q (q (q (q (q (w 0xf40d881e50002 0x201ec0190306 0xcc00c803d0586 0x42000c001017a) (w 0x4fa008c001013e 0xac0a140198056 0x13e01582ee807b 0xc2001c02b0005)) (q (w 0x8a413e402b8056 0x56415240318552 0x17e0f7817300a3 0x1b60aa813902f1) (w 0xaa203bc2190131 0x24a040c2a3044e 0x6c4128408380e2 0x10e09880428127))) (q (q (w 0x86c03f80650055 0x7c01e40998096 0x67409c813b0132 0xa1a01ec0430262) (w 0x8ec0b6816f03e6 0x9ec04180d100a6 0x15c02e800500c2 0x140b08285008a)) (q (w 0x15c02e827b05b6 0x83a021c04b00c2 0x55401e406185c6 0x55401e82c48107) (w 0x26613f81b704f2 0x79414281b503ca 0x15c01f80410396 0x540078266807f)))) (q (q (q (w 0x10c04182808083 0xa1400a82670082 0xa0c0a580188107 0x8dc13f8139034e) (w 0x7c07080230106 0x10c140803f000a 0x10402e82db00aa 0x11200cc01504ce)) (q (w 0x6403d402382de 0x99c020805d05b6 0xfc002801b002a 0x99c020805d05b6) (w 0x6d404c4019802a 0xfe00c807c8037 0x10600a812704cd 0x1040128013046d))) (q (q (w 0xf414081a50506 0x7c03080bb01c2 0x54133827f007e 0x6c0f281550032) (w 0x2c00681988027 0x6400a8267024e 0x6cc015400d8026 0x6b4006807f00ca)) (q (w 0x6410d81550026 0x51400582da801b 0x99c007807d00f2 0x341428019002a) (w 0x9ec003800e8017 0x1e00a82670016 0xa8a005c1ff0111 0x6a4006c27d045e))))) (q (q (q (q (w 0xa9c116827c8027 0x6e05c80d28033 0xa5c150817f00d9 0xc410b828d0422) (w 0x640b982a50026 0x17c00c4013834a 0x3600680130382 0x7ba009c0b901d1)) (q (w 0x94a006c019001a 0xa9200cc015001e 0xdc145402583fe 0x941498291051e) (w 0x46c003402b80c6 0xde06881f08063 0xf60db80cb01e5 0x48401e800f0499))) (q (q (w 0xa01ec0150196 0xc410c803f81ce 0x1060b282608063 0xf412880310031) (w 0x6401e818e8033 0xf60db80188063 0xb405282f30009 0x36c05b802a8087)) (q (w 0x1bc0028087028a 0x6c40da804300fe 0x6400a8269003a 0x6416c803d0062) (w 0xae00a803d04d2 0x40c01b80230529 0x8f4025801d0516 0x1c402a829300a6)))) (q (q (q (w 0x1400a82690122 0xc4015805d00ae 0xa9a00cc03d0032 0x39c011c2a30456) (w 0x8c01f402b807e 0xa9c11282a88063 0xa340d4802a806f 0xf60d4828c8057)) (q (w 0x25a01fc2030541 0x43c01b40438242 0x2e0ee800a8097 0x842025c04b0019) (w 0x1ca029c2a50002 0x44403d802f002e 0x68c01c80370096 0x5e011814f0166))) (q (q (w 0xac0ca80210471 0xc011801f002e 0xae01b8002802f 0x282017c0670139) (w 0xbc082812b0152 0x9ac0d282a1011e 0x5c01582470586 0x51c01b402f832a)) (q (w 0x65400b80030142 0x9ac0d282a1005e 0xc161802a8007 0x9da001c0e70062) (w 0x5e02482430216 0x942015c20704d5 0x60c123402f815a 0xe6001800e8063)))))) (q (q (q (q (q (w 0x1ac002805d04a9 0x12e17e804980d2 0x1601681330009 0xb4c00382c70096) (w 0xb600382c70092 0xb2014c029039d 0x140e74049801e 0x1601680490052)) (q (w 0xa606d808705b5 0x1740388115004d 0x9e002820905da 0xa2016c03502cd) (w 0x824002802d006a 0xb640138255004e 0x10412f4027804e 0x60408c81b10356))) (q (q (w 0x1401382410216 0x5941384027800e 0x5c00a812d0356 0x1c0028209004e) (w 0x140d8826e800b 0x1617b8015004e 0x3c00280030115 0x9aa002c0050006)) (q (w 0x3416182a1011e 0x3c0b98036801f 0x8fc0268044802f 0x34001805f04b6) (w 0xdc0bb829702da 0xa7a00bc00f002e 0x34001825b030e 0x69c146805f004f)))) (q (q (q (w 0x53400782a1006e 0x69c0084029802e 0x5340148297031a 0x7bc02d4011802e) (w 0x3e00780170022 0xa7a008c0a900ed 0xc12d81a70086 0x5e00680a9001e)) (q (w 0xc00482f50185 0x5e00b80808013 0x4a400482c30019 0x32004c017001a) (w 0x2600480178256 0x252014c10f023d 0x70406280c701f2 0x24006800300be))) (q (q (w 0x340018029006e 0x3c415240098012 0x26c010803c8053 0x86412d8239010a) (w 0x86006800f0006 0x8601081a7053d 0xa34013808d052d 0xa8402f81a9034e)) (q (w 0x86010814f006e 0x82008c00f0021 0x5fc03a40278426 0x9ac1238211005b) (w 0x9c08781110542 0x8601e800d0042 0x202008c011002d 0x71c01440178042))))) (q (q (q (q (w 0xc10b826b04b6 0x43c0828009001e 0x460068011002e 0x96c0e380130549) (w 0x19404082c304d6 0x34001821700f6 0x7c0108009001e 0xc02340098022)) (q (w 0x41400d400f801a 0x84c01882c304d6 0x3c152825b0422 0x3400182170102) (w 0x6940118009034a 0x3e04980098012 0xa84088802d048d 0x9440db828d001e))) (q (q (w 0x84400682130012 0x34109810f04d6 0x2412881ab0102 0x13a006c0890013) (w 0x2f4152400f8012 0x4e00481228023 0x2a000c0010549 0x704012400b8012)) (q (w 0x260048100802f 0x852003c119000d 0x6bc000401b8062 0x1c01c808a8003) (w 0x5fc0bc400784b6 0x55409c82a90422 0x6c414b82a1000a 0xbdc1358011003a)))) (q (q (q (w 0x5410d8019060e 0x140078010800b 0xa9c01d81ee802b 0xa5a00ac0150033) (w 0x1400880150016 0x46002800c8017 0xa5c005802b03ba 0x41c00d82a8802b)) (q (w 0x14200dc1050212 0x69c0644015802a 0xac00a80110066 0x24009401d8016) (w 0x6b415482a1033e 0xcc15381d300a6 0x4413e826b0036 0x74151800b0056))) (q (q (w 0x6d412880150366 0xcc06481b5005e 0x54008801d0546 0x2613e800b0056) (w 0x2e02c817703dd 0xfc15480010421 0x6028801703f2 0x2007c00d001e)) (q (w 0x140074001802e 0x96c00582a703b2 0x1c00640058012 0x600280010006) (w 0x78c0ec8019052d 0x4002800304b6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1778530 : (runProg 5 (evenMask 217) (s1778530,get4 s1778530 0) p1778530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h112 h114 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u97 := (R u114 Z4090 114)
  have u45 := (R u114 (R Z4126 u109 109) 114)
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s1778530 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3137 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z789,Z4074,Z789,Z789⟩,(R (R Z1497 u95 95) u125 125),(R u45 Z2339 45)⟩,⟨⟨Z310,(R u63 Z3246 63),Z310,Z310⟩,⟨Z1161,(R u114 Z4144 114),Z1161,Z1161⟩,(R u63 Z1571 63),Z2767⟩,⟨⟨(R u65 Z447 65),Z3944,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1280,(R (R Z1983 u55 55) u167 167),Z2912⟩,⟨⟨(R u79 Z557 79),Z4046,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1404,(R Z2195 u171 171),(R u63 Z3036 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3177,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z963,Z4078,Z963,Z963⟩,Z1504,(R u63 (R u45 Z2396 45) 63)⟩,⟨⟨(R u79 Z340 79),(R u63 Z3268 63),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1182,(R u114 Z4152 114),Z1182,Z1182⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z3960,(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,(R (R Z1286 u81 81) u90 90),Z2011,(R (R (R Z2962 u113 113) u122 122) u123 123)⟩,⟨⟨(R u79 Z645 79),Z4053,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1439,(R (R Z2221 u111 111) u123 123),(R Z3093 u188 188)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z4109,Z1063,Z1063⟩,Z1542,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u79 Z346 79),Z3328,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1217,Z4159,Z1217,Z1217⟩,Z1763,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u79 Z543 79),(R u114 Z4027 114),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1370,(R (R Z2060 u100 100) u102 102),Z2978⟩,⟨⟨(R u79 Z658 79),Z4061,(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1469 u157 157),Z2243,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u63 Z3236 63),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1153 u55 55) u151 151),Z4118,(R (R Z1153 u55 55) u151 151),(R (R Z1153 u55 55) u151 151)⟩,(R u63 Z1560 63),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R Z403 u80 80),(R u114 Z3911 114),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1248,Z4164,Z1248,Z1248⟩,(R u45 Z1866 45),(R u119 Z2855 119)⟩,⟨⟨(R u79 Z551 79),Z4039,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z2112 u97 97) u106 106) u109 109),(R u63 Z3025 63)⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z4067,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,Z1479,(R (R u45 Z2297 45) u173 173),(R u63 (R u45 Z3127 45) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u45 Z3138 45) 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z4075,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R (R Z1499 u95 95) u125 125),(R u112 Z2371 112)⟩,⟨⟨(R u79 Z328 79),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u119 Z1171 119),(R u114 Z4146 114),(R u119 Z1171 119),(R u119 Z1171 119)⟩,(R Z1628 u160 160),Z2768⟩,⟨⟨(R u65 Z449 65),Z3945,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1282 u81 81) u90 90),(R (R Z1984 u55 55) u167 167),(R Z2938 u185 185)⟩,⟨⟨(R Z612 u80 80),Z4048,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1413,(R Z2196 u171 171),(R u63 Z3037 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3199 u190 190),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4103,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z1516,(R u63 Z2399 63)⟩,⟨⟨(R u79 Z341 79),(R u63 Z3269 63),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1189,Z4154,Z1189,Z1189⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,Z1341,Z2021,(R (R (R Z2964 u113 113) u123 123) u125 125)⟩,⟨⟨(R u79 Z646 79),(R u114 Z4058 114),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z1441 u84 84) u90 90),(R (R Z2222 u111 111) u123 123),(R Z3094 u188 188)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1069,Z4111,Z1069,Z1069⟩,(R (R Z1547 u86 86) u90 90),Z2499⟩,⟨⟨Z349,Z3496,Z349,Z349⟩,⟨Z1228,Z4160,Z1228,Z1228⟩,Z1789,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u79 Z544 79),Z4034,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1375,Z2064,(R u63 Z3019 63)⟩,⟨⟨(R Z669 u109 109),Z4062,(R Z669 u109 109),(R Z669 u109 109)⟩,(R Z1470 u157 157),(R u112 Z2255 112),(R (R (R Z3122 u116 116) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u63 Z3240 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1155 u55 55) u151 151),Z4121,(R (R Z1155 u55 55) u151 151),(R (R Z1155 u55 55) u151 151)⟩,(R u63 Z1562 63),Z2652⟩,⟨⟨(R u65 Z437 65),Z3925,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,Z4165,Z1273,Z1273⟩,Z1958,(R (R Z2880 u55 55) u184 184)⟩,⟨⟨Z554,(R u114 Z4043 114),Z554,Z554⟩,(R (R Z1393 u95 95) u123 123),(R (R (R Z2115 u97 97) u106 106) u109 109),(R u63 Z3029 63)⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z4068,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,Z1481,(R (R u45 Z2300 45) u173 173),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u63 Z3139 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z935,Z4076,Z935,Z935⟩,Z1500,(R (R (R Z2380 u102 102) u106 106) u109 109)⟩,⟨⟨(R u79 Z331 79),(R u63 Z3265 63),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u119 Z1174 119),(R u114 Z4148 114),(R u119 Z1174 119),(R u119 Z1174 119)⟩,(R Z1631 u160 160),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u65 Z450 65),Z3946,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1283 u81 81) u90 90),(R u119 Z1990 119),(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125)⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,Z1426,(R (R Z2217 u111 111) u123 123),Z3071⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3200 u190 190),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R u114 Z4107 114),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,Z1529,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u79 Z343 79),(R u63 Z3271 63),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1191,Z4155,Z1191,Z1191⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z522,Z4018,Z522,Z522⟩,(R Z1363 u155 155),(R u112 Z2045 112),Z2966⟩,⟨⟨(R u79 Z647 79),Z4059,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1444 u84 84) u90 90),Z2223,(R Z3096 u188 188)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z3229 u118 118) u122 122) u128 128),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1129,Z4112,Z1129,Z1129⟩,(R (R Z1552 u86 86) u90 90),(R (R Z2620 u55 55) u179 179)⟩,⟨⟨Z385,Z3641,Z385,Z385⟩,⟨(R (R Z1231 u84 84) u86 86),Z4161,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z1792,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u79 Z545 79),Z4035,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1389 u95 95) u123 123),(R u45 Z2076 45),(R u63 Z3023 63)⟩,⟨⟨Z703,Z4063,Z703,Z703⟩,(R Z1471 u157 157),(R u112 Z2256 112),(R u63 Z3125 63)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u63 Z3242 63),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1158,Z4122,Z1158,Z1158⟩,(R u63 Z1566 63),Z2700⟩,⟨⟨(R u65 Z443 65),Z3928,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1274,Z4166,Z1274,Z1274⟩,(R (R Z1979 u55 55) u167 167),(R (R Z2884 u55 55) u184 184)⟩,⟨⟨(R u79 Z555 79),Z4044,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1394,(R Z2191 u171 171),(R u63 Z3030 63)⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u114 Z4072 114),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,(R (R Z1495 u95 95) u125 125),(R (R u45 Z2302 45) u173 173),(R u63 Z3135 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R u63 (R u45 Z3140 45) 63),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,Z4077,Z960,Z960⟩,Z1503,(R u63 (R u45 Z2394 45) 63)⟩,⟨⟨(R u79 Z334 79),(R u63 Z3266 63),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u95 95),(R u114 Z4150 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z1643,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u65 Z452 65),(R u114 Z3954 114),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1285 u81 81) u90 90),(R u119 Z2003 119),(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125)⟩,⟨⟨(R u45 Z628 45),Z4050,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1427,(R (R Z2219 u111 111) u123 123),Z3075⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3201 u190 190),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,Z4108,Z1038,Z1038⟩,Z1530,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨⟨(R u79 Z344 79),(R u63 Z3273 63),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1216,Z4156,Z1216,Z1216⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u79 Z539 79),Z4019,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1366 u155 155),(R u112 Z2057 112),Z2977⟩,⟨⟨(R u79 Z656 79),Z4060,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1447,Z2233,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u63 Z3232 63),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u114 Z4117 114),(R (R Z1151 u55 55) u151 151),(R (R Z1151 u55 55) u151 151)⟩,(R u63 Z1557 63),(R u119 Z2639 119)⟩,⟨⟨(R Z401 u80 80),Z3903,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1235,Z4163,Z1235,Z1235⟩,(R (R Z1795 u97 97) u100 100),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u79 Z550 79),Z4038,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1390 u95 95) u123 123),Z2106,(R u63 Z3024 63)⟩,⟨⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z4064,(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,(R Z1473 u157 157),(R u112 Z2268 112),(R u63 Z3126 63)⟩⟩,⟨⟨⟨Z300,(R u63 Z3243 63),Z300,Z300⟩,⟨(R u119 Z1159 119),(R u114 Z4142 114),(R u119 Z1159 119),(R u119 Z1159 119)⟩,(R u63 Z1568 63),Z2755⟩,⟨⟨(R u65 Z446 65),(R u114 Z3933 114),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1277,Z4167,Z1277,Z1277⟩,(R (R Z1982 u55 55) u167 167),(R u119 Z2895 119)⟩,⟨⟨(R u79 Z556 79),Z4045,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1401,(R Z2193 u171 171),(R u63 Z3035 63)⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z4073,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,(R (R Z1496 u95 95) u125 125),Z2329,(R u63 (R u45 Z3136 45) 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1778530 ok1778530)
