import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2456401 : Store4 := (node (node (node (node (node (lf 1171593) (lf 35738222026781) (lf 136905641320661) (lf 1171593)) (node (lf 7969714099905612644488) (lf 129207314800843) (lf 10201096216) (lf 7969714099905612644488)) (node (lf 125356406571176) (lf 119311441748119) (lf 12214362166) (lf 125356406571176)) (node (lf 133602945179827) (lf 15101272273) (lf 136354072559706) (lf 133602945179827))) (node (node (lf 92919001391241) (lf 35738154893360) (lf 68727262249020) (lf 92919001391241)) (node (lf 103914386186389) (lf 8707854109071898132620) (lf 13825703964) (lf 103914386186389)) (node (lf 15637749927) (lf 123709622509769) (lf 123157785346106) (lf 15637749927)) (node (lf 16443154581) (lf 2007269) (lf 1876092) (lf 16443154581))) (node (node (lf 114908697043081) (lf 1745101) (lf 3342661) (lf 114908697043081)) (node (lf 53328528793629) (lf 123709085556881) (lf 1687582) (lf 53328528793629)) (node (lf 12684992683) (lf 121510733439179) (lf 136352327729216) (lf 12684992683)) (node (lf 35737953558553) (lf 129207784521898) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 47830836387863) (lf 5973286983) (lf 102264245534736) (lf 47830836387863)) (node (lf 88521223381137) (lf 7852433491) (lf 12483674170) (lf 88521223381137)) (node (lf 4362477613) (lf 123709890978005) (lf 16242032754) (lf 4362477613)) (node (lf 136902151184537) (lf 63779392733234) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 1237135) (lf 106115557187765) (lf 66528305946681) (lf 1237135)) (node (lf 7969822190145161560200) (lf 5436448843) (lf 123155503644696) (lf 7969822190145161560200)) (node (lf 11745435815) (lf 118761685827734) (lf 123157516910646) (lf 11745435815)) (node (lf 133053122248883) (lf 1594329250314862626) (lf 15436873824) (lf 133053122248883))) (node (node (lf 95118293082253) (lf 12953559225) (lf 2040001) (lf 95118293082253)) (node (lf 121506572181645) (lf 114363102478478) (lf 15369207836) (lf 121506572181645)) (node (lf 15637749897) (lf 136903762043033) (lf 15704997946) (lf 15637749897)) (node (lf 30790016876566) (lf 127008761233574) (lf 1884284) (lf 30790016876566))) (node (node (lf 6493974569610265067656) (lf 118211393167559) (lf 3162467) (lf 6493974569610265067656)) (node (lf 35736342749201) (lf 1008921229187940496) (lf 827422) (lf 35736342749201)) (node (lf 11879686285) (lf 120960977551514) (lf 15033172035) (lf 11879686285)) (node (lf 66524816023593) (lf 130307900154029) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 118209782161559) (lf 15638012103) (lf 123154966773776) (lf 118209782161559)) (node (lf 123705863938193) (lf 14832804051) (lf 14362722390) (lf 123705863938193)) (node (lf 97318524526737) (lf 121510733389981) (lf 123159664394326) (lf 97318524526737)) (node (lf 32989308665898) (lf 134156727894226) (lf 32989308665898) (lf 32989308665898)))) (node (node (node (lf 1630359) (lf 103916399599773) (lf 66527433523256) (lf 1630359)) (node (lf 50031738724379) (lf 14832738507) (lf 133051108442136) (lf 50031738724379)) (node (lf 12282355879) (lf 53332287348809) (lf 133053121708086) (lf 12282355879)) (node (lf 12416622771) (lf 133056612303075) (lf 15033401440) (lf 12416622771))) (node (node (lf 112161730035853) (lf 581699) (lf 3178789) (lf 112161730035853)) (node (lf 8117288054694580748428) (lf 6510223437) (lf 136349911810076) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 136903761928345) (lf 13825998912) (lf 102816082665643)) (node (lf 101167352135846) (lf 1117020816129425608) (lf 136355683172466) (lf 101167352135846))) (node (node (lf 7674638256168252850312) (lf 14430052551) (lf 3342709) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 120410953392339) (lf 16241279006) (lf 53328528777241)) (node (lf 97318524510375) (lf 53332555817037) (lf 16643981379) (lf 97318524510375)) (node (lf 136901614297269) (lf 893033) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 101715094462613) (lf 14564270217) (lf 136349106503696) (lf 101715094462613)) (node (lf 1008911880453030032) (lf 16443449557) (lf 1876142) (lf 1008911880453030032)) (node (lf 106114751766673) (lf 995415378645057692) (lf 136353804124246) (lf 106114751766673)) (node (lf 102816351084699) (lf 2007157) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 11342585993) (lf 851282596235411612) (lf 16712016057) (lf 11342585993)) (node (lf 12483526811) (lf 15906513101) (lf 11678220316) (lf 12483526811)) (node (lf 3825541159) (lf 66526963769369) (lf 12482797626) (lf 3825541159)) (node (lf 12685090997) (lf 958565) (lf 16242221170) (lf 12685090997))) (node (node (lf 13892968591) (lf 11953940565911115726914) (lf 3244331) (lf 13892968591)) (node (lf 1318945) (lf 114912858316945) (lf 12214255646) (lf 1318945)) (node (lf 102266259734699) (lf 50583642456138) (lf 15369502784) (lf 102266259734699)) (node (lf 100617260679318) (lf 129207851638955) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 116560313385109) (lf 15503843527) (lf 85771570872336) (lf 116560313385109)) (node (lf 35736342700049) (lf 119861130461395) (lf 1687587) (lf 35736342700049)) (node (lf 96768768688270) (lf 68725718605853) (lf 15034073184) (lf 96768768688270)) (node (lf 136901614297257) (lf 663601) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 119307280490633) (lf 1486229663507824650) (lf 11678187544) (lf 119307280490633)) (node (lf 10773348927599370633250) (lf 48384350765126) (lf 16644423800) (lf 10773348927599370633250)) (node (lf 864788446778294416) (lf 53332488683552) (lf 15369715802) (lf 864788446778294416)) (node (lf 102816283967642) (lf 68727597867061) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1237129) (lf 68723839311931) (lf 136905641320629) (lf 1237129)) (node (lf 7969822190145161576596) (lf 119860593524939) (lf 13825671192) (lf 7969822190145161576596)) (node (lf 1368103) (lf 118211661586583) (lf 13825916982) (lf 1368103)) (node (lf 133603213615283) (lf 15101206689) (lf 14630748250) (lf 133603213615283))) (node (node (lf 110511187435657) (lf 35738154893344) (lf 68727262117948) (lf 110511187435657)) (node (lf 103914386186381) (lf 114912858300615) (lf 117658213859356) (lf 103914386186381)) (node (lf 12416589993) (lf 123709622509721) (lf 12483076154) (lf 12416589993)) (node (lf 1499191) (lf 127558852821190) (lf 1917158) (lf 1499191))) (node (node (lf 114910844559501) (lf 1876173) (lf 3162443) (lf 114910844559501)) (node (lf 18144022437905) (lf 123709085524113) (lf 14362001438) (lf 18144022437905)) (node (lf 11611234445) (lf 120410684874907) (lf 12885917760) (lf 11611234445)) (node (lf 66524816023607) (lf 1941613) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 47832447049751) (lf 7047094345) (lf 105562780467216) (lf 47832447049751)) (node (lf 106113677893785) (lf 6241853525) (lf 12886327360) (lf 106113677893785)) (node (lf 4362477609) (lf 123709890977997) (lf 16644685944) (lf 4362477609)) (node (lf 136901614182553) (lf 63779392602162) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1368207) (lf 106115557187757) (lf 66528238960728) (lf 1368207)) (node (lf 1269787) (lf 6241755211) (lf 15369175064) (lf 1269787)) (node (lf 127005338443943) (lf 118211594469526) (lf 15369420854) (lf 127005338443943)) (node (lf 133053390684339) (lf 133606435250403) (lf 15705309280) (lf 133053390684339))) (node (node (lf 112710479126669) (lf 12953559201) (lf 1843393) (lf 112710479126669)) (node (lf 121508719730837) (lf 114363102445710) (lf 15436316700) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 123709622493337) (lf 133053390143546) (lf 8560118009301034123400)) (node (lf 30239925518358) (lf 1908841) (lf 16242262130) (lf 30239925518358))) (node (node (lf 7674566190327676371080) (lf 127007486189767) (lf 3228003) (lf 7674566190327676371080)) (node (lf 53328528793617) (lf 1728595) (lf 1875998) (lf 53328528793617)) (node (lf 15906250925) (lf 120410617757850) (lf 1884227) (lf 15906250925)) (node (lf 66524816023577) (lf 130307833233612) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 14429905047) (lf 14564335817) (lf 15436218384) (lf 14429905047)) (node (lf 123708011454621) (lf 16443416787) (lf 14631157850) (lf 123708011454621)) (node (lf 106114751783081) (lf 123709890928797) (lf 15436791894) (lf 106114751783081)) (node (lf 32989308665882) (lf 134156727894194) (lf 32989308665882) (lf 32989308665882)))) (node (node (node (lf 1630375) (lf 106115557138589) (lf 16712114361) (lf 1630375)) (node (lf 50029859659787) (lf 15906480331) (lf 136349643374616) (lf 50029859659787)) (node (lf 127005875364007) (lf 66526963769431) (lf 136351656640566) (lf 127005875364007)) (node (lf 12685058227) (lf 827491) (lf 1884389) (lf 12685058227))) (node (node (lf 11745239183) (lf 614467) (lf 3227941) (lf 11745239183)) (node (lf 8117414157133615939732) (lf 6510223433) (lf 10469998620) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 9150593986187843240136) (lf 117660629778496) (lf 129204361732267)) (node (lf 101167352135830) (lf 1049465172316979368) (lf 16241361010) (lf 101167352135830))) (node (node (lf 7674638256168252833928) (lf 15503794375) (lf 3252619) (lf 7674638256168252833928)) (node (lf 35736342732817) (lf 133605092925651) (lf 16643981342) (lf 35736342732817)) (node (lf 97318524510351) (lf 68725987057755) (lf 1015875) (lf 97318524510351)) (node (lf 106115288719529) (lf 893009) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 119307280507017) (lf 15638012041) (lf 9664692240) (lf 119307280507017)) (node (lf 319523) (lf 16443482325) (lf 1884334) (lf 319523)) (node (lf 106114751733905) (lf 1843297) (lf 14362312790) (lf 106114751733905)) (node (lf 103366643826858) (lf 68727597867123) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 13490069641) (lf 864795044384964764) (lf 136904835801273) (lf 13490069641)) (node (lf 14631010459) (lf 14027432077) (lf 100066027552796) (lf 14631010459)) (node (lf 3825606697) (lf 123709622509781) (lf 13825949754) (lf 3825606697)) (node (lf 12416622741) (lf 1876195) (lf 16643981413) (lf 12416622741))) (node (node (lf 97316511015049) (lf 1679561) (lf 3178821) (lf 97316511015049)) (node (lf 18144022470681) (lf 123709085573321) (lf 12482723870) (lf 18144022470681)) (node (lf 128655344107691) (lf 50583642456090) (lf 15436611648) (lf 128655344107691)) (node (lf 1515577) (lf 129758144512202) (lf 1515577) (lf 1515577))) (node (node (lf 116560313417877) (lf 15503909063) (lf 9663922192) (lf 116560313417877)) (node (lf 53328528744465) (lf 133055269994707) (lf 14630469667) (lf 53328528744465)) (node (lf 96768768655502) (lf 68725987057749) (lf 1687653) (lf 96768768655502)) (node (lf 136901614297241) (lf 7315726417) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 119309428007061) (lf 120410416455883) (lf 100065759117336) (lf 119309428007061)) (node (lf 1417385) (lf 48384350765078) (lf 1425532) (lf 1417385)) (node (lf 1466419) (lf 53332488618016) (lf 15436824666) (lf 1466419)) (node (lf 1548349) (lf 112434528969722038816768052) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1368201) (lf 68723570860061) (lf 1117027413064843444) (lf 1368201)) (node (lf 7969822186296669536392) (lf 128657491853515) (lf 117657945423896) (lf 7969822186296669536392)) (node (lf 161630893957154) (lf 118761685926086) (lf 117659958689846) (lf 161630893957154)) (node (lf 133603213631667) (lf 1013430876934635680) (lf 15033213024) (lf 133603213631667))) (node (node (lf 2885902347) (lf 35738154827808) (lf 68726725247036) (lf 2885902347)) (node (lf 103914654638221) (lf 114363102478534) (lf 119857237147676) (lf 103914654638221)) (node (lf 15637815465) (lf 136903762043081) (lf 15369453626) (lf 15637815465)) (node (lf 30790016974886) (lf 127558852821158) (lf 16242229362) (lf 30790016974886))) (node (node (lf 114910844559497) (lf 125358554317000) (lf 3244363) (lf 114910844559497)) (node (lf 35736342749209) (lf 1008921229322190992) (lf 14630469662) (lf 35736342749209)) (node (lf 15906218155) (lf 120960977617098) (lf 1687619) (lf 15906218155)) (node (lf 66524279136297) (lf 8389501005) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 12282175639) (lf 14027399367) (lf 13825605648) (lf 12282175639)) (node (lf 123705863938201) (lf 7852466261) (lf 1425475) (lf 123705863938201)) (node (lf 4362477585) (lf 123709890977949) (lf 1687676) (lf 4362477585)) (node (lf 9150449853405433594024) (lf 63228495937586) (lf 9150449853405433594024) (lf 9150449853405433594024)))) (node (node (node (lf 1630351) (lf 106115557187741) (lf 66528238960696) (lf 1630351)) (node (lf 32437673631771) (lf 6241787981) (lf 15436283928) (lf 32437673631771)) (node (lf 12282306727) (lf 1777753) (lf 15436529718) (lf 12282306727)) (node (lf 7852171315) (lf 128658297356515) (lf 133055940280416) (lf 7852171315))) (node (node (lf 112711552966797) (lf 12953526449) (lf 16644833472) (lf 112711552966797)) (node (lf 121508719730829) (lf 113813011087502) (lf 15704752156) (lf 121508719730829)) (node (lf 1400875) (lf 136903762026649) (lf 136351925076026) (lf 1400875)) (node (lf 101717107957911) (lf 136904835915977) (lf 16644915320) (lf 101717107957911))) (node (node (lf 7674638247921714299016) (lf 13893181639) (lf 3309923) (lf 7674638247921714299016)) (node (lf 53330676293663) (lf 63227757764691) (lf 1884190) (lf 53330676293663)) (node (lf 12684992653) (lf 1810525) (lf 1916995) (lf 12684992653)) (node (lf 106115288719541) (lf 130307833233580) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1253401) (lf 15638077641) (lf 15704653840) (lf 1253401)) (node (lf 106113677861009) (lf 14295916693) (lf 15033811040) (lf 106113677861009)) (node (lf 97318524493969) (lf 123709890863261) (lf 15705227350) (lf 97318524493969)) (node (lf 32989308600346) (lf 134156727763122) (lf 32989308600346) (lf 32989308600346)))) (node (node (node (lf 891803995751956616) (lf 106115557073053) (lf 136905641238745) (lf 891803995751956616)) (node (lf 50031738740763) (lf 13758980237) (lf 10201563160) (lf 50031738740763)) (node (lf 15503581351) (lf 53332287348761) (lf 12214829110) (lf 15503581351)) (node (lf 12148170901) (lf 860261) (lf 1917157) (lf 12148170901))) (node (node (lf 13892722831) (lf 680003) (lf 3326245) (lf 13892722831)) (node (lf 8117414157133615939724) (lf 6510223377) (lf 286750) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 9150593986187708924056) (lf 119859653066816) (lf 129205167038635)) (node (lf 828762948696850582) (lf 1117020815994978472) (lf 16644014200) (lf 828762948696850582))) (node (node (lf 99516339658901) (lf 127008023109831) (lf 3187075) (lf 99516339658901)) (node (lf 53328528777233) (lf 133605361361107) (lf 1015838) (lf 53328528777233)) (node (lf 96218744414351) (lf 53332555816989) (lf 14362984534) (lf 96218744414351)) (node (lf 106115288719513) (lf 892977) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 119309428007063) (lf 8560262142083443769480) (lf 85772107743256) (lf 119309428007063)) (node (lf 352291) (lf 14832803989) (lf 1917102) (lf 352291)) (node (lf 864788446912544936) (lf 53332555800657) (lf 123159932829786) (lf 864788446912544936)) (node (lf 103366643826842) (lf 68727329415253) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 11342651529) (lf 1581121) (lf 1121530463204868280) (lf 11342651529)) (node (lf 14631256219) (lf 15906611405) (lf 102265050841116) (lf 14631256219)) (node (lf 11879653543) (lf 136903762043093) (lf 117660227125306) (lf 11879653543)) (node (lf 16443187381) (lf 1908965) (lf 16644874360) (lf 16443187381))) (node (node (lf 114908697059465) (lf 1745097) (lf 3227973) (lf 114908697059465)) (node (lf 18144022470673) (lf 114912858284177) (lf 12885426206) (lf 18144022470673)) (node (lf 3288703019) (lf 50583642390554) (lf 15705047104) (lf 3288703019)) (node (lf 35737953558581) (lf 129758144512170) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1237015) (lf 1646665) (lf 11678122000) (lf 1237015)) (node (lf 53330676293657) (lf 133055538430163) (lf 1015843) (lf 53330676293657)) (node (lf 96218677297294) (lf 68725987057741) (lf 1884366) (lf 96218677297294)) (node (lf 106115288703129) (lf 1990771) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 119309428007049) (lf 129206509478091) (lf 102264782405656) (lf 119309428007049)) (node (lf 1482921) (lf 48384350666774) (lf 102266795671606) (lf 1482921)) (node (lf 63225878470707) (lf 53332220182560) (lf 15705260122) (lf 63225878470707)) (node (lf 35738222026805) (lf 112434676543674628493180980) (lf 35738222026805) (lf 35738222026805))))) (node (node (node (node (lf 1630345) (lf 68723839311901) (lf 2039929) (lf 1630345)) (node (lf 7969822190145161576584) (lf 128657491869899) (lf 119856968712216) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 118761685926038) (lf 119858981978166) (lf 100617059377319)) (node (lf 102266796671155) (lf 1859683) (lf 15369764960) (lf 102266796671155))) (node (node (lf 5033385995) (lf 35737886392352) (lf 2040033) (lf 5033385995)) (node (lf 103914386137229) (lf 936862535504150670) (lf 123155772080156) (lf 103914386137229)) (node (lf 15637881001) (lf 119311441666201) (lf 15436562490) (lf 15637881001)) (node (lf 30790016974870) (lf 127558852591782) (lf 16644882552) (lf 30790016974870))) (node (node (lf 114910844690577) (lf 1630279) (lf 3318163) (lf 114910844690577)) (node (lf 53328528793625) (lf 1008921229322158224) (lf 15033171998) (lf 53328528793625)) (node (lf 12685025453) (lf 120960977617050) (lf 14362001475) (lf 12685025453)) (node (lf 66524279136281) (lf 8389500973) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14429659287) (lf 14564270279) (lf 119856431841296) (lf 14429659287)) (node (lf 106113677893777) (lf 14564368595) (lf 1687726) (lf 106113677893777)) (node (lf 106114751783085) (lf 121510733455517) (lf 119861129461846) (lf 106114751783085)) (node (lf 1531963) (lf 133605898215603) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1368215) (lf 103916399665309) (lf 66528238829624) (lf 1368215)) (node (lf 50029859676187) (lf 14027432139) (lf 15704719384) (lf 50029859676187)) (node (lf 127005875314855) (lf 53332287348821) (lf 15704965174) (lf 127005875314855)) (node (lf 7852236853) (lf 133056343867619) (lf 136354475212896) (lf 7852236853))) (node (node (lf 112161729937549) (lf 869298094524989600) (lf 3350935) (lf 112161729937549)) (node (lf 6936696433977169445004) (lf 1712209) (lf 133051376877596) (lf 6936696433977169445004)) (node (lf 1342096881098178570) (lf 123709622395033) (lf 12483264570) (lf 1342096881098178570)) (node (lf 100617327796375) (lf 136904835915945) (lf 1917052) (lf 100617327796375))) (node (node (lf 7674638256168252850316) (lf 127008023060679) (lf 3309941) (lf 7674638256168252850316)) (node (lf 35736342732825) (lf 63228026216531) (lf 1916958) (lf 35736342732825)) (node (lf 15906218125) (lf 53332555817045) (lf 16241279043) (lf 15906218125)) (node (lf 101717107974297) (lf 130307430383788) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 84122774184073) (lf 15638143177) (lf 133050571571216) (lf 84122774184073)) (node (lf 123705863905425) (lf 14832836821) (lf 1425509) (lf 123705863905425)) (node (lf 106114751783057) (lf 1008927827197329612) (lf 133055269191766) (lf 106114751783057)) (node (lf 32438948806682) (lf 133605831098546) (lf 32438948806682) (lf 32438948806682)))) (node (node (node (lf 10268844169) (lf 864795044787683500) (lf 16712016089) (lf 10268844169)) (node (lf 120409073885339) (lf 14832771277) (lf 10469228572) (lf 120409073885339)) (node (lf 15503646887) (lf 66526426882073) (lf 105565599039546) (lf 15503646887)) (node (lf 16443154611) (lf 893029) (lf 16241279077) (lf 16443154611))) (node (node (lf 113811198713999) (lf 811075) (lf 3309863) (lf 113811198713999)) (node (lf 8117414157133615890572) (lf 123709085573325) (lf 1425438) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 1794139) (lf 123158187999296) (lf 129205167055019)) (node (lf 101167352037526) (lf 130307900137643) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 117108525703317) (lf 14430101703) (lf 83572547584016) (lf 117108525703317)) (node (lf 53330676293661) (lf 133605361377491) (lf 1425443) (lf 53330676293661)) (node (lf 96768768688294) (lf 68725718605909) (lf 14631419994) (lf 96768768688294)) (node (lf 101717107875993) (lf 860241) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 101715094446217) (lf 1663051) (lf 10200793112) (lf 101715094446217)) (node (lf 811043) (lf 9003002018649834406036) (lf 16241770610) (lf 811043)) (node (lf 797232803100295312) (lf 53332488683600) (lf 14630559834) (lf 797232803100295312)) (node (lf 103366643761306) (lf 68727597867093) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 13490135177) (lf 35738222010417) (lf 68727262249052) (lf 13490135177)) (node (lf 86322065875085) (lf 15906480269) (lf 105563585773596) (lf 86322065875085)) (node (lf 12416524455) (lf 119311441764505) (lf 119859250413626) (lf 12416524455)) (node (lf 12685058197) (lf 1941733) (lf 1015909) (lf 12685058197))) (node (node (lf 97316510998665) (lf 1876169) (lf 3293509) (lf 97316510998665)) (node (lf 35736342749213) (lf 123709085573265) (lf 548894) (lf 35736342749213)) (node (lf 11879686315) (lf 50033282596890) (lf 133053792796736) (lf 11879686315)) (node (lf 35737953558569) (lf 129758144315562) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 30238650343447) (lf 5436416071) (lf 100065222246416) (lf 30238650343447)) (node (lf 53330676293649) (lf 133055538446547) (lf 12215238710) (lf 53330676293649)) (node (lf 1450033) (lf 68725987057693) (lf 1917134) (lf 1450033)) (node (lf 106115288604825) (lf 63779392733266) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 6789122479188201341064) (lf 129207314784459) (lf 105563317338136) (lf 6789122479188201341064)) (node (lf 1482925) (lf 47834259308566) (lf 105565330604086) (lf 1482925)) (node (lf 102816619602099) (lf 15101305041) (lf 133055537627226) (lf 102816619602099)) (node (lf 35738222026797) (lf 112434676557187076642734132) (lf 35738222026797) (lf 35738222026797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138a2dbc2d70609 0x11aa2dcc45d02ca 0x9122ddc4f3006e 0x99415445bd84d6) (w 0x19c18445bf855a 0x170e15c82a88b83 0x22c0fa45c5806e 0x17261c583a28b8f)) (q (w 0xaac2e5c0090611 0x173e19382448b9b 0xaaa2e8c1cb044d 0xa041a245d38016) (w 0x175e09083b48bab 0x1766155828f0b79 0x176e15c82bd0489 0xbe22eec00d0551))) (q (q (w 0x4dc0ae45df848e 0xdf22f1c1110bc3 0x4dc25d45e5855e 0xeac20545e7896e) (w 0x17662ec82ac8bd3 0x43c1d381270361 0x33406484688bd7 0x17be08a83a68bdb)) (q (w 0x10122f8c2bf0555 0x7ec2e345f3833a 0x17d60c881868b8f 0x4022fbc1130749) (w 0x75c03f45f983ba 0x8e421784408bf7 0x95415245fd886a 0x17e60ef85f88bff)))) (q (q (q (w 0x9122e7c31f0b9d 0x5ec0f54601856e 0x181608981b88c07 0x142428283130a25) (w 0x14dc0e1858e8c0f 0x59c08046098a12 0x10ee21d82388c17 0x10d22d0c5a10201)) (q (w 0xefa217c0f9085e 0xe2c1de4435826e 0x183e167833a8c1b 0x67c17a80ab00b5) (w 0x184608983a68157 0x12ca309c11302b9 0x13ea100c2030402 0xfa230ac499040e))) (q (q (w 0xb2230bc39b0742 0xaac156826b051e 0x13a418984f88c33 0x16441ac85748c37) (w 0xa641e7461d894e 0x904164461f873e 0xfcc2074621847a 0x189612c82aa8c47)) (q (w 0x7aa313c2070445 0x3fc0f2462982fa 0x49c13a462b81f6 0x18be15782aa8c5b) (w 0x7d60c8819903e9 0x18c626a83f309a5 0xaaa319c2050845 0xfcc1f146358022))))) (q (q (q (q (w 0x4ee09f813a8c6f 0x18e626f81c309c5 0xab21c7c39b071d 0x4c0ad463b8502) (w 0x18fe09b81588c7b 0xf92320c1c30979 0x17c0d3464382fa 0x562323c1c70c8b)) (q (w 0x5620a0c141028e 0xb2c1f24649823a 0x19360b980488c97 0x1592221c4550885) (w 0xc5c208464f87e6 0x194e1c182aa8ca3 0x91232ac2550559 0xd8c1a2465786c6))) (q (q (w 0x196e102849e8cb3 0x5e232ec2ef0489 0xc6c184465f81fe 0xc6c19082448cc3) (w 0x198e12b830a8643 0x195a332c3f307bd 0x5f41f1436186c2 0x199e21385368caf)) (q (w 0x6e215dc2bb0c01 0x6140fc4601830a 0x17f62fe80f88cd3 0xdf21c6c39b0719) (w 0x173c2e0466b856a 0x19be17983e88cdb 0x7aa338c2810549 0x9941d346738406)))) (q (q (q (w 0x25419e467584da 0xcbc19582448cef 0x14c000804e8cf3 0x19f612a830a8cf7) (w 0x57233fc3530679 0x177415246498c92 0xf040a2861f0bbb 0xcfc1c382770776)) (q (w 0xfcc04584f507be 0x13b421384fb09f2 0x6141f54681859e 0x1a1620083b48d07) (w 0xde2343c1fb03ed 0xd7c1bc468986a6 0x4340eb81b68d17 0x110622082388d1b))) (q (q (w 0x1fa347c08308f1 0x4c1d24691802e 0x1a1434ac3a30d27 0xe2c1f483cf01f6) (w 0x1a423c46858482 0x1a5e157837a80d3 0x13b234cc35306ed 0x10ac271469b884e)) (q (w 0xde406384b68d3b 0xc1400883068d3f 0x19ce04a86728d43 0x4e2351c2af06ed) (w 0x1a1427946a583e2 0x440db468589e2 0x3c0d946a78026 0xebc34a41b38362)))))) (q (q (q (q (q (w 0x65c08084050d53 0x13cc1c583e907de 0x13c434282450792 0x1aae10181e88d0b) (w 0x12da356c0950675 0x11e2357c45d0196 0x9dc19c46b181de 0x10fc223844e8d67)) (q (w 0x6da1fec23907fa 0x9dc1e046b58246 0x9041e78339028a 0x9141e481008d6f) (w 0xe9235cc2eb0806 0x1aa435c46bb821e 0x13cc1c5868509e2 0xa642ff84e68d53))) (q (q (w 0x13c412282d90526 0xd4c35b868509e6 0x1a1416584f1066e 0xd2235bc4f30716) (w 0xa741e483c10d4a 0xe2c16a82450526 0x1adc1f584eb0d4b 0x13ec279838b0d52)) (q (w 0x1a6e34d84f10d0a 0x1a5221ec43d0471 0xea2354c0fb076a 0x175c1d446b784b2) (w 0xb6434245d78746 0x2540f64337866e 0x175c12d83368d73 0x1a6c27984f10716)))) (q (q (q (w 0x90435483ce866f 0x13cc278838b066e 0xed434943378d36 0x1a941f5840501fa) (w 0x175c19b84eb05aa 0xe2c34284f10d36 0xd4c1bd433789e6 0x1a4e00b804a8d0b)) (q (w 0x8e232cc27f0cb1 0x9fc1a24239887e 0xfbc0cb8404887f 0x33c111469b87d2) (w 0x33425b46a58396 0xbde02b82f68d7b 0x1a235fc2830775 0x1a627186390396))) (q (q (w 0xd1c0f886a90271 0x10042eb82590506 0xfbc1f4824105e6 0x109c34d42f389e2) (w 0xe2c1dd84f105e6 0xbce19b84f30c1a 0x13e434a861b0bd1 0x100417883f10d42)) (q (w 0xc122f4c4ed07d2 0xe2c2f446a984aa 0x139a179c2f309e6 0x13c4179824504fa) (w 0xcdc279838b0776 0x17a61d085f285e7 0x15721d0c3a10809 0xe741d844058b76))))) (q (q (q (q (w 0xece1ce83b28763 0xf3a1dac39d0769 0xe7c1e543cf873e 0xf361cf83cc8797) (w 0x4ba2ddc21d0b71 0x8cc13c412f81ea 0xffe1cc83fe84f3 0x4121fdc39907f5)) (q (w 0x3dc1c440f381e6 0x416032868c81ef 0x3e21c4c43101f1 0x115422440f98866) (w 0x10ce229844a8863 0x10f207cc45301f1 0x111c11c443d88a6 0xe4c11b80f68473))) (q (q (w 0xe461cd839081ef 0xa0c12c84270bad 0x61a223c24505aa 0x96c16c4449822e) (w 0x9fc21385d70897 0xbcc27884470482 0x13cc19b838b0776 0x108c2e3833a888f)) (q (w 0x1156101822488a7 0x19ba223c44709e9 0xbac1f745c785d2 0x18c0d345f387d6) (w 0x1a3612c82ac8cdf 0x1b062dc86150449 0x174623c85b90ba1 0x6da361c0e501d2)))) (q (q (q (w 0xb2c1f646c5822e 0x1b260e5840e8d8f 0x1264101809709c1 0x12da313c6270446) (w 0x189e0e58627018a 0x108a365c25b0615 0xd3421584e30c2a 0x13dc1f9836b09f6)) (q (w 0x111c278824509f6 0x71e0e3840c8d9b 0x103621386cd09f1 0x114e229817b07c5) (w 0x12dc18b806105f5 0x183a366c0e508f2 0x108a047c4b7011e 0xfcc2718359040e))) (q (q (w 0x89a367c4f90c1f 0x1b4627186398c72 0x7ec23c80570165 0x1a0411382250396) (w 0x138c1b984b70192 0x10ac1c282bf08ba 0xafc2dc86cf0932 0x13c4122838509ce)) (q (w 0x13dc27d842b081a 0x23a340c4f9088e 0x1a04366849906b2 0x13dc27c82cf09f6) (w 0x1744271408f888e 0xf3a072c0eb01ca 0x17461e080eb828a 0xa8c1c786818776))))))) (q (q (q (q (q (q (w 0x1a3a151c3050d52 0x138c0dd80690396 0x89c06484b680d3 0x16e415182ed00d2) (w 0xe1427382bf08ba 0x13a420684f1048a 0x111c21584e3011e 0x1b0c24c406989f2)) (q (w 0x13ec03480b90c1e 0x13dc27c842b09c6 0x188a034c4f5088e 0xa8e271808f8396) (w 0x10ac271808f09f5 0xcac23c830d09f2 0x13dc278824500d2 0x175427a4069888e))) (q (q (w 0x183e0328082811f 0x183c347c1bb044d 0x324307c4e30da2 0x16e422e84e3096e) (w 0x10ac2068385057e 0x11e4278824505da 0x183c23c46c3862e 0x1b0c25b82a30192)) (q (w 0x11742dc808f05da 0x13c412284e7057e 0x13dc27d842b09c6 0x10341c284f9088e) (w 0x1a82151c06909d6 0xd0c2ee45b985a2 0xd2414084f48687 0x139c047c08f0686)))) (q (q (q (w 0x16e427482a30706 0x13ac20684f1048a 0x189c27d42a380d2 0xcac23c83470d3a) (w 0x1a427582a305ce 0x13e420684f1048a 0xa8e1ac863280d3 0xcae1e383c50bf9)) (q (w 0xf160e580d9044d 0x1a21e3c2810d01 0x2e40724069884e 0x16405b40e581d2) (w 0x16e6006830a881b 0xce22fec6b30775 0xb2c2fe460f8596 0xc122fec2f30716))) (q (q (w 0x93c1d1430585ba 0x170612d85c08c4f 0xeea319c38b0d35 0xa5402546818716) (w 0x1ace03586ca8d3b 0x13c4319823d05e5 0x3ce21b80f285e7 0xcdc0a2823b079d)) (q (w 0x10de1c586810782 0x1afa129c2530751 0x1b0e1c586810522 0x622365c25b0611) (w 0x1b360fc81f70326 0x196612082db0cb1 0xbcc307c2770c1d 0x1b0427142f3886e))))) (q (q (q (q (w 0x126430a86a48d83 0x138c06986c08d4b 0x1ac2360c45d0932 0x1ac627186c10d4a) (w 0xcac0e481630441 0x109421183f907ee 0x1ac607286b08393 0x114e1f982cf08a5)) (q (w 0x13c421b83410c65 0x1ac635883848683 0x912360c1850361 0x3aa1b4c36906ce) (w 0x3ae1dd83c1053a 0x3e607c8439025d 0x6e40db81910315 0xc9418e8244825f))) (q (q (w 0xf041e48138863b 0xeb431343258776 0xcc419682448873 0xbbc14b85bc8663) (w 0xb6e16d83448b7b 0xf7a0c4c18903e5 0x8404343f587ea 0x8f412080688c4f)) (q (w 0xeb419b85fc8d9f 0x17f603286c4866f 0xfb2362c2970489 0x122368c4030306) (w 0x6140d946d38052 0x10e61c584388367 0xf1c075824105b5 0x1b5e12a83a28dab)))) (q (q (q (w 0x11e236cc2e70ba9 0x1af41bc469f8d3e 0xc3436dc42909c6 0x51409c46dd89da) (w 0x173612b85cc8dbf 0x954184800f0751 0x10ec22182788dc3 0x1b8e1c783ba8887)) (q (w 0x3dc15983f50879 0x9c13c84450866 0x13bc19c833b0512 0xd4154402789ca) (w 0x13b434b85cc84f3 0x1b7427684e70d7a 0xdea144c42909c6 0x13ec16786bd004e))) (q (q (w 0xa24274842909c6 0x9e27b84ed09d6 0x1172144c2810da9 0x1af41bd82b504f2) (w 0x10a427184e70502 0x9c27a86bd0d2e 0x9e276842909c6 0x1a7a13cc3690691)) (q (w 0x13c42ff827d0b9e 0x107a1fac30d09ce 0xf461f9840b07a2 0x92611e82490609) (w 0x1732182c2ef0db1 0x11e21fac4e707ea 0xc3418c830900ce 0x9541fa82af06ee)))))) (q (q (q (q (q (w 0x9c27c84ed09ce 0xa042ee43f589e6 0xf461e884fa8867 0xa042ea83430691) (w 0x186c1e884f68687 0x9c27c84ed07ea 0xf461f98422804f 0x13d21fac26f0bad)) (q (w 0x58c2174027804e 0xf4c20f416182c2 0xaa20b1c3f306ee 0xd4155443d84ee) (w 0x13b234fc259088b 0x113c1fd46bd8db6 0x95c184444f8472 0x1af635e84f88dab))) (q (q (w 0x13d236cc2910cb9 0xa0421b42f385e6 0x13ac36dc4f5086f 0x1af420384e705e6) (w 0x1732179c4f3004e 0x17242eb826d04de 0x1af612a84f10716 0x13ac12c83370b91)) (q (w 0x13e427384f5086e 0x63c172844e866f 0xaaa0c7c425083e 0xd415e82e5849a) (w 0x9c19b84f2883f 0x186c35e84f4866f 0xbcc27984e7080e 0x9e19b84ed004e)))) (q (q (q (w 0xd4122827d0b85 0xa92179c4f1083e 0x64c0c3433784fa 0x10de0bd83e4883f) (w 0xd0a227c2470c5d 0xd4c275834d0bca 0x13d427384ed004e 0xe3c19283c68b87)) (q (w 0x95c15680090d96 0x186e1408349012e 0x186c1c886e109e5 0x12641a685c3061a) (w 0x13ec1a984eb06be 0x170e27384ed004e 0xe3c31080350d19 0xd0c140828905b6))) (q (q (w 0x139c2e184f50513 0x9c1a984eb069a 0x1ada2e1c4fb09da 0x9641d34621822e) (w 0x1b6c273462f822e 0x13b427d835309d6 0x170e2e184f3004e 0xe8a35ec2e705b9)) (q (w 0x3c18443f587ea 0xa24182861a8dbb 0xa2417986ae8513 0x12641a684f509da) (w 0xd4c27585c306be 0x13ec27384ed004e 0x13ec1a984eb0db6 0x13cc27384ed004e))))) (q (q (q (q (w 0xa2616782fa804f 0x13d2179c2cf0bbd 0x99c03484ed84fa 0x1b3c15d85f10552) (w 0xd401384f109ce 0x13c436782bb070a 0x170e01384e701d2 0x139c2f8824b09e5)) (q (w 0x114c27045df804e 0x139427781c90406 0x92612484e909ae 0x1a427380350bbd) (w 0x114e01385c306da 0x17fa2e1c0610511 0x1b3c15d832109da 0x13b601384f109ce))) (q (q (w 0x175c152827d0721 0xbce1ee82f30476 0xbcc33c86c908f1 0xc3427984ed09d2) (w 0x13c427386cf0576 0x13e41f9842b09c6 0x922179c027084e 0xd341b6806904ba)) (q (w 0xaec1ee82f3070a 0x138c27884e70d9e 0x9c21384f90856 0xf1423c424989d6) (w 0x9c22384f9065e 0x324300863885e7 0x138425b85d30012 0x13bc15581c90406)))) (q (q (q (w 0x97427c84d709ca 0x16ec1798385069a 0x111c22e842b09c6 0x114c27d824909ee) (w 0x139c27886cf0576 0x111c1268027084e 0x9c273824909ee 0x109c27c80e509f6)) (q (w 0xd9404740e5804e 0x9c36782bb01ca 0x108a047c4f109ce 0x185424c84eb06b2) (w 0xfcc047842b09c6 0x13ec013842709f2 0x1a4125838e81cb 0xa041b182a501d6))) (q (q (w 0xf7407284f50686 0x139c01386cf0576 0xd04279406989e2 0xcbc352847881cb) (w 0x1a427b8447011e 0x109c27c842b09c6 0xdc435841c9804e 0x13c427386cf0576)) (q (w 0x1a427b84470476 0x9c215842709f2 0xd0a047c1c9011e 0x13c436782bb01ca) (w 0x13dc013808f084e 0x9e27a84e700d2 0xed2034c17d0355 0xcaa047c26f024a)))))))) (q (q (q (q (q (q (q (w 0xba072c3f907ee 0xe2c2eb41c9852a 0x97619183088493 0x7e2179c66b0a11) (w 0x3c0ad432b826e 0xab415c8284865f 0xc2417385d88683 0x8921a1c66304ae)) (q (w 0x10ac284435982ca 0x36406d84ff06c7 0xea41dc815c878b 0xdac12243f7822a) (w 0x9f42e243f986da 0x7dc0c981f8888f 0x143400583a688a7 0x9bc281826b0556))) (q (q (w 0xb9c1f4445d84ce 0xcdc122447985e2 0x11ea26bc38b08f2 0xc8433c85050b86) (w 0x1444179830d0a16 0xc34285850d09ae 0x19c428384b908ba 0x19e428442f38a1e)) (q (w 0xbcc1e280cb08f6 0x137a179c4b90a16 0xaac179845f006e 0x56a179c2410a06) (w 0xcdc28143c58066 0x142c28782f3048a 0xc3434c42f388ba 0x135e09b81f688bb)))) (q (q (q (w 0x11e2270c38105e5 0x117428a44798716 0xbcc15784e10a12 0x176401c84de85e7) (w 0xc16281850b060a 0x143c18282f30a0d 0xc16009815c85e7 0xbce17982590a19)) (q (w 0x4ee0ad813b02b9 0xa12179c2f30a05 0x60c0f9445d851e 0xef4149828289c3) (w 0x142c08044e78782 0x13b6003804a89d7 0x13be10a821309d5 0x13c6340838b0ba1))) (q (q (w 0x11e434a826f0489 0x100c1f544798716 0x42c0ab44038306 0x564005815689f3) (w 0x2cc0a6802e89f7 0x77c275414d8162 0x92c122450583ba 0x35606a84968b77)) (q (w 0x170e12b8035054d 0xab2222c2570889 0x1af418445c58072 0xd2417486c48ba3) (w 0x996132834b8696 0xfbc1f48197030d 0x117622e82aa8ba7 0xb5c1f4819707dd))))) (q (q (q (q (w 0x65c0c383ee832f 0x44c0db419785ae 0x198c173830887d3 0x1b7c1dd45d784ae) (w 0x9541d445d98782 0xab413282a88bbf 0x9dc1e183be84cb 0xe7436b85928787)) (q (w 0x9541d346158736 0x9bc13483088c37 0x2c00683a88c73 0xec631c83b08cd7) (w 0xf0221ec2af0879 0x14a149c3bd0526 0x32c23143c18056 0x40231cc537097a))) (q (q (w 0x5ac30546718b32 0x149629281008c17 0x13ea151c3f30545 0x1a9626581010262) (w 0x4021f1c2cf07c5 0x14e408046af8996 0xfac2f985e88d63 0x1af612c80148bd3)) (q (w 0xe92362c38b0751 0x6640f946c98716 0x48c08f81568d9f 0x1b7e17482d88db7) (w 0x4ea00fc01f0101 0x7da370c15d0266 0x1b3a0a0c1310282 0xd5425946cf8322)))) (q (q (q (w 0x4440ae435586a6 0x1b9e0c881b88dcb 0x6e2374c42b0a41 0x17442dc46eb8222) (w 0xd7c2c145b9801a 0x15821aac355094a 0xad434245d18c9e 0x139e09b84e68c9f)) (q (w 0x1872363c3f10d8d 0x4540ad435586aa 0xf12376c66b0c3b 0x1bbe09886af0212) (w 0x1bbe377803302b1 0xb0616082c30489 0x1a92197c009065d 0x1bc60a580fb01fe))) (q (q (w 0xb16162823b058d 0xed2163c2cf07c9 0x106c09386f384de 0x1bd61a984c48837) (w 0x99e13782670b91 0x6da37bc2590981 0x8ec27846f98832 0x45409c46fb876a)) (q (w 0x1bf2201c4030dfb 0x1bea37ec3eb0306 0x5141db86af0806 0x17241c583a90242) (w 0x71c25c41458dee 0x11da0e3c4d3022e 0x141fa81c7010a 0x6841f885c90756)))))) (q (q (q (q (q (w 0x1bf40ce84cb001e 0x1bdc1d480ff0806 0xbac16c40858716 0x1054122827f0dba) (w 0xfac2f983a1075a 0x51434084cb0892 0x48404286af026a 0x1bdc2e4838b0752)) (q (w 0x68622483a8828b 0x4d40d0814507dd 0xea409080850d5e 0x21637b85c90716) (w 0x3fc08986f1030d 0xe841f58135896e 0xea409083b5047a 0xf3c07f86f70b92))) (q (q (w 0xe2c04283bd0526 0x91409a85f2828b 0x132c1e78145075a 0xef437b83a90b92) (w 0x2161c580850526 0x4d615f80370551 0x12220a2c26d0769 0x163a0d0c313062e)) (q (w 0x6860d08493062a 0x15c42b483190909 0x62c0d841a18342 0x134c18c84c68317) (w 0x12f423b84290856 0x85410986ae838f 0xbae033808684db 0x21426843ad803a)))) (q (q (q (w 0x494090815a87df 0x116c06f84c687e3 0x71420840df8bda 0x109415983db01ca) (w 0x13aa072c3770846 0x7aa0e2c17102e6 0x14121bbc205011a 0x37c31c43db83aa)) (q (w 0x105603586ea8807 0x110a224c6170d35 0x35c34542338466 0x164406084b28887) (w 0x17cc1d083ea890b 0x12de00883a68927 0x402132c28104c9 0xf420e6c1d3039a))) (q (q (w 0x4440ad4505840a 0xaa413b833e8ad3 0xe9412983b48ae3 0x17ce00481b68bdb) (w 0xcfa09cc1390779 0xe431a4617859e 0xef414983ce8c73 0x16762ce81008d03)) (q (w 0xc822f4c1850bd1 0xe6c0e6468b86da 0x1a6e1cd8100839b 0x56a375c17f0201) (w 0xe434646f18072 0x1bde09b84fa8d1b 0x1baa37dc115071d 0x1bf60fc81f70422))))) (q (q (q (q (w 0x7ca37fc03302b9 0xe40ae4701830a 0x17ce00585f28e07 0xef6340814b0779) (w 0x188a382c1110361 0x44c0d84623862e 0x82408686ae8e0f 0x1b1c21147098416)) (q (w 0x1c240d844238676 0x82c10486af03a6 0x1c2603581b68d8f 0x1c2e21483d109a5) (w 0x134421584c706be 0x125c0fd86c7030a 0x13e2363c4d5041a 0xc4c072470d82d6))) (q (q (w 0x7ec26484b5097e 0x392387c4b909aa 0x39626484b5097e 0x39418683ad038d) (w 0x1abc10e870f0986 0x8a425c820b0412 0xd7c21484d30456 0x7ec26a820d092e)) (q (w 0x133a072c4c70d8e 0x1a6a0e3c4d1010a 0x1a6a114c6cf0db6 0x402115c1d103b2) (w 0x165408043ad8916 0x25404684a48917 0x12fe0be81a6896b 0x125a261c02f016d)))) (q (q (q (w 0x11a2048c091012a 0x402264c0c3018e 0x9bc2db45958b0e 0x18c0d4426984d2) (w 0x16de03281b684df 0x104e2f484130d05 0xdba341c29f079d 0x1b1e05980af0056)) (q (w 0x108232bc2cf0cad 0x48c0ba470f87aa 0x123406284cc8e23 0x53c0a5804e8e27) (w 0x4dc1de84fa8e2b 0xd741ad84408e2f 0x1ade08a86b686b7 0x49c38cc32f07d1))) (q (q (w 0x17dc08985ed024a 0xe941f885ec8e37 0x1c760dd85fc87e3 0xab21e2c1150789) (w 0x155401c825907ee 0x17722b5c56b0ada 0xa041e383bb0532 0x13a62b584e88adb)) (q (w 0x15a22b5c0390275 0x80c11145698be6 0xffa390c1c30e3f 0x23431442e185c2) (w 0x3da391c20507ff 0xb841f247258862 0x10c422880f707c2 0x108a170c389085e))))))) (q (q (q (q (q (q (w 0x2543018353012a 0x4fc0a583be8713 0x1aee09386ba8c07 0x64e0c981990361) (w 0x88a039c0730095 0xc4c2b147278386 0x1cae34485068e53 0x1cb6118823505fd)) (q (w 0x133230ec0390c39 0xefa042c4cf010a 0x81c25043bf8792 0x1bfe09b86fe8793) (w 0xe9a397c2b508c9 0x5a40ac43af875e 0x5b4083815a8e63 0x1cd603182888e67))) (q (q (w 0x1cde23881c308bd 0x62a37ac6f509a9 0xe54205418b821e 0x18c28343958732) (w 0x45c35e45678ace 0x1af600b8065006a 0x12239cc0290169 0xe2c27a473b8042)) (q (w 0xac058473d89e6 0x1d0602a807e8e7f 0x189a0c7c375031d 0x83c357437583ae) (w 0x70c2b146278422 0x15c04447438a06 0x18c40bd83e08e8b 0x5f41634631870e)))) (q (q (q (w 0x16bc1a9857c8e8f 0x1d2e060849e8e93 0x116209fc13f0201 0x2023a6c0c10196) (w 0x121426a474f801e 0x3f407f8176890b 0x1d3406a845a82ef 0x1d3605e84a681ab)) (q (w 0x1d4606680c708fd 0x37606680dd08ed 0x1d4e06380c108e9 0x1d4c23b80d1092d) (w 0x120c18c856281a3 0x15e62bc81008ea7 0x15ce24a83150ae5 0x36e06580db08ed))) (q (q (w 0x36c22d80c708ad 0x2d417a80588eab 0x5c41174059815e 0x84c33840e781ce) (w 0x1d6614085d88eaf 0x1d6e10a82130af1 0x39a3aec0090c01 0x27436340e7842a)) (q (w 0x14bc04a85828d8f 0x1d861fa83088ebf 0xcd23b1c0350685 0x18543b043358482) (w 0x514155461584aa 0x1d9600785ec8ec3 0x15e20c5c0fd0315 0xe741d147678d12))))) (q (q (q (q (w 0x1dae12a83088ed3 0xe923b6c17b06ed 0x402087c10f024a 0x38c11743a58952) (w 0xaac39740e3841a 0xc5428e472f855e 0xc54251476f88fa 0xa6438a44a388ea)) (q (w 0x1a0a14cc3cd0796 0x164c305414f829e 0xf3610985948797 0x151a341c213045d) (w 0x1cbc1be47158e5a 0x1dc608985ec8e5b 0x147628e83130a41 0x131a3b9c3130511))) (q (q (w 0x1d3606a84690e9a 0x11823bac0bb094d 0xd4c0b1464f8c9e 0x185409087648eef) (w 0xf82090c6d70bbe 0xb5c1a2461587e6 0x147628e852c868b 0x115a36bc173045d)) (q (w 0x1cbc1be80c701b6 0x133403280110342 0x10ac2d183bd02a6 0x36e1c7802702de) (w 0x6dc0a886810b45 0x36c1c7802702ce 0xef40a8870881b7 0x9c06d838f0b46)))) (q (q (q (w 0x1c140c083ca81b7 0x9c2b4802701b6 0x36c215858881b7 0x1d540d0872c81b7) (w 0x17f42f9806b0022 0x1c641f4816f0856 0x16320a8c0db004e 0x5442c8858f0c2a)) (q (w 0xe1c1cd860b0302 0x6c438d871902f6 0x9c21580db0226 0x56c01c855c81b7) (w 0x36c013822d0222 0x1acc0d0841082a3 0x6e430883e70756 0x6ec215832f001a))) (q (q (w 0x4cc1c8815b03aa 0x8b40898157039a 0x74c01381510ee2 0x73409985ad01b6) (w 0x544089877102ae 0x36c0e9822d004e 0x1d4406e84bc81b7 0x144052804c82a3)) (q (w 0x2963a584bc809b 0x2ba0a9c17b03dd 0xf6411341cd81c2 0x33424b41d386fa) (w 0x1302052c0a501ae 0x75629880d7819a 0x7be29d80cd0999 0x14e2116c5c706dd)))))) (q (q (q (q (q (w 0xe221b7c4cb019a 0x6142f543898406 0xf66088856a8797 0xc922b4c0c50905) (w 0xb74331432584fe 0x106c0da46118bae 0x6d62ef83e7074e 0xfd21f3c2ed0101)) (q (w 0xb4415d43f58ed2 0x62e35d818a85a3 0x12fa20dc6dd04a5 0x66c02d405f80be) (w 0x172a30ac081010e 0x2fc22c45cb801a 0x115425e46638192 0x122426484c68d67))) (q (q (w 0x7542ac44c98eaa 0x162c066853c83ab 0x131406685348d77 0x1aee35d84ce8e0b) (w 0x1c2626280bf0949 0x127c23f80bb0979 0x11d606284748177 0xe2c14e85c706e1)) (q (w 0x1c142ba43718d86 0xe2c14e822c8e5b 0x183c075422d8d86 0x15741c585c70892) (w 0xa762ab855f069a 0xdc4116839f07f1 0xa742af86c30872 0x172c349422d8aba)))) (q (q (q (w 0xdc605f8474853b 0x14c426080c908c9 0x10e6128866c873f 0x14dc25380bf098d) (w 0xb2c35040a5814a 0x11d604881ea8893 0xdc423b80cf092d 0xf242b240bb8176)) (q (w 0x148406684ba819f 0x96c2f743c98a2e 0xebe08583ae8b8f 0x13ea307c1df01c5) (w 0x34c22d469382be 0x1a4c11340d3892e 0x142406684b88d27 0x34e33180d28d87))) (q (q (w 0x5722e8c5d10ac5 0x1b92331c1af0012 0x56401346e58012 0x1d2e0ad80268e5f) (w 0x7b225ac4b503d9 0x24625a84c50122 0x163225ac0090b71 0x1c7c29545b9884e)) (q (w 0x57c38c80268eab 0x1c6611282230376 0x1bf236ac06b0da9 0xc341be46fd812e) (w 0x1da606684d08ecb 0x84c051864d0ce1 0x56427b464d842a 0x39c0b986708ef3))))) (q (q (q (q (w 0x1bc03880550092 0x1dee0ee867080df 0x16f40b881730112 0x1bc0258049016e) (w 0xaac2b0477d8b32 0x77c3bd477f8086 0xa43bf822f0ef7 0xc008864d0efa)) (q (w 0x11bc248853f0012 0x1a642bf464d895e 0x9ac19982e7068e 0xabc044830d0662) (w 0x1664001806700a2 0x29c05685b306e6 0xa43bd802b045e 0x1df40b784f68efb))) (q (q (w 0x5cc39d477d895e 0x2bc10a82130ce2 0x24257877d00de 0x304248846f0c9a) (w 0x2e426880c70196 0x1582037c7690a7e 0x14c14b8245057a 0x2d405782f500ee)) (q (w 0x5c4014821501ce 0xae42b0464d8b32 0x21c029826b048a 0x15433881730042) (w 0x19343bd859900ae 0x2bc01087568e77 0x19343bd873b00fe 0x1b5e36b86708e77)))) (q (q (q (w 0x1d5e3bd8055014e 0x8401f86830ce1 0x1dec39d875700fe 0x30423784af0c9a) (w 0x14fc05c84d10196 0x1fa326c06f0ed2 0x28c04f822f007e 0x1b641548560807f)) (q (w 0x8bc05b803b008a 0x8401186710426 0x1dec2cc807f0106 0x28402a86d68077) (w 0xee3bd803f0076 0x3400583a70b49 0x1240298145007f 0x16f4029414580ee))) (q (q (w 0x4cc2d546838102 0x5c401e8779004e 0x1b5e01b84f6807b 0x1a0c2b0803d009e) (w 0x39c2148145016e 0x3ec0b88029042a 0x11bc25785990076 0x14fc05c80cb0182)) (q (w 0x1344326806f0ed2 0x124406384d08077 0x10c05b403b8076 0x1be215858c807b) (w 0x32426841458076 0x51429f864d88de 0x166417283f88db3 0xdfc36b803b0b1a))))))))) (q (q (q (q (q (q (q (q (w 0x14fc26880bf095e 0xec2c686d9028a 0xfc02542e58ac2 0x81c25780b700f2) (w 0xfe2d9822103f6 0x16c40e1871d0a21 0x14fc01d858d084e 0x14fc01f85a5028a)) (q (w 0xe14213808f028a 0xec2c682e50172 0x12bc05f84d0807f 0x14fc01f808f8056) (w 0xb941c28679028a 0xec2c685990172 0x514047853e807f 0xec2c685990cf2))) (q (q (w 0x2e41c2803f0cf6 0xfe01d858d05ca 0x163401f82bf0ac1 0xf142d2403b8076) (w 0xee01d802702be 0xfe058807900a5 0x51429f803b0c99 0x124406284d08077)) (q (w 0xee0a2853f0076 0x1792047c1cf0ce1 0x199c2a04145861a 0xab2110c317062a) (w 0xb3c19c42e588ba 0xdfe08983a8862f 0xa0a22ec17d0cdd 0x9dc30b458d8522)))) (q (q (q (w 0x199e0ae80268c9b 0x1a4a19fc095067d 0x1d0c2984671826e 0x157c1c5855c8d27) (w 0x1b6609987308daf 0x1bee37f81830df5 0x17ea38ec36d0e7d 0x2022fdc01d00ca)) (q (w 0x14c028809f0012 0xad41bd409f802e 0x4c40b384fa8e63 0xaac13d85ba8e77) (w 0x1c0a13dc5db0552 0xc4422045bb822a 0x10a406d4441861e 0x184e335861281b7))) (q (q (w 0xe12384c7090a69 0xac276473f8cf2 0xafc27682aa8e87 0x13b633c8295006a) (w 0x9340a483f90061 0xd400b82ab0096 0x13b41c28291057e 0xafc2ee44ed857e)) (q (w 0x2fc25844ed89da 0x1d4429b47578a82 0xb2613582c88ea3 0x1a7217fc06305fd) (w 0xa042df469d851e 0x56408e85e08b7f 0x7040d24769826e 0x19160e08644834b))))) (q (q (q (q (w 0x1fc04182710cb9 0xf6023803c8107 0x14a138c15f0e95 0x31c246465d81da) (w 0x1d42246c4cd0b12 0x54424484c7018a 0xe441d485a282a3 0x6bc0c280270bc2)) (q (w 0x6b600881ad0be6 0x131a018c2950061 0xdbc2c341af8dea 0xa9e14d82a6852b) (w 0xdbe297864f0a3d 0x11d629084750ae9 0x161e156828f0555 0x6da327c0370555))) (q (q (w 0x4430041ad835a 0x10641da46f58026 0x17ae2f583a70cea 0x1d2e0d9838d0825) (w 0x43434d82110135 0x9a3a8c1850372 0x7e436787510dca 0x61431d83b90e02)) (q (w 0x17aa0fcc1b30dea 0xab40fc874b022e 0x104c37a81850556 0x2c3ae41f98366) (w 0x106432885628bd7 0x104c1c683a70756 0xe3624185550376 0xe34209c5e1004d)))) (q (q (q (w 0x1bd4300806500d6 0x15721c6c5eb0366 0x17ac0fc838d022e 0xe362b484c083f3) (w 0x11cc22c83150885 0x1066234846308ae 0x6c2221c11504a5 0x4340ec81ad835a)) (q (w 0x5cc0ef822e88d3 0x12f405e84628aab 0x155205ec0d3093e 0x3a438e40ed81da) (w 0x10e611d843881d3 0x3e2077c0ef09d9 0x38404f40f981ea 0x7c60f88662813f))) (q (q (w 0x10e20dac1b50cf9 0x9540da423f847e 0x49401c8760836b 0x10e612c85ef0c3a) (w 0xbfa276c6410971 0x22c0f645558596 0x3443ba848883db 0x17be1de81588ad3)) (q (w 0x180623e81cb0a59 0x190625d86b309a9 0x1ad2331c13309f5 0x13b426946b3823a) (w 0xbc617883a089db 0x190425e816508b5 0x19061be85588743 0x14ba35ac3530ac9)))))) (q (q (q (q (q (w 0x806100849d040e 0x155a103c09d0165 0x4f407c46b58d6a 0x960f581e9004a) (w 0x3e60b4816d0d5d 0x39407641e98dde 0x83406840e58856 0x7a20f5c4c702a2)) (q (w 0x7ac21580bb041e 0x12e408181a483d7 0x12f40bd817f0dfe 0x1bdc0b780f903e6) (w 0x11dc0f384cf0bce 0x774352417f83d6 0x82c35741a5845e 0x5bc07281a50412))) (q (q (w 0x69637b84ce81cb 0x13020f4c0fd03d1 0x2940d284cb01de 0x39605c817f01ca) (w 0x3e40f986fb0779 0x133c0f385e70dee 0x39607281e90c4e 0x8ba07cc0170da5)) (q (w 0x66c040417f83ba 0xe1c3a3419b810e 0x13fc064845e834b 0x14d4064846683d3) (w 0xe361c6853083d7 0xc1a1dec1db0bf9 0x106a233c2d3063e 0x93e1c5824f04ce)))) (q (q (q (w 0xb92133c34d0e61 0xf7425a441b8026 0x34362853a896b 0x824270400b8016) (w 0x16de0ed85b689c3 0x14d20f4c1e90971 0xfcc32b45fd84ca 0xe8c20b83f487e7)) (q (w 0xfd600b874e8747 0xdf20cfc19f0169 0x19423f8151062a 0x4ba313c0db0a6e) (w 0x9c29e81170dfe 0xabc15f86270a76 0x189e06d80350556 0x14cc31382590a75))) (q (q (w 0x36c0a8462781b6 0x1b96312853a8d4b 0x36c01a8537057e 0x76c200841c8ddf) (w 0x36c18683130a82 0x54435e853a883b 0x107237bc37301b6 0x11fc35e81050766)) (q (w 0xdf2082c0db0442 0x1752082c1050dee 0x4142ed422186d2 0x36c29c82af057a) (w 0xd429986ef0dca 0x262082c62701b6 0x8f413282d50442 0xece1ec80268443))))) (q (q (q (q (w 0xf6606d80950979 0x1c0c09681530a2d 0x5e20a9c0db0222 0x1c1c29d441d81b6) (w 0x56c0a9841d0246 0x44438181330072 0x17f20a9c3b301b6 0x36c29c808b07b2)) (q (w 0x36c28b803902a6 0x178a0a9c0270766 0x54c01383d98072 0x188429d441d820a) (w 0x54c20e81f90722 0x168a082c0db020a 0x7e41ec83910c42 0xb9c0404153804e))) (q (q (w 0x178e18982f887b3 0x13122fec0db0805 0x49c37541eb83d6 0x6e61ce81b70372) (w 0xc541e387670b41 0x16541d6869b0486 0x4ec37084e90202 0x1a9401c811102a6)) (q (w 0x8041bc84748487 0x53c1dd435586aa 0x8041ac414f8392 0xba1d6c4e90832) (w 0xeb402c81c9054e 0x3c431d8217013a 0x90c09187330d4e 0x4ec370810501b6)))) (q (q (q (w 0xe4088815b02a6 0x10c05740f18d4a 0x36c0bc8639008e 0x64c07e803902b6) (w 0x7440d88195036e 0x18ec04e86e10222 0xe4088813b0d4e 0x11e0a980f103a2)) (q (w 0xc543b7837708ed 0xd5423a85730946 0x13a408280470402 0x18ec0d8817b0d4a) (w 0x4ec07881d10d4e 0x16dc01c811102a6 0xa442ee40478222 0x15ac01340af852e))) (q (q (w 0x96408b81f90d8a 0x45c00486f881e3 0xe4431782590c76 0x1842078c62101e2) (w 0x45c03586cb036a 0x64c02380268327 0x18d2078c42701e2 0x11415541938012)) (q (w 0x1ac12b8619002a 0x4440ad80470daa 0x3c427984270072 0x176c34e85c2808f) (w 0x5c01a82570cda 0x175c05c80db052a 0x73c3a040f180ca 0x204177803c836b))))))) (q (q (q (q (q (q (w 0x51c02585db00ae 0xcca0e7c6d30052 0xdd400a8057049a 0x73c080810d0bf6) (w 0x3c40528295036a 0x2e42fe8035002e 0x3c6032804701b6 0x1a92086c2ed07b1)) (q (w 0x2fc25440f181e2 0x1420dac5390996 0xafc01a801701de 0x2e425484a1039f) (w 0x874052837101a6 0x115425940d3892e 0x12aa0fcc429093e 0x5940138459078a))) (q (q (w 0x10a424f81f902be 0x7e62148427014a 0x12b4121c1370b75 0x7e424e80270942) (w 0x3f432f41f98956 0x19ac08a83f0849b 0x9cc09483b48523 0x128421c84988253)) (q (w 0x10920fcc1f90956 0x59429e427387aa 0x13841c7429588da 0x4dc31f860b0bde) (w 0x4dc2dd8560852f 0x1daa153c717071e 0xc34189856f00ce 0xcce054808885df)))) (q (q (q (w 0x178201fc0e1007d 0x1b8a070c00f0012 0x27431d828104b2 0xd24219861f0072) (w 0xd341a9857f0502 0xbbc248435589ee 0x75c04742ef8632 0x18c248851107d2)) (q (w 0x18627b805d00c2 0xec27b86710ea9 0x193c237408f8386 0xabc27b82b50ac2) (w 0xc6630e84f683af 0xdc614082570b89 0xdc1a4826708dd 0x13dc2cc82650502))) (q (q (w 0xc642d242678076 0xec1be43198ac2 0x5a403082fc86eb 0x91c12a846f0ade) (w 0x13dc1ba81d7056a 0x16942b0831909a2 0xac4159818e80c3 0x16cc2cb854f07a6)) (q (w 0x16942b0806105de 0x25c301835480c3 0x15fc25782670502 0xec1bd835306be) (w 0x1842b085b30632 0x113c1be40618b56 0x4741d3418f85fa 0xadc19b411d824a))))) (q (q (q (q (w 0x99e08a86fe83af 0x16e2037c06100dd 0xec38c406180c2 0xec04785108077) (w 0x16cc037853f0406 0xee03085b10a56 0xee01d82a709ed 0x16aa030c1470451)) (q (w 0x7ca01dc5a50076 0x44c0ab870700c2 0x44c381853080c3 0x1502037c0db026e) (w 0x14cc1d5822b0ca2 0x1b841d383a908fe 0x440048065082a 0x36c30287070376))) (q (q (w 0x14c2047c06f0226 0x1832115c0db083a 0x49409f86b10296 0x1b241c581810dda) (w 0x23c08980db0a72 0x44c035812e811f 0x138c115808f00de 0xe44335406f81b6)) (q (w 0x1bc089813b00de 0xcba047c0db09c6 0x4c437581b9021e 0x17dc0898539011e) (w 0x36c271806f0722 0x23c0088604811f 0x138c037839106fe 0xe44309408f81b6)))) (q (q (q (w 0x36c271808f00de 0x36c037853c811f 0x1c1a092c53b021f 0xb74350414b82f6) (w 0xa9e362803a8457 0xace1a783510875 0xade15c87430b0d 0x163a06ec0dd0911)) (q (w 0xbbe26984710196 0x9a6116826906c1 0x1d5c060842b0b1d 0x16ec2d343198962) (w 0xd5601c8562865f 0x13c0ac81430061 0xdc09a82bf01de 0x14c405c81b5017a))) (q (q (w 0xc605280bb004e 0x4a41da81270111 0x7e405f8030824f 0x37423f4031810a) (w 0x11ac064853a81bb 0x5240a3840c826b 0x116c06284568287 0x36406484768293)) (q (w 0x80c31440d98292 0x5f40de80248293 0x183401d40258236 0x6d616b803a8237) (w 0xea0c0c1810075 0xfac01d41838306 0xdd61f6803a85af 0xe421bbc38b0075)))))) (q (q (q (q (q (w 0xf7416e437f87ba 0xb4e169803a85bb 0xb7a16ac2d50075 0x61401d42df87ba) (w 0xe2e200803a830b 0xea1c7c3dd071d 0x172401d43918c66 0xb6e1ee82da8757)) (q (w 0x19620d9c1b30075 0x92401d43ad87ba 0x65e0cb803a8493 0xea097c3dd025d) (w 0x11e401d43c789e2 0xf562f4803a87a7 0xea1ecc4930075 0x1b0401d43eb8e02))) (q (q (w 0xfc6368803a87db 0xea200c5d30075 0x21401d440d8846 0x106639e803a810b) (w 0xea0c5c3dd0315 0xd1401d422d845a 0x10761ee85d0868b 0x622211c6690075)) (q (w 0x1b2401d418987ba 0x113e1ee86cc8877 0xea22bc5eb0075 0xf2c01d44598dea) (w 0xe261c4803a8797 0xea127c24f0075 0x2c01d445b89c2 0x119e233803a8017)))) (q (q (q (w 0x23a110c2210075 0xf74115408f87ba 0x9a6134803a8457 0xea018c0310075) (w 0x1cdc231403b8dae 0x15d4189858087bb 0x11c604e80b488df 0x11d625680c1099d)) (q (w 0xcd223bc42b09fd 0xd7c28243358476 0x124606384b888f3 0x124e28480cb0971) (w 0x10ac28480c10971 0xbd404144998936 0x2fc25c40838482 0xbd624d849909fe))) (q (q (w 0xcce33c83330709 0x1b0c27f816f09bd 0x126e36184fe8933 0x126224ec055038a) (w 0x12c028802b0666 0xcce17a80b90a16 0x2e4053822f0935 0xbcc044449985ea)) (q (w 0x10e02180b90932 0x10c33c87450581 0xbd405c850b0536 0xb041c087448087) (w 0x126c10981c48933 0x142c04485bd007a 0x126424e82f50172 0x142c19980430092))))) (q (q (q (q (w 0x140a01ec2f50172 0x2da01ec03d006a 0x77c0e284ef0d06 0xbd405c850b03ba) (w 0x13aa021c07b00ea 0x14c05b81230332 0x109c160836d0c56 0x90417a80b90a16)) (q (w 0x13fc01e807b0d86 0xcce33c86c280eb 0x1d627f850b00ea 0x13fc03a802b0665) (w 0x10a03ac2f50a16 0xbd403a83db0052 0x73c2814043807a 0x13fc361850b0172))) (q (q (w 0xf417a802907b6 0x73e004804880eb 0x2dc0cc84eb0246 0x2e4213836b0c56) (w 0x1d410e86c305ea 0x73a038c03d00e2 0x66605c81dd038a 0x2402582c10d85)) (q (w 0x142c0cc84ff00e2 0x1c603a803d0172 0xb040f2812300a5 0x142c10e86c3084e) (w 0x15c0cd8075007a 0x10c05c80710102 0x176c281403d85ea 0xf427f81c500a6)))) (q (q (q (w 0x15c28580750336 0x10c05c80710102 0x1cfa01ec01705ea 0x8c1fc802b0082) (w 0x117c21584928047 0xf601e81e9007a 0x11ec25c80c508ed 0x12442844041807a)) (q (w 0xf601e847b0082 0x106101870f08a9 0x18a2021c3770e2d 0x5c04440718116) (w 0x34426340758bf2 0x1294060857481a3 0x15642ff85888333 0x7600e807e838b))) (q (q (w 0x73e100865b0a85 0x164a0f2c0950c51 0x7a61cd839d0d2a 0x74e0e1831303a5) (w 0xeca17ac3010da9 0xc060a980090c76 0x68627481a105f5 0x194c05882010449)) (q (w 0x6c2058c02f0342 0x1ccc08081810d1e 0x56c370815f0162 0x54c004809d004e) (w 0x3c165805d008e 0xbb412086df020a 0xbd418082df05b2 0x912058c06503d2)))))))) (q (q (q (q (q (q (q (w 0x161c1bf867505aa 0x241d4863b0326 0x242f8418183d2 0x2c4032815101b2) (w 0x4417a80db020a 0x4431d85a28163 0x4400781810012 0x73c10085168303)) (q (w 0x904174814c8343 0x149c19f857a829b 0xb2c04284f301c2 0xab414282a704ee) (w 0x3c16c82410012 0x606008818105be 0x6020c9c6970325 0xd4c0c941cf80ce))) (q (q (w 0x64e2bd85a90b12 0x199a070c0e1004d 0x3c0c985df0772 0x6041818009055a) (w 0x12341fb80268327 0x131406384868403 0x2410082ac850b 0x6041818193039e)) (q (w 0x64c004863a8327 0x168a0c9c1810606 0x6d41bf800f0bbe 0xb920dac1810326) (w 0x64c0da83030012 0xb4415541938302 0x604181800905ca 0x16a20dac1e90326)))) (q (q (q (w 0x149c266850d0e46 0xafc1c1814d03f2 0x178415d82d305da 0x178404e83f703d2) (w 0x9c15582ad0c76 0x2c400781b50012 0x2c60c981810606 0x14520a6c2dd0459)) (q (w 0x7a412241818e56 0x6d60f485ce8327 0xc820e7c1e90575 0x7a433c420183d2) (w 0xaee0f48390848b 0xc72080c1e90201 0x7a42de42d183d2 0xb7e0f4836885a7))) (q (q (w 0x922172c1e90661 0x7a41a1424983d2 0xbd60f4834a85db 0xf4a180c1e90c15) (w 0x7a4160431d83d2 0xc860f486ea8583 0xd8213cc1e904f1 0x7a4345433183d2)) (q (w 0xd0e0f483f88667 0x3ba1a5c1e90df9 0x7a409f40ef83d2 0xd860f485da827f) (w 0x17e21b4c1e90ec5 0x7a413d436d83d2 0x9960f4826484f7 0x88214bc1e9052d))))) (q (q (q (q (w 0x7a4134422183d2 0x20e0f4808284d3 0x1d2011c1e90045 0xffc290407583d2) (w 0x116c31881f283d3 0x82426785e70e2e 0x5ac0b386af0976 0x39406f43838852)) (q (w 0x8d411b866481bf 0x1aa4058876a8723 0x1ab2168c2d10737 0x8dc321439d86a6) (w 0xe442a943d3846a 0x8c42f143918aa2 0xe417643db846a 0xfde1bb86b685db))) (q (q (w 0x15342a5854509ca 0x14621e9c3d307f3 0x15342a283d30486 0x802121c4e50a96) (w 0x8a41ea41d783ae 0x76c1f484e487a7 0x17418a85510902 0x151c38a82f907b6)) (q (w 0x90c28082350462 0x8d411b84368463 0x1054118423587f2 0x90c2808549046a) (w 0xe44213854b09ca 0x11a4080423187f2 0x8f416c82ba846b 0x109c1d182490dba)))) (q (q (q (w 0x17b211bc2a706ee 0xddc1e780fb0026 0x8dc149811b0487 0xaea08dc42706ee) (w 0xaee11b84270896 0xaec12082590d7d 0xf1a11bc23706ee 0x46c11b83b70482)) (q (w 0xf4c013411b8576 0x83c10881b3046a 0x7c434341b387d6 0x6ec0d881b7044a) (w 0x4dc0ab815f044e 0x4020d8c113021e 0x4dc3b4814108a6 0x118c06184bc846b))) (q (q (w 0xff2061c0d908fe 0x3661188351069e 0x93c1d584170491 0x14b211bc6cb04b6) (w 0xddc14842418c46 0x3c12d82a68493 0x70402f400f846e 0x13d408d84f280bf)) (q (w 0x144011804e849f 0x157a011c2bf01de 0x362027c55d0236 0xde4344818d04c6) (w 0xdf40d3840f0822 0x3be118823881b3 0x11020c6c23106b5 0x8c415942398462)))))) (q (q (q (q (q (w 0x1574021855e8463 0x49606d81248087 0x1b7a068c56901a1 0x3fc0a1414d829a) (w 0x96e08b812e8287 0x89a034c06300d1 0x8ec141426382be 0x6e42138603076a)) (q (w 0x55c1c783a70d66 0x444273813708ae 0x6e601c8009001a 0x6e42ae825b0235) (w 0x15720dcc0390012 0x34088823b854e 0x24088812f0072 0x1c5c0d8838e825f))) (q (q (w 0x115c36d834b017a 0x4dc01980db0372 0x402097c5f3025e 0x1b9c0ad81b70246) (w 0x17840db81110dc2 0x9020d8c111025e 0x11f429784270c02 0x98c0ad41b989d2)) (q (w 0x16d2120c111025e 0x109c22a84950396 0x1ac03281b90482 0x17840ad815f0362) (w 0x14c20dcc111025e 0x1ac06d81b9020a 0x36c1c6406b8362 0x36c03580c30be2)))) (q (q (q (w 0x4bc0d880650022 0xbc10b805880d7 0x161c329809d049a 0x36c2ae863b0be2) (w 0x178403286e102b6 0x4403582a7025e 0x8ea017c1b10222 0x1ac0d881110022)) (q (w 0x18ec048852680b3 0xa9c01781a100b2 0x4b40d8801100d6 0x44409785e102ba) (w 0xcc264401181b6 0x16608a848c805f 0x1302017c02f02b6 0x1640b7815b006e))) (q (q (w 0x1b41b981510992 0x119202cc027018e 0x10e2032c4c10196 0x32c235806b8852) (w 0x1332036c02700ca 0x194013806d00d6 0xe1c3a3837680cb 0xdcc032840280d7)) (q (w 0x2461bb840080db 0x19c27481a50751 0xf431d80150e0a 0x3c412c8017022a) (w 0xfbc1b9805901ba 0x1b401380e50976 0x5f416384e8818f 0xea428b8067070e))))) (q (q (q (q (w 0x45413382a7002a 0x96431d8705002e 0x31c0668125007a 0x9c1b9805901ba) (w 0x754036803500da 0xb94044403586e6 0x18c3b940c783c6 0x4160b783c481bb)) (q (w 0x191a088c2030a61 0x59c201412f82fa 0x5c0cd41a182d2 0x15c0c941a580ce) (w 0x6e60b780268363 0x6441ba41cb845e 0x5bc0174191833a 0xbe1b984c9004e))) (q (q (w 0x9a09bc137004d 0x12d4007419d8872 0x78e15181f8801f 0x195409083b902b1) (w 0x162401b82b705a2 0x3442c5816f0ab2 0xbc05c842b0992 0x8bc07383cc805f)) (q (w 0xbe017802681a3 0x14c14782f50969 0xc9c0da802b0092 0xec16b41598042) (w 0x6d415c815905e2 0x2ac053803f0652 0x19c03f80a1010e 0x840ef860f030e)))) (q (q (q (w 0xbc07e817301da 0x168201fc0b901b6 0x8bc05a81dd0052 0x84c10a85a08157) (w 0x2d404e80aa816b 0x2ae05c802f007e 0x15e40acc02908e1 0x61e3ad822f03ba)) (q (w 0x7742ca821502b1 0x2ac0c3835301a2 0xfc05c802f0856 0x1ec2e540ab869a) (w 0xdb4068c029016e 0xdb40174159845e 0x8bc1a6815901f2 0x167207cc02f0172))) (q (q (w 0xb2c214817d0c6e 0x564038834682b3 0x2d434d8525032e 0x3e40fd8213042a) (w 0x36c01e834d0156 0xf442ce4071807e 0x2d434d81970852 0x36c0fd8213042a)) (q (w 0x402055c071007e 0x2ac11781dd007e 0x34207cc02f0172 0x5c11f86d305be) (w 0x8bc01780f902b3 0x1b1a055c0b90156 0x3e6103830705d2 0x6d403e82d30781))))))) (q (q (q (q (q (q (w 0x14a07cc20701f2 0x61e054814d06c2 0xf6404e87390d35 0x1dc18382dd030e) (w 0x78407c805700f6 0x36c11781dd0bea 0x2e4017842b00ce 0x103207cc0ab007e)) (q (w 0x2d4292809503ca 0x854136875b083e 0x2ac07c81fb0426 0xfc06d803d00e2) (w 0x5c25a86d280e3 0x1b4c11680d08157 0x2ac033801706d2 0x4040ac820d01c6))) (q (q (w 0x1c4071820d03ba 0x1c601f80b9005e 0x154055c0670d21 0xfc05c810103ba) (w 0xfe017807102e2 0xe9435780c10b29 0x18541f3830680e3 0x19c1b48558816b)) (q (w 0x1b62068c0c1005e 0x10ac06840e3806e 0x34401f81f881a3 0x38e071802681a3) (w 0x1c406884c1099e 0x10ac01f802f01da 0xd7c385808481a3 0x131c06881fb090a)))) (q (q (q (w 0x3e601f84970856 0xbac18f805b0155 0xbc0ef80b90042 0x2ae215803f00e2) (w 0x129a0acc1030355 0x3040fc418783d2 0x61c07c803f032f 0x36c01e80ab0416)) (q (w 0x3440fd803f0856 0x198c10c40ab81f2 0x344013816f0b16 0xfc0cb842b007e) (w 0x16c03f40f981f2 0x77c010806708ce 0x82c03880b9005e 0x344215803f01f2))) (q (q (w 0x11e4269405b8156 0x7e426384bb010a 0xfc21584850852 0x19c11b858880e3) (w 0x1c4060802f0b16 0x18a401f842b03f2 0x304290808d040a 0xf40fc848500e2)) (q (w 0xfe215803f01b6 0x77401f82090395 0xfe01780b900b6 0x7741098177045d) (w 0x10ac01f874d0172 0x1c185405b805e 0x1fc04182df029a 0x1c6033823f05da))))) (q (q (q (q (w 0xe0c2c580cb08d9 0x72411781e7086a 0x1c426180b7053e 0xbc02a81dd00b6) (w 0x1d3410980b901fe 0x53a041c42b007e 0x27409d8345071e 0x42e381c90106)) (q (w 0xed405980b7000a 0x19c11f807100fe 0x154109805b0852 0x2e407e80ff03ba) (w 0x10ac01f874d005e 0xdb400e810080b7 0x1942c4401d80ce 0x20e003830880e3))) (q (q (w 0x7401681b50102 0xbc05c80b700ce 0x16c215803f0e9a 0xb410a801c805b) (w 0xfc3a6802f0172 0x7a00ec05b0856 0xb7c00fc32700ce 0xfc3a6802f0172)) (q (w 0x712016c01d0856 0xc22046c2c50b1a 0x19c12b80af036a 0x2ac032808c8157) (w 0xfc017801d005a 0x32c26a401d8856 0xba016c59108e6 0x20c043408d80ce)))) (q (q (q (w 0x20e046802f0172 0x8bc055c1a1004d 0x16c08082150172 0x16e215803f0e9a) (w 0x19ac00783b904f1 0x4ac0ab815b0762 0x42c03840af8e9a 0x234214858b015e)) (q (w 0x2840418079064e 0x5ac00e80b9045e 0x1d34017805b004e 0x19202dc42b007e) (w 0x16e02d803f807e 0x1624038c39b0ab1 0xbc02d807b007e 0x12200ec01d0856))) (q (q (w 0xb7a017c0510536 0x740a880a5047e 0x944033825c807f 0xfc1b283310176) (w 0xcc013403f803a 0x16e015804b0067 0x2ec03cc0c30402 0x2e401f83850646)) (q (w 0x67c074407b803a 0xe9c2ae40838056 0x1ec0028129000e 0xe1419180c3088a) (w 0xfc00e80b9084e 0x2e402d81b4807f 0x16e2018017014a 0x1ee00e803f02a2)))))) (q (q (q (q (q (w 0x64c08082510c59 0x12a046c02b0052 0x15c046804b8b96 0x1ec0d28081010e) (w 0x2942018067002e 0x7405c803f02a2 0x1ee05c829c807f 0x100c1c2823f0685)) (q (w 0x1ee00e80b900f6 0xe141a1801b0095 0x2e403d81510186 0x8ac134404b803a) (w 0x94400d82750b9a 0x30c1c2836b0686 0xfc00e80b902a2 0xd0c054801e8037))) (q (q (w 0x15c046401f870a 0x5c0d280870102 0x6c033801f0806 0x6e00e80b90096) (w 0x2f403380170169 0x7405c801b0176 0x7e0f785888037 0x6c191801d00b5)) (q (w 0x54403c801a8097 0x7402580bb0172 0xa1c14c82a080b7 0x404041809d0bc2) (w 0x433d814302ea 0x111402d8019000a 0xc6c10083330056 0x12c0a880bb0186)))) (q (q (q (w 0x7405c803f0036 0x30c12e84028033 0x6e0018007003a 0x5c0a886610581) (w 0x7400380030036 0xafc1c640038032 0x1e00c801d0186 0x56c0ae8123027d)) (q (w 0x1b2c0e7855c8037 0xc8c033808100ae 0x1c00c80030172 0x1c0338323016a) (w 0x1aea003c0030172 0x48c388813f077e 0x1a74009802f0036 0x8fc2e583090326))) (q (q (w 0x694043808100ae 0x100c05280030172 0x74003815100ce 0xc194842c8007) (w 0xe00e800702a2 0x1e0e380c908d9 0x13b200cc037004d 0x1aea00ec3dd0192)) (q (w 0x9641a0402f86e6 0xd842af403f8d3e 0x2403f80570097 0x5cc010804900a6) (w 0x854109848b03be 0x15f2024c0b9005e 0xb9c1a383750512 0x24026826b0326))))) (q (q (q (q (w 0x36c00184e9083e 0x84c2458173041a 0x174186802f042a 0x22403f80c705e2) (w 0x2b405380a30056 0x122c0ef80210092 0xbc05c8213042a 0x8bc0b784f48043)) (q (w 0x2e4014848b03ba 0xa6017802101da 0x26348800900e5 0x22015c0e700e9) (w 0x15405b802b05a6 0x3b405c80e70916 0x26014802f0042 0xae169807d0cb9))) (q (q (w 0xd3401586a3013d 0xa405c81cd016e 0x13a40f085ad0626 0x77424581710006) (w 0xbc01080ed0012 0x1dc02580528057 0x122c0b8802b00ae 0x3b405c800903ba)) (q (w 0x26014802f0042 0x1b40048059091d 0x97c1be400988ea 0xd740c6823905fa) (w 0x157c21c85a28043 0x9a014c0270852 0x4c4013402b8e76 0x1260a08026805f)))) (q (q (q (w 0x1132025c3af004d 0xa44013404d81de 0x1561ca80d880a7 0x9a02cc671004d) (w 0x80c38c405b846a 0x1ce167839c80db 0x9203ac1670cc5 0xc4c2d64025843e)) (q (w 0x1e60c5877080ef 0x2542cd82310675 0x11bc1898311059e 0x9cc112407b89d2) (w 0x14541a9820300fb 0x1154012871e8107 0x2361ca859a8113 0x1c7c33981bb0295))) (q (w 0x18c11b84e8813b 0x1c842b2409f80ba 0x14c428d85630a06 0x159404e80268147) (w 0x140c0a48564813b 0x27604e851a814f 0x27428d8095014d 0x9d8aae)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1761313),(3,8634116637182480883745),(4,15704268833),(5,1058451475145834560),(7,1058472920656568463),(8,129207717257391),(12,13892722831),(13,833264898855452814),(14,74960485185565614680776737),(15,126458871152673),(16,1010196854678518976518289621014),(17,68009715026031669142495374),(18,34760306955501745880883249),(19,174),(20,1917121),(21,12953542829),(22,123154967003169),(23,12550774955),(24,105563586183201),(25,1187983),(26,1058472918910771233),(29,15235399794),(30,12214255649),(31,8634116677870652891278),(32,563013729458282528),(33,113262248452210),(35,16711803063),(36,102815948292238),(37,136904701427881),(38,1598832848935682120),(39,123709689544818),(41,16644890850),(42,2454453841690618017424024256380950),(44,1058448721131798560),(45,129205166882958),(47,4243043903368260214809),(48,69823841746828046554751146),(50,106112536551457),(52,4243142982560062423071),(53,71032915320488666857955383),(54,8523219989509460942880),(55,129208119910464),(56,1040454673722171488),(57,37783175050993312379396127),(58,129205569708205),(59,1117021356958621783),(60,74961924229784845294100595),(61,64472588387813157402843572623867600927),(62,563000535318757408),(65,55009703870679231280627744),(66,933918),(68,37783175064489815731265568),(70,16643825752),(71,127005874872384),(72,8671010161618616500338),(78,571994192207910975418723991583),(79,8671010108833265868823),(81,9150512907648775929888),(82,123158188490785),(85,123157181997089),(88,14161666199),(94,105563586428961),(97,105563317993505),(103,113260167176253),(105,85766269313052),(106,85771571437601),(107,113256207753249),(109,1581239),(110,36574249231378683204657183),(111,8264983614363827183646),(112,15772115095),(113,129206509215889),(114,842269347316768798),(117,129207784677578),(119,1824012830304206920),(120,123159195344929),(121,27112308775),(123,2900067),(128,12081004712),(130,127006546452625),(134,7859263322892843270280),(135,15503646784),(136,927847084743696443),(141,1058472921126355058),(142,127006882013353),(144,1117019716349255887),(146,1499200),(147,74961997971732838896312468),(151,4464630012234143359001),(154,1035933477075427359),(155,15772115115),(156,8707921672960638042284),(162,119311038160928),(168,123158188458017),(169,13893066935),(172,91812912316438),(176,15089887047994768236578),(177,4612231017210728644696),(191,7121289988699447361689),(192,8043600124601765904416),(193,102816485367922),(194,102816619585650),(196,6936818044912748806259),(199,62567150477271541508997142),(200,115461137539186),(201,14228750536),(204,8265123215508592926751),(205,7969808679346279465096),(206,16644890831),(214,102816686727334),(215,123159932805150),(216,918844285683703957),(217,842273747042017394),(218,119311441690777),(220,12953460881),(227,15503081502),(231,123709286916303),(233,4464548962834684764192),(234,123159128309793),(235,8670983143871089336518),(241,5755947167478973161531),(245,981890281547448353),(246,85216178167850),(248,6899906540717217112215),(250,102816753819802),(252,1277980),(272,71032472535644281364398194),(276,8375664084311025746090),(280,14315123814493904920648),(281,3689727158897085054986),(283,1058472920454709362),(289,74962145631270866876162162),(290,123709622419609),(292,1117021915707727986),(294,105565264421008),(295,123709689282674),(297,127008761258150),(306,1058466322848104590),(307,1058472918575866001),(311,391843957598109727),(312,11141234737),(313,68725651243057),(317,8523382166934332252302),(322,981868288160776225),(324,517963990832963606),(328,136354945843375),(329,129207784546474),(330,128655746531377),(331,8671005648673207345294),(339,1058472919313989746),(352,123709286916241),(355,517967839324987442),(356,1008925627570028688),(360,1121523315238363340),(362,120410819158130),(365,8117553798412569755763),(367,121510733349021),(368,2515315931222542520785436999483426),(375,1117015862554853409),(377,14564114486),(379,73752592536779443454320793),(383,391858252256043039),(384,106114953126063),(386,109413152407694),(395,517964540790104138),(396,1116978477548183583),(398,1058472920589369458),(400,842273747646120104),(402,8670987648569557074094),(405,1058448728716075162),(407,1117006518786801784),(410,1117015867454496920),(411,1058460275534569670),(415,409872651033993247),(426,136351187067000),(428,35738154696721),(433,106115086680118),(439,8043618164839402651680),(440,1058466323385409711),(442,134154512908402),(443,129208120270962),(447,15705333875),(452,37783138157505163483897887),(453,136905641074802),(454,113262583808033),(455,15436898419),(461,127008090284239),(463,113262583742497),(464,864793392700456990),(470,8670983144970533838963),(473,128656753508535),(474,136355079848104),(478,136904701304985),(481,129204025663563),(484,1008911882129981473),(485,8523287577596651708530),(487,15906472108),(494,9150449851753615007760),(497,522480784801194034),(502,842274297670320242),(504,1121511768487010418),(505,37783396492986990186684471),(506,7969745628951496261777),(507,1058472919918043250),(509,13724918087124272185396),(512,1017928976990388338),(513,123158188392481),(514,15436210192),(521,129205166981262),(522,118209782366383),(524,15235137650),(525,1053962173465026702),(526,136353267228787),(529,842273747041992818),(535,15089887040847405711394),(536,3187043),(537,129207314809039),(540,136354945687727),(541,1058473471284396146),(542,113808983597131),(543,1058466873409683661),(545,127008761258159),(547,1058459725644292241),(548,14497275987),(551,842273197286178931),(553,102816485294234),(554,562985691509030944),(555,102816619290738),(556,109413957820530),(557,869297544567799922),(558,4243142982560129671199),(567,9150593986729276547159),(578,123155772309537),(603,127558852329623),(607,517946396499173398),(612,123155504037921),(619,1058449279075868826),(627,8670987648019868377263),(628,1753174),(636,1040428282691272873),(637,11812593834),(654,9150593984536695742522),(682,950307354829053983),(691,8043744286519219970071),(694,129207784661199),(696,7674777857857472315418),(733,127007485976746),(735,1058466322848489614),(736,127008090284185),(746,1058466873409683663),(748,1058470170803519662),(754,114905475383328),(758,1117019716348870822),(760,1013423728900579470),(761,12349530255),(767,1040449725382910154),(771,9150593984536427307062),(772,9150593972441799458873),(779,517963990765748250),(780,8265118739953760731278),(781,1044962121573064870),(786,127007553347726),(789,1116998273120780461),(797,1058466322848465038),(798,109413219557518),(800,1008919572134887456),(802,292764215704543257),(804,96218677321870),(805,116006195052594),(806,914293952382427162),(810,1040449725315760270),(811,4280162589091381600311),(819,11409866894),(823,391843957598208031),(825,4612095881731566354463),(827,414381198463688735),(830,1040449725517127830),(831,563003285842771994),(832,129207784276138),(834,563003285842821152),(836,563003285842886688),(838,127007486197935),(841,1117005970171936825),(844,563003285842886736),(845,124806650757288),(853,562985691509047338),(854,414381199000559647),(858,119860592648285),(859,127008761307311),(860,409860555399315487),(861,128657894408225),(862,1040445325658235025),(871,102816753819818),(876,1058442131310518414),(884,106115355115578),(886,127008761053359),(888,113811266068646),(889,136355079987368),(897,113811198918822),(900,981890282352754721),(902,1040437628540108969),(905,126454038274081),(907,129207784399023),(909,1117019716348993711),(911,562985691509096480),(912,4612230989720387510304),(914,3186787),(915,544971293066715168),(916,1117005963795832919),(918,1008926176184057889),(919,11812552846),(922,4243161012903638130719),(932,128657490976861),(937,1117005967486885977),(940,8670987648569691291822),(941,8043649714780571410522),(943,981886981669904411),(946,119303521828896),(950,806213056735731741),(955,4612231017210728636504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2456401,get4 s2456401 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2456401 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x29e186839b0a39 0x272054c011004d 0x441bf409d833a 0xb82056c02700f2) (w 0x6fc11340af82fa 0x8940ff81fd015e 0x1c9403d40af82ca 0x13a4167873507ca)) (q (w 0x1ee289817d0b1e 0x2ce1cd825503ad 0x1e41c3841d07bd 0xc27482cf004e) (w 0x195a03cc557013a 0xc274851b083a 0x27403c803d0aae 0x100c35e815080f3))) (q (q (w 0xf4304845c816b 0x33427483c9016a 0x2d603c809d0006 0x6401140ad815a) (w 0x2ee230847d016f 0x7601e801d097d 0x7415f80370ae1 0x34c05d8095004e)) (q (w 0xb3c056803d00c6 0x2fc06484e90172 0x1e404e8003018a 0x2dc243401d816a) (w 0x2d400e870903d6 0x27405c80c500f2 0x1e63b2839a803b 0x1e40da82af066d)))) (q (q (q (w 0x374274839b04aa 0x13fc097847f0a7a 0x145c29a8537024a 0x102432b40798a62) (w 0x27627487350cde 0x13fc0be853d0166 0x14d42988079024a 0x7404740798a2e)) (q (w 0xf41f98542811f 0x1e400184e9011e 0x7429a85170a82 0x1e61bb871a803b) (w 0x2b62af808f804e 0x6a41818103054d 0xec04f82370802 0x1a4c0e984e90abe))) (q (q (w 0x2b42b185590a06 0x2b600e804f003a 0x23e00e808f0765 0xdc01f40b5815a) (w 0x2de35b8026807f 0x2b600e8377015a 0x63c15a803707b9 0x2b429440bb86fa)) (q (w 0xfc01c8618818f 0x32e0e1850e807f 0x16b4065871f0b5d 0x2b605a80ad018e) (w 0x2b409240b58a62 0x9c05d8054818f 0x14dc09084e90626 0x7408d8377013e))))) (q (q (q (q (w 0x13fc05a85410a6a 0x2b429e80ad018e 0x157c08d81d480ab 0x49a04fc055003a) (w 0xddc21d82530362 0x23c04f40ad863a 0x2b4081826e811f 0x100c3048027088e)) (q (w 0xc405c811b02a2 0xf404f80cd003a 0x15400184e9011e 0x123c01b8022811f) (w 0x23c35d824f000e 0xc405c80c5013e 0x14da003c01d00aa 0x1c00e811b006a))) (q (q (w 0x1e003853d00aa 0x13a418985e50865 0xd6140868c803b 0x1d6202ac68d004d) (w 0x2a4216408f8d6e 0x3ec09c409f8146 0x45c15385ed0486 0x1e41bb85d904fe)) (q (w 0x24616a809080f3 0x27c051c28100a9 0x2b60ea809f800e 0x2d612582bd0549) (w 0xb6c05880170219 0xa0405a82df0baa 0xc05c8007015a 0x27c20180a502a2)))) (q (q (q (w 0xddc04780ac814b 0x202047c007014a 0x49c00b83f5096e 0xe1416182c100ae) (w 0xe7c1c68365048a 0xeb405f81f90172 0x23c003809f0006 0x27a00bc0070146)) (q (w 0xa441924057873e 0x15c1608385063a 0xd9405c80790122 0x27c05f808f03f2) (w 0x15e00b8377000e 0x175421982d5039d 0x7e41b2801700ae 0x27c00380bf011e))) (q (q (w 0x1e00380a30a62 0x157a00bc12d03d9 0xdc13d4057800e 0x16b439085ae80f3) (w 0x15c21c84f48103 0x2242834057800e 0x1c84286408f8aee 0x29602b85a8813f)) (q (w 0x2b61cc83970841 0x27a05ac0570a4d 0x168c2d3842d0022 0x15c05a80a509e6) (w 0x1a1421e86768023 0x4429d409f86a6 0x1014011401180ae 0x2e409a84ab0e26)))))) (q (q (q (q (q (w 0x8e2ae80bf0192 0x29619e83c30849 0x15c06680230b11 0x4602b853b0022) (w 0x162a011c0eb0691 0x3bc07940578492 0xde4166825f051a 0xbec04682fd06fa)) (q (w 0xa60518028811b 0x140a05ac0db06c5 0x46404640bb81b6 0x5f403181a700d2) (w 0xa405d872900d3 0x236014851b09d2 0x23405dc42b0ab1 0xec029408d8052))) (q (q (w 0x19041eb840a80a7 0xdcc2b18053083a 0x17043a940c58052 0x14c04680c5061a) (w 0xa601480bb0052 0xdcc06d86070301 0x11bc189807a811b 0x36c274808d00d2)) (q (w 0x192c33e406986e6 0x17fc01b82c880f7 0x186a046c39b0caa 0xee438686f302b2) (w 0x1740338335011a 0xdfc0be802700f6 0xe6c09082f3070e 0xdcc01480db00d2)))) (q (q (q (w 0x1a63bb852e80bb 0x174296851f014e 0x1a2202ec3730052 0xfdc2be85af00ee) (w 0x17401484e9004e 0xddc01f841880f7 0x1ec1cd82550242 0xfe02e83730052)) (q (w 0x158c35a81630ac9 0xcea02ec029007e 0x1ca427486b50892 0x155c04a805d061a) (w 0xfc28d8029007e 0x27201fc03f00a6 0x14a42d6812102fa 0x15d2029c57d06fe))) (q (q (w 0xb8c026405d8856 0x9841c980f70516 0xbfc1f2833f0d5a 0x5f402e82cf0e6a) (w 0x1224033867c809b 0x163c1f2812f0596 0x13a409083870166 0x2d4029817d009a)) (q (w 0xfc3748029007e 0xa402b80268053 0x2ea014c42b007e 0x1562014c029007e) (w 0x10a4014403f809e 0x1adc01a837e8053 0x1dc1444035804e 0x13a4031857d0b16))))) (q (q (q (q (w 0x13606d803d0006 0x42c080875b02fd 0x5bc01b86d902b6 0x2e42ba8065050a) (w 0xf3c32683ba809f 0x13a401b84470db2 0xfcc01640538006 0x13404a805305de)) (q (w 0x36c01e800309d2 0x1212016c04d009e 0xb40cc831903c6 0x29c0348520805b) (w 0x662029c52d0a3e 0xb41c382c7009e 0x13a4029817d009a 0x36c014803d0006))) (q (q (w 0x10ac2148035004e 0xd60828064805b 0x9c01680290ab2 0x242c5402d8856) (w 0xfdc01a858a8013 0xd60168029004e 0x194013816f0dd9 0xa401a803b0ab2)) (q (w 0x168c014c42b005a 0xd618282ac805b 0x169c00e83710ab9 0x76014855d0852) (w 0x27c1bd82b50809 0x15ec2ae85a906a6 0xb40148589003a 0x18ea00ec02909e6)))) (q (q (q (w 0x15740b780370c7a 0x74016802900ca 0xa42c4802909e6 0xabc34c85a8805b) (w 0x169c189800500a2 0x5bc01b815b0852 0x1942ae84f30af6 0xc27480290172)) (q (w 0xa42c4802d003a 0x16fc11081928007 0xa40018526803b 0x67426640038856) (w 0x1302014c0030852 0x9a001c0290006 0x41c013402987ee 0xde0998026805b))) (q (q (w 0x9a01cc039004d 0x424013403b822a 0x13e0ab8026809b 0x9a028c113004d) (w 0x554013405382d6 0x1760b6802680af 0x9a032c169004d 0x111c01340678c92)) (q (w 0x1de180802680d3 0x9a03dc4f9004d 0x139c013408d89f6 0x27e20a8026813b) (w 0x9a053c229004d 0x1c0c01340b38e36 0x2ee26b8026816b 0x9a062c32b004d))))))) (q (q (q (q (q (q (w 0x16ec01340c783e2 0x32e22180268193 0x9a068c0e5004d 0xa5c01340d38e2e) (w 0x376378802681b3 0x9a072c267004d 0xd54013406180c2 0x3a6197802681cf)) (q (w 0x9a075c371004d 0x10c01340df81be 0x6e00d80268087 0x9a076c70d004d) (w 0xd4013407580ea 0x9e03c8026806b 0x1e600180110999 0x10b2077c0030a75))) (q (q (w 0xd4c03e40f38006 0x14ec10181a3011e 0x15742b685a90006 0x23e293838f0b12) (w 0x7a07cc27308a9 0x109c04780fb8006 0x584010408f80f2 0x6f4010c45504e6)) (q (w 0x155421f40fd8446 0x13a404c82df048e 0x9942df863b003a 0x2142ae803901d6) (w 0xfec020401d811e 0xd5c09e842f08a2 0x4b405280ad08aa 0x1ae40df81bd01ea)))) (q (q (q (w 0x742bd80950e3e 0x14ec04285a90406 0x1e420380030a4e 0x1e421380fb011e) (w 0x14dc0398534803b 0x70438f4041897a 0x1e60ce801c80e7 0xc00e80070981)) (q (w 0x47c080400780f2 0x1e6043819b0c56 0x1c00e832900e1 0xc29b86450912) (w 0x72038c52102fa 0x156c01240858146 0x80c0668223044a 0x159428d85310982))) (q (q (w 0x9600180850ab2 0x17c24183290b81 0xd4c18b405f8982 0x21e290852f0a3e) (w 0x185a020c0410a85 0x1aac26a85830ebe 0x21c0be80030082 0x94340812d09d2)) (q (w 0x2661638582811f 0x131426d856701f9 0x80c0d184e90aee 0x1ae274806b014b) (w 0x1ac26386730ae9 0x5f427480410132 0x74001808f070e 0x942748277010e))))) (q (q (q (q (w 0x2540d7833880d7 0x1ac39682cf0c2e 0x940018277010e 0xac41bd406b89d2) (w 0x23e19d80930466 0x1c168806b00a9 0x44403e4055803a 0x15642b285310d6a)) (q (w 0x94035c51b0006 0xc02a81d500aa 0x1f61b7852080ab 0x1c2049c0030741) (w 0x741cd85ff028a 0x160c052857480e3 0x167c0578472814b 0x104052867309ba))) (q (q (w 0xc049807109d2 0x5f413e8007080e 0x9402a806900fa 0x15400180690806) (w 0x2b6001853080ab 0x1ac05680d70ab1 0x156012805500d7 0x1a413e80710125)) (q (w 0x1c6003801d05a2 0x145c038804109d1 0x23a020c0850006 0xde40438311061e) (w 0xb4425d84e9059e 0x147c03e835300d2 0x7429185210a5e 0x8c2034c085000e)))) (q (q (q (w 0x1cd4218833b0622 0x135416780f7012a 0x5f42cf85830132 0x5f433980a480fb) (w 0x21c07183a0810f 0x104274805500fa 0xc042807100d2 0x164404384c680fb)) (q (w 0x1a4020808500fa 0x17c298404180e2 0x7400380410a36 0x2242c8405f8006) (w 0x136401040698b0a 0x88c0de80630ab6 0x17c27484c10406 0x146c29880690aca))) (q (q (w 0x1cba010c0030082 0xdc20180ab0032 0x8601080550006 0x109c010802500d5) (w 0x740148007800e 0xa4c00b80228043 0x32c0c9401784fe 0x2442b28203002e)) (q (w 0x8428d853106ee 0xc0d1801d000e 0x155c1c48564802f 0xc2988017007e) (w 0x1c0e380210a36 0x5e2d18007803a 0x1c2af837f016d 0x109c008401d802e)))))) (q (q (q (q (q (w 0xc00484cf0043 0x9600385288047 0x1c014c19d0abd 0x1c29e4037802e) (w 0xb5417b403f8006 0x9c1c58367065a 0x10600385ae804f 0xdd202ac073091d)) (q (w 0xe2c16a81f90eda 0x6600c827b004e 0xc00c829508a9 0xfc00b80410abe) (w 0x1c00e8025006e 0x1c3a480f88033 0x6402a40278406 0x9401f8041004e))) (q (q (w 0x5c00e81c7000e 0x2200bc0070b16 0x92004c017000e 0x109c003803f0102) (w 0x1e00380230012 0x11c07940098a1a 0x28c28740178012 0x6404185068033)) (q (w 0xc27f84fd0a12 0x3cc0238017000e 0x5c078803c802f 0x2a40044017800e) (w 0xc0104009802e 0xecc00384b9002e 0x109c0ce40098012 0x140a004c009002e)))) (q (q (q (w 0x3ba00bc009000e 0x146a00cc01700de 0x1594004855d00da 0x157c00480170032) (w 0x242ae40178012 0x4400484c08033 0xef40a840098006 0x5c01e80030032)) (q (w 0x242138009000e 0xc1c780d28007 0x14c026804e800f 0x4dc015845b0d36) (w 0x14c2004c00301a6 0x2c33380130c76 0xc09b80070012 0xa0401c80348013))) (q (q (w 0x10b2005c003026e 0x14c2004c009043a 0xd6423240118016 0x16c05d803303f6) (w 0x33c11240178006 0x5c046809702be 0x242148011026e 0x16a005c0030016)) (q (w 0xc420180970066 0x2400384290016 0x30406840098006 0xa005c00301aa) (w 0x60c0014011889e 0x661048002802f 0xa00ec20f0005 0x25c0014021826e))))) (q (q (q (q (w 0x9610680028047 0xa013c1f30005 0x614001403583ee 0xbe0178002806f) (w 0xa01ec2110005 0x104c001403f813a 0x11e02480028083 0xa024c1f50005)) (q (w 0xc84001404d8d9e 0x1561f6800280a7 0xa02dc3f10005 0x108c001405f814e) (w 0x1a60c4800280c7 0xa035c0c50005 0xac001405980b2 0x1b606380028057))) (q (q (w 0xa037c1ad0005 0x1164001407188ae 0x1f6068800280e7 0xa040c3cb0005) (w 0x34c001408388b6 0x21e06c8002810b 0xa044c1530005 0x394001408f81c2)) (q (w 0x18603080028123 0xa049c4530005 0x6cc001409581be 0xe0218002812f) (w 0x11c021c0670201 0x2600485a2808f 0xb60ec802d00dd 0x11a033c0210b45)))) (q (q (q (w 0x16204cc0930072 0x166286853b0386 0x10a003c0070b45 0x10e04180750072) (w 0x1c021805901d1 0xe420d400780ce 0x1c2d14043816a 0xe4043801e800f)) (q (w 0x7c0048042803f 0x7e2ae8067000e 0x84047804d00fd 0xad420282a88087) (w 0xdec157867f04ee 0x22c2d4857b06a6 0x168c00480210132 0x33429d404d8aba))) (q (q (w 0x166026801f0852 0x16404a84290979 0x7e2c4801f009a 0x241c7803f0112) (w 0x18c04b809a809b 0x7c0048021009a 0x74403740098b46 0xb401780570202)) (q (w 0xb60498046803f 0x1572023c24d0435 0x140204007800e 0x1e406140018002) (w 0x4c15585f10702 0x10ac01c80b50002 0x1c05c8009011e 0x17406140058042)))))))) (q (q (q (q (q (w 0xf402f869b00fe 0x1e05c801d0142 0x109c2d180050ab9 0x2a400440058012) (w 0x1940294005800a 0x142d1400980ba 0x157c009c19d000b 0x1201ec06b003b)) (q (w 0x157c010837f016e 0x84014404d8042 0x460088029800a 0xd40a3803b009d) (w 0x472029c0050052 0x404016807b001a 0x4401e801700a6 0xa008c029000a))) (q (q (w 0x2c2c540178026 0x8c01881f90856 0x324002400b8042 0x11c00c8076805b) (w 0x10741f04031828e 0xe1c018802702f6 0x8c0468091010a 0x4c0148011000a)) (q (w 0xac00c869a8063 0x140c39385308033 0xf8a012c1fb004a 0x9c0bd8557083a) (w 0x39c00784e9004a 0xc401d809b0cce 0xa400880050026 0x4021400f803a)))) (q (q (q (w 0x6e40ca842b0992 0x17c00c822f004e 0x3b401580850d36 0x1a200cc0b9000a) (w 0x23c000824d000e 0x8c01f808d0122 0x14c2000c019000a 0x2f403e81f9017e)) (q (w 0xa400880190002 0x5c00e8013001e 0x51c02f85f28003 0x104010804f006a) (w 0x402880b306fe 0x100c1134007800a 0x1b40db80a90376 0x1840af8009000e))) (q (q (w 0x36c1bf8021009e 0x40598051021e 0x1c400d4007800a 0x2602880550092) (w 0x8f416c800b044d 0x2041d38191076a 0x1c4039801b04e2 0x1840dd809f0012)) (q (w 0x2cc003803700aa 0x140008051021e 0x9340a380688003 0x34025842902f2) (w 0xec333804f0066 0x1e0028001009a 0x40402582590005 0x140038001005e))))) (q (q (w 0x260038003005a 0x2c400a80450499 0x96401c80dd0c4a 0x1421480030076) (w 0x1c000800900b6 0x89c21381508007 0x76c0dd810f01b6 0x6c00f804f02be)) (q (w 0x144000806f03a2 0x50006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h56 h59 h67 h79 h95 h120 h126 h128 h143
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u53 := (R u63 (R u56 (R u55 Z2808 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2811 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2814 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2815 55) 56) 63)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2456401 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1503,Z2994,(R u67 (R u65 Z115 65) 67)⟩,⟨Z613,Z1892,Z3926,Z613⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2200,Z4036,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1265,(R u128 Z2478 128),Z4131,Z1265⟩⟩,⟨⟨Z184,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z3199 u61 61) u64 64) u190 190),Z184⟩,⟨Z703,Z1955,(R Z3949 u39 39),Z703⟩,⟨(R u82 Z1000 82),Z2254,Z4056,(R u82 Z1000 82)⟩,⟨(R u82 Z1334 82),(R u98 (R u82 Z2587 82) 98),(R Z4152 u126 126),(R u82 Z1334 82)⟩⟩,⟨⟨Z392,(R u98 Z1739 98),Z3641,Z392⟩,⟨Z781,Z2052,(R (R Z3969 u39 39) u79 79),Z781⟩,⟨(R u82 Z1107 82),Z2307,Z4077,(R u82 Z1107 82)⟩,⟨Z1400,(R (R Z2752 u119 119) u125 125),Z1400,Z1400⟩⟩,⟨⟨Z519,(R u34 Z1801 34),Z3902,Z519⟩,⟨Z814,(R u34 Z2125 34),(R Z4018 u23 23),Z814⟩,⟨(R u56 Z1197 56),Z2356,(R Z4111 u39 39),(R u56 Z1197 56)⟩,⟨Z1439,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1527,Z3087,(R u67 (R u65 Z125 65) 67)⟩,⟨Z617,(R u34 Z1906 34),Z3931,Z617⟩,⟨(R u67 Z949 67),(R (R Z2221 u111 111) u123 123),Z4041,(R u67 Z949 67)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2511 u51 51) u53 53),(R Z4135 u51 51),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z287,(R u128 Z1645 128),(R u128 (R u127 Z3297 127) 128),Z287⟩,⟨Z715,(R (R Z2008 u111 111) u119 119),Z3954,Z715⟩,⟨(R u82 Z1012 82),Z2259,(R Z4060 u53 53),(R u82 Z1012 82)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2646 u119 119) u123 123),(R (R Z4157 u51 51) u126 126),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z400,Z1777,Z3765,Z400⟩,⟨Z785,(R Z2063 u120 120),(R Z3973 u79 79),Z785⟩,⟨(R u82 Z1114 82),(R (R Z2326 u111 111) u125 125),Z4085,(R u82 Z1114 82)⟩,⟨Z1412,Z2789,Z1412,Z1412⟩⟩,⟨⟨Z548,(R u98 Z1828 98),Z3909,Z548⟩,⟨Z818,(R u98 Z2148 98),(R Z4023 u23 23),Z818⟩,⟨Z1211,Z2364,Z4115,Z1211⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2959 u123 123) u125 125),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1534,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u67 (R u65 Z129 65) 67)⟩,⟨Z628,(R u98 Z1936 98),Z3937,Z628⟩,⟨(R u67 Z960 67),Z2228,Z4047,(R u67 Z960 67)⟩,⟨(R u82 Z1316 82),(R (R Z2539 u81 81) u97 97),(R Z4140 u126 126),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u34 (R u1 Z1663 1) 34),Z3488,(R (R Z298 u66 66) u69 69)⟩,⟨Z719,(R u56 Z2025 56),Z3959,Z719⟩,⟨Z1051,Z2269,(R Z4067 u39 39),Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2694 u120 120),Z4165,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z404,(R u67 Z1781 67),Z3849,Z404⟩,⟨Z790,Z2091,(R Z3978 u79 79),Z790⟩,⟨Z1156,Z2331,Z4099,Z1156⟩,⟨Z1424,(R u56 (R u55 Z2860 55) 56),Z1424,Z1424⟩⟩,⟨⟨Z594,(R u98 Z1840 98),Z3916,Z594⟩,⟨(R Z828 u79 79),(R u98 Z2157 98),(R Z4027 u23 23),(R Z828 u79 79)⟩,⟨Z1222,(R Z2380 u126 126),Z4122,Z1222⟩,⟨Z1490,Z2965,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R Z1551 u126 126),(R u128 Z3115 128),(R u67 Z173 67)⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u98 Z1943 98),(R Z3943 u23 23),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z972 18),Z2242,Z4051,(R u18 Z972 18)⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z4148,(R u82 Z1325 82)⟩⟩,⟨⟨(R u67 Z345 67),(R u34 (R Z1729 u2 2) 34),Z3521,(R u67 Z345 67)⟩,⟨Z777,Z2041,(R Z3964 u79 79),Z777⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4072,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2745,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u67 Z1791 67),Z3896,(R (R Z509 u66 66) u73 73)⟩,⟨Z794,(R (R Z2112 u73 73) u97 97),(R Z3993 u39 39),Z794⟩,⟨(R (R Z1179 u95 95) u119 119),Z2339,(R Z4105 u39 39),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1429,(R u56 (R u55 Z2869 55) 56),Z1429,Z1429⟩⟩,⟨⟨Z606,(R (R Z1875 u39 39) u53 53),(R Z3922 u23 23),Z606⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z4032 u23 23),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1234 u120 120),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4126,(R Z1234 u120 120)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2978,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1504,Z2995,(R u67 (R u65 Z116 65) 67)⟩,⟨Z614,(R (R Z1900 u69 69) u97 97),(R Z3928 u39 39),Z614⟩,⟨Z917,Z2211,(R Z4038 u39 39),Z917⟩,⟨Z1268,(R u128 Z2481 128),(R Z4132 u126 126),Z1268⟩⟩,⟨⟨Z185,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z3200 u61 61) u64 64) u190 190),Z185⟩,⟨Z705,Z1985,Z3950,Z705⟩,⟨(R u82 Z1007 82),Z2256,Z4057,(R u82 Z1007 82)⟩,⟨Z1341,(R (R Z2641 u119 119) u123 123),(R (R Z4153 u51 51) u53 53),Z1341⟩⟩,⟨⟨Z395,(R u98 Z1740 98),Z3661,Z395⟩,⟨Z782,Z2055,(R Z3970 u79 79),Z782⟩,⟨(R u82 Z1108 82),Z2320,(R Z4078 u126 126),(R u82 Z1108 82)⟩,⟨Z1401,Z2753,Z1401,Z1401⟩⟩,⟨⟨Z531,(R u34 Z1811 34),Z3903,Z531⟩,⟨Z815,(R u34 Z2128 34),(R Z4019 u23 23),Z815⟩,⟨(R u56 Z1200 56),Z2357,(R Z4112 u39 39),(R u56 Z1200 56)⟩,⟨Z1440,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1528,(R (R (R Z3092 u59 59) u64 64) u188 188),(R u67 (R u65 Z126 65) 67)⟩,⟨Z618,(R u34 Z1910 34),Z3933,Z618⟩,⟨Z950,(R (R Z2222 u111 111) u123 123),Z4043,Z950⟩,⟨(R (R Z1286 u73 73) u81 81),Z2525,(R Z4136 u53 53),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z288,(R u128 Z1648 128),(R u128 (R u127 Z3300 127) 128),Z288⟩,⟨Z716,(R (R Z2009 u111 111) u119 119),(R Z3955 u51 51),Z716⟩,⟨Z1021,Z2262,Z4062,Z1021⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2647,(R Z4159 u53 53),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z401,Z1778,Z3769,Z401⟩,⟨Z786,Z2064,(R Z3974 u79 79),Z786⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),(R Z4091 u51 51),(R u82 Z1115 82)⟩,⟨Z1413,(R (R Z2800 u120 120) u126 126),Z1413,Z1413⟩⟩,⟨⟨(R u67 Z558 67),(R u98 Z1836 98),(R Z3912 u51 51),(R u67 Z558 67)⟩,⟨Z819,(R u98 Z2151 98),(R Z4024 u23 23),Z819⟩,⟨Z1213,Z2368,(R Z4118 u51 51),Z1213⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2960 u123 123) u125 125),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1538,(R u128 Z3110 128),(R u67 (R u65 Z130 65) 67)⟩,⟨Z633,(R u98 Z1937 98),Z3938,Z633⟩,⟨Z961,Z2229,Z4048,Z961⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),(R Z4142 u51 51),(R u82 Z1319 82)⟩⟩,⟨⟨(R u67 Z332 67),(R u34 (R u1 Z1666 1) 34),Z3491,(R u67 Z332 67)⟩,⟨Z720,(R u56 Z2028 56),(R Z3960 u126 126),Z720⟩,⟨Z1053,Z2270,Z4068,Z1053⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2696 u120 120),(R Z4166 u126 126),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z405,(R u67 Z1782 67),Z3854,Z405⟩,⟨Z791,Z2093,(R Z3979 u79 79),Z791⟩,⟨Z1158,Z2332,(R Z4101 u126 126),Z1158⟩,⟨Z1425,(R u56 (R u55 Z2862 55) 56),Z1425,Z1425⟩⟩,⟨⟨Z600,(R u98 Z1841 98),(R Z3917 u126 126),Z600⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2160 98),(R (R Z4028 u23 23) u51 51),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1225,Z2435,(R Z4123 u126 126),Z1225⟩,⟨(R (R Z1495 u95 95) u125 125),Z2966,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R Z1552 u126 126),Z3117,(R u67 Z174 67)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u98 Z1944 98),Z3944,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u18 Z981 18),Z2250,(R Z4053 u39 39),(R u18 Z981 18)⟩,⟨(R u82 Z1328 82),(R u98 (R u82 Z2577 82) 98),Z4149,(R u82 Z1328 82)⟩⟩,⟨⟨Z385,(R u98 Z1735 98),Z3632,Z385⟩,⟨Z778,Z2042,(R Z3965 u79 79),Z778⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z4073 u51 51),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1394,(R (R Z2747 u119 119) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u67 Z1792 67),(R Z3897 u79 79),(R (R Z510 u66 66) u73 73)⟩,⟨Z795,(R (R Z2114 u73 73) u97 97),Z3997,Z795⟩,⟨(R (R Z1180 u95 95) u119 119),Z2341,(R Z4106 u39 39),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1430,(R u56 Z2871 56),Z1430,Z1430⟩⟩,⟨⟨Z607,Z1880,Z3923,Z607⟩,⟨(R u82 Z906 82),(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z4033 u23 23) u126 126),(R u82 Z906 82)⟩,⟨Z1235,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4127 u51 51),Z1235⟩,⟨Z1500,Z2989,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1510,(R Z3017 u126 126),(R u67 (R u65 Z117 65) 67)⟩,⟨Z615,(R (R Z1903 u69 69) u97 97),Z3929,Z615⟩,⟨(R (R (R Z940 u3 3) u23 23) u51 51),(R (R Z2217 u111 111) u123 123),Z4039,(R (R (R Z940 u3 3) u23 23) u51 51)⟩,⟨Z1274,(R Z2483 u111 111),Z4133,Z1274⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u1 Z211 1)⟩,⟨Z711,(R (R Z2005 u111 111) u119 119),Z3951,Z711⟩,⟨(R u82 Z1009 82),Z2257,Z4058,(R u82 Z1009 82)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),(R Z4155 u51 51),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z398,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3665,Z398⟩,⟨Z783,(R Z2061 u120 120),(R Z3971 u79 79),Z783⟩,⟨(R u82 Z1109 82),(R (R Z2323 u111 111) u125 125),(R Z4079 u39 39),(R u82 Z1109 82)⟩,⟨Z1403,(R u56 Z2767 56),Z1403,Z1403⟩⟩,⟨⟨(R u67 Z546 67),(R u98 Z1826 98),(R Z3906 u39 39),(R u67 Z546 67)⟩,⟨Z816,(R u34 Z2131 34),(R Z4020 u23 23),Z816⟩,⟨(R u56 Z1202 56),Z2359,(R (R Z4113 u39 39) u126 126),(R u56 Z1202 56)⟩,⟨Z1442,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1442,Z1442⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1529,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u67 (R u65 Z127 65) 67)⟩,⟨Z621,(R u34 Z1916 34),(R Z3934 u51 51),Z621⟩,⟨(R u67 Z951 67),Z2223,(R Z4044 u51 51),(R u67 Z951 67)⟩,⟨(R u18 Z1297 18),(R (R Z2537 u81 81) u97 97),Z4138,(R u18 Z1297 18)⟩⟩,⟨⟨Z293,(R u128 Z1650 128),(R u128 (R (R Z3316 u120 120) u126 126) 128),Z293⟩,⟨Z717,(R (R Z2010 u111 111) u119 119),(R Z3956 u53 53),Z717⟩,⟨Z1023,Z2265,Z4063,Z1023⟩,⟨Z1370,Z2681,(R Z4160 u53 53),Z1370⟩⟩,⟨⟨Z402,(R u67 Z1779 67),Z3773,Z402⟩,⟨Z787,Z2067,(R (R Z3975 u51 51) u79 79),Z787⟩,⟨(R u82 Z1119 82),Z2329,(R Z4093 u53 53),(R u82 Z1119 82)⟩,⟨Z1421,(R (R Z2801 u120 120) u126 126),Z1421,Z1421⟩⟩,⟨⟨Z565,(R u98 Z1837 98),(R Z3913 u53 53),Z565⟩,⟨Z820,(R u98 Z2152 98),(R Z4025 u23 23),Z820⟩,⟨Z1214,Z2370,(R Z4119 u53 53),Z1214⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2961 u123 123) u125 125),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1540,Z3111,(R u67 Z139 67)⟩,⟨Z634,(R u98 Z1938 98),(R Z3939 u126 126),Z634⟩,⟨(R u67 Z962 67),Z2230,(R Z4049 u126 126),(R u67 Z962 67)⟩,⟨(R u82 Z1322 82),(R u34 (R u18 Z2557 18) 34),(R Z4144 u53 53),(R u82 Z1322 82)⟩⟩,⟨⟨(R u67 Z333 67),(R u34 (R u1 Z1668 1) 34),Z3496,(R u67 Z333 67)⟩,⟨Z721,(R u56 Z2031 56),(R Z3961 u79 79),Z721⟩,⟨Z1058,Z2275,Z4069,Z1058⟩,⟨(R Z1391 u123 123),(R Z2699 u120 120),(R Z4167 u126 126),(R Z1391 u123 123)⟩⟩,⟨⟨Z497,Z1789,Z3866,Z497⟩,⟨Z792,Z2096,(R (R Z3980 u79 79) u126 126),Z792⟩,⟨Z1167,Z2333,(R Z4103 u39 39),Z1167⟩,⟨Z1426,(R u56 (R u55 Z2863 55) 56),Z1426,Z1426⟩⟩,⟨⟨Z601,Z1850,Z3918,Z601⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2161 98),(R (R Z4029 u23 23) u53 53),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1230 u120 120),Z2446,Z4124,(R Z1230 u120 120)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2971,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1606,(R Z3121 u123 123),(R u67 Z175 67)⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u98 Z1948 98),Z3945,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z997 82),Z2252,Z4054,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),Z4150,(R u82 Z1329 82)⟩⟩,⟨⟨Z386,(R u98 Z1736 98),Z3635,Z386⟩,⟨Z779,Z2044,(R Z3966 u79 79),Z779⟩,⟨(R u18 Z1077 18),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z4074 u53 53),(R u18 Z1077 18)⟩,⟨Z1395,(R (R Z2748 u119 119) u125 125),Z1395,Z1395⟩⟩,⟨⟨Z512,Z1799,(R Z3900 u23 23),Z512⟩,⟨Z796,(R (R Z2115 u73 73) u97 97),(R Z4015 u126 126),Z796⟩,⟨(R (R Z1181 u95 95) u119 119),Z2343,(R (R Z4108 u39 39) u51 51),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1432,Z2912,Z1432,Z1432⟩⟩,⟨⟨Z611,Z1881,Z3924,Z611⟩,⟨(R u82 Z907 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z4034,(R u82 Z907 82)⟩,⟨Z1248,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4128 u53 53),Z1248⟩,⟨Z1501,Z2990,Z1501,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1516,Z3071,(R u67 (R u65 Z118 65) 67)⟩,⟨Z616,(R (R Z1904 u69 69) u97 97),Z3930,Z616⟩,⟨Z948,(R (R Z2219 u111 111) u123 123),Z4040,Z948⟩,⟨(R (R Z1282 u73 73) u81 81),Z2488,Z4134,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1631 u31 31) u64 64) u160 160),(R u128 (R u127 Z3296 127) 128),(R u1 Z212 1)⟩,⟨Z714,(R Z2006 u111 111),Z3952,Z714⟩,⟨(R u82 Z1011 82),Z2258,(R Z4059 u51 51),(R u82 Z1011 82)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2645 u119 119) u123 123),(R Z4156 u51 51),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z399,Z1746,Z3756,Z399⟩,⟨Z784,(R Z2062 u120 120),(R Z3972 u79 79),Z784⟩,⟨(R u82 Z1113 82),(R (R Z2325 u111 111) u125 125),Z4081,(R u82 Z1113 82)⟩,⟨Z1404,(R u56 Z2768 56),Z1404,Z1404⟩⟩,⟨⟨(R u67 Z547 67),(R u98 Z1827 98),Z3908,(R u67 Z547 67)⟩,⟨Z817,(R u98 Z2145 98),(R (R Z4022 u23 23) u39 39),Z817⟩,⟨Z1210,Z2362,Z4114,Z1210⟩,⟨Z1447,Z2958,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1532,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u67 (R u65 Z128 65) 67)⟩,⟨Z622,(R u98 Z1932 98),(R Z3935 u53 53),Z622⟩,⟨Z952,Z2224,(R Z4045 u53 53),Z952⟩,⟨(R u18 Z1306 18),(R (R Z2538 u81 81) u97 97),Z4139,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1653 u95 95),Z3328,(R (R Z296 u66 66) u69 69)⟩,⟨Z718,Z2011,Z3958,Z718⟩,⟨(R (R Z1046 u23 23) u53 53),Z2267,(R Z4064 u126 126),(R (R Z1046 u23 23) u53 53)⟩,⟨Z1381,Z2682,(R (R Z4161 u53 53) u126 126),Z1381⟩⟩,⟨⟨Z403,Z1780,Z3848,Z403⟩,⟨Z789,Z2076,(R (R Z3976 u53 53) u79 79),Z789⟩,⟨(R u82 Z1121 82),Z2330,Z4097,(R u82 Z1121 82)⟩,⟨Z1423,(R (R Z2805 u120 120) u126 126),Z1423,Z1423⟩⟩,⟨⟨Z593,(R u98 Z1839 98),Z3915,Z593⟩,⟨Z821,(R u98 Z2154 98),(R Z4026 u23 23),Z821⟩,⟨Z1216,(R Z2376 u126 126),Z4121,Z1216⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2964 u123 123) u125 125),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z1548 u126 126),(R u128 Z3114 128),(R u67 Z172 67)⟩,⟨Z654,(R u98 Z1942 98),(R Z3940 u79 79),Z654⟩,⟨(R u67 Z963 67),Z2233,Z4050,(R u67 Z963 67)⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z4147,(R u82 Z1323 82)⟩⟩,⟨⟨Z336,(R u34 (R u1 Z1669 1) 34),Z3505,Z336⟩,⟨Z723,Z2039,(R (R Z3963 u23 23) u79 79),Z723⟩,⟨Z1064,Z2276,Z4070,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),Z2736,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z498,(R u67 Z1790 67),Z3895,Z498⟩,⟨Z793,Z2102,(R Z3981 u23 23),Z793⟩,⟨(R (R Z1177 u95 95) u119 119),Z2335,(R Z4104 u39 39),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1428,(R u56 (R u55 Z2865 55) 56),Z1428,Z1428⟩⟩,⟨⟨Z605,Z1852,(R Z3919 u79 79),Z605⟩,⟨(R u18 (R u1 Z840 1) 18),Z2166,(R Z4031 u23 23),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1231 u120 120),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4125,(R Z1231 u120 120)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2977,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1617,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u67 Z176 67)⟩,⟨Z702,(R u98 Z1950 98),Z3946,Z702⟩,⟨(R u82 Z998 82),Z2253,Z4055,(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),(R u98 (R u82 Z2586 82) 98),(R Z4151 u126 126),(R u82 Z1331 82)⟩⟩,⟨⟨Z391,(R u98 Z1737 98),Z3639,Z391⟩,⟨Z780,Z2046,(R Z3967 u79 79),Z780⟩,⟨(R u82 Z1103 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4076,(R u82 Z1103 82)⟩,⟨Z1399,(R (R Z2750 u119 119) u125 125),Z1399,Z1399⟩⟩,⟨⟨Z518,(R u34 Z1800 34),Z3901,Z518⟩,⟨Z797,(R (R Z2116 u73 73) u97 97),(R Z4017 u23 23),Z797⟩,⟨Z1182,Z2345,(R (R Z4109 u39 39) u53 53),Z1182⟩,⟨Z1437,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1437,Z1437⟩⟩,⟨⟨Z612,Z1886,Z3925,Z612⟩,⟨(R u82 Z910 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4035,(R u82 Z910 82)⟩,⟨Z1262,(R u128 Z2475 128),Z4130,Z1262⟩,⟨Z1502,Z2991,Z1502,Z1502⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
