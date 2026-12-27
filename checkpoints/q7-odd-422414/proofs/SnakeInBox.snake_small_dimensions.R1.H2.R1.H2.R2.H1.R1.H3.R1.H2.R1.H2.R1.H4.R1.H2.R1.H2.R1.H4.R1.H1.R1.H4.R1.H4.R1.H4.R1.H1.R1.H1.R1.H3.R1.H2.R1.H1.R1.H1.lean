import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35738222026805) (lf 3514795) (lf 141838208024582)) (node (lf 7748434236364146507923) (lf 123709085556881) (lf 3473789) (lf 7748434236364146507923)) (node (lf 434217) (lf 123709890978005) (lf 434217) (lf 434217)) (node (lf 62126769446957) (lf 1941613) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 9740205152083657170950) (lf 106115221553312) (lf 3522863) (lf 9740205152083657170950)) (node (lf 7969822190145161576596) (lf 14698569875) (lf 138548666662936) (lf 7969822190145161576596)) (node (lf 3825541129) (lf 9298167940976811344076) (lf 3825541129) (lf 3825541129)) (node (lf 8855234388183685070992) (lf 1958063) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 13624500363) (lf 14564335817) (lf 3342663) (lf 13624500363)) (node (lf 85837127663781805736280084) (lf 122060287918278) (lf 2064508) (lf 85837127663781805736280084)) (node (lf 129205167038635) (lf 1013431976714764448) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443187381) (lf 16376283314) (lf 16443187381) (lf 16443187381))) (node (node (lf 95667176464518) (lf 15906480331) (lf 3162467) (lf 95667176464518)) (node (lf 35736342700049) (lf 1558296054712647754) (lf 138553498501216) (lf 35736342700049)) (node (lf 1360113478899417126) (lf 1908841) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 12416622745) (lf 1711436585663037532) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 9799024774) (lf 68723570860085) (lf 3293453) (lf 9799024774)) (node (lf 117108525703317) (lf 132505178546321) (lf 83572547584016) (lf 117108525703317)) (node (lf 12081004712) (lf 139103053766869) (lf 12081004712) (lf 12081004712)) (node (lf 132503030849709) (lf 132507057873069) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 92919001391241) (lf 14228750536) (lf 3391803) (lf 92919001391241)) (node (lf 50031738707987) (lf 14832836821) (lf 119857237147676) (lf 50031738707987)) (node (lf 12416589993) (lf 9298154428528259072156) (lf 12416589993) (lf 12416589993)) (node (lf 12148170899) (lf 1657386792259289136) (lf 12148170899) (lf 12148170899))) (node (node (lf 95117487743115) (lf 15638012041) (lf 3539279) (lf 95117487743115)) (node (lf 8117288054694580748428) (lf 122059885166742) (lf 138550948364346) (lf 8117288054694580748428)) (node (lf 1053944579064430763) (lf 1859683) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12013854871) (lf 16980549845) (lf 12013854871) (lf 12013854871))) (node (node (lf 6493974569610265067656) (lf 14027432077) (lf 3457387) (lf 6493974569610265067656)) (node (lf 88521223381137) (lf 121510733439179) (lf 88521223381137) (lf 88521223381137)) (node (lf 1071953480082866342) (lf 131957033337000) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 106115288703129) (lf 139104664527069) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 10134560903) (lf 1441187618913452080) (lf 3178789) (lf 10134560903)) (node (lf 10268893319) (lf 1080978823225868432) (lf 131951059927056) (lf 10268893319)) (node (lf 11745435815) (lf 139103053766813) (lf 11745435815) (lf 11745435815)) (node (lf 132503030849681) (lf 139104127393965) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1812062219) (lf 13490512007) (lf 3350935) (lf 1812062219)) (node (lf 102814874558603) (lf 9003002018649834406036) (lf 138548935098396) (lf 102814874558603)) (node (lf 15637881001) (lf 1843297) (lf 15637881001) (lf 15637881001)) (node (lf 1532083) (lf 1085498367919587504) (lf 1532083) (lf 1532083))) (node (node (lf 918828892453732493) (lf 120410282221707) (lf 3539291) (lf 918828892453732493)) (node (lf 990879889489035404) (lf 14564368537) (lf 131954281152576) (lf 990879889489035404)) (node (lf 3020251149) (lf 16040878279) (lf 3020251149) (lf 3020251149)) (node (lf 12349390998) (lf 958569) (lf 12349390998) (lf 12349390998))) (node (node (lf 3422773267) (lf 183623811153934) (lf 3457393) (lf 3422773267)) (node (lf 123705863938193) (lf 999920078253867162) (lf 123705863938193) (lf 123705863938193)) (node (lf 1450033) (lf 1630361895557480490) (lf 1450033) (lf 1450033)) (node (lf 1414163272303001642) (lf 16980476124) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 13355835527) (lf 12953518256) (lf 3309863) (lf 13355835527)) (node (lf 1253401) (lf 14698586323) (lf 102264782405656) (lf 1253401)) (node (lf 1433767) (lf 123709890863261) (lf 1433767) (lf 1433767)) (node (lf 106114751733905) (lf 16175194347) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 11476787339) (lf 14027399367) (lf 3506497) (lf 11476787339)) (node (lf 981886983818403986) (lf 14967005383) (lf 1785946) (lf 981886983818403986)) (node (lf 102816082665643) (lf 1585320401054597152) (lf 102816082665643) (lf 102816082665643)) (node (lf 4094107701) (lf 16443531443) (lf 4094107701) (lf 4094107701))) (node (node (lf 3154239495) (lf 128656552321162) (lf 3473761) (lf 3154239495)) (node (lf 53328528777241) (lf 123709622493337) (lf 131956025983066) (lf 53328528777241)) (node (lf 15906250925) (lf 130857454813382) (lf 15906250925) (lf 15906250925)) (node (lf 4362543157) (lf 860217) (lf 4362543157) (lf 4362543157))) (node (node (lf 14161207443) (lf 6510223377) (lf 3219847) (lf 14161207443)) (node (lf 123708011454609) (lf 68725987057755) (lf 123708011454609) (lf 123708011454609)) (node (lf 62125695688745) (lf 1071986469458690250) (lf 62125695688745) (lf 62125695688745)) (node (lf 12550815914) (lf 3293443) (lf 12550815914) (lf 12550815914))))) (node (node (node (node (lf 1138823) (lf 35738222026797) (lf 3547567) (lf 1138823)) (node (lf 1220629) (lf 132505178579089) (lf 3506557) (lf 1220629)) (node (lf 160532187676712) (lf 123709890977997) (lf 160532187676712) (lf 160532187676712)) (node (lf 62126769446953) (lf 68727060930667) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 84122371432583) (lf 1679561) (lf 3162419) (lf 84122371432583)) (node (lf 7969822190145161576584) (lf 14832804051) (lf 1277980) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 8265136760400524181660) (lf 11879653543) (lf 11879653543)) (node (lf 1466419) (lf 1657386792527921232) (lf 1466419) (lf 1466419))) (node (node (lf 7453250302387237781643) (lf 15638077641) (lf 3359055) (lf 7453250302387237781643)) (node (lf 121506840682651) (lf 122060287918230) (lf 105565599039546) (lf 121506840682651)) (node (lf 129204227498123) (lf 1013431976714698912) (lf 129204227498123) (lf 129204227498123)) (node (lf 1098979476296319124) (lf 15168323762) (lf 1098979476296319124) (lf 1098979476296319124))) (node (node (lf 82209907429036952849072140) (lf 13758980237) (lf 3342691) (lf 82209907429036952849072140)) (node (lf 53328528744465) (lf 1558296054712647706) (lf 131957099724906) (lf 53328528744465)) (node (lf 1360113478899417102) (lf 7584161833) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12953526441) (lf 1711436585663037500) (lf 12953526441) (lf 12953526441)))) (node (node (node (lf 4764803079) (lf 68723570860061) (lf 3490065) (lf 4764803079)) (node (lf 954862087250813074) (lf 132506252353681) (lf 85771570872336) (lf 954862087250813074)) (node (lf 1368103) (lf 121510733455517) (lf 1368103) (lf 1368103)) (node (lf 106114751783081) (lf 139104127639757) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 110511187435657) (lf 1630279) (lf 3473723) (lf 110511187435657)) (node (lf 50031738707979) (lf 16443449557) (lf 123155772080156) (lf 50031738707979)) (node (lf 11879653513) (lf 15101321435) (lf 11879653513) (lf 11879653513)) (node (lf 1482931) (lf 132507057856721) (lf 1482931) (lf 1482931))) (node (node (lf 95118293049483) (lf 8560262142083443769480) (lf 3359067) (lf 95118293049483)) (node (lf 990879889489084564) (lf 1777753) (lf 119859653066816) (lf 990879889489084564)) (node (lf 1053937981860438154) (lf 2900067) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12349489318) (lf 16980549813) (lf 12349489318) (lf 12349489318))) (node (node (lf 7674566190327676371080) (lf 15906611405) (lf 3506539) (lf 7674566190327676371080)) (node (lf 106113677893785) (lf 121510733439131) (lf 106113677893785) (lf 106113677893785)) (node (lf 1071953480082866318) (lf 1630362445917470794) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 106115288604825) (lf 139104597410012) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 13355786375) (lf 1441187618913452064) (lf 3195173) (lf 13355786375)) (node (lf 1253527) (lf 1728595) (lf 138548129792016) (lf 1253527)) (node (lf 11342766215) (lf 139103322218709) (lf 11342766215) (lf 11342766215)) (node (lf 106114751766673) (lf 1080994218401956012) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 5033517067) (lf 1630343) (lf 3375425) (lf 5033517067)) (node (lf 120407060603019) (lf 14967054547) (lf 1425454) (lf 120407060603019)) (node (lf 15637749897) (lf 1585320401323098192) (lf 15637749897) (lf 15637749897)) (node (lf 1466515) (lf 1085498367919390896) (lf 1466515) (lf 1466515))) (node (node (lf 1171471) (lf 129207314768011) (lf 3318163) (lf 1171471)) (node (lf 1318945) (lf 15101272265) (lf 138551351017536) (lf 1318945)) (node (lf 11879686315) (lf 16040878247) (lf 11879686315) (lf 11879686315)) (node (lf 11946737814) (lf 958553) (lf 11946737814) (lf 11946737814))) (node (node (lf 10403094675) (lf 183623811121166) (lf 3482023) (lf 10403094675)) (node (lf 123708011454621) (lf 999920078253801626) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737416622125) (lf 131407546245291) (lf 35737416622125) (lf 35737416622125)) (node (lf 1414163272303001626) (lf 1958111) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 11208417415) (lf 12953518240) (lf 3359023) (lf 11208417415)) (node (lf 119307280490633) (lf 1794259) (lf 119856968712216) (lf 119307280490633)) (node (lf 11745419399) (lf 139103322218653) (lf 11745419399) (lf 11745419399)) (node (lf 132504104607913) (lf 1974511) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 13624270987) (lf 14564270279) (lf 3522881) (lf 13624270987)) (node (lf 981886983818403978) (lf 14967005335) (lf 1835104) (lf 981886983818403978)) (node (lf 96218878664843) (lf 123710025212121) (lf 96218878664843) (lf 96218878664843)) (node (lf 12416622771) (lf 16443400371) (lf 12416622771) (lf 12416622771))) (node (node (lf 96216999387275) (lf 5167996941) (lf 3490145) (lf 96216999387275)) (node (lf 35736342732817) (lf 123709622395033) (lf 138553095848026) (lf 35736342732817)) (node (lf 15906218125) (lf 130857454813350) (lf 15906218125) (lf 15906218125)) (node (lf 4362543145) (lf 729145) (lf 4362543145) (lf 4362543145))) (node (node (lf 12013756563) (lf 7583965201) (lf 3375485) (lf 12013756563)) (node (lf 1008894837687255184) (lf 53332555816989) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 35737416622097) (lf 1071986469458690218) (lf 35737416622097) (lf 35737416622097)) (node (lf 12550815898) (lf 3326211) (lf 12550815898) (lf 12550815898))))) (node (node (node (node (lf 1204359) (lf 35738222026781) (lf 3383707) (lf 1204359)) (node (lf 86321931657363) (lf 132506252353737) (lf 3539325) (lf 86321931657363)) (node (lf 1417385) (lf 139103322218715) (lf 1417385) (lf 1417385)) (node (lf 106114751783085) (lf 139104396091627) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 110510650499207) (lf 1745097) (lf 3309875) (lf 110510650499207)) (node (lf 1269787) (lf 16443416787) (lf 102265050841116) (lf 1269787)) (node (lf 12416524455) (lf 9298167940976811344028) (lf 12416524455) (lf 12416524455)) (node (lf 168228769128466) (lf 1657386792527921200) (lf 168228769128466) (lf 168228769128466))) (node (node (lf 9887797121271134789642) (lf 14027399305) (lf 3408207) (lf 9887797121271134789642)) (node (lf 121506572181645) (lf 118761350283414) (lf 128655343566906) (lf 121506572181645)) (node (lf 102816082649227) (lf 1013431976446263456) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416606359) (lf 2007157) (lf 12416606359) (lf 12416606359))) (node (node (lf 82209907429036952849072136) (lf 14832771277) (lf 3359083) (lf 82209907429036952849072136)) (node (lf 53330676293657) (lf 1558296054712582170) (lf 53330676293657) (lf 53330676293657)) (node (lf 1360113478899384334) (lf 16175145161) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 12953526425) (lf 1711436585662906428) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 2617368583) (lf 68723839311901) (lf 3522833) (lf 2617368583)) (node (lf 954862087519248530) (lf 1080987069898653896) (lf 1179664) (lf 954862087519248530)) (node (lf 161630893957126) (lf 139103053766861) (lf 161630893957126) (lf 161630893957126)) (node (lf 106114751783057) (lf 139104127639725) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 900812294115631238) (lf 179225227747334) (lf 3506491) (lf 900812294115631238)) (node (lf 102814874558611) (lf 16443482325) (lf 128653330300956) (lf 102814874558611)) (node (lf 15637815465) (lf 1843423) (lf 15637815465) (lf 15637815465)) (node (lf 12550840499) (lf 132507057660081) (lf 12550840499) (lf 12550840499))) (node (node (lf 95118293082253) (lf 1663051) (lf 3391835) (lf 95118293082253)) (node (lf 990879889489084556) (lf 6510288921) (lf 123158187999296) (lf 990879889489084556)) (node (lf 1053944578930204810) (lf 1925347) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12349489302) (lf 16443416757) (lf 12349489302) (lf 12349489302))) (node (node (lf 7674638247921714299016) (lf 8707854109071898132620) (lf 3375473) (lf 7674638247921714299016)) (node (lf 123705863938201) (lf 999920078253867210) (lf 123705863938201) (lf 123705863938201)) (node (lf 1071953480082833550) (lf 1630362445917470762) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 864792845361676440) (lf 16980541676) (lf 864792845361676440) (lf 864792845361676440)))) (node (node (node (lf 10134610055) (lf 1441187618913386528) (lf 3309861) (lf 10134610055)) (node (lf 1237139) (lf 1745107) (lf 85772107743256) (lf 1237139)) (node (lf 1384615) (lf 123709890928797) (lf 1384615) (lf 1384615)) (node (lf 132504104607917) (lf 1135037413930401964) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 10403029131) (lf 1646665) (lf 3408193) (lf 10403029131)) (node (lf 837755303000948874) (lf 14564352199) (lf 1523770) (lf 837755303000948874)) (node (lf 1400875) (lf 1585320401323098144) (lf 1400875) (lf 1400875)) (node (lf 12550824083) (lf 1085498367650955440) (lf 12550824083) (lf 12550824083))) (node (node (lf 3154255887) (lf 128657491853515) (lf 3375457) (lf 3154255887)) (node (lf 18143888220177) (lf 15101272217) (lf 123159932829786) (lf 18143888220177)) (node (lf 11611234445) (lf 15235342503) (lf 11611234445) (lf 11611234445)) (node (lf 1515577) (lf 958521) (lf 1515577) (lf 1515577))) (node (node (lf 10403111059) (lf 1712209) (lf 3506545) (lf 10403111059)) (node (lf 106113677861009) (lf 999919527894007962) (lf 106113677861009) (lf 106113677861009)) (node (lf 62125695688749) (lf 130307900334251) (lf 62125695688749) (lf 62125695688749)) (node (lf 1414163272302936090) (lf 1949918) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 13355901063) (lf 12953452704) (lf 3408175) (lf 13355901063)) (node (lf 119309428007061) (lf 14698569875) (lf 128653061865496) (lf 119309428007061)) (node (lf 1368199) (lf 139103053717661) (lf 1368199) (lf 1368199)) (node (lf 132503030800529) (lf 16175194287) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11476885643) (lf 15638012103) (lf 3547567) (lf 11476885643)) (node (lf 981886983751221386) (lf 14161600663) (lf 1917034) (lf 981886983751221386)) (node (lf 129204361732267) (lf 123709890961617) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443154611) (lf 16376414418) (lf 16443154611) (lf 16443154611))) (node (node (lf 96216999387271) (lf 14027432139) (lf 3514795) (lf 96216999387271)) (node (lf 53328528777233) (lf 1008925627771322520) (lf 128657893703776) (lf 53328528777233)) (node (lf 1062946280693907596) (lf 130857454583974) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 4362543129) (lf 7852597337) (lf 4362543129) (lf 4362543129))) (node (node (lf 14161240211) (lf 62128917192721) (lf 3391869) (lf 14161240211)) (node (lf 1008911880453062800) (lf 68725718605853) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62126769446959) (lf 1071986469458493610) (lf 62126769446959) (lf 62126769446959)) (node (lf 12550750362) (lf 3350935) (lf 12550750362) (lf 12550750362))))) (node (node (node (node (lf 1204363) (lf 68723839311931) (lf 3211529) (lf 1204363)) (node (lf 99516339658901) (lf 123709085524113) (lf 3383707) (lf 99516339658901)) (node (lf 1482925) (lf 123709890977949) (lf 1482925) (lf 1482925)) (node (lf 97318524526737) (lf 132507057873101) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 110511187370119) (lf 1745101) (lf 3359035) (lf 110511187370119)) (node (lf 50031738724379) (lf 14295916693) (lf 105563585773596) (lf 50031738724379)) (node (lf 15637749927) (lf 9298167940976811278492) (lf 15637749927) (lf 15637749927)) (node (lf 12550840499) (lf 1657386792527724592) (lf 12550840499) (lf 12550840499))) (node (node (lf 86321394720907) (lf 15638143177) (lf 3490127) (lf 86321394720907)) (node (lf 720662262378037388) (lf 122060287819926) (lf 131953878499386) (lf 720662262378037388)) (node (lf 837765199746654346) (lf 1013430876934635680) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12416508055) (lf 8389566517) (lf 12416508055) (lf 12416508055))) (node (node (lf 114908697043081) (lf 15906513101) (lf 3391851) (lf 114908697043081)) (node (lf 53330676293649) (lf 1558295504352788506) (lf 53330676293649) (lf 53330676293649)) (node (lf 792729753094504590) (lf 16175145129) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12416524441) (lf 1711436585126035516) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 4764852231) (lf 1581121) (lf 3391773) (lf 4764852231)) (node (lf 10268893331) (lf 1008921229187940496) (lf 119856431841296) (lf 10268893331)) (node (lf 11745435815) (lf 121510733389981) (lf 11745435815) (lf 11745435815)) (node (lf 132504104607919) (lf 139104396091565) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 900812294652502150) (lf 1646791) (lf 3522875) (lf 900812294652502150)) (node (lf 120407060603027) (lf 16443416725) (lf 131951865233436) (lf 120407060603027)) (node (lf 12416524425) (lf 1827035) (lf 12416524425) (lf 12416524425)) (node (lf 12550824083) (lf 1085498367919587536) (lf 12550824083) (lf 12550824083))) (node (node (lf 112710479126669) (lf 7181393995) (lf 3490139) (lf 112710479126669)) (node (lf 990878240020267148) (lf 15101272277) (lf 128655746220096) (lf 990878240020267148)) (node (lf 1417261) (lf 15638225063) (lf 1417261) (lf 1417261)) (node (lf 101167016493206) (lf 138554908508340) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 7674638256168252850316) (lf 183623811153990) (lf 3408241) (lf 7674638256168252850316)) (node (lf 106113677893777) (lf 8191345281055680184474) (lf 106113677893777) (lf 106113677893777)) (node (lf 1071952929991475342) (lf 1630362445917274154) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1531963) (lf 16980541660) (lf 1531963) (lf 1531963)))) (node (node (node (lf 11208351879) (lf 1441187618644951072) (lf 3326245) (lf 11208351879)) (node (lf 1237127) (lf 14295916691) (lf 1245208) (lf 1237127)) (node (lf 11745419399) (lf 139103322218701) (lf 11745419399) (lf 11745419399)) (node (lf 132503030833297) (lf 1135039063399170220) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 10403045515) (lf 5973286921) (lf 3473729) (lf 10403045515)) (node (lf 981870491076804746) (lf 14967054535) (lf 1572928) (lf 981870491076804746)) (node (lf 58827831894059) (lf 1585320401323032608) (lf 58827831894059) (lf 58827831894059)) (node (lf 1482805) (lf 16443531475) (lf 1482805) (lf 1482805))) (node (node (lf 3154239499) (lf 119860459298954) (lf 3408225) (lf 3154239499)) (node (lf 35736342732825) (lf 14564270233) (lf 128657491050586) (lf 35736342732825)) (node (lf 15906218155) (lf 16040648871) (lf 15906218155) (lf 15906218155)) (node (lf 35737953542169) (lf 860249) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 12013723795) (lf 7584096337) (lf 3187075) (lf 12013723795)) (node (lf 123705863905425) (lf 1810525) (lf 123705863905425) (lf 123705863905425)) (node (lf 35737416622121) (lf 130307900137643) (lf 35737416622121) (lf 35737416622121)) (node (lf 1414162721943142426) (lf 3162371) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 13356032135) (lf 106115221553312) (lf 3506479) (lf 13356032135)) (node (lf 7969714099905612644488) (lf 1728659) (lf 131951596797976) (lf 7969714099905612644488)) (node (lf 2751782921) (lf 139103053652125) (lf 2751782921) (lf 2751782921)) (node (lf 132504104607889) (lf 1958123) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 13624369291) (lf 13490512009) (lf 3162439) (lf 13624369291)) (node (lf 1286173) (lf 14966907031) (lf 1966192) (lf 1286173)) (node (lf 102815948431499) (lf 1013431976714764496) (lf 102815948431499) (lf 102815948431499)) (node (lf 12416622741) (lf 16376414386) (lf 12416622741) (lf 12416622741))) (node (node (lf 95667176464522) (lf 14832738507) (lf 3539297) (lf 95667176464522)) (node (lf 53330676293661) (lf 1794139) (lf 131956428636256) (lf 53330676293661)) (node (lf 1433647) (lf 130857051930790) (lf 1433647) (lf 1433647)) (node (lf 12953526453) (lf 2072701) (lf 12953526453) (lf 12953526453))) (node (node (lf 14161436819) (lf 132506252353741) (lf 3416479) (lf 14161436819)) (node (lf 1008911880453030032) (lf 68725987057693) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 62125695688721) (lf 1071985919098699946) (lf 62125695688721) (lf 62125695688721)) (node (lf 102816283967642) (lf 3482023) (lf 102816283967642) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def p2568132 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a2272c29b0581 0x121c21944e78482 0x137c166849e89d3 0x10ee201843a893f) (w 0x8a226fc34d06b1 0x121c20d44eb85ae 0x109e243842689db 0x73220dc4e90835)) (q (w 0x49c1b444e983aa 0x13c614d82ec89df 0x102a279c25d09cd 0x4d40fe440b88ba) (w 0x13de276846c89eb 0xb1a27cc17d042d 0x4dc0b144fb8122 0x2227ec4b3096a))) (q (q (w 0x11dc21141b5836a 0x108e08181a50822 0xf8a27fc1c1079d 0xe92104c3c70412) (w 0xb1a0bcc17906c6 0xd6a280c2390482 0x117422d45038232 0xcdc283c4390a0b)) (q (w 0x111e22e84468a13 0x11fc21a450b883e 0x121c225450d88fa 0x10b2288c4550a1f) (w 0x11fc21444018802 0x1006200844e8853 0x8a2289c50f08f5 0x12f228ac3170626)))) (q (q (q (w 0xb442754517826e 0x1466283821489d7 0x2e605d80070171 0x87205dc4030841) (w 0x4640e94421830a 0xc3618682288a37 0x105a23ec47f08f9 0x7e21fec10307fa)) (q (w 0x7e220bc21902a6 0x110a28ec1fb007a 0x147e22a8443890e 0xd72226c47f0899) (w 0xd72088c11106ce 0x5ba290c1190742 0x81425845238232 0xa5c1614525840e))) (q (q (w 0x49c1da429785a2 0x14a60d381f88a4f 0x90612082470769 0x1352295c3ff08e1) (w 0x138625584e105fa 0x7d2232c48708c9 0x85a243c20b026e 0x13dc1d2452d82f6)) (q (w 0x143628682128a5f 0x92a298c46508f5 0x11dc1fb424b8262 0xfde08180010822) (w 0x106e0b1841b0429 0x532237c47d08dd 0x14c41b8453382a6 0x100c217453187ca))))) (q (q (q (q (w 0x10be213847a8807 0xec41d98243051d 0xe401d837e8a6b 0xffe1ff84368a6f) (w 0x11c229cc2ad0645 0xc2418643ff87fe 0xc3623984688613 0x862233c47f08cd)) (q (w 0xeb41c9446983c6 0x11c61b283ae875b 0xf9a239c4f702c5 0xa6c17a44f78706) (w 0x14f61c183a68a77 0x8a2297c52f02c9 0xaa4114453f8606 0x140613285010586))) (q (q (w 0x150616782d30451 0x14fa2a1c10503d9 0x11ec1f345458602 0xa8c1a04405880a) (w 0xa1411445478586 0x15260d881d2850b 0xc9a28cc5190669 0xce2192c325044e)) (q (w 0x117423a432784fa 0x152e0d881fa88eb 0xef227dc4eb09f5 0x97c178454d855a) (w 0x6c41e142f585ea 0xbb401f82588a9f 0x834109425985e2 0xd0407882908aa3)))) (q (q (q (w 0xa461138225067e 0x112a19fc26b0729 0xdaa202c2e1080a 0x3ac10d436b8706) (w 0xb6c16c82288897 0x9fe13f82848aa7 0xed41d78159067d 0xcfe0de81f8850b)) (q (w 0x155617185110669 0xe9a22dc47508b5 0x9dc19b447584ee 0x4541b3835a8aaf) (w 0xcd22adc3970ab3 0x6cc004455d859a 0x15860f381d08abf 0x76160801d0585))) (q (q (w 0xcca2b1c20b03e5 0xf3a2b2c3a308b6 0x159e1de83c3037a 0x72a2b4c12903a1) (w 0xe7c1fa456b83c6 0xe8c23783e08adb 0xd7a237c3d707a6 0xdf2277c35909de)) (q (w 0xb122b7c135049a 0x8c035401f803e 0x9c428f83368ae3 0x113e22e844e8ae7) (w 0x95a158c0890561 0x11761bd83790082 0x72a2bac0770011 0x14ea2bbc1cd0036)))))) (q (q (q (q (q (w 0x23c14b453b865e 0xa4618a8290852f 0x21fcc3f90001 0x1044081400187f6) (w 0x1046209810287f7 0x103a081c4150205 0x10f4206440f88fe 0x104e23b8460881b)) (q (w 0x104220ac477087d 0x114c204441188f2 0xfe622983f88813 0xeb2000c4310001) (w 0xcb42b643ad84ce 0x10f605385628863 0x52a21fc26b0765 0xa8c2a64453807a))) (q (q (w 0xefc15283c288c3 0x11de1cd83f4854b 0x29c1f3851305c9 0xd0a1f3c20b05fa) (w 0x11e618c828101e2 0x15240e6811503d9 0xe0c12783e688ff 0x13a60d184e88a27)) (q (w 0x153604a80970011 0x8cc00445638592 0x15ee14f82c88af3 0x10122bec2330591) (w 0xe5a202c383049e 0xe8a2bfc37f02ae 0x79422543a38706 0x160e00c82c88b03)))) (q (q (q (w 0xfc22c2c1e50435 0x37c28c458785ee 0x1626007822c8a33 0x11022c5c5050665) (w 0x8a2000c00f0002 0xfc4007c31d063e 0xf2414a82b08b1b 0x9c42c4826e8563)) (q (w 0x158608a85608b13 0x65c084458f8126 0xd941ac4591833a 0x11722c9c22f0736) (w 0x90c1d845958446 0xe7c26f45978766 0x16660cf83b489bf 0xe7c1bcc34d06f1))) (q (q (w 0xf2414a83bc8b37 0x167604982c68793 0x6ac2cfc3cb077d 0x98c03545a18212) (w 0x15f604b857c84c7 0xcd22d1c22f0581 0xd6a2d2c2130a0e 0x146211ec35f047a)) (q (w 0x97c22e4519840a 0xb1a22ec34d06f2 0x6c40e545a78466 0xc3c18582288b53) (w 0x16b611882c68b57 0x139a2d7c19f0765 0xbc2273c2a904ca 0x81c10a45b1815e))))) (q (q (q (q (w 0x16d60d781d28b67 0xfc22dbc0290145 0x14341f245b98722 0x6c40a081f88a1b) (w 0x8ec12384de8b77 0x9dc1c185648b7b 0x16fe22d83368acb 0x1706135826105d9)) (q (w 0xfb22e1c2770745 0x104c1fd45c5871e 0x171e22d83a68827 0xff22e4c2250645) (w 0x86a0c0c1810306 0xa842d8418381de 0xd6412384ee8b63 0x172e22d83a889df))) (q (q (w 0x7d22e6c1b503f5 0x68c0e544018802 0x17461e583ee8b9f 0xc9a2e9c15907d9) (w 0xce213ec27d0b8e 0x1e400443278b96 0xb5416340798036 0x172e10282148b8f)) (q (w 0x142617c85090b65 0x16922eac24f05c9 0x8a22ebc2cd03ba 0x14622ecc319062a) (w 0x75c10945db85f6 0xaa429f41d78402 0x5b4299816e8a7f 0x177612783708a67)))) (q (q (q (w 0x8722efc51f04e1 0x1cc06845e18326 0xd342bf4073819a 0xf741f0437986f2) (w 0x7f403d81f887bb 0x37606e84a28aff 0x82c243842f09ed 0x4d405d8162885f)) (q (w 0x14f409b8472890f 0x8a415482f088e7 0x179614d83c28bc7 0x74217ac2f50bc5) (w 0x39424d45e38232 0x17a611782288bcf 0xfbc1f6826b0645 0x5c00c835e8bd7))) (q (q (w 0xb0c11782f48bdb 0x8bc16342f58592 0x7c408585ce8bdf 0x173e05d840302c2) (w 0x9861bd826106fd 0xea22f8c0550919 0x177c19c45f384f6 0xe241bd45df84ee)) (q (w 0x9dc13843898732 0x62c0c281088733 0xefc15284fe8beb 0xed413383948bef) (w 0x93c2b943958762 0x147c19c457384f2 0x9e013809e8a3f 0x59a0ddc1bb03f1))))))) (q (q (q (q (q (q (w 0x12c2094c129024a 0xea20b3c2f905f6 0x9dc19c45bf8b7e 0xa3e113828e8bf3) (w 0x126a24ac2cd0929 0x118c1a545fb859a 0x93c13743fd87fa 0x118e127827084df)) (q (w 0x136a08bc11703a5 0x136e0b384a905fe 0x13822fec26b0725 0xe0c25e44db89b6) (w 0xfb42fe83ee89c3 0xa0414382288bfb 0x90c1d5828c8bff 0x6c0b643ab84ce))) (q (q (w 0x15d41f98601802a 0xc8a301c1d10396 0x3c13285150612 0x2cc1794605855a) (w 0xa3e112828e85e7 0x6f419f803d03f5 0x55c0ac8168867f 0xe40a6460787e6)) (q (w 0xac04f460982da 0xe3c09181088c17 0x882306c3af076a 0x165a110c1250246) (w 0x884084838f032a 0x88606980e7096e 0x8b40dc841507f5 0x85c10a81210016)))) (q (q (q (w 0x111c219806504e6 0x59420f84ed0816 0xd9430682750be2 0xe6c246810b046a) (w 0x8dc00580208243 0x9e4032833904e6 0x8619685c68017 0x8b61c7839b08e1)) (q (w 0x6542598121096d 0x165c11081710312 0xa24246839b06ba 0x41c11682430472) (w 0xfc2090c38f029e 0xe3c110c3ed0c0a 0x12f42f88572846f 0x12cc25b837d01b6))) (q (q (w 0x6240ca8153091a 0xe6c12f83b30b22 0x8a425d84b90946 0xab428a8309001e) (w 0x8dc1f683f105ee 0x12ea11bc38f020e 0x894116812104fe 0xcac12c4121846e)) (q (w 0x2d601f80b4845b 0x69211bc2890451 0x1064212810d0202 0x7d4006807107f2) (w 0x109c0b0816303e2 0x4dc108843309da 0x58c01881f4801b 0x3421984ed084e))))) (q (q (q (q (w 0xdb2006c1370422 0xbe425c4031826e 0x55c2ac810880e3 0xe7c2cd837f06f2) (w 0x33c2514101869a 0xe041cb83e702b6 0xcbc17a410d8982 0x9ce09881d0834b)) (q (w 0x9fe02081b30af1 0xf0c119829f0011 0x9fe1a6804104fe 0x15e403d80770349) (w 0x8a415282530532 0xe7c13f8261045e 0x6c425a41a5869a 0xdec0848389021a))) (q (q (w 0x98411482a508c2 0x156a086c34d073e 0xf34157810d020a 0xfc14a83c9077a) (w 0x8a40d284b904ae 0x9fc1bd8261045e 0x4361a6839f049a 0xf241de83cd0201)) (q (w 0x4061a68227052a 0x6ac0d2c5f70399 0x454139835a84a7 0x159c15e82530212) (w 0x55c08082290716 0xe7c086837f0b36 0x8a2080c22f069a 0xde2086c38706ca)))) (q (q (q (w 0xf2c08683690446 0x6ac1df82a504a7 0x1040a1859b0212 0xd341cf835f024e) (w 0x51a0a1c10109be 0x1fc0d680090236 0x94a0a3c3bd077e 0xddc0848147079a)) (q (w 0xe7c1af812702ae 0x50c08084df069a 0x159c03c81cc84a7 0xf340de81c10796) (w 0xd341af8107028e 0x1e61cf81430202 0x1fc0a3c11d0011 0xefc15283ce80ff))) (q (q (w 0x1e41ef814300fe 0x4041a6839f06be 0xd7c0d9814680ff 0x94c2ca8368828f) (w 0x50c0a383c30542 0xd341cf835f024e 0x17ca129c10109be 0x5fc0b084ed08da)) (q (w 0x242f6806d091a 0xda412982430492 0x1fc2608121097e 0x4f425981470786) (w 0x1e4084815302aa 0x42c1b081350286 0xd341cf835f024e 0x168203cc10109be)))))) (q (q (q (q (q (w 0x137c1af8127071a 0xd3403c837b0202 0x5fc297407f873e 0x14dc036848d0be2) (w 0x42c26f8361028e 0xdec1c0810106be 0x12cc1cf834d00f2 0x9241e783bf0232)) (q (w 0x49c1b482250486 0x12fc08084df06be 0xe5c0ad8159020e 0x1e41bd807f04c2) (w 0xa9203fc39f069a 0xe2408681090356 0x137c1af812700fe 0xd3403c837b0202))) (q (q (w 0xfc05e4079873e 0x406121836880ff 0x87a086c2cd092d 0xe84291413d83c6) (w 0x51e0c282188287 0xb201cc03902d1 0xe40b64243848a 0x9c42b784bc8073)) (q (w 0x17c413c84fd02c6 0x422129c4b3091a 0x5b212bc19b032a 0xfd2130c12d024e) (w 0x8fc01642738742 0x123407384ba805b 0x8fe2a0834481cf 0x20c0d183c50385)))) (q (q (q (w 0x11f406081f307ca 0x20e105840f0852 0xeb2060c2d30a7d 0xcbc27241c382b2) (w 0x39e07384b684ff 0x45a088c39b0221 0xb441584117812e 0x17c00180608543)) (q (w 0x18618e82a080bf 0x175a150c39f08b9 0x542c142b181ca 0xbd62828334857b) (w 0x124a184c1df0431 0x9e4245437784f2 0xe40ab814c86f3 0xe0c1b6414d82d2))) (q (q (w 0xd6c11e836886db 0x12ec07c848c86d3 0x12f21bdc27704f6 0x4640e5437f849e) (w 0xe2603a80b6870f 0x7ea124c249005d 0x114c0fd438b80ea 0xe7e0838529072f)) (q (w 0x7321d6c19b08d1 0xcb41fa43bf8126 0xf360d885f6878b 0xfd21fcc38f07e1) (w 0x55c0fc43fb865e 0x105618c8540881f 0x86220cc1a70211 0xfc05b44258316))))) (q (q (q (q (w 0x72229c57f03fa 0x66420c445d8536 0x6c40fc44698326 0x16a400d81cc88e3) (w 0x17041c9448b8362 0x139628285f88727 0x7320bfc17f0919 0x25c0e84523812a)) (q (w 0x14de03c84bc8a5f 0x55c1d083730295 0xf4020853a86e7 0x79c08781d08083) (w 0x156612784d48a7f 0x9c22adc0a70945 0x167a285c1630a16 0x5f410a41ad835a))) (q (q (w 0xcfc1c580088adf 0x7040e581cd0036 0xe0c018401b837a 0x6360c6821c867f) (w 0xf0209fc13f08e1 0x41c2a145738362 0x100620082e48a87 0x322bcc1190c0d)) (q (w 0x1ba0ecc20103b2 0x332100c15b02b2 0xf1c1fe458385ee 0xf761ee833287fb) (w 0x11022c8c14503f1 0xf6c17a41818302 0xf9428684830883 0xf541e985a48a1b)))) (q (q (q (w 0x7a4225450d8a1a 0xfc42cb800e83d3 0xe042c34595871e 0x14ac28283a7066e) (w 0x17fa2c3c4370872 0xb661a0834305b2 0xc21b1c36307ed 0x9ac11440318702)) (q (w 0x11aa120c3b30482 0xaa412042f585ea 0xfde12784008483 0xdf60a9815906f9) (w 0x7c211bc283046d 0x18042ba4597826e 0x4642f181cb0072 0x166e0e083ec8aeb))) (q (q (w 0x142a2cfc0390c05 0xa241da45a5849e 0xf641d2428986ca 0x119e2338370876b) (w 0x34216cc0f705b1 0x54c0fe45a9809a 0x7f60ab81fc8b8f 0x12422ebc2ff0945)) (q (w 0x862248c27904ee 0x30c0fd45c78b8e 0x79c0f081088bdb 0x6e00d83ec8be7) (w 0x7e22f9c5f30399 0x15420d4397872e 0x161c27c441b82f6 0x11d22c3c17d04ee)))))))) (q (q (q (q (q (q (q (w 0x116c2ab447582fa 0x9dc2df445b88ea 0x124c17c848e88eb 0x11d60be84748927) (w 0x2da038c0710981 0x13e22dfc06d006e 0x1432283c5570a0e 0x130425185f9841a)) (q (w 0xecc14183228c03 0x17141c783f9055a 0xcda2e2c19707e6 0x2b4004460385ee) (w 0x474306c0b10c0b 0x24c0d8854903f6 0x184612785368c1f 0x17ca07ec60f01f9))) (q (q (w 0x180425d440f881e 0x12fa300c32f09b6 0x17cc0ea85870b8a 0xcbc04981b1077e) (w 0x67429381d08b0f 0x17ca0cec3f303ce 0x161c25d45278832 0x3a425980d30c02)) (q (w 0x74207ec4b701fa 0x59410b810b03aa 0x17160d183be8b0f 0x111c28284070015) (w 0x80c20f84110816 0x8542c381b903b6 0x14da005c17b0a5a 0x10cc27681b989fa)))) (q (q (q (w 0x17c40bd80930016 0x12ec0698099091a 0x2e07e84b50966 0x68c0f984410859) (w 0x145a0edc1d5077e 0x10cc21381f500f2 0x81417d81db0426 0x2c07484a30ab6)) (q (w 0x34c25d84b50972 0x12dc19780fd0966 0x3f629583a48017 0x76e0018005016d) (w 0x1fa0fac1bd0211 0x32203fc26d00e6 0x16e2101c30b0112 0x79c2db426d863e))) (q (q (w 0xe960d885f28617 0x7860f081ab077d 0x101e28e85770011 0xc2c0ce828309d5) (w 0x4941ad419d8126 0x332092c3f30262 0x16ec1d2407f80fe 0xd24233841c8507)) (q (w 0x4d40d2810b02c2 0x12d423881b10a92 0xcbc25c824f0126 0x107422682e48617) (w 0x2941f8816105ee 0x4d40fd840f0216 0xc2c23881b10a92 0x12e425a84bd049e))))) (q (q (q (q (w 0x12cc03c8093065e 0x6941a783b08617 0x11c40d8854902ae 0x67429383f30242) (w 0x12d425f848d0126 0xc2c0b8817d02f6 0x1632185c00b0966 0x13403582010056)) (q (w 0xd3e18883f08403 0x1234090819d0211 0x5ee0be817b097e 0x454090c1210211) (w 0x6760f0809303a2 0x7840ce81e70241 0xea405483628243 0x13b4214846d03ee))) (q (q (w 0x4240b0814f083a 0x7440d1810b022a 0x78409b8093077e 0x1a41db85d2829f) (w 0x8e40158359058a 0x13427582290202 0x128c030826d0402 0x79c0068109040a)) (q (w 0x17c402c814f03aa 0x9dc285805300ae 0x5ec0ec8121097e 0x93c09b809307e6) (w 0xcbc25c8079097a 0xff41f2405783c2 0x109c186847b06e2 0xd2429840598856)))) (q (q (q (w 0x68c21181a5078e 0x5cc0bb805903e2 0xf9202cc207026e 0x7541ea85cf090a) (w 0x10040548059001a 0x15c2608071040e 0x1e425e8137049e 0xc2c19784b90126)) (q (w 0x12dc25d800b0966 0x15e2ea84bc8017 0x86202cc17f097d 0x1a6005806183ca) (w 0xaa4151801f0011 0x14412a83230086 0x6f41f783ed04d6 0xefc05c81d10352))) (q (q (w 0x524084832f0126 0x112c03481950336 0x161407a805f03ca 0x180c1f8401f8016) (w 0x107c0ac85050087 0x42c09181650342 0x17c4069809303a2 0x161407a801f0922)) (q (w 0x79410c81710966 0x374246401f8016 0x17e0f0810880a3 0x2c03481950336) (w 0x79407a821a80d3 0x12fa080c00b01bb 0x48625a84c108e6 0x12f42f8849100b2)))))) (q (q (q (q (q (w 0x12cc00f80690202 0x95c0d38396803f 0x7c0058061032a 0xbdc2ab84be80d3) (w 0x107c0ac850507e2 0x42c09181650832 0x17c404981cd03a2 0x86c0b880d301ea)) (q (w 0x2c0f284b30432 0x130200fc069003e 0x107c28283370bae 0x24c0e8810b02ca) (w 0x17c4028806102e2 0x1a400f80dd0922 0x2c0f284b30896 0x97c29c401f8976))) (q (q (w 0x7d41f6405187da 0x10f425a4061870a 0x12e4260833706f2 0x107420f84290a0a) (w 0x136c25d85f102ca 0x1860ca806080d3 0x5641be805107e1 0x42c03480610342)) (q (w 0x24c1df81d10346 0x112c00f84b307e6 0x5c410d80f501a6 0xcbc00581e50432) (w 0x504229837c80a3 0xfcc1df81a70212 0x144225821907f6 0x2c0f2801f07e6)))) (q (q (q (w 0x147405b400b8b1e 0x39424b401f83f6 0x14741c481cc80a3 0x86c07d846903f6) (w 0x36425140618432 0x67c07d4069892e 0x101a06ec21b0432 0x11a4072c1cd0716)) (q (w 0x29402b40f58432 0x406084854b0b76 0x29c0a0c07900ad 0x11542878101096a) (w 0xcbc25c82fb066a 0x125c0ef81e3059a 0xe041e583ec8203 0xce422c852b074e))) (q (q (w 0xcc40058497059a 0xdec0c981990212 0x86425f80fb02e2 0xcc400580dd0436) (w 0x57c00584a30202 0x57c00580690662 0x3bc2f040dd8662 0xe3c0ca85348203)) (q (w 0x5261f9826d0202 0x5642e380c307e1 0x53e10c821b0212 0x5240ac84910085) (w 0xb3424440438662 0x58619a833704f2 0x17c425f86110bbd 0x4040a482cd0972))))) (q (q (q (q (w 0x77c0f18109065e 0x57c005849701ba 0x110c12941498662 0x10c22f84550176) (w 0xfcc084814f02b2 0x8640b8821b01de 0xfcc15f835c8087 0x53e091812d03a2)) (q (w 0x40a021c2190086 0x47c12d80450812 0x18c138803302a2 0x110c0b2816300ca) (w 0x117c22a80bb081a 0x10c0db82cd0672 0x5c42f8848d04f2 0x52410d821901de))) (q (q (w 0x2c24b80dd017e 0x422019c33102be 0x77c0f180438326 0x38c10d821d091a) (w 0x2c24b803301a6 0x7b2019c33102be 0xcc25b40458016 0x18e24883388067)) (q (w 0x1e42f884630979 0x115422181090202 0x2fe080848c80cb 0x19413c80dd8212) (w 0x40e080810880cb 0xce419a82790926 0x526032811f85be 0x40a0a8c2cd0941)))) (q (q (q (w 0x1940b0416383be 0x5240a882f902c6 0x77c198815f0016 0x143c2ad814080cb) (w 0xcd40a0c4b508aa 0x52616f833109b6 0x5ce24a861107cd 0x127a0bbc2cd0931)) (q (w 0x155c1c082750b5e 0x5040b98161066e 0x57c005817707e6 0x57c00581510662) (w 0x5ce16f833109b6 0x12e2032c0650292 0x1960328149865e 0x136a0bbc32f0bf5))) (q (q (w 0x128a0bdc331065e 0x125c06c80e301ba 0x2c0ef806501b3 0x6e2032c33102be) (w 0x117c05d815f0be2 0xcd417c837681bb 0x65606e817f8672 0x54406e82f902c1)) (q (w 0xcc40af800b032a 0x123a0cac17101bb 0x5220cec279065e 0x86c06980ef032a) (w 0xcd20cac0650432 0x4220b9c16702e6 0x156c26084a30106 0x5cc22b8167096a))))))) (q (q (q (q (q (q (w 0x65407d81930292 0x19410d821901a6 0x196198815f0016 0x57c00580dd02ed) (w 0xe0413e40838662 0x57c24684bf04a6 0x115422180bb07e6 0x66c041806308be)) (q (w 0x86406981710332 0x18e03281e30436 0x2c0ce81770671 0x18c07a833102be) (w 0x58417c815080cb 0x57c005808382fe 0x3bc03040dd8662 0x2c03282df01ba))) (q (q (w 0x86c031833102be 0x1960ce833880c3 0xcd4032810302f5 0xcc40af800b02ee) (w 0x59a032c06103be 0x16fa06ec335023e 0x56c0ed857f0492 0xecc08481fd02ae)) (q (w 0x127c02182750b32 0x58c0b38557066e 0x19416f808301ba 0xcc40af800b07e6) (w 0x10e03081df00c6 0x22030c4870a51 0x6bc058810b0a5e 0x68420b85c702ca)))) (q (q (q (w 0x17c407d806104ae 0x2ec0af800b01ea 0xcc410c81710436 0x4240a9847080c3) (w 0xd242ee4065843a 0x11c41e684bd026a 0x1154232814900f2 0x18c021845f00c2)) (q (w 0x78c0a782188087 0x78c06c40438086 0x186069821b03be 0xcc40af800b0086) (w 0xcdc13b849e8087 0x125a031c331066a 0x366246808381c6 0xce0198043096d))) (q (q (w 0x3ea021c20f08ee 0x8640c98159069e 0x542a440dd8436 0xc441c983f081c7) (w 0x17f40cc83bb01f6 0x3d6082821b0432 0xb2207dc3530785 0x72a085c1d106ae)) (q (w 0xaac13f40fb81f6 0x17dc1e0835109fe 0xab412c411f8536 0xb220a7c4ff044e) (w 0x994190415186aa 0x58e08a856a82c3 0x7342a483530799 0x69c1cf41658362))))) (q (q (q (q (w 0x30c17581da82cf 0xd441e482dc8187 0x5ce16182c90476 0x220bbc5d30bf9) (w 0x30e1f8821d0186 0x5e41a581750825 0xe0c19f853d0412 0x14ac23e8079097a)) (q (w 0x115422c845708ca 0x10c25f82770672 0xf8a021c4b50982 0x78c081417587a2) (w 0x10a081c21b03be 0x10e166809900c2 0x13f2030c3670729 0x5e60af80590be2))) (q (q (w 0x3ec0d580f50211 0xe6c2b680dd0536 0xbec0a040dd87ea 0x128c06e80f58972) (w 0x117c05d81790306 0xb3404c83310672 0x12fc13b856d097a 0x83c01983f50736)) (q (w 0x34c10d40dd8086 0xc40ae40dd81ba 0x179402080490692 0x15f40e280950012) (w 0x128c07a829b02e6 0x11940bc81010326 0xce422f84550176 0xb3425a80990662)))) (q (q (q (w 0x12fc13b856d097a 0x83c01983f50736 0x3740ef81e30212 0x20c05f40318086) (w 0x78c084803100d2 0xc604c80dd03be 0x392020c277097d 0x12601880438362)) (q (w 0x4fc1fa854d02c9 0xcc0f181df0212 0x20e0248031041e 0x12e414d854d02e5) (w 0xcd422a850f0baa 0xfc410e82f701a6 0x7ec1b98153014a 0xcc40d8813f08e2))) (q (q (w 0x2ee1fa85bb097a 0x54c0ab807d0185 0x4fc238854f03f6 0xb3405d40bf8362) (w 0x1240ef81e30212 0xcc04c80310106 0x112c24b4031841e 0x156c1fb40498062)) (q (w 0x100c2e285968107 0x11dc25f84f7090a 0x12425182ff0416 0x83c0198079097a) (w 0x12d42608031092e 0x1240f284968093 0xc424b40498062 0xeec0bb82188177)))))) (q (q (q (q (q (w 0x79404983bf0216 0xcc1fa839b0ada 0x12605d8049041e 0xc424b81e50085) (w 0x13dc26c40318092 0x2ee14d82bc8093 0x1172061c1330491 0xe8428140dd865e)) (q (w 0x3d61cd828881cb 0x15d203bc0770715 0xfcc2cf40fb8742 0x42e13c82708203) (w 0x86a099c1990279 0xd4c0e9413d83be 0xc1405b8075017e 0xf40a5815707e2))) (q (q (w 0x1d60d8847103f6 0xbc417681b30169 0x29c21740bf8786 0x19609e80648283) (w 0x54e1fa83a10965 0x5ce08c83a106d1 0x6140c5813d0211 0x4fc0044177843a)) (q (w 0x59c04b80950212 0x6c41d0816502c6 0x48209fc56d07ea 0x12f402c848d04f6) (w 0x58e2b681218be2 0x128c25c82fd0281 0x58a0a0c4b5097a 0x12cc01884bb01f2)))) (q (q (q (w 0xb220b1c4bf027e 0x53c0e283bd06a2 0x58a08fc29b023e 0x15042a3414f84e6) (w 0x12fa0b2c2810bfe 0xfea0a0c4c10282 0x42208fc56d023e 0x47c0a041678bc2)) (q (w 0x15b409f84b30436 0x12fa08fc273029e 0x168c11441218242 0x15b409084b28283) (w 0x47c09f81630206 0x47e0f184248207 0x40e23b82730205 0x2fe14d8305017d))) (q (q (w 0x125c25180d50919 0x486304816881ab 0x42209fc18b043d 0x14442ea4147828e) (w 0x29c17d8557029f 0x12cc01884ba82c7 0x86c0f1806482f3 0x15b403a83f480cb)) (q (w 0x1d60bc80f30206 0x12e414d830505d9 0x164285824d049e 0x3e42f884bf06f6) (w 0xd4401f856281e7 0xc1405f82f105da 0x4dc079403f8536 0x1d425984b5097a))))) (q (q (q (q (w 0x1d60bc81030ada 0x169205fc13302cd 0x123402c84b904f6 0x12f409b85f1097e) (w 0x12cc1fa84b5007e 0x5e42b6807500ca 0x70c1f8403f8206 0x16618d8343043a)) (q (w 0x4f402c80bf007d 0x40c2b6817900ea 0x148a01fc47704e6 0x6cc2914059835e) (w 0x2fe02884b680eb 0x13e2079c4e50871 0xc9c22f83d90876 0x13e207cc17d0672))) (q (q (w 0xf5c1ed83a907fe 0x3c065413382fa 0xea209ec0850056 0x128a0b3c21707b2) (w 0xac20bdc4b701be 0x81c286417f840a 0xf0a0c9c2f90307 0xc820cac07b00fa)) (q (w 0x13a40f9419988c2 0x66e21c842d0426 0x6760d9829f0785 0x27a0cfc25105d9) (w 0x15342bd41a1854e 0x67c12c41a78012 0x89c14c8258833f 0x6be10684f68353)))) (q (q (q (w 0x13220dbc5e904fd 0x129426284c7035e 0x28c0df808c835f 0x12426b408d813e) (w 0x93c09b850a8093 0x5360a683b28373 0x5600c8015058d 0x132c267851309a5)) (q (w 0x12fa00cc4d1094e 0x12e425e84a30a26 0x70e10382b0837b 0xc820b0c28f02c1) (w 0x70c24b41d9851e 0x79e25d81c3896e 0x12da06cc0d90975 0x134a0f8c1710b66))) (q (q (w 0x10ec0f884b10b96 0x5c42ad85d508a2 0x9042ec84b9097a 0x7c617b833d05a6) (w 0x4dc29280830971 0x64425984b7097a 0xb4c12085d901aa 0x12ec17b833d05aa)) (q (w 0x7d62f384ca83e7 0x12626582070091 0x9dc27b858b0905 0x12f425b8207097e) (w 0x806196847683fb 0xd3413584610651 0x4dc04142098542 0x1232041c207097a))))))))) (q (q (q (q (q (q (q (q (w 0x12dc09b82070836 0x894190420b897a 0x82c25942178446 0x39c1054219873a) (w 0x4240f081e68417 0x4641b3814d0312 0x86414281ef05ee 0x82c259816101ce)) (q (w 0x64c25d41618402 0x143426a41938402 0x80417b82070326 0x1742af4193896e) (w 0x4640b6803903a6 0xfd20f3c1910126 0x12ec05f81e70016 0xe6c100819302c2))) (q (q (w 0xd34135819882c3 0x99421f41938542 0x8040c981608333 0x53407781d882c3) (w 0xe6c08c821d0332 0xc4259818f064a 0x58410081ef0976 0xc626082010326)) (q (w 0x81c20282930281 0x12dc25e83150632 0xc417b81bd097e 0x20c0a940ef865a) (w 0x3be07784b88107 0x12fc1c1827708dd 0x12ec0fe8153897a 0x3be01880ef05ee)))) (q (q (q (w 0x3be077832d007d 0x120c28281530665 0xf441e9856482a7 0x12ec13b815307c2) (w 0x3bc25e84bf0706 0xd12018c03105ee 0x10c401840ef850e 0xb82018c0310326)) (q (w 0x138425f415386fe 0x6f600a857082c3 0x7c2018c0310981 0x766198839b03e6) (w 0xbdc0ec80830031 0x12200cc0310412 0x154421a847d08ee 0x132c25481dd01ae))) (q (q (w 0xbdc10480190936 0xc420a803105aa 0x7f425d4019807e 0xb2c17b84770093) (w 0xfc01880190326 0x4440c4805e8033 0xb2c17b80490482 0x2c27382b707e6)) (q (w 0x6419d821705ba 0x4fa024c0310552 0x7a4210810903d6 0x64c024405f81d6) (w 0xc9416e800b00be 0xaa400c833b042e 0x93c1b540198062 0x6600c84c08063))))) (q (q (q (q (w 0x12fc21d82050add 0xb8c22884a3096e 0x9cc25984b90ab6 0x352024c1410526) (w 0x12602480d301de 0xd1202fc22f0b39 0x122041c28701ee 0xc5c17b847700be)) (q (w 0x6418d85150626 0x35611884fa8093 0x4dc05382050801 0x3ae26e84ab0ab2) (w 0x1342077c13301f1 0x3de26784a702c6 0x1754256817f0939 0x3e603184550a1e))) (q (q (w 0x12bc10283db0425 0x143c21d84550aae 0xa4c171855508a2 0x3dc07c80930586) (w 0x12ea07bc55b0976 0x12e407b80f982f6 0x3de02482f708ee 0x18c04985ef0451)) (q (w 0x12ec0a9850f08aa 0xc7c18e81410526 0x3a088c2f70032 0x44425d80bf00be) (w 0x11dc07b80490032 0x24c0cd40498972 0x1754158844f092e 0x128c25b84bd040a)))) (q (q (q (w 0xcb417b84bb0ab6 0xee42bc83ec80bf 0x4640b9810903a6 0x2c0f080930a7e) (w 0x64407a40f7865a 0xdc416682f481eb 0x12cc0058137092e 0xd942c985210692)) (q (w 0x12f4007824f045e 0xcb425d832d05ee 0x59c0c085888223 0x10ec221852b03ae) (w 0x117c22a8459092e 0x93c13b855701ee 0x44425b84bd097e 0x12ec17b800f046a))) (q (q (w 0x12400c805f065a 0x214047809e8223 0x4fe19684ba8267 0xcb400580f501ed) (w 0x3e409f80bf001e 0xcb400c811101ce 0x15b4024c4b90092 0x9ac1e4832281eb)) (q (w 0x64088c2a1069a 0x137c09385a0827f 0xd34117838d047a 0x50600780190542) (w 0x3d41f9832d027e 0x1722024c0490032 0x25c2d640f58446 0x4de09b81f6827f)))))) (q (q (q (q (q (w 0x3620a9c03f0091 0x18c06cc0d3031a 0x181c110814c82cf 0xc2408f81190212) (w 0xcb407a83f3031e 0xcb400c81ef02f2 0x53619680190222 0x18c22a850f00ad)) (q (w 0xcb42ad80d90976 0x14fc0a3406385ee 0x36604981e503c2 0x18e06c80630971) (w 0x12cc0a3c0330975 0xcb4107806302f7 0x12400c814d0222 0x422031c153065a))) (q (q (w 0xeb40c783090b2a 0xcb41078146829b 0x18c1f9814d0966 0x51e00c81530092) (w 0x2a41cc80010b11 0x15c127826f0156 0x8d4000c277097a 0x110c28784bf001e)) (q (w 0xbdc25d816708aa 0x124031832d0b02 0x5ec00c8153028e 0x54c1968049041e) (w 0x6403183f30282 0x1452024c4b902a6 0x3ac266406385a6 0x10ec0b882108153)))) (q (q (q (w 0x114409a81d502d2 0x10042f183a10232 0x81425980930baa 0x2a416e8559014e) (w 0x3d426e84cd0956 0x12403182a905ee 0x5f42ed40a98032 0x2ae26784ad09c6)) (q (w 0x3e42ad814f0669 0x2a413984b30156 0x18c23b82cb05ee 0x18c08880490032) (w 0x178a054c0490032 0x10ec10981d50126 0xcd40be845f0966 0x136406f82050a32))) (q (q (w 0x2a426584d50952 0xbdc03180f505ba 0x12415482cb0032 0xc6c25d40a988ee) (w 0x12fa055c0190152 0x110c28780018002 0xbdc028833508aa 0xb2c16e8235096e)) (q (w 0x11dc02484eb0552 0x64054831f0636 0x16f416e40518156 0x12402884eb0552) (w 0x64054831f0636 0x2ae29084b280a3 0x7d424d81dd0a0e 0x3c27582470476))))) (q (q (q (q (w 0x14426584d509b2 0x11dc054831b063e 0x146024801905ee 0x3e400c811100bd) (w 0x12e402880490676 0x48c0d5810880bf 0xfa40ac83c106ba 0x42738241075e)) (q (w 0x110c123823507e6 0x2fc19a84550a1e 0xc7c27584bb0596 0xcec159805f001e) (w 0x640248051056e 0x17c00785bd05ee 0x625c80490032 0xb7401f80d90015))) (q (q (w 0x403182a901ea 0x12ea028c0190092 0x17e00c804900c6 0x8ec01f80330155) (w 0x124028800f048e 0x17c00c8001041e 0x3e10083248003 0x11942b383490061)) (q (w 0x6bc202847b0526 0x129426184c7041a 0x16200cc4c50992 0xf4004814b0a86) (w 0x6c423881fb03b6 0xbdc000801904e6 0xc6192800f065a 0x12dc24b80d70945)))) (q (q (q (w 0xb1c1aa81a48093 0xcb40d8809303a6 0x64018832505aa 0x3e17b800f0002) (w 0xb041a883c50649 0x3c1518461059e 0x12e41048325065a 0x3c1968102801f)) (q (w 0x414030400f864a 0x2442d340198736 0x600084b48063 0x14608e80970a91) (w 0x11c42a5803d0c09 0x3c030c05100bf 0xf742e1400f8002 0x1194282846d08f6))) (q (q (w 0x18e13b838308d6 0xe84119811b06bd 0x2ae0b0845a8153 0x35e15182ad0ae5) (w 0x36625180db0919 0x36e14f83bb003d 0x37e0d683750b35 0x3ae2a5803d08e1)) (q (w 0x40e00080510012 0x1c0ce8351034d 0x1e1fa8103000a 0x6241c3859b0211) (w 0x7b403a80088207 0x40c005801b0a3a 0x6641d7805106ce 0x99419683f30362))))))) (q (q (q (q (q (q (w 0x6c423f410384d6 0x6c07585cd0712 0xc8c135805101ee 0xc8c08180d7065a) (w 0x35c0078007065a 0x2c06a401b8002 0x122c114814b0a86 0x17c23880eb022e)) (q (w 0x35c00d831f0636 0x6e00780010362 0x44400740f78ada 0x37c0f64103865a) (w 0x122c2a482830226 0x40c02f8471012e 0x3c00d800101ee 0xd5416e82c48037))) (q (q (w 0x2540ce85b503ca 0x3d400f80db00b2 0x7e06b81b10bd6 0xcb400f85ed00c9) (w 0x6c4007801b000e 0x25400440018002 0x12ca003c1d3022e 0x3e029805502d6)) (q (w 0x133200dc553068d 0x17d40b6401f8066 0x13c068403387e6 0x12e40b184bc80ab) (w 0x128c25a84bb097e 0x19616d808280b3 0xd02041c2fb05c9 0x29c04140958a8a)))) (q (q (q (w 0xbb405a82f08107 0x29e08c8548812f 0x514094803703fd 0x29c0e381c5000e) (w 0x5140dd40b58212 0x7140e380b5000e 0x4e40fc4007814e 0x72c05381c5000e)) (q (w 0x98a003c1b10232 0x3a430540a784ba 0x35e148828c816b 0x422063c0ad018d) (w 0x2fc25d40db8312 0x3a615f835e81bf 0x11d425b40f587e6 0x12ec03884bf0976))) (q (q (w 0x1c603884ba81ef 0x12ec25b84c10156 0xfec00040ab897e 0x4461f8810387e6) (w 0x62c08781e30201 0x77c0d581ca8203 0x47c08481138232 0xca088c1110af2)) (q (w 0x34c0bb40338232 0x40408441178966 0xca089c4b30226 0xb3428f4033820e) (w 0x93c24b827504e2 0x15e425e81e50766 0x6141f9807901f6 0x18c09a836c81f7))))) (q (q (q (q (w 0x5cc25e81690692 0x130425f80790232 0x44408083f301f6 0xce0198053030a) (w 0x44401982f90981 0x52425981170226 0xce0bc84bb02be 0x14e28d85910711)) (q (w 0x18e084810f0241 0x65200bc01701c5 0x1dc0e9854b06a6 0xa6c0a840778362) (w 0x36425b40e38bca 0x3ee19784f081b3 0x8fa06ac22301a9 0xcb40b24101865a))) (q (q (w 0x89c11280d6820f 0x3ce07984f881af 0xfc1968033007d 0xb8405285828067) (w 0x157425d403f85ce 0x20c2878455021f 0x128c17d84bd049e 0x13d2041c4b90976)) (q (w 0x93c088c36f014a 0x1e429b805700b2 0x12e425d84a305f6 0x12d202cc4650a1e) (w 0x20c02b824f0222 0xe0402c8385097a 0x1154287846507e2 0x12ec25182fb021e)))) (q (q (q (w 0x17e425b40578972 0x15c26082fb0066 0x12e425d84a300d2 0x40c196832f092e) (w 0xe406d836880af 0x24c08c80090ac2 0x2c05483f3033a 0x32c02b4059865a)) (q (w 0xcb407f82af0206 0x1a614a83bd00b2 0x2f405c803501a1 0x40c07f8069006b) (w 0xa541de82af065a 0x1a60ce8059065e 0x178c02d826103d9 0x2407a83f301ca))) (q (q (w 0x12d202dc0a90232 0x1304196801f0306 0x1a402d80bf0966 0x1c40ce80590792) (w 0xcc1e4832d065e 0xa940d8832d0976 0x8bc27782c4803f 0xfcc1f782290776)) (q (w 0x142425b40598206 0x16e25c84b50982 0xcc28d80450399 0xae41ac835f024e) (w 0xf0c19682bb07e6 0xdc03680fe808b 0xeac02b80cf01a2 0x2c081815902b6)))))) (q (q (q (q (q (w 0x15a034c033065a 0x1b619680578016 0x3fc0ae819701ed 0x33c068803d01a6) (w 0xd84081832f00d2 0xcc19684b30016 0x22c061806d0096 0x42408e8009003e)) (q (w 0xd7c08c800b022a 0xcb415c8359053e 0x40c1dd83ef07e6 0x72402c404b808a) (w 0xfcc1c7839106d2 0x16608183f1020a 0x49408a80e903a1 0xfcc1e780590212))) (q (q (w 0x12c1de8045003e 0x1160918568803f 0x5ba025c0370179 0x1661f985330276) (w 0xcb400580930a7d 0x34c06680f880d3 0x22e1a6801e8107 0x144306805300ad)) (q (w 0x6c419781fb065a 0x177409a800e80a7 0x115422184650216 0x12341278279066e) (w 0x3e25c853700e2 0x39c25d804100b5 0x15e0b88189030e 0xfc2007c00f0975)))) (q (q (q (w 0x3bc259405b8af2 0xfe402d8041097e 0x40c25d80df096e 0x70c25a405b865a) (w 0x2a625d84c100e2 0x16e196832f00b6 0x55402e8083001d 0x15c01c81690012)) (q (w 0xee40d9804b07d6 0x15e408c851b00b2 0x40c19783f3069a 0x24c196800b0692) (w 0x424029803300b6 0x13ac099400b803e 0x14e1f780aa801f 0x12cc02983ef0031))) (q (q (w 0x74c2a483b900c6 0x40c19783f3008a 0x7c0458115020a 0xcb4005806901be) (w 0x12cc1dc80528033 0x4b409880390396 0xafc2a6835d06ce 0x1a408a80df0032)) (q (w 0x40c196832f07e6 0xcc00f808b0016 0x70415d83c08017 0x2c0d583870a36) (w 0x7e04780808033 0x2a201ac0350195 0xcc196832f00c2 0x7340e083ef03c2))))) (q (q (q (q (w 0x40c00581ab0576 0xe400c806c8073 0x1d420380a88033 0x641e081c10796) (w 0x2c01981ab03c2 0x125a005c32f065a 0x7541df801983ba 0x3ac0a584708073)) (q (w 0x14ac1da8210808b 0x14e24284810876 0x35a02bc085018d 0x4042a085ff0516) (w 0x1514000405988f2 0x28c0df809e80b7 0xc6c18280b680bb 0x152c03b815707e2))) (q (q (w 0xcb41fa847101d6 0x18e29d800080c3 0x1512034c32f0175 0x11c066406d80ca) (w 0x34c083834480eb 0x12416a832d01b2 0x19404a407781f2 0x3c402c40818656)) (q (w 0x22e01984b680b3 0xf8c21b83d101f9 0x2a61838000812b 0x14e10a80530129) (w 0xb54040800105b1 0x12406c80d3065a 0x38424b408181f2 0x1b416c4095891a)))) (q (q (q (w 0x2ae05e80cc80db 0x26c035407380e6 0x1ee03d83c08137 0x176402780670035) (w 0x113401f401b8056 0xd0201fc24f088a 0x17041f8406785aa 0x2e61878000816f)) (q (w 0xf3202cc32d00b1 0x25425b40bb869a 0x4cc09780a0812b 0x28604282d501da) (w 0x7a036c32b00d9 0xcbc071401f853e 0x2fe14d82f0817b 0xfd2053c023014d))) (q (q (w 0x13242a483530016 0xf3401985430126 0x1c02240c38992 0x132405d84c90186) (w 0x172003c04303de 0x42202ec0910046 0xb0a05dc0850b52 0x236005808d0342)) (q (w 0x9e16b8091004d 0x6e203dc29f00f5 0x16404a40c384f6 0x20406e82d5018f) (w 0x29c27540cf8066 0x3ec06780df01ce 0x1a406e803301a6 0x16ac16b80de80d3)))))))) (q (q (q (q (q (q (w 0x20406e8069082a 0x8c412540698066 0x13c02682290212 0x5600a806a809b) (w 0x29e069800b0379 0x39c1a380d50bb1 0xcc069800b014e 0x17640128014814f)) (q (w 0x29c06f8095068e 0x5601980d30016 0x37c1a3813f0bb1 0x9601980d30016) (w 0xd1c2ec80c5004d 0x27c044804c804f 0x39c011805d0146 0x540128091004e))) (q (q (w 0x23200ac03301a6 0x12406c80910046 0x1401980d3002a 0xc00b80aa802b) (w 0x13c069806b000a 0x1a405c80e701f2 0x39c07c84eb0046 0x5600a82d50066)) (q (w 0x5e02480c701bd 0xd0200ac033002a 0x39c06c82d50bb2 0xcc069800b012a) (w 0xb1a012c015048a 0x8c06f85ff059e 0x2c0098011004a 0x72008c0150066)))) (q (q (q (w 0x2542ff82cf052a 0x4e00a80330016 0x2c00ec0a90681 0x34c009802385aa) (w 0x4c04882d5011a 0x16008800501a6 0xcc005803101bd 0x2740214011800a)) (q (w 0x9a406984e701a2 0x4407c801509d6 0x4e019800501be 0x9a400980fb00e5) (w 0x139c16884eb09e6 0x1406f80f90022 0xcc0698003002a 0xa7405782ee8007))) (q (q (w 0xbcc00440058016 0x3e4001800b000a 0x2cc03140058066 0xcc07c80030012) (w 0x13ac05a4011800a 0x4404780850b56 0x3e406f8005061e 0xb02002c03301ce)) (q (w 0x1ac11c807505d2 0x80c27582290056 0x2c023803b04a2 0x39c07c80df01a6) (w 0xac00740118066 0x214065830f0b56 0xc06980110012 0xcc07380f901be))))) (q (q (q (q (w 0x2cc05780088023 0xcc07c80050022 0x34c03340058006 0x31c002800b060e) (w 0x362008c0050066 0x44019804900da 0x4ac0174011800a 0x202009c06b00de)) (q (w 0x90a00ac03300b2 0x34c04781330142 0x72012c2d50006 0x25406c82d501a6) (w 0x5601980150016 0x1114226807105c1 0xf7c29b826f049e 0x8ac00884b904ea))) (q (q (w 0x4f200ec293002a 0x9ba013c13300fa 0x11c03c84bd007e 0x7426080270012) (w 0x9d40698293056a 0x4425c80e701f2 0x5406f80030456 0x4dc259401d8066)) (q (w 0x2741df81430346 0xd4052804b007a 0x3e400880d30106 0x37c2758269096a) (w 0x9e01980030012 0x12fc1c181750745 0x2ea017c4c1040e 0xbc2b080270ba2)))) (q (q (q (w 0x110c201847d08da 0x34c1378449088a 0x12e425a80f904ea 0x8dc280822b0022) (w 0x7416180e705a2 0x5406f80930016 0xb2200ec5370066 0x1c420240278016)) (q (w 0xa4c25c8079097a 0x130410384bf0982 0x8dc273802707e2 0x13ac13382d101ce) (w 0x44049803301be 0x5406f801d096a 0x2c2ce40278066 0x5401380df005f))) (q (q (w 0xcc25b801d0066 0x760088000802b 0x152013c2d70169 0x34c0138229003a) (w 0x2140058297011e 0x840168132804f 0x9c07382d50142 0x23c001803301a6)) (q (w 0x86019808f00ee 0x440698001068d 0x34c01a4027802a 0x9c07c80210022) (w 0x1fa016c01d0066 0xac084822902b2 0x12c035806f0052 0xb404380890106)))))) (q (q (q (q (q (w 0x39c0048047003a 0xcc069802701f2 0x8400a80110006 0x344025809a803b) (w 0x39c07c80d30106 0x11c00880150002 0x3e400180210012 0xcc00e82d501ce)) (q (w 0x1cc01b8074803b 0xb4c20a804f0026 0x12404a80270a82 0x4400a801d01be) (w 0x46001803301a6 0x2c402380010199 0x7a000c01101a6 0x240da80ad010a))) (q (q (w 0x3e406f80110006 0x1400040138066 0xcc07c801301ce 0x6c00780088003) (w 0x400180d3009e 0x1402b8008800b 0x16008800301a6 0x14004808f00ed)) (q (w 0xd12002c0030066 0x1406c8009004a 0xcc069800b05aa 0xcc00b80010006) (w 0x1620a80748007 0xd1c06482a70bfd 0x8bc2ec400f8152 0x11c002800f0582)))) (q (q (q (w 0x25400880d30162 0xcc04c80490006 0x15ca009c00b0002 0xd1c06485ff055e) (w 0x11c002800f0026 0x26402480950162 0xc000801101a6 0x16400040038066)) (q (w 0x362002c0330102 0xc24b80050046 0x601980d30002 0x9ca001c00b08ed) (w 0x22002c4b30016 0x2600585b1033e 0xc1414d80b70459 0x3040db400f8016))) (q (q (w 0x73a008c3010606 0x6cc03d80bd09fe 0x67c00480970a9a 0x15f400881a9017e) (w 0x26007800b0536 0x192007c00b05b1 0x57c022400b8016 0x9dc07780048023)) (q (w 0x4e04584bf0976 0x2e005805b001d 0x6425182050019 0x1232005c00b00b2) (w 0x12e400585f10186 0x1e4004817d0a6e 0x4c25f84b5096e 0xc00080050066))))) (q (q (q (w 0x22005c1b10013 0xf34004400d8a92 0x4e0288008801f 0x2200ac05f0011) (w 0x44004401780c2 0x1e00380088023 0x2625d810d01e5 0xe40048003097d)) (q (w 0x12dc06f800b000a 0x1400b80108013 0x4c00a84a28023 0x1c1c18053041a) (w 0x12dc0be84bd0022 0x140008003097e 0x1e019800900f2 0xc25f804101dd))) (q (w 0x425b84bb000a 0x341aa800e8003 0x24c1df8011005e 0x4005800705aa) (w 0x3300f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568132 : (runProg 5 (evenMask 217) (s2568132,get4 s2568132 0) p2568132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h15 h39 h59 h79 h94 h95 h115 h124 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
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
  have u60 := (R (R (R Z3979 u15 15) u79 79) u124 124)
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have u91 := (R (R (R Z3964 u15 15) u27 27) u79 79)
  have u107 := (R (R (R Z3970 u15 15) u43 43) u79 79)
  have u121 := (R (R (R Z3978 u15 15) u57 57) u79 79)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1501,Z3337,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z455,Z2052,Z3877,Z455⟩,⟨(R u18 Z891 18),Z2356,(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1197,Z2753,Z1197,Z1197⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1658 u94 94) u128 128),Z3543,(R Z165 u2 2)⟩,⟨Z614,(R u121 Z2109 121),Z3939,Z614⟩,⟨(R u18 Z984 18),Z2376,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1231,(R u127 (R u115 Z2850 115) 127),Z1231,Z1231⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1836 98),Z3651,(R u65 Z239 65)⟩,⟨Z694,(R (R u107 Z2217 107) u123 123),(R (R Z3980 u15 15) u79 79),Z694⟩,⟨Z1058,(R Z2484 u128 128),Z1058,Z1058⟩,⟨(R u82 Z1329 82),(R (R (R u121 Z2961 121) u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1937 98),Z3765,(R (R Z351 u79 79) u103 103)⟩,⟨Z794,(R (R Z2297 u47 47) u61 61),Z4140,Z794⟩,⟨(R (R Z1151 u31 31) u55 55),Z2647,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u91 Z1423 91),(R (R Z3198 u61 61) u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1507,Z3378,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z498,Z2056,Z3895,Z498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2361,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1212,Z2783,Z1212,Z1212⟩⟩,⟨⟨Z184,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3591,Z184⟩,⟨Z637,(R u98 Z2154 98),Z3951,Z637⟩,⟨(R u82 Z1007 82),Z2380,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u91 Z1264 91),(R (R Z2884 u55 55) u64 64),(R u91 Z1264 91),(R u91 Z1264 91)⟩⟩,⟨⟨Z276,(R u98 Z1841 98),Z3688,Z276⟩,⟨Z719,(R (R u107 Z2222 107) u123 123),Z4064,Z719⟩,⟨(R Z1071 u81 81),Z2488,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u91 Z1381 91),(R u121 Z2997 121),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨Z400,(R u98 Z1944 98),Z3806,Z400⟩,⟨Z814,Z2307,Z814,Z814⟩,⟨(R Z1177 u95 95),(R (R Z2699 u114 114) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1432,Z3220,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1628 u31 31) u64 64),Z3488,(R u65 Z116 65)⟩,⟨(R u107 Z547 107),(R Z2060 u103 103),Z3914,(R u107 Z547 107)⟩,⟨(R u115 Z950 115),Z2365,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1218,Z2799,Z1218,Z1218⟩⟩,⟨⟨(R u1 Z205 1),(R u107 Z1781 107),Z3613,(R u1 Z205 1)⟩,⟨Z652,Z2166,Z3960,Z652⟩,⟨(R u82 Z1011 82),Z2435,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2907 u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R Z299 u66 66),Z1887,Z3741,(R Z299 u66 66)⟩,⟨(R Z723 u94 94),(R u107 Z2253 107),Z4075,(R Z723 u94 94)⟩,⟨(R u18 Z1082 18),(R u115 Z2632 115),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R u60 (R u59 Z3073 59) 60),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3829,(R u1 Z423 1)⟩,⟨Z818,(R Z2325 u125 125),Z818,Z818⟩,⟨Z1182,(R (R Z2726 u55 55) u61 61),Z1182,Z1182⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z3227 u94 94) u125 125) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3505,(R u65 Z127 65)⟩,⟨Z565,(R u121 Z2096 121),Z3924,Z565⟩,⟨(R u115 (R u91 Z961 91) 115),Z2370,(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨Z1225,(R u127 Z2834 127),Z1225,Z1225⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1826 98),Z3618,(R u65 Z232 65)⟩,⟨(R Z667 u79 79),(R u107 Z2207 107),(R (R Z3971 u15 15) u79 79),(R Z667 u79 79)⟩,⟨Z1051,(R (R Z2460 u47 47) u64 64),Z1051,Z1051⟩,⟨(R u18 Z1299 18),(R u121 Z2947 121),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1901 u97 97) u103 103),Z3761,(R u39 Z319 39)⟩,⟨Z790,Z2262,Z4129,Z790⟩,⟨(R u82 Z1115 82),(R (R u115 Z2641 115) u123 123),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u60 Z1407 60),(R u60 (R u59 Z3080 59) 60),(R u60 Z1407 60),(R u60 Z1407 60)⟩⟩,⟨⟨(R u65 Z447 65),(R u39 Z2020 39),Z3868,(R u65 Z447 65)⟩,⟨Z823,Z2332,Z823,Z823⟩,⟨Z1189,(R Z2747 u125 125),Z1189,Z1189⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3325,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1502,Z3339,(R u65 Z24 65)⟩,⟨Z459,Z2053,Z3878,Z459⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2357,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1200,Z2755,Z1200,Z1200⟩⟩,⟨⟨Z172,(R u98 Z1735 98),Z3553,Z172⟩,⟨Z616,(R u98 Z2148 98),(R (R Z3940 u15 15) u79 79),Z616⟩,⟨(R u82 Z997 82),Z2377,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1235,(R (R Z2880 u55 55) u64 64),Z1235,Z1235⟩⟩,⟨⟨Z244,(R u98 Z1837 98),Z3680,Z244⟩,⟨Z701,(R (R u107 Z2219 107) u123 123),Z4050,Z701⟩,⟨Z1059,(R Z2485 u128 128),Z1059,Z1059⟩,⟨(R Z1337 u94 94),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩,⟨⟨Z377,(R u98 Z1938 98),Z3774,Z377⟩,⟨Z795,(R (R Z2299 u47 47) u61 61),Z4158,Z795⟩,⟨(R (R Z1153 u31 31) u55 55),(R u60 Z2665 60),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u91 Z1425 91),(R (R Z3199 u61 61) u64 64),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1510,Z3397,(R u1 Z92 1)⟩,⟨(R Z509 u66 66),Z2057,Z3896,(R Z509 u66 66)⟩,⟨Z917,Z2362,Z917,Z917⟩,⟨Z1213,Z2787,Z1213,Z1213⟩⟩,⟨⟨Z185,Z1746,Z3594,Z185⟩,⟨Z638,(R u98 Z2157 98),Z3952,Z638⟩,⟨(R u82 Z1008 82),(R u127 Z2411 127),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2897,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z281,Z1850,Z3733,Z281⟩,⟨(R Z720 u94 94),Z2223,Z4069,(R Z720 u94 94)⟩,⟨(R Z1072 u81 81),(R (R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51) u57 57),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R u121 Z2998 121),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z401,(R u98 Z1948 98),Z3808,Z401⟩,⟨Z815,Z2309,Z815,Z815⟩,⟨(R Z1179 u95 95),(R (R Z2721 u55 55) u61 61),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1437,(R (R Z3224 u125 125) u128 128),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1629 u31 31) u64 64),Z3489,(R u65 Z118 65)⟩,⟨(R u107 (R u91 Z548 91) 107),Z2064,Z3917,(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z951 91),Z2367,(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z1222,(R Z2802 u114 114),Z1222,Z1222⟩⟩,⟨⟨(R u1 Z213 1),(R u115 (R u107 Z1792 107) 115),Z3614,(R u1 Z213 1)⟩,⟨Z653,(R u107 Z2197 107),(R (R Z3963 u15 15) u79 79),Z653⟩,⟨(R u82 Z1012 82),(R (R Z2456 u47 47) u64 64),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2909 u128 128),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z300,Z1898,Z3756,Z300⟩,⟨Z777,(R u107 Z2254 107),Z4078,Z777⟩,⟨(R u82 Z1103 82),(R u115 Z2633 115),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R u60 (R u59 Z3074 59) 60),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3830,(R u65 Z437 65)⟩,⟨Z819,(R Z2326 u125 125),Z819,Z819⟩,⟨Z1184,Z2730,Z1184,Z1184⟩,⟨(R (R Z1470 u31 31) u61 61),(R u127 Z3260 127),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3536,(R u65 Z128 65)⟩,⟨Z606,(R u121 (R u107 Z2102 107) 121),Z3930,Z606⟩,⟨(R u115 Z962 115),Z2371,(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1226,(R u127 (R u115 Z2837 115) 127),Z1226,Z1226⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1827 98),Z3619,(R u65 Z233 65)⟩,⟨(R Z668 u79 79),(R u107 Z2209 107),(R (R Z3972 u15 15) u79 79),(R Z668 u79 79)⟩,⟨Z1052,Z2462,Z1052,Z1052⟩,⟨(R u82 Z1316 82),(R u121 Z2948 121),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z329,(R u34 Z1912 34),Z3762,Z329⟩,⟨Z791,Z2267,Z4132,Z791⟩,⟨(R u82 Z1121 82),(R (R u115 Z2642 115) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u60 Z1412 60),(R u60 (R u59 Z3081 59) 60),(R u60 Z1412 60),(R u60 Z1412 60)⟩⟩,⟨⟨(R u65 Z449 65),(R u39 Z2021 39),Z3873,(R u65 Z449 65)⟩,⟨(R Z825 u79 79),Z2333,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1190,(R Z2748 u125 125),Z1190,Z1190⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3327,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1503,Z3341,(R u65 Z25 65)⟩,⟨Z486,Z2054,Z3879,Z486⟩,⟨(R u82 Z906 82),Z2358,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1210,Z2781,Z1210,Z1210⟩⟩,⟨⟨Z174,(R u98 Z1736 98),Z3560,Z174⟩,⟨Z618,(R u98 Z2151 98),Z3945,Z618⟩,⟨(R u82 Z998 82),Z2378,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R Z2881 u55 55) u64 64),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩⟩,⟨⟨(R Z272 u2 2),(R u98 Z1838 98),Z3682,(R Z272 u2 2)⟩,⟨Z715,(R (R u107 Z2220 107) u123 123),Z4060,Z715⟩,⟨Z1063,(R Z2486 u128 128),Z1063,Z1063⟩,⟨(R u91 Z1370 91),Z2965,(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩,⟨⟨Z378,(R u98 Z1942 98),Z3801,Z378⟩,⟨Z796,(R (R Z2300 u47 47) u61 61),Z796,Z796⟩,⟨(R (R Z1154 u31 31) u55 55),(R u115 Z2679 115),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u91 Z1426 91),(R (R Z3200 u61 61) u64 64),(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1516,Z3399,(R u1 Z100 1)⟩,⟨(R Z510 u66 66),(R Z2058 u103 103),(R (R Z3897 u15 15) u79 79),(R Z510 u66 66)⟩,⟨(R (R (R Z941 u17 17) u27 27) u51 51),Z2363,(R (R (R Z941 u17 17) u27 27) u51 51),(R (R (R Z941 u17 17) u27 27) u51 51)⟩,⟨Z1216,Z2788,Z1216,Z1216⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1770 u33 33) u43 43) u51 51),Z3595,(R Z190 u66 66)⟩,⟨Z650,(R u98 Z2160 98),Z3956,Z650⟩,⟨(R u82 Z1009 82),(R u127 (R u107 Z2414 107) 127),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u121 Z1268 121),Z2901,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z287,Z1852,Z3735,Z287⟩,⟨(R Z721 u94 94),(R u60 Z2242 60),Z4070,(R Z721 u94 94)⟩,⟨(R Z1074 u81 81),(R u121 (R u115 Z2525 115) 121),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R u121 Z3001 121),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨Z402,Z1955,Z3826,Z402⟩,⟨Z816,(R Z2323 u125 125),Z816,Z816⟩,⟨(R Z1180 u95 95),(R (R Z2722 u55 55) u61 61),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z1446 u124 124),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z1446 u124 124),(R Z1446 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1630 u31 31) u64 64),Z3495,(R u65 Z125 65)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u121 (R u107 Z2093 107) 121),Z3918,(R u107 (R u91 Z554 91) 107)⟩,⟨(R u115 (R u91 Z952 91) 115),Z2368,(R u115 (R u91 Z952 91) 115),(R u115 (R u91 Z952 91) 115)⟩,⟨Z1223,(R Z2804 u114 114),Z1223,Z1223⟩⟩,⟨⟨(R u65 Z225 65),Z1799,Z3615,(R u65 Z225 65)⟩,⟨(R Z665 u79 79),(R u107 Z2198 107),(R (R Z3965 u15 15) u79 79),(R Z665 u79 79)⟩,⟨Z1023,(R (R Z2458 u47 47) u64 64),Z1023,Z1023⟩,⟨(R u121 Z1280 121),(R Z2910 u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1899 u97 97) u103 103),Z3758,(R u39 Z310 39)⟩,⟨Z788,(R u107 Z2256 107),Z4124,Z788⟩,⟨(R u82 Z1108 82),(R u115 Z2636 115),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1394,(R u60 (R u59 Z3075 59) 60),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z443 65),Z2011,Z3831,(R u65 Z443 65)⟩,⟨Z820,(R Z2328 u125 125),Z820,Z820⟩,⟨Z1186,Z2733,Z1186,Z1186⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3538,(R u65 Z129 65)⟩,⟨Z607,(R u107 Z2103 107),Z3935,Z607⟩,⟨(R u115 (R u91 Z963 91) 115),Z2374,(R u115 (R u91 Z963 91) 115),(R u115 (R u91 Z963 91) 115)⟩,⟨Z1227,(R u127 Z2841 127),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1828 98),Z3620,(R u65 Z237 65)⟩,⟨(R Z670 u79 79),(R u107 Z2211 107),(R (R Z3976 u15 15) u79 79),(R Z670 u79 79)⟩,⟨Z1053,Z2472,Z1053,Z1053⟩,⟨(R u82 Z1323 82),(R (R (R u121 Z2959 121) u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z332,(R u98 Z1932 98),Z3763,Z332⟩,⟨Z792,(R Z2275 u124 124),Z4136,Z792⟩,⟨(R Z1126 u94 94),(R (R u115 Z2645 115) u123 123),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u60 Z1413 60),(R u60 Z3085 60),(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨(R u65 Z450 65),Z2031,Z3874,(R u65 Z450 65)⟩,⟨(R Z827 u79 79),Z2339,(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1191,(R Z2750 u125 125),Z1191,Z1191⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3328,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1504,Z3352,(R u65 Z28 65)⟩,⟨Z497,Z2055,Z3881,Z497⟩,⟨(R u82 Z910 82),Z2359,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1211,Z2782,Z1211,Z1211⟩⟩,⟨⟨Z176,(R u98 Z1739 98),Z3589,Z176⟩,⟨Z628,(R u98 Z2152 98),Z3946,Z628⟩,⟨(R u82 Z1000 82),Z2379,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u91 Z1262 91),(R (R Z2883 u55 55) u64 64),(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z275,(R u98 Z1839 98),Z3686,Z275⟩,⟨(R Z718 u94 94),(R (R u107 Z2221 107) u123 123),Z4061,(R Z718 u94 94)⟩,⟨(R Z1070 u81 81),(R Z2487 u128 128),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u91 Z1375 91),(R u60 Z2978 60),(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨Z392,(R u98 Z1943 98),Z3803,Z392⟩,⟨Z797,(R (R Z2302 u47 47) u61 61),Z797,Z797⟩,⟨(R Z1176 u95 95),(R u115 Z2680 115),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u91 Z1428 91),(R (R Z3201 u61 61) u64 64),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1606,Z3452,(R u1 Z101 1)⟩,⟨(R u107 Z542 107),(R Z2059 u103 103),Z3908,(R u107 Z542 107)⟩,⟨(R u91 Z948 91),Z2364,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1217,Z2794,Z1217,Z1217⟩⟩,⟨⟨(R Z191 u66 66),(R u115 (R u107 Z1780 107) 115),Z3596,(R Z191 u66 66)⟩,⟨Z651,(R u98 Z2163 98),Z3957,Z651⟩,⟨(R u82 Z1010 82),(R u127 (R u107 Z2420 107) 127),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u91 Z1273 91),(R Z2906 u128 128),(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z288,(R u39 Z1866 39),Z3739,Z288⟩,⟨(R Z722 u94 94),(R u107 Z2250 107),Z4074,(R Z722 u94 94)⟩,⟨Z1076,(R u115 Z2624 115),Z1076,Z1076⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z3017 u114 114) u124 124),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨Z403,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3827,Z403⟩,⟨Z817,Z2324,Z817,Z817⟩,⟨(R Z1181 u95 95),(R (R Z2724 u55 55) u61 61),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1447,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1631 u31 31) u64 64),Z3496,(R u65 Z126 65)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u107 Z2094 107),(R (R Z3919 u15 15) u79 79),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z960 91),Z2369,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z1224,(R Z2805 u114 114),Z1224,Z1224⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1814 34),Z3617,(R u65 Z231 65)⟩,⟨(R Z666 u79 79),(R u107 Z2201 107),(R (R Z3966 u15 15) u79 79),(R Z666 u79 79)⟩,⟨Z1038,(R (R Z2459 u47 47) u64 64),Z1038,Z1038⟩,⟨Z1288,(R u121 Z2946 121),Z1288,Z1288⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1900 u97 97) u103 103),Z3759,(R u39 Z316 39)⟩,⟨Z789,(R u107 Z2258 107),Z4128,Z789⟩,⟨(R u82 Z1109 82),(R u115 Z2639 115),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1406,(R u60 (R u59 Z3079 59) 60),Z1406,Z1406⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z2019 39),Z3866,(R u65 Z446 65)⟩,⟨Z821,Z2329,Z821,Z821⟩,⟨Z1187,Z2736,Z1187,Z1187⟩,⟨(R (R Z1473 u31 31) u61 61),Z3317,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1657 u95 95) u128 128),Z3542,(R u65 Z130 65)⟩,⟨Z613,(R u121 (R u107 Z2106 107) 121),Z3936,Z613⟩,⟨(R u18 Z973 18),Z2375,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1228,(R u127 (R u115 Z2843 115) 127),Z1228,Z1228⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1829 98),Z3642,(R u65 Z238 65)⟩,⟨Z671,(R u107 Z2214 107),(R (R Z3977 u15 15) u79 79),Z671⟩,⟨Z1057,(R Z2482 u128 128),Z1057,Z1057⟩,⟨(R u82 Z1328 82),(R (R (R u121 Z2960 121) u123 123) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1936 98),Z3764,(R (R Z350 u79 79) u103 103)⟩,⟨Z793,Z2276,Z4137,Z793⟩,⟨Z1129,(R (R u115 Z2646 115) u123 123),Z1129,Z1129⟩,⟨(R u91 Z1421 91),Z3177,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u65 Z452 65),Z2051,Z3875,(R u65 Z452 65)⟩,⟨(R Z828 u79 79),Z2345,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1192,(R Z2752 u125 125),Z1192,Z1192⟩,⟨(R (R Z1499 u95 95) u125 125),Z3335,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568132 ok2568132)
