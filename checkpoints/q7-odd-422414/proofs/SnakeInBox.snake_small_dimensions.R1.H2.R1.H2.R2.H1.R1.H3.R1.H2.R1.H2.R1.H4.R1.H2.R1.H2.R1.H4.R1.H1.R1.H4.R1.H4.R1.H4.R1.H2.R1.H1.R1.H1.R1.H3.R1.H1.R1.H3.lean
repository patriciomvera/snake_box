import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2576210 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 133057014022256) (lf 548875) (lf 548875)) (lf 12550791339) (lf 1540278906820018198) (lf 3309875)) (node (lf 11745222795) (lf 133603213615283) (lf 139103053652125) (lf 100065222246416)) (node (lf 6789122479188201341064) (lf 4094124083) (lf 15906660555) (lf 15033720928)) (node (lf 123708011454621) (lf 598025) (lf 139104664330421) (lf 13825065027))) (node (node (lf 10134560903) (lf 1360112928808026126) (lf 66526963769431) (lf 3293509)) (node (lf 3422724115) (lf 12416622771) (lf 123709890961569) (lf 10939990040)) (node (lf 121506840682651) (lf 1581121) (lf 15906480301) (lf 11677679662)) (node (lf 1384611) (lf 1695823) (lf 1024115) (lf 16643981379))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 123709622493337) (lf 3514795)) (node (lf 954862087519248530) (lf 101167352135830) (lf 1892455) (lf 138548666662936)) (node (lf 87971266216078) (lf 1630403) (lf 1974385) (lf 15369420854)) (node (lf 96218610196615) (lf 7584096335) (lf 16980476124) (lf 126458199326806))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 68725987057755) (lf 3539313)) (node (lf 118209782161559) (lf 136902151184567) (lf 66528037642281) (lf 136349911810076)) (node (lf 53330676293649) (lf 56630687948871) (lf 134706483716275) (lf 133053390143546)) (node (lf 12416524455) (lf 6241820693) (lf 3375385) (lf 131956428636256)))) (node (node (node (node (lf 1204359) (lf 138554706460786) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 122610110881943) (lf 3473719)) (node (lf 113811198697607) (lf 133602945163411) (lf 1135030266232406172) (lf 13087408144)) (node (lf 7969822190145161576584) (lf 12550815898) (lf 15235375275) (lf 16107462768)) (node (lf 123708011454609) (lf 14564270217) (lf 2039929) (lf 737347))) (node (node (lf 11208351879) (lf 792729753094504590) (lf 66526963769429) (lf 3457359)) (node (lf 12013707411) (lf 16443187381) (lf 123709958062240) (lf 105563317338136)) (node (lf 720662262378037388) (lf 1441187618913386528) (lf 139104127393965) (lf 131953073193006)) (node (lf 1482921) (lf 122609439694991) (lf 942139) (lf 117661569302606))) (node (node (lf 9597722763) (lf 97318524526737) (lf 136904298930329) (lf 3342691)) (node (lf 47830433718279) (lf 35737953558581) (lf 1612345298024710182) (lf 102265050841116)) (node (lf 122056529330318) (lf 11953940565911115726914) (lf 132507057856689) (lf 136351656640566)) (node (lf 127004935774343) (lf 6510157841) (lf 3162371) (lf 138552827412566))) (node (node (lf 43433863553039) (lf 8855301943827497320616) (lf 68725718605853) (lf 3375481)) (node (lf 12282159239) (lf 106115288703129) (lf 132506789404841) (lf 12483584058)) (node (lf 15100813469) (lf 113812943986823) (lf 134156727894194) (lf 13087801408)) (node (lf 11879653513) (lf 16443416787) (lf 3260709) (lf 15436914790)))) (node (node (node (lf 1335435) (lf 15906218155) (lf 8191327264458147414166) (lf 3350935)) (node (lf 2214731791) (lf 8929061900174174208146) (lf 1843423) (lf 123154966773776)) (node (lf 10537361547) (lf 35738222026805) (lf 129757540335786) (lf 16912769148)) (node (lf 417827) (lf 927853687049044106) (lf 1693419987324829752) (lf 827459))) (node (node (lf 13356032135) (lf 1071952929991475342) (lf 119311441764505) (lf 3473751)) (node (lf 12013756563) (lf 1396146674501828646) (lf 8929260084949279064226) (lf 117657945423896)) (node (lf 10805797007) (lf 12953518240) (lf 16175194319) (lf 102266795671606)) (node (lf 1876149) (lf 1071970524325265550) (lf 8389566557) (lf 126457662455886))) (node (node (lf 13624270987) (lf 132503030849705) (lf 9150562459341049888920) (lf 3506535)) (node (lf 10268893331) (lf 66524279136281) (lf 1071984270166999206) (lf 113260167282716)) (node (lf 35736342732825) (lf 1679561) (lf 132507124957360) (lf 13087752250)) (node (lf 127005875298439) (lf 63228026216531) (lf 3326211) (lf 15435874394))) (node (node (lf 9731956875) (lf 8855301943827363070096) (lf 53332555702301) (lf 3506553)) (node (lf 7896026202252887867526) (lf 136902151184553) (lf 136905372803241) (lf 1335363)) (node (lf 12953329809) (lf 118211393151111) (lf 112434676543674628493180980) (lf 123158187999296)) (node (lf 1400875) (lf 14564368533) (lf 3162411) (lf 16242221170)))) (node (node (node (lf 873787397950750854) (lf 1433647) (lf 1777753) (lf 3506497)) (node (lf 792713258540826760) (lf 7852171315) (lf 1843297) (lf 133050571571216)) (node (lf 12550627475) (lf 35738221912093) (lf 16175177933) (lf 11677491246)) (node (lf 1466531) (lf 13758980237) (lf 136905574121688) (lf 16107044931))) (node (node (lf 92919001325703) (lf 62125695688745) (lf 136903762043081) (lf 3318163)) (node (lf 99516339626131) (lf 101717107957911) (lf 1876195) (lf 126454038577176)) (node (lf 10403111055) (lf 581699) (lf 1958063) (lf 113261912113206)) (node (lf 30239724199943) (lf 6510207053) (lf 139104664527069) (lf 138552290541646))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 12765561280206010400794) (lf 3375473)) (node (lf 12282175639) (lf 101717107974297) (lf 1908841) (lf 15369207836)) (node (lf 53330676293661) (lf 1876173) (lf 7852679219) (lf 123157785346106)) (node (lf 8486322021408760414342) (lf 133605092909203) (lf 3514795) (lf 16912449626))) (node (node (lf 113809185431687) (lf 102816619602099) (lf 139103322218701) (lf 83572547584016)) (node (lf 84628054252200188107210760) (lf 9150449853405433594024) (lf 9150634525732254580904) (lf 14362632278)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 139104664576213) (lf 131954281152576)) (node (lf 11745468587) (lf 1761367) (lf 3457327) (lf 131956831289446))))) (node (node (node (node (node (lf 548883) (lf 136355548954736) (lf 548883) (lf 548883)) (lf 11745452171) (lf 122610110882003) (lf 3326259)) (node (lf 13892706443) (lf 133602810945683) (lf 1135030266232471756) (lf 102264245534736)) (node (lf 7969714099905612644488) (lf 3959840811) (lf 15906660523) (lf 1876131)) (node (lf 106113677861009) (lf 14564270279) (lf 9298276040563618513076) (lf 13826023502))) (node (node (lf 11208302727) (lf 97318524510375) (lf 53332287348761) (lf 3342661)) (node (lf 3422740499) (lf 12148170901) (lf 123709958095064) (lf 95667712540696)) (node (lf 86322065875085) (lf 35738222010417) (lf 139104396091597) (lf 123156980039726)) (node (lf 1417379) (lf 5302181903) (lf 1024091) (lf 16644595832))) (node (node (lf 900812294115631238) (lf 62126769446953) (lf 136903762026649) (lf 3539297)) (node (lf 1237015) (lf 101167352037526) (lf 1612345848116297798) (lf 10940022812)) (node (lf 999887088542466190) (lf 1663171) (lf 1657386792527921200) (lf 126456051843126)) (node (lf 127005338443943) (lf 6510206993) (lf 139104597410012) (lf 131955757547606))) (node (node (lf 1171471) (lf 132503030800529) (lf 53332555816989) (lf 3309941)) (node (lf 12282159251) (lf 101717107875993) (lf 108807751488355205353373736) (lf 138548935098396)) (node (lf 10805813401) (lf 98530627489893313900199942) (lf 134706483585203) (lf 136351925076026)) (node (lf 11342766217) (lf 7852433429) (lf 3424537) (lf 133055940280416)))) (node (node (node (node (lf 1335431) (lf 138555109113976) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 119311441649815) (lf 3506487)) (node (lf 13892968591) (lf 133603213598867) (lf 1135028616360984732) (lf 113259361976336)) (node (lf 7969822190145161560200) (lf 12550750362) (lf 130857723248842) (lf 16241680498)) (node (lf 8265006124671490523280) (lf 15638012041) (lf 1693419988130267224) (lf 1597530))) (node (node (lf 13355835527) (lf 1071953480082866342) (lf 66526963769369) (lf 3490127)) (node (lf 10403111059) (lf 16443154581) (lf 1859683) (lf 10201096216)) (node (lf 990879889489084564) (lf 1441187618644951072) (lf 9298240007367613317292) (lf 133052584837166)) (node (lf 1876137) (lf 131405532684431) (lf 745531) (lf 13825163342))) (node (node (lf 10403029131) (lf 132503030849709) (lf 136903761928345) (lf 3359079)) (node (lf 47832447000599) (lf 35737953558569) (lf 128108608413863) (lf 105563585773596)) (node (lf 122056126677134) (lf 1646787) (lf 132507124990184) (lf 138550679928886)) (node (lf 100617059360903) (lf 7584096273) (lf 3227907) (lf 15033172058))) (node (node (lf 43433863536651) (lf 8855234388183685070992) (lf 68725987057749) (lf 3424633)) (node (lf 14429642887) (lf 136902151184565) (lf 136904835915977) (lf 12885426211)) (node (lf 10805780625) (lf 127008023060679) (lf 134156727763122) (lf 113262583201856)) (node (lf 15637815465) (lf 14295916693) (lf 3309861) (lf 16107044965)))) (node (node (node (lf 1597579) (lf 15906250925) (lf 999917878962176150) (lf 3375425)) (node (lf 97316511015053) (lf 1482805) (lf 14967038159) (lf 15369109520)) (node (lf 12550643867) (lf 35738222026797) (lf 130857051963562) (lf 100067235512366)) (node (lf 811043) (lf 1679437) (lf 136905641238713) (lf 1876163))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 123709622509769) (lf 3490135)) (node (lf 14161240211) (lf 1396146674501828630) (lf 827491) (lf 10201284632)) (node (lf 14966595739) (lf 12953452704) (lf 16175194287) (lf 105565330604086)) (node (lf 1026919682631073954) (lf 1071978770998050958) (lf 8389566525) (lf 131955220676686))) (node (node (lf 11476885643) (lf 106114751783057) (lf 9150593986187708924056) (lf 3539303)) (node (lf 100615582834835) (lf 35737953542169) (lf 8781695141208057757862) (lf 117658213859356)) (node (lf 53328528777241) (lf 1745097) (lf 132506990739632) (lf 113262180548666)) (node (lf 6715398561535624495238) (lf 50033618214931) (lf 3350935) (lf 16107044954))) (node (node (lf 113809185431691) (lf 1466419) (lf 68725987057693) (lf 3539321)) (node (lf 1253401) (lf 136902151184537) (lf 132506789159081) (lf 1597603)) (node (lf 15100813457) (lf 127007486173319) (lf 139104933028083) (lf 12885729344)) (node (lf 10994520700901422022666) (lf 16443482325) (lf 3309867) (lf 16643981413)))) (node (node (node (lf 1543626759) (lf 1360113478899417126) (lf 53332287348821) (lf 3522881)) (node (lf 792721505079378060) (lf 4094074901) (lf 6510288929) (lf 136349106503696)) (node (lf 12550627467) (lf 68723839311917) (lf 16175177901) (lf 13087653934)) (node (lf 1859747) (lf 15906611405) (lf 136905574121656) (lf 16107724912))) (node (node (lf 110511187370119) (lf 35737416622097) (lf 119311441666201) (lf 3375457)) (node (lf 99516339658901) (lf 100617327796375) (lf 1908965) (lf 131951596797976)) (node (lf 14966546583) (lf 614467) (lf 16040911055) (lf 117659958689846)) (node (lf 56628540203047) (lf 7583948877) (lf 139104597410012) (lf 14362034262))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 1810525) (lf 3441009)) (node (lf 14429659287) (lf 136901614297269) (lf 66528037642343) (lf 126454307012636)) (node (lf 35736342700049) (lf 1876181) (lf 7718330419) (lf 15369453626)) (node (lf 1384489) (lf 963886882651390098) (lf 3547567) (lf 15033213024))) (node (node (lf 11745239183) (lf 100617462112403) (lf 123709890863261) (lf 85771570872336)) (node (lf 101715631349911) (lf 9150418326558640242840) (lf 9150666052578913616040) (lf 737315)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 139104664576181) (lf 133053792796736)) (node (lf 102815948431499) (lf 1540279456911474758) (lf 3506479) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554572243056) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550758539) (lf 119311441748167) (lf 3359031)) (node (lf 11745222791) (lf 102816619585683) (lf 1008927826794610844) (lf 105562780467216)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 15906463915) (lf 15436374118)) (node (lf 123705863905425) (lf 15638012103) (lf 9150688575524852891828) (lf 14362001475))) (node (node (lf 13355786375) (lf 97318524477583) (lf 66526426882121) (lf 3162439)) (node (lf 10134659219) (lf 16443154611) (lf 1013431976714764448) (lf 100065759117336)) (node (lf 121506572230805) (lf 1441187618913452080) (lf 139104396091565) (lf 15369355310)) (node (lf 1482915) (lf 43435743043599) (lf 1024059) (lf 16912449603))) (node (node (lf 900812294652502150) (lf 62126769446929) (lf 136904298930377) (lf 3162467)) (node (lf 30238247673875) (lf 100617260679318) (lf 1612345848116297766) (lf 95667980976156)) (node (lf 122056529363094) (lf 1728707) (lf 132507192107185) (lf 131953610063926)) (node (lf 100616656707719) (lf 7583948817) (lf 1958111) (lf 133055269191766))) (node (node (lf 25839664226315) (lf 132504104607889) (lf 51133398294557) (lf 3342709)) (node (lf 14429642899) (lf 136901614297257) (lf 136905372803303) (lf 11678277678)) (node (lf 10805813393) (lf 118211393167559) (lf 133605898215603) (lf 138550948364346)) (node (lf 15637749927) (lf 14564368595) (lf 3522841) (lf 136354475212896)))) (node (node (node (lf 1597575) (lf 11879686315) (lf 118211661586583) (lf 3522871)) (node (lf 7600842263877932630150) (lf 6863008549520194945170) (lf 15101321431) (lf 117657408552976)) (node (lf 1269787) (lf 102816283967642) (lf 130857723248810) (lf 16643981347)) (node (lf 319523) (lf 13893214411) (lf 1693419988130267192) (lf 15033172035))) (node (node (lf 11208417415) (lf 1071953480082866318) (lf 123709622509781) (lf 3359063)) (node (lf 12013723795) (lf 1098979476296319124) (lf 13060808269526108487714) (lf 13087473688)) (node (lf 990879889489084556) (lf 106115288670369) (lf 1974511) (lf 136351119769646)) (node (lf 1482925) (lf 1071978770998051014) (lf 2072701) (lf 123159127523406))) (node (node (lf 10403045515) (lf 106114751783081) (lf 9150593986187843240136) (lf 3424615)) (node (lf 47832446984211) (lf 35737953558553) (lf 131407143526567) (lf 10469531676)) (node (lf 1318945) (lf 1679555) (lf 1085498367919587504) (lf 105565599039546)) (node (lf 127005875364007) (lf 1728595) (lf 3285391) (lf 827482))) (node (node (lf 43433863536647) (lf 8855301943827497320592) (lf 53332555767837) (lf 3449251)) (node (lf 14429905047) (lf 136901614280857) (lf 136904835915945) (lf 12886237248)) (node (lf 12953329817) (lf 118210990497927) (lf 133605831098546) (lf 117660629778496)) (node (lf 15637881001) (lf 14832836821) (lf 3326245) (lf 16108003440)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 999917878962077846) (lf 3440961)) (node (lf 6493974569610265067656) (lf 4094074931) (lf 1827031) (lf 126453501706256)) (node (lf 102814874558611) (lf 35738222026781) (lf 1941613) (lf 102266258800686)) (node (lf 1368227) (lf 14832738507) (lf 136905641107641) (lf 15435874371))) (node (node (lf 9740205152083120300038) (lf 35737416622125) (lf 136904298930391) (lf 3539287)) (node (lf 14161436819) (lf 1396146674501730326) (lf 860261) (lf 123155503644696)) (node (lf 14966595735) (lf 106115221553312) (lf 1958119) (lf 12214362166)) (node (lf 1368103) (lf 1071978770998018190) (lf 8389369917) (lf 133054732320846))) (node (node (lf 13624369291) (lf 132504104607919) (lf 6241869907) (lf 3309929)) (node (lf 118207768879251) (lf 66524816023577) (lf 1071984270166769830) (lf 10469720092)) (node (lf 35736342732817) (lf 1876169) (lf 1990771) (lf 117660227125306)) (node (lf 8486322024707362447522) (lf 133605092925651) (lf 3449251) (lf 16241279066))) (node (node (lf 9731956871) (lf 32439284424723) (lf 139103322218709) (lf 3187075)) (node (lf 48930482233367) (lf 136901614182553) (lf 136904835670185) (lf 13825761358)) (node (lf 15101075617) (lf 127008023044231) (lf 136905641320661) (lf 15369502784)) (node (lf 102816082665643) (lf 14832803989) (lf 3359023) (lf 16644874360)))) (node (node (node (lf 4765048839) (lf 1360113478899417102) (lf 66526426882133) (lf 3547567)) (node (lf 792721505079378056) (lf 7852236853) (lf 1585320401323098144) (lf 138548129792016)) (node (lf 837755303000948874) (lf 68723839311901) (lf 16980484301) (lf 113261375242286)) (node (lf 434221) (lf 14832738445) (lf 136905573990584) (lf 16241279043))) (node (node (lf 92919001391241) (lf 62126769446959) (lf 136903762043033) (lf 3440993)) (node (lf 117110136316053) (lf 828762948696850582) (lf 1941733) (lf 133051108442136)) (node (lf 14966546575) (lf 680003) (lf 16040911023) (lf 12214550582)) (node (lf 88858040197222780681601030) (lf 6510207049) (lf 16980541676) (lf 123159664394326))) (node (node (lf 918820095555379338) (lf 132503030833297) (lf 53332555817045) (lf 3457393)) (node (lf 100615582834823) (lf 106115288719529) (lf 66527500755017) (lf 131951865233436)) (node (lf 53328528744465) (lf 1026937276964864194) (lf 7718199347) (lf 126456320278586)) (node (lf 7046766631) (lf 1089987672217763986) (lf 3260681) (lf 15369764960))) (node (node (lf 13892722831) (lf 133602945179827) (lf 139103322218653) (lf 10939924496)) (node (lf 119307817394327) (lf 9150449853405299277976) (lf 16040960227) (lf 1335386)) (node (lf 106113677893777) (lf 8486466154191170060422) (lf 139104933028053) (lf 136352327729216)) (node (lf 12550774955) (lf 1540279456911474710) (lf 3522863) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 136355683172466) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 119311441748119) (lf 3424567)) (node (lf 13892706439) (lf 133603213631667) (lf 1135030266232471708) (lf 9664225296)) (node (lf 7969822186296669536392) (lf 12550815914) (lf 16040878251) (lf 16107044899)) (node (lf 123708011454617) (lf 15638143177) (lf 9298276040562678857908) (lf 14362894422))) (node (node (lf 10134610055) (lf 131403519221903) (lf 66526426882073) (lf 3440975)) (node (lf 10403094675) (lf 12416622741) (lf 123709958095008) (lf 102264782405656)) (node (lf 121506572230797) (lf 1441187618913452064) (lf 132507057627309) (lf 126455514972206)) (node (lf 1417385) (lf 1504245711217672206) (lf 942171) (lf 16913031292))) (node (node (lf 2885804043) (lf 106114751783085) (lf 123709622395033) (lf 3309923)) (node (lf 30238247673863) (lf 1515577) (lf 1612345848116068390) (lf 100066027552796)) (node (lf 122056529363086) (lf 1859779) (lf 132507192074417) (lf 133053121708086)) (node (lf 127005875314855) (lf 7584096333) (lf 1949918) (lf 136353804124246))) (node (node (lf 25839664226311) (lf 7084346957107568115856) (lf 51133398229021) (lf 3252619)) (node (lf 118209782145171) (lf 136901614297241) (lf 132506789404873) (lf 12215148598)) (node (lf 12953329821) (lf 127007486189767) (lf 134156727894226) (lf 12885450816)) (node (lf 12416589993) (lf 14832804051) (lf 3178789) (lf 138553498501216)))) (node (node (node (lf 1204363) (lf 11611234445) (lf 999917878962176198) (lf 3277117)) (node (lf 1187857) (lf 8929043885775664726162) (lf 15101321423) (lf 9664413712)) (node (lf 10537361555) (lf 102816283967642) (lf 130857723052202) (lf 16644333688)) (node (lf 352291) (lf 13893197963) (lf 1693419988130136120) (lf 15033983072))) (node (node (lf 13355901063) (lf 1071953480082833550) (lf 136903762043093) (lf 3424599)) (node (lf 14161207443) (lf 1499191) (lf 16309346531) (lf 113259898847256)) (node (lf 10805797015) (lf 12953518256) (lf 16175194343) (lf 138550143057966)) (node (lf 1876141) (lf 999912930287337614) (lf 8389566573) (lf 15369617486))) (node (node (lf 11476787339) (lf 97318524493969) (lf 8265118743802991411352) (lf 3457383)) (node (lf 47832446984199) (lf 66524816023607) (lf 1071984270166999238) (lf 13087506460)) (node (lf 18143888220177) (lf 1745091) (lf 132507124990128) (lf 12482797626)) (node (lf 127005338427527) (lf 50033618231379) (lf 3293443) (lf 1876058))) (node (node (lf 9961593089371192508422) (lf 8855301943827497287824) (lf 68725987057741) (lf 3473785)) (node (lf 118209782145159) (lf 106115288604825) (lf 136905372803273) (lf 548899)) (node (lf 15100813465) (lf 127008023109831) (lf 2007157) (lf 12885639232)) (node (lf 15637749897) (lf 16443449557) (lf 3326247) (lf 16241279077)))) (node (node (node (lf 1597587) (lf 1062946280693907596) (lf 999917328870719638) (lf 3473729)) (node (lf 720655664502898824) (lf 3557187605) (lf 1827023) (lf 131951059927056)) (node (lf 102814874558603) (lf 35738221977629) (lf 16980517101) (lf 105564793733166)) (node (lf 1400995) (lf 15906480331) (lf 136904835801273) (lf 15436636262))) (node (node (lf 84122371432583) (lf 35737416622121) (lf 123709622509721) (lf 3359067)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 958565) (lf 15369175064)) (node (lf 14966595727) (lf 1597507) (lf 1958095) (lf 13087719478)) (node (lf 30239724216359) (lf 8781650092016033906830) (lf 68727329366077) (lf 136353267253326))) (node (node (lf 13624500363) (lf 132503030849681) (lf 6107586635) (lf 3285391)) (node (lf 10268893319) (lf 106115288719541) (lf 1071983720075411622) (lf 123155772080156)) (node (lf 53328528777233) (lf 1745101) (lf 7852679267) (lf 12482986042)) (node (lf 8486285992611741450374) (lf 133604958691475) (lf 3482023) (lf 16643981402))) (node (node (lf 96216999387271) (lf 92487031319405306755432466) (lf 123709890928797) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 7084382990303170461848) (lf 8855486620552901755048) (lf 14362001443)) (node (lf 88521223381137) (lf 8486466157489772093634) (lf 136905641320629) (lf 126456722931776)) (node (lf 96218878664843) (lf 16443416725) (lf 3440943) (lf 16913309820)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 53332287348809) (lf 3178821)) (node (lf 792721505079361672) (lf 7852171285) (lf 123710025212065) (lf 85772107743256)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 16980484269) (lf 117659421818926)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 136904768684216) (lf 16241942642))) (node (node (lf 110511187435657) (lf 62125695688721) (lf 136904298930389) (lf 3490145)) (node (lf 954862087250813074) (lf 101167352135846) (lf 2007269) (lf 136349643374616)) (node (lf 14966513807) (lf 811075) (lf 16040714415) (lf 123157516910646)) (node (lf 100617059377319) (lf 7583948873) (lf 16980541660) (lf 15369683030))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 53332555817037) (lf 3482023)) (node (lf 118207768879239) (lf 106115288719513) (lf 66528037642313) (lf 133051376877596)) (node (lf 53330676293657) (lf 1630279) (lf 134706483716307) (lf 131953878499386)) (node (lf 11879653543) (lf 7852499029) (lf 3244303) (lf 126458870415456))) (node (node (lf 113811198713999) (lf 102816485367955) (lf 139103053717661) (lf 95667175669776)) (node (lf 119309428007063) (lf 1531963) (lf 16040960171) (lf 15033172003)) (node (lf 123705863938193) (lf 729161) (lf 139104933028021) (lf 138551351017536)) (node (lf 102816082649227) (lf 1540279456911376406) (lf 3277107) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203611f82450e2d 0x203433f823d0d09 0x203e1e087b6901b 0x192a408c8030fca) (w 0x205630988138cee 0x193440bc66d0bed 0x206e02783b29033 0x20763ef84db0fc9)) (q (w 0x1aea40fc6770c25 0x208640187e10856 0x193c2c685d70cdd 0x186e2ed861a8cdf) (w 0x19b433548238656 0x1634413c615104b 0x196a415c32b1053 0xed232dc66b0cda))) (q (q (w 0x12bc267482d804e 0x10ee21d835c905f 0x18f2418c6770be9 0x19ae33588338cda) (w 0x19a241ac4db0b15 0x19dc31d48378cee 0x20ee40986689073 0x20f63fc83cb0d29)) (q (w 0x67c31086390bd5 0x175c327483f8692 0xb140f082c09083 0x17d640f85f49087) (w 0x131240fc8370c09 0xd1c285466f8cde 0xd7c1d648378686 0x211e1b783ac908b)))) (q (q (q (w 0x1962424c1e509f5 0xe341d9484b8cee 0x213e03c83b4909b 0x86a428c2010461) (w 0xf2c34d48538376 0x3740e582c290ab 0x21661e587d290af 0x1b7242dc23d0655)) (q (w 0x1b5242ec7d308c6 0x6d4162485f862a 0xf2c34248618992 0x219606f841490c7) (w 0x219e0cc828b0031 0x52a434c1730291 0xb3c158486b81da 0x21be154858690db))) (q (q (w 0x8e611c84e10a85 0x150a270c84b0c95 0xa32325c5910cb6 0x8442de484b8542) (w 0x12440ba814890e3 0x21d628b854a90e7 0x15aa43bc5170a1d 0x145c28548798ae6)) (q (w 0x21f617481b290f7 0x52243fc4470951 0x22c0a3488181b6 0x1e1c37c80189107) (w 0x18fe320863e910b 0x197c31448878c32 0x18ae320862a8c53 0x18da2eac5d50c0d))))) (q (q (q (q (w 0x168c3b246378cee 0x62444c7570cbf 0x45c37ec78b0dfa 0x62445c757022a) (w 0x62446c7110f4e 0x62376c7690dda 0x62380c7010f1e 0x444374c7510dd2)) (q (w 0x11e4253488f821e 0x12a4223844106ba 0x11d41ae4891891e 0x84c199489388f2) (w 0xbbc43e48958b82 0x10ee218843a90fb 0x1eaa44bc1cd0455 0x17e244cc6fd0106))) (q (q (w 0x185c10f85f98bae 0x227625f85bc9137 0x1c0c00c489f897a 0x19dc302470386ba) (w 0x228e413858e9143 0xad4452c8a10c25 0x17662ec860a914f 0x22a625e84bf0b75)) (q (w 0x18b2455c66d0c5d 0x22be33488ad8cee 0x22c639b86e70031 0xcca2edc5db0bf9) (w 0xb3c3e345fd848e 0xb12459c76d0e76 0x10843a448b5839a 0x6ca45bc73f0e76)))) (q (q (q (w 0xb3c3f248b983ca 0x51a45dc73f0ee2 0x6245ec11b0106 0x22f400c48bf8236) (w 0x1b9e39b86e70e72 0x17a413b85cd0bfd 0x1efc37c81b28b9b 0x230e30f83489183)) (q (w 0x23160cb8199060d 0x21f6462889f10f9 0x1c463fb87110365 0x231617482ef10fa) (w 0x174e0cf85d30bd9 0xffa2f6c04d0461 0x3440a2462d8c5a 0x1672464c119118f))) (q (q (w 0x12342e348cb8ae6 0x1be43c388be919b 0x12fc2bb88b88df3 0x22e60ca859d0b3e) (w 0x22fe25c84bf0ad1 0x233e1848053060d 0x1bb2468c8870651 0x66416248d38106)) (q (w 0x46437e48d5832a 0x80411548d78236 0x234e469876a91b3 0x236e1a08345082d) (w 0xcba46ec2010a1d 0x15cc2b448df84aa 0x238e257850c91c3 0x1662472c48f0b8d)))))) (q (q (q (q (q (w 0x210431848e78ae6 0x181e40b860691d3 0xcc240bc25b0665 0xd041be48eb830e) (w 0x23b60e6823086fb 0x23be1a0834709ad 0x17140ff85ed0615 0x1b9438d80188bdb)) (q (w 0x236c46a80188dcb 0xfd409280c091ab 0x1bd400c4125814e 0xa8c06046f58f06) (w 0x12e425f856691e3 0x75e0ca81d691e7 0x166a47ac1e50aa1 0xb0247bc4bb097e))) (q (q (w 0x154247cc0d3050a 0x175c32e48fb870e 0x23fe02a850e91fb 0x1b5c3f384690f95) (w 0x24061b983b488d3 0xbea481c4d90aa1 0xcaa482c1a7035a 0xdc41da49078476)) (q (w 0x36c0b181449213 0x24360f081d49217 0x243e1a083450821 0x1f4c488c3cb0d1d) (w 0xd041a183ac9227 0x1cf40dd87d0922b 0x24661398306922f 0xbc1da491b83e2)))) (q (q (q (w 0x247e1508308923b 0x179c2e4c6750b91 0x1a0a490c19f000a 0x1a3a491c75300fa) (w 0x249e46b892580ea 0xca2494c3f10181 0xed2495c21d0bea 0x207c2c8492d8062)) (q (w 0x24b4118492f856a 0xb3416786be925b 0x7560ca81d49263 0x163a499c261065d) (w 0x6ec264493585a2 0x66c25c84b0926f 0x24e604381488963 0x144a49dc5d70c11))) (q (q (w 0x144a49ec05300aa 0x1a2a49fc04f00a2 0x229443649418796 0xb3c19549438656) (w 0x251e1e587b2928b 0x185a4a4c5170a19 0x80411645d78bae 0xcac2eb865c9297)) (q (w 0x19762b785be8baf 0x1e8a4a6c5170b75 0x1a324a7c769059e 0x25043d949518796) (w 0x229415949418f5a 0x197622d865c914b 0x193a4a9c1df0459 0x139c2a5464f9276))))) (q (q (q (q (w 0x25560dd82b09277 0x17024abc2330aa1 0x15bc2c7495987e6 0x257606586b492b7) (w 0x27a4afc1750289 0x15443bc49618712 0x1ca411d869692c7 0x259e10c823d12cb)) (q (w 0x19624b2c80d12c9 0xb443be4969915a 0x1936336864c92d7 0x25b629d836f076d) (w 0x105a423c53b108d 0xd724b7c02d0062 0x21c469497187da 0xf1434248d38ed6))) (q (q (w 0x5cc4bac77912e7 0x153c0f584f892ef 0x10cc1ae49798a96 0x5a4253497b885a) (w 0x25fe222835c92fb 0xd724c0c1a705f9 0x109c2c7498387ce 0x9bc0d3826c930b)) (q (w 0x9be450865884db 0x193e263864f0569 0x16642ce81ed09ed 0x26260f5859e930f) (w 0xede29f808b076d 0x262e16081e103ad 0x514058898d858a 0x1a8400c498f81c6)))) (q (q (q (w 0x10d425446a18d5a 0x6b413583329323 0x11404b49938352 0x2656038809b04be) (w 0xd2400285c90c3d 0x6860d080188b93 0xbea113c2270665 0x187e199833103ce)) (q (w 0x15a24cbc071028d 0xa1c16249998956 0x2676143830e9337 0x1f0a4cfc2dd0661) (w 0xfbc2dd49a1878a 0x26961c384a89347 0x269e0388173028d 0x1060d5804106b9))) (q (q (w 0x1222468c8d10939 0x1c4a243c48706ae 0xf1439444899336 0x219621d88648e27) (w 0xc2a4d4c3f30acd 0x5bc46449ab840a 0x108c24e49ad8922 0x13d421c8598935f)) (q (w 0x16640f6859c9363 0x26d62df872e9367 0x15642e6c5cd033d 0x16ac3e949b78532) (w 0x26ee1ce80989373 0x15b2471c53511c5 0x9ec16049bd850e 0x26fe0c484a684f7))))))) (q (q (q (q (q (q (w 0xc9a4e0c4af0acd 0x158c2c249c3863a 0x228c19349c5854a 0x271e27285509147) (w 0x17224e4c1790661 0xd721e7c3d3079e 0x25fa220c4470882 0xa94183443f887e)) (q (w 0x26c00f804492ff 0x254c1184045813e 0x5224e5c53f12a7 0xa1c2b449cd82d6) (w 0x27462d18720939f 0x1cba4e9c3c10e45 0x275e2bc89d58b46 0x2766038816b0281))) (q (q (w 0xacc2ecc5d90c65 0x277613982b293b7 0x18be31788330939 0x145c419c3c10e51) (w 0x1c8a4efc5a30e5e 0x16ac38a49e18922 0x2796102899c93c7 0xcd24f3c4e909a1)) (q (w 0x17141d849e984be 0x27ae14383068763 0x275e39089d70acd 0x18b24f6c9d10e5d) (w 0xb8c161462d8cee 0x277c38e4677838a 0x188c1a449ef8e42 0x125c4f789e08c47)))) (q (q (q (w 0x14ac0e489e693c3 0xc426849e78366 0x27c629b85c693df 0x27ce29b89e10b8d) (w 0x136c261883b0b21 0x18124fac7270e52 0x61c44846059072 0x27de27e85c69073)) (q (w 0x190431949f98ace 0x190610288668c67 0x27e41f783f30945 0x1c744ef872313c2) (w 0x12a24efc72113e6 0x186c4e149e1830a 0xf0438e49c38c86 0x183630e860c93e7))) (q (q (w 0x27e6207802f0825 0x35c0a4801f0205 0x27f620c84a293f7 0x27fe2e3853713e5) (w 0x27e64fc837b081d 0x277c1ae851d13a9 0x75a4efc7250e36 0xafc1608a01805a)) (q (w 0xb040d48a009407 0x277c3904a01857e 0x281628e89ec93bf 0x198a503c3c50cfd) (w 0xd242b886210c72 0x1c842d189b49413 0x28141ae83e907ce 0x26d64ef871b0e4a))))) (q (q (q (q (w 0xb0a4efc4db0985 0x2bc1604a0583ce 0x283629a85c69417 0x13b426881e10b3d) (w 0x28460e384d0941f 0x284e2bb827d0ad1 0x133c268803106f1 0x133c42484d6942b)) (q (w 0x285e27285989093 0x1ca250cc5730b75 0x79427b49f393e6 0x15dc13e856a9437) (w 0x287e2b985bc943b 0x103c20b80e108a5 0xd2631083489443 0x188639489ff0e45))) (q (q (w 0x159c2b682a50b0d 0x288e0ba84a893ff 0x1884512c8930b81 0x1cbc392871b136a) (w 0x125c4f9462193a2 0x168c512872e93e7 0x1c6c31089f30e46 0x188639089b50e4a)) (q (w 0x130c26481dd09c5 0x138e21a89f883bb 0x27524f9c52d0b8d 0x26d44bc89b5143e) (w 0x1c84310852d0e4a 0x289629689788c43 0x1272513c42d13f1 0x15c1c849c39386)))) (q (q (q (w 0xc9a514c50d0a16 0x16ea515c591104e 0x12a2516c57908ea 0xc22517c4a707da) (w 0x11e44ea4a318226 0x28d644985ba9467 0x103a4eac5c113a9 0x12bc4eb4a3786de)) (q (w 0xe544ea49d78c42 0x1c6c4eb835d0e42 0x26d4257850b0e4a 0x152a310c6210a6a) (w 0x1340a449d789ca 0x278a51cc5c5028a 0x158c1ed80b30612 0x27443978a3507d2))) (q (q (w 0x18844da871b0e4a 0x28cc39049d18e42 0x18844e883d506ba 0xcaa310c7250e36) (w 0x18844ea49d1859a 0xafa310c9b50e42 0x16724eac2c1005a 0xd1c25849e385c2)) (q (w 0x23c605488f08963 0x74a148c1990521 0xd141ed41d3832a 0x161625f858487b7) (w 0xde21bbc34106ed 0x66414743798682 0xf761a283dc851f 0xe42103c197040d)))))) (q (q (q (q (q (w 0x6540ec43918686 0xdee1a0837a83b3 0xa322c1c4bf0b05 0x12fc437428d8332) (w 0x161e25f858690df 0x13ea27bc4bb09ed 0x12f429544fb8976 0x13e625d84f88a57)) (q (w 0x211a425c1991095 0xc844b248478926 0x24360ca890c92cb 0x27121dbc497076d) (w 0x124451149c5897e 0x15c625b85709447 0x9da0f9c18f03e5 0x6340de42778322))) (q (q (w 0x6f619c8362831b 0x269a1b1c1930959 0x37433b44ad8922 0x269e24784a88cef) (w 0x26da519c11b1355 0xcf41e749b7896e 0x279e00589e6879f 0x122e7c5cf0009)) (q (w 0x172c00245d18ba2 0x172e2f3819e800b 0x67a2f3c5e9033d 0x19b42f1419f8bd6) (w 0x179630e85e48bc7 0x18922f4c6750c89 0x19d42f845eb8cea 0x1633380048be3)))) (q (q (q (w 0x179a2eec6570bb9 0x18e42e745e78cae 0xd2631c83488b9f 0x180a2f7c6110bdd) (w 0x18442e846038c22 0x6560ca80188ba3 0x620d2c1a50031 0x65c00c419b8336)) (q (w 0x6660cc8018832f 0x620d1c1a30031 0x1c1400c46118de2 0x189638580188c3b) (w 0x6231cc7090031 0x1c3c00c46458d86 0x6633e80188caf 0x6ca005c00b0365))) (q (q (w 0x540d940118022 0x6ce37981b2802b 0xd8e259833f06c5 0x66a333c3e91389) (w 0xcdc308419b868e 0x6ce3c981b28c23 0x189230ec7970c39 0x1e6c31c46258f3e)) (q (w 0x191636786448c73 0x6232bc7a30cad 0x6444db40198d12 0x19d602988fe8cdb) (w 0xd2233ec4bd13cd 0x1632212c425083a 0x8c0eb43238646 0x1b0e01482c483af))))) (q (q (q (q (w 0x1bc6008800b0331 0x2632379c39b0a9d 0xc22382c009015e 0x148c4bc47098166) (w 0x1c3e1f389a88e17 0x23fe2b483e90ad9 0x66a4d4c53b0b8d 0x281a4dbc0e901c6)) (q (w 0x2bc1ed49c582e6 0x281e05a83da93cf 0x28ee23d817f094d 0xcac413c8270b21) (w 0x152c11984d9147b 0x14bc2e34a3f8a9e 0x5400586e49483 0x2408e4a438022))) (q (q (w 0x26661398998948b 0x291e14480e30581 0xc22524c1df057d 0x169c3904a4b850e) (w 0x293e3108a4d8e56 0xcc2528c51b0a9d 0x8442954a53918a 0x295e06583fc94ab)) (q (w 0x52252cc0290329 0x5bc4404a5b80ea 0x297e061814894bb 0x9aa530c48f13e1) (w 0x2d43824a6385ba 0x299601584168e0b 0x25e2533c3950a15 0x14b44da8725095e)))) (q (q (q (w 0x290e3928a4294d3 0x290a535c15911a1 0x152c4a684e90af6 0x14341ca81fd12f2) (w 0x1c9438d8a290a16 0xd72392c52d136a 0x268a23fc47f0902 0x97452149a387da)) (q (w 0x14bc27384ce936b 0x9941994a6d86d6 0x29b62578a6c94df 0x1052538c3850a95) (w 0x14d44174a7381b6 0x29d6257850a905f 0xf542b34a778a6a 0x15ec2b44a798af2))) (q (q (w 0x29f61cc809694f7 0x127243ac52d10e9 0x2a061938a7f910e 0x2a0e26b838509a1) (w 0x26d2542c3a307fd 0x21d42a7857b09e6 0xf043948517129a 0x28024a6c3c30cfe)) (q (w 0x29aa4dac58710de 0x14b44a64a01862a 0x1c965348724929b 0x16ac38a83a1129a) (w 0x168c39785a70e56 0x20ca4a6c8330e42 0xe545144a6993e6 0x16f2535c4af14ea)))))))) (q (q (q (q (q (q (q (w 0x44c1848a758ac2 0xd441a984851452 0xe8438d85170e4a 0x29a42e288330932) (w 0x1c54395872f129a 0x1c842d585a70b46 0x20ce1ba84148e4b 0x21d24a6ca71081d)) (q (w 0x145c4a68a69870e 0xb44159494d8a5a 0x15ec140856894e3 0x28a42af85bc950f) (w 0x2a2e08b830a9513 0x2c41604a8d840a 0x2a460c084a6951f 0x144c28581fd0a55))) (q (q (w 0x2a560fe830a9527 0x1b9254bc48d094d 0x104c20a83d906da 0x2a6e24684a89533) (w 0x12c254eca690951 0x14b443a8a2909ce 0x2a743104a298a2e 0x27b43928723149a)) (q (w 0x2a8614382be953f 0x90c06580c90319 0xcac1ff84c70bde 0x186c45688130c92) (w 0x27d4339866906c6 0x136c0a882d50b22 0x1222064c7290e4e 0x131c06180cb036a)))) (q (q (q (w 0x19a4456881307fe 0x1c5c19882c70b22 0x1c9c26d83610192 0xe1c38f86a3105e) (w 0x106421984470706 0x1cb42d587150952 0x1c8423e86c50aaa 0x1c8c5268621094e)) (q (w 0x2a7c39489ed0e4a 0x42c05280c08193 0x1244064418d8212 0x1702064c7250e46) (w 0x12264f682438a2e 0x1b922f7c4910945 0x16ac38a8a3301d6 0x12244e287288d8b))) (q (q (w 0x122639287230192 0x1c4c28b852d147d 0x19fc4f6814d084e 0x5d438b82d502e6) (w 0x3240b786a30e5a 0x1b1233fc7250e46 0x19fc38f8a9901ca 0x127c52686211466)) (q (w 0x16ac38a80c90942 0x1c9439184890e42 0x144c1cd8a548193 0x3ac41944898a16) (w 0x19fe1b68414893f 0x74a362c2e1065d 0x1c4e26884cf0062 0xd72392c5190a95))))) (q (q (q (q (w 0x10bc1ae472789de 0x13ac267442f8872 0x133c1c18a148e5b 0x112c221835c938b) (w 0x29564c189f893eb 0x16fa54cc51f0b81 0x2c41474a9f8afe 0x2a961838aa38616)) (q (w 0x1542553c5350961 0xb6c2ce4aa983ce 0x2ab6172859e9557 0x13c42a681e70b3d) (w 0x99a557c5170a5a 0xd4c5274267841a 0x293c27a8a429563 0x15dc55544f58a3e))) (q (q (w 0x293e0fe83069487 0x105a507ca0f0e25 0xa042b54aab8186 0x14742de4ab38aee) (w 0x2ade02d8094956b 0x16f255cc5250b79 0x274c3948abb8a2e 0x32452689ed0ae6)) (q (w 0x159c503856893a7 0x2af61438a02940f 0x13d415089f70ad1 0x15cc2cc859d0b7a) (w 0x3245268621088a 0xc1a4fbc9ed13a6 0x13d42818abf8542 0x281c2d587150b7a)))) (q (q (q (w 0x1674558848d0e42 0x11144f685730b32 0x32452689d30c42 0x5940a340c993ee) (w 0x7ac27b44f580fa 0x274e03e81468e2b 0x27b606489f10e39 0x81a4fbc38d06b9)) (q (w 0x20b420a4a4d8422 0x15f44c3482d86e2 0x1cc3724ab186a6 0x147c2de46e580f2) (w 0x146c12e854e9583 0x295e2118a569587 0x283e2cf82e7141d 0xd74562c51d0b81))) (q (q (w 0xe3c40d8512958f 0x268c226481b8a6e 0x1272564c51714d2 0xd4c242466b8cd6) (w 0x2b3617083309597 0x23124b8c39512e1 0x2b3e198833304b2 0xeca568c3850759)) (q (w 0x39c2094ad3871e 0x740de4ad587b2 0xf64209401d898a 0x29a44d1835c837b) (w 0x208c3214ad78a2e 0xd441ab844c95b3 0x2b76145830e95b7 0x283a4c1c3951305)))))) (q (q (q (q (q (w 0x283e2e284af09ca 0x27b256fc517143d 0x326064871d092e 0xdce0e8837309a9) (w 0x28da4f6c3e507b9 0xdbc2498415015e 0x13b417a859e946f 0x14ec1b3872c95c3)) (q (w 0x1cb60ef81d286cf 0x130a571c4970b8d 0xda41da401d803a 0x2b961e883fc86d3) (w 0xc22539c43b14e5 0x38c0a24ae790ce 0x2bae06582b495d3 0x1672576c893158d))) (q (q (w 0x11144494aef8afe 0x16fa578c4a9094e 0x15ec2de4af38af6 0xd741cd854a95eb) (w 0x2be606c814895ef 0x212257dc07d0291 0x2bc0ca4afd895e 0x3ac0a54aff805a)) (q (w 0x2c0e1e187389603 0x1ce2582c1ff0615 0x43c4584b078782 0x2c2e1e286809613) (w 0x1cfa586c3cb0e89 0x270a587c7450782 0x11cc46849c388e6 0xf0c3404b11863a)))) (q (q (q (w 0x2c5616a87489627 0x2c4a581cb030d01 0x8041874b1380ea 0x2c660298196962f) (w 0x1d1258dc4af0a25 0x4445844b1d960e 0x10ac16a8a809613 0x252e03f894a9503)) (q (w 0x2c7e23d847706b9 0x67a500c4631401 0x22c2590c235046e 0x2c8e3a080150022) (w 0x89601482250e59 0x159a396c00b1645 0x8ba591c3ef07ca 0x8041854b2580ee))) (q (q (w 0x2ca62578b22964f 0xf6a595c24b0459 0x7641184b2d87ca 0x124c2e349cb9396) (w 0x2cc6392843e965f 0x51a599c1c309a1 0x2cd6248811302d2 0xc1a1f2c3e513cd)) (q (w 0xe5c1c84b378502 0x1cb259cc5130a1a 0xbbc19a472d8e82 0xcc259ec25f1677) (w 0x9641994b3f85d2 0x2d0e14583089683 0x1cf45a2c5a30e95 0x8f426d8a3c968f))))) (q (q (q (q (w 0x164441d84c6947b 0x1125a4c4db1077 0x27e04f81ef0716 0xd725a5c1e503b1) (w 0x14d459489c5070e 0x15dc2b44b4d895e 0x5c419a4b4f8502 0x2d4e0e1822a96a3)) (q (w 0x2d5618580b1060d 0x2d5e17482ef0e59 0x198c13b85a50ae1 0x213a331c2990c02) (w 0x1934262484f86e2 0x2d6e152828e96b3 0x2bfe2078aff0829 0x135c26c81b5125d))) (q (q (w 0x9c0cc4b5d899e 0x92c2a74b5f815a 0x229e453832a96c3 0x1c025b1c9ed0829) (w 0x2b40cc4b6581d6 0x159c152828c96cf 0xe0c1bd4b698ada 0x1a425b5c4170826)) (q (w 0x7341614b6d878a 0x65c0ca823096df 0xd041a183b696e3 0x229e16688a6876f) (w 0x2dce07580e50df9 0x133c26b81e503a5 0x2dd60af86b283a7 0x2dde18a81550651)))) (q (q (q (w 0x87a480c53b1201 0x29342854b798376 0x3940a24a4d8a26 0x2df61c384d496f7) (w 0x2dfe35880e50d41 0x12125c0c36f09ad 0x2e0e2df85bd0736 0x1fd2569c53715a5)) (q (w 0x17c42e54b8591ee 0x2e262ed821a970f 0x16f25c5c3cb0f95 0x8f44e84b8d854a) (w 0x2e3e2fa821a93a3 0x12ce19f84b31241 0x1052490c25b065d 0xac25c8c387070a))) (q (q (w 0x87a5c9c6131142 0x199c2de4b9580d2 0x199e185830909fe 0x2e5e014802b09ad) (w 0x22125ccc36b0829 0x3c25cdc0e901c6 0x2d9a5cec007001e 0x2e7e16182bf01d2)) (q (w 0x1f8a5d0c1bb0fbd 0x14c41b44ba38ad6 0x34406b86fc86d3 0x2e9e29b83b4974b) (w 0x17025d4c0871201 0xe0c1be4bab8a52 0x2eb6088814686fb 0x281a5d7c573139d))))))) (q (q (q (q (q (q (w 0x159c55a8345085e 0x16f255acb230ae6 0x2ad62b98ab5097a 0xa8425d8ac10de1) (w 0x2ad42ce89b30b32 0x15a42b38345016a 0xe5c2894ab58ae6 0xf1434143978a1a)) (q (w 0xf043b54bb18ea6 0x1f2a5dac7711767 0xf045dbc7e70b46 0x1ee42d187aa9773) (w 0xf2c1e0868a9777 0x2efe5b687ac977b 0x2f0640285a30fa5 0x2f165dd8bc39772))) (q (q (w 0x1dba5e3c3c10ef1 0x2e8439f4bc98b46 0x2f045de8b6c9743 0x6ec4534bbd9776) (w 0x2ed65da87789797 0x3225e6c3c10f79 0x44c0a2495592aa 0x2f462d187b8979f)) (q (w 0x10d420189f11789 0x2c8c2b38ab5140e 0x27cc2018a06978b 0x2f162b38b23178a) (w 0x2f4e296851b0a19 0xe425e4cbc90efd 0x144c1858055092e 0xa8437881fd072e)))) (q (q (q (w 0x2d42ce884b1366 0x166425d83450ad2 0x74a5eac567178a 0x2f5e1c8800706f2) (w 0x6625eacbd50b8d 0x212c185811b01d6 0x2f4c29a89871722 0xa84378884b03fa)) (q (w 0xd1405a89b30b3a 0x166425d85690ace 0x281c5ea85c5178a 0x2f5429a898706a6) (w 0x12ec37881fd17a6 0x26cc2cc884b0542 0x2d41a28bc50b3a 0x1dea425c5690ace))) (q (q (w 0x18925e2c69904a6 0x2f563f880110016 0x2f6612682470de1 0x1d6c008800b0dd1) (w 0x35c042814897b7 0x8a429e81d897bb 0xf143af4229845a 0x65c0ca822a97bf)) (q (w 0x2f860d980110016 0x29625f1c3c10c71 0x2966116822b009a 0x2f6a5f2c3c30d05) (w 0x125c49c4bdb802a 0x2f9e08d830a9273 0x2f825f4cb5514b1 0x2fa41854be1802a))))) (q (q (q (q (w 0x16125f5c1f517d3 0x1bb25f6c5bd07e6 0x1dd40058011002a 0x14cc1258a5897df) (w 0x72c06e82c494b3 0x2fce2998b6097e3 0x21be2b488ff10dd 0x8aa5fac0850dd9)) (q (w 0x4640a54bf78a66 0x2045fa4bf981a2 0x7dc042819697eb 0x92c5fb8533045e) (w 0x1db4210877083ef 0x218a5fdc4950922 0x5bc54b486382d6 0x2ffe335858e97fb))) (q (q (w 0x300608c811b0dd9 0x135a601ca8306f1 0xd843b64c05895e 0x12bc2684c078eee) (w 0x79c0f0822a9813 0x147c5f68a989817 0x30360b58a5a97db 0xf6a607c8130989)) (q (w 0x16fc2b58c1187ce 0x25642c24c13892a 0x30561e1875292b3 0x1ee260bc6830eb2) (w 0xf144014c198786 0x30762928bf29837 0x7e460fc51f0a19 0xc2a611c5391843)))) (q (q (q (w 0xf0c3804c2583ea 0x160e4ac8582984f 0x1b8a4a3c3c3128d 0x1c024acc46108c6) (w 0x30a63ac811b0232 0x30ae248816f0291 0x30b63af83cb0d05 0x1eac617c3c10fa5)) (q (w 0x30ce1e287529863 0x1b225d8cbb10ebd 0x153261ac75908c6 0x43c5bd4c378a2e) (w 0x30ee1ec8b6a9873 0x2dee24a811916f5 0x21403d80810031 0x25bc0188b62987b))) (q (q (w 0x2ece5d9877892df 0x1f2a61fc3c10d2d 0xf0c3c74c418786 0x311629c8b389887) (w 0x1254038807511a9 0x14d426a4c4781da 0x164e2c9855289ab 0x1eac624c3c30d1d)) (q (w 0x31361e1869a9897 0x256436a84730fb1 0x31461e58698989f 0xc2a629c8551005) (w 0x315608d8147009e 0x2d7e0a38b5f0611 0x2d7a317c62f15c9 0x1a43404ae598aa)))))) (q (q (q (q (q (w 0x424494810096bf 0x315e06b80391253 0x2afa62cc3c50d5d 0xf0c3574c5b8402) (w 0x317e0f4810098bb 0x318608c80d10281 0x4a4095839d00bd 0x31161008c4480bf)) (q (w 0x144a428c53910a1 0x2db43f04c638402 0x1eaa632c7ad16db 0x1a2a633c7d3078a) (w 0x251e4a38c3f987e 0x78c04e4c6998ca 0x122a636c22f18d7 0x11a2637c35106a6))) (q (q (w 0x31bc2534469989e 0x31ce1008c0a98e3 0x15aa63ac2f10669 0xcc263bcb430166) (w 0x73c1174c5b98b6 0x7045924c79972e 0x9c016822e964b 0xafc5b385c518f7)) (q (w 0x14e45954c7d8586 0x31fe0fc8bd29657 0x166c2ce83871435 0x32060a684a89437) (w 0xa944bf80530611 0x321626d85429907 0x15842584c87847a 0x322e0c484a89913)))) (q (q (q (w 0x13e249dc52f1275 0x32362a785530a5e 0x145c647c57f0b79 0x2b6656c849c9923) (w 0x1542649c2f1065d 0x9442a84c9589e2 0x208e1198822992f 0x2cb2271c48d09c5)) (q (w 0xe1c27d4c99885e 0x20ba2cbc59703da 0x134264dc3870706 0x12bc55a4c9d89da) (w 0xebe1d883ae993f 0xec63b184270d4d 0x32863a484270d49 0x195a651c4910951))) (q (q (w 0x167a652c6a1084e 0x109c35a4ca785c2 0x108c3f24ca98842 0x1ac2655cca90d7e) (w 0xcd2656c7bd0856 0x32b43e34caf85ba 0x108c3d44cab9956 0x23544424cad8d5e)) (q (w 0x23b629e88ec9963 0x32ce207838513f1 0x8aa65ac247065d 0x2b41484cb7809e) (w 0x171a148c2c3057e 0x32dc1174cb98a72 0x32ee22084a8996f 0x32f60f581e5045d))))) (q (q (q (q (w 0x21ac08d81191961 0xbcc4754cbf81da 0x46413f83089983 0x6541db86f49987) (w 0xc2c0ff8b66998b 0x14f42e34cc78612 0x332e100897e9993 0x333612c825f0e59)) (q (w 0x22c2667c47b1975 0x129a668c0d101ae 0xd5c2274cd382e6 0x101c1f24cd586a2) (w 0x101e03f86e487cb 0x275a372c53911b9 0x3b45cd48dd8a5e 0x21ae24a886a93af))) (q (q (w 0x2d5a4b6c49312d9 0x5e459f4b5785be 0x2cf60c18b3c9737 0x25c25d4c4971751) (w 0xd144c149718686 0x334606c8cd09307 0x13d252ec49514b9 0x124c42744f5892e)) (q (w 0x1bc600a86f0909f 0x2d4a2acc5590cc5 0x35c60646638a7a 0x30360fc8b2a96a7) (w 0x2e0261bc52d186d 0x124c4164b818a76 0x12ce0c984b2905b 0x2fb264cc3451931)))) (q (q (q (w 0x344324bed835a 0x27fe47989fe90cb 0x2cc2558c35b1561 0x283c4f94b318a5a) (w 0x272e29f89ca941f 0x286a539c49514e5 0x5645884a1b91ee 0x315e0d48c569623)) (q (w 0x1c924cac0071329 0xd2c51447258a5a 0x335e24b83b49453 0xe4266cc5330b8d) (w 0x336e285850d00ae 0x31da378c1b30de1 0x14b45284c778516 0x315e0048c5699bb))) (q (q (w 0x265265fc495197d 0x14d4535499582e2 0x28a61a88a2894d7 0x2bf2540c15f1501) (w 0x22c66b4afd8a6a 0x2426249890899bf 0xcba544c3451511 0x1d6c5ed4ce1920a)) (q (w 0x23fc2c3856897b7 0x29960138a6499c7 0x3c05c810f00bd 0x12bc4f7837880bf) (w 0x1c52240b9905e 0xc42658b4a905f 0x27be16b832e8997 0x1ee4522c3c30d39))))))))) (q (q (q (q (q (q (q (q (w 0x19ec1e186d099cb 0x33a621f89e299cf 0x9ea675c361098d 0x12f466d427b81c6) (w 0x12e4677c35919db 0x12ec25e854c99e3 0x1ee41b087fe99e7 0x33de0e68a1a99eb)) (q (w 0x33e607182890589 0x1b2a67bccf70585 0x2a0c27d4cfb82a6 0x12444af4cfd89a2) (w 0x33fe1e187b692bf 0x202a680c971094d 0x281a681c7ff09b6 0x3640a24d058e1e))) (q (q (w 0x142c02b82069a0f 0x59c1984d098a1a 0xda604383689a17 0x14aa434c07b10d1) (w 0x201a686c50d072e 0x2dc2687c7fb09b6 0x5432b4d11802a 0x344e3fa800b0022)) (q (w 0x2a3a601cc0309ad 0x5d41984a8f81c6 0x345e33585909a2b 0x18268cc5250a9d) (w 0x2ac1844d1b873e 0x347e07082c09a3b 0x21ba690c52d0a9d 0x160c55c4d23850e)))) (q (q (q (w 0x8441834d258a4a 0x34a623d897a9a4f 0x2af655e81df1541 0x34ae34c83c50f69) (w 0x2c00880150335 0x7c41834d2d8972 0x34c613c86f09a5f 0x183a699c0150329)) (q (w 0xfa415645e78bce 0x93419743e987d6 0x3286650873a8c1f 0x13da69ac97f0b39) (w 0x14fc4724ad195a2 0x80429c8be891cb 0xd0c1a68a929a6f 0x95c1164a93868e))) (q (q (w 0x143c55385109a73 0x2a8401682c0954f 0x34c41604aa1850e 0x16f269dc02d038a) (w 0xeec3114d3d8b06 0xa401382c28777 0x350629c85129a7f 0x350e68682130a19)) (q (w 0xafa6a2c0e70581 0x71c6984d47839a 0x13126a4c2c10586 0x13a42a84d4b89b6) (w 0x109c065892e9a9b 0x302c696492f85a2 0xb946964d4f957e 0xbdc2ce4d5185b6))))) (q (q (q (q (w 0x35560b484a89aa7 0x2dfe1fc80eb16fd 0x1adc00880150d41 0xb0a6abc6b70016) (w 0x65a6acc2e3037e 0x338a6adc0150016 0x357617082dd1a5a 0x1bd26afc4930f55)) (q (w 0x1ebc00a80110016 0x1ec40dd87389ac3 0x206640c821e9ac7 0xcbc2de85490b35) (w 0x2c0cb89489acb 0x34b40d980150022 0x24cc6b284bf0afe 0x626b2c32f04b6))) (q (q (w 0x440058d61184e 0x167c250857f002a 0x17045c283310b36 0x35942a385310a8a) (w 0x24cc197826504b6 0x12f42a545458b12 0x15cc2cd45478976 0x309e29689489267)) (q (w 0xbc40d98d2d032e 0x2a6b2c54505d6 0xbc41758d65113a 0x426b2c5170a8a) (w 0xbc428b8d65113a 0x526b2c54505d6 0xbac28b8d65113a 0x16f244ec54505e2)))) (q (q (q (w 0x227412d85450b26 0x6ec32745458a2e 0x5400587008b27 0x54c33c464f8022) (w 0x4400c489d82ae 0x193e3ee864e9acb 0x1ff25eac01517a9 0xcca6b3c7490376)) (q (w 0x175c6434d6982e2 0x155c26245d7847a 0x15bc4cc45578b1a 0x19342c6886d098a) (w 0x307a4ccc8250baa 0x7f44f54c1f83fa 0x35b60f8821a9ad7 0xca26b7c0270289))) (q (q (w 0x32c4534d71847a 0x35d669d82c29ae7 0x35de06a80df032d 0x35e63f3857b0fc5) (w 0xb46418d1d0329 0xa9415482bf0582 0x35ee2d587ca9907 0x1f2c2d385a31af1)) (q (w 0x180e30186649af3 0x19960b784491945 0x35f625f84bb0b31 0x20364b3880d0ef1) (w 0x11024b3c1e704d1 0x1efc369847b0f0e 0x3c1464d7f886e 0xd141a789fe9b03)))))) (q (q (q (q (q (w 0xa1c2b54d83868e 0xb3445289d09b0b 0x34e603d8d389b0f 0x36262d582010ec5) (w 0x26026c5c16f10fd 0x16ac3dd4981835a 0x854109809a9b1b 0x21406b81409b1f)) (q (w 0x364e306886c9b23 0xd226cac20117d1 0x444442446b88d6 0x2b940a24d97828e) (w 0x1eea6ccc11315cb 0x11c0f94d9b8b4e 0x92412788c09b3b 0x86c6ce821e9b3f))) (q (q (w 0x11ae237846a9b3b 0x11be2688cbd19f9 0x221265ec11309e9 0x5a45724da1822a) (w 0x16dc2a14da38226 0x2a0c1ae45b78b1a 0x231e08788c69b4b 0x24025e6cbcd0f51)) (q (w 0x1ec0a34da780f2 0x36ae2d187ba9b53 0x8ba6d6cb971805 0x265a6d7c0890396) (w 0x59c5724db18222 0x13942cd4db38226 0x36de28c854e9b6b 0x32726dcc4490b39)))) (q (q (q (w 0x327629c84af0386 0x36ee28c838d0a1d 0x15425b0c51b16c1 0x8b40148dbd9696) (w 0x28ec65d4dbf97ee 0x272c0188cde9477 0x34408781409397 0x15b447f83da99bf)) (q (w 0x370e1e187bc9b83 0x23026e2c1790665 0x37145cd824d048e 0x37161e587bc9737) (w 0xf0c3d44dc78d1a 0x139e27385509b93 0x370e3d48dc30d19 0x371a6e5c2a111bd))) (q (q (w 0xe2c2a84dc782e2 0x36366c687549b9b 0x11c423683c90c45 0x11b60148b4a8793) (w 0x16fa238c49112f9 0xba447546238ae6 0x25f615485be91d7 0x164259dc16d1675)) (q (w 0x125c3d449fd93fa 0x373e28f8a1e9697 0x153c47d839b06b9 0x374e17583309ba3) (w 0x11ee23d843f0951 0x129a5cac1bb1729 0x145c690447b88f6 0x321c137886c9a43))))) (q (q (q (q (w 0x15e46d2426f8376 0x3742643c535095e 0x5a423d4da587da 0x375643782c09ba3) (w 0x143a6ebc4af1805 0x1c9a6ecc20d0426 0x149e2a785510a4e 0xafc65b8c7b16cd)) (q (w 0x28fa393c1cd16de 0xaa42de4b6f9956 0xb041f389e698f7 0x279e13e857b0ad6) (w 0x1c5263eccb718f9 0x1c564658933070e 0x24cc311838708fd 0x7b45084ddb9196))) (q (q (w 0x37760f588749423 0x12bc6efc27d14f5 0x378e27488749bc3 0x3482643c51d190d) (w 0x112c2cf4de58466 0xd726f3c2e709d6 0xc8c64244f389e6 0x28a4449432389b6)) (q (w 0x37a60df82909453 0x129a238c47d08e1 0x12446c54deb830a 0x139412a8a029b17) (w 0x108467f4ded85c2 0x37be2d087d499ff 0x169c4044df18b46 0x1f5a6f9cdf10fb2)))) (q (q (q (w 0x228a6fac80b0b46 0x8ec4a248a38b62 0x37de2d186fc928b 0xc2a545c1ff1515) (w 0x168c3474df9841a 0x6541624dfb8d3a 0x6cc00a800b0022 0xf2c4024dfd9a62)) (q (w 0x33fe67f849c9bff 0xc2a700cd31060d 0x16844034e038422 0x381e044822e9c0b) (w 0x382619c833d0801 0xcaa705c22f0191 0xc7a120c2cb0482 0x1484287431f8bce))) (q (q (w 0x179e1e088008a43 0x3252706c361126d 0x2cc5964e0f84c6 0x158c2b2884a9c23) (w 0x5ac24b8c4a8acb 0x11cc36a4e138b46 0x5ac672447392b2 0x14824acce13092e)) (q (w 0x2241184e1383fa 0x25664ac8bb68113 0x1a6a70ac4210939 0x33fe67f849d0842) (w 0xc1a70bc2611929 0x37e41974e198402 0x1ed41e186989c37 0x387e09083089c3b))))))) (q (q (q (q (q (q (w 0x113a702ce051015 0x16742cd83ed070e 0x388e124822c9c43 0x1ee2712c0cb1b0d) (w 0x38a64028e278782 0x2c564988b150d49 0x24c6498896b0d51 0x1b024b5c551128d)) (q (w 0x38b63598e2b8b46 0x1af2717c5a30d65 0x8ba718c6c10b42 0x356a719c24f037e) (w 0x16726adc1b30022 0x1d1a71ac57f05da 0x169c3bd4e378b4e 0x38ee2b98b829c73))) (q (q (w 0x1f8a71ec573140d 0x26cc6964e3f8b4e 0x142c1a189f69c83 0x390e71f87ca93ef) (w 0x390a722c5a71001 0x97468c4e47850e 0x392e2d386249c93 0x39363dd85a30f91)) (q (w 0x38ee46584431c75 0x1272727c517147d 0x18fc32ec58f0cba 0x394630a8619104a) (w 0x394e1e585170fa5 0x201a72ac5171005 0x38e43b74e578b4e 0xb8c16c8dfc9cb3)))) (q (q (q (w 0x320e64185bc9cb7 0x2a8a72dce5b0581 0x1532551c1ad0422 0x39762e284f104c6) (w 0x14325eac7f117a9 0x397e2e28d2d1ab6 0xd1c730c51d13e9 0x1bc44d98443140e)) (q (w 0x398e25e85730502 0x251a732c517128d 0x1714185820d0a9e 0x6d45c486429ccf) (w 0x106426a880d093a 0x12c457084ed11ba 0xd441ca83790a16 0x116c1f981f1090a))) (q (q (w 0x17042de830b0de2 0x323c06485c5113e 0x287c147800907f2 0xde67328c8f1cce) (w 0x135611d80691255 0xc22495c5a70f69 0x256424b814d06f2 0xde60b5813302c6)) (q (w 0x38fc2b98e630b79 0x2a5418487cb07f2 0xde64ac813306f2 0x2ae4106857d0a4d) (w 0x251a293c5c50616 0xfcc2428351191a 0xc2c2e085bd041a 0x339a5c4c1a71c06))))) (q (q (q (q (w 0x1a02673ccff08c6 0x251267fc69b059e 0x1eac3458ce7110e 0x2852443c7390f6e) (w 0xd441a6897909d2 0x161424286f10ac2 0x17042de83f3054a 0x28562e2889f0612)) (q (w 0xca4193823b19fd 0x399450a894699ff 0x2f5a50acb8907f2 0x12bc58d83971506) (w 0x7c40da81bb0fbe 0x169c10e821f0fc6 0x8ec03486131062 0x1cfc45d8691120e))) (q (q (w 0x28543b887cb0f5a 0x5340b1813302d6 0x17144ac83f9092e 0xafa1bcc3790192) (w 0x2c0088a15832a 0x23dc06e8d749713 0x24ac3d54bd785ce 0x77c0f2896a9257)) (q (w 0x149c4a3496b8b8a 0x17042be8485069a 0x25ac6988e0310e2 0x390c17388f70616) (w 0x5ac16082c3050e 0xb9c0b18133026a 0x149e1bc8959092e 0x7942a8820517c5)))) (q (q (q (w 0x24ac3788d3b03be 0x227c1858d3d1c06 0x9e414388f90b8a 0x34f24b5c2c30582) (w 0xc2437882871c06 0x12144544d75913e 0x35d2732c35906b6 0x391a6bac2e305b2)) (q (w 0x4d46ba82c112d6 0xde44ac84970266 0xfdc06043798a4e 0x2f446af4527814e) (w 0x125c24a8dc292b3 0x39221bcc16b06f2 0x39143e9496b8b8a 0x35d62e2854e9abf))) (q (q (w 0x21b268cc5c51a31 0xb0a303c2210c0e 0x35ac72d48f591ea 0x34c472d4dc3850e) (w 0x34960d68d249c8f 0x1d62724c5ab0cbd 0x1f62733c7cb0b56 0x2224734c5ab0b4a)) (q (w 0x8f469087d29cd7 0x204c7064e6d8466 0x2ad430987d10956 0x1b543ea8b77193e) (w 0x8ec2d585a90f56 0x39be2d5868e96ef 0x58c58180c916ee 0x363424b8e6b182e)))))) (q (q (q (q (q (w 0x125c60b8d7b06f2 0x20642634b0386f2 0x20662d287b8898f 0x2c0a5bbc4ab1c19) (w 0x25143414b0382d6 0x190c30d85ab0ec6 0x399c4438c4919ce 0x1cf2443c14d02c6)) (q (w 0x58c11d86c71402 0x1cfc3988681116e 0x36340648497110e 0x1cf2443cb0306f2) (w 0x221a45bc7310b56 0x16ac3b7488782d6 0xde44438b038e9a 0x1a0c24b8c14910f))) (q (q (w 0x38ec3b04c1586f2 0xb9c3ab865f0b4e 0x221c1bc8c1502ee 0x110c1a38a06910f) (w 0x23dc46585731bb6 0x125c2d58c4a982b 0xde4733816b110e 0x305e0e38290910f)) (q (w 0x1eca625c4211401 0x12d42c54ce79a42 0x8ec50044b5896e 0x5ac36887ab0d16) (w 0x1edc3a9842102c6 0x28040b58be49403 0x19ec625868e97cb 0x28040b183c30d36)))) (q (q (q (w 0x3634443849717ca 0x28060b583790192 0x280411d816b1cdd 0x3634064849717ca) (w 0xde4733888706f2 0x15360ef854c910f 0xde61bc88871605 0x197a443c2c70585)) (q (w 0x12541bc4a019a42 0x3704467819a86f3 0x23e45f2c2871542 0x39c66b5800a9897) (w 0x349e1838d271ab5 0x227c6938aa30de1 0xd1c1a084ce9547 0x348412e8e5e899f))) (q (q (w 0x7f45524e738a2e 0x38d464f8aa31cbe 0x228a551c89f15c2 0x6ec3d845b58b6a) (w 0x2a840cd8dc09147 0x312c6f94ae1850e 0x366c3e24c4b85ce 0x39de6988a029ceb)) (q (w 0x34c26d0c1171b41 0x349e69e8d2717da 0x23c202dc05b0259 0x39e6084810107e2) (w 0xc2273dce4b0df9 0xe844a34e7d9a62 0xc2c10781289cff 0xc245468866841f))))) (q (q (q (q (w 0x2c00a8d649d03 0x3a0e15286f09acb 0x275416180231cf1 0x16ac3e74e7981ba) (w 0x1d4a743c75b1d0b 0x16ac37448199032 0x340098e898dfa 0x2932746c0171d17)) (q (w 0x17141a380130686 0x3a46278859e9d1f 0x2eaa749c0bb0201 0x1bc45c44bab8902) (w 0x2ee05d812a9713 0x3a4a74ac5a50d05 0x19dc161800b0046 0x66450a40dd81ba))) (q (q (w 0x3a5e2d08760942b 0x1f5a728ce510655 0x16404a4e998b56 0x20c45bc87d0812b) (w 0xca43e98613141e 0x373c6964b798782 0x38d42b98ab51366 0x347a74dc8051002)) (q (w 0x39ca74ec2d904fa 0x16f42bd854f04c6 0x17145614e9f8a2e 0x35e66bc85829587) (w 0x17140f681e109a1 0x3a8e53585c09d43 0x502752c4970f55 0x3a9e0898a8d174a)))) (q (q (q (w 0x19543e8836303b9 0xd241d18a0f0c8e 0x204c1e087d30772 0x107c20d83290c26) (w 0x564588831d0832 0x18c2aa8ea70daa 0x1e243e687bb0b12 0x1d5c3ec8def0fb2)) (q (w 0xe8e01e810083bb 0x3a9220dc3c11d49 0x3a9c36a41dd83ba 0x1f643eb84211622) (w 0x77420fc7bb0eae 0x1d474041dd80c6 0x19563c581131d4e 0x2c4418e841916f1))) (q (q (w 0x1a3c32a86d502b2 0x1cf43ec8df30786 0x3240ee8ea50eae 0x4f418541dd86f2) (w 0x2492507c757083e 0x13c18488670786 0x107c6f98a0f027a 0x77475287570f16)) (q (w 0x46c1c841dd86f2 0x249606b888c883f 0x31840898a8d0282 0xbb417a800a941f) (w 0x106474d81091586 0x2de601b849d0782 0x110c5968ab30181 0xcac16381090202)))))))) (q (q (q (q (q (q (q (w 0xdc5bc86430c36 0x1fdc09d811b111a 0x56462784970f72 0x8144924b798dc6) (w 0x2496630830b0282 0x44c0a080d71d01 0x2c4e58988b09bdf 0x17142578b970c81)) (q (w 0x3aa62d181dc9d37 0x169c6f98b7919c9 0x125c6308a0f124a 0x223403a8a44924b) (w 0xc2c0278df31686 0x125c3dc8925027a 0x1b8c0ac8ad8924b 0x1d46724ad9989e))) (q (q (w 0x2b640898a0f1d02 0x10841678df31b06 0x1d2c24b89251016 0x7741bc8ea90f92) (w 0x283e2e28dac924b 0x7760ee89250cbd 0x287c6098d8f1cc5 0x2ce232fcc610ae6)) (q (w 0x33425949258b8a 0xb2c1648319056e 0x132419583290ab6 0x20c42ea864d0c26) (w 0x24940f8821b0bee 0x1f4425881bb06c2 0x12ce3ea806d00d6 0x14742e0839d012d)))) (q (q (q (w 0xdc2598aa313ea 0x1e2c44f811b11ae 0x3a9c36a80690d1e 0x8145d244b380c6) (w 0x564259830b0282 0x18c32f8ea70daa 0x12ce034868f0f76 0xacc30586331509)) (q (w 0xc240a082730186 0x39440ac86d50226 0x12cc3eb8421059e 0x125c1bc80c90f76) (w 0xc1a259c0631d4a 0x2ad428f85031cc6 0x398471a455b943e 0xbd462b4a85991e))) (q (q (w 0x7f446b8d5b1547 0x3a9c14783070612 0xe8c0464ad998c2 0x356c00480a905ea) (w 0xc2c54a828f040a 0x2b6409e813f0612 0x1e2c44f855b150a 0x2b6628185bc8747)) (q (w 0x163c26c856f09a2 0x6ec41287d10b22 0x87430385f7036a 0xc24185827303e2) (w 0x39440ac86d50226 0xe8c3eb8421059e 0x125c39e84b30f76 0xe8e1bc80c90b8a))))) (q (q (q (q (w 0x19ea259c95b0b79 0x251a4adc15902c2 0x304c7318ab90cbe 0x15cc24b837918c2) (w 0x380c731465f943e 0x287c32f813d0612 0xe6c22184848cbf 0x44c6478e35153e)) (q (w 0x2a8a59cc30b154a 0x2a140a08d5b0226 0x392c0fe800d01ae 0x2a8e102889f18c2) (w 0x112c4fa847f1589 0x3400b8624958b 0x564231849c96f3 0x2b1620c8ac50dbe))) (q (q (w 0xbd456280a90209 0x2de45428d5b051e 0x8742fd863f0b4e 0x18c09e813f0612) (w 0x227c10281fd1546 0xe8c32f8b3903e2 0x40a542c3790192 0x2c242803907da)) (q (w 0x16fc28f839b024a 0x24940cd85610b7a 0xa0409d81130236 0x227c183830b16aa) (w 0x9bc31c4aa3892e 0x142c30e85150a2e 0xd0c3d1827303a6 0xc241a3800d0682)))) (q (q (q (w 0x31842e281131bde 0x121456d8102958b 0x66c6ad85c10072 0x15ec2bc85270a06) (w 0x4ec1828c131b82 0x2a8c0fe8205113e 0x5642108e5095b7 0x221432b894f16f3)) (q (w 0x50406b86410c8a 0x31845628adb0612 0x3245428aa3040a 0x228c303494f86f2) (w 0x7c43c187b71d36 0x3132451c27300c6 0x2b16102865700ea 0x16f42df85031a09))) (q (q (w 0x283c21087c0989b 0x31342b785610b1e 0xb3c30381b50376 0x9cc41288a3158a) (w 0x8741848b430bee 0x7c44a78063027a 0xde406484971546 0xec1ae4607950a)) (q (w 0xd1c0cd839b07da 0x16f42df81050202 0xa8c4bf8abf124a 0x2d54552813b0236) (w 0x125c44f83070616 0x1f145bc86de8077 0x44c72b82cf0b4e 0x50406b8e4a9147)))))) (q (q (q (q (q (w 0xec1028c611146 0x228e5c68d3c8077 0x169c4a7c5e70f69 0x4f418488a30a2e) (w 0x125c54286070076 0x2b6a01dc3a306f2 0x502303c1130232 0x33443038b431626)) (q (w 0x125c39c8aa3040a 0xe8c01d8a851c6e 0x38d4720403b86f2 0x2ad428f851d13ea) (w 0x1d7a1d1c573143e 0x283e28b88a38782 0xe8c542c5a70ec1 0x16f2562c7570eb6))) (q (q (w 0x283c2594adb941e 0x283c3a944b38cd2 0x1d745bb8cda9627 0x2c4c2e08a6b0902) (w 0x12cc4098e8f0b8a 0x1d4c3b182cf0842 0x1b245428731092e 0xb3c2108e5102b2)) (q (w 0x1d5c7478ac50ec6 0x77401d8d8d0e62 0x66c492403b8192 0x12e472d41dd9cf2) (w 0x37cc6b582871baa 0x772542cc4b01b2 0x125c089811b060a 0x77606c82c111f2)))) (q (q (q (w 0x2a541028bd71cf5 0x197c47c81dd0616 0x197e1bc8a8505ce 0xa140ee89ab1cf5) (w 0x391c72d82e30cee 0x36432f8dc317da 0x7761bc8a85113e 0x1d8432fcc151c75)) (q (w 0x23e63ab82e70b4e 0x8c54c81250201 0x1d6c08886e901ba 0x143a06ec0d90586) (w 0x14c02a8a0f941e 0x1d4c2e280dd023a 0x14450740dd892e 0x50469f86e9009e))) (q (q (w 0xb04523827d01ba 0x125c3a980d90b8a 0x15841b0886081bb 0x29ac66d875d0956) (w 0x1b242de85c11756 0x2f6c40981590a3e 0xb8c16c84b31ca2 0x169c3b080dd058e)) (q (w 0x171447c87630842 0x125c3a9875701b2 0x7746c688890ea2 0x21b201dc3790076) (w 0x125401d40dd9236 0x77617a8e908077 0xbb4259c5770b39 0x21862e28db68dd3))))) (q (q (q (q (w 0xd840dd89031075 0x240e0dd8cea91f3 0x283e16784210b21 0x23e616785c511f1) (w 0x146c185841f0a1d 0x107e24b85c503fa 0xc2405983e907b5 0xfa617682811566)) (q (w 0x2a1600980170c39 0x2b166ad86f1060d 0x218420f89f503ba 0x7762e28cf30f16) (w 0x171420f8c950e21 0x2f040ee85a310c2 0x8f41198df307d2 0xfa611e8bc083bb))) (q (q (w 0x23fc28d82810de1 0x2e425784e919b6 0x270a20fc35d0b8a 0x108436a88ff82b2) (w 0x1f5c3478655059e 0x19563ec873d0f76 0x171467984e7083d 0x23e43ff441f90c2)) (q (w 0x1ee44058421083e 0x19542d187c90e96 0x7741f48df31b06 0x32401d823b0466) (w 0x357a0eec49706f2 0x323c6ad441f8ab6 0x107c61b851709e2 0x227c2ad8b3903fa)))) (q (q (q (w 0x35c03a8140883f 0x181c5a182050c72 0x1f4c2d388011546 0x8cc11e841f12ca) (w 0xde406481dd1a42 0x1d5a0eec03b0466 0x8cc0ee875f1402 0x776064803b047a)) (q (w 0x33cc06c8dc31be5 0xfa444485c50466 0xfa60ee80c90076 0x1d7c3e98dc31c89) (w 0x348406c823d0fda 0x8cc06481dd07d2 0x249201dc4950076 0x125c6ad80111a5a))) (q (q (w 0x1cf416787d683bb 0x1ce416787b687d3 0x1cb41678d12883f 0x2c00a864489cf) (w 0x228c3a946078022 0x22262d187ce8cab 0x35d247cc11113b1 0x125c71349c38a2e)) (q (w 0x28062e28e0e93b3 0x4400580150c71 0x2ce60ac86d09627 0x20fa5bbce690075) (w 0x20fe38387eb0f32 0x1e2c3e783a30fa9 0x2ddc01d85ab0b52 0xf0474f87d28747))))))) (q (q (q (q (q (q (w 0x171472881610d1e 0x10843ea87cf1d4a 0x1f5c1f48e6d16f3 0x2ddc1d185ab0b52) (w 0xec17f8d8d0192 0x16a432f87d48747 0x75a1f4c2e70b56 0x17040848a6b03c6)) (q (w 0xf043e985171592 0x3a945bc82c70586 0x39b43ea87d70f16 0x3641f485ab0b52) (w 0x3241d18b77092e 0xec17f8d8d06f2 0xf043da403b892a 0xe8e1e086f483af))) (q (q (w 0x17021f4c03b1af5 0x197e66d850b072a 0x390a564cd790b79 0x1f9a5bbc4950ab6) (w 0x1f2c5bb8b798b46 0x2e3646e84b096ef 0xec1f48b770eb1 0x1f844e18b7896ef)) (q (w 0x270e3e58233047a 0x25e253aca75060d 0x2eae2e28cdb06a2 0x176c10d81f11545) (w 0x2eae28b8baa9547 0x240c255881d0fc2 0x1f9c55186531c1a 0x1f7c72181bb0b46)))) (q (q (q (w 0x1ef43d687cb0fba 0x270e24a84971386 0x2a8e3c78ea31591 0x25240fe8de31ab5) (w 0x25262578a870b8a 0x3a8460180d70211 0x2d3432781e503de 0x1714551851d0a3e)) (q (w 0x125c24a878f0fba 0x632551c4af150e 0x7841a98c291d02 0x271405c81e30392) (w 0x2a1c55184d10e26 0x17142d387e3095e 0x1f2c24b84950f1e 0x1c8c3ac873f1386))) (q (q (w 0x1f2c1bc8b7716f2 0x38fa0c6c03b07d2 0x3643e587dd1b86 0x1f766e18bec86f3) (w 0xfa43ac83790319 0x78c084403b8076 0xde62e2865e831b 0x2c0a1f4c5ab0e99)) (q (w 0x156c3bd465f8076 0x12542d185a70efe 0x1ac1e7455b8ede 0x33c1de83a70772) (w 0x18cc1fd83ff08ae 0x12ac70686510c56 0x1dfc1e087791756 0x156c3be8bfb0b46))))) (q (q (q (q (w 0x1ccc37587730eea 0x301c3bb876f0eda 0x197c24a84970ed6 0xf3e01d87170ee2) (w 0x1dfc3bd8949178d 0x1dd458185a30b4e 0x1dbc24b876b0ee2 0x307a1e7c3cf0076)) (q (w 0x21d43bc44578b8a 0x1c246e0455b89b6 0x140453a465f8ada 0x13642ad45098a12) (w 0x153c12e86848ab7 0x1bae29285c50786 0x166a384c273056d 0x169c3b747738aee))) (q (q (w 0x252601d877b0076 0x1dbc160828707d1 0xf3c01d82e701b2 0xa1c3ee8e5a9387) (w 0x168c2d5877f0e9a 0x270c3ba80d90ede 0xee01d83cf1292 0x1de21e7c5a30efd)) (q (w 0x2fbc375c3c10dd6 0x25261068d5a8fbb 0x546e049c383d6 0x205c69649c58de2) (w 0x2a8e19882ef05d2 0x3702564c1830665 0x12544e24b4d8de2 0x2c0088be296ef)))) (q (q (q (w 0x34b45bb4bab802a 0x6cc00a8b8896ef 0x15ec4f385be9713 0x6a40d6826a93cf) (w 0xb7c0b6833097af 0x145c551837897f7 0x2f6c2d2871086f3 0x3056198803a9547)) (q (w 0x3052625c5c514a1 0x348260ac03b02da 0x7721bcc379065a 0x312e2e28cf31896) (w 0x202262bc4bd1a11 0x1d92630c5a90b4a 0x2a8a630cc611d2e 0xba417785c514a2))) (q (q (w 0x294601d8c1506f2 0xbbc528825b1545 0xec60a837905d2 0x2946564803a86f3) (w 0x2946528837918d1 0x1ee440283c50d39 0x12f45d54ac98b4a 0x3584696864f1a12)) (q (w 0x251c5d5c5c504b2 0x305417782e914a2 0x2eac63283790076 0x2944177837905d2) (w 0x312a1bccc150076 0x29460b68b3b167e 0x33ba5d5c5c51c2d 0x2cfc625c1dd1a5a)))))) (q (q (q (q (q (w 0x356a64ac5c502da 0x34b42e2892519de 0x96c64a4ceb951a 0x294601d8a5104c2) (w 0x376449285091779 0xccc08d8aa504b2 0x5b464a8a9503fa 0x168c3e845098b8a)) (q (w 0x30541748508977b 0xde652883790076 0x29441bc8b3d18d1 0x125c01d8bfb0076) (w 0xde671085be8077 0x142635d815f0ef1 0x1d862d385ab0ec1 0x294635985ab0d4d))) (q (q (w 0x1d843ab85a90fa9 0x2fee089891e8ec3 0x305635985a70d79 0x2d3600a8d2d1699) (w 0x54008800b0df9 0x1d742d587d0992b 0x2c4e3f68b1299df 0x34626bcc3610ff1)) (q (w 0x10ac3db4d1984b6 0x48440b4d8f8d5e 0x36de0be8b409b5b 0x16ac64ac7cf1929) (w 0x10ac3b14dc397b6 0x346668c89469bab 0xf044b14def9b6e 0x79c0f689638b8a)))) (q (q (q (w 0x2bbe16d8aee9c07 0x32542d58ceb17b5 0x35a2675c4971bde 0x125c68c4def84b2) (w 0x33ac73281dd1bde 0x9e43b04ceb8932 0x279c19881350582 0x33ae24a8ceb05ae)) (q (w 0x227c6988d5b060d 0x383e24b89469a33 0x23d24f4c17113d1 0x383c1308335026a) (w 0x33ac16e89e90b8a 0x1ac40ae868c91eb 0x1a4e3498d6493d3 0x19ea675c2591b85))) (q (q (w 0x227644e869f02ba 0x181e6ab81530c0d 0x1daa054c0a9017d 0xfa23eec4970fba) (w 0x23d43b787dd17f6 0x1f7647a87dc87d3 0x15ac1cd83d70909 0x31ec15085bf1826)) (q (w 0xfa471c87dd0552 0xf5e47a876f0932 0x1bac5f789e71c71 0x12543b784970ed6) (w 0x1daa1ebc8f507ae 0xf5c47a84971c06 0x4d409f809c87d3 0x258c0f281ef0586))))) (q (q (q (q (w 0xf0c3bc868504c6 0xfa424b876b0782 0x2f921ebc8f507ae 0x29da1f4c495148e) (w 0x202a375cb1b0422 0x1a9a3eec6c10856 0x108c3e448f59baa 0x279e2d189638d82)) (q (w 0x2c6e58983c11ac1 0x32545f2c5a30e21 0x1eac034868e9827 0x359411f821e9acb) (w 0x35726e1c7d30d1e 0xfa414382d71ad6 0xc2a1f4cdf31cd6 0x54c36c4dd58226))) (q (q (w 0x2f22303c6071aae 0x2fa1ebc3d707d2 0x2fe094812d07ea 0x29ba1f4cb850de1) (w 0x1bc4470417d82fa 0x14b428b8d0891c3 0x380e013899a9a13 0x3572707c5ab0f55)) (q (w 0x2af41974d5d85ae 0xa1c6b58d5d141a 0x39c077819a9c4f 0x8647138e6a9c6f) (w 0x27ca713c32107ae 0x200271cc32107ae 0x1ee271dc8050b42 0x38ec1e087b50b42)))) (q (q (q (w 0x38ee40788028b43 0x168260bc1a9182d 0x27c22d0ce391c4e 0x16862d0832107ae) (w 0x440d9800b1a65 0x383e70787529a67 0x26e43af4e278782 0x114a713ce271c73)) (q (w 0x38fe20984170706 0x1d5a721c5731435 0x2a840cb4c35986a 0x356c1a2870505ba) (w 0x35ac2838ddf137a 0xa1c1848053113e 0x77c6984e4593d6 0x227c19782c10586))) (q (q (w 0x3946109826a9c8f 0x23c2653c4e5194d 0x347c209810507d6 0x315c378410581c2) (w 0xfae501827d1a5a 0x38ea62bc0b70201 0xf043d84e3b93e2 0x71c0f584d09caf)) (q (w 0x3986003811c9cb7 0x398e35d84230f85 0x1d7a6ffcdff0d39 0x16946164c339866) (w 0x39b60748a5a985b 0x311e62380ed0291 0x1b52616cc2d1bfd 0x1a43db4dff8b56)))))))))) (q (q (q (q (q (q (q (w 0x85468d4e798d36 0xaae1558526842b 0x20321b4c49706d1 0x36c5bf45278432) (w 0x25662498958901b 0x32fa375c5350dd5 0x14cc69c4b7f87f2 0x334e2488cd2997f)) (q (w 0x213268dc48f137d 0x14dc6dd484d8a6e 0x337e0b18cde9a73 0x11ca044c53f0111) (w 0x5946d844738b5a 0x2e629a80b89b63 0x17a68ec0ad1a39 0x14e46a7405f835a))) (q (q (w 0x1c9e29e87269a9f 0x31f26ddc4f11bd9 0x12546234c7d8b8a 0x321e25f8c86988f) (w 0x153a51dc1771475 0x12544404ded8a62 0x21a624888689103 0x369202fc16700bd)) (q (w 0x38c0cb4cf399e6 0x46c4f24da581d2 0x2a846c18a151d1f 0x54c3504e91948e) (w 0x25bc5bf4e978c8a 0x2d8a4b7c0ed0262 0x171a5b1ca650056 0x8446ad4e9b89fe)))) (q (q (q (w 0x3a8e5eb89ee9d3f 0x3a9e4f889f3128d 0x3aa619083d702e2 0xcc2657c25f195d) (w 0xf5c7534eab85ae 0x32bc58d4ea78642 0x27c44f98ea71bde 0x3aa4755832107ae)) (q (w 0xa144b78e1a9637 0x3b416182c11c8e 0x386e4f88bbe92df 0x5c470d89f30fc1) (w 0x1a0a723cb1b02ea 0x16ac6334e6f9cde 0x30ce7378c3318cf 0x159a653cb31194d))) (q (q (w 0x36c43804ea7868a 0x12a451784509d53 0xe42757cc711d5b 0x3ac6553850d0a6e) (w 0x1d52759c0e91271 0x391c19843b18762 0x349e44f8d269d6b 0x3aac75a82dd0ec2)) (q (w 0x325275ace471be6 0x3ad275bcbd50b4e 0x267a75ace47159a 0x8346ae4eb99c8e) (w 0x2a8a75dc28713d6 0x2b245d84aa385ae 0x3aec551825913e2 0x3ae472383330662))))) (q (q (q (q (w 0x2bc2b64aa39d6a 0x2a8e4f98aa2815f 0x112564ce090f09 0x386a022c4a912c2) (w 0x25863f0864f04b2 0x30ca633cc671cdd 0x27c47228e47195e 0x2a8c75a8a0d0b8e)) (q (w 0x9645d84caf8432 0x11d45034e0997b6 0x12fc4e24e1b894e 0x319c12c8d2d1c36) (w 0x2c6c19989611c12 0x27c47228e471d56 0x2a8c75a8a0d0b8e 0x171c2968caf0432))) (q (q (w 0x271674c876292c3 0x2a8e0e6853d19f9 0x1d563aa84210eb1 0x14e41008a9317d1) (w 0x319e65c80c89527 0x73429e88ef0e4d 0x10e6e680428e4f 0x14324b0c9610191)) (q (w 0x14e40644caf8a72 0x1f9c21087c89b9b 0x1d8c68b87589c13 0x35ac6ae8e909c37) (w 0x28826aecdf3050e 0x1a52510c341069e 0x6042544e47878a 0x35766ae8e6a9d23)))) (q (q (q (w 0x4726f4c1a91bd1 0x305a51cc1451472 0xcb44b74c1785ba 0x34624b0cd5d12c2) (w 0x258419789ef05ba 0x349a4b0cd5d17da 0x2584755833105ba 0x39142e349619aba)) (q (w 0x258665c8d5d12c2 0x399a4b7ca491405 0x6246194a039636 0x29264b089f11406) (w 0x34b425e86f10ad1 0xcc268ccac10b7a 0x33ac6194d279492 0x33ae23e84a69867))) (q (q (w 0x27c47558c330665 0x25845248d2705ba 0x29262d4875e92c3 0x200c3e184210fc1) (w 0x349e12683349867 0x258650689f312c1 0x356a6a2c2851a89 0xd145104e9983ea)) (q (w 0x6fc65b4a218696 0x34360cb8d0c996f 0x39c2b583ef1c7d 0x3ad61ec8ad50512) (w 0x28f203fc07f101d 0x18e43508eb985aa 0x1a1275dc61d0dda 0x58461e4ebd82ba)))))) (q (q (q (q (q (w 0x57c3534bf597ea 0x262c4cd4ebf8e9a 0x39c4c6498b850e 0x5ac4644ec1850a) (w 0x32c60708cb09d87 0x16c62d985b111a1 0x360c0cd8d231429 0x3b1603d89cc91a3)) (q (w 0x18ba763c07315a5 0xedc5b84ec988c6 0x3b360ff89ea9d97 0x1db43bd8ec90edd) (w 0x1bb46d886cb13ca 0x30c60080e301da 0x1aa421583cb0d0a 0x38c4c58e5881c7))) (q (q (w 0x5346008ae481c7 0x341a071c76901c6 0x39f2431cc0110c6 0x38a0fdc30b03f6) (w 0x19e2071c96110c6 0x20f451e83cb05aa 0x1af476486b290c7 0x28f416a869f0d62)) (q (w 0x1b6c76487d09cfb 0x279473e87fb0f82 0x30c07688631b62 0x52c03888629cfb) (w 0x218e07180c91cfa 0x218c75d82850611 0x3aea431c0c912c2 0x2584431811b0232)))) (q (q (q (w 0x279460a48638192 0x27ac60a4e7d8856 0x1a842158e7d00a6 0x218c2158cab1d82) (w 0x1ab46cc48638932 0x5340ac815f0d3e 0x1e7a071c0e310c6 0xc240cb82870b4e)) (q (w 0x218e06986fd0616 0x262c18482851cf5 0xa140cb486390c6 0x218a73dc30b0612) (w 0x46c431c0e31356 0x46472588d69357 0x218c4d580d91316 0x5c73d40e381c6))) (q (q (w 0x464089864490c7 0x357a725c11b1357 0x262c6af4e7d93ca 0x39f60718e7c9abf) (w 0x18e25c7cb8f0651 0x218e0718e7d10c6 0x46c31c80ab1abd 0x2942071c0e310c6)) (q (w 0x39ba431ca3d05aa 0xf2c1e08e0f1d8e 0x3af43544d5f81c6 0x38c4b08b029cfb) (w 0x275c56a88d49d77 0x235620c84211b1a 0x218c737816b1a0d 0x3243b088d50796))))) (q (q (q (q (w 0x3aec6af80e319de 0x5345748e8890c7 0x218e0718d5f10c6 0x106421084131b19) (w 0x28f41638a8e91ab 0x33bc05580b311aa 0x2c0c6af80c91d12 0x23564b080e310c6)) (q (w 0x52408880d90d3d 0x263c74449d7809a 0x5340ac815f13ae 0x25844318b0311aa) (w 0x38c71c486381c6 0x12c46a040e390c6 0x14e02980551d9a 0xbf2431ccb10d41))) (q (q (w 0x28540d081a501e6 0x218e1fc8a2110c6 0x19ba071ccb901c5 0x46c32b466f8956) (w 0x38c71d48d58232 0x275e760886281c7 0x32da385c70b06b9 0x9442a74a2184a2)) (q (w 0x9440df822a951f 0x146c5f94ae98a66 0x2c165828e7a8a37 0x282a5f9c1990611) (w 0xa942df4a0b816a 0x23464f288d09963 0x15b2603cc070ed5 0x38a65bc0b10166)))) (q (q (q (w 0x57c33c4d0793e6 0x5644d54d5f82c2 0x120a4d5cc010236 0x55c3424e3b8e1e) (w 0x33aa4adc95b0d96 0x79c74c4ceb8302 0x105274cc22f0462 0x245b14ebb8062)) (q (w 0xd4428e8a3496c7 0x14fc0458eca9d7b 0xa241ec856c9d83 0xd141a0840e9d8f) (w 0xb1406c82fc881f 0x6840ca8199142a 0x8f444d4ec9834a 0x66c5c04ecb90b6))) (q (q (w 0xdbe1b78a3715fe 0xdba51bc3c50d1d 0x14dc4168847071e 0x1fd43d1835c86df) (w 0x103a416c4350866 0x96c6ad4ecd886a 0x27fc4c184889d9f 0x25ec4d344898e1e)) (q (w 0x3ec4658c6e93ff 0x6ec43640fb82f6 0x3b4e0aa86789da3 0x3b1252dc0eb14b5) (w 0x56c33d4ed581b6 0x3b443fc467b82a2 0x3940de4ed18e8a 0x3b4e769869e837b))))))) (q (w 0x24e2686c1a31a19 0x68467e4ed781ae 0x2ea40cd8ba9032a 0x34360cd8d0c9753) (w 0x62394ced10e51 0x5bc2524ed982b6 0x1db7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,886463599420017561080559157320),(29,123160269013145),(32,7822338328240803946633),(33,72846562074686396581355654),(34,557140119555420342278094463116),(41,8486344547653771288715),(45,8117346603139205382289),(47,869294244422115472),(63,74959857829633376278945889),(68,932341341542989959),(74,53198639728292136364368008),(79,8596975459854200217740),(84,954862089062776981),(87,1094498966211584147),(92,8966162581944348033224),(93,8117382631936224346265),(95,54407565547911714012545164),(100,1425454),(110,93698650647388621143105574),(113,74962256289212361784475745),(125,5050921698178590417467968480026775),(130,549710667369896746673241292953),(146,121508115734677),(190,132504104444049),(198,65288783422209257534333078),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(207,14905419600110310195234),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(217,107214464712872),(222,1094496769738989715),(233,71939609680754869359984774),(234,1035927981531660455),(235,1089984367172657249),(236,1035927981128999046),(238,1026943322667974824),(249,1342104577746755594),(251,8892204438074592379026),(253,8412557571358463312011),(259,837765199746654346),(263,6899861494274374975636),(266,130302598029450),(274,100067437764751),(275,1076466425558990991),(276,55012618834602977764950150),(284,13577348635934796931113),(288,11806208971389213605905),(289,16980517084),(307,7084346957107501006992),(310,1080969475564880016),(311,299615645646426766220475121711),(315,11289920815357093109778),(317,101167352160403),(326,837769598330101906),(327,1089971177462849682),(328,8929061902373466046630),(341,134700644655253),(399,2515266397298923014271456770277404),(401,7627097171416228316220263823319101),(420,14942313105852063088706),(433,23757471843),(435,1121523315976560841),(436,132505044328583),(439,8523395679932774998210),(441,8781695141206782566535),(443,1035945575865450695),(444,76473745668175471400386712),(445,1035941177416278150),(446,1035947225669755014),(456,113263389532298),(459,130857051988138),(465,7600716159789227188321),(471,113813011087502),(472,9150548933144977547322),(475,13893132463),(477,123314603015258981706301506),(484,123314123386407213305405457),(487,138551350747200),(491,122607828213824),(493,117661972979858),(494,133055135768722),(498,14564352151),(500,6789212565475876470904),(501,4929214862666153399429579972903080),(515,932325396946477102),(519,122060287959235),(525,122603130593370),(527,9150512902143969075257),(530,122408203798455938494070850),(535,9187505488733838868674),(541,8412692696941886718105),(543,9187505493132019597506),(544,8412728726838417309849),(555,1139534965505482925),(564,138553498763357),(565,122408351372412926619615298),(566,1049465169229701263),(567,614090803816416128956676489358),(568,16980385949),(569,85770296369245),(573,75264044999740252650471581),(575,9335079443521531822237),(579,138553499295900),(580,5111781311830805546177231046025416),(591,1040453574210543751),(598,123705394077835),(600,16242229475),(601,1121529912375050421),(602,206716307021912),(611,31435871654537908059422734),(613,128106460790951),(615,130857454854339),(618,23878683284360327426474001),(624,3023207),(625,616563661100750440629039333570),(627,74960116241692341310070841),(633,72846377841457033391915177),(634,113809990828177),(635,1080992019110232232),(636,1117020816129196200),(637,1117024664621220008),(644,8855301930079440609313),(653,16174669997),(656,1071969424813433002),(659,1080969473349263407),(661,1135039063399170220),(674,139104932995265),(675,16175186149),(678,8892402629997260775591),(683,931039112868091513011654033446),(684,1819518576525467666),(685,9334917258952989007936),(690,1121529912039489715),(696,13724936101522781667380),(705,1117027414004564148),(706,1117027414004367540),(707,1135043461982617780),(713,31435871654542306642878486),(715,131957033476281),(720,1135013221251162159),(728,37783248837967956473675808),(730,37783396393906147640672288),(731,7627097172625338603273428251639856),(740,2028448957264014187361744988487686),(741,14315123789751604543522),(742,2312442300355490579888528234397714),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,3449143),(747,299615645646426766220542205984),(748,2810167),(749,3547439),(750,3285257),(753,3449113),(754,3547417),(755,1090003058870198351),(756,3187043),(757,3187015),(758,1004405532986228875),(759,15101296856),(760,3186987),(762,2629935),(764,3481903),(766,106114617548960),(769,3055923),(770,2892087),(771,54408008319310178454085665),(774,3547447),(775,106115221545129),(776,80273610948675),(781,3547457),(782,1035908187906162790),(783,9150454355355659141272),(784,1094498417932353582),(785,139104933011676),(786,1089951383434608754),(788,3481935),(789,3514703),(790,1860035030454681622),(791,284755528881373903497283764246),(793,3514711),(795,3383643),(796,1080944184179867760),(799,3514721),(800,8965991420966903046278),(802,702641815480746012),(805,36574175493949131160223792),(806,3449191),(807,1008905284121591904),(810,1080977172749623354),(811,1116972981198831736),(813,3088753),(814,931037304349329544275680493600),(815,1094498968627798194),(817,1040428282691272873),(818,16711950489),(819,9335169525410422022298),(821,1697910392007360544),(822,4316799350066922192914),(823,68611004897670781668360230),(826,130857722667147),(827,100616656593031),(829,702640711069343769),(830,5111756551216299013700069774164103),(831,8191327264457543041159),(841,810742502202146832),(848,684627416971264024),(865,824256598411174023),(866,136902151168176),(882,129755929600175),(883,549701901440111325013126791222),(884,1121529912375025817),(885,133606166577325),(886,864771402066083904),(888,1026919683100868776),(889,1085498366912733360),(890,927821796849270862),(892,7896048721899956518998),(894,80273610948698),(896,1008886590141939808),(897,64080595611984007657504902),(898,1035943925054292115),(900,1396214294466838550),(901,5132063720829920483788770913091778),(903,133605831188693),(904,1135006073687965820),(905,71939646596776408078729384),(906,76473745663680668939780273),(914,16175136973),(915,1040432681274704047),(916,6288141257870824840332470433357874),(918,819754099772031030),(938,8265105217604838694970),(944,1982650),(953,1121529913448792245),(1006,9298275989428407902297),(1030,118207634554904),(1031,1117005965339533409),(1032,1117024664017289336),(1033,3383655),(1034,2941249),(1035,132504104575136),(1036,138552291049550),(1037,124259713802379),(1038,9150621011627119288416),(1039,3088695),(1040,9150666047626010296409),(1041,1950155949793017888),(1042,3449209),(1043,1445722007819452472),(1044,1445722008624889912),(1045,36574286156377732283760672),(1046,8302012232500166361208),(1047,102265051635847),(1048,3383599),(1049,8523395679932774531207),(1050,13872496542763753201752),(1051,15973843139),(1052,76472970819346635488239769),(1053,36573843430029008950460454),(1054,1080990364070625377),(1055,594245071879327059109264850984),(1056,3481959),(1057,100617260703894),(1058,1071978770998050887),(1059,127008023109834),(1060,614090803816416130059610947782),(1061,1121530463943147702),(1062,122059683897486),(1063,1071974922706886791),(1064,102816082608270),(1065,11142297321521979711530),(1066,1116971880479072353),(1067,828762948495417479),(1068,131947905630225),(1069,11806425149669892284448),(1070,1080949679992873053),(1071,702611024255623227),(1072,132506118103216),(1073,5030592245946530068857430998073478),(1074,68916963040788673358667911),(1075,8965991420966902775942),(1076,123706803404945),(1077,118209782169742),(1078,11437526296992653131814),(1079,9298276039463032791218),(1080,139104596893867),(1081,123708011364494),(1082,16980517096),(1083,1139543212849447082),(1084,1139547611231568050),(1085,1139543212849643722),(1086,9334921798841869369497),(1087,1013431975439237273),(1088,118208238657678),(1089,999912928475087002),(1090,963850593868234838),(1091,100616455241785),(1092,1876093),(1093,707150362641645626),(1094,1134987379708313724),(1095,837755852756664378),(1096,76472970819346635487969433),(1097,9335079445721964413122),(1098,1139531664957218976),(1099,8781690611216795689130),(1100,657604169670803534),(1101,1445681871819423758),(1102,702645114417979425),(1103,2072805),(1104,3383607),(1105,1080966171660509242),(1106,1445686270402904086),(1107,19647073926779507122053142),(1108,16980418780),(1109,3449175),(1110,3383639),(1111,3088727),(1112,819735405792378934),(1113,9150548936445525671993),(1114,1040432131183337622),(1115,12483739702),(1116,9187573042176412975271),(1117,9150593972441799458873),(1118,999912929280393355),(1119,16309330098),(1120,963869287847886934),(1121,14315123807345938333762),(1122,7121285487298574753916),(1123,999887088743817363),(1124,999901932352118931),(1125,1139547611231617208),(1126,15973753047),(1127,12550815883),(1128,623996742166607659126800662662),(1129,864771402401169472),(1130,1116995522328051832),(1131,102814740168794),(1132,1071959527463968934),(1133,122060220686486),(1134,136905372827879),(1135,132504104665263),(1136,626472924476817994559859818664),(1137,133606502359210),(1138,15101190319),(1139,1139547611231748312),(1140,2941271),(1141,123708011618457),(1142,1040432130981970062),(1143,130857387450534),(1144,116560246309013),(1145,16309330130),(1146,9150422813660022513722),(1147,16711983288),(1148,707149264204210315),(1149,1085498366644265136),(1150,3481969),(1151,4612122915974116999197),(1152,1040453573605965959),(1153,108202698242195238399959087),(1154,1116994424628682904),(1155,11806208971939372072977),(1156,1071974922706862215),(1157,999917325313589401),(1158,1035929631336022183),(1159,999917878962053270),(1160,79172421296218),(1161,131951059804250),(1162,130856783569091),(1163,1035927975893524519),(1164,12550750259),(1165,12549775403),(1166,8781650092012610896007),(1167,102816753819802),(1168,132504104665261),(1169,837748151007264784),(1170,1017936125158047882),(1171,842258352066740240),(1172,455616342022563348727372857480),(1173,16242032718),(1174,71939277553780504478728327),(1175,4464580488031405129753),(1176,1116998270905163831),(1177,1139547611231748280),(1178,13872496542762075086873),(1179,13208332681418425950255),(1180,113810192121991),(1181,132506990731465),(1182,130857051578507),(1183,130857051480203),(1184,1080987069696835662),(1185,299601136617913825975664427040),(1186,96718529974000387191210001),(1187,131955220938849),(1188,1026919682966642856),(1189,8781582527024762052753),(1190,9335137990867450216649),(1191,1090003065044353121),(1192,963849492678582358),(1193,1071952929991499918),(1194,11437765008663691845682),(1195,132507124957233),(1196,138553432137806),(1197,864776900026572833),(1198,8264825944947636494359),(1199,123708011397270),(1200,136354341593271),(1201,9298122867041077305433),(1202,1080959577744744497),(1203,8855301948225745174700),(1204,3023191),(1205,1139543211842576529),(1206,1040449725315760270),(1207,8486331036855090684078),(1208,1026942225639629000),(1209,864770300876283968),(1210,1080969473349509184),(1211,8855450570860664578112),(1212,74962293218737005958824136),(1213,8412728726839155589314),(1214,139102986379445),(1215,134702725243050),(1216,1116998273120706712),(1217,1026942225236975816),(1218,13872496542762007986201),(1219,75264635363109006095352008),(1220,1121515066820534441),(1221,73450729886136376067539078),(1222,8486326530506415587462),(1223,69521425806464304645562502),(1224,1121520017173307552),(1225,8855306449626147848336),(1226,7379566907784518795403),(1227,999887088542425227),(1228,8539496118570289373311757392994342),(1229,1094477526070509718),(1230,1094477526070542490),(1231,106115154387104),(1232,1080981564085100561),(1233,139104060383445),(1234,1049462423135264928),(1235,123709555335328),(1236,15503966415),(1237,7084391982655930638369),(1238,123707608735891),(1239,12986944727638752886809),(1240,1121530462063894697),(1241,136905573990569),(1242,623996742240588306150480822446),(1243,124806851911818),(1244,16107044923),(1245,8154384215269987958920),(1246,1094498968359362743),(1247,1013431976714576017),(1248,134156727935186),(1249,1049464069583937707),(1250,16644522104),(1251,1121528814340202672),(1252,106115221397657),(1253,589328979572240649896141840526),(1254,999883239983292558),(1255,1099011914909311159),(1256,96718234826095207838384153),(1257,999912927468404881),(1258,101167352135815),(1259,337598327834259233669277675115906543468678),(1260,1135029709966286945),(1261,1544765462205054998),(1262,1396214294534086678),(1263,13208413754460270772294),(1264,1013431976445812881),(1265,1121530462130938039),(1266,1094477526070411403),(1267,9298122867039265316953),(1268,7895891089862395871265),(1269,133603213631658),(1270,133055471313042),(1271,106115154485424),(1272,1818831),(1273,1974494),(1274,9187505488733100589209),(1275,71939794157218200886567112),(1276,569519521424225367597751271618),(1277,8191327234217752035463),(1278,113647329078528383396937784),(1279,68917073721254765286408352),(1280,1121528813333061777),(1281,123158255845559),(1282,824256049930616982),(1283,1099011914909532372),(1284,2515308503280075497729613917339700),(1285,116010826260627),(1286,1892574),(1287,113643491624268673533354039),(1288,8781690634856899731625),(1289,1121529913046130869),(1290,7158165463545855164550),(1291,1121530463808970968),(1292,1139547611231781084),(1293,9187577558973266985127),(1294,1121529911972389045),(1295,139104933011692),(1296,8892402600856377434251),(1297,15101264065),(1298,9150670557827942875336),(1299,4665511348960878666577369881968834),(1300,626470808782846692116961804482),(1301,36573843362462369485094944),(1302,1139544312227045589),(1303,123709958037664),(1304,12550815901),(1305,1532043),(1306,76473561164708137047490754),(1307,79172421238863),(1308,72241508914100322320957586),(1309,68917073752772812697968785),(1310,299615645461891771489036132384),(1311,596759038729228549665967243296),(1312,16175128798),(1313,1121529912375042229),(1314,1134986279256858703),(1315,133603012305043),(1316,131953878524016),(1317,133603213631642),(1318,8781668103664690380938),(1319,12550815917),(1320,12483493912),(1321,7121285480150943867004),(1322,38219929817918142491045490299267252418),(1323,12618009843415447429145),(1324,72844938756707061037490322),(1325,999917325514842247),(1326,123709487784078),(1327,122056529264663),(1328,1843407),(1329,594269556353898501132059508880),(1330,999917328870269063),(1331,1071986468854669517),(1332,139104395927753),(1333,8966180596343327277250),(1334,1094507216106086601),(1335,132504104468625),(1336,11437526291494759243798),(1337,8412683683694915371161),(1338,9335147005764091469994),(1339,133606502359242),(1340,1139544311555875029),(1341,1139544311555596466),(1342,7564079388915934544008),(1343,1445708812874612768),(1344,4464548965583463874585),(1345,1071983720075436198),(1346,126456924520550),(1347,1139544311555645621),(1348,76473524280231585990164684),(1349,102816082534539),(1350,12550643851),(1351,1085498367919120553),(1352,1013431976714576029),(1353,1135039060043497647),(1354,12550774938),(1355,123709823836320),(1356,16980345005),(1357,123709555400864),(1358,9335137992517187346592),(1359,139104932823221),(1360,1094477526137757831),(1361,74962256293718160435437736),(1362,1089973926376145066),(1363,133056746307754),(1364,1085498367650767017),(1365,999917328870719511),(1366,1121523865061089449),(1367,1139547611097399465),(1368,9335174029561080512725),(1369,1121529911972421813),(1370,139104933011682),(1371,53199119357155448965939336),(1372,139104597450925),(1373,16980541681),(1374,73450729886136926427553966),(1375,102816753819818),(1376,16980541613),(1377,132506117841041),(1378,1026923531458674856),(1379,9335079442972581363906),(1380,188030850195478),(1381,1008927826257715356),(1382,136902151168160),(1383,7121285473553404272764),(1384,594283158540468290710104785064),(1385,122059683381387),(1386,8966117537701804040339),(1387,9335137994166119268546),(1388,139104597336235),(1389,9335151481867203108922),(1390,1094477525197996179),(1391,139104933011697),(1392,73450139590326567721648266),(1393,1949903),(1394,999905782454812826),(1395,8965991420965225054342),(1396,1085468127255675049),(1397,11437373169657520111641),(1398,9335079445721360433346),(1399,1139547609419407541),(1400,76473745596118427655225504),(1401,139104530170037),(1402,139104530301109),(1403,596759038582136555363808903362),(1404,999899733328863374),(1405,999912927468372113),(1406,74962367014717751138255046),(1407,67103352950434546278785162),(1408,999917325112164487),(1409,12886425664),(1410,7158178974346683564166),(1411,927841586380546102),(1412,819741454247182390),(1413,819734304602578998),(1414,1080963972637048849),(1415,1080987068085690422),(1416,4612122915974116933661),(1417,1080962878159519856),(1418,1116992773347090489),(1419,102816284008602),(1420,873792346357121158),(1421,12953509985),(1422,1080977172481187894),(1423,8412728729037172129949),(1424,122105197422654854925770786),(1425,133605831155925),(1426,8781442908838773792903),(1427,12550791322),(1428,133606166700245),(1429,1085463729074946190),(1430,119311374639250),(1431,15973671119),(1432,75264524646614667106132162),(1433,8781695141208057569449),(1434,123707608768654),(1435,133603213615274),(1436,7600761173241754034209),(1437,106114684625049),(1438,106114214731921),(1439,106115020095641),(1440,106114483224721),(1441,133603213394067),(1442,138550679658550),(1443,16912924726),(1444,36574175471422335722389542),(1445,122609908498510),(1446,8966144558197707735208),(1447,1121529913046163637),(1448,106115221553297),(1449,122056059527303),(1450,12550750355),(1451,869296444452053046),(1452,1896072624640639014),(1453,1103514961828012178),(1454,4827785482278861670450123736801302),(1455,6715263404610951700495),(1456,132507124490413),(1457,8929224049000266719367),(1458,8265109701964690702432),(1459,873796744135131270),(1460,8966135548799832473746),(1461,69521425950599287017750662),(1462,1080987065535692879),(1463,337600155806741837421720887645652851818528),(1464,71938244391981243870298246),(1465,118207634554970),(1466,684600475714592801),(1467,8966144563145510060200),(1468,138553498271835),(1469,118210050654355),(1470,8781690629910171271334),(1471,968376736503939206),(1472,1040455773166624934),(1473,1139544861177446556),(1474,15369437304),(1475,11031603344631304355874),(1476,8412544060560386654376),(1477,123152886349841),(1478,1121529364297384163),(1479,19647258394225192691089440),(1480,1049460773398061206),(1481,1445686270402904102),(1482,91277699765998297211592721),(1483,1071983720074961031),(1484,8523395679932774949014),(1485,7896075754493575372886),(1486,963870386017198219),(1487,873799495061913738),(1488,8486511180284925698087),(1489,9003020029747459407968),(1490,84122774093914),(1491,122059683840142),(1492,614090803816416118512590930058),(1493,1121528813333258409),(1494,999887088743727243),(1495,9335174031210079281335),(1496,1080977172750008378),(1497,1080977173152276544),(1498,1080987069697228864),(1499,16913268832),(1500,138553498411087),(1501,16913121358),(1502,15436062822),(1503,1008919575893254240),(1504,16913399920),(1505,138554573062223),(1506,8929021365024385925136),(1507,1080969470195392576),(1508,16913006656),(1509,255035295166715121084143968278),(1510,1008923978100514902),(1511,999901932352151702),(1512,138552290271310),(1513,132506319167658),(1514,1089970077414260850),(1515,1080963428250927248),(1516,564559297937638673671957897362),(1517,837768498281513018),(1518,999895335282352263),(1519,1080966170452377617),(1520,71939498793112749145948328),(1521,8855094756801476567119),(1522,1135006073687965787),(1523,12550750347),(1524,8781523980229606236330),(1525,8781523980229606236333),(1526,139104865894573),(1527,864790096045736000),(1528,824256600088977543),(1529,7158178958401818673286),(1530,7084337934513203847201),(1531,1085464278964977830),(1532,999901931882307726),(1533,102816753819805),(1534,123709823836313),(1535,36574286124867380446691360),(1536,864793943195304000),(1537,71939609680763667063554182),(1538,1094505566838505638),(1539,8486466157489234174016),(1540,1094505566905884838),(1541,1071958427885191337),(1542,132502896615566),(1543,1860043827621675046),(1544,121510397894802),(1545,138550546104488),(1546,16241590296),(1547,8929264569304701395113),(1548,1135020364117319697),(1549,1117024657036926993),(1550,139104395583661),(1551,1139541562776576173),(1552,1139541562776477869),(1553,139103388950701),(1554,102816082665626),(1555,139104396001450),(1556,1008891537675518010),(1557,123705327009934),(1558,1135039059976126561),(1559,131947905630287),(1560,131955220553818),(1561,9150666047630171045977),(1562,1008908581582118970),(1563,139104396050608),(1564,999917325514940563),(1565,601708380518645410685210747014),(1566,96217066496016),(1567,1080977169931051024),(1568,123151342755857),(1569,123158389186577),(1570,1017926778034184330),(1571,968374535937212561),(1572,79171347497039),(1573,8781654595064428855464),(1574,1139544862452531371),(1575,138548934877277),(1576,1089950282312196193),(1577,1117024658647875681),(1578,122058341351563),(1579,55616491367525793297227912),(1580,927825093705531409),(1581,869297544567840928),(1582,927825092631789585),(1583,55617118610871343442477204),(1584,16913416378),(1585,1071980969685639343),(1586,1080987069696835680),(1587,1818670),(1588,131956429406352),(1589,6494015114102747308174),(1590,71937580309207235918176398),(1591,138553297805468),(1592,9298172445125053251740),(1593,1071959528067948713),(1594,1121502421899878560),(1595,134156727574675),(1596,8781690634856295686279),(1597,139104060121269),(1598,67404772608979124358602918),(1599,132506319184045),(1600,123709958062113),(1601,9335115457474271305909),(1602,13577348635934797389872),(1603,76473598089726430063116454),(1604,134705611301043),(1605,1013431976446140561),(1606,9150670557825929183400),(1607,139104932954293),(1608,139104932995253),(1609,136902151110825),(1610,98967590600794),(1611,1085498367650685097),(1612,9187505488733570433170),(1613,133606166700233),(1614,1121529913381609641),(1615,139104933011687),(1616,9150548930945954291766),(1617,15101264032),(1618,74959009283906837427200087),(1619,5050916748534422449210336013197495),(1620,1008889887535603799),(1621,1117015867252736089),(1622,7896134288640320413774),(1623,129757540114602),(1624,139102986346675),(1625,576949579732942313738684973250),(1626,106115221545133),(1627,133605830647955),(1628,1818799),(1629,68917073752778312739192985),(1630,113812004118673),(1631,132502896590993),(1632,136904298733721),(1633,12550840467),(1634,6457112607209724887118),(1635,7158178969947227742342),(1636,15503966383),(1637,134702725243055),(1638,7121262966551994310710),(1639,564568668182836499153134264473),(1640,84122774093878),(1641,15101296785),(1642,1008925627905581208),(1643,130855776862350),(1644,16175055023),(1645,1071986468854546636),(1646,16174678189),(1647,86321931640974),(1648,9150454355355390812312),(1649,9298276039463032750258),(1650,1135020365459718241),(1651,1139523967234474062),(1652,616567892451844588970341572791),(1653,1139534415682609309),(1654,1071982620563849420),(1655,15436562534),(1656,15973785806),(1657,8892402621749917139120),(1658,9298194954321929101383),(1659,75264635363083714307678358),(1660,133602945056915),(1661,7084252339176946802713),(1662,74962256325246109491724454),(1663,792356585258722879859044245536),(1664,68917073752785460169080992),(1665,9298276032309361516649),(1666,1099011914909589718),(1667,9150621010532305518689),(1668,9335137993064527020204),(1669,12953518237),(1670,76171182144840392332361862),(1671,9150675058121249792105),(1672,39549157744366023161490262293113553030),(1673,1116991675178483832),(1674,15101075640),(1675,36573843403009611417452576),(1676,1139544862452252840),(1677,1013430876330533009),(1678,12550594707),(1679,968375087236792473),(1680,16980517040),(1681,76171477315281164759933111),(1682,1139547061408899245),(1683,869295894897696928),(1684,68917073748281861346967709),(1685,1089984369185931377),(1686,124806650757288),(1687,12550815787),(1688,8412557571359201657000),(1689,1026919682631073959),(1690,9187451429043555442858),(1691,106665178693807),(1692,132505044361386),(1693,68915671629080378624761991),(1694,1139547061408858292),(1695,101167351849095),(1696,124258371362986),(1697,9298240007917234692266),(1698,968376736571383955),(1699,1040432681274720431),(1700,69823878640316744065187990),(1701,13208413754460270772262),(1702,1085498367583584425),(1703,8375664084311025746090),(1704,1121521114201645228),(1705,616567892008974100318041473176),(1706,123709958062237),(1707,810742502202212376),(1708,824254950418882710),(1709,1026919682631098536),(1710,138555109679287),(1711,684626314707607585),(1712,927840490828922958),(1713,8486430115490425069607),(1714,927820694115704847),(1715,9150620988537844391975),(1716,12953452689),(1717,133603213631661),(1718,1360181098931675174),(1719,999887088542408839),(1720,11806425149670160719904),(1721,26296534901072137126412313),(1722,132506990665904),(1723,7932973744041330139274),(1724,8855473044873370263623),(1725,15033172027),(1726,16711983320),(1727,8302030247994227081244),(1728,837769598330101899),(1729,138555110088899),(1730,1099011913835569335),(1731,279794095952431733781381193750),(1732,1116988926331912283),(1733,15101141145),(1734,14362820694),(1735,9150512885652569923662),(1736,788217906056077447),(1737,15975425339125202829350),(1738,1071963376492871855),(1739,549710060877723473718491005014),(1740,999905782454812829),(1741,14362239062),(1742,91284893901607603404111910),(1743,7896017208799139078230),(1744,7896048723000072126550),(1745,1013431974969696413),(1746,873798944500670602),(1747,1040453573605990535),(1748,999895335282360465),(1749,14362320982),(1750,8892326045160135958683),(1751,8781582524825738797191),(1752,122056327962763),(1753,999905782857687197),(1754,1121530463808970936),(1755,106114483200145),(1756,1121530462734844057),(1757,75264524651099022461124785),(1758,72846562317888475188486278),(1759,72846562317888475188551850),(1760,1094498968627724434),(1761,91282754745880577390796838),(1762,1008923971859169297),(1763,8265105221455813943382),(1764,963883576465211409),(1765,1085473625216540847),(1766,1957934),(1767,139104933011629),(1768,9187505493132355059869),(1769,136902151151776),(1770,12550750365),(1771,73451025232216983602512006),(1772,130855441146029),(1773,76473745663674069454094493),(1774,139104395600041),(1775,1139544311555612853),(1776,1139544311891157173),(1777,139104396042409),(1778,16980516913),(1779,1121523314298642585),(1780,8929061902373466005673),(1781,1013431976714248337),(1782,132506990534832),(1783,12953428113),(1784,1982589),(1785,2064626),(1786,16913465464),(1787,80273610948733),(1788,102816216883354),(1789,16912613392),(1790,68915671624575129729958038),(1791,10469466140),(1792,8412557571358731878568),(1793,8965959893569615552647),(1794,138555110080632),(1795,8781582520977380917383),(1796,9298167937122211668057),(1797,1071953479478657070),(1798,108202661326189092844003375),(1799,13825949774),(1800,119311374639259),(1801,1071969424813547693),(1802,12987052816778924843040),(1803,1121528814339891369),(1804,12550815919),(1805,5030592235062102064729209459638304),(1806,1089984369185931361),(1807,995398333932773533),(1808,75264635291046463315312792),(1809,8781438404139701903502),(1810,279800745413397015364444094489),(1811,131955221282913),(1812,1135039061318140001),(1813,138548666392600),(1814,16912678936),(1815,10201571352),(1816,138554706690072),(1817,8781474434036165386382),(1818,1139547609419391129),(1819,1022435325195247754),(1820,16107651184),(1821,9298253512118913179852),(1822,9335174031210079502548),(1823,614085967522769794793001386134),(1824,9187577551825501847724),(1825,76473745663680668939780263),(1826,626471110940523609084204081326),(1827,1035907086716551247),(1828,16912957531),(1829,102814740168732),(1830,16913186902),(1831,626470506440229363530265460768),(1832,8855504605810728960144),(1833,1139541004362924049),(1834,1139547061072363632),(1835,1035941171577012321),(1836,16241918016),(1837,8781690634856765464745),(1838,9187564045974891733137),(1839,8707890146113576337576),(1840,837755303000948871),(1841,8855401009271242760281),(1842,139103590678684),(1843,15033909344),(1844,2064443),(1845,2064570),(1846,999899733328797831),(1847,12483428368),(1848,73450656099160081632133255),(1849,76473450448212145971986577),(1850,16242098262),(1851,569521333742904006832356163752),(1852,9150512881256066572303),(1853,7158178974345274146950),(1854,7084234350619175419937),(1855,131951059804239),(1856,8965991420965426512006),(1857,1103507265045233832),(1858,1876027),(1859,1876154),(1860,102264380407942),(1861,13087752338),(1862,1597626),(1863,133603213631627),(1864,1013431976446140573),(1865,55617266144289887205113992),(1866,102264246083600),(1867,47153715432770366409023521),(1868,589328374371474593181169139854),(1869,15906619563),(1870,1094492919233421465),(1871,1067478468093370536),(1872,1040455773703315625),(1873,8855306450726129352848),(1874,14966014030),(1875,134156727894211),(1876,67708036959933376402341984),(1877,106115154485408),(1878,74961702850856956573515928),(1879,623996741502682515503047737496),(1880,8929287105445987958922),(1881,113811735707783),(1882,614091709994231467421266542739),(1883,133052987965608),(1884,299615645461891771488432029721),(1885,8191327264455261339783),(1886,9335151504965538259138),(1887,7084387477404552478753),(1888,932341339932147846),(1889,999901931882307729),(1890,999895334812565649),(1891,1094498968694874259),(1892,74960559017599351705911430),(1893,34154552733070276633559054),(1894,1121520017173307587),(1895,72846193216372715340259496),(1896,6288141257870824601636739226157103),(1897,5756068777309939965976),(1898,999917326521540753),(1899,113810192146567),(1900,44131105699797613446176793),(1901,1013431976714764441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e276ec1750949 0xd7276fc1190236 0x29c2770c7ed0f36 0x35c6154a7184e6) (w 0xd1400b8b689dc7 0x46c2564ee5868e 0xede1db8a4c9dcf 0x336a526c0eb1271)) (q (w 0x19ec7694ee98a2e 0x1a9c0a886c89da7 0x3bb649887329dd7 0xae01580270829) (w 0x3b4435841506f6 0x312662487ca90d7 0x1eb43b581610d15 0x1a3c0b0876e8d17))) (q (q (w 0x38a671487e69ddf 0x3bc635981510da9 0x14225bacb750edd 0xbac6854ef38782) (w 0x3bde0758b669deb 0x2d7277cc3c10eb1 0x1c3c2454efb85a2 0x3bf653584af0736)) (q (w 0x120a676c4b919d9 0x1a4277fc35106a6 0x357e6af86b502b6 0x38ea780c26118e9) (w 0x38ee53584af0736 0x1bca781c39b1449 0x34b2782c3951bb2 0x98412d832d0966)))) (q (q (q (w 0x14b41cd86f30a16 0x21ac730837a8967 0x21ae076841518de 0x338a730cc310f95) (w 0xa32783c1b10972 0x12546e8428d87b2 0x35f44c34dd19afa 0x127e24a849e930f)) (q (w 0x159c2b482eb0519 0x31d2146c9e30b3a 0x1f9a4c4c2f11312 0xf043f249e38782) (w 0x3c2e1268c749e13 0x2192693c2ef1a4d 0x12ec389486586da 0x121225dc4b90356))) (q (q (w 0x29ac257839b14f2 0x12a40b98e6e9e1b 0xbfc4f987d3078a 0x39ba787c48d0f56) (w 0x3c3c3e54f11878a 0x14b43854f0f8b56 0x2b2e1a88aca9e27 0x16ac3d58f13185d)) (q (w 0x27e41f3848506b2 0x12647348f0d1596 0x2a244a64f159e1e 0x30bc28b852d129b) (w 0x3a1423f85ab0f56 0x3c3c78a8e690902 0x19fe077867e9513 0x3a1656585171449))))) (q (q (q (q (w 0x3482787c5ab1861 0x12545444f1584ae 0x3c5e0aa868e9513 0x14b4676894d06b9) (w 0x8f4192494d8a2e 0x171c27e8c7a9e33 0x3ec0768ab505ee 0x224c07dcb9115e2)) (q (w 0x15cc4d985991afa 0xf9c2b98b831196 0x357c73e87709e37 0x13bc7878d7a9cfb) (w 0x3c6c23e8f0f88fe 0x16646be8a0d1966 0x32ce7348a890ae6 0x2b2c7868adf130d))) (q (q (w 0x1234787848d0ae6 0x15cc6be85991966 0x74a56fce691512 0xdac5418415005a) (w 0x34b2659c535095e 0x26cc14682eb1582 0x2b7c54485731196 0x224a146ce6905fe)) (q (w 0x2ce43b54a898866 0x2b2c7868f029583 0x2ce644f8a8895bf 0x2b7a787cb150655) (w 0x30bc78dcad70902 0x1f3c3d58a890f96 0x3c761468e690b56 0x2e0a78fc25f18e9)))) (q (q (q (w 0x39a42b98f2187da 0x3c8e1468f1d086a 0x10e4791889f08fd 0xa36734828d1e3a) (w 0x39a600b82ff1d15 0x360c241848d1d99 0x142a745c34d069e 0x39a41464ecd8b8a)) (q (w 0x273c14389b4851b 0x1a847738678936b 0x19ea734c15102aa 0x1a7c322811b095a) (w 0x1d4769467b9cd2 0x123433d80eb0292 0x25d43b5467b96f6 0x3c0c4bd8a549cd3))) (q (q (w 0x29562968cf1091a 0x289a78ec4370951 0x262a513c48d07ce 0x37ea75dc99b1d76) (w 0x1ee40b98f23878a 0x3bf452a85a31782 0x1b02792cc6f090e 0x12a420c84371d72)) (q (w 0x2f04405877f0ffe 0x188452a848d0b46 0xe6c1ca8e6b0dca 0x121c77e8a270916) (w 0xf3a793cf2518de 0x3c9c54d84370cf6 0xf3e2438e6b1e4a 0x297406d89270289)))))) (q (q (q (q (q (w 0x12340a881550d66 0x61416a86b29e4b 0xf142d7868f0b1a 0x185c41288fd190a) (w 0x136c0a68d710c2a 0x4143594f27847a 0xb1c16782d50e7a 0x16bc2c5858d0832)) (q (w 0x185c41288fd190a 0x3c9c7928d710c2a 0xe543728621047a 0x1f4c24584db0736) (w 0x3bf452a8a270fa2 0x1f5c36a876f063a 0xf3c3d587d90eae 0x121c2468c6f051a))) (q (q (w 0x12ac4378330820b 0x204c4aa84c504e6 0x164433986690c1a 0x1b043a581bb05a2) (w 0x2f0440587ff1a06 0x2a6c20c84370b46 0x1b943108d5d02ea 0xe6c0828a551cd6)) (q (w 0x3bf4513848b072a 0x21ca1e7cc6f090e 0x265406186fd00ea 0x176c3068dc3056a) (w 0x1acc16885910ce6 0x2dec54d8419086e 0x6ec3e984db02ea 0x1cf437286210fa2)))) (q (q (q (w 0xe541e787570fae 0x122c6ae839b073a 0x41477e8a55144e 0x4162438c6f051a) (w 0x121c1e7c48d13e5 0x1a540dd868090df 0xc7426a8b8f12ab 0x21ac0768eba863b)) (q (w 0x1dba26ac487091a 0x168c3d586d5063a 0x1a444d431d8a4e 0x1a740dd89d110d7) (w 0x1ffc402874b0d82 0x135418e87b90efe 0x5340b781730a4e 0x7c463784870c42))) (q (q (w 0x142c28885391446 0xe6c43789870abe 0xf644c1848b0952 0x35f477e84e3144e) (w 0x121c2468105086a 0x7d4378410598de 0x387c185831d8502 0x14bc6a644d58242)) (q (w 0x157e5458ae689c7 0xc22310c4951da9 0x242a18ec30b063a 0x3a42437c113092a) (w 0x66a44dc48d086a 0x65c183490b822a 0x157c08ac867022a 0x29fc4e8455f9516))))) (q (q (q (q (w 0x1ecc39c86af02be 0x242a4c1c7ad0ed6 0x45c08a490b822e 0x123469484a8822b) (w 0x5e60bc82fa822f 0x2c02513c4951b65 0x8cc5f44a558226 0x2a2e29c88cc94ff)) (q (w 0x2a6e1cd83950dc9 0x9445fb81c11b79 0x2b9e29c851b0de2 0x25642d189e31781) (w 0x15ac4fc828115ce 0xf9c1f983ed1b0a 0x38ec54d848319da 0x80429c8a8b1dfe))) (q (q (w 0x34a465949599cd6 0x14d425784bb0912 0xb3c4cc4489891a 0x1854640885a8977) (w 0x340c0dd82cf0976 0x1dfc3ff874b1016 0x123406485a31782 0x34a44ac83cf0912)) (q (w 0x12346948e91020a 0x168c3fb4489820a 0x242c46844898912 0x34a458f8ad50cfe) (w 0xa1c5068f07136a 0x41424684770912 0x27e223bc9591cd6 0x120a244c3e707da)))) (q (q (q (w 0x38ec77f84891e06 0x38a2468c49508ee 0x11dc468890b8b46 0xd641ad848291a3) (w 0x71474e8d2c92b3 0x38dc75d899b08a6 0x384c287820513ae 0x275e28389ea9333)) (q (w 0x26d41cd83951332 0x38ec77f84890906 0xf9c1f98d849333 0x266624a8998936b) (w 0x11de23b895911a1 0x41423b84351ba1 0x143c1198d6c88ef 0xe541cd852d0de6))) (q (q (w 0x52c68e819691a3 0x1d124f1c11314aa 0x242a4fcc7f90376 0x83a23bc47713e6) (w 0xa2c26a8d2d14b2 0x1c3c559856b1366 0x10bc1f383f507e6 0x25641008a9b0906)) (q (w 0x2acc4d98d52841f 0x11da26ac3e707e6 0xfcc4c34477892a 0x3bfc241842f1217) (w 0x374c6964a5992b2 0x142c70984b304c2 0x12ce1cd83950de6 0x3902573cdad1529))))))) (q (q (q (q (q (q (w 0xf9c1f9870f1566 0x397a259c4b30906 0x33cc1cd8ab304c2 0x2b9c259842f0806) (w 0x3c12201c5c512b2 0x354455e44b38a5a 0x14b437984b30a16 0x1bce54d83950736)) (q (w 0x4142468d291aa9 0x30ba387c4770f9e 0x1f3c24484831e06 0x1f2c71d8eff0f56) (w 0x2566387849508ee 0x17dc25584d916b1 0x14b4468850b0a96 0xf043e983950736))) (q (q (w 0x1d5c54d87210376 0x1354107803a91a3 0x120c217848914b2 0x38ec3e587d111a2) (w 0x1f3c082870f1dfe 0x1cf414687570f56 0x2562107c95908ee 0x1356082820f1136)) (q (w 0xf043e9840313e5 0x256410784d50f96 0x11dc3ab87ab020a 0x279437e420f851a) (w 0x2c7c56a867f1116 0x1d5c3e7848d1a52 0xf0437987d28807 0x1eac71d87cb1332)))) (q (q (q (w 0x41420184831536 0xa343ab820f136a 0x2a6c39085a108ee 0x26d420187cb0906) (w 0x41423b8757041e 0x27847754105851a 0x12ec30a832b1762 0xf3c3af84db047a)) (q (w 0x324659875d0376 0x1cc43b182cf1516 0x1662107c74d091a 0x3ee46589b101f6) (w 0x224c246820f0ae6 0x41423e875b1512 0x27cc5ef420f851a 0x322c14687530d06))) (q (q (w 0x4142468a89041e 0x228a107c28d0eb6 0x29b4451440395be 0xa343ad847f0ea6) (w 0x27cc4514477820a 0xa3410787590ea6 0x100c242420f892a 0x326c65944038912)) (q (w 0x1bce0b984a889ab 0x1722387c5e30c29 0x1b403580a30852 0x21b415a84dd093a) (w 0x228425d863f043e 0x184c30a86191062 0x1b616781bb0656 0x12f466484d506b9))))) (q (q (q (q (w 0x29ac53c848d08f2 0x135608284af1e1a 0x11d423c848d1299 0x12ec30a44dd820a) (w 0x1ce46b1885b0b93 0x320444dc7b109b6 0x1edc20f87b31512 0x1ebe24687af0ed6)) (q (w 0x6ec26d85c90655 0x1fa43fa823d09ce 0x3b840d881ab035e 0x6c623a84791126) (w 0x139e3fc8b950d2d 0x87a2e4c4db0975 0x391c0dd85c91cf2 0x184c30a883109ce))) (q (q (w 0x1bcc49889650656 0x10cc064848d1b16 0x17262e4861489cf 0x3243d784e70361) (w 0x135426e848d1972 0x1bcc4ba41b1820a 0x1ebc0d887751512 0x13742468cb90192)) (q (w 0x2c2a0d8c10509aa 0x1d14544848d0de6 0x3243d781b10e82 0x135426e848d1972) (w 0x2a2425441b1820a 0x534082848d113e 0x226c3d941b18362 0x20fa20fc7b7083e)))) (q (q (q (w 0x12741de83170852 0x137630a863d064e 0xdec012802b1375 0x19b42c7437b882a) (w 0x30c051837b0832 0x20942ea8ed1056a 0x149c11b823509ba 0xb3c0dd806d0466)) (q (w 0x1e6436e87f90fc2 0x116c40187eb0e0e 0x12ea036c41f0726 0x1f7c40e86150376) (w 0x8de16783c110b6 0x3c221bdc0db1399 0x2b2c146806d046e 0x2b7c20f8b0f083e))) (q (q (w 0x32e424280c906b2 0x2b2c26a81050912 0x3994742406d8362 0x29fc1954237820a) (w 0x1b624a806c883f 0x1f8226ecac10f59 0x512273c6dd02b2 0x1a4406d8b531852)) (q (w 0x1b5c0a881550d6a 0x139c1e08495029a 0x1b424a89f309ba 0x2f1a036c1b1051a) (w 0x1b43b8876b046e 0x278a036c1b109aa 0x171c320866714ca 0x44c1858309151a)))))) (q (q (q (q (q (w 0x1254082806d041e 0x6c64c9861e80db 0x29d211bc1751b16 0x8da26ec50709fa) (w 0x227c4498a891916 0x41403689f31972 0x251c0b88b6c846f 0x187c0b8894102e2)) (q (w 0x5b4529463d93e6 0x14440fe85ad0c7a 0x29e4242839b072a 0x171c26e8a87046e) (w 0x289c082806d041e 0x21f2036c20f00da 0x8de46f825517d6 0x142a26ec2611d9d))) (q (q (w 0x29e424283950736 0x1b624a806c8c7b 0x2fa4140824d0de1 0x190644f8201060e) (w 0x2e0a333c1e70e29 0x34b447044898912 0x10d407d88928cdb 0x1b455a84b90ae6)) (q (w 0x2b2c24440fb820a 0x1b426a857301f6 0x346207dc495020a 0x232c4d984d585d6) (w 0x16f444f839b085e 0x414036857301f6 0x49c04f8c6881f7 0xbb44b3830d0242)))) (q (q (q (w 0x140c6968d4f0502 0x376c4d88ab50a3e 0x10bc2cc84ef08fa 0x227c23f85730902) (w 0x11fc6ed89b109aa 0x15cc07d8a1f113e 0x1b6082820f00da 0x2c6204fc6f31761)) (q (w 0x2a2452589eb0cfe 0x3b1c4e784bf1126 0x2ce44f9809e81f7 0x100a04fc28d020a) (w 0x27c3ac8acb1e1a 0xa343a9875b020a 0xb5426d8e1a813f 0x3c6c3538ebf0ebe))) (q (q (w 0x1d7433f88650832 0x11fc3ac84771a0e 0x116c04f848108fa 0x1d343ad806d020a) (w 0x27e24a828d0ec6 0x41407d89d71199 0x218a07dc06d013e 0x114c75d80ef1d1e)) (q (w 0x2c4c5420f9d6a 0x38474e8d1f05c6 0x12141ac8a9b041e 0xa1c07d8acb1e1a) (w 0x27c0828d6b136a 0x44c52540e180da 0x1254036809f01c2 0x1d6419083d6813f))))) (q (q (q (q (w 0x1b404f8961091a 0x283472240e1851a 0xa1c18382010b8e 0x41404f80e1092a) (w 0x3b45c8409f80da 0x15cc59c88930b32 0x3c3424440e18eb6 0xa342b980e11596)) (q (w 0x386082809f00da 0x10bc4d88a4317b5 0x15cc2408dcf08fe 0x3c5408240ed8eb6) (w 0x2b0c6a883ea81f7 0x18f428b8e5d01f6 0x3b42468f0d0b8a 0xa34082806d013e))) (q (q (w 0x3ec790898681f7 0x2b2c78683c30d06 0x3b4070848d0eb2 0x15cc036828d0ea6) (w 0xb02070c105013e 0x35ac6a888cb07ca 0x15cc5d782871b0a 0x414036809f01c2)) (q (w 0x106440f883480db 0x6ec207879b10da 0x2a1438d85c50a5a 0x1da453b86e50a16) (w 0x5c4de88b10686 0x15b4139800d0026 0xd1c1a285670ade 0x128430f409f8f46)))) (q (q (q (w 0x3fc4e440e1886e 0x236c070848508a6 0xd341a7834b081e 0x16e42b9809f1d9a) (w 0x3a2c54389bd0ace 0xd1c1a283430ea2 0xb02036c28d00da 0x27e6fe8d31157e)) (q (w 0xaec0cc80270461 0x79c5ea40e1850a 0x3ee1a38ea681db 0xfa207fc4910b8d) (w 0xa40ec410584fa 0x2fdc236822c841f 0xd3e15482f6851b 0x26521cdc4910de5))) (q (q (w 0x123478e43e598e2 0x3b610680ec87d3 0xfae42d870f01ed 0x285a201c52f138d) (w 0x84c201442f8afa 0x1c145b5446d91ba 0x5940a244778012 0x43c31244898226)) (q (w 0x135647c8b53028a 0x18922becd211001 0x25a31ec07500e2 0x135434c467f824e) (w 0x1af40ac86df02c2 0x189234bc14d02be 0x1a5c06880d71b62 0x58435e86df0d32)))))))) (q (q (q (q (q (q (q (w 0x387234bc15f02b2 0x5346d88bad0106 0x35c06886248e0b 0x51c08987608e1f) (w 0x57434c814d0c7a 0x1c56382870f0d7a 0x13d43da8a6f0bcd 0x57434c87150156)) (q (w 0x534382870f0d7a 0x2f5227ac6970ef6 0x26c12c825f167e 0x1c3c03881470096) (w 0x54c0ab86bd0d32 0x1dec0a684f50dbe 0x5340a244f58d2e 0x21c70e469789ea))) (q (q (w 0x13408784d50c4a 0x4643b044d58292 0x1b7c0ab86990c7a 0x53434b814909aa) (w 0x18f40a444d589ea 0x1a6436f8145021e 0x135435e815d02a6 0x4a226ac14d09ea)) (q (w 0x129c3f140938126 0x37ca27ac14d09aa 0x1f8c27a869788fa 0x18f404b44f589aa) (w 0x315431ec11900c2 0x11e41c4876115ca 0x37bc25484a71126 0x1e7c3f88df11012)))) (q (q (q (w 0x1a6426a87e3029a 0x1af427a86df029e 0x129c4498df289eb 0x53443f879f0fe2) (w 0x13d4382c4d50fc6 0x1294092810289eb 0x1c5666784a6894b 0x1af40a886970dbd)) (q (w 0x1f8c27a877b0e0a 0x13543f184a709aa 0x147455344d5829a 0x127423187d489eb) (w 0xb5442d86190c7e 0x5940b586df0d7a 0x118e03e84d50292 0xf7c14f83c71411))) (q (q (w 0x163c24e84df0b62 0x1864412863f0b22 0xb5442d83eb0c2a 0x46c3b043df847a) (w 0x1af40b5870f028e 0x1fbc23180c307be 0x1cac03e84d50f3a 0xdea231c80703ae)) (q (w 0x1af41e087b500fa 0x118c210842b0f8a 0xec35e4463900e 0xfb42df45b182be) (w 0x180c13b469787de 0x28343fd45718ae2 0x180e26a82d5147a 0x512382cc8b1a55))))) (q (q (q (q (w 0x8f42be470f82da 0x1f122becdf30466 0x1e7c20c842106de 0x13d61c684f486df) (w 0xb0a38dc4971419 0x8040df82bf01c2 0x1fc4700475b8a72 0x2a6c33a83908ef7)) (q (w 0x147c54c8a950dca 0x17b43ad47af8b8a 0x1e7c3bd81bf1816 0x23b22f6c2010b8a) (w 0x1ebc37284b10752 0x17b4100851f08ae 0x75a2f6c7611be6 0x12443f141d7892e))) (q (q (w 0x16c43f141d783ae 0x1dee6f384b08b63 0x26320b4c169179d 0xa140ca46c38d86) (w 0x1ebe16182c10396 0x42316c62d0cd1 0x1f560ff8c2512a6 0x25ca26bc1cd09ad)) (q (w 0xf5c3b847e980ea 0x202616c82c087af 0x2e8a08ac1151d01 0x167a1e8c3cd07a2) (w 0x13a4789483f9552 0x1c961a883570e4a 0x12c2279c4f310e9 0x31ec2ce48639bc6)))) (q (q (q (w 0xe541c8489b8afe 0x440058d109147 0x356a470cc0d11a3 0x2a92476c2f505da) (w 0x14bc26748f9957e 0x2c54776494189ca 0x25662078786929b 0x624c3c52d106d)) (q (w 0x35824c9c013002e 0x285c2bf8aaf08da 0x148c1b38702932b 0x34b400a80110016) (w 0x15fc4ca846d11ba 0x14bc2678aaf097e 0xd9e50b842f09ca 0x151c6968d5b184d))) (q (q (w 0x10be298887509e2 0x309a0fdc11b03f5 0x153c1068a1f0962 0x32442988517085e) (w 0x2ad4495442f86ce 0x148c50f84b08a47 0xd9e1b3842f0a2e 0x354432c8d63181d)) (q (w 0x1ec428a851f0a86 0x1dac11e8a1f0956 0x383a217c4d90962 0x287c28f85031a9e) (w 0x232c473842f0e3a 0xd9c3d985230962 0x148e55f859c885f 0x10be2178c9f1255)))))) (q (q (q (q (q (w 0x228a381cbbd0ffd 0x376454c8a9500aa 0x7e471140558b8a 0x183e16e860e8e3b) (w 0x1ac24cac5a31929 0x53c3b687bd11d6 0x28ea4ccc15502ae 0x3b0c44249b18922)) (q (w 0x26c401d8b531b62 0x22124d8c7bf0f0e 0x12444d68b531dce 0x12c1f249b58f7a) (w 0x221403a80968097 0x224c08c82150712 0x1bcc2df830918aa 0xba43df8eaf0b7a))) (q (q (w 0xcc417582a90542 0x1e1c0a68d8d0922 0x2cd4089809287cb 0xcc4153833307ca) (w 0x1b4a049c14d1b1a 0x24c3de815317f6 0x53419882e90d62 0x97c19940939b1a)) (q (w 0x5345a080931182 0x5644da86b08127 0x24c3b68d8d02a2 0x1d468e888487cb) (w 0x124459a84ad0912 0x1bce1f286d31b1a 0x1bca4dac027012d 0xf943698d8d0226)))) (q (q (q (w 0x50406b8cc68de7 0x1ac44d8811300f6 0x1b4c37987bd02be 0x24c6c6876d07ca) (w 0x365a049c14d0f0e 0x2e6c01d814d19be 0x5843b681570da6 0x24c3de89e90d1a)) (q (w 0x13c1858d8c87cb 0x231c1f28885009a 0x55c3698b9b0076 0x27a434681610eda) (w 0xf960a680930f7a 0x35c38781131b19 0x1b4c5cd803b07ca 0x5840ab89e90eda))) (q (q (w 0xf96049868d0f7a 0xf940a68d7f094d 0xf940a684a9023e 0x230412d89a08de7) (w 0x124437948c785de 0x23ac46346f387ca 0x24c34683330662 0x3b5c0a687a907ca)) (q (w 0x1bcc36981550eda 0x1bce049868d029a 0x12440898d6f1669 0x26865668960918f) (w 0x5341f288c71b19 0x1bcc358814f0da6 0x2682379c0930d1a 0x375436948c7829a))))) (q (q (q (q (w 0xbac3588949029e 0x24c34687bf05e6 0xccc19881e71b1a 0x2f9c44249a1829a) (w 0x3634379814d1192 0x231c3df861f1292 0x534199833103ce 0x17c07849a19342)) (q (w 0x26643698da1028a 0x53419889a105d2 0x363437980930d1a 0x17e1f28491118e) (w 0x1ac436984910e29 0x17c3b6815b02aa 0x534049868d07ca 0x127202fc7bf0f0e))) (q (q (w 0xaa417c409388c2 0xfd406040f18b2a 0x6a40d6826887cb 0x16562488da287eb) (w 0x1b4e0fa824717d1 0x113a379c2eb0ee5 0xd3c2cf47738076 0x12443de434f8b32)) (q (w 0x371a2ccc68d0796 0x61c01d48c782ea 0x125c2488bcc9333 0x26c605983da9343) (w 0x28324ddc2810cbd 0x84c54949c79342 0x367c2cc445788ae 0x8b4107822a8b33)))) (q (q (q (w 0x27261008b36841f 0x107a2ccc5991b1a 0x1db445987c70b92 0x36ac3e486411c86) (w 0x150439d805f0f0e 0x8ac0f081b50f82 0x8042cc820f034e 0x8ae4e385c51b1a)) (q (w 0x142ef83c100dd 0x62c023808f000b 0x52c0a4821b0226 0x30c06380c51062) (w 0x1ac44e888a70c26 0x18c02f87850dee 0x1be11e83210932 0x5ac5a986f9028d))) (q (q (w 0x1bc4a8859997f2 0x18c38f873b0376 0xcc2037cd8d1342 0xf2c34685c982e2) (w 0x9da037c06f0eda 0x22846ce82b1033a 0x8f442d86131062 0x177e4fa88ca833b)) (q (w 0x672320c16f1121 0x169c2e785f30c02 0x1ac416688a7018a 0x1ea472687bb0c82) (w 0x1a34034806500ce 0x17c3c287870dee 0x1db411e82ff0f7e 0x1ac406188a680cb))))))) (q (q (q (q (q (q (w 0x17c0b985990292 0x1db411e806500cf 0x268403787bd1a2a 0x1cec0dd8d8d00c6) (w 0x124401d406f8e3e 0x2d4c62a8884833b 0x1ac40b5819d1192 0x36343b68ecb059a)) (q (w 0x1c7c39d81bb00be 0x172603785c90b33 0x1ac44e88d150ed9 0x1efc02f87870c82) (w 0x1ef41e287a91c9a 0x87c41886130796 0x1bc2e4868d047e 0x1be38f873b0376))) (q (q (w 0x1bc11fc9c70f81 0x6ec032821e80df 0xc8439d89c70f82 0x216c3098831047a) (w 0x17c38f806f058e 0x1963468dc51b1a 0x11c00d80a30009 0x166410d82b50562)) (q (w 0x1e1437b823f0376 0x20c411e83210e76 0xb1c42d86131142 0x23c02f871f00de) (w 0x1d4033400580ca 0x4643e088850376 0x5cc57289c70236 0x1e1c00287bd0922)))) (q (q (q (w 0x1c7c11e8d8d0e76 0x111c4f0400580ca 0x1442032cdeb1126 0x35c49c8c891146) (w 0x84c44283070b7a 0x232462a89c7041a 0x6740b68333112a 0x1db42d6806f118a)) (q (w 0x15a2033cd8d000a 0x31ec55f82a90a06 0x3634463861f0542 0x16660ba8dc4847f) (w 0x19c037823f1ce9 0x23e2033c0050eda 0x8fe1068213143e 0x1a3411f85990665))) (q (q (w 0xbc417588c11bde 0x3634002876d00ce 0x1732002ce4d00de 0x8ac65c4067852a) (w 0x107a002c0050f8a 0x12037c2010a72 0x73c04440059b36 0x15bc28a83228457)) (q (w 0x16664bf85bc8647 0x1c522e4cc7b1a79 0x1364415417b82f6 0x173e2a7854b0466) (w 0x89626982250769 0x31ea269c07d19ad 0x7b461b45f38a2e 0x1f0c4608261065e))))) (q (q (q (q (w 0x14c46e44601800a 0x61c34687bd0a9e 0x96c49089050306 0x1f0c2a28525102e) (w 0x31dc608468d800a 0x15ec358c5bf0ad6 0x180437cc2810def 0x18066c68e750d1a)) (q (w 0x22cc28b805f0b9d 0x1f0c2b785730f8e 0x18043b68e75000a 0x1455d87c28c03) (w 0x143e1852d0c02 0x18061f389b0800b 0x303a002c0051c99 0x2e1a346c6130956))) (q (q (w 0x214c6ce82cb031e 0xeea0c7c1bb0656 0x79c4a442cb877e 0x7621ddc3330662) (w 0x129a1dfc23112a6 0x51238ac4a919e6 0x33440a2471f9612 0x1db625789248e77)) (q (w 0x7345aa80530c71 0x8040e5879b160a 0x8c40268b0480a7 0x7fc003879b0a72) (w 0x1e6c3d741ff80a6 0x21474c47a983fe 0x1fb43d4827900a6 0x14e40ff82850c72)))) (q (q (q (w 0x382029c053058a 0x38615d8231009a 0x1e6c183830b0a72 0x18e2029c20100a6) (w 0x1d320ffc0e701de 0x86a15dc763059e 0x14e460547a9847a 0x19e4168869a8f5f)) (q (w 0x1f0612886628f7f 0x1f1e1998c5b17ad 0x172447c81e71d3d 0x1f1e19983310f8e) (w 0x721b3cad706cd 0xd8c1b787fb1a1e 0x17a421087c50926 0x1e7421488c30bd6))) (q (q (w 0x1ed41e3837f0fde 0x348200ec8070782 0xdbe6138d09041a 0x35021bfc0410131) (w 0x28a21e3c38f0406 0x1272214c7f10f3e 0x97c628401d803a 0x96c1308bd48bd3)) (q (w 0x79c1548bd48bd7 0x34823cec3330662 0x247c1dd47c59bba 0x44c18581671a16) (w 0x16f458d8b5a8fdb 0x1fee1e0892a8fdf 0x1fc46f98697158d 0x1fc444984a30f3e)))))) (q (q (q (q (q (w 0x180a34bcdf30f3e 0x305422288070832 0x37cc5348801088e 0x180e65c872a888b) (w 0x1a5e34b8445888a 0x814135863d123d 0x258447c81e701da 0xe24199833117da)) (q (w 0x86423c84a1087e 0x1fc43cf88930852 0x20043828df30ec2 0x34aa076cdf30852) (w 0x396422284a902e6 0x224c214880101da 0x3b63f8879f1be6 0x3b2214c4271d71))) (q (q (w 0x128c222c47d14c2 0x128672c8df30d2e 0x343c29b85030449 0x258432580ed11f2) (w 0x224c20c8383100e 0x8cc163859708fa 0xcc425384a915e2 0x1e7c3f881890666)) (q (w 0x37cc25089f31002 0x1f1a076c5150ec2 0xccc1988af114c6 0x147c0ba879f0fe2) (w 0x86425089f301da 0x1702076c7611be6 0x180c6f980ed088a 0x8b40ef885081db)))) (q (q (q (w 0x3b2112c2010a72 0x1e7c6ca40ed8922 0xb3c4a144458a72 0x12c43e085e68943) (w 0x204045892b188a 0x80407687e3044a 0x2a6475b45978ec2 0x25fc2df46039be6)) (q (w 0x1d8410085970c06 0x125c3fd45979be6 0x2a7c4008c5108c6 0x3b43f18df30486) (w 0x27c449544638b2e 0x3b43f181d70782 0x2a643e28bd483af 0x75c40045979be6))) (q (q (w 0x1a620ebc4630b2e 0x1f8c231c3cb02e2 0x1e74121880101da 0x75c72c8a990b7e) (w 0x35a434c41d79be6 0x37cc69088010796 0x1caa2cbc0ed0fc6 0x165c72c857d1296)) (q (w 0xf0434c892b0a6e 0x1d8469088010796 0x8cc07687e31be6 0x125c03e83b28afb) (w 0x24ac1e586990b2f 0x141427f88010782 0x3b43f18df30a2e 0x18f624b89f08c07))))) (q (q (q (q (w 0x228c28588630bcd 0x3b43f1863d1256 0x37cc3018761040a 0x14dc4a745e783ae) (w 0x3b43f185e70a5a 0x204c31f801c8bcf 0x24aa00ec6130c32 0x18661e086038c7a)) (q (w 0x3b43f18d211002 0x118c400464b9be6 0x23e42cc83310a2e 0x37cc07687e3154a) (w 0x1f8c58d87611cb2 0x2002231ce5901da 0x1fc42f58d5b0bd2 0x1d8423181fd0c96))) (q (q (w 0x17a672c80ed0fc6 0x3054168842b17fd 0x1e7440381830bd7 0x116c2de8c8f0ade) (w 0x1d1c0fe8df303ae 0x1f8c3b084631636 0x1a5e2f48e5901da 0x13fc1e085971255)) (q (w 0x150413586970a0a 0x7f432580ed0fc6 0x6a43b084630402 0x5b42f544638bd2) (w 0x16f440383310ade 0x200428b85450be6 0x2c6c3a385e908c6 0x3b43f18df31cb2)))) (q (q (q (w 0x1d1a231c1d708b6 0x464167819713aa 0x15fc18488070b9e 0x356c2b782a9054a) (w 0x1e7c3f885e70b7a 0x37cc28b852d08c6 0x34b2282c761040a 0x1414613859910c6)) (q (w 0x14166f985170ec2 0x12cc34c83c306cd 0x37cc282825d1a4a 0x3b43f1879f0fe2) (w 0x12121b3c64b03ae 0x2a9c1f983951baa 0x1d840fe851f0b7a 0x14160eb80ed1be6))) (q (q (w 0xc2c552811b173d 0xfd43cf87610bce 0x141413481df12ce 0x192c231832106ce) (w 0x1d1c2f68cb884d3 0x1f8c00e832b059e 0x15f40eb845b01da 0x76134880708c6)) (q (w 0x200428b85991a79 0x9a41008df3003a 0x166475b401d8ec2 0x37cc28b82510496) (w 0x18921b3c7610402 0x19d425888a30456 0x80429c8caf0dca 0x2afc38d8a1a8457))))))))) (q (q (q (q (q (q (q (q (w 0x93c2038eb710a2 0xf2c1e086991256 0x2004115851f0b72 0x745938b5506ce) (w 0x1d8413482190402 0x75c07687e31be6 0x1fb436f401d8c96 0xec72c8c1502a6)) (q (w 0x1f8c3f887610b62 0x75e00e84d501da 0x8ae0af815d1789 0x1b7a134cb3f1549) (w 0x9a472c81591baa 0x11142f6822b0d7a 0x53426a81d70402 0x1d8407687e3003a))) (q (q (w 0x3b66ea86d4803b 0x3b20ebc4910f95 0x23ac5c540ed82aa 0x1f4c1298bd90d1e) (w 0xc1c11b8d9516aa 0x80429c878b0f9e 0x77c07082c28457 0x36541b38858846f)) (q (w 0x169c3b0878b0a72 0x302c11b4269803a 0x2a642df827116b6 0xc1c59385391b2a) (w 0x32ba11bc20116aa 0x25fc5ad85850ef6 0x8045aa83070b72 0x2a94070810687eb)))) (q (q (q (w 0x9c40d487af03d2 0x23c41fa85bd0a3e 0x11e423a88930882 0x9a43e5823708fa) (w 0x37cc11587cf011e 0xd9c1008307164e 0x169c3c585391b2a 0x42a070c761003a)) (q (w 0x6144498441007e 0x49c4da8100830b 0x2b2c01f81771116 0x742d3876105fe) (w 0xfb40b5810a824f 0xa8c0c2812706ba 0x2a6c3e78b27157e 0x93c1248eb71962))) (q (q (w 0x14e46ca80e10d1e 0x37cc00e85a70f16 0x49e3b08201060e 0x1a3c093803711ad) (w 0x742d38b2701c2 0xf1449540e18ec2 0x1e2c1198d94824f 0x1d8429c801d0b4e)) (q (w 0x804605875a82ef 0x2c9c0268aa50a72 0x169c3c581a9044a 0x6163b08201003a) (w 0x169c02680850df9 0x8045aa8b27003a 0x12c4610422b8ec2 0x8de29c8d31039a))))) (q (q (q (q (w 0x184c36a81510655 0xb3415888a11baa 0x21440da82370e7a 0x61418382730456) (w 0x742d387cf1be6 0x38460a87610402 0x5d45c540e182ee 0x316c129868f0fa6)) (q (w 0x1f3c5aa8bd904aa 0x1e2c29c8d95060e 0x1d840708e590402 0xa3a070c01d0b4e) (w 0x1fbc58d851717ae 0xcc415083ba82ef 0xb745f6809e830b 0x169c3e788f905c2))) (q (q (w 0x27e6f98761003a 0x5dc13f84dd10b1 0x5d4347830b0f96 0xcbc19881710262) (w 0x38400e85a70f9e 0x2162115cdf30ec2 0x1f2c75b81ed186e 0xcb40ba868f152a)) (q (w 0x742d381710262 0x27a11bcdf30ec2 0x8dc1dd830b0272 0x169c3e7822b0542) (w 0x9aa115c761003a 0xeec04781e70be6 0x1f3c09889270666 0xc24070801d0b4e)))) (q (q (q (w 0x1d846f9830703fa 0x8dc0988330846f 0x8ae11587610612 0x8de3b08a951d6d) (w 0x12440ce8b750f95 0x1eea134c14d028a 0x30540658a0d092a 0x9c600e85a70e7a)) (q (w 0x26b476189110f95 0xacc138832d833a 0x184c0dd88a10fa2 0x1d84134832b1d96) (w 0x396411e873d00c6 0x30dc3e980c90456 0x2c411b81e703da 0x742d38df301c2))) (q (q (w 0xb1c150828f015a 0x228c2e0423784e6 0x147c0d18aa7010e 0x37cc75b81fb03fa) (w 0x742d3878b0f9e 0x1d8411b82850542 0x49e093868e83f7 0x742d38075010e)) (q (w 0x22640388a3684e3 0x8ac3c582711d92 0x1f4a138c01d0b4e 0x79c0f68271186e) (w 0x169c6f981fb05ca 0x8dc3b08285003a 0x13469f86fc83f7 0xa1400e85a70616)))))) (q (q (q (q (q (w 0x65a11bc1fb0ec2 0xa143c582051a7e 0x742d381fb046e 0x125450642378ec2) (w 0xa165aa876084e3 0x4043dd8e251829 0x1f4c00f8b6301da 0x4c4493813d0272)) (q (w 0xc2c1518abb11ae 0x1d84142828f16b6 0x396407080c91be6 0x1cf40fd82730456) (w 0x3b600e85a7046e 0x1d404381270fa5 0x37cc5ad81971576 0x742d382370f16))) (q (q (w 0x49e3b080ed040a 0x184c4e8832d1829 0x32411e821d1062 0x8dc39e8e5900c6) (w 0x49c056826903e2 0x8ac3b080ed060a 0x2b600e85a701c2 0x2b40fdc7c50fa5)) (q (w 0x37cc093827f002a 0x7f400e85a70f9e 0xc22056c76101da 0xaf439e40ed8232) (w 0x21c620892a824f 0x3b437e80750d1e 0x169c3b080ad119e 0x11e42df4237803a)))) (q (q (q (w 0x424155844104ff 0x169c3c587cf0202 0x37cc3b08113003a 0x20c4697821c850b) (w 0xa1416389070c26 0x7c1848131046e 0x1bf403a868f0476 0x233c0318ba501da)) (q (w 0x742d38761015a 0x8ac72c80e10192 0x55408986d4846f 0x1d4347823704d2) (w 0x169c5d280ed0dfa 0x8ac72c80e1003a 0x3b63b080ad119e 0x5443e585950da9))) (q (q (w 0x49a11bc78b16ea 0x184c19582c7059a 0xa411d821d1062 0x235c493813903e2) (w 0x8dc0318309060e 0x396405680ed182a 0x742d387610456 0x52a056c0e10192)) (q (w 0x1f42076cba5033a 0x85a093c1bb141a 0x19dc13686f10a3e 0x24ac27a805d13e6) (w 0x44c3e78df30786 0x5b461587cb01da 0x2d4c3478ba50292 0x2b45fc8a330dfa))))) (q (q (q (q (w 0x742d380e1033a 0x1763b0830704f2 0x1745ad8abb10b1 0x30ac3e58df3060e) (w 0x1bf45a9868f174a 0x1d840568bf91466 0x742d380e1033a 0x104421087ba80bb)) (q (w 0x15fc01283dd0fae 0x106415681070b02 0xaac05e8b82804b 0x16fa012c7cb004a) (w 0xe408382ab07ca 0x169c6f980251d6e 0x1722012c419003a 0x1f3c6f988ed1ca6))) (q (q (w 0x1d840fe801d0b4e 0x359448087d0817b 0x184c418821d10a6 0x18fc1e4849c820f) (w 0x28343e8818f0bf6 0x90416483190ba6 0x1f34083832b0652 0x1a3c11d86fb0f12)) (q (w 0x41c05e8024820f 0x53408986d505fe 0x5b472c8c2b0f96 0x1a3c0648ba50292) (w 0x6745fc86fd16a6 0x17418281fd03e2 0x2b43b08a3301da 0x9600e85a701c2)))) (q (q (q (w 0xb0417182d91929 0x7f418280250e7a 0x169c0768ba500ba 0x28cc05680e1003a) (w 0x38473b40258ec2 0x1e2c5198da51a92 0x169c3e7876103fa 0x71446b405d803a)) (q (w 0x2e7a05ec309057a 0xc1473d80ed838a 0x1e2c6d2805d017a 0x1d84519801d0b4e) (w 0x1bf43c580ec80bb 0x742d3805d16aa 0x2a6205ec7611466 0x7442588eb1072a))) (q (q (w 0x325428f8aa7173e 0x2d5413c86fd017a 0x1e2c6f9805d060e 0x1d84519801d0b4e) (w 0xb345c989d080bb 0x9aa05ec321046e 0x3b6197833102e2 0x127c1ba89ed1555)) (q (w 0x6ec3dd87d1092a 0x8dc6c380bd0196 0x2aec3e980ed1cb2 0x2d6c46b81a9035a) (w 0xc2c5aa8aa504e6 0x3840648df3060e 0x1cf40128c150ec2 0x2f600e85a700ba))))))) (q (q (q (q (q (q (w 0x15bc5ff88dd0fad 0x145c2e08abb08b6 0x8dc16683c10fa6 0x1cf46f987610642) (w 0x12443e584231d4a 0x12543dd8025182a 0xc22083c01d0b4e 0x5c4099813982ee)) (q (w 0x41c72c832f0662 0x169c6f984910f96 0x1743b080e1003a 0x5de2b78bfe820f) (w 0x1ea2083c1071419 0x27da0c7c9d10bea 0x142c1f988a306d2 0x14b428b85c11576))) (q (q (w 0x54c3e541d19466 0x52408984910daa 0x244210bc14d0282 0xcbc07687cb04be) (w 0x85c0c78e5910e6 0x1f440dd81d10fa6 0x1f3c6f981070962 0x305405680e10192)) (q (w 0x7c402e873d004a 0x169c37e80bd03fa 0x85e3b08a33003a 0x184c2ae88ad14ad) (w 0x4e2115c9d11b0e 0x3b4198825f025e 0x1f4c1158e59065e 0x305407080c91be6)))) (q (q (q (w 0x7f402e873d004a 0x2dcc3dd80c3017a 0x169c3b08a33042e 0x41c25840ed803a) (w 0x37cc3e580ed03a2 0x742d386fd0f9e 0x27ca076c7611466 0x49c0c741078922)) (q (w 0x345472c41278b4e 0x124408387d3024e 0x305407080c901da 0x7c402e873d004a) (w 0x3b600e85a7017a 0x169c3b082371cb1 0x49e0128c15003a 0x244a09cc14d0662))) (q (q (w 0x85e197825f04c2 0x85c72c8d8703f5 0x543e587bb0196 0x330c1398491092a) (w 0x46468e83090296 0x2f40fe813901da 0x1f3c6f9805d0e7a 0x384064801d0b4e)) (q (w 0x9460a8761015a 0x1f2c61b8c2e804b 0x124475281ed03ce 0x247c0a581fd002a) (w 0x1f3c08c8d1d16aa 0x169c30c87d280bb 0x2e342e440bd803a 0x3b63e7851703a2))))) (q (q (q (q (w 0x1f3c5788173146d 0x4e624887d30f16 0x283428a8c850fa1 0x23f409c87d70b92) (w 0x1244163885b0c2e 0x1f4c11e80bd0f96 0x49c02e86fd01da 0x38406480ad1cb2)) (q (w 0x742d380251466 0x24aa093c7611be6 0x2f43e5812714c2 0x37cc02e86fd01da) (w 0x28cc056801d0b4e 0x312202ec0250ec2 0x742d3817502e2 0x25a05ec60300ba))) (q (q (w 0x31ec5eb8021042a 0xccc1dd88d70be6 0x38405e8149028e 0x1fb40128a33015a) (w 0x742d387cf00ba 0x27a010cdf30ec2 0x1d8418388f90572 0x30ba04fc05d004a)) (q (w 0x12441dd87cb0be6 0x180c04f8021017a 0x1f3c6f9802500ba 0x164a00ec01d0b4e) (w 0xb3c2e7402189b6 0x176090867e804b 0x155a04fc5171bd9 0x1bc2056c6530ce6)))) (q (q (q (w 0x14e463140bd8496 0x3b6143801c81c3 0x1dfa093ce630fc1 0x1a4a09cc805047a) (w 0x80465741d18796 0x347458d870083f7 0x85616089d5119e 0x85e06485a1176d)) (q (w 0x193a10ac0ed0429 0x293c16e82d71636 0x143210ac21501da 0xafc6a382230962) (w 0x15ec63d89ef054a 0x2e22115c5bd0b8a 0x2cbc0364237996a 0xb1c0bb42698b8a))) (q (q (w 0x17f45bb4177846e 0x9a46558177029a 0x8ac2c1823705be 0x183c2de85c108b6) (w 0x7445894177913e 0x17145f0825504a6 0x3aac09a82c283a3 0xd0c289422b85ae)) (q (w 0x285211bc5c5068e 0x4d4160426b84f6 0x12c41e38946826b 0x9ac0e6813504fa) (w 0x72c46f8223046e 0xb5c4f782530456 0x12f430781d11d56 0x4d60bb851f02ee)))))) (q (q (q (q (q (w 0x200c116807f10a9 0x91c2e285250422 0x125c407407f826a 0x1fc6ba81351006) (w 0x94c629407f848e 0x344c16b89ef11be 0x1fe03f81350c1e 0xb746f48d8318f9)) (q (w 0x2d2a09ac24d037e 0x1fc7244177892a 0x39aa0e8c2150192 0x16943ab4211842a) (w 0x85403f8e6a8447 0x8ac1708cb48457 0x399a115c2151cce 0x1fc6304237842a))) (q (q (w 0x372c152827d19ee 0xb5c11b82150582 0x85403f8c2c84d7 0x9b61298255046e) (w 0x15fc20480fd06f1 0xb5c136821115de 0xb5c19889ef04d6 0xb845c28b8881fb)) (q (w 0x183c5c442118b12 0x9ae2c482e1170a 0x1fc0e881351929 0x8ac10c821504d6) (w 0xa4203fc0fd046e 0x8da07ec1df0cce 0x24543c141359636 0x8ae0b98c4683a3)))) (q (q (q (w 0x8de0f0891f1ab5 0x108c135c0cb07fd 0x220c055814884db 0xdf2055c08b092e) (w 0x5c457d42798816 0x15cc75e8ce884f7 0x16a42d287b50f72 0xb8447b87530f06)) (q (w 0x27c458d87ad12c2 0xa3e12c86c4850b 0x280a148c1750f59 0x85610a82850922) (w 0xa1610a849112c1 0x124424c89f10521 0x8561428215159a 0x26f2014c0291c05))) (q (q (w 0xa160cb819b068a 0x262a148c9eb1a3a 0x292c65b8539099a 0xa1c0048d1d058a) (w 0x2afc6b58d2c8547 0xb040f085c70a0e 0x39c2155c287058a 0xaa425f82c503c2)) (q (w 0xab614382c10ad2 0xa8c1568e8f0329 0x26f41a282c50b8e 0x197a151c2870556) (w 0x3bc4f582870a0e 0x171c1518e8f0522 0xa8e414885a81df 0xaae29984f1192d))))) (q (q (q (q (w 0x2a92156c25109c5 0x221c51e42b9835a 0xb5e5c9885a857b 0xa4216ec0ed057d) (w 0x12f474f42919d1e 0xca642d80c885bf 0x2882196c42d1059 0x12540de43678a66)) (q (w 0xda62b98566837b 0x30221bec4971105 0x7f45e943c78a6a 0x9a61348d048793) (w 0x2cca1bdc49506f5 0x103c57f43dd8a7a 0xfd61a8886487cb 0x25e2203c45703f5))) (q (q (w 0x1f1473944098a8e 0x1046004898e8817 0x28e2220c14d0cf5 0xd4478144458b8a) (w 0xa36299828c88af 0x1c920d5c1ab09e5 0x6cc468446386b2 0x11d629688e08367)) (q (w 0x2ea224fc11b0fa9 0x10ac1ef44bd8a76 0xbc13c89a687bf 0x5cc1d981490a76) (w 0x9e603e83af092e 0xebe10085390459 0x29521d9c5891a0d 0xd541fa44cd892a)))) (q (q (q (w 0x101e1e4840687eb 0x3ba222bc35908ad 0xd3423144d58a5a 0x39e073847688c7) (w 0x201223bc081093d 0xba4005449f88da 0x141c2e344dd85de 0xf8c050857089e7)) (q (w 0x24d407b82b30532 0x179421380cb05a2 0x22b433486350c1a 0xf8e26d892e8533) (w 0x2cba27ac42117fd 0x2b2c64645058a7e 0x155e0ba81348a8f 0x119623384650691))) (q (q (w 0x119e4b084910269 0x2fa2aec89f1589 0x157460945718092 0x15fe4f5801c8afb) (w 0x155c75581af0776 0x16044cf857c8b03 0x312a2abc5571d56 0xb8407e457d8b8a)) (q (w 0x305a07ec1a908ce 0x119c17084ed1266 0x84610884668b03 0x119a07ec58101f9) (w 0x2b3423345818d8a 0x1fc65c458382ea 0x5c4751407f8b06 0x2efa03fc07f1d56)))))))) (q (q (q (q (q (q (w 0x1f8403f8211051e 0x8541d080fd1636 0x155c2c0858308ce 0x319473f821480ff) (w 0x3f610a83a10b06 0x1fe2c1807f042d 0x3f403f82530b01 0x1a40b8869c80ff)) (q (w 0x96c130810481fb 0x1fc23382e10b12 0x36ec4a08ca6820b 0xb842c48b8512de) (w 0x1fc12a813508ce 0x4140768c60826b 0x1fc2338545026a 0x1d6203fc4670d8a))) (q (q (w 0x24fc11241059d7e 0x13a41ee4135988a 0x338a108cc7f0afa 0x101c611876d1b02) (w 0x8442be8aa303f2 0x350c1164215895e 0x270c2a54217927e 0x94e1cb85190a9e)) (q (w 0x1342147c1df09c5 0x198a170c4e90a9a 0xbf21eec3dd03d6 0x1fc45a82c10076) (w 0x138e1e08e3888cf 0x17142be81f9041d 0xe7c1cc850a8a9b 0x85c49243998b8a)))) (q (q (q (w 0xa2c2b642178b8a 0x77c502439f87b2 0xaee15d87308aaf 0x161a2c0c24918d1) (w 0x92c2c0458387de 0x93c2e28b248b03 0x1edc6c78eb88b0b 0x161e3d887b30d5e)) (q (w 0x202a230c4610f71 0x245a2cbc5770af6 0x168638181bb168a 0x2f2230c4610f55) (w 0x79c37840bd84a2 0x169e44a83310666 0x31c413c8d01134d 0x228c2854279892e))) (q (q (w 0x4640188cc48b53 0x35e43d945b190a2 0x174e1f68af68b93 0xfb41f389c11561) (w 0x3a1c23f88931706 0x742b980fb13e6 0x21e41508d2c87cf 0x23a420045e786d2)) (q (w 0xd8406584c30bd3 0x2b440368e0f1b1a 0x294425584fd0a02 0xb6c1768ab5116e) (w 0x13ac67784d913e6 0x147c2f383cd07ce 0x179e4d9866d003a 0x147c21f88e71196))))) (q (q (q (q (w 0x742b980fb1596 0x287c1f3835506a2 0xbd433645eb803a 0x17b61aa844b1c6a) (w 0xd546ed85e711cd 0x147c2b980fb07ce 0x179e00e8a1f0bd6 0x18c44208e0d18cd)) (q (w 0x383c065836107fe 0x14046a883ad116e 0x363450384ab09fa 0x179c20c83830872) (w 0x147c67785ed14a2 0x287c2f58ddb141a 0xd4c00e857301f6 0x1a421aac3e706aa))) (q (q (w 0x256c36b877102aa 0xf1474a869c875b 0x10e61f6890a87cf 0x125c1aac3551cd5) (w 0x15cc56d87588a03 0x1404707801d1cd6 0x1f4a280c3550922 0x16ac3e58abb0836)) (q (w 0x741aa85730a02 0xd5673583550922 0x106e2bb8a131095 0x140606b80850065) (w 0x179e01b816b0205 0x29440af8d7b0209 0x188c73545eb9606 0x31a21aac01d06aa)))) (q (q (q (w 0xd544e245ed80ea 0x2c00a8e888be7 0x13844ef40118022 0xfdc05444e1990a) (w 0x72054c12b0612 0x73c11843f78502 0x1e1c24689588beb 0x17f650f801c8bf7)) (q (w 0x3b6a301c06d0039 0x281c00e460f8922 0x42415381028c33 0x18962dc8cda8207) (w 0x224a2b5c56b0039 0x224a325c7690eea 0x197e23e86d90d9e 0x72331c5731365))) (q (q (w 0x333434045558aaa 0x19ee03f861e8ceb 0x6ae28b8a2d0355 0x19b600e86630cd9) (w 0x1afc34d80650fc9 0x1e8c0a8815502b2 0x125461d467f8fea 0xa041dd46978012)) (q (w 0x32da184c3090616 0x10c42094699895e 0x2a0a1eac49507aa 0x12541b58c9b07ca) (w 0x1aa21b5c535095e 0xf9634f86b502b2 0x3012218c1510dad 0x12441eb469f8a6a)))))) (q (q (q (q (q (w 0x1b164338b168d7b 0x1cc29b88770a4d 0x1352028c051009e 0x1ce296851714ce) (w 0x2cdc37886671925 0x388226ac5730d62 0x15cc2ef88cb087e 0x2ca464d835c8a4f)) (q (w 0x1d406b81428bbf 0x4b602c812c81af 0x3aca1b9c53b06e5 0x123c1eb453b829a) (w 0x1fc58146d980fe 0x3be077801c8dbf 0x269a36cc6df0db2 0x247236fc4f9070e))) (q (q (w 0x1a7c00e4027804e 0x1c6e6b5801c8e0b 0x72392c49701dd 0x1c941aa472b9542) (w 0x124e24989f08e63 0xb5452888570075 0x2dba3a3c5f3058e 0x1cc428d803b0a76)) (q (w 0x146e36c848f0a62 0x1cc663d827d13a9 0x1f14398851b0021 0x3a1c2f987470a2e) (w 0x125439286d91cd6 0x146e00e89f3091e 0x136426d837319dd 0xdce2f9851b1c72)))) (q (q (q (w 0xb54213882710b5 0xaf615e80c88db3 0x38cc5f8827d1291 0x1e415e8e070112) (w 0x19cc4118e068113 0xb5436c85910192 0xc4210808914a2 0x213c1da8cef1b1a)) (q (w 0xf2c73780791b4e 0x9c530853b1cce 0x146c71c801d0a6e 0xdcc03f8b030be6) (w 0x3241198dae8063 0x19cc30d885b0656 0x399c6c684210b22 0x123c24a87470a76))) (q (q (w 0x17cc58183730062 0x14dc28d807f1c72 0x273c74340318e4a 0xc425c84bf003a) (w 0x37040598a4a8063 0x2b6203cc287137a 0x6fc00a8ddf0af6 0xa2445f81f9058a)) (q (w 0x171a044c7251cd6 0xc44c68a6108ce 0x6b429b872506aa 0xa240448207034e) (w 0xc4744801d0e4a 0x210c00a40898e4a 0x399c24b83b28167 0x1c942f9803114c2))))) (q (q (w 0x2ca143c4af037f 0xa1c2868ddf0a3e 0xa2445f85371cd6 0xc439280891d12) (w 0x125c40d4089803a 0x211427040b38112 0x143c28a85171c72 0x17cc569804f00a2)) (q (w 0x33bc1c785371cd6 0xecc73388e50192 0x22403f85f30062 0x7405984af0956) (w 0x4f8e4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14362787926),(5,1026919682631073927),(8,1026922981702860968),(10,1026919682631073939),(12,657604719695413264),(14,242),(16,299615645461810701747874029590),(18,596759038729228565059130023968),(19,1071978770997633159),(20,1094477526070321287),(21,999917878961627271),(24,13893034119),(29,123160269013145),(32,7822338328240803946633),(33,72846562074686396581355654),(34,557140119555420342278094463116),(37,41875245959089385639481308794540138635),(39,122059683717270),(41,1080966727188471920),(42,9335056917276185206957),(45,8117346603139205382289),(46,8154168030943002083464),(47,14362001441),(50,76472970819354881825120401),(51,2312442301262406305528384630046738),(54,133605495595214),(55,96721223748140275230769184),(57,1139543212044296398),(60,1094498968627798199),(63,1581239),(73,12987070831177367224352),(74,53198639728292136364368008),(79,139104395845808),(84,606657117069808158776946278552),(85,113811198836883),(86,130568453148416927244681254),(87,1094498966211584147),(92,8966162581944348033224),(93,8117382631936224346265),(94,8892357563211104788655),(95,54407565547911714012545164),(100,1425454),(107,8191075029340084379783),(110,93698650647388621143105574),(112,124258371461295),(113,74962256289212361784475745),(115,69521425950597086451187859),(118,12550856883),(119,14899699895),(120,9039881982802352586920),(125,16376553667),(126,76169447804081804922970127),(127,1949921),(129,7969808679346279465096),(130,8265006138415116664865),(131,1974497),(138,1094481374629568646),(139,68917073748280760425775261),(146,121508115734677),(147,8855446079355061403737),(150,8117288054694580723851),(154,8781668105863780753577),(156,9298239982621621100591),(180,1013431974499688598),(187,14965981262),(188,614076596982460083579682824349),(189,8412728729586524987545),(190,132504104444049),(194,1026926829926441120),(198,65288783422209257534333078),(199,279794095952418220234122723353),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,14966702233),(207,14905419600110310195234),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(213,76473524293736337088463017),(216,614090802155988457352766619792),(217,71939498793112199188775054),(222,133605160050835),(223,15436734647),(232,130856783470670),(233,71939609680754869359984774),(234,1035927981531660455),(235,14966063194),(236,1035927981128999046),(238,1026943322667974824),(249,1342104577746755594),(251,8892204438074592379026),(253,129757540212911),(255,8855405529915917942896),(259,837765199746654346),(263,71939572589096243238879400),(264,72846304045479586747023535),(266,614091710252490383104824172712),(267,76171182090813143749353642),(273,12483272794),(274,102816082632846),(275,1076466425558990991),(276,55012618834602977764950150),(277,1013428125940465809),(283,68915671633577930871070874),(284,13577348635934796931113),(287,76473745411448850015985837),(288,11806208971389213605905),(289,16980517084),(297,8892402625598811906228),(307,7084346957107501006992),(308,1099011914909606109),(309,12617969311017995788313),(310,12618009843414642122777),(311,299615645646426766220475121711),(312,1892567),(315,11289920815357093109778),(316,76170739364442975912558737),(317,999912929682964625),(319,139104597319885),(322,73449143448125039587704966),(326,72846377850447738093035690),(327,132506654679207),(328,1094477526070386822),(332,6957173539756478022558477596229657),(337,299616552525263421529146122272),(341,136905372328105),(342,132506654728361),(348,1089973926376087722),(349,9150449853955188408377),(357,15053052125886106165314),(363,279794095989347741577211330592),(366,102816686727334),(367,130304208887976),(368,8892402629997194133673),(388,8966144546653305307290),(398,8966144543353965183130),(399,2515266397298923014271456770277404),(401,7627097208897392872371151748735037),(404,11806699895636045004832),(406,1013429227600052344),(420,14942313105852063088706),(423,75264192533143952200892568),(426,2039994),(433,23757471843),(435,1085468127255666827),(436,1139547611231699154),(437,1094501717474091146),(439,1139543212044009646),(443,1035945575865450695),(444,76473745668175471400386712),(445,118207768830094),(446,113811198836890),(447,524948239031931009697326416012),(456,113263389532298),(459,130857051988138),(460,124259780894861),(461,15101264017),(463,1094498968694907027),(465,7600716159789227188321),(470,1008911880117420065),(471,102816149790862),(472,9150548933144977547322),(473,8486502173637977514081),(475,71939425127747939240198282),(477,1026926829993549984),(479,71939572589095693147291782),(483,133606233923750),(484,132506319282349),(487,16175079639),(488,73752739939530917873901651),(490,1094492921246458006),(491,1008928924963889216),(493,117661972979858),(494,1040455770481967273),(495,164715609380834053906844411840907626881046),(497,36574175471421784959795225),(498,8265006121922442043416),(499,1135009370343350351),(500,123709487841433),(501,2292130182306663800595177550299156),(506,999917328266371207),(507,12550840499),(513,136905372786864),(515,1017936123883020461),(516,9150670558927857172680),(517,9335137994166521725073),(519,122060287959235),(520,8486502173640662188179),(525,136905506963637),(527,6490960391267036498490452380942368),(530,122408203798455938494070850),(532,299615645461887267888804659225),(535,9335174016365330169934),(536,8264843959344669401113),(540,9187559539076595622088),(541,8412692696941886718105),(543,9187505493132019597506),(544,68010010295533488610746401),(546,8818381424735257018514),(555,1117025214175879373),(560,1135020362305347662),(561,1139547061341495465),(562,122407429003680743806222365),(564,138553498763357),(565,122408351372412926619615298),(566,136905372786861),(567,614090803816416128956676489358),(568,16980385949),(569,85770296369245),(570,72846193220876314833387662),(571,8781677102617205268619),(573,75264044999740252650471581),(575,9335079443521531822237),(579,138553499295900),(580,999901932150767761),(585,1761487),(591,9298280536462033125488),(592,36572404367797585294180384),(594,4564091871487704361947860422541448),(598,123705394077835),(600,16242229475),(601,132505983885485),(602,206716307021912),(605,1042418959786412277015595376678),(606,74962256293707715812933770),(611,31435871654537908059422734),(613,128106460790951),(614,968376734759108743),(615,130857454854339),(617,130855776862353),(618,344407132474578344959339436282059079123114),(619,8781690634857772146863),(622,8412584594056007590023),(624,36574175493948582075613232),(625,131953878376527),(627,8855446047466539458593),(633,15235530923),(634,36574286124867380379582496),(635,1080992019110232232),(636,1117020816129196200),(637,1117024664621220008),(640,7305698874393506152583),(642,14430101679),(644,8855301930079440609313),(656,1071969424813433002),(657,9187577545776241746090),(659,5132066197314092988935067343012024),(661,1135039063399170220),(674,139104932995265),(675,614091105974052528373028421788),(678,569519823286596754498462802088),(682,115),(683,100617193595030),(684,1819518576525467666),(685,9334917258952989007936),(686,1139513522142937256),(687,8965991420966634496134),(690,1121529912039489715),(693,16376283314),(696,445706776968492761190770008203),(702,1004415978682286248),(703,12550856874),(704,1008919578108354733),(705,1135043461982658740),(706,1004398935513636999),(707,41210936217151951820151936521968410656),(713,31435871654542306642878486),(714,123708078776477),(715,1103515511516266616),(716,1139540460647653546),(720,1135033562148757543),(723,76472970796820939830354080),(724,8781713152857452691594),(728,60150959396326525285515342),(730,37783396393906147640672288),(731,7627097172625338603273428251639856),(740,8855473096552094556231),(741,14315123789751604543522),(742,2312442300355490579888528234397714),(743,596759038729228565059130032160),(744,15089733908562725388294),(745,596759038582136555364144447682),(746,3449143),(747,299615645646426766220542205984),(748,2810167),(749,3547439),(750,3285257),(751,8966158076695654531266),(753,3449113),(754,3547417),(755,7969682573058819367047),(756,1616840100485316630),(757,1008911882130751521),(758,1080987069696827527),(759,15101296856),(760,3186987),(761,1523832),(762,8781690606818346254471),(764,3481903),(765,123709555236950),(766,16980582636),(768,121510397894811),(769,14832820430),(770,2892087),(771,54408008319310178454085665),(774,3547447),(775,123709823844505),(776,80273610948675),(780,134155586945236),(781,3547457),(782,1035908187906162790),(783,9150454355355659141272),(784,118209245290641),(785,139104933011676),(786,76473598067202383941320908),(788,3481935),(789,3514703),(790,1697905443869343766),(791,284755528881373903497283764246),(793,3514711),(795,3383643),(796,1080944184179867760),(798,207),(799,3514721),(800,9335079445721024839833),(802,702641815480746012),(805,9335065932722649694272),(806,3449191),(807,1008905284121591904),(810,1080977172749623354),(811,1116972981198831736),(813,3088753),(814,931037304349329544275680493600),(815,1139534415615557660),(817,1139547611231617193),(818,16711950489),(819,76473745663680668939722921),(821,1697910392007360544),(822,9335174022963070927020),(823,68611004897670781668360230),(826,7121262966551993565200),(827,100616656593031),(829,1116998822540869784),(830,5111756551216299013700069774164103),(831,76473708675550947574030365),(837,8265069192107898028065),(838,1445780281935847462),(841,810742502202146832),(843,8966153565948462940307),(844,133606166192275),(847,133606166544550),(848,684627416971264024),(856,9335151513211137122482),(862,122608432898112),(865,8486326530506415587471),(866,73449401720558669591036038),(873,8781523983528879317165),(876,299615645498780756036223762457),(879,74961998034796980729086112),(882,129755929600175),(883,549701901440111325013126791222),(884,1121529912375025817),(885,133606166577325),(886,864771402066083904),(888,1026919683100868776),(889,1121529913448865973),(890,927821796849270862),(891,9335146993666779160754),(892,1139544310750339253),(894,80273610948698),(896,1008886590141939808),(897,16913317990),(898,15503769766),(900,1396214294466838550),(901,5132063720829920483788770913091778),(903,999905230484349078),(904,1135006073687965820),(905,71939646596776408078729384),(906,72846562295392468492222624),(909,12550856877),(910,1071952930192629902),(911,67102098324117011582468150),(914,13893066935),(915,1040432681274704047),(916,6288141257870824840332470433357874),(917,102816686727303),(918,819754099772031030),(925,8191075029340084322358),(938,8265105217604838694970),(953,67708074123674889355853998),(980,11142342363015744405542),(991,9150269686871960772624),(994,16980517033),(1006,9298275989428407902297),(1012,7084193813275800625216),(1014,125357279109277),(1028,824258249557745814),(1030,118207634554904),(1032,1117024664017289336),(1033,3383655),(1034,2941249),(1035,132504104575136),(1036,138552291049550),(1038,9150621011627119288416),(1039,3088695),(1040,9150666047626010296409),(1042,3449209),(1047,102265051635847),(1048,3383599),(1049,8523395679932774531207),(1050,13872496542763753201752),(1051,15973843139),(1052,76472970819346635488239769),(1053,36573843430029008950460454),(1054,1080990364070625377),(1055,9187564047075007725737),(1056,3481959),(1057,100617260703894),(1059,127008023109834),(1060,614090803816416130059610947782),(1061,1121530463943147702),(1062,122059683897486),(1064,102816082608270),(1065,11142297321521979711530),(1069,11806425149669892284448),(1070,1080949679992873053),(1071,702611024255623227),(1072,132506118103216),(1075,8965991420966902775942),(1076,123706803404945),(1077,11843165506083527901201),(1078,11437526296992653131814),(1079,118210050629785),(1080,139104596893867),(1082,16980517096),(1084,1139547611231568050),(1085,1139543212849643722),(1086,9334921798841869369497),(1087,1013431975439237273),(1088,118208238657678),(1090,963850593868234838),(1092,1876093),(1094,1134987379708313724),(1095,837755852756664378),(1096,76472970819346635487969433),(1097,9335079445721964413122),(1098,1139531664957218976),(1099,8781690611216795689130),(1101,1139547610761855157),(1102,702645114417979425),(1103,2072805),(1104,3383607),(1105,121509860958346),(1106,1445686270402904086),(1107,19647073926779507122053142),(1108,16980418780),(1109,3449175),(1110,3383639),(1111,3088727),(1112,819735405792378934),(1115,12483739702),(1116,9187573042176412975271),(1117,9150593972441799458873),(1118,999912929280393355),(1122,7121285487298574753916),(1124,999901932352118931),(1125,1139547611231617208),(1126,15973753047),(1127,12550815883),(1129,864771402401169472),(1130,1116995522328051832),(1132,1071959527463968934),(1133,122060220686486),(1137,133606502359210),(1141,123708011618457),(1143,130857387450534),(1145,16309330130),(1146,9150422813660022513722),(1148,1089973926577488042),(1149,1085498366644265136),(1150,3481969),(1151,4612122915974116999197),(1153,108202698242195238399959087),(1154,1116994424628682904),(1156,1071974922706862215),(1158,1035929631336022183),(1159,999917878962053270),(1163,1035927975893524519),(1164,12550750259),(1165,12549775403),(1167,102816753819802),(1168,132504104665261),(1169,837748151007264784),(1170,1017936125158047882),(1172,455616342022563348727372857480),(1174,71939277553780504478728327),(1175,4464580488031405129753),(1176,1116998270905163831),(1177,1139547611231748280),(1178,13872496542762075086873),(1179,13208332681418425950255),(1180,113810192121991),(1181,132506990731465),(1182,130857051578507),(1183,130857051480203),(1186,96718529974000387191210001),(1188,1026919682966642856),(1190,1116998272919207993),(1193,1071952929991499918),(1194,8486322008206566809616),(1195,132507124957233),(1198,8264825944947636494359),(1199,123708011397270),(1201,9298122867041077305433),(1202,1080959577744744497),(1203,8855301948225745174700),(1204,3023191),(1205,1139543211842576529),(1206,1040449725315760270),(1208,1026942225639629000),(1209,864770300876283968),(1210,1080969473349509184),(1211,8855450570860664578112),(1213,8412728726839155589314),(1214,139102986379445),(1215,134702725243050),(1216,1116998273120706712),(1217,39881383643388025501506792008601681967),(1218,13872496542762007986201),(1219,16175169731),(1220,1121515067424448672),(1222,8486326530506415587462),(1224,1121520017173307552),(1225,107212048482320),(1226,98967590600829),(1227,999887088542425227),(1228,1004408831453962393),(1229,1094477526070509718),(1230,1094477526070542490),(1233,139104060383445),(1234,1049462423135264928),(1235,123709555335328),(1236,15503966415),(1237,7084391982655930638369),(1238,123707608735891),(1239,12986944727638752886809),(1241,136905573990569),(1243,124806851911818),(1244,16107044923),(1245,1094498968627798197),(1246,1094498968359362743),(1247,1013431976714576017),(1248,134156727935186),(1252,133603213615279),(1253,589328979572240649896141840526),(1256,96718234826095207838384153),(1257,999912927468404881),(1260,1135029709966286945),(1261,1544765462205054998),(1262,1396214294534086678),(1263,13208413754460270772294),(1267,9298122867039265316953),(1272,1818831),(1273,1974494),(1274,9187505488733100589209),(1276,8855473083357954695207),(1277,8191327234217752035463),(1278,113647329078528383396937784),(1279,68917073721254765286408352),(1280,1121528813333061777),(1283,1099011914909532372),(1284,2515308503280075497729613917339700),(1285,116010826260627),(1286,1892574),(1287,113643491624268673533354039),(1288,8781690634856899731625),(1292,1139547611231781084),(1294,1121529911972389045),(1295,139104933011692),(1297,15101264065),(1298,9150670557827942875336),(1301,36573843362462369485094944),(1302,1139544312227045589),(1303,123709958037664),(1304,12550815901),(1305,1532043),(1306,76473561164708137047490754),(1311,596759038729228549665967243296),(1312,16175128798),(1313,1121529912375042229),(1314,1134986279256858703),(1315,133603012305043),(1316,131953878524016),(1317,133603213631642),(1318,118211392831623),(1320,12483493912),(1323,12618009843415447429145),(1325,999917325514842247),(1326,123709487784078),(1327,122056529264663),(1328,1843407),(1332,139104395927753),(1335,132504104468625),(1336,11437787536557365993494),(1337,8412683683694915371161),(1339,133606502359242),(1340,1139544311555875029),(1341,1139544311555596466),(1342,7564079388915934544008),(1344,4464548965583463874585),(1345,1071983720075436198),(1347,1139544311555645621),(1348,76472970819354333613318338),(1349,15101255855),(1351,1085498367919120553),(1352,1013431976714576029),(1353,1135039060043497647),(1355,123709823836320),(1356,16980345005),(1357,121509793718447),(1358,9335137992517187346592),(1362,1089973926376145066),(1366,1121523865061089449),(1369,1121529911972421813),(1370,139104933011682),(1371,53199119357155448965939336),(1372,139104597450925),(1373,16980541681),(1374,73450729886136926427553966),(1375,102816753819818),(1377,132506117841041),(1380,188030850195478),(1381,123160135016604),(1383,7121285473553404272764),(1387,9335137994166119268546),(1390,1094477525197996179),(1392,73450139590326567721648266),(1393,1949903),(1394,999905782454812826),(1396,1085468127255675049),(1397,11437373169657520111641),(1398,9335079445721360433346),(1400,76473745596118427655225504),(1401,139104530170037),(1402,139104530301109),(1404,999899733328863374),(1406,74962367014717751138255046),(1409,12886425664),(1411,927841586380546102),(1412,819741454247182390),(1414,1080963972637048849),(1416,4612122915974116933661),(1418,1116992773347090489),(1419,102816284008602),(1422,1080977172481187894),(1424,122105197422654854925770786),(1425,133605831155925),(1427,12550791322),(1429,1085463729074946190),(1430,119311374639250),(1432,75264524646614667106132162),(1434,123707608768654),(1435,133603213615274),(1436,9335065932723790733506),(1437,106114684625049),(1438,106114214731921),(1439,106115020095641),(1440,106114483224721),(1441,133603213394067),(1443,16912924726),(1444,36574175471422335722389542),(1446,8966144558197707735208),(1447,1121529913046163637),(1448,106115221553297),(1449,122056059527303),(1450,12550750355),(1451,869296444452053046),(1454,4827785482278861670450123736801302),(1455,6715263404610951700495),(1456,132507124490413),(1458,8265109701964690702432),(1459,873796744135131270),(1460,8966135548799832473746),(1464,71938244391981243870298246),(1466,864774697849143329),(1468,138553498271835),(1469,118210050654355),(1470,8781690629910171271334),(1471,968376736503939206),(1472,1040455773166624934),(1483,1071983720074961031),(1484,8523395679932774949014),(1486,963870386017198219),(1487,873799495061913738),(1488,8486511180284925698087),(1491,122059683840142),(1493,1121528813333258409),(1494,999887088743727243),(1497,1080977173152276544),(1498,1080987069697228864),(1499,16913268832),(1500,138553498411087),(1501,16913121358),(1503,1008919575893254240),(1504,16913399920),(1505,138554573062223),(1508,16913006656),(1509,255035295166715121084143968278),(1512,138552290271310),(1517,837768498281513018),(1518,999895335282352263),(1521,8855094756801476567119),(1522,1135006073687965787),(1525,8781523980229606236333),(1527,864790096045736000),(1528,824256600088977543),(1529,7158178958401818673286),(1530,7084337934513203847201),(1534,123709823836313),(1536,864793943195304000),(1537,71939609680763667063554182),(1539,8486466157489234174016),(1541,1071958427885191337),(1548,1135020364117319697),(1549,1117024657036926993),(1550,139104395583661),(1551,1139541562776576173),(1555,139104396001450),(1556,1008891537675518010),(1557,123705327009934),(1560,131955220553818),(1561,9150666047630171045977),(1562,1008908581582118970),(1564,999917325514940563),(1566,96217066496016),(1567,1080977169931051024),(1569,123158389186577),(1571,968374535937212561),(1574,1139544862452531371),(1575,138548934877277),(1578,122058341351563),(1579,55616491367525793297227912),(1580,927825093705531409),(1581,869297544567840928),(1582,927825092631789585),(1583,55617118610871343442477204),(1588,131956429406352),(1589,6494015114102747308174),(1590,71937580309207235918176398),(1592,9298172445125053251740),(1593,1071959528067948713),(1594,1121502421899878560),(1596,8781690634856295686279),(1597,139104060121269),(1600,123709958062113),(1601,9335115457474271305909),(1603,76473598089726430063116454),(1604,134705611301043),(1605,1013431976446140561),(1606,9150670557825929183400),(1609,136902151110825),(1610,98967590600794),(1612,9187505488733570433170),(1614,1121529913381609641),(1615,139104933011687),(1616,9150548930945954291766),(1617,15101264032),(1618,74959009283906837427200087),(1620,1008889887535603799),(1621,1117015867252736089),(1622,7896134288640320413774),(1626,106115221545133),(1628,1818799),(1629,68917073752778312739192985),(1630,113812004118673),(1631,132502896590993),(1632,136904298733721),(1637,134702725243055),(1638,7121262966551994310710),(1640,84122774093878),(1641,15101296785),(1642,1008925627905581208),(1643,130855776862350),(1644,16175055023),(1645,1071986468854546636),(1646,16174678189),(1647,86321931640974),(1648,9150454355355390812312),(1649,9298276039463032750258),(1650,1135020365459718241),(1651,1139523967234474062),(1653,1139534415682609309),(1655,15436562534),(1656,15973785806),(1658,9298194954321929101383),(1660,133602945056915),(1661,7084252339176946802713),(1662,74962256325246109491724454),(1663,792356585258722879859044245536),(1665,9298276032309361516649),(1669,12953518237),(1670,76171182144840392332361862),(1673,1116991675178483832),(1675,36573843403009611417452576),(1677,1013430876330533009),(1680,16980517040),(1681,76171477315281164759933111),(1683,869290946692645017),(1684,68917073748281861346967709),(1686,124806650757288),(1688,8412557571359201657000),(1689,1026919682631073959),(1690,9187451429043555442858),(1691,106665178693807),(1692,132505044361386),(1693,68915671629080378624761991),(1697,9298240007917234692266),(1698,968376736571383955),(1701,13208413754460270772262),(1703,8375664084311025746090),(1707,810742502202212376),(1708,824254950418882710),(1709,1026919682631098536),(1711,1008889889078911009),(1712,927840490828922958),(1713,8486430115490425069607),(1714,927820694115704847),(1715,9150620988537844391975),(1716,12953452689),(1721,26296534901072137126412313),(1723,7932973744041330139274),(1729,138555110088899),(1731,279794095952431733781381193750),(1732,1116988926331912283),(1733,15101141145),(1734,14362820694),(1736,788217906056077447),(1737,15975425339125202829350),(1740,999905782454812829),(1748,999895335282360465),(1752,122056327962763),(1753,999905782857687197),(1754,1121530463808970936),(1755,106114483200145),(1756,1121530462734844057),(1759,72846562317888475188551850),(1760,1094498968627724434),(1766,1957934),(1767,139104933011629),(1769,136902151151776),(1770,12550750365),(1771,73451025232216983602512006),(1776,1139544311891157173),(1778,16980516913),(1783,12953428113),(1786,16913465464),(1787,80273610948733),(1788,102816216883354),(1789,16912613392),(1791,10469466140),(1794,138555110080632),(1796,9298167937122211668057),(1797,1071953479478657070),(1798,108202661326189092844003375),(1799,13825949774),(1800,119311374639259),(1802,12987052816778924843040),(1803,1121528814339891369),(1804,12550815919),(1808,75264635291046463315312792),(1811,131955221282913),(1813,138548666392600),(1814,16912678936),(1815,10201571352),(1816,138554706690072),(1820,16107651184),(1822,9335174031210079502548),(1823,614085967522769794793001386134),(1829,102814740168732),(1831,626470506440229363530265460768),(1832,8855504605810728960144),(1834,1139547061072363632),(1835,1035941171577012321),(1837,8781690634856765464745),(1840,131956429406298),(1841,8855401009271242760281),(1843,15033909344),(1844,1080977173152661568),(1845,2064570),(1846,999899733328797831),(1847,12483428368),(1854,1008911879848984609),(1857,1103507265045233832),(1859,1876154),(1860,102264380407942),(1862,1597626),(1863,133603213631627),(1865,55617266144289887205113992),(1867,47153715432770366409023521),(1869,15906619563),(1872,1040455773703315625),(1874,14966014030),(1876,67708036959933376402341984),(1878,74961702850856956573515928),(1879,623996741502682515503047737496),(1884,299615645461891771488432029721),(1888,932341339932147846),(1889,999901931882307729),(1890,999895334812565649),(1892,74960559017599351705911430),(1893,34154552733070276633559054),(1897,702645114417717281),(1899,113810192146567),(1900,44131105699797613446176793),(1902,1013431976714764481),(1903,1080966725309087856),(1905,123705326944391),(1906,133603750527158),(1909,6862891440529069260833),(1911,864770299802632225),(1912,702645110793838625),(1913,8855301930078433828897),(1914,136902151151773),(1915,968380584526274698),(1916,1008908578696323130),(1917,4827785482278861670450123669446678),(1920,1121528811319795872),(1925,1121502421832769696),(1927,96723215973969593341706272),(1928,102264245985359),(1931,648567828726947869),(1932,11806425149670160793647),(1935,1121502421430042769),(1937,138548129701967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a028ce4f1c71 0x25a4200404f892e 0x159c11e83cd0a86 0x321c26c8d8d0192) (w 0xf1c5c0872706be 0x284472d869f11de 0x12bc6f08011038e 0x1fc581804f0186)) (q (w 0x145429b801d1d0e 0x39ac28b8e390a3e 0x298473340118e4a 0x17cc01880110766) (w 0x2ba008c4970e4a 0x29dc1c78e8916ce 0x4441b81bf095e 0x1c94018801d0a6e))) (q (q (w 0x12346404011809e 0x12440324031886e 0x2e5c0e7846e809f 0x13440f68cfc80cb) (w 0xe2c0f784fa8113 0x78c1d981d8815f 0x2a2454b40b38046 0x124425341bf9946)) (q (w 0x4440388142838f 0x7b624a85c683c7 0x62143c0db0e1d 0x394075880d02ba) (w 0xaf6278883e8513 0x2eb20f1c16503c5 0x14f426b416782ce 0xdce0b98da8858b)))) (q (q (q (w 0x1f921c5c4951871 0xece39f86b5125e 0x80429c8d431525 0x12440ba8ae4876b) (w 0x11be6e983ba88cf 0xffa153c2a70251 0xad2247c3610842 0x109c13544d185a2)) (q (w 0x135e2488cea84d7 0xd52173c2e70581 0x61c65d450d85fe 0x147e2a4828c8a37) (w 0x1af229dc5351bad 0x15c40a3456780fe 0x1af653086ae8ae3 0x38b2387c51d1c59))) (q (q (w 0x1ab44bd870f0b82 0x1af41d0806d0d6e 0x1adc5768e308e1f 0x10b4219870f0d5a) (w 0xdcc08d880c885b 0x31621b9c48d10d2 0x1aec1b986790a0a 0xdc462c4373879e)) (q (w 0xf3c35d848d082a 0x203408c86a1085a 0x6f60de801c86e3 0xac3504505885a) (w 0x12341b8814b0a0a 0x1a82015c80d085a 0x19e40b98a5b16f6 0x1c22015c48d0056))))) (q (q (q (q (w 0x87c2fb830f0baa 0xc3e35286b90376 0x31621b8c08318b1 0x1aa411e830f12da) (w 0xc3c03486bc861f 0x3162187c3cf0d76 0xf3c35d830f071e 0x52c5bf80c3040a)) (q (w 0x46c256867906e2 0xdcc351802b000e 0x29441e786bb091a 0x1aec5308c588057) (w 0x1234645430f879e 0x19e21b8c02b085a 0x1142187c371061e 0xdc628b8a691346))) (q (q (w 0x2a464485b90b51 0x3754626869f0502 0x1714716801d1462 0x1c0a68497092a) (w 0x17ac017802d0276 0x17aa017c32107ca 0x1d401781410226 0xc840a68d5f07ca)) (q (w 0x17ac08a801c805f 0xc8401783e50d5a 0x296c1c586a0805f 0x44409641159b62) (w 0x1ab46cc85ea8223 0xbc19083e5029a 0xd741b284d2805f 0xd9655a801c825b)))) (q (q (q (w 0x1c40a3811b14a1 0x29421b9ca5b0d42 0xdce0a6837316f6 0x78418286f70ab9) (w 0x1bc211bc89f046e 0xe3e1838c0b166e 0x5d461e8c430f05 0xe3c11b822f0116)) (q (w 0x5c199832f113e 0x5b448242379a6e 0x18b441a438f80fe 0x1e0c3cd856f06c2) (w 0x14cc06580fb0f2e 0x1ab4652853d0a7e 0x1e8c1c788c5046e 0x4c00b873706d2))) (q (q (w 0x34dc1a3800d068a 0x1fc002832f0666 0x27242ae42378b5a 0x8de11b824d048e) (w 0xe3e1a3834301c1 0x4cc1d085b1174d 0x24f407088a30262 0xf3e2df8b270a72)) (q (w 0x21421f2c11b164d 0xf940cc81cf0262 0x2d541c783cf0962 0x8dc5938201060e) (w 0x332c126855d18b6 0x23e2098c24d0aba 0x4c4197807f0402 0x7d415c4131846e)))))) (q (q (q (q (q (w 0x4c603f82370262 0xae211bc63304d9 0x338215cc07f03fa 0x1fc438820d0ae6) (w 0xccc11f861e841b 0x8fe0d6807f0662 0x17043118e5119c1 0x14421e7c1a700fe)) (q (w 0x15842548d8b12e2 0x8fc10983070b7a 0x5d444a83330776 0xae40d6889f0922) (w 0xd344fd886687cb 0x2b2c2bc844d090a 0x84c09283070b7a 0x315418483bb05e6))) (q (q (w 0x1fb444a83310666 0xae40d6889f02da 0x4961f281310076 0x158424283950a21) (w 0xf3c2de81210af2 0xcbc49082590426 0xc2c11f83e50262 0xae4092820d060e)) (q (w 0x6b46e782fa8243 0xae40928121034e 0x140c26a412180fe 0x227c50f8c9f156a) (w 0x74092c5450242 0x6c603f81b0841b 0x41c106813102ea 0x31ec74d8abe820f)))) (q (q (q (w 0x41c0c483310c3e 0x41e106807f0922 0xaa415086b10039 0x83403f83310c3e) (w 0x1f8426d83b2847f 0xae63f28ba10fbe 0x1d12184c85d0939 0x31a2199c6bb0196)) (q (w 0x8fc0b883b38c7a 0x14c457143bb820e 0xf0c1f2c6af079f 0x8fc0b883bb0cf2) (w 0xf0c1e78738885b 0x32c228c68100fe 0x5c400283bb085a 0x1cfa216c23f00fe))) (q (q (w 0x1fc002842d12ba 0xf3c3d6442d820e 0x182c31983ff06c2 0x1cfc35a82d1056a) (w 0x3243f28ba10fbe 0x41c1068cab0776 0x10b4098807f000a 0xad41e187be8963)) (q (w 0xd841ff86350c1a 0xf3c3db44d38376 0x19743db44d585a2 0x228431f8669079e) (w 0x134c26a82b50c16 0xeec064814d0376 0x14083820d1956 0x12c4216813100fe))))) (q (q (q (q (w 0x1ec226ac23f02e2 0x135434a83cf0786 0x12c411f83bb02e2 0x5c426983e489ab) (w 0x135435c84b1085a 0x32ac11f83bb0192 0x1fc0028107041a 0x5c422841078262)) (q (w 0x8fc1dd84b1020e 0x125c13d410780fe 0x8fe1e3801c841b 0xf1a13dc4911419) (w 0x3a8419781df03d6 0x1be42ae8a0d095e 0x41e0838121003a 0x21f419889990b8d))) (q (q (w 0x4c608381310242 0x60c098853718d1 0x48443e8331030e 0x486098852d020e) (w 0x3a0a098c8a10bc1 0x15b400e43bb897e 0x24840bc881687cb 0x151403f81ad034e)) (q (w 0x10b62cb801c82f3 0x72228c4cf0f2d 0x9945a844b190f2 0x1b60368a1884cb) (w 0x3aba267cd2d0769 0xcc426782eb85d6 0x91e248824d048e 0x3cc24882eb0661)))) (q (q (q (w 0x11bc44487f6849b 0x1fc0f382fb060e 0xbae079811f049a 0x17e450685a1043d) (w 0x133e06582b30c12 0x1d1439c83c50ce9 0x1fc1638233099e 0x1ce46668b5e899f)) (q (w 0x168c67a44d380fe 0x10645a083ff1aca 0x159447984a90de2 0xacc3058633141a) (w 0x18c0a480c309a6 0x3240028aa5099e 0x3cc17d82c7048e 0x9cc248807f03ce))) (q (q (w 0x91e08f824d05d6 0x11bc182879308cd 0x93417d82eb048e 0x1fc0f380f3023e) (w 0xd6c24542478662 0x93613c8d1b06b2 0x22c46a84971259 0xc1656e801c85d7)) (q (w 0xbae29f82eb0615 0x332c1408abb1c09 0x1e8c69b87f5017a 0xbac34d87b71836) (w 0x2c432b80770402 0x8041838b27009a 0x2f634b801c80ef 0x336a140c25710c1))))))) (q (q (q (q (q (q (w 0xf6c03283570a92 0x37045b483c70aca 0x17140048c79039e 0x8a2032c4af092a) (w 0x24fc4248cdb0a92 0x6941a983570406 0x8541528283140e 0x70c25785c519e2)) (q (w 0x8a624a853b0996 0x2d320fcc1f9042d 0x12544dd83c909d2 0x9a43114217895e) (w 0xec17b42838ae6 0x84c2948beb0a4e 0x171469685bf0b7a 0x125409284b9068e))) (q (q (w 0xbc35441258922 0xa960ae86a08427 0x171412782490365 0xbae2e288968367) (w 0x1aba1acc8e30039 0x5de0ce81770196 0x2aea1e3c4af0835 0x9f400e43db8ade)) (q (w 0xffe2bb801c84fb 0x72233c57b0039 0x12bc00e446f8ad2 0x132e433801c895f) (w 0x72267c5610039 0x15e400e44d38ae6 0xf661ec801c89ab 0x72274c5630039)))) (q (q (q (w 0xa2c00e45058aea 0x14a645c801c8517 0x72299c9bd0039 0x266c00e453b9432) (w 0x158650e801c8a93 0x722b1ca2d0039 0x291c00e456594f2 0x15b653b801c8ad3)) (q (w 0x722b9ca430039 0x2c8c00e457595fa 0x15e6425801c8aef 0x722bdcb4f0039) (w 0x348c00e45979686 0x16c6671801c8b53 0x7205cc0b90039 0x29ec00e45b9957a))) (q (q (w 0x17e66c1801c8bc3 0x7230fc9330039 0x2a1c00e462d9566 0x188e311801c8caf) (w 0x7232ec8cb0039 0x327c00e46759b82 0x1a5e64e801c8d2b 0x7234fcae10039)) (q (w 0x1bac00e46a1989a 0x1ac64e0801c8d47 0x722afc55f0039 0xc7400e46b79d1e) (w 0x12ee25d801c863b 0x7235ecee50039 0x267400e46678cce 0x1bde5a6801c8dd7))))) (q (q (q (q (w 0x7237cce3d0039 0x3ec00e436986d2 0x1c264dd801c81f7 0x72379c6f30039) (w 0x9a400e470f9496 0xa16142801c84d3 0x72148c2910039 0x6ac00e40298052)) (q (w 0x1c96579801c8357 0x7220dc41b0039 0x198c00e4215842a 0xe7e1cf801c8cc7) (w 0x721b5c36b0039 0x1a6400e45278a4e 0x177e2ef801c8d33 0x72362c6c50039))) (q (q (w 0x1e400e43d587aa 0x1c9e67c801c80f3 0x72398caf50039 0x1ba400e406d80da) (w 0x196032801c8dd3 0x72114c2290039 0xa0c00e4217842e 0x496092801c8507)) (q (w 0x17ca00ec3c70039 0xeb21e3c8b7059e 0xe24019410f821e 0xce71f8453080a) (w 0xefa202c53903d9 0x14e400380810406 0x4c609880f688a7 0x2fbc327815f005d)))) (q (q (q (w 0x1d1e52d8ea88a73 0x1a0238fccd10e3d 0x4843a54757809e 0x93c03d822e8eb7) (w 0x22da3b0c1c30a7a 0x54c39986c70fda 0x22da3b6c74102be 0x1a041cd8a890242)) (q (w 0x1b1c0a8814f0e66 0x1a943b6873f08fa 0xcc23b6c7370e82 0x146a3bacdef16ae) (w 0x55c39f849108f2 0x1cdc3a087750d02 0x1cfa28dc76d029a 0x1d040ac81550eae))) (q (q (w 0x146c39947578e6e 0x2c3228dc76d0eae 0x1ccc6858b57102e 0x1cfc3b6814d02c2) (w 0x1dee28d86c708fa 0x35e06b807500b9 0x25c3c3c05919a1 0x1c439d41438286)) (q (w 0xfc06b8b090286 0x35e3a0873708fe 0x17404b87870281 0x11f406b803b00f6) (w 0x1d0439b847f007e 0x146c363877b0d02 0x3c201fc14d0eda 0x179c08085bf03ce)))))) (q (q (q (q (q (w 0x164584812319a2 0x1dd404e80970286 0x1c403a871e80b3 0x2ec396405980b2) (w 0xdc01e8b0900b6 0x6cc04a8cd0806f 0x16e03d80bb0282 0x1d040d98ab70e59)) (q (w 0x1744be8e9280bb 0x16c584813b0b0a 0xdc02c803b00f6 0x1d04027803f029a) (w 0x1dd439940378e6e 0x53401b86c70eae 0x1660e3873e806f 0xfc0a686c702a6))) (q (q (w 0x333202dc0370d4a 0x1766858d6912fa 0x1ccc0af8cd30e7d 0xdc352803f00ba) (w 0x22545ab403780b6 0x71c39f815d0d4a 0x1a0401f814d1a16 0x58402c405b806e)) (q (w 0xfc0a6805b0e66 0x16202dc0370d02 0x1a0402d86c702ae 0x2d1c0a6803f006e) (w 0x60408b8a90806f 0x10d430184a2807f 0x12bc1da4059891a 0x17629782e080b7)))) (q (q (q (w 0x14bc2a78949184d 0x17602e8467097e 0x1b8204ac8a51e1d 0x17aa04bc77d0cfe) (w 0x92c4a4803b1baa 0x205c4b583ad0a9e 0x69c0d685c50922 0x2ee0a68525035e)) (q (w 0x2c0c73381611cdd 0x96c4a48dd501af 0x34840d781a7035a 0x3c60a68817075a) (w 0x3c6078825d1a41 0x45e64689a50aa5 0x197c00681551325 0x2a7423c835d0c96))) (q (q (w 0x205c078811704ba 0x69c2e085bd09aa 0x2ec0a68525035e 0x1b240ac87588177) (w 0x54435640f18e9a 0x17f208bc7690d9e 0x2ee05d81238a4a 0x14b401283071605)) (q (w 0x16ac164831e804b 0x186c67f82410656 0x152c26c84c50ca6 0x1f5c3fe869b1ace) (w 0x943f9870d0efa 0x309c1ac84ab099e 0x97412589490192 0x16b42968d210466))))) (q (q (q (q (w 0x6bc0d381ad055e 0x48c08f80bb0412 0x5e429285bd0ade 0xbec0c38546804b) (w 0x69c0d685c11242 0x205c12d85450a4a 0x19ba08fc025055e 0x6ec2968c1f0ab6)) (q (w 0x362c49841238eee 0x50e29289868283 0x15bc3be81231605 0x224c49d8c1d0192) (w 0x6bc2e085bd0286 0x48e08f85250bfa 0x359c195868d184d 0x8cc4a484d90ffa))) (q (q (w 0x14b466e88750b9e 0x14940d781a7035a 0x3242b780bb0246 0x50c449893b183a) (w 0x17f40d785c10b7a 0x224c0a082af0a4a 0x17f408f81af0286 0x121205dc5250b82)) (q (w 0x16f41f980bb0966 0x9629280250b82 0x180a05dc5170e61 0x2df208fc49513e2) (w 0x14dc09641238706 0x36c452d86ec825b 0x2d920a0c4950716 0x57c218414381ca)))) (q (q (q (w 0x5e467d877082f3 0x12541b941818426 0x6be2d68ace835b 0x25ca104c7e911a5) (w 0x234c10486ed00e2 0x9061a980b88413 0x2040428bf50e01 0x96e3028e148103)) (q (w 0x114212ec76118d1 0xb262e2834b09f6 0x3400581cf03ed 0xe408041cf8012) (w 0xb8604285f48073 0x1eb217dc4030899 0x2640c54373995a 0xe0e1c78d368133))) (q (q (w 0x5a21f9c4050191 0x12e430c41698922 0x22a21adc35b097e 0x1f3c2d187f7023e) (w 0xd845a4435b86b6 0x30c43444038376 0x113645785908863 0x22f2228ce091015)) (q (w 0x2f2c360447f892e 0x4e43a587ff0efe 0x103420080048273 0x10061e680c306be) (w 0x94a041c08302cd 0xd6c1ae416786b6 0xd761ad889084a7 0x10ea206c35b1125)))))))) (q (q (q (q (q (q (q (w 0xd6c4bd443b86b6 0x10fe1ad843e8947 0x2a00ac35b0029 0xd6c51a400b86b6) (w 0x12e61ad8ad68967 0x27d225fc35b15e1 0xd6c59844fb86b6 0x14961ad85748a37)) (q (w 0x1bc2297c35b14e5 0xd6c41c454586b6 0x154e1ad8c988a8f 0x34c22adc35b12e1) (w 0xd6c69d457586b6 0x11ee1ad847a8b0b 0x356a205c35b0815 0xd6c0ee45cf86b6))) (q (q (w 0x179e1ad870a83bb 0x289218ec35b0639 0xd6c69445f586b6 0x18161ad89fe8bfb) (w 0x1bda23ac35b08e9 0xd6c23b464b86b6 0x197e1ad87ec88ef 0x19020bdc35b02f5)) (q (w 0xd6c027464186b6 0x19be1ad8d32809f 0x19b226ec35b09b9 0xd6c2e9466d86b6) (w 0x9e61ad82788ba7 0x149a2d3c35b0b4d 0xd6c2ef452786b6 0x6161ad81848bbf)))) (q (q (q (w 0x85a0dfc35b037d 0xd6c0d9421786b6 0xfe1ad803e8367 0x73a096c35b0259) (w 0x32c26841cf86b6 0x13462d5878886b7 0x1e9433fc5a30f11 0xcaa346cd210d03)) (q (w 0x1d3a356c2cf1bca 0xa3c11f44d189a2 0x1c2410b81dd051f 0x9c425783c91482) (w 0x16943d2421789a2 0x136442888750e9e 0x1b1e26181b500c6 0x18a442082b5074e))) (q (q (w 0x2b2431a86310c1a 0x1e5419f833b0672 0x1b1c26446cf842e 0x18c43148841074e) (w 0x18a619f833b0672 0x1e8437482ab08e9 0xcdc615878d0842 0x21d434044758832)) (q (w 0x189c32684c309b2 0xcec23a8063074e 0xcf431483fb067e 0x30c06586ab0672) (w 0x1e141e787810d9e 0x14b40f682170f2a 0xfee6f2821a867b 0x1d3c2d283030f4a))))) (q (q (q (q (w 0x176c30682b11232 0xcfc0dd84c90ca6 0x1e5419e87190672 0x7c41fd4475842e) (w 0x1e242d187a508ea 0x6ec26486530bb6 0xcfc19c833d0e32 0x27a19ec2170f2a)) (q (w 0x176c42986810466 0xce40dd84c90ca6 0x27e10b8795067e 0x14b410b82af1b7d) (w 0x13ec2cf43fb8402 0x80469c833708eb 0x94c282859c8b4b 0x1aac27d85a509de))) (q (q (w 0x1d9c16782cd0f42 0xfee69c83fb04aa 0xcdc04f87190402 0x1aaa04fc33d058e) (w 0xb3c16687a108ea 0x152c12a85190ece 0xb1c29683370aa2 0xf0c3c64475867a)) (q (w 0x25fc3d086ab1b72 0x1a1c69682cf059a 0x94412b81fb0ece 0xa3428f824b04aa) (w 0x80410b82c7055e 0x1a320fdc33d08ea 0x194c2ed88530466 0x7ec38c81bb0992)))) (q (q (q (w 0xcfc19c809f0f02 0x1aaa04fc2170f2a 0x6743c28ac90196 0x297c5644255892a) (w 0x95e1bd816b033a 0x1aac16682650ecd 0x18c034868704ae 0x18ac163833b074e)) (q (w 0x6ec26486510c66 0x1e5419c833f0e32 0xf3c3c04217842e 0x1e0210bc33d042e) (w 0x7c410b81fb07f6 0xcf41638337013e 0xce449b409f89a2 0x246443641fb867e))) (q (q (w 0x18cc12a85c6842f 0x95638c81fb0ca2 0x9543ca86950d01 0x183406e885284ab) (w 0x6ec4ef86530bb6 0x1e6411e833f0672 0x196c2c640dd813e 0x172c26c829d0a86)) (q (w 0x1e440da81b7047e 0x99604f87990dde 0x8fc38981df18d5 0x150c04884d90d0e) (w 0x87c304806311fa 0x1e6411e82af042e 0x14540a684af013e 0x1c6406e879506b2)))))) (q (q (q (q (q (w 0xac411c8066842f 0x17dc41885d50cb2 0x14542f88265042e 0x7c4105835903e6) (w 0xc00086ef0f22 0x27c3cc823d05fe 0x1c6406e8795059e 0x1aac0f0818c8003)) (q (w 0x106407a823f0e26 0x15bc2c6858f09b2 0xac4061827308de 0x53425782af056a) (w 0x1e32001c5d5104a 0x1e9424d856f0966 0x16dc2c685910a2a 0x8fc54184d90a86))) (q (q (w 0x209432c8003036a 0x1e6419b85f71062 0x1aaa033c4af013e 0x9cc08482b301ea) (w 0x1064358846f0802 0x22ac2c685910ade 0x12bc15788250baa 0x27434340f5829a)) (q (w 0x33f405781eb0122 0x8740da8063047e 0x8f400080670436 0x12bc167809f0f32) (w 0x1c643d080dd0f2a 0x2bc07a4001829a 0x1c1411f808909b2 0xc9430a8003036a)))) (q (q (q (w 0x27c3cc823d0002 0x3743ca84af059e 0x228a000c7190f42 0x2d42e18205097a) (w 0x11bc3d283590ada 0x15bc2d785150d62 0x1e6419b858d0a86 0xe25787a1013e)) (q (w 0x6d43d4891b0561 0x23f400184d9047e 0x185c41888a1104a 0x419586130c2a) (w 0x1e8416780dd0f2a 0x1e643b3823d04aa 0x62aa8719013e 0x14541ac81fd0b9d))) (q (q (w 0x15ec26c84ed0a86 0x5444e84003895e 0x95c59a86ab0d9a 0x18c034878d0d0e) (w 0x176c319821f0782 0x7ec32986510c36 0x14dc3ca87810376 0x1c643b3823d0a6a)) (q (w 0x6000809f0f32 0x6241cd8b39094d 0x1a43c6868700c7 0xcec19c83a70782) (w 0xf043c64067866e 0x7ec29a879480d3 0x171403386270c9a 0x1e02033c09f0f32))))) (q (q (q (q (w 0x1e9409080670a6e 0x7b409040678cfe 0x1c6434080670113 0x2142000c4d10002) (w 0x16ac3a782011396 0x22c29f82af0f12 0x10c456440678002 0x2a2c00040918002)) (q (w 0x1e0404f879900d2 0x24434340af80ce 0x18cc1e0878d078a 0x19c3c0809f0f32) (w 0x4643624067815e 0x214422980850c22 0x134400082af066e 0x19c32884c9036a))) (q (q (w 0x19e3ca8339067e 0x307c1ee866f19f9 0x16c10086950cae 0x134402dc4af0a7a) (w 0x60338001013e 0x210a033c5ab0e9d 0x320c69688cf136e 0x1d3c076871b00f2)) (q (w 0x1cd419b85ab0a2e 0x1e242d187a50002 0x24424a89f28123 0x24403487988123) (w 0x1cd42e280ee80d3 0x3fc03440918002 0x443c040698122 0x19c000873500d2)))) (q (q (q (w 0x4843b840018f12 0x14d40e940678fce 0x246301862280d3 0x65a04fc4611305) (w 0x2be10281fd0b0a 0x2d63f3801119c9 0xcd206ec15f031d 0x214c110823301fa)) (q (w 0x39444640f58376 0x8940ec40fd81d6 0x7fc161418990a2 0x2be6a28205015e) (w 0x1474281856504a5 0x104c1ec8196831b 0xd4421d8d7707ea 0x1254279839e831f))) (q (q (w 0x74c075819683a7 0x24220ecc79b040a 0x62a0f9c537010e 0x1840ef832f06fe) (w 0x524266890d03aa 0x7f40f985ed0066 0x63c1b583530402 0x105c20a85530946)) (q (w 0x8140cb836d03b2 0xd440e984950f36 0x52403080988067 0x3b401489671462) (w 0xe24019807f015e 0xdb40ec84150946 0xd440c781d3032e 0x7f41008205092a))))))) (q (q (q (q (q (q (w 0x180c2e040338f36 0x1e6c0198bc1031a 0x124473040338926 0x31ca030c541092e) (w 0x171446c40998b8a 0x171428d82bc815f 0x255c453418b89e2 0x171439e89170196)) (q (w 0x88a0c6c6b30ede 0x187c3ec85510b72 0x12543dd818d05ca 0x1843e98e1709e2) (w 0xa3a0c6c7210b8a 0xec0c6418f89e2 0x1e2c03087d30316 0xaac03087d3031e))) (q (q (w 0x75a030c0610fa6 0x1ec04e418b96ea 0x3bbc127818d807a 0x3c2c0c584910f96) (w 0x75a0c7c061029a 0xcd412f868f02ba 0x674359818b05e2 0x186030814d031e)) (q (w 0x63e0a682f10661 0x68409e859706a9 0x10404e807500e2 0x125473e814d19aa) (w 0x1c5a020c18f0922 0x1020e9c72302be 0x124424a87730696 0x7562df8b788083)))) (q (q (q (w 0x57c2d185bf0efd 0x1041f683ef03aa 0x63c248821300c2 0x1f9c0af877e8083) (w 0x6a4020866d0b46 0x12441098061034e 0x7c406e4041831e 0x168428787e70efe)) (q (w 0xdc2e285a31782 0xd2c0918391173e 0x120c29587730222 0x166c30f8cd50a0a) (w 0x79c0f582630b3e 0x125c0e9804103be 0x12440c08e7d0426 0x53403081a70b8a))) (q (q (w 0x31b2020c18f092a 0x171473e824f00f6 0x1040c78491029a 0xec040822e8083) (w 0x42405284910b8a 0x167c0f781eb0216 0x5340d389890a52 0xea052c04105ea)) (q (w 0x294224814d031a 0x58434440dd8082 0x315a085c78f0ed2 0xec0a68081027e) (w 0x7041018b708223 0x1714117895319be 0x4ac1ce81288247 0x48c040813d016e))))) (q (q (q (q (w 0x3741d6810b04a6 0x53401d8f0b0896 0x10405284430892 0x37606c8556816f) (w 0x114c1bb85010341 0x44466f80dd0d2e 0x93c0f483ad0216 0x3c2c24b80b703be)) (q (w 0x29422584490076 0x12540a6804105ea 0x29609e86c48083 0x21409e83050329) (w 0xe3c1d780af0402 0xec1c18354815f 0xed42678306816f 0x199c2cd83550402))) (q (q (w 0x1a5c05b825103d6 0x2de24882f50076 0x3766fd83c51781 0x324c12f849718d1) (w 0x1be2085c4911756 0x188a088c4950aee 0x339a091c66307da 0x182424b88411c1a)) (q (w 0x27e43a28333056a 0x9cc25841298ff2 0x22841fe82b3079a 0x38340bb412b915a) (w 0x4ac06584970d72 0x204c10c8495000a 0xf0424b87388257 0x216c309812b0e7e)))) (q (q (q (w 0x1dc424b8bb28257 0x1425581290256 0x2641aa4129892a 0xb1c17281290192) (w 0x48c22783870c3e 0x44425c85df0cce 0x134c20c8cd501f6 0x2dc02084950cc6)) (q (w 0x1d2a020c10b0922 0x168c71685a115d6 0x20145008a448133 0x1f9c24b87b90782) (w 0x1a7a020c0410922 0x10205bc0ed119e 0x2da020c0610b46 0x173205bc569092a))) (q (q (w 0x295c15983d30322 0x2822085c0cb059a 0x48e000845f08ba 0x3cc50689f30271) (w 0x32c0af8321055e 0x176413641298f92 0x1f640798cf50132 0x19f466d412b855e)) (q (w 0x28cc1e48167111a 0x19d41398d87100a 0x12bc3e480cb1cd6 0x4e434c85968273) (w 0x125c09584af0e12 0x57c3e48e6b0b8a 0x33d2094c129059a 0x22b41368a0d13e2)))))) (q (q (q (q (q (w 0x1b8c0a9849d0c76 0x39ac3d38db3189e 0x202c53885b08273 0x7f41cb825282cf) (w 0x1c4c2be850509d6 0x12bc2e280410af2 0x182c1af823682ef 0x5dc40581671df6)) (q (w 0x39ac3d384af0e12 0x171410c80cb055e 0x4a43bf8139092e 0x59e07987c912c6) (w 0x9cc25588cf1249 0x3d415b8e0d03e2 0x18c42ed860d1082 0x4ac13682c70c6a))) (q (q (w 0x59c3ff8cf50b42 0x1dfc09c84970f72 0x39ac07989630252 0x3d63e480cb055e) (w 0x2144042c0850149 0x18c442084c9036a 0x125c2298cf504da 0x1f243d380f50192)) (q (w 0x2963ff82af1cd6 0x294094c4910fcd 0x29624a84ab095e 0x192c11283a90269) (w 0x1c242e280e1080e 0x3d409440e1892a 0x125405280e10e5e 0x26fc6fd40a59cd6)))) (q (q (q (w 0x5440a787e70efe 0x37ea07ac6e302a6 0x51c0ad80fd00e2 0x36cc089877f028a) (w 0x3f6735814d0f4e 0x322094c60301ea 0xacc04c82731c32 0x9ac06586350c1a)) (q (w 0x29409487c919ea 0x3cc15787d91cd6 0x37ea04cc80b05a2 0x53c243877f049a) (w 0x3f437180f502a2 0x31d207ac14d0252 0x374c4f98711048e 0x37ec13c8def0132))) (q (q (w 0x1e9c6d986e3029e 0x39ac05280f5029a 0x32f404c40fd84f6 0x56c3718dfb08f6) (w 0x9ec07e877f02a2 0x294735814d0f4e 0x1b8c6d9877e8133 0x2643f3815302be)) (q (w 0x2660528e6b0f4e 0x236c12985df1731 0x17427140fd892a 0xe7c3588e671c1e) (w 0x14742b6838d07b2 0x12bc2b280fd04f6 0xdd4121852480bb 0xe54036805d032e))))) (q (q (q (q (w 0xe5c2b68057071a 0x159407e83510a3a 0x14d4257849511b6 0x15ec520852480af) (w 0x15c73581fd0b9e 0x1c140e4800706d6 0x236c41985df072e 0x12541ba8535095e)) (q (w 0x1834456810a80af 0x18bc24e86430c76 0x1fac00281270666 0x11943a287e10d76) (w 0x76c1de819f063e 0x195c60f80790c96 0x168c40284af0a6a 0x1c1c3f585ab0ebe))) (q (q (w 0x43f083210a12 0x1a54498809480bb 0xc8438787450666 0x1b740898a3104e6) (w 0x8d418c88050ebe 0x1b63e1831b0626 0x1d1419981310565 0x1b743af81130e1e)) (q (w 0xc5c18882950536 0x398c036805d05a6 0x17635d87c30932 0x1482036c491097d) (w 0x21c429383870ab6 0x134c311861f0cba 0x18044be40958b8a 0x119c13e82c10ad6)))) (q (q (q (w 0x1ce039824281fb 0x42e24884970b01 0x42c3258d4f1a69 0x38422980af0402) (w 0x422085c4950082 0x4cc09d80231a9e 0x2c9c0c4885100aa 0x36240708453015e)) (q (w 0x42c03b880b0d7e 0x125c20c85f30b46 0x125400284230842 0x168c21640558982) (w 0x1864114824080ef 0x70c10a807708de 0x12bc07080651806 0x10843d184970b8a))) (q (q (w 0x10843fe8495000a 0x19602a8495000a 0x7410881f903b9 0x10424b8695095e) (w 0x2d84124883c80ef 0x1ae437481dd0a9a 0x154032804100ee 0x125c2e284190846)) (q (w 0x2efa02ac495000a 0x1040ee854d0492 0x1962488077092e 0xa8426183d10bd1) (w 0x12ac2ce84d90196 0x106c1ff834f0d6a 0x14248873f0dd2 0x1f82057c041092a))))))))) (q (q (q (q (q (q (q (q (w 0x2bc0ee806516c2 0x171403b87df06c2 0x10424a80050922 0x191c1c9842480cb) (w 0x1714255836319b6 0x17845db40778002 0x26c01e83bb0366 0xd5c1cc8a7d0c32)) (q (w 0x124424b850b19b6 0x1ec38e816b092a 0x16ec228403d8b8a 0x399c2d1856f1536) (w 0x277c40986690b1a 0x26e3ef87e5103a 0x125404d82811865 0x1b9473340af8922))) (q (q (w 0x1f7c1b080af0722 0x1dc01e84af08a6 0x1f9400287db092e 0xf624a84911956) (w 0xd8411984e11865 0x140c3ef822d197e 0x12542e284ab095e 0x145403d84910fca)) (q (w 0x2be0708e6680ef 0x14248803d00ee 0x1244057403d892a 0x12441008e6680ef) (w 0x26c2048c32815f 0x12542e2839106a2 0x143a04dc4970922 0xd842e2809b015e)))) (q (q (q (w 0x138204dc4910fbe 0x114428b8c33048a 0xd8404d85150b46 0x12ac25784530fbe) (w 0x22ec01e869100ee 0x1dc420c80650fca 0x1254002849100aa 0x1041a7403d8aaa)) (q (w 0xd842c984d900ab 0x32c3b882cd0fbe 0x14248873f0d6a 0xc2f94065892a) (w 0x1f8430488fd0007 0xc3f0407789ca 0x28c40bc400389ca 0x198430d885b0be6))) (q (q (w 0xacc1398003059a 0x13943f0823d00ee 0x32c0328041069e 0x1cfc3b886b5059a) (w 0x1465480c90832 0x124401e819d1956 0x226c0924003892a 0x38b426983650a2e)) (q (w 0xf0473184f10be6 0x12446558ca90832 0x15424a80050846 0xf40ce8cab0006) (w 0xe24a84910832 0x125c217849717a1 0x1eb421084970f6e 0x124424b84190006))))) (q (q (q (q (w 0x30c2001c495000a 0x1f2c24b85c516c2 0x1ba40308c950922 0x108c3eb86b30076) (w 0x1400187cb0842 0xe20c8491092a 0xb9455681e505b9 0x1562ba8306807b)) (q (w 0xcac0378b210191 0x7fc35b8e3880c3 0xcc38d805480cb 0x14c2a4898d038a) (w 0x38e4032827101da 0x156019830680a7 0x662032c3750e09 0x154145879b1466))) (q (q (w 0x208418487e080df 0x25945a98a5b02e6 0x14c3a284950942 0x2ff422040779006) (w 0x182c31f807709ce 0x27e40198dd50e52 0x200c02984050192 0x5b40ba8e3e8067)) (q (w 0x16fc2d384e909aa 0x3bdc31180330ef2 0x180c5e084950f36 0x124c02a83f704e6) (w 0x192003c06f000e 0x1bc0038057005a 0xb62cb8e38800f 0xb4019cedf1c71)))) (q (q (q (w 0x734393402d8012 0x26e4003875e80a7 0x15e0dd835a80ab 0x12a424685fd094d) (w 0x38e4003810680cb 0x42e840079782 0x1de000834880df 0xf7a04dc00108d5)) (q (w 0x416540af8002 0x41e30689dc8003 0x1c22085c1190b2d 0x1fc1eb4127892a) (w 0x4ae2488edc8253 0x296a098c4911539 0x123401f4135892a 0x4e603f8ec8807f))) (q (q (w 0x15c20b3c4950d41 0x282c596400f801e 0x5de2b9856105b6 0x2d20c4c71b0e21) (w 0x1fc4c0819d16a6 0x1c3c08c888d0396 0x2d62a480ed119e 0x88422c83a50991)) (q (w 0x1ee42ed86371026 0xf3400886430c76 0x7c43ee856b093a 0x1c4455f82d90552) (w 0x22340e580c9016a 0x46408987d908d2 0x3b425787ff119e 0x7840da85a90956)))))) (q (q (q (q (q (w 0x1d94387810d0a92 0x124407740118932 0x233c4db80110fce 0x463b280ed0b52) (w 0x3b439582910581 0xb6c1728188816b 0x2d605a82ff0022 0x3a43608c2b0fcd)) (q (w 0x22340a881590052 0x44c08d81190dc6 0x1fc3bf80b50e1e 0xc2a05ace6b0053) (w 0x3a60898a31030a 0x1a2086c2a50031 0x1af40cb40698402 0xadc40f858a830b))) (q (q (w 0x236c20780c30832 0xb1435182068313 0xd0c1a0819b030a 0x6361428185832e) (w 0x65c0cd834100d1 0x65a034c185031a 0x364c3294185871e 0x221409089030dda)) (q (w 0x18e42e084db023e 0x27c44f984ff0dea 0x1e8c0c280c90376 0x9cc6fb87a706d2) (w 0x66c14283e51162 0x1a430e8197068a 0x3fc034ce890b8a 0x1e9c43d8be281ff)))) (q (q (q (w 0x1bf41a1819b0b46 0x65c03480ff0e02 0x3fc03481d081ff 0x3fc3c18497032e) (w 0xe3c7444069832e 0x1aec2e4826a81ff 0x63600b8068830b 0x168c0c7c0e90da9)) (q (w 0x53424a80f51cd6 0x1c9433d40f582a6 0x3d607a814d0c06 0x24e20c8c1351d11) (w 0x3d20cac0190512 0x20c0ca40f58926 0x53424a889d0716 0x392c44786c8832b))) (q (q (w 0x1f409a850d028e 0x5740a68495032a 0x181a0cac0f502a6 0x53478f8def1ba6) (w 0x173c6ea8bda8333 0x3c7c0cc8ef51b6e 0x3d4286814d01ea 0x5245d682888333)) (q (w 0x1a4a0cec14d092a 0x3bd461f88171e02 0x3d40cc889d032a 0x227207ac14d02ba) (w 0x21c086415d835a 0x19e40ce8c5d0106 0x3d40ae838b022a 0x1ad2041c14d092a))))) (q (q (q (q (w 0x12543a34087861e 0xa9c00740f58716 0x5140a381430092 0x399a007cd0b092a) (w 0x53400780830226 0x265c380400f8106 0x125417f8b7b1852 0x4367338049826a)) (q (w 0x3c36b814f0d22 0x3e0418087029a 0x39ac031c49500c5 0x3a2208ac11d002e) (w 0x4d400781150716 0x180c2534115829a 0x3940c8411d892a 0x534007811512be))) (q (q (w 0x2dec034830681cb 0xa842a24115826a 0x4546b4833104be 0x3960a680e51bde) (w 0x36c425680630095 0x53424a80e50026 0x211c36f404b801e 0x10d42e9855b04c2)) (q (w 0x14c454b87150866 0x6c2031c495134e 0x12c10c8589029a 0x18c29881d081cb) (w 0x39408e84950742 0x1a6a031c14d001e 0x12544c886e1029e 0x3c0258083010e)))) (q (q (q (w 0x3c01f8063029a 0xd3419685fa807f 0x3c1fc8063007e 0x534198400f87e6) (w 0xe4005403f85d2 0x105a01cc0df09ba 0x3b5c1d5801907b2 0x12e06d8881092a)) (q (w 0x1c040ab84810c89 0x12c20b852f07b2 0x22040268ed70756 0x236c1f481ed050e) (w 0x534007849501b6 0x534113404b8c06 0x137468580c080c7 0x20e00480398072))) (q (q (w 0x18c04189f10119 0x7b402588950e4a 0x220402680db07aa 0x3c24a8287029a) (w 0x2cec1778c5e8097 0x3a2400ac0a7002a 0x12c09a81af1bde 0x220402680db167e)) (q (w 0x3c24a8287029a 0x22340d089948097 0xa1c00ac04d002a 0x36c44088db026a) (w 0x31a2031cdef092a 0x24e403183e9102e 0xf54004803901b6 0x54440400981b6))))))) (q (q (q (q (q (q (w 0x125406d88db050e 0x534007804b0012 0x10f42c1856a802b 0x68c1ec80b1037a) (w 0x22040268009002a 0x236c0258287029a 0x2624a800f01b6 0x26004803f001d)) (q (w 0x3e24a84370949 0x1d41d6886f01ad 0x7c00780158012 0x53424a80eb028a) (w 0x40c21b8014801f 0x7c075814d001e 0x3ac0a684950292 0x24e408e8e7c801f))) (q (q (w 0x3ac004814d026a 0x53c365400f801e 0x241878ed30d0a 0x203421b890e802b) (w 0x1da4344815b0056 0x7e00484950026 0x181201cc0d50179 0x11e4301847d022e)) (q (w 0x240a68e6b152e 0x4b201fc0090bd6 0x12e24a807d109a 0x3a240f18dff01e1) (w 0x56406b804b0072 0x9c446d8b031cce 0x3c004849507aa 0x183a01cc03f01b6)))) (q (q (q (w 0x39ac487835d0c06 0x125406d8039086e 0x1de201cc03f029a 0x29746ab403f8412) (w 0x6940d081a302b6 0x101400f8019011a 0x53401c8b7b0dda 0x334a00cc00f0012)) (q (w 0x5200cc0190c06 0x12b40a280db00ca 0x125400c80130236 0x203200ac14d0072) (w 0x1bb40b48cbd1db2 0xe45bd801508fe 0x660078009029a 0x1bb400c80310881))) (q (q (w 0x3c004801508fe 0x560a6803916f6 0x36c02489ab0289 0x53424a8181075a) (w 0x5401c800f0012 0x3d40af8140801f 0x3c43782131cfa 0x5340048039002a)) (q (w 0x3e0348dd48013 0x1224075816516f6 0x3a2200ac4951b62 0x125409a838b1b62) (w 0x1f2a00ac01502ca 0x1b543b787d91622 0x1ad426989628033 0x15fa00fc4951956))))) (q (q (q (q (w 0x18b2018c2db05be 0xc4092891f0c02 0xc613484950b7a 0x16744d985bf14a2) (w 0x1ad44b1801f0832 0x7e71784951956 0x188c32e84d30061 0x146c6803d0073)) (q (w 0x106465589e7092a 0x7c21184950f76 0x2de201ece67003f 0x1f2c020803d0072) (w 0x125400f8cab0832 0x8046658522803f 0x126052874a807b 0x124400f404b8b46))) (q (q (w 0x1362e28e4e803f 0x2c0a031c0fd05f9 0x1962f9807f05aa 0x171470783c100a1) (w 0x1fc0328b03092e 0x146735801f0be6 0x2dc387884300c5 0x2da031c8cf136e)) (q (w 0x1fc0314065858e 0x18e24a807901da 0x1b5403ac1130e1d 0x2f2401485a311fe) (w 0x7c028806500c6 0x16cc27a402980fe 0x14616a85b51502 0x2dc03185a30021)))) (q (q (q (w 0xa43e58e6705fe 0xa603f85ea8023 0x12bc05c83530c31 0x42032c497092a) (w 0x440c080750052 0x136c71c401180fe 0x1d62578b5c8053 0x9b4247835f19de)) (q (w 0x20e16880cb0b8a 0x9d42ac83b900ed 0x127425a893507c2 0x18ec33480f70566) (w 0x22b414c85e50c1a 0x383c1de80830c6a 0x16b406582d1092e 0x7c2f98e6b116e))) (q (q (w 0x125400880050aaa 0x1d62e2807480ef 0x261414f83810245 0x3e424e8093096a) (w 0x179431d866901ee 0x32c1368635115a 0x3954398840a810f 0xf0c1e0869b1006)) (q (w 0x1f5c3db85a31016 0xf047278744811b 0x1442e287390e96 0x322049c495000a) (w 0x186c07d8167083e 0x190c25b856f015e 0x1d44d784f5030a 0x295c026835f08aa)))))) (q (q (q (q (q (w 0x32c14c80a5010e 0x14417f85c50126 0x13600f8495000a 0x123c1af80750fa1) (w 0x1cf4065829904da 0x234028804d0f56 0x142aa801f092e 0x2c5403b82ff092a)) (q (w 0x484405404d8022 0x2363eb877d0b46 0x33d2049c75b0e65 0xd7c03a8c070242) (w 0x24c06582d1010e 0x21e24a80050b46 0xd7c13989db04d9 0x12bc03a81270b62))) (q (q (w 0x1272049c2d10196 0x1c31d817d08e6 0xf0c1e088ad1bf6 0x1f6404987d1091e) (w 0x1cf43b780cb0242 0x155424b80870f56 0x1403b804d011a 0x13624a801f0022)) (q (w 0x1f7c1b084970f59 0xa64135835f00ea 0xb443e585ab0b46 0x1343f2873f0196) (w 0x440028555003e 0x3a42f9404d892a 0x54c0a686e10efa 0x33ba03ac04d02be)))) (q (q (q (w 0x136403288750052 0x19a449a85910ade 0x125c7078083115a 0x3bca014c2d11cd6) (w 0x12bc04980730242 0xdc03a84970052 0x13400f8011000a 0x41c31a4065892a)) (q (w 0x301c0c0826d1462 0x1ce0af80cb0242 0x2642d1818f0315 0x54c0088037029a) (w 0x1943b54077809a 0x125c03b812100e6 0x7c03a82d10052 0x12540088005006e))) (q (q (w 0x1892008c04d02be 0x2fc26780a9073a 0x375408583f702ce 0x5e45188113092e) (w 0x399c2d187e700ce 0x1f2c0a684950b8a 0x46248804d0022 0x2942014ce4f0d75)) (q (w 0x1acc715801100c6 0xf04014404d8022 0x1ad435f801f0b8a 0x1abc3548491005e) (w 0x1344a68011092e 0xa600886b31c56 0x1254014812114a1 0x460088e2d0022))))) (q (q (q (q (w 0x12540bb402988da 0x12542698378809b 0x384401e40638022 0x12541fb862d162e) (w 0x7600e8010807b 0xbac064885b00b9 0xc9c19582331572 0x127416386430c36)) (q (w 0x188c438845b1c42 0x4400f849509a6 0x44257828280bb 0xbac19487b280cb) (w 0x186c19582331572 0x388424e82c70c86 0x134c311887108b6 0x1eb4008801f092a))) (q (q (w 0x1741e0849e80cf 0x1762d181290022 0x168c02e80670f71 0x1945bc405d8252) (w 0x1040ee849100ba 0x2764402405d8022 0xa40318b790b46 0x774248805d05ee)) (q (w 0x1760088041003a 0x1743e580291861 0x104248801d03ba 0xc41aa401d8022) (w 0xc63118e210053 0x176008849509a6 0x1a3a032c5a30169 0x13432583c31586)))) (q (q (q (w 0x30c40088041092a 0x10402e80651d4a 0x252032c4910022 0x10426986230052) (w 0x2de424a878f0022 0x194033c7cb0053 0x104026864b0922 0xc2032c011092a)) (q (w 0xc600883ff092a 0x1272039c0110082 0x186c31d80610136 0xef431a88ad06aa) (w 0x1cf41b082cd04da 0x3a9437d87cd0fa2 0x1cc5e480490b46 0x124424a8005003e))) (q (q (w 0x3ec149801d00ca 0x1f9a00ec01107fe 0x743e585a30062 0x7624880110082) (w 0xf0c6188ac31bf5 0x17402485a31d4a 0x7432580650922 0x19c0088041092a)) (q (w 0x104248801d0c96 0x7624b84950022 0x159c29c815f0051 0x74020818b009a) (w 0xc4025401f8022 0x7c00880410316 0x18c0254029803a 0x10400f802905ee)))))))) (q (q (q (q (q (q (w 0x124400e818b0022 0x37ec0b88a6e803b 0x1f2c3d583c31862 0xd5409080490b46) (w 0x7403f8011092e 0x1b0200ec491092a 0x1acc02085a300ba 0x46248801d0022)) (q (w 0x5c1a180690a25 0xb6413e82be803b 0x36d200fc011039a 0xa600882ed07fe) (w 0xd9c57480d300d1 0xc60088d590cee 0x1254014846d0c95 0x7dc32540298082))) (q (q (w 0x7c018805311de 0x7e24a85c5039a 0x772018c0bb1cd5 0x39ac60e8517151e) (w 0xc4008803b0b8a 0xc424b8e268063 0x12bc09340319cce 0xfc417d40498062)) (q (w 0x4fc084810111f6 0x32fc5958043026e 0x192c0e781f50496 0xc424a85c505f2) (w 0xab4008803b003e 0x7e008803b0092 0x7d41708b550345 0x130424a82c90c96)))) (q (q (q (w 0x12412e85c508ee 0xc4008803b003e 0x494088401f892e 0xe6020803909a6) (w 0x4401d802900b5 0x386200fc01f0062 0x4640cd402987ee 0x1e40768bf10dd6)) (q (w 0x24a2021c011092a 0x4cc1df82310046 0x37e408c813d0276 0x7d402182f9041e) (w 0x11dc00884950c96 0x892011c5c50052 0x11dc0708347010a 0xa401185c50093))) (q (q (w 0x4401d8031003e 0x37ec2d18c188097 0x83c11982490032 0x11dc02180390006) (w 0xf432581f5092e 0x12542e2804b0082 0x7c01880110076 0x5e00b855e8007)) (q (w 0x3a00ccd910021 0x44c23b8019002e 0x1714001802902c6 0xe01880110076) (w 0x7d4021803916f1 0xc3e580230c9e 0xc400f802908ee 0xe2e280110076))))) (q (q (q (q (w 0xec01880290091 0xc72007c5c50022 0xec00780030226 0x17e2001c0310022) (w 0x171465a86d305e6 0x3e24a81210022 0x5b46938b3f0c95 0x12540188003001e)) (q (w 0x1922001c0110076 0xa007c36300de 0x4665c80038922 0x283200bc0031481) (w 0x5c71c40198006 0x7c2d58ef8803f 0x9ec00b8e611c1e 0x7e13586a8802f))) (q (q (w 0x171a008c0110191 0x20944fe40238006 0xc26d83270c2a 0xc623181aa8053) (w 0xe62e083230b7d 0x185201dc00313e5 0x90a01ec85b0976 0xe1420440418c06)) (q (w 0x2022021c51710ea 0x1074000404984fa 0x1f14689400180de 0x108451f404b8176) (w 0x1a9c0278764809b 0x5a029c7510d06 0x3a00bc0031352 0xc66c400f8326)))) (q (q (q (w 0x176226826a80b7 0x1d8c35383b105a2 0xb442c840619b1a 0x34009801c80c7) (w 0x145c09885f4803b 0x19e00189d280cb 0x1f443eb8d4b0fa5 0x2ac2298ec080d3)) (q (w 0x18d4306805680df 0x399c31e8e2680e7 0x18c52840758076 0x18c3b140778be6) (w 0xc20b40638d4e 0x21600181488107 0x512043c0030295 0xc0a3408d8006))) (q (q (w 0x25600188c88127 0x26fa04dc0030dcd 0xc5ee40a58006 0x2a60018b52814f) (w 0x21fa055c00318e1 0xc51740af8006 0x2d6001847a8163 0x11205bc0031d59)) (q (w 0xc6d840458006 0x2f60018e6c8173 0x104205fc00301c5 0xc76140c18006) (w 0x35600180e681a7 0x3ba06dc00302f5 0xc76240df8006 0x2ce00180b281c3)))))) (q (q (q (q (q (w 0x9a071c00315f1 0xc38a40278006 0x39e0018d9881cb 0x62204bc003012d) (w 0x47c0e340038006 0xd0c1db40e982ea 0x3ae29b83470026 0x3be037882f06f9)) (q (w 0x1c52883e30be5 0x3246778d8d0376 0x3ac26b854701de 0x3ae074817500fe) (w 0x111c078c40d038d 0x383a07ac1751446 0x1af407a40f79e22 0x1da07ac07500fe))) (q (q (w 0x9ac26d88ad0cd2 0x29442f98361084e 0x33bc6c680071c1e 0x1d407480eb01ea) (w 0x96402240779cd6 0x122c379839d0c96 0x2ac301843909ee 0x330405a80a51e3e)) (q (w 0x10d4301812a808b 0x5d40988408814b 0x1dc03a852d0a2e 0x32203ac3551cd6) (w 0x22c064407780f6 0x22e5b880c880f7 0x302053c0a70191 0x8641b740c18432)))) (q (q (q (w 0x16e02d80c881d7 0x1b0a07ac21904cd 0x86406a40fd8432 0x40631080c881ab) (w 0x322070c0e10191 0x204064410388a6 0x3fe07f80c88103 0x322037c06f0191)) (q (w 0x4c0c640c981de 0x2402f4013801a 0x761a3801c80bf 0x3be71c83e314a1) (w 0x31a2083c3e71031 0x1fc45b41098076 0x44400b80748223 0x6d41198e0a802f))) (q (q (w 0x44600b8bb480eb 0x18a03bc07718d1 0x40461a88f50cd6 0x27200ac759002a) (w 0x30d470581650166 0x18fc195849d0466 0x283c33986710c36 0x1a0c00a80050eaa)) (q (w 0x1d343ac85370796 0x136c00b82af0576 0x5603d875d0ec6 0x53408280a700dd) (w 0x561578017002a 0xabc15d803d0e99 0x6ec3b184db002e 0x20ec1af8cd6807b))))) (q (q (q (w 0x5843aa892300c7 0x540dd803d0012 0x1d8c3a682bb09b6 0xabc3ac875d0ebe) (w 0x5629b83a1002e 0x21204ec0171605 0x18340b282b30186 0xc0473786730daa)) (q (w 0x28ac1e58a0f062a 0x10842d582cf09b6 0x124c0028cef0fa6 0xabc04e80150b56) (w 0x17aa03dce6700f6 0x1ec0a6806f014e 0x12ea037c2af002e 0xabc48b8cef09b6))) (w 0x38e4167885b0c2a 0x1bc04e80150b56 0xf7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,20106865596146974883079740194027552774),(1,532373156491054271951672852518),(2,14362787926),(3,131954348589168),(4,1761313),(5,98967590600839),(7,513464784553852934),(8,46),(9,1597611),(10,614090803521236688135308918839),(11,1581242),(12,231),(14,1949891),(15,846809020918896792027456340023),(16,299615645461810701747874029590),(17,238),(18,139104395567159),(19,130855776477319),(20,4564086891013086884118777821593632),(21,1013428126544494616),(22,16107331696),(23,1008889883777048600),(24,9335169526510873231529),(25,131951798304880),(27,12214255649),(28,7627097211314617322301903973392445),(29,241),(30,614074478705588759916095856672),(31,1080969473484251200),(32,139104395911374),(33,9335169526511745941703),(34,41875732781496899655978539751644070033),(36,100617461899414),(37,1139547061341225080),(38,4888650045269840319408095535497248),(39,1139534413803233425),(40,309521583406453126157295681561),(41,8301872570873602572304),(42,16107888752),(43,93696215596118192817561625),(44,136904298913998),(45,1974318),(46,299612924825390815511258259481),(47,704545),(48,614082943879771398753428652087),(49,4827726035766692885149419458461734),(50,9335169526511209029792),(51,113810192154769),(52,108208011521560232057323558),(54,1139547610023477408),(55,5030631862445970949204454890987566),(57,103669853607938883508887577),(58,1071934779928461351),(59,1080987069696827438),(60,124259176767671),(61,5030631862445970949204454890987552),(63,1581239),(64,8265006116424280031265),(65,118211594469526),(66,10738647182),(67,10335993998),(68,139104194404539),(69,71938244261374655384829998),(70,10738679958),(72,139104932782286),(73,10738679950),(74,102815075868819),(75,9335169499568207233057),(76,1134975279509544985),(77,56523997402482957915635766),(78,1523776),(79,343044507239949359196583111085979737899055),(82,1121520016703471809),(83,87971198984238),(84,10268844167),(85,1135030814645682332),(86,130568453148416927244681254),(87,123708548317337),(88,15101239456),(90,1121520015293808797),(91,9150598488137263218840),(92,10537279627),(93,16980517045),(94,100616052547719),(95,9150666050926625734753),(96,1035928530347778095),(100,69520872417657290287710254),(105,102814606057617),(106,8486470661088258187311),(107,1008911882130685985),(109,123708078530713),(110,138554572406863),(111,1532087),(112,84122707042350),(113,100616052613262),(114,8892402623947396743328),(115,106665178562717),(116,15101255873),(117,1139543212044009519),(118,12550856883),(119,594267439515949802801506738214),(120,1139534414206222496),(122,7084346955458032042031),(123,113262181089393),(125,1999043),(126,8486326530504804917295),(127,878282200948195374),(129,126456052146222),(131,1135020368278454385),(132,15034073232),(133,1532051),(134,1008924524769583200),(135,8265006121372351594529),(136,1080987069697179712),(142,123709488218272),(143,1810647),(144,139102583791803),(152,1139543211977023648),(154,118208238592135),(156,9150458859502760444038),(203,873792345753075846),(205,124804368777350),(208,873791246241448070),(209,873793445264703622),(210,873797843311214726),(215,9334921798840191492241),(223,1139534415212855456),(227,15101296800),(246,1949911),(262,113812406714513),(265,1008911879848075288),(277,1013428125940465809),(297,116561924391106),(301,11474419802734741610528),(309,12618117929805699014681),(311,299615645646426766220475121711),(315,11289920815357093109778),(317,1892577),(319,139104597319885),(332,6957173539756478022558477596229657),(337,299616552525263421529146122272),(348,5030631862445970836595770831593519),(363,279794095989347741577211330592),(371,1121496924475826326),(426,2039994),(434,16980582626),(436,139104932872402),(440,9335169526510336524440),(441,8265105228602035347534),(445,118207768830094),(461,15101264017),(465,7600716159789227188321),(472,9150548933144977547322),(473,16107962512),(483,102266795728953),(493,16980516981),(498,15168323762),(500,123709487841433),(501,2292130182306663800595177550299156),(507,12550840499),(513,2454451367623817491130020786528303),(532,299615645461887267888804659225),(543,1121520016837673154),(546,8818381424735257018514),(550,1544801199621603384),(555,1117025214175879373),(564,138553498763357),(568,16980385949),(575,113812004143243),(592,36572404367797585294180384),(598,123705394077835),(605,127243907094936548807204902),(611,31435871654537908059422734),(613,873801144060690566),(617,16980582645),(618,16980549845),(628,16443400371),(636,1117020816129196200),(665,124258908332215),(669,139104932954332),(682,115),(686,1139513522142937256),(689,139104060448981),(707,41210936217151951820151936521968410656),(713,31435871654542306642878486),(714,123708078776477),(716,1139540460647653546),(720,1135033562148757543),(740,8855473096552094556231),(747,299615645646426766220542205984),(750,3285257),(753,3449113),(755,626472622171621152805172609218),(759,15101296856),(761,1523832),(768,121510397894811),(769,14832820430),(774,3547447),(781,3547457),(785,16980582620),(790,136903292051637),(796,1080944184179867760),(798,207),(800,1139534414675984537),(810,1080977172749623354),(814,139104932790456),(815,12953542813),(817,139104932790441),(818,16711950489),(826,124259176693906),(829,1116998822540869784),(837,8265069192107898028065),(854,96723400707105666021908512),(862,13087752374),(876,299615645498780756036223762457),(896,1008886590141939808),(897,16913317990),(903,12550856858),(909,12550856877),(914,16980345013),(1032,1117024664017289336),(1033,3383655),(1034,2941249),(1038,9150621011627119288416),(1042,3449209),(1048,3383599),(1053,36573843430029008950460454),(1065,11142297321521979711530),(1069,11806425149669892284448),(1071,702611024255623227),(1077,11843165506083527901201),(1078,11437526296992653131814),(1082,16980517096),(1094,1134987379708313724),(1095,837755852756664378),(1102,702645114417979425),(1104,3383607),(1107,19647073926779507122053142),(1115,12483739702),(1126,15973753047),(1127,12550815883),(1141,123708011618457),(1150,3481969),(1153,108202698242195238399959087),(1163,1035927975893524519),(1186,96718529974000387191210001),(1190,1116998272919207993),(1194,8486322008206566809616),(1210,1080969473349509184),(1211,8855450570860664578112),(1226,98967590600829),(1233,139104060383445),(1238,123707608735891),(1243,124806851911818),(1287,113643491624268673533354039),(1301,36573843362462369485094944),(1305,1532043),(1311,596759038729228549665967243296),(1316,131953878524016),(1318,118211392831623),(1320,12483493912),(1356,16980345005),(1409,12886425664),(1411,927841586380546102),(1422,1080977172481187894),(1438,106114214731921),(1440,106114483224721),(1443,16912924726),(1469,118210050654355),(1486,963870386017198219),(1488,8486511180284925698087),(1497,1080977173152276544),(1498,1080987069697228864),(1499,16913268832),(1500,138553498411087),(1501,16913121358),(1504,16913399920),(1505,138554573062223),(1508,16913006656),(1522,1135006073687965787),(1529,7158178958401818673286),(1536,864793943195304000),(1539,8486466157489234174016),(1555,139104396001450),(1556,1008891537675518010),(1571,968374535937212561),(1588,131956429406352),(1610,98967590600794),(1616,9150548930945954291766),(1621,1117015867252736089),(1632,136904298733721),(1642,1008925627905581208),(1643,130855776862350),(1655,15436562534),(1665,9298276032309361516649),(1670,76171182144840392332361862),(1675,36573843403009611417452576),(1680,16980517040),(1686,124806650757288),(1701,13208413754460270772262),(1712,927840490828922958),(1713,8486430115490425069607),(1715,9150620988537844391975),(1721,26296534901072137126412313),(1731,279794095952431733781381193750),(1733,15101141145),(1734,14362820694),(1766,1957934),(1770,12550750365),(1786,16913465464),(1789,16912613392),(1798,108202661326189092844003375),(1799,13825949774),(1814,16912678936),(1820,16107651184),(1835,1035941171577012321),(1843,15033909344),(1844,1080977173152661568),(1845,2064570),(1847,12483428368),(1862,1597626),(1867,47153715432770366409023521),(1884,299615645461891771488432029721),(1893,34154552733070276633559054),(1897,702645114417717281),(1899,113810192146567),(1905,123705326944391),(1909,6862891440529069260833),(1912,702645110793838625),(1928,102264245985359),(1931,648567828726947869),(1932,11806425149670160793647),(1937,138548129701967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x35c26d807d00c5 0xabc00b891719de 0x16ac71c82cf0a6e 0x1ec733805f0842) (w 0x17cc04e801500de 0x21b403a832a802b 0x19cc180861b0c1a 0x142108a0f1456)) (q (w 0x1dc16782af03da 0x44432a8e5709b6 0x172031c0151b9a 0x1763de86b51956) (w 0x18e71c80631ccd 0x35a037c0810115 0x29c03780d101c2 0x53400b815f005e))) (q (q (w 0x234070810e805f 0x174053870101a2 0x1f843d6881d06c2 0x444167802f0fbe) (w 0x18c0a6800900be 0xabc0818015002e 0x544088dcd003a 0x214c18182d6805f)) (q (w 0x20c411e81bb007a 0x395c01ec85b0c26 0xb3c71c802f002a 0x1f8202ec0150222) (w 0xb3c02e87df007a 0xf601780150222 0x3c6402ec30110d9 0xd8430d860d0ea6)))) (q (q (q (w 0x6ec507883b0ce6 0x38e421082cf09b6 0xf402f811119de 0x2031c015005e) (w 0x20ec06680cf00d6 0x8f41b08593098e 0x1f845d087ad103a 0x18c37f87db0fbe)) (q (w 0xf402f8111059e 0x20440178015055e 0x5602d8001802a 0x1eb2017c0410001) (w 0x1402687df1c1a 0x184c409863d005e 0x14b415786ad059e 0x5407584ab0a2e))) (q (q (w 0xbe2f9809d0002 0x14b403e804319ad 0x4017801701ae 0x2ec1318d60807b) (w 0xf6c2c740418d16 0x10470688130cd2 0x3484167805f004a 0x17c00b842119de)) (q (w 0xc92020c0eb0956 0x8cc30d860d00ba 0x1eb47068d210ca6 0x1043ac87df1742) (w 0x12ac15782cf007a 0x17c000801501d6 0x94025809d005e 0x7a000ce6b0002))))) (q (q (q (q (w 0x115c2454015980e 0x113200fc1c70162 0xec2017c26b084e 0x18544128591119a) (w 0x1a0c26d82450656 0x28aa01ec75d0ebe 0x38e452884db084e 0x1467785ab10be)) (q (w 0x3240b9803d119a 0x373400e82af0c82 0x274167800108e2 0x3cc1e28052807b) (w 0x2334002836100c2 0x1d743af875309b6 0x3c42020c5ad055e 0xc5451584190736))) (q (q (w 0x383c71c86d509b6 0x1042d582cf08e2 0x46e6809d007a 0x3c6a5403d99de) (w 0x6c02380a30ebe 0x128410f82b50606 0x228441881bb10a6 0xb3c19586131026)) (q (w 0x216c30d80ac8037 0x38e2020ca4909b6 0x6ec020801b047a 0xf4677809d059e) (w 0x109c46680048037 0x179c51f8d8b14a2 0x7458183c70ac6 0x5c00d852d0a2e)))) (q (q (q (w 0xba00dc001055e 0x6c735402f86c2 0x4c427c88748037 0x11c4064403d8062) (w 0x29440278f108083 0x33bc16784db005e 0x17c04e8e391c1e 0x5340208dcd003a)) (q (w 0xf415780010036 0x6c0a68dcd003a 0x1904077401d8002 0x10641cd403d8376) (w 0xd841e2883b1cde 0x6ec01e8e0f09b6 0x33bc71c809d059e 0x400d801d00be))) (q (q (w 0x403282af0d7a 0x17cc735801b029a 0x5fc05a400186aa 0x600c80008037) (w 0x7637181550d39 0x2e7201ecf170da9 0x4c288404182d6 0x2eca009c3470686)) (q (w 0x5cc0df4017802e 0x12e30185ee8087 0x1b72026c4711da5 0x22da027c6bb02a2) (w 0x223c77540538002 0x5e31e801680b7 0x17631e80011639 0x1862c380a918d1)))))) (q (q (q (q (q (w 0x182031c3c10b0d 0x4405f80170782 0x641aa805d0c7a 0x294200bce671c72) (w 0x363467785f30852 0x311c03880e31c72 0x5cc05e80c10272 0x5c0088053013a)) (q (w 0x38e431e80f6802f 0x647468355002e 0x2f405f8e66802f 0x400b8037029a) (w 0x16ac77840538766 0x12b405c80e300b6 0x2f4060813900e2 0x400b8037029a))) (q (q (w 0x16e0298011013a 0x13406c84710889 0x534060809d0046 0x60008017006e) (w 0x16c000863d020d 0x38e400c80530022 0x13c3bc400186aa 0xec7468000802f)) (q (w 0x2027c2ff0003 0xfdc00040538112 0x176265800080b7 0x2030c11b0001) (w 0x46400040658226 0x1be183800080d7 0x203ac30b0001 0x13c13b4077861a)))) (q (q (q (w 0x1f6076800080f7 0x2040c0950001 0x14cc00040898136 0x2364d680008117) (w 0x204ac04f1851 0x2dec000409b9802 0x28e3168000813b 0x2053c71b0001)) (q (w 0x34c00040ad97e6 0x2ce2ca80008163 0x205ac65f0001 0x166400040b9919e) (w 0x2f66ea80008177 0x205fc70f0001 0x37c00040c19466 0x13e02782988187))) (q (q (w 0x2064c55d0001 0x484000407980f2 0x33e0738000819b 0x2068c1af0001) (w 0x42c00040d388fe 0x13e027826a8003 0x1df2055c0ab016d 0x2ec6964015802a)) (q (w 0x34205bcc270a2e 0x2d0464a40bb8306 0x1acc34788eb167a 0x21c020809281a3) (w 0x5c4033404180e2 0x21e0b68ed680cf 0x1940308e970129 0x180403b406580d6))))) (q (q (q (q (w 0x16f402d80a30a06 0x1974331862305ee 0x10fa02dc36509a6 0x1cc00a407784fe) (w 0x2ed200ac6a90eee 0x1b45e440738076 0x1cc01d8e6902e6 0xfc04d809280db)) (q (w 0x5cc04e81350127 0x6400a409592ea 0x1dac0088095000a 0x1b43be80730e66) (w 0x8ac4ba40158076 0x9ec3b5801101aa 0x25dc042406d8076 0x1b403c89b701fa))) (q (q (w 0x4401d80b904f6 0x54039807d0ed6 0x2445dc8054802b 0x1212036c0911776) (w 0x33544d1853b017a 0xd9402d84fd0a0e 0x57c10940738046 0x1eb41b9809e80f3)) (q (w 0x4403680731786 0x1f9440e84ba80e7 0x4439f8ba10fbe 0x216c30a801900c6) (w 0x4400a800900aa 0x200a042c073129a 0x1aec027c5c9009e 0x15542c383c10e8a)))) (q (q (q (w 0x200a048c0110572 0x24403186bb00a2 0x32ac00c82b900f2 0x540398085000a) (w 0x164028c03b0022 0x134c03b805a80c7 0x38b411e8d7280b7 0x16c039cbc10b42)) (q (w 0x6400a8063000a 0x18e00880510076 0x168c6fd801b0da9 0x38b404c815102b6) (w 0x54031800900b6 0x16c5a3401b80a2 0x6e028801b00b2 0x4402cc3c512a9))) (q (q (w 0x7c4139806e80b7 0x8f402d821b05ae 0x4442d86131062 0x1edc01c802880b7) (w 0x2094021805b0f62 0x216c30b88fd0c2a 0x340a014c01100aa 0x3c03484c50b46)) (q (w 0x3b2c06280c7008e 0x168438188a70436 0x184c41888130052 0x9ec02a823d10b6) (w 0xec2aa86030022 0x253402880150056 0x177401a400f8036 0x28403d80f90bfe))))))) (q (q (q (q (q (q (w 0xe6c20c83eb052e 0x18542f18555011e 0x137c02c801110b6 0x6e46b381b70db2) (w 0x8f46c388a71ac6 0x442aa80cb009e 0x205448140298b5a 0x1aec35c84db10b6)) (q (w 0x1cc01486af0d7e 0xe6c07a40298022 0xdc401280b70a9e 0x14b400885170062) (w 0x37ec0b980e4804b 0x168445382330476 0x9471680cb0022 0x3c00280290a5a))) (q (q (w 0x2534028801504f6 0xd84010400f8036 0x54406586db0da2 0x100c35c402180be) (w 0x25c20c80210d5e 0x134067839b002e 0x4402f814d002a 0x1f5c26d802e802f)) (q (w 0x2f0438185a30f56 0x38b4010c05f0132 0x5e4a68051002e 0x2642d180b31de1) (w 0x947168051002a 0x3c004827b002e 0x3282007c01b00a2 0x4475c84190096)))) (q (q (q (w 0x5e3a486a5006e 0x1d0c00b803b0e89 0x5400d800f0032 0x3e31e80c300a2) (w 0xec011853700d9 0x2eec5dc8006802b 0x14dc01d8015019a 0x20a00ac00f0046)) (q (w 0x6841b6812f09d2 0x324129807500de 0x147427f84d50cf6 0x3042df87251532) (w 0x14c08f80010b82 0x10ac68b4017801e 0x11a45db84db05a2 0x5c3818df51c5a))) (q (q (w 0x3c05a803b000e 0x15a00bc0150032 0x38b42348bb704b6 0x33400287031bea) (w 0x1fc0088019002e 0x1600a800f016a 0x1a00bc63d0149 0x3340228bbb1e46)) (q (w 0x5d431e803b002e 0x3a003c00f0032 0x334055401781d2 0x5d405a8007002e) (w 0x160028007801e 0xec3a2863d160d 0x1cfc007807f000a 0x5e002800f00fe))))) (q (q (q (q (w 0x47200dc0cd168d 0x8e007801702ea 0x8c1d08a4d0111 0x5d4002807f013a) (w 0x1fc00d800f002e 0x82002c005001e 0xdc7168df505a2 0x14dc0138064802f)) (q (w 0x227400b820d00ce 0x33402f80110572 0x1fc00280b50012 0xec00a8019001e) (w 0x10431c4005800e 0x1e01680a90066 0x4341bd80710745 0x2c4054816b00aa))) (q (q (w 0x1041d1400f800a 0x5600280b10152 0x18402e819b0ce9 0x10400a8700802f) (w 0x2c40078007002e 0x18f463480050152 0x1402a8006801f 0x14dc0698d0c800f)) (q (w 0x3e01d800e802b 0x2eec2d0886b1289 0x6e6fd823b1bea 0x234049803f1dc5) (w 0x2bc078402182de 0x8e002800f02de 0x9600786650009 0x175c05c85af1119)))) (q (q (q (w 0x128416782a304e6 0x1c0c2d08df509b6 0x2a4003823d168e 0x8c00c808d0022) (w 0x1e002800f0042 0x84003801b168d 0x640128011000a 0x1e01d800f0046)) (q (w 0x34c02e819700dd 0x5bc04680071dae 0x2b2003c005001e 0x2340548017095a) (w 0xf2004c009000a 0x245e4801d0b46 0x1406d80070046 0x29c0054007801e))) (q (q (w 0x18403582e30272 0x2fc16082e70092 0x14003807d01b2 0x1c05d8108800f) (w 0x2f0c004c63d000a 0x2e01d80091776 0x6840d289951119 0x21c04080d30346)) (q (w 0x14004800b02da 0x2f940684009800e 0x23c05d8b3d1682 0x24475818701e6) (w 0x372005c005000e 0x61c00583e9019a 0x2e00380050012 0x2c5dd80870029)))))) (q (q (w 0x61c1f480cd011a 0x7c00380050012 0x9ec1f48cc1019a 0x2d40028009030e) (w 0x1e1a38005800e 0x12004c00d0009 0x3343b4400b868a 0x1e8c26d826f0006)) (q (w 0xda40dd856f04e6 0x1cdc28a80fb07ca 0x168c04580130f4e 0x1e2c00c87970c72) (w 0x3040058007000a 0x2407f80090002 0xec0608001000a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h59 h61 h79 h94 h95 h109 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4162,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u117 Z1064 117),(R (R Z2196 u47 47) u59 59),Z3560⟩,⟨(R u79 Z340 79),Z1268,Z2375,Z3901⟩,⟨Z612,(R u61 Z1454 61),(R u117 Z2732 117),Z4000⟩,⟨Z819,(R u40 (R u34 Z1812 34) 40),Z3010,Z4079⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),Z2229,Z3639⟩,⟨(R u1 Z414 1),(R u82 Z1316 82),Z2474,Z3921⟩,⟨Z701,Z1606,(R u117 Z2789 117),(R Z4024 u109 109)⟩,⟨(R u82 Z901 82),Z1958,(R u63 (R u61 Z3125 61) 63),Z4099⟩⟩,⟨⟨Z186,Z1199,Z2262,Z3763⟩,⟨(R Z510 u66 66),(R (R Z1390 u95 95) u123 123),Z2594,Z3939⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 (R u65 Z1689 65) 98),Z2859,Z4043⟩,⟨Z949,(R u40 Z2019 40),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4118⟩⟩,⟨⟨(R Z298 u66 66),Z1226,Z2332,Z3832⟩,⟨Z548,Z1427,Z2665,Z3959⟩,⟨Z797,Z1763,Z2947,Z4062⟩,⟨(R u82 Z998 82),(R u34 Z2135 34),Z3432,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2203,Z3577⟩,⟨Z345,Z1277,(R Z2379 u109 109),Z3905⟩,⟨Z616,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u117 Z2745 117),Z4010⟩,⟨Z823,(R u98 Z1840 98),Z3071,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1176 u95 95),Z2235,Z3684⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R (R Z2486 u104 104) u128 128),Z3925⟩,⟨(R Z718 u94 94),(R (R Z1630 u31 31) u64 64),Z2799,Z4030⟩,⟨(R u82 Z907 82),Z1999,(R u63 (R u61 Z3137 61) 63),Z4103⟩⟩,⟨⟨(R u65 Z221 65),Z1211,Z2268,Z3774⟩,⟨Z521,Z1395,(R (R Z2620 u55 55) u59 59),Z3945⟩,⟨(R (R u79 Z775 79) u95 95),(R u34 (R Z1729 u2 2) 34),Z2898,Z4048⟩,⟨Z953,(R u40 Z2029 40),Z3317,Z4123⟩⟩,⟨⟨Z310,Z1230,Z2339,Z3858⟩,⟨(R u79 Z555 79),Z1432,Z2680,Z3986⟩,⟨(R u79 Z807 79),Z1779,(R (R Z2960 u123 123) u125 125),Z4066⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3493,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1109 82),Z2218,Z3613⟩,⟨(R u40 Z362 40),Z1286,(R u127 (R u79 Z2418 79) 127),Z3909⟩,⟨(R u79 Z646 79),Z1501,(R (R u117 Z2751 117) u125 125),Z4016⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1900 u109 109),(R (R Z3096 u59 59) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z130 65),(R Z1181 u95 95),Z2253,Z3721⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2538,Z3929⟩,⟨(R u79 Z752 79),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 Z2840 127),Z4034⟩,⟨(R u82 Z914 82),(R Z2007 u104 104),(R u61 Z3183 61),Z4108⟩⟩,⟨⟨(R u65 Z233 65),Z1215,Z2273,Z3791⟩,⟨(R u79 Z539 79),Z1404,(R Z2642 u123 123),Z3949⟩,⟨Z789,(R u98 Z1735 98),(R (R Z2910 u104 104) u128 128),Z4052⟩,⟨Z963,Z2076,Z3327,(R Z4127 u109 109)⟩⟩,⟨⟨(R u79 Z328 79),Z1234,Z2344,Z3863⟩,⟨Z562,Z1438,Z2691,Z3991⟩,⟨(R u79 Z811 79),Z1790,Z2990,Z4070⟩,⟨Z1023,(R u98 Z2158 98),Z3517,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1129,Z2223,Z3618⟩,⟨(R Z402 u104 104),(R u18 Z1297 18),Z2435,Z3915⟩,⟨(R u79 Z656 79),Z1514,(R u117 Z2782 117),Z4020⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z4095⟩⟩,⟨⟨Z175,Z1189,Z2257,Z3756⟩,⟨Z491,Z1370,(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨(R u79 Z761 79),(R u34 (R u1 Z1663 1) 34),(R u127 (R u117 Z2847 117) 127),Z4038⟩,⟨Z934,(R u40 Z2013 40),Z3220,Z4113⟩⟩,⟨⟨Z275,Z1222,(R Z2298 u47 47),Z3826⟩,⟨(R u79 Z544 79),Z1423,Z2647,Z3954⟩,⟨Z793,(R u98 Z1740 98),(R u61 Z2919 61),Z4056⟩,⟨Z967,Z2106,Z3337,(R Z4132 u109 109)⟩⟩,⟨⟨Z333,Z1262,Z2369,Z3895⟩,⟨Z590,Z1442,Z2697,Z3996⟩,⟨Z815,Z1794,Z2997,Z4075⟩,⟨(R u117 Z1053 117),Z2170,Z3540,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4163,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1065 117),Z2197,Z3561⟩,⟨(R u79 Z341 79),Z1271,(R Z2376 u109 109),Z3902⟩,⟨Z613,(R u61 Z1465 61),(R u117 Z2733 117),Z4004⟩,⟨Z820,(R u98 Z1827 98),Z3013,Z4080⟩⟩,⟨⟨(R u65 Z117 65),Z1156,Z2230,Z3641⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),(R (R Z2482 u104 104) u128 128),Z3922⟩,⟨Z702,Z1617,Z2793,Z4025⟩,⟨(R u82 Z902 82),(R u40 Z1965 40),(R u63 (R u61 Z3127 61) 63),Z4100⟩⟩,⟨⟨(R Z190 u66 66),Z1200,Z2265,Z3764⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3942⟩,⟨(R u79 Z772 79),(R u98 (R u65 Z1692 65) 98),(R (R Z2881 u55 55) u64 64),Z4044⟩,⟨Z950,(R u40 Z2020 40),(R (R Z3229 u94 94) u128 128),Z4120⟩⟩,⟨⟨Z300,Z1227,Z2333,Z3848⟩,⟨(R u79 Z550 79),Z1428,Z2673,Z3960⟩,⟨(R u79 Z804 79),Z1768,Z2948,Z4063⟩,⟨(R u82 Z999 82),(R u34 Z2137 34),Z3434,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z2205,Z3578⟩,⟨(R u79 Z346 79),Z1280,(R Z2380 u109 109),Z3906⟩,⟨Z617,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R u117 Z2747 117) u125 125),Z4012⟩,⟨Z829,(R u98 Z1841 98),(R (R Z3092 u59 59) u64 64),(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1177 u95 95),Z2242,Z3686⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2488,Z3926⟩,⟨(R Z720 u94 94),(R (R Z1631 u31 31) u64 64),Z2805,Z4031⟩,⟨(R u82 Z909 82),Z2003,(R u63 (R u61 Z3140 61) 63),(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),Z1212,Z2269,Z3784⟩,⟨Z522,Z1399,Z2630,Z3946⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1730 98),(R (R Z2906 u104 104) u128 128),Z4049⟩,⟨Z960,(R u40 Z2031 40),Z3321,(R Z4124 u109 109)⟩⟩,⟨⟨Z316,Z1231,Z2341,Z3860⟩,⟨(R u79 Z556 79),Z1433,Z2681,Z3987⟩,⟨(R u79 Z808 79),Z1780,(R (R Z2961 u123 123) u125 125),Z4067⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3495,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1115 82),(R Z2219 u123 123),Z3614⟩,⟨Z382,Z1288,(R u127 Z2425 127),Z3911⟩,⟨(R u79 Z647 79),Z1502,(R (R u117 Z2752 117) u125 125),Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3112,Z4090⟩⟩,⟨⟨Z139,Z1182,Z2254,Z3722⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),(R Z3930 u109 109)⟩,⟨(R u79 Z754 79),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 Z2841 127),Z4035⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2008 u104 104),(R u61 Z3184 61),Z4110⟩⟩,⟨⟨(R u65 Z237 65),Z1216,Z2275,Z3792⟩,⟨Z541,Z1406,Z2643,Z3950⟩,⟨Z790,(R u98 Z1736 98),(R (R Z2911 u104 104) u128 128),Z4053⟩,⟨Z964,Z2077,Z3328,(R Z4129 u109 109)⟩⟩,⟨⟨Z330,Z1235,Z2345,Z3864⟩,⟨Z565,Z1439,Z2692,Z3992⟩,⟨(R u79 Z812 79),Z1791,Z2992,Z4071⟩,⟨(R Z1048 u53 53),(R u98 Z2160 98),Z3524,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1151 u31 31) u55 55),Z2224,Z3619⟩,⟨(R Z403 u104 104),(R u18 Z1305 18),(R u40 Z2453 40),Z3916⟩,⟨(R u79 Z658 79),Z1515,(R u117 Z2783 117),Z4021⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4096⟩⟩,⟨⟨Z176,Z1190,Z2258,Z3758⟩,⟨Z497,Z1381,(R u98 (R u82 Z2583 82) 98),Z3936⟩,⟨(R u79 Z763 79),(R u34 (R u1 Z1666 1) 34),(R u127 Z2849 127),Z4039⟩,⟨Z935,(R u40 Z2014 40),(R (R Z3224 u125 125) u128 128),(R Z4114 u109 109)⟩⟩,⟨⟨Z287,Z1223,Z2329,Z3828⟩,⟨(R u79 Z545 79),Z1424,Z2652,Z3955⟩,⟨Z794,(R u98 Z1742 98),(R u61 Z2930 61),Z4058⟩,⟨Z970,(R Z2112 u109 109),Z3339,Z4133⟩⟩,⟨⟨(R u79 Z334 79),Z1264,Z2370,Z3896⟩,⟨Z597,Z1444,Z2699,(R Z3997 u109 109)⟩,⟨Z816,Z1795,Z2998,Z4076⟩,⟨Z1057,(R (R Z2191 u47 47) u59 59),Z3542,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4164,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1069 117),Z2198,Z3572⟩,⟨(R u79 Z343 79),Z1273,(R Z2377 u109 109),Z3903⟩,⟨Z614,Z1490,(R u117 Z2736 117),Z4006⟩,⟨Z821,(R u98 Z1828 98),Z3015,Z4081⟩⟩,⟨⟨(R u65 Z118 65),Z1161,Z2231,Z3642⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R Z2484 u128 128),Z3923⟩,⟨Z704,(R (R Z1628 u31 31) u64 64),Z2794,Z4027⟩,⟨(R u82 Z903 82),Z1971,(R u63 (R u61 Z3128 61) 63),Z4101⟩⟩,⟨⟨(R Z191 u66 66),Z1202,Z2266,Z3765⟩,⟨Z515,(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3943⟩,⟨(R (R u79 Z773 79) u95 95),(R u98 (R u65 Z1694 65) 98),Z2889,Z4046⟩,⟨Z951,(R u40 Z2021 40),(R u127 Z3260 127),Z4121⟩⟩,⟨⟨Z303,Z1228,Z2336,Z3849⟩,⟨(R u79 Z551 79),Z1429,Z2678,Z3982⟩,⟨(R u79 Z805 79),Z1777,Z2958,Z4064⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3439,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1103 82),Z2211,Z3579⟩,⟨Z349,Z1282,(R u127 Z2414 127),Z3907⟩,⟨Z618,(R (R Z1498 u94 94) u125 125),(R (R u117 Z2748 117) u125 125),Z4013⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 Z1881 117),(R (R Z3093 u59 59) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z128 65),(R Z1179 u95 95),Z2250,Z3716⟩,⟨(R u65 Z446 65),(R Z1337 u94 94),(R Z2513 u53 53),Z3927⟩,⟨(R Z721 u94 94),Z1649,(R u127 (R u117 Z2834 117) 127),Z4032⟩,⟨(R u82 Z910 82),(R Z2005 u104 104),Z3177,Z4105⟩⟩,⟨⟨(R u65 Z231 65),Z1213,Z2270,Z3787⟩,⟨Z528,Z1400,Z2633,Z3947⟩,⟨Z777,(R u98 Z1731 98),(R Z2907 u128 128),Z4050⟩,⟨Z961,Z2064,Z3324,(R Z4125 u109 109)⟩⟩,⟨⟨Z319,Z1232,Z2342,Z3861⟩,⟨(R u79 Z557 79),Z1436,Z2682,Z3988⟩,⟨(R u79 Z809 79),Z1781,(R (R Z2964 u123 123) u125 125),Z4068⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3496,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1121 82),(R Z2221 u123 123),Z3616⟩,⟨Z400,(R u18 Z1293 18),(R u127 (R u79 Z2427 79) 127),Z3912⟩,⟨Z650,Z1503,Z2753,Z4018⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),Z3113,Z4091⟩⟩,⟨⟨(R Z164 u2 2),Z1184,Z2255,Z3724⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3931⟩,⟨(R u79 Z757 79),(R (R Z1657 u95 95) u128 128),(R u127 (R u117 Z2843 117) 127),Z4036⟩,⟨Z917,(R Z2009 u104 104),(R u61 Z3187 61),Z4111⟩⟩,⟨⟨(R u65 Z238 65),Z1217,(R u61 Z2282 61),Z3799⟩,⟨Z542,Z1413,(R Z2645 u123 123),(R Z3951 u109 109)⟩,⟨Z791,(R u98 Z1737 98),Z2912,Z4054⟩,⟨Z965,Z2093,Z3333,(R Z4130 u109 109)⟩⟩,⟨⟨(R u79 Z331 79),Z1247,Z2367,Z3866⟩,⟨Z572,Z1440,Z2693,Z3994⟩,⟨(R u79 Z813 79),Z1792,Z2994,Z4072⟩,⟨Z1051,(R u98 Z2161 98),Z3536,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1153 u31 31) u55 55),Z2226,Z3620⟩,⟨(R Z404 u104 104),(R u18 Z1306 18),(R (R Z2458 u47 47) u64 64),Z3917⟩,⟨(R Z669 u109 109),Z1516,(R u117 Z2787 117),Z4022⟩,⟨(R u18 Z894 18),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4097⟩⟩,⟨⟨Z184,Z1191,Z2259,Z3760⟩,⟨Z501,(R Z1388 u95 95),(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨(R u79 Z765 79),(R u34 (R u1 Z1668 1) 34),(R u127 Z2850 127),(R Z4040 u109 109)⟩,⟨Z938,(R u40 Z2016 40),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4115⟩⟩,⟨⟨(R Z295 u66 66),Z1224,Z2330,Z3829⟩,⟨Z546,Z1425,Z2655,Z3957⟩,⟨Z795,(R u98 (R Z1745 u66 66) 98),(R u61 Z2931 61),Z4059⟩,⟨(R u18 Z974 18),(R Z2115 u109 109),Z3355,Z4134⟩⟩,⟨⟨(R u79 Z335 79),Z1265,Z2371,Z3899⟩,⟨Z598,Z1446,(R u117 Z2727 117),(R Z3998 u109 109)⟩,⟨Z817,Z1796,Z3003,Z4077⟩,⟨(R u117 Z1058 117),(R (R Z2193 u47 47) u59 59),Z3543,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4165,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,Z2200,Z3575⟩,⟨(R u79 Z344 79),Z1274,(R Z2378 u109 109),Z3904⟩,⟨Z615,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u117 Z2739 117),Z4009⟩,⟨Z822,(R u98 Z1839 98),Z3017,Z4082⟩⟩,⟨⟨(R u65 Z125 65),Z1165,Z2233,Z3683⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),(R (R Z2485 u104 104) u128 128),Z3924⟩,⟨Z706,(R (R Z1629 u31 31) u64 64),Z2795,Z4028⟩,⟨(R u82 Z906 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3136 61) 63),Z4102⟩⟩,⟨⟨(R u1 Z206 1),Z1210,Z2267,Z3773⟩,⟨Z520,Z1394,(R (R Z2619 u55 55) u59 59),Z3944⟩,⟨(R (R u79 Z774 79) u95 95),(R u98 (R u65 Z1695 65) 98),Z2892,Z4047⟩,⟨Z952,(R u40 Z2025 40),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4122⟩⟩,⟨⟨Z306,Z1229,Z2338,Z3854⟩,⟨Z554,Z1430,Z2679,Z3984⟩,⟨(R u79 Z806 79),Z1778,(R (R Z2959 u123 123) u125 125),Z4065⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3488,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1108 82),(R Z2217 u123 123),Z3602⟩,⟨Z353,Z1285,(R u127 Z2416 127),(R Z3908 u109 109)⟩,⟨(R u79 Z645 79),(R (R Z1499 u95 95) u125 125),(R (R u117 Z2750 117) u125 125),Z4014⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 Z1894 117),(R (R Z3094 u59 59) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z129 65),(R Z1180 u95 95),Z2252,Z3719⟩,⟨(R u65 Z447 65),Z1341,(R u117 Z2525 117),Z3928⟩,⟨(R u79 Z751 79),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 Z2837 127),Z4033⟩,⟨(R u82 Z912 82),(R Z2006 u104 104),(R u61 Z3182 61),Z4107⟩⟩,⟨⟨(R u65 Z232 65),Z1214,Z2271,Z3789⟩,⟨Z532,Z1401,(R Z2641 u123 123),Z3948⟩,⟨Z788,(R u98 Z1732 98),(R (R Z2909 u104 104) u128 128),Z4051⟩,⟨Z962,Z2065,Z3325,(R Z4126 u109 109)⟩⟩,⟨⟨(R Z322 u15 15),Z1233,Z2343,Z3862⟩,⟨Z558,Z1437,Z2690,Z3989⟩,⟨(R u79 Z810 79),Z1789,Z2965,(R Z4069 u109 109)⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3506,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1126 u94 94),(R Z2222 u123 123),Z3617⟩,⟨(R Z401 u104 104),(R u18 Z1296 18),(R u127 (R u79 Z2428 79) 127),Z3914⟩,⟨Z652,Z1512,(R u117 Z2781 117),Z4019⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z3117,Z4092⟩⟩,⟨⟨Z172,Z1187,Z2256,Z3733⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3933⟩,⟨(R u79 Z759 79),Z1659,(R u127 (R u117 Z2846 117) 127),Z4037⟩,⟨Z922,Z2010,Z3195,Z4112⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R u61 Z2293 61),Z3823⟩,⟨(R u79 Z543 79),Z1421,(R Z2646 u123 123),Z3952⟩,⟨Z792,(R u98 Z1739 98),(R u61 Z2917 61),(R Z4055 u109 109)⟩,⟨Z966,Z2100,Z3335,(R Z4131 u109 109)⟩⟩,⟨⟨Z332,Z1260,Z2368,Z3881⟩,⟨Z588,Z1441,Z2696,Z3995⟩,⟨Z814,Z1793,Z2995,Z4073⟩,⟨Z1052,(R u98 Z2163 98),Z3539,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),Z2228,Z3632⟩,⟨(R Z405 u104 104),(R u18 Z1308 18),Z2465,Z3918⟩,⟨Z671,Z1525,(R u117 Z2788 117),Z4023⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),Z4098⟩⟩,⟨⟨Z185,Z1192,Z2261,Z3762⟩,⟨(R Z509 u66 66),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨(R u79 Z768 79),(R u34 (R u1 Z1669 1) 34),(R u127 Z2852 127),Z4041⟩,⟨Z948,(R u40 Z2017 40),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4117⟩⟩,⟨⟨(R Z296 u66 66),Z1225,Z2331,Z3830⟩,⟨Z547,Z1426,Z2664,Z3958⟩,⟨Z796,Z1746,Z2946,Z4061⟩,⟨(R u82 Z997 82),(R u34 Z2134 34),Z3385,Z4135⟩⟩,⟨⟨Z336,Z1267,Z2374,Z3900⟩,⟨Z601,Z1447,(R u117 Z2730 117),Z3999⟩,⟨Z818,(R u40 (R u34 Z1810 34) 40),Z3004,Z4078⟩,⟨Z1063,(R (R Z2195 u47 47) u59 59),Z3559,Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
