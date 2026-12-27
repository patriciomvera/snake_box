import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1482805) (lf 130307900154029) (lf 141838208024582)) (node (lf 936828446616682632) (lf 127008023109831) (lf 3408175) (lf 936828446616682632)) (node (lf 120407194837147) (lf 1728595) (lf 3539313) (lf 120407194837147)) (node (lf 11342766217) (lf 990912328639266970) (lf 119859250413626) (lf 11342766217))) (node (node (lf 13745036271623) (lf 100617327796375) (lf 134156727763122) (lf 13745036271623)) (node (lf 1237015) (lf 15638143177) (lf 3473723) (lf 1237015)) (node (lf 51131384569883) (lf 1744981) (lf 3473789) (lf 51131384569883)) (node (lf 102816082649227) (lf 6376054815) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 25839664226315) (lf 11584834534455803985946) (lf 778303) (lf 25839664226315)) (node (lf 118207768879239) (lf 7315497035) (lf 3162451) (lf 118207768879239)) (node (lf 1302673) (lf 12617996333166656897094) (lf 126453501706256) (lf 1302673)) (node (lf 11142112670088899674150) (lf 1612345298024710182) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 87420906365063) (lf 4228309039) (lf 3522833) (lf 87420906365063)) (node (lf 972861642219094152) (lf 12322848423588720623630) (lf 3408231) (lf 972861642219094152)) (node (lf 10847144907794660253702) (lf 5973385241) (lf 100066161770526) (lf 10847144907794660253702)) (node (lf 63225878454323) (lf 59930564976683) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 9799024774) (lf 4094107701) (lf 202317387923504) (lf 9799024774)) (node (lf 5570256915) (lf 963883583378350214) (lf 3522863) (lf 5570256915)) (node (lf 102815008776339) (lf 12470404365078758055954) (lf 3473779) (lf 102815008776339)) (node (lf 1400875) (lf 1810525) (lf 119860592590926) (lf 1400875))) (node (node (lf 2885804043) (lf 100617260679318) (lf 958549) (lf 2885804043)) (node (lf 47830836387863) (lf 12175256455500821782538) (lf 3547567) (lf 47830836387863)) (node (lf 17044242358287) (lf 14564368595) (lf 3408255) (lf 17044242358287)) (node (lf 837765199746654346) (lf 194620672491619) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 43431850270727) (lf 12550815898) (lf 3195139) (lf 43431850270727)) (node (lf 118209782145171) (lf 15906480331) (lf 3473751) (lf 118209782145171)) (node (lf 1253521) (lf 119311441748167) (lf 113259898847256) (lf 1253521)) (node (lf 96218744414351) (lf 127558852591782) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 96217938911371) (lf 1679561) (lf 3473695) (lf 96217938911371)) (node (lf 32437673631771) (lf 936862535504150670) (lf 3539303) (lf 32437673631771)) (node (lf 127005875314855) (lf 119311374647496) (lf 1294366) (lf 127005875314855)) (node (lf 11289920815357093109778) (lf 1630361895557480490) (lf 11289920815357093109778) (lf 11289920815357093109778)))) (node (node (node (lf 4764852231) (lf 134152566751380) (lf 64329148424243) (lf 4764852231)) (node (lf 14161191059) (lf 5973352521) (lf 3408183) (lf 14161191059)) (node (lf 120409073901723) (lf 133605361361107) (lf 3424633) (lf 120409073901723)) (node (lf 58827026554891) (lf 6241820701) (lf 1753174) (lf 58827026554891))) (node (node (lf 11476787339) (lf 3825655849) (lf 206715971502168) (lf 11476787339)) (node (lf 30238650327059) (lf 120410282221707) (lf 3211591) (lf 30238650327059)) (node (lf 10551960982613777367054) (lf 14832836821) (lf 3539327) (lf 10551960982613777367054)) (node (lf 7315234829) (lf 15705358563) (lf 7315234829) (lf 7315234829))) (node (node (lf 25840603750411) (lf 4094124085) (lf 3326211) (lf 25840603750411)) (node (lf 118209782145159) (lf 14832738445) (lf 3473755) (lf 118209782145159)) (node (lf 1482925) (lf 118761685926086) (lf 128653061865496) (lf 1482925)) (node (lf 96218677297294) (lf 7047274569) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 113810124955783) (lf 1630279) (lf 3195173) (lf 113810124955783)) (node (lf 32437673615379) (lf 1712209) (lf 3457387) (lf 32437673615379)) (node (lf 127005875298439) (lf 12765570287955625001034) (lf 1425454) (lf 127005875298439)) (node (lf 133603213615283) (lf 129758144315562) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 11208417415) (lf 11437260579666835947558) (lf 1666395090623021106) (lf 11208417415)) (node (lf 12013756563) (lf 15638012103) (lf 3211577) (lf 12013756563)) (node (lf 8043618171440365453450) (lf 133605361344659) (lf 3219847) (lf 8043618171440365453450)) (node (lf 96218878664843) (lf 6376087639) (lf 1982578) (lf 96218878664843))) (node (node (lf 13624500363) (lf 11511025036863824265240) (lf 208914994790492) (lf 13624500363)) (node (lf 100615582834835) (lf 129207314768011) (lf 3342667) (lf 100615582834835)) (node (lf 10671546511) (lf 52232775721043) (lf 102264245534736) (lf 10671546511)) (node (lf 1433647) (lf 57731273482279) (lf 1433647) (lf 1433647))) (node (node (lf 43433863667727) (lf 4094009373) (lf 3514795) (lf 43433863667727)) (node (lf 31337759301641) (lf 52232104534087) (lf 3162467) (lf 31337759301641)) (node (lf 56628003282983) (lf 1777753) (lf 113260167282716) (lf 56628003282983)) (node (lf 3288670225) (lf 15638249672) (lf 3288670225) (lf 3288670225))) (node (node (lf 7600842263877932630150) (lf 12027736546106405347334) (lf 3244331) (lf 7600842263877932630150)) (node (lf 50031738740763) (lf 5436416017) (lf 3375473) (lf 50031738740763)) (node (lf 1035927981531652230) (lf 121510733439179) (lf 1490998) (lf 1035927981531652230)) (node (lf 133603213598867) (lf 7315742797) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 15906472108) (lf 1138823)) (node (lf 1204243) (lf 118211393151111) (lf 3440943) (lf 1204243)) (node (lf 120407060603027) (lf 63227757764691) (lf 3359091) (lf 120407060603027)) (node (lf 15637749927) (lf 120960977617050) (lf 1523770) (lf 15637749927))) (node (node (lf 900812294652559497) (lf 12282380454) (lf 133605831098546) (lf 900812294652559497)) (node (lf 47830433718291) (lf 15638012041) (lf 3506491) (lf 47830433718291)) (node (lf 51131384569869) (lf 5973385299) (lf 3539325) (lf 51131384569869)) (node (lf 129205167055019) (lf 6375989279) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 43431850270731) (lf 11584834533905444192282) (lf 25636356158) (lf 43431850270731)) (node (lf 118209782161559) (lf 6241787981) (lf 3342675) (lf 118209782161559)) (node (lf 10537345169) (lf 12617996333166656897046) (lf 128652524994576) (lf 10537345169)) (node (lf 11142112670088899674126) (lf 127008828350631) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 96216999387271) (lf 4228309023) (lf 3473689) (lf 96216999387271)) (node (lf 1269787) (lf 12322848423588720590862) (lf 3424615) (lf 1269787)) (node (lf 100617059377319) (lf 5973286937) (lf 102265185058846) (lf 100617059377319)) (node (lf 32439284424723) (lf 1630362445917470794) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 202317119488048) (lf 1105927)) (node (lf 5570453523) (lf 1035941177416278150) (lf 3277107) (lf 5570453523)) (node (lf 120407194820755) (lf 12470512453668838203410) (lf 3539315) (lf 120407194820755)) (node (lf 58827026571307) (lf 6241869909) (lf 1687630) (lf 58827026571307))) (node (node (lf 5033287691) (lf 31339772813337) (lf 958517) (lf 5033287691)) (node (lf 30238247673863) (lf 120410416455883) (lf 3178821) (lf 30238247673863)) (node (lf 10551816850382935736334) (lf 14832804051) (lf 3441023) (lf 10551816850382935736334)) (node (lf 1053944578930204810) (lf 194621209362531) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 25840603766799) (lf 12550750362) (lf 3227907) (lf 25840603766799)) (node (lf 100615985488007) (lf 14832771277) (lf 3490135) (lf 100615985488007)) (node (lf 160532187676712) (lf 119311441748119) (lf 119856968712216) (lf 160532187676712)) (node (lf 11745444006) (lf 127008761233574) (lf 11745444006) (lf 11745444006))) (node (node (lf 113810124955787) (lf 1745097) (lf 3490079) (lf 113810124955787)) (node (lf 50029859676187) (lf 114363102478478) (lf 3359083) (lf 50029859676187)) (node (lf 100617059360903) (lf 119311240331416) (lf 126454441230366) (lf 100617059360903)) (node (lf 102816619602099) (lf 129207851638955) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 1666395641519816786) (lf 10134610055)) (node (lf 10403111059) (lf 99135754527527676485877768) (lf 3424567) (lf 10403111059)) (node (lf 120409073868947) (lf 133605361377491) (lf 3449251) (lf 120409073868947)) (node (lf 10994520702001000833034) (lf 121510733455517) (lf 1785946) (lf 10994520702001000833034))) (node (node (lf 13624270987) (lf 3825655833) (lf 206715971502136) (lf 13624270987)) (node (lf 47830836371475) (lf 129207314800843) (lf 3342663) (lf 47830836371475)) (node (lf 86441664369572064459407374) (lf 16443449557) (lf 85771570872336) (lf 86441664369572064459407374)) (node (lf 90673421238059478307651596) (lf 16242229475) (lf 90673421238059478307651596) (lf 90673421238059478307651596))) (node (node (lf 43432789794827) (lf 4094124077) (lf 3416479) (lf 43432789794827)) (node (lf 6715326495144419672198) (lf 15906480269) (lf 3490139) (lf 6715326495144419672198)) (node (lf 12081004712) (lf 118761685926038) (lf 86871887822876) (lf 12081004712)) (node (lf 3288719405) (lf 7047274537) (lf 3288719405) (lf 3288719405))) (node (node (lf 113811198697607) (lf 56630687948871) (lf 3227941) (lf 113811198697607)) (node (lf 50029859659795) (lf 5436465229) (lf 3506539) (lf 50029859659795)) (node (lf 819750800968704134) (lf 12765570287955625000986) (lf 102266795671606) (lf 819750800968704134)) (node (lf 102816619585683) (lf 129207784521898) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 13355901063) (lf 11437260579666835947542) (lf 133605898215603) (lf 13355901063)) (node (lf 14161240211) (lf 13490512009) (lf 3359035) (lf 14161240211)) (node (lf 1286173) (lf 981902380739747986) (lf 3375485) (lf 1286173)) (node (lf 129204361732267) (lf 6376087631) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 208914994790460) (lf 7453250302387237781643)) (node (lf 118207768879251) (lf 1053955576194228362) (lf 3359055) (lf 118207768879251)) (node (lf 87421510402190) (lf 52232775720983) (lf 113259361976336) (lf 87421510402190)) (node (lf 26941189349415) (lf 1612345848116297798) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 87420906365067) (lf 4228341815) (lf 3547567) (lf 87420906365067)) (node (lf 10330428896601853558792) (lf 52232104534031) (lf 3309923) (lf 10330428896601853558792)) (node (lf 30239724199943) (lf 5973401685) (lf 119857237147676) (lf 30239724199943)) (node (lf 1466419) (lf 15638003880) (lf 1466419) (lf 1466419))) (node (node (lf 44531361898509) (lf 118211393167559) (lf 3309867) (lf 44531361898509)) (node (lf 87421711769747) (lf 114912858316945) (lf 3408241) (lf 87421711769747)) (node (lf 3825541159) (lf 121510733439131) (lf 126456051843126) (lf 3825541159)) (node (lf 837769598330101906) (lf 7315742765) (lf 837769598330101906) (lf 837769598330101906))))) (node (node (node (node (lf 1204359) (lf 4094074931) (lf 202317388120144) (lf 1204359)) (node (lf 5570224147) (lf 127007486173319) (lf 3457327) (lf 5570224147)) (node (lf 120407060603019) (lf 63228026216531) (lf 3391859) (lf 120407060603019)) (node (lf 15637749897) (lf 120960977551514) (lf 126456320278586) (lf 15637749897))) (node (node (lf 1138699) (lf 12282380438) (lf 2007157) (lf 1138699)) (node (lf 17044108140551) (lf 1663051) (lf 3522875) (lf 17044108140551)) (node (lf 990878240020267148) (lf 6241820755) (lf 3359103) (lf 990878240020267148)) (node (lf 129204361715851) (lf 1859683) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 17043571204103) (lf 102816351084699) (lf 3162371) (lf 17043571204103)) (node (lf 100615985488019) (lf 14027432139) (lf 3408215) (lf 100615985488019)) (node (lf 1286297) (lf 12617996333166656798742) (lf 86871619387416) (lf 1286297)) (node (lf 11142112670088899641358) (lf 127558852821190) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 113809185431687) (lf 4228243487) (lf 3522841) (lf 113809185431687)) (node (lf 17044376608787) (lf 113813078204559) (lf 3457383) (lf 17044376608787)) (node (lf 96218610196615) (lf 119311441764505) (lf 113260301500446) (lf 96218610196615)) (node (lf 63225878470707) (lf 1630362445917470762) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 16443154611) (lf 1990771) (lf 1543626759)) (node (lf 10403094675) (lf 1035945575462789254) (lf 3309875) (lf 10403094675)) (node (lf 102815008776331) (lf 120410953392339) (lf 3252619) (lf 102815008776331)) (node (lf 58827831877675) (lf 6241869901) (lf 128656685744206) (lf 58827831877675))) (node (node (lf 10403029131) (lf 3825655861) (lf 16443654356) (lf 10403029131)) (node (lf 47830433718279) (lf 129206509478091) (lf 3293509) (lf 47830433718279)) (node (lf 10551960982613777399830) (lf 16443416787) (lf 3473791) (lf 10551960982613777399830)) (node (lf 4094009387) (lf 194621209395299) (lf 4094009387) (lf 4094009387))) (node (node (lf 43432789811215) (lf 102816283967642) (lf 3260675) (lf 43432789811215)) (node (lf 118208171532423) (lf 15906513101) (lf 3359067) (lf 118208171532423)) (node (lf 1417385) (lf 119311441649815) (lf 1245208) (lf 1417385)) (node (lf 11745443982) (lf 1908841) (lf 11745443982) (lf 11745443982))) (node (node (lf 113811198697611) (lf 1745101) (lf 3522847) (lf 113811198697611)) (node (lf 50029725442059) (lf 114363102445710) (lf 3391851) (lf 50029725442059)) (node (lf 127005875364007) (lf 1794139) (lf 128653464518686) (lf 127005875364007)) (node (lf 100617462112403) (lf 129758144512202) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 11208351879) (lf 31339772796951) (lf 1666395641519816754) (lf 11208351879)) (node (lf 12013723795) (lf 14027399367) (lf 3473719) (lf 12013723795)) (node (lf 120409073868939) (lf 120410953375891) (lf 3473785) (lf 120409073868939)) (node (lf 10994736874783114616842) (lf 121510733389981) (lf 1884262) (lf 10994736874783114616842))) (node (node (lf 11476885643) (lf 3825639449) (lf 206715971371064) (lf 11476885643)) (node (lf 30238650327047) (lf 120410416439435) (lf 3490121) (lf 30238650327047)) (node (lf 10671579287) (lf 16443482325) (lf 86871082516496) (lf 10671579287)) (node (lf 15906218155) (lf 16242262243) (lf 15906218155) (lf 15906218155))) (node (node (lf 25840603750407) (lf 4094124061) (lf 3449251) (lf 25840603750407)) (node (lf 7896026202252887867526) (lf 1695823) (lf 3318163) (lf 7896026202252887867526)) (node (lf 1368103) (lf 118761685827734) (lf 100066027552796) (lf 1368103)) (node (lf 3288719401) (lf 860233) (lf 3288719401) (lf 3288719401))) (node (node (lf 113811198828687) (lf 56630687883271) (lf 3309861) (lf 113811198828687)) (node (lf 32437673615371) (lf 5436465225) (lf 3539307) (lf 32437673615371)) (node (lf 1035923583082487942) (lf 12765570287955624935450) (lf 113261912113206) (lf 1035923583082487942)) (node (lf 133603213631667) (lf 1941613) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 13356032135) (lf 11437260579666835849238) (lf 134156727894226) (lf 13356032135)) (node (lf 14161436819) (lf 14564335817) (lf 3391803) (lf 14161436819)) (node (lf 33537051025429) (lf 1089988771796639890) (lf 3391869) (lf 33537051025429)) (node (lf 102815948431499) (lf 6376087583) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 15944059559947) (lf 11584834534455804051498) (lf 208914994659388) (lf 15944059559947)) (node (lf 118208171548823) (lf 1053962173263995018) (lf 3457359) (lf 118208171548823)) (node (lf 1302685) (lf 52232641470487) (lf 119856431841296) (lf 1302685)) (node (lf 26941189349391) (lf 1612345848116297766) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 96216999387275) (lf 4228341807) (lf 3383707) (lf 96216999387275)) (node (lf 10330573028832560988180) (lf 52232104501263) (lf 3342691) (lf 10330573028832560988180)) (node (lf 56628540203047) (lf 5973401673) (lf 1277980) (lf 56628540203047)) (node (lf 32439284441139) (lf 1925227) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 10035389090457605750796) (lf 127007486189767) (lf 3375405) (lf 10035389090457605750796)) (node (lf 87421711769739) (lf 114912858284177) (lf 3457393) (lf 87421711769739)) (node (lf 3825606697) (lf 120410684874907) (lf 128655075131446) (lf 3825606697)) (node (lf 1089971177462849682) (lf 893005) (lf 1089971177462849682) (lf 1089971177462849682))))) (node (node (node (node (lf 1204363) (lf 7852171315) (lf 202317388120112) (lf 1204363)) (node (lf 3422773267) (lf 127008023044231) (lf 3506479) (lf 3422773267)) (node (lf 120409073885339) (lf 63227757748243) (lf 3424627) (lf 120409073885339)) (node (lf 127554691580040) (lf 120410617757850) (lf 128655343566906) (lf 127554691580040))) (node (node (lf 1812062219) (lf 12282282134) (lf 958579) (lf 1812062219)) (node (lf 30238650343447) (lf 58829979639883) (lf 3350935) (lf 30238650343447)) (node (lf 1302559) (lf 7852433491) (lf 3383707) (lf 1302559)) (node (lf 129205167022219) (lf 63229100089443) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 25839664226311) (lf 12550815914) (lf 3187075) (lf 25839664226311)) (node (lf 118208171532435) (lf 14832738507) (lf 3424599) (lf 118208171532435)) (node (lf 1286289) (lf 12617996332616565440534) (lf 100065759117336) (lf 1286289)) (node (lf 11142112669538808283150) (lf 127558852821158) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 113810124972175) (lf 178126521466952) (lf 3408159) (lf 113810124972175)) (node (lf 17044376608779) (lf 114363102478534) (lf 3506535) (lf 17044376608779)) (node (lf 127005338443943) (lf 119311441666201) (lf 117658348077086) (lf 127005338443943)) (node (lf 11289668611578937106450) (lf 1630362445917274154) (lf 11289668611578937106450) (lf 11289668611578937106450)))) (node (node (node (lf 2617368583) (lf 16443154581) (lf 64329148555347) (lf 2617368583)) (node (lf 12013707411) (lf 5973286983) (lf 3359031) (lf 12013707411)) (node (lf 120407194820747) (lf 133605092925651) (lf 3375481) (lf 120407194820747)) (node (lf 58827831894059) (lf 6241869853) (lf 133054732320846) (lf 58827831894059))) (node (node (lf 10403045515) (lf 31339772715033) (lf 16443408564) (lf 10403045515)) (node (lf 47832447000599) (lf 129207314784459) (lf 3342661) (lf 47832447000599)) (node (lf 10551960982613777399822) (lf 14295916693) (lf 3506559) (lf 10551960982613777399822)) (node (lf 4094042157) (lf 133606435250403) (lf 4094042157) (lf 4094042157))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 3293443) (lf 43433863553039)) (node (lf 118209782210711) (lf 15906611405) (lf 3391835) (lf 118209782210711)) (node (lf 1482921) (lf 118211661586583) (lf 126454038577176) (lf 1482921)) (node (lf 11745411214) (lf 860263) (lf 11745411214) (lf 11745411214))) (node (node (lf 96217938911367) (lf 14228750536) (lf 3178789) (lf 96217938911367)) (node (lf 50031738724379) (lf 113813011087502) (lf 3441003) (lf 50031738724379)) (node (lf 127005338427527) (lf 51133398212635) (lf 100067235512366) (lf 127005338427527)) (node (lf 133602945179827) (lf 129758144512170) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 13355835527) (lf 30239992635415) (lf 1666395641519685682) (lf 13355835527)) (node (lf 14161207443) (lf 14564270279) (lf 3522871) (lf 14161207443)) (node (lf 6862900449933387776138) (lf 133605092909203) (lf 3187075) (lf 6862900449933387776138)) (node (lf 102816082665643) (lf 121510263619740) (lf 1917034) (lf 102816082665643))) (node (node (lf 13624369291) (lf 3825541145) (lf 206715166064696) (lf 13624369291)) (node (lf 47832447049751) (lf 129206509461643) (lf 3244363) (lf 47832447049751)) (node (lf 10671579279) (lf 16443416725) (lf 100065222246416) (lf 10671579279)) (node (lf 15906218125) (lf 1892455) (lf 15906218125) (lf 15906218125))) (node (node (lf 43432789794823) (lf 4094074909) (lf 3482023) (lf 43432789794823)) (node (lf 7896026205551422750854) (lf 44535523139599) (lf 3514795) (lf 7896026205551422750854)) (node (lf 30239724216359) (lf 118211594469526) (lf 102265050841116) (lf 30239724216359)) (node (lf 3288719377) (lf 860201) (lf 3288719377) (lf 3288719377))) (node (node (lf 6420178585566483398790) (lf 12027664488512367419398) (lf 3211559) (lf 6420178585566483398790)) (node (lf 50029859659787) (lf 5436465169) (lf 3285391) (lf 50029859659787)) (node (lf 1035927981128999046) (lf 12765570287405265141786) (lf 119858981978166) (lf 1035927981128999046)) (node (lf 133602945163411) (lf 893035) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 7305658333200028598407) (lf 11437260579116744491030) (lf 134156727894194) (lf 7305658333200028598407)) (node (lf 954862087519248530) (lf 15638077641) (lf 3440955) (lf 954862087519248530)) (node (lf 51129237069845) (lf 1089990970819895442) (lf 3416479) (lf 51129237069845)) (node (lf 129205167038635) (lf 6376054863) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 1171471) (lf 11584834534455804051482) (lf 208914457788476) (lf 1171471)) (node (lf 100615582834823) (lf 1679437) (lf 3490127) (lf 100615582834823)) (node (lf 1302681) (lf 52232641372183) (lf 1179664) (lf 1302681)) (node (lf 25841409253391) (lf 1612345848116068390) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 113809185431691) (lf 4228341791) (lf 3490065) (lf 113809185431691)) (node (lf 14563877001) (lf 12322848423588720623686) (lf 3359079) (lf 14563877001)) (node (lf 56628540137479) (lf 5973401625) (lf 128653330300956) (lf 56628540137479)) (node (lf 63225610018867) (lf 59930565173291) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 10035389090457605750792) (lf 127008023060679) (lf 3359023) (lf 10035389090457605750792)) (node (lf 102815008792731) (lf 114912656949392) (lf 3482023) (lf 102815008792731)) (node (lf 7046766601) (lf 120960977617098) (lf 113262180548666) (lf 7046766601)) (node (lf 1089973376486105234) (lf 892973) (lf 1089973376486105234) (lf 1089973376486105234))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c22cdc31306a1 0x9ba2cec53f03ae 0xa54175459f853a 0x12c0e145a185de) (w 0x169629384de8b47 0x16522d3c5130905 0xc403b45a9879e 0x16ae049824880ef)) (q (w 0x14422d6c2fb05d5 0x3e42c145118a26 0x16c61d783c48b5f 0x11fa1b3c36704dd) (w 0xf3c218447f8a4e 0x14be29784428b67 0x4c42dac46b08b2 0x117429284428b6f))) (q (q (w 0x143a2ddc50f0b73 0x169428745bd8a4e 0xf3c2d983bb0b7f 0x170e293849a8b83) (w 0x52c25684d508e9 0x16ec21a45c584ce 0x172622b84e48b8f 0x16ec2d945cb8782)) (q (w 0x16f62de848e8b9b 0x10ca2e7c2b306fd 0x60c1ed45d18b76 0x1756189837e8ba7) (w 0x167a2ebc01305d9 0x176e17685d9858a 0x14942eec52709f1 0xbec17e826e8a4b)))) (q (q (q (w 0x2e40fb822485f7 0x11b622d846c8bbf 0x74222fc4d708bd 0x5740e045e18346) (w 0x2fc0b582268bc7 0x179623f84f8817f 0x179e24284ff08d1 0x8a22f4c0a10449)) (q (w 0x164a2f5c3c102aa 0x4ba2f6c5910732 0x176c17745ef81f2 0x17c601783848bb7) (w 0x17ce2c9839d0ad1 0x222fac18f0385 0x33c09d45f783f2 0xd4c199841c8bf3))) (q (q (w 0xa741aa45fb861e 0x177426f45fd852a 0x7122ffc40509bf 0x4c42348457090a) (w 0x180e0a2855c8c03 0x12f2302c45d0a35 0x135c25f44bd89fe 0x124a303c487097f)) (q (w 0x414004460988aa 0x149c266460b8206 0x183628f849c899b 0x133428d460f88ce) (w 0x184e14082e68c23 0xd9a295c52b0885 0x115c242436786ca 0x24035858a8c2b))))) (q (q (q (q (w 0x18661cf85908c2f 0x11fc28d461b8c2e 0x162c03a85708c3b 0x1886293848e8c3f) (w 0x131a311c5bd0439 0x13fc29644c78a26 0x714242c443090a 0x122622d84888c4b)) (q (w 0x11aa313c51f0a39 0x1d40e6445988b2 0x18a6255826688d7 0x15a2315c2b50709) (w 0x684004462d8742 0x22318c5710c5f 0x4ea319c10d0212 0x4ea31ac10d00d2))) (q (q (w 0x1834248463780ea 0x18ee28f84ce8c73 0xd141df85c90991 0x18f603682ec8993) (w 0xdfa2d3c5a70925 0xf3c1df463f856a 0x190e31685908c83 0x165a322c3a70ad9)) (q (w 0x19262cc8647874e 0x164a105c20b013d 0x732325c55d01d6 0x193e036864d8342) (w 0xbfa300c2650c01 0xbb4177829d058a 0x13f622b84fc8ca3 0x194e2ae838f0b25)))) (q (q (q (w 0xbfa32ac2cd0805 0x10d232bc26b04da 0x149c2754659884e 0xbb232ec50f0cb7) (w 0x63c120465f850a 0xc041c3466184aa 0x17942034663854a 0x141e28985068ccb)) (q (w 0x140a275c5dd09d5 0x116c28545278a4e 0x199e29384f88a17 0x19a6282851f0921) (w 0x181621e86050a05 0x13ae20484eb07cd 0x164a335c2f105d9 0x1112336c58b0736))) (q (q (w 0x4237866f8a2e 0x147c28246718296 0x10d419d821a8ce7 0x1174229850f0922) (w 0xcee22085030a0a 0xce410d85bd0869 0x110419d8417067a 0xcee119854c8673)) (q (w 0x147c2704503827e 0xcfc20c83c10a0a 0x1114000433d867a 0xa54146433f888e) (w 0x111e31384fa888b 0x105a282c01b05d9 0x18e410f4675884e 0x16640f2823d0cef)))))) (q (q (q (q (q (w 0x19ee08580088cf3 0x16f610e85bd086d 0x1116177844505d5 0x19f624e851f0901) (w 0x6a233fc2330a89 0xc4083860b00e6 0x11040f28242820f 0x1a060ae81c68c17)) (q (w 0x10f222dc45b0949 0x28409d44a5884e 0x1a160ae83c08d07 0x8fc2e1c5c30a35) (w 0x1a2622b84948d0f 0x1a2e01a803707e5 0x954343c6870879 0x2407d86530aba))) (q (q (w 0x1104319858303ca 0xbba346c0e30be6 0x19a420b468f8566 0xcc1f946698432) (w 0x109c19c46918062 0xacc2c5433983ca 0x10da349c6190bda 0x177425d4695879e)) (q (w 0x162c1d185688977 0x1a5e2f982b30bbb 0x73234cc18903a1 0x18642c5469b8346) (w 0x167433281c28d3b 0x1a02332c4410ae2 0x145c23746818882 0xe0a34fc14b0982)))) (q (q (q (w 0x13fc27846a18226 0xfa4351c4a109ff 0x16642c1818f0c16 0x86434484e48d4b) (w 0x902344c4410782 0x1a8e0c783e70d46 0x8f2353c51f09d9 0x17940e146a988b6)) (q (w 0x1aae088824e8bcb 0x1ab616a80710c2d 0x4242c146af8cda 0x130628b84c08d63) (w 0x872359c3cd086d 0xfdc21f46b582aa 0x1c400c813a8d6f 0xfa416c83c08d73))) (q (q (w 0x114c22a84ed09c6 0x63c0e384810906 0xe1a16cc441074e 0xfdc20444ed8626) (w 0x138e28984e28d77 0xbaa289c28105dd 0x741ab46bd805e 0x1d417546bf8032)) (q (w 0x125c28584188d83 0xd4a285c21f074e 0xb1c1c146c3852e 0x1b16085813a858f) (w 0x7041de83df080d 0x1b1e141835687bf 0x9bc364c3310705 0x169e2d381c08d97))))) (q (q (q (q (w 0xef2114c1db0451 0xf92366c6950b7e 0x13c420381c10772 0x114c22b84f90902) (w 0x126c24e84a108ba 0x110412a83f70482 0xd7c21a43b9831e 0x76c1274453884e)) (q (w 0x95430284168937 0x18e410d44f183ca 0x120c27283de8c0b 0x117422a845709f2) (w 0x8742478493092a 0x5742208233079e 0x102c26f83be87bf 0x115e27f83e688ab))) (q (q (w 0xfdc0e1861d087d 0xbba22ec441031e 0x794302448f80ea 0x12aa249c4410c16) (w 0x12ae13380010cde 0x137e0ee81e30ce1 0x57422085a7043d 0x169e01b82ee89cb)) (q (w 0xd4a302c1f50491 0xcd420e461d8626 0x19be18883830c73 0xd5a367c2b305cd) (w 0x12c29b46c38d86 0xb1c1c3456f8ade 0x1b461e183b2858f 0x119a0f6c1ed0449)))) (q (q (q (w 0x109c2e346d38a3e 0xdc431d85288dab 0xa541e446d78886 0xdc15d46d9853e) (w 0xf8a36dc38306fe 0x97c09646dd87ee 0x1b4c26746df81f2 0x240cc8152899f)) (q (w 0x4b20b3c16f02ce 0xd5a369c25f01d2 0xdc35e46e18502 0x16d62da812c8d7b) (w 0x14a422146e381f2 0x147428f85288dcb 0x14a621c851d8886 0x110a257c4af04cd))) (q (q (w 0x17fc1dd452d8a5a 0x132e26b84ca8bff 0x110c121845b0a61 0x8fc2e1843e8dcf) (w 0x12a424b46e984aa 0x110c10d8531092f 0xd4400d83528dd7 0xbac00b82e68ddb)) (q (w 0x1bc600982ee8ddf 0x8fa379c6c70506 0x83421746f584aa 0xebc37bc41d0846) (w 0x1bee05b812c8df3 0xeea292c5250885 0xa141e546fd879e 0xf142e983ca8dff))))))) (q (q (q (q (q (q (w 0x127428f86e48ba7 0x10f228fc241093b 0x12b41334701884a 0xabe157837e84cf) (w 0xe1a256c4d709a5 0x127411f44d3822a 0x1c0e1408350893b 0x4ba382c1550779)) (q (w 0x23c1054707809a 0x82e35785f2811f 0x190a357c61f0c85 0xe7436f461b8c36) (w 0x1c2628185dc8dbf 0x237dc2630df5 0x1144000444f889e 0x1126224800088a3))) (q (q (w 0x2225c44b0001 0x11bc0a54001889a 0x11be238814a889b 0x52a238c4730295) (w 0x11f40d9414b88ea 0xa4e25a82928367 0xa4a221c5310885 0x12a4230429389ae)) (q (w 0x1196254846488c3 0x1122239c51709b1 0x146423744498a32 0x112e286844a88df) (w 0x2238c50d08e1 0x1354227400189ee 0x99e26a8266889f 0x1aba228c4a708a1)))) (q (q (q (w 0xe8437d44758c32 0x129e12e866088fb 0x1b5a254c0ef0de9 0xa442e244b5854e) (w 0x135629284088523 0x18e2246c44f0919 0xcb421144d78656 0xcc15e44d9883e)) (q (w 0xdd227bc2ed05ce 0xe3c077843f0c22 0x1494202450d84aa 0x146627e84088a2f) (w 0x149620484470875 0x1082261c4510985 0x5541e445318602 0x18e62e182408c23))) (q (q (w 0x19860fb80c50449 0xd5a26ac3f709a9 0x189c27046af850e 0x12a420883728daf) (w 0x6d420146f5887a 0x1c2e1f683f30df7 0x17a2386c0150011 0x197436e45e983b6)) (q (w 0x16ce21383a70b66 0x19761ff83fd0b89 0x9e233dc10f0cf5 0x1c2a13cc4510966) (w 0x3bc37a470f8566 0xfdc21c46f5871e 0xd4404b831e8e23 0xebc1f6471386aa))))) (q (q (q (q (w 0xac00684508e2b 0xc22015c2e305be 0x22e20a84130116 0xd52184c0d10d5d) (w 0x79434346af84e2 0x1c4621387108d0f 0xf1a38bc425083d 0xd5238cc3cb0532)) (q (w 0x9fc389471b850e 0x7d4111471d84d6 0x1c5e1d287168e3f 0xe561ca839304dd) (w 0xfb41f982cf0df5 0x1c8606683548df7 0xf1c1e2801d02e5 0x32c0b882268e47))) (q (q (w 0x176619485d88e4b 0xfcc20080350351 0xb2c2cf440187da 0x2640fe459f8662) (w 0x104a393c2470496 0xdfa394c52b0a0e 0x9ba395c2cf0592 0x444125472d8596)) (q (w 0x1bd612a86f48e5f 0x173a398c2810789 0x6d40d447338652 0xa0c2eb83548353) (w 0x1cd602f82ee8baf 0xcb619a832d0b9d 0xadc1f9803105d5 0x1cce19887328e6f)))) (q (q (q (w 0xf2239cc0b70261 0xfc175473b879a 0x1cfe15b82ea8e7b 0xda2156c2ad0b59) (w 0x93a1b4c26904da 0x122c0f345ad83f2 0xc7e194831e83cf 0xa041aa80970e05)) (q (w 0x26c04986e08917 0xf1415085d28e83 0x1d16166826e8e87 0x9223a3c3050685) (w 0x76c11147498bee 0x16ee2dd84368e97 0x174a279c4bf09e5 0x25c004474d875e))) (q (q (w 0x684125474f8032 0xd5c17283868ea3 0xebc1f94753862a 0x1d5e12a843e8eab) (w 0x176a3acc1890399 0x1b1c14183550652 0xf541eb865c8eb7 0x1d7603682ea87af)) (q (w 0x1d7e07880f508a1 0x1d8607980f7089d 0x1d8e19983290839 0x92a031c063039d) (w 0xebc3b147658346 0x1da603682ee8ecf 0xdfa3b5c2cd07e1 0xaf23b6c3850136)))))) (q (q (q (q (q (w 0x7e4124476f858a 0x10dc2df83be8ee3 0x92c04c82468b7f 0x1dd613e826e8ee7) (w 0xbcc16f82c10809 0x169427c84e7097e 0x24c01780088583 0xa0c2f9834f070e)) (q (w 0xb7e2ee82e50c86 0x5743bbc2270af1 0x554004806d0ae2 0x177414085950506) (w 0x170216fc2df0c86 0x108c21083a5084a 0x166421386868b83 0x1db41c482550b82))) (q (q (w 0x38c22083670556 0x9c43a085950132 0xd4c1ac85dd06ae 0x157432183150126) (w 0x17cc08985830206 0x116439e812a8b83 0x1774220823f0946 0x10f40c486388257)) (q (w 0x128e1d8842507e2 0x7942cc84230842 0xe242cf82550256 0x1104155872b0eda) (w 0x1d041a9809901c6 0x190c2ee83150126 0x160c081855d0ad2 0x742081c5f30226)))) (q (q (q (w 0x1a240c4857102aa 0x192424986a503ca 0x8cc15282e50b32 0xccc3b685970842) (w 0x40c13783310e66 0x160c2e0854d014e 0x26408980e30ad2 0x9c43a0859506a6)) (q (w 0xc54049835704f6 0x15e432185dd0be6 0x5740e785708207 0x17f43a2412b82aa) (w 0x15e2249c6cf07da 0x71420c815d0452 0x140427c84890a4e 0x24c00442298882))) (q (q (w 0x1ada31cc3810b83 0x170e12a84a70b86 0x1a1e141806505d9 0x22344c1550389) (w 0x1cf632180c901a2 0x177432186f30c71 0xbc1c046398be6 0xad417382ef0b3e)) (q (w 0x18e62cf86388de7 0x1de603680730011 0x1cda344c4890d11 0x9ec004826f059a) (w 0x17741f686430506 0x1954367477b8d2e 0xfb41f981b50ef6 0xc54189830d0766))))) (q (q (q (q (w 0x1a5c2f985dd0c86 0x1b3c2cf83508efb 0x11c425b477f8b9e 0x1062103c2a9040e) (w 0xfd420444718936 0x126e23f83f109f2 0x12de1a8874f06a9 0x16f224dc49b0389)) (q (w 0xf141e583cd02aa 0xf2428786b28b7b 0x2410d86bf0c42 0xed421081db012a) (w 0xccc2a682330b7a 0x2843bf844106ca 0x1bcc39e857906b2 0x1b842f982810e06))) (q (q (w 0x188a2dec5dd0c86 0xf24119843502aa 0xaac212826f0542 0x28422084ed0842) (w 0x1d0439e857906b2 0x2405d854d012a 0x1bcc2de85db0026 0x1b842f982810e06)) (q (w 0x184a311c5dd0c86 0xa8413782ab0c72 0x16f431183b5078a 0x1b84381877f0de6) (w 0x17cc2ee86430502 0xd5c31c82e68b7b 0x17cc32183510de6 0x4c0e746238bba)))) (q (q (q (w 0x15c42c186a10012 0x87410d815d03ca 0x2842de85950882 0x1bcc39e85790466) (w 0xaac1b3854d06ae 0xcc42f985dd0c46 0x1a5231cc64306a2 0xd64310c6210a1e)) (q (w 0x8740aa86388d2b 0x8cc05084410d2a 0xd5c379873d0af2 0x188c15583670a9a) (w 0x17742f9859906a2 0x18e62de85950c86 0x1a560f282490b05 0x24c04a86210436))) (q (q (w 0x18e42ed80130012 0x16f42ca84410b32 0x15e411980a106b2 0x15341ab86f30e7a) (w 0x177431182ab06ce 0x188632183510be6 0x254311c0130011 0x1d8c21185db0c73)) (q (w 0xd5c1d886f30c42 0x1774321877f06a2 0x128a1a8c5bd0be6 0x160c211842104aa) (w 0x157400481130132 0xe2416583950d7a 0xb1c395837f01c6 0xa0c2de84410556)))))))) (q (q (q (q (q (q (q (w 0x190c2ee835104f6 0xfd437444a38be6 0xd408a83f10b06 0x157404981db0012) (w 0xe4c1a9842101c6 0x1ccc19684ed0712 0xa0c22086970b9e 0x9ec251826f0be6)) (q (w 0xcb632185dd06a2 0xd4c04a863f0011 0xec43b184d909ae 0x17cc251826f065a) (w 0xd4413d82830b7a 0xd4a196c6430bba 0x128e04a80990d92 0x3a435281cd0ae1))) (q (q (w 0x165432485970b06 0x188612785790ad2 0x13bc271812b0781 0xb94310818907d2) (w 0x1cf41c38579054a 0xe4c1a9855d0126 0x19242cb82710662 0x128c2de8595065a)) (q (w 0x17741a882830012 0x40a095c6430be6 0x4ac1c18093044a 0xa0c00485f30946) (w 0x4ae2ee864306a2 0x10f4198c2550ab9 0x1572251c3890726 0x38c07483810726)))) (q (q (q (w 0x7841e9869e8703 0x8fc1dd808b031a 0x116c2d285270482 0x1574291851b04aa) (w 0x18b422083930946 0x109c19085f306da 0x134c2c183810c7e 0x165c324812b056a)) (q (w 0x9c42de85950be6 0xcb42cc85dd06a2 0xd42e0408b8ad2 0xfcc1c383530257) (w 0x17cc04586970e66 0x177432183510506 0x22e2de832d0766 0x78615586fb0b9d))) (q (q (w 0x1adc28d85a50bd5 0x264081858304aa 0x157400480930226 0xe2416583950d7a) (w 0xa0c138838706fe 0xaac0f086490b2e 0xd4413d808b04de 0x17742f983b30c86)) (q (w 0x22e2de8595065a 0xf92081c05f0011 0x13fc20383bd0376 0x81a0ddc4fd0b92) (w 0x104c0ac81910316 0x7140e186dd0832 0x13e4244865b0a4e 0x165c32486bb0a02))))) (q (q (q (q (w 0x11041db83b30926 0x1664180836d05aa 0xbc401f834b0626 0xb9c14e826f057e) (w 0x1942ce857106fa 0xc54017800900e6 0xd242f9830d0bb6 0x5662ee808b0c86)) (q (w 0x14040c484890385 0xf341da840b07e2 0x5642ca83c90796 0x19416685710b3a) (w 0x241378073002a 0xfc01782f1053a 0x11041be85db05ce 0xc3418983150bba))) (q (q (w 0x22c32183490be6 0x17cc34b838482b3 0x190c1a4874283c3 0x1de42ed42078116) (w 0x17cc18683150bba 0xafe04586430692 0x5642f9862b0bb9 0x16a4114840a865b)) (q (w 0x15c41a585990602 0xed410385950c92 0x190c2f9808b0626 0xafc2ce815903c2) (w 0xb9c15285b28453 0x54032822905e2 0xc542ee832d0012 0x165c1a483590b32)))) (q (q (q (w 0xc4c1da82070b2a 0x78432185f30116 0x17742ed803f02b2 0x190c1a485f3061a) (w 0x63c2f241598116 0x17c400441e18d76 0xd541778013040f 0x190c2f9808b062a)) (q (w 0x17fa114c5dd02b2 0x19242ca83f70b52 0x16541d9877b0b2e 0xbc411482710502) (w 0xc3418983150bba 0x8a62f986430116 0x8a42eb820705d5 0x17cc04583150bba))) (q (q (w 0x1b72103c1590c86 0xc0420c850909fe 0x19242cb82a50b32 0x9ec25b86d90b2a) (w 0xad418682ab04de 0x22c18981590bba 0x81c34b86430be6 0x8a40ed86948453)) (q (w 0x15e41be83130b32 0x9bc13d83550e7a 0x190c045830d0556 0x17cc10382b502b2) (w 0xad400485d70bba 0xc542ee8159040e 0x56632185f30116 0xc542ee80650205)))))) (q (q (q (q (q (w 0x19632185f30116 0x63c28484710b05 0xc0433281bb0312 0x165c0ac837b0b32) (w 0x22c189877d0c92 0x15c42ca86430be6 0x712081c065007e 0x15c427484890b3a)) (q (w 0x19416f806d0782 0xbac0048271007e 0x1df432486ef05ce 0x177422086130b2a) (w 0xde43218313062a 0x1962f9808b02b2 0x165c2d483f70205 0x17741bc85a10efa))) (q (q (w 0xc340ac82cb04de 0x190c2f9808b00ca 0xed40aa849a8207 0xa7c17883c50db2) (w 0x168400980770206 0x9ec1bc83130882 0x15c4025859d0bfa 0xb2c13782fd0a7e)) (q (w 0x190c045830d02b2 0x15a42ee80650be6 0x1dc3bc82ee80ef 0x194165826f04f6) (w 0xc54186815906f2 0x190c2ee85f30116 0x1de16386ca80cb 0x22e1ab8353052e)))) (q (q (q (w 0x19b406383150216 0x1bc03a84750012 0x40e03281b900d2 0x1afa0acc0c70d89) (w 0x33409d81cf06fa 0x1a740ac82b10012 0x73a0ddc0650cda 0x81e08780090d7e)) (q (w 0x19434e866d02b2 0x1c2410c42298206 0x624305849f0c12 0x5ac2bc81e5039a) (w 0xc4c2cc81cf02aa 0x43c2c180090452 0x56422080e30222 0x194081866d0d3a))) (q (q (w 0x19b41ca83308453 0xe2421384f0857f 0x157416383850602 0x19b42768599027a) (w 0x8a409d80cf0af2 0x19434e81030376 0xe14168803a8597 0x2416585830c62)) (q (w 0x6ec114813b019a 0x19b434e81590372 0x73201dc0650206 0xc341c381bb8072) (w 0x334004803b04de 0x40c09d866d02b2 0xc3410380650d3a 0x1a740ac803b04de))))) (q (q (q (q (w 0xee03281030cda 0xe12103c7590c15 0x9a40e683970072 0x334004803b04d6) (w 0x8a409d866d02b2 0x4f4032869d0206 0x434004403b80ca 0x1d6c09d86b10453)) (q (w 0xd52165c58300ca 0x33400442d1863e 0x31c327800885bf 0x160c01d80cd05fb) (w 0x17b416585ed00ca 0x22165c03b0206 0x92435c832d812a 0x44409d864f039e))) (q (q (w 0x40c03285830596 0xcac39642cb8076 0xa54198c387070a 0x43c24786c1052b) (w 0xec0328009056a 0xde600c81ce86a3 0x157421082550cf1 0x6241c18395066a)) (q (w 0x284220826b039a 0x15e40498097012a 0xd440e78155018a 0x19408182cb06f2) (w 0x5dc0a681aa84d7 0xe5a1bdc1cf039a 0x9ac0328383027a 0xd441558093012e)))) (q (q (q (w 0xe1c081803b06f2 0xde41a88093012e 0xcf433b40938206 0x11040f283a7040e) (w 0x107410681fa840f 0x81c135c5990846 0x165c1d886bf0b22 0x15e424782b306fa)) (q (w 0x5bc0b5801d0b2a 0x42c00481cf02aa 0x24c09d80e3021e 0x8ec01d810300ca) (w 0xd41bd40938596 0xd40e64207839a 0xcf608180650276 0x144c3a080370231))) (q (q (w 0xdee04c822486a3 0x81c1bd833d0231 0x4ec165823b06a2 0x24c2f6875b00ca) (w 0x22103c1030076 0x1d6c10380fb01fa 0x4ec04985ed0076 0xbb2103c10300ca)) (q (w 0xdee24783518ede 0xd521c0c1030399 0xeee17683938bb2 0xf4e14186c7091e) (w 0x104e32b814100c9 0x194238c13f06d5 0xd5c13d83530826 0xcf41e980090136))))))) (q (q (q (q (q (q (w 0xec08180650276 0x1a3213dc0930bda 0x8942bc8413884e 0xbac1f584230b32) (w 0xe0404c809b04f6 0xcf4103813b0012 0xec04985ed07a6 0x73a01dc0650206)) (q (w 0x4f403242078206 0x18343ac824084f7 0x157407781030882 0x24c165859304f6) (w 0x1244281821c8207 0x81c0aa84410206 0x24c2f680cf0af2 0x954032803b0142))) (q (q (w 0xee165827b0aba 0xd4c049c2970515 0x81e18a810386ae 0x108a13dc3130845) (w 0x836189841d041a 0xc4c10681fb0845 0xb2e22386b68517 0xcf6336867b00c9)) (q (w 0x7321c0c7090cb1 0x5ac0e74447834a 0x123e0b6822688eb 0xf4e03a80cd07a5) (w 0xf141e5818302e5 0xfc41678396878b 0x70c33e823c859f 0xfcc0d483ec872f)))) (q (q (q (w 0x124e15083c88353 0xb9a24dc2810795 0x127e13482ab0662 0xa56177829505d5) (w 0x892251c2810789 0x89c0ba814f03fe 0x13c60a0859c82eb 0xee2284c03b00ca)) (q (w 0x3f42ae857101c6 0xec004810d0b06 0x11521dcc50900ca 0xec2b8815d0b52) (w 0x115617883b70a12 0x12a41fa85190941 0x15e411281db07e2 0xd409a844108aa))) (q (q (w 0x3f42ae8593006e 0x1424032810d0b06 0x9c400486bd05e2 0xdc1dc859705de) (w 0x1654032867b0012 0x3f600480370a26 0x10941e086d70879 0xee62118421074a)) (q (w 0x9541dc84130b31 0x4d41ab8271071e 0x15c40ae859300ca 0x16542ae85790076) (w 0x26c0328135044a 0x1d0435880fb0132 0x19433d80fd000e 0x3ee03281350eb6))))) (q (q (q (q (w 0x165c17883a50e6d 0x16a41ef840b077a 0x87424a84fd0b92 0x57428483b70882) (w 0x15c407d85f90af2 0x31c00480a10076 0x19405e854d019a 0x3ec2fc85790a06)) (q (w 0x19407d813b00ca 0x3f615a8008817b 0xf7a1dcc673082d 0x12240e043df8a12) (w 0x11560f282188827 0x128629f81d70d75 0x196c27c80650282 0x92c2c1818f07d2))) (q (q (w 0xe417682f1054a 0x2415b8597074a 0x17e406683c5018e 0xec140806501f6) (w 0x3ee05e85950a26 0x1b8228cc03b0ae1 0xbb428c80fb0726 0x2f42ca82810a26)) (q (w 0x144c1dd86e0817b 0xd242ed40fb8502 0xa041e443498652 0xa8414c83548727) (w 0xa840c280228533 0xa1c38d801f0792 0x7140aa815d0b2a 0x162c29f804f0882)))) (q (q (q (w 0x7e01d80bd0ae2 0xa1c1f8837d06ad 0x6240c785970b52 0x160c19e803b0ae2) (w 0xfd4205866d0222 0x50429f82f70812 0x8e284858b00ca 0x5fc01184df0485)) (q (w 0x102c20481b1007a 0x117c27c807d00fe 0x1204243847f0c1a 0x14fc02782f7003e) (w 0x1104284813f0282 0x2c071803b0ae2 0x162c0888583067a 0x19b409d81010aba))) (q (q (w 0x138200fc065017a 0xb6c1e083e90d4e 0x166416c83a705ba 0x19b40aa86bf0626) (w 0x712011c03b0ae2 0xec0d4403d809e 0x5c435f83130766 0x8a03fc66d044e)) (q (w 0xdf403f8597031e 0x89c0b886bf0b2a 0x160c2c5801f0af2 0x44419e803b0ae2) (w 0x19b4032813b021e 0x9fc2cd401f817a 0xcd421a826f06b2 0x86c0ed8421084a)))))) (q (q (q (q (q (w 0x15e405084410e12 0x19b41638383019e 0x19400f8135017a 0x13d427784970a22) (w 0xa2c1d283b107d2 0x63c11d82a5019e 0xae42cb803b0ae2 0x3340048135070e)) (q (w 0x19b4032801f018e 0x9fc1e24023817a 0x8f41d38595057e 0x124427f860d07d2) (w 0x794384821b092a 0x63c0118599076a 0x28401d85710882 0xa941c180cf0af2))) (q (q (w 0x4d41c382b90b2e 0x7c06380cd0012 0x8e05e866d00ca 0x8c03fc24b0b05) (w 0x4d433683870072 0x7c06380cd0012 0x142a011c0bd00ca 0x1652080c44102ba)) (q (w 0xed4080817f878a 0x76c12581a70b2e 0x4d4050803b0ae2 0x33400480cf0af2) (w 0xd3c1808065018e 0x8c1898599003e 0x4d412480bd0cda 0x19d2080c01f00ca)))) (q (q (q (w 0x1c2410d84910ce6 0x79418080a10882 0xc4c2cc81010b06 0x19400f80cf0af2) (w 0x7e05e866d0046 0x19412a813d0ab9 0xfa433184188047 0x1a0424086a70ce6)) (q (w 0x5c04940bd874e 0x92a049c35706a6 0x1bec1c24101826e 0x120c28883808363) (w 0x15c401f85790d02 0xc4c2cc85950076 0x7c03281390126 0xd5411383590cda))) (q (q (w 0xc40048015002e 0x4e404983150312 0x92c336801f00ca 0x90e00f8065026e) (w 0x5740f287090cd1 0xafe01d85710882 0x5d60ba8015044d 0x5d42bc8427057d)) (q (w 0x165401d82430b06 0xc4c2cc83150602 0x7c03281390126 0xd6435740938cda) (w 0x5400b83ca82eb 0xd4c13f80768487 0x8c22e407786ae 0xb3c2cb824b0b06))))) (q (q (q (q (w 0x75c018803f027a 0xec2b8805b0a7e 0x19b409b83850712 0x101a02dc0650066) (w 0x9fc1aa42bf879a 0xe1c186805a859f 0x7c3368033026e 0x11041cb405b80ca)) (q (w 0xb6e14c847085b3 0x5c00a830d0792 0x1dc18a80090e36 0x24c02d866d026e) (w 0x5e032801f0272 0xed202dc29907b1 0x1d4c3564093862e 0x7c00b8139026e))) (q (q (w 0x75c28c429980ca 0xefc0ba843685bb 0x4fc2a683cf0466 0x120c27185110272) (w 0x19c29f82dd038a 0x14640ae8065002e 0xcf600f803f0882 0xecc1ab82e50351)) (q (w 0x8940f981f7013a 0xec2ca833d0af2 0x19400b806b0272 0xe0600f82990416) (w 0x122c1e4832905b5 0x4e41c082810dc2 0x7c105801700ca 0x24c1e542db8532)))) (q (q (q (w 0x1dda049c2810dc2 0xb6c0498595067a 0x5c09c82990416 0x14fa049c065003e) (w 0x19400f806705ba 0x1a5420c420b802e 0xec10983c5074a 0x2741808281026e)) (q (w 0x2437083170b32 0x4e400b807100d6 0x714240867300ca 0x146404981550416) (w 0x82e00f803f0882 0x27410582250af1 0x1c403580090dc2 0x19400f80170272))) (q (q (w 0xe9c0d485968417 0x7cc2ca81550782 0x9c40fb85990766 0x89404e835705ca) (w 0x2401d820b02f2 0x4e4038806b0126 0x6a600f801700ca 0x13a424482dd0389)) (q (w 0x110428c853f0352 0x24c0aa8067007e 0x5e032801f002e 0x35200fc01b0795) (w 0x19e0018007027e 0xe1c049c09d0449 0xe1c04e82488353 0x84e15a82948417))))))))) (q (q (q (q (q (q (q (q (w 0x134c18e832b0709 0xb2e16586ba8533 0x197c24f86d905fd 0x4ec00d80190d3a) (w 0x5c2f680650222 0xa54142867a85b7 0x17b434e806505de 0xe241c242dd802e)) (q (w 0xb7401f813708ba 0x146400b85ed00ca 0x1ada16ec0230a12 0x146c06e8241023e) (w 0x13d432d846508b6 0x165416e82a507ce 0x11040c783f707be 0x140c05780230a32))) (q (q (w 0x5c2c8835f00ca 0x16a40ae86cc81bb 0x14641d283af0b2a 0xe1208fc0650a06) (w 0xb7638786fb0802 0x1a4c19c8599023e 0x140c1af80dd0b2e 0x4f409f855d0a9a)) (q (w 0x17b434e803b00ca 0x37611d80170b22 0x15e208fc2130011 0x6a430d40dd81ba) (w 0x1a7409b813900e2 0x6a603280170bda 0xbac2d086570e89 0xfc40d480170d3a)))) (q (q (q (w 0x6240c785970d26 0x50406e8519002e 0x4e411241a980ca 0x31408f42ff80ca) (w 0x38c17f813b0196 0x76c240860d0482 0x1a7422082d90386 0x5c28485190bda)) (q (w 0x6a403280dd0046 0x19ec00e8226823f 0x1a7414a82ef026a 0x19406e80170bda) (w 0x1d2a08fc11f007e 0x116c0e0823d02aa 0xfdc1f384f50912 0x8c28485190882))) (q (q (w 0x165c15281a901ba 0x1a742f6811f0566 0x32c1964023802e 0x2206ec2270446) (w 0x37435c874f0126 0x1a741c28383056a 0x8c2c180650222 0xc72049c0170bda)) (q (w 0x7d415a84d30656 0x89c11180dd018a 0x88430b813a823f 0x47c35c824903e6) (w 0x44434e86190126 0x17b4011858300ca 0x2f40bf4093802e 0xacc1728597076a))))) (q (q (q (q (w 0x2740c48599070e 0x92412581db0bee 0x160c08885190076 0x24c2bc85ed0046) (w 0x1c430b806b007e 0x5c30c80650d3a 0xcb40a082da8077 0x13942ca8295056a)) (q (w 0x92412581db0312 0x15e401d813b0142 0x8c2c181110126 0x17b434e80650a12) (w 0x165200bc519002e 0x25c210402382ba 0x774128823c8077 0x9f4249406584b6))) (q (q (w 0x2f61fb843a8127 0x47e1f782c907e5 0x5fe02780590a69 0x5fc2b2804b0a75) (w 0x6a613982e282ff 0x71a128c2f70815 0x1642db427d890a 0xb6e0ae862485b3)) (q (w 0x1562011c0230af1 0xb962bf856501d2 0x11ea17fc6a90885 0x64e0c9831d889e) (w 0x7340e5802f0e19 0xcf612587730673 0xa9c35d84bb05c1 0x4ea1c0c44105ee)))) (q (q (q (w 0x1c6414443978212 0xeee1d783ca8513 0xaea1e2c3af078d 0xf261c382c700ea) (w 0x160a1ecc06f0275 0xc5c08143df8c66 0x1afc00e82d08803 0xe1c16382ba886b)) (q (w 0xe1e06683d88577 0x2418a83c902b1 0x68c0d08111070e 0x6760ce824a8793) (w 0xf662b882610af1 0x15ea22ec4270b1d 0xcc276445f874e 0x11c6212853088cb))) (q (q (w 0x11ee15382f709d5 0x15a423fc2630af1 0x120e0b781ce8903 0x59403144858486) (w 0x596009837880c7 0x5f410482c30521 0x10ec21c8405035e 0xe41f64209880e)) (q (w 0xdc08b429187de 0x1016153837486f3 0xf9221cc3f70a2d 0xa5c2d8448b831e) (w 0x181c0e242a18542 0x107c26c842e8923 0x125615982ea8927 0x127e1d385cb0a59)))))) (q (q (q (q (q (w 0xf6a12dc25b0af1 0xd7c2a644bb853e 0x22272c59109c3 0xd4c1128069013a) (w 0x13ae06785f9070e 0x7fa277c0310395 0x7fe1138223012a 0x2427ac0350671)) (q (w 0x89c04d850982d6 0x139406784eb06a6 0x96c12f856906b2 0x15a409f825d0ae2) (w 0x13bc0e744eb84be 0x142e31985f889df 0x2228bc0690c99 0x43409d4397872e))) (q (q (w 0xe0c329410d872e 0x3a42aa43978712 0xe661cc87468a33 0x17ba291c3a30e0d) (w 0xe8439c439d873a 0xe7612f839c8743 0x12d21d0c2630741 0x1d41bd44b58736)) (q (w 0x14c61d383bc86f7 0x40a2c7c155039d 0x166e1128009013a 0x14222d9c013044d) (w 0x142611282270132 0xf6a264c4410991 0x88a2dec3c70e32 0x73c12d82270c72)))) (q (q (q (w 0x126411c45c189de 0x142431b423988de 0x73401c8009018a 0xbdc2c5861f0d82) (w 0x17040b5825d0a7e 0x11be178814104b6 0xbbc2d085f90519 0x4ea24cc039006a)) (q (w 0x126400480c50a12 0x5ac0b68075039a 0x166a24cc25b0b82 0x12ba2cdc0c5000e) (w 0x166401583410606 0x198425f84cb0526 0x132427382c101b2 0x164413985bf077e))) (q (q (w 0x16a42ca854d0b16 0x20c12d84eb0882 0x5b40b581550b36 0x11bc09f825b0b82) (w 0x14242fc402b8932 0xc9c3144083819e 0xcfc14983410862 0x2b406c84cb0a1e)) (q (w 0x139c2d282c10146 0x9432084c90b7e 0x15342c5800904e6 0x13ac22085a90b2a) (w 0x4fc015846f02aa 0x17040b5849902da 0x20c12d40a384b6 0x24051859100d2))))) (q (q (q (q (w 0x96c2e0816b0056 0x9742b8825f0ad2 0x14fc17b858a8057 0xfbc08f84028107) (w 0x2b614483ca8147 0x36600182b70889 0x16642c983990b21 0x96e11b85c482d7)) (q (w 0x54a12ec2f90cb9 0x103c36e41eb83d6 0xa261e7843284bf 0xcf2105c1130415) (w 0x26c21142938346 0xbe6189841c8583 0x39607380e508a1 0x892073c2b909a5))) (q (q (w 0xc0e0fa871f0032 0x254193c1650011 0x103e00a85b28683 0x892219c1d70a69) (w 0x5a40f544418192 0x12920f5c225044e 0x11c421e446f8a3a 0x16e4256851b06e6)) (q (w 0x79410d43738a5e 0xd401c84ec8437 0x11c6074855a887b 0x164a24cc02b0d45) (w 0x11c2252c58b054e 0x63c2be447181f2 0xac22a44c98ae6 0x3bc07c855288ab)))) (q (q (q (w 0x139e075855689a7 0xac0e185e70739 0x104c22144eb8096 0x1426025839c8827) (w 0x22a275c18f09d5 0xac296408b8626 0x1276015849c8a3b 0x89229ac32d06a5)) (q (w 0x100a01dc1f70076 0x30400442d385a6 0x162a2a9c0bb0807 0x164098459b80b2) (w 0x10b6199842c8b67 0x15a22dfc4cb02d5 0xfdc24545c184ca 0x172e17b84d48b8b))) (q (q (w 0xfca2e7c0170b71 0x136c1d542b98572 0x17660b786fe8baf 0x111a2eec03f05d9) (w 0x13fc1f245e58d22 0x17ae159876c8bcf 0x11d22f6c059025d 0xad43a74475881e)) (q (w 0x17c615986ee8bdf 0x14722f9c0f5067d 0x4ea2fec3f70bce 0x136418d45ff81c6) (w 0xf841ba46078846 0xfc3ac43e1887e 0x185e05a833e8c17 0x86230cc1e50939))))))) (q (q (q (q (q (q (w 0x87a30dc23102ae 0x10ea30fc1c70252 0x17ca310c48b0e2e 0x55c22685f381e2) (w 0x19430f825302b6 0x125c24486e7047a 0x196015844308b6 0xbfa0adc0b10c2d)) (q (w 0xea211ec02b031e 0xafa129c44d08e6 0x113a15fc3c707ea 0xa5217fc05500a2) (w 0x113e1f98691006a 0x123c11184ef0681 0x1a9c1f4416d82da 0xe72111c3a70dca))) (q (q (w 0x58c0ff434180b2 0x554050822682c7 0x12340f441ff8262 0x123622c847c83d3) (w 0xba2043c08703d1 0x1cc0e841e984e2 0x123e025853280e7 0x23a299c0a90b65)) (q (w 0x1a241134617866e 0x57424881a88c4b 0x110c05086248923 0x76c24e46258b6e) (w 0x189602586248c53 0x1632255c0f30955 0x574298458d87ee 0x5ce0b985bc8c57)))) (q (q (q (w 0x11b40e2812f0865 0x13c0f0462d8912 0x7862c5853f0106 0x18c62bf80590ac5) (w 0x15742b480e90a45 0x712291c145027e 0x6d438a41ff83fe 0x12c29c46398eaa)) (q (w 0x17ec110827a8c87 0xc4c1d785bd0df2 0xd5c00e81028443 0x1d8c37b4103844e) (w 0x32437980088bf7 0xc2437082810e06 0xf0e1e183568c93 0x1d0c1aa464d844e))) (q (q (w 0x14f407c85388cb3 0x14f6098812d0096 0x1cd232cc2810cb1 0x17bc309465b856e) (w 0x174c25d87030e3a 0x16f414087310e86 0xb7615982dc8977 0xfcc36882d10c99)) (q (w 0x69c1258115006e 0x7cc11381710012 0xa041aa42d1844a 0x174e0d383f28b7b) (w 0x16431880f90b11 0x17be2e08131025a 0xd4c1ab829706d5 0x18c61e785ba86d7))))) (q (q (q (q (w 0x1922326c2810bb5 0x4ac11246498626 0xc0c095c249048e 0x1a9c0ed86208607) (w 0x16e4372823d0a36 0x2e605c81ec8c43 0x156a05ec4270179 0x14a20f6c6d30dbe)) (q (w 0x69c004455b87ee 0x54c01b86388cbf 0x5a400486910bf2 0x89411381ef02e2) (w 0x18e61d78661019e 0x195c004806b0e7d 0x33c081836b0d8e 0x240b880dc86d7))) (q (q (w 0x198e21385cc81bb 0xb4a332c06b01f5 0x33c11241b7836e 0x8fe015823e85a7) (w 0x12a2120c02b0481 0xac2fa44a98056 0x6a61cf81a88beb 0x14ca2d5c0950b55)) (q (w 0x98416d439f873e 0x14ce01586e685b7 0x147a16cc3a305b1 0xac29143a38056) (w 0x148e01586f48a3f 0x187a0f0c02b03c1 0x1704316461f84ca 0x86e015821a8c5b)))) (q (q (q (w 0x101230dc2610c35 0x9941cf439b8736 0xb6613282d8873f 0x922202c2610921) (w 0x12460fa8225026a 0x92a334c0390495 0x7cc20780090062 0x103e2fc80cf044a)) (q (w 0x4dc08884350a15 0x8940f9840f019e 0x54a207c0cf044e 0xfdc2cb41b5836a) (w 0x13143138710886b 0x165c14c865302d6 0x4f412581a70072 0x16642c8813f09c2))) (q (q (w 0x32c00481350142 0xf5c21d40c5818a 0x144431383910862 0x14ac372846f046a) (w 0x109c01582550daa 0x1f409187108197 0x140427d84610c4e 0x20c02784090a4a)) (q (w 0x6e42ce853f0b16 0x164a03ec3f7084e 0x162c17885970d9e 0x102c13883a7060a) (w 0xefc1de841704a2 0x14542d2852709fa 0x16a42ca84310a1e 0x3741ef819c8247)))))) (q (q (q (q (q (w 0x55409181eb02e2 0x89411381db03e6 0x5042ce853f018a 0x32c2c184270372) (w 0x15342c884e10b32 0x31609e855d027e 0x10ac214823704b9 0x10c421b84070816)) (q (w 0x78433584d48197 0xd1413885b10b2e 0x6e42ce80a10272 0xfdc31041238056) (w 0x17fa09ac02b04aa 0x76c004849d0d22 0xf1c112801d0cc2 0x4d42cb83af0b62))) (q (q (w 0x32c1e685a90246 0x14ac27e8511098e 0x160c01582550a3a 0x6e42ce80c50922) (w 0x50429f813d0aba 0x164409f84e10a9a 0x167402581fe818b 0x524065c1b90a7e)) (q (w 0x14418382788247 0x4c41a1834500aa 0x10c4054839f07aa 0x143c270854d0b9a) (w 0x131c221846d0b72 0x185423681230a56 0x1664213852d0886 0x3142e085910ad2)))) (q (q (q (w 0x1c44090843a8247 0x18142c1413587ee 0x15742da80e301d2 0x12c0a3853e82d7) (w 0x153405485b702d6 0x3142b485910b82 0x3a42c140a98246 0x1164112812f03ea)) (q (w 0x12c2db852f0142 0x5240a2853f0aba 0x3142e085690152 0x7dc1bc40a98246) (w 0x316211838306fe 0x14bc30a84590195 0x32e2e085690a5a 0x6a2091c5230b25))) (q (q (w 0x12a42c9416b85ee 0x16643318594833b 0x600081e68353 0x146c2cc80bd0b2d) (w 0x199c20b40bd8b72 0x16a40ed830104a2 0x162c1128103084e 0x33c278853f0b32)) (q (w 0x16a42e841038282 0x15020f3c599084e 0x12cc13b41eb83ae 0x1664091855c83ff) (w 0x58e0a781628247 0xd8c1b0865d0411 0x15a211bc237046a 0x4f42ce853f0c4a))))) (q (q (q (q (w 0x199403e4251828e 0x165c2ae859901ba 0x33c169814103e6 0x60c25d407d8b82) (w 0x60e398849b0cb2 0x15742c182550179 0x165c33281e0817b 0x50427880dd0b06)) (q (w 0x175212ec661019e 0x12641c48653054a 0x95407483f70b86 0x15742c185690b2e) (w 0x954074823e8533 0x14fc2ce85ca847f 0x164a169c5970b16 0x17d2183c4eb0c92))) (q (q (w 0x7842cb43798912 0x9ec2c941e18b06 0x8f41d181db01de 0x15742cb8255031e) (w 0xe0e2b883b10b06 0xc4c06284d70ded 0x9c40aa8640818b 0x30e0618355044e)) (q (w 0x103c1c8c0a90ae1 0x8de11b854c873f 0x32c31384fd0292 0x109c0d486e50a5a) (w 0x17042cc81e70b52 0xe7e1cf8571077f 0x37403e806b05a5 0x5c40f982d10a16)))) (q (q (q (w 0x50409e8227044a 0x17b42c5407d819e 0xed42cb8183026a 0x189c2978459084e) (w 0x197a06ec5990dca 0x76c18482470882 0x19cc39484150602 0x29407241358dca)) (q (w 0x162c02c82d9025e 0xe941d4818309ba 0x153406e83dd026a 0x51c0a484590aba) (w 0x17042b480cb0a5e 0xedc2cc842700fa 0x1f62b88391073e 0x1f603e81f50605))) (q (q (w 0x40a052c0c3046d 0xefc09180bd05ba 0x12b405483b304a2 0x189c221845b0a5e) (w 0x15c42c1802b0dca 0xfc2fc40bd80fa 0x48c0aa867b038a 0x1c9409e84f1044e)) (q (w 0x15c42c1802b019e 0x1b4c2f4823e8187 0x32c0a3855d01bb 0x147430a80c30ad2) (w 0x116c29784ad08b2 0xac37286270886 0x2a405e85710b06 0x67205ec07d0ae2)))))))) (q (q (q (q (q (q (q (w 0x8941b581db0626 0x33c0a0813f0cc2 0x30c06e85688187 0x2a412883830aba) (w 0x116c2978459017a 0x15c42c1802b0886 0x9c437e40c380fa 0x33e31c825c8197)) (q (w 0xa4431383f50ead 0x3240f6800908ce 0xd0206ec0a101a2 0x76c2c5823f0c1e) (w 0x194c06e82250cb2 0x15741d780c50b26 0x33c2b485830532 0x15c405480bd0186))) (q (q (w 0xc1c0f040c580fa 0x37629f85830b2e 0x55414884fd057d 0x4c4300800908d2) (w 0x32605080d10192 0x121c2c984590a11 0x5540b481c50442 0x3741d780c9044e)) (q (w 0x51c29f859d0096 0x2a40678569018a 0x1f42b885830056 0xcf203ec0c3017a) (w 0x4aa054c4750c5e 0x1f423a80a903e6 0x2f60fb84408153 0x10f40e6833908c9)))) (q (q (q (w 0x31602e84468187 0x54c05c80bf0011 0x165c14883ef0336 0xd6c10483f507ee) (w 0x6a40f3842709ca 0x16a40b183b30b32 0xac2dc851b09f2 0x111205cc5910b06)) (q (w 0x9cc2c5806d0376 0x2427781550c82 0x13942e640bf8b2a 0xee01d85df084a) (w 0xec23a80bf0b21 0x14ac271807d0172 0x2a42c185950056 0x109c1ac80a48077))) (q (q (w 0x16a42cc81a903ce 0x138c2dc851b09f2 0x160c2ca802b0a56 0x18f404140a58152) (w 0x17942cb843905e2 0x19041de8271074a 0x129205cc4ef02aa 0xe417883e70eba)) (q (w 0x7341fb84390312 0x31402e80c30b2e 0x1b9435380090172 0x2f423a852b09c6) (w 0x16a4015803b014a 0x2a403e85830b2a 0xec0b6807c8077 0x17617881e88077))))) (q (q (q (q (w 0xae203ec3350841 0x26416040a5834a 0x2a610385908133 0x2e615983310d9d) (w 0xdfa05ec2b30529 0x15fa05fc6db0562 0x30e2b28559047e 0x15f42aa84a70ae5)) (q (w 0x334038813a818b 0x33e16683ec8193 0xdca068c0cd0659 0x3bc00b802b0c52) (w 0x5c0ae827c81bb 0x37612a80dc81cb 0x40e2c983410ad1 0x48e2a0815d0a6d))) (q (q (w 0x4ae0f8819702a5 0xb6203ec32b00f9 0x4ac1244135814e 0x3fc1c3412b8496) (w 0x58e00b852a81ff 0x4c2096c0170259 0x5c0974131802e 0x4ce00b8132825f)) (q (w 0xdc20b6c01706e9 0x5c1a24171802e 0x66e00b8346832f 0xdda0cec0170685) (w 0x5c17041a9802e 0x78600b82e28377 0x18020f3c0170b6d 0x5c36a41e9802e)))) (q (q (q (w 0x7ce00b86d283e3 0x171a0fac0170dd5 0x5c22141f7802e 0x88600b86e4840f) (w 0x14b2112c0170a5d 0x5c2994227802e 0x91e00b85b4846f 0x1432128c0170a45)) (q (w 0x5c21c425d802e 0xa4600b849e84fb 0x14a214cc0170b99 0x5c23742b1802e) (w 0xafe00b849c8573 0xf82160c0170bf9 0x5c11e42cd802e 0xb4600b84d4847b))) (q (q (w 0x88a032c01700c9 0x5c2094223802e 0xb6e00b82da85a7 0xe8a16ec0170809) (w 0x5c31642e1802e 0xc0e00b861885c7 0x156a183c0170c61 0x5c0f64309802e)) (q (w 0xd0e00b853c83db 0x17ba1a2c0170b75 0x5c01d4347802e 0xd6e00b86e28077) (w 0x89200bc0170b65 0x132c0cb436b895a 0xdce00a817686e3 0xdd609686df09cd)))))) (q (q (q (q (q (w 0x4ba1bbc05f05d9 0xc54370437f81d2 0xe0e2368206862b 0x1c27a41338266) (w 0xe7e0a783da8723 0x1b3a1d1c18f046d 0x168a14bc29d052e 0xa7609385c103ae)) (q (w 0xf921a8c35105dd 0x6a21dfc16b09e6 0x12c09743c7899e 0xf8601f81e687af) (w 0x7b60f683750b01 0x3721bac4cb0449 0xdd40cd40dd871e 0x102e24b8206880b))) (q (q (w 0x1641128459025d 0xee61dc8220881f 0x89a209c4bd044d 0x13fc113441788ae) (w 0x7341b981ca8853 0xbb4155877486e7 0x1ca155c2fb05d6 0x8cc0fb407382de)) (q (w 0x105e15384168863 0xbce17a82f3095d 0xbd613983710449 0x1132158c4270561) (w 0xfa212bc25704b2 0x69c12542598852 0x10a60f2823686e3 0xc2a21bc60f047d)))) (q (q (q (w 0x66e0cb819b0646 0x15a21c1c3830739 0xacc227426384c6 0xac053835a873b) (w 0x110602581e88873 0x1daa221c6470b29 0x5242a74445858a 0xd6e015835a889f)) (q (w 0x110629f859d0881 0x4ca0f0c2f703c1 0x73a099c12704c6 0xac2c14457803a) (w 0x65e057819688c3 0xc9e2d5864f064d 0x2422b829306a1 0x4ec31a81110212))) (q (q (w 0x15a42308075064e 0x9842b843278b16 0x11fc01d8579064e 0xb1417643278076) (w 0x7a42b442c585de 0x10dc0f941e98b3a 0x115e0258568886f 0xec2232c5ab0275)) (q (w 0xf0e13d83130786 0x178a00bc265002d 0xac1bf446984c2 0x2fe31f80be86ff) (w 0xc9a237c47b064d 0x9941a143818702 0xd0e093834684cb 0x1642072c26101c9))))) (q (q (q (q (w 0xbec343434788fa 0xc32684b688eb 0x128c24d82430502 0x16843a282ea88f7) (w 0x14fc2ce803c85d7 0x164c06e855c807b 0x104c0b5447f8b06 0xbc01983308827)) (q (w 0xcc601d84808067 0x153411980a703e9 0x15fa243c5790ad2 0x12462b2858901f2) (w 0x15e42a684390b05 0x108a21cc5690b26 0x91a0fcc31703f2 0x12662bc854d014e))) (q (q (w 0x162c2cb8435082d 0x80c043449d8b26 0x127e10f821d0407 0x6ea253c2890ad5) (w 0x166c2b444a98106 0xfb40da83f2895f 0xd8c11a825a836b 0x75c16e423586c2)) (q (w 0xdac1cd425b809e 0xd8615381ba85bb 0x160407584d30aad 0x63c17040eb88e2) (w 0xdae075824686c7 0x2621f6c0050801 0x12dc38c43f3875e 0x10061d7827f0542)))) (q (q (q (w 0xc3c26c87630a69 0x117e22f857c88e3 0x9ba259c18f08d1 0x1da214bc733052e) (w 0xa8413744bb856e 0x110c36e42a18ece 0x109c25344c58b2e 0x133e2df8224894f)) (q (w 0x1412269c4cb0339 0x19bc37b44d58026 0x1bb226cc0990632 0x6400f44e18bf6) (w 0xa8c0c283da803f 0xa8e1ac8306830b 0x17d423482ff0bad 0x3941d544e7831e))) (q (q (w 0x11340a5847305fe 0x171427381d303aa 0x13c1b042ff831e 0xc5c06386e0809f) (w 0x1934038806b0012 0x42c063807688e7 0xf6203bc3130516 0x4dc3b244e78076)) (q (w 0x160c19884eb8d36 0x5b2278c4e70056 0x13340c981710112 0x6b427c80490086) (w 0xb2c35d838108de 0x165c21a853f054e 0x13c427381b90056 0x20c1b6813d0ca6))))))) (q (q (q (q (q (q (w 0xcc419382d50282 0xd8430583e68087 0x20c27384bd09fe 0xfdc15382d50282) (w 0x36a024c331064e 0x95c19f80ab0042 0x10fc04480ed023a 0x1344290839b02e2)) (q (w 0x10c0ec804908c6 0xfdc29f855d0af2 0x13c41938597054e 0xec09e86530282) (w 0x15e2010c36d0662 0xec01080438a06 0x4fc2a640218662 0x162a010c0210662))) (q (q (w 0x17ca024c59705ba 0xac098812d008a 0x87413886108157 0x91c04281a881b7) (w 0x21611284ad01e6 0x3b600c80130bc1 0x65a08ec2330439 0xe41a8416d86be)) (q (w 0x95415c419385de 0xfec0c683e4832f 0x76612a82be831b 0x19212bc3bb0b31) (w 0x78c17f4065831e 0x122427f81e503ba 0xa9e103822700ca 0x162a13dc27b0b31)))) (q (q (q (w 0x16542bc853f04b6 0x190a12dc0830ae2 0x123c12381e701d2 0x2bc2c842b983ce) (w 0xb2e2118598857f 0x166216ec30109a5 0x107c2cc42ff8926 0xaec04e86aa8663)) (q (w 0xd7e2d68598867f 0x1dc21b0c3ed0b31 0x51c2ac43818132 0xc4e18985988737) (w 0x16620f7c1ef0b31 0x10842cc43bb883a 0xebe1d7859887db 0xed21fdc5f70b31))) (q (q (w 0x106c2cc43b5881a 0x7f620681fc8837 0x1662187c30f0b31 0xc642cc43118622) (w 0xc5e18b85988633 0xeca20ec4ed0b31 0x19bc2cc43b3881a 0x108637c8598883f)) (q (w 0x1662211c40d0e25 0x135c2cc443f8b62 0x11be38a859888c7 0x1662247c74d0b31) (w 0xa2c2cc44938ec6 0x83610685988517 0x1662266c7710b31 0x10f42cc42f985f2))))) (q (q (q (q (w 0x134630e8598887b 0x1662045c08b0b31 0x1d542cc44d78c0e 0x13b6206872689cf) (w 0x16620c1c40d0305 0x17542cc40998132 0x4ae095859889e3 0x166206ec0dd0b31)) (q (w 0x103422e44f38e92 0xf161e2859888bb 0xc7a216c40d0859 0xf0c2cc431f881a) (w 0x11fe23f85988787 0x16620fcc1f90b31 0x1dc2cc44018802 0xfce1f9859880ef))) (q (q (w 0x1662150c2a10b31 0x11c42cc447388e6 0x1386270859888e3 0x1662206c40d099d) (w 0x1f42cc44cf89b2 0xe061c0859880fb 0x89a26cc07501f5 0x129425484bd0042)) (q (w 0xd7a27ac58b0b26 0xf7c0c484ff04be 0x12d420b82270b06 0x10d4252825d0612) (w 0x842c580050b2e 0x94423f425d8b26 0x18ec30685830236 0x164c01082210c4e)))) (q (q (q (w 0x94609e811b8aba 0x12212fc5170011 0xf4c07185e10ca6 0x5bc1c3806f01fe) (w 0x164c010825104be 0x3fe03784828093 0x73c00e82a30e41 0x4442c1802b0a06)) (q (w 0x165401d8579070e 0x88207fc06f01fe 0x12940d4863b0042 0x44407185930b2e) (w 0x97e010859284a3 0xa0e001828306f5 0x14390831f0d7d 0x94200ec01d0222))) (q (q (w 0x91400e82cb0602 0x140b783b10672 0x73c1c381110506 0x92a00ec29300de) (w 0x15da128c4cd0c5e 0x7412840218042 0x165c25284c484a3 0x18da141c22709fe)) (q (w 0x92a151c01d05fa 0x97c14142fd8792 0x94414982a305fa 0x157412e80488507) (w 0xa0c0c182fd0ca6 0xa4c09e8251076a 0x42400e82288093 0xc4c15d401d8092)))))) (q (q (q (q (w 0x95416682408093 0x111a114c0ef071e 0x10f40e8424180d2 0x1a0c10e821b02aa) (w 0x5660ac8009021e 0x94611383a70bcd 0x15ca12ec3cf0a61 0xa0e2c385850c56)) (q (w 0xe62151c1e50745 0x76c1f642cd86ea 0xb6e02582da85fb 0xb2a16fc0c705bd) (w 0x83c30b809f0122 0x2540454091866e 0x256145827b0132 0x127204cc42505f9))) (q (q (w 0x114c2a6409f84be 0x861308020841f 0xee2130c23303e1 0xb3421381f1042a) (w 0xa2e2a3854b060a 0x11920d1c1a30769 0xb2e08487730392 0x1ce03981a30bb1)) (q (w 0x1192033c0670c69 0x19c03980090212 0x352033c0750076 0x73c0b7810d0596) (w 0xed2039c13f0076 0x72408040d589d6 0x1cc03780d5015a 0xfdc128406780ce)))) (q (q (w 0x2b60eb82da80e7 0xba206ac2fb06ed 0x79a080c05f05f6 0x3e41e3410d8096) (w 0x17740f341a38dbe 0x131c272819c8597 0xb54193859102c6 0x9ba166c3010142)) (w 0xb141da86d90622 0x4c1e5868f09aa 0x58b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(11,1288072927291629590),(14,118210050777247),(15,127008760848519),(16,119858981756975),(17,126456051392551),(21,516155),(25,986403230782185611),(29,183),(30,91280319496403934826061862),(33,12215115833),(36,70730241089747271422132338),(39,100949253950924861789822993),(45,128108541436054),(46,932356183070220359),(49,96218610016391),(50,3947868974391784497183),(51,8523359635190152683635),(57,517972787932413994),(59,571996610539296194023231053938),(62,121510330515570),(63,11409768506),(65,13825605713),(66,409868252181946387),(67,34456525915544701768908806),(69,986406526230118514),(71,116560246309013),(72,1103506163989913714),(73,1040450824827379878),(74,8338914727845095194738),(76,115456573587507),(79,128657491869738),(81,129207784276138),(82,1058470171944280203),(84,69521315229569458805719126),(85,14352854951277132693521),(86,463901001343295505),(92,8670956116774760267930),(94,1058466322848104590),(95,1053963273782313099),(97,94908277736063161128828978),(98,777497073694674804761036185626),(100,968387730009702535),(101,196825936879714),(103,1058470171273437386),(104,968372336846889098),(106,954876933744763019),(108,8671005660219421343883),(109,767592950577188970645565136918),(110,62678270173213),(114,463901001343385614),(115,1058466323049701515),(117,8043618172539943247899),(118,1058448728514551943),(125,1040449725315334286),(126,986402131471908998),(127,986406527639478407),(128,7822351843439678726283),(129,10552519481747350970415),(131,66196326350660617758793871),(134,279249017500778513),(141,14631256220),(142,11437260579115939078166),(143,129207784546474),(145,8486322008206566809616),(149,842269348861263986),(150,1288063580369010710),(151,1288063580369010702),(152,1288063580368977934),(153,247715023680618510),(154,355814610286403609),(165,222104838832168),(172,421986526959499698625505087693423571828791),(173,1751930493697449994),(177,3440702),(178,11745288327),(179,8523206506205483950226),(181,12322888959833657188366),(182,1540278906014588953),(184,1558296054712647754),(185,8523413675636835025030),(186,118207567044679),(191,927828394320977935),(193,1040455773166624883),(194,1908873),(198,1630361895557357613),(201,8634058125027579355278),(203,517964538843717661),(205,846853145309220564801958363154),(206,1540279456911474710),(209,3357676757270472679446),(212,1558295504352788506),(216,1058470171944501402),(217,124523344187269095199424524),(218,1058470170803470504),(219,1941645),(221,1504246261309063182),(236,32438948700186),(240,1504245710948802574),(243,34086941016078),(244,52594102972907848732950542),(245,1035907085977919535),(246,86446239720617420114878486),(247,100617462112370),(248,63227824685112),(249,1288061931101593622),(250,279253966913945622),(251,63777580499000),(252,1017931725836279922),(254,819754100241612915),(255,15052930516600733884422),(257,34456525938062699905761286),(259,3539006),(260,940945655312424625848357388345),(261,120410080764051),(262,1017933926738862194),(263,1693437030493249592),(265,986402128183541899),(269,11437499272096421175318),(272,3407934),(273,4243233078743140909098),(274,3506238),(275,3473470),(276,114860719424477891580616733),(282,400862152103395353),(283,32438948806682),(284,2103172047373022330904),(286,481918149437308975),(287,1414162721943052317),(288,129204361617547),(289,127008760782983),(291,34086941048854),(296,4243237584543737692202),(297,3911169165217732329512),(299,1058472919313989746),(300,481939041164967978),(301,8486430115496868315223),(302,1612351895698726950),(303,1785919),(304,517962339820429337),(305,10603716663),(306,86446239720610822038478870),(307,222656742391880),(309,8338874179505261527154),(316,30830486416546749686562822),(317,1017933926738837618),(318,58830852063294),(321,7261682063565781206096727329161263),(324,206715971493944),(325,539796868861546426232669192216),(328,4243233078742872473638),(329,15772115119),(330,986402131404865678),(331,1058466323519627468),(332,63778587344958),(334,1360112928807968785),(336,1058472920589369458),(337,4243233054552609906714),(339,3947882487390025408543),(341,8523382166934332252302),(342,1058459725644046478),(343,1058466873409683661),(344,63229167108158),(348,56220806644783688360124438),(349,8634062630277010899082),(351,117651435364375),(352,58830449238058),(354,571994494623927941041799487623),(355,120410617782426),(357,7674777888641851318294),(358,963886332626796695),(359,1040450275608436886),(360,58829241303088),(361,279249568330498086),(364,43433863667734),(366,1932160244524965910),(367,118208171532426),(368,32989308600346),(369,130872049792955087795208206),(370,7600896314770914394139),(373,1067469673812541582),(377,224306009874511),(378,3800425643785434152982),(380,1099002568590942322),(381,116562259992721),(383,124256894992498),(385,517946946456313882),(387,56630754918456),(388,63778855813182),(391,118211795902578),(392,120410819158130),(393,120410953375858),(394,8523382168583599734931),(395,118211661160562),(396,120410684416114),(398,164378196393990),(399,981904029939548275),(403,639039),(406,98416425255046),(408,134155586650226),(413,10201014327),(414,12550791338),(415,4746626127258277433900390650372234),(416,10551947481162623344671),(417,86446239810705904330072086),(418,57180510732344),(419,1288147144863375386),(420,977399330801049742),(424,8634058125027579117706),(429,50031738740758),(432,8486470661086043594866),(433,481918149437284378),(435,119311441690777),(436,14564376781),(437,65893320069447217167196182),(440,129205166882955),(441,1035927981598785704),(443,936862535235281035),(444,15975362285431414972430),(447,1288061931101593614),(448,124257364500594),(449,409861654910853134),(456,11745321099),(457,1044962121573064870),(458,121510733349021),(459,115459191160925),(461,113259429085212),(462,1058470171944542347),(463,15638003893),(464,1288077325875011598),(465,481917599077490714),(471,129208120270962),(473,15436898419),(474,15705333875),(477,134155586912370),(479,2190765187496243285936880981516302),(481,70730241089731879131857010),(482,1058473471284396146),(491,10551816859179364335633),(492,12215238719),(496,78619242389526),(502,134154512908402),(505,1058472916428152946),(509,842271545871089778),(512,8671010164368401842290),(513,968358042658816138),(514,391858252256100374),(517,2547774),(518,8043744249685446475798),(519,355818458577100826),(521,3800421135786619052046),(525,124808731189362),(526,986406529451376754),(527,1017933926604423282),(528,1058472920253874290),(529,8043753311868605218931),(532,517946396431958042),(534,16443449459),(536,522465939447799833),(537,711647909250457630),(538,1917037),(539,265739867886166038),(540,981886985563259032),(542,986406527370879090),(543,1058473471284658290),(544,6420115481838338957334),(545,128658296430691),(546,129206643695786),(548,216055242899462),(549,218254266155014),(550,213308745809960),(551,126453568815128),(552,224851335921670),(554,11437499272096421175334),(555,86864572850191),(556,3514655),(557,3547451),(558,113257550340174),(559,8634112154473641828406),(560,1523775),(561,124259646742642),(564,11142297321521979711530),(565,113811198918815),(566,3547423),(567,1062978720179503218),(568,8338896712343852466290),(569,69823472938063306794721394),(570,968390482009923719),(573,69823804979456633566838958),(574,1288077325875011610),(576,12215107647),(578,127008761045127),(579,819742003801079858),(580,3547439),(581,13355929156955920621615),(582,1932092072588992538),(583,1058472919448469618),(584,8043708259925788049435),(585,124259378307186),(586,1058466322915647630),(587,3547447),(588,819738699226144794),(589,1040455773166624934),(591,51509897184882402690535419521808809990),(592,1657403834890846255),(593,69823804979453883109982342),(594,119860592730187),(595,13872987458213014601758),(596,12323352861931358208014),(597,225330477396380492665574211590),(598,3514715),(599,113260301246479),(601,91277847448039477437923375),(603,972895730300936330),(605,1058459725174530187),(606,3481935),(607,3514703),(608,3187027),(609,186368428949510),(612,8633913996085943459883),(613,3514711),(615,124259511984242),(616,986407080079573106),(617,1932092624492707862),(618,114363102060679),(619,8338910223695174844530),(620,8523364149784896331926),(623,17833685210871661313736710),(624,1017931727379685490),(625,3449191),(626,14362542169),(627,1058472919582457970),(630,842273197957398643),(631,11745411211),(632,990912328974811250),(633,842257801975742578),(634,981897978128982030),(635,8634058125577939419334),(641,10670776375),(643,3449203),(649,1040449725315760270),(651,102816082550923),(652,6715317436811363737627),(655,1288113611369570321),(681,118207768879242),(695,6715398548333900587023),(710,128656685768782),(711,11745214503),(718,11678122033),(719,14832836817),(723,932353984919879819),(724,1884265),(725,12550594707),(727,102260688543771),(734,1040450275608486038),(740,3481959),(743,3383358),(745,1058470170803527819),(749,977397681265098894),(757,1058466873409659027),(760,1058466322915647623),(769,1253404),(772,3449143),(777,1040449725382910154),(778,3481903),(781,1396146124410445865),(783,6288294709540321106910483858055195),(785,83022926962826),(787,3416445),(789,108203104088588605979025455),(791,842269349062525062),(793,102815008776326),(800,196819494158374),(802,8633787858466026315806),(805,119857236664347),(807,113812004266123),(808,977394931881607310),(809,14631010397),(810,15906513068),(811,14295900304),(812,1040455773166624918),(813,1058459725174284427),(820,111612980838539),(824,1918659564040838266886),(826,203417369329714),(831,711652307833905182),(833,87421510336535),(834,13208332681418425950255),(837,129207784136843),(839,1058466322848465038),(844,96218408665131),(851,3416427),(858,11437733460926311882774),(865,118211594494102),(867,968389382498336903),(871,1058466322915647686),(876,127007620407462),(878,199018786078794),(880,1040449725517127830),(887,114363102478471),(888,932356186828890247),(893,129207784677578),(896,208923651702844),(897,1040450275608510671),(898,1612380482799722594),(901,129207784538314),(903,1058470171944542412),(904,208914927673436),(913,8560329705972183711912),(919,120409073991839),(925,127006881923177),(935,116009685147786),(936,102816082509963),(941,968387729405624455),(943,1842004685268148230),(944,1824007878944710662),(948,932356186829086859),(950,120960977551507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x68e2c981a30b05 0xc0416a83270809 0xd3c050859104e2 0x12c0b2857085b7) (w 0x15a429f80a103ce 0x25c06b82d5064e 0x79403f42e98076 0x88c1d381890832)) (q (w 0x141c2bc85970b2a 0xba417d831102c6 0x1a3c18082d5064e 0xbbc1be82a509aa) (w 0x25c06b80130036 0x6c00c82c50076 0x1fe01d809701ae 0xd741c680f70955))) (q (q (w 0x12b40ce81710352 0x2842c982250996 0xbbc15285690b22 0x2c18082d5064e) (w 0xc6c19080130036 0xec04b80d700fe 0x11d41bb80088037 0xc3c1a7809705f6)) (q (w 0x79c219407f8036 0xfd42e784f90812 0xb9c2b882f107e2 0x2415b806d0062) (w 0x28401f82d5064e 0xd3c060807f012e 0xadc00440d78036 0x25c06080d705de)))) (q (q (q (w 0x110206bc01b069e 0x15c405085690046 0xd3c00c825700fe 0x25c01d80d701a6) (w 0x3b421c407f8036 0xec06b80d300fe 0x195c165407f812e 0x15a421182d5064e)) (q (w 0xd2c1a7807f0142 0x25c20140d78036 0x49407541718036 0x7f412380e3049a) (w 0xfbc05181b702a2 0x2840d140eb8766 0x74c0ef814a824b 0x11a43b0861f03aa))) (q (q (w 0x125c2c985790046 0x15c410382470912 0xb54193812501da 0x6242ca800b0142) (w 0x28416a832701d6 0xd2c211832b065e 0xd3c00982ef054a 0xec0b880d30ad2)) (q (w 0xc0400d807f012e 0x91c071824a8017 0x28416a83270346 0x15a4005849b07d6) (w 0xbbc152874f0602 0xec0b880d30026 0x196c00d834f012e 0x2e00d834f01ae))))) (q (q (q (q (w 0x15c436c815503d1 0xe7425d80330766 0x24367868f007e 0x1a3c367801305f6) (w 0x2840058313061a 0x2e00d834f012e 0xbbc019c0970c45 0x150a03fc01b069e)) (q (w 0x58c27180ad04ba 0x4342a040d782ba 0x35c2b781e681d7 0x128c2b480d781d6) (w 0xc08087690ae2 0x28416a832700fe 0xed4186834f0076 0x1fe005801b0626))) (q (q (w 0x35e05080d70ae1 0x1a9c2cb869907d1 0xed424d84430442 0xcc06b82d5064e) (w 0x126c15282d5064e 0xed403f82b50e9e 0x6c189803b0016 0xbec01982ec81af)) (q (w 0xad4186834f01ae 0x158a019c01b00fe 0xfa40f281890496 0x191428386a70832) (w 0x15b42b581630442 0x1d3c24d80330ac2 0x1fc152837d056a 0xb541938313076a)))) (q (q (q (w 0x2c00d803b0602 0x2400983508067 0x6c019834f012e 0x64c0e840138016) (w 0x35e0c981cc80ff 0x643a884a302f1 0xbbc01b814306d6 0x34c27b865700be)) (q (w 0xb5419384b70032 0x25c2b4803b0142 0x108c136800b076a 0xcc00d834b069e) (w 0x1fe036807e8033 0xc9c132814303d9 0x15c4112845905aa 0xc9c00180d300fe))) (q (q (w 0x25c2b480a105aa 0x6c00c8033069e 0x2200cc03b0016 0x25c00c82bd0de2) (w 0xd2c1a7842304da 0x66005801b0066 0xc9c12380e30cd1 0x79c01f82ef05aa)) (q (w 0x6400982d5064e 0x15a400d834f0142 0x154091849e8027 0x193c2b8856f0096) (w 0x8ec01282d5064e 0x81c12381e7092e 0x93a00cc2d5064e 0x1b401884a30836)))))) (q (q (q (q (q (w 0x19a4177407f8006 0xbc2d3407f80fe 0x28406a801900fe 0xd3c009830f0ad2) (w 0xb2a00cc03b0036 0x1fe05082d5064e 0xfc13280d70ae1 0xc9c11281e708b2)) (q (w 0x1fc18782fb05aa 0x2c01980a10032 0x6c1a780130ad2 0x79c01f83508027) (w 0xd3c05082d5064e 0x4c2b4800b0066 0x25c07e400b8036 0x2a009c00b019a))) (q (q (w 0x3bc0d4401985be 0x12b42c9855d0b06 0xe409e824b044a 0xb541938019006e) (w 0xb3400982a50602 0x4e005813f0016 0x16542c181d70965 0x12242bc85970a7e)) (q (w 0x4e41774019840e 0x2e005801305b6 0x4e1a683650bb5 0x8414582610af1) (w 0x86057811c8037 0x13bc01886830d69 0xaea019c1ab0722 0x115400484f50632)))) (q (q (q (w 0x5bc01f8069026e 0x11ac0e6837302aa 0x58c30481410396 0xac2cb803b0af2) (w 0x42c08d407f829a 0x7240b3821d0d06 0x160c09e802b02aa 0xb0204bc03b0af2)) (q (w 0x78413883cb074a 0x162c04b81cf007e 0x89425f81410a7e 0x160c01581630c12) (w 0x13642c840978312 0x55410e80a1015e 0x153404b8075039e 0x15e40b18609027e))) (q (q (w 0x25e2c1802b0076 0x8740b2875b057d 0x1d40e7815502ee 0x4641e1859081a7) (w 0x59434180af03b6 0x87422a8219000a 0xac0aa81c902ee 0x5ac0548008800b)) (q (w 0xfc037813909ea 0x34c2c58005039e 0x1fc0cc80970b2a 0x14fc09f854d027a) (w 0x182411284bf0282 0x165c01d857902c6 0x5340a885830056 0x129420e8590800b))))) (q (q (q (q (w 0x115425480af054a 0x162c01f8137043a 0x72c23581cd02aa 0x12fc30480050066) (w 0x5042a6822502c6 0x15e42c1802b027e 0x562002c5970076 0x160c114859301fe)) (q (w 0x1d401d8579003a 0x872015c2d5064e 0xac2c880af0b1e 0x12b4304845b0a36) (w 0x8940b182070b9e 0x4f42ae803b0af2 0xc9c03a813f0a9a 0x4ea015c59705aa))) (q (q (w 0x62404f82bb0e9e 0x27a019c1cd0a2e 0x73401981890222 0xce00281cf0056) (w 0xf342ca80db03c1 0x9f420984bf0c12 0x14fc2cb822502c6 0x110c1df40758b16)) (q (w 0xc640c480670b2a 0x1d412f82bb067e 0x1400e8591015e 0x15e42cb8083086a) (w 0x14fc09f854d0076 0xfc015858b0282 0x1a40378009026e 0xec02140058066)))) (q (q (q (w 0xf840e84005800a 0x4bc071812a803b 0x162c04182d700c6 0xe0415280090dde) (w 0x1a9c03983e705e2 0x6240d0827d08b2 0x16a421a82250442 0x98c1d88595067a)) (q (w 0x142b4803b0af2 0x19641a3402b8b2e 0xac42c9809f06de 0x18bc2d583810416) (w 0xf9c1d282a5090a 0x88422c86a707ca 0xcf421a8189044a 0x15a401d857904c6))) (q (q (w 0xae0158597000a 0x162c29f804d0951 0x73c0aa80208067 0xfc2ae81450a9a) (w 0x91c0f3860901d2 0x98c2c880b702c6 0x160c2b4803b0af2 0xf8a021c0050056)) (q (w 0x25415283a5086a 0x1362cb803b083a 0x58422683a70319 0x86c10f822f0456) (w 0x112423b804d03ca 0x153429f80ab008a 0x164c2ae8145028e 0x7cc07180f501e2))))))) (q (q (q (q (q (q (w 0x15e4123835b03ce 0x89422c85830076 0x88435381630c12 0x7940ec40458b2e) (w 0x8a42c9404d8b06 0x3ec1d8804d012a 0x1574074837f007e 0x284053854d028a)) (q (w 0x12b422d851b008a 0x89410385cf08b2 0x160c2cb803b0af2 0xec2bc82630372) (w 0x10c002802b0ad2 0x52428f853e809b 0x11422c80a70a9a 0x160c01d8579044a))) (q (q (w 0xac021804d0b16 0xec2bc82630372 0x1262015c0050ad2 0x51c0a4855d01d2) (w 0x130c18540438076 0xbd420283230112 0x91c013805704e6 0x2c2de404583ce)) (q (w 0x124c23d400b8e06 0x184a026c3af0016 0x1c8a031c00b0b3e 0x19e1d7814f03de) (w 0x19c0da816903f5 0x4ba033c3af078a 0x17c2034c05301ee 0x1be38782b3019e)))) (q (q (q (w 0x45a030c0610275 0x152203ac3850eda 0x22629d807f8292 0x25e13782a1059d) (w 0xc1438401091d 0xc5c23884208153 0x19a055c3af000e 0x5ca033c1fb073e)) (q (w 0x69403382ff029e 0x25c134811f0592 0x241d7826b061e 0xd4a033c0a90156) (w 0x25e1508097061e 0x2416485d300cd 0x2a40558097075e 0x2401c846f0076))) (q (q (w 0x25c08f80a90156 0x28407d4039875e 0xa4c00240678b22 0xec1ec803b0902) (w 0x133c2428008800b 0x118204bc3af014a 0x2962058005800a 0x1164055c0050449)) (q (w 0x34e0028206819f 0x92a06ac0050b9d 0xde0d384e7006e 0x76c313870107d9) (w 0x2dc0f9843708ce 0x140fa40d784aa 0x3ae00281e681b7 0x82076c0c70071))))) (q (q (q (q (w 0x91a077c00502ba 0x140e240f7800a 0x3fe00281c281fb 0x71a085c0050381) (w 0x14096410d800a 0x4660028130822f 0x87208dc005025d 0x1410f411d800a)) (q (w 0x48e00281f0823f 0x58a092c00503ed 0x14110412b800a 0x4be0028226825b) (w 0xa62098c0050521 0x141684137800a 0x50e00282d28273 0xc220a5c005060d))) (q (q (w 0x141a2414f800a 0x58e00282b082b3 0xf20b2c00504b1 0x14218403d800a) (w 0x5a6002848682cf 0xf5a0b5c0050705 0x14206416f800a 0x216002808482e3)) (q (w 0xae20b9c005054d 0x142074177800a 0x1ce0028072831b 0x10120c9c005032d) (w 0x1400c4197800a 0x66600282508033 0x72010c0050041 0x14021401d800a)))) (q (q (q (w 0x11600280448087 0x15c2002c00500d1 0x26406d406985b2 0x2dc0cb4099824a) (w 0x1b41c88294824b 0x12c1d0406d856a 0x62025c53f0ad2 0xe74018805f0496)) (q (w 0x10741c280630766 0x1b42b88213056a 0x2dc07540198076 0x1644109803f0af2) (w 0x1ac2b4803b0032 0x54432a40198426 0xbac278807d03f6 0xfc424a80d90766))) (q (q (w 0xec15a8007073a 0x6408a802f006a 0x150c15185388063 0x116408d816f0ade) (w 0x46a02fc5710156 0x1f622c80b70ade 0x2542c880ab02ee 0x414071803b00be)) (q (w 0xc41d88019022a 0x20202fc06d0ae2 0xbec080828d0536 0xc04a826b0622) (w 0xb401782b5000e 0x45401883b100be 0xaa2001c03b0032 0x122c0b284b907f2)))))) (q (q (q (q (q (w 0x15f4264857308a2 0x1a9c05b80b308be 0x38c0624007825a 0x454069845b020a) (w 0x15c4018803b0032 0x7fc098402d80da 0xa0c0ae845107a2 0x1542040c2a30b0a)) (q (w 0x2c405380810292 0x46c0068007005a 0x4ac07b845909c6 0xb5402f80030156) (w 0x15c4071802506da 0x6408a803100da 0x340cd40038076 0x113426f84c104ea))) (q (q (w 0x6bc26581d50b22 0x50c04a820503c6 0x8dc1b180ab01ca 0x158c0c7815d0546) (w 0xdb42b0856d0ad6 0x9401880030762 0x38c03685710076 0xe00c810f022a)) (q (w 0x1e00c810f0ad1 0xaac055807d01ed 0x144c2c880e300da 0x6401782b50006) (w 0x157a012c0070076 0x160c1d1857d01ae 0xe2419a83ed03b6 0x15c40128311017e)))) (q (q (q (w 0x45408280e300da 0xec01785130b22 0xd415a84e7000e 0xb82012c0030032) (w 0x13242aa857304aa 0x79421b402d8ae2 0x41405b855d0b06 0x16440128007022a)) (q (w 0x6401782b50a26 0xe01d85790006 0x1e00185eb0011 0x190200cc1f90129) (w 0x134a012c14b02ea 0x59c06d80ab0822 0x1522017c233015e 0xebc13540318466))) (q (q (w 0x17e0a28558806b 0x12c2036c18d0ae1 0x10b4108407d8892 0x94050811c8103) (w 0x94c20a402582ba 0x4c00540b38c36 0x9fc137401381f6 0x160c1bc80d2818b)) (q (w 0xc7c1ab40d78b2e 0x2ec1b040d986aa 0xd541a483568177 0x41606086c68203) (w 0x3da087c0570ebd 0x5ec08540f381e6 0xb7404c410b82fa 0x45611980af0156))))) (q (q (q (q (w 0x164a0bac2930ae1 0x3d409941778b5e 0x58423b844900a6 0x79410d811f0462) (w 0xbca029c0d3092e 0xe42c840f588a2 0x113201cc0a1016e 0xc740ca413382b6)) (q (w 0xc441f9803482b7 0x15c201ac3af083e 0x2d408c406580ca 0x3ac08780f682c3) (w 0x2d40588450821f 0x15c0b0410f821e 0x5861ad859280af 0xac2b8417b8b06))) (q (q (w 0xe4093810302fb 0x5ec2c580ab08b2 0x40e01d85790b06 0x1244078800f00a5) (w 0x3ac07b8343023e 0x18240558459024e 0xaa007c1e50256 0xd042b8819507ba)) (q (w 0xc0c0d680ab08b2 0x5ac014844b08f2 0x3e421480b1016a 0xedc00785930b16) (w 0x15e2007c5830206 0x3e00781038076 0xabc01580650b2d 0xd4c361839506ce)))) (q (q (q (w 0x19d411f83010aba 0x28405b859103ca 0x3c402940658b06 0x15c03280f7002e) (w 0x5a422c850708b6 0x794055812b01a6 0xedc093803b0b06 0xc340624017801e)) (q (w 0x30a029c35306aa 0x116c2bf81e5028a 0x49c053854901a6 0x5140184057802e) (w 0x15c07b80db05ca 0x49c00b857f03ca 0xe4015806c802f 0x5c007808b01c6))) (q (q (w 0x162c05080b70b22 0xe604b802a8063 0xc400b8069001e 0x46a007c1030b16) (w 0xfc055845902ee 0x2dc2c880a101f6 0x5340834017801e 0x2e40318075088a)) (q (w 0xacc367829707b6 0x541da83930126 0xc18a80090486 0x2c14080fb002e) (w 0x49c05080b70b22 0x180c0b44015801e 0xec2c181e501d2 0x40c00a80f7024e)))))))) (q (q (q (q (q (q (q (w 0xeac0c78164802b 0x2f415284dd0b2e 0x15407182950ebe 0x33c1d0847d007e) (w 0x3c1db80390ae2 0x160c2c880150206 0x154c19d8098802f 0x2c1ac80030206)) (q (w 0x5418986e10142 0x56200ac017001e 0x58200bc1550e76 0x40c2c880b7002a) (w 0x5ac2c940318b06 0x5ec05080fb007e 0x160c00780150062 0x561b38052801f))) (q (q (w 0xb2018c3690541 0xa7429b81470a32 0x12242b88597031e 0x165a016c03b01a6) (w 0xac016857102e6 0xe60078594805b 0x57c07580110c81 0x4609584e3016a)) (q (w 0xa9415981470065 0x3a42ae80e30362 0xce05584bf0766 0x107405083eb0039) (w 0x7601d80950116 0x11401f80bd0b15 0x742c880b70742 0x13741d683bd02aa)))) (q (q (q (w 0xcc2d480110ebe 0x2ac095845909c6 0x3c01d857902ee 0x3e4071802d07ba) (w 0x6b40ad40118072 0xc0c21480b10052 0x32c1ab401d801a 0x7404a8313074a)) (q (w 0x138c05085910236 0x4ac07b80b708b2 0xec2bc85950156 0xb40dc83dd001e) (w 0x742bc40298022 0x2ac07b84590236 0x6e401683dd0076 0xeb4382401d8022))) (q (q (w 0x1408784dd039e 0x46c01f812b09c6 0xec2bc80ab08b2 0x190410b8236800b) (w 0x4040e682710312 0x2dc2c880050b16 0x15e42ca85930b52 0x138c050811b007e)) (q (w 0x2ac09580f708b2 0x3c01d8029003a 0x16008802d07ba 0x165405680430a7d) (w 0x15e4002800f0ae2 0x9da002c5830076 0x2dc05a80b100fa 0x47c101811c801f))))) (q (q (q (q (w 0x464013815d00aa 0x462368497022e 0x165200ec0050ad1 0xe5a013c3590016) (w 0x38c0c986750602 0x794095850703b2 0x7409e85830aba 0x90416f84d0803b)) (q (w 0x9406e85710b26 0x125c271835909ca 0x1654069812b0296 0x4f42ae813f0b06) (w 0xa600285690a06 0x139418080af0339 0xd403b84210b22 0x2ac06e84cb0b26))) (q (q (w 0x160c01d8029075e 0x4f42ae813f0a9a 0x7600e80050ad2 0x7740f181b30ce1) (w 0x1ec023804102ae 0x35c09c8143047a 0x9542c1818f01aa 0x167429f855d086a)) (q (w 0xac0a0813d0ae2 0x742cb85690b06 0x9c2724005800a 0x9e0dc8178803b) (w 0x1c8a014c1b900f1 0x6e4251402b8372 0xce0dc803c805b 0x13201ac1b904b5)))) (q (q (q (w 0x6e42ce40398372 0x160028102807b 0x13a00bc271002d 0x1bec003404185ee) (w 0xaa003c2b300de 0xebc0c283c50302 0x10e239800a8057 0x8cc010801702d9)) (q (w 0x2ac26580d3092e 0x1c4066875a802f 0x11611d80048043 0x662023c1750009) (w 0x5f2026c595086a 0x1342cb4047808e 0x13e0cf8004809b 0x12029c1a70009))) (q (q (w 0x44c002405787f6 0x196088800480c7 0x12034c2450009 0x92c002406d8212) (w 0x1c6124800480df 0x1203ac6330009 0x39c00240778e5e 0x1ee022808680f3)) (q (w 0x1203ec4f30009 0xdc4002408789da 0x602280008117 0x12049c3810009) (w 0x1140084005806e 0x6427080088023 0x118c05f40198626 0xbe41898019085e)))))) (q (q (q (q (q (w 0x1cc2bd4037841a 0x62403740458afa 0x46c00680f680e7 0x492006c0ab08b2) (w 0x16442c98579060a 0x25e1d08568812b 0x1c40ed814902d1 0x8c01e81428133)) (q (w 0x1bc02381890132 0x2b60df811e8133 0xf5419282c304cd 0x1024203816309b6) (w 0x10540e983ff0752 0x13e421386750166 0x4ac283860901aa 0xffc11a8238815f))) (q (q (w 0x42c191820907fa 0xf3c33a8289026e 0x1cc02640b3884e 0x1ce0ae8142809b) (w 0x2e6097861501fd 0x62c0c881570265 0x185405c80fd01d6 0x113c2a040bf825e)) (q (w 0x45c0b780a70187 0x2340408352818b 0x1a43ad80090136 0xfc0a8868b0146) (w 0x1904147800e80d3 0x574034845d026e 0x11f405385910186 0x63409785c90766)))) (q (q (q (w 0x14407b80a102de 0x38c05584590236 0x2ca034c0470132 0x62415280850002) (w 0xab405185770e16 0x15ec2ba8537000e 0x46c01f805100d2 0xecc0c6800d02de)) (q (w 0x8040a8809901c6 0x143c27c80ab08b2 0x4bc30a80d50a36 0x15a4023812b0a0e) (w 0xd4c06f854c8003 0x9c00481870136 0x54c01f875b00b6 0xecc3458087009e))) (q (q (w 0x11f405385910112 0x3dc050818d0002 0x2ac22c811b02de 0x15e4023809901c6) (w 0x52433f84a6801b 0x15ac0c480730866 0x158404380d50a1e 0x60238001001a)) (q (w 0x11c05584590189 0xf44007400d81c6 0x5742a1862b0262 0x52412e8550801f) (w 0x63409785c9001e 0x14407b80a702de 0x38c05584590236 0x264000800d02ba))))) (q (q (q (q (w 0xf02006c569008e 0x6f420482a500ba 0x1141fb86dd037e 0x4ac27180d509f2) (w 0x15ec22f812d0d4e 0x46c2ba803f0afa 0x11b40068561031a 0x26400080e301a6)) (q (w 0x11f40334001808e 0x36069846d01ee 0x3e03780530011 0x48c1168215015d) (w 0x76c038402786b2 0xd4c1808675008b 0xf74013812b0a0e 0x46c07180eb0142))) (q (q (w 0x2dc2c880d308da 0x402383b701d6 0x12bc02340278ad2 0x85c33a4027804e) (w 0xb1c0c48301021a 0x34c244801500de 0x284023812b0a0e 0x3d200ac0a70a9a)) (q (w 0x1c440c881bb0716 0x165c04f84a50b26 0x35428d84bf002a 0x38c07580b50162) (w 0x11c05584590236 0x2ac22c83a10b22 0x10ec090805e802b 0x163422e854902c6)))) (q (q (q (w 0x3ac08d80a7002a 0x35428d80ab08b2 0x5fc090839a802b 0x29c03f404f808e) (w 0x10ec0bf804f01ee 0x58c06a851b08ba 0x400a80590b1a 0x562b48047004e)) (q (w 0xc041d280450831 0x164407186e10306 0x3ac1d0811b0142 0x4ac28380ab08b2) (w 0x144c1f5806e804f 0x11600680e30306 0x164c14780f304f1 0x114027c171012a))) (q (q (w 0x340718129017a 0x14401f82d5076e 0x11c00a802700aa 0x2b41f340458002) (w 0xa5403882a503b6 0x34c24b803f008e 0xfdc027812d0d4e 0x15402882d5076e)) (q (w 0x34094859701c6 0x1141da8183007e 0x11c0008015004e 0x601d85790ad2) (w 0x362006c0cd00c1 0xcb409d4015850e 0x6a013c0470052 0x5200dc59109ca))))))) (q (q (q (q (q (w 0x56066806d00ca 0x22c0a0802700e1 0x13e425040278002 0x504041802981aa) (w 0x11c01385970002 0x8c019858a804f 0x2e2019c0d30912 0x1bc0c4800d007a)) (q (w 0x11c066813b007e 0x1532006c001004e 0x16442728579005e 0x409f800d0076) (w 0x9e0008075001b 0x3400a8033008d 0x401381410076 0x5409f801a802b))) (q (q (w 0x4023800d00ca 0x274038400d8076 0x3940f540158dc2 0x1bc0c480b90af2) (w 0x4ec0a0803f002a 0xec023800f018e 0x3e000800d0192 0x11c1da802d0099)) (q (w 0x34064800f0076 0x1d4000400f8002 0x4007800d0042 0x15e4281820e801b) (w 0x354287803b0b22 0x6000813f001a 0x19403b843d0091 0x1e1d78006801b)))) (q (q (q (w 0x3ba007c0a70a99 0x4d42a64015814a 0xec2bc858b008e 0xa7c176401b8ad2) (w 0xa14121843f091e 0x1404984d700ae 0x11c01c83af000e 0x59a003c0010076)) (q (w 0x154028807b0856 0x29c07580f702d2 0xedc00e80470076 0x15a42a680010036) (w 0x4200dc03b0af2 0x11c0698595001e 0x159a007c01b0002 0x8cc30484e3004a))) (q (q (w 0x15142b5812b002a 0x15e400d8047001e 0x2a4004400f8076 0x46000800501da) (w 0x16542a682330049 0x182427180110037 0x4600780470256 0x13942c880170a99)) (q (w 0x542ca40178022 0x442c880170a9a 0x10429f4011808e 0x342c9858b0282) (w 0x165c09784bd001e 0x1942006c001008e 0xfb4068806b0282 0x10c19483570666))))) (q (q (q (q (w 0x3c006800b0502 0x138c304801b0002 0x2e02380110256 0x164400081150a99) (w 0xec2bc800b09ca 0x2a403c80568017 0x41d7831304f6 0x2c2a984d0801b)) (q (w 0x3e000831300f2 0x23a008c1490015 0x24419883bb0622 0x2c000814501c2) (w 0x24018802b003e 0xebc002800d099e 0x16000803b008e 0x20c2cb8029008d))) (q (q (w 0x1a12002c0050022 0x38c13882e309d2 0xe9406082c706ae 0x64004815d06ce) (w 0x2ec03c8595001e 0x2c00085790626 0x14023801102fe 0xd42c8400d8076)) (q (w 0xec0238011001a 0x25c2bc400d800a 0x440bf80ab08b2 0xec401b8591008e) (w 0xec0068001000a 0x162c325818c800b 0x1400581450ad2 0x16005813f008e)))) (q (q (q (w 0x403e80630011 0x2c0008313020a 0x12c2bc40018006 0x4402380ab08b2) (w 0x14000803b0b22 0x2fc215814e8003 0xfc2b48579007a 0x4401d800b0026)) (q (w 0x1c2cb80470ca6 0x1232001c0050002 0x2ac2b485790c96 0x401d80030b22) (w 0x8c22b80fc8003 0x34c29f848903ae 0xec00080470022 0x2c09f800b028a))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h48 h55 h59 h61 h80 h95 h96 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1288,Z2789,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z402 u88 88),Z1789,Z3538,(R Z402 u88 88)⟩,⟨Z648,Z2064,Z3832,Z648⟩,⟨(R u82 Z999 82),(R Z2324 u111 111),Z4055,(R u82 Z999 82)⟩⟩,⟨⟨Z146,Z1381,(R (R Z2961 u123 123) u125 125),Z146⟩,⟨Z512,(R u98 Z1839 98),Z3594,Z512⟩,⟨Z681,Z2117,Z3877,Z681⟩,⟨Z1063,(R u63 Z2401 63),Z1063,Z1063⟩⟩,⟨⟨Z303,(R Z1471 u61 61),(R u63 Z3246 63),Z303⟩,⟨Z547,(R u34 Z1911 34),Z3697,Z547⟩,⟨(R u96 (R u80 Z811 80) 96),(R Z2191 u59 59),Z3912,(R u96 (R u80 Z811 80) 96)⟩,⟨(R Z1151 u55 55),(R (R Z2620 u55 55) u59 59),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨Z331,(R u63 Z1571 63),Z3399,Z331⟩,⟨(R Z615 u92 92),(R Z1982 u55 55),Z3786,(R Z615 u92 92)⟩,⟨(R Z940 u17 17),(R u60 Z2239 60),Z3964,(R Z940 u17 17)⟩,⟨Z1242,Z2710,Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1299 18),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z424 1),(R Z1794 u97 97),Z3543,(R u1 Z424 1)⟩,⟨Z656,(R Z2086 u33 33),Z3839,Z656⟩,⟨Z1023,Z2329,Z4104,Z1023⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1393 u95 95) u123 123),(R u62 (R u60 Z2977 60) 62),(R u1 Z206 1)⟩,⟨Z519,(R Z1874 u33 33),Z3620,Z519⟩,⟨Z735,(R u98 Z2145 98),Z3882,Z735⟩,⟨(R Z1070 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z307,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3319,Z307⟩,⟨Z554,(R u98 Z1937 98),Z3721,Z554⟩,⟨(R u96 (R u80 Z820 80) 96),Z2198,Z3928,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1167,(R (R Z2645 u119 119) u123 123),Z1167,Z1167⟩⟩,⟨⟨Z340,(R u98 Z1735 98),Z3464,Z340⟩,⟨Z621,(R Z2006 u111 111),Z3792,Z621⟩,⟨Z952,(R (R Z2270 u112 112) u124 124),(R (R Z3972 u48 48) u112 112),Z952⟩,⟨(R Z1260 u17 17),(R (R Z2726 u55 55) u61 61),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1337 u92 92) u94 94),Z2922,(R u1 Z101 1)⟩,⟨(R u65 Z441 65),(R u34 Z1810 34),Z3574,(R u65 Z441 65)⟩,⟨Z660,Z2096,Z3860,Z660⟩,⟨Z1039,(R u62 Z2348 62),(R (R Z4115 u48 48) u112 112),Z1039⟩⟩,⟨⟨(R u65 Z232 65),(R u60 Z1403 60),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u65 Z232 65)⟩,⟨Z524,Z1887,Z3644,Z524⟩,⟨(R Z749 u16 16),(R u98 Z2154 98),Z3886,(R Z749 u16 16)⟩,⟨(R u18 Z1095 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u18 Z1095 18),(R u18 Z1095 18)⟩⟩,⟨⟨Z314,(R u62 Z1507 62),Z3327,Z314⟩,⟨Z558,(R u98 Z1949 98),Z3738,Z558⟩,⟨(R u82 Z910 82),(R (R Z2217 u111 111) u123 123),Z3935,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u56 Z2653 56),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z344,Z1746,Z3489,Z344⟩,⟨Z630,Z2011,Z3806,Z630⟩,⟨Z963,(R Z2297 u61 61),(R (R Z4025 u48 48) u112 112),Z963⟩,⟨Z1268,(R (R Z2750 u119 119) u125 125),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1363 u59 59),(R (R Z2938 u59 59) u61 61),(R u65 Z128 65)⟩,⟨(R u65 Z449 65),(R u98 Z1828 98),Z3582,(R u65 Z449 65)⟩,⟨Z669,Z2109,Z3868,Z669⟩,⟨Z1052,(R u63 Z2394 63),(R (R Z4138 u48 48) u112 112),Z1052⟩⟩,⟨⟨(R u65 Z239 65),(R Z1415 u32 32),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u65 Z239 65)⟩,⟨Z541,Z1898,Z3670,Z541⟩,⟨(R u80 Z755 80),Z2171,Z3902,(R u80 Z755 80)⟩,⟨Z1129,Z2598,Z1129,Z1129⟩⟩,⟨⟨Z320,(R u62 Z1520 62),Z3337,Z320⟩,⟨Z573,Z1969,Z3765,Z573⟩,⟨Z924,Z2223,Z3949,Z924⟩,⟨(R u56 Z1201 56),(R (R (R Z2694 u114 114) u120 120) u124 124),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z349,(R Z1769 u33 33),Z3521,Z349⟩,⟨Z634,(R u56 Z2030 56),Z3826,Z634⟩,⟨(R Z969 u81 81),Z2307,(R (R Z4041 u48 48) u112 112),(R Z969 u81 81)⟩,⟨Z1280,(R u56 Z2756 56),Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u65 Z24 65)⟩,⟨Z406,Z1790,Z3539,Z406⟩,⟨Z651,Z2067,Z3833,Z651⟩,⟨(R u82 Z1000 82),(R (R Z2325 u111 111) u125 125),(R (R Z4056 u48 48) u112 112),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z193 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R Z193 u66 66)⟩,⟨Z516,(R u98 Z1841 98),Z3595,Z516⟩,⟨Z691,(R u34 Z2119 34),Z3879,Z691⟩,⟨Z1064,(R u63 Z2402 63),Z1064,Z1064⟩⟩,⟨⟨Z304,(R Z1473 u61 61),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z304⟩,⟨Z548,(R u34 Z1916 34),Z3706,Z548⟩,⟨(R u80 Z814 80),(R Z2193 u59 59),Z3913,(R u80 Z814 80)⟩,⟨(R Z1153 u55 55),Z2636,(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z332,(R u63 Z1572 63),Z3436,Z332⟩,⟨Z618,(R Z1983 u55 55),Z3787,Z618⟩,⟨Z948,(R u60 Z2243 60),Z3965,Z948⟩,⟨Z1247,(R (R Z2721 u55 55) u61 61),Z1247,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z88⟩,⟨(R u1 Z426 1),(R Z1795 u97 97),Z3559,(R u1 Z426 1)⟩,⟨Z657,(R Z2089 u33 33),Z3841,Z657⟩,⟨Z1027,(R u62 Z2335 62),(R (R Z4105 u48 48) u112 112),Z1027⟩⟩,⟨⟨(R u1 Z207 1),Z1397,(R u62 (R u60 Z2978 60) 62),(R u1 Z207 1)⟩,⟨Z520,Z1880,Z3632,Z520⟩,⟨(R Z745 u16 16),(R u98 Z2148 98),Z3883,(R Z745 u16 16)⟩,⟨(R Z1074 u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z308,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3321,Z308⟩,⟨Z555,(R u98 Z1942 98),Z3722,Z555⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2200,Z3930,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z341,(R u98 Z1736 98),Z3465,Z341⟩,⟨Z622,(R (R Z2008 u111 111) u119 119),Z3801,Z622⟩,⟨Z960,(R (R Z2275 u112 112) u124 124),Z3975,Z960⟩,⟨Z1262,Z2745,Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,(R (R Z2933 u59 59) u61 61),(R u65 Z125 65)⟩,⟨(R u65 Z443 65),Z1824,Z3575,(R u65 Z443 65)⟩,⟨Z663,Z2102,Z3861,Z663⟩,⟨(R Z1044 u17 17),Z2362,(R (R Z4124 u48 48) u112 112),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),(R u60 Z1404 60),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u65 Z233 65)⟩,⟨Z525,Z1892,Z3651,Z525⟩,⟨Z750,(R u98 Z2157 98),Z3896,Z750⟩,⟨Z1100,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1100,Z1100⟩⟩,⟨⟨Z315,(R u62 Z1509 62),Z3331,Z315⟩,⟨Z559,(R u98 Z1950 98),Z3739,Z559⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2219 u111 111) u123 123),Z3940,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 Z1186 56),(R u60 Z2656 60),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z345,Z1763,Z3491,Z345⟩,⟨Z631,(R u56 Z2014 56),Z3808,Z631⟩,⟨(R Z964 u81 81),(R Z2299 u61 61),Z4034,(R Z964 u81 81)⟩,⟨Z1273,(R (R Z2752 u119 119) u125 125),Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1364 u59 59),Z2958,(R u65 Z129 65)⟩,⟨(R u65 Z450 65),(R u98 Z1829 98),Z3589,(R u65 Z450 65)⟩,⟨Z671,(R Z2112 u97 97),Z3873,Z671⟩,⟨Z1053,(R u63 Z2396 63),Z1053,Z1053⟩⟩,⟨⟨Z244,Z1447,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z244⟩,⟨Z542,(R Z1901 u97 97),Z3680,Z542⟩,⟨(R (R Z776 u95 95) u111 111),Z2177,Z3906,(R (R Z776 u95 95) u111 111)⟩,⟨Z1130,(R (R Z2615 u55 55) u59 59),Z1130,Z1130⟩⟩,⟨⟨Z328,(R u63 Z1566 63),Z3339,Z328⟩,⟨(R Z586 u16 16),Z1973,Z3773,(R Z586 u16 16)⟩,⟨Z934,(R u60 Z2226 60),Z3951,Z934⟩,⟨Z1235,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1235,Z1235⟩⟩,⟨⟨Z357,Z1777,Z3524,Z357⟩,⟨Z645,Z2041,Z3827,Z645⟩,⟨(R u18 Z972 18),Z2309,Z4044,(R u18 Z972 18)⟩,⟨(R Z1282 u81 81),(R u56 Z2757 56),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u65 Z25 65)⟩,⟨(R u1 Z421 1),Z1791,Z3540,(R u1 Z421 1)⟩,⟨Z653,Z2076,Z3835,Z653⟩,⟨(R u82 Z1012 82),(R (R Z2326 u111 111) u125 125),Z4059,(R u82 Z1012 82)⟩⟩,⟨⟨Z194,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2965,Z194⟩,⟨Z517,Z1852,Z3596,Z517⟩,⟨(R Z722 u94 94),(R u34 Z2122 34),Z3880,(R Z722 u94 94)⟩,⟨Z1065,Z2488,Z1065,Z1065⟩⟩,⟨⟨Z305,Z1490,Z3317,Z305⟩,⟨Z550,(R u98 Z1932 98),Z3718,Z550⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2195 u59 59),Z3919,(R u96 (R u80 Z815 80) 96)⟩,⟨(R Z1154 u55 55),(R (R Z2641 u119 119) u123 123),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z333,(R u63 Z1573 63),Z3439,Z333⟩,⟨Z619,Z1997,Z3789,Z619⟩,⟨Z949,Z2253,Z3969,Z949⟩,⟨Z1248,(R (R Z2722 u55 55) u61 61),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),Z2912,(R u1 Z99 1)⟩,⟨(R u65 Z437 65),(R Z1796 u97 97),Z3560,(R u65 Z437 65)⟩,⟨Z658,Z2091,Z3854,Z658⟩,⟨Z1032,(R u62 Z2337 62),Z4109,Z1032⟩⟩,⟨⟨(R u65 Z225 65),(R u60 Z1398 60),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u65 Z225 65)⟩,⟨Z521,Z1881,Z3639,Z521⟩,⟨(R Z747 u16 16),(R u98 Z2151 98),Z3884,(R Z747 u16 16)⟩,⟨(R u18 Z1081 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z309,(R (R Z1498 u94 94) u125 125),Z3323,Z309⟩,⟨Z556,(R u98 Z1943 98),Z3733,Z556⟩,⟨(R u82 Z906 82),Z2205,(R (R Z3931 u48 48) u112 112),(R u82 Z906 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2647,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z342,(R u98 Z1739 98),Z3467,Z342⟩,⟨Z627,(R (R Z2009 u111 111) u119 119),Z3803,Z627⟩,⟨Z961,Z2276,Z3976,Z961⟩,⟨Z1264,(R (R Z2747 u119 119) u125 125),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1344,(R (R Z2934 u59 59) u61 61),(R u65 Z126 65)⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z3577,(R u65 Z446 65)⟩,⟨Z664,Z2103,Z3862,Z664⟩,⟨(R Z1046 u17 17),Z2364,(R (R Z4135 u48 48) u112 112),(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),(R u60 Z1410 60),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u65 Z237 65)⟩,⟨Z529,Z1893,Z3658,Z529⟩,⟨(R u80 Z751 80),(R u98 Z2160 98),Z3897,(R u80 Z751 80)⟩,⟨(R u82 Z1109 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z317,(R u62 Z1510 62),Z3333,Z317⟩,⟨Z562,Z1958,Z3756,Z562⟩,⟨Z917,(R (R Z2221 u111 111) u123 123),Z3944,Z917⟩,⟨(R u56 Z1189 56),(R u60 (R u56 Z2664 56) 60),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z346,Z1766,Z3495,Z346⟩,⟨Z632,(R u56 Z2017 56),Z3809,Z632⟩,⟨(R Z966 u81 81),(R Z2300 u61 61),Z4038,(R Z966 u81 81)⟩,⟨Z1274,Z2753,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1366 u59 59),(R (R Z2959 u123 123) u125 125),(R u65 Z130 65)⟩,⟨(R u65 Z452 65),(R u98 Z1836 98),Z3591,(R u65 Z452 65)⟩,⟨Z677,(R Z2114 u97 97),Z3874,Z677⟩,⟨Z1057,(R u63 Z2398 63),Z1057,Z1057⟩⟩,⟨⟨Z249,(R Z1469 u61 61),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z249⟩,⟨Z545,(R Z1903 u97 97),Z3684,Z545⟩,⟨(R u96 (R u80 Z806 80) 96),Z2183,Z3908,(R u96 (R u80 Z806 80) 96)⟩,⟨Z1132,(R (R Z2616 u55 55) u59 59),Z1132,Z1132⟩⟩,⟨⟨Z329,(R u63 Z1568 63),Z3341,Z329⟩,⟨(R Z588 u16 16),Z1976,Z3774,(R Z588 u16 16)⟩,⟨Z935,(R u60 Z2231 60),(R (R Z3952 u48 48) u112 112),Z935⟩,⟨Z1236,Z2700,Z1236,Z1236⟩⟩,⟨⟨(R Z377 u16 16),Z1778,Z3527,(R Z377 u16 16)⟩,⟨Z646,Z2044,Z3829,Z646⟩,⟨(R u18 Z981 18),Z2320,Z4045,(R u18 Z981 18)⟩,⟨(R Z1285 u81 81),(R u62 (R u56 Z2767 56) 62),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u65 Z28 65)⟩,⟨(R u1 Z423 1),Z1792,Z3542,(R u1 Z423 1)⟩,⟨Z654,Z2080,Z3837,Z654⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z2328 u111 111) u125 125),Z4060,(R (R Z1021 u88 88) u92 92)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u62 (R u60 Z2966 60) 62),(R u1 Z205 1)⟩,⟨Z518,Z1866,Z3613,Z518⟩,⟨Z724,(R u34 Z2125 34),Z3881,Z724⟩,⟨Z1069,Z2499,Z1069,Z1069⟩⟩,⟨⟨Z306,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3318,Z306⟩,⟨Z551,(R u98 Z1936 98),Z3719,Z551⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z2196 u59 59),Z3923,(R u96 (R u80 Z817 80) 96)⟩,⟨(R Z1155 u55 55),(R (R Z2642 u119 119) u123 123),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z335,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3462,Z335⟩,⟨Z620,(R (R Z2005 u111 111) u119 119),Z3791,Z620⟩,⟨Z950,Z2258,Z3970,Z950⟩,⟨(R Z1256 u17 17),(R (R Z2724 u55 55) u61 61),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1334 82),Z2920,(R u1 Z100 1)⟩,⟨(R u65 Z440 65),(R u34 Z1801 34),Z3572,(R u65 Z440 65)⟩,⟨Z659,Z2093,Z3858,Z659⟩,⟨Z1038,(R u62 Z2339 62),Z4111,Z1038⟩⟩,⟨⟨(R u65 Z231 65),Z1402,(R (R (R Z3017 u114 114) u124 124) u126 126),(R u65 Z231 65)⟩,⟨Z522,Z1886,Z3641,Z522⟩,⟨(R Z748 u16 16),(R u98 Z2152 98),Z3885,(R Z748 u16 16)⟩,⟨(R u18 Z1087 18),Z2525,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z3325,Z310⟩,⟨Z557,(R u98 Z1948 98),Z3735,Z557⟩,⟨(R u82 Z907 82),Z2211,Z3934,(R u82 Z907 82)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u60 (R u56 Z2652 56) 60),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z343,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3488,Z343⟩,⟨Z628,(R (R Z2010 u111 111) u119 119),Z3805,Z628⟩,⟨Z962,Z2285,Z4017,Z962⟩,⟨Z1265,(R (R Z2748 u119 119) u125 125),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1355,(R (R Z2935 u59 59) u61 61),(R u65 Z127 65)⟩,⟨(R u65 Z447 65),(R u98 Z1827 98),Z3579,(R u65 Z447 65)⟩,⟨Z665,Z2106,Z3866,Z665⟩,⟨Z1051,(R (R Z2381 u112 112) u126 126),(R (R Z4136 u48 48) u112 112),Z1051⟩⟩,⟨⟨(R u65 Z238 65),(R u60 Z1414 60),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u65 Z238 65)⟩,⟨Z531,Z1894,Z3665,Z531⟩,⟨(R u80 Z752 80),(R u98 Z2163 98),Z3901,(R u80 Z752 80)⟩,⟨(R u82 Z1121 82),Z2594,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z318,(R u62 Z1519 62),Z3335,Z318⟩,⟨Z564,Z1962,Z3763,Z564⟩,⟨Z922,(R (R Z2222 u111 111) u123 123),Z3945,Z922⟩,⟨(R u56 Z1192 56),(R u60 (R u56 Z2665 56) 60),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z347,(R Z1768 u33 33),Z3500,Z347⟩,⟨Z633,(R u56 Z2021 56),Z3823,Z633⟩,⟨(R Z967 u81 81),(R Z2302 u61 61),Z4040,(R Z967 u81 81)⟩,⟨Z1277,(R u62 (R u56 Z2755 56) 62),Z1277,Z1277⟩⟩⟩,⟨⟨⟨Z139,(R Z1367 u59 59),(R (R Z2960 u123 123) u125 125),Z139⟩,⟨(R Z510 u66 66),(R u98 Z1837 98),Z3593,(R Z510 u66 66)⟩,⟨Z678,(R Z2115 u97 97),Z3875,Z678⟩,⟨Z1058,(R u63 Z2399 63),Z1058,Z1058⟩⟩,⟨⟨Z300,(R Z1470 u61 61),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z300⟩,⟨Z546,Z1905,Z3686,Z546⟩,⟨(R u96 (R u80 Z809 80) 96),Z2188,(R (R Z3909 u48 48) u112 112),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1141,(R (R Z2619 u55 55) u59 59),Z1141,Z1141⟩⟩,⟨⟨Z330,(R u63 Z1569 63),Z3397,Z330⟩,⟨(R u80 Z609 80),(R Z1979 u55 55),Z3784,(R u80 Z609 80)⟩,⟨Z937,(R u60 Z2233 60),Z3956,Z937⟩,⟨Z1239,Z2707,Z1239,Z1239⟩⟩,⟨⟨(R Z378 u16 16),Z1780,Z3536,(R Z378 u16 16)⟩,⟨Z647,(R (R Z2063 u112 112) u120 120),Z3830,Z647⟩,⟨(R u18 Z986 18),(R (R Z2323 u111 111) u125 125),Z4053,(R u18 Z986 18)⟩,⟨(R Z1286 u81 81),(R u62 (R u56 Z2768 56) 62),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
