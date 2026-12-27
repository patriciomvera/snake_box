import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2083826 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136354072559706) (lf 90119) (lf 90119)) (lf 15906218125) (lf 16443416725) (lf 3440927)) (node (lf 10035244958226898321416) (lf 100617327796375) (lf 68725987057741) (lf 3162467)) (node (lf 50029859659787) (lf 106115557187757) (lf 108807751456828358694338600) (lf 102265050841116)) (node (lf 1859747) (lf 1663051) (lf 139104664576213) (lf 117660227125306))) (node (node (node (lf 2617368583) (lf 16644874360) (lf 2617368583) (lf 2617368583)) (lf 11216124826914660876304) (lf 1777753) (lf 3211569)) (node (lf 14161207443) (lf 66524816023605) (lf 9298167940976811344076) (lf 3342709)) (node (lf 1286173) (lf 9298023808193998979228) (lf 129758144315562) (lf 102265185058846)) (node (lf 15503532199) (lf 14832738507) (lf 136905641238745) (lf 128655746220096))) (node (node (lf 1812062219) (lf 102816619585683) (lf 136904298930389) (lf 3440961)) (node (lf 47830836387863) (lf 136902151184553) (lf 1843421) (lf 10939924496)) (node (lf 1302679) (lf 1663171) (lf 925775) (lf 1597603)) (node (lf 12416589993) (lf 53331750412305) (lf 139104127525053) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 12148170901) (lf 14832853203) (lf 3490135)) (node (lf 118209782145159) (lf 102816351084699) (lf 2007269) (lf 100065759117336)) (node (lf 15100780689) (lf 47834058006599) (lf 134706483716275) (lf 102266795671606)) (node (lf 8633913990596238000266) (lf 133605361344659) (lf 3383707) (lf 123159664394326)))) (node (node (node (node (lf 1335431) (lf 128657893703776) (lf 1335431) (lf 1335431)) (lf 11879637135) (lf 1540279456911474710) (lf 3178789)) (node (lf 1204243) (lf 101167352037526) (lf 139103053766869) (lf 3244397)) (node (lf 102815008792731) (lf 139100906021045) (lf 136904835670185) (lf 117658213859356)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 139104933028021) (lf 15369453626))) (node (node (node (lf 10134610055) (lf 138553901154406) (lf 10134610055) (lf 10134610055)) (lf 11879653521) (lf 66526963769431) (lf 3408183)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 1843415) (lf 3449251)) (node (lf 14832345243) (lf 175926223011896) (lf 68727060930667) (lf 117658348077086)) (node (lf 15503646887) (lf 15906480269) (lf 136905573990584) (lf 639043))) (node (node (lf 5033517067) (lf 6863008549520194945170) (lf 123709622395033) (lf 3178821)) (node (lf 47832446984211) (lf 9150449853405433594024) (lf 106993846205060452603936802) (lf 13087408144)) (node (lf 10671546511) (lf 11953940565911115726914) (lf 7584194641) (lf 14630469667)) (node (lf 15637749897) (lf 123159329734800) (lf 139104060407996) (lf 14362001486))) (node (node (lf 43432789811215) (lf 16443187381) (lf 121510733373595) (lf 3440987)) (node (lf 1253401) (lf 846779546229620890) (lf 6913024071) (lf 10201186328)) (node (lf 15101075601) (lf 127008023060679) (lf 134156727894194) (lf 117659958689846)) (node (lf 3020251149) (lf 5973385299) (lf 3522833) (lf 128657222615126)))) (node (node (node (node (lf 1597579) (lf 138553498501216) (lf 1597579) (lf 1597579)) (lf 11812520078) (lf 119311441748119) (lf 3309861)) (node (lf 1812127763) (lf 66524279136309) (lf 139103053766813) (lf 3482023)) (node (lf 120407060603019) (lf 106115557138589) (lf 7315742795) (lf 126454307012636)) (node (lf 1876137) (lf 1679437) (lf 9298262528114529304756) (lf 133053390143546))) (node (node (node (lf 13355901063) (lf 138554169589866) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 66526963769417) (lf 3359035)) (node (lf 99516071190675) (lf 136902151184567) (lf 1761439) (lf 3375485)) (node (lf 1288046537603203086) (lf 12953559225) (lf 139104127639757) (lf 128653464518686)) (node (lf 1384489) (lf 44535523106831) (lf 2072701) (lf 14631329882))) (node (node (lf 13624270987) (lf 1482805) (lf 9150593986187843240088) (lf 3342661)) (node (lf 87421443301523) (lf 33539064487979) (lf 8929278099347788546210) (lf 123154966773776)) (node (lf 10671562897) (lf 1679561) (lf 7583965233) (lf 15436374118)) (node (lf 15772000427) (lf 63228026200147) (lf 3227907) (lf 1876046))) (node (node (lf 9731956875) (lf 1499191) (lf 990912328639266970) (lf 3318163)) (node (lf 14563877015) (lf 35738222026797) (lf 128108608413863) (lf 15369175064)) (node (lf 1008911880117485712) (lf 5973286983) (lf 68727597867123) (lf 128655075131446)) (node (lf 7315234829) (lf 6241820693) (lf 3490073) (lf 138552827412566)))) (node (node (node (node (lf 1006706695) (lf 1876080) (lf 1006706695) (lf 1006706695)) (lf 62126769446957) (lf 14430134471) (lf 3244331)) (node (lf 12013707411) (lf 31339772715033) (lf 123709890863261) (lf 3506547)) (node (lf 102815008776331) (lf 139100905971869) (lf 130307900334251) (lf 136349911810076)) (node (lf 1368103) (lf 5167996941) (lf 1693419988130267224) (lf 117660629778496))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 123709622509721) (lf 3522875)) (node (lf 1237015) (lf 106115288703129) (lf 193520556802136) (lf 3383707)) (node (lf 157232243326990) (lf 614467) (lf 1067481769849749676) (lf 138549069316126)) (node (lf 7046766601) (lf 5302181903) (lf 1711436585126035516) (lf 15436636262))) (node (node (lf 7453250302387237781643) (lf 4094074901) (lf 1558296054712647754) (lf 3342675)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 958565) (lf 138548129792016)) (node (lf 10537345169) (lf 1876173) (lf 1666395641519816786) (lf 16241680498)) (node (lf 12550758539) (lf 133605092925651) (lf 3449251) (lf 16241279054))) (node (node (lf 10671480967) (lf 1396146124410372118) (lf 68725987057755) (lf 3473761)) (node (lf 50029859676187) (lf 68723570860061) (lf 127558852591782) (lf 138548666662936)) (node (lf 811043) (lf 15638012103) (lf 112434676557187076642734132) (lf 138550679928886)) (node (lf 12685025453) (lf 16443416787) (lf 3490077) (lf 126458467762266))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 9003002018649834406036) (lf 3473695)) (node (lf 10035389090457605750796) (lf 828762948696850582) (lf 68725987057693) (lf 3342691)) (node (lf 50031738740763) (lf 106115557187741) (lf 136904835915977) (lf 105563585773596)) (node (lf 434217) (lf 50033081294923) (lf 139104664576181) (lf 119859250413626))) (node (node (node (lf 4764852231) (lf 16913309820) (lf 4764852231) (lf 4764852231)) (lf 12953460909) (lf 53332287348821) (lf 3162419)) (node (lf 12013756563) (lf 35737953443865) (lf 8265136760400524181660) (lf 3252619)) (node (lf 51129237069845) (lf 1581121) (lf 1062978719843958954) (lf 105563719991326)) (node (lf 127005875314855) (lf 15906480331) (lf 136905641238713) (lf 12885819456))) (node (node (lf 2885804043) (lf 133603213631667) (lf 123709622493337) (lf 3506497)) (node (lf 47832447000599) (lf 136902151184537) (lf 1843417) (lf 100065222246416)) (node (lf 1302671) (lf 1728707) (lf 876647) (lf 639011)) (node (lf 11879653513) (lf 62127843434513) (lf 139104597410012) (lf 16241942642))) (node (node (lf 1171471) (lf 16443154611) (lf 14832853195) (lf 3539287)) (node (lf 6715326495144419672198) (lf 103366643826858) (lf 1892455) (lf 102264782405656)) (node (lf 15101075613) (lf 56630687948871) (lf 134706483585203) (lf 105565330604086)) (node (lf 1417261) (lf 8929206034056162730178) (lf 3211529) (lf 14362124374)))) (node (node (node (node (lf 1597575) (lf 15033303136) (lf 1597575) (lf 1597575)) (lf 96768433111182) (lf 1540279456911376406) (lf 3195173)) (node (lf 1543675923) (lf 100617260679318) (lf 121510733455517) (lf 3309933)) (node (lf 102814874558611) (lf 103916399599773) (lf 1049465172316979368) (lf 119857237147676)) (node (lf 1482915) (lf 129207314784459) (lf 136905641074869) (lf 126456320278586))) (node (node (node (lf 11208351879) (lf 15704391786) (lf 11208351879) (lf 11208351879)) (lf 12953460881) (lf 53332287348761) (lf 3424567)) (node (lf 1220629) (lf 136901614297269) (lf 1843359) (lf 3539321)) (node (lf 14832607389) (lf 175926223011888) (lf 68727060930637) (lf 123155906297886)) (node (lf 15503515783) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 1597518))) (node (node (lf 9597722763) (lf 8929061901273753084066) (lf 136904298930329) (lf 3227973)) (node (lf 30238650327047) (lf 9150418326558640242840) (lf 133606435250403) (lf 9664315408)) (node (lf 10671595673) (lf 1646787) (lf 7584194609) (lf 14631067738)) (node (lf 1400875) (lf 123159329702032) (lf 3162371) (lf 14630469710))) (node (node (lf 43432789794827) (lf 16443220149) (lf 14698569931) (lf 3490139)) (node (lf 48932092846101) (lf 102816283967642) (lf 6912794663) (lf 117657945423896)) (node (lf 1008893188419813520) (lf 118210990497927) (lf 134156727763122) (lf 119858981978166)) (node (lf 4094042157) (lf 7852433491) (lf 3178773) (lf 14362214486)))) (node (node (node (node (lf 1335443) (lf 15436914790) (lf 1335443) (lf 1335443)) (lf 11409866894) (lf 14564384967) (lf 3326245)) (node (lf 3422740499) (lf 35737953558569) (lf 139103322218709) (lf 3359091)) (node (lf 120409073885339) (lf 139101174472885) (lf 7181459531) (lf 128653330300956)) (node (lf 1482925) (lf 5436448843) (lf 9298276040562678857908) (lf 136351925076026))) (node (node (node (lf 13356032135) (lf 16241279088) (lf 13356032135) (lf 13356032135)) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3391803)) (node (lf 99516339658901) (lf 101717107875993) (lf 123159933796510) (lf 3391869)) (node (lf 1288046537603203086) (lf 12953526449) (lf 139104127639725) (lf 10604118046)) (node (lf 3825541159) (lf 5436465167) (lf 1711436585663037532) (lf 15033172035))) (node (node (lf 11476885643) (lf 7852171315) (lf 9150593986187843141784) (lf 3342663)) (node (lf 100615582834835) (lf 33539064487963) (lf 827491) (lf 15369109520)) (node (lf 12953313433) (lf 1745097) (lf 13577312604388730732592) (lf 15704809578)) (node (lf 102815948431499) (lf 63228026216531) (lf 3293443) (lf 15435874382))) (node (node (lf 9731956871) (lf 1396146674501828646) (lf 1810525) (lf 3375457)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 127558852821190) (lf 128653061865496)) (node (lf 319523) (lf 5973352521) (lf 68727329415253) (lf 12214730806)) (node (lf 11879686315) (lf 7852433429) (lf 3522841) (lf 123159932829786)))) (node (node (node (node (lf 2617319431) (lf 16241279077) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 14430134423) (lf 3309867)) (node (lf 14161191059) (lf 66524279136297) (lf 139103322218653) (lf 3539315)) (node (lf 120409073868947) (lf 139100905906333) (lf 129207851638955) (lf 138548935098396)) (node (lf 10847144904496058220550) (lf 6241787981) (lf 1693419988130136120) (lf 119859653066816))) (node (node (node (lf 1006739467) (lf 138554706460786) (lf 1006739467) (lf 1006739467)) (lf 102816485367955) (lf 136903762043081) (lf 3350935)) (node (lf 17044108140563) (lf 136902151184565) (lf 193520556802128) (lf 83572547584016)) (node (lf 1288046537603203086) (lf 680003) (lf 1135037413527748780) (lf 12214255651)) (node (lf 11879653543) (lf 1712209) (lf 139104664527069) (lf 15705071722))) (node (node (lf 42333143965709) (lf 7852171285) (lf 1558296054712647706) (lf 3359063)) (node (lf 100615985488019) (lf 1414162721943142426) (lf 1876195) (lf 85772107743256)) (node (lf 12953297049) (lf 1876181) (lf 1666395641519816754) (lf 16643981347)) (node (lf 15772115115) (lf 133605361361107) (lf 3482023) (lf 16643981390))) (node (node (lf 711647915559436422) (lf 101717107957927) (lf 53332555816989) (lf 3490145)) (node (lf 50031738724379) (lf 68723839311925) (lf 127008761233574) (lf 86871887822876)) (node (lf 1368227) (lf 15638143177) (lf 139104933028083) (lf 105565599039546)) (node (lf 11879686285) (lf 14832836821) (lf 3522845) (lf 128657491050586))))) (node (node (node (node (node (lf 1138823) (lf 15369764960) (lf 1138823) (lf 1138823)) (lf 11879669927) (lf 1761367) (lf 3490079)) (node (lf 10035389090457605734408) (lf 101167352135846) (lf 105181121531399715324264476) (lf 3178857)) (node (lf 85232590957988797898440714) (lf 139101174472891) (lf 136904835915945) (lf 13087506460)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 134706483601589) (lf 123157785346106))) (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 11879686289) (lf 48934106603545) (lf 3326259)) (node (lf 14161240211) (lf 66524816023577) (lf 9298154428528259072156) (lf 3375481)) (node (lf 10478164998020038606868) (lf 35738222010417) (lf 129207784521898) (lf 13087522846)) (node (lf 127004935774343) (lf 15906611405) (lf 136905574121688) (lf 136352327729216))) (node (node (lf 5033287691) (lf 133602945163411) (lf 136903762026649) (lf 3522881)) (node (lf 30238650327059) (lf 136901614182553) (lf 1859683) (lf 102264245534736)) (node (lf 10671579287) (lf 1859779) (lf 876623) (lf 1335374)) (node (lf 15637815465) (lf 62128917192777) (lf 139104597409980) (lf 16644595832))) (node (node (lf 17043571204107) (lf 12685090997) (lf 121510733439179) (lf 3359067)) (node (lf 7895918115861830975622) (lf 103366643826842) (lf 7047274567) (lf 105563317338136)) (node (lf 12953264273) (lf 47834057990151) (lf 133605898215603) (lf 13087719478)) (node (lf 3288703019) (lf 8043744303020015894674) (lf 3244303) (lf 15369683030)))) (node (node (node (node (lf 1204363) (lf 133055940280416) (lf 1204363) (lf 1204363)) (lf 11812552870) (lf 1540278906820018198) (lf 3227941)) (node (lf 1812111379) (lf 1515577) (lf 139103053766861) (lf 3285391)) (node (lf 120407060603027) (lf 139100906021037) (lf 1117020815994978472) (lf 123155772080156)) (node (lf 1417385) (lf 129207314768011) (lf 9298276040563618513076) (lf 128655343566906))) (node (node (node (lf 13355835527) (lf 133056611369066) (lf 13355835527) (lf 13355835527)) (lf 864788446778294416) (lf 48934106505241) (lf 3506487)) (node (lf 10182981059645284720658) (lf 106115288719529) (lf 1794263) (lf 3187075)) (node (lf 8117414155484147122316) (lf 175926222979120) (lf 68727060930605) (lf 15369224222)) (node (lf 127005875298439) (lf 5436465227) (lf 136904768684216) (lf 14362001475))) (node (node (lf 10403045515) (lf 8929043885775664726162) (lf 136903761928345) (lf 3260741)) (node (lf 47832447049751) (lf 9150449853405299277976) (lf 8634112179769926238370) (lf 117657408552976)) (node (lf 10671595665) (lf 1679555) (lf 7584161873) (lf 15033172003)) (node (lf 10994736873683535806474) (lf 1728595) (lf 3187075) (lf 15033172046))) (node (node (lf 43432789794823) (lf 16443154581) (lf 14698569883) (lf 3539291)) (node (lf 10330573028832560988180) (lf 1548349) (lf 128108608643271) (lf 119856968712216)) (node (lf 1008911880251736216) (lf 127008023044231) (lf 133605831098546) (lf 123157516910646)) (node (lf 3288702989) (lf 6241853525) (lf 3277077) (lf 133055269191766)))) (node (node (node (node (lf 1597587) (lf 15705350250) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14564384919) (lf 3211559)) (node (lf 5570224147) (lf 35737953558553) (lf 123709890928797) (lf 3391859)) (node (lf 102815008776339) (lf 139101174472877) (lf 7181262891) (lf 10469900316)) (node (lf 1876149) (lf 6241755211) (lf 2039929) (lf 138550948364346))) (node (node (node (lf 9740205152083657170950) (lf 16643981424) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816619602099) (lf 136903762043093) (lf 3440955)) (node (lf 117108525703317) (lf 136901614297257) (lf 1843297) (lf 3416479)) (node (lf 157232243359766) (lf 106115490054320) (lf 130307900154029) (lf 133051511095326)) (node (lf 3825606697) (lf 5302214727) (lf 1711436585663037500) (lf 15033983072))) (node (node (lf 13624369291) (lf 3825639445) (lf 9150593986187708924056) (lf 3162443)) (node (lf 100615985504407) (lf 1414163272303001642) (lf 860261) (lf 9664593936)) (node (lf 12953313425) (lf 1876169) (lf 1990771) (lf 917539)) (node (lf 129205167038635) (lf 63228026183699) (lf 3326211) (lf 15704342606))) (node (node (lf 10671497359) (lf 1396146674501828630) (lf 53332555817045) (lf 3408225)) (node (lf 1269787) (lf 68723839311931) (lf 127558852821158) (lf 10201464856)) (node (lf 352291) (lf 5436416009) (lf 112434528969722038816768052) (lf 133053121708086)) (node (lf 12684992683) (lf 14564368595) (lf 3244315) (lf 14630559834)))) (node (node (node (node (lf 4764803079) (lf 16242221170) (lf 4764803079) (lf 4764803079)) (lf 62126769446953) (lf 14430036119) (lf 3326251)) (node (lf 10403111059) (lf 66524279136281) (lf 139103053717661) (lf 3277173)) (node (lf 120409073868939) (lf 7084401006900703232156) (lf 129758144512202) (lf 10940039198)) (node (lf 12282306727) (lf 5436448781) (lf 13872496542763149099064) (lf 123158187999296))) (node (node (node (lf 2885787659) (lf 138555109113976) (lf 2885787659) (lf 2885787659)) (lf 133603213615283) (lf 119311441666201) (lf 3375425)) (node (lf 30238247673875) (lf 136901614280857) (lf 193520556769360) (lf 85771570872336)) (node (lf 10671579279) (lf 811075) (lf 925803) (lf 12482723875)) (node (lf 12416524455) (lf 53331750412361) (lf 139104664527037) (lf 917571))) (node (node (lf 86321394720907) (lf 12416622771) (lf 1558296054712582170) (lf 3408215)) (node (lf 118209782145171) (lf 103916399648939) (lf 1908965) (lf 86871619387416)) (node (lf 15100780697) (lf 1026937276964864194) (lf 1666395641519685682) (lf 16644333688)) (node (lf 15771984011) (lf 133605361377491) (lf 3514795) (lf 16912449614))) (node (node (lf 1187857) (lf 101717107957911) (lf 68725718605853) (lf 3514795)) (node (lf 32437673615379) (lf 68723839311901) (lf 1908841) (lf 10940022812)) (node (lf 1400995) (lf 15638012041) (lf 136905641320661) (lf 13087752250)) (node (lf 15906250925) (lf 16443449557) (lf 3359007) (lf 14630649946))))) (node (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 11879669903) (lf 1540279456911474758) (lf 3522847)) (node (lf 9731956873) (lf 101167352135830) (lf 139103322218715) (lf 3342697)) (node (lf 87421711769747) (lf 103916399665309) (lf 128108608430249) (lf 10469621788)) (node (lf 1384611) (lf 50033081278475) (lf 139104933028053) (lf 12483076154))) (node (node (node (lf 9597689991) (lf 15435956326) (lf 9597689991) (lf 9597689991)) (lf 12953460905) (lf 53332287348809) (lf 3359031)) (node (lf 14161436819) (lf 106115288719541) (lf 1843419) (lf 3424633)) (node (lf 10478164998020038606860) (lf 1441187618913452080) (lf 1941613) (lf 10603839518)) (node (lf 12282290311) (lf 14832738445) (lf 136905574121656) (lf 138551351017536))) (node (node (lf 5033385995) (lf 133603213598867) (lf 136904298930377) (lf 3547567)) (node (lf 47830836371475) (lf 7084382990303170461848) (lf 63229100089443) (lf 105562780467216)) (node (lf 10671579279) (lf 630857) (lf 843855) (lf 14362632278)) (node (lf 15637881001) (lf 62128917192721) (lf 139104597278908) (lf 16913031292))) (node (node (lf 17043571204103) (lf 12416622741) (lf 121510733439131) (lf 3391835)) (node (lf 7896026205551422750854) (lf 103366643761306) (lf 57731273252903) (lf 13087473688)) (node (lf 15101075609) (lf 98531217785703672605851654) (lf 134156727894226) (lf 12214452278)) (node (lf 4094009387) (lf 8929188018558074372242) (lf 3457297) (lf 126458199326806)))) (node (node (node (node (lf 1335435) (lf 136354475212896) (lf 1335435) (lf 1335435)) (lf 11812552846) (lf 14564384979) (lf 3260709)) (node (lf 5570207763) (lf 35737953558581) (lf 121510733389981) (lf 3457393)) (node (lf 102814874558603) (lf 139100906021021) (lf 1925227) (lf 15369207836)) (node (lf 1482921) (lf 981896882577490058) (lf 9150688575524852891828) (lf 12483166266))) (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 66526426882073) (lf 3522871)) (node (lf 86321931657363) (lf 106115288719513) (lf 1794207) (lf 3219847)) (node (lf 1302559) (lf 106115557171377) (lf 110016382146554406048989228) (lf 126454441230366)) (node (lf 8486322021408760414342) (lf 5436465223) (lf 1121530463204868280) (lf 14362894422))) (node (node (lf 11476787339) (lf 8929061900174174208146) (lf 8265118743802991411352) (lf 3293509)) (node (lf 47832446984199) (lf 1531963) (lf 8929260084949279064226) (lf 119856431841296)) (node (lf 12953313437) (lf 1745091) (lf 7584161841) (lf 15033720928)) (node (lf 12550774955) (lf 63227757764691) (lf 3195139) (lf 827470))) (node (node (lf 9961593089371192508422) (lf 9002857885867424759956) (lf 14698504347) (lf 3244381)) (node (lf 10330573028832560988168) (lf 35738222026805) (lf 128108608643239) (lf 123155503644696)) (node (lf 1008911880251703440) (lf 963880284776317062) (lf 2007157) (lf 12214640694)) (node (lf 7315267629) (lf 5973385237) (lf 3293461) (lf 136353804124246)))) (node (node (node (node (lf 873787397950750854) (lf 917605) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737416605713) (lf 119311441649815) (lf 3326247)) (node (lf 3422773267) (lf 66524816023607) (lf 139103322218701) (lf 3424627)) (node (lf 120407194820755) (lf 139101174472861) (lf 58830516477995) (lf 133051376877596)) (node (lf 1026919682631073954) (lf 7315497035) (lf 66528306077753) (lf 12885540928))) (node (node (node (lf 900812294115631238) (lf 16912449648) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617462112403) (lf 119311441764505) (lf 3506491)) (node (lf 954862087519248530) (lf 136901614297241) (lf 1585320401323098192) (lf 3506557)) (node (lf 157232243359758) (lf 581699) (lf 139104127393965) (lf 136350046027806)) (node (lf 3288670217) (lf 5302214671) (lf 1711436585662906428) (lf 1876163))) (node (node (lf 13624500363) (lf 7852204085) (lf 1794139) (lf 3342667)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 893029) (lf 136349106503696)) (node (lf 15101075615) (lf 1745101) (lf 64329148424243) (lf 1335408)) (node (lf 129204227498123) (lf 102158438020455122562727954) (lf 3350935) (lf 917582))) (node (node (lf 10671480971) (lf 1396146674501730326) (lf 53332555817037) (lf 3440993)) (node (lf 32437673631771) (lf 33539064438813) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 417827) (lf 14564270279) (lf 112434676543674628493180980) (lf 136351656640566)) (node (lf 15906218155) (lf 14832804051) (lf 3391773) (lf 15369715802)))) (node (node (node (node (lf 1543626759) (lf 16643981413) (lf 1543626759) (lf 1543626759)) (lf 62126769446929) (lf 972895731106496662) (lf 3178801)) (node (lf 12013723795) (lf 35737953542169) (lf 139103053652125) (lf 3309941)) (node (lf 8043492070650799079562) (lf 9298010295745849426076) (lf 129758144512170) (lf 100066161770526)) (node (lf 11342766215) (lf 7315496973) (lf 1693419987324829752) (lf 126456722931776))) (node (node (lf 5033271307) (lf 133602810945683) (lf 136903762043033) (lf 3408193)) (node (lf 30238650343447) (lf 106115288604825) (lf 15101305049) (lf 86871082516496)) (node (lf 1302683) (lf 1630403) (lf 925799) (lf 12483584058)) (node (lf 15637749927) (lf 62128917192783) (lf 139104664395965) (lf 1597552))) (node (node (lf 112710479126669) (lf 12685058227) (lf 1558295504352788506) (lf 3424599)) (node (lf 100615985488007) (lf 103916399648923) (lf 1941733) (lf 10939990040)) (node (lf 12953297041) (lf 1630279) (lf 1666395090623021106) (lf 16912769148)) (node (lf 129205167022219) (lf 133605092909203) (lf 3547567) (lf 119861129461846))) (node (node (lf 44533509398543) (lf 101717107859607) (lf 68725987057749) (lf 3539297)) (node (lf 32437673615371) (lf 106115557187765) (lf 108807456308923179341512744) (lf 100066027552796)) (node (lf 1466531) (lf 8560262142083443769480) (lf 136905641320629) (lf 12482887738)) (node (lf 15906349229) (lf 16443482325) (lf 3408159) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe41a85410fb5 0x210629f85410fa5 0x18f4421c6b90bf9 0xcaa423c135108b) (w 0x1bd2424c135108a 0x212e41a880b0866 0x1912426c1030269 0x213e19686458bbe)) (q (w 0x181419685dd0c85 0x214e35486a690a3 0x132c27948558c82 0x216629f880690af) (w 0x19da42dc43d06b9 0x1a9e353885d8d52 0x4e442fc8430ce5 0x218e35c86a490c3))) (q (q (w 0x19ca432c2a50b35 0x217c25e48678d72 0x18c635c863090d3 0x61432786710c21) (w 0x21a409a486b8692 0x216642c880a90db 0x1472431c8630c4d 0xa1a437c341068a)) (q (w 0x6fc2864871851a 0x181e2ef860690e7 0xa2243ac1db0425 0xb9a43bc0d7034e) (w 0x90c171487981ea 0x1ff423d871490f7 0x21fe179871490fb 0x220619482f30e15)))) (q (q (q (w 0x1e7a441c3c70979 0x209a3cfc7a30a7e 0x4da442c53d0a86 0x91c00b48878206) (w 0x1ab4311488982fe 0x188e0c282330c12 0x1482445c29704e5 0x4e2446c20f00a2)) (q (w 0x974124488f817e 0x7d40fb85c49123 0xb54318863c9127 0x4e244ac2f50652) (w 0x1a8c32548978c02 0x13d2325c3490cde 0x10fc2d6466f8352 0x226e2bd856a9133))) (q (q (w 0x227619588450271 0x19d244fc2b9032d 0x12ec450c6b30d6a 0x1ebc3a380169147) (w 0x22962f086b08f5f 0x190c33dc67d0cf5 0x18aa454c4bb114f 0x22942fe45d98bb2)) (q (w 0x22ae42f84ba8bfb 0x22b635986b50c7d 0x19cc457c6b90cc9 0x22ce2ee86369163) (w 0x17fc319c6b50c65 0x22ce459866a916b 0x1d2e3d8874b002d 0x5a45bc8af0d61))))) (q (q (q (q (w 0x5a3e3c75f0f8e 0x5a3a7c74f0f6a 0x183a39fc77d0e7e 0x2b40c285ed0d1a) (w 0x183e2eb86508bdb 0x124e24b849306b9 0x216a24bc2bf113d 0x6a41064437886e)) (q (w 0x216e453832a8efb 0x166a44fc6b90c4d 0x227c31e48b990aa 0x18b245ec2771177) (w 0x181413b88bf8bba 0x137c27085c29183 0x2316354865e9187 0x232620588c78c02))) (q (q (w 0x1a9432dc6b90cb5 0x23362ec86009197 0x233e30288bf04f1 0xd72468c1a90515) (w 0x10a43bb448d891a 0x19ca469c76d0ed2 0x12ec20588d58cb6 0x236635a86b291af)) (q (w 0x16a22eec5dd0c09 0x1d7c24b4605887e 0x236e18083051046 0x4ca46ec223032d) (w 0x1d1c0cb48df9192 0x19241a447478fca 0x5f40bf82e28fcb 0x137c27085c491c3)))) (q (q (q (w 0x125e470849711c7 0x1d7e411875f032d 0xae615c82bf092e 0xafe39985410e4d) (w 0x125e3d185410f2d 0x175e0c285d70c25 0x16a2309c04d0425 0x89c46e48e18af6)) (q (w 0xcd40f982e291bb 0x13842b448e58602 0x23a618282e491cf 0x1482475c1db0419) (w 0x18cc31448ed83b6 0x23c62bd856891df 0x199a479c4cb0a3d 0x132c2b648f58d6a))) (q (q (w 0x198c303813091ef 0x18ac35488968263 0x5ec0bf82848c57 0x23e612f8284912f) (w 0x1efa47dc8c90271 0x237247ec7b90a7e 0x225e44b81a911f2 0x2376399853d0e61)) (q (w 0x84a47cc1a909f1 0xbcc38d48ff8352 0xbcc3c8490185ea 0xd1427d49038e2e) (w 0x214409c4905867e 0x76430982e6920f 0x1f242a387e68c27 0x1eac3a280168fcf)))))) (q (q (q (q (q (w 0x242613080b68e8b 0x242e26d84e10acd 0x20aa486c1d9041d 0x842487c5430a7e) (w 0x1c42488c19d044e 0x1c463c5872f01ee 0x1cbe17f823505c5 0x244e26e84e10b4d)) (q (w 0x1fca2edc5db0d1d 0x1a3e386881108fa 0x24560fa81ff0a41 0xb2e0c681930595) (w 0x18d434bc6a90d2d 0x1ae635c86928d53 0x64c16449178c7a 0x22b41944919831a))) (q (q (w 0x1a5435a86289237 0x22964528692923b 0x994172491f8b6e 0x1ab42e5492184ba) (w 0x61400186091247 0x1a5635a8694924b 0xa0a493c63d0655 0x172c0014283845e)) (q (w 0x218c2cf45cb8b9a 0x7cc0f045cd84ee 0x84a431c2130422 0x218e431817b02fa) (w 0x24a614a82970ded 0x133a2efc5df0c71 0x1ac2267c18109b6 0x15429246398c62)))) (q (q (q (w 0x144292492b80a6 0x72c109492d809e 0x76c107492f8332 0x15bc17685c69263) (w 0x1226244848c9267 0x83a246c2630b8d 0x83a49ac1f503f2 0x8c416b49378376)) (q (w 0x24ee1fc83e69273 0x195249ec3ff0b91 0x15c43ee46558d5a 0x250618285c6927f) (w 0x1c0a4a1c29d0f49 0xfec1ae470385f2 0x251e0c9822c928b 0xb324a4c44706b9))) (q (q (w 0x1a4c2ac42cd831a 0x9a42c846938bc2 0x166a4a5c5a50b5a 0x253e2b8894d885e) (w 0x142a48fc91f0ab9 0x25462d285a9038e 0x5a4a9c1dd0425 0x16e236fc6e70dbe)) (q (w 0x19222f0c5e10d62 0x19261a480031246 0x248e2df826b0b25 0x252a0c3c187002d) (w 0xa2a4a5c5a509c2 0x90c17549558486 0x1f7c07d870892af 0x133626d84cc92b3))))) (q (q (q (q (w 0x12e24adc37706dd 0xffc2b3485b90b6 0x257e24385c692bb 0x1426284843b0b49) (w 0x25862d281c70b51 0x10224b1c8bb0659 0x217c25c4965918e 0x30409a4967826a)) (q (w 0x25ae121856c92d3 0x17fa4b6c237050d 0xe1c324496f8d6a 0x132c2b343838706) (w 0x25ce45a82d892e3 0x9d24bac0f712d2 0xbf4194462b8c56 0x22e645c832892ef))) (q (q (w 0x178622c85e10cc9 0x199627e856f0b31 0x102c4bcc8d50979 0x199e4b7866692f7) (w 0x25be081845d109a 0xb8a4a4c4411291 0x4da4bec26304d6 0x1a41e0886990d2)) (q (w 0x260607b813492ff 0x84a4c1c47908b9 0x22c425c4937926e 0x195a4c3c45b130b) (w 0xc1c485d50c76 0x262e12185689313 0xb9a45fc8bf0cc1 0x233413a498d85da)))) (q (q (q (w 0x12e24c8c135131f 0x4e232fc65f10ba 0x4d242ec409118e 0x264e06688c99192) (w 0x12f202cc05d00b1 0x19d425c405d877a 0xd22359c6b30d6a 0xcc27a46518ca2)) (q (w 0x189e4338626932b 0x4e2433c8ad0b71 0x19f4330499780c6 0x19fc32289768cc3) (w 0x18be323862e9333 0xb5a4ccc9990971 0x217c09b499b85f2 0x22c425d499d8976))) (q (q (w 0x228e45185b89163 0x17824cfc0cd0269 0x19c434f45e18702 0x15de1a485770c9e) (w 0x10224d0c1c10511 0xc414549a3918a 0x6f42d649a589f6 0x15a24d3c50509ea)) (q (w 0x11624d4c57f0472 0xcc1b749ab930a 0x13ea4d6c4f309ea 0x170a439c4f310e6) (w 0x6fc28549af8af6 0x15fc11c856a9363 0x26d6081845c9367 0x164a327c64f0691))))))) (q (q (q (q (q (q (w 0x26de2b3856d04c6 0x183e1a4860f0c2d 0x16a230bc6a70b31 0x19f433549b98986) (w 0x26ee06682748cd7 0x147c28e8057071d 0x26fe1768334937b 0x170a4e0c30305c9)) (q (w 0x1a409b49c38926 0xa1c0178284938b 0x272615885a8938f 0x2422267c345099d) (w 0x60426649098132 0x93e0bf824e899b 0x163a1f2c34307c9 0x13842c8458f89c2))) (q (q (w 0x13460c084d08b23 0x9321b7c33f06dd 0x5f40f0424d82fe 0xe3e1a0838e83c3) (w 0xf9a1f1c34307c5 0x5ec0d743e78686 0x1636270858c835f 0x922125c17f0495)) (q (w 0x13842c9424982fe 0x14e626f85388b27 0x1432285c4dd0a15 0x137c29d450d89ba) (w 0x22460bf88908a77 0x256a49dc3431275 0xffc491495b867e 0x7360ba81cc9247)))) (q (q (q (w 0xe2227fc4d509fd 0x135428043898672 0x15e626c85788a03 0x8ca2bac4d90ae9) (w 0x135c297423382ee 0xcee19d83d68a5f 0xd9a0cdc1730335 0x5e42644367866e)) (q (w 0xf5e03b895282f3 0x188a15cc8db0571 0xcbc44b417782ee 0x188e19c89888993) (w 0xa1c1c3390705 0x175400145d38ba6 0x173e2e780028bab 0x612001c5d10005))) (q (q (w 0x182c0c245d18c12 0x182e30681848c13 0xd220c2c6110309 0x1ad42fb43498c9a) (w 0x179e34885e68bef 0x17e22f8c67d0be1 0x191c2f445f98cfa 0x17ce32385f28bd3)) (q (w 0x1a022fdc6470bf5 0x1abc2e7460d8d5a 0x182635786088b9f 0x182a001c6a30005) (w 0x1a341a4460b8d46 0x17be33885ee8693 0x193a2e9c6710ba5 0x18ec30e46118ce2))))) (q (q (q (q (w 0x189631d86248c3b 0x5a2eac63b0ba9 0x62c00b417b82f6 0x6060c080168317) (w 0x5a0bec17d002d 0x62400b417f82fe 0x18ee38e80168313 0x5a323c751002d)) (q (w 0x1d5c00b464d8eb2 0x19c637e80168c9f 0x5a33ec75d002d 0x1b0400b46818ea6) (w 0x260048196802f 0x65a007c00f032d 0x1d040cb40138026 0x134c19e8178832f))) (q (q (w 0xcf61a284cc82f3 0x248a266c4db09a1 0xd140c044d189c2 0x65e3db81968303) (w 0x191a31dc7250c75 0x1f0c32646478f72 0x193e3df864e8c9b 0x19f2338c7050ce1)) (q (w 0x1eec340467d8f8a 0x5e36480168d03 0x2242346c0fb1335 0x240bf469184fa) (w 0x40c4b446a3801e 0x1abe17983288d5b 0x1ad61f280a70ad1 0x2572360c0f9133d)))) (q (q (q (w 0xfe42b646c987ee 0x199c22f43f98ad2 0x37c06d81808dfb 0x1c7605083e48e0b) (w 0x4da3a0c5d50d05 0x167a2fec5b90bfa 0x15aa3a8c32d10aa 0x1d5e1178753879a)) (q (w 0xa123acc0f912d1 0x21c23aec5a709de 0x10bc4d147c3845e 0xa344df48558c02) (w 0x225e333845a90e3 0x2fc46dc2311321 0x25760fb853a9247 0x30442a49898a4a))) (q (q (w 0x266e061840890ab 0x21724d1c02b02f5 0x15624dfc42f0182 0x30420449cb8d2a) (w 0xca4499859a939b 0x198c32d86450d4a 0x27460348138939f 0x237a3a0c74102f1)) (q (w 0x166a46fc36300d2 0x21aa4e9c2750aae 0x116a295c52d0a56 0x163a296c0f908fa) (w 0x27562e185c904d6 0x101c4ebc3af096d 0x19a447a88c50cea 0x12dc46a840693b3)))))) (q (q (q (q (q (w 0x276422c83ad076a 0x127c1ae49d987a6 0x1a2429749db893a 0x27761e6845a8d13) (w 0x26da4efc36909e5 0x132c28e49e18996 0x16041ec856693c7 0x27962c1856887b3)) (q (w 0x16da4f3c3bf0979 0x229c25c49e98d66 0xde427a48a78652 0x3d4436437989f6) (w 0xc1417349eb88e2 0x27be179885a93db 0x159a4f8c4830971 0xe844de49f38b76))) (q (q (w 0x17124dec4cb13c6 0x97c12649f58ac2 0x27e617582e713ef 0x27ee2c1823d0ad1) (w 0xb9a4fec63d0659 0x28060ef89ff821e 0x149428e81d50a75 0x17fc47a852c9407)) (q (w 0x281e1218284940b 0x122e247848b06b9 0x147429283a512b9 0x182c30c81cc92bb) (w 0x282615883348c33 0xa2c144825d049d 0x283606f81ad1417 0xcb2507c4210b51)))) (q (q (q (w 0x10d41ae4a11851a 0x140c4ef44358876 0x13cc1bb89ac93bf 0x1134222835c9427) (w 0xf344bc8408888b 0x24542e4497993d6 0xbd419449eb8a66 0x285e17a832a942b)) (q (w 0x2866299830d0b91 0x286e2c483090b8d 0x93230ac6150335 0x287617182e70146) (w 0xa2a50fc0c112f5 0xaac2d44a218482 0x289613585909447 0x289e299831b0b91))) (q (q (w 0x28a628282b50b59 0x288a515c03112b5 0x246c2db4a238afe 0x90c0ea82e29237) (w 0x28be0ff85c6945b 0xb92518c0bf0269 0xc3c2514a338486 0x28d62bd89af0b8a)) (q (w 0xcd235ac6b50acd 0x132c4ef4a378602 0x28e60e2850a93bf 0x188c329834706cd) (w 0x9402380910baa 0x1024203845908b6 0x8843048620804b 0x1f9432a8388808f))))) (q (q (q (q (w 0x157c12985788123 0x14cc2e243678ab2 0x194e215899a8c43 0x266e1ae853113a9) (w 0x1a4a012c3d30049 0x153c1964693898a 0x22842db454f8b3e 0x27562b885b69143)) (q (w 0x128a353c6a70971 0x8742eb4a3b86a6 0x155c13a42198432 0x28f60668138843b) (w 0x13e24a2c3a11289 0x15f42b34a3f89fa 0x16862d086b49483 0x92123c24705d5))) (q (q (w 0x12e4339865b115e 0x290e21484bc804b 0x12f2522c1bb09f1 0x198434c46178c2e) (w 0x141416285ac948f 0x292e1ab85389493 0x101a526c3d30811 0x15c445c4a4f87a6)) (q (w 0x294644482e49173 0x294e06083d310b9 0x266a52ac8b305b1 0x16242d4499b8926) (w 0x29662c485c694af 0x18aa52dc5310b85 0x160c2e34a5d817e 0x272e4e5865c94bf)))) (q (q (q (w 0x1712530c2c10b59 0xff42c84a6383fa 0x299e24189e894cb 0x21ca534c0fb08b5) (w 0x2840bd4a6b8996 0x15043b34a6d805e 0x29c62a0877294df 0x17b2539c1d905cd)) (q (w 0x3ac1f78255011e 0x49422d81b503da 0x22bc194832b024e 0x19fc33986450bf6) (w 0x120c4cc40eb85e6 0xfbe537877283db 0xbaa2f6c2a50eed 0xbcc19545fb83b6))) (q (q (w 0x29be26585249333 0xbaa433c867142d 0xa944534a7583be 0x3fc2ea48a78866) (w 0x95c2db4a7781fa 0xd7212bc2fb0652 0x27ba17dc499092a 0x97c175449588f6)) (q (w 0x1a4430449985ce 0x261a430c4bd0182 0xfd42b349ef88f6 0x1cc1084a7987fa) (w 0x29f6081897e94f7 0xb9a53fc47913b1 0x2a0e07a8a8183b6 0x2132542c4cb14f1)))))))) (q (q (q (q (q (q (q (w 0x12da4b2c3d312ca 0xbd445344b788f2 0x2a1e23c84b8914f 0x171a450c5711141) (w 0x30447d4a898632 0x2a2e0d084f491f7 0xb8a38ec3f50e39 0xe8c1c74a8d847a)) (q (w 0x114a547c5250a3e 0x1722228c45106a6 0x6ba229c1f903fa 0x132c4c44a91837e) (w 0x684106498993c6 0xb9c05182e29527 0x2a5e07c8136952b 0x9da54cc2310ab5))) (q (q (w 0x15bc1468559123a 0x173254dc5a50b5a 0x13cc27d84fd0332 0x7e412f8320953b) (w 0x22f645e832c953f 0x922550c09f02fd 0x2a8e2b6856704c6 0xa22552c1d913f1)) (q (w 0x5ec1094aa78352 0xa5445e4aa982fa 0x8c4175877e917b 0xe942514aab845e) (w 0x1572556c5c70b8a 0x244c4104aaf8462 0x2ace11882729563 0xb1a55ac14b0e0d)))) (q (q (q (w 0x16a44b082650662 0x16fe2df8a24956f 0x13ea512c1ff0a75 0x219255cc02b005a) (w 0x37c5504865885e 0x262a55dc289050a 0xb741244abd8af6 0x17141d0825f0a46)) (q (w 0x148a55fc5310b86 0x170c2e2846505ba 0xb7423085c688cb 0x169c448846b0a4a) (w 0xd7421a837b0d6a 0x159c0538abf0686 0x2b0653c857b0ad2 0x1ad451a8439058d))) (q (q (w 0x9242e28465060a 0x6540c884df1562 0x2afc2ca8a791582 0x15ec2b48567014e) (w 0x14cc18685c48873 0x224412e84dd0d46 0x10e42d489610b4a 0x15a42b38343014e)) (q (w 0xe8c29244398af6 0x103c35a43a38a3e 0x63c0ed824888cb 0x159c053837b0a16) (w 0xe8c1ae4abf8ad2 0x159c1a18a7906f6 0x3342044ac189ba 0x2afe55f8ac09587))))) (q (q (q (q (w 0x1a8c29a81d50a45 0xd641c5844f058a 0x280a291c25d06a2 0xf74253852308d6) (w 0x224453c83430872 0x159c0538abf0b4e 0x29e42b384650ad2 0x150420387c888cb)) (q (w 0x1c1a203c6730cb6 0x148e3bf872701ee 0x1e3c39980f70e29 0x2b062918541157f) (w 0x2b1640585410f99 0x1f74383840713e1 0x231c4cf44078a82 0x101c3f587331586))) (q (q (w 0xd7c1f78ac1158a 0x7740bf81ab09f6 0x97c11e8261025a 0xea429a85050d46) (w 0x26242928a1309be 0x118425384af13c6 0x103c35a846b08da 0x29c1e683430872)) (q (w 0x29e421085690ace 0x1541c743a988ca 0x7fc292840785ce 0xe8c1ae83db0a3e) (w 0x258412e86a303aa 0x15a405385a91122 0xea42d284dd0686 0x33431543db8ace)))) (q (q (q (w 0x159c23586b488cb 0x14d41ee84068a6b 0x147c0ff83db06a6 0x22440ea83a30a4a) (w 0x25842d4825d0d46 0x29c1d485a509ba 0xea62b485670686 0xe8c28f8a2505cd)) (q (w 0x3c004864c87b7 0x88c00443dd903a 0x88c3514407844e 0x2439f4535844e) (w 0x832326c789001e 0x3c004817d02f6 0x19ec34c473f832e 0x83402689a29313))) (q (q (w 0xf4c4c349a3841e 0x1936009864c944b 0x1cfa53cca951345 0x29e4173473f8026) (w 0x18ea560c1cf14f3 0x4c3968009001e 0xffc2c7472d8e5a 0xa2a563c5c90b8a)) (q (w 0x8b2564c1a701ae 0x1e40c54acb82a2 0x1a9c2cd4acd80ee 0x97413d82c88d4f) (w 0xde41b74acf837a 0x2b4e26584f495a3 0x83256ac26505c5 0x13ea56bc1c1037a)))))) (q (q (q (q (q (w 0xc3450e4ad986be 0x24f649e858e95b7 0x218a517ca2f0b85 0x147a56ec21303a2) (w 0x2b860e88adf8a66 0x2b8e0e7893505cd 0x82a56ac25d15a9 0x1632572c1c1037a)) (q (w 0xf1c3eb458d927a 0x11ec38d493d8782 0x10cc3764ae788f2 0x1dc00b4ae99002) (w 0xa2a575c07900ea 0x74c1734aed834e 0x1c2c241880295df 0xf0436b4ae795ce))) (q (q (w 0x24fc3ec4af18fb6 0x2bce2bd85c4927f 0x14e232fc65f1499 0x17140ed8af5874a) (w 0x76c5474af78b8e 0x2bee0ed852495f3 0x1a3a3a9c56f0ea5 0x76c56b468f95ce)) (q (w 0x171457a85c695cf 0x2ae40d5821095eb 0x67e0cf8a7a95fb 0x2bfe014802f0421) (w 0xa241428b019542 0x16a41bd89b09607 0x26c42d64b058b4e 0x2c142c883fd06a6)))) (q (q (q (w 0xf241a883ca9363 0x25f402982e48793 0x8321e5c26304d6 0x782583c1f703fa) (w 0x2b5c584c211009e 0x2c2e0e081bd031a 0x832586c3050669 0xc242e24b0f89de)) (q (w 0xb045864b118b12 0xdec1bb88569627 0x2c5e28284f4962b 0x2c6627a81c50421) (w 0xb9a58dc357071d 0x10bc3704b1d8602 0x10bc33e4b1f8eee 0xac42d64b218dbe))) (q (q (w 0x10a421786ee9647 0x1bdc215880e964b 0x10cc3754b27964a 0x2c9c3f78b298fc2) (w 0x1ba421587c8964f 0x2cb613182849657 0x1bca2dac8a50b69 0xcd2452c8090856)) (q (w 0x832597c223062a 0x27c127404f809e 0x2232598c289050a 0x13c108488d83ba) (w 0x2934523855e809f 0x6fc1084b3387a6 0x8ec1724b35838a 0x68439f4b37822a))))) (q (q (q (q (w 0x169259cc4db067a 0x13841ad84dd089e 0x7645504b3b86aa 0x195a59ec2e505ce) (w 0x76c4be461d8c3a 0x8bc2b7826e8caf 0x49416b85b70156 0xbe42fb863311b2)) (q (w 0xd441ab844e8157 0x13361a284cc84df 0x1c72536c34314d9 0xffc2df44118822) (w 0x1c765928b288b7f 0x1a8a4a2c3411289 0x38457646a38026 0x26de48589b695db))) (q (q (w 0x287a506c0071419 0xce40484a1f8856 0xce64898b048123 0xe3a295c4d70a55) (w 0x15e28e851f00ae 0x2a92351c1970d45 0x3ec0754aa5801a 0x2c160fb853881d7)) (q (w 0x1be00185e500dd 0x15a22f2c7890c99 0x282a326c3f90b26 0xbf448d4b25834e) (w 0x132c4ca836e9653 0x3ec512499590ae 0xb2c19a4a2588f6 0xcc2788a90967f)))) (q (q (q (w 0x1f741e086d88067 0x2a46153833489e3 0x36c4b64b418e7e 0x2d1626f80569687) (w 0x2d2626d8b4786b2 0xce25a5c0290511 0x9141454b4d8352 0x2d341444b4f81b6)) (q (w 0x2d4e02989a296a3 0x2d5627a83790a19 0x5ea5a1cb430025 0x2aa25abcabb034e) (w 0x1f325acc0db01be 0x27521e1c6d10786 0xe8c29d46d185f2 0x4c5544b5b8a3e))) (q (q (w 0x65c203800f16bb 0x19f2203c223044e 0x2084004800f0026 0x2b4656884fa96bf) (w 0x1ebe00584b10f5d 0x20343f98a4d0fc1 0x20361c2845e8fc3 0x16da5b0c35f12f5)) (q (w 0x1cfa45bc52d116e 0x15625b1c30105fe 0x15c44114b6587a6 0xf725b3c821103a) (w 0x4c33e87c70ae2 0x19f65b38009001e 0x2400780130301 0x8d435147c789b6))))))) (q (q (q (q (q (q (w 0x2da6009817a96cf 0x28da5b5c197001e 0x15c44194b6d8446 0x81419a4b6f906e) (w 0xcd2397c2ff0e5e 0x15408f4b71844e 0x29e25b9ca9505ce 0xd345014b7583b6)) (q (w 0xb9a5bbc3450682 0x2de61758b670616 0xbaa5bdc0730425 0x105c0724b7d813a) (w 0x2e0625c872a96ff 0x163a5c1c42f1499 0x163e57a8ac71496 0x292e19e836d09f1))) (q (q (w 0x2d2a2c7c2690b1d 0x291c2ae4b4b8056 0x90c11a8590948f 0x2e1e0d38212970b) (w 0x21d25c4c1f9009d 0x7f428f4b8b925a 0x6a41424b8d96b6 0xa240d18b66971f)) (q (w 0x68c5684b91850e 0x116c3a985b69727 0x228645084b88ea7 0x268a5cac2271525) (w 0x29942d64b978236 0xb042828b998b4e 0x2e560ed8b949737 0xa7421780c30b99)))) (q (q (q (w 0x2e7611882748b9b 0x1f1a2dac5b50ab5 0x1f1a5cfcad515ae 0xb925d0c2ab056a) (w 0x15043744ba38612 0x3c00986de974b 0x1b7e37880090de2 0x4c00780090d01)) (q (w 0x67414446f1902a 0x240be4ba78566 0x12b43e54ba98026 0x3c00487449757) (w 0xa125d6c7d10026 0x3dc3854baf846e 0x2ece2bd85a69763 0x25ba5d8c1031761))) (q (q (w 0xc14171496f870a 0x2ede18285c4976b 0x2ee60cc81cb0419 0x1bae06680bf0dd5) (w 0x19c43a7847b0e95 0x4c004874e9777 0x40c37d474f801e 0x3e43804bbd81f6)) (q (w 0x1b840608768977f 0x3c00b47698dd6 0x1d3e402874e802f 0x9da1eec01307b9) (w 0x3dc5184bc1819a 0x2b7e0ea8ade9787 0xa125e2c2950651 0x14145304bc78562))))) (q (q (q (q (w 0x2abe1e98aae94c3 0x8cc2ba86250d41 0x15bc507423384a6 0x1692129c5b70972) (w 0x9222bac4e109ba 0x9ec1064625801a 0xd3c4db4a0f85c6 0x22da5e4c3450686)) (q (w 0x15aa45bc2fd08fa 0x64c1664bcb8486 0x295652a845c859b 0x2f363f4853d0fd5) (w 0x14ba5e7c1a9160d 0x11fc308452f8d16 0x1fac2a087c888ff 0x1a2e1c685248c23))) (q (q (w 0x11fa02ec43100b9 0x35c144447f8902 0x15545984481835a 0x13d459a8b5497a3) (w 0xa6c14885d697a7 0xa140168aa08523 0x71c59a804f154e 0x6a427d8b55038a)) (q (w 0xde41ae45d78cde 0x2f5e0ee820e97ab 0x1c44864bd9925a 0x2f7623c84ba97b7) (w 0x8425efcab915a1 0x16a25f0cb4b034e 0x68458b4be38896 0x1a225f2c4cb162f)))) (q (q (q (w 0x3d4238460b8c16 0x15b41fc83e48d13 0x2fa60cc827897cf 0x1d4e46c88f50ea5) (w 0x2a4a5f5c0630421 0x22d409d4bed9612 0xf1c5ee4bef85b2 0x2fc606585ca97bb)) (q (w 0x22c00f83730c91 0x16dc1ce803b07e6 0x4dc09a84b90976 0x19ec3588127024a) (w 0x18dc31885f90bba 0xbe407b848305ae 0xf1c454832c8077 0x210c31e8bc48117))) (q (q (w 0x11ec53443739462 0xf1e1f58578873b 0x171a1f5c25f0919 0x18c449c43f38af6) (w 0x3145f8448d8c7a 0x22a623c85b68af3 0xf1e2ad83c70abd 0x10e2350c6a102f2)) (q (w 0x29c1244bc58996 0x1a0e34186a097e3 0x1606265858117a9 0x1ca2350c84f0d35) (w 0x132c568484f8ed2 0x7cc0fe852097ab 0xa140278b0097e7 0x26c2580c1a9154e)))))) (q (q (q (q (q (w 0x171219cc33904c6 0x2c0a4d8c26904ca 0xdec51c4b03809e 0x279251cc8e11766) (w 0x16024f2c4cb0472 0x162457a45818a62 0x97c132828497eb 0x2fe60ce8b3097ef)) (q (w 0x1f6a5fdc05117e5 0x2092417c82f0a8a 0xca2442c885121e 0x15143d0490f852e) (w 0x7e419047a18f2e 0x15761e9855c97fb 0x1a025ffc0690fb5 0x27fa2a1c6470a86))) (q (q (w 0x5ec14549ff83b2 0x65c0098009001e 0x17d40824c0196ce 0x7dc17340038006) (w 0x14f4405410583fe 0xdd401a45f59012 0x4da01ac0810106 0x23641294081908a)) (q (w 0x20e42186730bfe 0x1ff2129c3e708e1 0x86c19648098a7a 0x263c4cf4c038526) (w 0x132c1d14c05819a 0x302617e8706980f 0x151441484cb1061 0xecc25e4c0b8a8e)))) (q (q (q (w 0x2dee0ed8b7a981b 0x158e2b185650751 0x159637d84af0e15 0xd8421383bd12f5) (w 0x18042ec8be8877b 0x303e21484b897d3 0x30462a2853d0fad 0x1b52609c37d006d)) (q (w 0x305649e86cb077e 0x28de51b81f31639 0x204a1e5c3cb001d 0x1edc3e889ad0a8e) (w 0x2c7626d835509ba 0x202a4b3c0f912cd 0x141427c4c178a82 0x4ac09482e49833))) (q (q (w 0xfec1bd844e8257 0x83a60dc5a90b4e 0x307e0e78c1d844a 0x1f54415c5411055) (w 0x24a42f686e08fab 0x24a44a186e48bdb 0x1da406186dc9253 0x26841084943880a)) (q (w 0x3c5d449a1833a 0xaf42d44ba9832e 0x15ec35a4c218b12 0x4c007811e9847) (w 0x28fe1af8a3e984b 0xa1c15982a91801 0x259e23d8966984f 0xf72614c8c71479))))) (q (q (q (q (w 0xe3429043dd903a 0x30ae0bd8284903b 0x230a616c009001e 0xd6e1ac835b0946) (w 0x20da484c4011211 0x47a617c71505fa 0x3e43fe4c31809a 0x2ea41754c338e2a)) (q (w 0x30941754c358d46 0x2d9c6134c379752 0x30e60d18b30984f 0x135626c84d50b31) (w 0x30ee1a2833f09e5 0x30f60028007023d 0x41608281d50a3d 0x2e8e0078b671745))) (q (q (w 0x2bba61bc6a3186d 0x4c00b4aef8616 0xc3461a40178012 0x98c3514c358612) (w 0x31062c385a8987f 0xc6c24f85370b91 0x30b63518c2c8a6f 0x2e42615c17f1855)) (q (w 0x2bca621cc270566 0x2e4a622c5330636 0x2e142d44c478996 0x312e1c785209893) (w 0x12b429b81d50a66 0x71c0de84f4989b 0x1c9c25787ca989f 0x4400a864698a3)))) (q (q (q (w 0x31563e38a8e98a7 0x315e38383071759 0x12bc5d4800f18a9 0x1d9c14b87da98ab) (w 0xc6c18c85e498b3 0x24009864e98b7 0xf4c2af4c5d801e 0x1ef44354c5f8462)) (q (w 0x2242435c755102e 0x29e2b38569014e 0x22462b38bf10ad1 0x147a4fac9f505c5) (w 0x8bc13c4bf183fe 0x29ae1a88a6a98c3 0x172256cc19915b1 0x7cc5d44c6388c6))) (q (q (w 0x319e07b813698cb 0x31a6351801317cd 0x31ae18a83130f8d 0x31b623d88ab152d) (w 0x31be0c9831315e9 0x31a2638c6a317cd 0x15a2639c4af0962 0x31ca63ac25f04d6)) (q (w 0x12b43a34c738f8e 0x4c6164747986e 0x15043c74c2d832e 0x2a3c5a38ba898ef) (w 0xe340c34b478f8e 0x160c57a41878682 0x306c2e34c798326 0x4c3e38c7098f7))))))))) (q (q (q (q (q (q (q (q (w 0x3c004874a98e3 0x206462e4c7d8026 0x1ba421987da98bb 0x31f63fb8c7c98ff) (w 0xf0436b84330d75 0x320625c84bb18fe 0x2ed2641c2ab14ad 0xd7c27c4c859752)) (q (w 0x5e3698016990f 0x1b4e53781f713c5 0x20f24f1c4790fb9 0x1f22644c6f90866) (w 0x12b45744c8b9756 0x25a2574c4b5164e 0x2602646c6e90a46 0x120c3ee4c8f8182))) (q (q (w 0x11e42784c918e0e 0x1c52278c4bd0972 0x3222649c8370906 0x13c62788c8108f2) (w 0x12ec63f83bf1095 0xa1a1dfc4b50972 0x2fdc5984c818282 0x325e07a8968992b)) (q (w 0x23c264ccab10d45 0x30e426748f18d46 0x40c4014c9b831e 0x3840c04c9d8f2a) (w 0x63c61c4c9f81ba 0x65c0048b689873 0x298c57a4b69801e 0x2384208856694c7)))) (q (q (q (w 0xc543104ca18af6 0xa240dd8b668c43 0xc144718b0d050e 0xc420b895a9947) (w 0x25b6069896c882f 0x32964c0884d0e15 0x68c653c1c509e9 0x2c8c0788ca29953)) (q (w 0x10ac3f54b23855e 0x22943f44ca38dea 0x1b6c2158708914b 0x250e13889429957) (w 0x316a577c10f15dd 0x443d74c5b861e 0xf2e27083ca8f5f 0x31325cdc18f1735))) (q (q (w 0x135c3054c4d95de 0x1606270858089af 0x1eba19cc9130671 0xa9c397460b802a) (w 0x37c06d817c8e5f 0x1f0452787ac8f5f 0x11ec35e4337866e 0x7dc5d447ad8d9e)) (q (w 0x1f063518c8483ef 0x25d2642c0fb13dd 0xd0c2b34cad85f2 0x32c60ff8b5a995f) (w 0x3c009817b15a1 0x4c2659c1970012 0x674475413181f2 0x32de120817e996b))))) (q (q (q (q (w 0x1e1265cc1a916a9 0x1f5a65dc7810852 0x32f642088270a8e 0x2dde0ed8b7714f1) (w 0x1c5265fc09f01c9 0x330637a8733191e 0x330e0d489051601 0x20a641485470fb9)) (q (w 0x33063f58cc10f1d 0x331640884290fe1 0x331e2b884c70b69 0x732664c4790ff1) (w 0x29a217bc2db05ee 0x18c445782d70eae 0x20dc2a087dc8eaf 0x2fe60c78bf89997))) (q (q (w 0xb5a61cc2ad1871 0x333e17c8ccd81ee 0x334615682271601 0x1d12368c47d0da1) (w 0x2a42669c64f0a82 0x72c16a4cd58626 0x2c241064cd785da 0x336611583349613)) (q (w 0x20d43f584291015 0x4c60988b8299b7 0x1e4a66ec2ad0e7d 0x27459e4cbb9976) (w 0xb8a59ec0e5002a 0x2cf266fc285040a 0x73c5d44b3d95fe 0x338e5b38cde99c3)))) (q (q (q (w 0x191e327853f0c8d 0x1ace23c86b31151 0x3396173830d1745 0x30940ce8ae5140d) (w 0xc24186811d009a 0x90c0ec887b05d6 0x33940e98ba2984b 0xb94120817c83a7)) (q (w 0x4243384ba385ce 0x7743454671822a 0x339606e8a208d17 0x339e0ed824105d5) (w 0x19dc32288530a9d 0x15343a8454f8cfe 0x15362a784bd0aa2 0x1b522a7c30f1745))) (q (q (w 0x56437a475182b2 0x1e2c2a3877e99d3 0x33ae1d0838e8f17 0x2e8a676c19d0419) (w 0x15c448f4a7394e6 0x28c052856c923f 0x312e0e88c4a9747 0xb5a677c6c90941)) (q (w 0x190c31b83290f86 0x84c0e08ce08f87 0x14c44e14cf18422 0x76417549c386a2) (w 0x9141ef856c99e7 0x1c1c667877e99eb 0x1aa449c4cf78e4e 0x213e4a1884e8d53)))))) (q (q (q (q (q (w 0x246a4a1cb730a49 0x1dfa48dc2fd0ae2 0x2adc1f94c7798ee 0x4643274ab78af6) (w 0x545514cf9822a 0x1e3267dc3450686 0x1d8a67ec77f0a8a 0x304441549299252)) (q (w 0x1d144b7874a9057 0x2e4070863b0d02 0x1a06081845a8c77 0x12923a5c84d0cce) (w 0x26f426583a50d92 0x221c33389b4894b 0x2d1626d8b4492df 0x33fe1a883530941))) (q (q (w 0x33ba404c8090ff5 0x33be4de84cb074a 0x34061e088ab1389 0x20c63ee85451061) (w 0x17823eacc110fa9 0x1b244db895d079a 0x32f44de84cb0a4e 0x1e5c17a85e188e6)) (q (w 0x150417a87a292bb 0x17863ea895d0bc2 0x32f24aeccef1979 0x922681c7d5094a) (w 0x58c681424987be 0x17863ea895d0bc2 0x340e3fe85410f95 0x137c17d45e18bc2)))) (q (q (q (w 0x26f44ef84a519de 0xbee65e85e10faa 0x2542252c09f0d21 0x13b42b345e18aea) (w 0xaec12446918b4a 0x27242d485670ad2 0x25462a088368493 0x26d217dc2fb1995)) (q (w 0x230409a4985930a 0xe941ec84a29183 0x2b121ecc9bd0996 0xd4451d4cef8952) (w 0xa8615085d09477 0x12d4682c3d91979 0x15043fe4d0785f6 0x22bc3408d029a13))) (q (q (w 0x98407983bf0ce6 0xdf41e6841b0d46 0x25c42b481bf159e 0x14cc2dd837910ae) (w 0x26f426582bf06d2 0x12741ae84b108e6 0x33bc683849f168a 0xdf665e82fb0faa)) (q (w 0x226a567c2b702d9 0x83220dc41b094a 0x99418e81f91126 0x13b420f83f7155a) (w 0x129625480a709de 0x1292348c691083d 0x106c2bd85a5159e 0x12c425482cf11c2))))) (q (q (q (q (w 0x12a42bd8a3b0bc2 0x224c531820c894b 0x9ec12e86a30636 0x140c19e8569014e) (w 0x15d416784a513b6 0x15ec2d288e112c2 0x1782053c2fb06fa 0x12a42bd8a3b07b2)) (q (w 0x276c2818cbc8637 0x15d42d280a70636 0x29e17d837d0af6 0xbec2548d050fa9) (w 0x132c1e689f28637 0xafc65e8681137a 0x2b141df8673115e 0x12a40ad82fb08e6))) (q (q (w 0xc6c3ea8d030962 0x2ef416b437d814e 0xfdc20d841e877f 0xe9428184ed06ba) (w 0x31ac3108af3067a 0x258412482bb0f8e 0x15ec47085750b4a 0xbec16780a706fa)) (q (w 0x92643f87a2814f 0xdf622a8b151979 0x1f4420dc5411031 0x12962f6832c88ab) (w 0x12fc1fd837d0fa9 0xbec18d849f086e 0xdf6053840f1216 0x276a21bc0fb0ead)))) (q (q (q (w 0x1f5418d849f168a 0xbec053837d0876 0xd3c25484a2814f 0x12a425042fb869a) (w 0x261218dc34d069e 0xd0c31d841f0842 0x1c9400a8011067e 0xe143da84050c16)) (q (w 0x14743d587b10f76 0xbec18d85bb0936 0xd0c1a08cfb0ace 0x11cc16780a7068a) (w 0xbee60487dc814f 0xd3e383852d0e4d 0xdf611e81cf0d45 0xb9220fc9ff14a1))) (q (q (w 0x29ea1bec2e706fa 0x3844aa443b8356 0x42c0be44a1835a 0x13b643d8a3300a6) (w 0x30622bac0a719f9 0x6ac27d460b8342 0x5f4171462186da 0x27fc20f88890216)) (q (w 0x2e840d18284883f 0x42c3a2463b8486 0x2bbc0074757821e 0x224e0ec817c90ff) (w 0xca410a82ed14f1 0xe941d088ec9217 0x1f54254895c8743 0xfdc1ff8bca92bb))))))) (q (q (q (q (q (q (w 0x22f605f88bc87ff 0xf624c2c0a718ed 0xcb24dec95d0952 0x26f465e490b9216) (w 0x2c1c4fa49bd8faa 0x141c63c8009039e 0x107c0d586211496 0x276c442830f11c6)) (q (w 0x26f44c2830f11c6 0x4dc5c049f392ba 0x18f432188430cf6 0x18c210843d094a) (w 0x70c1e4821306fe 0x1a8c11481bb038a 0xdac10a80f5047a 0x107c53c82e705c6))) (q (q (w 0x2d1a0e1c30f03b6 0x132c42b89fb0a0e 0x31340e1436986d2 0x12c424d847313e6) (w 0x261418788e313b6 0x1e7a0e1c95d137a 0x1e845008c4d06d2 0xc3c47189db0386)) (q (w 0x70e4ae8985137a 0x8f411182270e8d 0x238c0ed8bb514f2 0x26140e18405060a) (w 0xda63ea84b112ba 0x29e411e82270d45 0xc1447181db176a 0x70c3ea8369189a)))) (q (q (q (w 0x28e20e1c95d130a 0x1f1c47843698382 0x12a4258816c86d7 0x2bcc0fe8a7882db) (w 0x258461b830d039e 0xd6c0b6843f1842 0x15ec4c284a90962 0x38a0b6c95d0386)) (q (w 0xfdc34884b1187a 0x12a451d8aad0bc2 0xb0c0fb89ed152a 0x10d447089610576) (w 0xc145db88e3074a 0x70c2bd898502da 0x2c1453c40e392ba 0x5b62bd830f14c6))) (q (q (w 0x1f1c11e812905d1 0x5b421c85330a32 0x276c2bd849f0a12 0x126c51a830f11c6) (w 0x70c071849f093a 0x1c9a071c95d130a 0x21ea0b6c797120e 0x21ca029ca3300a6)) (q (w 0x30944aa841d193e 0x28ec1ad84b10352 0x14c08f41c38952 0x33d44c584d11466) (w 0x257425881c3067a 0x13b208fc0e30aea 0x90c08f830f15da 0x47e071895d0aea))))) (q (q (q (q (w 0x28b20e1c2ed1139 0xe8425142e9861a 0x4ac25480e307fe 0x38c4c28243023e) (w 0x142451185e4823f 0x127c62289db086a 0xc72095c7890af6 0x103c55689151366)) (q (w 0xf642f083fb128a 0x15d409584a91476 0x15ec07180a70f12 0x1f1a095c95d023e) (w 0x14c184830d0c76 0xf7c55e84a10302 0xa1a029c57b1796 0xba45d088e10822))) (q (q (w 0x90c5e58053067a 0xcf2029c57b157a 0x89c6508c9f111a 0xc542f28b5119a2) (w 0x10d41d28af30626 0x1e2409582b11392 0x38c08f857b00a6 0x1eea029c0a712ba)) (q (w 0xd141a085450a3a 0x1eac18d85670b76 0x14e02983450686 0x1a32053c93f0fb5) (w 0x2672071c6d10c72 0x12ea08fc3b7075a 0x181c33981370766 0x47c22e866d115e)))) (q (q (q (w 0x2bb406e817c823f 0x2b54143412b8516 0xa22174cc0116ce 0xba6174819d15ae) (w 0xa040bf80290425 0xa45c3431b8482 0xf261a28cae86ff 0xf663b4884f0e3d)) (q (w 0xfee35a857f18d1 0x1c9a1ffc8c70819 0x103e3e4876708ca 0x1dfa20fc02b035d) (w 0x1c1c39386e9195a 0x22cc53444398fba 0xb0415d873e887b 0x1f2c1e9834e893b))) (q (q (w 0x2efa1a7c7c90fba 0x2872250c135109a 0x129658683050576 0x129415d88e319c1) (w 0x129658683051626 0xb1a268c1db1285 0x85458044ed84d2 0xaac59685a88a0f)) (q (w 0x2b440e884cc8a13 0x15d6112843b041a 0x20607b80811331 0x4b2283c5070655) (w 0x44c5bc45e18402 0x18ee0e08bf88c73 0x1a46002800d01c9 0xfc61f8808d0c91)))))) (q (q (q (q (q (w 0x4d2324c5dd0269 0x23605d80ed011a 0x2d4a05dc11914e9 0x7e463146d1801a) (w 0x1e6a38fc53317e6 0x9045be4747949a 0x1e261bf80e48ed3 0x2e0c2b888cb1299)) (q (w 0x2b8c49b800e8f3f 0x6a427d47bb83b2 0x21ee1548286909f 0x231e08a811b0965) (w 0x12ac57c89ff09a1 0x6b44d244d1894e 0x9e456c840c9197 0x201a478c5d9118a))) (q (q (w 0x201e1af836309f2 0x171a4a1c3d308bd 0x16242d4894584ca 0x1aa63548aae92bb) (w 0x2616007800916b9 0x1e3a4cecad51439 0x192c24249a58462 0x1bf4360442d885a)) (q (w 0x17b4494448581f2 0x192e61d89ac8bdb 0x1e0a494c4890b8d 0x16a2250cca50942) (w 0x67458149bd95aa 0x76c48549db856a 0x40c31e877f13db 0x3345e088c1113e)))) (q (q (q (w 0x32f40d4876718b2 0x27ce0cc87ab0faa 0x2f024fac1d11751 0x6640d4876718b2) (w 0x288e0698c4293ff 0x6640d48bc10ecd 0xc141958796945b 0x31643cb4a3585da)) (q (w 0x273621789cc9473 0x3a525c15d0e0d 0x2e2c49a8c750342 0x29bc54784d100a2) (w 0x13460ed84a70996 0x26ec117830f05c5 0x18bc14e879f0fba 0x29460608b830cc6))) (q (q (w 0x29443b3899711fd 0x198c30387590e0e 0x2de24cbc0c11706 0x1f441148b7b0eae) (w 0x2d2c03d4a5183b6 0x5b4176828d1402 0x56c3cb8a51113a 0x83410a80630e4e)) (q (w 0x8bc1714a0183b6 0x18f41a7855f146a 0x17fc42188f50d2a 0x280438380f90276) (w 0x1f2c3e483d30e4e 0x76c106821500c6 0x1e5c350855e9403 0xa2c111828d045e))))) (q (q (q (q (w 0x280405c8c43154e 0x2f7c10684c5042a 0x76c3e888ff0352 0x1a863e587c907a6) (w 0x3164383815b0f2d 0x18bc09d89bb01f2 0xf4c2af869b0c0e 0x29a500c767019a)) (q (w 0x1a5431e8559146a 0x3d409d85ff1086 0x28041178aab05c6 0x18c5ef8215098a) (w 0x1ba41e98875041a 0x1f6c0ed87d9132e 0x28063e48767019a 0x28040b389f30f2d))) (q (q (w 0x1f644cb86e90d42 0x1f2c3e881db09a2 0x12ac39387c9094e 0x32f43ea84a90fb6) (w 0x265e08186488d43 0x72c2628bdf0425 0x9e416d855f0332 0x265c31686370d32)) (q (w 0x1f2c08183d30462 0x12a43e480cd094e 0x2c624f9c4ab0e4e 0x1ba2500cb5517be) (w 0x28b43cb829d02ce 0x12a43e487db13fe 0x18b24ffc4ab0e4e 0x132c50089ff0c92)))) (q (q (q (w 0x1d9c06689f30fb2 0x32f43ea84a90f92 0x1c9c350877f0206 0x192625387cb0956) (w 0x2fdc28c8ad71759 0xe042e385c313d6 0x40c340845f08e6 0xacc15489f48b87)) (q (w 0x273403186e911fe 0x19a430388c50276 0x8bc5c785c30cda 0x15642af856f014e) (w 0x1f6c3e889970d32 0x6a425587270206 0x132c3ec83d3098a 0x129c3e584a90f92))) (q (q (w 0x15d403d8adc8b87 0x1c00682b30d46 0xa2c50586e904ba 0x170c05c80c1154e) (w 0x19240d48a010996 0x1f5465e86a10efe 0x1c9c25487c90fa2 0x18740e645c38956)) (q (w 0x1241ca81cd8712 0xb5c340845f03ce 0x1a642ef866b05b6 0x79e081855f0d36) (w 0x1a44109837f00f5 0x2e8415b81d10aea 0x1876266828b171e 0x8bc30e82310ecd)))))))) (q (q (q (q (q (q (q (w 0x1314266850f03ce 0x1f243ec83d30e4e 0x282c4f987668c3b 0x13ec56880070062) (w 0x170c3e584ab0c3a 0x12a43ec877f094e 0xe5428b80908c3b 0x317c02183ed06e2)) (q (w 0x1034340845f05b6 0x18cc34a813b1586 0x18a42ee86610cd6 0x33411882790c5a) (w 0x18740cc81a90ece 0x1c9c3bf81030f9e 0x1f243ec83d30956 0x210425387cb0952))) (q (q (w 0x132c65e40918fae 0x11f43a943718faa 0x17fc11787dd05f2 0x267c6028ab70e0e) (w 0x1d9c26084c302c6 0x12a43e482b10586 0x1c9c3bf81030b86 0xa3425387cb0956)) (q (w 0xfcc3ee42c38122 0xca450a82ed07db 0x1d9c15b86e88a2f 0x1c1a30ec99f12d2) (w 0x145c17987dd0936 0x210c31e8329142a 0x307224dc28d0c3a 0x126c3cb451783a2)))) (q (q (q (w 0x170c25487c90586 0x12ac393877f0206 0xb0e04884a70f96 0x1d4a24dc57b1371) (w 0x18cc67b822f05a2 0x11f4393877f0206 0x17fc64642d18e0e 0x1f740b1843905a2)) (q (w 0x1f243e580e90936 0x170c25587270952 0x1ba41618091094e 0x21043eb42d182ce) (w 0x210c31e85068873 0x1eac1b989690ece 0x72c60387d48a0f 0x16dc23e8a4a8c3b))) (q (q (w 0x187416c86310d62 0xd7417a85070dd2 0x15bc2bd857d0fba 0x12a43e487d10f56) (w 0x12ac393877f0206 0xb0c04884a70f96 0x10e428182d10f2e 0xbd41f645b78b86)) (q (w 0x12fc374850705da 0x10e42db85a917c6 0x40c2e184a90f92 0x1f2c25587270efe) (w 0x1e5c1618091094e 0x141c42043ed85a2 0x112c3ee86e905ea 0x1e5c1f685ad1766))))) (q (q (q (q (w 0x40c04882c305a2 0x129c3e587d70efe 0x12ac39384a90f92 0x30437440918b86) (w 0xb0e210844b149a 0x13e426281991535 0x131427a42d189e6 0x1a545e085590332)) (q (w 0x1034331865d0c5e 0x15bc06682d106be 0x112c15b85a50ece 0xf4c14684ab0e4e) (w 0x1f2c25487c90fb2 0x2b7c3ea42d1894e 0x313c1a98bad0b22 0xfb613487ab135a))) (q (q (w 0x19842068a2d190d 0x156434d86990c5e 0xa342b783ed098a 0x17ea1f6c7c90fb2) (w 0x157c279c22f192e 0x131426686070d2a 0xb0c50986630cba 0x1ba406083ed0b4a)) (q (w 0x1eac3ec83d305a2 0x12a43e484a70f96 0x2442e184ab0e4e 0x132c3ea42d18872) (w 0x13443ea43ed8872 0xb4404887d10a0f 0x272c16142d18872 0x26543ea45b787a6)))) (q (q (q (w 0x15bc26285b70fb2 0x16b42d384471426 0x1f2c3d5843905a2 0x1c9c25487c9094e) (w 0x1682168c5c30956 0x10e625484a70882 0x76c1ed892b151d 0x10e44708091094e)) (q (w 0x1f542e182d107da 0x12fc52d894887b7 0x141442043ed8b52 0x2b7c1f68589175a) (w 0x147a21cc7d10f56 0x2443ea84bf83b6 0x1f540ed83a28b43 0x24ac08245b78122))) (q (q (w 0x16dc501853b071e 0x129c3ea84390b42 0x1f5c2e1809105a2 0x181c2798b32820b) (w 0xb0c37486630182 0x1c9c2d48be30842 0x1f2c04885c30956 0x1f241ed87d9094e)) (q (w 0x41426287d50952 0x21fc58d8bf28587 0x25f41068591175a 0x1a64335834f03b6) (w 0x12ac161856f0ab2 0x1f641e980910fa2 0x129c3e584a90f92 0x170c28284c50faa)))))) (q (q (q (q (q (w 0xb441ed84cf09de 0x28645d642c3820a 0xb0c1f684930b12 0x41426785030a0a) (w 0x1f443d583db0faa 0x41616880910b86 0x5b2161c1db15a9 0x18c10680c1042a)) (q (w 0xadc47f81a90dd2 0x5b614687270562 0x245438383810909 0x5b43b38a1d0616) (w 0x32f426887d907a6 0x1f441618bad03aa 0x12a43e484a70f96 0x71c04884ab0e4e))) (q (q (w 0x1f5416885c3020a 0xde413d85ac8123 0x97c2b541058a06 0x7445f842c384d6) (w 0xd3e1568b7085a3 0x2db41a78ce30669 0x674027807a87b7 0xbfc1ed43ed9222)) (q (w 0x3044e84439832a 0x5a40b386bd0db6 0x13ce07c8a308927 0x8e42accb8f0fcd) (w 0xfac2ac45a1854e 0x1fba2dbc2a70982 0x98c3c080e31372 0x1c24153822f046a)))) (q (q (q (w 0x16dc3f8855902c6 0x12cc15385a10fda 0x16b2071c457025e 0x29e22acc2891456) (w 0x16860e783010446 0x13b62d284ed0b59 0xfe4052846d07c9 0x8f463a82e50ada)) (q (w 0x2b7c0fe8b768b6f 0x329c54945c383fe 0x107c106461d8342 0xe2c476441f841e) (w 0x11ec22e46498a62 0x1a6e0c98bf48cbb 0x11c22d7c4450b5d 0x2941f246a18226))) (q (q (w 0x1cfa1f2c3f708ce 0x2032183c30b060e 0x1dac3b3877107a6 0x22043cd44678eea) (w 0x12f446a8a4c8d63 0x3ec32e46db8856 0x7ac12c89248cbb 0x23407681b70032)) (q (w 0x6de09c80ef065a 0xca410b821b0541 0x132c54742178656 0x9660d48cbc8437) (w 0x2212150cb5b1109 0x193a3b8c4cf0a3e 0x32f23c0c10b021e 0x7e462e47e7954e))))) (q (q (q (q (w 0x2036132820d15ae 0x21fe3f381d904b2 0x1efc109804d14e5 0x9640ec887f000a) (w 0x2c0c2d08cdc90ff 0x96411a82410a6a 0x2712440c7bf1032 0xcb431e884310f2)) (q (w 0xa34106880d042a 0x1b5403c87330fae 0x8d412c8cf100e6 0x90432788190fce) (w 0x21e644087a310fe 0x21e443fc1db0fa9 0x317243cc2590516 0xca2440c2a90566))) (q (q (w 0x33e467941b7836e 0x21e406d80df0c9e 0x249602682ea81bf 0x23ea4cbc1d915ca) (w 0x4ac1af87eb085e 0x33c456b84f900c6 0x37c3998997110a 0x31740e081c7196a)) (q (w 0x9f413f88190f7e 0x20d444086f510f2 0x167c51f8884932f 0x196c42988750816) (w 0x241c31e864100c6 0x10bc59e8215065a 0x1ccc41a80b90fd6 0x1c411649ad8dea)))) (q (q (q (w 0x7644e5c04f0426 0x2d6409589ac939b 0x9fc14687bf0426 0x26b24f9c87904fa) (w 0xa43278ce501b6 0x9fc14689cd13e6 0x9940c7888110f2 0x22064cb82a70f46)) (q (w 0x220415582b518b9 0x265e42383289103 0x22040e7880d05c5 0x9fe43c827f04fa) (w 0x84c1bf804d0c9d 0x21243d1488190f2 0x268c4c2821505fe 0xbb440c87bf126a))) (q (q (w 0x193c02680f50e66 0xbac440819d034e 0x21e43b480b901be 0x1e8c44e87329093) (w 0x18c10a853500ee 0xa04109820d0636 0x1efc1768849046a 0x21e43b480b91032)) (q (w 0x84c026831a8a6b 0xb8c173831b8502 0x14d643c87bf0a6a 0x76c26685d71109) (w 0x25aa2ebc7bf0a6a 0x281c0d48a6d067a 0x9fc2eb81d903b6 0x193a29ac53510f2))))))) (q (q (q (q (q (q (w 0x193a06ec0dd01c2 0x21e40ed876906fe 0xa0406f45d78faa 0x76403b821310f2) (w 0x105c30540df8bae 0x21e43b4ccbd1452 0x2e245b348498a6a 0xa142eb88191092)) (q (w 0x21262eb861304fe 0xa042eb81d91249 0x175a440c84910f2 0x211a440c881121a) (w 0x854175832b01ea 0x76405c82ed1102 0x21e414087330bae 0xb8c06f87a31092))) (q (q (w 0x21e414085d703b2 0x25f462e40df9092 0x67406f8b6d169a 0x14d42eb81d91092) (w 0xf4c42a40df84fe 0x175e17a8a5484ff 0x1e3a358c6b10f05 0x5aa423c7fd0206)) (q (w 0x17042dd849112be 0x212650284f28b83 0x2f0c42ac8b5199d 0x2d8c5a048798462) (w 0x10e615384389103 0x88c0e78301141d 0x22fc5ce430196da 0x243606188bf8816)))) (q (q (q (w 0x24965ce88bb1429 0x1b8c3c880c30db5 0xcea4afc7830f0a 0xcee205840d07d2) (w 0x1f621f4c3b90815 0x2fc48347d98a82 0x6ec43a49ad852a 0x28724f9c1db041e)) (q (w 0x2be24fac5c712fa 0x8a40388a93099e 0x30c24ffc9f303b6 0xa5452e4a038146) (w 0x21e04380f2940b 0x110e22184491335 0x16ba224c85f0269 0xaf458885890a62))) (q (q (w 0x3341ff8a3c8b5f 0x266e5148cbc87ff 0x266c503cb6d0d45 0x266e13e8913046a) (w 0x9f44898235140d 0x2c8c5bf84f8940f 0x283e0c68b9b0a0a 0x283c1138cb51109)) (q (w 0x904121899b140e 0x14ea4cdc0290502 0x16ac2908b8506ae 0x182c28284cd082e) (w 0x90c0c68cbd162e 0x16ae02881d904fa 0x142c1a9837b1891 0x281e11a82431732))))) (q (q (q (q (w 0x29cc02781f91399 0xa42d580110502 0x16ae03b899b009a 0x6042718afb0a85) (w 0x241462945438682 0x9040bf82810a86 0x266e52384088a87 0x13346328ca91109)) (q (w 0x90c43a8be106fe 0x150c5a58281046a 0x1f522a1c27d1226 0x22b445449cd9432) (w 0x1d1c3cc48ad8656 0x283e651880a8e8f 0x184e2a182810c25 0x23fc10581c5140d))) (q (q (w 0x8d41218b990b56 0x150c0ec828104fa 0xb7c3b481d28417 0x150c13e89130c26) (w 0x30bc19541d38416 0x1104620420b8f46 0x30541e1880a84fb 0xa245c883388503)) (q (w 0x8d412186a3056a 0xadc59d42df83a6 0xd3c35143399226 0xc0411a830511c6) (w 0x32e429f88128787 0xf6c113853509b6 0x14a466343db866a 0x32e45ad88130de2)))) (q (q (q (w 0x1d7c1ee87c71932 0x33b2220c22f0d46 0x90c29a8441044e 0xf6c17682dd046a) (w 0x20521edc3c30602 0x1ae42ad84c7097e 0x10cc409859b0d4a 0x1b7c26e84df09ea)) (q (w 0x1f1c3a78b5f0cfa 0xabc15686a307ba 0x8bc1ed828d04f6 0xf0c18082350486) (w 0xac455882de84f7 0xc041e1827b0b2a 0x10e40ce8c2c84f7 0x2f1c55882df91ca))) (q (q (w 0xf0e13d85950562 0xb7e13d82df0509 0xf6e04e8ce71109 0x1fdc40c8bdd002d) (w 0xbac368811d0456 0x19ec1ed817b03b2 0x1c3c24189d50d6e 0xa1c14282ed0606)) (q (w 0x262c1ee87b7138e 0x644472819509b6 0x138426f8bb71046 0xcd20c8c821171e) (w 0xb7c402819119be 0x20620c8c3c304f6 0x137433788130a7e 0xcbc17142df89b6)))))) (q (q (q (q (q (w 0xa9c18088811752 0x9ec0c882df055a 0x2e3c10287708323 0x26c466a8263050a) (w 0x30b213dc5c50b06 0x12b402942df965e 0xa342b786a680a7 0xabc0298b2705be)) (q (w 0x11cc13d858d05be 0x238c1a785c50b92 0x159c23086b484f7 0xab458142af8d92) (w 0x78216fc227033a 0x13c1068b0310de 0x786113819d055a 0xc0639f832f1859))) (q (q (w 0x1f4418a83130836 0xc5418981e10602 0x2c0a13dc19104f6 0x6741568bf90792) (w 0x16f41898301044e 0x191a180c4df062a 0x65c3e3817b16aa 0xc0e0048013001e)) (q (w 0x35c07085c10965 0xa240a08cd50456 0xa9c14283eb04f6 0x181c09c82be865f) (w 0x18c60a84bb0cfe 0x8ac1978c2b12a6 0x50405c8baf19aa 0x11cc1318c6f0512)))) (q (q (q (w 0xcbe153828507d6 0x23f21e1c65f0ff9 0xc0c12c832f120a 0x64418084df069e) (w 0x14cc442430384f6 0x20fc13d8303179e 0x323c42f89f084f7 0x12b43f786f715d2)) (q (w 0x59440084af0e6e 0x120c07b8d010dae 0x20043ed84af0e6e 0x2ba41e088608607) (w 0x57c0ad86d70dee 0x1f6c3f783030e32 0x200425784ad0e6e 0xcbe68087da8607))) (q (q (w 0x53c36b87370206 0x1e4c181847902be 0xf6e13d883d0322 0x1c6407d8479065d) (w 0x9ec41e830307b6 0xcbe36b81910f26 0xf4c2b784371071 0x13c46428a670ce6)) (q (w 0x12c40a987ef164e 0xc0c23c832f0e6e 0x1e4c1ed871905f2 0xcbe13d883d0322) (w 0x55439b811f0fb5 0x1c6407d8479065e 0x9ec41e830307b6 0x2eb2181c1910f26))))) (q (q (q (q (w 0x5c39681031a02 0x2fe45e48b02802f 0xab6113819d055a 0x8ac39f841b1759) (w 0x31543784017802e 0x12c45d68545163a 0x17943af8479002e 0x12c43e44017855a)) (q (w 0x38e0718728865f 0xf6e15380d90fcd 0x8bc11c868d0e2d 0x1cd417c875287bb) (w 0xa1c05c81350df6 0xf4c30385df07ba 0x12e44c3867f0cea 0x2ef415380e30852))) (q (q (w 0x20ec11c887a81c7 0x261c4b383d30172 0x331439c871b0fe2 0xf6c0a98bbd01c6) (w 0x38e13d830302b6 0x1f7411c8c0b17cd 0x1ce41e98b431076 0x65422b8c8f190a)) (q (w 0x1ab439c43db880a 0xa9c1ed871b029e 0xf6e25c867f0c0e 0x1ce43ee8103023d) (w 0x32241ed87f10962 0x2e43f343db8df2 0x19fc30382a7109a 0x10de15f841b8972)))) (q (q (q (w 0x1b74081811f18fd 0x38c18184370866 0x2ac16187ec8867 0xbe433a83cd1142) (w 0x256438484b9130e 0x10cc258814f0e3a 0x38c15384570606 0xf742b8855c8157)) (q (w 0xa9c0a78c81045e 0x19cc2ef86b9057e 0x10a425c841b0cfe 0xab407183db0156) (w 0x64413d8303002e 0x40c4bf87dc802f 0x57c64487390db2 0x11e4347815b029e))) (q (q (w 0x31dc13d8457002e 0x7443ea40178322 0x2ae1118259041a 0x133465c4017802e) (w 0x2e3c28489530472 0xa82071c2a70352 0x2a44267827b040a 0x98c12f823916a2)) (q (w 0x2ac1448287154e 0x94a12cc2a7158a 0x148429d8357074a 0x81c02884cd0966) (w 0x38c026827b1972 0x364078818b0a12 0x63c56280ab10ee 0x2c045d782590282)))))))))) (q (q (q (q (q (w 0x2e3c11c81a9120a 0x2dba078c2a7197a 0x305430b893f0a82 0x13f45628303164e) (w 0x177c16d8c76840f 0x305407a84bd0cfe 0x113c1ab8061025a 0x272460d85030842)) (q (w 0x13ec28c85c5040e 0xc443181cb11f2 0x39434887891696 0x132456280ab0322) (w 0x98c1178baf032a 0x5ac5c7823904c2 0x8ac12c814101e2 0x32f40d489051602))) (q (q (w 0x12c0964031854e 0x1434071804d19fe 0x23e4284818b04f6 0x12b420e841501c2) (w 0x984078816b0062 0x2e3c2648baf0456 0x32f40d489051602 0x63c56282590282)) (q (w 0x30b2018c2a7032a 0xc405582b10672 0x2f840af83ec8097 0x89c0f08301063e) (w 0xac45588c2d069e 0x31f2030c4b10b2a 0x18413d8017055a 0x2b140558191095a)))) (q (q (q (w 0xccc39f40178062 0x9ec1568b1d185a 0xc456280ab0322 0x56c0724061802e) (w 0x2f841448149002a 0x78416f8301063e 0xd3c113819d1222 0x5c03082b10096)) (q (w 0x5e0c880ab0062 0xc60dd83691661 0x12e0de89211751 0x2b440028ab915b9) (w 0x30c20540618352 0xcd2070c42b0157 0x83c5b181cf093a 0x2db40ce8b6681c7))) (q (q (w 0x2602078c289050e 0xa2411780b910aa 0x22a20a0c2b1178e 0x236416b86810aae) (w 0x40c2ff863311ea 0x5a0a4c479110e 0x1cbc5b541918122 0x74c142819d034e)) (q (w 0xac44898b6d01e2 0x6760e9828881e3 0x7d402587c711cd 0x9940de824312ae) (w 0x6041a1896a8377 0x6ec51941d382fa 0x6ee12182870516 0xde20f0c19315b5))))) (q (q (w 0x67414241f58356 0x7de26f81f6833b 0x19c2103c5030911 0x15ec2b342538232) (w 0x9ee02982ae84b3 0x1b42150c2a912d9 0xd644e142a78022 0xabe2e184be855b)) (q (w 0x2612161cc3b1425 0x5d430c4197832e 0xb7e170831a82eb 0x110a17cc1950b5d) (w 0x30409843018896 0x263 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,15033966775),(18,156547503123621811077211596800599509188642),(24,5132066193383534382035100669190313),(25,128106460790951),(26,5517469059042582719095983793340422),(29,2535548817783202240660741470543901),(35,277328793864097631546246447120),(37,68915671633577930871070874),(39,11812520075),(41,16309264599),(43,1062978719844090060),(44,61057026490673648194666635),(46,1585333595798102089),(48,8523413693229826498733),(55,193138594659002634868287946758),(64,2398342468350616248334),(65,86749614864629408065093692),(67,65288783350142316842197135),(69,34155733486830477442940945),(70,86448526675474818955157523),(72,1843278),(83,1135043461780512846),(85,12617969311017995788313),(93,1058448728715944075),(110,968374535333167216),(111,12550856816),(112,12618009843414642122777),(113,75264044855605821913235598),(117,7159938205905548295122350609023005),(120,136902151200951),(130,75264155684704996470218931),(143,3579082731498452017178),(149,64986920965243517267132554),(152,299616249482075198741457084430),(160,616552476987171779996719243293),(164,309519770017737200168606097422),(182,616563961856321681208038318158),(186,32040223802813787805122570),(187,282280554095039643588122443794),(188,194620672491619),(189,873790146729820294),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(194,14905419600110310195234),(195,8670956114573656211590),(196,873793445264703622),(197,873797843311214726),(200,12953509966),(203,1026919682631073934),(205,1324114368224616454),(206,1121499123901980838),(207,96768365830279),(215,1035927981128999046),(219,29233222134314316329596799643072931737703702249482),(221,1094477526070411414),(225,6973162020228349214734),(230,32039412254177978139107338),(233,73449143448125039587704966),(240,9335142475223409205418),(243,2332739577330310856690096788619295),(246,4612122915974116999197),(250,127008761258119),(251,130304208887976),(259,626472924107896624986814374082),(261,11807051219843796566064),(267,960738189015586725194300145681),(268,123616834470152191827386402),(269,8966176092743498285194),(270,93696068076206599713513494),(281,36272091640008663909163026),(291,1094477525197996179),(292,864776897878794299),(293,1089973376620331187),(294,1089971177462849682),(295,1089973376486105234),(297,842260551895662620),(299,14020966716625669070901),(300,1139547611231699154),(311,1008925627905581208),(317,134156727894237),(318,1139547610023633080),(319,86744892187379471762055193),(320,15033565265),(321,828762947891413043),(328,123617129618052973334986786),(336,100617461899411),(339,11812429963),(342,9335151508813828956354),(343,129207784399021),(348,7121285487298574753916),(351,1294366),(353,1044962122311344342),(357,1116994424628682904),(358,1116998273120706712),(360,129207784415405),(367,7158178974346952007831),(372,8412557571358731878550),(379,6369414459848823588067810228781066),(380,626472924181688086187300266137),(381,1134992873239355453),(384,626470808561485763232178651289),(387,8412566580757278294173),(407,10671013966),(411,12618662935181008764995),(413,846853145309220564801958363154),(414,15705358563),(420,14794739153262386675778),(429,1139536614840287388),(435,921139219441970303187357958226),(437,76473745663674068514472104),(439,117661167575174),(440,1990883),(441,2398346975798534291481),(446,8966144543904526303386),(447,100616723685511),(449,2028466290842674116885172300431366),(452,12175328513094859710474),(455,119860459298954),(462,12765583798204147130397),(464,129207449002171),(465,129207784546474),(468,9187577560622870315190),(478,436896997912944662),(479,94906506713487256108621874),(481,539776617878247292703026634774),(483,921139219441970303187357696050),(484,16376553667),(485,1103484724587069579),(491,129203757637771),(492,963870386419859479),(497,1089990970954121427),(498,121510397894811),(499,1089988771796639890),(500,12617969311018599497743),(501,139102986346675),(503,1490998),(504,16617236399593237087901235419493253126),(505,1139547611231649980),(508,133605831123122),(509,5050921699085469258634026959601832),(511,3210102802481504575502),(515,1026926829993599118),(519,64684246675837116960096270),(520,119861331779735),(523,14564253847),(527,1035927981665894568),(534,168796671290074395025922142542957067337753),(538,9187505488733838868674),(541,127005405356167),(542,11621863147636018077725),(546,9187505488733100589209),(548,194065882890262),(552,1117015867454570648),(553,139102986313901),(554,229),(562,3209985700644520189966),(563,856727655831627946571497652250),(575,122408351372412926619615298),(576,1040432681274515591),(578,27506272499037494252396573),(581,8412710713539151020189),(582,11843327642267988451354),(585,708169711669736661961190662172),(586,29319808829428677921341469),(587,1572928),(588,102816485294234),(589,1139547611231690936),(590,9187505475537685840044),(592,10552519497145680912406),(594,76473745659151227903459504),(603,12987070831177367224400),(614,16242262243),(615,16242229475),(616,8966176092744169824443),(618,206716307021912),(619,277331515939561726010775109666),(630,75264192533143952200892568),(633,10551947467966604615705),(639,13282160193960348811304),(640,13282196222757367775272),(643,1094501718346703035),(644,1121515066753458342),(645,128108541313192),(646,136355079848104),(651,129204227285134),(657,837756402579128347),(661,2535581007851665260734022372622370),(662,12765709898993713274909),(663,14905473674646081077292),(667,139101979648157),(668,130307833036972),(669,138554371571884),(678,4464621025927824416824),(679,626456299680560257235109888134),(684,75264192524140601371189414),(689,9187573052623585460403),(690,85767947010076),(698,8929264580848700932241),(699,2515308503280075497729613917339700),(700,117570471175457090184601610),(704,626471715551038917278556504230),(711,626472622319213121990771024044),(712,1135041812513849524),(713,1135043461982617780),(720,106665581437101),(730,37783212025555599678210098),(731,1094498968627798197),(735,134706416558269),(741,14351864145614343323654),(742,4464580488031405129753),(743,14499438098204019736582),(744,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,309512818472836928721450778650),(748,3449143),(749,3481969),(750,3514655),(751,3547451),(752,71636972226331059042861204),(754,837768498281513018),(755,3481873),(756,3547409),(758,1116998272919207993),(759,3318037),(760,3514649),(761,3547417),(762,15705309280),(763,3416349),(764,3514653),(765,129205167079578),(766,37782916774041236120223758),(770,1121530462063755417),(771,3547423),(772,14499591230488700059682),(773,136904701427881),(774,3187043),(775,10884029409635961733186),(776,1753174),(778,1765467131706925062),(782,127008761004201),(784,127008761372807),(785,262466865186225991416331452422),(786,837769598330101899),(787,2892087),(789,2066283061724846407694),(791,3547447),(792,3383611),(793,3416379),(796,68916852234211894783967389),(797,1089973376687415465),(802,3547457),(803,126453636219014),(804,1139539913039519931),(805,1044962122311319752),(806,9298276039463032750258),(807,80273610948720),(808,15052993570294320398402),(809,12618009843415447429145),(810,3187019),(811,134705946517685),(813,3383639),(814,12765583798203610259485),(815,34760196396652087829258262),(816,3514711),(818,1693488165703065688),(819,2842911),(821,3514715),(823,127558852821175),(829,3514721),(833,8276139231400080858977336694308914),(836,990912328639266843),(837,129207784661131),(838,11585118278274758623261),(839,1135030266030686301),(840,963857191877664907),(841,1860111448459337810),(842,3416435),(843,3449203),(845,1139547610627408053),(848,8117553796212875288733),(849,1026919683100868776),(851,4464634536726975152184),(852,287236849089221411937397956634),(855,1441187618846343197),(856,96722109214379864847237176),(857,4612208489316584456252),(858,9003105606939157643476),(860,3383667),(864,10551947485560401289245),(873,1094503917571096749),(877,34760196392146288641253398),(885,963853886832238615),(888,1053941280395296874),(894,1292583126337929242),(897,7084252354570109820987),(898,1022417731398590602),(904,8486340030308973068315),(911,1139539913039290541),(927,1026919682899542184),(928,262474119589653374185372729350),(930,80273610948686),(931,846816881224440323224990384150),(933,3394610782212584628246),(936,86321931354128),(937,1032515441575152628765896966170),(939,842259452384034894),(940,10551947485558790660121),(942,75264635322574957228515506),(958,127005875372202),(960,842259452384034928),(965,15436562490),(975,309521584070549423609117614102),(976,15705047104),(982,8043483056850581823504),(983,7158160953350030549130),(989,8412557569708256247947),(992,76472970675220451356410024),(993,129361814882671981649944602),(995,124806650757288),(1002,234),(1004,16241279089),(1008,846824135148410040490903928854),(1010,14315123807345938333762),(1027,70125962426643834552836167),(1028,15705260122),(1030,851282045808459888),(1038,1062978719373934731),(1044,16913318012),(1045,1917007),(1047,16644915320),(1048,16913350780),(1055,2031736),(1056,1884273),(1057,3383583),(1058,2629919),(1059,981886980864598043),(1060,37782289539703984942719001),(1061,1117015863091658841),(1062,1288079525166702614),(1063,127008761233591),(1064,157784281120816),(1065,3449209),(1067,1094503917638443206),(1068,15436873824),(1069,3579082729848245289008),(1070,3247018815222519611406),(1073,1053944578527314058),(1074,13872496542762008059929),(1075,37782916774043986845720624),(1076,3579064711049407315982),(1077,33853022344527157685223464),(1078,3579064711049407315990),(1080,106114683740217),(1081,9150625517433353994438),(1082,129205166981262),(1083,101167351931015),(1084,37783174879836731571675161),(1086,981870488190722141),(1087,1532075),(1089,1585329197751664657),(1090,1917158),(1091,1288079525166702606),(1092,8965991420966902775942),(1093,11437526296992653131814),(1094,129758144102539),(1095,1288059732078305294),(1096,9003105606937009897652),(1097,873801143523885190),(1098,4611978784842518511658),(1099,1292583676697788442),(1100,1121523864993988761),(1101,1139547611231568050),(1102,2398346971950243561486),(1103,3383607),(1105,4612172460519632535612),(1106,8634085150470546735193),(1107,37783396411922745173434393),(1109,157786428899408),(1110,37783211944481458322112560),(1111,3383643),(1112,190771777732688),(1113,2842939),(1114,2580767),(1115,37783211917454912755327005),(1116,37783396492985339442855992),(1117,2629943),(1118,2398324453952576544793),(1119,284752808613717738307371589654),(1120,2066283055127776673814),(1121,16980418780),(1122,3449175),(1123,1008923976825790611),(1124,3247018808625449877526),(1125,1040455771018903687),(1126,2547999),(1127,1292563332980850710),(1128,127005875388566),(1129,9150593984536427307062),(1130,2892119),(1131,29319845722928921377816598),(1132,3416445),(1133,34758794281953104282992662),(1134,15704768542),(1135,255042247670909128711262617617),(1136,1139547611231617208),(1137,16980418748),(1140,1139516821147631770),(1141,129205167063206),(1142,129758144315579),(1143,2580791),(1144,1042415336882693115867868577814),(1145,1094504467595583658),(1146,3416411),(1147,1094503917571162290),(1148,127558852591799),(1149,3247018808625449869326),(1151,127005875323022),(1152,1134992872366907451),(1153,8929061886975671803965),(1154,15503745190),(1155,2398328957551734079502),(1156,134702188167317),(1157,11806790008317569146936),(1158,284752808613717738307371589657),(1159,1441218405574606903),(1161,16711983288),(1162,129206173802669),(1163,3039553),(1164,1116998273120780461),(1165,37783396492987538466078749),(1166,3039543),(1167,37783396492987539606962226),(1168,102816753819802),(1169,34758794281953104282992665),(1170,37783174906860530037088278),(1171,226503757889584),(1172,76473561128674390548431036),(1173,129207784136843),(1174,129207784038539),(1175,9529810983),(1176,129205167063182),(1177,139102985822269),(1178,12684992654),(1179,11409891470),(1180,11585073225236054728730),(1181,1103514963975757970),(1182,6510223377),(1184,1139544860908855483),(1185,12765664862997775466522),(1186,1139544860908789941),(1187,864790646137094288),(1188,9187505493132019597506),(1189,9298280542513307254996),(1190,13872496542762007986201),(1191,113643639274792352479641625),(1192,16912449615),(1194,1094477526070509718),(1195,1094477526070542490),(1197,119311374540934),(1198,1139547609688113333),(1199,4908897787114624135346077078863927),(1200,136905573990569),(1201,170978420654128),(1202,34759975017706603835285526),(1204,1288077324264357913),(1205,1094498968359362743),(1207,3394610777814538117134),(1208,1099011915513651410),(1209,1292566082363932698),(1210,26296350451642499535708185),(1211,1441220604597829661),(1212,4462672391594907445082475408384022),(1213,3579064714900986707990),(1214,134702725243050),(1215,3579064710499651502097),(1216,1288061931101593622),(1217,12765709902292852490266),(1219,3579082731499056414746),(1220,3039585),(1222,102815746965565),(1223,1292563883072307222),(1224,2066283061724846440470),(1225,3247018808627060531226),(1226,8966176093294126874824),(1227,2398346976348290105366),(1228,1441187618846277661),(1229,35063091916325800731099158),(1230,8929070911222122463402),(1231,1288077325875011610),(1232,100616656568462),(1233,873795096142897298),(1234,837732760126152755),(1235,1121523315976634537),(1236,1121529913046130869),(1237,3579082731499056414794),(1238,2398324453952106733582),(1239,1139547611231781084),(1240,139104060121269),(1241,1121529911972389045),(1242,12765561280205473407007),(1243,9298276039463033012434),(1244,136905574064312),(1245,11437373169657520209951),(1246,9187577545776241746090),(1247,4464503924087350042638),(1248,869297544366366874),(1250,1288072926217846801),(1251,101167352135815),(1253,7084324436910139555979),(1254,139102986395821),(1255,103674724075314193145274424),(1256,1288072926217814033),(1257,7626953570371634206016490371997718),(1258,14020088512500852293692),(1259,12986944727638820380743),(1260,34760196396652087829258319),(1261,1121502972125511849),(1262,1558361475721682970),(1263,9187573052624927908041),(1264,623996742166823858302160109778),(1265,1134960438653182030),(1266,9335147005214604058805),(1267,1585329197751664719),(1268,4612208489316651565116),(1269,1139539913106604205),(1270,11806974659751722885176),(1271,3579078226249758515226),(1272,1585335794821431325),(1273,129205167005838),(1274,76473487305652255388516522),(1275,1089975025887764626),(1276,8929066404872709161106),(1277,1139544311555645621),(1278,226503757856816),(1279,8929282597447173218449),(1280,1117019716349247654),(1281,8043586647342552670351),(1282,2398324455051618361358),(1284,1121502422705299632),(1285,8929061901822569136274),(1286,8929264565456209174663),(1287,1008923974476628057),(1288,175934276116528),(1290,1441220604597854264),(1291,1441220604597854256),(1293,1139547609687875765),(1294,8929070911221921120426),(1295,3579060207452397232153),(1296,842273746773524627),(1297,69823878640316193571020947),(1298,34760196392146838867107869),(1299,1139539913106366621),(1300,1121523315305275561),(1303,139104597278893),(1304,1288059732078313497),(1305,1094478076094898330),(1307,869297544769151130),(1308,1116998272918601785),(1309,1008927827197239452),(1310,1288077325875011598),(1312,1121529913046376658),(1313,1585333595798167632),(1314,1044962120431968425),(1316,1121523315305160857),(1318,12618090910408166268950),(1319,12618090910408166268998),(1321,34759975017706601956188174),(1323,1139547609419415733),(1324,1139547609687883957),(1326,2066283061724846432270),(1327,1139544311153000629),(1328,1121523315305357481),(1330,1135041812513890484),(1332,12765561280206010277917),(1333,74962366992199753001443526),(1334,116009685147786),(1336,12214460470),(1339,123615100291544634567647238),(1340,873801694353686698),(1342,29319808829436374502596625),(1343,37783175050993312446734415),(1344,129205234262170),(1345,129205234262043),(1346,1094503917571219669),(1347,1585335794821455960),(1348,1139544860908757149),(1349,127558852821161),(1350,1094478076094881962),(1351,1058470171877130378),(1353,127005405561001),(1354,103366643761299),(1355,1288079523287638030),(1356,13651113095330338922551),(1358,571996609764109550677930729494),(1359,9298023808193931911324),(1360,873796744135131270),(1361,8966135548799832473746),(1362,1089973926375932043),(1363,127005942538390),(1364,873778601589293190),(1365,6272586602631016144947),(1367,111829918476942290041921591),(1368,15369437304),(1369,11437499272096421175334),(1370,87421442703388),(1372,127008760782983),(1373,7158165463547197513866),(1375,837756402579406875),(1376,873801694353686701),(1377,12617969311018801094687),(1378,1835104),(1379,9335169527061367193780),(1380,100617260572807),(1381,7084346956007787978905),(1382,873797844183695503),(1384,1040455773099180166),(1385,1094503917638443174),(1386,102816753819818),(1387,12416532649),(1390,837764649587949706),(1391,1139539913509134509),(1392,139103993348269),(1393,102815948292238),(1395,129205167136937),(1397,87420973473808),(1398,118209782366343),(1400,1116971880478941265),(1402,1139544861848338604),(1403,9335151482972755296427),(1404,1058470171877269642),(1405,129207784521915),(1406,127008761053319),(1407,11812397191),(1409,873799495061995686),(1411,15906218150),(1412,1053944579198648486),(1413,128655344214185),(1414,1139516821147680944),(1415,1049465722005487786),(1418,1094503917571219657),(1419,136904701657257),(1423,9150404799260976144438),(1424,74959009283906837427200087),(1426,8929061901821495361671),(1427,1117015867252736089),(1428,4612208486566060294173),(1429,963853889651286094),(1431,139101174431917),(1434,15637749902),(1435,846779546430857363),(1436,8634098642579342327975),(1439,74960522106096258035064984),(1443,8670951598329846628490),(1444,15772459226),(1447,1094475325906346131),(1450,1117019716348870822),(1451,7158165463546727645322),(1452,7158160946752423837834),(1453,1135036313881641130),(1456,7342241038884607229974),(1457,8412584596256037666984),(1458,13651113095330339184727),(1459,8412557571359201657000),(1460,1026919682631073959),(1463,1135040155125457008),(1465,65893947393870761792094364),(1466,1058452577677959344),(1467,1135036311331627184),(1469,1058448727910523015),(1473,103367622207080622914215958),(1478,1135036313881682090),(1479,127005942538418),(1481,8523413693229625057414),(1482,1058472918978617513),(1483,8080547705428643233947),(1485,9298280542513239957673),(1486,11437499272096421175318),(1487,1022419932166848682),(1488,1121521114201645228),(1489,133605830647955),(1490,10201473048),(1491,100616656593046),(1492,1026919682631098536),(1493,14429143118),(1494,98967590600782),(1496,981870484633411611),(1497,1139547611231748280),(1500,11811512359),(1501,67707889381477186628796509),(1502,711654509138894875),(1504,11437373169657520111647),(1506,9335174031210683621558),(1508,138555110088899),(1509,1099011913835569335),(1510,15705227350),(1511,130307631538349),(1512,6863017558368784269427),(1513,1117019716348854414),(1514,8966176092743229816966),(1515,129204428587147),(1516,129207784308875),(1517,102816149545099),(1519,1040455773099180175),(1521,1121530462734844057),(1522,1121529913650503849),(1523,8966135553199758000274),(1524,1292624905967648790),(1525,11812519951),(1526,70730683680984159791423654),(1527,18136064199188363872485390),(1529,129206173704365),(1531,103916131229862),(1532,1089973376754573481),(1533,1058443230822129803),(1534,9298023808193999020188),(1535,1116958680366063631),(1537,1441187618577784849),(1538,3209985700644520189978),(1542,1585320401054588943),(1543,1585333595798208599),(1544,107),(1545,1049431081818857606),(1546,9664471121),(1547,15033172047),(1549,75264635291046463315312792),(1551,102815948218510),(1552,1139547609419391129),(1553,76473745663672971553325268),(1555,68915671624570731414888598),(1556,1544782504635129870),(1557,7158165463545855164550),(1558,8412544060560386654376),(1559,1134992875521056829),(1561,981870488190181403),(1562,9335079425928473149594),(1563,564566551271195428713596698780),(1564,8929264569304701395113),(1565,15571148995),(1566,981871590655615111),(1567,1103507265045233832),(1571,73450914551752539801723014),(1573,8707921668563799482506),(1575,127008761127081),(1576,6040436766),(1579,6973711527561803710492),(1580,1116992768381034553),(1581,1139514620849135674),(1582,98967590600816),(1583,111829881506892948957519927),(1584,1396214294466838550),(1586,1026919682966642856),(1587,1288061931101593614),(1589,1139535513248047272),(1590,3579078221848289452046),(1592,73450656238788712510881960),(1593,8966144539505473159327),(1594,133605830926517),(1595,1523770),(1597,626472924513693461712236642456),(1599,1116976276981882958),(1601,1139547609419407541),(1602,3579078226249758760989),(1605,6040502350),(1608,1134992874514653262),(1609,1134992875521319005),(1610,8929075414271926919334),(1612,6789212565475876470904),(1613,8929246551057766998185),(1614,9298140900131283918875),(1615,1022435325195247754),(1617,963853890657984601),(1621,7895909108658951888924),(1624,9298226495469085237418),(1625,69823878815973622005727400),(1627,7158178974346951868550),(1628,1117019716348993704),(1629,9150593984536695742522),(1630,230),(1631,7896012694752607789190),(1632,86446092146665936259317872),(1633,127005942538416),(1636,8486484127351483146333),(1637,2064508),(1638,11584825526706189361181),(1641,9799024774),(1642,1139516820879220912),(1643,1414234198319259698),(1644,106115490054289),(1645,1117015867252408409),(1652,86321394483224),(1653,121510666264714),(1655,1761376),(1657,102816283836555),(1661,133603750527158),(1662,15704997946),(1665,1785946),(1668,14630469711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083826,get4 s2083826 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083826 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab2181c1190f75 0x1dc18142ad869a 0xc0208a3c8607 0xc7e0a5831c8637) (w 0x15aa19cc9cf0811 0xc14172894107ca 0xc3418487c6869b 0xd6608e8cf2869f)) (q (w 0x2faa1b4c34f0b8d 0x3ec3864379842a 0xf6e2538016874b 0xf7600b8157057d) (w 0x12a40b184930e11 0x150441a43e5952e 0x15040c843ed8322 0x1fac0988832882b))) (q (q (w 0xf6c3fe86f50e2a 0x12a41ee816302ce 0x4c620a83ed002e 0x209c4b8866510ad) (w 0x237c1e6885306be 0x3044df860111f6 0x1bd436a83e5085e 0x58c0b387fd1866)) (q (w 0x105409887eb02d2 0xf741ed819107da 0x297a098c0170952 0x4c441543e58626) (w 0xee446441318322 0x12a4366842f0182 0x3e40b386bb0dae 0x1a436781630d7a)))) (q (q (q (w 0xf6c1ee81910262 0x1f02098c01702d2 0x3a1edc30511c6 0xc21eecb471692) (w 0xc60c781310562 0xac42828bb31871 0x2da414243ed8262 0xac42ca8ab11932)) (q (w 0xfb401844158262 0x1ccc0d481408063 0x4c438a878f106e 0x50665e816302ae) (w 0x50220dc2151985 0x6720a0c1910a82 0x3c409841918352 0x26e20a0c14101e3))) (q (q (w 0xc459784150b12 0x50409882b101e2 0xc541f684148063 0xc45048cd5161a) (w 0x4c41588141197a 0x3e408f4017802e 0xf740e883a28063 0x277c2658be506ba)) (q (w 0x15fc2568b490f7e 0x24b44f940f18afa 0x5061f586a28263 0x23cc10781fd171a) (w 0x5fc0d081dd125a 0x10642b4862109f6 0x14c4b884cb07be 0xac61e484ad1692))))) (q (q (q (q (w 0x32f2098c13115f1 0x7745ad43ed8562 0x27845e483df0316 0x2d240c985850b06) (w 0x10562658621095a 0x8bc37a829d14b9 0x1ec2b68099010e 0x107420984190c9e)) (q (w 0x13ec02780630ee6 0x313c0e28b351606 0x12c415f8a8b0342 0x10ce2a087bf0c42) (w 0x2b8410d86250c99 0xf7465c81d1055e 0x20d421984378996 0xfb465e84cb082a))) (q (q (w 0xac21f6c541095a 0x15041f68cbd01e2 0x14ec02b40f18faa 0x2f944db835707db) (w 0x1d140e88ba907be 0x3c43e884ad0436 0x1f5465e84cb0c42 0x24b45c6820e87bf)) (q (w 0x132c1ef81dd0867 0x1ba21efc7d5197a 0x2fbc04c80bf01e6 0x15b455182ed0396) (w 0x172447980630ece 0x40c20e84130832 0x2cd40e481c51986 0x313c3bf84fb0b02)))) (q (q (q (w 0xf7409881a11516 0xafc02983df15c2 0x3c43e587ab0962 0x32f415884cb095a) (w 0x15fc20a40538faa 0x1f5465e82b100a6 0x1b8c152879280a7 0x3cc0b2803681e3)) (q (w 0x1f2c081877e806f 0x74410d42b18e4e 0xf7e2198a8e8437 0x1056003800d00f5) (w 0x20d220cc0d9174d 0x10763b987a3052e 0x10ce43e815b0de9 0x26ba1fec3fd0b25))) (q (q (w 0x67a0ffc3f303fe 0x104c2d6419f8452 0x2ce45f644398c16 0x1106113818d067a) (w 0x1e52221c0f513b9 0x112e480870105fa 0x1f2a230c5831511 0x81c4ae448993c6)) (q (w 0x6560ca85890b4a 0x1492103c2f510cd 0xb6a249c51d03ee 0xf4c118845f1166) (w 0x157c11788d0897f 0x131e2aa84c5099e 0xaa415088771855 0x132c4d384928543)))))) (q (q (q (q (q (w 0x15fc4d483a88993 0x209a278c49309bf 0x7744e5451d8a8e 0x1b7415287368a53) (w 0x14fe15b8be28a6b 0x20ca2a1c6670eb1 0x280c17145578fb2 0x144675455d85ce)) (q (w 0x3e45de87008ad7 0x4d22b8cbb10f06 0x15ec4b0458d912e 0x271c0448c2a8b4b) (w 0x794348822f02ee 0x25d43e1832b077e 0x1f14400871905e6 0x17742f680f1103e))) (q (q (w 0x210c31e85ff0c66 0xa342b8861112d2 0xa94151829f052a 0x226c40d817681e3) (w 0xa140728a6d0112 0x794348822f138e 0x25d43e1832b077e 0x17fc31985dd05e6)) (q (w 0x18444b488430c7a 0x6fc277850a81cb 0x308c18e8bf7088e 0x7fc1f988e11766) (w 0x129c254879102ef 0x1c5a0dfc27d0982 0x13040df80e502ee 0xa8c14f82950ae2)))) (q (q (q (w 0x12a425380f104fa 0x1dd2072c28d0956 0x10444d941778936 0xfcc47087c3063a) (w 0x1c2c3ff82f303fe 0x3c40bb81bf01ca 0x1774260828d052a 0x15c4254861112d2)) (q (w 0x1e4a072c4ab094e 0x15bc4a687190d5e 0xbb448185c707e6 0x214c26080e50652) (w 0x25a4421863d0c02 0x129c2b884a90c22 0xed404840e58956 0x3c61e9845f081a))) (q (q (w 0x1fe4195841b0ed5 0x151c179828d052a 0x1f2c38587830d62 0x23d406080e501e2) (w 0x18f430088c50bfe 0x12a430889691086 0x39625584a70ae2 0x17fc47a80c101e1)) (q (w 0x18444b48601118a 0x39424b41778952 0x6fe2a086f481cb 0x396072827d8dd2) (w 0x1dcc50082b31935 0x68418086a91492 0x1ff44198cbd0f7e 0x129c2a08c5d0faa))))) (q (q (q (q (w 0x15bc25486111186 0xc0604884c10b8e 0x32f43548b8f0ee5 0x2442a087fd1066) (w 0x129c18083eb04d2 0x171c2b784a90c22 0x150412443018982 0x1c1c1798796877f)) (q (w 0x15c418083bf07d7 0x31dc25580e5094e 0xc0629987d481cb 0x39626085c901ca) (w 0x325418e81d11019 0x1b021dfc1a917ee 0xefc3b98939116a 0x32f438a87fd1066))) (q (q (w 0x184404885410faa 0x12ac25385710952 0x39663b80e505da 0x132c63a8ae10639) (w 0xc763ea80e5197a 0x17221dfc063041d 0xc06260831d0602 0xfce65e81a10b01)) (q (w 0x12a42538c710a72 0x10462c184c11186 0x104620885310fa9 0x5467d8b930c8d) (w 0x10441a2800b0022 0x129c1808c710b92 0x171c2c188c30952 0x39607284c1063a)))) (q (q (q (w 0x394180c4ab057d 0x59c0fe8b3e81cb 0xc7626085c9002e 0x5c67d83f30fa9) (w 0x15ec18e8c710b92 0xf9446184a9094e 0x280218ec4c101ca 0x1f541f9c4cb0342)) (q (w 0xc7418a8c71197a 0x129c25488c30af6 0xc7626080e507ca 0x5c44884cb0881) (w 0x230c4a485a48823 0x104465e44418982 0x129c18e8a2f18e2 0x3941f288c30952))) (q (q (w 0x21c449c431d8982 0x17642ff8633173a 0x2e0c3bb43e58c02 0x231400b83e50ed6) (w 0xf9425044118c02 0x1e0c0bb8790888f 0x129c18085710dc6 0x3940b384ab063a)) (q (w 0x130c5308cbc82ef 0x10442a08cc08937 0x129c2b886110936 0x12ac00b816707b2) (w 0x150441944118952 0x104422386e08937 0xf6404881770936 0x15c4072801702ce))))))) (q (q (q (q (q (q (w 0xc7425384ab0602 0x5de07282270952 0x242208c16701c9 0xd8c41244478a8a) (w 0x180446288f1081a 0x1fec518823107a6 0x15c422386f3105a 0xf6430884a70602)) (q (w 0x12a425580e5002e 0xc7426684110122 0x1bfc2a18466888f 0x184422386e10ed6) (w 0x15c407280170952 0xc7425584a70602 0x25741ee44478822 0xe042108b1f13d6))) (q (q (w 0x23d4462845f0812 0x1d641e985ff0c02 0x1b843ba876b0dfe 0x24e44998aae88bf) (w 0x17fc24d86950c66 0x14cc2c483dc88cf 0xa742e485c71002 0x1ffc49c8b9d05da)) (q (w 0x111c22f84670dda 0xc742b886110982 0x17642ff863302ee 0xf6404884a10c02) (w 0xc0420884a9002e 0x111e25584a701ca 0xe142f289eb0f19 0x1084242895d0702)))) (q (q (q (w 0x2e0c52683d30f26 0x1e0c3c887010ec2 0x180446284470dc6 0xc0430884c10942) (w 0xf640bb84a7063a 0x12a425580e5002e 0x340a072c4110122 0x1844253855701e2)) (q (w 0x23142ff88f50952 0x150442340f18c02 0x129c25580f10562 0x27440b086ce81e3) (w 0x12ac25382b10206 0x3c6078813501ca 0x9f20bbc3b50819 0x12a430880f10182))) (q (q (w 0x1f52078c4ab057e 0xdac1e48441055a 0x130446181ff0af6 0x7fc1f98cbc83ff) (w 0x12a426080e508c2 0x289c3ea41ff8faa 0x3c423081ff18e2 0x130446184a70952)) (q (w 0xa543cd40f181ca 0x3c463b41ff8dda 0x1bc2072c0e502ba 0x2eb41ee80f18a8a) (w 0x2ea462d82e2855b 0xb3c4618c370282 0x18c1da83fe8283 0x50438a89f3090a))))) (q (q (q (q (w 0x1dcc4fa8309061e 0x20cc06f81db07a6 0x1f5415f87eb0ffa 0x12a425580910a82) (w 0x50625380e50982 0xac60038c3d13f1 0x1e6c40088650dd9 0x141c65e431d8fbe)) (q (w 0x50407284c11186 0x39626080e5139a 0x25120a0c2b70901 0xebc25e436b84d2) (w 0x19cc30088c50816 0x2e9c61343859086 0xd141a085248793 0x10464f683f383b6))) (q (q (w 0x196c44f821d0811 0x11062658ba2843b 0x17ea1f8c37507e1 0xbfc54644479112) (w 0x7260e48c1288bf 0x11865428b1506b9 0x1fa439889690de5 0x206c5b287e288cf)) (q (w 0x120626c84d30fea 0x1bd2242c64513d9 0x126e399884712d2 0x25a2250c0071649) (w 0x130637c8739193a 0x1e7436388830f45 0x29405081ba8987 0x296121896b17ce)))) (q (q (q (w 0x134e38a85410e0d 0x2f4a26cc18f128d 0x2d52283cab90356 0x1532285c4f5038e) (w 0x35c25045398852 0x150e658851e81af 0x152e2a585511145 0x218a2a8c0bf1099)) (q (w 0x1e7a2b8c18100f2 0x2e345bb4581854a 0x263a2a1c1db0a86 0x169605f8a31053a) (w 0x21d2089c1131381 0x9da2d5c02f0052 0x25f42d345af853a 0x7322e0c1db15aa))) (q (q (w 0x11740f4803d00b6 0x18cc47a812705b2 0x10bc055405b8bee 0x7362348cea8157) (w 0x100a0f4c2b7050d 0x97446842878b16 0x11a606a8aa68807 0x17822e1c30f16e9)) (q (w 0x71452245e58802 0x185e0d58b7a8c27 0x125a19dc6590675 0x64c2944619802e) (w 0xc6e18d81348c4b 0x1f922ebc4790bad 0x2bd2323c47508ee 0x2dd43ea458f8b1e)))))) (q (q (q (q (q (w 0x160c1a6464d860a 0x12c0de82e107b6 0x1d9a025c30511c6 0x1b5a0dec6c300d2) (w 0x214c2ce465997fe 0x264c460860109ce 0x1ee42b787250266 0x13ec1a68063027a)) (q (w 0xa3402582e10422 0x4459087c5067e 0xd141a182590016 0xae437380c3002a) (w 0x184418283350b62 0x3d400b864d0eca 0x2b5c22f86a28267 0xf0446b434d85c6))) (q (q (w 0x1eac3da8bbb06c6 0x55c0a78aeb095e 0x1ee41178a5d0e4a 0x84427d88e900c6) (w 0x30c1a6804b0266 0x16c415c86e71642 0xc1419a828d11c6 0x54008833f0016)) (q (w 0x96400b86110eca 0x12e32683450686 0x3d41178c050e49 0xb2c1be82e302a6) (w 0x1d94146818d039e 0xd0c12c804b002e 0x184419a864d068a 0x2bda025c30511c6)))) (q (q (q (w 0x88c1ed845f0b06 0x12e182804b044e 0x2a0449581cd15f5 0x12ca099c941060a) (w 0x2a0408e811901ca 0x21a43e64157860a 0x108443441cd8e4e 0x10840e682bf182e)) (q (w 0x121c0b5828101e6 0x18c09e80270562 0x5fc2d581ab10ea 0xfcc09984cf02ae) (w 0x4a41718a9504c2 0x2bd454081db01ea 0x12c18280171282 0x89c1ed83330456))) (q (q (w 0x8145aa88848253 0x195c4be8589099a 0x12c11383db0252 0x26740ed858e8253) (w 0x5c0948335094a 0x782094c04b060a 0x5c0258129039e 0x1bd406187728097)) (q (w 0x220c3d684b88253 0x1bbc06187e08267 0x12e4099887c827b 0x4ce330867b027a) (w 0x202c094887d0785 0x7362708c3e82af 0x4d212cc56d0aad 0x155456342b187ca))))) (q (q (q (q (w 0xb2e61d87b88573 0x13e2182c0cd0c21 0x226c2ab433f86ee 0xd364678a3c8687) (w 0x1baa19fc503067d 0x10d452b43778952 0xf0e46789d086fb 0x155a123c2470aad)) (q (w 0xfa451e43db80a6 0x19cc303865b07d3 0x232a21ac0cd0cfe 0x2f7c59a8c710472) (w 0x6a4337806117aa 0x129c5a48053014a 0x117e3ea8cbd0996 0x2f9c55185630a0d))) (q (q (w 0x121e2658053000e 0x98c35a835310e5 0x6842658b49086e 0x12960298bd50066) (w 0x734270c1d107bd 0x68426584a50752 0xf7a252c05317aa 0x15c35a826303ee)) (q (w 0x12944ca835106a6 0x14c5ea81a10996 0x26541a883ec80af 0x132c25380e500a6) (w 0x2d2453583ec894b 0x129401984e78996 0x2f9c006821b07f6 0x2f540d0805707f2)))) (q (q (q (w 0x2d240728053090e 0x1342019c4cb094e 0x117c01984a71692 0x28f2019c7d5197a) (w 0x3340318bdf17d2 0x8a4112819680a7 0x1dfc43c870680af 0x1c9c3ee86e90ece)) (q (w 0x1dcc424871487f3 0x1ccc41b86f50ffa 0x23140bb894287f7 0x5de2ff860111ea) (w 0x64c48a81d51439 0x27842c2897088bf 0xee41d9897a894b 0x30421583850272))) (q (q (w 0xf0445589d089a3 0x16603880588ac7 0x137a038c8f30aad 0x23bc16d44df8996) (w 0x29c64886a68adb 0x93e2aa824e8b0b 0x155a11cc2390aad 0x8fc2ab423d847a)) (q (w 0x15fe2bf8556847f 0x155a2c1c5830aad 0x159c2ab45698ad2 0x132e26585568acf) (w 0x155a2c7c5550b21 0x155426645919112 0x15862b08556899b 0x155a126c5550499)))))))) (q (q (q (q (q (q (q (w 0x15541f1457b8af6 0xf9e2aa83e687c7 0x155a1f0c3e10aad 0x155412542438486) (w 0x15f62be85568497 0x24ea122c2450aad 0x1554267459d8aaa 0x19362aa894a899f)) (q (w 0x155a332c96b0aad 0x1554506466792aa 0x19c62aa8a0a8cdf 0x2a921d4c3a90aad) (w 0x15542df467d8aaa 0x1a062aa8b6e8b7f 0x155a348c5551735 0x27ec2ab46a79796))) (q (q (w 0x1ab62aa8a648d53 0x155a358c9e50aad 0x1d4c2ab46b59352 0x1aee5e285568d6f) (w 0x2872360cbe50aad 0x22442ab46c98aaa 0x1b4663a85568d9b 0x155a36ecc470aad)) (q (w 0x31cc2ab46d38da6 0x1b864b885568dbf 0x2fe219bc555066d 0x15544fb46e38aaa) (w 0x29e2aa80a68dcf 0x18ea375c9570aad 0x31c42ab463b8aaa 0x1bce2aa899c8de3)))) (q (q (q (w 0x155a2bac5550ae9 0x15544ff45b78b6e 0x1be62aa89f48def 0x155a37dc55512bd) (w 0x28cc2ab470195a6 0x9ee13d85568e13 0x155a0e9c1d30aad 0x15544fc41bb8376)) (q (w 0x7862aa81e08e1f 0x155a38bca410aad 0x13242ab421b8436 0x10de21b85568993) (w 0x155a278c4f10aad 0x11842ab44418882 0x12062aa848088c3 0x35a250c5550941))) (q (q (w 0x111c2ab40d78aaa 0x2960528556888f 0x155a38dcb4f0aad 0x23dc2ab471d97aa) (w 0x4f62aa813c8e4f 0x155a099c5550265 0x139c2ab4487890e 0xce019855689cf)) (q (w 0x117a1b8c3710aad 0x12942ab445f8aaa 0x137e26f8556894b 0xcaa2aac5550b09) (w 0x734142455783ca 0x16160c9818f04d2 0x1a8c3e384dd09e9 0x1cb62a080908e53))))) (q (q (q (q (w 0xd4428682b702de 0xb423788f9071e 0x60454080df00f2 0x63455380170ce2) (w 0x7e4112851f00e2 0x2c1c2908051041a 0x1460d481d10426 0x89402881430829)) (q (w 0x6a40e88213041a 0x5be124878e80a3 0x92629b85331895 0xad41558add0025) (w 0x36c00682891442 0x14de14b891a81b7 0x3e1148225001d 0x2b4221ec43d0d19))) (q (q (w 0x12ea346c1dd099a 0x1c6423d8c8501d6 0x207c3ad880f0f4a 0x235452740eb8f26) (w 0x11ec2148c0f0e33 0x5a60b486d48e5f 0x78213fc27f12d1 0x69427c4731839e)) (q (w 0x1d410841a586da 0x150a1b6c1a10452 0xc3415c47358996 0xe943f947458326) (w 0xe2428983c6874b 0x17ac2f786550d3e 0xf4414b8295015a 0xe6401f8255011e)))) (q (q (q (w 0x494534845d0d5e 0x19ac34b863d024e 0x18dc31a86310bf2 0x8c407d82f305ae) (w 0x62c5668bd6807f 0x2dc04d8258811f 0x26e200826d1212 0x192a056c25f0495)) (q (w 0x9205bc35509ba 0x15043e587430f52 0x2caa092cc1102ae 0x18440928ca30a82) (w 0x138c12acac5024b 0x1a3c0a984b1002e 0x12ac257814f04bf 0x16241898c7a84db))) (q (q (w 0x12c415d826d0627 0x3172136c1530956 0x14141aacbad0a82 0xe2660d85a7145e) (w 0x17140fbc1f7041d 0xe2419983310582 0x13340e882028713 0x128c32583a70f8e)) (q (w 0x1722101ca3b0b76 0x168c160820303ee 0xe242c383330662 0x80e203833483ef) (w 0x31ac65942c18b7a 0xb0616085c9062a 0x1bec26286991531 0x10841f782c30266)))))) (q (q (q (q (q (w 0x5c3088a610a0a 0x16fc10141338502 0x15bc0fb81330582 0x54c0aa826d0712) (w 0x12ac257835b0286 0x4ce258804b029e 0x1c1c3e58a250f99 0x18440ab8c770a82)) (q (w 0x12c0a784af002e 0x54c25884ab164e 0x4942fa41338266 0x53c099825e82a7) (w 0x952099c4af0956 0x15543ed414f8d1e 0x1e140618b9c82ab 0x275c52741578eda))) (q (q (w 0x19a445788c50ce6 0xed438c84b683ef 0xf4c0fb8459075a 0x324067838283ef) (w 0x227c4578b9d08b2 0x285440f863d07a6 0x109c21188d30eb6 0x12ac25881f70852)) (q (w 0x1e9421481f68407 0x247a0fbc1330406 0x1e74407823105ea 0xaa415e81f70eda) (w 0xf4c14681330956 0x1ca402884cc8407 0x3540d488d115a2 0x146258866f0566)))) (q (q (q (w 0x7de25581f7182d 0x9560e881430425 0x97e559891d18bd 0x131412a819914e2) (w 0x12bc1ee81d107be 0xb143ea84b10c22 0xa34101805103ee 0x1420fbc4b10c22)) (q (w 0x52c34740518552 0x254425584af03ee 0x2ad20fbc4af1a12 0x12241e98231087a) (w 0x1f2c3e687670fba 0x12ac257805103ee 0x31dc13e84b10c22 0x14cc446824880a3))) (q (q (w 0x7de2a087d502de 0x8345ef81d10999 0x7dc39f42038422 0xbb44718133095e) (w 0x926262825e83ef 0x1f543fe877315c2 0x12c430884af0a82 0x15ac5f984cc84ab)) (q (w 0x9540cc821309ea 0x7f42e285c90b46 0xadc0fb8c65095e 0x238c16282bd051a) (w 0x1d4116425585da 0x238c0fb8255032e 0xb1415e813305da 0x9560998aca83ef))))) (q (q (q (q (w 0x1dcc1938917155d 0x15bc2a087a30ffa 0x9540fe81f90b8a 0x7f609984af042a) (w 0x80c57081990491 0xab43ea87fd0ee6 0x12bc0fb81fd0a82 0xadc2588611051a)) (q (w 0x31dc0df82c5057a 0x54426c41f780a2 0x2f3c0fc82b883fb 0x3540d488d10e52) (w 0x4cc0e081fd0592 0x6a4101873e83fb 0xae212ac2b30493 0x313c5498b0b0a32))) (q (q (w 0x97e47182550592 0x1ca2136c919063d 0x3540d488d10406 0x12c412f826d0566) (w 0x146450040d58266 0xfdc1f1425f841a 0x1464286864a84db 0x51c083820f1476)) (q (w 0x12ac25884af0152 0xd2c28682ca8153 0x23c06880a8820f 0x2bd412f81ab020e) (w 0x64c0c784b109c6 0x9744d8826704da 0x354132836b04d2 0x6fc25884af03fa)))) (q (q (q (w 0x157a047c05103ee 0x191435c832905a6 0x26ac33f86730a26 0xf4c6078987004a) (w 0xa3427184730852 0x1ea43a184af0f96 0x12ac09987970f9a 0x85424a8ab48153)) (q (w 0x10a4054836b01aa 0x1f2c25886110fb6 0x4cc3cb87cd095e 0x11ec01f40a98956) (w 0xadc3b3814b0e0e 0x1f343cb86e90152 0x1442d8808f0f96 0x4cc25784ab18ee))) (q (q (w 0xb9c48a87d4807f 0x116c22c80f50702 0x73c485863d115e 0x76c26640518f56) (w 0x23e0e08c4f1526 0x1f2c186848900a1 0x23fa028c7970f9a 0x14436482e7028e)) (q (w 0x4cc2558bad039e 0xcbc25787cb07a6 0x10a44f7870680a3 0x24843ed80f50212) (w 0xf4c0478051057a 0x1f2c3e6832f0dd2 0xfc14684af0956 0x2a609f892080a3))))))) (q (q (q (q (q (q (w 0x34646882e111fd 0x3560e781db01e1 0x3541078bfd0de5 0xd6c398819681ab) (w 0x5140a380d101aa 0x23c09984af0212 0x30d2068c0a90956 0x104426140f186b6)) (q (w 0x18b444f867b0c7a 0x193421083ef04e6 0x117c277838f06ae 0x80c0cc87d515f2) (w 0x35454f832100ea 0xb9c14684af01e2 0x23c16482eb045e 0x12ac33e81330152))) (q (q (w 0x4a06ac4b101a2 0x35418587c7016e 0x2a404784b1049a 0x35606882e705d6) (w 0x6a43be81f90e51 0x23c17582e701aa 0x2ea2068c0d10152 0x3440e787c7016e)) (q (w 0x144258808f0152 0x15140bc403f807e 0xd24306869d06ce 0xcdc24083610c8e) (w 0x138c32d86b9149e 0x11e430883d30b2a 0xa02028c47708ea 0x16b416187c706da)))) (q (q (q (w 0x3172054c4ab0962 0x20dc50d80a90a0a 0x14433989e7097a 0x12bc4ec847308f2) (w 0x20da028c4b10c22 0x73c0f0854114fe 0x12c4234861100a2 0x12ac257880b0ffa)) (q (w 0x1cc462e40518a82 0x1a4c1ef40a98b12 0x12ec3ea867303b6 0x15bc054883708f2) (w 0xa0468483d30a82 0x12bc25886110956 0x16a45248151182e 0x12ac23480510842))) (q (q (w 0x16243988bac80a3 0x76c32b86c88153 0x15bc45687d505da 0x133403c89f281a3) (w 0x29243058b1712b6 0x2a43ee40d58962 0x2a63eb821f01a2 0xe8401283690911)) (q (w 0x1f5460881db0746 0x2a42d48421088a 0x1ea43a187cb1226 0x54436540258f56) (w 0x1f343cb80d5004a 0x4cc25784e300a2 0x12c425584690c22 0x1462a687d6804b))))) (q (q (q (q (w 0x1e5c51c87db0852 0x184409984ab0f9a 0x46433e40a98962 0x6ac43a84cc81a3) (w 0x21d206ac0790a0e 0x50c57140f18286 0x126407881a116d2 0x76c57c8181118e)) (q (w 0x12ac25884af1692 0x34401280d50faa 0x9601f827d08d2 0x317c06780c90e81) (w 0xed43308697081a 0x12fc31b8635070e 0x32611883d305b6 0x3422067c98918bd))) (q (q (w 0x3560978c51095e 0x1c52078cd0918a1 0x32208cc78f190a 0x1e143b683a50a8a) (w 0x3263a687b30f9a 0xb6411882f30ec5 0xe7433685df05b6 0xf4c2698c7701f6)) (q (w 0x72c06481cb0c22 0x12ac23484af09c6 0x184406a8133007e 0x52c25880e9004a) (w 0x13bc57083de8193 0x3ee2d6822d0faa 0x32144d583b50efd 0x11ec1e9872f0852)))) (q (q (q (w 0x3ae57880ea828b 0x108464289d90efd 0xf4c0a280eb01f6 0x12bc269847b041e) (w 0x943088133007e 0x52c06a84b101d2 0x50c06489370426 0x12344cc40d58956)) (q (w 0x1db438683a505e6 0x85406a879d0f0a 0x50c0a580c9041e 0x11a40128133095e) (w 0x96074803f0956 0x1dc104818115a1 0x2aa201fc4b100f2 0x2da03bc9050d1a))) (q (q (w 0x54401240b789b6 0x1e40d58212804b 0x134c6428ac48193 0x32ac23d812481ab) (w 0x18441e980d5158a 0x198a06acc7701e2 0x4f42fa8295090a 0x18443ce87b50eda)) (q (w 0x94099817081d3 0x2cac3e640eb8956 0x496507854101f7 0xa2a0a1c0b70491) (w 0x1df4027825d0f5e 0x18420a2c1a91986 0x24140a241518962 0x51625881a90286)))))) (q (q (q (q (q (w 0x1ebc26383d301e1 0x1df40278a01120a 0x12bc258812f0352 0xa0425e86730d72) (w 0x3c62558ac50956 0x4940788a290289 0x12ac01284b102a2 0x76c2668bde81e3)) (q (w 0x1f520b8c20d0422 0x68418381f79502 0x3ac05b810902e2 0x2e9409440eb8962) (w 0x19dc32d88f10ca6 0xfbc25e82310ce6 0x13b4277828118ee 0x33c25e41fd8342))) (q (q (w 0x13141408c7707de 0xf4c0fe821117be 0x189c25e40cf8c22 0x1b3c06183c1173a) (w 0x314437681ff0f06 0x4bc07580cf0ed6 0x18442558025095e 0x33e09980f10962)) (q (w 0x3ae07d85411945 0x1dac18e80c30439 0x214c33985ed0c22 0x4a436d40fb8cee) (w 0x15041e084bd01f6 0x11cc19c40fb8c22 0x29fc06186d90cbe 0x1b5c36186c707a6)))) (q (q (q (w 0x18440df80fb0d9e 0x3ac06780a90bda 0x12c42558025095e 0x55a054c13301e2) (w 0x4f433180e90c5e 0x18443b6879d052a 0x150450740cf8dde 0x12bc05487cd019e)) (q (w 0x3c42558133004a 0x27b43c140a98962 0x1ec40ff8809173a 0x191406186db0e8e) (w 0x19cc32d867f0c5e 0x33c13e80e9897a 0x4cc257861107de 0x12c405482810842))) (q (q (w 0x512067c4ab004a 0x11440678cc3056a 0x12ac01284b10152 0x12c425581248153) (w 0x284455340cf804a 0x2e409480eb8c8a 0x1e8c25e86db0cfe 0x3c640587fd0dea)) (q (w 0x19fc05c80eb0ecd 0x1ba425e86db01d2 0x15043e587cd0f2e 0x12bc140815101e2) (w 0x12ac09980250962 0x2a606780a9042a 0x33e30b818115f1 0x141c074c1070315))))) (q (q (q (q (w 0x2cdc06784cd0d36 0x12bc27180d10612 0x12c405b805706da 0x352075c0a900ea) (w 0x12c4257812f029a 0x9427180eb0956 0x53405440eb8152 0x12bc27180eb029e)) (q (w 0x3ae25880250956 0x3a2078c68f02a5 0x3c41848b370d36 0x2f6c60f89311752) (w 0x12c4257812f01aa 0x53403a820f0956 0x2dc27180eb0876 0x2a41b684b1004a))) (q (q (w 0xaac5d08cb2804b 0x1da06ac0b7056a 0x36c06a8b57000a 0x12c42ba8905016e) (w 0x1d401281a90426 0x2d6420140778152 0x32e426681dd1576 0x15d4109819700ee)) (q (w 0x6a403a836d120a 0x9405484b1016e 0x2a629e8a0e80ef 0x193205bc3f316e9) (w 0x1e9a06dc3530a06 0x14e2074c44b0e06 0x40c37e40eb852e 0x112c3bd40f1909a)))) (q (q (q (w 0x11541ae40e981d2 0x4e22a801281f7 0x122a004c4550011 0x1154222413388aa) (w 0x51622a86a2827b 0x2d8a0a6c45516cd 0x11545d4414f88aa 0x54e22a8c2c82a3)) (q (w 0x24a20abc4550dbd 0x1154174418b88aa 0x65e22a819683fb 0x12720ffc4550de1) (w 0x1154181420988aa 0x87e22a8638843b 0x288a124c455060d 0x1154632424d88aa))) (q (q (w 0x38e22a80e284bf 0xf22133c45516d1 0x1154230426988aa 0x15e22a805684db) (w 0xdf2159c4550949 0x115400742b988aa 0x95622a8254801f 0x3ba160c0c30b5d)) (q (w 0xb0e1cd80ed07e2 0x2da164c249016d 0x99c5aa42cb829e 0x1aec3548adf0c3a) (w 0xb4e265873503b6 0xb663de85410f51 0x3332170c2b7154d 0xde409c42e985e6))))))))) (q (q (q (q (q (q (q (q (w 0xbae3228607065a 0xbce10a8063120d 0xc0e408804b0f39 0x5cc04b85d50675) (w 0x148c1dc806b00da 0x28f45e089bb019a 0x25e16c82bf133e 0x260404984230465)) (q (w 0xec4f884831652 0x1de43b0876d0dfe 0xafc04b876f0e76 0x227c32d867b05b2) (w 0xca431e86431086 0x24e30880e9092e 0x2a1c1e683430f4d 0xf6c3cc842b0ca6))) (q (q (w 0x19cc13c822f0462 0x210c2f685d9118a 0x2fc2a888c10c02 0x40c3ce86e50ec6) (w 0x25e3bd879b0c32 0x1ae0358101026d 0x18c1df849900ad 0x5ce1ed84b281d3)) (q (w 0x1e3a119c851026d 0xb7c4c6430781be 0x18f414282890656 0x4dc1198843051a) (w 0x21d41068063042a 0x6a4482861903b6 0xb7e2c580fa8513 0x2aa457d81ab099d)))) (q (q (q (w 0x65a184c3f310ea 0x76c4f98ae30932 0x1a41f2813a861b 0x211c3b98169019a) (w 0xcc15f86110a82 0x129c25584a90122 0x1b5209dc2cf002e 0x4d44e88abf02be)) (q (w 0x335c10643158a82 0x9e41468199066a 0x180431985d9173a 0x8c416783150bfe) (w 0xc7600b85410ee6 0x1ff40ad887d023d 0x184437a84ad108e 0x15043b980cd017e))) (q (q (w 0x318412c431f802e 0x124c38e846b0332 0x137c1ed85d915fa 0x18041b881730d82) (w 0x1dcc18f8315063a 0xb3c00b85411016 0x4ee15f813b197a 0x964107822f00a5)) (q (w 0x184423581d1062b 0x137c1ed8493175a 0x32f41b881730d82 0x18c1a6431d8ece) (w 0x744101820f0332 0xc5c3488bac8407 0xc4610483350622 0x40c5d582031915))))) (q (q (q (q (w 0x8c415885230622 0x32f409d8767063a 0x4d209dc2cf002e 0x51c223431192e6) (w 0x1f543608cbc828f 0x68c2ac84f8862f 0xc420d1c505056a 0x11d42bb431d8206)) (q (w 0x51a18fc2d908ee 0x4c40ff407980f2 0x4c61ed85b7055e 0x51e3eb80770a39) (w 0x1b82157c1610da9 0x55a159c2b30b06 0x1aec26584df09c2 0x24a0abc4af062e))) (q (q (w 0xa3404c851f0bc2 0x16440c481d105a2 0x140c0fa81cd0b5a 0x11bc2be80fb04b2) (w 0xd041c5846308d6 0x132c26483a90d16 0x119a049c3db0d76 0x144417e87130212)) (q (w 0xf6c07a89830d6e 0x19fc303867508f2 0x1a9a084c673115e 0x15bc67e87090886) (w 0x16e42d982ed05ea 0x19d446c8673115e 0xca41468b8e83eb 0x90c084870905da)))) (q (q (q (w 0x18640fa867f0c8a 0xa3420d410988f2 0x42467e8a15142e 0x42633f86450c32) (w 0x42425c80a91149 0x2a623c84b507b6 0x952084c4a71589 0x63c25686e30c76)) (q (w 0x2afc4bf86d483eb 0x150466d42558a82 0x95615f825505fb 0x5c30c83eb042d) (w 0x31c32285cb0ece 0x19fc0338065019a 0x10a4441886910da 0x148c36587db0fae))) (q (q (w 0x9543e787430efe 0x12bc2568611057e 0xb6425382810212 0x8bc1748796818f) (w 0x2e43b381e9002e 0x181c2ef8981133e 0x6ac20a817a842f 0x1c7c40e820d041e)) (q (w 0x1f5412ac1d10a66 0x32440ca8a49175a 0x12f425d88410842 0x85c33f82810fae) (w 0x1dfc38385230f56 0x12b4308845718a2 0x31c08484a7095e 0x1efc12a8c5c842f)))))) (q (q (q (q (q (w 0x32f441585411492 0x324a12ac4af1842 0x12ec21082550a82 0x4242538281097a) (w 0xba2084c217018e 0x5c0f486c7045e 0x319c4cf80b9037a 0x1afc35e80f71302)) (q (w 0xb8438840f78d8a 0x319c2a380b90ec2 0x1a44e289d1147a 0x95625782be83d3) (w 0x177c07b821703d2 0x31c084867f0c0e 0x7a625784ad0c22 0x1c4405c82e10dfd))) (q (q (w 0x27144e88a3d0a8e 0x3dc0f4856500d2 0x42433f86070bbe 0x184422b80c7042e) (w 0x5ac063c4af095a 0x12f207bc4af094e 0x10d415f41098856 0x24ac33e416b897a)) (q (w 0x133c44281e995f2 0x18c07a830c842f 0x2d1a170ca3d133e 0xb9c33e84990616) (w 0x185c25687810dee 0x193a190c0df03b6 0x1b220efc70f03be 0x169a0eac30b03aa)))) (q (q (q (w 0x21d45cf83cb09de 0x134267845f13e6 0x77c327892b00aa 0x1ccc61785fc83bf) (w 0xe7c26b430b906e 0x1d54185812704ae 0x17fc46c85f7185e 0x1c5441b8977036a)) (q (w 0x4dc421863d0416 0xc2c0f783230e66 0x4dc421863d0416 0x14ba0dac7330646) (w 0xe5c02281f10ba6 0x49c2dc8095003e 0x236409a852d08ba 0x18fc42188af0bee))) (q (q (w 0x25616c847d0c7a 0x25410582151261 0x30bc23e81b500c6 0x143c1918755106e) (w 0x2563fe87150e66 0x49e3d1816f06e5 0x49c158822b01ed 0x49e3c78733017e)) (q (w 0x1bd40dac165018d 0x1f5a093c0f5024e 0x43409341ef938a 0x1faa093c1170236) (w 0x18dc2ee899f095a 0x3d409387a305d2 0x43438a81170e66 0x1dcc08d878f0462))))) (q (q (q (q (w 0x32f422087d4821b 0x274468810c822f 0x27608b8cbd0146 0x1644051c37104b1) (w 0xf840068015000e 0x28e1f080a2821b 0x118c09682010a3d 0x317427882d103a2)) (q (w 0x1c544158cbd0d82 0x15842bd88370076 0x1f5c04e88170eaa 0x12bc39984a71016) (w 0x8fc117810d0f1e 0x26616c80a30132 0xf8404c83710acd 0xa6c34384fe8133))) (q (q (w 0x166c2cc829106c2 0x198435281e30816 0x684316889f18ba 0x2b442b7819904f2) (w 0x151c41383710d9a 0x33404c883519b6 0x8bc122823f0ee6 0x205c3aa80070146)) (q (w 0x12b43f587d7094e 0x26608684af0e66 0x28e0568cd901ed 0x8ec51b8b9518b9) (w 0x1334267815b0146 0x1f5207bc099013a 0x436256804b0a86 0x3dc086815b0145)))) (q (q (q (w 0xa3420e829d0dea 0x28e41a82710132 0x18b42ee866107d1 0x8bc66d80a31376) (w 0x1ccc06684a70fae 0x28e25687eb095e 0x223c07083b10211 0x19842ee87330dea)) (q (w 0x22543c740f78cf6 0x20ac2a2830d0d06 0x6c40c181af09c6 0x8440e5861f0442) (w 0x1b41df85cb0baa 0x8540f5804100c6 0x301423289d10652 0x1d540448007065a))) (q (q (w 0x9c43eb8099013a 0x1a5431685dd019a 0x26ec44f863d0c52 0x12b43f584af0e66) (w 0x274436a406d85b2 0x1b43d180f702ca 0x1f5c4dd862d0bba 0x1ccc06684a71016)) (q (w 0x165425687eb095e 0xcd407180ac80db 0x1b54031822b166a 0x33413889d1147a) (w 0xe6c307819a8113 0x6cc1b28363079e 0x102c56184b9097a 0x1764462867304f2))))))) (q (q (q (q (q (q (w 0xef404486011086 0xa34066822f102e 0x14a044c7eb05b2 0x317460f857509de) (w 0x5ac41382810a0a 0x1ccc3f5823b0a8e 0x1f5c253880b095e 0x8bc0518099095a)) (q (w 0xec0ac871481c7 0x5ac0c58281106e 0x1bd4071878f015a 0xdec04487a3052a) (w 0xa342d485a70842 0x5413880a300da 0x8bc04c88170eaa 0x202c25687eb0fae))) (q (q (w 0xb642578733094e 0x1fac26886f48077 0x105456e40899016 0x340a181a9044a) (w 0x2e9c62e80a3997a 0x1dcc65b82370112 0x12bc3eb87330076 0x2a8404c84ad094e)) (q (w 0xee003800d002a 0x209a056c5fb1055 0x1314274819909ee 0x3cc2af82790392) (w 0xd7c21086950bb2 0xffc42e85ff0c02 0x20d2071c0cd147a 0x98c12540f78d02)))) (q (q (q (w 0x7da086c0990076 0x2740564117813a 0x3a436a411b8fae 0x1314029412780d2) (w 0x1f5434a830d0ab6 0x49c51e85ff197a 0x12bc3f587330fae 0xb742b784ad0ee6)) (q (w 0x46c117803b196e 0x3400a8007022e 0x732029c099013a 0x129c0448ba70146) (w 0x2a8439980990fae 0x98c003800d002a 0x14c08684ad0076 0x28e4688cbc8077))) (q (q (w 0x22639980890fad 0x4362488a2718b9 0x45e4c088b505d1 0xebc1d98c290815) (w 0x49e066816b0237 0x5ae3b980d30145 0x1fac39981270fad 0x49e25684a71016)) (q (w 0x1b540c2847f0ac5 0xa1c62e815903c6 0x4cc238838b01f6 0x205c3aa883701b6) (w 0xb64253880b1492 0x4360ca810c8307 0x28407981590391 0xa4c147810d0306))))) (q (q (q (q (w 0xa340ad85ad0f46 0x336c524842700da 0x1c05781270842 0x202c3eb809d002a) (w 0x1f5465e84a70112 0x264029878f0462 0x1ccc25687eb019a 0x45c0da87a280db)) (q (w 0x8c4066806d0e2a 0x2243f587330f1e 0x26402984ad094e 0x129c044803b02d6) (w 0x14e257803b895a 0x1c6a036c3b50fad 0xf3408c40998352 0xab466d82b30296))) (q (q (w 0x111c10d81570342 0x32f43ea80990e3a 0x12ac405813f028e 0x3400a80070962) (w 0x1c9a04ec0530ffa 0x6641e68279045e 0x1fac38e81290ca6 0x19fc31787730dea)) (q (w 0x1bd408486730cb6 0xcc1ed880b0fd6 0x26404e80070faa 0x15fc16088348143) (w 0x8fc33185690c5e 0x1fac0cc819701c2 0x2b4403a851706da 0xdc414083af07b6)))) (q (q (q (w 0x1bd400387d70faa 0x28404c8773013a 0xcc4054075896a 0x32f203accbd00ea) (w 0x28603a809d80ee 0xabc05081ef0e65 0x3406e87c30bba 0x1ccc42380170f46)) (q (w 0x2be3c780530142 0x1f0c2ee815d0935 0x14c0508733108e 0x5c3d1878f05ea) (w 0x1e3c17a80af0fd6 0x5d206ec0170f46 0xa8c14f863d0aae 0x1bd442180490a2a))) (q (q (w 0x4d418e899701e2 0xf4c06e80b901a6 0xcc40b80af0fd6 0x284399884705ea) (w 0x1ff400b87a30f1e 0x2b4048404980a6 0x126024810b0482 0x54003810b0a9d)) (q (w 0x109421640af801a 0x3c446283950812 0x126c06086010e96 0x1ccc3fe881707a6) (w 0x37616c86f50f1e 0x374078c4a90fd5 0x48425a80a100a6 0x12441b80af0066)))))) (q (q (q (q (q (w 0xb843ea404982ba 0x211c46d40af8e66 0x27443eb40dd8f1e 0x13ea085c0a10e66) (w 0x22140cc835f099a 0x18f45e0840d13da 0x180442185d9118a 0xf4c06e80150216)) (q (w 0x1e8c0b086d5052a 0x1243b9837702c6 0x1ff405087330066 0x1fac0ae86f500a6) (w 0x1b420640498952 0x23d43fe83d31286 0x4d430088c50bfe 0x1ccc02980491866))) (q (q (w 0x3c2036c0f10142 0x284399806d019a 0x1bd429f883480db 0x22dc060856f0d02) (w 0x12a43f583d30b1a 0x1c543fe883708fa 0x1e8c02987331866 0x1240368773002e)) (q (w 0x12601980e50142 0x1752029c2d90ba5 0xb643f240a185b2 0x42e16c865081e3) (w 0x173a08cc2d90b95 0xb64295412785b2 0x51e16c8a768253 0xa0b0c2d90af1)))) (q (q (q (w 0xb640db400385b2 0x1be16c806e82c7 0x191a0b5c2d90635 0xb64161418585b2) (w 0x32f416987d48317 0x1ccc6198094832b 0x66e1ed85b6812b 0x7520abc07702ad)) (q (w 0xf6c36e41af8326 0x6b60d686708367 0x1e8c3c780810e29 0x6de14e818a8103) (w 0x274a0e4c11901e1 0x36c16f41cd852e 0x75609e82bd0b52 0xa401586710065))) (q (q (w 0x160437a4029800e 0x20d40d680d70172 0x1c2a08033106e 0x244254861101ca) (w 0x129c6848619197a 0x8e40cb40078122 0x2b744d084a10516 0xae0148005034e)) (q (w 0x1c2c282ab1371 0x2431d8032800f 0x1456e8aff000e 0x1e015802f0052) (w 0x244014c541060d 0x1e003802b859e 0xca416b828d0505 0x17fc42186330c7a))))) (q (q (q (q (w 0x52c37a402f826e 0x58408c8733017a 0x1e3c0b782ef0ba2 0x2f61918755102e) (w 0x1ccc3b980bf19d1 0xbbc17881748297 0x17fc319893905b6 0x8320d6c231026e)) (q (w 0xc120f5c1a103ba 0x20dc17a889d095a 0x2d407141ef8ee6 0x184407383cd07ce) (w 0x7bc24884ad08e2 0x2044d681110dea 0x140c387d700d2 0x1b5439987a3001a))) (q (q (w 0x2063c787730462 0x211c0d680630425 0x93c5c787730102 0x3428788170f1e) (w 0x63c3d181dd0072 0x70410a87330362 0x71438083d70452 0x1c3a040c1a103d6)) (q (w 0x20443a80df009a 0x6840f581c50e02 0x222a040c1dd001a 0xbe441a841d12c6) (w 0xb8c45e822f0dea 0xd3c3e3819909de 0x25443a821517e6 0x134153892b0e66)))) (q (q (q (w 0x344087811d00aa 0x37c3b982d30e1e 0x1e8c0ee800d0f7e 0x1234195400d8102) (w 0x1e8c0b78abf009b 0x16411640558f1e 0x5d41c681e300b3 0xb54149828f108e)) (q (w 0x227c3188ab31272 0x77401c850f102e 0x249c3c782310f46 0x1543d187330102) (w 0x343b98215004a 0x300c06580bc804b 0x1f5c0ac86d50786 0xbc402a82310072))) (q (q (w 0x1ccc45e86f50f1e 0x16205ec2150f46 0x271202cc1dd17e6 0x1f5c31e86d51086) (w 0xe3405e884702b2 0x9445e86f500b2 0x15439980810f46 0x360068773042a)) (q (w 0x9614a80bf01b9 0x28434185d719dd 0x8c42a3806b076e 0x4d40628137003e) (w 0x1ff43aa81e50fae 0x184448786350d2e 0x18f4194828f133e 0x24e431b85dd0c62)))))))) (q (q (q (q (q (q (w 0x156423878f009a 0x1744023806502c1 0xca4149828f00aa 0x177431e8137026a) (w 0x24e402686370c62 0x211c3c78755102e 0x584032875080ab 0x1663aa8137026a)) (q (w 0x10c01e80350da9 0x1bd40ba81590002 0x205c30485e30a1e 0x18cc2f382db0eaa) (w 0x174402c85ff0c06 0x1d5440b8293064a 0x9437a88470462 0xc8c0b782f105de))) (q (q (w 0x63c7850f00aa 0x234205801d02d5 0x17c42ee866101de 0x7605f89bb0c5a) (w 0x3bc04680190005 0x1eac0be40038082 0x960ee881c8033 0xd6053854101ed)) (q (w 0x1d9a01ec9a50ee5 0x5cc11782310256 0x10625484b1095a 0x2bb400ac01519a5) (w 0x12c415f40558256 0x296424f82b880b3 0x97402a408d8632 0x1df40d48cc303ba)))) (q (q (q (w 0x66417a80968143 0x13e4359833518ee 0x15bc356826b0cae 0x169c44c84210826) (w 0x5cc2d880590b5a 0x25e25484b1095a 0xbd4081811f0f2d 0xcd405b8c77014f)) (q (w 0x23aa05ec7d505da 0x4a068c1e909de 0x10fc01b81d10162 0x334c02686e90f2e) (w 0x152c2a881ab03ba 0x1f5c3b38211041e 0x213408f80630172 0x34463b81030292))) (q (q (w 0x141428180bd0106 0x5cc3ea8cc3012e 0x16425484b1095a 0x4e2568d03197a) (w 0x20dc38a85c3108d 0xde2a08031023e 0x13cc63b85c30e0d 0x19fc30386e90aa2)) (q (w 0x108421f83ef0972 0x12b468187d500b2 0x7445878ae08107 0x295c2d68505175a) (w 0x16401b87dd0106 0x340c66187d50026 0x4400a4013895a 0x2e65e80130016))))) (q (q (q (q (w 0x1e5c37480411409 0x31dc01b80630ece 0x2b9c1a281dd0422 0x313c1628a930342) (w 0x1640058cbd056a 0x462568d030faa 0x4e3b389230dd1 0x2dc63b8103023e)) (q (w 0xa341558265057a 0x4415640158faa 0x2c68180150412 0x12c4256817300b2) (w 0x25bc63b40118952 0x14cc290838103c2 0x1df410780631996 0x16465e801103a2))) (q (q (w 0x1f5425484b102e6 0x211a008c4ad1a06 0xc408f87150592 0x3e411940378a82) (w 0xbb438387970a96 0x18c5ba81af0b42 0x2aca041c1d1041e 0x20c63b8887119a)) (q (w 0xd1401b87d70ece 0x83c1ef819900c6 0x6340e8820d0efa 0x20e2d88d030faa) (w 0x31dc03180a70291 0xab40d08ae70422 0x5400880830412 0xa3465e87d51a06)))) (q (q (q (w 0x12c425681730016 0x102005c0590952 0x18cc16d803d0a82 0x276c03188870bfe) (w 0x30ec0e581dd0422 0x5cc2828a930342 0x1f5465e84a90962 0x12b46818c770206)) (q (w 0xdac046401180b2 0x1eac2448707002b 0x21f2020c473095a 0x15043df8837002a) (w 0x11ec23c84730082 0x4200ac4ad1a06 0x541568a9303b6 0x2c2568cbd0faa))) (q (q (w 0x20a42a38cc88023 0x254424440418912 0x134a041cd0308f2 0x340c23d8083144e) (w 0x2c23980110faa 0x71421c400b895a 0x114c15640118382 0x12b423980150106)) (q (w 0x31da00accbd0022 0x22bc4da845d1506 0x30541c084bb0ce6 0x1f540fc822517e6) (w 0x12e405f8448811b 0x47c21083ef0dd2 0x3d40a685a90c0a 0x76c54082e315aa)))))) (q (q (q (w 0x23415687d50cae 0x12b402c8d03002a 0x25e0058cbd0022 0x154c04281b90a01) (w 0x1a141a383970732 0x1bc08c8623127a 0x116c00f804507aa 0x176c09b8135136a)) (q (w 0x19e430385e9115e 0x1f5c081867f0ce6 0xa3400940858e86 0x1f7452b8c831842) (w 0x10841158797040e 0x12ec25c82810a92 0x40c08f87d7010a 0x138c60882150b2a))) (q (w 0x216c3cb4013997a 0x16a407a8421023e 0x2b5424c82ed05fe 0x31dc32b81db012e) (w 0x5404682ad0026 0x32f43ea8d030022 0x12a425884ad02e6 0x2e005821500b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4766906054934564843083566110138399),(1,26127463994133958726140578879988668452342176333839),(3,15100993671),(4,98967590600839),(5,16711868513),(6,319903810258733752677620210938062832533542),(7,98967925956747),(11,1581239),(12,770195809891303502),(14,122516275364204734410660073199990443573273),(18,129758144454795),(20,12281569338),(21,15101026487),(23,3712091998898415016360205103611918),(24,3579082731498452017181),(25,1843314),(26,138555109056627),(27,4766906051914205581379657664159775),(29,120407127646320),(30,837769593967476787),(31,1040428831373148303),(32,1135033564565086301),(35,277328793864097631546246447120),(36,15100698736),(37,139102583791803),(38,34759015660898587941142554),(39,11812520075),(40,4464548963385313075256),(41,1823976541990764550),(42,7932924208294927843466),(43,98967925956750),(44,1761310),(45,69288159443515200121044408734784372753),(46,1585333595798102089),(48,8523413693229826498733),(53,1288079526508879883),(54,1013390737981440055),(55,23575307942155871548686342),(56,1062978720179241074),(58,87421040345200),(59,15503450227),(60,71031550081320614410403954),(64,8671010151721870647408),(65,138553095626845),(67,65288783350142316842197135),(68,1008923974879608944),(69,34155733486830477442940945),(70,6530926578161205075999),(71,1040434330676306035),(72,1843278),(73,186345389121381448695608482795401287672231555280814170),(74,623992812235356694152743878721),(76,1040432129908039794),(77,1103506163989913714),(78,1302643),(80,8671010164367194235056),(81,12282380438),(82,8338910223695779127410),(84,579425760603833660335813566555),(85,12618117929805699014681),(86,102816283836495),(87,10552379870161117306935),(91,129205234262192),(93,1058448728715944075),(99,986390583445758096),(100,127005002817671),(103,71032915280009050729881738),(104,581902246916498930941147086963),(106,9187518997881440100524),(107,837770146273615987),(109,9298280536464919437427),(110,539798076422293451014121185302),(112,12618009843414642122777),(114,2072801),(116,842266599142596623),(117,4464621025927757307959),(120,1747451636638908488),(125,116561924391106),(130,75264155684704996470218931),(131,136352529449062),(132,1585320400987488281),(133,1837523629186318408),(134,42041886268590915757376723652562886768),(137,986394433817034909),(139,2398342469450127876118),(141,26599578129825671523065878),(143,3579082731498452017178),(146,123159664853081),(147,1769933346462318598),(148,309519165997517732022256468002),(152,1058470171877269618),(153,995415927595483293),(157,5050901890834697198644153624551446),(158,1121515617918664857),(160,1121523313090437255),(161,69823362113466082195210355),(162,98968060395688),(163,15089702383366206349318),(165,6715326497892795809815),(166,842273747646120104),(167,869298644482130088),(168,98967590625448),(169,828762948831117480),(170,623996738956549883844738269240),(171,1121525515335155871),(176,14351814606019314769930),(177,3568508561317665567577431767834423411974782986),(180,123708011053072),(182,616563961856321681208038318158),(184,8523359635190219849843),(185,123159933337714),(187,710612342524821478048868286486),(188,194620672491619),(189,873790146729820294),(191,873796743799586950),(192,124804368777350),(193,56998293852896440571112946521231755418757391511327909589670827347120329318422),(194,14315123814493904920648),(196,873793445264703622),(197,3122240456195116118808366857724225041658363910),(200,1121523313359126711),(202,12550848626),(203,98967590600846),(205,124257364779122),(206,1121499123901980838),(207,11342585991),(209,1121523315171057833),(210,1044962121572753543),(215,8670811987840976789619),(217,8671010146774068281458),(218,986394433749745817),(219,25577627984503713000143540547558546620623458746374),(221,842273745968218226),(222,819734300642762767),(223,10201194520),(225,6973162020228349214734),(228,247613398103517339262421909510),(230,7626953570371634206016490975977494),(233,56524034345510701504708722),(234,623997043955417272257856348275),(239,5050901879651727511811022348247152),(243,2332739577330310856690096788619295),(244,8670987648018593267827),(246,4612122915974116999197),(250,69823546594419266970394739),(254,842273747176341654),(255,8043744285425212391538),(257,319903810704931907466972994309276490260502),(260,1121502422503915692),(267,1035947773613490291),(268,123616834470152191827386402),(270,102816418095243),(271,8080516178031825715357),(281,2398328957551734112270),(284,100617462112370),(286,102816485367922),(289,102816619585650),(291,842266599142613106),(292,851283145722757277),(294,8523238035800989048979),(297,842260551895662620),(298,1794078),(300,124258908258418),(303,98967926169768),(307,98967590600871),(308,842273747176202390),(310,8671010165468115255410),(311,1008925627905581208),(317,134155587002482),(318,1245208),(319,36574249204354882658844697),(320,15033565265),(324,8671010148974030217242),(336,873798945171775626),(342,119858848432296),(344,477898052143236709364611104790),(345,9150643533480057020530),(351,1294366),(352,11437526309087280939033),(356,1058448728581800093),(357,1058452027854946472),(358,1116998273120706712),(360,129207784415405),(368,10552596058884471709727),(373,15975628001108501454870),(377,6530791452577781506070),(379,6369414459848823588067810228781066),(381,1134992873239355453),(382,1117015867252219983),(384,1843230),(385,8265105218154795892800),(387,12281839674),(388,71031845229218646870540403),(390,129205166882958),(392,2213875024314985824278),(393,626472923775778651222440321176),(394,38386042732761683021305355193299689503),(395,16711491698),(399,2515308503280075556285756197109812),(400,581901641863153685184247652464),(414,15705358563),(415,1121523315372531878),(423,1139535512979595432),(426,12081004712),(428,120409074057355),(439,117661167575174),(440,1859698),(447,100616723685511),(450,10588867995857488306198),(462,12765583798204147130397),(464,129207449002171),(492,963870386419859479),(494,1058465771280498856),(496,120410684416114),(502,9298217483321491423404),(503,1490998),(505,15772180667),(508,623978001565770236149292228686),(509,623987672972327153182689853522),(510,1135043461982658740),(513,1040433231030558870),(519,64684246675837116960096270),(520,1441281085924712504),(522,86871284777103),(523,14564253847),(524,118209782292633),(526,1116998272918880313),(527,1035927981665894568),(537,8043649672444608487448),(538,13023797680640209903647),(539,74962071826273025092026482),(564,1040432681274564761),(579,71032915280008503389905010),(580,1135026959375114318),(585,1058470170803470504),(588,102816485294234),(608,708177872841491411419981119575),(613,129208120270962),(614,15705333875),(615,15436898419),(616,436896997912600601),(618,206716307021912),(620,105565264421008),(623,1121525515335147634),(627,623996741871657931575458627698),(643,136354945843335),(644,1121515066753458342),(645,1117019716349010086),(651,129204227285134),(660,8670834500341220032651),(666,9150296712868308394014),(667,37783396492987538466070557),(669,138554371571884),(673,138554237534395),(678,4464621025927824416824),(686,65893393987035604224016527),(694,1400651923061030938),(696,70730536107026071684268170),(698,8523359627492967194739),(703,136905640812658),(705,139104664068210),(706,134702456807590),(711,1135041810500321395),(713,1135043461982617780),(718,1103499570611110003),(720,106665581437101),(722,4464359791307088150553),(725,129205166858375),(730,37783212025555599678210098),(736,1121525515402305717),(742,4464580488031405129753),(748,3449143),(749,3481969),(750,3514655),(751,3547451),(754,606662256222175263997708968090),(758,1116998272919207993),(760,3514649),(761,3547417),(762,15705309280),(765,129205167079578),(771,3547423),(774,3187043),(776,1753174),(777,127006882013353),(778,1765467131706925062),(780,1499200),(784,127008761372807),(786,8670834505289022357643),(789,2066283061724846407694),(791,3547447),(792,3383611),(797,837770147884507251),(802,3547457),(804,1139539913039519931),(805,1044962122311319752),(811,134705946517685),(812,1116971880478400527),(813,3383639),(814,12765583798203610259485),(818,1017928977057505394),(819,842273746773524594),(821,3514715),(829,3514721),(836,990912328639266843),(837,129207784661131),(839,1135030266030686301),(840,9298280536463375671411),(848,8117553796212875288733),(856,9335110974215340597362),(858,1121520564311597170),(860,3383667),(864,1121525515335049330),(868,6936818044912748806259),(870,9003029023752843591794),(872,124257498996850),(873,1058472919582482546),(883,851280397144834163),(885,842273747041992818),(892,76472675504797274000932979),(898,1022417731398590602),(903,6899902032168378056819),(907,1121520566325100658),(910,8671010163816297185394),(911,1139539913039290541),(918,1843313),(930,9335169523759543853171),(939,842259452384034894),(942,75264635322574957228515506),(958,127005875372202),(965,15436562490),(975,309521584070549423609117614102),(976,15705047104),(995,124806650757288),(1002,234),(1027,70125962426643834552836167),(1028,15705260122),(1044,16913318012),(1045,1917007),(1047,16644915320),(1048,16913350780),(1055,2031736),(1057,3383583),(1058,2629919),(1059,981886980864598043),(1061,1117015863091658841),(1063,127008761233591),(1065,3449209),(1068,15436873824),(1076,3579064711049407315982),(1077,33853022344527157685223464),(1078,3579064711049407315990),(1082,129205166981262),(1086,981870488190722141),(1087,1532075),(1090,1917158),(1093,11437526296992653131814),(1097,873801143523885190),(1103,3383607),(1107,37783396411922745173434393),(1112,190771777732688),(1116,37783396492985339442855992),(1117,2629943),(1119,284752808613717738307371589654),(1122,3449175),(1123,1008923976825790611),(1132,3416445),(1134,15704768542),(1142,129758144315579),(1149,3247018808625449869326),(1151,127005875323022),(1154,15503745190),(1157,11806790008317569146936),(1158,284752808613717738307371589657),(1159,1441218405574606903),(1164,1116998273120780461),(1170,37783174906860530037088278),(1173,129207784136843),(1175,9529810983),(1176,129205167063182),(1178,12684992654),(1180,11585073225236054728730),(1182,6510223377),(1190,13872496542762007986201),(1191,113643639274792352479641625),(1202,34759975017706603835285526),(1204,1288077324264357913),(1212,4462672391594907445082475408384022),(1213,3579064714900986707990),(1215,3579064710499651502097),(1224,2066283061724846440470),(1225,3247018808627060531226),(1229,35063091916325800731099158),(1233,873795096142897298),(1242,12765561280205473407007),(1246,9187577545776241746090),(1258,14020088512500852293692),(1268,4612208489316651565116),(1270,11806974659751722885176),(1272,1585335794821431325),(1273,129205167005838),(1278,226503757856816),(1280,1117019716349247654),(1282,2398324455051618361358),(1291,1441220604597854256),(1295,3579060207452397232153),(1308,1116998272918601785),(1310,1288077325875011598),(1313,1585333595798167632),(1316,1121523315305160857),(1318,12618090910408166268950),(1321,34759975017706601956188174),(1340,873801694353686698),(1342,29319808829436374502596625),(1344,129205234262170),(1347,1585335794821455960),(1351,1058470171877130378),(1353,127005405561001),(1354,103366643761299),(1358,571996609764109550677930729494),(1360,873796744135131270),(1363,127005942538390),(1365,6272586602631016144947),(1369,11437499272096421175334),(1376,873801694353686701),(1378,1835104),(1380,100617260572807),(1384,1040455773099180166),(1392,139103993348269),(1404,1058470171877269642),(1405,129207784521915),(1412,1053944579198648486),(1450,1117019716348870822),(1456,7342241038884607229974),(1465,65893947393870761792094364),(1469,1058448727910523015),(1479,127005942538418),(1482,1058472918978617513),(1483,8080547705428643233947),(1486,11437499272096421175318),(1487,1022419932166848682),(1494,98967590600782),(1500,11811512359),(1510,15705227350),(1511,130307631538349),(1512,6863017558368784269427),(1516,129207784308875),(1529,129206173704365),(1531,103916131229862),(1533,1058443230822129803),(1538,3209985700644520189978),(1542,1585320401054588943),(1544,107),(1546,9664471121),(1549,75264635291046463315312792),(1552,1139547609419391129),(1579,6973711527561803710492),(1580,1116992768381034553),(1590,3579078221848289452046),(1595,1523770),(1597,626472924513693461712236642456),(1599,1116976276981882958),(1605,6040502350),(1608,1134992874514653262),(1615,1022435325195247754),(1628,1117019716348993704),(1629,9150593984536695742522),(1630,230),(1631,7896012694752607789190),(1633,127005942538416),(1637,2064508),(1641,9799024774),(1655,1761376),(1662,15704997946),(1665,1785946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083826 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x460f981f905cd 0x2e254800b1589 0xb6a009c403154d 0x6f4118888b125e) (w 0x18c409b80630cb2 0x25fa00ac843113e 0x21f436a815b1096 0x1972042c541023e)) (q (w 0x56c383847b1162 0x1d9c55585a50dd2 0x136460a80850fb6 0x2aca04bcd030206) (w 0x28e43b3832d1176 0x8ac00685410f2e 0x14944958381012e 0x2d540cc8205151e))) (q (q (w 0x1f5465e821502e6 0x10c037400d831e 0x18c41ea80cb05b6 0x8c431e81e71322) (w 0x28e43b3832d0466 0x10e08187430f2e 0xf420e814b1321 0x150408f887d0ee6)) (q (w 0x5cc03e822b0086 0x40c6088215059e 0x33bc00684c51a06 0x12b425480590016) (w 0x214681403d8962 0x16c30d82f68087 0x19fc33a80530bbe 0x31b425d806700ca)))) (q (q (q (w 0xf540ad870708f6 0x8c42d281e70dd2 0x1d0c3ed86cb0ece 0xf426c8c150086) (w 0x12c40b9800d098a 0x3044677800b0952 0x1642568d030206 0x89c11182ac801b)) (q (w 0x28e400a89fc807b 0x1a411940158f2e 0x150436a87a3083a 0x8941564015802a) (w 0x3401e80150452 0x2c25484b102e6 0x12b46818103042a 0x18c119400d80b2))) (q (q (w 0x2f4412f828d11fe 0x560d4863b042a 0x64c0098529193d 0x6a465c8619002a) (w 0x40c00680170c76 0x5cc65e87d51a06 0x16425484b1095a 0x1692006c2cf0016)) (q (w 0xa9402840158462 0x1e5c3ed86e918fe 0x7440a24043802e 0x1f54051877d0026) (w 0x14606c8419197a 0x2c677800d0086 0x14600680508087 0xbbc1788a7d008d))))) (q (q (q (q (w 0x340c42588170eaa 0x694550802f0466 0x15403181b1038e 0x774108890502a2) (w 0x1864050828d059a 0x32f4661877d0352 0x10c2a087d500a2 0x1640058cef001a)) (q (w 0xbe00b84ad0952 0xbc021c1031a05 0x1e8a017c4ad00b2 0x5840c240478866) (w 0x222c5dc82da80a3 0x142029c62d0c6e 0x1ac02e88170eaa 0x264402985dd0cf6))) (q (q (w 0x8c400a8047052e 0x10c681811f0a82 0x12c40b98059001a 0x20d467784ad0952) (w 0x2c01785410ee6 0x72c2b68ab2808f 0x18c108820f0332 0x1e5c02985dd026e)) (q (w 0x1d9c11887db1472 0xf4421881c880a3 0x12e425d8393008a 0x4dc4da839d008b) (w 0x11ec2ee866b0cf6 0xa340cc827280a7 0xbb40e58335041a 0x18b431b893905b6)))) (q (q (q (w 0x56c383405b8462 0x32c062805b00a6 0x5437480510562 0x1f3c3a187db0ece) (w 0xbc02180471916 0x12b40b98405001a 0x2c02c84a90962 0x1d5c172400d99de)) (q (w 0x116a017cc570e0e 0xbc23d845d008a 0x188415680190476 0x22140d081cf03b2) (w 0x24c4108820f099a 0x4d403180cb018a 0x1774335867b026e 0x12a425884ad02e6))) (q (q (w 0x1f3c6458cef00b2 0x1dfc00587db0e86 0x1f5200cc405001a 0x12a4258817303d2) (w 0x12b4138800d0efe 0x53c4878796805f 0xbc26680b705da 0x12a425884ad02e6)) (q (w 0x343bf800b0fb6 0x2a4a00cc0190c86 0x64017ccbd10fe 0x224a00cc00d0efe) (w 0xb9431082ad0476 0x13344428ac114f2 0x3e438382c90492 0x101464587ab01ea)))))) (q (q (q (q (q (w 0x12a42588173005e 0x53402a4043895a 0x1df40d481cf03b2 0x133c5ec8af8808b) (w 0x1d9c0228047910a 0x5cc01780430032 0x16425484b1095a 0x200a00cc00d0efe)) (q (w 0x1dac385879b0a6e 0x53c1a7868f006e 0x2dc41f82c903d2 0x16402287d5005e) (w 0x640178cef0016 0x12b425484b102e6 0x12c42568173008e 0x660068c770952))) (q (q (w 0x2a0419084150dcd 0x1f5438a80ad061a 0x12a42588173197a 0x1504256800d18ee) (w 0x16408f80f50062 0x342a0830719de 0x2a0405c81c2805f 0x21d407a81fd00c6)) (q (w 0x2340d4828903b6 0x5c3cb8cbd0faa 0x3400c8c77042a 0xc6017805919de) (w 0x8a44ea834f0fb9 0x22c31f86cb11b2 0x1f6c10a8c59121e 0xf201bc2ed0ece)))) (q (q (q (w 0x1f5c01b879705fe 0x154a01bc7d503d2 0x176c139855b0b2e 0x19cc33c862f0d72) (w 0x12ec0cc85270cfe 0x2dcc60a887511da 0x8540ad822b0aba 0x1ba40f484c50fae)) (q (w 0x76c171822f0b4a 0x5cc01b8a8101ea 0x31dc3ea84a90962 0x12b4677800d0032) (w 0x2c3ed80310ece 0x1ba01ec02f00b2 0x33c062801f0072 0x136404582331322))) (q (q (w 0x8bc01e8a390f2e 0xb8c3648a9501ea 0x1f5c0ed80371502 0x12c40b98cbd0faa) (w 0x6463b82150952 0x1640058cef001a 0xc43b38743095a 0x2e2568d03005e)) (q (w 0xc1c0ed830f0df1 0x15043ea808310fa 0x31dc25484b102e6 0x11cc2568cef001a) (w 0x3d414440198016 0x1f540ed8a810df2 0x1224383830f197a 0x11cc681847b0032))))) (q (q (q (q (w 0x33bc0068c770016 0x12a425884ad02e6 0x40c3bd400b80b2 0x2d407d400d8f36) (w 0x84c0e0825e8033 0x124669401f8422 0x108c4cd402f8a82 0x9e2018c3cf0ae6)) (q (w 0x210c44f8a3d0042 0x82419a4021819a 0x23ea01bc5a1029e 0x10d408483af0766) (w 0xf600586108073 0x9f2021c00b0249 0x11601e883f085e 0x25a2023c1e50621))) (q (q (w 0x3042a0884702ee 0x340c253809107a6 0xc040158049894e 0x26f2028c03d0086) (w 0x1f54029c1db0cae 0xf740d783fa80ab 0x39425387d50a0a 0x88c01b40598956)) (q (w 0x192c04782c70f8e 0x36c1e980590b5a 0x150410b8d030f7e 0xafc02480550016) (w 0xf402884a70956 0x108402180e5008a 0x11613e80430122 0x10e02280330085)))) (q (q (q (w 0x58a022c00b0965 0x3fc32286070be6 0x126084886d0cfe 0x10602088a71051) (w 0x1cda028c09d0089 0x22202cc7db09a2 0x16400582a50a9a 0x10c01e8051095e)) (q (w 0x167c27e880680b7 0xbac33186ab0816 0x216406082a50352 0x16c395880f0f9a) (w 0xf402884af0c32 0x3413f405d8086 0xe43ed400d8f36 0xfba032c7770e6e))) (q (q (w 0x12bc0328067853a 0x2c02e861100a2 0xe43bf406b8086 0x62c25c407d8ec2) (w 0x17c433d80230212 0x1d0c316862b01fe 0x2e7411880150f9e 0x1f41f78039121a)) (q (w 0x144257806507b2 0x10c005805d0c22 0x8bc00e401580d6 0x12c0aa81210226) (w 0xfbc01c87430f2e 0x10c00a82cf00b6 0x115c005805d0c22 0x12bc15f806b00a2))))))) (q (q (q (q (q (q (w 0xee4315401580a2 0xc0a00ec90d0462 0x214c31e894f0822 0x1e1417086011086) (w 0x17d43e6829d003a 0x54395880f0eda 0x184402884af07b2 0x56005804300ba)) (q (w 0x99c29981d700e1 0x2c358871d0366 0x540b94005800a 0x16e2838cd2803b) (w 0x1d465e8371000a 0x10c3ea82a50a9a 0x106020878a800b 0x17600584cb1401))) (q (q (w 0x2a4418406b8352 0x14020806b1012 0x6ec0d382528083 0x90c05d87050cce) (w 0x2214054880880e3 0x1466581ed00e2 0x18641528041014a 0x10c005883f003a)) (q (w 0x1643f74005802a 0xf426887d6803b 0xafc00e82a50a9a 0x2c00284af0c32) (w 0x1ac2fa40058086 0x16002801510b2 0x173200ec4cb1539 0x6da020c4e509d6)))) (q (q (q (w 0x3bc13b84b90036 0x3fc2f9862f0ce6 0x264c50f86630cb6 0x14033401b81c2) (w 0x96c1ba831e80b3 0x12e454384d5129a 0x19cc35280ed01de 0x25ec331865b0be6)) (q (w 0x32f2033c0c301c2 0x30c033835f003a 0xfbc681800b0c22 0x54021883f00b2) (w 0x4c202cc7d5000a 0x66438e40678996 0x198c31782c1090e 0x216400e835f0156))) (q (q (w 0xa7400586110186 0x2162038c5f50eda 0x203c03885f500ce 0x1400a804300b2) (w 0x1844268876680b3 0x19e25782bf0016 0xd7c00e80410fa5 0x48c25c401d853a)) (q (w 0x17cc33980ed0006 0x6c331865b0c0e 0xa74070899311f6 0xc00e87d48007) (w 0x19c01c87cf0e86 0x5402182bf00ca 0x12bc1ec84570c22 0x2b14002800b00b2))))) (q (q (q (q (w 0x1600687228007 0x3615286190bd9 0x1aac526894f1005 0x1e7c3c140158cc6) (w 0xca426082f50037 0x27b430c4005800a 0x1914303800507e6 0x20fc072800d002a)) (q (w 0xc25384ab007a 0x1c82002c0170086 0x1aac17a864513da 0x1c8c29a894f1172) (w 0x1406087390e4a 0x39441f83ef002e 0x10c001803d0956 0x1302002c0030066))) (q (q (w 0x18bc5ce80af0036 0x1cb414e80150c0e 0x12ac07284a7107e 0xc01e80050186) (w 0x1600180330086 0x2f32006c00d0f3d 0x3441840158016 0x2372006c82f1012)) (q (w 0x1e7a006c00d0182 0xfbc4048831053a 0x20bc006801707b2 0x12ac07284a70016) (w 0x160018005002a 0xe00280330005 0x303409c4005837e 0x1022006c385086a)))) (q (q (q (w 0x214c2ec88c5039a 0xc00286e8802b 0x1ad411c875c8007 0x2c06a81530afe) (w 0x6e08280fa800b 0x760098cbf171d 0xc1a01cc12f0089 0x1cb40218d0312ca)) (q (w 0x2c30880c10072 0x16601980388083 0x4040b140418082 0x181c2f9829512d2) (w 0x1dec39e87870c8a 0x29344b286630ec2 0x18f40b140658182 0x227c07f85f10bba))) (q (q (w 0x8c45ce89910c5a 0x1e6c3b58783052a 0x30403287490fea 0x2c308804100b2) (w 0xac01c40418086 0x2dec0ef402b8082 0x344277806d09b2 0xfbc0ed81e90b82)) (q (w 0x65a032c7d50e5a 0x294c03189f3126a 0x76c0328d030d92 0xac30880410086) (w 0xc01c87d50016 0x19426781e880cb 0x164020802b0faa 0xbd434483108057)))))) (q (q (q (q (q (w 0xfd43bf81cb0a36 0x113c427854106fe 0x306c63d8ccb067e 0x105c04487d5003a) (w 0xaac2c28bf70a12 0xc30c81a90026 0x4e00584a7025e 0x3f449e802300dd)) (q (w 0x3014024890d01fe 0x1e5c3e68a05052a 0x150411887cf0e86 0x4bc04483ef18ee) (w 0x4c00ec6110182 0x30401584a70086 0x7a009c00b0c22 0x2f440a1828d05e6))) (q (q (w 0x2c30c81a90346 0xc0218013003a 0x1844060802b094e 0x11bc24c40138016) (w 0x1f5429d81db11da 0x7602a826f0326 0x1060d4816d0339 0xa5417088451215)) (q (w 0x1f243cb80410ece 0x1f542a081db07e6 0x4bc001800b0112 0x32f40158013094e) (w 0x10626f87d48027 0x24a024c0130006 0x9b438b82590036 0x124c1a0838b08d6)))) (q (q (q (w 0x115c2ca86c10996 0xc00dc7d5094e 0x4c0158049025e 0x1dc15f4013997a) (w 0x182015ccbd0026 0xc5c002800b014a 0xc15f84af06e2 0x1260ab87d4800b)) (q (w 0x4c00182bf000a 0xc4a002ccbd0056 0x4e001800b0576 0xae09382990c29) (w 0x5c00180490089 0xac13c4055800a 0x3f4317802104ea 0x21b433f867301fe))) (q (q (w 0x8c40af8c150212 0x5c1f78c7707f2 0x150400e87cd0e86 0x10c00982bf0112) (w 0xf6427186110006 0x5c0058055095e 0x89c09d4013800a 0x1a4402582bf18ee)) (q (w 0x2c1ec80030faa 0xdc3bf401d802e 0x150411187ab0276 0xd543ea82bf0112) (w 0xf640018013003a 0x5c0058055095e 0x1b043ea4013800a 0x7441118314803b))))) (q (q (q (q (w 0xdc41f786d308d6 0x10400e83550faa 0x1542578013057e 0x1400b86110006) (w 0x5a2001ccbd0016 0x2446818a5300d2 0x2c00286110086 0xc253872d0602)) (q (w 0xe13e80030066 0xb8407a80e90379 0x160ed81350272 0x4e00582fd0f91) (w 0x4c015c429107d 0x8d41548b8e8027 0x2f3c3a240378006 0x184c1408b608087))) (q (q (w 0xbec4f44055975a 0xd410f8ccb1922 0x1540c681cf0086 0xf400986190052) (w 0x31dc01b81a902e2 0xa603b800b0966 0x15d4039824d19a5 0x5c40018057001e)) (q (w 0x21a2007c1a90016 0x44031828101ea 0x2e45538269003e 0x4c01b800f0052) (w 0x6a40058c7702e2 0x14a4150400f8006 0x6a448280030326 0x894012807a8027)))) (q (q (q (w 0x50c3e3801f179e 0x2b44266801317a2 0x2c16781f501ae 0x4e0d480770006) (w 0x12cc009800f1589 0xfbc007c0770016 0x32ec006877e804b 0x3ac3eb4029819a)) (q (w 0x1844066800d0fb6 0xebc20540358016 0x10d43008a43118a 0x1e943cb87a1000a) (w 0x94066802b006a 0xd6005800f0c22 0xae005802b0c21 0xcb4521807f00dd))) (q (q (w 0x19dc01180fd01fe 0x5445f89910c82 0x1d0c3ed8a39081e 0x8c430880cd001a) (w 0x10d408d8a42802b 0xac00a87a50f2e 0x33403b80350052 0x2c0078611004a)) (q (w 0x144228410801f 0x2b12002c00b0c22 0x189467e400f801e 0x6745e889051542) (w 0x5040d18aa7171e 0xc00582b70352 0x7e44d1870e802b 0x76c1aa86c90076)))))))) (q (q (q (q (q (q (w 0xc524807700a6 0x8e2a0882b0f7e 0x7e45cb8aab0405 0x14c0ed83550d92) (w 0xc524800b0c22 0x1f5401187670f56 0x1c1c1e686a08047 0x231433989f10812)) (q (w 0xe2c30088431996 0x1f5417086490742 0xfbc00687ab027a 0x184400180230842) (w 0x31dc1f780cd0016 0x5600580150c22 0x1dc00580130965 0x21ac023804c8027))) (q (q (w 0x7540c1839101ea 0xa4c14782f50166 0x249414685a90b3a 0x29243df810d1996) (w 0x1e8c30880cd0006 0x8e03b803b0016 0x2d45f9846f0305 0x8c1aa858f0406)) (q (w 0xa3c14985a90b3a 0x4346658925051a 0x1e8c01d81170e2a 0x29242a087bf00ee) (w 0x2c30880cd0006 0x1dcc41580150462 0x18442108423084e 0x32011c5410016)))) (q (q (q (w 0x15040118773019a 0x16d2006c00b0c22 0xa4c306812902f2 0x15bc17a892501e2) (w 0x7542d48ccb0722 0xc12882bd1842 0x4b2011c23109c6 0xe2c23180db0032)) (q (w 0x7ec5f9871f08de 0x661aa820303f2 0x1f3c28787d70046 0x184406687ab0e86) (w 0xc52482310016 0x108c21380238faa 0x8c408b87070842 0x960058611019a))) (q (q (w 0xc401183c512f1 0x754665838b091e 0x1c1c3d580031842 0x18440668231022e) (w 0x643eb80250016 0x8c408b87070f56 0x29240058611019a 0x51a00cc7d50006)) (q (w 0x285c026863d0042 0x42c17a82310432 0x332c4928031051e 0xf1402f83ab0a62) (w 0x1f5c4bc83bb0502 0x943a187cf0716 0x45c383844d0266 0xe4430880cd0462))))) (q (q (q (q (w 0x2c2598019027a 0x1f5400187ab00ee 0x4c00687970ece 0x1dc00584b3002a) (w 0x1dc15f8ac5001e 0x3e15b8190801b 0x11bc18684150e1d 0x32f2009c1db15f6)) (q (w 0x2fec294400d801a 0x2040d488ff0efa 0x1c048802f03ba 0x372003c00d0e5a) (w 0x3343d184a7000a 0xf4006872d0ee6 0x40ae8094800b 0x1c3d18773000a))) (q (q (w 0x12ac07284a70006 0x32f43ea800d0e5a 0x600684ab057e 0xa002c1650005) (w 0x360008007836a 0x26004826715a1 0x202a00ac15b0005 0x10842ed88690aa6)) (q (w 0x4dc07984fd0c06 0x18c013802d09f2 0xc240d585ab0a4e 0xa040bf82610a42) (w 0xb8c07a846f023a 0x126410a822b152a 0x1f1c5cf82cb05fe 0x150c0ed85a1172a)))) (q (q (q (w 0x54006804b07e6 0x4001800b0072 0x66000800302ce 0x1f52004c00b0011) (w 0x56c00640198032 0x3600180010072 0x5c00280131109 0x640068039099e)) (q (w 0xc0b38001025e 0x95402840058002 0xc0008167000a 0xaa411c82848003) (w 0x1600080030352 0x1b442c1827b0b8d 0xd441b7400d8002 0x121c00684e707da))) (q (q (w 0x64c000800b0996 0x7a002c7d5000a 0x142c2b8804f007e 0x1ac0d484690132) (w 0x1c72006c0010006 0x2c21b84870342 0x1400687d50002 0x11a2002ccbd008a)) (q (w 0x140018049056e 0x66a002ccbd008a 0x36002800106e2 0x3240c48115048d) (w 0x2c08381ff039e 0x4e10e84e30002 0x4c0d083711401 0x14000800b001a)))))) (q (q (q (q (w 0x40ca400d808a 0x14006800f0027 0x4fc2fd400d8006 0x40cd823d067a) (w 0x1bac08a8180801f 0x2c05282431592 0x4200cc0010006 0x73c00c841f027e)) (q (w 0x874000800b03fe 0x1e44f94011801e 0x660008345067a 0x87400c81310fa9) (w 0x11400780110002 0x16a002c005001a 0x132c159868b07c2 0x1043ea80050002))) (q (q (w 0x27c043400d8002 0x26c1fe817b04b2 0x11ac28b891915c2 0x1a2c50085070682) (w 0x124c00480610d9a 0x31c000800b0996 0x22007c0050006 0x3c3ea40098f8e)) (q (w 0x4006801b001a 0x2c22007c005095e 0x684114819f0e3a 0x3c000800b031a) (w 0x3e0028003018e 0x11bc23185e50b25 0x1b341688ae10a3e 0x132c24981d100c2)))) (q (q (w 0x1400480010016 0x26007800d0faa 0x3400084af0035 0x172004c009000a) (w 0x243ea81a10002 0x32f40008009003a 0x199423686ea8013 0x36000818103a6)) (q (w 0x3406988c70375 0x2c12183591592 0x4c00280030002 0x1c00240038012) (w 0x5400081950006 0xca001c003002e 0x30002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h87 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083826 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4131,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1121 82),(R u98 Z2163 98),Z3463⟩,⟨(R Z374 u16 16),Z1381,Z2343,Z3765⟩,⟨Z633,Z1528,Z2671,Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2997,Z4054⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4150,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1205 u23 23),Z2223,Z3546⟩,⟨(R u65 Z447 65),Z1407,Z2376,Z3849⟩,⟨Z671,Z1552,(R (R Z2750 u119 119) u125 125),Z3965⟩,⟨(R u87 Z950 87),(R u98 Z1936 98),Z3111,Z4074⟩⟩,⟨⟨(R u1 Z205 1),Z1273,Z2261,Z3616⟩,⟨Z519,Z1438,(R u111 (R u80 Z2465 80) 111),Z3899⟩,⟨(R u111 (R u80 Z757 80) 111),(R u98 (R u65 Z1692 65) 98),(R u63 (R u55 Z2814 55) 63),Z3992⟩,⟨(R u82 Z1007 82),Z2020,Z3223,Z4097⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1322 82),(R u111 Z2303 111),Z3722⟩,⟨Z558,Z1490,(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨(R u80 Z818 80),Z1751,Z2947,Z4034⟩,⟨Z1074,Z2109,Z3341,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z1161 87),(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),Z2361,Z3813⟩,⟨Z647,Z1533,Z2693,Z3950⟩,⟨(R u82 Z902 82),Z1875,Z3004,Z4058⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4157,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1214 87),Z2229,Z3574⟩,⟨Z455,Z1423,(R u127 (R u111 Z2414 111) 127),Z3861⟩,⟨(R u80 Z701 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2755,Z3970⟩,⟨(R u87 Z961 87),(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),Z1282,Z2267,Z3632⟩,⟨Z528,Z1442,Z2511,Z3905⟩,⟨(R u111 Z768 111),(R u34 (R Z1729 u2 2) 34),(R u55 Z2862 55),Z3997⟩,⟨(R u82 Z1012 82),(R (R Z2061 u103 103) u120 120),(R (R Z3227 u125 125) u128 128),(R Z4103 u103 103)⟩⟩,⟨⟨Z309,(R u82 Z1329 82),Z2311,Z3737⟩,⟨Z565,(R Z1498 u125 125),(R u55 Z2606 55),(R Z3928 u103 103)⟩,⟨(R u80 Z823 80),Z1780,(R (R Z2960 u123 123) u125 125),Z4039⟩,⟨(R u18 Z1082 18),(R u34 Z2119 34),Z3399,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2200,Z3495⟩,⟨(R u1 Z417 1),Z1398,Z2365,Z3830⟩,⟨Z653,Z1538,(R u55 Z2703 55),Z3955⟩,⟨(R u82 Z909 82),Z1905,Z3016,Z4062⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,Z2240,Z3589⟩,⟨Z488,Z1427,(R u127 (R u111 Z2427 111) 127),Z3873⟩,⟨(R (R Z745 u16 16) u31 31),(R u80 Z1644 80),Z2787,Z3976⟩,⟨Z970,Z1965,Z3177,Z4084⟩⟩,⟨⟨(R u65 Z233 65),Z1288,Z2272,Z3641⟩,⟨Z539,Z1452,Z2539,Z3909⟩,⟨(R u80 Z808 80),(R u98 Z1735 98),(R u55 Z2869 55),Z4006⟩,⟨(R u87 Z1053 87),Z2070,Z3321,(R Z4107 u103 103)⟩⟩,⟨⟨(R u87 Z329 87),Z1341,(R Z2327 u125 125),Z3756⟩,⟨(R u80 Z598 80),Z1502,Z2630,Z3933⟩,⟨(R u80 Z829 80),(R u34 Z1801 34),Z2966,Z4045⟩,⟨(R u18 Z1095 18),(R u34 Z2135 34),Z3437,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4146 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1197,(R u111 Z2207 111),Z3521⟩,⟨(R u65 Z440 65),Z1402,Z2370,Z3840⟩,⟨Z658,Z1545,Z2733,Z3959⟩,⟨Z917,(R u34 Z1912 34),(R (R Z3092 u59 59) u64 64),Z4068⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1265,Z2256,Z3596⟩,⟨Z512,Z1432,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3881⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R Z2802 u120 120),Z3980⟩,⟨(R u18 Z986 18),(R u55 Z1977 55),(R (R Z3201 u61 61) u64 64),Z4092⟩⟩,⟨⟨Z244,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3706⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3917⟩,⟨(R u80 Z814 80),(R u98 Z1740 98),(R (R Z2933 u59 59) u61 61),Z4012⟩,⟨(R u87 Z1063 87),Z2093,Z3333,(R Z4111 u103 103)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z1367 u31 31) u59 59),Z2332,Z3761⟩,⟨Z622,Z1510,(R (R Z2645 u119 119) u123 123),Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),Z2991,Z4049⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3456,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,Z2166,Z3464⟩,⟨(R Z377 u16 16),(R Z1388 u95 95),Z2345,Z3774⟩,⟨Z634,Z1529,Z2681,Z3946⟩,⟨(R u18 Z891 18),Z1854,Z2998,Z4055⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1210 87),Z2224,Z3553⟩,⟨(R u65 Z449 65),Z1411,Z2377,Z3854⟩,⟨Z678,Z1606,(R Z2751 u125 125),Z3966⟩,⟨Z952,(R u98 Z1937 98),Z3112,(R Z4075 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2262,Z3618⟩,⟨Z522,Z1439,(R u111 (R u80 Z2468 80) 111),Z3901⟩,⟨(R u111 (R u80 Z759 80) 111),(R u98 (R u65 Z1694 65) 98),(R u63 (R u55 Z2817 55) 63),(R Z3993 u103 103)⟩,⟨(R u82 Z1008 82),Z2021,(R (R Z3224 u125 125) u128 128),Z4098⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R u111 Z2304 111),Z3724⟩,⟨Z559,(R (R Z1495 u95 95) u125 125),Z2594,Z3924⟩,⟨(R u80 Z819 80),Z1763,Z2948,Z4035⟩,⟨Z1076,Z2111,Z3352,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4137 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R u87 Z1176 87) u95 95),(R (R Z2195 u47 47) u59 59),Z3489⟩,⟨(R u1 Z408 1),(R (R Z1393 u95 95) u123 123),Z2362,Z3816⟩,⟨Z650,Z1534,(R Z2696 u120 120),Z3951⟩,⟨(R u82 Z903 82),Z1886,Z3007,Z4059⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4158 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1216 87),Z2230,Z3575⟩,⟨Z459,Z1424,(R u127 (R u111 Z2418 111) 127),Z3864⟩,⟨(R u80 Z713 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2767,Z3972⟩,⟨(R u87 Z962 87),Z1955,(R Z3121 u123 123),(R Z4080 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),Z1283,Z2268,Z3635⟩,⟨Z529,Z1444,Z2525,(R Z3906 u103 103)⟩,⟨(R u80 Z804 80),(R u98 Z1730 98),(R u55 Z2863 55),Z3998⟩,⟨Z1023,(R (R Z2062 u103 103) u120 120),Z3317,(R Z4104 u103 103)⟩⟩,⟨⟨Z315,(R u82 Z1332 82),(R u111 Z2313 111),Z3739⟩,⟨Z581,(R (R Z1499 u95 95) u125 125),(R u55 Z2613 55),Z3929⟩,⟨(R u80 Z825 80),Z1781,(R (R Z2961 u123 123) u125 125),Z4040⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3412,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R u111 Z2201 111),Z3496⟩,⟨(R u1 Z420 1),Z1399,Z2367,Z3833⟩,⟨Z654,Z1539,(R u55 Z2712 55),Z3956⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z3017,Z4063⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4162 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1259,Z2242,Z3591⟩,⟨Z497,Z1428,(R u111 (R Z2430 u103 103) 111),Z3874⟩,⟨(R (R Z746 u16 16) u47 47),(R u80 Z1649 80),Z2788,(R Z3977 u120 120)⟩,⟨(R u18 Z972 18),(R u55 Z1968 55),(R (R Z3198 u61 61) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2274,Z3651⟩,⟨Z541,Z1453,(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨(R u80 Z809 80),(R u98 Z1736 98),(R Z2885 u64 64),Z4008⟩,⟨Z1057,Z2076,Z3325,(R Z4108 u103 103)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1363 u31 31) u59 59),Z2329,Z3758⟩,⟨Z615,Z1503,(R (R Z2641 u119 119) u123 123),Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2971,(R Z4046 u120 120)⟩,⟨(R u82 Z1103 82),(R u34 Z2137 34),Z3439,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,(R u111 Z2209 111),Z3524⟩,⟨(R u65 Z441 65),Z1403,Z2371,Z3841⟩,⟨Z663,Z1546,Z2745,Z3960⟩,⟨(R Z940 u23 23),(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64),Z4069⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4166,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1267,Z2257,Z3613⟩,⟨Z513,Z1433,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3895⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R Z2805 u120 120),Z3983⟩,⟨(R u82 Z997 82),Z2011,Z3220,Z4094⟩⟩,⟨⟨Z262,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3716⟩,⟨Z550,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3918⟩,⟨(R u80 Z815 80),(R u98 Z1742 98),(R (R Z2934 u59 59) u61 61),Z4013⟩,⟨(R u87 Z1064 87),Z2096,Z3335,(R Z4112 u103 103)⟩⟩,⟨⟨(R Z348 u103 103),Z1369,Z2333,Z3762⟩,⟨Z628,Z1513,(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2992,Z4050⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3458,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1156 87),Z2170,Z3465⟩,⟨(R Z379 u16 16),(R (R Z1389 u95 95) u123 123),Z2355,Z3793⟩,⟨Z643,Z1530,Z2682,Z3948⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z3001,Z4056⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z1211 87),Z2227,Z3561⟩,⟨(R u65 Z450 65),Z1413,Z2380,Z3858⟩,⟨(R Z694 u16 16),Z1617,(R (R Z2752 u119 119) u125 125),Z3968⟩,⟨Z953,(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4077⟩⟩,⟨⟨(R u1 Z207 1),Z1277,Z2265,Z3619⟩,⟨Z524,Z1440,Z2488,Z3902⟩,⟨(R u111 Z763 111),(R u98 (R u65 Z1695 65) 98),(R u63 (R u55 Z2820 55) 63),(R Z3994 u103 103)⟩,⟨(R u82 Z1009 82),Z2028,(R (R Z3225 u125 125) u128 128),Z4100⟩⟩,⟨⟨Z302,(R u82 Z1325 82),Z2307,Z3733⟩,⟨Z560,(R (R Z1496 u95 95) u125 125),(R u55 Z2600 55),Z3925⟩,⟨(R u80 Z820 80),Z1764,Z2958,Z4037⟩,⟨(R u18 Z1077 18),Z2112,Z3385,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨(R u1 Z411 1),Z1394,Z2363,Z3823⟩,⟨Z651,Z1535,(R Z2699 u120 120),Z3952⟩,⟨(R u82 Z906 82),Z1898,Z3013,Z4060⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4159,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1234 u120 120),Z2232,Z3578⟩,⟨(R Z483 u2 2),Z1425,(R u127 (R u111 Z2420 111) 127),Z3866⟩,⟨Z722,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2768,Z3974⟩,⟨Z963,(R u55 Z1961 55),(R (R Z3122 u123 123) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z231 65),Z1285,Z2269,Z3637⟩,⟨Z531,Z1446,Z2537,Z3907⟩,⟨(R u80 Z805 80),(R u98 Z1731 98),(R u55 Z2865 55),Z3999⟩,⟨(R Z1046 u23 23),Z2064,Z3318,(R Z4105 u103 103)⟩⟩,⟨⟨Z318,(R u82 Z1334 82),(R u111 Z2315 111),Z3741⟩,⟨(R Z588 u16 16),Z1500,Z2623,Z3930⟩,⟨(R u80 Z826 80),Z1792,(R (R Z2964 u123 123) u125 125),Z4041⟩,⟨(R u18 Z1088 18),(R u34 Z2128 34),Z3417,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u111 Z2203 111),Z3500⟩,⟨(R u1 Z421 1),Z1400,Z2368,Z3835⟩,⟨Z656,Z1541,(R u55 Z2716 55),(R Z3957 u120 120)⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z3071,Z4064⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4163 u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1262,Z2252,Z3593⟩,⟨Z498,Z1429,Z2435,Z3875⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2789,Z3978⟩,⟨(R u18 Z981 18),(R u55 Z1970 55),(R (R Z3199 u61 61) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),Z2275,Z3661⟩,⟨Z544,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),(R Z3914 u120 120)⟩,⟨(R u80 Z811 80),(R u98 Z1737 98),Z2912,(R Z4009 u120 120)⟩,⟨Z1058,Z2083,Z3327,(R Z4109 u103 103)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z1364 u31 31) u59 59),Z2330,Z3759⟩,⟨Z618,Z1504,(R (R Z2642 u119 119) u123 123),(R Z3936 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z2989,Z4047⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3445,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1200,(R u111 Z2214 111),Z3525⟩,⟨(R u65 Z443 65),Z1404,Z2374,Z3847⟩,⟨Z664,Z1547,(R (R Z2747 u119 119) u125 125),Z3962⟩,⟨(R u87 Z948 87),(R u34 Z1918 34),(R Z3095 u59 59),Z4070⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4167,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1268,Z2258,Z3614⟩,⟨Z515,Z1436,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3896⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2808 55) 63),Z3985⟩,⟨(R u82 Z998 82),Z2016,Z3221,(R Z4095 u120 120)⟩⟩,⟨⟨Z275,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3718⟩,⟨Z554,Z1478,(R u98 (R u82 Z2583 82) 98),Z3919⟩,⟨(R u80 Z816 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2935 u59 59) u61 61),Z4014⟩,⟨(R u87 Z1065 87),Z2102,Z3337,(R Z4113 u103 103)⟩⟩,⟨⟨Z353,Z1370,Z2339,Z3763⟩,⟨Z630,Z1516,Z2647,Z3942⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z2994,Z4052⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3460,(R Z4129 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4135,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1158 87),(R (R Z2191 u47 47) u59 59),Z3467⟩,⟨(R u80 Z384 80),(R (R Z1390 u95 95) u123 123),Z2358,Z3800⟩,⟨Z645,Z1532,Z2683,(R Z3949 u103 103)⟩,⟨(R u82 Z901 82),Z1867,Z3003,Z4057⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4154 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1213 87),Z2228,Z3572⟩,⟨(R u65 Z452 65),Z1421,(R u127 (R u111 Z2411 111) 127),Z3860⟩,⟨(R Z695 u16 16),(R (R Z1628 u31 31) u64 64),Z2753,(R Z3969 u103 103)⟩,⟨(R u87 Z960 87),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),Z4078⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2266,Z3620⟩,⟨Z525,Z1441,Z2499,Z3903⟩,⟨(R u111 Z765 111),(R u34 Z1719 34),(R u63 (R u55 Z2823 55) 63),Z3996⟩,⟨(R u82 Z1011 82),Z2031,(R (R Z3226 u125 125) u128 128),Z4102⟩⟩,⟨⟨Z305,(R u82 Z1328 82),Z2309,Z3735⟩,⟨Z564,(R (R Z1497 u95 95) u125 125),Z2604,Z3927⟩,⟨(R u80 Z822 80),Z1769,(R (R Z2959 u123 123) u125 125),(R Z4038 u103 103)⟩,⟨(R u18 Z1081 18),Z2114,Z3395,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4139,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R u111 Z2197 111),Z3493⟩,⟨(R u1 Z415 1),Z1395,Z2364,Z3829⟩,⟨Z652,Z1536,Z2700,Z3954⟩,⟨(R u82 Z907 82),(R Z1900 u103 103),Z3015,(R Z4061 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2233,Z3579⟩,⟨Z486,Z1426,(R u127 (R u111 Z2424 111) 127),Z3868⟩,⟨Z724,Z1643,Z2776,Z3975⟩,⟨Z967,(R u55 Z1964 55),(R Z3123 u128 128),Z4082⟩⟩,⟨⟨(R u65 Z232 65),Z1286,Z2271,Z3639⟩,⟨Z532,Z1447,Z2538,Z3908⟩,⟨(R u80 Z806 80),(R u98 Z1732 98),(R u55 Z2866 55),Z4000⟩,⟨(R u87 Z1051 87),Z2067,Z3319,(R Z4106 u103 103)⟩⟩,⟨⟨(R Z323 u23 23),Z1337,(R u111 Z2317 111),Z3745⟩,⟨(R Z590 u16 16),Z1501,Z2624,Z3931⟩,⟨(R u80 Z828 80),(R Z1794 u103 103),Z2965,Z4042⟩,⟨(R u18 Z1089 18),(R u34 Z2132 34),Z3418,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4145 u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1196,Z2205,Z3506⟩,⟨(R u1 Z423 1),Z1401,Z2369,Z3837⟩,⟨Z657,Z1542,Z2719,Z3958⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z3086,(R Z4067 u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4164 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1264,Z2253,Z3595⟩,⟨(R Z510 u66 66),Z1430,(R (R Z2456 u47 47) u64 64),Z3878⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2799,Z3979⟩,⟨(R u18 Z982 18),(R u55 Z1974 55),(R (R Z3200 u61 61) u64 64),Z4090⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2276,Z3670⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3916⟩,⟨(R u80 Z813 80),(R u98 Z1739 98),Z2922,(R Z4010 u120 120)⟩,⟨Z1059,Z2089,Z3328,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z1366 u31 31) u59 59),Z2331,Z3760⟩,⟨Z621,Z1508,(R Z2643 u119 119),Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z2990,Z4048⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3452,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4149,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1202,(R Z2220 u123 123),Z3545⟩,⟨(R u65 Z446 65),Z1406,Z2375,Z3848⟩,⟨Z666,Z1551,(R (R Z2748 u119 119) u125 125),Z3964⟩,⟨(R u87 Z949 87),(R u34 Z1924 34),(R (R Z3096 u59 59) u64 64),Z4073⟩⟩,⟨⟨(R u1 Z201 1),Z1271,Z2259,Z3615⟩,⟨Z518,Z1437,(R u111 Z2462 111),Z3897⟩,⟨(R u111 (R u80 Z754 80) 111),(R u98 (R u65 Z1689 65) 98),(R u63 (R u55 Z2811 55) 63),Z3986⟩,⟨(R u82 Z1000 82),Z2019,Z3222,(R Z4096 u120 120)⟩⟩,⟨⟨Z288,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3719⟩,⟨Z555,Z1479,(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨(R u80 Z817 80),Z1746,(R (R Z2938 u59 59) u61 61),Z4016⟩,⟨Z1069,Z2106,Z3339,Z4114⟩⟩,⟨⟨Z363,Z1375,Z2341,Z3764⟩,⟨Z632,Z1527,Z2670,Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,Z2995,(R Z4053 u103 103)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3462,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
