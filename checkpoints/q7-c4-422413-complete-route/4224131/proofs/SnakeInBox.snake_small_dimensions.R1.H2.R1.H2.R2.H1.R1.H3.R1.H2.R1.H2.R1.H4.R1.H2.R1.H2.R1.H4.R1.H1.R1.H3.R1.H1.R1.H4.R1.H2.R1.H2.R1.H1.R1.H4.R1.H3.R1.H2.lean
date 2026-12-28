import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2568089 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454307012636) (lf 90119) (lf 90119)) (lf 2751782921) (lf 7047028807) (lf 1990771)) (node (node (lf 112711552966797) (lf 16241279043) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 12470512451469814947906) (lf 8389369917)) (node (lf 118209782161559) (lf 12282290327) (lf 136903762026649) (lf 3506487)) (node (lf 19193397274) (lf 106115557187765) (lf 66527500755017) (lf 3285391))) (node (node (node (lf 9597689991) (lf 15436374118) (lf 9597689991) (lf 9597689991)) (lf 3959791659) (lf 15638012041) (lf 68727597867123)) (node (node (lf 114910844559497) (lf 16108003440) (lf 114910844559497) (lf 114910844559497)) (lf 63225610018867) (lf 5973385237) (lf 3293443)) (node (lf 6789122479188201341064) (lf 94300641405253634983526424) (lf 8389369933) (lf 3227973)) (node (lf 2214830097) (lf 7084401006900703232156) (lf 9150666052579048063176) (lf 3506553))) (node (node (node (lf 110511187370119) (lf 15369420854) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 5436448781) (lf 139104664330421)) (node (node (lf 82814444134824463330082835) (lf 133057014022256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094074931) (lf 48934106488855) (lf 3244315)) (node (lf 10537361547) (lf 9150449853405433594024) (lf 193519952724000) (lf 3277139)) (node (lf 1400995) (lf 12953460897) (lf 129758144512170) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (lf 15906349229) (lf 22415016006) (lf 136905574121656)) (node (lf 117108525703317) (lf 16443154581) (lf 5973401673) (lf 3244331)) (node (lf 121506572230805) (lf 12550824091) (lf 1892455) (lf 3162467)) (node (lf 6912548903) (lf 1630279) (lf 8855504637150434525356) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 5436416009) (lf 7718199347)) (node (node (lf 9664848006) (lf 15369683030) (lf 9664848006) (lf 9664848006)) (lf 106114751766673) (lf 118211795902611) (lf 139104664395965)) (node (lf 963870385950048390) (lf 31339772813337) (lf 1117012018828214424) (lf 3244349)) (node (lf 2214830105) (lf 103916399665309) (lf 108807751456828358694338600) (lf 3482023))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 7181131819) (lf 5167996939) (lf 66528305913909)) (node (node (lf 7674638256168252850316) (lf 16644874360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816485367955) (lf 14564368595) (lf 3482023)) (node (lf 7969822190145161576584) (lf 136902151184567) (lf 16980353237) (lf 3162439)) (node (lf 4362346513) (lf 1532087) (lf 9150666052578913616040) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 133053121708086) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 14832738507) (lf 9298262528114529304756)) (node (node (lf 14161191059) (lf 138554706460786) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 1540279456911376406) (lf 3440927)) (node (lf 837755303000948874) (lf 4094124059) (lf 133606435250403) (lf 3473751)) (node (lf 1384611) (lf 581699) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 13624500363) (lf 12885729344) (lf 13624500363) (lf 13624500363)) (lf 20267270186) (lf 7583965261) (lf 1024115)) (node (lf 3691192343) (lf 31339772698647) (lf 66526426882073) (lf 3440943)) (node (lf 103914386137229) (lf 35738222026805) (lf 1612345848116068390) (lf 3359079)) (node (lf 6912532487) (lf 6912794631) (lf 62129454063665) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 14564270279) (lf 134706483585203)) (node (node (lf 10035389090458612408328) (lf 133055269191766) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 132504104607913) (lf 14430134419) (lf 139104597278908)) (node (lf 84122774184073) (lf 66524816023607) (lf 14161633435) (lf 3408193)) (node (lf 4362346521) (lf 139100906021021) (lf 132506789404841) (lf 3277173))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 13758980235) (lf 136905641320661)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 133602945163411) (lf 14832836821) (lf 3326217)) (node (lf 1946378251) (lf 106115288703129) (lf 16980353181) (lf 3244363)) (node (lf 106113677861009) (lf 1441187618913452080) (lf 7181459531) (lf 3342715))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 15906513101) (lf 66527500640313)) (node (lf 12013756563) (lf 12685058227) (lf 118761685926086) (lf 3178789)) (node (lf 51131384569877) (lf 11584825526706189451290) (lf 827491) (lf 3244381)) (node (lf 1482921) (lf 696393) (lf 132507057873069) (lf 131951059927056))) (node (node (node (lf 86321394720907) (lf 131954281152576) (lf 86321394720907) (lf 86321394720907)) (lf 4362477613) (lf 7583965261) (lf 942139)) (node (lf 5838659603) (lf 1396146124410372118) (lf 5973286937) (lf 3162419)) (node (lf 8117288054694580748428) (lf 33539064438813) (lf 127008828350631) (lf 3539303)) (node (lf 127005875298439) (lf 127007083520135) (lf 1657386792259289136) (lf 136349643374616)))) (node (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 15638077641) (lf 134156727763122)) (node (node (lf 97316511015049) (lf 15436914790) (lf 97316511015049) (lf 97316511015049)) (lf 1080969475564863656) (lf 1744981) (lf 3162371)) (node (lf 101715094446217) (lf 35737953542169) (lf 14094516378) (lf 3522881)) (node (lf 532513) (lf 139101174472877) (lf 136905372803273) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 105565330604086) (lf 84122371432583) (lf 84122371432583)) (lf 1053944578930204834) (lf 5436448843) (lf 134706483601589)) (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 16443416725) (lf 3391763)) (node (lf 10404224881745549475850) (lf 136902151184553) (lf 5973352481) (lf 3457359)) (node (lf 352291) (lf 12953559225) (lf 130307900334251) (lf 3383707))) (node (node (node (lf 10403029131) (lf 126456320278586) (lf 10403029131) (lf 10403029131)) (lf 12685025453) (lf 15906480269) (lf 1693419987324829752)) (node (lf 10182981059645284720658) (lf 12416622741) (lf 118761685827734) (lf 3309861)) (node (lf 88521223397525) (lf 103916399648939) (lf 1876195) (lf 3473761)) (node (lf 1876149) (lf 1876169) (lf 139104396091597) (lf 85772107743256))) (node (node (node (lf 112711552835723) (lf 14362001475) (lf 112711552835723) (lf 112711552835723)) (lf 7583703081) (lf 132505178546321) (lf 8389566557)) (node (lf 100615582834835) (lf 12416639127) (lf 119311441764505) (lf 3359031)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 127558852591782) (lf 3342697)) (node (lf 1035927981061849222) (lf 126458200121478) (lf 132506990739632) (lf 102265050841116))))) (node (node (node (node (node (lf 155659) (lf 128653330300956) (lf 155659) (lf 155659)) (lf 3825606697) (lf 4899528713) (lf 7852679219)) (node (node (lf 918828891648401546) (lf 16643981379) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446957) (lf 12470512450370236071954) (lf 14020088509751603462204)) (node (lf 118209782145171) (lf 828762948696850582) (lf 136903761928345) (lf 3522871)) (node (lf 19193397270) (lf 106115557187757) (lf 66527500754985) (lf 3375473))) (node (node (node (lf 10134560903) (lf 15704342563) (lf 10134560903) (lf 10134560903)) (lf 3020251147) (lf 8560262142083443769480) (lf 66528306159701)) (node (node (lf 6493974569610265067656) (lf 16241279077) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284424723) (lf 7852499029) (lf 3326211)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 6241755165) (lf 3260741)) (node (lf 4362346525) (lf 9298010295745849426076) (lf 9150666052579048063144) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 7315628109) (lf 9298276040563618513108)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 7852171315) (lf 47834326425623) (lf 3391773)) (node (lf 12550643867) (lf 1531963) (lf 1585317652275527712) (lf 3293523)) (node (lf 1466531) (lf 106115557171377) (lf 129758144315562) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (lf 15906218125) (lf 22414966854) (lf 136905573990584)) (node (lf 954862087250813074) (lf 9002857885867424759956) (lf 8120901719) (lf 3375405)) (node (lf 103914386186381) (lf 12550758555) (lf 57731273252903) (lf 3260771)) (node (lf 56628540153895) (lf 5839069255) (lf 9298226494919463764140) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 7047159881) (lf 63228563054643)) (node (node (lf 9597698182) (lf 126458199326806) (lf 9597698182) (lf 9597698182)) (lf 132504104607917) (lf 16309199059) (lf 139104127525053)) (node (lf 1253401) (lf 66524279136309) (lf 14832787659) (lf 3277117)) (node (lf 2214830097) (lf 139100906021045) (lf 108807751488355205353373736) (lf 3506545))) (node (node (node (lf 11208351879) (lf 16241279011) (lf 11208351879) (lf 11208351879)) (lf 7181000715) (lf 7181262859) (lf 112434528969722038816768052)) (node (node (lf 7674638256168252850312) (lf 16912449637) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213615283) (lf 14832804051) (lf 3514795)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 14832803997) (lf 3211591)) (node (lf 88521223381137) (lf 12886425782) (lf 1925227) (lf 3244411))) (node (node (node (lf 900812294115631238) (lf 136351656640566) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009357) (lf 15906480331) (lf 9298276040562678857908)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 1540278906820018198) (lf 3473695)) (node (lf 1286173) (lf 3959840811) (lf 1053968771944571042) (lf 3490135)) (node (lf 1417379) (lf 614467) (lf 110016824868412175078228012) (lf 15369109520))) (node (node (node (lf 7453250302387237781643) (lf 15369502784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 20267270182) (lf 663625) (lf 1024107)) (node (lf 5838675991) (lf 1396146674501828646) (lf 8120901717) (lf 3457327)) (node (lf 121508719730837) (lf 35738222026797) (lf 1612345298024710182) (lf 3424615)) (node (lf 88859811120682653817520134) (lf 98531217821732469624815622) (lf 1657386792527921232) (lf 128653061865496)))) (node (node (node (node (lf 89070240874630) (lf 12483584058) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 15638012103) (lf 133605898215603)) (node (node (lf 79724190736521) (lf 136353804124246) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 133605092909203) (lf 139104060407996)) (node (lf 101715094462613) (lf 31339772715033) (lf 14765670602) (lf 3440961)) (node (lf 270361) (lf 106115557138589) (lf 136904835915977) (lf 3309941))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 15772246155) (lf 136905641320629)) (node (node (lf 3422724115) (lf 133056342933606) (lf 3422724115) (lf 3422724115)) (lf 133603213598867) (lf 16443449557) (lf 3457297)) (node (lf 3959660571) (lf 136902151184565) (lf 139103053717661) (lf 3342667)) (node (lf 105563922071704) (lf 1441187618913452064) (lf 7181262891) (lf 3375485))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 14027432077) (lf 1693419988130267224)) (node (lf 14161240211) (lf 12148170901) (lf 972895731106496662) (lf 3195173)) (node (lf 85835946946058649289785356) (lf 12685107379) (lf 860261) (lf 3318163)) (node (lf 1876137) (lf 11953940565911115726914) (lf 139104127639757) (lf 133050571571216))) (node (node (node (lf 95117487743115) (lf 133053792796736) (lf 95117487743115) (lf 95117487743115)) (lf 3288702993) (lf 7583965257) (lf 876603)) (node (lf 3691175943) (lf 12416639155) (lf 8120901657) (lf 3277107)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 127558852821190) (lf 3178857)) (node (lf 819747502366670982) (lf 127008023044231) (lf 132507057856689) (lf 138548666662936)))) (node (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 14027399305) (lf 1099011914909499570)) (node (node (lf 114909770817679) (lf 15704342629) (lf 114909770817679) (lf 114909770817679)) (lf 1080961228892078224) (lf 6241820755) (lf 3187075)) (node (lf 119307280490633) (lf 66524816023605) (lf 1810525) (lf 3547567)) (node (lf 35736342732825) (lf 139101174472861) (lf 136905372803241) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 1053936882281627786) (lf 6241755211) (lf 139104933028053)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 8929061901273685835922) (lf 9003002018649834406036) (lf 3326229)) (node (lf 102814874558611) (lf 136902151184537) (lf 193520221225040) (lf 3490127)) (node (lf 417827) (lf 12953559217) (lf 130307900137643) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 128655343566906) (lf 11476770955) (lf 11476770955)) (lf 11879686285) (lf 8707854109071898132620) (lf 136905641238745)) (node (lf 86321931657363) (lf 16443187381) (lf 118211594469526) (lf 3326245)) (node (lf 103914654638235) (lf 103916399648923) (lf 1908965) (lf 3490145)) (node (lf 1026919682631073954) (lf 1745101) (lf 139104396091565) (lf 10939990040))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 4362477585) (lf 131955422757064) (lf 8389566525)) (node (lf 118207768879251) (lf 12282388647) (lf 136903762043081) (lf 3408183)) (node (lf 2214813719) (lf 68723839311917) (lf 127008761233574) (lf 3359083)) (node (lf 1384489) (lf 1646665) (lf 132506990543024) (lf 105563585773596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 5973352521) (lf 64329148424243)) (node (node (lf 918828892453707914) (lf 16912449603) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416572945) (lf 14430150867) (lf 139104664527069)) (node (lf 118209782145159) (lf 1515577) (lf 1117012018962530504) (lf 3211577)) (node (lf 19193348118) (lf 106115557187741) (lf 66528037642313) (lf 3441009))) (node (node (node (lf 11208302727) (lf 15704809578) (lf 11208302727) (lf 11208302727)) (lf 7181017131) (lf 1663051) (lf 66528306159669)) (node (node (lf 7674566190327676371080) (lf 16242221170) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031319405306755432466) (lf 6241820693) (lf 3350935)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 8389369885) (lf 3293509)) (node (lf 2214797329) (lf 1581243) (lf 8855486620552901755048) (lf 3162491))) (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 6241755149) (lf 9298276040563618513076)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 1540279456911474758) (lf 3359007)) (node (lf 12550627475) (lf 4094124083) (lf 1859683) (lf 3359063)) (node (lf 1859747) (lf 106115557171361) (lf 1062978719843958954) (lf 105562780467216))) (node (node (node (lf 11476885643) (lf 12885450816) (lf 11476885643) (lf 11476885643)) (lf 8707709976289488486540) (lf 1712209) (lf 136904768684216)) (node (lf 954862087519248530) (lf 1499191) (lf 5973401625) (lf 3359023)) (node (lf 121506572230797) (lf 846779546229620890) (lf 1612345848116297798) (lf 3309923)) (node (lf 3691307015) (lf 6912811079) (lf 9298240007367613317292) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 5973286921) (lf 134706483716307)) (node (node (lf 1187857) (lf 128657222615126) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 14295916691) (lf 139104597410012)) (node (lf 84628054252200188107210772) (lf 35737953558569) (lf 14832787611) (lf 3350935)) (node (lf 4362346525) (lf 103916399599773) (lf 136905372803303) (lf 3539313))) (node (node (node (lf 13355835527) (lf 16241680498) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 12175328511995280900106) (lf 112434676543674628493180980)) (node (node (lf 7674638256168252833928) (lf 16913309820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619585683) (lf 16443416787) (lf 3547567)) (node (lf 1269787) (lf 136901614297257) (lf 16980353229) (lf 3342663)) (node (lf 106113677893785) (lf 1581121) (lf 7315742795) (lf 3277179))) (node (node (node (lf 1138699) (lf 138550679928886) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 13758980237) (lf 2039929)) (node (lf 12013723795) (lf 7852171285) (lf 119311441748167) (lf 3490079)) (node (lf 51129237069837) (lf 3959840795) (lf 1089997568963535010) (lf 3539287)) (node (lf 1482915) (lf 680003) (lf 139104396091627) (lf 126453501706256))) (node (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 20267221030) (lf 925777) (lf 1024059)) (node (lf 47832447000599) (lf 1396146674501828630) (lf 5973385241) (lf 3506479)) (node (lf 121508719730829) (lf 35738222026781) (lf 128108608643271) (lf 3457383)) (node (lf 127005875314855) (lf 127008023060679) (lf 1657386792527921200) (lf 131951596797976)))) (node (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 13490512009) (lf 134156727894226)) (node (node (lf 97316511015053) (lf 138552827412566) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607889) (lf 16309182611) (lf 1139544861982818492)) (node (lf 119307280507029) (lf 66524279136297) (lf 14765670554) (lf 3473729)) (node (lf 4362346513) (lf 139101174472885) (lf 136904835915945) (lf 3342709))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167022219) (lf 128656552321162) (lf 139104664576213)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 16443482325) (lf 3490065)) (node (lf 3959644179) (lf 136901614280857) (lf 139103053652125) (lf 3359055)) (node (lf 105563922071696) (lf 1441187618913386528) (lf 13355929156955920744490) (lf 3391869))) (node (node (node (lf 5033517067) (lf 12483076154) (lf 5033517067) (lf 5033517067)) (lf 11611234445) (lf 15906611405) (lf 1693419988130267192)) (node (lf 14161436819) (lf 16443154611) (lf 118761685926038) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 12685107371) (lf 893029) (lf 3375457)) (node (lf 1482925) (lf 1679561) (lf 139104127639725) (lf 136349106503696))) (node (node (node (lf 95118293049483) (lf 136352327729216) (lf 95118293049483) (lf 95118293049483)) (lf 7583703085) (lf 7583965201) (lf 1702428836518248506)) (node (lf 5838659591) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3309875)) (node (lf 8117414157133615939724) (lf 35738221977629) (lf 127558852821158) (lf 3211625)) (node (lf 1035927981128999074) (lf 117661167575174) (lf 132507057660081) (lf 10940022812)))) (node (node (node (node (lf 2617434119) (lf 1876131) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 15638143177) (lf 133605831098546)) (node (node (lf 97316510998665) (lf 15705350250) (lf 97316510998665) (lf 97316510998665)) (lf 1466419) (lf 6241853525) (lf 3227907)) (node (lf 119309428007061) (lf 66524816023593) (lf 8389369941) (lf 3178821)) (node (lf 2214830105) (lf 139100905971869) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 6241787981) (lf 139104933028021)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 1761367) (lf 3424537)) (node (lf 10537361555) (lf 136901614182553) (lf 193520221224992) (lf 3539279)) (node (lf 811043) (lf 12953559201) (lf 129207851638955) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 183623811153990) (lf 136905641238713)) (node (lf 117108257235091) (lf 12685058197) (lf 1777753) (lf 3162407)) (node (lf 86322065875085) (lf 103916399583387) (lf 1941733) (lf 3514795)) (node (lf 1368103) (lf 1876181) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 15704342595) (lf 112710479126669) (lf 112710479126669)) (lf 7583834161) (lf 114912656949392) (lf 8389501021)) (node (lf 100615582834823) (lf 12282388631) (lf 119311441666201) (lf 3424567)) (node (lf 157232310468630) (lf 68723839311901) (lf 1908841) (lf 3244397)) (node (lf 3288670247) (lf 5436416071) (lf 132506722107568) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 133051376877596) (lf 1138823) (lf 1138823)) (lf 3825541129) (lf 7047094345) (lf 7718330419)) (node (node (lf 9664848010) (lf 14362124374) (lf 9664848010) (lf 9664848010)) (lf 62126769446953) (lf 133605092925651) (lf 139104664527037)) (node (lf 819738705199775878) (lf 35737953558581) (lf 977398781112287384) (lf 3391803)) (node (lf 1318945) (lf 139101174472891) (lf 108807456308923179341512744) (lf 3457393))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 3959775243) (lf 7181279307) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 16643981413) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945179827) (lf 7852433429) (lf 3449251)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 12839492372788570325020) (lf 3342661)) (node (lf 4362346521) (lf 1581239) (lf 9150634525732254580904) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 3288702989) (lf 14027432139) (lf 9150688575524852891828)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 3825639445) (lf 1540279456911474710) (lf 3408159)) (node (lf 12550627467) (lf 4094124075) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 10773348927599370633250) (lf 869298094524989600) (lf 129207784521898) (lf 9664225296))) (node (node (node (lf 13624369291) (lf 117660629778496) (lf 13624369291) (lf 13624369291)) (lf 166029477363750) (lf 663629) (lf 1121530463204868280)) (node (lf 1237015) (lf 31339772796951) (lf 66526426882121) (lf 3408175)) (node (lf 103914654638221) (lf 1548349) (lf 1612345848116297766) (lf 3342691)) (node (lf 6912663591) (lf 6912925767) (lf 1974385) (lf 15369175064)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 14027399367) (lf 134706483716275)) (node (node (lf 10035389090458612408332) (lf 131955757547606) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 106114751733905) (lf 16309215443) (lf 139104597409980)) (node (lf 84628054252200188107210760) (lf 35737953558553) (lf 14832722075) (lf 3375425)) (node (lf 270365) (lf 139100906021037) (lf 132506789404873) (lf 3178869))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 15772262603) (lf 139104933028083)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 14295916693) (lf 3293449)) (node (lf 1946378259) (lf 136901614297241) (lf 14832738461) (lf 3162443)) (node (lf 106113677893777) (lf 35738222010417) (lf 7315742763) (lf 3309947))) (node (node (node (lf 1812045835) (lf 105565599039546) (lf 1812045835) (lf 1812045835)) (lf 90673421238059478307651596) (lf 14832771277) (lf 66528305946681)) (node (lf 14161207443) (lf 12416622771) (lf 118211661586583) (lf 3522847)) (node (lf 51131384569883) (lf 3959775259) (lf 1089999767986790562) (lf 3277145)) (node (lf 1417385) (lf 811075) (lf 132507057873101) (lf 128652524994576))) (node (node (node (lf 24740957888523) (lf 128655746220096) (lf 24740957888523) (lf 24740957888523)) (lf 1450033) (lf 663569) (lf 942187)) (node (lf 3691175955) (lf 1396146674501730326) (lf 8120901705) (lf 3522863)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 128108608643239) (lf 3506535)) (node (lf 127004935774343) (lf 118210990497927) (lf 1657386792527724592) (lf 133051108442136)))) (node (node (node (node (lf 1543577607) (lf 12886237248) (lf 1543577607) (lf 1543577607)) (lf 15637815465) (lf 14564335817) (lf 134156727894194)) (node (node (lf 114908697059469) (lf 15435874405) (lf 114908697059469) (lf 114908697059469)) (lf 864788446778294416) (lf 1089988771796639890) (lf 1139544861982818492)) (node (lf 101715094462601) (lf 66524279136281) (lf 14765605018) (lf 3506497)) (node (lf 270353) (lf 106115557073053) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 9740205152083657170950) (lf 102266795671606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 837764100167843978) (lf 1679437) (lf 139104664576181)) (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 14832803989) (lf 3522833)) (node (lf 3959644171) (lf 106115288604825) (lf 1135028616360984732) (lf 3440975)) (node (lf 319523) (lf 1441187618644951072) (lf 130307900334283) (lf 3416479))) (node (node (node (lf 9597722763) (lf 15369453626) (lf 9597722763) (lf 9597722763)) (lf 15906218155) (lf 14832738445) (lf 1693419988130136120)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 972895731106496662) (lf 3260709)) (node (lf 85837127663781805736280076) (lf 12685107355) (lf 958565) (lf 3440993)) (node (lf 1876141) (lf 1745097) (lf 130307900154029) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 138551351017536) (lf 112710479093899) (lf 112710479093899)) (lf 4362477609) (lf 132505178579089) (lf 2072701)) (node (lf 5838921751) (lf 12416639143) (lf 136903762043093) (lf 3326259)) (node (lf 8117414155484147122316) (lf 68723839311925) (lf 1044962122311188646) (lf 3309929)) (node (lf 1035920284480454790) (lf 126457260597382) (lf 132506990739664) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 14564270217) (lf 2007157)) (node (node (lf 97317584773257) (lf 16107044965) (lf 97317584773257) (lf 97317584773257)) (lf 32439284441139) (lf 7852466261) (lf 3285391)) (node (lf 119309428007049) (lf 66524816023577) (lf 6241820701) (lf 3195205)) (node (lf 35736342732817) (lf 139100905906333) (lf 136904835670185) (lf 3473785))) (node (node (node (lf 92919001325703) (lf 12214640694) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 7315529805) (lf 136905641074869)) (node (node (lf 5570453523) (lf 138554169589866) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 48934106587159) (lf 3522841)) (node (lf 102814874558603) (lf 7084382990303170461848) (lf 193520221159456) (lf 3162451)) (node (lf 1368227) (lf 12953526449) (lf 129758144512202) (lf 10939924496))) (node (node (node (lf 10403045515) (lf 133053390143546) (lf 10403045515) (lf 10403045515)) (lf 12684992653) (lf 22415016010) (lf 136905574121688)) (node (lf 99516339658901) (lf 16443220149) (lf 5973401685) (lf 3162411)) (node (lf 103914386186389) (lf 12550824107) (lf 2007269) (lf 3539297)) (node (lf 3691323431) (lf 125358554317000) (lf 139104127393965) (lf 102264782405656))) (node (node (node (lf 112711552868493) (lf 16107044931) (lf 112711552868493) (lf 112711552868493)) (lf 7583703057) (lf 1728595) (lf 8389500989)) (node (lf 118207768879239) (lf 100617327796375) (lf 136903762043033) (lf 3473719)) (node (lf 157232310468630) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3309933)) (node (lf 3825541159) (lf 5973286983) (lf 1085497268139327664) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f12466c5550b95 0x1172467c27f04fa 0xf3c2b248d188da 0x6f42b348d38792) (w 0x105c1ef48d5836e 0x23663dc876891af 0x1ee436248db8e1e 0x5fc46ec70f0d8b)) (q (w 0x23863ce86e891bf 0x1ee438748e38ed6 0x230c27987ec91cb 0x1954354879e91cf) (w 0x1ab438c479f8eda 0x1b22474c3b70e33 0x1c5a475c76b0f3a 0x23b636683b70d56))) (q (q (w 0x1c4c477c79d0f35 0xedc479c65511e3 0x1e6c3ce878491eb 0x23e62a4857291ef) (w 0x1b9247dc4fd07bd 0x1e743ab48fd8f72 0x23fe2a0879b8f36 0x6642a049018cae)) (q (w 0x24162bf86529207 0x60c483c6c50ea9 0x242e3dc87549213 0x1db2486c8d90f31) (w 0x2394372490f8d52 0x239610885a88dcb 0x1e0a488c44711ad 0x1ab436749138f72)))) (q (q (q (w 0x24563cb877c8d9f 0x1c8248bc5cb0daa 0x172e1e985cb122a 0x1e2c35ac75d0d69) (w 0x24660f38266922b 0x1e0a48dc60d0b7d 0x9f41db491d91fa 0x1bac3c486ca923f)) (q (w 0x248e1b688049243 0x17c2492c0ff09b1 0x1e0c1db85410ca2 0x4a493c70f0eaa) (w 0x1bc2494c1c30566 0xc4417546f18f4e 0x103c20b84d89257 0x24be20783f6925b))) (q (q (w 0x9b4498c9210301 0x24d61a383491267 0x64c49bc0e90305 0x24ee16782b49273) (w 0x24f612982570d1d 0x5d249fc5cd0bed 0x13fc33249418736 0x251631786189287)) (q (w 0x60a4a3c5cd0b7d 0x252e1da894991ba 0x253643b838510c5 0x25341cd8391109d) (w 0x253e2cc865e929b 0x1d6a4a8c81b0025 0x255638b89538eba 0x1e2439c49578a7e))))) (q (q (q (q (w 0x1cee3ae873a8e73 0x1a9c37e49598dda 0x2576483853e92b7 0x257e09e81410025) (w 0x257a383c7b70e0d 0xed24afc1431026 0x20d4009496192ae 0x205e40b801292c7)) (q (w 0x1c9a409c8130025 0x259636d83d30d4a 0x134247dc4f911f5 0x25541da4967891e) (w 0x1bae35486ea92d3 0x1a3a4b5c71504d6 0x7642ae855f0742 0x2074009496d83ae))) (q (q (w 0x25be3dc86f8903b 0x1c3a4b8c8f10cad 0x25d6177897392de 0xbbc380c6ab0e01) (w 0x157c34649778d9a 0x1e743a349798aba 0x13244bdc6c90e8f 0x1d163dc874492fb)) (q (w 0x256c364497f8f32 0x17c4356878c9303 0x1b3438082f09307 0x261e0658108930b) (w 0x1bba407c80f0025 0x1d1c39b46ad8d5a 0x20f418888929313 0x14b41ef498b90ce)))) (q (q (q (w 0x263e271884a931b 0x1d143aa4991907a 0x1ed63db87b49327 0x198a4cac6ab0d99) (w 0x1ea4369499789fe 0x1bb2382c1c70e0a 0x1aae366826b0d56 0x1b5c152869f0de5)) (q (w 0x222440d81da8d3f 0x206e38e83d28d9b 0x26662ae855f0d1d 0x20d6456883503b5) (w 0x1a960e386a50db5 0xb1e1e982c70e4e 0x198a36dc0cf0a29 0x157c30b499b8c5e))) (q (q (w 0x23f43aa499d8ab2 0x268624884d4933f 0x185a48bc917038d 0x15242e049a38c5e) (w 0x269e4b583b4934b 0x1d544d4c7b90e69 0x5f64c0817c9357 0x26b645b858d1189)) (q (w 0x197a4d7c76b0ad1 0x1ce436549b18c5e 0x1a9e35389ae9367 0x26be447858d1115) (w 0x1d224dac5d90bf5 0x238437e49b7921e 0x12dc0b580e48dfb 0x25f40c148e185ba)))))) (q (q (q (q (q (w 0x26ee3ce87369373 0xdbe1b7836d1015 0x26f642c836d1001 0x26fe403836d10bd) (w 0x60a4e0c57f0ad1 0x1c1419049c391da 0x12dc0b080e48643 0xb4c0724161818a)) (q (w 0x271629781708e0b 0x271e2ac855f0c29 0x272613589210305 0x7da4e5c92f0bf9) (w 0x8442fe41f7837e 0x10642d349cd8416 0x20024e7c5fb0bf2 0x19824e8c8590266))) (q (q (w 0x17f24e9c55b0abe 0x1e1a4eac417083a 0x9842e149d78d52 0x1ee43bd49d984a6) (w 0x1ee613d83b68ef7 0x276e212847f0a31 0x16e02d80610145 0x134a4eec219139d)) (q (w 0x7541a049df890a 0x84c14b49e1839e 0x279647d84d293c7 0x150a4f3c48507bd) (w 0x86421149e98f36 0x27b62ae85e293d7 0x1a624f7c6fd04d9 0x1436889f18f4e)))) (q (q (q (w 0x89411589f3838e 0x8ae2be8654844b 0x12a4fac4f30cad 0xc4443749f7883e) (w 0x1b941da49f9917a 0x1a6400249fb84d2 0x13cc2a146998d36 0x1a6e25585368a87)) (q (w 0x1fc24fec3670765 0x7d24ffc30f0622 0xc5c32b41f5837e 0x27d618b89f49403) (w 0x15aa4f4c4f313d2 0x15642a64a0383ce 0x1aa437f454d838a 0x19403385c6940b))) (q (q (w 0x18403185c6940f 0x282618883b680c3 0x1702505c57f0cb1 0x244c39a4a0d8b9a) (w 0x1e1c35487148e6b 0x187c1b386908d53 0x244e2e6868c8f0f 0x144c4c6c5291319)) (q (w 0x5142488518941f 0x284e25986469423 0xecc50ac97305d9 0x5f60be82ec942f) (w 0x145250cc31701d2 0xb7c3464a1b828a 0x28143b64a1d8d26 0x281625684968edb))))) (q (q (q (q (w 0x178250fc28f0145 0x17243494a218bea 0x163c2fb4a2386ce 0x247648e8268944b) (w 0x1cfa513c4b50d25 0x28a638e873f8f4e 0x1592515c61f0cad 0x1e9c3974a2d8afa)) (q (w 0x28be31d86908e5f 0x28c613e827b0fa1 0x1462519c31710e9 0x1e743b54a35891e) (w 0xdce1b987fa946f 0x28e6017803309b5 0x169a51dc4b107bd 0x169e2fb85fb042e))) (q (q (w 0x10d251ec4b307bd 0x19c21a4a3f8896 0x290e12c83a09483 0xf7a522c6fd04cd) (w 0xb6c3244a478822 0x1e0a524c65f0cca 0x1db41774a4b92de 0x8642d2476d8ad2)) (q (w 0x17ba526c65f0cc6 0x260c377491d923a 0x1f6e3ed80128ddf 0x1c724c1c95b05d9) (w 0x27c61e9800513e2 0x293e34482df0c95 0x294603a839702dd 0xf7a0e4c1c90025)))) (q (q (q (w 0x151430b4a538832 0x25964b281c694ab 0x144a52bc4b30d19 0x15642a54a598952) (w 0x74c02383de8a97 0x25a64b4853c808f 0x1e2a52dc4750a81 0x123c26a4a5d8eba)) (q (w 0x14b4217851694bf 0x298e47d892494c3 0x1454532c4b50c29 0x139429e4a678916) (w 0x167c27d865e94d3 0x197c10c866294d7 0x136c20884d494db 0x25ce4b983b694df))) (q (q (w 0x180c34fc69f038d 0x123c4604a718586 0x25ec2634a738ce2 0x241c29e4a7582fe) (w 0x1464224851494ef 0x29ee075817e94f3 0x15e253ec2af0c39 0x185253fc419081e)) (q (w 0x29042894a818a92 0x26040c14a418a2a 0xdf41d94a8385da 0xb543088646950b) (w 0x25c64b883b2950f 0x17e22f1c4550bc5 0x16342fe4a898522 0x2a364c985409517))))))) (q (q (q (q (q (q (w 0x15f42fe4a8f8992 0xedc32c8a9184de 0x241c2a04a93863e 0x11bc54bc181152b) (w 0x2a6e099817e9533 0x15fc27988ff0cb1 0x3ac272897c91ff 0x174c2df4a7b94f6)) (q (w 0x1d6e52e875a953b 0x171a52ec2af0c2d 0x26ac22e4a9f8866 0x1d2a551c5411543) (w 0x260417647018e02 0x2a9e54a817e954b 0x5fa554c46d0bd5 0x2ab607b8aab92fa))) (q (q (w 0x2abe0f685910ae9 0x7da558c46b0a81 0x1c9c1e94ab38416 0x2ad601c81208e4f) (w 0x1d2a37cc90b0df1 0xfdc268474b8eba 0x1d7c38c8a848ebb 0x1c0e38d8702956f)) (q (w 0x2ae6268803109a9 0x11b446887350bd5 0x1d7655c875c9577 0x144a55ec46d0bdd) (w 0x5fa55fc4550896 0x1e9c38e4ac181ee 0xf7a38ec3d30ec2 0x15fc2b24ac38916)))) (q (q (q (w 0x1d5c3a384c6958b 0x15d41068664958f 0xbcc30b4ac98b2a 0x2b360f685749597) (w 0x2b3e31982a70c2d 0xfd2390c72107a5 0x15cc568c5750066 0x15cc472857a95a7)) (q (w 0x2b562c6865e91cb 0x263456bc62f0d19 0x13244c9853a95b3 0x136c080850895b7) (w 0x1c941e94add89a2 0x2b7e21785128e4b 0x2b8630f85450c29 0x185430e82d50c95))) (q (q (w 0x92612485ca95c7 0x14fa572c79b0ca5 0xf4a573c45f1356 0x2ba62418a299452) (w 0x1462575c5010cc5 0x3dc1764aed828e 0x2bc6294868c95df 0x1daa55bcab70a79)) (q (w 0x242c3b4476b9376 0x242e22785128ed3 0x8da468c3e711a1 0x17da4ddc35904a6) (w 0x25fc2624af38b1a 0x2bde18783b695eb 0x152a382c0c70e09 0x70c15c454b838a))))) (q (q (q (q (w 0x7ce0df81f28573 0x190a0fcc1bf03f1 0x157c32346438abe 0x19262af86488c8f) (w 0xada2a7c1c50a9d 0x70411b42b78386 0x8e60e08238846f 0xaea11dc1c10475)) (q (w 0x157c32242bb8386 0xad60e182b48c8b 0x1782325c55f0c95 0x156c2d145e18aba) (w 0x16862ad85a08b47 0x16a22d2c55b0b49 0x15742f245a98ab6 0x24ee0e1893a8bcb))) (q (q (w 0x2a1a509c55f1425 0x12d45274a878abe 0x26ee0e189ba949f 0x18b22c3c5530b0d) (w 0xf241f5462d8aae 0x10b61e5842c87d7 0x1622116c1b90459 0x154c2c545898aa6)) (q (w 0x18ae2ab862a8b17 0x120a152c1bb0549 0xf342404483879a 0x7ae0db81ea8903) (w 0x28820dec1bd0a8d 0x155c53845478aba 0x8960dc82249443 0x12350c6a10009)))) (q (q (q (w 0x1a7400246a38d46 0x30635c80c0800b 0x71a34ec6d1038d 0x1b540e346b98da6) (w 0x1b4e36b81c68da3 0x93a0e3c6d9038d 0x1c7c1e9424f8dc6 0xf4e39183d28dab)) (q (w 0x19d236bc7ab0ce9 0x1ebc33a46d98f5a 0x1c7e3d886748dc7 0x1b0a33ac7a50ce9) (w 0x1edc06046c38f6e 0x1af63ce86bc8183 0x1ada359c7890d65 0x1c6c35f46b78e36))) (q (q (w 0x1c6e3d387608d7f 0x1b72391c7a70e51 0x1e9c36f46dd8f4e 0x19d63d386748dbf) (w 0x1b5235cc7a90d71 0x1e5c00246d58f52 0x1b463cb86d0800b 0x1d8a390c7970e41)) (q (w 0x1e0436947298f02 0xf4e3c083d28da7 0x1d0a357c7530d5d 0x1d4c35047438ea6) (w 0x1c963a987248d43 0x1aea358c70d0d61 0x1c3437b46bb8e1a 0x1a8e38686a28def)))))) (q (q (q (q (q (w 0x4a0dfc1bf0025 0x71400941cd839a 0x7060e08012838b 0x4a0e1c1c30025) (w 0x208400941cb8396 0x1d4e41680128e1b 0x4a3b0c8290025 0x20c400947638fea)) (q (w 0x1e2641280128f03 0x76a009c7bf0025 0x3c0ed400b8016 0x4600881da801f) (w 0x6f62a883cf0379 0x2a1a0edc5590a9d 0x157c527454f895a 0x151e22885468f2f))) (q (q (w 0x2a623cec1bb1441 0x64c53d47a5832e 0x1ea64db85648f4f 0x24ea3d5caf51209) (w 0x2c0e142f585ea 0xdb41d947ad801e 0x1ec622a85fa8f5f 0x16062c0858312c9)) (q (w 0x145a2c1c6a10de9 0x25fc26346f58862 0x12ac53247b78cae 0x185c256861c8f7f) (w 0x20864d981808feb 0x9744f6482588c6 0x1782414c5f70bfa 0x1a8a416c69104c2)))) (q (q (q (w 0x20c60c180f501e2 0x2b524bfc37b0d49 0x7c40df49b78c62 0x293e4eb85ee9443) (w 0x1962532c6a30ecd 0x15f4478c3b711e2 0x29c62fd85f704de 0x2952410c82108bd)) (q (w 0xe1c3494a55853a 0x2a1e0758a7494f7 0x1a423dbc0ed0f6d 0xe443484a99895a) (w 0x2be612b85e495eb 0x39c26c4afb8b8e 0x1ede18b87b695fb 0x195a57fc7250eed))) (q (q (w 0x1e643c3c3b30f0e 0x1d343a287191603 0x1ae43ba85869607 0x23bc3878a92960b) (w 0x1a32583c6c90d8a 0x2c2631d882d905a 0x1094585c12d0a2d 0x2c3e31d868c961b)) (q (w 0x2c4623f84250a25 0x17c2589c58d15a5 0x1a4a58ac3b70d52 0xb7c3234b1785be) (w 0x2c6e01684da9633 0x2c663468b190d25 0x161a58ec1a312d1 0x14d41ef4b1f8412))))) (q (q (q (q (w 0x86c0944b218a66 0x295e2588a569647 0x69c1d94b259632 0x2ca62c78572964f) (w 0xfb42b94b2b87da 0x2cbe2a48b2a965b 0x2cc6209840f0bed 0x2cce2fd84190bf1)) (q (w 0x249259ac2e1024d 0xa542fe492587e6 0x2ce62a48ae2966f 0x18b259dc5490b7d) (w 0x1852164c6590592 0x7b42bc4b3d890e 0x2cf631a8b3c967f 0x185a164c2c90ca5))) (q (q (w 0x17645204b418c6e 0x2e42414b438b9a 0x145a05cc4c50992 0x2d1e0a08b458866) (w 0x2c7e3298b1f0cad 0x149a5a4c3e111f1 0x16fa293c7210ea2 0x2d2e2e78751885e)) (q (w 0x136a5a6c393001d 0x2d461f98b4f81fe 0x9225a9c44d0149 0x15fc2f585f10886) (w 0x2d561f084d88493 0x14f25abc6a50ef1 0x2d6e1d98b5992aa 0x163c53783010af1)))) (q (q (q (w 0x94c11b4b5d87da 0x2d860a08a3496bf 0x2d125b1c10114bd 0x104c2ba4b45828e) (w 0xd5c3494b658af6 0x2b1e563853c96cf 0x95c5b4c0690475 0x2cde2be8b3696d7)) (q (w 0x246e2e6891b1225 0x13425b6c3f309b1 0x25740bf4b6f9662 0x105c20e893e96e3) (w 0x2dd630182ec96e7 0x2dde381829d05d9 0x2dbe2e68b7316dd 0x125a5bcc0db01ad))) (q (q (w 0x17925bdc51701a6 0x2df62e385bf0462 0x145a5bfc4250a2d 0x340698b81886a) (w 0x15325c1ca41092e 0x163c49f4b858b1e 0x4ac06180e4970f 0x14ac1ef4b898252)) (q (w 0x115457c4b8b8a5e 0x162257cc5bf0b8e 0xcc0f94b8d95fe 0x2e3e2ec868c8067) (w 0xce2ba80330ae5 0x15d4564866505ee 0x2e4e2cc83de9723 0x2e5627d84f707bd)))))))) (q (q (q (q (q (q (q (w 0x175c5cbc065046d 0x2cb25ccc5bf0b8e 0x4145b64b2d8b26 0x15cc2088ad29737) (w 0x140c28083de973b 0x2e8625a8a48973f 0x235a5d1c58d15aa 0x292246bc4b1089e)) (q (w 0x144a5d2c3d70b32 0x174c1ef4b7b96f6 0xcec3324ba78d26 0x2eae09e85149753) (w 0x1a4a5d6c58d1721 0xc943304baf8736 0x10bc54e4bb18c7a 0x17541c78692953b))) (q (q (w 0x18f41c586909767 0x2ede1aa85c0976b 0x2ee60c980eb151d 0x2eee53085d316cd) (w 0x19225dec57d0ae5 0xe7c3494bbf85be 0x19925e1c5d51783 0x84c3324bc5865a)) (q (w 0x2f1e2e6859b0bf2 0x19225e4c0430251 0x17f25e5c5a503a2 0x125430e4bcd88ca) (w 0x2f462a48b90979f 0x1a425e9c28d0bfd 0x1d6c29f4bd584c2 0x2f662c6854a97af)))) (q (q (q (w 0x2b5a5edc0e902fd 0x6cc0564bdd8a5a 0x123c55f8b9497bf 0x2f8e22783de97c3) (w 0x18625f2c51b0a25 0x2f725f3c6330556 0x6f25eecb9517c2 0x26a4230471d8e3a)) (q (w 0x28a5f4c75517c3 0xc143324beb80f6 0x2fbe2ed868e97db 0x2fc61ef85d915ad) (w 0x2cb25f9c48b131a 0x1c6c34e4b2d8a92 0x85c2d24bf5837a 0x2fe612b823697ef))) (q (q (w 0x2fee1eb863b1499 0xf7a5fec4ad07bd 0x2c3c1ef4b099612 0x4c44184b0f931a) (w 0x1d6c2f748318302 0x2e2c28b4bff8a7e 0x2dcc52b85049803 0x37406b4c038b9a)) (q (w 0x1e6e3cd853c980b 0xa0e14182870d49 0x24fa603c0f70305 0xac0f94c0988ca) (w 0x15f413785ec9817 0x303e2248a3a981b 0x1352608c0d10a29 0x1852609c4930206))))) (q (q (q (q (w 0x16345e84c158c62 0x305e245861497a3 0x17345b98a5707bd 0x306610985fc94af) (w 0x306e1ea83db0a09 0xad260ec41d0a09 0x16445444c1f85a2 0x186c1ad85149513)) (q (w 0x308631a848b0d22 0x15023c9c7250f25 0x30962f58c238eb6 0x15025d5c4951755) (w 0x176458c4ae595ca 0xcf43324c2787b6 0x2392615c5951853 0xb2c32a4c2d8c1a))) (q (q (w 0x30c62bf85f0985f 0x198a619c39302dd 0x235c32f4c358c7a 0x3a45414c378d1a) (w 0x30ee31b86909873 0x17da61ec6370d1d 0x31061ef8c3f88aa 0x17da621c3390cc9)) (q (w 0x31162ec868d0cb6 0x16a2623c5490c2d 0x125a624c41d042e 0x38e1ef80e309fa) (w 0x6fa625c44d0105 0xb1a626c02f019e 0x80c12384410942 0x2ada123c15702aa)))) (q (q (q (w 0x14944b442c78a4a 0xc7c4254ab786fa 0x31462a485c6989f 0x2d6a629c66d106d) (w 0x9a25adc4f3063e 0x4dc3514c558dca 0xddc1d94c57826a 0x9dc34e4c598636)) (q (w 0x14cc5174c5b84e2 0x26d623b89b4945f 0x31761388277038d 0x2104008800f101d) (w 0x318618e86a498bf 0x185262fc00b18bd 0x1524631c4b30952 0x319e168869098cb))) (q (q (w 0x144a634c9931205 0x26e2635c51701a6 0x12a428a4c6d81d6 0x31c628d853c98df) (w 0xb22639c9ab08bd 0x210462f47938f26 0xe4409d817298bf 0x9f42bf88f098eb)) (q (w 0x1964486856891e3 0x96412e8692921b 0x2cec2a48afa98ef 0x31e620e83de95f7) (w 0x31ee2a48c65173a 0x31f64078929179d 0x31fe15586330c2d 0x317a640c2590bf5)))))) (q (q (q (q (q (w 0x1452641c331066e 0x2e8432f4c85931a 0x29245e58a4c9743 0x2f2e16a82b69493) (w 0x321e2688c4d09b1 0x11f2377c6ef04d5 0x12c428a4c89888e 0x25d41db4c8b87be)) (q (w 0x323606681c292eb 0x146428b84ab17c5 0x323e16a82b497c7 0xfda648c61d0c2a) (w 0x136c26a8c938822 0x187264bc491192b 0xb5430e4c99891e 0x27ca64dc48f0c2a))) (q (q (w 0xad430e4c9d8482 0x322a64fc48f1936 0xc3c4ba4c8b94f2 0x15ec10881f292eb) (w 0x67c1da4ca18ae6 0x2fe42df419f86da 0x10742bc4bf98b8e 0x13545378c8a9947)) (q (w 0x329e29887fc994b 0x27ca654c3ed07bd 0x1f0a655c1e903c2 0x274c4544cad84fe) (w 0x32c636f869c995f 0x99a57bc27d15ed 0x104c26c46e58dca 0x25bc1754cb3883a)))) (q (q (q (w 0x1a245df4cb58e1e 0x13540168c92977f 0x11542e24c9389b6 0x15ea65bc42f0a2e) (w 0x322a65cc02b005a 0x322e26d84d507da 0x145a65dc3ed09b1 0x32f657684970956)) (q (w 0x27ce110822713e5 0x321265fc4ab092d 0x3212660c3df0916 0x330e1eb85291532) (w 0x197a662c58d0ae9 0x16642fb4a2d945a 0x17042ea87ac998f 0x24ec167855b06be))) (q (q (w 0x33263318a6d0cbe 0xd4c2e3850b0d21 0x18bc30a861706be 0x76463c86609997) (w 0x332c63cc2b51276 0x185c30a80d51992 0xd6415a4cc98c5e 0x1a3c22482d10b8a)) (q (w 0x1a3a168c5d30d1a 0x156c3d685d5071e 0x29b432f893b059e 0x318c66443598cc6) (w 0x185406a82d106b2 0x1792168c62f0c2e 0xcfc0e782130bfa 0xf7c488841d0cc2))))) (q (q (q (q (w 0x17042e3855d173e 0x31e41af8c7f074a 0x185c30a80d505a2 0x112c2e3435998c6) (w 0x19b44624c798b82 0x19b443b4cc990ba 0x328426683f49997 0x19b43eb4ccd800e)) (q (w 0x16946668236999f 0x7540e883d50b9e 0x35463c835f056a 0xd7c49d86610ea2) (w 0x185406a835918f2 0x11b461243598c2e 0x11b463985408ea3 0x31ce07b84c6984b))) (q (q (w 0x2012666c1970f89 0x14f2668c85d0266 0x17442e04cd38a4a 0x8c463c8ac299ab) (w 0x198c16787ad1276 0xd6432f855b14da 0x335e30b861501aa 0x333255dc3e71575)) (q (w 0x61c0568ccd8332 0x211c603888e99b3 0x1c5436289d70bda 0x2a0a66dc3b70e1e) (w 0x211c4478cdd81ee 0x33641828cdb04fa 0x21b455d886699b7 0xa741d28cdb10e2)))) (q (q (q (w 0x185c30a80d51276 0x106424785c9084a 0x97466b85930842 0x15f42e385c104c6) (w 0x1eb449d823119aa 0x156c5368663059e 0x185406a83590cbe 0x123c30a43598c2e)) (q (w 0x335e236845e9577 0x22c466dc3e708c5 0x1a9e353873699bf 0x2294007800b0ea5) (w 0x3c005881299c3 0x191a671c01110ae 0x205a672c68f096a 0x21ac005800f0022))) (q (q (w 0x27b622889ec99cf 0x14fa674c5f90bfa 0x1e6c32b4ceb88de 0x33b65b283f48f37) (w 0x219a677c5490af5 0x15d2678c86d07ce 0x33945d94cf38a92 0x159a672c38f0baa)) (q (w 0x289c3234cf591b2 0x33de0208122944f 0x17025eacbd50d19 0x289c3224cf98baa) (w 0x1fe03f80ac8c8b 0x17e2513c9a908bd 0x124c64a4cfb8b9a 0x146453c843499fb))))))) (q (q (q (q (q (q (w 0xccc19c800a99ff 0x340e4d484629a03 0x212682c62f0d1d 0x341e05180ab08a6) (w 0x2b6a684c4550bc1 0x34243484adb89ca 0x2ae40834d098d1e 0x32d41d84d0b89aa)) (q (w 0x34364c68692996b 0x343e2068019006d 0x34461eb83db08f9 0x17b2689c46d0a7d) (w 0x345e13e8d158afe 0x15d42b9840f1399 0x1140914d198b3a 0x117268ec1b11a37))) (q (q (w 0x17ba68fc4c51312 0x2632511c3b51446 0x82c1e34d218b26 0x6c01b4d23841a) (w 0x2442a08461081a 0x2c5c489401b88de 0x16342fc4b178b9a 0x32062ed8c809a4b)) (q (w 0x1a3a693c0670291 0x1a42694c63d0716 0x17343474d2b931a 0x34be19c86609a5b) (w 0x23a2698c47907bd 0x50c28a48e984de 0x34d61ce86909a67 0x2b2e2a48acb06b1)))) (q (q (q (w 0x269459d80691375 0x107420888f89377 0x34e603482369a6f 0xd623dbc4e90f6d) (w 0x1a4a69dc617054e 0x13a43ef4d3d8a36 0x10642d44d3f90c2 0x138c27287f09a83)) (q (w 0x351627987e49a87 0xb5430880d50571 0x350c6a288928573 0x1344209875c9a87) (w 0x351e27287ea9a8b 0x20a6a4c4e310e9 0x5e4349805908b2 0xbf4647405982e6))) (q (q (w 0x121c26a8615019a 0x33a2647c7f518c6 0x6245ed4d4b8b36 0x3c008878897b7) (w 0xce4199889d1a02 0x134420986649a03 0x156c283865e9a9b 0x353e1ec855f07ba)) (q (w 0x2e326a8c51b0a29 0x2e362a983c907c6 0x14c46a9c6371a69 0x19b442686711092) (w 0xa3c62f83a5106e 0xa44c34d5580f6 0x141420f8121014a 0x37c5c58178930f))))) (q (q (q (q (w 0xa24147807d18be 0x355e1dd83c11082 0x1b2a6acc8411715 0x1b40c0808f0d66) (w 0x35640b98179025a 0x356e281846f032e 0x317a6aec5031ab1 0x5d26afc2910516)) (q (w 0x604047812d00da 0x296c3af86cf0d6e 0x35746af884708ea 0x1f040cb8d5b01be) (w 0xeec1e0826f1aae 0x21045cf850309ba 0x356e2e986929aaf 0x146c2928845109a))) (q (q (w 0x1d54134853d0452 0x60436586c50dd6 0x35760c7813309ba 0x21045cf8d570fee) (w 0xe9441b83bb04de 0x358621785c29aaf 0x9bc6ae4d638b9e 0x35761d288370776)) (q (w 0x173c6b2c46d108d 0x21142a0842f0b86 0x1d54134821f0452 0x137436586c50dd6) (w 0x145c22681749acf 0x35646b38181025a 0xf546ae87f70326 0x20dc1dd83c104de)))) (q (q (q (w 0x11366ab87dd074a 0x28bc6acc66d1099 0x20dc42083bb07be 0xf9c6364a2f874a) (w 0x15e46b3c8431abb 0x774517841d0822 0x3ac26e826f1392 0x11340c98b95107a)) (q (w 0x28be6ab87dd1082 0x146c6b4ca770305 0x359a6b6c4dd1ad7 0x359e41e819309ba) (w 0x1a446b7ccd31099 0x291a32dc4dd0cb6 0x196c33085790966 0x35b44e481dd1ace))) (q (q (w 0x20dc54d86c50eaa 0x20f40758193074a 0x21232dc841172a 0x196c3fb4a4780ba) (w 0xefc137844d145e 0x11366ab87dd0776 0x4cc32dc1750fed 0x1e343678181025a)) (q (w 0x65c23a825b0be2 0x211c13787c10536 0x28be23685f084b7 0x18cc6abc6711091) (w 0xe9441b8c5f1acf 0x2f5e5eb85f09adb 0x65c6b8c4750a36 0x35ce14487c104b6)))))) (q (q (q (q (q (w 0xeec13788471ada 0x15f433183a5106e 0x11341df8665042e 0x18fc1ef4d6d8782) (w 0x21046b68d5f0b32 0xefc22686650cc6 0x359e6b38d5e9adb 0x4cc3fb8b8b02e5)) (q (w 0x35d64208181025a 0xb846b683d50776 0xefc22686630782 0x28ba6bbc3a5106e) (w 0x35ee3658d7993ae 0x5bc073812d0309 0x1fdc3ee807d024a 0x35ec6bb818f0326))) (q (q (w 0x9bc0ea82e10536 0x85c6b6857d0776 0x19941e08d67108e 0x20dc1df844d0cc6) (w 0x35cc62f4d6d874a 0x85c6b388471ada 0x113433186650afa 0xeec1df83c104de)) (q (w 0x96a226c3a5106e 0x317c14487c11ae2 0x96e6af884704de 0x1114206849d0e4d) (w 0x296c29f801d18ae 0x60c0c0808f0122 0x1b3c35b895304d6 0x17c43c6878b0d5a)))) (q (q (q (w 0x96c14787c108ea 0x9bc41f880d1076 0x196a12dcd5f108e 0x1b409681330a36) (w 0x254c04781810a7e 0x355a222c6b5132a 0x8a42e48845134a 0x1e2c13485ef043e)) (q (w 0x1f0423a84450dda 0xa241478c5e888b 0x11142bf88428cb7 0x357c423826f04b6) (w 0x20dc1dd83c10cb6 0x65c226884b074a 0x12a12dc65b0f82 0x4ac09280a10046))) (q (q (w 0x1d7c3678d748143 0x1f72222c1930a86 0xf5c25b84450142 0x210446b84650a36) (w 0x111606f812a8143 0x39c075892d1079 0x1d7c36781830cb7 0x11143ee81930a86)) (q (w 0x2841ef85370836 0xe9441b83bb077e 0xf0412d81d11096 0x235c232844d0a36) (w 0x1fda050c44f1082 0x1e2e09985438a62 0x39c32d81290fb9 0x11143fb465b8836))))) (q (q (q (q (w 0x2dc40c9818f0fba 0x196e232841b0cb6 0x1fdc423818f17fd 0x343459085c90bea) (w 0x235c050878b0cb6 0xefc137884108ca 0x96c1d288370776 0x1f02050c51b0782)) (q (w 0x344c2378847052a 0x6022fac51b0a7e 0x17d432dc75f0d9e 0x17d43c58d588beb) (w 0x261a2fac3a5106e 0xf5c022844509fa 0x35540b78b8b01be 0x1f043ee87f701be))) (q (q (w 0x17d40cb8193031e 0xeec1df88410142 0x2861e0825b089a 0x213434886371aad) (w 0xe9441b83bb0cda 0x1502050c0a104b6 0x1136423825b88da 0x28f22fac64107bd)) (q (w 0x235c686869108a2 0x68c4b0478b882e 0xcd4222496186da 0xf6c2834987973e) (w 0x9742a34a3d87aa 0x2efe25a8bbe8a8f 0x2825ffc05d1895 0x15742f140a1874e)))) (q (q (q (w 0x312e1938c828bc7 0x2bc2100c2011a1d 0x443d64af18c6a 0x2e961ec8ba48f5b) (w 0x3532641c1d519c9 0x271c5714ce589f6 0x2fee1ee8bfa95c7 0x330a5dcc4e51771)) (q (w 0x68c55b4cc387ba 0x343e0e78d4a956f 0x261a5c6c3e71719 0x14a4610498783b2) (w 0x32ae0db8caa9843 0x2222c0c5530b01 0x2d6a043c087000e 0x14b45dd4089834e))) (q (q (w 0x2eee12b85e096b7 0xf9c6a5c46f08c1 0x35560c7880a9a9b 0x185a671c85719c5) (w 0x2c6a6acc7f50c96 0x240a44b1b8052 0xc42bc4d5f800e 0x35b621586989acf)) (q (w 0x2b4647c854915a1 0x15a26b8c46f0fad 0x15742fc4d7387ce 0xf9c45b4d758ab6) (w 0x15d45b285a89aef 0x22dc2bf88ca9afb 0x33044c686f49aff 0x34e669c85be8deb))))))))) (q (q (q (q (q (q (q (q (w 0x94411b4d818b82 0x360e4d28b3b00d2 0x16226c2c3c30d1d 0xb7c3304b5796ae) (w 0x170463c85e49b0f 0x22cc2bf88c69b13 0x3c00887809b17 0x15ea6c6c8a90016)) (q (w 0x184c28c4ced99da 0x14c43484d8f83b6 0x364e25684d49b23 0x2126cac0cb020d) (w 0x173453d445988b2 0x176c3228bee9b2f 0x245648a80909b33 0x2c00780110389))) (q (q (w 0x440df4d9b8ab2 0x192625686489b3b 0x2922385c6d30e15 0x15fc32a4a49896a) (w 0x36862478ab89b3f 0x368e098812f0d45 0x2bb26d2c1430a2d 0x19143474da78866)) (q (w 0x136c2088a3a8c8b 0x10442844da989aa 0x18ec25886629b57 0x106420b86649b5b) (w 0x36c603185169b5f 0x35426d9c43b0e49 0xf9c2304d5188fe 0x34bc1998d9a9b6b)))) (q (q (q (w 0xcb46cd4d2f8cc2 0x1a451a4db7864a 0x2c3c44db980ca 0x36ee44e8011001e) (w 0x36f6008800b0381 0x36fe33086870bf1 0x3706332878b0bf9 0x370e0e982910b36)) (q (w 0x37063268caf1b81 0x18ec1ef85d91a19 0x17646d683de9b8b 0x16646e2868f0d22) (w 0x36b63268caf1b82 0x370634785f30cc1 0x36b2471c8e304d5 0x16340194dc19b82))) (q (q (w 0x28343378dba9b8b 0x3c0058ce10382 0x18bc31e8d9b0022 0xa2c6e18dc10abe) (w 0x19c46714dad9b5a 0x268c67083871b83 0x32bc0088d9b0f5a 0x36b41ca83990c9a)) (q (w 0x371e31786609b87 0x370c148859b1b7d 0x2bfc2c54dad9b5a 0x36fe23b83de95ff) (w 0x36ec33983a519c5 0xce419985cd0bb6 0x28346804dc39b5a 0x37264d18ce10cde))))) (q (q (q (q (w 0xce46cd81c30382 0x37226e5cdad0666 0xca41a1893b046e 0x36b419983391b36) (w 0x37361c3868e9b93 0x2c2af8dc910ae 0x36b419c83331b96 0x361467d4dc99b86)) (q (w 0x268c670866f1a02 0x157c2ad8dcd1276 0xca46e18dc9001e 0x36b419983391b36) (w 0x156c1e185f88653 0xce46e183290022 0x157c3478dad0666 0xccc6e183290022))) (q (q (w 0x33fa194cdad0672 0x19bc42d43c381aa 0x3a43f24d018ce2 0x19742fc4d8581ee) (w 0xe641458dad0d1e 0x1db2194cdc30652 0x6743dd476d83ce 0x3ac4294dad8342)) (q (w 0x3ac41e4dc38fbe 0x4a6c2cd850fba 0x256c39b4dc9801e 0x44005870c9b97) (w 0x338244cc899001e 0x79c4e44ce18022 0x9a44ac845e9b9f 0x212c0f388b492b3)))) (q (q (q (w 0x374e2478ca49ba3 0x104e209841d12cd 0x3756207841712cd 0x1efc4b3856d1a89) (w 0x28d420983df181e 0x375e247851514f2 0xbba6ecc9091a25 0x4cc5ed4ddb81ee)) (q (w 0x159c30f8a549bbb 0x256c51b86551256 0xaac5a04a5591de 0x37861188cf89bbf) (w 0xed26f1c21f04cd 0xc3c5934de584fa 0x2d415182f09bcf 0x3ec07f81c08547))) (q (q (w 0x37ae2ca8c429bd3 0x1e526f6c27b1385 0x36443fe46f78dee 0x156c32f4def912a) (w 0x233c4384df18abe 0x85414c48cf9462 0x2fd214cc0a9014a 0x14743924bf58c4e)) (q (w 0x2c9e18f8b269be7 0x1c524bfc37712fd 0x6641d94d799af2 0x148428e87269beb) (w 0x2ac62778ab09bef 0x36926f9c5211be5 0x90c4664df98a36 0xdac1b48c609bf7)))))) (q (q (q (q (q (w 0xdae13e83b5123e 0x318618a830b0d49 0xf7a6fec13b12a1 0x79c1354dff96ca) (w 0x1dfc6fd82689c03 0x161427584430e4a 0x17c42f785410a7e 0x1c5438b89d712a6)) (q (w 0x7ac000822c8eff 0x380e24a8a1a9bf7 0xfd22e5c4430b95 0x32e65b2857b1972) (w 0x1a62702c20b0065 0x16343304e07826e 0x382e31386549c13 0x383631983330cc5))) (q (q (w 0x2e2a707c0f30d31 0xe7c3664e11808a 0x164467d4e13873a 0x14fc2e48d3c9c2b) (w 0x275c4a98d3d8bde 0x8aa70bc7150e2e 0x19cc446422b8c3e 0x386e34985cd1c33)) (q (w 0x422623cc471115 0x13ac3934e1d81b6 0x3886599898c9c3f 0x11b44b04e238d16) (w 0x1b141a6817e9c4b 0x1b241a289829c4f 0x30ec366498382fe 0x19c44484e299c26)))) (q (q (q (w 0xcf42cd86669c57 0x38be71588529c5b 0x2e7a718c1dd05d5 0x38ce31786630a5a) (w 0x197a71ac62f0d21 0x16644ea8b330d0a 0x38e61cc86cc9c6f 0x266c6e3841d1319)) (q (w 0x22442ea8d049c77 0x38f63398671111a 0x225271fc46515e5 0x162a720c8530cda) (w 0x162e2b3856b0802 0x17ec4ea845507bd 0xc540ef82ea9c87 0x391e0f3826c9c8b))) (q (q (w 0x383a09ac1351c0d 0x6f42b34e0781de 0x162e0de858a9c1f 0x25bc495834b1c8d) (w 0x6641d9870f11fa 0x219c449898b03ce 0x6644994e49907a 0x24ce1a6834b10ce)) (q (w 0x392e429883d03ce 0x173467d859915b1 0x2224137827d111e 0x2e7c2e98ad89c9b) (w 0xc3c4cd87e50a06 0x392c7268cb5060a 0x19cc338888d1122 0x214c44481e71c92))))) (q (q (q (q (w 0x32d64338e41107a 0x20f4495893310a5 0x224c6fa870f12de 0x305a499c8671316) (w 0x7745b283df0c6a 0x152454e8933182f 0x19cc338888d1122 0x222c72088531112)) (q (w 0x17641ef4933996a 0x39262a482d09beb 0x19cc338888d1122 0x214c65a888b1266) (w 0x292c49549339c82 0x24aa525c1e71a2e 0x15245b281dd148a 0xf7c13e8a4b1116))) (q (q (w 0x17242e685d3111e 0x14c434886930c6a 0xd141a3888d1122 0x222444986730ce2) (w 0x1ff41b38e41107a 0x219c429893306da 0x37bc3178890948b 0xd9c1b68a450ce2)) (q (w 0x19dc42988671266 0xe5471c49339c82 0x292e53f8a24948b 0x36fa65ac5ed111d) (w 0x17342fd8b3315e2 0x9d4139888f0f92 0x33ea139c26f1112 0x15f42bf888f0522)))) (q (q (q (w 0x6f400f8a649b7f 0x30f2532c5670ad2 0x223c52286cd0b9a 0x18b26dfc57f1b7e) (w 0x6f427587290f22 0x37be2b386550cb2 0x36fc447828b19f5 0x37ba6dfc57d0afe)) (q (w 0x391a71cc8ef146e 0x224c33b8e390dd2 0x61214fc29f03ce 0x38e613686ed132a) (w 0xa7c173834d03ce 0x22344488dbf0696 0x390449986730ce2 0xa7e41e889310a6))) (q (q (w 0x206443c80ef14c9 0x1a82725c83d03ce 0xd3c72583e90182 0x1d0c240826d044e) (w 0x6f427582cd0eca 0x15a432a86591bde 0x1bac48787990ace 0xbac37f86fb12de)) (q (w 0x79c33b881910f2 0x19c44488dbf107a 0x224c4298673111a 0x30614f8e411266) (w 0xbc4151813714c9 0x1c1c4ad8a3706a2 0x21e472386e70dd2 0xbc2151c1e71032))))))) (q (q (q (q (q (q (w 0x159c3b887031c0e 0x318434e8767037a 0xc5415182270442 0x36fc14f80c10616) (w 0x2064443887903ce 0x224c4998e41107a 0x19c44488673111a 0x6b407240c190a6)) (q (w 0x105419b8129024e 0x1f9407388f90066 0x19544fa82ef0afa 0x9b437488ef12b6) (w 0x34dc14e8b41107a 0x22242a48a9d07be 0xb9c71c429f9116 0x1fd430f8495053e))) (q (q (w 0xd341a586170c3a 0x1524720883d053a 0x2244339888d1116 0xa7e49988530ce2) (w 0xbac703830b0d39 0x1cf43678703030a 0x1094447827919ae 0x89c1a78c51141a)) (q (w 0x9ac1368273043e 0x152440c888710f2 0x19c44488673111a 0x1724036824e844f) (w 0x6b4139869302ea 0x1ff434e839b0a62 0xd440968133026a 0x27cc40c888710f2)))) (q (q (q (w 0xc2c0798d8501de 0x256c72282eb05e2 0x1b9c37488fd0e0e 0x221c43c829f044e) (w 0x224c720883d1032 0x2244060888b1266 0x214c339888d0ce2 0x222c2a48a9d182e)) (q (w 0x19c444688910182 0x390442988890ce6 0x3062ca8d2e80db 0xce45228e3d0d99) (w 0x1e0c554424f8666 0x159c56c88d90b92 0x266c6e3857d083a 0x151444581e7049e))) (q (q (w 0x223444882d11c92 0xca444786730ce2 0x20f4429888900da 0x99a036c9331c82) (w 0x383a110c2450442 0x9ce30085ab1b7e 0x1a4214fc0d50569 0xa8e4c683df0c6a)) (q (w 0x14c43c18e1b1969 0xdc411087fd11fa 0x8861b38245049a 0x243c3cc8c2f1bdd) (w 0xb3617586ff12de 0x9cc3b886ad04d9 0x8841668c610ece 0x206444381e71b7e))))) (q (q (q (q (w 0x22444468677107a 0xf1c1478e288443 0xbac29883051786 0x63c4ad87c90ffa) (w 0x24d43748187032e 0x22341a28367044e 0x89e33888910ce6 0x89c0ee8b650545)) (q (w 0x8844458549153a 0x24cc720883d1112 0x1b41a3834506ce 0x19c44488673111a) (w 0x38ec71a422190a6 0x22441108893049e 0x24cc03683670ce2 0x1b672088531112))) (q (q (w 0x37fa110c5cd0bf5 0x390a113c5490c6a 0x125415a424f8962 0x248413442738c2a) (w 0xc9419686cc8547 0x94412e85c2859b 0x17f42ee8b9285cf 0x11dc69843518bf6)) (q (w 0x1b321f4c35106e3 0x2c32240c293051a 0xb5c34745dd8a36 0x1b9a37dc6370dcf) (w 0x9bc5e646e785b6 0x1d0e5a58b0e8e0f 0x2fda499c0f912a1 0x27ce4cd8dc7083a)))) (q (q (q (w 0x371c71a841d1641 0x10743314a459336 0x1a4c28d8cea94cb 0x1b3414682590f92) (w 0x19c44a988910df6 0x9bc10983b70e2e 0x33ea37dc5cd060a 0x173444486fb13ba)) (q (w 0x1b3412c8d988df7 0x173437382131b06 0x187c28d891293bb 0x23bc4a986550a7e) (w 0xd9c1d987130e2e 0x2ccc232857d1a1a 0x1bec4ee822119f6 0x224c42988890b9a))) (q (q (w 0x15fc51746fb860a 0x275c13e88931116 0x1bec447891f0e2a 0x350c63849dd860a) (w 0xb6c16b83230d22 0x2b3610c8acc9727 0x17540ee8de31349 0x152456686cd1afa)) (q (w 0x27745c98e2b00da 0x1c3c38b88fd12a6 0x1bec447827d123e 0x1bee0368853060a) (w 0x26340738045024d 0x1f9438786c51536 0xb7404483b50ffa 0x18dc34783671c26)))))) (q (q (q (q (q (w 0x146c0e888531112 0x153469c8a0c85bb 0x273c14b826f05ba 0x22240e881d5162e) (w 0x173443386fb1126 0x117a16ece411806 0x13bc27585270876 0x26a44a9853f0a82)) (q (w 0xed40a5870f0e2e 0x221c43c83670742 0x1194720867710ce 0x146c4b08ca68df7) (w 0x24fc23286fb0d26 0x219c42986cd042e 0x27761378e410b9a 0x14c43fe846f12c1))) (q (q (w 0xa3434987c90a36 0x214c13789dd04b2 0x277672085cd10ce 0x11dc3e4827b0df5) (w 0x2c84489863507be 0x2ccc0e78d0d0742 0x22244ee8221139e 0x39042e688671126)) (q (w 0x94c6cc46fb85ba 0x28342df8069046e 0x173416e86fb0a9a 0xa9c5a042dd9c82) (w 0x26324eec5490df7 0x11e45124acd9112 0x173414b8acd1727 0x7440ea8b171c42)))) (q (q (q (w 0x2f3672085cd1112 0x2ccc36682531a19 0x22246c189a51c2a 0xb745e68e2b0b9a) (w 0xed216ece4110a6 0x219c13e83671af2 0x38943fe4bcd8afe 0x2fde349851b0a62)) (q (w 0x1ab41da834704d1 0x172468b878d0e32 0x214c13e8bcd17ee 0x390444788931116) (w 0x15a25e6c2dd10ce 0x11b43bf4bf783ba 0x221c43c870f11fa 0x174c113477f8b56))) (q (q (w 0x1ff459086930d22 0x1dfc1da836706da 0x222436681ed16ca 0x152413e867710a6) (w 0x387a113c06d13ba 0x14f41b5847108e6 0x146c4a9870f124e 0x99c34986ed11fa)) (q (w 0x26940ee821f04a6 0x89c0e785d51afa 0x206444388790a92 0x223c13e889310a6) (w 0x214c16e8bcd1c56 0x18b2113ce4110ce 0xb7632a8659093e 0xdae446867310a5))))) (q (q (q (q (w 0x11c62c784790bf9 0x89e42982271c31 0xb3423282590441 0x13744a9899b0a7e) (w 0x146c1da89690e2e 0x1b46828ad706ce 0x127e4298e2b0b9a 0x1f243bfc477161d)) (q (w 0x9bc13d82211666 0x386444485cd093e 0x172456b449f90a6 0x15f44b485ed0a36) (w 0x2f364cd8dc709ba 0x2b5c60bc51b1a25 0x22445e682cd0baa 0x275c447806d0ce2))) (q (q (w 0xed438b89530e2a 0x223c13e885306ce 0x89c4338e41093e 0x275c5e68890985f) (w 0x2f361da87150ce2 0xdb43fe8a451c55 0x214c44482cd179a 0x9f44298e3d00da)) (q (w 0x15e2166c49f111e 0xb3224fc5070822 0x219c7208227185e 0x1992113c8531c32) (w 0xb3619785930a06 0x89e4338199044d 0x1fda522c2b1179d 0x160c1524bcd8622)))) (q (q (q (w 0x282613d8a088b07 0x15e25e7c9090a81 0x1b0409c4c2f87c2 0x19a43154139800a) (w 0x1c943ca843f0d06 0xc341838c5d0d4a 0x2484136462b84e2 0x132a3cac1830d83)) (q (w 0x160a490c3c9079a 0x2b022c1c1bb0176 0xdfa653c0f7154a 0xc1c62e470b8e16) (w 0x33ae02280a6996b 0x34be33586691175 0x31ca698c3e71405 0x184c1ac4d398e8a))) (q (q (w 0x167c3324d798c22 0x2a3a6dfc3df1b07 0xf8e1f184e108d6 0x12a6f1c27b1295) (w 0x11b43e84def8842 0x1be41764e0f88de 0x384e335884c8df3 0x1984258841d0a0d)) (q (w 0xa4c2fe4e198cc6 0x387e03e83de9c37 0x313e4ff8c4f0fb9 0x28ce4ff8a330fc1) (w 0x3352710c1dd185d 0x3ac0c14e258462 0x36f60078dbc9c53 0x18f471cc3350cc5)))))))) (q (q (q (q (q (q (q (w 0x38f613e88c09c77 0x3906021833d024d 0x17ea721c0f7108d 0xde40e34e458bb6) (w 0x247c1da831d0636 0xa4c3d64e4784fa 0x173445e4e4b851a 0x271c4524e4d9186)) (q (w 0x33864528ce09c9f 0x1f02728c27b13f5 0x9ec729c7d50622 0x8ea72ac3b50766) (w 0x293c3654e578b76 0x1a42dd8a3e949f 0x396613e8abc947f 0x344a72dc66f1139))) (q (q (w 0x2aa272ece590eb6 0x3923adcd130eb6 0x2f5a554c0c50972 0xdf44624bd788da) (w 0x255448f4e5f900a 0x19a44484e619a26 0x39963928c5c9cc7 0xb1412081ff0e15)) (q (w 0x148c28f87269ccf 0x9b437e892a9cd3 0x39ae275881a8dfb 0x1e72736c8e30ad1) (w 0x7fc190479d817e 0xedc135837506f2 0xc863768717076a 0x39be2ab85530ca5)))) (q (q (q (w 0x1992738c20b0bf1 0x81c34e4e738b1a 0x164c21142078d32 0x39de33c89709ceb) (w 0x4fc6fe4e798d02 0x39ee03d81749bfb 0x397a73ec0430145 0x4e273fc3b3123e)) (q (w 0x446e44e8180a2 0x14944034dc98016 0x39ee1cf8e7a9d07 0x14ae29580e102e1) (w 0x5ca742c0df0241 0x149a743c0df073a 0xff41f54e898946 0x3a362c885fc9d17))) (q (q (w 0xeca5e4c32b1791 0x381c62d4cb5996a 0x17541cf8d049d1f 0x27be4f782f09d23) (w 0x992749c0710149 0x3a5603d82310ba2 0x211a74bc0430241 0x16cc22f4e999a26)) (q (w 0x68c0d487bc9d37 0x152c0f881c49d3b 0xcd431986629d3f 0x3a8e4d48db49d43) (w 0x22e26b9c1e71ae5 0x1962752c8c50cd6 0x48a753c31109c6 0x316a754c4b1096e))))) (q (q (q (q (w 0x235c0b84eab8e36 0x3abe1c486cc9d5b 0x36325e6cbcd1011 0x1d8a758cc5f0622) (w 0x3ace007800b0022 0x3ad619e85950cc1 0x3ade1cf839d19c5 0x3c00580110ec1)) (q (w 0x227c43f89649d73 0x3a8c3c14965904e 0x11b475dc57f0be2 0x3afe1a081289d7b) (w 0x19826dfcbfb1b7d 0x63c3fd4ec18c66 0x3b16338884e9d87 0x36f2763c66d109d))) (q (q (w 0x63c3fc4ec984a2 0x338c3398dba9d97 0x217c33988ba9d9b 0x19bc4464d019a02) (w 0xe646cc4ecf9122 0x3b4e33788be9da3 0x3b564578d4d0f9d 0x19cc42c8d4d0f85)) (q (w 0x367c4304d4d9daa 0x366a6cfc85910ba 0x3b3276ac399072a 0x22f276bc399072a) (w 0x1ef276cc8610ce6 0x342276dc18f032e 0x9a276ec1d5072a 0x1d5435689a91d36)))) (q (q (q (w 0x19b442d4e9b8ebe 0x19cc33588629dbf 0x20dc33988449dc3 0x217411488b89dc7) (w 0x32b6656885c8453 0x6a772c18f1535 0x20d200dce690d62 0x2322773cce30cda)) (q (w 0x217a774c6710cda 0x3bae77488630cd2 0x247610f85c91239 0x9fc3e181330f79) (w 0x15345a54eed99a2 0x3bc621981c89ddf 0x21c2779ce190d21 0x1f8277ac7ed034e))) (q (q (w 0x339a77bc1990326 0x63c3ec439d873a 0x228475c4ef98326 0x3bee1f388b09d73) (w 0x372277ec4f310c1 0x6943de47cb8f96 0x2cea0d2cdad0fb2 0x232a3decc5104ae)) (q (w 0x1f7a6d6c7f309e6 0x38a43f94dc99dfa 0x19b471487de9dfb 0x3bf63af86cf1dfa) (w 0x3bfe46585251011 0x14f429f846d11cd 0x65c0c987ba9e03 0x6bc14483c69e07)))))) (q (q (q (q (q (w 0x3c1e1c98ce09e0b 0x268a76fcee11dbd 0xe5476a8f098f5a 0x3c2e3178e3517aa) (w 0x266c631859f0a0d 0x19cc42e4f0d9b8e 0x3b42788c8b91e1f 0x17346c04ed183aa)) (q (w 0x34bc76988c89e27 0x3b8476f88be9da7 0x216433988ae9e2b 0x5fc4838f009e2f) (w 0x1464289812d0a36 0x3c666318ae29e03 0x136a782c3971e09 0x166c10e45718ae2))) (q (q (w 0x3c761ed85089e37 0x1f4a5a6c3971699 0xd9c0b94f1f88de 0x2f3e2368bce9e43) (w 0x289e3aa846f144d 0x3672791c2350b8d 0x21726cec00f0016 0x36ac26d4a7394e6)) (q (w 0x364c3234dab89aa 0x6bc0b94d939426 0x2b761f08adc9e4b 0x5ba793c25d0535) (w 0x22da794c0710282 0x19b446288cb1d7a 0x3cae33488349d7b 0x3aca498c93104d1)))) (q (q (q (w 0x19a444a4eb38ffe 0x14405a81389e5b 0x1fb4272888e9e5f 0x351e6a3888c9e63) (w 0x3cce3ef84e510a5 0x2aa222cc26308b1 0x19dc76f4aa985c2 0x375e2ad8dd69dbf)) (q (w 0x3b5a75bc3911d6d 0xca47684ed7870e 0x3a561468e949da3 0x2d5a4e7cd75139d) (w 0x7546cc4b578aa6 0x15562aa85ca9b33 0x37b22e5c1951bc5 0x75c1a84de3832a))) (q (q (w 0xfa60eb83e886a3 0x18aa3c9ce6f0f25 0xe3474a462b8622 0x93e6ba824e9bdb) (w 0xb1a1f4c28d07d1 0x11bc22f42c78346 0x12ac1ed8b809d2b 0x36f279accff092e)) (q (w 0x309c2fa4f3784ae 0x17d60ec898d0d22 0x216279cc2510475 0x19c43e14f3b87ce) (w 0x1f7a79fc7d31e7b 0x1f7a7a0c7ef0ce2 0x349a7a1c7eb0ce6 0x187428a85130562))))) (q (q (q (q (w 0x3d1e39c8db49e8b 0x202a69fcd3f10a5 0xe4c1e341898312 0x3d2e2b988589e93) (w 0x1faa490c92110f1 0x24127a6c88d09d2 0x214a47bcd1511ee 0x138c44a485389c6)) (q (w 0x3d4633488c49e9f 0x2bf27a9c6691195 0x123c2894f5587c2 0x3d143df8ae29eaf) (w 0x19c46704f45891e 0x19c442c4f5999c6 0x19c442e4f5b9166 0x223a7afc8c11ebb))) (q (q (w 0x21827b0c8c309c6 0x3d964638f638ce2 0x3d942718e2b10a5 0xf9c2368a8e9c57) (w 0x214e42988609ecf 0x34fc76c86731e99 0x3d360cb8a5a9a7f 0x3c027b4c28f078d)) (q (w 0x28d2780c48f0866 0x7046c44f6b8866 0x18642598daa9edb 0x124c60982b10206) (w 0x3dc608189a09edf 0x36d264bc103192d 0xc7c4784f7388da 0x1c3440b87610fb6)))) (q (q (q (w 0x2ac0b380a691e3 0x3dd61d48eea82cf 0x3dde42781a70fbd 0x89c6648efd04b5) (w 0x3bdc6a183a9074e 0x12d430c4efd874e 0x2afc6d4853705fa 0x28d428985c30282)) (q (w 0x123c2198db9138e 0x3dbc77b88f11e2a 0xea477e8eeb074e 0x37243368dac91e3) (w 0x25a2478c3a911e2 0x21da77ec67b0cf2 0x123c64a4f6f9d8e 0x19fc33e89689ef3))) (q (q (w 0x19b477e885911ee 0x3af675e82268cff 0x3dee43183a70202 0x3dec7bc83a71d79) (w 0x3dbc13e867f10c6 0xea44788f75074e 0xe9c1d48f6f0332 0x89a33fc3a91992)) (q (w 0x19fc26e84e316c6 0xe9c47883a91eea 0x249c36281828cff 0x1a52478c27d08da) (w 0x396c4524ebd8b92 0x24ce08089329cb7 0x1d82372c6e50769 0x2f3a7bcc147028a))))))) (q (q (q (q (q (q (w 0x39c3f08f7b89e6 0x23c607383a711e2 0x2b1e23f851b158d 0x3d9a7bec5190a2e) (w 0x3df42198f1709c6 0x23c4080822709c6 0x23c61d483a701ce 0x196a611cc230be1)) (q (w 0x14c429e87fb0266 0x21bc21985170a36 0x19c44394f678ce6 0x138c1138dd31eff) (w 0x3d9e435884f1ece 0x15fc13e846d1845 0x145c28d8bd69f03 0x13542478d010866))) (q (q (w 0x3e0426e84e3044e 0x25a25ebc27d0afe 0x3e0e28d8531137a 0x145c7c2c4251849) (w 0x22ca7c3c27d1f06 0x89c26a848f0ce2 0x21647c384dd09c6 0xe9c4788f6717ae)) (q (w 0x21ba478c3a90cfe 0x145c2198bd78ce6 0x213c0c787fb0a62 0x19fc1d388f10332) (w 0x4044d048f18752 0x138c27982270fc2 0x12544394f6789ba 0x309421286710a32)))) (q (q (q (w 0xe9c40b884f1ece 0x39ec1ce81729ecf 0x21ac02180451642 0x1ec1cf816e873b) (w 0x484191832b0022 0x63c3fd80db073a 0x61c77b8ccd01f2 0xe9c43588171ece)) (q (w 0xe7647883a90cfe 0x36c7b3c1ab0241 0x24cc6e98f589f0f 0x20740e481cb039a) (w 0x13cc1138f710fb6 0xe9c7c084dd09c6 0x138c6098226903b 0x125428a8f8309ba))) (q (q (w 0x216438686711166 0xea433f83a7103a 0x6641ce827d11e2 0x11b454b439d873a) (w 0x89c5b187e0903b 0x207426e84e309e6 0x213c096867110e6 0x138c26a822691e3)) (q (w 0x5043fd4b6389ba 0x3b0a7c4c8f1031e 0x23c47c48817027a 0xe9c1d48f8111e3) (w 0x1b140c04f89873a 0xed47c6c70f1f17 0x4b47c489bd1f1f 0xea4478814104fa))))) (q (q (q (q (w 0x3d0a4dec39d074e 0x39c0808f411e02 0x15342e38d009f13 0x89c7c484d5091e) (w 0x26f426e84e309e6 0xea41ce806700ca 0x3e1463549bd874e 0x9f47c0870d1f06)) (q (w 0x32c49987da9f03 0x204c33887529267 0x24cc5b180d3091e 0x3e0427184f3044e) (w 0xea41ce88f1137a 0x23c40cc83a70cfe 0xe761d383a9073a 0x1d14478c3e70989))) (q (q (w 0x24ce28d853d0eaa 0x145c1138f6108fe 0x23042198a350a32 0xe9c33986711172) (w 0xe7445883a910ba 0x119c28f8e64937b 0x209c7c789030a7a 0x1d541b6889f10fe)) (q (w 0x3252732c1810d8a 0x39947b08f8914e6 0xecc5938ab10636 0x604362870f0eaa) (w 0x4b40a0880506da 0x21741d38871137a 0x89a4dec3a9073a 0x209407c83e71ba6)))) (q (q (q (w 0xdb466880890fda 0x109428d8531100a 0x230424a85190a2a 0x22841d388710ce2) (w 0x14f2593c76110ba 0x16dc3494e658cb6 0xe84732851b0a26 0xc1418181f7039e)) (q (w 0x187c31b836d12e2 0x4f430e8619100a 0x19cc33888b91182 0x34406580d316c6) (w 0x26f43b08b27025a 0x21741d388710cfe 0x6641ce88b10752 0x7de1d3839d10e2))) (q (q (w 0x21ca1cec4870c31 0x3b0a33fc86f0cde 0x14c428a49bd8332 0x39960cc886c964f) (w 0x482761c199102d 0x3b0a4fbc12513ee 0x25827c0c141027a 0x14c4404846d04fa)) (q (w 0x10cc46585170a36 0xea44308ed90cda 0x26ac468496190ea 0x146428d84251a26) (w 0xea47b284950a2a 0x230c44989610f02 0x25861d381f7116a 0xea476c8f6b1ec9)))))) (q (q (q (q (q (w 0xea46e98f649ed7 0x25847b587810206 0x1e024b0c1f71152 0x25840fb8145028e) (w 0x36d439d83209ed7 0x11b41f38bb904fa 0x229c41782e51126 0x4047804321916a)) (q (w 0x144c1ea8da901ce 0x2024190848f141e 0x230c45480670282 0x3e3a190c3a710ea) (w 0xdb41d3887504fa 0xc843c0813d1012 0x3b647b2866d1196 0x25840968f6b10c2))) (q (q (w 0xe9c0fb88751186 0xe9c0fb88750332 0xc8602180a683ef 0x3c4c50682531b31) (w 0x70c5068d588f03 0x25860e281c1039a 0x15f41818ab319f5 0x23bc32b8653060a)) (q (w 0x187c28d853d0eae 0x3c062e6868f0d26 0x273c10882190605 0x2acc7b5c5cd19f6) (w 0x94c7894ab38606 0xc843f74f83941a 0x35d471143218fa6 0xd9c28d896904de)))) (q (q (q (w 0x40421987da9f0b 0x3dc42798b630a32 0x1f6e26e84e3044e 0x49a16ac2d518cd) (w 0x2252633c411082a 0x19bc3f74f899cc6 0x33c46814f918fd6 0x146c29e8f850eaa)) (q (w 0x22cc33788ae9a07 0xea43c08d009f0b 0x3dd67ba854d03ee 0x17da7c9c3a91e29) (w 0x15f46a68f9588f2 0x1d5c4d488ef0ca6 0x3536271853d0eaa 0x3d0c0c184f314ed))) (q (q (w 0x89c6e980e70202 0x330430f86851a9a 0x29e44e386150a36 0x29de1d4854b0a2a) (w 0x108a499c9330a2d 0x336a023c59d008e 0x353626287490e72 0x3e662128f9787ce)) (q (w 0x11fc24782271266 0x138c1d383a91e2e 0xea453b848f044e 0x3dd47c981f7074e) (w 0x273c7ca82969267 0xf7c0e881d50afa 0x187c25a864b0ca6 0x23bc30e86190b6e))))) (q (q (q (q (w 0x14f44b087570562 0x14643ed851b0866 0xe9c28a8a79138e 0x3dd41d481f71266) (w 0x35dc3368f3a94ef 0x1d543a284c51e77 0x145c28d853d1f27 0x2584113843309c6)) (q (w 0x29dc23f8495091e 0x3dd40fb83a70752 0x39c0c14a779266 0xac43678f011f2b) (w 0x2dbc4b0875f1a06 0x263421284330a7a 0x271c28c87db0a36 0x29dc1d483a70a2a))) (q (q (w 0x1f6e0fb89331eea 0x2acc34786e70741 0x39c30686130466 0x3df42df85c30a62) (w 0x89c21984e31236 0x1f6c24a848f12c2 0x24cc53b85cd0752 0x1f6e0fb83a71eea)) (q (w 0x24ce43b85250ff5 0x2902474c8e90ebd 0xea46804a77984e 0x2f9623f8be49a07) (w 0x1d1c3aa84c50a7a 0x3c060c086c90d8a 0x204a7cdc12d00ce 0xf9c7cd87890ce6)))) (q (q (q (w 0xea411384e31e2e 0x18727cdc7db074e 0x5fa7cec0d101a6 0x3e7e29e875f0d9e) (w 0x4047cf84f31e85 0x146c2968da901ce 0x19c0a085131e8a 0x326453e89c70386)) (q (w 0x3e740968f9b091e 0x271e3ed8f750a96 0x89c2718f3b1e01 0x3c06258875c94fb) (w 0x123c289853707ae 0x170c2e685cf14fa 0x258403380650282 0x1f6c09683a70752))) (q (q (w 0x29f67ba89c703ee 0x126c241843d1451 0x14f42a08407079a 0x1d547378653098a) (w 0x1b2436288ef0e8e 0x28a630f8f3b0302 0x366c63b850f05cd 0x18dc5598f6b0426)) (q (w 0x325451482269567 0x3e7430c8b631566 0x34406580d3028a 0x7dc1d38a7d015e) (w 0x271c30087db025a 0x69c3dd47db9eea 0x3dfc42741a98352 0x6641d383a90f77)))))))))) (q (q (q (q (q (q (w 0x246c28a49c78fb6 0x21dc43785310866 0x664427866d0ce6 0x3e45bc4a29937a) (w 0x28a476184950562 0x3bdc0fb89c70752 0x3e041d387db137a 0x1f6e3ed83a7137a)) (q (w 0x32f21cec6350739 0x144a4e3c00d028e 0x112c5bd4a298862 0x15742fb4a7d87b6) (w 0x178c2fd4ab38ab6 0x10c40a3851696f3 0x247c13e896a997b 0x3dae2488a1a9e8b))) (q (q (w 0x17b2514ca291481 0x10cc2894f7584fa 0x2d9c28b4f7f9482 0x273401281f29f03) (w 0x3e6e2c785790846 0x25c2524ca491499 0x3e7e349861f06ce 0x3e861ed848b1481)) (q (w 0x35f27b6c1cb1ed9 0x3db27d1c1bf0392 0x32a44b34f6d838a 0x3e9e2c68b9c9f4b) (w 0x16342ba820b1a1d 0x103c2684d0f9b8a 0x4a416c80e49f53 0x66c3fc4fab8246)))) (q (q (q (w 0x28cc41c4fad8fbe 0x21b46e788389f5f 0xb401484d89f63 0x3ed60cc886e9f67) (w 0x237a710ce2104d5 0x14fa46fcde701d2 0x2b52513c46f144e 0x35c422f4fb78c66)) (q (w 0x11bc4ae81809f73 0x1ec622787b092bb 0x2f127ddc44905ce 0x78c1774fbd8b36) (w 0x33417a4fbf862a 0x29366f88a4c85eb 0x3f060c980e91bb1 0xca7e1c3ef14c5))) (q (q (w 0x3f162ac81d30ab6 0x18727e3c44f0bed 0x3f2626a8c91019a 0x48a7e5c97702fd) (w 0x2cca7e6c0db01f6 0xc6c34e4fcf8b9a 0x3f4e13e83b09fa3 0x11127eac62f1595)) (q (w 0x21c27ebc2b51276 0x313c1db49239246 0x3bd62368ef49fb3 0x3f6e3f6830f108d) (w 0x1f363e681e70f81 0x3f76146829319c5 0x3f7e07780f30271 0x3f861b3821f06c9))))) (q (q (q (q (w 0x289a7f1c9531a25 0xc4452a4fe5832e 0x3c062558f0094ab 0x3f9e45881e7108d) (w 0x9a24cfc99f1a25 0x15f43ad4fe984fa 0x3fb6089816e9fd7 0x3a44bbc9770305)) (q (w 0x29560f38a549fdf 0x1fac7f8c1e71fdd 0x17346864ff3915e 0x27ce10989f29feb) (w 0x17da784cd9b1e11 0x23746f24ff78b36 0x3fee1098ce09ff3 0x2fc2621c59b1885))) (q (q (w 0x1ea42624bf192f2 0x3ff6179893a8f53 0xd427ffc1e713dd 0x253c5f850018516) (w 0xb9c2fd50038c5e 0x25ec26550058ba2 0x40261f384caa00f 0x402e01680210845)) (q (w 0x40364458cdd1085 0x222a807c7b107bd 0x24e2808c83d1b9e 0x7744e45013920e) (w 0x39cc16d8648a02b 0x13c4393464995aa 0xb6c19f501789da 0x406e4aa8540a033)))) (q (q (q (w 0x67e0998f8d033d 0x199280ec44b07bd 0x6cc051501f8842 0x198c2cc8bfca043) (w 0xea415c4bfd8cca 0x11ea15cc6630606 0x26cc66b5023888e 0x2c865908178a04b)) (q (w 0xeda813ccb30b49 0x4cc0c04e179c2e 0x3fee1288ffaa053 0x27c2151c2a30305) (w 0x81a058c4a50162 0x2d4027824b002e 0x60c04780910302 0x7fc64e4017858a))) (q (q (w 0x9a405a8051003a 0x1ab40c1818104d6 0x1a8a027c2c50d9e 0x9a405a801d00a2) (w 0x23f40c1818104d6 0x176c67042078d8a 0x129624284d48497 0x2a2a4f8c63b15a9)) (q (w 0x2d5a64ecaf304ba 0x13c1da4b578412 0x292027c719076e 0x14ac24b502b86e2) (w 0x40aa295c5310a2a 0x3382815c11101c2 0xe5c1c98163143e 0x3c141478ce0943f)))))) (q (q (q (w 0x44408980df0146 0x40be1988ce0a05b 0x235c144828f0256 0x40b405280a302f2) (w 0x23dc4595031914a 0x190c59285c90af2 0xaec171861f0966 0x231c26e8c490286)) (q (w 0x338419889870256 0x9bc14a828f1182 0x59403e807b143e 0x40ba0b2c80702ba) (w 0x5941e38c49866e 0xc450f903100f6 0xa407e802f0046 0x21cc06581410ea6))) (w 0x59640387d30fde 0x2e7c20b8c6f0a09 0x8c07f80ab0256 0xa1f914a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,389328223537849340062758766730644623196177),(13,32156760615971851260916438935582164603535903358993),(25,1044962122311057576),(35,4888595568657767060404891605606545),(39,130869909619371662828126240),(44,626464157735231702525732356240),(45,6494024117452704669832),(48,129207784038539),(54,117660227911766),(63,62871706577759590912499848),(67,1179791),(68,544986136809275417),(80,12953460790),(88,16617236399593237087901235419493253126),(92,103375628089503363965288518),(96,75264635322574957832405161),(113,4908907690333666459953158031581330),(154,14351864159359312551942),(156,163425615864559321056148537350),(176,121508115734677),(178,4908739311747722504505887106990096),(179,62871116281940435107168392),(190,2066283061724913549334),(196,1134992876326101017),(207,2398342468350683357201),(210,85772108693537),(212,83572547919905),(222,194621209395299),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,16242262243),(245,10847144912192706764806),(249,100066833784966),(250,126456052383911),(251,1117024664419754118),(252,126456052375686),(256,1188999232510689289),(259,15238852613418789388320),(272,1139543212648169648),(274,264949393987766173110248816646),(275,117660630597718),(276,1080992565912535083),(277,1693488165703065656),(278,10994736881380184383498),(283,102266125508746),(284,128655344107691),(285,128654404575370),(291,212523165492200682788326650029407069528578917757329434),(292,4103505916690493054526937070523963172245274690),(293,76473487400254785128300658),(295,1085489020795486384),(301,193521630511136),(313,73753441132027985081565363),(321,123616834470152191827386402),(332,594274090083926924079702065292),(335,950361788171845811),(337,26391097901078),(338,11289920815357093109778),(346,837769598330101906),(347,1089971177462849682),(348,75263602214811197378969750),(349,1089973376620322962),(355,562998336295469085),(356,931043344219167655751412547668),(358,1121523314298642585),(360,9335174031210683580598),(362,139102986346675),(366,931043344219167655751412285492),(371,129206173704365),(378,102266997989527),(400,4908858160339018662918310913572880),(404,139104932995265),(424,9187564032779745624237),(428,9187577560622870315190),(437,128657223270486),(439,1134992872366907451),(440,1085492868750647441),(441,7084252354570109820987),(462,1139544310817661106),(481,1053940729431351434),(489,14794739153262386675778),(497,47833655017494),(500,1121528812594897041),(501,12027736550504451858438),(521,133606300901577),(534,1486246156249423882),(546,65288783476248604570755208),(550,12987588791863557406752),(556,130302598029450),(568,1085494517279621265),(576,8892294512816187121750),(577,1522279351851835410),(591,70126220910809327057813656),(594,118761685950614),(659,307039356319737415769300418588),(661,5132048857386321755947767816142988),(673,1139532213973860380),(675,130307833077937),(677,15705358563),(678,16242229475),(679,136355885244595),(682,307042076882487431396084695084),(696,8523418197380820164758),(704,2454431560583041301546289728946210),(705,282270278373146871828672757766),(707,13282160193960348811304),(708,13282196222757367775272),(709,59822521789457141373682874577469112358),(720,1117024664621465800),(721,1117024664621465768),(722,1080992019110232232),(723,74962293209726508034818248),(724,1117024664621220008),(741,35738154614801),(750,6241738779),(752,1080994218401956012),(753,1135037413930541228),(754,1135039063399170220),(762,76473708765689469635887285),(789,284361177655804617240852458975203838012993990346285090),(790,13724936101522781667380),(801,1135043461982863572),(802,9335169527061367193780),(803,1117027414004367540),(804,76171514204273961841918163),(805,1135043461982617780),(813,23689691162),(826,1751968432419323962),(831,133056612008000),(844,14351864145614343323654),(845,1135028616293875868),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,1508763056686546982),(852,3023169),(853,19260637222),(854,3547439),(855,3318025),(856,3350793),(857,3481873),(858,3514641),(859,3547409),(860,14499591230488700059682),(861,3350805),(862,3449113),(863,3547417),(864,19260588070),(865,3416349),(866,3383583),(870,963869287847886934),(871,3547423),(872,14647165183078376472610),(873,14794739135668052885538),(874,14499591248083033849922),(875,1783493629810917434),(876,1801508028320399418),(877,120956615057555),(878,3186983),(879,3186987),(881,1819522426829881402),(882,2398346971950981890080),(883,139104060121269),(885,3481903),(887,508963937866612774),(888,3186995),(890,9335147001364232749195),(891,3055923),(892,1589801458478759958),(893,1139544311555612853),(894,4464404830053416124454),(896,2810167),(897,3547447),(898,116560246309013),(899,132506721067057),(901,2515266397298923014271456770277404),(902,1035908187906162790),(908,3547457),(909,3187043),(910,282282369181081207639739269186),(911,1837536825339363386),(912,14647165200672710262850),(913,3187015),(914,14942313105852063088706),(915,15052993570294320398402),(916,3285347),(919,3187019),(922,3023183),(924,3481935),(925,3514703),(927,3187027),(929,626472924403067052013064569032),(930,3383639),(931,3449175),(933,3514711),(936,508966138500808736),(937,1089951383434608754),(941,508966138500841504),(942,1035946675981140168),(944,1080944184179867760),(945,702641815480746012),(948,2941281),(949,2941263),(950,3837386676579871416342),(957,3383659),(959,626472924403067048163498590353),(960,76473708765689471985008826),(963,7626978369070845925781767211909152),(964,1053922586415644778),(965,1139536064614637756),(969,62476231120297846563851675032787419202),(970,23092294582294),(971,136355885326525),(973,4464634533977927385120),(974,4316911943906366947368),(975,1616858794464968760),(978,5905793041),(979,47833453641753),(980,31435871780660690543067206),(981,299616552525258930575983132742),(982,1026919683100868776),(983,11806208973589243494429),(984,132505983885488),(986,3416445),(987,4464634531228745654297),(988,1441187618644819985),(989,133053793386560),(990,1094503917571096749),(991,133605831188693),(997,810742502202146832),(998,1035927979517337616),(1005,1117019163707097209),(1018,133605831123122),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1037,14315123807345938333762),(1038,62128312811546),(1040,43985431429146),(1042,40686628110362),(1044,9298244509318241714380),(1046,9335151511563212128460),(1048,123623216985055448724144157),(1050,1135006073687965820),(1065,1117010367815032890),(1100,1035926881885814886),(1126,13429788191944845393964),(1127,131954281414705),(1128,1504264404861640778),(1129,196819561537603),(1130,196819561537571),(1131,125359158403281),(1132,3383655),(1133,2941249),(1134,2629919),(1135,2398346975798601400345),(1136,121508719665298),(1137,24092475430),(1138,74962256293719262832951494),(1139,1117024659184681049),(1140,1589867979603378208),(1141,2941215),(1142,1292568830941724704),(1143,3449209),(1144,1540287703315832914),(1145,1445722008624889912),(1146,36574286156377732283760672),(1147,36574286196933771584536624),(1148,1094503917638443206),(1149,1026940026482163865),(1150,3383599),(1151,36574175471417936736157721),(1152,4464634531778367258656),(1153,193519952724033),(1154,13872496542763753201752),(1155,2892063),(1156,23689691158),(1157,115462748348618),(1158,36573843430029008950460454),(1159,3481959),(1160,1026940026280878283),(1161,1139544862318485724),(1162,13614057440758265421832),(1163,2515288693821595256373964144181282),(1164,1360143716006101034),(1165,76473524293741835720483018),(1166,1067447127514939440),(1167,1441214007528063008),(1168,188030850195478),(1169,8855301932278463569979),(1170,1040450275608043655),(1171,124523824041323385426673696),(1172,1094477525801844870),(1173,11437526296992653131814),(1174,118211527385238),(1175,126457864577158),(1176,26391097901082),(1177,1135012669683376192),(1178,33539064381472),(1179,157233854021657),(1180,19193585689),(1181,837771247731761298),(1182,139104596893867),(1183,1139543212648366288),(1184,76472675527300427052957836),(1185,1121523864993988761),(1186,1139547611231568050),(1187,1139543212648317130),(1188,21542207510),(1189,292766964349403158),(1190,851266649557827642),(1191,1121530463808848073),(1192,963850593868234838),(1193,3514721),(1194,2892097),(1195,176477790928928),(1196,43985431560234),(1197,3449143),(1198,50579682574353),(1199,86322065752122),(1200,74962367019223544285446278),(1201,1134987379708313724),(1202,594245071879327059109264850984),(1203,133605160050886),(1204,3394597262067920928800),(1205,21542338598),(1206,1139536612692541596),(1207,3383607),(1208,36574286084320138514333728),(1209,1400655221998616608),(1210,19647073926779507122053142),(1211,252231818252910614),(1212,16980418780),(1213,2810143),(1214,1292581477405999126),(1215,123617277192009961460531234),(1216,2547999),(1217,18438295717155610491568150),(1218,1292563332980850710),(1219,75263159357832243644145800),(1220,2810191),(1221,9150548936445525671993),(1222,139103523545288),(1223,1116992769119412278),(1224,1117010367546597430),(1225,2892119),(1226,3514655),(1227,1121530462063755417),(1228,16980418748),(1229,1139547611231617208),(1230,16309330098),(1231,166583595663392),(1232,118761685434515),(1233,1139547611231699122),(1234,1094504467595583658),(1235,292766964349452320),(1236,3383631),(1237,2892111),(1238,9298280537558256320614),(1239,9187528005075795230806),(1240,1139547611231748312),(1241,2744607),(1242,1139543210634641553),(1243,9187573055923462799573),(1244,396364600662294550),(1245,8966180598543021482163),(1246,12886179873),(1247,8929061886975671803965),(1248,13208413754460270542886),(1249,292764765326147606),(1250,7563885732483294199948),(1251,1089988771125354635),(1252,26390829465622),(1253,8892375605098747134086),(1254,132505111175335),(1255,9150670557827942449320),(1256,1035930179346415643),(1257,16711983288),(1258,132505715417264),(1259,3481969),(1260,129206173802669),(1261,10335445067),(1262,9335147005214604058805),(1263,972895731307823254),(1264,1116998273120780461),(1265,864792845160382608),(1266,68916704763853643288092822),(1267,1026938926702100680),(1268,36574286102342783025283097),(1269,65289669010057027776749704),(1270,1135037413930442924),(1271,247725470114955286),(1272,9335174030110903435477),(1273,76473745663680668939722921),(1274,1693419988129865753),(1275,455612715245090992391564951686),(1276,9150639008432972570679),(1277,292766964349485088),(1278,1441255788969918496),(1279,1116976274834137143),(1280,13872496542762075086873),(1281,1612345298024710199),(1282,1103514963975757970),(1283,129207784136843),(1284,11806461178466844016657),(1285,13872496541113814548536),(1286,1139543212648317098),(1287,1139536064144818376),(1288,118211057508499),(1289,1117027414004408500),(1290,1445686270402904086),(1291,19647258430258388293386262),(1292,4464359791307155259417),(1293,120960373448851),(1294,139104060407989),(1295,181105996794287982410673511461593042912465440386113650),(1296,1040432130444902538),(1297,7464719092241632526356994136080416),(1298,1085497268072218825),(1299,50582501195793),(1300,128657626120331),(1301,1693488158186602552),(1302,108208048433055081740124230),(1303,202317723664432),(1304,131951059542065),(1305,1116998270905163831),(1306,133605092835482),(1307,3449191),(1308,118211594215559),(1309,1026942225639637192),(1310,119311374590104),(1311,15906463915),(1312,128657626120396),(1313,7084401006900703273116),(1314,133605830877331),(1315,918845935957803149),(1316,5111783787408652626005326196048072),(1317,1085497268072161446),(1318,9187577558973267247304),(1319,1292595222710714416),(1320,58337054090517623562469515),(1321,1049464071731683532),(1322,127248408177052279909130295),(1323,9335137998015148269772),(1324,120960843423946),(1325,1585329197147226129),(1326,1099011914909311159),(1327,133605160050838),(1328,139103993176218),(1329,8412683683694915035271),(1330,1121530463271854264),(1331,133605831123098),(1332,1585317652208025625),(1333,1121530462063894697),(1334,136905573990569),(1335,118211594494102),(1336,596758433233301074223644999712),(1337,1080982122230399088),(1338,3247018815222586753046),(1339,76473708765689471917850834),(1340,14094540954),(1341,1139540462862344379),(1342,1090001416717254861),(1343,127007620407462),(1344,1099011915513651410),(1345,252231819058216982),(1346,11806479192865420607517),(1347,3247018815222586753049),(1348,1085497268072095913),(1349,1121528813870252208),(1350,188572150399008),(1351,3247018814125625311254),(1352,132505110650929),(1353,7626978365443625745080110658355225),(1354,157785824821280),(1355,48383880593434),(1356,1139531666299707580),(1357,1288061931168702486),(1358,139103993348301),(1359,129207784259723),(1360,194069171617862),(1361,396360752640344096),(1362,1292563883072307222),(1363,396360749821411350),(1364,134700644655253),(1365,3247018808625516986390),(1366,3247018808627060539418),(1367,1085494518957400233),(1368,193522167259168),(1369,16175112400),(1370,55616491349509745386070151),(1371,562998336295403549),(1372,118761685926023),(1373,134156727894231),(1374,202317723697200),(1375,15906521293),(1376,1288077325875019802),(1377,1094500067938238664),(1378,13208413754460270772294),(1379,8154411188485347344406),(1380,1121523315976634537),(1381,9187577560622870356153),(1382,1139532216122540118),(1383,1121529913046130869),(1384,8966176093294126874824),(1385,1044962122311319752),(1386,1121530463808970968),(1387,1139547611231781084),(1388,9335174031210750705864),(1389,3394592766715301666838),(1390,74961333870937287085711431),(1391,129207381934285),(1392,133604756594787),(1393,9298276039463033012434),(1394,4464634540574997348384),(1395,50582904193056),(1396,282280555201983913344918634514),(1397,1121530461929537689),(1398,115462278439051),(1399,1396163716999209010),(1400,139104530301141),(1401,1121528814205984976),(1402,1139544860908806301),(1403,11806425149669825052697),(1404,9298240006267967611082),(1405,76171292834334579537576138),(1406,118761685827607),(1407,2434166482744992868098160277864488),(1408,8357145114802306061043868258205728),(1409,849303339624973870246088081440),(1410,2271889873848535090615370251567138),(1411,710650428004830577800832614425),(1412,626472924366164552817562976456),(1413,14765604891),(1414,14764564507),(1415,9335174027361922941128),(1416,14764630091),(1417,9187564043226314358984),(1418,34155991687204313848217632),(1419,1139543212648267957),(1420,9335169527061367455956),(1421,118211594018951),(1422,3394597262067920928797),(1423,931039717331005828323848421448),(1424,626466576029664847147148935308),(1425,70427898814747242860322966),(1426,9335169527061367455961),(1427,139102315061402),(1428,1085494518957547718),(1429,1085494518957662409),(1430,9187573052624927908041),(1431,8966203116541158547657),(1432,132506990485703),(1433,132506990485680),(1434,74054676273597726984421512),(1435,1085481872358776937),(1436,623996742166823858302160109778),(1437,1094504467595583690),(1438,1139544311555875029),(1439,1044962120432017577),(1440,1139544311555596466),(1441,1139543212782485714),(1442,129207381745803),(1443,129207381500043),(1444,1094503917638443079),(1445,132506923581645),(1446,8412584596254762442891),(1447,968389381894381703),(1448,1040449725516685447),(1449,62871706699349633019265160),(1450,118761685434439),(1451,297137347494716231541116469282),(1452,176477790994464),(1453,139103993176251),(1454,8892371093253520957623),(1455,103916332474506),(1456,1094492920508293259),(1457,7748497304351115518041),(1458,127008761258150),(1459,1139540462862295195),(1460,128656484958379),(1461,130307833028779),(1462,1040450275608019079),(1463,9335137998014275797193),(1464,414375148330893334),(1465,1139543212648243401),(1466,11437508310082001494038),(1467,1950157048700657686),(1468,76171219020328988810018988),(1469,1089992070465749194),(1470,76171182131347189529133243),(1471,14765211723),(1472,1053963272775221386),(1473,8929278094948869767372),(1474,1090003616613032137),(1475,9335137998015349522633),(1476,534854176828936409132123234440),(1477,125359158263965),(1478,36271648796553706417479720),(1479,1139544862318362829),(1480,1121523866068074712),(1481,1085497268072161425),(1482,1121521666105204940),(1483,102266125508763),(1484,8670987640872774353051),(1485,1040450275608289415),(1486,1044962122311344342),(1487,1121521666105114777),(1488,76171514204269013838307544),(1489,623997044361412295409798979800),(1490,9298280542513911234761),(1491,76473229087281614337671356),(1492,1121523865061171353),(1493,133605428011155),(1494,1121528813870399704),(1495,1139540462862344349),(1496,1139547610493149365),(1497,1139539913106481325),(1498,1139547609687875765),(1499,1062978719843852475),(1500,47834125090841),(1501,1080994218401956011),(1502,127008761233513),(1503,134706416558269),(1504,1139540462862180509),(1505,1139539913106366621),(1506,1121523865061089449),(1507,9335174030111171870889),(1508,65288746528717261354746001),(1509,1103514961828012178),(1510,9150404801458388541468),(1511,62128312811542),(1512,9187573055923731357912),(1513,8892393620597372199057),(1514,139104597278893),(1515,128655745876027),(1516,1121528814071783651),(1517,1288059731944095769),(1518,9335174031210213744855),(1519,515041091276016255618669183112),(1520,27716616262),(1521,1026935627563204762),(1522,13556752467),(1523,1121529911972421813),(1524,23690084422),(1525,53199119357155448965939336),(1526,136904768684089),(1527,1139544862318100653),(1528,76473745663681218024734920),(1529,76473745663681218561597640),(1530,20771641895413779856041442210100871202),(1531,1612380482799722566),(1532,1058470170803519626),(1533,9335174029561080512725),(1534,75264524628593670587252920),(1535,111611974123661),(1536,1026931779137937562),(1537,9335169526511544508630),(1538,64383048328715367900954771),(1539,157236001693728),(1540,1139543212648366161),(1541,100066833784975),(1542,1657452767856173164),(1543,1026942225639629000),(1544,120960373383315),(1545,1094493471136735379),(1546,1121529913046376658),(1547,193528878473248),(1548,1085495067505270953),(1549,136354006221005),(1550,1117020815256895700),(1551,851282596369686674),(1552,1139544311555858619),(1553,4169432583403485921312),(1554,62128313155616),(1555,9335169527061703000269),(1556,1121523865060974745),(1557,1121523315305160857),(1558,5030644245775963120674594247737542),(1559,127558852329543),(1560,13577348635934461657136),(1561,58337349238422802915295372),(1562,1139547609419415733),(1563,76473745668182069678473425),(1564,252231819058216985),(1565,1139544311153000629),(1566,1139544312226742453),(1567,1085495068377874637),(1568,72846340947973834312122568),(1569,1121528812863496361),(1570,76473745654662473696542925),(1571,73753441172575774621614166),(1572,8929093428119875035250),(1573,869296444452053046),(1574,116009685147786),(1575,1116992773347090489),(1576,1094503917571096746),(1577,102266796220470),(1578,21542338602),(1579,15089733922307694616582),(1580,11806479223652350337056),(1581,14315123796898967068706),(1582,14905419607257672720418),(1583,819754099772031030),(1584,123617129618052973334986786),(1585,133605831155925),(1586,1094503917571219669),(1587,7416487435122425118868),(1588,188572150399041),(1589,14765605011),(1590,396364600662294553),(1592,193528878268448),(1593,1540279456911474743),(1594,76472675500278829288685715),(1595,139102986313901),(1596,129207784546474),(1597,73450914551760238665187532),(1598,73450582312183234219262006),(1599,1121529913046163637),(1600,1139543210836074669),(1601,9335169527061300076717),(1602,1139536064144801946),(1603,972895730300936330),(1604,114912589840528),(1605,8523422700980447428758),(1606,98416425255046),(1607,1094498968695120058),(1608,8966135548799832473746),(1609,1035946125889290383),(1610,1035946125889290374),(1611,1035946124077326470),(1612,133605831139506),(1613,133605831139509),(1614,1121528813870252205),(1615,8966135551548611543186),(1616,1040455772025569414),(1617,1040450824424702118),(1618,1026938926634582166),(1619,3209985700644520198170),(1620,8523422700980582056135),(1621,255045873673483131460744527882),(1622,1080966174814453809),(1623,15369437304),(1624,11031603344631304355874),(1625,128107534688406),(1626,8194885791725961331992154069024800),(1627,1058470171004715162),(1628,1040455773099180175),(1629,1040450275608436886),(1630,120960037904523),(1631,1089992620221554834),(1632,9335147001364501561498),(1633,139102516641946),(1634,1121528813870399654),(1635,1121528814205796553),(1636,138554572750960),(1637,138551350526011),(1638,12886081569),(1639,138548129259536),(1640,1080966175620202523),(1641,1585335794216992797),(1642,1085496717980573866),(1643,22415286346),(1644,7674710322558048206881),(1645,183625354764362),(1646,391843957598208032),(1647,12323506031599903498314),(1648,1089970077414260850),(1649,837768498281513018),(1650,1121514518809747640),(1651,864790096045736000),(1652,9298244509318241452204),(1653,62871559003796005113151628),(1654,1040455773099180166),(1655,1094503917571063974),(1656,1035945574924869696),(1657,1094503917638443174),(1658,1860043827621675046),(1659,65289410570967669760229511),(1660,1139539913509019818),(1661,1139543212648366256),(1662,8966153565944704819334),(1663,128656954572938),(1664,16242262202),(1665,16242262199),(1666,1139547611231781052),(1667,435806883542358030672054009992),(1668,9335151511563211866284),(1669,7969961829223346929810),(1670,1139540463399272636),(1671,76171514199766513923932342),(1672,14295900304),(1673,193521630543904),(1674,13577348635934797389872),(1675,13577348635934797389889),(1676,1085494518957547689),(1677,65289410570967669760229521),(1678,65289410719586457463455889),(1679,3247018815225808371782),(1680,9335174025712857022685),(1681,869298093518282912),(1682,1121528814205984944),(1683,914332989407846546),(1684,1139547610761617589),(1685,1139544861445783740),(1686,1139544862318485692),(1687,16242262141),(1688,1612345298024849463),(1689,120960373448861),(1690,1139544860908757149),(1691,1094503917571219657),(1692,1860035030454779959),(1693,9187577560622870315189),(1694,911230263721065209847884415008),(1695,9150639020532969963609),(1696,1117024664621293736),(1697,136353804386393),(1698,1049465171511795922),(1699,1053959970750283865),(1700,1116998266677551168),(1701,22414934033),(1702,3800425643785635577926),(1703,136904567341208),(1704,10335526995),(1705,1139544311152943261),(1706,138548935098401),(1707,133053121257526),(1708,9298276039463032750258),(1709,1139539913106628796),(1710,463919145969516569),(1711,102265051635847),(1712,129758144340138),(1713,132506923409578),(1714,131953609809974),(1715,1044962118284271751),(1716,50583440719894),(1717,121501940711446),(1718,117571983898560719302574086),(1719,106394770104804031305351197),(1720,138548129792081),(1721,1612345848116207671),(1722,16175112368),(1723,1135033558256771143),(1724,9187573052623585460403),(1725,157787502739504),(1726,9150666051479267508390),(1727,9298276032309361516649),(1728,1062978719843827884),(1729,1121515067961442473),(1730,117659959230487),(1731,1121523863249158325),(1732,9298240006267967209642),(1733,9150675058121249792105),(1734,1116991675178483832),(1735,1053967120931905690),(1736,139104597016733),(1737,9150688575523980214422),(1738,819740354534367366),(1739,9335137998014611202235),(1740,9335169527061702738093),(1741,124806650757288),(1742,1026919682631073959),(1743,931005871798895159290219675704),(1744,133605160050823),(1745,15089733908563463725062),(1746,120959836577949),(1747,129206710657163),(1748,8412710711340798935190),(1749,9150553451042148909206),(1750,1135043455740772441),(1751,136903225057464),(1752,120956614992011),(1753,122407429003676895716900930),(1754,183625354764368),(1755,1121521114201645228),(1756,133605092581515),(1757,1053941280395296874),(1758,1026919682631098536),(1759,5132066196407472442726687203328169),(1760,837768498281513075),(1761,963872585039691799),(1762,9187564043226314096808),(1763,1139547611231748280),(1764,1116994972370542650),(1765,2744631),(1766,1139544861982597307),(1767,463901001410412566),(1768,1117019163639873575),(1769,1094500068206264470),(1770,133605092892873),(1771,133606300901530),(1772,62128581246998),(1773,1396163716999208998),(1774,1288061932712206361),(1775,1139544311555645621),(1776,1139539913509134509),(1777,35737886179345),(1778,1441214007528095776),(1779,1441187618913443865),(1780,968367938397724810),(1781,1121523315305357481),(1782,8892389092256384262289),(1783,1049431081818857606),(1784,16711983320),(1785,14942425704639981224002),(1786,9335137999114659856584),(1787,15053106169082238533698),(1788,111063225049181),(1789,49519706133885707933737775932218081319),(1790,7896048723000072126550),(1791,8523422707027896008870),(1792,166033168457776),(1793,133605428256915),(1794,8560329705972183736487),(1795,14351864157160289263626),(1796,1121530463808970936),(1797,13872514559910437388341),(1798,1121529912375124149),(1799,16107307089),(1800,8412710679451136041097),(1801,138550679789622),(1802,9335137998015349260457),(1803,626454483561248791036602744864),(1804,9187577548526832779416),(1805,1085495067505139857),(1806,64684246671374755394920582),(1807,8412670170694258139277),(1808,1360214646317441072),(1809,9335137994166387581104),(1810,1085496717980688557),(1811,1860019085119848470),(1812,157236001505305),(1813,1117025762857664601),(1814,9187577559522083152025),(1815,133055269781590),(1816,1396207697464320050),(1817,76473745663674071266033817),(1818,1139547611231649980),(1819,9335174030110232223920),(1820,1121530462130839705),(1821,1139547609419391129),(1822,1090003058869936177),(1823,1121528814205984849),(1824,75263602025642968384438417),(1825,1080963973643952151),(1826,1139543210835968173),(1827,8194885798074592952549514999496733),(1828,9335174031210683621558),(1829,8892357563211104788625),(1830,9335169524304802873450),(1831,15369650290),(1832,292766963946749969),(1833,9150404794861318774800),(1834,96723215973965195295293472),(1835,1067464723661152394),(1836,202317723697217),(1837,16242262245),(1838,508966137695313952),(1839,9298239962829606625341),(1840,508957339790278688),(1841,133055269281878),(1842,126456722931745),(1843,2515266397298923036788905084207132),(1844,15052993575241854238749),(1845,117270269065093763763339330),(1846,468430990793375782),(1847,206716307021912),(1848,1085497268139008167),(1849,1121528813870317752),(1850,75264155639664602150125704),(1851,309521583258879161472656015392),(1852,37783396393906147640672288),(1853,76472675437228434505547921),(1854,53198971783200660266270860),(1855,96723363809133160428929056),(1856,163425616196627736531044548614),(1857,1089956880120168541),(1858,55617266144289887205113992),(1859,76472675473257231524511897),(1860,307044494512765727371872976924),(1861,12027736550505055838214),(1862,1085494517749383337),(1863,2028404388097426657390964892688394),(1864,9335174031210683146397),(1865,62870046285209169762017416),(1866,22414966801),(1867,55616823422429918951276689),(1868,12987588791863825842208),(1869,194070983606320),(1870,85771571175457),(1871,8634098644228005576842),(1872,1121529912375025817),(1873,227056064061520),(1874,138554573144176),(1875,13872496536164938293303),(1876,8154420235271450837128),(1877,13097638688034136662050),(1878,564566249851307184059699069068),(1879,64684505060910222651138134),(1880,74960116241692341310070841),(1881,810742502202245148),(1882,1121530463137374361),(1883,1139514620849135674),(1884,1080962878159519856),(1885,4464621029226292314160),(1886,1139544860908814445),(1887,41210449345230768672792641907717226632),(1888,1121529913448792245),(1889,864771402066083873),(1890,105565599457344),(1891,105565599539264),(1892,1026919682966642856),(1893,102265050841121),(1894,1053944579467083944),(1895,133056612188246),(1896,1139543762806513837),(1897,16913416426),(1898,1139535513248047272),(1899,1139539361538744488),(1900,136355146842232),(1901,10470162465),(1902,9335151511563211907253),(1903,15704998013),(1904,16912957547),(1905,128655344189494),(1906,157234122432534),(1907,1135009372759752872),(1908,16913416251),(1909,16913416378),(1910,8855274910682846732315),(1911,1090003616747274445),(1912,1058457524204880006),(1913,76473745668169972097417368),(1914,1080969473886396449),(1915,12886147105),(1916,10470228001),(1917,1080990361923018823),(1918,4612212987966664343584),(1919,1135043456009175133),(1920,1035949424760234184),(1921,10201727009),(1922,869295894763380881),(1923,73147133381172415805235314),(1924,76473745663674068514472104),(1925,76473745663674071198998696),(1926,626472924476808980763803721880),(1927,131953878499435),(1928,131957100331120),(1929,9335137998015013798060),(1930,16913350842),(1931,128658297012326),(1932,9298276039463033053394),(1933,75264524430413293931511944),(1934,1117012018358452376),(1935,133050571571281),(1936,8117288054694580748349),(1937,1058470170803527819),(1938,66498041368780108440174737),(1939,1080994214576455824),(1940,6936696433976766767243),(1941,1135006073687965811),(1942,138552827338838),(1943,163425616196627736531044589574),(1944,1080981568514555993),(1945,963872585039945786),(1946,8929278091646307811466),(1947,1067478468093370536),(1948,128654740119690),(1949,1135033562417520711),(1950,102264246001680),(1951,133053390389264),(1952,133053390454808),(1953,128655343943704),(1954,508942495779176480),(1955,233653133828176),(1956,7121271974300937879709),(1957,8560307172581151916090),(1958,193521630511121),(1959,1135024762164027481),(1960,138554572169328),(1961,138555109081203),(1962,118761684787223),(1963,133605428486346),(1964,1089973376486047912),(1965,133056343523430),(1966,131953878524016),(1967,133057014612080),(1968,1117024663345430617),(1969,136351925076083),(1970,136355683713144),(1971,55616380669045303128760456),(1972,7121289990348245041297),(1973,120960708993171),(1974,9298240006262598221958),(1975,138551351525440),(1976,118761685704851),(1977,183626025984087),(1978,1657386792527921217),(1979,864793393237540897),(1980,1080966725309087856),(1981,544997679466487830),(1982,7453178208505624264726),(1983,120960373588107),(1984,1139540462862418107),(1985,9335137998015013822650),(1986,133056612319334),(1987,55616380669045303061651592),(1988,138554707198038),(1989,27716223002),(1990,21542207514),(1991,292766964349403162),(1992,133056611680280),(1993,106697001775934349064724562),(1994,19194372128),(1995,463919145969926218),(1996,914287355111333970),(1997,72846304000435343800713398),(1998,133605830647955),(1999,5132056291677862923232846442594336),(2000,133606368051413),(2001,74962256293718157952106630),(2002,73450766964290252902662348),(2003,9187564043226314383574),(2004,972895731106586825),(2005,534854175943384603354314457224),(2006,6862891440529069260833),(2007,9150449851754151936057),(2008,69520318997255801788432406),(2009,118761685377159),(2010,128655746220065),(2011,9187573055923462799541),(2012,1504340823671537738),(2013,1085496717645291693),(2014,1121528812863414441),(2015,11437526317883373985814),(2016,62128581435417),(2017,8412683683695116361863),(2018,15504023734),(2019,1085497268139434189),(2020,73450582442805770187129014),(2021,2066283055127843782678),(2022,65289927079803932852248712),(2023,1139543212648112304),(2024,960678044181140015910979174434),(2025,1441214007528095800),(2026,9335174031210683621561),(2027,4381461043096104420541146531512456),(2028,96723215973969593341706272),(2029,8855256894083166642233),(2030,8892168412026620747834),(2031,163425616639349594300073828362),(2032,842270997188419627),(2033,235852828213280),(2034,6174621713),(2035,1080990366620844071),(2036,166033839628330),(2037,1049400842832805920),(2038,465521373494125413362618785932),(2039,252231818252910617),(2040,463901551635988505),(2041,70730646634335134349189152),(2042,9335137998015148130492),(2043,1121528814205796521),(2044,1292595219824869408),(2045,8929057396574412693618),(2046,102266997989522),(2047,463901001544712214),(2048,9187564032779745763501),(2049,76473745663681218024767700),(2050,1085496716772851885),(2051,1292580927314640918),(2052,1540287703248683030),(2053,8560262142083443318919),(2054,69521130654015936266649632),(2055,8892357585753307938992),(2056,69521130654007139636609046),(2057,23689879577),(2058,91812442406934),(2059,15052993573043099418649),(2060,9039769388963176186008),(2061,176477522493472),(2062,1067478470241116360),(2063,1121515067961442441),(2064,475422173577717847109814812808),(2065,131955422748872),(2066,19261169738),(2067,8855486620552029077654),(2068,157234122457117),(2069,40047618158598491807209221849269518476),(2070,329425402050441039731567489663054241693810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c36dc6db0ea5 0x1c41e3816902da 0x287e03d8c4900fa 0xb8c06683a50575) (w 0x3c9425885310c86 0xe4c4c38445074e 0xa3c04e8ce101be 0x1ec03e8c49143e)) (q (w 0xa3c73e4a1f900e 0x5bc1cb839319c2 0x287e4038a1f205a 0x31be0b888d70255) (w 0x30c4708db10ea5 0xa445280ad18de 0x15c0b686da8187 0xe4c67080430186))) (q (q (w 0x30e6248029078e 0xa3c67080df1865 0x3c1204ac0c3012a 0x25403d83971fda) (w 0x1f4c4038165143e 0x64c0cb818f0fde 0x2560cc8873030e 0xf7c496852b1dd5)) (q (w 0x36c056844f074a 0x5d40b784b70232 0xa2403d83971e0a 0x24445f140c3914a) (w 0x10c09480ad082e 0x38406f8ce1051e 0x5b60618c49114a 0x4840b780431e0d)))) (q (q (q (w 0x5b60618c4902da 0x37c0b48f6919c1 0x3d24670444f9892 0x113c0908043013a) (w 0x201c0618c4902da 0x61c0cb818f0fa6 0x30e04a819910e6 0x5741e3809d0241)) (q (w 0x79c486416d82c6 0x138c4598d8b07ce 0xb401588910af2 0x17c6a087531f66) (w 0x36c08e80a3015a 0x231c46083050232 0x48c46b80ac889f 0x22940bc8e110a57))) (q (q (w 0x113c1b880ac8db7 0xcec36d811901c2 0xa2403d83971e0a 0xe9c42488a5039e) (w 0x57c74b8ce0889f 0x5e236dcc490726 0x338406f81211c22 0x5b436d83c7051e)) (q (w 0x1f4c403844f1892 0x61c4528197031e 0x30c04a819910e6 0x2540c987ee812b) (w 0x30e6998eea812b 0x2b2227c4510b85 0x1f408dc1710236 0x287e61288c08db7))))) (q (q (q (q (w 0x34cc2128d011226 0x137404a88a5141e 0x12a406184b307ae 0x229406480e29867) (w 0x31be236901a81c7 0x34042178a57143d 0x109426e8095114a 0x95472b8692943f)) (q (w 0x354064836502ee 0xe446998143092e 0x230212acc33143e 0x16ec50fcc250bee) (w 0x287a6a0c42506ca 0x3dc4e44a1f884a 0x21240f3826f1b17 0x34641d488b30bfa))) (q (q (w 0x338450f85e50b6e 0x10746a0838d0712 0x144421780d507be 0x30c7758ed3092e) (w 0x244426e809504aa 0x30e4488c33114a 0x1e1a12ac6cf0305 0x1b2436288ef0e1e)) (q (w 0x287e3878b008f0f 0xedc13789d51c79 0x10f47444b01812a 0x254c32b85410a7a) (w 0x2c04389871711de 0x25444088a3063e 0x231c33b84dd0296 0x1fbc61983df07f6)))) (q (q (q (w 0x2294592844b11f6 0x1b3c49c4b018186 0xc5c32b87a31b63 0xe9c34888490c3e) (w 0x1fbc58088730736 0x231c592844b11f6 0x2c0606184dd114a 0x1a4c1c8842f1a01)) (q (w 0x22945808b950896 0xea44244b018186 0xa743f7831f1872 0x38461d28872964b) (w 0x137404a8d41164a 0x22941ef841d1222 0xc7c73b8088964b 0x2c941b3838510e6))) (q (q (w 0x23ec5ca87ef118e 0x3bac7698143085e 0x22940618b011192 0x30e61984dd012a) (w 0x247a580cda51dd5 0x230418f8b2598de 0x229447d8a570fde 0x399c1da4d4189ba)) (q (w 0x1bac387826b076e 0x60449886cb0d8a 0x30c6d24e3d84fa 0x399e0748bce9caf) (w 0x23043f783a71092 0x1a4c2e985cd11f6 0x137404a88a50736 0x395c5bd8d011602)))))) (q (q (q (q (q (w 0x231a73bcc330186 0x35064528b951a82 0x8dc6a085d30b85 0x39dc4398bc31a02) (w 0x2c0472b8d0116f6 0x30e04a8c330186 0x5dc1b282d301c5 0x3694254805d00d2)) (q (w 0x4fc1c88cbd1a66 0x30c5a38ed31a02 0x87c58589308187 0x2542d688bb0b86) (w 0x1c7a071c5c9084a 0x9a40c085b3069e 0x1e0c35686cf040e 0x220407185ef0f1a))) (q (q (w 0x38e22f80951056 0x16b62368be90a81 0xed472c83671d79 0x1d7c3ac871913ae) (w 0x254236827d0a82 0x18b437b82a49603 0x12cc26e8b008c5b 0xf6c52046f78962)) (q (w 0x1bdc46089130952 0x379237bc4b30962 0x1436b4b0186fa 0x2d40988133003e) (w 0x1b3c4d4818108c2 0x344c236875f0eaa 0x19d633a881a8daf 0x25441588810dad)))) (q (q (q (w 0x37642d586770a36 0x376a36bc51b012a 0x9a2585c6c912b6 0x7f44bf4be984fe) (w 0x118a619c3b70766 0x1f6c43a49899312 0x1cd639a845e9a83 0x1dfa72bd0070309)) (q (w 0x964711477f88f2 0x96412f80ac9cef 0xcf419a8dbc9cfb 0x3a5e19a86669d13) (w 0x271e11d8069138d 0x3af63f080ed1071 0x38a2783cc4f1f5d 0x4b453a4f258322))) (q (q (w 0x2afc28b8f4988fe 0x3940914f698896 0x3fb66a2865e9f5f 0x1974211501b95aa) (w 0x40b65988d0c8cbb 0x2082817c4ad1225 0x144c6428425025a 0x8e64e38238a063)) (q (w 0x1ce42658b1108c5 0x3dc36486cb0e8e 0x4b441249c7980e 0x144c64284251623) (w 0x1d0e2e68742a067 0x38725e0c5db1781 0x8740958129005e 0xa4c19e80431286))))) (q (q (q (q (w 0x76a70ec59b1f7a 0x166c4d88ac9178e 0x40d628d853e9f7b 0x25d6074819112e9) (w 0x237a81bc4e51ef9 0x9f458a48df8322 0x2b4c2078572962b 0x2b4e34585c28ae7)) (q (w 0x1cec0c284c308c5 0x4b42128be28987 0x1b3c4d4818108be 0x66429f875f0eaa) (w 0x1b281cc4651112 0x219c1d2903b874e 0x40ec113503d8332 0x2b281fc1432077))) (q (q (w 0x48a820c88f0902 0x2b4055815d0052 0xe34757415d8072 0x410e0a1806c9d5f) (w 0xa9204bc0971d59 0x1c2c34e86f10cd2 0x1c3c1d982c1048a 0x270c08486c5015e)) (q (w 0x39c01481831506 0x221c0958123060a 0xd0c41e903d1032 0xe9443381fb0296) (w 0x37e47304ead80da 0x84c0568371111e 0x4a40388063060a 0x40f444481090392)))) (q (q (q (w 0x38403683a510ce 0x6ac0218ead01b6 0x2b42118e1e9bf3 0x6040778e809c3f) (w 0x23f413486c50306 0xdc4447827d124e 0x8644498e1f08ca 0xb4094833d0426)) (q (w 0x3846fc80150052 0x222443c88191d5a 0x52c1a1883d207a 0xe9443380430356) (w 0x81c3934df980da 0xedc32b870f0946 0x1b6c5cf88931316 0x119c28d888f0902))) (q (q (w 0x14f4232846b08da 0x13c3af87a30a82 0x222443c8819110e 0x219c0e881ab207a) (w 0x1374821806d074a 0x48407085048db7 0x17f270fc219083a 0x387c10e811d012e)) (q (w 0x3c6a740c0430356 0x9f44478e81067a 0xa401586db04de 0xe9443380431112) (w 0x2b2740d04300da 0xdc223bc07d08ee 0x25e0d5809701c2 0x39c756c2550f45))))))) (q (q (q (q (q (q (w 0x17f42be8e1f0cb2 0x2e7c449898b012e 0x6ac81e888908ee 0x410c03683a50086) (w 0x31d204bcdf909ba 0x1d7c44a853d0a36 0x195c13e804f1dfa 0x40f443c8819110e)) (q (w 0xd9c28d817298eb 0x1c644a983b30a7a 0x262c63a87a30f42 0x7245cf80db1126) (w 0x40f4444805700fa 0x1b41d288670356 0x37e474084dd2086 0x379263ac097111e))) (q (q (w 0x5d43af83670e32 0x2b423288d71206 0x222404b888f18ea 0x219c02181ab207a) (w 0x1374821806d074a 0x9bc36d40979bf2 0x96a04bcdf9012e 0x13c3af46dba07a)) (q (w 0x206444386db18eb 0xe94433903d10f2 0x262a36dc26f00da 0x219c81e891f0cca) (w 0x17c4182857d1bf3 0x219c81e827d123e 0x1d644eb875f0e32 0xe9443384651206)))) (q (q (q (w 0x3c841d94e1f80da 0x2e7c1ef898b01c2 0x1c6470f88d7082e 0x119403e89030ebe) (w 0x222436d80ab0146 0x219c02181ab207a 0x25c821806d074a 0x5cc4c589fc8db7)) (q (w 0x40f444488d7173e 0x3e5409149fd90ce 0x1d7c38c86cf13fa 0x11941b8890301c2) (w 0x223c24084770156 0x6ac81e88890db6 0xe94433804303a2 0x1b6e04b904300da))) (q (q (w 0x5cc28d89090a7d 0x25244fec3b306ce 0x84c07380ab08ca 0x40f40958123060a) (w 0xe9443380430356 0x137404b904300da 0x103c01a4e1f8db6 0x1c403e81c907be)) (q (w 0x44c109820d0146 0x36c07080430356 0x87403e8a529d03 0x25246fc4a538146) (w 0x4240178a53042e 0x223c740812901ce 0x6ac81e888906e2 0x25c021806d074a))))) (q (q (q (q (w 0x36c07086db09ba 0xc42114a539c3e 0x1f409481c907be 0x294109821700e2) (w 0x38406d8a530156 0x25c36d84dd1c3e 0x25e02181ab1112 0x4a436dc3051cc1)) (q (w 0x2941b888d7111e 0x219c22483df008a 0x42411783a500d6 0x38406d851b12a2) (w 0x222403d816f02ea 0x1b404b8eaf207a 0x2aa529c1ab207e 0x137446b853d11d2))) (q (q (w 0x11e481c48e98a36 0x9bc13e80ab111e 0x23a409180e71386 0x40f444489871316) (w 0x219c0b984570a36 0x1b3406f816f074a 0x25c75781ab207e 0x35a6fcca5300da)) (q (w 0x12d425582e3022e 0xaa46fc804507be 0x5bc22b807112a2 0x294c36680df02e6) (w 0x1b404b8eaf1112 0x27f206bc1ab207e 0x27f629f875f0e32 0x1194055826f1385)))) (q (q (q (w 0xc14198886713fa 0x1b3428d80e7207a 0x5cc06b803900f6 0x3abc0d5903f02de) (w 0x23a24fec06d012e 0x11141d288671316 0x1ec366898713fa 0x22240b9816f08ae)) (q (w 0x1b404b8eaf207a 0x35c01c81ab207e 0x146c6ec888e93fb 0x1b3403d81752056) (w 0x222407389fd01be 0x1b404b8eaf207a 0x219a4fec1ab207e 0xa24094888f0db6))) (q (q (w 0x28c28d88d706e2 0x1b3403d8175014a 0x40f444480e101be 0x23a443346db8356) (w 0x1ec18286cd0662 0x5cc0b781210246 0x35c01c89fd0db6 0x25c757903d1112)) (q (w 0x35e0d5903f00da 0x1bc433b8f2d0549 0x9140fe869d0e16 0xedc1d982ed05de) (w 0xaf44c388671316 0x1ec04986cd074a 0x1c3c0b9816f08ae 0x1b1405780db12b6)))))) (q (q (q (q (q (w 0x60c6fe81090d92 0x206444380e70052 0x52c1a1883d207a 0x1b404b8eaf0356) (w 0x19ec38546db81ae 0xecc32c8245040a 0x1d5c38c88ef076e 0x219c29e879b0ebe)) (q (w 0xcc426e83051126 0x48c09082bd130e 0x115c03d80930d9a 0x221c0b9816f0a36) (w 0x52c1a1903d1032 0x1b404b8eaf0356 0x4102049c6db01ae 0x223a22bc46508da))) (q (q (w 0x9bc13e80ad06e2 0x115c29f875f009e 0x21e440c88870072 0x60236dd03d1112) (w 0x1d7c36781831fbe 0x40f443c88190a7e 0x23a60368343107a 0x223c04c8045201d)) (q (w 0x134474846d08ae 0xe9443386db12a2 0x1b3403d81750a36 0x24c07080db01be) (w 0x25c75780d72086 0x1b4444814b0356 0x25e25b80e48127 0x1b143878cb51295)))) (q (q (q (w 0x105c7d740998306 0xb5c6c340d787ae 0x1b6e04987e488af 0x1502474c0930ff9) (w 0x140426e87e52026 0x1f242328371136e 0x40f4137827b1516 0xccc76049519112)) (q (w 0xe041c186cc93fb 0xe0e5ce8ac88703 0x294e32f90190cc9 0x2b2613e8c55123d) (w 0x3cc2318e8b08bd 0x81c0c185b30e5a 0x26a4362827d1592 0x7e262ac91f0e1e))) (q (q (w 0x9f44ba4cb58056 0x361e5cf899a92eb 0x6046fcc1311c0d 0x40f443c88192022) (w 0x1ff41bc869d107a 0x1bb43f289950126 0x269c187830d060e 0x219c13e8f4504d6)) (q (w 0x158481e8819110e 0x1b41d2883d03ce 0x269c23a80169bfb 0x1b41d288671e8a) (w 0x40f443c8819110e 0x9ac37689950d6a 0x79c6fe87c904fe 0xe940364017907a))))) (q (q (q (q (w 0x1ff418786da9bfb 0x387e18789c28db7 0x20f481e87e51b0a 0x37f4433827d1d03) (w 0x299c65b8dfe9d17 0x9a409681dd043e 0x22342a4818104d6 0x1c3c33586c511fa)) (q (w 0x3a2c04987fd1602 0x222c444903d1cc6 0x37f4433827d002e 0x2c0681e8c16802f) (w 0x335c2e484251f01 0x1d7c3c68b011cb2 0x2064443804f0e7a 0x219c13e903d10f2))) (q (q (w 0x1b400b88951bfa 0x2c0606a82b6802f 0x146c6ffc4750a7d 0x5c027875f0f92) (w 0x9f440c8879110e 0x398e6fe903d10ce 0x1b140798da30301 0xe4449385cb0ffa)) (q (w 0x1d3c34984f506ce 0x102c1e98727112a 0x127422185c90cfa 0x11d46ff85ef0be2) (w 0x1e340858e631e9a 0x1f240278e810ebe 0x37f4433827d002e 0x21e440c888700da)))) (q (q (q (w 0x219a00bc83d207a 0x36144bb44f5874a 0x19523a7c83d207a 0x243c3cc856717ea) (w 0x3422493c6ff12de 0x19125fac1d50c7a 0x8145824e638dce 0x2c165cf8666840b)) (q (w 0x219c4c588f31509 0xf7a479c64d207a 0x24fc2408a7f1a22 0x1b342c88e150416) (w 0x1a3c224838b071e 0x3a2e2e688891226 0x12e41fa8031024d 0x111c1ef8a571d02))) (q (q (w 0x24fc1378a7f0af2 0x385410582150426 0x223c74588890b22 0x1f2225cc06d002e) (w 0x343428d8b931fca 0x1534444838f1766 0x3f3a760c1db0b9a 0x3bf66868371052e)) (q (w 0x3b04366838b0c82 0x10940ed85cd1112 0x9bc2be88f48c83 0x17dc449898b11eb) (w 0x12e43208af30bf6 0xe944338e8b0c3e 0x1b42a6903d0b86 0x5c44781db0b9a)))))))) (q (q (q (q (q (q (q (w 0x17ec47a85f68973 0x224c4c58efd0c83 0x222481e86cd0c7a 0x1a4c25a861f10ce) (w 0x5c44785cd0d1e 0x82c816857891eb 0xd5447a85911c2a 0x223c2e68889074a)) (q (w 0x3a2e0368231002e 0x1a4c32288d71f79 0x164449f81d10b9a 0x23d2760c1db0a9a) (w 0x23d603686cd0716 0x15340ed8e8b0971 0x3a2e09681808973 0xed41db837d0db5))) (q (q (w 0x3e2236dc83d207a 0x40f474544b98972 0x11e42568c849dfb 0xd7472887c906e2) (w 0x365c349886706ce 0x222481e806d1226 0x87c00b888f0b9a 0xdc451387c89b2f)) (q (w 0x10946cb851b0a52 0x3e2450685cd0b7e 0x223c444903d1d9e 0x23d26cbc4b9002e) (w 0x24fc1188217074a 0x223c7c48a0d0442 0x365c03684b9002e 0x11542f98b048973)))) (q (q (q (w 0x23d65da863d1a52 0x3b3a6cbc38b0be9 0x6d406b44b98972 0x3cc6d140d78836) (w 0x39a278dc1810306 0x27d400d46b18d62 0x1f24558827b0a7e 0x26a447786b312a6)) (q (w 0x1c5438b846506e2 0x1ff4320870f0e26 0xd9c1c886870766 0x222481e8879110e) (w 0x255c504401b8c3e 0x146c23283710f92 0x222481e86930c82 0x255e1b885fc8c83))) (q (q (w 0x28241db87c904de 0x371a790c889207a 0x223c182898b0b36 0x3d366fe84b9002e) (w 0x19027c0c3710bfd 0x187c31a88931316 0xe3c2ed8bef1a0a 0x12e400b888f107a)) (q (w 0x3e260368dfd10ce 0x3ebe30883610a29 0x2da61b28b690a2d 0x1c3c3628faf1dfa) (w 0x1a141ef859d1e42 0x262c32085d90b9a 0x18bc31a86cd1126 0x222441e861f0c6e))))) (q (q (q (q (w 0x219c25c8017111e 0x19067c4806d1bfa 0x14f470384271cd5 0x1dec4a981830b6a) (w 0x3c8438787170d8a 0x40f443c8819110e 0x3a244a88e80884f 0x223c444883d1b8e)) (q (w 0x37f443384b9002e 0x262c21345b59f12 0x8ec02685b51126 0x163c2868365043e) (w 0x152c25583df07f6 0x20f430b86190a8a 0x3e246fe88671112 0x12e434884550a36))) (q (q (w 0x1a3c2e6888d0b92 0x5c447806d0c82 0x3a341098c66884f 0x14c453f85790e0a) (w 0x79c0738d851116 0x25bc17582ed03ba 0x20f41eb8f210e1e 0x19043488dfd10ce)) (q (w 0x3d3414e8017111e 0x1b421382ab0d9a 0x2b342ce8f890972 0x5c44786410d22) (w 0x1b421382ab0d9a 0x93a2dacf890972 0x371c4d882130f16 0x1b342da88930b36)))) (q (q (q (w 0x190434884270556 0x12e400b888f1112 0x37d2213cf8900da 0x84c25485f913aa) (w 0x166c6e389b10c32 0x29fc66045b58c5e 0x17e42fe854b0bb2 0x2224106821319f6)) (q (w 0x109474a87c88c83 0x1a2c660851708e2 0x33ec2fc854b0bb2 0x482382c9a91112) (w 0x125424580e5036a 0x1f246f18e8101ce 0x1c141378481042a 0x223c30b86190c82))) (q (q (w 0xd4c1ab84b9002e 0x3d341d9870f0722 0x3e24036838b0d9a 0x219c81e842706ce) (w 0x18d400d42159bfa 0x164452a888a8037 0x224c00d82150afa 0x3d341d987130b6a)) (q (w 0xe2c1a986cd03f6 0x219c7c4842706ce 0x222441e903d1bfa 0x1b425c8017111e) (w 0x2d2c561861a8037 0x159c446829d0a8a 0x25bc46c866b05d6 0x222c1d981e70e1e)))))) (q (q (q (q (q (w 0x166c2c8859d1316 0x12e4444883d207a 0x5c447801b112a 0x1bca10ac8670afa) (w 0x2dc15281bd0e52 0x79c17582ef0ace 0x19ac4468c47084f 0x167646c896f0c02)) (q (w 0x15245408b4b1585 0x94c66a461b8b1e 0x159c15e85450d9a 0x186c44581e7084e) (w 0x25bc2be86011112 0x1c3c335888d11b2 0x22541a1903d150a 0x186e75787fd10ce))) (q (q (w 0x19ac1aa8d631119 0xc3c33187e5173e 0x85430d83051316 0x12e4444883d10ce) (w 0x5c447801b112a 0x109a10ac36700da 0x256c51b86550c4e 0xe9410a461b91de)) (q (w 0x1374669421580da 0x225481e898b0cc6 0x19ac44a46418036 0x23cc3fe47058036) (w 0x164444983811d5e 0x223c036888b135e 0x15f400d8895002e 0x1c4a1c0c2150c3e)))) (q (q (q (w 0x219c4c583b30c36 0x18041a1883d207a 0x1b400d88950972 0x15f46fe877b9126) (w 0xd421c0c38106ce 0xf7c12c89d9088e 0x166c2cc86310d9a 0x223c444888d0702)) (q (w 0x85416f84b9002e 0x167438742158e0a 0x40f44798a850c4e 0x225425c8343107a) (w 0x219c2be806d0036 0x16744778e0a85bf 0x1f24504870f0e26 0x40f416f87fd0126))) (q (q (w 0x225425c8343107a 0x219c2be806d0036 0x24c50487c885bf 0x23cc3d187fd0e32) (w 0x225441e903d0caa 0xe06433857d0036 0x2234445854919a9 0x1804389866b0c36)) (q (w 0x2a1447487c88b3b 0xaac366859d1412 0xe0430f82df06be 0x12e41a1883d207a) (w 0x5c447801b112a 0xb7e03688670afa 0xecc33d8ead0ca9 0x40f416f8d851292))))) (q (q (q (q (w 0x224c2be801b112a 0xb7e6fe898b10ce 0x19ec493879f084d 0x79c3bd837b06ee) (w 0xe94433898b0cd6 0xb7c0fd85911116 0x20f440c88871126 0x225425c86010686)) (q (w 0x1b400b888f0036 0x316c1db42df8afa 0xa943b886f10e32 0xbbc17580b7084e) (w 0x151467a40b783ce 0xecc1188cd50e1e 0x40f415e83770d9a 0xedc75581bc8703))) (q (q (w 0x25bc487870f0ace 0x221c1c080b70dfe 0x79c1a1903d1032 0x10bc6d240b78b56) (w 0x2e7c3fe87b10703 0x1b444486630c82 0x1dbc4a98017111e 0x79c1ac85450ace)) (q (w 0xc1418787e5075a 0xb7c2cd89af016e 0x180400d88950afa 0x20f400b888f0972) (w 0x114c13240b780da 0xf7c11885d106a2 0x222431986310d9a 0xd4405b84f486a3)))) (q (q (q (w 0x166c10a806d0972 0x5c16f888f0b32 0xd46335888c816f 0x2de00d8895016e) (w 0x87c2e1851106c9 0x159c3b886ad04ce 0x31fc5f385450a96 0x238c2b344278556)) (q (w 0xd4227ac1e70a8a 0x1b3476484f519aa 0x16344d781e7084e 0x225425c8889107a) (w 0x8542be806d0036 0x2dc2f9821704de 0x2de16f8017111e 0xca10ac7051119))) (q (q (w 0x2dc25c888b0a92 0x23f470082df842a 0x75414b86db0e1e 0x6c44a883d03a2) (w 0x109e6fe886704de 0xd9409686ab0301 0x28242c544f5a07a 0x28dc38787670ef2)) (q (w 0x7ec37488fd12fe 0x87c76489190dca 0x206444381e709ea 0x1f241378889207a) (w 0x15d2240c88f0902 0x222c16f85490416 0xb7e10a80b70972 0x40f42408367134d))))))) (q (q (q (q (q (q (w 0x79c433826f112a 0x6c25c8601084e 0x8542d5806d002e 0x85641e82df1bfa) (w 0x14f2213d03d134d 0x224c182866509ba 0x256c4a9892b05d6 0x9ac34086e90dda)) (q (w 0x79c10a829d084e 0x9bc6fe886705be 0x6c44a883d207a 0x9ec4d34215816e) (w 0x1d3a16fc1e7207a 0x24e04987e5061e 0xe9443382df0f92 0x14fc34085250ffa))) (q (q (w 0x40f43af85fd08ca 0x5c447801b112a 0x79c10a80b700da 0x24c41e42df907a) (w 0x1f2413d826a8127 0x1ab441e81e70126 0x1f2431889568127 0xc144c5827b0cc2)) (q (w 0x1ff41be8a85076a 0x222481e88670126 0x223c00d88950972 0x1c6410a80b7002e) (w 0x1b603683a505be 0xd42049c42508bd 0x17e400d88950ba2 0x85405b8017111e)))) (q (q (q (w 0x33a42a4857285bf 0x1b444585fd05be 0x12e400d80b7042a 0x1c9a00bc017111e) (w 0x210a00dc4df09c2 0x2a4a036c84b1416 0xada05bc70f0f32 0x1d5210ac491091e)) (q (w 0x2c8216fc5411d46 0x3f4204ec045013a 0xed41d98281050a 0x144c69385148503) (w 0xd467aa8462850b 0x109e1c5838f1d71 0x120608181050ec1 0x12e64308311109d))) (q (q (w 0x13d64248095180d 0x21cc4638311123d 0x1a2c2f1458b9092 0x176c4e7459d84c2) (w 0x9f413345e3839e 0x186e2178c0084cf 0x170a313c6a91cb1 0x1c3c10f89a90126)) (q (w 0x1a4c1b38de51ca2 0x37947f187168c83 0x261c67046a98a36 0x34942a687428d57) (w 0x1b6e7e785cd114a 0x231a372c0f70995 0x2294182831117fa 0x39c09487ee8e0b))))) (q (q (q (q (w 0x33847728ddd0436 0xe641ca8665100e 0xe9c42483b90736 0x1d3e49c87ee8e87) (w 0x21242f5857d1752 0xcec3a7477b874e 0xf1c60686648e9f 0x17241d388490e9e)) (q (w 0x1fbc6ee88068e9f 0x11d43e981b1035e 0x1a4c2e4877b0e9e 0x1d0a0d7c3a71092) (w 0x27ea0d7c1af077a 0x3e3a1dec9310692 0x1d0e1de8347069e 0x9bc3a7c85f012a))) (q (q (w 0x340477582210ef7 0x33845c285f48f3f 0xca476883bb0f02 0x24fc10b879f10e6) (w 0x17d66808eeb0442 0xb844f4812b0fdd 0x366c20d851b0c3e 0x1a4c3478f13118e)) (q (w 0xa442328d0d0f16 0x17d42e68ed10652 0x217c7748095114a 0xf041d388491a02) (w 0x201a3cfc3bf0776 0x40a236bc5310dae 0x5b23e4c78d0d9e 0x5e40b987ef02ca)))) (q (q (q (w 0x1f24477880713ea 0x187c1708abd0f0a 0x231c04683ad012a 0x3c9c670863d0dae) (w 0x1a443498c770b92 0x9bc1d388490dae 0x23041df83bb0782 0x2fa41a78180811b)) (q (w 0x17bc3c686ad0d9e 0xa3c2e487d308ea 0x230436b808d0d26 0x25413783bb0f3e) (w 0x236680885f1dd2 0xce40748f7b118d 0x17546248ce10fde 0xf1c348869305b6))) (q (q (w 0x11d4527818082cb 0x6044d980e28783 0x10b23c2c09508da 0x7243cfc72f009a) (w 0x145c635881b1abe 0x109421d83ff093a 0x117c23085410a7e 0x1b2c36287390eaa)) (q (w 0x3384099846d0302 0xe6c1ca8399100e 0x19cc04a88a31102 0x217c7748d010dae) (w 0x15345ca8dea8f93 0x145c2568a070c8e 0x342198f7f140a 0x37aa3f2c1d1114a)))))) (q (q (q (q (q (w 0x5242a686470186 0x144c6358bf9095a 0x30e0e88d010a2e 0x6bc0738d931121) (w 0x1b3c3c18183180e 0x309439e89a909ba 0x1f94061842508be 0xe9c424809503a2)) (q (w 0x1b5c3e48d5b0d22 0x11b4680885f1dd2 0x6c40d68eec8187 0x1e0c3f781810bde) (w 0x1cf44d484f30d9e 0x2340b2845f184a 0x172404a83a71092 0x217c77486d70d26))) (q (q (w 0x6be460846d1a02 0x23bc0d889f50fdd 0x60413f86c90fa6 0x109428b812d0f0a) (w 0x3d6431e88c7035e 0x2340b2866d0186 0x187c04a83a71092 0x1f2434985d50d22)) (q (w 0x217c77488c10dae 0x2a2476a40c39a02 0x3f3c3c08d0d0a9a 0x23406186db0b9a) (w 0x340442f8ee9114a 0x2c642569030811b 0x1b6c7e7898d1226 0x11942e68095114a)))) (q (q (q (w 0x2343bd88728187 0x340442f8ee90186 0x1d3c43940c38bea 0x1140d94165811a) (w 0x263404280a9014e 0x9f40b240a98a62 0x30c460808d10e6 0x59613e87428187)) (q (w 0xef40c083471ff1 0x39c0bf41af84fa 0x1cd42f745f58d9e 0x1b6e2238b528daf) (w 0x3f02046c3a50119 0x2a3426347358a36 0x189e3138de48e9f 0x346a3bdc041024d))) (q (q (w 0x85c49f47c98356 0xc7c48047e58442 0x1b5a3fecf411b92 0x215c507842508da) (w 0x173442e85c904de 0x14c454c86d79a02 0x14c434980c30ce2 0x215c2988ba69033)) (q (w 0x221e2988692907b 0x61c0c9815d1e81 0x38ac3d28f3f184a 0x4b44af84251572) (w 0x12cc28a8a0f08f6 0x215c29884ad0c76 0x34042e6885d07b6 0x20f440c88870d22))))) (q (q (q (q (w 0x30c33885311a02 0xf9c472885882bb 0x38ac2368d1f07c2 0x10942db8a6d1c5e) (w 0x145c23f84a9090a 0x217442b8531164e 0x2b240ccd010b9a 0x1e9423d8f3f0076)) (q (w 0x34042e683db0dae 0x14c428884bb09ba 0x11ee40c895f025a 0x3d04073803f0245) (w 0x38ac0cc8a8714ea 0x121453686d79c5e 0x11ec289847f0952 0x257c0af815b02c6))) (q (q (w 0x14c43438819025a 0x11ee75b8677129a 0x11fc25484850dad 0xc7c0958f408daf) (w 0x12ec30f8971060a 0x2066612885c8977 0x3cfc01d84bb14ae 0x34041ed88570f4a)) (q (w 0x2ae4715403b8332 0x10947b2803b09ba 0x56c36b8857141e 0xd9c096895f02be) (w 0x2c3c75b8677129a 0xf6c42b853108f6 0x2c9c256868c8077 0x574298847b0076)))) (q (q (q (w 0x170a01dc0c30ce2 0xf7c2e9842f046e 0x34040ae839f0076 0xee061867110ae) (w 0x136c11b85110b85 0x3d0446f8837020a 0x215c6808fc307de 0x21720adc12d07aa)) (q (w 0x19dc71e88211812 0x2c642cf881110aa 0x10940cc83d71a02 0x4b41eb815b16f6) (w 0xec5e1814b12be 0x25341b385311a02 0x30c3388eb70cee 0x33c064812682b7))) (q (q (w 0x2e7c19e8943092e 0x167c1eb83d50092 0x379c0748948819f 0x206223dc19102bb) (w 0x20dc5e284dd16e6 0x33c7a0819108f6 0x215c6808b190b3e 0xd9c01d83d70ce2)) (q (w 0x2c9c75b8677129a 0x14c40ad8517084a 0x1ff20adc0c30ce2 0x5cc04181ab08da) (w 0x20e0cc8f6502ee 0x1a4a0bbc7fd1ec9 0x3d9a0adc53102b6 0x1e945538f3f01ce))))))))) (q (q (q (q (q (q (q (q (w 0x38ac07f81268977 0x10425d46d789ba 0x257c02086d708da 0xf540cc8083025a) (w 0x10742bc88588107 0x1114018802f11ee 0x2744af816d0dae 0x5cc02c817904de)) (q (w 0x20c42781ad078e 0x17242988bc310ae 0x19c468085cd10ba 0x56c343861f0186) (w 0x191c17082db1eca 0x20da041c03b07ae 0x2760c983a71cce 0x274427846d02ed))) (q (q (w 0x21747a081931b92 0x187c06186710b9a 0x20e0418d0102b6 0x213c04ec27d1c2d) (w 0x217433283050672 0x167c33881930b9a 0x18f47ac846d1e82 0x1a1c04185311786)) (q (w 0x56c2e6885d0076 0x5b606186711a02 0x2ee42db83e71e95 0x13ec2088e2f16f6) (w 0x3d642cf846d02da 0x14c41eb8bc30c7a 0x56c2e6885d0106 0x30c338803b1a02)))) (q (q (q (w 0x2e7c614416d9e82 0x18f47ac859f02da 0x2f0c1ea88570106 0x19c468085310076) (w 0x3f0a01dcd910186 0x664313408387aa 0x19dc01d8367129a 0x56c2e6885d0b92)) (q (w 0xee06186711a02 0x344a0adc21f12b1 0x270a0b6c27d18ea 0xb86187817781d2) (w 0x20ac027873d01c5 0x38e04a88a31102 0x111618889731255 0x269a25dc1911871))) (q (q (w 0x12ea36bc94b05d2 0x107c51d44bb861e 0x10b23d2c121024a 0x4ec0b7446988d2) (w 0x100c35882008ffb 0x1184048853f0a82 0x26a4359895304d6 0x1c3c38a871711fa)) (q (w 0x11b404e420188de 0x1ac623688fe813b 0x34a431e85d31609 0x238c69846b3866a) (w 0xc3c177481983ce 0x25ac3dc483d81d2 0x6c4056488784f6 0x3dc8038c069113))))) (q (q (q (q (w 0x119c38e85649117 0x1ce4487846108d6 0x145c34d85188e3b 0x93e46b824e8d37) (w 0x1fba449c1930fd1 0x113a471c7f30cd2 0x397c1da444f888e 0x1c3c2f688e590e2)) (q (w 0x23a636586c513ae 0x23ce462827d10ed 0x23de0c189b308c5 0x333247fc4192045) (w 0x202a493c1870146 0x22da495c8632052 0xcfa4a4c8590cda 0x18c44db8e090a02))) (q (q (w 0x25460e781d507d2 0x141a4abc40716ad 0x382473984b313aa 0x139407684c892d7) (w 0x25ce06881c092df 0x1dea4c3c47f14e9 0x38424c5c32f173e 0x60c364895b107a)) (q (w 0x29042568b82935f 0x1e1c5ed49b3984e 0x273e16a82b6936f 0x26ba4f4ca771da5) (w 0x3e147c880e703ce 0xfbc5958fc309b2 0x51c4ea81cd140a 0x2da41ef8647028a)))) (q (q (q (w 0x36644f4854f095a 0x212472d81db0d22 0x34046818c27012a 0x1194190454f9da6) (w 0x117c03189391d2a 0x145c2128a47086a 0x1c3c36289a91d16 0x19fc67083110766)) (q (w 0xe1c1c5838f0722 0x3404613854f06ce 0x25468188491da6 0x79c1f54321918e) (w 0x118413680f30e5a 0x16cc0c184f51e36 0x289c35686cf1352 0x14fc3e9875f0eaa))) (q (q (w 0x2204415846506e2 0x5a2a7c0951092 0x25dc07380f71966 0x163c1888f8503ce) (w 0x153c1d285fd0cfe 0x340c42488bb1a02 0x14a428d88c7012a 0x14c4403898d07f6)) (q (w 0xc867698e5b0642 0x1664403854f0bf9 0x2634294853107f6 0xb847c8454f8a36) (w 0x29043e980cf04f6 0x21242cd85fd06e2 0xf7c194867f012a 0x1a4c2ec86910c76)))))) (q (q (q (q (q (w 0x22ec68183210a9e 0x1a4c1258ed31cb6 0x22ec681854f176a 0x340476983211cb6) (w 0xf5c5358b828497 0xf7c37b865e8e5b 0x17e422886870e5a 0xe3c670859b0bfa)) (q (w 0x19fc2a78bb50496 0x340472d83210652 0x92e6818ed31176 0x23442482e10cfd) (w 0x9bc04a8d010752 0x15d47c243218496 0x33840ee81e70b36 0x1a4c1b3838f134e))) (q (q (w 0x76c2ec852d1a52 0x92c13780951a02 0x153e76983290cfe 0x1c3c26a8705076d) (w 0x39c07b88fd002e 0x3e140f389c904d6 0x19fc2a78b9f175a 0x396c76981db0652)) (q (w 0x1fbc125826f012a 0x13522a7c8490642 0x79c7c28b2b13ce 0x23f400b826b11f6) (w 0x270c38780e701ee 0x396c0ed8311076e 0x1fbc125826f012a 0x153c46388490642)))) (q (q (q (w 0x309a125cd011c22 0x153c12583218a5a 0x138c29e424b9da6 0x92a37bc51b0a9f) (w 0x1d4a125cd010752 0x9f47084705828e 0x3f0c00b472d9392 0xf5407480f70fde)) (q (w 0xe942c549af85ca 0x76c2bb859313d3 0x25412588c11a02 0x1c3c7c283f105ca) (w 0x1cb436281dd03ce 0x26bc04a88c10306 0x1cb672d8d010496 0x1a3a4d7c4e31209))) (q (q (w 0x28267318645166a 0x1cb63968d031091 0x4b433f827d0f09 0x34bc53e8f3514f6) (w 0x1c12588c11a02 0x396c396898d0012 0x281441647859da6 0x282e4c68009190a)) (q (w 0x2b04362870f13d1 0x1e145848a0b025a 0x92c4608d011d9e 0x396c396898d012a) (w 0x335a3c2c8491da6 0x13c498873d0b66 0x22ec45188811056 0xe9433f827d012a))))) (q (q (q (q (w 0x92c4608d01025a 0x9f423680e293d3 0xf7c2258a7b0cfe 0x27a46428517090a) (w 0x92c4608d011a5e 0x3b4c72d872d131a 0x49a396cd030f0a 0x5143824785a03e)) (q (w 0x1cb43a983c30e0b 0x37e41bf43c39a02 0x87c49889fb0546 0x1a7436883650e12) (w 0xc341a1823d071e 0xd9c36b437f860e 0x3b4c1bf823b06ca 0x228c440882b1a5e))) (q (q (w 0x9f46808705012a 0x340c424824b1182 0x79c1bfcf450e5a 0x212412588c1012a) (w 0xdfc46046d79a06 0xfd21bfc0950496 0x7745b2898d1ed6 0x1b5c7c28ca106fe)) (q (w 0x396c0ed87530786 0x34043968ed31a06 0x263465e8b0886ff 0x164c2088b908787) (w 0x8bc1b246d79942 0x167c6144709871e 0x1fbc2818e3b001e 0x3e140f388c112ea)))) (q (q (q (w 0x92c1bf83c30dae 0x1cb47698d011cb6 0x1b5e681884903b6 0x1b5c0ea82b70e11) (w 0x1c14769837f001a 0xdfe6818d010e5a 0x9f468b85af1231 0x321465e89e68daf)) (q (w 0x2e0a4f4c3ed131a 0xfd437b83d507ae 0x396c76989e91d9e 0x34043968705012a) (w 0x254c39681db1942 0x275c36b8f850e2e 0x162c38788fd0e2a 0xdfc46383ad012a))) (q (q (w 0x92c4608d031092 0x11fc44549e99176 0x32841f08cff18aa 0x275c36b8f8513d2) (w 0xc44387871511fa 0x21241bf88c70b16 0x20ac0ed83ad1a06 0x92c46088bb1102)) (q (w 0x34043968705012a 0x1182125cd011c22 0x17c424e8523171a 0x1cf42368d130a82) (w 0xe44401878d0ebe 0x92c3378d011da6 0x11b469e437f8c9a 0x19bc76988b906fe))))))) (q (q (q (q (q (q (w 0xdfe3c6875f0496 0x11942378e1b0f9d 0x13746148d468b17 0x162c2a046d78b36) (w 0x12f4125866f0dae 0x7ec1bf859b0ebe 0xdfe125866f1b76 0x162e1eb863b1a55)) (q (w 0x2fbc28d8d131171 0xa343e746d78d22 0x119423785990bfe 0x1a14689853f1172) (w 0x22e2382c51b131a 0x1a4c2e485db157a 0x3b4c1c786d70e0a 0x92c3378d011cb6))) (q (q (w 0x3a5a36bc78d0ebe 0x29a429e87eb09ba 0x2fd428d898d0b32 0xdfc1c58bb50c7a) (w 0x340472d8ed30dae 0xdfe3af824b0cde 0x1b5e76986f70d21 0x11b428d89b31171)) (q (w 0x3b4c27185410a7a 0x19bc45e875f097a 0x1d7c36b872d8496 0x1b5e125866f117a) (w 0x138c29e88311cd1 0x200c38786c51562 0x3b4c1b38391076a 0x21f4411889b1a02)))) (q (q (q (w 0x19bc1bf88bd0ebe 0xdfe1bf86d70496 0x1f3a36bc4e30a81 0x9f413d88b91f02) (w 0xf5c2428c849063 0x340c0ae88449177 0xe1c33f819b06ce 0x3b4c68083911006)) (q (w 0x54a0aec24b0cde 0x368c35180d900de 0x101c73486bb0d4a 0x3bc32c89030a7a) (w 0x1b0c477895301e6 0x1c443898717142e 0xecc30186250c46 0x22f4188818d12e2))) (q (q (w 0xd9c43e88231136 0xe4440183870cfe 0xe2c1c78dbb03f6 0x340c4228d011da6) (w 0x1be125866f02ba 0x366577860918e5 0x17fc07b826f1295 0x2efc3438b7b088e)) (q (w 0x19943308b9f0a02 0xe1c33f83671cb6 0x250c7678d03108a 0xe3c6dd833d0b36) (w 0x1fac6808ed30716 0x54e125866f02ba 0xe4440181a300de 0x340476983870cfe))))) (q (q (q (q (w 0x39a2037c24b0cde 0x254c2a084731e36 0x25a438787170d8a 0x1bc45c827d1bca) (w 0x21f4411889b0346 0x200c1c3867f06ce 0x21147698d010722 0x1be125866f1a06)) (q (w 0x200a0cdc3e7138d 0x3c6c39345ff831a 0x226c1f0846108ce 0x2114401887d1046) (w 0xe1c33f85ff1a06 0x92c3378d010722 0x3e5426c46239da6 0x1c3c36289a90c46))) (q (q (w 0x13bc27583b3002e 0x21141b3831109c6 0x1bc26e85ff1a06 0x34041c883870cfe) (w 0x188e769824b0cde 0x6d407280ff1c81 0x2e241e18f6b0f12 0x2fec2cf821b177e)) (q (w 0x17fc4a1899702a6 0x396c1c883870cfe 0x188c45e8c2b067a 0x3b4c1c5838f1b76) (w 0x19bc0ae87eb1a02 0x54e03784dd0496 0x5140648d831909 0x38b458440c981ca)))) (q (q (q (w 0xf5c1ed85290c76 0x39040da81248787 0x1c9404c4125867a 0x208c44d83df086e) (w 0x1384422836710fa 0x4940738ecf09be 0xcf40a983c30192 0x19fc2ff8623117a)) (q (w 0x5743f5806f09ba 0xe2c1c78dbb1a06 0x92c33783870722 0x2667698e5b1a02) (w 0x167c3338bbf1705 0x54c1e1809907aa 0x137431188bd067a 0x36ec0ae87eb00de))) (q (q (w 0x19bc680838b071e 0x1be7698e5b0496 0x3e4478389b71179 0x281453e8a408133) (w 0x1a446808693028a 0x262064ced300de 0x3b4c26e84fb11f6 0xeb468188451cb6)) (q (w 0x50c401818d025a 0x324680824b0cde 0x1fac07f877a8133 0x22f432389f505b6) (w 0xc147f941258c3e 0x340c4228fc317fa 0x19bc24283df1656 0x54e0ed8e5b0496)))))) (q (q (q (q (q (w 0x5fc3f580e70ef5 0xb6c3d186cf17b6 0x2640a98647024a 0x396c5a1848507be) (w 0x1e240968d03108a 0x200c0c68145028e 0x1bc3488aa90d26 0x19bc68081431da6)) (q (w 0x408204cc0c90496 0x12141ef8fc3007a 0x284a092cfb31572 0xf043e78125172a) (w 0x178463b81d504fa 0xeb472d80991172 0x6340a28789025a 0x11642e486911006))) (q (q (w 0x51c769806f0d26 0x92c3378d010286 0x13c3c640998192 0x208c44d827d1cb2) (w 0x50c401818d10fa 0x2642ec88b90b92 0x3b4c0378d010d26 0x5b204cc24b0cde)) (q (w 0x63443e88231136 0x146c68081431006 0x326125866f0132 0x5c26e83ef0845) (w 0x13c3af837f0a7a 0x208c44d826f0be6 0xf4125866f10fa 0x15f46b98ece824b)))) (q (q (q (w 0x14f426e842309a6 0x1b243628a370eaa 0xb40148f850302 0xdc409280a908e2) (w 0xf406488b917de 0xeb4681884500de 0x5140a38789025a 0x34040a18803031a)) (q (w 0x396c4c6852d0a36 0x92c337850d0a52 0x32604c8ed30d0a 0x4b4064895d0f9d) (w 0x34040a18803031a 0x92c33780990a36 0x5c1f789e48193 0x39c07480f70fd6))) (q (q (w 0x19740934125908a 0x134c6a380411412 0x19520a9c4dd0d1e 0x22e42cc88bd0622) (w 0x8c211857d08da 0x2aa430f884502a6 0x119403780c90d1e 0x137436488ef16e2)) (q (w 0x5fc36287550a7a 0x14b44c6850d024a 0x340c0a281470f12 0x200c0c6812d1cb6) (w 0x26428d8d010286 0x54e125866f1da6 0x9bc38280a90369 0x351c1bf872d0246))))) (q (q (q (q (w 0xfbc013802d1d9e 0x14f426e81530062 0x1b1436784650eaa 0x2aa4092817f16e2) (w 0x263428680c90d1e 0x63404c851b0a5a 0x50c0a388030f12 0x396c769812d028a)) (q (w 0x1bc125866f1a02 0x3cd204cc3ad1a06 0x1364004800707de 0x3c1c7f940a9931a) (w 0x2cac0548b9511f6 0x21140ed846d1172 0x263429683ad1a06 0x14c440181a31cb6))) (q (q (w 0x3cd4125866f1da6 0x32600380990012 0x3a43f588fb0151 0x14fc3af86cf0306) (w 0x146c4228e5b0192 0x14c440181a30a5a 0x2479a824b0cde 0x3b4c6818099000e)) (q (w 0x76c5958ff28153 0x92c3378d03108a 0x3246ec88b88193 0x39c07f8f91061e) (w 0x340c4228f350152 0x396c4c6851b0132 0x3b4c29888030346 0x24003824b0cde)))) (q (q (q (w 0x8ec12b8b328153 0x5b41b288b91e72 0x226c0068cff01aa 0x263428d887d1046) (w 0x14c440181a31cb6 0x19bc03780991da6 0x22f2064cd010496 0x1a141db865f0622)) (q (w 0x17f42fb88fb04de 0x24b465987eb0e1e 0x9b407380e911fa 0x2cac7c281e70f2a) (w 0x87c11c816d1172 0x226c0ed83650e12 0x146c422887d1046 0x68c72d898d0a5a))) (q (q (w 0x26476985311006 0x1e24680806f1a06 0x92c33780a90192 0x23d422288bc824b) (w 0x14c440181a304de 0x7545e58d09059e 0x76c5b28f8503ce 0x7cc7698e5b131a)) (q (w 0x1fac06482b703a2 0x49414e88450976 0x34040378d030152 0x2a0a0a9c24b0cde) (w 0x22f418884451d1e 0x3e140f381531c6e 0x208c44d81db16ca 0x396c4c6884510fa)))))))) (q (q (w 0x13429888030346 0x342415e829d0f12 0x7cc0ea8ed31796 0x32409282b703a2) (w 0x19bc0378d030152 0x2dac1b240a98496 0x32406a89ce8193 0x2a434985150a2e)) (w 0x1bc6808ed30132 0xe94437406f9a06 0x19bc680806f0133 0x6f8496))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,14362787926),(13,15052993573043837698114),(25,1044962122311057576),(29,1139543759115231370),(35,4888595568657767060404891605606545),(39,130869909619371662828126240),(44,626464157735231702525732356240),(45,6494024117452704669832),(48,129207784038539),(54,931005871429744064899861381174),(55,1982698),(63,62871706577759590912499848),(65,1026938926030594183),(67,1179791),(68,544986136809275417),(70,16241926258),(73,22416023632),(74,16241279009),(75,995394484165582994),(76,128655410675776),(78,9334899240153748275232),(80,12953460790),(88,16617236399593237087901235419493253126),(91,1020135437826175646525613670425),(92,103375628089503363965288518),(96,75264635322574957832405161),(97,16241868914),(100,71637488802727365671534746),(103,75264561522079068555911321),(107,4239521317094072713489885368041616),(108,103374595076338835857539127),(113,599229474509508860421050212400),(141,36558171682005433899783182154179158156),(154,14351864159359312551942),(156,163425615864559321056148537350),(173,94013613490224),(176,121508115734677),(178,62126769528864),(179,62871116281940435107168392),(182,34155844167295470059929632),(187,2398328961401165709337),(190,2066283061724913549334),(196,1134992876326101017),(205,990848548709261344),(207,2398342468350683357201),(210,85772108693537),(212,83572547919905),(215,508942495980453914),(222,194621209395299),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,16242262243),(245,10847144912192706764806),(249,100066833784966),(250,126456052383911),(251,1117024664419754118),(252,126456052375686),(256,794787730801890910320512401425),(258,2271889873848535090615370587144226),(259,15238852613418789388320),(266,968389930576674995),(272,1139543212648169648),(274,264949393987766173110248816646),(275,117660630597718),(276,1080992565912535083),(277,1693488165703065656),(278,10994736881380184383498),(283,102266125508746),(285,128654404575370),(291,212523165492200682788326650029407069528578917757329434),(292,4103505916690493054526937070523963172245274690),(295,1085492869354692784),(298,29058400278),(301,193521630511136),(307,1360149214235279398),(313,73753441132027985081565363),(320,7870367244415686452791706793541649),(321,123616834470152191827386402),(322,990907379225952402),(332,594274090083926924079702065292),(335,950361788171845811),(337,26391097901078),(338,11289920815357093109778),(346,837769598330101906),(347,1089971177462849682),(348,75263602214811197378969750),(349,1089973376620322962),(355,562998336295469085),(356,931043344219167655751412547668),(358,1121523314298642585),(360,9335174031210683580598),(362,139102986346675),(366,931043344219167655751412285492),(367,463919145969909792),(368,292764215570333721),(371,129206173704365),(378,102266997989527),(400,1139547061408899277),(404,139104932995265),(424,1504321037226557463),(428,9187577560622870315190),(437,128657223270486),(439,1134992872366907451),(440,1085492868750647441),(441,7084252354570109820987),(448,1058466872469971101),(449,9187523510829668024489),(462,1139544310817661106),(478,292766414593671200),(489,14794739153262386675778),(497,47833655017494),(500,1121528812594897041),(501,12027736550504451858438),(521,133606300901577),(531,9335133469124001595504),(534,1486246156249423882),(550,12987588791863557406752),(551,129206643695786),(555,136904768463029),(564,12175360053685749637130),(568,1085494517279621265),(571,72845344589573134576918664),(573,35738154885145),(576,8855405529915917942896),(577,1522279351851835410),(591,70126220910809327057813656),(594,118761685950614),(604,9150449853946866901047),(605,35737819299865),(609,15828594492570549698586),(634,1288162546549669975),(659,307039356319737415769300418588),(661,37887480728195765903539943364824760456),(673,1139532213973860380),(675,130307833077937),(677,15705358563),(678,16242229475),(679,1585333595462623264),(682,307042076882487431396084695084),(696,8523418197380820164758),(697,1044962122311319761),(704,2454431560583041301546289728946210),(705,282270278373146871828672757766),(707,13282160193960348811304),(708,13282196222757367775272),(709,1139547610224959676),(718,130307833176253),(720,1117024664621465800),(721,1117024664621465768),(722,1080992019110232232),(723,74962293209726508034818248),(724,1117024664621220008),(726,62128313122848),(730,76473745663681218561327273),(741,35738154614801),(750,6241738779),(752,1080994218401956012),(753,9335169526511208628397),(754,1135039063399170220),(762,238054401114138),(781,8670996648071894638746),(787,508966135883333664),(789,284361177655804617240852458975203838012993990346285090),(790,307044495029234019142147137554),(800,5132034008454924295451045899010065),(801,1135043461982863572),(802,9335169527061367193780),(803,1117027414004367540),(804,76171514204273961841918163),(805,1135043461982617780),(813,23689691162),(826,2515301073221988146218706173182010),(844,14351864145614343323654),(845,1135019269840666778),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(851,1508763056686546982),(852,995357644418416672),(853,41377130217061116285878842228112162930),(854,3547439),(855,3318025),(856,4464621029224211546137),(857,626472924181688104878997938329),(858,3514641),(859,3547409),(860,14499591230488700059682),(862,3449113),(863,3547417),(864,19260588070),(865,3416349),(866,3383583),(870,963869287847886934),(871,3547423),(872,14647165183078376472610),(873,14794739135668052885538),(874,14499591248083033849922),(875,1585333595127021600),(876,1801508028320399418),(877,7564079388915934544008),(878,3186983),(879,3186987),(881,1819522426829881402),(882,1540278906820018231),(883,139104060121269),(885,3481903),(887,508963937866612774),(888,3186995),(890,9335147001364232749195),(891,1585388572990169120),(892,1589801458478759958),(893,1139544311555612853),(894,4464404830053416124454),(896,2810167),(897,3547447),(899,132506721067057),(900,9334894772295497367691),(901,2515266397298923014271456770277404),(902,1035908187906162790),(908,3547457),(909,3187043),(910,8620306363921288603361006351597634),(911,1837536825339363386),(912,14647165200672710262850),(913,3187015),(914,14942313105852063088706),(915,15052993570294320398402),(916,3285347),(919,3187019),(922,121503618621465),(924,3481935),(925,3514703),(927,3187027),(929,35738087718944),(930,3383639),(931,3449175),(933,3514711),(935,3247018815225808027670),(936,508966138500808736),(937,1089951383434608754),(941,508966138500841504),(942,1035946675981140168),(944,1080944184179867760),(945,702641815480746012),(948,2941281),(949,2941263),(950,3837386676579871416342),(959,76473745654671270527770769),(960,76473708765689471985008826),(962,75263602169775199091867796),(963,710654055225011279457386168352),(964,1053922586415644778),(965,1139536064614637756),(969,62476231120297846563851675032787419202),(970,23092294582294),(971,136355885326525),(973,4464634533977927385120),(974,4316911943906366947368),(975,1751976678219415627),(978,564567458592767445992035500180),(979,47833453641753),(980,31435871780660690543067206),(981,299616552525258930575983132742),(982,1026919683100868776),(983,11806208973589243494429),(984,132505983885488),(986,3416445),(987,4464634531228745654297),(988,1441187618644819985),(989,133053793386560),(990,1094503917571096749),(991,133605831188693),(996,65289410557456870878118033),(997,810742502202146832),(998,1035927979517337616),(1005,1117019163707097209),(1010,1139543212648169641),(1018,133605831123122),(1022,56826413324833400558870668),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1036,463924643527843888),(1037,14315123807345938333762),(1038,62128312811546),(1040,43985431429146),(1042,40686628110362),(1044,9298244509318241714380),(1046,9335151511563212128460),(1048,4787228092526289985826192921993265),(1050,1135006073687965820),(1054,1396151622304055321),(1065,1117010367815032890),(1091,292764764655058961),(1092,62871263855890825760309384),(1093,391858252256043040),(1097,126454038577185),(1100,1035926881885814886),(1117,1139536064480452762),(1126,13429788191944845393964),(1127,131954281414705),(1128,1504264404861640778),(1129,196819561537603),(1130,196819561537571),(1131,125359158403281),(1132,3383655),(1133,2941249),(1134,2629919),(1135,292766964819116057),(1136,121508719665298),(1137,138554706690072),(1138,792357796324581029851909455904),(1139,1117024659184681049),(1140,5821675550570462672554387705298976),(1141,2941215),(1142,1292568830941724704),(1143,3449209),(1144,1540287703315832914),(1145,1135039060378615857),(1146,5132066196709629925988871207002265),(1147,40686628110358),(1148,1094503917638443206),(1149,1026940026482163865),(1150,3383599),(1151,131957033410763),(1152,4464634531778367258656),(1153,193519952724033),(1154,13872496542763753201752),(1155,2892063),(1156,23689691158),(1157,115462748348618),(1158,36573843430029008950460454),(1159,3481959),(1160,1026940026280878283),(1161,1139544862318485724),(1162,13614057440758265421832),(1163,2515288693821595256373964144181282),(1164,1360143716006101034),(1165,76473524293741835720483018),(1166,1067447127514939440),(1167,1441214007528063008),(1168,188030850195478),(1169,8855301932278463569979),(1170,1040450275608043655),(1171,7084342435913606955041),(1172,1094477525801844870),(1173,10552672619533012271136),(1174,118211527385238),(1175,126457864577158),(1176,26391097901082),(1177,1135012669683376192),(1178,33539064381472),(1179,157233854021657),(1180,19193585689),(1181,837771247731761298),(1182,139104596893867),(1183,1139543212648366288),(1184,76472675527300427052957836),(1185,1121523864993988761),(1186,1139547611231568050),(1187,1139543212648317130),(1188,138553901662310),(1189,292766964349403158),(1190,851266649557827642),(1191,1121530463808848073),(1192,616567590700032046229385224337),(1193,3514721),(1194,2892097),(1195,297137347494756763937762803746),(1196,43985431560234),(1197,3449143),(1199,86322065752122),(1200,74962367019223544285446278),(1201,1134987379708313724),(1202,594245071879327059109264850984),(1203,133605160050886),(1204,3394597262067920928800),(1205,75264524642103368145567896),(1206,1139536612692541596),(1207,1540278906014588953),(1208,36574286084320138514333728),(1209,806238351946498182),(1210,508942495712067609),(1211,252231818252910614),(1212,16980418780),(1213,2810143),(1214,1292581477405999126),(1215,123617277192009961460531234),(1216,2547999),(1217,18438295717155610491568150),(1218,1292563332980850710),(1219,7784922363703542890518),(1220,23018946630),(1221,5050884553629813284674793236496519),(1222,139103523545288),(1223,1116992769119412278),(1224,1117010367546597430),(1225,2892119),(1226,3514655),(1227,1121530462063755417),(1228,16980418748),(1229,1139547611231617208),(1230,16309330098),(1231,166583595663392),(1232,118761685434515),(1233,1139547611231699122),(1234,1094504467595583658),(1235,292766964349452320),(1236,3383631),(1237,2892111),(1238,9298280537558256320614),(1239,13872496542763753201751),(1240,1139547611231748312),(1242,1139543210634641553),(1244,396364600662294550),(1245,8966180598543021482163),(1246,12886179873),(1247,8929061886975671803965),(1248,13208413754460270542886),(1249,292764765326147606),(1250,7563885732483294199948),(1252,26390829465622),(1253,8892375605098747134086),(1254,132505111175335),(1256,1035930179346415643),(1257,16711983288),(1258,132505715417264),(1259,3481969),(1260,129206173802669),(1261,10335445067),(1262,9335147005214604058805),(1263,972895731307823254),(1264,1116998273120780461),(1265,864792845160382608),(1266,68916704763853643288092822),(1267,1026938926702100680),(1269,65289669010057027776749704),(1270,1135037413930442924),(1271,247725470114955286),(1272,9335174030110903435477),(1273,76473745663680668939722921),(1274,1693419988129865753),(1275,455612715245090992391564951686),(1276,9150639008432972570679),(1277,292766964349485088),(1278,1121529913448865973),(1279,1116976274834137143),(1280,13872496542762075086873),(1281,1612345298024710199),(1283,129207784136843),(1284,5132063721132078088643744392986760),(1286,1139543212648317098),(1287,1139536064144818376),(1288,118211057508499),(1290,1445686270402904086),(1291,19647258430258388293386262),(1292,4464359791307155259417),(1293,120960373448851),(1294,139104060407989),(1295,1020139065046356348182167224352),(1296,1040432130444902538),(1297,7464719092241632526356994136080416),(1298,1085497268072218825),(1299,50582501195793),(1300,128657626120331),(1301,1693488158186602552),(1302,108208048433055081740124230),(1303,202317723664432),(1304,131951059542065),(1305,1116998270905163831),(1306,133605092835482),(1307,3449191),(1308,118211594215559),(1310,119311374590104),(1311,15906463915),(1312,128657626120396),(1313,7084401006900703273116),(1314,133605830877331),(1316,5111783787408652626005326196048072),(1317,1085497268072161446),(1318,9187577558973267247304),(1320,58337054090517623562469515),(1321,75264192533143952200892568),(1323,9335137998015148269772),(1324,120960843423946),(1325,1585329197147226129),(1326,1099011914909311159),(1327,133605160050838),(1328,139103993176218),(1329,8412683683694915035271),(1330,1121530463271854264),(1331,133605831123098),(1332,1585317652208025625),(1334,136905573990569),(1335,118211594494102),(1336,596758433233301074223644999712),(1337,1080982122230399088),(1338,3247018815222586753046),(1340,14094540954),(1343,127007620407462),(1344,1099011915513651410),(1345,252231819058216982),(1346,11806479192865420607517),(1347,3247018815222586753049),(1349,1121528813870252208),(1351,3247018814125625311254),(1352,132505110650929),(1354,157785824821280),(1355,48383880593434),(1357,1288061931168702486),(1358,139103993348301),(1359,129207784259723),(1360,194069171617862),(1361,396360752640344096),(1362,1292563883072307222),(1363,396360749821411350),(1365,3247018808625516986390),(1366,3247018808627060539418),(1367,1085494518957400233),(1368,193522167259168),(1369,16175112400),(1370,55616491349509745386070151),(1371,562998336295403549),(1372,118761685926023),(1373,134156727894231),(1375,15906521293),(1376,1288077325875019802),(1378,13208413754460270772294),(1379,8154411188485347344406),(1380,508942495779209248),(1381,9187577560622870356153),(1383,1121529913046130869),(1384,8966176093294126874824),(1385,9335110968719057592490),(1386,1121530463808970968),(1387,1139547611231781084),(1388,9335174031210750705864),(1389,3394592766715301666838),(1390,74961333870937287085711431),(1391,129207381934285),(1392,133604756594787),(1393,9298276039463033012434),(1394,4464634540574997348384),(1395,50582904193056),(1396,282280555201983913344918634514),(1397,1121530461929537689),(1398,115462278439051),(1399,1396163716999209010),(1400,139104530301141),(1401,1121528814205984976),(1402,1139544860908806301),(1403,11806425149669825052697),(1404,9298240006267967611082),(1405,76171292834334579537576138),(1406,118761685827607),(1407,2434166482744992868098160277864488),(1408,1089987120515678387),(1409,849303339624973870246088081440),(1411,710650428004830577800832614425),(1413,1292580925569687590),(1414,14764564507),(1415,9335174027361922941128),(1416,85217117782048),(1417,9187564043226314358984),(1418,4169432579004432842784),(1419,1139543212648267957),(1420,9335169527061367455956),(1421,118211594018951),(1422,3394597262067920928797),(1423,931039717331005828323848421448),(1425,70427898814747242860322966),(1426,508955140767023136),(1427,139102315061402),(1428,1085494518957547718),(1429,1085494518957662409),(1430,9187573052624927908041),(1431,8966203116541158547657),(1432,132506990485703),(1433,132506990485680),(1435,1085481872358776937),(1436,623996742166823858302160109778),(1437,1094504467595583690),(1438,1139544311555875029),(1439,1044962120432017577),(1440,1139544311555596466),(1442,129207381745803),(1443,129207381500043),(1444,1094503917638443079),(1445,132506923581645),(1446,8412584596254762442891),(1447,968389381894381703),(1448,1040449725516685447),(1450,118761685434439),(1451,297137347494716231541116469282),(1452,176477790994464),(1453,139103993176251),(1454,8892371093253520957623),(1455,103916332474506),(1456,1094492920508293259),(1457,7748497304351115518041),(1458,127008761258150),(1459,1139540462862295195),(1460,70730277861627785152659610),(1462,1040450275608019079),(1463,9335137998014275797193),(1464,414375148330893334),(1465,1139543212648243401),(1466,11437508310082001494038),(1467,1950157048700657686),(1468,76171219020328988810018988),(1469,1089992070465749194),(1470,76171182131347189529133243),(1471,14765211723),(1472,1053963272775221386),(1475,9335137998015349522633),(1476,534854176828936409132123234440),(1477,125359158263965),(1479,1139544862318362829),(1481,1085497268072161425),(1482,1121521666105204940),(1483,102266125508763),(1484,8670987640872774353051),(1485,1040450275608289415),(1486,1044962122311344342),(1487,1121521666105114777),(1488,76171514204269013838307544),(1489,623997044361412295409798979800),(1490,9298280542513911234761),(1492,1121523865061171353),(1493,133605428011155),(1495,1139540462862344349),(1496,1139547610493149365),(1497,1139539913106481325),(1498,1139547609687875765),(1499,1062978719843852475),(1500,47834125090841),(1501,1080994218401956011),(1502,127008761233513),(1503,134706416558269),(1504,1139543211641249949),(1505,1139539913106366621),(1507,9335174030111171870889),(1508,65288746528717261354746001),(1510,9150404801458388541468),(1511,62128312811542),(1512,9187573055923731357912),(1513,8892393620597372199057),(1514,139104597278893),(1515,128655745876027),(1516,1121528814071783651),(1517,1288059731944095769),(1518,9335174031210213744855),(1519,515041091276016255618669183112),(1520,27716616262),(1521,1026935627563204762),(1522,13556752467),(1523,1121529911972421813),(1524,166033839439889),(1525,53199119357155448965939336),(1526,136904768684089),(1528,76473745663681218024734920),(1529,76473745663681218561597640),(1530,9335174029561348718773),(1531,1612380482799722566),(1532,1058470170803519626),(1534,75264524628593670587252920),(1535,111611974123661),(1536,1026931779137937562),(1537,9335169526511544508630),(1538,64383048328715367900954771),(1539,157236001693728),(1541,100066833784975),(1543,1026942225639629000),(1544,120960373383315),(1545,1094493471136735379),(1546,1121529913046376658),(1547,193528878473248),(1548,1085495067505270953),(1549,136354006221005),(1550,1117020815256895700),(1551,851282596369686674),(1552,1139544311555858619),(1553,4169432583403485921312),(1554,62128313155616),(1557,1121523315305160857),(1558,5030644245775963120674594247737542),(1559,127558852329543),(1560,13577348635934461657136),(1561,8296297847301297351307029557559328),(1562,1139547609419415733),(1563,76473745668182069678473425),(1565,1139544311153000629),(1566,1139544312226742453),(1567,1085495068377874637),(1568,72846340947973834312122568),(1569,1121528812863496361),(1570,76473745654662473696542925),(1573,869296444452053046),(1574,116009685147786),(1575,1116992773347090489),(1576,1094503917571096746),(1577,102266796220470),(1579,15089733922307694616582),(1580,11806479223652350337056),(1581,14315123796898967068706),(1582,14905419607257672720418),(1583,819754099772031030),(1584,123617129618052973334986786),(1585,133605831155925),(1586,1094503917571219669),(1587,7416487435122425118868),(1588,188572150399041),(1589,14765605011),(1590,396364600662294553),(1591,176479200280608),(1592,193528878268448),(1593,1540279456911474743),(1595,139102986313901),(1596,129207784546474),(1597,73450914551760238665187532),(1598,73450582312183234219262006),(1599,1121529913046163637),(1600,1139543210836074669),(1601,9335169527061300076717),(1602,1139536064144801946),(1603,972895730300936330),(1604,114912589840528),(1605,8523422700980447428758),(1606,98416425255046),(1607,1094498968695120058),(1608,8966135548799832473746),(1609,1035946125889290383),(1610,1035946125889290374),(1611,1035946124077326470),(1612,133605831139506),(1613,133605831139509),(1614,1121528813870252205),(1615,8966135551548611543186),(1616,1040455772025569414),(1617,1040450824424702118),(1618,1026938926634582166),(1619,3209985700644520198170),(1620,8523422700980582056135),(1621,255045873673483131460744527882),(1622,1080966174814453809),(1623,15369437304),(1624,11031603344631304355874),(1626,126456052375695),(1627,1058470171004715162),(1628,1040455773099180175),(1629,1040450275608436886),(1630,120960037904523),(1631,1089992620221554834),(1632,9335147001364501561498),(1633,139102516641946),(1634,1121528813870399654),(1635,1121528814205796553),(1636,138554572750960),(1637,138551350526011),(1638,12886081569),(1639,138548129259536),(1640,1080966175620202523),(1641,1585335794216992797),(1643,22415286346),(1644,7674710322558048206881),(1645,183625354764362),(1646,391843957598208032),(1647,12323506031599903498314),(1648,1089970077414260850),(1649,837768498281513018),(1650,1121514518809747640),(1651,864790096045736000),(1652,9298244509318241452204),(1653,62871559003796005113151628),(1654,1040455773099180166),(1655,1094503917571063974),(1656,1035945574924869696),(1657,1094503917638443174),(1659,65289410570967669760229511),(1660,1139539913509019818),(1661,1139543212648366256),(1662,8966153565944704819334),(1663,128656954572938),(1666,1139547611231781052),(1667,435806883542358030672054009992),(1669,7969961829223346929810),(1670,1139540463399272636),(1671,76171514199766513923932342),(1672,14295900304),(1673,193521630543904),(1674,13577348635934797389872),(1676,1085494518957547689),(1678,65289410719586457463455889),(1679,3247018815225808371782),(1680,9335174025712857022685),(1681,869298093518282912),(1682,1121528814205984944),(1684,1139547610761617589),(1685,1139544861445783740),(1686,1139544862318485692),(1688,1612345298024849463),(1689,120960373448861),(1690,1139544860908757149),(1691,1094503917571219657),(1692,1860035030454779959),(1693,9187577560622870315189),(1695,9150639020532969963609),(1696,9150620994039631102016),(1697,136353804386393),(1698,1049465171511795922),(1700,1116998266677551168),(1701,22414934033),(1702,3800425643785635577926),(1703,136904567341208),(1704,10335526995),(1705,1139544311152943261),(1706,138548935098401),(1707,133053121257526),(1708,9298276039463032750258),(1709,1139539913106628796),(1710,463919145969516569),(1711,102265051635847),(1712,129758144340138),(1713,132506923409578),(1714,131953609809974),(1715,1044962118284271751),(1716,50583440719894),(1717,121501940711446),(1718,117571983898560719302574086),(1719,106394770104804031305351197),(1720,138548129792081),(1721,1612345848116207671),(1722,16175112368),(1723,1135033558256771143),(1724,9187573052623585460403),(1725,157787502739504),(1726,9150666051479267508390),(1727,9298276032309361516649),(1728,1062978719843827884),(1730,117659959230487),(1731,76473745663674070125183129),(1732,9298240006267967209642),(1733,391843407372533792),(1734,1116991675178483832),(1735,1053967120931905690),(1738,819740354534367366),(1739,76473708765689469635879093),(1740,9335169527061702738093),(1741,124806650757288),(1742,1026919682631073959),(1743,931005871798895159290219675704),(1744,133605160050823),(1745,15089733908563463725062),(1746,120959836577949),(1747,129206710657163),(1748,8412710711340798935190),(1749,9150553451042148909206),(1750,1135043455740772441),(1751,136903225057464),(1752,29058588697),(1753,122407429003676895716900930),(1754,183625354764368),(1755,1121521114201645228),(1756,133605092581515),(1758,1026919682631098536),(1759,5132066196407472442726687203328169),(1760,837768498281513075),(1761,963872585039691799),(1762,9187564043226314096808),(1763,1139547611231748280),(1764,1116994972370542650),(1765,2744631),(1766,1139544861982597307),(1767,463901001410412566),(1768,1117019163639873575),(1769,1094500068206264470),(1770,133605092892873),(1771,133606300901530),(1772,62128581246998),(1773,1396163716999208998),(1775,1139544311555645621),(1776,1139539913509134509),(1777,35737886179345),(1778,1441214007528095776),(1779,1441187618913443865),(1780,968367938397724810),(1782,8892389092256384262289),(1783,1049431081818857606),(1784,16711983320),(1785,14942425704639981224002),(1787,15053106169082238533698),(1789,49519706133885707933737775932218081319),(1791,1585329197415661585),(1792,166033168457776),(1793,133605428256915),(1794,8560329705972183736487),(1795,14351864157160289263626),(1796,1121530463808970936),(1798,1121529912375124149),(1799,16107307089),(1801,138550679789622),(1802,9335137998015349260457),(1804,9187577548526832779416),(1805,1085495067505139857),(1806,616566985314505794458559389841),(1807,2398324453952173842454),(1808,1360214646317441072),(1809,9335137994166387581104),(1810,1085496717980688557),(1811,1860019085119848470),(1812,157236001505305),(1814,9187577559522083152025),(1815,133055269781590),(1816,1396207697464320050),(1817,76473745663674071266033817),(1818,1139547611231649980),(1820,1121530462130839705),(1821,1139547609419391129),(1823,1121528814205984849),(1824,75263602025642968384438417),(1825,1080963973643952151),(1826,1139543210835968173),(1827,8194885798074592952549514999496733),(1828,9335174031210683621558),(1829,8892357563211104788625),(1830,9335169524304802873450),(1831,15369650290),(1833,9150404794861318774800),(1834,96723215973965195295293472),(1835,391858252255805462),(1836,202317723697217),(1838,508966137695313952),(1840,508957339790278688),(1842,126456722931745),(1844,15052993575241854238749),(1846,468430990793375782),(1847,206716307021912),(1848,1085497268139008167),(1849,1121528813870317752),(1850,75264155639664602150125704),(1851,9335137994166387581101),(1852,37783396393906147640672288),(1853,76472675437228434505547921),(1854,7674696810111240904840),(1855,96723363809133160428929056),(1857,1089956880120168541),(1858,55617266144289887205113992),(1859,76472675473257231524511897),(1860,9187505471138766872729),(1861,19194404896),(1862,1085494517749383337),(1864,9335174031210683146397),(1865,62870046285209169762017416),(1866,22414966801),(1868,12987588791863825842208),(1869,194070983606320),(1870,85771571175457),(1871,8634098644228005576842),(1872,1121529912375025817),(1873,227056064061520),(1874,138554573144176),(1875,13872496536164938293303),(1876,8154420235271450837128),(1877,13097638688034136662050),(1878,25300303894),(1880,74960116241692341310070841),(1881,810742502202245148),(1882,1121530463137374361),(1883,1139514620849135674),(1884,1080962878159519856),(1885,4464621029226292314160),(1886,7084369463005371957271),(1887,41210449345230768672792641907717226632),(1888,76473487400249840480256169),(1889,864771402066083873),(1890,105565599457344),(1891,105565599539264),(1892,1026919682966642856),(1893,102265050841121),(1894,1053944579467083944),(1896,1139543762806513837),(1898,1139535513248047272),(1899,1139539361538744488),(1900,136355146842232),(1901,10470162465),(1902,9335151511563211907253),(1903,15704998013),(1904,16912957547),(1905,128655344189494),(1906,157234122432534),(1907,1135009372759752872),(1908,16913416251),(1909,16913416378),(1911,1090003616747274445),(1912,1058457524204880006),(1913,76473745668169972097417368),(1914,1080969473886396449),(1915,12886147105),(1916,10470228001),(1917,1080990361923018823),(1919,1135043456009175133),(1920,1035949424760234184),(1921,10201727009),(1922,869295894763380881),(1923,1116998272919207993),(1924,76473745663674068514472104),(1925,76473745663674071198998696),(1926,626472924476808980763803721880),(1927,131953878499435),(1928,131957100331120),(1929,9335137998015013798060),(1930,16913350842),(1931,128658297012326),(1932,9298276039463033053394),(1934,1117012018358452376),(1935,133050571571281),(1937,1058470170803527819),(1938,157236001775641),(1940,6936696433976766767243),(1941,1135006073687965811),(1942,138552827338838),(1943,163425616196627736531044589574),(1944,1080981568514555993),(1945,963872585039945786),(1947,1067478468093370536),(1949,1135033562417520711),(1950,102264246001680),(1951,133053390389264),(1952,133053390454808),(1953,128655343943704),(1954,508942495779176480),(1955,233653133828176),(1956,7785224105432023564310),(1959,1135024762164027481),(1960,138554572169328),(1961,138555109081203),(1963,133605428486346),(1964,1089973376486047912),(1965,133056343523430),(1966,131953878524016),(1967,133057014612080),(1968,1117024663345430617),(1969,136351925076083),(1972,71636972302845518765359126),(1973,120960708993171),(1974,9298240006262598221958),(1975,138551351525440),(1976,118761685704851),(1977,183626025984087),(1978,1657386792527921217),(1979,864793393237540897),(1980,1080966725309087856),(1982,7453178208505624264726),(1983,120960373588107),(1985,9335137998015013822650),(1987,55616380669045303061651592),(1989,27716223002),(1990,21542207514),(1991,292766964349403162),(1993,106697001775934349064724562),(1994,19194372128),(1995,463919145969926218),(1996,914287355111333970),(1997,72846304000435343800713398),(1998,133605830647955),(1999,5132056291677862923232846442594336),(2000,133606368051413),(2001,74962256293718157952106630),(2002,73450766964290252902662348),(2003,9187564043226314383574),(2004,972895731106586825),(2005,534854175943384603354314457224),(2006,6862891440529069260833),(2007,1103515514134028467),(2008,69520318997255801788432406),(2009,118761685377159),(2010,128655746220065),(2011,9187573055923462799541),(2012,1504340823671537738),(2013,1085496717645291693),(2014,9335174030110903435433),(2015,11437526317883373985814),(2016,62128581435417),(2018,15504023734),(2019,1085497268139434189),(2020,73450582442805770187129014),(2021,2066283055127843782678),(2022,65289927079803932852248712),(2023,1139543212648112304),(2025,1441214007528095800),(2026,9335174031210683621561),(2027,4381461043096104420541146531512456),(2028,96723215973969593341706272),(2029,8855256894083166642233),(2030,8892168412026620747834),(2032,842270997188419627),(2034,6174621713),(2035,1080990366620844071),(2036,166033839628330),(2037,1049400842832805920),(2038,9187577553474769576146),(2039,252231818252910617),(2040,463901551635988505),(2042,9335137998015148130492),(2043,1121528814205796521),(2045,8929057396574412693618),(2046,102266997989522),(2047,463901001544712214),(2048,9187564032779745763501),(2049,76473745663681218024767700),(2050,1085496716772851885),(2052,1540287703248683030),(2053,8560262142083443318919),(2054,69521130654015936266649632),(2057,23689879577),(2058,91812442406934),(2059,15052993573043099418649),(2061,9187577559522083528914),(2062,1067478470241116360),(2066,19261169738),(2067,8855486620552029077654),(2068,157234122457117),(2071,9335137998014611366099),(2072,76472970796830287020556320),(2073,76472970796830287020474400),(2074,193528878202912),(2075,7453178207952177405974),(2077,14362820694),(2078,14362001441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213a054c55d1e6d 0x138c113412597ae 0x123c2b8854a82a7 0x9543a6415d9932) (w 0x644125c4c70473 0x3ab432b425781d6 0x186430f862f1db2 0x1bc075825708fe)) (q (w 0x95e1d481911e2a 0x1e8c3678f951b55 0x187c3178ed90cae 0x89c247839d0c32) (w 0x1bc092819104ae 0xc141d48f431e2a 0xfb44c68a2885b7 0x259c2ac854b038a))) (q (q (w 0x32642478c131b42 0xdfe1d48f1500de 0x37c42a58d2117a9 0x268c3178db71362) (w 0xb6c26e837f1a7e 0xea478a806f074e 0x3ac0c88f6885b7 0x3c2c4168227024a)) (q (w 0x263456c8bdd0b2a 0x274c26e841d0a96 0x266c6e389a30c5e 0xea47a18f1500de) (w 0xc7c12b43c185b6 0x3d0c1b58d3f04af 0xf041d381251db2 0x247c78843c38752)))) (q (q (q (w 0x187c32b87a30e32 0x123c1bf861909ba 0x4940c8831f0786 0x1bc1e08ed9074e) (w 0x1a4a1e0c3a91e86 0xf7c1b383c38896 0x2d744b8898d141e 0x15642a586190c3e)) (q (w 0x89c64c848f073a 0x3c541e0806f04ae 0x3d0c18f8191075a 0xdfc69f42578752) (w 0x492222c3a909ba 0x3b642228257074e 0x2f644d142578752 0xb6c1e082571b8e))) (q (q (w 0x95e1d48f1500de 0x34d407389bd1ed1 0x2f5478583031d9a 0x2b641ef856f0b2a) (w 0x140c2a5836b131a 0x274c4cb84dd0a02 0x266c6e389a30c5e 0xea478a806f065e)) (q (w 0x122c30c42db84ae 0x26f44c343c18c6a 0x10c409681410a26 0x15644c683df0dea) (w 0x1b3c4de8182888b 0x131c416874d0a62 0x3c54037847f0c1a 0x60c29889bc88b3))))) (q (q (q (q (w 0x194c3d186cf1452 0x163c22c86190c3e 0xb6c76c844507aa 0x1bc1d48f150782) (w 0x7140a9854b0afa 0x3f408080f92076 0x15bc18183a701ce 0xea416d8ed904ae)) (q (w 0x9f478844458a96 0x15e40ee89bd134e 0x1a445c7836707ea 0x5047ab85130c1a) (w 0x1bc00386f50862 0x3c542ac898d0a96 0x359c18143f5824a 0x11662a58e9f038a))) (q (q (w 0x15be13e8f0f1061 0x31dc2b789bd134d 0x1a4c2fb801106ce 0x111c0ee81ed0c6e) (w 0x2eac1818619157e 0x116407c849518d6 0x11142a5825707ea 0xf042ac83df131a)) (q (w 0xe9c092806f1e2a 0x9f411440f98752 0x26f20f6c26d04d6 0x6640924229964e) (w 0x20b4306851487eb 0x604096853d0a36 0x7b4376899512a6 0x1f3a22ccf1500de)))) (q (q (q (w 0x1f3a2b7c7c30ce6 0x269c137827b08e2 0x15022b8c673126a 0x9ec027875f08de) (w 0x215442888110f86 0x17fe63886908be7 0x13c31b83670ebe 0x11c41378fdd134e)) (q (w 0x204442888550be6 0x5740a984590ae2 0x49476c81dd0602 0xe9c1fa80f907aa) (w 0x1bc78a854b05b6 0x54c4be40f98752 0x4041f0818306d6 0x3e4181857901ce))) (q (q (w 0xe9c2228ed907ea 0x152c16d83a904ae 0x18342238a0e81f3 0xf7c63b868d0bf6) (w 0x176c17b8a4b131a 0x32c5b1415d8ab2 0xe7c642828512e2 0x1a4c30f860d06ce)) (q (w 0x26341ef85df0d1a 0xdfc0a943018ab2 0x3b6407c832709ba 0xdfe1d4825705b6) (w 0x247c16588270409 0x23bc1db83b30cb2 0x14f43af87570e32 0x155c30f882d0a36)))))) (q (q (q (q (q (w 0x5741bf823d0ac2 0xc041fd83d50a96 0xcac1918ecd07ea 0xc1412b8327024a) (w 0xb6c76c83c101f2 0x111603783a91e2a 0x146c416860d1481 0xc041ea84450f36)) (q (w 0xc14193812507ea 0x5741bf82db1db2 0x95c19583231d9a 0x3c541e0854b01f2) (w 0x14f207cc06f0752 0x1d540c084630bba 0x1d243a286cf0e72 0xf9c0a984c50e9a))) (q (q (w 0x187423f8ed91e2e 0x1bc07c8c9906d6 0x5761d482db074e 0x604180cb0d08c5) (w 0x1d343a486cf0e72 0x2ef43294327898a 0x3204349432b8f32 0x11945578ecd0bb6)) (q (w 0x1094612845f1e22 0x26a40c0812d0a2e 0xc9c1f0832b0d8a 0xcae78a806f0df6) (w 0x7740da8b9303d9 0x1d7c18187a50d5a 0x25c3cd853d060a 0x14b44c685310d0a)))) (q (q (q (w 0x95c0a9832b0a36 0x3c5437d8a451db2 0x11fc30b855f0c3e 0x3e464c836b0c3a) (w 0xb6c1d3812500de 0x576073815d0752 0xdac76c81530495 0x54c3a741ed874e)) (q (w 0x5740f6425786d6 0x11fc1d48c9905b6 0x3e603780f90c3a 0xea407c83a707e9) (w 0xf7c4ea900281f3 0x2f5422885470bc2 0x18bc56b83c112f2 0x1ba0aecf1500de))) (q (q (w 0x15ba0f6cf150782 0x20b41b882db832e 0xc0e2288f1512f2 0x1e64195c47f1a71) (w 0xf1c18286571482 0xc0c30f868707ea 0xf7c6ea801709c6 0x61c03784510a8e)) (q (w 0x3c544bc8ed91dc6 0x3d0c19b8b888607 0xfd40c98ed70736 0x106c1bfcf15030e) (w 0x28744bc83df082e 0x3b5a222cf150d26 0x3c541fa837f0086 0x3b6477187b71e86))))) (q (q (q (q (w 0x5c282847f05b6 0xf542238f570a26 0x1a4c346861f088a 0x3c540378303143a) (w 0x57607c815d03da 0x7b63fc86731005 0x63c0f6853102b9 0xcdc1e3415d9e2a)) (q (w 0x4640bc4303851e 0xa241318f051112 0x1a4431b83031d9a 0x14c4037839b0d26) (w 0x7b40c383f51e2a 0x3d0a131c2db031e 0x5760ae82630326 0x14c434980c90a2d))) (q (q (w 0x26f2064c3910286 0x3260ae80c9074a 0x3a743fd818b0f89 0x5761d2815c85b7) (w 0x3241bfc19910ed 0x19ac7da40c982ba 0x258a064c15d0192 0xdfa0aec7890cd6)) (q (w 0x1852222cfb50cd6 0x42c77b44598c5e 0xc0e0d883028a8f 0x162a2b8c009192d) (w 0x644170458b87ba 0x6560ca888685c3 0x22ea127cd75049d 0x2acc2d343dd87ba)))) (q (q (q (w 0x17866f88ba08bbb 0x3c022f9c9991a19 0x6340cf462387ae 0x67e2a98204831b) (w 0x1aca067c1d3019d 0xf5c023420583b2 0x18960d58e1c808f 0x292232ec5591d81)) (q (w 0x6dc61946679be2 0x5b60cc816c8cff 0x40c2315c3af0c55 0x19343ed46b3931a) (w 0x20e1ec80828d77 0x262a023c479008d 0xcd447a46f581fa 0x16d60e985b48e0b))) (q (q (w 0x3e3a0d0c1a10401 0x2b0400b420184f6 0x1c3c26e86c51b42 0x1c92388c3b512d2) (w 0x14fc25084050882 0x1d540aa81570a7a 0x60436386c50d86 0x3e341d98307038e)) (q (w 0x1494388827104ee 0xdf443e889b1046 0x4b442281431006 0x136c1f9854a82ab) (w 0x5c073848f1932 0x3e40378ac102fe 0x13fc6d041578192 0x21bc0aa88be8883))))))) (q (q (q (q (q (q (w 0x57406480f900de 0x55678a8147028a 0x187423f8d770995 0x1b243a3806f0a96) (w 0x51c0a2815d02ae 0x213407b812d1e2a 0x3e40aa866b0943 0x1f5c4a88ce88e23)) (q (w 0x9f413d88f3135a 0x3e413787110ac2 0x1bc0aa866b10ee 0x23a42d789308e23) (w 0x100420580b88e5b 0x39cc396858907a2 0x4b403786010ac2 0xc1432686c90e8e))) (q (q (w 0x1ae43ba86d30e82 0x202c1da837906ea 0x20cc4558f150286 0x1b1438783b7061a) (w 0x12821e8c66b10ee 0xff473444a181f2 0x1374555853d154e 0xc3435284a107a2)) (q (w 0xed41db837906ea 0x110400b80f70e22 0x202c44288770192 0x1c3c45588330286) (w 0x21340ab86c50eaa 0x57407c81550cd6 0x4b478a8147028a 0x2cc08643d180de)))) (q (q (q (w 0x1bcc6d082a509ba 0x7f438886d3002e 0xbb41db824506ea 0xc3c6f3883d01d2) (w 0x1bc30083d10fe6 0x202c43b83430192 0x1af445588330286 0x1b1438786c912b6)) (q (w 0x554335884d02ae 0x51c0a2815d01f2 0x28aa1e8c12d1e2a 0x123c6d0861909ba) (w 0x158c13e819e87fb 0x2fc63984cb09ce 0x1bcc3c882a505ba 0x376c65381fd0da6))) (q (q (w 0xdd41fe801701ee 0xc441db83b3048a 0x1d1c38783d11196 0x1b2436288ef12b6) (w 0x213441988ab02ae 0x55433588771016 0x324037860101f2 0x5740a1812d0686)) (q (w 0x55678a8147028a 0xbc42b18bcf0b0d 0x1ddc3a08483017e 0x148c24d872507a6) (w 0x96a05fc4010a7a 0xe9478a415789ba 0x195a1e9c15507a3 0x2a1fec4c70f3a))))) (q (q (q (q (w 0x2112200c3370662 0x3d3c4b844839c26 0x128630f88cb06ce 0x1a432581d50475) (w 0xd9428a8519096a 0xe9443b83110942 0x3c54064806f0c32 0x128646580f90906)) (q (w 0x158e25e8f4f18e5 0x301a2c4c3a510ed 0x158c3a686f38d9e 0x32446584a108fe) (w 0x3e424183d3097a 0x14640348cfe8943 0x23cc4a5456387a6 0x16742e587d71726))) (q (q (w 0xf7c2b1836506ce 0x29e428a854b0c62 0xf4c064861d0c32 0x22b407c848301ee) (w 0xe9443b806f0942 0xdc454545639e2a 0x252c6bb826f11e6 0x21dc45680f71116)) (q (w 0x21dc07b85cb0fae 0xa8a388cf15074a 0x2de45b4472d84f6 0x9bc47983e906e2) (w 0x1cb43eb82a3115a 0x1c441b38365043e 0x21dc2b1847f0916 0x32403784a1074a)))) (q (q (q (w 0x120c07b83d31e2a 0x3f8415144a181f2 0x3c5406485639296 0x3e424180f707a6) (w 0x2a2c4a889ec8e23 0x139c2c347419a4a 0x19ec1fe87790caa 0xecc6ed8aef0cfe)) (q (w 0x15843a088bd0622 0x3dc78a834300de 0x19ac437889b0906 0x1d1c4ad88ef1d4a) (w 0xff6362870f0d92 0x187423f83e71115 0x60c1fe854b115e 0x120c07b80c900de))) (q (q (w 0x9c413b826f01f2 0x19ac437871104fa 0xff678a83a50942 0x1f3c78a872d0131) (w 0x3dc250866b07fa 0x26606480f90906 0xd9c1d285cb10dd 0x1f3c04c821f06ca)) (q (w 0x3dc1e98f1507fa 0x128433580f90906 0xf4e519879a8133 0x137447d8b95117a) (w 0x145428d84b51f4a 0x3241e8815514f2 0x32642a5899d0906 0x5c24786190c3e)))))) (q (q (q (q (q (w 0xff603780f90132 0x23ec5ca83d31195 0x146c25a8fa509ba 0x3240aa8a790a2a) (w 0x32642a5899d0906 0x5c24786190c3e 0x19ac03780f90132 0x26678a83a507fa)) (q (w 0x55645e866b1195 0xb0c25380b30c59 0xc5c500810d05da 0x1c0c35f84e901da) (w 0xf4e3a287990e9a 0xff643a84e31ef9 0x1c92250c5950a95 0x128c20381c710a2))) (q (q (w 0x7f41a282c1087a 0x39bc32b8659036e 0x1e6417782ed0a7a 0x1d343a287030eaa) (w 0x138c25e8257098e 0x19cc42a41c7848a 0x71c1db41fd9136 0x131c3a687190766)) (q (w 0x71e2718311075a 0x21f4122c67310a1 0xd1658184c684af 0x3c2c2a58bd50181) (w 0x25e403789a30c5e 0x2cc57440c18132 0x434176896f0806 0x1afc3818745021e)))) (q (q (q (w 0x10f424d87a30f32 0x187c480879b0cae 0x180476c8619062e 0x95c0fe80c900de) (w 0x139407c8ee301da 0x11fc4a280b388fe 0x3044ce8e328807 0x101e04c806f0676)) (q (w 0x1d543a2840318e5 0x32403784e50a82 0x100e07c8ee30132 0x1504253c6f30ebd) (w 0x3d0c2038ed909c6 0x3b8c06484650806 0x1c0c577440381f2 0x2a1c3a683d3069a))) (q (q (w 0x1bc30080b318e6 0x3b8c04c86770192 0x1a42059c64d01f2 0x3240378619158e) (w 0x1e8a1e9c4e30132 0x18b632b84e98de6 0x32427183d30c3e 0xc1407c8ee301ee)) (q (w 0x142c81b467f8772 0x1afe30c8f430a1a 0x3b64317833b0182 0x3b8c07b806f0cfe) (w 0x19fe064809901f2 0x18bc06084071c31 0x31ca203c09900de 0x186423f86f38472))))) (q (q (q (q (w 0x3b64271806f01ee 0x3e4771867f080e 0x3c42388c4bd0192 0x1a1c1dd85fb179e) (w 0x296a3a0c0f709c6 0x1d3e2b78f111212 0x1d3a3bcc3030522 0x1de476682890516)) (q (w 0x1bc31b8741078e 0x2ca3a0c0f709c6 0x1d047a180b3862e 0x101c76c84e30e22) (w 0x3e477184030cfe 0xe9425e80990192 0x19fe271879a8807 0x3b6433f861f07a5))) (q (q (w 0x3e477180f70192 0xf1418283a50a36 0xcec35f43c58806 0x32403783c50c5e) (w 0x26407c8ee301ee 0x129c29e43c5874a 0xf142038ed909c6 0x3b8c25e80c90a36)) (q (w 0x2fa1e2c0f9074a 0x31cc26486570412 0x256c3a387550ca6 0x301c36486c511de) (w 0x1bc30081ad03da 0x138c07b825703fa 0x3e40598ee2817f 0xf140608ed909c6)))) (q (q (q (w 0x3dc37940b3874a 0x186430f80be87a7 0x2cc7a183d308fe 0x100c064806f09c6) (w 0x30476c80f91dc6 0x71a059c3a5078a 0x3b8c07b80c908fe 0x2fe059812501f2)) (q (w 0x18b425e80b302a5 0xc4405f86190c3e 0x2cc09280c900de 0x3c4205fc0f91dc6) (w 0xc1470480c184b6 0x1d542ff83670766 0x131c3a687450e32 0x71e037862f01ee))) (q (q (w 0x2b6416b82611d99 0x26c453685931a56 0x11fc0e384dd1336 0x18bc4ce86190a96) (w 0x49405f8ed91346 0x32407c806f1dc6 0x366a05fc0b30132 0xd920e3c38f0716)) (q (w 0x341428684551776 0x152c2c681c70d22 0x268c31789b114da 0xf1605f809900de) (w 0x1f54238826f0ac5 0xd9410f8bbb0e5a 0x1a3c296850d131a 0x22a404c80c90d22)))))))) (q (q (q (q (q (q (q (w 0x1f5414984708807 0x22a41ef882d0b96 0x71c1b3854b0916 0x9f407b894a880f) (w 0x16742038b8f1186 0x101e1b3884b01ee 0x1f546ec8b931ec1 0x1a3428d898d0b96)) (q (w 0x152c2018367080e 0x264064806f0c2e 0x21d445480bf097a 0xf1442580f70166) (w 0x392201c0f909ba 0x4a41b280e582b2 0x27fc10f838f024e 0x25dc3ca8d9d0682))) (q (q (w 0x7740f78c4d004a 0x22d42bd8ca1000e 0x11fc44583e107ce 0x212c07b88751152) (w 0x122c20186370c1a 0x1bc26e83c5092a 0x2cc04c80c901f2 0xf4c4254025817e)) (q (w 0x9423f80c901f2 0x1a4422a8d04804b 0x164c0e383df02b3 0x7ca1a0c62f0b2a) (w 0x8ec2da8579000e 0xf7c49e8bbb0822 0x3414286845506ca 0xd0431780f90d22)))) (q (q (q (w 0x26742a583c50952 0x1bc04c80bf1346 0x83419e849e8477 0xd046e3823b038e) (w 0xf144ce854b0952 0x26403780251346 0x2902012c0bf097a 0x5b4461423b87aa)) (q (w 0x8ec28d8685144a 0x229c4178883082e 0x18742a58099128a 0x2afc5b3434180de) (w 0xf7c05f83c58a2a 0x22a44c686190c6a 0x1bc04c8025128a 0x100e812818287a7))) (q (q (w 0x230c520851b02d9 0x20bc44180b310ea 0x9404c8945114e 0x101e1e983d500de) (w 0x2ccc525826f2029 0x101c1ea8a410d0a 0x3e442580f70192 0x152c04c89450c32)) (q (w 0xf4c03780250c3a 0xf4e28d867e804b 0x157c31a83c507bd 0x1bc04c80bf0c32) (w 0x9c40cf43c58476 0x13c0b6831b080f 0x194c41d880d1072 0x1b3c4778c071cde))))) (q (q (q (q (w 0x138c2a7875f0eae 0x146c4c683fb07a6 0x18742a58561078a 0x1bc30c861f0abe) (w 0x2cc04c80c901f2 0x11c43e043c5804a 0x1c6402787b904de 0x5b42a788470ebe)) (q (w 0x19fc2ab883b101a 0x67c3c882dc893f 0x9c413e88ef0da6 0x1b240dd82c303be) (w 0x301c66e89771386 0x19fc2ab849f01ee 0xb0e2b083fb0cee 0xb0c41c80f707f9))) (q (q (w 0xb0e300851b0c9a 0x402216ec9550a9d 0x187c1e943fd81ee 0x1bc161854b0c2e) (w 0x9405980c901f2 0xf1428580990a1a 0xf4e1d7804e8587 0x5b472a8471108d)) (q (w 0x9bc41f880d1076 0xf9c42183d3076a 0x203441f8839098a 0x3dc38c87451076) (w 0x153c7be875f0eaa 0x32407c82c309c6 0x11fc012864d0166 0xf14285850d0a36)))) (q (q (q (w 0xb0c4ce83de8587 0xf1424580990a5a 0x138c63942c380de 0x127e0c186c90e8e) (w 0x9406480f708fe 0x2c0c26244a7878a 0x30b22abc64d131e 0x112c223868d14e2)) (q (w 0x1e1c0c0812d0a2e 0xf841f388431322 0x210441c83df0aae 0x26406480f9094e) (w 0x9432680b3097a 0x1bc1e2848b08fe 0x165c2bc444b8586 0x71c41689cd094f))) (q (q (w 0x11946508b690c1a 0x10d422f80070e12 0x6040968517084a 0xf5404c80c901f2) (w 0xf841f3884300de 0x1e1c58189a9098a 0x2fc04c80c9143e 0xb0c1e2847f004a)) (q (w 0x2cc07c88390896 0x193425e80f91322 0x138c0124435804a 0x32421a80f70de6) (w 0x1a4221ac3c508fe 0xa4c306844b838e 0x1934188898e8aaf 0x3d40788d6c8ac7)))))) (q (q (q (q (q (w 0x26a40c1828108be 0x1d5438c86cf07a6 0x158c23789030ebe 0x203441d864d1ca6) (w 0x2e72140c311107e 0x307428289d50aae 0x31dc149800a87a7 0x2e3c4da880f0c6e)) (q (w 0xf4c7cd83df197a 0x11fc25e832707c2 0x122c4208371092a 0x210c1f3832687a7) (w 0x3a6a193c47f07a6 0x211c236825b04fa 0xb0c4228281064e 0x193403780c9017e))) (q (q (w 0x10d41888099078a 0xc444c880f9004a 0x9421a864d097a 0x3dc24f40bf81f2) (w 0xf1423f80bf1072 0x9405980c901f2 0x187c2478618804b 0x9400b87990cae)) (q (w 0x3247c5806f01f2 0x10c406581c48167 0xfb47d28c85141e 0x36844b384d50a96) (w 0x2641ce848f1932 0x3e40128017133a 0x2cc26e80bf80de 0x3dac5a881c48167)))) (q (q (q (w 0x13f447d898d197a 0x123c64c80bf0a96 0x26478383111dc6 0x3e40128017133a) (w 0x2cc1d6864d00de 0xd5c34485148167 0x8ec80e86928503 0x123c4ce839d1eae)) (q (w 0x1bc07c8025002e 0x3c1c3cd423b8132 0x8ec28d852d11f6 0x26406483a50502) (w 0x2fc26e864d133a 0x5c24786190c3e 0xb0e03780f9004a 0x24441dd85fd0181))) (q (q (w 0x14b455f8a0f0d26 0x3d0c2be88fb09fa 0x23bc3aa8a010ca6 0x123c0c086c90d8a) (w 0x1e6a060c06f09ba 0x3040924327862e 0x186430f82c31dc6 0x324059848f017e)) (q (w 0x5c4ce8099073a 0x2ce03780f9004a 0x26741a0898d0475 0xe9443a8619017e) (w 0x5c24789451db2 0x1bc04c80f9004a 0x251430c8ed90502 0x9400b8099091e))))) (q (q (q (q (w 0x2cc060c06f01f2 0x304064879a8167 0x4b428a851b09ba 0x186430f80bf0166) (w 0x3e40128017091e 0xc5c7a140c980de 0x32478383a51dc6 0x30453c894511f6)) (q (w 0x2cc096848f017e 0x2640128017133a 0x30ea04cc06f01f2 0x152c78640b3872a) (w 0xf9c3538db4817f 0x236479d85648183 0x3e62728aa28193 0x40e08281030395))) (q (q (w 0x8ee2c88e710ae9 0xb0e66b89ab1a25 0xd0624982b30c39 0x160a1ddc3e9010d) (w 0x9843d643c5857e 0xf4e4d18e3515ae 0x20da218c19910e9 0xc4446144358972)) (q (w 0x21c2249c84710e2 0x21b443a87e10d62 0xdc4207847c893f 0x12e62fc85fd0bb2) (w 0x141671a826115ad 0x3f322abc0fb1f0d 0x87c498456391f6 0x1fe41be88628b07)))) (q (q (q (w 0xacc30c436f86de 0x32fc28c4597892a 0x2a42e3459d8a2e 0x1dac4e040a98b7e) (w 0x1c0426545b588c2 0x1d5429f45cb85e2 0x18b607b88428bff 0xb5c7ac83390741)) (q (w 0x1a166ab88368c6b 0x7640e981d71eb1 0xe9c792884e8d13 0x1d7c36780c30ce2) (w 0x94c01d83a08d4f 0x170c3498a1d00ca 0x10bc2e9852d14c2 0x96a358ceeb00de))) (q (q (w 0x38bc26e86a71eee 0x1ac45cf8f41172a 0x1a240618671074e 0xe9c3588a5710ba) (w 0x19c43448eeb00de 0x1d1406c46a78186 0xc3c3af87550e06 0x21747a08f7704b6)) (q (w 0x2e5452b8b9f1c5e 0x3bac037884f0d62 0x30c33884dd0d12 0x217206cc6a70d0a) (w 0x1ac67758329179e 0x1bc2988b470075 0x174c5ca403b9dd6 0x12a40328b7b0b86))))))) (q (q (q (q (q (q (w 0x12a621985130a2e 0x174c3498b5f0b85 0x67435846bf885e 0x2e7c7178f4101da) (w 0x1a1426e8689172a 0xec3fc80d90d4e 0x1afa06cc0c30ce2 0x1bc06c852d0952)) (q (w 0x1afa06cc6891dd6 0x170c2968a6100ca 0x1bc2178eeb0ba6 0x2543388f768953) (w 0x172428d8f5f0eb6 0xccc2be86911a5a 0x30d432f82d70dce 0x18f406c806f1c76))) (q (q (w 0x18d433143339dd6 0x2c3c31d858b0baa 0x1a24775806f07be 0x18f601d84a901b2) (w 0x3bac0378cf91eb1 0x3f0434246a78a9a 0x37a408186b19e82 0x1bc1198f5f204e)) (q (w 0x14fc1d389bc8207 0x26a40f387550d0a 0x40c7178db50182 0x1a9c12986930a36) (w 0x3d6c7ac85d508da 0x15f431e85930b3e 0xccc01d8eeb00de 0x68c73040c19ebe)))) (q (q (q (w 0xe9c6c28bce8207 0x213c19d8f331df2 0xc1433887f90206 0xec06c86650186) (w 0x2b6a119c0c11ebe 0x40c427463d81da 0x26fc35441038ff2 0x40a353c09510e6)) (q (w 0x146c01d86a70ce2 0xe9c5d486b08207 0x36433283050206 0x1a4c28d80c11ebe) (w 0xccc7ac85d504a6 0x22a353ceeb00de 0x1aa66058a7f2016 0x29c0d186411e7d))) (q (q (w 0xe6412f846d109e 0x1bc2ea8c770d26 0x30c33887f91dd6 0x146c119425f8076) (w 0xfb420a825f0467 0x12a45878f5f081e 0xccc7ac85d50d12 0xa1212fc06f1dd6)) (q (w 0x321c00484970466 0x1aa412f857903e6 0xf5c060803b01b2 0x10cc34484a9161e) (w 0x3d642ea86a70b86 0x8ce775806f0666 0x3d7c01d81030509 0x8cc1fc8009092e))))) (q (q (q (q (w 0x3d642ea8b0f07ae 0x12a4775806f0666 0x11b431e425f8d12 0x2ea43498f410a36) (w 0x364717825f0732 0x3d642ea80c11ebe 0x1a140378eeb0666 0x1ce4231425f87c2)) (q (w 0x135407382ef0dfe 0x97c1f781cb0922 0x12a458780d907c2 0x170c21984250d12) (w 0x1bc0f385d50d4e 0x1a141998f591dd6 0x294a12fc2331eb6 0x1a4c0e5839901fe))) (q (q (w 0x1364268850b0922 0x190621288d087f3 0x25419d891f10e5 0x34c407686071e82) (w 0x1c0c51b82ef05d6 0x190439e87370e32 0x79c12f83f91c5e 0x36434282331eb6)) (q (w 0x170c21980c11ebe 0xccc7ac85d50d4e 0x8ce182806f1dd6 0x40c34983671fa5) (w 0x118a081c7bb1dd6 0xbdc2e0854d185e 0x26a403785c3084a 0x8cc1d381030e1e)))) (q (q (q (w 0x175435380c11ebe 0x1bc77583331eb2 0x30406c8665060a 0x8ce0d98d068207) (w 0x3eb204ec09d1dd5 0x97e01d80950ce2 0x18d4182809d1ebd 0x1eec12f803b039e)) (q (w 0x1994081833d0672 0xeda04ec0d90182 0x14fc3af871917da 0x3a7452186930a36) (w 0x2ccc232837104de 0x2c3c1eb8599198e 0x27419485cd0f76 0x364254803b0666))) (q (q (w 0x2760378eeb0d12 0x1c641db826f049d 0xdac0d38a690ebe 0x140c27d81251e86) (w 0xca44d8830514ae 0xf5428d809d1b8e 0x3b9a060c59907b2 0x2a8429f40d98ba2)) (q (w 0x97e629884c8207 0x89c79d8ccd0205 0x17dc21284651baa 0xa3412e82e7134a) (w 0x2741098ee71d92 0xbde78a859907b2 0x6a60d48ccb1eed 0x36d42308b491291)))))) (q (q (q (q (q (w 0xcce29f87551352 0xdae78a809d1ae2 0x339426882f71395 0x123c5ca8ab9165a) (w 0x16641ec83d5013a 0x386c77343f99e2a 0x16641eb83e908f2 0x1f0c23783328c6b)) (q (w 0x3c5404e836b0cda 0xcf406c8b328667 0x6a45cf866505ee 0xf541fc82270666) (w 0x18d478a859907b2 0x6a65cf8ba881b3 0x3f2462190011b35 0x5c2478b951baa))) (q (q (w 0xe9c0d48f030666 0xf5428d863501b2 0x3042cc83d907ae 0x3bdc29e40d9813a) (w 0x11fc26287450eaa 0xb3c11386191e76 0x2b2c26e850309f6 0x18cc4fe865f0cc2)) (q (w 0x16640608f1501b2 0x14da060c51b013a 0x2e2c46b84b1187e 0x3660ec86330cbe) (w 0x3b9c0eb8c0f05cd 0x364330824f0426 0x310206cc09d1e2a 0x157c0d4c4b111ae)))) (q (q (q (w 0x11547e340d981b2 0x197c5c586310a6e 0x36604e80d91be2 0x18cc1ef8fbb1dcd) (w 0x156c78a809d0c62 0xeaa113c0d90b36 0x3eec5a583bf1b6e 0x1f0a17bcf150f62)) (q (w 0x19b40c3884f0f72 0xcfc0258fb90246 0xbd418283bf1c96 0x3ff400482f3059e) (w 0x1cec22e84650bf6 0x10942b2870f0ede 0x5c34d8f3b0192 0x1eb426a80d10ba2))) (q (q (w 0xbd416782f31ffa 0x12dc60a86190a8a 0x198c17b83df0916 0x25245c5859b0afa) (w 0x89c06c855b0b1a 0x326060809d1e2a 0x40ec4a48f3b0f51 0x36e40328a7908fe)) (q (w 0x2d2c6b18545046e 0x93c60783df05ce 0x163406484dd0962 0x3c5406c857d0ab6) (w 0x2aea064c0c1013a 0x263206cc98d0ab2 0x324194853112da 0xcec1d040c18182))))) (q (q (q (q (w 0x75c6a78999195e 0x14c44c680d903b2 0x3922064c62f0c9a 0x74422b85a513ba) (w 0x326064809c81b3 0x11644a282cf1b35 0x1d2c6c284ca844f 0xb3e1f385650ede)) (q (w 0x21b440081a30eb5 0xb442a282cf1162 0x3c247068325066a 0x164c113903b08fe) (w 0x266c536857d0826 0xf6404e862f1362 0x14f477a853a859f 0xbde3a2875505cf))) (q (q (w 0x131c42180ed0fd1 0xbde23f82f711e2 0x7444fe8bb1044e 0x89e060851b013a) (w 0x251428c80d11ff9 0xce416885b705ee 0x38641138f09065a 0x140c27d841d2076)) (q (w 0x175416784dd1a6e 0x27431780c10a36 0x89e2e480c907b2 0x1d543a280eb098d) (w 0x36a2167c4e514d2 0xbd4167903b091e 0xf5404c83d90a36 0x89c0f6818f0192)))) (q (q (q (w 0x3862167c09d1a0a 0xbde3178dc70826 0xbcc2bc8e311dc5 0x26c43af84110e06) (w 0x152c81d859314d2 0xb3c23f84591b52 0x3d0c17b830505ea 0x3241ea83d90a36)) (q (w 0x7b40c78099053a 0xb3e04e8d05044e 0x164c24a854b08b1 0x361c19789b1056a) (w 0x2645fa82cf0a06 0xf641ea80c1044e 0x14c404e8d050192 0xb3e29883a0844f))) (q (q (w 0x1b9c04e8f090672 0x13745ac42f78d16 0xca623682de864b 0x21c40928fd510da) (w 0xc1404e83250766 0xc9627d903b09ba 0x6960c38e7d0349 0xbdc1cf8399064a)) (q (w 0x146c2818417083e 0xd9c06483d90182 0x39843f042f7844e 0x254c53443258fda) (w 0xca2199c3b30e2e 0xccc438886d09ca 0x30428d81a5064a 0x10642c9830506ce))))))))) (q (q (q (q (q (q (q (q (w 0x3c241cc839f0842 0x1a2c373862f14da 0x104c81d822707b2 0x27417b89b10192) (w 0x344c3b48564834b 0x21b4168854519e2 0x15f428d8871024a 0x1c72192c09d1362)) (q (w 0x227c43f88b11df6 0x9ca194c5ab08da 0x9ce04e80990a96 0x14f429f84df0651) (w 0xecc38a871712a6 0x15f428d8601064a 0xc9604e903b1362 0xc940c38e7d05b5))) (q (q (w 0x104c0d2832f04e6 0x164c18283670182 0xe7c4d884210832 0xbdc5368f090732) (w 0xf6434586e70c5e 0x696113809d0192 0x371c113c41d1335 0x32604e80c9034a)) (q (w 0x6ac3f9866d1e65 0x14fc534853d1c1e 0x1f7a0d2d03b030e 0xb9a139c7f30cda) (w 0x139429d8e0f1e0a 0x1d1407584c885ef 0x14dc17b83258eaa 0xf54060851b09ca)))) (q (q (q (w 0x104c81d8f3b07ae 0x29943198ee70b26 0x324139859f013a 0x13c04887c485ef) (w 0x233c29f875f0d6e 0x1712048ce0f199a 0x97476481cb0866 0x1ec09480ad01fa)) (q (w 0x1abc01b80910356 0x7840f48a450eca 0x15a42a28551037a 0x180446988d50aca) (w 0xe9c08583fb07b2 0x132429c8db4806f 0x69409480e70306 0x1b3c39d874b12a6))) (q (q (w 0x3c5401b87710ede 0x14dc773903b1dc2 0xf5c1ea80c10a36 0x167c210841d0afa) (w 0x40ec20c8f3b1292 0x18cc2c980c90826 0xde17b8a65013a 0x2f415f88550d3d)) (q (w 0xbc426581b9069e 0x1c0c3a5826d030a 0x1dbc10186ad0d9e 0x1db42b48e6d0ee2) (w 0x2152048c0f703ce 0x97a05ec8ab0cda 0x3b9c11e80370122 0x40ec79d8a650c66))))) (q (q (q (q (w 0x164c2cf84131292 0x32404e86010afa 0x15242b28948806f 0x332a048cf150a8a) (w 0x6961398f77034e 0x259a0f4c46d10e1 0x23e479d903b09f6 0x97678a809d07c2)) (q (w 0x199217bc43316c1 0x11b46644329806e 0x9cc81d863d0667 0x146c194850309f6) (w 0x32401b825d0182 0x9cc192903a8653 0x137428184fb05ce 0x30428d8665074e))) (q (q (w 0xca412f803704ba 0x3cec81d40378192 0x25240ee8a390ad6 0x1d7c367892a864b) (w 0x19b46648d551a26 0x146c33688ad1716 0xca606480c1006e 0x39c0968dd32075)) (q (w 0x97c6ec8181180e 0x1b3c42b809d074e 0x213a1b5cd130ebe 0x204405e836b02da) (w 0x63c664836b90a2 0xca442b8b8b0ff2 0xdc06480c10a36 0x12d45408a4c8653)))) (q (q (q (w 0x27429b848b0962 0x22b45c580c11e2a 0xd2c13643d98192 0xe9c12f81e705d6) (w 0x1ab438187af10ee 0x19b4689875f0e32 0xcec13942eb860a 0x68c0ce887707f3)) (q (w 0x115459d894905d6 0x202c19483d9085e 0x3c5428d809d1716 0x19b445680c11992) (w 0x64c139419d8192 0x602175c37f0676 0x1c6418283b30692 0xf66689875f0d9e))) (q (q (w 0xcec12f8fc104e5 0xbac1ec8877074e 0x30428d866d1992 0xde064819d006e) (w 0xf8479d89672075 0x64c1fc884e833b 0xca41b583d98332 0xdc0608cc90a36)) (q (w 0x18cc32f40378192 0x30604e85990c6a 0x3b9a064c46d10b9 0xca60ec81d303ae) (w 0x29d41ec81991995 0xcec197825f01ee 0x355478287d686d7 0x3c143e143f990ee)))))) (q (q (q (q (q (w 0xfe4336884f0ff2 0xfe60c78199032e 0x52220ccf930a81 0x119422d808100f2) (w 0x1ef41b583f90832 0x11fc63585d7013a 0xdc28b812d0a26 0x40ec26e8f15085e)) (q (w 0x1e61948b9f09fe 0x1d221b5c5cf1fed 0x23c423683f99e8e 0x8dc20ccc511292) (w 0x3c54217903b000e 0x7240328418846f 0x2741b58cc9046e 0x11fc28b8c6b2076))) (q (q (w 0xdc78a842f0a26 0x2e5c2e18f14846f 0x3b9c28b823708a2 0x13fc26e803700f2) (w 0x3c541948b9f085e 0x16940488b4a80f3 0x243c3308f150afa 0x252479d88f10e92)) (q (w 0x11fc04e863303a2 0xdc78a842f0a26 0x185c5678d78846f 0x18cc28182370a92) (w 0x1e419a8513013a 0x10bc26e84ff2076 0xdc78a8329173e 0x8de3198d3a80f3)))) (q (q (q (w 0x145419ac12d0f4d 0x319479d848b04e6 0x3c5403c84bd0a0e 0x35721b5c09d006e) (w 0x333c3e144198326 0x9cc26e8418883f 0xdac69b894900f2 0x2e5203cc09d1e2a)) (q (w 0x1e481d8f57085e 0xca478a8037013a 0x32c0e2861c80f3 0x10cc26a8515191a) (w 0xdae7ab848f1572 0xefc12f8ccd0335 0x18d4599866505f2 0x1e41b5903b0b32))) (q (q (w 0xefe04e80371e2a 0x2b04175866d07b1 0x40ec33282f904be 0x27478a807906d6) (w 0x1b3c01b8515025a 0x108c232845d0e7a 0xc403c819d084a 0xf7c21981c50046)) (q (w 0x18643188329085e 0x8e78a809d0a92 0x2443b7873b11a1 0x332401180918afa) (w 0x10941b5903b077e 0x6744a485b7006e 0xf7c31980790a92 0x10bc04e86190c62))))) (q (q (q (q (w 0x40ea011c3291e2a 0x109401b836b0122 0x1e42a4819d1292 0x9ca048cf15013a) (w 0x79c12f832f1772 0x234439b8a370ad6 0x10941b5903b08da 0x3c540ce8949006e)) (q (w 0xbae03c809d0cca 0x39602080e50251 0x15242a2809105d5 0xd2048cf15013a) (w 0x1cdc51b83250776 0x119420d8ee708ba 0x2ccc66386650426 0x24466485991662))) (q (q (w 0x18c431983df0046 0x10bc21283290c32 0x10cc0e285b70a8a 0x1e478a8549033a) (w 0x69407c4023813a 0x3ff4331409184e6 0x1e404e80230c1e 0x107c06083328047)) (q (w 0x3e621284628183 0x392048c4250121 0x39637a80fd065e 0x40ec048846f0181) (w 0x27401b807906d6 0x972048c3a71e2a 0xdac81d8f3b0b26 0x27401b8f1500f2)))) (q (q (q (w 0x70c07280910183 0x187464883df0c66 0xca40118c150c2a 0x10cc217809d00f2) (w 0x8e01b85151e2a 0xdac81d87a704e5 0x3e742a4819d025a 0x3c5401b85150046)) (q (w 0x1e12048c09d00f2 0x32c03c8091065e 0x186431883df018a 0xdc28a802301a2) (w 0xca478a842f013a 0x1cdc51b8a028123 0x6744a4854501f2 0x24412f8f9d0a92))) (q (q (w 0x3c5403c85150046 0x132a011c09d006e 0x3e439b874701d6 0xdc03c836b2076) (w 0x122c1ef80c108fe 0xca4217809d0046 0x2fda048c2731e2a 0x199415c89490afa)) (q (w 0x31603c832f059a 0x39c06280f704bd 0x1cdc3a38a370996 0xf7c060809101f2) (w 0xca4011847f0916 0xdc03c836b2076 0x8e78a842f013a 0x145a048cdcb1bb5))))))) (q (q (q (q (q (q (w 0x19b440540c1866a 0x8c06040c58ff2 0x3c5403c836b2076 0x306139809d006e) (w 0x23e42c68b9915f5 0x39628b819d0a92 0x1e406083e10046 0x30604e80371e2a)) (q (w 0x3c5403c83e101c9 0x396011809d006e 0x3c52075c0f71cad 0x198a0cec02317f2) (w 0x8c289860d00f2 0x97a0d2c09d006e 0x3ae0d2832f01d6 0x1e41b5903b033a))) (q (q (w 0x394060809d1e2a 0x144c23f8517025a 0x3c520cec0370046 0x145c0ce80650b8e) (w 0x40ec0758023006e 0x27478a807906d6 0x11fc09680e50182 0x8c01b85170a26)) (q (w 0x19611b80a88047 0x3c44131857d0ea1 0xcf45f884511b8e 0x17242818501173e) (w 0x1eb453684dd15ae 0x25e4282809905aa 0x274011862f006e 0x371c2ca80be80f3)))) (q (q (q (w 0xb543d68a6d17ba 0xdc4bc85050132 0x1e404e80230c5e 0x24ec5d583a080f3) (w 0x1eb403c8339065a 0x38d4282809905aa 0x8c01b8979013a 0x3bdc6c28f4880f3)) (q (w 0x251205fc5170a26 0x2fa060c0d301a2 0xce419682d10b6e 0x2e5481d8b9f09ba) (w 0x2b5c03c85d314da 0xdc4bc809d0c5e 0x29641ef40bf8046 0x371c786841d0b6e))) (q (q (w 0x29b45cf8b95017e 0x1e42e9862f12f2 0xdc04e802315ae 0x115c11380d8817f) (w 0x173405f8f0905ae 0x2b5c71a897900f2 0x27401b80230a0a 0x13141f3862c8047)) (q (w 0xb5430c4037898e 0x366c30e40798c6e 0x17542ae80790f5a 0x15042358df680f3) (w 0x1014123409d8a7a 0x138c6d0903a817f 0x36c3fe40d389ba 0x16340d48ba281b3))))) (q (q (q (q (w 0xf9c07b876c81cb 0x21b4618887481d7 0xb64091419d90e2 0x18bc53641a58252) (w 0x8de14e8098844f 0x2ab2123c9950985 0xf84230425d9df6 0x89c78442638af2)) (q (w 0xb3613e85ee8573 0x254c2f7867d0a7d 0xedc38a871713ae 0x14fc05f853c85b3) (w 0x1c3c3aa83b50766 0xdb436386c50d86 0xbe60048cfc85d7 0x262192c6011749))) (q (q (w 0x17c2196c06f0556 0xcbe205840d122a 0x254c6ff814d011d 0x3c22047c4750d6a) (w 0x266c1138df105ae 0x15247ce414d9c6a 0xcce7a386ca85af 0x295a19ac18308de)) (q (w 0x24fc0f443398642 0x1964310857d10ee 0x119427987a313ea 0x2c620480b08777) (w 0x13cc2a08db10775 0x21d43f090130a8e 0x205a1ddcf071072 0xa5a1dfc0fb01fe)))) (q (q (q (w 0x2e021ecc2210fca 0x9bc66c4405971e 0x13744b388668813 0x1b2c39c8a971b6a) (w 0x123c58d440d8302 0x584720800a8837 0x13740118be7200a 0x146c2a7853d10ea)) (q (w 0x58643585190a26 0x21d420ec3a90045 0x23c444584e31072 0x10943f0816108fe) (w 0x11bc3e28cdb0f4e 0x1d54206846503d2 0x1b2c36287470e72 0x219c01481810d92))) (q (q (w 0x33bc20d8cf110da 0x35320b0c02b005a 0x6e399801b085a 0x1d1c47880231a91) (w 0x6c2338db50e6e 0xea44278c57026e 0x2194434888b1072 0x12fc29e401b902a)) (q (w 0x26a436787550306 0x109428d84630e7a 0x103623f85190a2a 0x16ac0b0812d0036) (w 0x33c44368867002a 0xac0168cef0836 0x1ce418081848037 0x13243a687490d9e)))))) (q (q (q (q (q (w 0x7a4601887682c3 0x1ce46da866d0046 0xc0642788670e92 0x21c44d78ae11589) (w 0x1dbc43a887714ae 0x91c5cf866d0f42 0x11fc2898425085e 0xea4427830111e2)) (q (w 0x58407b817b1072 0x21b4433886b09ba 0x1e4349417b99e2 0x20e428a8bc902be) (w 0x58447880f708fe 0x53203cc18709c6 0x1e603c88751d22 0x34cc41c847f0dc9))) (q (q (w 0x3b1c20d88670752 0x21b4433807910ee 0x5ec0918cf1137a 0x106c77b8187199a) (w 0xac010802d19de 0x3dba03cc01b0052 0x1094289891b1b4a 0x1ce46da846303d2)) (q (w 0x21b443380790e92 0x106c00d8cf1137a 0x1e6015802d19de 0x376c2e580530789) (w 0x3dc0f3847f030a 0xea40a188390a32 0x118c3368425109e 0x1d2436787030e72)))) (q (q (q (w 0x5443286010e9a 0x3b1a0b0c41b10ce 0x5ee29888770752 0x4a46da83050121) (w 0x79c26484dd0a72 0x5840bd883901ee 0x33c403c853110ee 0x6c0c389bd1dee)) (q (w 0x33bc436841b10ce 0xa40158021005a 0x17c09e88168037 0xae00d808a8043) (w 0x6c010851900c6 0x1194204826a80f3 0x1ab439c8db503ce 0x3bdc3a68749008a))) (q (q (w 0x3dc44584cb199a 0x10746a0405780ae 0x6c67880571072 0x18c6008561097a) (w 0x1e423f8495102e 0x8600d886b0042 0x10b439c84391b69 0x4cc81488250d96)) (q (w 0x3d43518733137a 0x21940998e5701e2 0x222a02bc7fb102a 0x213c1d48839137a) (w 0x146423f8cf100ae 0x12f42d5804d00c6 0xae01580210ac2 0x8c28d854f10e9))))) (q (q (q (q (w 0x1b14212875518d6 0x26f44279029104a 0x1fec2b084bd19e2 0x17c40b8145102e) (w 0x6c010802b025a 0x1524030808a8043 0x8600d802110da 0x205c06682d71ba5)) (q (w 0x21ac2a480611932 0xae01088670036 0x17c40b80cb1925 0x84433848f0036) (w 0x18c045402b8056 0x84433802b146a 0x14140a6401b8036 0x34941058dc48043))) (q (q (w 0x24742e3402b998a 0x86c6f740578b7e 0x319469b83de80c3 0x11f4644890a80f3) (w 0x13a048cdd5091e 0xdf4400414d84f6 0x138c2624161916e 0x566317815882f7)) (q (w 0x3b32105c3231d09 0x308a123c1d303ae 0x2f541d0430184fa 0x17442e143238d22) (w 0xf1678c8ab88743 0x1026210821b0b51 0x1d7c38c867b0765 0x116e29e879b08af)))) (q (q (q (w 0x117660f87970c31 0x11f66ce8d9b1989 0x1992258ce050ae9 0x1d7225fc59b1832) (w 0x130e1eb84f7090e 0x1bb2280cfa90eb9 0x9fc5f48931011e 0x2f6c18b8aa4811f)) (q (w 0x62c0c0427f81d2 0x141e15e8ce08317 0x21cc18f81a71649 0x244a29cc4f3011a) (w 0x39e446485cd1f3e 0x232229dc06f0a36 0xd9c2a3c67b1a5a 0x14ec3cd80890c3e))) (q (q (w 0x13cc29c88c100de 0x21cc3f781a7063e 0x187c2a34539811a 0x212229dc36700de) (w 0x151e367841d1272 0x21cc0d3853d0ebe 0x79c4bb4551811a 0xc3c2c680e91166)) (q (w 0xea425f884914a6 0x15a63f7808d10e6 0x11942b48d131181 0x13742a3875f0a7e) (w 0x1fbc0d380230aa2 0x14e4463808d10e6 0x15462988da48a8f 0x15a61c785db0d25)))))))) (q (q (q (q (w 0x3a0a2d2c3a90185 0x33ec2db88c91b4a 0x22cc2c68cc51a4a 0x171628d81dd03ce) (w 0x3fbc2e2826f02ed 0x234439830f034e 0x2124011806f118e 0x14e44638547083a)) (q (w 0x13c433a41778fde 0x96c16c844309da 0x228c440846d1cb2 0x9f403785ab034e) (w 0x275c4a9808d10e6 0x230457b87150e2e 0x1074424830f02ee 0x231c2a380230686))) (q (q (w 0x21cc3f781a70a72 0x14940714177811a 0x20ac236816d0a36 0x21cc13e88a31102) (w 0x2dfc66b40e3811a 0x13c0b6873d0a36 0x38c403803b0286 0x25445188811056)) (q (w 0x38e046887304fa 0x338208dc1ab0235 0xf7c016807b008e 0xe423b80ab015a) (w 0x2122016c1ab114a 0x3dc3ca42d98b4a 0x212424881e71122 0x240a286bb0a32)))) (w 0x171c10f88b3012a 0x23bc06f0a9a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,14362787926),(13,1094503914953367616),(16,1139547611231650008),(17,2039994),(18,15704932439),(21,9187564045975429071030),(22,2698718237117373456870767825206599292149620850),(25,1044962122311057576),(27,12618608874393092939858),(29,16241868957),(35,72845750544066088493457553),(39,130869909619371662828126240),(43,8670987639217533354032),(44,626464157735231702525732356240),(45,6494024117452704669832),(48,128102769434758),(50,9187573052624592257192),(54,931005871429744064899861381174),(55,1982698),(60,8966176092744169758924),(63,62871706577759590912499848),(65,118210990121095),(67,1179791),(68,544986136809275417),(70,16241926258),(71,508929849784770577),(72,133605092892816),(73,22416023632),(74,16241279009),(75,995394484165582994),(76,1917106),(78,123323420671525002253189152),(80,12953460790),(84,1058470170803470504),(88,136128400686889749762659555718424179056646),(89,1139544311153041589),(91,1020135437826175646525613670425),(92,103375628089503363965288518),(94,16912957541),(95,25942769225122153660669548427196984680334556897306),(96,1139547611231117459),(97,16241868914),(98,138550948626460),(100,131953878245434),(103,9187568535829147361433),(105,1094476973093101657),(107,4239521317094072713489885368041616),(108,56826413324833400894414988),(113,16241279089),(114,623997044361412295409798979784),(117,468430991934292023),(124,22416023622),(129,414375151149826080),(141,4462667441651053929332178511077516),(146,128655746875456),(154,14351864159359312551942),(156,163425615864559321056148537350),(166,130869909619371661888585745),(169,963875885856792665),(170,138555110015096),(171,193528610037792),(172,1139547611231527100),(173,94013613490224),(174,1135035758756839558),(176,9298194926832661831741),(178,62126769528864),(179,62871116281940435107168392),(182,4169414571203060310050),(187,16241590386),(189,1540297598853333062),(190,2066283061724913549334),(196,1134992876326101017),(197,157232109142033),(198,292766414593564689),(202,35737886310417),(205,990848548709261344),(206,911198831170329078187952701488),(207,277330306866150144393750085666),(208,97019986670152698812366865),(210,7969808679346279465096),(212,8892375604000712237256),(215,508942495980453914),(222,194621209395299),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(227,1139535512979595432),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,16242262243),(244,131954280898624),(245,10847144912192706764806),(246,128655343976476),(249,100066833784966),(250,126456052383911),(251,1117024664419754118),(252,126456052375686),(254,15704997989),(256,292766963275612177),(258,76473745627647470988599449),(259,15238852613418789388320),(261,55315034689386229911437448),(266,968389930576674995),(272,1139543212648169648),(274,264949393987766173110248816646),(275,1139547611231617193),(276,1139526167331815457),(277,1693488165703065656),(278,10994736881380184383498),(281,3894658450784515487461556115030152),(283,1916979),(284,23018602518),(285,1085497268072366249),(290,12483125315),(291,128658229903540),(292,4103505916690493054526937070523963172245274690),(293,396364601467600918),(295,132505983983792),(298,29058400278),(299,15704997955),(301,193521630511136),(302,594280736224077410239720456218),(303,138550948839478),(305,1504329834394075216),(307,1360149214235279398),(313,138550948593688),(319,4464359791306953932825),(320,1139545409993547963),(321,123616834470152191827386402),(322,990907379225952402),(332,594274090083926924079702065292),(335,950361788171845811),(337,26391097901078),(338,11289920815357093109778),(346,837769598330101906),(347,1089971177462849682),(348,76473745663674070930456748),(349,1089973376620322962),(353,62128581591072),(355,562998336295469085),(356,931043344219167655751412547668),(358,1657386792527724609),(359,76472712416300919709663404),(360,9335174031210683580598),(362,139102986346675),(363,1094503917570711699),(364,16241279030),(365,105563586428961),(366,1445722007014137888),(367,463919145969909792),(368,35737819283481),(371,12987588797365410824280),(373,47688082817545139010342545629609435162),(378,102266997989527),(379,1094503916496986251),(380,1094501167717859475),(384,4169432583403486060576),(385,869298093518168209),(400,1139547061408899277),(401,76473561092630749182853276),(402,9298280541962477576307),(403,36574286102347181071794201),(404,16913309882),(405,1860102650487038007),(406,15705006261),(407,34155438284886500071178257),(409,157786831511632),(410,463918592522633233),(412,76473708765689471985025241),(416,1094498968694907027),(418,42041297796418856933272514776873041942),(424,1504321037226557463),(428,9187577560622870315190),(437,1094503916833013975),(439,1135009371148263485),(440,1085492868750647441),(441,7084252354570109820987),(447,138551351017505),(448,1058466872469971101),(449,9187523510829668024489),(462,1139544310817661106),(464,1085496716369961130),(477,74962071650612846535794752),(478,292766414593671200),(479,7932964726946336424000),(480,139104530112690),(481,1139531665762771132),(482,76171477315281166639186055),(488,16913350849),(489,626472924476817994562544238760),(492,76473450479729097831710864),(494,139102651064474),(497,47833655017494),(500,1121528812594897041),(501,12027736550504451858438),(506,128655746875425),(508,188573157089360),(510,1540287703248683063),(512,8412584594056007590023),(513,62127373287446),(514,76473561187229433383305354),(515,277330306866150151540777033762),(516,136355549880457),(518,693602176941473824),(521,133606300901577),(524,56630755123225),(525,133605092352135),(526,2039991),(527,138550948528144),(531,9335133469124001595504),(534,1486246156249423882),(536,136352327729185),(538,9150449853955188408377),(544,1121529912307687559),(546,138554170146849),(549,9335151504415446753448),(550,12987588791863557406752),(551,129206643695786),(555,13023964330318157512736),(556,1139547611231699154),(557,37783396389402548013301792),(558,614091709883496945490031198354),(564,12175360053685749637130),(568,1085494517279621265),(571,73148498498788910395498610),(573,35738154885145),(574,75264524642111064458494120),(576,8855405529915917942896),(577,138554170064950),(585,9150666030035837517881),(591,614090803521092542702476001312),(592,1121524965713928361),(594,118761685950614),(595,1040442028130115750),(596,16242024634),(600,1044962122311057585),(604,76473450466229295408275632),(605,35737819299865),(607,1121528812863619241),(609,1121529913314828501),(628,207263780757536),(634,1288162546549669975),(640,1035946675981140177),(642,1139547611231649965),(643,1089965679098871861),(659,307039356319737415769300418588),(661,37887480728195765903539943364824760456),(669,1090003608827478077),(673,1139532213973860380),(677,15705358563),(678,16242229475),(679,1585333595462623264),(680,139101778436253),(682,307042076882487431396084695084),(683,64986551913254707258335368),(689,564565645203929936007949082760),(692,1139543211641364653),(695,128655343878160),(696,126458267099283),(697,1044962122311319761),(704,2454431560583041301546289728946210),(705,94011465662490),(707,13282160193960348811304),(708,138551015473216),(709,139104932765884),(715,134156727574675),(718,1089988771125084306),(720,1117024664621465800),(721,1117024664621465768),(722,16241844338),(723,74962293209726508034818248),(724,1117024664621220008),(726,62128313122848),(730,4464621029225822470182),(741,26297162157928486757777430),(750,9150670557827942711496),(752,9298280542513307295960),(753,9335169526511208628397),(754,1135039063399170220),(761,139104060244156),(762,238054401114138),(767,226505569992736),(781,8670996648071894638746),(785,126458670014677),(786,75264524574524632911257745),(787,508966135883333664),(789,34712057819312087065533747433496562255796153753634),(790,1035927976699158551),(801,1135043461982863572),(802,9335169527061367193780),(803,1117027414004367540),(804,76171514204273961841918163),(805,1135043461982617780),(813,23689691162),(814,9335142504913243177129),(819,623997044361407791259945992392),(826,2515301073221988146218706173182010),(831,4464634533977860276256),(834,133053390700598),(844,14351864145614343323654),(845,1135019269840666778),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(848,14942159955973048975366),(849,15089733908562725388294),(850,15089887040847405711394),(853,41377130217061116285878842228112162930),(854,3547439),(857,9335079437474216935456),(860,14499591230488700059682),(861,126456119214201),(862,3449113),(864,19260588070),(865,3416349),(866,3383583),(870,963869287847886934),(871,3547423),(872,14647165183078376472610),(873,14794739135668052885538),(874,14499591248083033849922),(875,1585333595127021600),(876,1801508028320399418),(877,7564079388915934544008),(878,3186983),(879,3186987),(881,1819522426829881402),(885,3481903),(887,508963937866612774),(888,3186995),(891,1585388572990169120),(892,1589801458478759958),(893,1139544311555612853),(894,4464404830053416124454),(896,2810167),(897,3547447),(898,626472924403030996824612020377),(899,132506721067057),(901,2515266397298923014271456770277404),(902,1035908187906162790),(908,3547457),(909,3187043),(911,1837536825339363386),(912,14647165200672710262850),(913,3187015),(914,14942313105852063088706),(915,15052993570294320398402),(916,3285347),(919,3187019),(922,121503618621465),(924,3481935),(925,3514703),(927,3187027),(929,35738087718944),(930,3383639),(931,3449175),(936,508966138500808736),(937,1089951383434608754),(941,508966138500841504),(942,1035946675981140168),(944,1080944184179867760),(945,702641815480746012),(949,2941263),(959,76473745654671270527770769),(960,76473708765689471985008826),(965,1139536064614637756),(969,62476231120297846563851675032787419202),(970,23092294582294),(971,136355885326525),(973,4464634533977927385120),(975,1751976678219415627),(978,564567458592767445992035500180),(981,299616552525258930575983132742),(982,1026919683100868776),(983,11806208973589243494429),(986,3416445),(991,133605831188693),(996,65289410557456870878118033),(997,810742502202146832),(998,1035927979517337616),(1010,1139543212648169641),(1018,133605831123122),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1036,463924643527843888),(1037,14315123807345938333762),(1038,62128312811546),(1040,43985431429146),(1042,40686628110362),(1044,9298244509318241714380),(1050,1135006073687965820),(1065,1117010367815032890),(1092,62871263855890825760309384),(1093,391858252256043040),(1097,126454038577185),(1100,1035926881885814886),(1126,13429788191944845393964),(1127,131954281414705),(1128,1504264404861640778),(1131,125359158403281),(1132,3383655),(1133,2941249),(1134,2629919),(1135,292766964819116057),(1136,121508719665298),(1137,138554706690072),(1138,792357796324581029851909455904),(1139,1117024659184681049),(1141,2941215),(1142,1292568830941724704),(1143,3449209),(1144,1540287703315832914),(1145,1135039060378615857),(1147,40686628110358),(1148,1094503917638443206),(1149,1026940026482163865),(1150,3383599),(1151,131957033410763),(1153,193519952724033),(1154,13872496542763753201752),(1155,2892063),(1156,23689691158),(1158,36573843430029008950460454),(1159,3481959),(1160,1026940026280878283),(1161,1139544862318485724),(1163,2515288693821595256373964144181282),(1164,1360143716006101034),(1167,1441214007528063008),(1168,188030850195478),(1169,8855301932278463569979),(1170,1040450275608043655),(1171,7084342435913606955041),(1172,1094477525801844870),(1174,118211527385238),(1175,126457864577158),(1176,26391097901082),(1177,1135012669683376192),(1179,157233854021657),(1180,19193585689),(1183,1139543212648366288),(1184,76472675527300427052957836),(1185,1121523864993988761),(1186,1139547611231568050),(1187,1139543212648317130),(1188,138553901662310),(1189,292766964349403158),(1190,851266649557827642),(1191,1121530463808848073),(1193,3514721),(1195,297137347494756763937762803746),(1196,43985431560234),(1197,3449143),(1199,86322065752122),(1200,74962367019223544285446278),(1201,1134987379708313724),(1202,594245071879327059109264850984),(1203,133605160050886),(1204,3394597262067920928800),(1205,75264524642103368145567896),(1208,36574286084320138514333728),(1209,806238351946498182),(1210,508942495712067609),(1211,252231818252910614),(1212,16980418780),(1213,2810143),(1215,123617277192009961460531234),(1216,2547999),(1217,18438295717155610491568150),(1218,1292563332980850710),(1220,23018946630),(1222,139103523545288),(1224,1117010367546597430),(1225,2892119),(1226,3514655),(1228,16980418748),(1229,1139547611231617208),(1230,16309330098),(1231,166583595663392),(1232,118761685434515),(1233,1139547611231699122),(1234,1094504467595583658),(1235,292766964349452320),(1236,3383631),(1238,9298280537558256320614),(1240,1139547611231748312),(1242,1139543210634641553),(1244,396364600662294550),(1245,8966180598543021482163),(1246,12886179873),(1248,13208413754460270542886),(1249,292764765326147606),(1250,7563885732483294199948),(1252,26390829465622),(1256,1035930179346415643),(1257,16711983288),(1259,3481969),(1260,129206173802669),(1261,10335445067),(1263,972895731307823254),(1264,1116998273120780461),(1265,864792845160382608),(1266,68916704763853643288092822),(1267,1026938926702100680),(1269,65289669010057027776749704),(1271,247725470114955286),(1272,9335174030110903435477),(1273,76473745663680668939722921),(1275,455612715245090992391564951686),(1276,9150639008432972570679),(1277,292766964349485088),(1279,1116976274834137143),(1280,13872496542762075086873),(1281,1612345298024710199),(1283,129207784136843),(1284,5132063721132078088643744392986760),(1286,1139543212648317098),(1287,1139536064144818376),(1288,118211057508499),(1290,1445686270402904086),(1291,19647258430258388293386262),(1292,4464359791307155259417),(1293,120960373448851),(1294,139104060407989),(1296,1040432130444902538),(1297,7464719092241632526356994136080416),(1298,1085497268072218825),(1299,50582501195793),(1300,128657626120331),(1302,108208048433055081740124230),(1303,202317723664432),(1304,131951059542065),(1305,1116998270905163831),(1306,133605092835482),(1307,3449191),(1308,118211594215559),(1310,119311374590104),(1311,15906463915),(1312,128657626120396),(1314,133605830877331),(1317,1085497268072161446),(1320,58337054090517623562469515),(1321,75264192533143952200892568),(1323,9335137998015148269772),(1325,1585329197147226129),(1326,1099011914909311159),(1327,133605160050838),(1328,139103993176218),(1329,8412683683694915035271),(1331,133605831123098),(1334,136905573990569),(1335,118211594494102),(1336,596758433233301074223644999712),(1337,1080982122230399088),(1338,3247018815222586753046),(1340,14094540954),(1343,127007620407462),(1344,1099011915513651410),(1345,252231819058216982),(1346,11806479192865420607517),(1351,3247018814125625311254),(1352,132505110650929),(1354,157785824821280),(1355,48383880593434),(1357,1288061931168702486),(1358,139103993348301),(1359,129207784259723),(1361,396360752640344096),(1363,396360749821411350),(1368,193522167259168),(1370,55616491349509745386070151),(1371,562998336295403549),(1372,118761685926023),(1373,134156727894231),(1375,15906521293),(1376,1288077325875019802),(1378,13208413754460270772294),(1380,508942495779209248),(1384,8966176093294126874824),(1385,9335110968719057592490),(1386,1121530463808970968),(1387,1139547611231781084),(1388,9335174031210750705864),(1390,74961333870937287085711431),(1391,129207381934285),(1393,9298276039463033012434),(1394,4464634540574997348384),(1395,50582904193056),(1397,1121530461929537689),(1398,115462278439051),(1399,1396163716999209010),(1400,139104530301141),(1401,1121528814205984976),(1402,1139544860908806301),(1403,11806425149669825052697),(1404,9298240006267967611082),(1406,118761685827607),(1407,2434166482744992868098160277864488),(1408,1089987120515678387),(1409,849303339624973870246088081440),(1411,710650428004830577800832614425),(1413,1292580925569687590),(1415,9335174027361922941128),(1416,85217117782048),(1417,9187564043226314358984),(1418,4169432579004432842784),(1419,1139543212648267957),(1420,9335169527061367455956),(1421,118211594018951),(1422,3394597262067920928797),(1423,931039717331005828323848421448),(1425,70427898814747242860322966),(1426,508955140767023136),(1427,139102315061402),(1428,1085494518957547718),(1429,1085494518957662409),(1431,8966203116541158547657),(1432,132506990485703),(1433,132506990485680),(1435,1085481872358776937),(1436,623996742166823858302160109778),(1437,1094504467595583690),(1438,1139544311555875029),(1439,1044962120432017577),(1440,1139544311555596466),(1442,129207381745803),(1443,129207381500043),(1445,132506923581645),(1446,8412584596254762442891),(1447,968389381894381703),(1450,118761685434439),(1451,297137347494716231541116469282),(1453,139103993176251),(1454,8892371093253520957623),(1458,127008761258150),(1462,1040450275608019079),(1463,9335137998014275797193),(1464,414375148330893334),(1465,1139543212648243401),(1466,11437508310082001494038),(1467,1950157048700657686),(1469,1089992070465749194),(1470,76171182131347189529133243),(1475,9335137998015349522633),(1476,534854176828936409132123234440),(1477,125359158263965),(1479,1139544862318362829),(1481,1085497268072161425),(1482,1121521666105204940),(1485,1040450275608289415),(1487,1121521666105114777),(1489,623997044361412295409798979800),(1490,9298280542513911234761),(1492,1121523865061171353),(1493,133605428011155),(1495,1139540462862344349),(1496,1139547610493149365),(1497,1139539913106481325),(1498,1139547609687875765),(1499,1062978719843852475),(1503,134706416558269),(1504,1139543211641249949),(1505,1139539913106366621),(1507,9335174030111171870889),(1510,9150404801458388541468),(1511,62128312811542),(1512,9187573055923731357912),(1513,8892393620597372199057),(1514,139104597278893),(1517,1288059731944095769),(1518,9335174031210213744855),(1519,515041091276016255618669183112),(1520,27716616262),(1521,1026935627563204762),(1522,13556752467),(1523,1121529911972421813),(1525,53199119357155448965939336),(1526,136904768684089),(1529,76473745663681218561597640),(1530,9335174029561348718773),(1532,1058470170803519626),(1534,75264524628593670587252920),(1535,111611974123661),(1536,1026931779137937562),(1537,9335169526511544508630),(1538,64383048328715367900954771),(1539,157236001693728),(1544,120960373383315),(1546,1121529913046376658),(1547,193528878473248),(1549,136354006221005),(1551,851282596369686674),(1552,1139544311555858619),(1553,4169432583403485921312),(1554,62128313155616),(1557,1121523315305160857),(1562,1139547609419415733),(1563,76473745668182069678473425),(1566,1139544312226742453),(1570,76473745654662473696542925),(1573,869296444452053046),(1574,116009685147786),(1575,1116992773347090489),(1579,15089733922307694616582),(1580,11806479223652350337056),(1581,14315123796898967068706),(1582,14905419607257672720418),(1583,819754099772031030),(1584,123617129618052973334986786),(1585,133605831155925),(1587,7416487435122425118868),(1588,188572150399041),(1589,14765605011),(1590,396364600662294553),(1591,176479200280608),(1593,1540279456911474743),(1596,129207784546474),(1597,73450914551760238665187532),(1598,73450582312183234219262006),(1599,1121529913046163637),(1600,1139543210836074669),(1601,9335169527061300076717),(1602,1139536064144801946),(1603,972895730300936330),(1604,114912589840528),(1605,8523422700980447428758),(1606,98416425255046),(1607,1094498968695120058),(1608,8966135548799832473746),(1610,1035946125889290374),(1612,133605831139506),(1613,133605831139509),(1614,1121528813870252205),(1615,8966135551548611543186),(1616,1040455772025569414),(1617,1040450824424702118),(1618,1026938926634582166),(1619,3209985700644520198170),(1620,8523422700980582056135),(1621,255045873673483131460744527882),(1622,1080966174814453809),(1624,11031603344631304355874),(1626,126456052375695),(1627,1058470171004715162),(1628,1040455773099180175),(1629,1040450275608436886),(1630,120960037904523),(1632,9335147001364501561498),(1633,139102516641946),(1634,1121528813870399654),(1636,138554572750960),(1637,138551350526011),(1638,12886081569),(1640,1080966175620202523),(1641,1585335794216992797),(1643,22415286346),(1645,183625354764362),(1646,391843957598208032),(1647,12323506031599903498314),(1648,1089970077414260850),(1649,837768498281513018),(1650,1121514518809747640),(1651,864790096045736000),(1653,62871559003796005113151628),(1654,1040455773099180166),(1655,1094503917571063974),(1656,1035945574924869696),(1657,1094503917638443174),(1659,65289410570967669760229511),(1663,128656954572938),(1666,1139547611231781052),(1667,435806883542358030672054009992),(1669,7969961829223346929810),(1671,76171514199766513923932342),(1672,14295900304),(1673,193521630543904),(1674,13577348635934797389872),(1676,1085494518957547689),(1678,65289410719586457463455889),(1679,3247018815225808371782),(1681,869298093518282912),(1682,1121528814205984944),(1684,1139547610761617589),(1686,1139544862318485692),(1688,1612345298024849463),(1689,120960373448861),(1697,136353804386393),(1698,1049465171511795922),(1701,22414934033),(1702,3800425643785635577926),(1704,10335526995),(1705,1139544311152943261),(1706,138548935098401),(1708,9298276039463032750258),(1709,1139539913106628796),(1711,102265051635847),(1712,129758144340138),(1713,132506923409578),(1714,131953609809974),(1716,50583440719894),(1717,121501940711446),(1719,106394770104804031305351197),(1721,1612345848116207671),(1723,1135033558256771143),(1724,9187573052623585460403),(1725,157787502739504),(1726,9150666051479267508390),(1727,9298276032309361516649),(1728,1062978719843827884),(1730,117659959230487),(1731,76473745663674070125183129),(1732,9298240006267967209642),(1733,391843407372533792),(1734,1116991675178483832),(1735,1053967120931905690),(1738,819740354534367366),(1739,76473708765689469635879093),(1740,9335169527061702738093),(1741,124806650757288),(1742,1026919682631073959),(1743,931005871798895159290219675704),(1744,133605160050823),(1745,15089733908563463725062),(1746,120959836577949),(1747,129206710657163),(1748,8412710711340798935190),(1749,9150553451042148909206),(1750,1135043455740772441),(1751,136903225057464),(1753,122407429003676895716900930),(1754,183625354764368),(1756,133605092581515),(1758,1026919682631098536),(1759,5132066196407472442726687203328169),(1760,837768498281513075),(1761,963872585039691799),(1762,9187564043226314096808),(1763,1139547611231748280),(1764,1116994972370542650),(1766,1139544861982597307),(1767,463901001410412566),(1768,1117019163639873575),(1769,1094500068206264470),(1770,133605092892873),(1771,133606300901530),(1772,62128581246998),(1773,1396163716999208998),(1775,1139544311555645621),(1776,1139539913509134509),(1777,35737886179345),(1778,1441214007528095776),(1780,968367938397724810),(1782,8892389092256384262289),(1785,14942425704639981224002),(1789,49519706133885707933737775932218081319),(1791,1585329197415661585),(1792,166033168457776),(1793,133605428256915),(1795,14351864157160289263626),(1799,16107307089),(1802,9335137998015349260457),(1804,9187577548526832779416),(1807,2398324453952173842454),(1808,1360214646317441072),(1809,9335137994166387581104),(1810,1085496717980688557),(1811,1860019085119848470),(1812,157236001505305),(1814,9187577559522083152025),(1818,1139547611231649980),(1820,1121530462130839705),(1821,1139547609419391129),(1823,1121528814205984849),(1824,75263602025642968384438417),(1825,1080963973643952151),(1826,1139543210835968173),(1827,8194885798074592952549514999496733),(1828,9335174031210683621558),(1829,8892357563211104788625),(1830,9335169524304802873450),(1831,15369650290),(1836,202317723697217),(1838,508966137695313952),(1842,126456722931745),(1844,15052993575241854238749),(1849,1121528813870317752),(1850,75264155639664602150125704),(1851,9335137994166387581101),(1852,37783396393906147640672288),(1853,76472675437228434505547921),(1855,96723363809133160428929056),(1859,76472675473257231524511897),(1860,9187505471138766872729),(1861,19194404896),(1862,1085494517749383337),(1864,9335174031210683146397),(1865,62870046285209169762017416),(1866,22414966801),(1868,12987588791863825842208),(1869,194070983606320),(1872,1121529912375025817),(1873,227056064061520),(1874,138554573144176),(1875,13872496536164938293303),(1876,8154420235271450837128),(1877,13097638688034136662050),(1880,74960116241692341310070841),(1881,810742502202245148),(1882,1121530463137374361),(1883,1139514620849135674),(1884,1080962878159519856),(1885,4464621029226292314160),(1886,7084369463005371957271),(1887,41210449345230768672792641907717226632),(1889,864771402066083873),(1890,105565599457344),(1892,1026919682966642856),(1893,102265050841121),(1894,1053944579467083944),(1896,1139543762806513837),(1898,1139535513248047272),(1900,136355146842232),(1901,10470162465),(1902,9335151511563211907253),(1903,15704998013),(1905,128655344189494),(1906,157234122432534),(1908,16913416251),(1909,16913416378),(1911,1090003616747274445),(1912,1058457524204880006),(1913,76473745668169972097417368),(1915,12886147105),(1916,10470228001),(1917,1080990361923018823),(1919,1135043456009175133),(1922,869295894763380881),(1923,1116998272919207993),(1926,626472924476808980763803721880),(1928,131957100331120),(1929,9335137998015013798060),(1930,16913350842),(1931,128658297012326),(1934,1117012018358452376),(1935,133050571571281),(1937,1058470170803527819),(1940,6936696433976766767243),(1941,1135006073687965811),(1942,138552827338838),(1943,163425616196627736531044589574),(1944,1080981568514555993),(1949,1135033562417520711),(1950,102264246001680),(1952,133053390454808),(1954,508942495779176480),(1959,1135024762164027481),(1960,138554572169328),(1961,138555109081203),(1963,133605428486346),(1966,131953878524016),(1968,1117024663345430617),(1969,136351925076083),(1973,120960708993171),(1974,9298240006262598221958),(1976,118761685704851),(1977,183626025984087),(1978,1657386792527921217),(1980,1080966725309087856),(1982,7453178208505624264726),(1983,120960373588107),(1985,9335137998015013822650),(1994,19194372128),(1995,463919145969926218),(1996,914287355111333970),(1997,72846304000435343800713398),(1998,133605830647955),(2000,133606368051413),(2001,74962256293718157952106630),(2002,73450766964290252902662348),(2003,9187564043226314383574),(2005,534854175943384603354314457224),(2007,1103515514134028467),(2008,69520318997255801788432406),(2009,118761685377159),(2010,128655746220065),(2011,9187573055923462799541),(2014,9335174030110903435433),(2015,11437526317883373985814),(2016,62128581435417),(2018,15504023734),(2021,2066283055127843782678),(2023,1139543212648112304),(2027,4381461043096104420541146531512456),(2028,96723215973969593341706272),(2029,8855256894083166642233),(2030,8892168412026620747834),(2034,6174621713),(2035,1080990366620844071),(2036,166033839628330),(2037,1049400842832805920),(2038,9187577553474769576146),(2039,252231818252910617),(2040,463901551635988505),(2042,9335137998015148130492),(2043,1121528814205796521),(2045,8929057396574412693618),(2047,463901001544712214),(2054,69521130654015936266649632),(2059,15052993573043099418649),(2061,9187577559522083528914),(2068,157234122457117),(2071,9335137998014611366099),(2073,76472970796830287020474400),(2074,193528878202912),(2077,14362820694),(2078,14362001441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568089 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a40d28ffb0059 0x167425581ab11f6 0x229428c869b0a2e 0x14f2016c1770072) (w 0x1d5434183b30c9e 0x14941be87b50e1e 0x60440386c70d8a 0x1d4c016812d0286)) (q (w 0x171c2df85c908ee 0x23443980951e46 0x2304037854d1696 0xb677588c901c6) (w 0xf841f389e51121 0x22940968511104a 0x2d2c4598177012a 0x38c460806f0a9a))) (q (q (w 0x298c3a94477884a 0x1d7229cc177114a 0x23ec29c83ef13ce 0x14e63a98177114a) (w 0xf9c271840d1f2d 0x119c2c08564881b 0x27429f81bd09d6 0x2ac43528df30e36)) (q (w 0x9c413b8c5d18b6 0x1c64027875518b2 0x20ac231873d1352 0x21cc04a88a31102) (w 0x151e03785ab011a 0x151a29cc4910a71 0x134c1f084630ed6 0x103444888fb0a72)))) (q (q (q (w 0xb4212843308ee 0x5dc04a88a51192 0x1bc2a68b4b1166 0x2822016c0e31182) (w 0x3b242ee84210716 0x173449f8781141a 0xb411087e514ae 0x2d2c3268177114a)) (q (w 0x38c460806f0a9a 0x9bc10f82a2805b 0x1322206c221141a 0x3c8a210c3e709c6) (w 0x3ec3a984778866 0x3bac210889101fe 0x60c3648747081a 0x22cc2a6802d01ce))) (q (q (w 0x2304037809502ee 0x67c32a402d81c6 0xedc29d82c104e2 0x20ac1888a830766) (w 0xb42b080e31182 0x2ac438786c911de 0x2540c186c50eaa 0xb0616c808d10e6)) (q (w 0x39e422d42d981ce 0x8d46b1440d8622 0x12141f6875307be 0x135426c8b6d0922) (w 0x2324775840d09ba 0x21cc0378095114a 0x212407b8891011a 0x38c46082d90b4a))))) (q (q (q (q (w 0x30a160c02d0582 0xa346708a251b2e 0xb0411087e50b9a 0x38c460806f005a) (w 0x14a4817402d8c9a 0x24c2ce40c38d66 0x2a5c3aa812d1352 0x123444884e30a82)) (q (w 0xdc42328095090a 0x38c460802d114a 0x109428d8ae68127 0x17fa160c5190a2a) (w 0x60440386c50a4a 0x24c160812d0286 0x11e406188c91dd6 0x2294016846506e2))) (q (q (w 0x1bc07188c1012a 0x1d5481a8512805b 0x60441086c5084a 0x19d2049c2c1025a) (w 0x228c44085250a3e 0x3382061c06f0b56 0x8843f2828d0e0a 0x2fc1da42d9914a)) (q (w 0x30c29e837d150a 0x1b14361870f0eaa 0x50c0c088070d8e 0x228c440882b025a) (w 0xd0c0468873012a 0x8c23282d91192 0x2304037802d118e 0x317205fc17701c6)))) (q (q (q (w 0x269c3928e2d0a0e 0x14dc1be8499096a 0x228c440882b100e 0x23240468873012a) (w 0x30e4528177173e 0x2e2c31280450d55 0x79c71280c30356 0x2e7c5d188b30a9a)) (q (w 0xb6405f851514f2 0x24c232846708d6 0xea44248095114a 0x231c0bb806f0046) (w 0x2fe07188c1005a 0x2e943248eef07bd 0x229444884ff090a 0x137432440c3918e))) (q (q (w 0xf9c3a388b318e6 0x30c27a888b0d92 0x8c1d48849012a 0xb4463817700de) (w 0x2fc23f80e31182 0x17343bf82d8817f 0xb44638023017e 0x229407188c100de)) (q (w 0x12746d9402d82ee 0x150429f86e307fe 0x1cf43af8e9508c2 0x22044158677029a) (w 0x23443980951146 0x16ac232802d0fa6 0x27ec00e8f2e817f 0x1a044d3894b0402)))))) (q (q (q (q (q (w 0x5343af853f0a4a 0x2fc464801d84f6 0x228c440882b0686 0x1f4c0468873012a) (w 0x201a05fc465005a 0x2fc42f818d0076 0x1f4c046887304f6 0x23a05fc06f005a)) (q (w 0x110c2aa85270486 0xb34197849d0cfa 0x9ec23a8a5b1bfe 0xf6412c8692811f) (w 0x72061c5cd0442 0x146c06188c91dd2 0x23c46080bf0a7e 0x20ac0a6875f0f1a))) (q (q (w 0xb43e9806f0b56 0x228c0468873012a 0xb60168f1f1102 0x2361ec8c811b31) (w 0x824205865115fd 0x25621f8916811f 0x244a05fca3f0d25 0x143c34940c39c46)) (q (w 0x5de7e78ff481c7 0x15ca0c6cb330be5 0x10b2166cc9d0b1a 0x1cbc1f5845f0002) (w 0x92440d84610e46 0x14fc55884eb0a46 0x26a44eb89530a82 0x11b438787150e2e)))) (q (q (q (w 0x15245a58c7a8493 0xcbe677802c85b3 0xb20acc1590059 0x14c44a042d185a2) (w 0xffe1d2827287b3 0x327c2a585b7175e 0x10361d283a71756 0xe94206853104e5)) (q (w 0x3d02206c3a51e82 0x326401644439eae 0x110c29883fe88b7 0xdaa206c3a5081a) (w 0x356c7a0844380f2 0x14c41cd86730fd6 0x1f7c77c840d07fe 0x6643f087e7074a))) (q (q (w 0x1fb4076884687ff 0x376c101826a81db 0x1bac364895b03be 0xf2c23142038d96) (w 0x1ce423ac3c9081b 0x141e30e802c89eb 0x149e23f85450c16 0x360229cc6371db9)) (q (w 0x10940ad453b874a 0xb20adc5bf0b82 0x2e546df4547928a 0x2e5461a455593a6) (w 0x264494806e8b03 0xb22d2c00d0012 0x86409542f985f2 0x1fca10cc4090b52))))) (q (q (q (q (w 0x22ba2dfc7eb0cd6 0x6dc4f745c58cd6 0x1a820ddc1b90376 0x2b1442c45d180a6) (w 0x18e454045d790ba 0x269401645ff9672 0x123e247802c8c17 0xb2153c2a70059)) (q (w 0x18dc01642ab8556 0x185e30b802c8c2b 0xb230cc6190059 0x180432145498a92) (w 0x188630086468c3b 0x76a319c9290059 0x183c01641db8c02 0x184e309802c8c1f))) (q (q (w 0xada306c60d0059 0x18bc01642b78c02 0x121e243802c8c5f 0x125a245c48b0059) (w 0x125401644978c02 0x1846308802c892b 0xb215dc6010575 0x18c401642af855e)) (q (w 0xace159802c8c63 0xb2158c2b10059 0x18042a64635946a 0x18de533802c8a9b) (w 0xb231ccae30059 0x2ce4016463d95ae 0x190e3008b188c83 0xb2323cb3d0059)))) (q (q (q (w 0x23e4016464f965e 0x19863df802c8ca3 0xb233ac7f50059 0x18045d1467d95e2) (w 0x1a265e8802c8d07 0xb234dcb3b0059 0x2f7401646a792ce 0x1aae3008b7a8d53)) (q (w 0xb2357cbf30059 0x308401646b198c6 0x1ade5d5802c8d6b 0xb235fcc9f0059) (w 0xd6401646c39936 0x1b1e63f802c86b3 0xb2371ccc10059 0x18042f046e598fa))) (q (q (w 0x1b9e3008bbe8bc3 0x320a379cc7b0059 0x268c01646f58c02 0x1c164dd802c8dff) (w 0xb2384cd590059 0x3684016471195a2 0x1c7655d802c8e37 0xb2391c6011b31)) (q (w 0x3414016472d94ba 0x1d06647802c8e5f 0x19123a5cb410059 0x371c01646458c02) (w 0x1d4e5f3802c8e9f 0xb23b2cc910059 0x2b6401647699b72 0x1db66eb802c8ed7))))))) (q (q (q (q (q (q (w 0xb23bccdd50059 0x377c016477b9ba6 0x104e209802c8eff 0xb23c2ce350059) (w 0x1bec01647879336 0x1e26724802c8df7 0xb23c8ce030059 0x180477547999502)) (q (w 0x1e9e3008ed08f3b 0xb23d4cf0d0059 0xe7401647b1948a 0x1e063008780873b) (w 0xb2190c6010641 0x3e7401647b592c2 0x1ee67d0802c8f6f 0xb23ddcf570059))) (q (q (w 0x3edc01647bd9d22 0x1f167d2802c8f7f 0xb2333c6010ccd 0x27cc01647d39af2) (w 0x192630086488fab 0xb222cc4590059 0x361c01647db9362 0x1fbe679802c8fcf)) (q (w 0x19723facfaf0059 0x1804067465d8c02 0x1be300806e819f 0x238a220c4410059) (w 0xf0401647fd8c02 0x201e4ce802c8783 0x1672415cc150059 0x1804254459d8c02)))) (q (q (q (w 0x1416282802c8953 0xb2060c0c10059 0xdac01642b98572 0x2ce059802c86d7) (w 0xb2416cd530059 0x180434243d387a6 0x89e113802c8d0b 0xb201dc6010075)) (q (w 0xbdc01640d381a6 0xd061a0802c85ef 0xb22cbc5970059 0x1804072406580ca) (w 0xb5e16b802c81cb 0xb203cc0790059 0x1174016401b8036 0x236300808c88bb))) (q (q (w 0xb2010c0210059 0x244016483194be 0x20f63008b008123 0xb21e2c3c50059) (w 0x180419c44c38986 0x106e20d802c8673 0xb216cc2d90059 0x30f401644438886)) (q (w 0x14e629c802c8c03 0xb2424cea10059 0x248c42e402d8bfe 0x217e4c281848bff) (w 0x17b62f789570bd9 0x200a2f7c46d1545 0xe9441c4867831e 0x21ce334884c90d7))))) (q (q (q (q (w 0x2e54440cb5b00dd 0x3582443c8731082 0x23ec10f88918ba6 0x20e413e8fd904d2) (w 0x213419c83a5108e 0x19a403787190d5a 0x1374420853d0ebe 0x11cc61148a3910e)) (q (w 0x92472344738b0a 0x20e413e84730e4a 0x19bc19c83a5108e 0x20ec406883f00de) (w 0x212c25e84dd1082 0x1494291851f109a 0x63c44387f71146 0xf5478e44738fee))) (q (q (w 0x11ce23986848b0b 0x221e2398c0300dd 0x221c0378c4514ad 0x13742a08465108e) (w 0x137412d88410a36 0x11b413e8a22910f 0xf6c21786aa9147 0x228c4238a57114b)) (q (w 0x20dc03783a51072 0x1d6438c867113ae 0x11cc42088870ebe 0x221e3fb818f0a36) (w 0x1aaa451c3a50d09 0x1aae1ed842f0a5a 0x295c423827d009d 0x20ec406883f0d56)))) (q (q (q (w 0x1d7c239806f1082 0x228c41c81a30a7a 0x21cc44384dd0fee 0x28605083c688e7) (w 0x8a443c19910d5 0x264454b48a3874a 0x1fdc3bc818f0266 0x97c3428531131a)) (q (w 0x22be2328841106e 0x22ce1d2816d1071 0x146c41d880d107e 0x53443548b9908e) (w 0x203441f83710f82 0x22e40a6c8411076 0x1fdc0c7853f0ebe 0x146c23285290a62))) (q (q (w 0xe9445748b9915e 0x2d400f85d09177 0x60c230845f18ba 0x1b3c4d48c59009e) (w 0x1d7c3aa88390e32 0x203441f853f1176 0x212c28d84651076 0x14fc32d88b9109a)) (q (w 0x22bc443851b08ca 0xdc42558092803f 0x5b400e88470f82 0x20ec406883f0332) (w 0xd0c420851b08ca 0x2134435801f0046 0x211a00ec01f0046 0x14fc3af814d1166)))))) (q (q (q (q (q (w 0x8c00e8529110e 0x20ec406883f003e 0x2a5200ec51b08ca 0x1f7200fce2909ca) (w 0x63c2a1414d8326 0x312c5e18ee28957 0x221c41c839b0142 0x28625581870332)) (q (w 0x534050818f0fed 0x20e41d2825f0143 0x15345be414d8332 0x12ae2f083250b26) (w 0xb5434883530569 0x141473b872e8a87 0x104c3bc85f68a0b 0x1dd470085868827))) (q (q (w 0x21a440a86b90ca6 0xc5418586ad11de 0x19fc3af87570622 0x174611e84e30a9e) (w 0x27240ee8a4b1ba1 0x1a3c30f85d101ee 0xa34145825905b6 0x176c17285e704de)) (q (w 0x2ccc1fd85310a36 0x26342ed82e5002e 0x75c4c6841303ae 0x9642f144138bb6) (w 0x17462ed84130d26 0x1eec76c815315c9 0xdc4644857d05b6 0x2ccc64085f908ca)))) (q (q (q (w 0x94c30f85d10c16 0x15a45ea839904b2 0x75c20986931782 0x75c28285db0cfa) (w 0x11e45e942db8bb6 0x1bc71280228827 0x35a282c2db0a9a 0x294c0f98009005e)) (q (w 0x14145798a4b11ae 0x104c0e781d505ca 0x176c0eb898d0b32 0x35e16d87a70a62) (w 0x35e06b85690045 0x35c391838f0755 0x35e16d87a705ca 0xb6e0ea838f0c89))) (q (q (w 0x2ca2209c1a30ff1 0x1ec05645059662 0x63c3ff428d851a 0xf7c02288888ad3) (w 0x14a42e8c29506e2 0x26d22edc00d010a 0x176c77c45e1852a 0x35c76d85e10ad2)) (q (w 0x14c44de83a70142 0xcc419b800e8bb7 0x3c10d812a8bc7 0x23841ca824f0bf2) (w 0x86e2f183c70d16 0x341a127c18f0ec5 0xe42e88ea90052 0x3be410d8085049e))))) (q (q (q (q (w 0xa542f080a101ae 0x26f476d8569074e 0x4a014c5db030e 0x14c40144013832e) (w 0x28669181f28053 0x86e0038ca91941 0x328a050c3a70141 0x19c43fc424f8822)) (q (w 0x26f42b4c3a5031e 0xb0e28d82c28ba3 0x24142a2861f0e39 0x1f141f08843158a) (w 0x11722edc8410d4e 0x18646e6868f019a 0x24143a8861f0b92 0x210c0368f070afe))) (q (q (w 0x211c2ed807911f6 0x14b42478da916de 0x2364420898d0a52 0x14f43ab88ef0eaa) (w 0x1b6425814d0a36 0x1dea22ec46d1d45 0x1afc22d87b7019a 0x1e6c1d28f068a53)) (q (w 0x137447d8b951096 0x14a438e861f029a 0x146c53c854b1082 0x29a2edc48f0a2a) (w 0x11bc42387c11c96 0x534081884108da 0xf8420a806300ba 0x176c38d86a7101e)))) (q (q (q (w 0xf7c28d84250ef2 0x18dc28a863514f2 0x116c15986c3091e 0x29e420854b0a52) (w 0x14a422d87f50e39 0x369c05341039082 0x2e5438d87c5101e 0x116c159848f14f2)) (q (w 0x6022edc8410a52 0x14f43aa86c5029a 0x51c372871b09ba 0x53431c85db025a) (w 0x146c4208529091e 0x17d46d445e18cc2 0x178429e852d0ebe 0x51c372871b09ba))) (q (q (w 0x2104294848f029a 0x1b405345e18a36 0x28e401884dd0aee 0x21043bd876d0e36) (w 0x123c33085db0c72 0x369c10d80a68063 0x123c53c8031101e 0x2104294845b0566)) (q (w 0x4b42f040318cc2 0x2dc2018c1030062 0x2134423852508da 0x534284863d15e6) (w 0xfcc26d80e701fe 0x2afc21784470a96 0x1eec01883d507b6 0x1fdc38d8515025a)))))))) (q (q (q (q (q (q (q (w 0x2902036c48f1a66 0x295c6b740a78a92 0x2f3c36288470eaa 0x39c053854b0306) (w 0x1fdc26e8031029a 0x2104036848f1a66 0xf84412406d8e36 0x10940a6806d09b6)) (q (w 0x123c28a812d0f76 0x11b42d3884680db 0x16dc5ca8aa308ca 0xfbc1f9854b085e) (w 0x21040a684db07c2 0x1eec2128031091e 0x97a081c71b09ba 0x10bc12d884714ae))) (q (q (w 0x1c6c26e87bb1082 0x1b40bf86c50eaa 0x4b408180e7029a 0x1132036c48f0a2a) (w 0x29c55f858515e6 0x2a9c232806d0a96 0x3fc0bf86c50eaa 0x1c6c26e810301ce)) (q (w 0x14540968031029a 0x17bc423406d891e 0x2afc1fb856d0bee 0x1374259891107be) (w 0x20c430c83e10822 0x203c06580d109b6 0x1454212806700da 0x123c420814d0f76)))) (q (q (q (w 0x3e543bd406d8062 0x14f43af86cf0a1e 0x146c26e814d1082 0x3a2c31a40a780da) (w 0x14f43af86cf014e 0x1b428d84dd029a 0x213449f8e98814f 0x2a6c36287550cda)) (q (w 0x369c17b88370fee 0x146c0a680cb101e 0x20c4073871b00da 0xc42a485011a8a) (w 0x23da081c48f014e 0x1a9c07383e1029a 0x20c40818635084a 0x26342414103814e))) (q (q (w 0x1a9c018854b07da 0x40c0368841014e 0x1b601189908063 0x96a053c46d08c1) (w 0x29c4d4875500da 0x317a036c031029a 0x33141668e73041a 0x25ec0c040a78f7e)) (q (w 0x206c62b873f0172 0x213205cc0f50e4e 0x126428e83df170e 0x150421e84650172) (w 0x203441f854f1562 0x5c420814d1076 0x2e62a48b4b0062 0x173433e850507bd))))) (q (q (q (q (w 0x1c42081c5491696 0x194c31c857d07ae 0x11fc3cc861f0206 0x1d5c3a288ef098a) (w 0x212c4c880b90eaa 0x21042a482d9014e 0x28b2053c031002e 0x2dcc4a740b98a8a)) (q (w 0x86e2e6876b0c5e 0x9bc14a87431071 0x119423782210f82 0x97c10d899105be) (w 0x1b442380a71086 0x5c41b8841029a 0x307c34b406d8062 0x1e6430b850b092a))) (q (q (w 0x2b942e4861f0d36 0x1e24425846d0ea2 0x13040a6884704be 0x210c328857d0a92) (w 0xf84018801707ce 0x2465040a780da 0x163c1ef848b0eca 0x152432880a71696)) (q (w 0x1b41f083e71086 0x1b601880171082 0x1c2a053c777163d 0xc041268209058a) (w 0x11b472c891f1bca 0x1d644eb875f0e32 0x295c423886b04b6 0x19c40378669109a)))) (q (q (q (w 0x203441f84dd0d0a 0x11cc0a58841029a 0x1bc0a1861a8297 0xf5423988410d0a) (w 0x3884230414b8296 0x48210dc9a90413 0xb0c438403f807e 0xb0e18883b28567)) (q (w 0xb365898fa70649 0xb661b7837310ed 0x8b216ec2dd0585 0x9f40ad43018486) (w 0x74c673855d0ab2 0x228423681d703b2 0x1ffc13e8b1c82b7 0xd9c75b84dd0a36))) (q (q (w 0x156c39787db0c7a 0x75c0e98ce70aba 0x19cc0ec806f1142 0x56c44e866b115a) (w 0xb7428d897886e7 0xd9c75b87ff0346 0x227433588ad0ce6 0x339c45488410d9a)) (q (w 0x7641b982470e5a 0x56c2af806f0e3a 0x26640e981d70ab2 0x56c44e866b115a) (w 0xd4c382824682b7 0x201c2ae81d91332 0xca43968032848f 0x156c2af81d3048e)))))) (q (q (q (q (q (w 0xea47e242478ab2 0x74c0ec82471b82 0x2edc696424783ae 0x7646e08f2b00de) (w 0x75c2af81d30ab2 0x3dc2e543738aba 0x79c38e86cd07ce 0x91c44c872d1082)) (q (w 0xa740ec81d303ae 0x1564727847f100e 0xb3c2af815b06e6 0x75c0ec899912f2) (w 0x22741af85c0848f 0x91c41a83290cd6 0x15640ad8373100e 0x75c0ec81d30aba))) (q (q (w 0x201c14f8e4e82b7 0x215c1d3867103b2 0x232a0adc15b074a 0xdbc42741d39e9e) (w 0x31a426341d785b2 0x21dc13d8e1e83b3 0x91e3f9884d0fae 0x1f7a14fc1ad02e1)) (q (w 0x7142e342cf8326 0xb5415a42d98382 0x186216ac0991e2a 0x44406f864b1fae) (w 0x4460ba816f096e 0x1de03b81ad1389 0x4540a0815b11f6 0xe9c00381070212)))) (q (q (q (w 0x12145c58f7e822b 0x42403b804907be 0x56c1d38007020e 0xca60ad8b4c80ef) (w 0xaec298861d05c5 0x2ea41d383a50d4e 0x12c03083d7082a 0x3c03881ad02e6)) (q (w 0x1dc194816f00ea 0x41c0d68109022e 0x56c08a83a7000e 0x4ac52885e28097) (w 0x1c08381ad0096 0x12e0ad8115074e 0x1ac1ec843307a1 0x1d41288f05010e))) (q (q (w 0x442035c1ad078e 0xe94593805d1752 0x6b41d3848f0c6a 0x1d41d2803a80eb) (w 0xf1c06f800f042e 0x1ac0ad81ad0226 0x12c08981150212 0x1ae1d38007020e)) (q (w 0xe1460f8b470131 0x12c035816b074e 0x3fc0e5404b8282 0x1d65a5806e80d7) (w 0xf7a03bc32d1e29 0x56c488408782b6 0x4460ad88fa8213 0x298a089c15b1319))))) (q (q (q (q (w 0x56c4f3411582b6 0x6b60ad864082d7 0x3a008c15b0021 0x56c005400f82b6) (w 0xaee0ad86828017 0x2e52171c15b161d 0x56c52b432982b6 0xdbe0ad86a886bf)) (q (w 0x1aba1b9c15b11ad 0x56c5c543d982b6 0xfde0ad8c3687bf 0x3292208c15b173d) (w 0x56c5f1444d82b6 0x12660ad87ac88e7 0x283a25bc15b0dc5 0x56c64244c182b6))) (q (q (w 0x14160ad8c8a8a03 0x1e2a284c15b0de5 0x56c6d4451d82b6 0x156e0ad876a8ab3) (w 0x36f22aec15b0ef5 0x56c600455f82b6 0x16160ad8e4a8aef 0x3a222d3c15b0f89)) (q (w 0x56c1b845cb82b6 0x14ae0ad852a86e3 0x1aca2edc15b2065 0x56c5fe45e182b6) (w 0x17be0ad87e68bc7 0x1e922fac15b1d91 0x56c6ce45f782b6 0x10060ad84008c37)))) (q (q (q (w 0xf4a15cc15b0571 0x56c0d443d382b6 0x12e60ad84b88353 0x1e2072c15b01c9) (w 0x56c0bb407982b6 0x11f60ad847c82ef 0xce2061c15b0185 0x56c221433982b6)) (q (w 0xb60ad802c8887 0x158a2c0c15b0b01 0x56c294456382b6 0x40e0ad81028a53) (w 0x10f408680b1021d 0x56e1d282448163 0xeda30ec73b08c5 0x184c11488f705d2))) (q (q (w 0x219413581dd0aea 0x118c39e86ad0e32 0x1f1a320c3cb0792 0x9bc13d85fd06e2) (w 0xd841a98cc30c82 0x35c24c859110ca 0x264037832d110a 0x56c2d582570cd6)) (q (w 0x95e3cb861882b7 0x19061ef813d02e5 0x196e137836702ed 0x1a0e18883b70586) (w 0x19b444280d71e25 0xd0c0ad887d0a92 0x12d4221469b8ce2 0x193c5a5871d010e))))))) (q (q (q (q (q (q (w 0x2c5c2af44438a92 0x2cac506823b0226 0x2e4c14b423b8b9a 0x28741c58113031a) (w 0xc441d8464f83a2 0x3854441836704de 0x193c6cd8fbd0cba 0x1734440835f0476)) (q (w 0x110c334888501ae 0x2194231873d0e32 0x21441e583c9074a 0x56e0ad887d0d36) (w 0x21e407b89891241 0xf2c1e4815b0477 0xec630e876e82b7 0x15ac3b7873b0819))) (q (q (w 0x21ec1e483cf03ce 0xf24501415b82b6 0x14c42e843cf879e 0xedc27a8714881b) (w 0x56c43f827d0332 0x1876441831109eb 0x28ba23ac9a908e9 0x23da327c9430afa)) (q (w 0x1f8c327887901ee 0x66427a8af7060a 0x21fc13e83cb0792 0x11d43c1870f02b6) (w 0x56e432861d10ca 0x56a1d8c3b1079d 0xec443d415b874a 0xf2c1e485290a92)))) (q (q (q (w 0x56c122887d05ca 0x8ec0ad88510ce2 0x5ea0adc3cb0792 0x2fe20bdc3cd0792) (w 0x122c415423b885e 0xf2c1e48b10848b 0x20ec1d388650332 0x39c47b43b182b6)) (q (w 0xf240cc83b10aba 0x20ec1d388650796 0x26240bd43b182b6 0xec443c83cb0792) (w 0x56c20e883a82f7 0x21420bdc17b1106 0x56c41d86710752 0x16a4388415b82f6))) (q (q (w 0x17ea0bdc5e5039e 0x14cc34a43b186e2 0x23741d943c98966 0x23b40c043cb82fe) (w 0x1b7436f8dfa879b 0x90418d831d0d3a 0x3fa448f8de504d6 0xf3e42a881104fa)) (q (w 0x7741b38a4b0be5 0xe8220ec26b076a 0x20846e0842504a6 0x17ec0898465162e) (w 0x9bc7e7818d1c2a 0xf3c42e85cd083a 0x1b2c36286eb0e1e 0x3b143ce8f630302))))) (q (q (q (q (w 0xb94338866f0046 0x6360378561074e 0x20d4129c63f010d 0x15342cd8e251696) (w 0x39cc19286630cca 0xe86334879d00de 0x31340b5858f0af1 0xf3e55c83f316da)) (q (w 0x124428280fb1b59 0x19a46d64475828a 0x1ce41f584608967 0x24e436a86cb0e56) (w 0x26b423684f109da 0x22ac25e84370966 0x56c3fe86690ac2 0x256c5ba865487d7))) (q (q (w 0x164c6d6443791de 0x3fc2bc83eb010e 0x2db42428c4d109a 0x5455c83f31736) (w 0xfae33484dd12c6 0x7544ec883d06c9 0x11543ce83a90bca 0x25da259c06f0b86)) (q (w 0xc440f98047199a 0x19a443b8007109a 0x11e2c7857903ba 0xe941d486491ea6) (w 0xfb426c80e70966 0x170c2428455010e 0x51c2198da7168a 0x1bc3ce83eb046a)))) (q (q (q (w 0x3f043fe43eb89ba 0x213415d80fb1ea2 0x3dc423a85050a36 0xfac0a28f6b0922) (w 0xfae26e86690f3a 0x145c23ac7350ff9 0x21c4b1842f01fe 0x19a403784850922)) (q (w 0x1ff44ba858889db 0x21343ce896301fe 0x11d2278cf510cd2 0x3d442788f6b01f6) (w 0xfac45b879d03ce 0x135223ac669109a 0x267c13644f189ba 0x15dc10f851b1aaa))) (q (q (w 0x21c2178cb70a2e 0x3d4426e84d907de 0x15340f384f1090a 0x21341f588b700de) (w 0x13c424889630cd2 0x3eaa23ac66908ea 0x1fcc0c387d70072 0x202c5ed81810316)) (q (w 0x9b410f8c788317 0xf6c0c586cb0dd6 0x79c2a684dd00de 0x2df433483eb116e) (w 0x1e7403783eb0a9a 0xf846aa88248317 0x62c212851109a6 0x5140a1812d09ba)))))) (q (q (q (q (q (w 0x35fa0c5c6690f3a 0x159c4bb857d17da 0x1b243038189146e 0x3fc0c2885f0ffa) (w 0x5144b1818b01ce 0x79c23a812d0286 0x22dc26e879d1ea2 0x62e334884d07d6)) (q (w 0xe867a983050741 0x21a1edc4dd09b1 0x2d2c1ed83ef094a 0x1bc26e83eb0a9a) (w 0x644187897687b7 0x12963fe858908eb 0x79c1ed80e701fe 0x213445b879d12c6))) (q (q (w 0xf6e1f5818b0cd2 0x1e7407380fb0949 0x22dc0f385590cd2 0x15340378b4b0cd2) (w 0x1e742488f6b07d6 0x19a4426818b07b6 0x15343ce806f08ee 0x62e3ce83a907d6)) (q (w 0x14521edc42f010d 0x1e721f5c4850c46 0xd440c144778752 0xe821a8c6c51352) (w 0xd4438783b30586 0x11ec3f98111084a 0x1bc2178477109a 0xe9443b81990cd2)))) (q (q (q (w 0x35521a8c6690f3a 0x19c43348199129a 0x3d44212818b184a 0x28021a8c36706a2) (w 0xe86364860311de 0x1ff47a989371432 0x2ae408883291aaa 0x50c0a2851112c6)) (q (w 0x11dc426818b025a 0x1e740378433085e 0x20c0b544a58cd2 0x1244226416b9572) (w 0x4440b58963191a 0x21dc14e84bb0fe6 0xd4425283a506ca 0x1e74037842f0866))) (q (q (w 0xd463348477109a 0x3d4c1f68afd008d 0x171c25983250a9a 0x2d141d28485010e) (w 0x11dc03781471b4e 0x2c1a023c79d06a2 0x60c1238f5308f2 0x21dc0c884ab0966)) (q (w 0x19a40378517074a 0x39fa123c7fd0f3a 0x15341878a7f1f36 0x1bc1d285c710ee) (w 0x1c3c334884d0f3a 0x50c0c281890d8a 0x1ff40738247025a 0xfbc04184d9190e))))) (q (q (q (q (w 0x258c55c8485010e 0x19a423b818b008e 0x11e3ce83511422 0x202c5ed83a104fd) (w 0x1e74334812d0286 0x12cc58389368313 0xe941b98877034e 0x3d4c0c485190a2e)) (q (w 0x11c08883290ffa 0x19a423b884d0316 0x2072023c79d06a2 0xe0428b812d1aaa) (w 0x62c6b184551ea2 0xd4403785c30cd2 0x1be2023c0470f3a 0x64c3cd853d0c06))) (q (q (w 0x62c0c4c31701d2 0x20c3fe85170a36 0x70428c8485010e 0x1bc3ce82351422) (w 0x19a423b884d008e 0x3d4c27d84aa848f 0x145c2428087048e 0xd8c037879d0a32)) (q (w 0x1e72123c0470f3a 0x9fe28b804706c6 0x3d442768b6d0ccd 0x14341ea8477109a) (w 0x19a450881c11572 0x11c037879d046a 0x153213fc24704fe 0x2ae413f8b4b0c92)))) (q (q (q (w 0x1e7411a8a110382 0x9fe123804700de 0x15341b180e50a2d 0xf543ce806f1696) (w 0x69c6378af681cb 0x21340c583a510ee 0x1ff4334879d08ee 0x3947a8827f09fe)) (q (w 0x1e72072c047048e 0x23bc32b41a7874a 0x1bf43748603048f 0x21340c5831104da) (w 0x3d4c023821f08ee 0x19a40d3887701ca 0xb0c734870a84ff 0x1a940cc853d1562))) (q (q (w 0x9c42c88d9b057a 0x1ab44a9826911e6 0x19643d187a10e32 0xfcc2bc857b0afa) (w 0x7740ef81e7116e 0x22ac419867104fe 0x704118821f0316 0x1bc3ce82351422)) (q (w 0x69c43b8311008e 0x3d4c3348477109a 0xf3a072c15b01ca 0x79c3f988b70222) (w 0x1ab4367826d126e 0x79c2bd88b6834f 0x4543f941df83ba 0xf840ef879501d2))))))))) (q (q (q (q (q (q (q (q (w 0x3d440d3873d08c6 0x11dc426818b184a 0x10bc2128235043e 0x3943ce80470b7a) (w 0x16220c5c66900de 0x19a43ce818b0332 0x23dc1f081de8317 0x69e07481930f2a)) (q (w 0x69c3f98de90ab1 0x62c4b18f6b0922 0x8d410f8477109a 0x16f421784250f3a) (w 0x19a403780e5008e 0x145c6358148808f 0x526285855881cb 0x6220c5ca1105b1))) (q (q (w 0x2244037418989e6 0x33942368492834f 0x3ac20efc3050582 0x10cc7788817039a) (w 0xb66791818a84ff 0x198c2e0868706c9 0x9fc0e081c30652 0xc146f082d90866)) (q (w 0x3fac2bc42d994c2 0x7442c081f30926 0x17243458365056e 0x8d45a285c30a36) (w 0x15340e283ed0866 0x77c248830505b2 0x1bc53083dd010e 0x15346f041df808e)))) (q (q (q (w 0x16042cf85930016 0x20c78383290cca 0x8d42e141f3860a 0xb6416d827f038a) (w 0xd7c5b784910bc6 0xe940f981df0b9a 0xf7453080870752 0x77e182804700de)) (q (w 0xe941d4827f0315 0x1bd4783811102d6 0x22041d283a900de 0x14440c5427f808e) (w 0x162c04381f319ca 0x514182806f04fe 0xd5c1d283a9028e 0x77e0ef80471102))) (q (q (w 0x7ce041803d0465 0x37a423281b30531 0x62c24881490582 0x14c404281f30382) (w 0x8c411a83550d26 0x1bc53083dd010e 0x7cc0c541b3808e 0x21c0d98a3f0aa2)) (q (w 0x8d402383dd14c2 0x30120c5c06f0462 0x12843a741b38912 0x8ac30b41f38f52) (w 0x77404c85490fde 0x23bc17682ef053a 0x130478a422b92b6 0xfcc0e1814700ce))))) (q (q (q (q (w 0x157453784db01a2 0x32ea033c099091e 0x136a119c08700f2 0xa661f9827f891e) (w 0x1e4119848709a9 0x15744b9845a8467 0xa641198c790ed2 0x18543cc42338a92)) (q (w 0x13fc4d0402d805a 0x3cc47be42c181f6 0xf2a076c4bd01da 0xbdc18f85ff19a2) (w 0x21c40c880231186 0xb6e1d48f5c85b3 0xe9c16d83a905b1 0x4043f6848101ce))) (q (q (w 0x2641578f108203 0x16dc33e42af80de 0x130421780870d62 0x3324539883114de) (w 0xb6c15781010752 0xd9c0c583648203 0x270c23d87d104de 0x1fb47f281df0566)) (q (w 0x3ec2e8808b074a 0x109428d814901ce 0x28447b58a61164e 0x211c6d38761028a) (w 0xd920a4cf510202 0x51c5a2843315a6 0x5242488761046a 0x123c6d341499ea2)))) (q (q (q (w 0x77e1d288708317 0x3ec3f68fe708ea 0x62c3b082f901ce 0x52424785070a92) (w 0xcba0a4c101108e 0x3a423a418b87e6 0xa64017818a8567 0xa66165819e8317)) (q (w 0x63c40242cb84e2 0xb6e0a28f5c85b3 0x7da1a8c2d70131 0xe860a280090046) (w 0x10821e7c0cb05f1 0xbe4447447581ee 0x1d1c01188c308ea 0x32c09681810d92))) (q (q (w 0xe8442388b1028a 0xd4409e82d905b6 0x32e0a28f5d01a2 0x1e6a16dc19910e1) (w 0xc5c28d88c311ce 0x64c01187ed1186 0x3343f686190c3e 0x32c28a855d01f6)) (q (w 0x2c9c66440cd892a 0x153a1a8c4950196 0x201416c8a9b120e 0x32c28a851b06a2) (w 0x3dc461885d092a 0x211c01180cd111e 0x7dc2a48098819b 0x1ec40048cc90a8e)))))) (q (q (q (q (q (w 0x33624a80cd0562 0x14dc049846502cd 0x269c1378a31008a 0x21c423d87ed05b6) (w 0x21c1d283670502 0x22c25a8fe706ca 0x29e42cb85490b7a 0x141c1d488470a2a)) (q (w 0x146406680090c66 0x33fc00680cb092a 0x22e24a80cb001a 0x22a066cf3105cd) (w 0x32342ac41679eba 0x3453c8a1b0012 0x7de0b380cb01aa 0x1fb424984111c81))) (q (q (w 0x175425d8cdd1d72 0x289c3e883530d1e 0xe9440288710346 0x7dc4478f51164e) (w 0x146c423842519fe 0xab41548a790a32 0x323406a81671436 0x34004829d018e)) (q (w 0x39d2063c08b0196 0x3344618411008a 0xf8477d87550dee 0x24c47b86c508ca) (w 0xea442380f7180e 0x223c28d8a270fa2 0x3d442808a61019b 0x146421285a51436)))) (q (q (q (w 0x5240b3c08b0196 0x31c2d28009074a 0xf846508efa8347 0x1a3421285b711ee) (w 0x3dc06580090a2e 0x153405441f7908e 0x38ec32f80cf0b26 0x3b47be84dd1ec2)) (q (w 0x3dc0fb850b111e 0x223c04383a9108e 0x29840d18491091a 0x22c7a885a50196) (w 0xb642988af481db 0x3b60458f5101da 0x15620d1c19903bd 0x33404341df81f6))) (q (q (w 0x21c425a84250332 0x113450d8a790a32 0x3464680cb074a 0x31e06380d50012) (w 0xe94438819902cd 0x21c2c98f60819b 0x3f9c1f086ab0af2 0x222c2d28f5103ba)) (q (w 0x12340d187950496 0x223c07b80cd08fe 0x87c1d488470116 0x33606580c706ca) (w 0x334248814919fd 0x32c0068009018e 0x31e1d488468013 0x22c07686e70a29))))) (q (q (q (q (w 0x31a065c0cb0012 0x21c06787ed08f6 0x18844388eb90d56 0x3b41c3838f0716) (w 0xd9c04585a51ea2 0x32c24684910012 0x301a004c08b1eba 0x1352045c2c311ba)) (q (w 0x56c11240c781f6 0x160ad80048197 0x1a8a066c15b0d41 0x56c39040d582b6) (w 0x5260ad872481db 0x1c9a0b3c15b1035 0x56c34c41a382b6 0x8960ad8c5683ef))) (q (q (w 0x32aa140c15b0f25 0x56c6d142ad82b6 0xb9e0ad8df285b3 0x4d21a8c15b1c0d) (w 0x56c734413582b6 0xe860ad862a870f 0x13a09cc15b0271 0x56c80b404f82b6)) (q (w 0x81e0ad820688ef 0x6820b6c15b02d9 0x56c04e41a182b6 0xbae0ad82ea813b) (w 0x922047c15b011d 0x56c058424982b6 0x56e7bc855c8163 0x187c3af8b770c31)))) (q (q (q (w 0x14540738d6a88f7 0x1c6c26e848f0aba 0x54429e44818332 0x1b1435e8755021a) (w 0x3a446f8bdb0d92 0x176a086c199061e 0xb1c1f088c50a5a 0x3fc088849309b6)) (q (w 0x4343f680830882 0x12040968143100a 0x13741d288710332 0x123c1d488470e36) (w 0x13441f088f6821b 0xea40cc81070222 0x146453c80e7084a 0x21c40868f7902b6))) (q (q (w 0x436004848f074a 0x23a025c00d0095 0x64c00f408f8aa6 0x5462728418803f) (w 0x56e3e7820110dd 0x1452100c197083d 0xd042944419891e 0x258c09e8d548903)) (q (w 0x123c2ae805f1636 0x122601c86da80bf 0x4f43eb87bb12c6 0x4446aa819707be) (w 0x17c2ae883114de 0x64c3f98187091e 0x87c3ca405f808e 0x150401181d2891b))))))) (q (q (q (q (q (q (w 0xcd2250c9a90eaa 0x128219ac89501ee 0x22542378db50752 0xbb219ac335109a) (w 0x128618886570c0a 0xf9c2bc8bcf1359 0xbc40ee81991aee 0x2292252c3e109ba)) (q (w 0x1d5429e806f0a36 0x60c0cc84bd0d8a 0x12ae26e84110332 0x256c25283a91099) (w 0x92c364879d0c12 0x64426e818318da 0x14f20c8c4ab0fe6 0x1d144a984c71aa2))) (q (q (w 0x1a72252c70f0e2e 0x15243b244ab83ee 0x12d60cc884e8967 0xe7e03d839f02f1) (w 0x24a054cd9b0151 0x138c54a44d388da 0xb142058b5689db 0x1d541da83b704b6)) (q (w 0x2c5c62f44f18e1e 0x372419387de89eb 0xa4c746432790c2 0x13ee2e780868527) (w 0x141607f80390349 0xffa299c0e1010d 0x152401941938326 0x3fc02581c887ff)))) (q (q (q (w 0x44422384728393 0x23840b4811b09fa 0x724090815f0252 0xc0c02183370aae) (w 0x46e0c38193051e 0x57e06d839f0021 0x5a61c983971069 0x72c0bc811d1f65)) (q (w 0xec294411d80f6 0x111e1d38d9b073f 0x5a46cd86690a51 0xe9c1cd8393072e) (w 0x46c22341698236 0x61c0b483c70662 0xf7c08e45538326 0x72c01c808317d6))) (q (q (w 0x46449680ac823b 0x5040ba816f07be 0x154c03d811d0096 0x61c0b483c70326) (w 0x190427e8d1c8233 0x5a408c80fb01b6 0x4661d281870326 0x190208ec0ff1569)) (q (w 0x5a606f8557008a 0x4740b48f290399 0xe94223833101be 0xa2408d81870326) (w 0xe4c223411d8232 0x464144811d070a 0x63c75941198236 0x47c28e807e8237))))) (q (q (q (q (w 0x177c043407f8222 0x16c0568265081e 0x13440e5811700e6 0x1fe202dcab909aa) (w 0x63c08c83a50cda 0xbd41ce805a80e7 0x15a424784d501f6 0xf1c039880b00fe)) (q (w 0x46c0c383a50512 0x63c08c81930606 0x3ec089828480b7 0x123c353883107da) (w 0x1fe27f822680e7 0x4ac1ce80dd183d 0x44c56f40ad9712 0x45e08c856881bb))) (q (q (w 0x341a08ec1dd05e1 0x87465a81f9000e 0x152429d411f8b42 0xe6406241698ba6) (w 0x5a40f641cb831e 0x1fc27e8111023e 0xa3c0218337015a 0x63c0e5811b0746)) (q (w 0x4640c983a7030e 0x1fe1d2811700b6 0x1d04268856d0eb9 0x17ec1b884f9090e) (w 0x16c13085f91666 0x1fc1d28295022e 0x444056411f8326 0xe8c0218337136a)))) (q (q (q (w 0xa541d2811f0236 0x61c02d811700fe 0x16e08c8193074e 0x31203fc4ff1c75) (w 0xb4c09540ad831e 0x44c24780450c32 0x180422a81110c2a 0xcc41ca85690166)) (q (w 0x464056819300b6 0x16202dc3a5030e 0xa6c1d282010052 0xf1c06f81d503a2) (w 0xcc402d8edb0726 0x2a02cc1870326 0xfe07f8401007e 0x64c07d804b0025))) (q (q (w 0x4a056c05b1db6 0x45e76d8141027a 0x45c14f8bff0aed 0xee44fb81210092) (w 0x61c1cb803f015a 0x16402d8edb0326 0x9c4ef80868093 0x20408881230082)) (q (w 0x5e408b80ff007e 0x64c0c3804902e6 0xfe02c805b1db6 0x10627e80ff19ed) (w 0x2b4091841509b1 0x61c1ef84fd0082 0xfc02d8edb0326 0xa2c0cb87ca807f)))))) (q (q (q (q (q (w 0x3c00940418522 0xfb4043400f8016 0xe9433b82008027 0x65c3eb404980b6) (w 0xcec0e48b228103 0x18208bc4ff1752 0x9e09484d9004e 0x3c013804b00d5)) (q (w 0x13fc19d8ba9022e 0xfc06d8059030e 0x3e02d8edb0326 0x9e0c980ff0159) (w 0x20c2030c3e104fd 0x2646ad806b8222 0x38429886910c42 0xe9415a8027001e))) (q (q (w 0x16401f80db074e 0x1240408edb0736 0x1c22007c19300b6 0x28a013c1c50386) (w 0x19a01fc0ab08a6 0x122408840498466 0x61c3dd8ef7199a 0x16620d871b001e)) (q (w 0x1641ef84fd1ded 0x16600789bd0e36 0x3bdc4de808307bd 0xec02c405b801e) (w 0x19e00789bd0286 0xe447da866b00bd 0x3fc4de80070702 0x5d401d800f1dee)))) (q (q (q (w 0x61c088807d00ce 0x33344de805b00b2 0x27aa02cc00f1dee 0x1ec043800b07de) (w 0x3ecc052405b80fa 0x48c09480e100b6 0x3fc01c80590a0a 0x61c77b89bd199a)) (q (w 0x3c6664059801e 0x16c01c8ef680b7 0x113c7da405b801e 0x1c349805f0cd6) (w 0x2c12c85f508a2 0xfc28281290426 0x3847d98083010e 0x3bdc02d80ff0246))) (q (q (w 0x3c6668059137a 0x20c043852f030e 0x61c07f812301c2 0x3c4de8ef700b6) (w 0xdcc2668512807f 0x3bdc01f84f90212 0x3bda02dc00f00b2 0x123a033c00f169e)) (q (w 0x3bdc01f81110952 0x369402d8067001e 0x13e40848373137a 0x3c02c8ef7007e) (w 0x4f4114805e807f 0x3bdc00680fb0922 0x21a02cc00f137a 0x3ec17c405b94de))))) (q (q (q (q (w 0x19c42098ec480bf 0xbdc76140678076 0x19b433980591f6a 0x3c03389bd096a) (w 0x18c7494059807e 0xf7c76180450ef2 0x106431a8a7903be 0xfc0c38143091e)) (q (w 0x3c66689bd1dee 0xe240b7408180b2 0xadc1b240a381be 0x8bc056c3a9014b) (w 0xe3406c8ec3027e 0xfc0c381d500f6 0x33344de8ef700b2 0x2b203dc081001e))) (q (q (w 0x2b60c380590146 0xe4406cc66906fd 0x4fc040800d015a 0x3c02c8ef7137a) (w 0x19ac2a8837e801b 0x3ed400789bd00b2 0x164006823500d2 0x84c295400d801e)) (q (w 0x5c400880430aae 0x4ec07d80db0146 0xfc0c3800d1d86 0x33344de8ef700b2) (w 0x6ca006c07b001e 0x10c04380110552 0x4ec07d80db0f92 0x1f476181110ac6)))) (q (q (q (w 0x333403d800d00e2 0x3c0c38ef7137a 0xe7a006c059007e 0x174c31e400f838a) (w 0xfe35b82d48023 0xe944338f150a62 0x10e7da806f074e 0x1600287310859)) (q (w 0x14a202cc3a510b5 0x152c03783a7074a 0x44c27e807280d3 0x3ec64682d50096) (w 0x2640248f1501fe 0xe94034806f074e 0x1a633b83d08097 0x1bc1d283a7007d))) (q (q (w 0x304416a40718a36 0x146c263847f0132 0x200c77286c90e8e 0x3dc1d2885b00e2) (w 0xe9c422804b111a 0x138c01088bc80e3 0x1a445f807109ba 0x1bc025888d0a36)) (q (w 0x3dc0218d6880d3 0xe9c422804b111a 0x1e1c1e8406980d2 0x223427188bd0676) (w 0x1a426e806f0096 0x1a624081068097 0x1c629e847b0cfd 0x3a418b823702f9)))))))) (q (q (q (q (q (q (w 0x14f400c80b080e7 0x1d5408782ef0a82 0x1b2436286bd12b6 0x4dc49b84f3062e) (w 0x10c44d882300e6 0x211407488a3117a 0x16402587eb074e 0x1dc29880b28033)) (q (w 0x164c089404380de 0x149a025c0210fb6 0x79c69882f1053a 0x1ce2328a7080b3) (w 0x1de3818e2705d9 0x1d5203dc465016d 0x131a03bc75f00ee 0x23bc4ad87470942))) (q (q (w 0x20623f824a80fb 0x9b2051c0cd18b9 0x153a056c1b9036e 0xcac3aa40b18eae) (w 0x3dc036407180e2 0x10442e9855a816f 0x13b40c140cd8a06 0x2c2c60340df88de)) (q (w 0x42627581a281c3 0x39c07b82332075 0x45e2c88b3e821f 0x4665e0882d19c5) (w 0x46e23684f10be1 0x1fbc5b285330431 0x14fa08fc0790a92 0x272090c4670a42)))) (q (q (q (w 0xc64352812388ee 0x12b4280412b8242 0x5dc7e780870186 0x146c32140c38642) (w 0x2342378d110a7e 0x2363ce85cd1e7a 0x2e4c7ee8113162d 0x9bc027875f011a)) (q (w 0x20442e6812d0186 0x19c43ce818d10aa 0x1c5c4a9808c826f 0x218441b879d0d06) (w 0x338a046c671026e 0x44c58b8fdd1c2a 0x4ee2e680d71726 0x23409b88370f3a))) (q (q (w 0x53c0b6408d8ce2 0x63401d87f9026f 0x4f642a881110ba 0x1c5c12489530dad) (w 0x1fe409e8de5027f 0x218442a85ab0076 0x4f633b885d08da 0x242209fc46d027d)) (q (w 0x53c0988d1306a2 0x2a9c27783868283 0x13bc084414f96e2 0xd444108a970852) (w 0xa0c34e8141029e 0xedc1bc8375050e 0xec3fc813f0586 0x19dc09e8837086a))))) (q (q (q (q (w 0x218440888550b56 0x1e74046885d08da 0x4263c1811a811b 0x29a046c6710119) (w 0x2ac42a7867905ce 0x9b2053c75f0f46 0x1b740fb81eb00a2 0x9dc62d80f501e2)) (q (w 0x13c62c81830302 0x29c38c86ad0d9e 0x204442a856105ca 0x4f643185e710c2) (w 0x2dc73c822b0161 0x218c09e8837086a 0x110c081903b10a6 0x335a058c861011a))) (q (q (w 0x15c02784250e7a 0x204442a805784fa 0x2c442e813d88da 0x232a058c08d0a92) (w 0x53e08181418cda 0x18dc07a80810359 0x5a62a4812d026a 0x5be58f84a30a9d)) (q (w 0x119c47787550292 0x2a5c36486c508d6 0x1ae43ba81690302 0x158418d8c5d18b6) (w 0x526138827709c6 0xfec47785870591 0x1a7404387130c52 0xecc4b887730f1e)))) (q (q (q (w 0x4b41a481690c6e 0x19b441985490ac2 0x196414c83b282d3 0x11ac477870f0cae) (w 0x60454b86c90d8a 0x9dc138814902d2 0x2f433687431066 0x2c42b0814f09c6)) (q (w 0x40ec2a48b4b0bce 0x2f604681030886 0x20bc461846d00ad 0x191c2d34057914e) (w 0x545a381be8293 0x4d429881ab023e 0x209c2a48a9d19a2 0x1d540b78964826b))) (q (q (w 0x1b14235846711de 0x4d40c08a970d92 0x1fb462d86b90eea 0x138c2b0831f0636) (w 0x2a7403c81492076 0x9dc44f88270a92 0x2d1c510413584e2 0x334425b853116ca)) (q (w 0x152454e87b1025a 0xecc1b4819e829f 0x11ac477870f0cb2 0x60454b86c90d8a) (w 0x28c41388135029e 0x138c0b28743104e 0x2a7403c81492076 0x4d62a487b10ac2)))))) (q (q (q (q (w 0x15c09a81651991 0x2f4058808d0a92 0x15e2a48056826b 0x1dc23f86f70689) (w 0x2442384930966 0x1524294903b09c6 0x2c9c16187f68293 0x4b409983490e32)) (q (w 0x764553875f08fe 0x138c0a4846d04b6 0x1524294903b00ae 0xc4403b825a8293) (w 0x138c0a4825f1992 0x14a481d80b700ae 0x2342a480bd026a 0x281c3b640578162))) (q (q (w 0x116c17f8c8d0fde 0x1de2a482330316 0x3b1203ec0f700f9 0x40c665408d80ae) (w 0x15c427808d0163 0xcbc0ee826c817b 0x1d7c1f0834f0d5a 0x138c36b85ad152e)) (q (w 0x21d442780772076 0x15c05e887103d2 0x4741974135811a 0x1d7c1f0834d0e06) (w 0x138c36b8a8f154e 0x20e4294810f2076 0x7a40468549026a 0x15c43a884f017a)))) (q (q (q (w 0x5ec0e78d8080af 0x10bc0f88b651afa 0x1ec403b8bf91eda 0xb5c25940778a92) (w 0x2362a486370916 0x47a05ec06700ad 0x152403b81f1153a 0x7bc3a58ebe80ef)) (q (w 0x1e408f8fd7189a 0x1dc2598549153a 0x43e0cc805680ef 0x213a08ec5311995) (w 0x2c605e810f0162 0xe405880771995 0x4745a386b71d86 0x3bdc4de884f030e))) (q (w 0x2f40878057199a 0x1de2a7886080af 0x2c62a78d131185 0x176a05ec05700dd) (w 0x2d7408987b915ba 0x10f891e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,32039338462675541940060166),(4,16107331696),(5,98967590600839),(6,1761313),(7,64986625812823191736893574),(8,9335174026811630264434),(9,1040449725651321031),(11,14362787926),(12,15705055338),(13,1058451475145834560),(14,121510062112822),(15,5839126553),(16,1139547609688113266),(17,2039994),(18,15704932439),(19,76171477031510404481728626),(20,139104395960353),(21,9187564045975429071030),(22,9150643533480057020530),(24,118209714733110),(25,1044962122311057576),(27,12618608874393092939858),(29,12483534963),(31,8634067120680888148082),(32,8892199937224012333089),(33,128655813943453),(35,16913195123),(36,127008022642802),(37,1139547610426310770),(39,15975330763532558155808),(43,1117021915707867322),(44,108210298300753607003660310),(45,968390482211733654),(47,1035946122064060530),(48,118207567249479),(50,9187537018878160076914),(51,105565599457313),(52,68312241727916948677771378),(53,968386080339574898),(54,8670807484237389152279),(55,1917043),(56,58654639767849592241938424230773522454),(57,596758430023418982762189094944),(58,132506319429747),(59,106394622548868041376481312),(60,1058472920589369458),(61,1020135434616293555064157765657),(62,127243907144467899847548983),(63,1139547609352282265),(64,950307905725530134),(65,118210990121095),(67,14228750536),(68,544986136809275417),(69,4464503914743447609376),(70,8671010163267883942002),(71,4132543599405718667321),(72,118211526918258),(73,14093516832),(74,2515288693821595278891962281033762),(75,995394484165582994),(76,1917106),(78,15054128499942016876576),(80,869298093384007814),(81,247607654820326871444354056198),(82,465521978768795551508016021619),(83,8762310470361481541651124290510880),(84,1058456975187476648),(86,2474019),(88,12987624852546682282016),(89,1139531664957284466),(91,8670807484237389422615),(92,108208048433061136637419590),(94,1117019714067316851),(95,1139531665628430507),(96,1139547605325471858),(97,76473708761182569862742131),(98,138550948626460),(99,972895731106128019),(100,131953878245434),(101,32342455257716895141478406),(102,9335174026811428511858),(103,9187428918740993122419),(105,837743755846893657),(106,1841990940500246534),(107,139104395567159),(108,138551350943777),(110,1139539912435540168),(111,544983385815302161),(112,391843957598109728),(113,1139540461721452699),(114,990902981179441290),(117,468430991934292023),(118,1787984033285242952),(124,22416023622),(128,131955825238128),(129,1139543212648358002),(132,8356649896469834538596921264848928),(134,1080982120619196528),(135,5132063720829772914332632091607072),(136,119311441690777),(137,16980353224),(138,968386083359498375),(139,1085494517078352041),(140,626470505776439354839140286522),(141,68462706006797076615586006846646009888),(144,193522435727392),(145,123323420671525001447604249),(146,128655746875456),(149,58488567363344409871342301541667438617),(155,34155844045695529261441051),(156,17530678889124769464139782),(157,626470506330044348928457392183),(158,71032730668412438191751200),(159,794794986386243220866085421085),(160,138555109081147),(165,119309226369078),(166,12214255649),(168,6912925721),(169,963875885856792665),(170,138555110015096),(171,193528610037792),(172,1139547608681250930),(173,70729244645756735672549402),(174,1135035758756839558),(175,5131994377749018893908951772061841),(176,9298194926832661831741),(178,62126769528864),(179,1747451636638908488),(181,972895730703474823),(182,508961739648802850),(187,1139543212648005808),(190,2066283061724913549334),(196,544998783004893209),(197,1058472920454586482),(200,623997043438548106786781011990),(202,35737886310417),(205,990848548709261344),(206,911198831170329078187952701488),(208,11843260081674494607377),(209,1837523629186318408),(210,7969808679346279465096),(211,139101979623539),(212,1085495068377948360),(214,76171477279255118197964914),(215,508942495980453914),(221,3691274262),(222,194621209395299),(224,94018043199622),(225,98416089710726),(226,124804368777350),(227,1139535512979595432),(233,1135043459901522009),(235,1135012671697158205),(237,15705333875),(244,131954280898624),(245,10847144912192706764806),(246,128655343976476),(249,626472924144713527747822157938),(250,126456052383911),(254,15704997989),(257,157785757507625),(258,76473745627647470988599449),(259,1860211499453399072),(260,12323785255884297994288),(261,55315034689386229911437448),(266,968389930576674995),(269,15238370819530407149616),(272,1139543212648169648),(274,1842004685469474822),(275,1139547609419292786),(276,1139526167331815457),(277,127247965455200005283831830),(278,10994736881380184383498),(281,1058472920454709362),(284,23018602518),(285,1058470171004846218),(290,136904366006386),(291,1896081971361808440),(293,396364601467600918),(295,127008157278374),(297,1121531011081502901),(298,29058400278),(299,9150580471538992431218),(301,193521630511136),(302,594280736224077410239720456218),(303,138550948839478),(305,1504329834394075216),(307,1360149214235279398),(313,138550948593688),(320,7626493056676983223126425174900808),(322,990907379225952402),(326,72845455256526777952116872),(329,1085494517749325969),(337,26391097901078),(338,11289920815357093109778),(339,100617462112370),(341,102816485367922),(342,31133529438102815655477258),(343,131957100306544),(344,100617327632498),(345,35737819201561),(346,837769598330101906),(347,819754100241612915),(348,9335174016363585175666),(349,76171514199764863985320051),(352,136903627317395),(353,11806461178467179749408),(355,562998336295469085),(357,2373319253934111589753369781477410),(358,76171514199764864320847987),(359,102264782405665),(360,9335174026812032729202),(362,1053963271567491218),(363,1058472916428152946),(364,1841990941238583302),(365,131954281152545),(366,36573400636101000828477472),(367,463919145969909792),(368,35737819283481),(369,1139547610761756872),(371,1824026575273435208),(373,5821299172063578681324966064136218),(379,1058464120469282930),(384,10994750418568285085706),(385,869298093518168209),(400,1139547061341495411),(401,76473561092630749182853276),(402,9298280541962477576307),(403,614074480144493363152495763488),(404,136903762043084),(406,15705006261),(407,1058472919313989746),(409,157786831511632),(410,9298122851646504697873),(412,9335169526511544508531),(416,1017931725836279922),(424,1751930493898776586),(428,9187577556224219463794),(431,1139543212648243404),(437,1058466873208397938),(439,1139547609486778482),(440,132505379938449),(447,138551351017505),(448,1058466872469971101),(449,9187523510829668024489),(464,4237311745521495003116912528498490324432592930),(472,1085497266796888209),(477,74962071650612846535794752),(478,292766414593671200),(479,7932964726946336424000),(480,139102516559986),(481,1139531665762771132),(482,76171477238713925323776114),(484,9335115470120399896733),(485,2398346976348357214230),(486,292764765326147610),(487,1035946122198278258),(489,76473745587108476802629746),(492,9335174030109561127026),(493,129206845006024),(494,139102651064474),(495,14832697501),(497,47833655017494),(500,1121528812594897041),(501,126458267345050),(506,128655746875425),(507,9335174031760506552529),(508,188573157089360),(510,1540287703248683063),(511,8671014676762847412338),(513,62127373287446),(514,76473561187229433383305354),(515,277330306866150151540777033762),(516,136355549880457),(518,139103052914721),(520,136903761952921),(524,120960708722802),(526,6491118865425713389594492801515552),(527,138550948528144),(528,1540297599927115798),(531,9335133469124001595504),(534,1486246156249423882),(536,136352327729185),(538,9150449853955188408377),(539,127243907144476693860114454),(544,1121514514984001650),(545,1085496718316462194),(546,138554170146849),(549,9335151504415446753448),(550,118211594109078),(551,129206643695786),(555,13023964330318157512736),(556,1139547610090717298),(557,124259243802738),(558,227056735281239),(564,12175360053685749637130),(568,1085494517279621265),(569,114912522731674),(570,1540297599927115831),(574,9187564043223227007144),(576,1017931725500735602),(577,138554170064950),(582,94010794573846),(583,14430134386),(585,9150666030035837517881),(586,14161174642),(587,963886882650996851),(588,98968060395688),(591,614090803521092542702476001312),(594,11843503298048497549334),(595,1040442028130115750),(596,13758840947),(597,247603725516224686323537100806),(600,1044962122311057585),(601,71032915243979706371031154),(603,1139522869333803122),(604,9335137996364806938800),(605,35737819299865),(607,1121528812863619241),(608,139102315430088),(609,1121522765482598514),(617,14093787168),(628,207263780757536),(634,626470506329994807135345901622),(637,1085497818096500936),(640,139102315413658),(643,124258908258418),(644,8671010165468786425970),(654,139102785249468),(660,1017931725769457778),(668,9335133493863415980146),(673,9335151500564605853842),(675,1139547609016713330),(676,129208120270962),(677,15705358563),(678,15436898419),(679,1585333595462623264),(680,139101778436253),(682,626472924366146531271154008233),(686,118207835979890),(687,98967590625448),(695,128655343878160),(696,126458267099283),(697,1044962122311319761),(699,111064097464474),(704,9335174015815440072885),(705,94011465662490),(706,1085466478256726161),(709,139104932765884),(715,134152969150578),(718,963881381267652723),(721,1117024664621465768),(722,15705006227),(723,8523368657785053610098),(726,62128313122848),(730,4464621029225822470182),(735,138554169819160),(738,128658296512614),(741,1121498023584948377),(747,886437612163849164542370693178),(749,9335043408677197889568),(750,9150670557827942711496),(752,1139526167868080160),(758,61146921975065661993044060364001869858),(759,9335174009766783688818),(762,98967926169768),(763,66800678634040638034854036),(768,1139540460714762354),(773,1062978720179241074),(774,134705409843314),(775,134705409581170),(776,134704335839346),(777,124808731189362),(781,98967590600871),(784,1117027411990839411),(786,75264524574524632911257745),(787,508966135883333664),(790,1035927976699158551),(791,139104933027954),(792,136905641074802),(793,842271545871089778),(794,118211057238130),(795,124259109388402),(796,9298276030116244635762),(798,1139547610761887858),(802,9335169523759611019379),(803,1139534964968824946),(804,76171514199764863649734771),(805,1135043461982617780),(808,1058473471284658290),(813,1139543212646965297),(814,9335137993614417010803),(816,124259646742642),(826,124259109585010),(830,139104060350578),(831,4464634533977860276256),(833,792358098593123057195991621664),(834,102266796138550),(836,9187564045425673175154),(846,14315123789751604543522),(847,2312442300355490579888528234397714),(850,15089887040847405711394),(851,118761685827698),(853,1139539912703975539),(854,3547439),(858,1139534964834394226),(859,120956816351346),(861,126456119214201),(864,19260588070),(865,124259243827314),(866,3383583),(867,1121520564580032626),(871,3547423),(872,14647165183078376472610),(873,14794739135668052885538),(875,1585333595127021600),(876,1801508028320399418),(878,3186983),(879,3186987),(885,3481903),(887,508963937866612774),(888,3186995),(890,9335169523209788039283),(891,1585388572990169120),(893,1139534962821079154),(895,1139547610090455154),(896,2810167),(897,3547447),(899,132506721067057),(902,1035908187906162790),(904,8671014676764995158130),(908,3547457),(909,118761685311602),(910,134155586953330),(911,1837536825339363386),(916,3285347),(919,1139547610761625714),(924,3481935),(925,3514703),(929,35738087718944),(930,3383639),(931,3449175),(937,1121511768487010418),(941,508966138500841504),(944,1080944184179867760),(950,128107534303346),(959,1139534963089514610),(960,76473708761182573218447475),(962,1139547609687883890),(963,1139547609419415666),(964,9335174026812368273522),(968,120958829617266),(970,23092294582294),(973,4464634533977927385120),(974,16912957555),(975,1751976678219415627),(981,299616552525258930575983132742),(983,11806208973589243494429),(986,74962293205176722878677106),(988,128657626144882),(989,120960709116018),(990,9335174026808475754610),(998,1035927979517337616),(1001,9187537010630480781426),(1002,76473745650164368942637170),(1005,1139547610493419634),(1010,1139543212648169641),(1015,1058473471284396146),(1018,1103502867535650930),(1022,138548666589208),(1033,837749804301860922),(1035,864771402066083904),(1036,463924643527843888),(1040,43985431429146),(1042,40686628110362),(1044,9298244509318241714380),(1046,1139531664151781490),(1048,118761685434482),(1050,1135006073687965820),(1054,950359589014364275),(1060,1121515066619011186),(1065,1117010367815032890),(1071,247725469846421526),(1081,138550679855158),(1088,139101979762803),(1093,391858252256043040),(1097,126454038577185),(1100,1035926881885814886),(1126,13429788191944845393964),(1127,131954281414705),(1128,1504264404861640778),(1132,3383655),(1133,2941249),(1138,792357796324581029851909455904),(1141,2941215),(1143,3449209),(1144,1540287703315832914),(1145,1135039060378615857),(1150,3383599),(1151,131957033410763),(1153,193519952724033),(1158,36573843430029008950460454),(1159,3481959),(1161,1139544862318485724),(1164,1360143716006101034),(1167,1441214007528063008),(1170,1040450275608043655),(1171,7084342435913606955041),(1175,126457864577158),(1176,26391097901082),(1177,1135012669683376192),(1179,157233854021657),(1180,19193585689),(1183,1139543212648366288),(1187,1139543212648317130),(1188,138553901662310),(1189,292766964349403158),(1190,851266649557827642),(1193,3514721),(1196,43985431560234),(1197,3449143),(1199,86322065752122),(1204,3394597262067920928800),(1205,75264524642103368145567896),(1211,252231818252910614),(1215,123617277192009961460531234),(1216,2547999),(1217,18438295717155610491568150),(1218,1292563332980850710),(1224,1117010367546597430),(1225,2892119),(1226,3514655),(1235,292766964349452320),(1236,3383631),(1242,1139543210634641553),(1244,396364600662294550),(1246,12886179873),(1248,13208413754460270542886),(1249,292764765326147606),(1252,26390829465622),(1256,1035930179346415643),(1259,3481969),(1261,10335445067),(1264,1116998273120780461),(1265,864792845160382608),(1271,247725470114955286),(1272,9335174030110903435477),(1276,9150639008432972570679),(1277,292766964349485088),(1279,1116976274834137143),(1281,1612345298024710199),(1283,129207784136843),(1286,1139543212648317098),(1288,118211057508499),(1290,1445686270402904086),(1291,19647258430258388293386262),(1294,139104060407989),(1298,1085497268072218825),(1300,128657626120331),(1305,1116998270905163831),(1307,3449191),(1310,119311374590104),(1328,139103993176218),(1334,136905573990569),(1335,118211594494102),(1336,596758433233301074223644999712),(1338,3247018815222586753046),(1340,14094540954),(1343,127007620407462),(1345,252231819058216982),(1346,11806479192865420607517),(1351,3247018814125625311254),(1352,132505110650929),(1358,139103993348301),(1359,129207784259723),(1368,193522167259168),(1371,562998336295403549),(1376,1288077325875019802),(1380,508942495779209248),(1385,9335110968719057592490),(1386,1121530463808970968),(1391,129207381934285),(1397,1121530461929537689),(1398,115462278439051),(1399,1396163716999209010),(1401,1121528814205984976),(1404,9298240006267967611082),(1409,849303339624973870246088081440),(1418,4169432579004432842784),(1419,1139543212648267957),(1426,508955140767023136),(1427,139102315061402),(1432,132506990485703),(1435,1085481872358776937),(1442,129207381745803),(1443,129207381500043),(1445,132506923581645),(1450,118761685434439),(1451,297137347494716231541116469282),(1453,139103993176251),(1458,127008761258150),(1463,9335137998014275797193),(1479,1139544862318362829),(1495,1139540462862344349),(1496,1139547610493149365),(1497,1139539913106481325),(1498,1139547609687875765),(1504,1139543211641249949),(1505,1139539913106366621),(1507,9335174030111171870889),(1510,9150404801458388541468),(1511,62128312811542),(1519,515041091276016255618669183112),(1520,27716616262),(1522,13556752467),(1530,9335174029561348718773),(1532,1058470170803519626),(1539,157236001693728),(1547,193528878473248),(1549,136354006221005),(1554,62128313155616),(1557,1121523315305160857),(1574,116009685147786),(1575,1116992773347090489),(1580,11806479223652350337056),(1582,14905419607257672720418),(1583,819754099772031030),(1584,123617129618052973334986786),(1587,7416487435122425118868),(1593,1540279456911474743),(1603,972895730300936330),(1604,114912589840528),(1606,98416425255046),(1610,1035946125889290374),(1614,1121528813870252205),(1616,1040455772025569414),(1619,3209985700644520198170),(1622,1080966174814453809),(1624,11031603344631304355874),(1628,1040455773099180175),(1630,120960037904523),(1633,139102516641946),(1638,12886081569),(1641,1585335794216992797),(1643,22415286346),(1645,183625354764362),(1646,391843957598208032),(1647,12323506031599903498314),(1650,1121514518809747640),(1651,864790096045736000),(1653,62871559003796005113151628),(1654,1040455773099180166),(1656,1035945574924869696),(1663,128656954572938),(1669,7969961829223346929810),(1671,76171514199766513923932342),(1673,193521630543904),(1674,13577348635934797389872),(1676,1085494518957547689),(1679,3247018815225808371782),(1682,1121528814205984944),(1684,1139547610761617589),(1686,1139544862318485692),(1688,1612345298024849463),(1689,120960373448861),(1697,136353804386393),(1698,1049465171511795922),(1701,22414934033),(1702,3800425643785635577926),(1711,102265051635847),(1713,132506923409578),(1714,131953609809974),(1721,1612345848116207671),(1723,1135033558256771143),(1725,157787502739504),(1726,9150666051479267508390),(1727,9298276032309361516649),(1728,1062978719843827884),(1730,117659959230487),(1732,9298240006267967209642),(1733,391843407372533792),(1734,1116991675178483832),(1735,1053967120931905690),(1738,819740354534367366),(1741,124806650757288),(1743,931005871798895159290219675704),(1746,120959836577949),(1747,129206710657163),(1749,9150553451042148909206),(1751,136903225057464),(1754,183625354764368),(1761,963872585039691799),(1762,9187564043226314096808),(1767,463901001410412566),(1768,1117019163639873575),(1772,62128581246998),(1776,1139539913509134509),(1777,35737886179345),(1778,1441214007528095776),(1782,8892389092256384262289),(1799,16107307089),(1802,9335137998015349260457),(1804,9187577548526832779416),(1810,1085496717980688557),(1820,1121530462130839705),(1821,1139547609419391129),(1823,1121528814205984849),(1825,1080963973643952151),(1826,1139543210835968173),(1830,9335169524304802873450),(1836,202317723697217),(1838,508966137695313952),(1842,126456722931745),(1852,37783396393906147640672288),(1853,76472675437228434505547921),(1859,76472675473257231524511897),(1862,1085494517749383337),(1869,194070983606320),(1874,138554573144176),(1875,13872496536164938293303),(1877,13097638688034136662050),(1882,1121530463137374361),(1884,1080962878159519856),(1885,4464621029226292314160),(1886,7084369463005371957271),(1889,864771402066083873),(1890,105565599457344),(1893,102265050841121),(1894,1053944579467083944),(1898,1139535513248047272),(1900,136355146842232),(1903,15704998013),(1905,128655344189494),(1912,1058457524204880006),(1913,76473745668169972097417368),(1915,12886147105),(1917,1080990361923018823),(1919,1135043456009175133),(1923,1116998272919207993),(1929,9335137998015013798060),(1930,16913350842),(1931,128658297012326),(1937,1058470170803527819),(1942,138552827338838),(1944,1080981568514555993),(1949,1135033562417520711),(1950,102264246001680),(1954,508942495779176480),(1960,138554572169328),(1961,138555109081203),(1968,1117024663345430617),(1977,183626025984087),(1978,1657386792527921217),(1982,7453178208505624264726),(1985,9335137998015013822650),(1995,463919145969926218),(1996,914287355111333970),(2001,74962256293718157952106630),(2003,9187564043226314383574),(2005,534854175943384603354314457224),(2008,69520318997255801788432406),(2014,9335174030110903435433),(2015,11437526317883373985814),(2016,62128581435417),(2021,2066283055127843782678),(2023,1139543212648112304),(2029,8855256894083166642233),(2030,8892168412026620747834),(2034,6174621713),(2035,1080990366620844071),(2036,166033839628330),(2038,9187577553474769576146),(2039,252231818252910617),(2040,463901551635988505),(2043,1121528814205796521),(2047,463901001544712214),(2054,69521130654015936266649632),(2061,9187577559522083528914),(2068,157234122457117),(2077,14362820694),(2078,14362001441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568089 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b6208ec46f0125 0x146c03b411f80ae 0x1b1423f8755050a 0x17f209ac1830496) (w 0x93c09381b5013e 0x25c2fb858f14fe 0xc8a04bc52d0226 0x370c04b82850c22)) (q (w 0xbec17e82f3026a 0x214c04c82a70562 0x2f478a810f2076 0x1cf46a5409780ae) (w 0x9bc7ee804f0ade 0x164408b83e10972 0x14c441687b90232 0x25c78a881110aa))) (q (q (w 0x24a04bc057017a 0x9f4027409f891e 0x40ec36b875f021f 0x25c42e846d013e) (w 0x47c05e88551022 0x11c43dc8086812f 0xbac0ad89b50a36 0x4cc1b6882304de)) (q (w 0x7b433987432052 0x15c78a805703fa 0x164425c8116813f 0x20b43a18ecd04de) (w 0x14c45e080570f72 0x3c5405e8097013e 0x71422d409f80ae 0x1adc51480bd8386)))) (q (q (q (w 0xaba08bc48f0a62 0x27c04b805702ca 0x27e096855c812f 0x25e02b83f5012d) (w 0x40ea079c0f30305 0x25c1d541198aba 0x6dc1338826812f 0x138c038854e823f)) (q (w 0x25c092407181ee 0x15343c0405780ae 0x4f204bc06f00ae 0x15c04b885d0a9a) (w 0x25e3ce806f0ce2 0x34542f8824d0129 0x15fc18d831d075e 0x25e04b8ec4812b))) (q (q (w 0xc429486830a95 0x4d608286ba824f 0x152c5b7840310b9 0x39c21281350a52) (w 0x123c2ae86350a02 0x153a09ec863025a 0xc8c3a2851b0eaa 0x1bec23f861111e2)) (q (w 0x16ac2a5809919fe 0x4b43fc82d90e3e 0x138c42c88631022 0x54003813d2076) (w 0x10946a641498d76 0x14c4593851708fe 0xf9c09684e30292 0x218c42c813d2076))))) (q (q (q (q (w 0x52602b809710c2 0x14520a7c4e30b59 0xd9c28d86910c22 0x1a0c161809900e2) (w 0x218407b84e3094a 0x3a9a038c8372076 0x1c442e857f09d2 0x40ec0a48837086a)) (q (w 0x21844318859027a 0x1c6096809700ae 0x2f04346860d1b01 0x20247268531164e) (w 0x157209ec5e71db2 0x3f3c25b4149826a 0x1844202415b94c2 0x200c04c8cff0a62))) (q (q (w 0x1c4fd826f02b6 0x4cc339812d0d76 0x3e0a0adc34f0692 0x173448986930c1a) (w 0x4b40ad813c82d3 0x20d209ec1330ce6 0xc142be81dd043a 0x15942b5828d0416)) (q (w 0x236407e81ab0766 0x1d5413787f30e32 0x22423c803d0ebe 0x146c1ef854f12d2) (w 0x145c23f8f9881fb 0x1d9c0de80fd0a2a 0xcd41128f3b083e 0x52400a80d32076)))) (q (q (q (w 0xd24339812d0d76 0x4cc4058833116e 0x230a00ac13d1196 0xf9c0a740fd82ca) (w 0x22c209ec9d1100a 0x11fc2128c251f2e 0x4f42988b270a2e 0x1aec0a480d32076)) (q (w 0x3f607e8133025a 0x5407e81651189 0x56038809700ae 0x3f607380f70231) (w 0x2f343fb8119942e 0x1adc0b482d4827b 0x4620adc531164e 0x466465825f0622))) (q (q (w 0x132c3a4873911a1 0x230c42580f707ce 0x1b5a0b7c425116a 0x1d5416181719aca) (w 0xdc3a687450e32 0x11fc81d816f09c6 0x2c9c0ad85170832 0x5409e81190a62)) (q (w 0x1c4099834d0692 0x5604b8057025a 0x1772038c9830795 0x178208cc5cd16de) (w 0x4f65b7811908ca 0x56e2838a290385 0x10bc2db83c900b5 0x44c2608367050a)))))) (q (q (q (q (q (w 0x29bc1e782c30a96 0xc4294855d1062 0xf842ed416f891e 0x29bc26d811302eb) (w 0x5e62478861026a 0x8842e1826f0b05 0x2a442b2417b8b9a 0x216c2d985b11262)) (q (w 0x1ce4230846502f6 0x1b243658425146e 0x40ec1f38181104a 0x1b620bdc85902f2) (w 0x175c2d881bd0e52 0x60441286c9146e 0x5e481d83e702f6 0x3b620bcc86110b2))) (q (q (w 0x146c0ba417b827a 0x4d429e8a6f09b6 0x5ec24786bb01a6 0x123c0c086c50eaa) (w 0x32240b4851282eb 0x3f3c11083b10226 0xed20bdc5cd0cfa 0x144a0c6c3bd068e)) (q (w 0x23c4212847f0dee 0x3b6478b815319b6 0x1d540c6826f02f6 0x1b143a387390e1e) (w 0x15c0c086c90d96 0x5e40ba903b012e 0x54e02b8097002a 0x230a080c1650201)))) (q (q (q (w 0x3d842624175835e 0x337c212851308fe 0x5d40b286f71df6 0x1b243a381012076) (w 0x1b143aa86cb0e72 0x15c0a981790302 0x2092080c097002a 0xf7c1f087bb084a)) (q (w 0x4d46af8a6f09b6 0x4d624786bb0292 0x34c2a78be511e1 0x2094069c4250d76) (w 0x1d5409a903b07ce 0x60436486c50e8e 0x15c08088cb116e 0x4f2080c015012e))) (q (q (w 0xbac404413d891e 0x40ec0cd851b0a62 0x25c00a8181027a 0x15c45a882f114e) (w 0x4044258ed910c2 0x2dc21088428293 0x40ec36487470d06 0x25c362870f024e)) (q (w 0x11d4771415380ae 0x49c81d81531e2e 0x1b2436287470e1e 0x462093c09700ae) (w 0x602048c48f0122 0x40400a8149024e 0x52605b903a824f 0xdaa0a9c4d31185))))) (q (q (q (q (w 0x96c68984dd0a36 0x1fc406e811082cb 0x39c074883114de 0x5943af86cf02fe) (w 0x217206ec48f1186 0x5bc073807102ca 0xc4188870f0eaa 0x16dc33e808682df)) (q (w 0x39c53784c1085e 0x3740b786c502fe 0x37624780310a52 0x15c45a8f731185) (w 0x5fc3658739024e 0x96c458416f802a 0x5bc0bac4e30842 0x1b2436287470eaa))) (q (q (w 0x37481d80b702fe 0x25c080801500ae 0x329c81d40dd824e 0x3b8c294829d0622) (w 0x49e2a58ed90132 0x3143af87190f5d 0x1eec28d852f0a7a 0x20c426e8111085e)) (q (w 0x3dc074903b0fe6 0x2134188807101ce 0x49c06e88631196 0x25c02b80150202) (w 0x4142198812802b 0x1c62ae86350ae2 0x1ce43aa80d308c5 0x1b2436586c50e8e)))) (q (q (q (w 0xb9c62e83b4818b 0x316403b8ab10d02 0x204442a870f0eaa 0x276c47840d390c2) (w 0x34c4d4874508c6 0x40ec79d885910a6 0x19dc76f812d00e2 0x10e4029800480e3)) (q (w 0x2182002cdb508c6 0x25c00a8071026a 0x3140c040d380ae 0x40ec79d885910c2) (w 0x19dc02b807101a6 0x12038c097002a 0x19b4038400581ea 0x17c0074071802a))) (q (q (w 0x19ec044400f81fe 0x14dc0078273064e 0x146c41b88610cee 0x29e42a5843307d6) (w 0x14a42ae86350832 0x25c00a8057091e 0xb72007c12d00e2 0x214c73c879b0cf6)) (q (w 0x3c044d03b10c2 0x1c421a8837002a 0x137438d87b4801f 0x1a7c32b8d9f015e) (w 0x19ec0f188ef05ee 0x1b240eb837706f6 0x5fc1e58fcb02fa 0x204442a80150cee))))))) (q (q (q (q (q (q (w 0x10d441b885910c2 0x25c294854b001e 0x1fe2007c05700e2 0x10bc16387bb0a5e) (w 0x20c43ef84dd0222 0x152c00780e701d2 0x5404b80570a52 0x2240388435106e)) (q (w 0x1c400a8837086a 0x5a2007c0150cda 0x4cc3fd8b270a62 0x31200ac84f025a) (w 0x4f40c0903b19e2 0x5402b886d10ea 0x3c427866d10ee 0x134a00ac3ab012e))) (q (q (w 0x21c404b8071891e 0x138c16f4089801e 0x25c044903a812f 0x21b443a801503d2) (w 0x3c092800f00ae 0x1f9433e8370801f 0x66400740158b9a 0x25e0a088608113)) (q (w 0x2f04416801519cd 0x11743c140158a62 0x1eac23f8228815f 0x1a34349861f02c6) (w 0x249c298800d207a 0x6742f5826f0b92 0x21c40f4857f015e 0x2d1c40b8039002a)))) (q (q (q (w 0x6c1bf85310d6e 0x33c403381250cda 0x15c43689bd109e 0x21d42718ccd1dee) (w 0x3c006903d0112 0xfdc31d8370801f 0x371200dc5cd127e 0x3274149847d1762)) (q (w 0x13dc4f840578b1a 0x163402b83710ae6 0x19e31d808680af 0x22635680ad009d) (w 0x1cc423083e501d9 0x100c365842d0e72 0x137401040af8306 0x34e57c8516818b))) (q (q (w 0x2834789825102ed 0xdbc80d40dd9f06 0x3fb2076c48f0c5e 0x406247862f06de) (w 0x163400d81db00ad 0x15e2c980868037 0x135426c84850025 0x12a4082c1110027)) (q (w 0x3a481d86710fbe 0x3cf2092c0e701ee 0x1e74064846f0276 0x1e7c072412780de) (w 0x148c28f842502ce 0x49c29f845f0a36 0x1b1439c87551562 0x19bc3fc81830d96))))) (q (q (q (q (w 0x19c442a88610076 0x12481d40e5824a 0x49607280e701ee 0x49e136834b05e1) (w 0x33b404380070475 0x14a409381dd16ca 0x19cc00c8549011a 0x11c40894127874e)) (q (w 0x15bc08b8285052a 0x3ec42e846f1e2a 0x134c049854901fe 0xe9c24785290092) (w 0x29c59b828081f7 0x1f0c23280c90936 0x1b5c263825b087a 0x40ec429807701be))) (q (q (w 0x2ac418b87df01f6 0x49c42a88610456 0x256c3a386eb0eaa 0x1b2c36286cf11de) (w 0x3942b081830d92 0x1a14053c023024a 0x1b477140df874e 0x1b61d380a701be)) (q (w 0x3b8c0818bcf108d 0xc44c8806d04be 0x8c1d380a701be 0x29e3188aea80db) (w 0x37e2c78d1907fd 0x2aa03ccc1b00f1 0x15dc01c821711fe 0x33b465c85751afa)))) (q (q (q (w 0xec765403996ca 0x62055c06d0ce2 0x313409440198ce6 0xbbc14e83050a0e) (w 0x2d9402281dd05e2 0x10cc2178509010e 0x1c0c09340e58a92 0x11fc639874d0d5a)) (q (w 0x53407b81d30c72 0x1b4006903d074e 0x3ee33680230156 0x3dc1a6834f13dd) (w 0x1b0208bc00d207a 0x49642f81850696 0x21c5b281dd022e 0x3dc04680fb153a))) (q (q (w 0x1b4006903d029a 0xe9c05580190a92 0x37e2a480de81f7 0x15240468b4b010d) (w 0xad4181815e824f 0x10c04c894d0a62 0x61c1d68edf1e2a 0x1f0c1678ecb074e)) (q (w 0x10e03680fb032e 0x11fc072870118e5 0x152407b81ad01a6 0xc0c00580a081cb) (w 0x14c41cd80b31786 0x2862a4803901ca 0xb5c5fc85110965 0x8c42980a1140e)))))) (q (q (q (q (q (w 0x3481e8187011a 0x65c3e183a7029a 0x15240368ecb059e 0x23607d80ab0086) (w 0x23414a8471024d 0x1f0c05583a70086 0x10e07d806d032e 0x25a036c531175d)) (q (w 0x23601189490842 0x59204bc12d01f9 0x3ffc36288b10eaa 0x1d540ba40a18306) (w 0x1b2436288b50e8e 0x28481d8c071ffe 0xd3c04b834d0046 0x1b43f940978ce2))) (q (q (w 0x1eec56f85b70222 0x3252050c48f07be 0x28653780a11abe 0x3f4294848f1062) (w 0x39c0748043074e 0x19b433880f72076 0x5947f340ab8032 0x1b143aa8671024a)) (q (w 0x5d46e840e582fe 0x1d543648747024a 0x39481d817f0d8a 0xe9c04b80ab0046) (w 0x2f3a04bc0430032 0xc481d8991016e 0x19c40118097108e 0x226204bc019074e)))) (q (q (q (w 0x39ec74380ab8606 0x27444a485310736 0x45c7ff87cd1126 0x3dc0c38043032e) (w 0xe9c0a6800d207a 0xd3c1a68097025a 0x10c3e68124816f 0x534006903d01ee)) (q (w 0x25c0cb80b7074e 0x2cc5e180aa81cb 0x252440085310736 0x492055c0431126) (w 0x39405580b383ce 0x3481e80f7031e 0x19c405b83a7029a 0x13ea04bc019012e))) (q (q (w 0x27c0a440b78b32 0x2522072c0e7074e 0x3ffc2db89d100da 0xe9c01885290c6a) (w 0x97a07dc12d0086 0x1fda07ec9491ffe 0x151413789d11032 0x173406e817b00da)) (q (w 0xe9c07d903b01fa 0xd341a780e50086 0x282036c6710266 0xc4294848f01d2) (w 0x10c1d3855d1062 0x524338866d01ce 0x2522050c671074e 0xa540bd40b38166))))) (q (q (q (q (w 0xe9c01880b30122 0x6401186710086 0x18046cd40e5812e 0x5ec148828b1daa) (w 0x40ec04685cd01ba 0x1d1c338804301ca 0x1b4050817f0d92 0x1f32036c0970032)) (q (w 0xd3c08b8fff0156 0x643388043069a 0x40f407b818f032e 0xe9c036814d001a) (w 0x287414a8040811b 0x2cc2e6802902f6 0x40f407b86710086 0xe9c036814d001a))) (q (q (w 0x6604680970032 0x21c0d880451f55 0x4442488485195a 0x32425484d30dde) (w 0x218442e857f0076 0x10c42c81e70046 0x1f7c07b903b01ce 0x641d3883701d2)) (q (w 0x32403085b48083 0x39c07b903b0082 0x79c42e802310c2 0x6442c83a7106e) (w 0x15405740418086 0x1e54201849d0876 0x1040648dd9179e 0x79c42e88550b56)))) (q (q (q (w 0x6442c83a7106e 0x1d7c03b40418086 0x3dc28a82550a36 0xad481d849501a2) (w 0x1bc04c85390a52 0x10c020854b1e2a 0x8c1d38019106e 0x3241fc84208083)) (q (w 0x8c430804310b2 0x20dc006903d01ee 0x10600c8041074e 0x8c2a687810f39) (w 0x87c6b1806a80c3 0x60436586eb04da 0x1f7c030809f03ce 0x39c07b80e92076))) (q (q (w 0xe9c41b804310b2 0xa92035c0190082 0x1bc4178822d0006 0x1b2434e895b0dbe) (w 0x1e5411f830b062a 0x79c4e489770306 0x204442a806b00c2 0xe9c41b804310b2)) (q (w 0x10400c802310c2 0xafc34f40038b56 0xbc4177823f0176 0x9b413581851f7e) (w 0x1d3435686cf0e06 0x3dc01d81e70842 0xc006903d1d96 0x10c42c881110aa)))))))) (q (q (q (q (q (q (q (w 0x8c43083a7106e 0x8e421040038032 0x8c43088590077 0x1bc294903b01ee) (w 0x20dc02180030a96 0xfa021c3a70032 0x1bc0218ecb0052 0x6402080031e2a)) (q (w 0x12440634003874e 0xa60e28fa28033 0x21a01fc00d2079 0x19c33140418b32) (w 0xf844e040438b26 0x138c03986d680c3 0x123c1b8811880cf 0x1ae2e6867d0122))) (q (q (w 0xae2036c55519cd 0x42039c7bd1092 0x4603984110a6a 0x1992039c0b906b1) (w 0x10620880a70082 0x17f203bc4df011d 0x2361b883b1016e 0x35c3f28b1719cd)) (q (w 0xed41d0853e811f 0x24638787550f66 0x10243f7820f0065 0x83430d40338a92) (w 0x25e09481a513c2 0x199204fc4111c75 0xe0a021c4110086 0xaec28940a18b2a)))) (q (q (q (w 0x104471c40ab8c92 0x2ce2e485ec815f 0x5cc25780db092d 0x18f205bc531164e) (w 0x1c5c2e48953182e 0x397205ccde50c4e 0x1e14397851b0b92 0x25aa05cc0b906ce)) (q (w 0x3ef410680430652 0xac6e284b10bb2 0x2e3a015c58d0aea 0x3a05dc3d50352) (w 0x48409140038006 0xe0118002801f 0xe9400140238686 0x3261558002818f))) (q (q (w 0xa068c38b0005 0x8d400140db8462 0x396319800281bb 0xa07dc1470005) (w 0x50c00140fd828a 0x4661ad8002822f 0xa090c3650005 0x8c11641238722)) (q (w 0x49e1d48002824b 0xa094c3610005 0xd4c001413386c6 0x4ee1aa8002826b) (w 0xa09ec3570005 0xe340014141871e 0x5161ae80028287 0xa0a3c02312bd))))) (q (q (q (q (w 0x8c36c4149968a 0x58e011871e82bf 0xa0b2cb5b0005 0x2ed400141679766) (w 0x5be35a800282d3 0xa0b9caed0005 0x1bd400141758d8e 0x5ee694800282f3)) (q (w 0xa0becd330005 0x1d4c001417f9b4e 0x6363bf8002830b 0x4e20c7c7910005) (w 0x37b400141398046 0x65e65e80028327 0xa0cdcda50005 0x1fd4001419d9e46))) (q (q (w 0x6a60e38002833f 0xa0d7cde10005 0x81400141b19c4a 0x6d619680028367) (w 0xa0dfc44b0005 0x165c00141c38682 0x7262d28002838f 0xa011c0230601)) (q (w 0xe0400141cb9102 0x73e5088002839b 0xa0ebc5510005 0x43400141d9884e) (w 0xe0528002821b 0x48c0eb8531017d 0x109428d819a814b 0x19ac1888876817f)))) (q (q (q (w 0x1b0c1e2802683b7 0x1302013c48f0902 0x29bc02d81130786 0x192c3308a2883bf) (w 0x1b0c38e848f004e 0x138c1fe88b4804f 0x78e00b80371322 0x21b20f6c0d119cd)) (q (w 0x7c643a883908ea 0x12aa0edc1db13f1 0xb0c46140f381e6 0x2a0a0fbc84710e2) (w 0xc4407041f981ce 0x125412b818e83fb 0x81608b89bc8403 0x275c38785f111c9))) (q (q (w 0x702105c6cb0d8a 0x78a0e0c59d0106 0x39741dd420d8e8e 0x73e06e81cf0382) (w 0x5c678888b1071 0x2c44c981e2841f 0x103423f81cf002e 0x16ec34885190a36)) (q (w 0x191431080870b92 0x31c09d8a611986 0x146c0c487ec8163 0x21c2dd86910382) (w 0x230c66186450c42 0x4ec05888470012 0x2c603780dd14c2 0x21dc6bf831101d5)))))) (q (q (q (q (q (w 0x19a47a8884d116e 0x6260238f531e5a 0x2702058c0b1018e 0x5c51b811116aa) (w 0x3a407b86e90fc2 0x79c3ca826d01ce 0x70643688751072 0xc44090883d02a5)) (q (w 0x1c3c6f2891f06ce 0x2520a9cfe911fa 0x13c56489fb0f1a 0x203441f88431096) (w 0x9f42d5867702a6 0x2c406381a70382 0xd9c38781f682a7 0x24136800311fa))) (q (q (w 0x2c406381531fce 0xf8423685b482a7 0x5c073811109b2 0x3fbc07589770fc2) (w 0x3ae2bf883903ce 0x15602a80511041 0x642e38ef119cd 0x83c0a081150222)) (q (w 0x20f42da812107c2 0x3c1c269846d08fe 0x21d441c81e701d6 0x2c406381a710da) (w 0x225c09f41cf8a9a 0x79407780510272 0x3d144e183cd03ce 0x6e433b8311123e)))) (q (q (q (w 0x20f422640ef84fa 0x3dc1b380170242 0x37444e489a701ce 0x2c413e85ab01de) (w 0x17c209cc1cf02a6 0x15fc3c6813f9aca 0x20fc421884b009e 0x9f40a981b90272)) (q (w 0x5ac7784139839e 0x76400b85c70222 0xacc00181fd0fda 0x3f9c00488c310e2) (w 0x15340d38139108e 0x4e603780b1018e 0x20f409081231379 0x2c406381390452))) (q (q (w 0x1552058c0c70312 0x1f8409cc0170b96 0x339c3ca80e901ee 0x2984058821f01b6) (w 0x20e443681e700de 0x33c6734153818e 0x135400180870282 0x5c20882c107ba)) (q (w 0x39c07480f70fc2 0x33e41c806f14c2 0x484107814100d9 0x256c178829d0c12) (w 0x60c4bb86c9060a 0x20e40f38153019e 0x298405880c710da 0x301c00b406d80de))))) (q (q (q (q (w 0x1c3c48f83050aaa 0x246437688fd132a 0x3ca067c27d14c2 0xc1c1bc812f0262) (w 0x20044ca89fb1262 0x3fa405286ed1592 0x7ec067881f112e 0x2c410f80db0abe)) (q (w 0x33e036827d00de 0x330c001849103bd 0x39c07b8367002e 0x3ce13e89c9134e) (w 0x9f456482e90545 0x20c54f870c825f 0x5c1ee82c1010e 0x20e0378a610a9a))) (q (q (w 0x1b144a582410235 0x4bc0418c0701ee 0xb8404487e90f1a 0x3cc0db81e7112e) (w 0x9f4058864d019e 0x6bc62f408380da 0x21c332859f019f 0x27ec18283671986)) (q (w 0x3ce13e8a611592 0xf84230846908c5 0x14410384d90e66 0x270c1e6870f01ce) (w 0x1554182827d123e 0x3dcc028c80d002e 0x13c39e80f3019e 0x203441f88430296)))) (q (q (q (w 0x19bc058854d0106 0x1b413e806f14c2 0x90c658802280db 0x1fb407b81388047) (w 0x36c75c82b30f2a 0x3f9c42380b1043e 0x1b453080c710e2 0x1a1c2088a6c8107)) (q (w 0x76415985c10fda 0x2415b80830242 0x211c058854d14c2 0x31c03688711fce) (w 0x3dc6e7406d80de 0x19a442688f3116e 0x31c03680471e5a 0x26f409180b680db))) (q (q (w 0x20e0c38ef7001a 0x1b4058c66906fe 0x4ec322406d818e 0x2de2a68a0d0b9a) (w 0x301a067c0c71071 0x7f47a940f38666 0x2dc0238f2d10ee 0x2562097c66900de)) (q (w 0x10947e7846504de 0xb8c10f855f1fee 0x6c450685cd128e 0x166c38389c88263) (w 0x3cb441a80f701e6 0x19a403a8131008e 0x4bc0f3806f0362 0x3ce2a681e7018e))))))) (q (q (q (q (q (q (w 0x213405bc131016d 0x1bc334854d00ea 0x2dc45b412f80da 0x19a42a6807501e6) (w 0x1b6036812f00de 0x1b603680c70161 0x1fa4058c57d0365 0x7546c440b79eea)) (q (w 0x2bc192825281e7 0x18b400b40af8822 0x142c59884d10546 0xd7c4a3821f0226) (w 0x298450685cd162e 0xb843c680b6825f 0x5ec43685c90112 0x2de4588897018e))) (q (q (w 0x1c3c47e80ef04d1 0x31c4368311123e 0x4bc45880b7116a 0x9f4063886c816f) (w 0x2dc13781771162 0x3cb205bc8b701a2 0x5a097c0471b16 0x1bb439d8b6f19b6)) (q (w 0x44c212850b1232 0x283458b8947043e 0x4c603781e7025e 0x38ec26c806110e9) (w 0x18643887e10222 0x29605281371799 0x4841698c6709b1 0x1fc408880a501a2)))) (q (q (q (w 0x1604453882f1186 0xedc1da83050622 0x6041ee808700c2 0x28dc4ca870f002e) (w 0x23f407380e901ee 0x272406386e90dda 0x79c0978a6104d6 0x19a405b813100de)) (q (w 0x1534036806f0cde 0x232c05787fc80c3 0x19a407081fd061e 0x19a443b80471e5a) (w 0x2940688176814b 0x1d60378075018e 0x3cb407980f70919 0x1f82052c06f008e))) (q (q (w 0x146c7e0875b0162 0x2be0bd81690b92 0x70409281e900a9 0x9d436886e1015e) (w 0x21c440a886904f2 0x2be0638a61057a 0x79c159809f0fd9 0x26c21140b194c2)) (q (w 0x1343b083ef006a 0xd4427e8045034a 0xacc4bb87ed01ce 0x7f400b83dd010e) (w 0x2c42d188c30926 0x209c44f80090d3a 0x2bc13e827704e2 0x79c0e881f5057a))))) (q (q (q (q (w 0x31c4678a61016e 0x2dc0f38075014a 0x1b4037866f0cd2 0xd6030826f0a9a) (w 0x351447789910ca5 0x212c49f86e90afa 0x187c00e850b04d2 0x251c10f817b04de)) (q (w 0x17340bb8d2d162e 0x396200ec0d1141a 0x4fa022c17b0b92 0x211c022884b0afe) (w 0x11641f80890f1a 0x19a442680c71072 0x18413e80ce80c3 0x52c426801d108e))) (q (q (w 0x1bc33480351086 0x36200ec06d0a9a 0x20a01ac01d018e 0x7600e8035018e) (w 0x3dc445860910bd 0xd64268d7703ce 0x22da02cc0590995 0x19a40238f2d006a)) (q (w 0x38a01ac01d025a 0x28342e68947028a 0x1702036c54d00c3 0x3bc18383790166) (w 0x247c6f2827d043e 0x22c443688011fd2 0x1b2c37589d70b56 0x3bea03ac6c50e1e)))) (q (q (q (w 0x182410784cb04fa 0x1d40f3885f04d6 0x18406381170376 0x1d1c07b854d006a) (w 0x2b0436586eb0d92 0x26e00e812d002e 0xca426883e108c5 0x39c08884d6814b)) (q (w 0x124c1598fcb0fda 0x45451940af90e2 0x9f443a881701d6 0x29423183e1015e) (w 0x87c2e384250a22 0x1d40f3826b04da 0x1b2c3758739015a 0x4b454e809b0302))) (q (q (w 0x31c07d80fd022e 0x153400e803500c2 0x109466d805080c3 0x6bc2e3884b18be) (w 0x1c3c0d38de5012a 0x1b1439e878d043e 0x13c4988045079a 0x19dc2d5854d0302)) (q (w 0x210c0a5883f101a 0x31c41c884704fa 0x4b401a806100da 0x47c40a401d803a) (w 0x7403740358372 0x15f447e821a803b 0x9f448f8b150e1e 0xc8419c8012808b)))))) (q (q (q (q (q (w 0x5dc0688d8c80a3 0x1a0c20e826f1c2a 0x1b2c36286eb0e1e 0x144073818300c3) (w 0xeca036c5cd01ae 0x301a03ac9c30cb6 0x35c036801700c2 0x3742e140618b9a)) (q (w 0xefc1dd406d8866 0x173403680c700a2 0x38540f68176812b 0x2894089409b818e) (w 0x109422f8465011e 0x9bc134821f0b86 0x1b2c37587390136 0x18404a8017180e))) (q (q (w 0x173406b801d018e 0x4ec227406180de 0x18ec32e8daf010e 0x6c1fb829713c6) (w 0xac6928af30b1a 0x31c06b85cd00c2 0x412030c01d00de 0x187c123408f94c2)) (q (w 0x60434b84dd0d92 0x1d840968145124a 0x14b40cb8a61034e 0x1fb400481050ba6) (w 0x26e0d38104812b 0x254022c46d0089 0x101a04ac0e701d2 0x23bc21b86570816)))) (q (q (q (w 0x1b2413e86030542 0x60c0dd89c31506 0x26a04ac561012a 0x270c10f87f101ce) (w 0x230c13e8ac905c2 0x8c2f64095812a 0xa8c4a5804d0482 0x249400c80e70052)) (q (w 0x1e340b28111020a 0x9f441788a7009e 0xc44186830713fe 0x16ac2b080950926) (w 0x740378061018e 0x19542738406812b 0x180c15088c30cae 0x3dc66e89c3123e))) (q (q (w 0x1b1438786c911de 0x904084409b980e 0x29613e8de50546 0x1c3c04d84930622) (w 0x3dc60381bb0d8a 0x31c2b08095002e 0x55a04ac061003a 0xa436289250eaa)) (q (w 0x4b407e80fb0302 0x39c07487e1011e 0x98a047c0c710e2 0x10dc0ee857d0bd2) (w 0x10ec0d1409b92ee 0x2f3c2018ab109d6 0x9d404d8c611bb2 0x21d44388869102a))))) (q (q (q (q (w 0x1b2c39c86c9018e 0x26e0c186c50eaa 0x10dc2be846d0411 0x1b2c39c86eb0d92) (w 0x522057c01d0306 0x28cc08283bf182e 0xa8c10f81a7015e 0x60c36287550136)) (q (w 0x21d40308871011e 0x7403780c7012a 0x1d540f486d6811f 0x23c00b8c070d8a) (w 0x184063809510ea 0x1b62ea806c811f 0x30ac4928eb90ec2 0x15e204ac00900fe))) (q (q (w 0xfcc017848500ae 0x2404a81071a16 0x1c3c05283290026 0x39c0c181bb0d8a) (w 0x15840e583290026 0x74326806100de 0x143c2e1402f811e 0x36c0b385d50006)) (q (w 0x27c61581d91d72 0x31ca001c0090822 0x1fb425d86091e62 0x1aac00b827d0006) (w 0x10c08d87ec8007 0xed415183050482 0x1aac00182e1076e 0x1b143a389d70e1e)))) (q (q (q (w 0x301c0dd86c90d96 0x1584017801701ee 0x23c326806100de 0x1b46734003803a) (w 0x31c03f8c2b077e 0x21c64384a68013 0x5a40a481670152 0x146c2128485099e)) (q (w 0x1f847e0840309a6 0xca400980e70012 0x2a2004c0c70396 0x1f840b481671856) (w 0x7c28d84dd084a 0x7a46ec8bcf0806 0x21c4004801701ee 0x7403780c70006))) (q (q (w 0x15a001c08f00c2 0xc141b386650b16 0x39c004c9c31296 0x9f40a581650026) (w 0x112017c0c71072 0x246c28043060a 0x52c13e802f02ca 0x3f92004c0c71072)) (q (w 0x1a4c2e1851b084a 0x5ec0d485f50f82 0xac692801b178e 0x1bc00488470b9a) (w 0x2600e80030296 0xa436f804d0249 0x90449280190d3a 0xa8c0ff8c4f0636))))))))) (q (q (q (q (q (q (q (q (w 0x39c4e489c31296 0x9f42d581650026 0x7ac00081248027 0x90434e86dd0dbe) (w 0x252c15181ff0636 0x5a000c9c91386 0x13c3af801302e2 0x20340a5884704fa)) (q (w 0x212c0638839107e 0x30c09e81768027 0x62d5800104de 0x158400080e700a1) (w 0x5dc0688c5e8003 0x1f9427a40199c2a 0x1b5c2a784650a36 0x212c0bc80170037))) (q (q (w 0x64137804f0ebe 0x203400981790002 0x1bc0638839107e 0xc004884b003a) (w 0x19a406388768003 0x233421f80548007 0x1b442f6877d0046 0x379413483070482)) (q (w 0x1c3c45588f3123e 0x19a47a889d70dd6 0x6ec36586c50406 0x261d680f7180e) (w 0xc0048047002d 0x262d585610c9a 0x3d443aa81d304b5 0x5c60386c50cd2)))) (q (q (q (w 0x740008009008e 0x4e33488768013 0x10942db8e3f08bd 0x1ce433481910156) (w 0xb3407b8c070d96 0x31c0098047002e 0xe00080028027 0x10dc27382a1080d)) (q (w 0xc4403e8cdd1386 0x301c0dd86c91ea6 0x1584023801701ee 0x7400180130bce) (w 0xe03780090002 0x1fda004c4df0121 0x1494212851b0336 0x1d7c39e8cd71a26))) (q (q (w 0x400188728027 0xc6c1ba83b28003 0x66044875e8007 0x200ec0d117e9) (w 0xf9c0024001824e 0x4ac4bf83b2800b 0x8e007827104ee 0x12017c70f0eaa)) (q (w 0x8140414005816a 0x31c00080d90002 0x10e2de81208003 0x11606d81430241) (w 0x3af40f484e5151d 0x11e25e8cf10fc2 0x162015c02b1a1d 0x2b4c090404d87ce))))) (q (q (q (q (w 0x5fc21981490c26 0xb440e381c501ba 0x3bca028c0010c5e 0x270c4a5830506ce) (w 0x477b862f119e 0x30407d81c480ab 0x14600082d100a2 0x16e428c86130241)) (q (w 0x15e317868f0b6e 0x2143ea841717bd 0x50409181a90572 0x12dc01e805701a2) (w 0x1e003800114c2 0x2a0c80681510fb9 0x18bc7798305007b 0xa7477b80171b0a))) (q (q (w 0x151c09a80010a8e 0x15e00087890202 0x4b428680c514e9 0x14402b847f000e) (w 0x5c6c2804700aa 0x3bdc3c482d10202 0x143409040078002 0x1a3c06481850b72)) (q (w 0x89c01081a9067e 0x86168862f0f0e 0x840038a3d06bd 0x409387890202) (w 0x70c1008042800f 0x15740bf8107191a 0x86000848f0c6a 0x10e2a480690465)))) (q (q (q (w 0x1c6a010c0070041 0x1c5c4a9800102ae 0x840c5849f123e 0x43477b80071e0e) (w 0x123c64a40218002 0x8400080431b2a 0x410381628043 0x247c38788fd006a)) (q (w 0x840c5849f04fa 0x19dc2d58001021a 0x8677b80071e0e 0x328401ac3e11371) (w 0x11e00b80010a92 0x2c944238fe701c1 0x14677b8f07093e 0x2c0f78035065d))) (q (q (w 0x1524023818d035e 0x5c6c28d4300a2 0x3bdc00380010042 0xd6000806a8043) (w 0xd4021c18b0085 0x54443640358002 0x1c3c03a40518fc2 0x40a02ac1830d8a)) (q (w 0x15402840578002 0xd400b8d8500ae 0x1c7838ef70042 0x20e47f8886c800f) (w 0x9f44e140218fc2 0x1e0938006806b 0x7e3f081e9003d 0xba01acd850069)))))) (q (q (q (q (q (w 0x211c60389c30d8a 0x1fb444f8827118a 0xbe6c28017006a 0xb144eb80b30c15) (w 0x1b2c0db821f0482 0x60c4e482a31296 0xd613e85610002 0x1c00f802f1fb6)) (q (w 0x40218d85002e 0x3e9c34440519dee 0x10c2a4864d00a2 0xbc00f40518002) (w 0x1b2200fcef7002e 0x20e443a81830456 0x1644388402f8002 0x18e401683d70016))) (q (q (w 0x7c04085490362 0x1447838d43008e 0x361400b80071dee 0xf6a005c0010086) (w 0x2841ff80650b26 0x230c1158846803f 0x60c4e186c904fa 0xbe017802d8002)) (q (w 0x434021c00100e1 0x15677b80518002 0x1d5411f86a5001d 0x79c3628fb10f2a) (w 0x24e4189830901d2 0x1f8443b886d0042 0x3bdc40a88691072 0x225c01188b6801f)))) (q (q (q (w 0x270c4bb81e70fd2 0x60c36287550e1e 0x1f74011884c8043 0x1d540568021107e) (w 0x1b2c36286eb0e1e 0x1f62010c9c30306 0x157426e8117058e 0x407487f31062)) (q (w 0x84000803101ce 0x9ec04687c08047 0x358c043406184de 0x123c3ca8ce5043e) (w 0x418787e903ce 0x313c0008031060a 0x16c0998d6280cb 0x39c02dc48f0aba))) (q (q (w 0x313c261800100ca 0x3bdc00080550046 0x8e003800b001e 0x256c187804d0fd1) (w 0x210a02aca370e8e 0x1b2402a87dd02a2 0x361401080558306 0x3bdc0078023002e)) (q (w 0x1e093800b000e 0xbb4685836f1e0d 0x6d40e4829d042a 0x1c005c0010132) (w 0x24dc364895b01d2 0x150a007c7e11072 0x940e4851b033e 0x3c00b84e50a7a))))) (q (q (q (q (w 0x24dc3628755000e 0x477b87e11072 0x8e3358876801f 0x3e003886f001e) (w 0x407680b90219 0xa740fc803080cb 0x3c1c034c0990092 0x211a035c00100ca)) (q (w 0xf4a036caef123e 0x7cc70c806f837e 0xd9c28e40718c5e 0x1b47de82131d1a) (w 0x1c4182833f0766 0x212a036c0170002 0x2bbc48187dd00f6 0x1b47838d43005a))) (q (q (w 0xa744ad870f0eaa 0x940da86c90d8a 0x1ac6c280170306 0x1ae0078ef7000e) (w 0x120c2df830f00d1 0x3c77b80070002 0xa7425d406980d6 0x5c24180250b7e)) (q (w 0x3c003806b00d2 0x60c4c0800a80d3 0x39c2478daa8017 0x1a42a586470016) (w 0x3c0328001000e 0x2e00080311dee 0x86010830f0b7d 0xc401080e90b7d)))) (q (q (q (w 0x3bdc003800b0002 0xf2005c069001e 0x5c02a8025053a 0x1c034800b1b0a) (w 0x1e093800f1dee 0xf02005c13502b1 0x404384b70252 0x1e0638006801f)) (q (w 0x2be2010c5c5116d 0xdac22185a70892 0x1524122800709fe 0x1e24122801f0002) (w 0x7e0008549024e 0x116c0c5817f01c9 0x960008549091e 0x2f3c6ec84e31dfd))) (q (q (w 0x19d201ec02f0926 0x21d202ac6370252 0x11c24984e3006a 0x211a017c017005e) (w 0xbc07b884b029e 0x8440f7865107c2 0x6340078b650c36 0x42a481af153a)) (q (w 0x2ada007c025002e 0x21344c8884704fa 0xf407b88390fee 0xbe0128017001e) (w 0x1545a580df010d 0x390a01ac0010a92 0x233c70789c90dde 0x31342be80970356))))))) (q (q (q (q (q (q (w 0xfc45b2865103ba 0x10cc2178029010e 0x6b408b849501a6 0xd4019800f005e) (w 0x9400b807900aa 0x40938549003e 0x1754397400f800e 0x212411382b90352)) (q (w 0xb4406680070002 0x3762012c0070002 0x4341b580e70a36 0x400384ff1062) (w 0xbe4998dd88053 0x22c460388eb1405 0x11b4105403d9df6 0x19942be818304fa))) (q (q (w 0xbc13e89c3060a 0x6f41838eaa805f 0xf4023c0e11392 0x21c44138fe7113e) (w 0x972017c001005e 0x10bc7be812d179e 0x3dc01784dd0822 0xa400b85ab000e)) (q (w 0x5b2017c00f004a 0x1fdc42688470a4a 0xbc406883f1072 0x11fc269402f804a) (w 0x35ec0c14065841e 0x270c18286650afa 0xa4007806504fa 0x1a6014801701ee)))) (q (q (q (w 0x227c01e80f7008d 0x443888271fce 0x11e29781cc807b 0x5c2d580690079) (w 0x11c208800f0052 0x4a014c007005e 0x20e44268847021e 0x94014880d107e)) (q (w 0x11cc09985c28027 0x1c208850308a2 0xb040bf80bc8053 0x40038441091e) (w 0x1dc44ad8058805f 0x301c12a86c90e9a 0x1a607b886d19e2 0x149466980091509))) (q (q (w 0x225c45b880102c2 0x28dc3878755009a 0x1b24362895b0e8e 0x3dc1f181830376) (w 0x2262004c02f002e 0x25dc0f387cd0326 0x104182833d1bc6 0x3dc0038001008e)) (q (w 0x1a4004802f002e 0x4424802f002e 0x49c0098025000e 0x1ab41344009801e) (w 0x9bc23f80370e9a 0x87c09985fb14f2 0x173c2178d630052 0x5c00384dd0822))))) (q (q (q (q (w 0x2a12014c127005e 0x18c4182807311b6 0xde0008007014e 0xfa41b884bf18bd) (w 0x1a40d087c080d3 0xdf401b8061076a 0x400388490216 0x4743e04037907e)) (q (w 0x317c02281930fa6 0x45c0238041067a 0x21341f380370fee 0x212400488391086) (w 0x4c01780170052 0x1c0008127004a 0x37444e44009801e 0x19413e89c30622))) (q (q (w 0x5c01e801701ee 0x2400785ab00a2 0x359475d80168027 0x212c423884304fa) (w 0x400988390062 0x16a009c009001e 0x1ed438d80ff09f2 0x4247805f02fe)) (q (w 0xec4364025800e 0xb2c32b402f90ea 0x138c0458ea71386 0x6ec1f188b50622) (w 0x3dc0c186c911de 0x25dc03b84c8806f 0xdc0f383e71ae6 0x78c23f809308ce)))) (q (q (q (w 0x60c3648747146e 0x179c017801701ee 0x4c012801701ee 0x2f8201bc00f0012) (w 0x19c538875508ca 0x9ec1d887c0807b 0x8f400d404184de 0x13c0af875f0da6)) (q (w 0xf418e831b0082 0x433b85cd0cfa 0x6e41f880d0b56 0x39e429e84570cfd) (w 0x26a40028180807b 0x163af87550d9e 0x1a9462e822313f5 0x274173868101aa))) (q (q (w 0xc6c0028ab10a9e 0x6c426803d063a 0xec1f380f101ea 0x20e442589911086) (w 0x5c01b880d107e 0x2400785ab004a 0x2d5a002c1270026 0x359475d40098482)) (q (w 0x212c423884304fa 0x10cc0ce400f9072 0x60c4c0804c8027 0x3dc12a87710e9a) (w 0x961888dd08037 0x4600380010021 0xe40c781ef1d85 0x1c08b8531168e)))))) (q (q (q (q (q (w 0x44666800d030e 0x42a48005137a 0x6bc0c68ce700ae 0x347a01bc0010a92) (w 0x11fc21281e919e2 0x14c40be81d7002a 0xfc2718ccd001a 0x44de80110862)) (q (w 0x140cc8037000a 0x6b462680968023 0x45c00980550072 0xcc03c8549000e) (w 0x26f400681870002 0x1400f8011199a 0x28dc02c4011806a 0x1cf439b87030e8e))) (q (q (w 0xfc0068cf11ee6 0x4401f80f71cca 0x339a006c005029a 0x1c00086251092) (w 0x3416d81930052 0x440028ccd137a 0x10942a285c6801b 0x9b466d8d31043e)) (q (w 0x1d243568739121e 0x79c01f81f10e9a 0x39940068005029a 0x140cc80050022) (w 0x14b40374005824e 0x12c31784111d6a 0x360038001003a 0x12c31780bb0821)))) (q (q (q (w 0x8c2c680070002 0x21bc00680228023 0x144378011000a 0x18bc38e80648023) (w 0x21c4002854b0002 0x4e002886f0046 0x116415c850307b1 0x40ba800701ae)) (q (w 0x21bc0098023002b 0x5a009c0050a96 0x7607380f70aba 0x22008c0110025) (w 0x252c151820b060e 0x11b40c181bb19ba 0xa7407b8bcf09c2 0x26752827d0132))) (q (q (w 0x9042d7878d0bd9 0x252c1518089060e 0x4e13e80f719ba 0x2200fca15076d) (w 0x5c00685610c9a 0x29e4208400980a2 0x183c309812915aa 0xac04c8001000e)) (q (w 0x100a004c0090047 0x347528dd9017e 0x240008117003a 0xc1466e40098046) (w 0xa74003800b0bde 0x5c2a580010dfe 0x152c000862f0e3a 0x5cc22485368017))))) (q (q (q (q (w 0x1104247815d02b6 0x7240008245000e 0xa46c580168053 0x8475281e704fa) (w 0xae004800b0a96 0x3a940f3827d1391 0xac08b801d0042 0x2e00480010016)) (q (w 0x29e4497876d1051 0x123c3538029028e 0x152c003844109fe 0x6c01040298002) (w 0x2c00a8029002e 0x1400880090a96 0x8c00684828013 0x19ac05c884c8017))) (q (q (w 0x400288451072 0x16643ed400d908e 0x422c83d90a06 0x152c0068483000e) (w 0x2600280090016 0x5c07b84e3179d 0x2e43888750086 0xc44453882f0025)) (q (w 0xa7413e801f13f2 0xb2006c0f70132 0x3dc2b0800d0926 0x240058051002e) (w 0x640b8400b800a 0x5c423827d107e 0x212c41c80010062 0x363a005c00b0012)))) (q (q (q (w 0x15e42ba83e101f2 0x256c39c82f103ba 0xa740c186c90d96 0x461b88292801b) (w 0x126400e85910019 0x1404c81b50252 0x4e00580d70002 0xdc42c28e4518bd)) (q (w 0x3a6c36b40118022 0x443e0827b08de 0x6d409481351986 0xc400b88450132) (w 0x212c41c800b0002 0x2e00280130012 0x57407d876d0019 0x1c02480e701fe))) (q (q (w 0x360e480990002 0x5c66e81db02a9 0x1404c829d001a 0x14241800b0012) (w 0x26140c1400b8016 0x7408c81de801b 0x123c006801181ce 0x21b40f3829d0002)) (q (w 0x340128a828027 0x422d800d853a 0x123c00880050a96 0x152c000845b0c8e) (w 0x191c22d8013000a 0x14004854b0002 0x3dc01740118016 0x3dc00680988027)))))))) (q (q (q (q (w 0x1400880170026 0x1bda006c0090016 0x78c1068b030eae 0xc1564011802e) (w 0x1b14138842b0e1e 0x6041e688250fee 0xe41f812d022e 0x1464031805d19d5)) (q (w 0x1614009ccff0a02 0x119423787c10006 0x1c008847f0126 0xf9c4c888451072) (w 0x212c01d80f1001e 0x5c00588430012 0x6d4000800d0062 0xab2001c0050132))) (q (q (w 0x604231827100a6 0x1d3436487370112 0x5c1f381e3041a 0x24c421580a28023) (w 0x4b40094015904a 0x11bc3e08585002a 0x4423f809308ca 0x784001831b0196)) (q (w 0x20e441f880d000e 0x3d41f3800f108a 0x24425803b01e2 0xc400b800b1086) (w 0x2640da8001001a 0xdc42fe4003800a 0x24343e0857d0b0a 0x26444258839032a)))) (q (q (q (w 0x3c0b7884307ce 0x3401880170012 0x6d4000800b0a96 0x1e00180050132) (w 0x1cec2b585b108c5 0x9b437486ed146e 0x1c18e831b0196 0x211441c883f0006)) (q (w 0x3c407a83e7000a 0x210c004884b0076 0x3401880170016 0xec01040038002) (w 0x5c24180f702aa 0x152c0008003004e 0x49c004800b000a 0x8a430885428007))) (q (w 0x2640e481170a62 0x1400089bd088a 0x6381270006 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  intro h15 h23 h39 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u23 (R u15 Z320 15) 23) 39)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3955,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z973 18),(R u34 Z1802 34),Z2912⟩,⟨⟨Z293,Z4097,Z293,Z293⟩,Z1196,(R Z2085 u45 45),(R u61 Z3187 61)⟩,⟨Z548,(R u95 Z1384 95),Z2265,Z3578⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),Z1527,Z2655,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1025 23),(R u98 Z1841 98),Z2966⟩,⟨⟨Z398,Z4146,Z398,Z398⟩,Z1239,(R u34 Z2132 34),Z3325⟩,⟨Z612,Z1418,(R u48 Z2343 48),Z3635⟩,⟨(R u48 Z792 48),Z1547,Z2694,Z3863⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,(R u18 Z1081 18),(R u34 Z1918 34),Z3010⟩,⟨⟨Z429,Z4162,Z429,Z429⟩,(R u18 Z1293 18),Z2179,Z3445⟩,⟨(R u109 Z653 109),Z1442,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3703⟩,⟨(R u82 (R u65 Z862 65) 82),(R u95 Z1640 95),(R (R Z2748 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1120 82),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨Z498,(R u82 Z1334 82),(R u48 Z2228 48),Z3521⟩,⟨Z704,(R u95 Z1485 95),Z2594,Z3765⟩,⟨(R u23 Z924 23),Z1746,Z2802,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R u34 Z1812 34),(R u61 Z2931 61)⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4117,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,Z1222,Z2094,Z3222⟩,⟨(R Z564 u79 79),Z1397,(R Z2275 u112 112),Z3601⟩,⟨(R u15 Z778 15),Z1532,Z2671,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1038 23),(R u39 Z1856 39),Z2981⟩,⟨⟨Z403,Z4150,Z403,Z403⟩,Z1267,(R u98 Z2145 98),Z3335⟩,⟨Z616,Z1427,(R u109 Z2361 109),Z3642⟩,⟨(R u48 Z797 48),(R u127 (R u95 Z1592 95) 127),Z2699,Z3868⟩⟩,⟨⟨⟨Z187,Z4047,Z187,Z187⟩,(R u18 Z1089 18),(R u98 Z1936 98),Z3016⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),(R (R Z2195 u47 47) u59 59),Z3463⟩,⟨(R Z665 u79 79),(R u61 Z1457 61),Z2525,Z3721⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),Z2753,Z3907⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4071,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),(R u39 Z2014 39),(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u15 Z518 15),Z1349,Z2233,Z3539⟩,⟨Z714,Z1501,(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨(R u23 Z936 23),(R u39 Z1765 39),Z2878,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R u98 Z1827 98),Z2948⟩,⟨⟨(R Z378 u7 7),Z4121,(R Z378 u7 7),(R Z378 u7 7)⟩,Z1226,(R u109 Z2103 109),(R (R Z3226 u125 125) u128 128)⟩,⟨Z593,Z1401,(R u109 Z2320 109),Z3615⟩,⟨(R u15 Z783 15),Z1536,Z2680,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,(R u109 Z1887 109),Z2994⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1277,(R u98 Z2154 98),Z3359⟩,⟨(R u15 Z620 15),Z1432,(R u109 Z2365 109),Z3665⟩,⟨Z820,(R (R Z1628 u31 31) u64 64),(R u61 Z2717 61),Z3872⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u98 Z1943 98),Z3091⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨Z690,(R Z1468 u31 31),(R u34 (R u18 Z2551 18) 34),Z3745⟩,⟨(R u82 Z907 82),(R u34 Z1720 34),Z2783,Z3914⟩⟩,⟨⟨⟨Z275,Z4075,Z275,Z275⟩,(R u23 Z1184 23),(R u48 Z2025 48),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u15 Z525 15),(R (R Z1367 u31 31) u59 59),(R u48 Z2241 48),Z3553⟩,⟨Z719,Z1508,Z2636,Z3792⟩,⟨Z963,Z1782,(R (R Z2884 u55 55) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3995,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z385,Z4142,Z385,Z385⟩,(R Z1230 u87 87),Z2117,Z3317⟩,⟨Z605,Z1406,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3619⟩,⟨(R u48 (R u15 Z787 15) 48),Z1541,Z2690,Z3858⟩⟩,⟨⟨⟨Z172,Z4035,Z172,Z172⟩,(R Z1071 u87 87),(R u34 Z1906 34),Z3001⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,(R u98 Z2163 98),Z3403⟩,⟨(R Z643 u45 45),Z1438,(R u48 Z2453 48),Z3684⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1633 95),Z2733,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4059,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1113 82),(R u98 Z1950 98),(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z483 u2 2),(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨Z698,Z1478,(R u98 (R u82 Z2577 82) 98),Z3761⟩,⟨(R u82 Z914 82),(R u98 Z1737 98),Z2793,Z3918⟩⟩,⟨⟨⟨Z283,Z4081,Z283,Z283⟩,(R u23 Z1189 23),Z2056,(R u61 Z3183 61)⟩,⟨Z541,(R u95 Z1373 95),Z2253,Z3572⟩,⟨Z723,Z1514,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R Z969 u87 87),(R (R Z1798 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3956,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z981 18),(R u34 Z1803 34),(R u61 Z2919 61)⟩,⟨⟨(R Z296 u66 66),Z4099,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1197,(R Z2089 u45 45),(R Z3203 u64 64)⟩,⟨Z554,(R Z1391 u123 123),Z2269,Z3579⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),Z1528,Z2656,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z1026 23),Z1850,Z2968⟩,⟨⟨Z400,Z4147,Z400,Z400⟩,Z1247,(R u34 Z2134 34),Z3327⟩,⟨Z613,Z1423,(R u48 Z2344 48),Z3637⟩,⟨(R u48 Z793 48),Z1551,Z2695,Z3864⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,(R u18 Z1083 18),(R u34 Z1922 34),Z3012⟩,⟨⟨(R u65 Z434 65),Z4163,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1297 18),Z2185,Z3452⟩,⟨(R u109 Z654 109),Z1447,(R (R u48 Z2461 48) u64 64),Z3704⟩,⟨(R u82 (R u65 Z864 65) 82),Z1643,(R (R Z2750 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1121 82),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1337,(R u48 Z2229 48),Z3527⟩,⟨Z705,(R u95 Z1487 95),Z2604,Z3771⟩,⟨Z926,(R u39 Z1751 39),Z2804,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),(R u34 Z1813 34),Z2932⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4118,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1223,(R u109 Z2096 109),Z3223⟩,⟨Z565,Z1398,(R u109 Z2307 109),Z3602⟩,⟨(R u15 Z779 15),Z1533,Z2673,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1039 23),(R u39 Z1868 39),Z2989⟩,⟨⟨Z404,Z4151,Z404,Z404⟩,Z1268,(R u98 Z2148 98),Z3337⟩,⟨Z617,Z1428,(R u109 Z2362 109),Z3644⟩,⟨Z814,(R u95 (R (R Z1600 u79 79) u87 87) 95),Z2700,Z3869⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4048,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1093 18),(R u98 Z1937 98),Z3017⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),(R (R Z2196 u47 47) u59 59),Z3464⟩,⟨Z671,(R u61 Z1465 61),(R Z2537 u97 97),Z3722⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),Z2778,Z3911⟩⟩,⟨⟨⟨Z244,Z4072,Z244,Z244⟩,(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R u48 (R u39 Z2016 39) 48),(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u15 Z519 15),(R (R Z1363 u31 31) u59 59),(R u48 Z2235 48),Z3540⟩,⟨Z716,Z1502,(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z941,Z1770,(R (R Z2880 u55 55) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3986,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),(R u98 Z1828 98),Z2958⟩,⟨⟨Z380,Z4122,Z380,Z380⟩,Z1227,Z2106,(R (R Z3227 u125 125) u128 128)⟩,⟨Z594,Z1402,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3616⟩,⟨(R u48 (R u15 Z784 15) 48),Z1538,Z2681,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,(R u109 Z1898 109),Z2995⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1280,(R u98 Z2157 98),Z3395⟩,⟨(R u15 Z621 15),Z1433,Z2374,Z3670⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1629 u31 31) u64 64),(R u61 Z2720 61),Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u98 Z1944 98),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),(R Z2218 u111 111),Z3489⟩,⟨Z692,(R u95 Z1474 95),(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),Z2787,Z3915⟩⟩,⟨⟨⟨Z276,Z4076,Z276,Z276⟩,(R u23 Z1185 23),(R u48 Z2028 48),(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u15 Z529 15),(R u95 Z1368 95),(R u48 Z2242 48),Z3559⟩,⟨Z720,Z1510,(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨(R Z964 u87 87),Z1792,Z2898,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3996,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1012 82),(R u98 Z1838 98),(R Z2963 u125 125)⟩,⟨⟨Z388,Z4143,Z388,Z388⟩,(R Z1231 u87 87),(R u34 Z2122 34),Z3318⟩,⟨Z606,Z1407,Z2329,Z3620⟩,⟨Z789,Z1542,Z2691,Z3860⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,(R Z1072 u87 87),(R u34 Z1910 34),Z3003⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1287,Z2166,Z3420⟩,⟨Z650,Z1439,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3686⟩,⟨(R u18 (R u1 Z838 1) 18),(R u95 Z1634 95),Z2736,Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1114 82),Z1955,Z3111⟩,⟨Z486,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z700,Z1479,(R u98 (R u82 Z2583 82) 98),Z3762⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1739 98),Z2794,Z3921⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,(R u23 Z1190 23),(R (R Z2058 u103 103) u112 112),(R u61 Z3184 61)⟩,⟨Z542,(R u95 Z1378 95),Z2257,Z3574⟩,⟨(R u15 Z725 15),Z1515,(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨Z970,Z1799,(R (R Z2909 u119 119) u128 128),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),(R u34 Z1810 34),Z2922⟩,⟨⟨(R Z298 u66 66),Z4101,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1199,(R u109 Z2091 109),Z3220⟩,⟨Z558,Z1394,(R Z2270 u112 112),Z3582⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z1529,Z2664,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z1027 23),Z1852,Z2969⟩,⟨⟨Z401,Z4148,Z401,Z401⟩,Z1260,(R u34 Z2135 34),Z3328⟩,⟨Z614,Z1424,(R u48 Z2345 48),Z3639⟩,⟨(R u48 Z795 48),(R u127 (R u95 Z1583 95) 127),Z2696,Z3865⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,(R u18 Z1087 18),(R u34 Z1923 34),Z3013⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),(R (R Z2191 u47 47) u59 59),Z3460⟩,⟨(R u109 Z663 109),(R u61 Z1454 61),Z2488,Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),Z1644,(R Z2751 u125 125),Z3903⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4065,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1126,Z2011,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z510 u66 66),Z1341,(R u48 Z2230 48),Z3536⟩,⟨Z706,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨(R u23 Z934 23),(R u39 Z1752 39),Z2805,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u34 Z1814 34),Z2946⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,Z1224,(R u109 Z2097 109),(R (R Z3224 u125 125) u128 128)⟩,⟨Z588,Z1399,(R u109 Z2309 109),Z3613⟩,⟨(R u15 Z780 15),Z1534,Z2678,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,(R Z1877 u45 45),Z2990⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,Z1273,(R u98 Z2151 98),Z3339⟩,⟨Z618,Z1429,(R u109 Z2363 109),Z3651⟩,⟨Z815,Z1606,(R u61 Z2708 61),Z3870⟩⟩,⟨⟨⟨Z194,Z4049,Z194,Z194⟩,(R u18 Z1094 18),(R u98 Z1938 98),Z3071⟩,⟨(R u65 Z446 65),(R u18 Z1308 18),Z2198,Z3465⟩,⟨Z680,(R u61 Z1466 61),(R Z2538 u97 97),Z3724⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1668 1) 34),Z2781,Z3912⟩⟩,⟨⟨⟨Z247,Z4073,Z247,Z247⟩,(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),(R u48 (R u39 Z2019 39) 48),(R u63 (R u61 Z3128 61) 63)⟩,⟨Z522,(R (R Z1364 u31 31) u59 59),(R u48 Z2236 48),Z3542⟩,⟨Z717,Z1503,Z2623,Z3789⟩,⟨Z952,Z1780,(R (R Z2881 u55 55) u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨Z88,Z3987,Z88,Z88⟩,(R u82 Z1008 82),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z382,Z4123,Z382,Z382⟩,Z1228,(R u109 Z2109 109),(R Z3228 u125 125)⟩,⟨Z595,Z1403,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3617⟩,⟨(R u15 Z785 15),Z1539,Z2682,Z3849⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,Z1069,(R (R Z1901 u97 97) u103 103),Z2997⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,(R u98 Z2160 98),Z3397⟩,⟨(R u15 Z630 15),Z1436,Z2375,Z3680⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1630 u31 31) u64 64),(R Z2723 u55 55),Z3874⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4057,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1108 82),(R u98 Z1948 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨Z694,(R u95 Z1475 95),(R u34 (R u18 Z2560 18) 34),Z3758⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),Z2788,Z3916⟩⟩,⟨⟨⟨Z281,Z4077,Z281,Z281⟩,(R u23 Z1186 23),(R u48 Z2031 48),(R u61 (R Z3149 u45 45) 61)⟩,⟨(R u15 Z530 15),Z1370,Z2247,Z3560⟩,⟨Z721,Z1512,(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨(R Z965 u87 87),(R (R Z1794 u97 97) u103 103),Z2901,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z391,Z4144,Z391,Z391⟩,Z1235,(R u34 Z2128 34),Z3321⟩,⟨Z607,Z1412,(R u48 Z2341 48),Z3632⟩,⟨(R u48 Z790 48),Z1545,Z2692,Z3861⟩⟩,⟨⟨⟨Z174,Z4039,Z174,Z174⟩,Z1076,(R u34 Z1916 34),Z3004⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2170,Z3434⟩,⟨(R u109 Z651 109),Z1440,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3688⟩,⟨(R u18 (R u1 Z840 1) 18),(R u95 Z1635 95),Z2745,Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4061,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3112⟩,⟨Z489,(R u82 Z1331 82),Z2223,Z3498⟩,⟨Z702,Z1481,(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨Z917,(R u98 Z1742 98),Z2795,Z3923⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,(R u23 Z1191 23),(R (R Z2059 u103 103) u112 112),(R u61 Z3185 61)⟩,⟨Z546,(R u95 Z1379 95),Z2258,Z3575⟩,⟨(R (R u15 (R Z745 u7 7) 15) u31 31),Z1516,Z2647,Z3813⟩,⟨(R u18 Z971 18),(R u34 Z1800 34),(R (R Z2910 u119 119) u128 128),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3958,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z984 18),(R u34 Z1811 34),(R u61 Z2930 61)⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4116,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,Z1200,Z2093,Z3221⟩,⟨(R Z559 u79 79),Z1395,(R Z2271 u112 112),Z3591⟩,⟨Z777,Z1530,Z2670,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1037 23),(R u39 Z1855 39),Z2978⟩,⟨⟨Z402,Z4149,Z402,Z402⟩,Z1265,(R u34 Z2137 34),Z3333⟩,⟨Z615,Z1426,(R Z2354 u45 45),Z3641⟩,⟨(R u48 Z796 48),(R u127 (R u95 Z1586 95) 127),Z2697,Z3866⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,(R u18 Z1088 18),(R u98 Z1932 98),Z3015⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1302 18),(R (R Z2193 u47 47) u59 59),Z3462⟩,⟨(R u109 Z664 109),(R u61 Z1456 61),Z2513,Z3719⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1658 u128 128),(R (R Z2752 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4068,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u48 (R u39 Z2013 39) 48),(R Z3123 u128 128)⟩,⟨Z512,Z1344,Z2231,Z3538⟩,⟨Z711,Z1500,(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u23 Z935 23),(R u39 Z1763 39),Z2859,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R u98 Z1826 98),Z2947⟩,⟨⟨(R Z377 u7 7),Z4120,(R Z377 u7 7),(R Z377 u7 7)⟩,Z1225,(R u109 Z2102 109),(R (R Z3225 u125 125) u128 128)⟩,⟨Z590,Z1400,(R u109 Z2311 109),Z3614⟩,⟨(R u48 (R u15 Z781 15) 48),Z1535,Z2679,Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,(R u109 Z1886 109),Z2992⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,Z1274,(R u98 Z2152 98),Z3357⟩,⟨(R u15 Z619 15),Z1430,(R u109 Z2364 109),Z3661⟩,⟨Z817,Z1617,(R u61 Z2709 61),Z3871⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4050,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1100,(R u98 Z1942 98),Z3087⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),Z2211,Z3467⟩,⟨Z681,(R u61 Z1467 61),(R Z2539 u97 97),Z3729⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),Z2782,Z3913⟩⟩,⟨⟨⟨Z255,Z4074,Z255,Z255⟩,Z1182,(R u48 (R u39 Z2020 39) 48),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u15 Z524 15),(R (R Z1366 u31 31) u59 59),(R u48 Z2240 48),Z3543⟩,⟨Z718,Z1504,Z2624,Z3791⟩,⟨Z953,Z1781,(R (R Z2883 u55 55) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3988,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1009 82),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z383,Z4141,Z383,Z383⟩,(R Z1229 u87 87),(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨Z599,Z1404,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3618⟩,⟨(R u48 (R u15 Z786 15) 48),Z1540,Z2683,Z3854⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4034,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1070 u87 87),Z1905,Z2998⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,(R u98 Z2161 98),Z3399⟩,⟨(R u15 Z632 15),Z1437,(R Z2381 u112 112),Z3683⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1631 u31 31) u64 64),Z2732,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4058,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1109 82),(R u98 Z1949 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z455,(R u82 Z1325 82),(R Z2220 u123 123),Z3493⟩,⟨Z695,(R u95 Z1476 95),(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨(R u82 Z912 82),(R u98 Z1736 98),Z2789,Z3917⟩⟩,⟨⟨⟨Z282,Z4078,Z282,Z282⟩,(R u23 Z1187 23),Z2053,Z3177⟩,⟨(R u15 Z531 15),(R u95 Z1372 95),Z2252,Z3561⟩,⟨Z722,Z1513,(R Z2644 u123 123),Z3799⟩,⟨(R Z966 u87 87),(R (R Z1795 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4005,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u98 Z1840 98),Z2965⟩,⟨⟨Z396,Z4145,Z396,Z396⟩,Z1236,(R u34 Z2131 34),Z3324⟩,⟨Z611,Z1413,(R u48 Z2342 48),Z3633⟩,⟨Z791,Z1546,Z2693,Z3862⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R u18 Z1077 18),(R u34 Z1917 34),Z3007⟩,⟨⟨(R u1 Z426 1),Z4161,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2174,Z3439⟩,⟨Z652,Z1441,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R u95 Z1637 95),(R (R Z2747 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1119 82),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨Z497,(R u82 Z1332 82),(R u48 Z2224 48),Z3517⟩,⟨Z703,(R u95 Z1484 95),(R u98 (R u82 Z2587 82) 98),Z3764⟩,⟨(R u23 Z922 23),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,Z3924⟩⟩,⟨⟨⟨Z289,Z4095,Z289,Z289⟩,(R u23 Z1192 23),Z2064,(R u61 Z3186 61)⟩,⟨Z547,Z1381,Z2259,Z3577⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1525,Z2652,Z3816⟩,⟨(R u18 Z972 18),(R u34 Z1801 34),(R Z2911 u128 128),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
