import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 13557612686) (lf 3277077)) (node (lf 9731956875) (lf 26941189349415) (lf 121510733439179) (lf 3342675)) (node (lf 118207768879239) (lf 12685090997) (lf 136904835915945) (lf 86871082516496)) (node (lf 103914386186381) (lf 68723570860085) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 4764917767) (lf 16912449637) (lf 4764917767) (lf 4764917767)) (lf 3825541129) (lf 120410953375891) (lf 3260709)) (node (lf 10805715087) (lf 3288719401) (lf 6241755165) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 101717107957911) (lf 129758144512202) (lf 10200834072)) (node (lf 10671546511) (lf 1135011022027194524) (lf 1135043461982863540) (lf 16644333688))) (node (node (lf 1006739467) (lf 58827831861259) (lf 48934106587159) (lf 3309875)) (node (lf 14161207443) (lf 1080961228892078224) (lf 133056343859362) (lf 3162479)) (node (lf 32437673615379) (lf 8120639541) (lf 138554573168812) (lf 10940022812)) (node (lf 270361) (lf 680003) (lf 1711436585663037532) (lf 12214362166))) (node (node (lf 11476885643) (lf 4094042157) (lf 8120901719) (lf 3506497)) (node (lf 47830836387863) (lf 6863008549520194945170) (lf 128108608643239) (lf 3424633)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 132506990739632) (lf 100066161770526)) (node (lf 368681) (lf 1663051) (lf 3195139) (lf 131953878499386)))) (node (node (node (node (lf 1335431) (lf 14630559834) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 63228026216531) (lf 3244315)) (node (lf 11745239183) (lf 3154468903) (lf 120960977617098) (lf 3490135)) (node (lf 118208171532423) (lf 16443220149) (lf 136355549880488) (lf 102264245534736)) (node (lf 8117414157133615939732) (lf 8389107757) (lf 13724936101522781798452) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 1777875) (lf 3211559)) (node (lf 6493974569610265067656) (lf 7583703085) (lf 139103053766813) (lf 3195235)) (node (lf 101715094462601) (lf 12282388631) (lf 129207784521898) (lf 102264782405656)) (node (lf 2214846493) (lf 1499311) (lf 1693419988130136120) (lf 102266258800686))) (node (node (lf 2885804043) (lf 129205167038635) (lf 1540279456911474710) (lf 3506487)) (node (lf 7748434236364146507923) (lf 32439284424723) (lf 893029) (lf 3457393)) (node (lf 50031738740763) (lf 136901614297269) (lf 876647) (lf 10469531676)) (node (lf 88521357598865) (lf 1630279) (lf 139104664527069) (lf 126456051843126))) (node (node (lf 42333143965709) (lf 11879686315) (lf 8120901657) (lf 3260741)) (node (lf 47832446984211) (lf 8929061901273685835922) (lf 127558852821158) (lf 3187075)) (node (lf 120409073901723) (lf 12685107371) (lf 1666395641519816754) (lf 119857371365406)) (node (lf 1482915) (lf 15772377291) (lf 3293443) (lf 14362001475)))) (node (node (node (node (lf 89070240874630) (lf 133055537627226) (lf 89070240874630) (lf 89070240874630)) (lf 8486322024707295297670) (lf 12470512453668770955282) (lf 3408159)) (node (lf 11745222791) (lf 97318524510375) (lf 990912328639266970) (lf 3440987)) (node (lf 7895918115861830975622) (lf 31339772796951) (lf 7315742763) (lf 126453501706256)) (node (lf 1302559) (lf 139100906021045) (lf 136905641320629) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 1810649) (lf 3309867)) (node (lf 1812127763) (lf 91882494582086001678942224) (lf 193520221224992) (lf 3178857)) (node (lf 7969822190145161576596) (lf 3825655861) (lf 68726792233005) (lf 10201374744)) (node (lf 2214846481) (lf 4094107697) (lf 136905574121688) (lf 11677769774))) (node (node (lf 5033517067) (lf 6862972516324592599178) (lf 118211661586583) (lf 3440955)) (node (lf 10537312403) (lf 92487031319405306755432466) (lf 57731273482279) (lf 3424627)) (node (lf 87421711769747) (lf 136901614280857) (lf 1974385) (lf 128653330300956)) (node (lf 319523) (lf 15503777927) (lf 139104597410012) (lf 136351656640566))) (node (node (lf 1171471) (lf 12685025453) (lf 16711884953) (lf 3211591)) (node (lf 47832446984199) (lf 7852171315) (lf 1908841) (lf 3416479)) (node (lf 8043618172539877081226) (lf 12550824091) (lf 134706483716275) (lf 131951999451166)) (node (lf 98967590600866) (lf 128657491845258) (lf 3482023) (lf 16107044931)))) (node (node (node (node (lf 2617319431) (lf 15704342629) (lf 2617319431) (lf 2617319431)) (lf 7046766631) (lf 16309248211) (lf 3522847)) (node (lf 10035244966473436872716) (lf 11745452175) (lf 8389369947) (lf 3318163)) (node (lf 7896026205551422750854) (lf 1396146674501828630) (lf 130307900334283) (lf 136349106503696)) (node (lf 1288046537603203086) (lf 139100905971869) (lf 16980582645) (lf 16107462768))) (node (node (node (lf 92919001325703) (lf 138554572243056) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 1810581) (lf 3211569)) (node (lf 12013707411) (lf 132503030849705) (lf 1859683) (lf 3178861)) (node (lf 1269787) (lf 8120639543) (lf 139104127639725) (lf 133051108442136)) (node (lf 2214830097) (lf 175925887369248) (lf 1121530463204868280) (lf 133052584837166))) (node (node (lf 13624254603) (lf 3288703019) (lf 118761685827734) (lf 3375425)) (node (lf 1237015) (lf 133602810945683) (lf 6913024071) (lf 3342709)) (node (lf 120407060603027) (lf 1531963) (lf 1657386792527921200) (lf 138548935098396)) (node (lf 1368227) (lf 4899528713) (lf 1139544861982818492) (lf 119859250413626))) (node (node (lf 25840603750411) (lf 15906349229) (lf 1558296054712647754) (lf 3342667)) (node (lf 87421443301511) (lf 12416622771) (lf 66527500509225) (lf 3539325)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 134156727894194) (lf 11677319203)) (node (lf 56628540203047) (lf 1663175) (lf 3244303) (lf 119861129461846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 1974417) (lf 3424537)) (node (lf 87420906365063) (lf 3288719403) (lf 121510733439131) (lf 3359063)) (node (lf 118209782161559) (lf 12416622741) (lf 136905372803241) (lf 10939924496)) (node (lf 121506572230797) (lf 68723570860077) (lf 66528306159669) (lf 12483584058))) (node (node (node (lf 9597689991) (lf 128658296356966) (lf 9597689991) (lf 9597689991)) (lf 7046897705) (lf 133605092909203) (lf 3309861)) (node (lf 97317584773261) (lf 3288719377) (lf 8389369885) (lf 3514795)) (node (lf 84122774184073) (lf 12416639143) (lf 129758144512170) (lf 10939990040)) (node (lf 720663361889681550) (lf 1532087) (lf 2039929) (lf 16912449571))) (node (node (lf 1812045835) (lf 90068884478223274941366282) (lf 47834326425623) (lf 3359031)) (node (lf 12013756563) (lf 1466419) (lf 133056612294818) (lf 3211631)) (node (lf 50029859659795) (lf 8120639529) (lf 925803) (lf 95667980976156)) (node (lf 270353) (lf 811075) (lf 1711436585663037500) (lf 117659958689846))) (node (node (lf 13624369291) (lf 3288702989) (lf 5973401625) (lf 3522881)) (node (lf 47832447000599) (lf 8929061901273753084066) (lf 128108608413863) (lf 3449251)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 1990771) (lf 102265185058846)) (node (lf 10773348927599370633250) (lf 50032947060747) (lf 3227907) (lf 133053390143546)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 63227757748243) (lf 3391773)) (node (lf 10671480971) (lf 3154468879) (lf 990912328639266970) (lf 3539287)) (node (lf 118209782210711) (lf 9002857885867424759956) (lf 1925227) (lf 9664225296)) (node (lf 8117414157133615939724) (lf 8389107741) (lf 13724936103172250566708) (lf 14630469667))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 1810643) (lf 3309863)) (node (lf 1204243) (lf 3288670225) (lf 16980353181) (lf 3228003)) (node (lf 119307280507017) (lf 100617327796375) (lf 1941613) (lf 10201096216)) (node (lf 2214846493) (lf 1499295) (lf 1693419987324829752) (lf 11677491246))) (node (node (lf 5033287691) (lf 129204227498123) (lf 1540279456911376406) (lf 3522871)) (node (lf 1243022086067363858) (lf 63225878470707) (lf 958565) (lf 3482023)) (node (lf 50031738707987) (lf 101717107875993) (lf 876591) (lf 117658213859356)) (node (lf 88521223381137) (lf 12027736542807803314182) (lf 139104664527037) (lf 128655075131446))) (node (node (lf 86321394720907) (lf 12684992683) (lf 16711885015) (lf 3293509)) (node (lf 30238650327047) (lf 1482805) (lf 1044962122311188646) (lf 3219847)) (node (lf 120409073868947) (lf 12685107355) (lf 1666395641519685682) (lf 10604027934)) (node (lf 1417385) (lf 14698504331) (lf 3326211) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 14698602707) (lf 3440927)) (node (lf 11745353871) (lf 11879702699) (lf 120410617757850) (lf 3473755)) (node (lf 7896026205551489900690) (lf 31339772698647) (lf 7181459531) (lf 128652524994576)) (node (lf 1288047087694594070) (lf 103916399599773) (lf 16980549875) (lf 15704342563))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 2007257) (lf 3326251)) (node (lf 5570224147) (lf 97318524526737) (lf 23623073824) (lf 3211625)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 2214846481) (lf 4094042145) (lf 136905574121656) (lf 126455514972206))) (node (node (lf 9597722763) (lf 8633913991695816810658) (lf 118761685926086) (lf 3506491)) (node (lf 99516339658901) (lf 133602945179827) (lf 7047274567) (lf 3506547)) (node (lf 87421711769739) (lf 136901614182553) (lf 7584194665) (lf 131951865233436)) (node (lf 352291) (lf 127008023044231) (lf 139104597409980) (lf 138550679928886))) (node (node (lf 17043571204107) (lf 11879686285) (lf 136354006220952) (lf 3342663)) (node (lf 87421443301523) (lf 4094107701) (lf 66527500755017) (lf 3441021)) (node (lf 1286173) (lf 12550758555) (lf 134706483585203) (lf 133051511095326)) (node (lf 1368103) (lf 6241755211) (lf 3514795) (lf 16241279043)))) (node (node (node (node (lf 1543626759) (lf 16107044965) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 14698569875) (lf 3178789)) (node (lf 10035244966473436872712) (lf 792729753094504590) (lf 6241869853) (lf 3375457)) (node (lf 1253401) (lf 1396146674501730326) (lf 130307900334251) (lf 138548129792016)) (node (lf 10805829783) (lf 139100905906333) (lf 139104933028021) (lf 16241279011))) (node (node (node (lf 92919001391241) (lf 136355683172466) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 2007189) (lf 3244337)) (node (lf 14161191059) (lf 132503030833297) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 32437673631771) (lf 66524279136297) (lf 139104396091565) (lf 136349643374616)) (node (lf 2214830097) (lf 175925618933792) (lf 2072701) (lf 136351119769646))) (node (node (lf 10403045515) (lf 4094009387) (lf 118211594469526) (lf 3408193)) (node (lf 17044108140563) (lf 133603213631667) (lf 6913024039) (lf 3252619)) (node (lf 102814874558603) (lf 33539064487979) (lf 16175177961) (lf 10603487262)) (node (lf 1400995) (lf 7047159881) (lf 1139544861982818492) (lf 12483076154))) (node (node (lf 25840603750407) (lf 15906218125) (lf 1558296054712647706) (lf 3162451)) (node (lf 100615985504407) (lf 12685058227) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 4094124077) (lf 134156727763122) (lf 11678277678)) (node (lf 56628540137479) (lf 1663119) (lf 3457297) (lf 14362124374))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 1966224) (lf 3490073)) (node (lf 9731956871) (lf 3288719399) (lf 121510733373595) (lf 3408215)) (node (lf 118208171532435) (lf 16443187381) (lf 131957033582760) (lf 95667175669776)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 68727329415221) (lf 1335363))) (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 89464347826477860678582280) (lf 133605361344659) (lf 3326245)) (node (lf 11879456909) (lf 7583703087) (lf 16980353243) (lf 3539297)) (node (lf 101715094462613) (lf 101717107859607) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 1318945) (lf 1532079) (lf 1693419988130267224) (lf 16912769148))) (node (node (lf 2885787659) (lf 90068884532266470469812234) (lf 1540279456911474758) (lf 3408183)) (node (lf 14161240211) (lf 32439284441139) (lf 827491) (lf 3244399)) (node (lf 32437673615371) (lf 8120639513) (lf 925799) (lf 100066027552796)) (node (lf 88521357631641) (lf 630857) (lf 1711436585662906428) (lf 119858981978166))) (node (node (lf 13624500363) (lf 7315267629) (lf 66526426882073) (lf 3547567)) (node (lf 30238650327059) (lf 8929043885775664726162) (lf 127008828350631) (lf 3506553)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 64329148424243) (lf 10603749406)) (node (lf 1384611) (lf 58829979607051) (lf 3260675) (lf 136351925076026)))) (node (node (node (node (lf 1335435) (lf 128657491050586) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 12470404365078690807826) (lf 3490077)) (node (lf 11745222795) (lf 3154436111) (lf 120960977617050) (lf 3359067)) (node (lf 118209782145159) (lf 1499191) (lf 7315742819) (lf 117657408552976)) (node (lf 8117414155484147122316) (lf 68723570745373) (lf 139104933028083) (lf 14631067738))) (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 2007251) (lf 3408169)) (node (lf 1812111379) (lf 7583703081) (lf 6241853473) (lf 3309923)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 68727060930667) (lf 117657945423896)) (node (lf 2214846489) (lf 1433759) (lf 136905641238745) (lf 117659421818926))) (node (node (lf 2885902347) (lf 129204361715851) (lf 1540278906820018198) (lf 3359035)) (node (lf 1243022086335799314) (lf 92484965266054652776169490) (lf 1892455) (lf 3359091)) (node (lf 50031738707979) (lf 136901614297257) (lf 843823) (lf 119857237147676)) (node (lf 88521290514576) (lf 15503909063) (lf 139104664395965) (lf 131953610063926))) (node (node (lf 95118293082253) (lf 11611234445) (lf 14564384921) (lf 3342661)) (node (lf 47830836371463) (lf 3825639475) (lf 127558852591782) (lf 3375485)) (node (lf 120409073868939) (lf 103916399648939) (lf 1666395090623021106) (lf 126454441230366)) (node (lf 1482921) (lf 15772246155) (lf 3350935) (lf 15435874371)))) (node (node (node (node (lf 1006706695) (lf 138553095848026) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 16309215443) (lf 3473695)) (node (lf 6420178585566483398790) (lf 11879702695) (lf 1810525) (lf 3490139)) (node (lf 7896026202252887867526) (lf 30239992635415) (lf 7181459499) (lf 131951059927056)) (node (lf 1288047087694594062) (lf 139100906021037) (lf 139104664576181) (lf 15704809578))) (node (node (node (lf 40134926016521) (lf 133057014022256) (lf 40134926016521) (lf 40134926016521)) (lf 15637881001) (lf 1777813) (lf 3359023)) (node (lf 3422773267) (lf 132503030849709) (lf 23623041056) (lf 3309929)) (node (lf 7969822190145161576584) (lf 3825655849) (lf 139104396091627) (lf 128653061865496)) (node (lf 270367) (lf 175925887434800) (lf 136905573990584) (lf 128654538260526))) (node (node (lf 10403029131) (lf 8633913990596238000266) (lf 118761685926038) (lf 3522875)) (node (lf 10537345173) (lf 102816485367955) (lf 7047274535) (lf 3539315)) (node (lf 120407194837147) (lf 833265998702641304) (lf 7584194609) (lf 133051376877596)) (node (lf 417827) (lf 126458200121478) (lf 139104597278908) (lf 12482797626))) (node (node (lf 17043571204103) (lf 15906250925) (lf 1794139) (lf 3424585)) (node (lf 100615582834835) (lf 7852204085) (lf 66527500754985) (lf 3473789)) (node (lf 33537319477275) (lf 846779546229620890) (lf 133605898215603) (lf 136350046027806)) (node (lf 56628540153895) (lf 7315497035) (lf 3547567) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 16241279077) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 16309182611) (lf 3195173)) (node (lf 9731956877) (lf 1450033) (lf 68725718605853) (lf 3408225)) (node (lf 31338296188951) (lf 1396146124410372118) (lf 130307900137643) (lf 85772107743256)) (node (lf 87421577519247) (lf 851282596235411612) (lf 16712114357) (lf 16241680498))) (node (node (node (lf 92368641532038) (lf 138554706460786) (lf 92368641532038) (lf 92368641532038)) (lf 58827831877675) (lf 1098999269854691476) (lf 3162419)) (node (lf 10403111059) (lf 132503030800529) (lf 133606435250403) (lf 3309933)) (node (lf 50029859676187) (lf 66524279136281) (lf 131957302050988) (lf 138548666662936)) (node (lf 270365) (lf 581699) (lf 68727329366109) (lf 138550143057966))) (node (node (lf 11476787339) (lf 3020251149) (lf 1777753) (lf 3440961)) (node (lf 17044108140551) (lf 133602945163411) (lf 6912794663) (lf 3375481)) (node (lf 120407060603019) (lf 33539064487963) (lf 16175177905) (lf 10940039198)) (node (lf 1466531) (lf 7047028745) (lf 3162371) (lf 126456320278586))) (node (node (lf 9961448974183116652550) (lf 8707709976289488486540) (lf 1558296054712582170) (lf 3277139)) (node (lf 118208171548823) (lf 12148170901) (lf 136905372803303) (lf 83572547584016)) (node (lf 86322065875085) (lf 4094124061) (lf 133605831098546) (lf 12214255651)) (node (lf 88859811084653856798556166) (lf 1630351) (lf 3522833) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 1728595) (lf 3522841)) (node (lf 10671497359) (lf 3288719375) (lf 120410684874907) (lf 3424599)) (node (lf 118209782145171) (lf 12685058197) (lf 136355080093864) (lf 100065222246416)) (node (lf 8117288054694580748428) (lf 8389107765) (lf 68727597867061) (lf 14362001443))) (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 1089990970954113170) (lf 3162407)) (node (lf 11879587985) (lf 3288702993) (lf 14832853149) (lf 3162467)) (node (lf 101715631349911) (lf 12282388647) (lf 129758144315562) (lf 100065759117336)) (node (lf 18144022470681) (lf 1532063) (lf 1693419988130267192) (lf 100067235512366))) (node (node (lf 1812062219) (lf 129204361732267) (lf 12617969311018801217558) (lf 3424567)) (node (lf 14161436819) (lf 63225610018867) (lf 860261) (lf 3285391)) (node (lf 50029859659787) (lf 101717107974297) (lf 925743) (lf 102265050841116)) (node (lf 88521357631633) (lf 1459221259950293058) (lf 1711436585126035516) (lf 12214640694))) (node (node (lf 7453250302387237781643) (lf 7315365933) (lf 8120901705) (lf 3178821)) (node (lf 47830836371475) (lf 8929061900174174208146) (lf 127558852821190) (lf 3539321)) (node (lf 120407194820747) (lf 12685107379) (lf 1666395641519816786) (lf 117658348077086)) (node (lf 1417379) (lf 12175328511995280900106) (lf 3285391) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 131956025983066) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 12470512451469747699730) (lf 3359007)) (node (lf 10671480967) (lf 11142049619144025096206) (lf 120960977551514) (lf 3391835)) (node (lf 6715326495144419672198) (lf 31339772796967) (lf 7315742795) (lf 119856431841296)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 16712114419) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 1728661) (lf 3244331)) (node (lf 3422724115) (lf 7583703057) (lf 23623073880) (lf 3342691)) (node (lf 7969714099905612644488) (lf 1515577) (lf 68727060930637) (lf 119856968712216)) (node (lf 2214846489) (lf 102266796621982) (lf 136905641107641) (lf 119858445107246))) (node (node (lf 5033385995) (lf 129205167022219) (lf 119311441748119) (lf 3391803)) (node (lf 86321931657363) (lf 92487031301390908245950482) (lf 7047274595) (lf 3391859)) (node (lf 85232590957988797898440714) (lf 136901614297241) (lf 1648379043383132206) (lf 126454307012636)) (node (lf 88521290481808) (lf 14430036103) (lf 139104127525053) (lf 133053121708086))) (node (node (lf 94567664820362) (lf 15906218155) (lf 136903762043033) (lf 3162439)) (node (lf 47832447049751) (lf 4094074931) (lf 127008761233574) (lf 3391869)) (node (lf 6862900449933387776138) (lf 12550824107) (lf 134706483716307) (lf 128653464518686)) (node (lf 1482925) (lf 129207314768011) (lf 3449251) (lf 15704342595)))) (node (node (node (node (lf 1543577607) (lf 15435874405) (lf 1543577607) (lf 1543577607)) (lf 3825541159) (lf 14430134419) (lf 3490079)) (node (lf 1187857) (lf 11745452199) (lf 6241869901) (lf 3539291)) (node (lf 7896026205551489900678) (lf 1396146674501828646) (lf 7181262891) (lf 133050571571216)) (node (lf 1288047087694561294) (lf 139100906021021) (lf 16443662517) (lf 16107044899))) (node (node (node (lf 84122371432583) (lf 136355548954736) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 2007261) (lf 3457327)) (node (lf 5570453523) (lf 97318524493969) (lf 193520221224992) (lf 3342697)) (node (lf 7969822190145161560200) (lf 3825655833) (lf 132507057873069) (lf 131951596797976)) (node (lf 2214830105) (lf 175925887434784) (lf 136904768684216) (lf 131953073193006))) (node (node (lf 11476770955) (lf 1417261) (lf 972895731106496662) (lf 3350935)) (node (lf 12147990677) (lf 133603213615283) (lf 57731273252903) (lf 3277173)) (node (lf 102814874558611) (lf 1116994424628740264) (lf 7584161841) (lf 136349911810076)) (node (lf 811043) (lf 7047028807) (lf 139104060407996) (lf 117660227125306))) (node (node (lf 25840603766799) (lf 12684992653) (lf 51133398278171) (lf 3162443)) (node (lf 118207768879251) (lf 4094074901) (lf 66528037642313) (lf 3506557)) (node (lf 51131384569877) (lf 1548349) (lf 134156727894226) (lf 138549069316126)) (node (lf 30239724199943) (lf 7315628109) (lf 3383707) (lf 16912449603)))) (node (node (node (node (lf 2617434119) (lf 16643981413) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 133605361377491) (lf 3227941)) (node (lf 9731956873) (lf 3288719405) (lf 8389369933) (lf 3440993)) (node (lf 84628054252200188107210772) (lf 12416639155) (lf 129207851638955) (lf 86871619387416)) (node (lf 10671579287) (lf 1135011022429913260) (lf 16980549813) (lf 16643981347))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 1761367) (lf 3277107)) (node (lf 12013723795) (lf 797232803100295312) (lf 128658297348258) (lf 3342701)) (node (lf 50031738724379) (lf 3825639449) (lf 138554371817644) (lf 86871887822876)) (node (lf 2214797329) (lf 614467) (lf 68727329235005) (lf 102266795671606))) (node (node (lf 13624270987) (lf 7315234859) (lf 5973401673) (lf 3473729)) (node (lf 30238650343447) (lf 133603213598867) (lf 128108608643271) (lf 3408249)) (node (lf 120409073885339) (lf 1414163272303001642) (lf 16175145137) (lf 95668115193886)) (node (lf 1859747) (lf 12101532535098123534344) (lf 3187075) (lf 128655343566906))) (node (node (lf 87420906365067) (lf 1433647) (lf 1558295504352788506) (lf 3293523)) (node (lf 100615582834823) (lf 16443154611) (lf 132506789404841) (lf 85771570872336)) (node (lf 121506572230805) (lf 8389107771) (lf 2007157) (lf 12215148598)) (node (lf 100617059377319) (lf 13624729743) (lf 3178773) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210615782a50e09 0x210e41285470f65 0x210c2a2854d0f6d 0x211637d860e9087) (w 0x21260c988478cb2 0x1962425c4690e65 0x211c1dc484d8df6 0x20dc2348736909f)) (q (w 0x214e0a4819290a3 0x1dd43f28855836a 0x17404a48579026 0x198e2fa866290b3) (w 0x212c414485b8776 0xeec2f986609097 0x1b8c370485d8c2e 0x169c430c65d10bf))) (q (q (w 0x219625e84e690c7 0x1a7a31ac6fb0c69 0x21a637088678dc6 0x21b62d4886b896a) (w 0x1db2437c1b50969 0x5243ee48718a8a 0x211434d48739016 0x1b7243bc19710eb)) (q (w 0x1bec34d48798df6 0x21f637d864c90f7 0x22061b1887f8d36 0x78c33586990c45) (w 0x70c25a4883878e 0x221e16e8010910b 0x190a444c5470f59 0xfa4244487990f2)))) (q (q (q (w 0x223611585089117 0x20dc447c5451051 0x224e2fa86189123 0x1d4a44ac149032a) (w 0x185244bc80f0936 0x100244cc6370d96 0x3bc429489b8792 0x1d4a44fc1b5113b)) (q (w 0x15143f048a186fa 0x40422c48a38fba 0x150c2a48824914b 0x22a60a48194914f) (w 0x150c3f048ab836a 0x1c341e68710915b 0x77416f8010915f 0x18f6374863c85bf))) (q (q (w 0x22c60f182cf0c36 0xed2459c339062d 0xe042e148b586fe 0x37c0cb43818b0e) (w 0xbe417048b7835e 0x9ac13785d29173 0x22f643e86589177 0xdfc1db88bf86be)) (q (w 0x11bc2db48c1836a 0x23162c6857a9187 0x65a463c5350a41 0x1a72464c3b9108e) (w 0x42465c6ef0de2 0x17dc37648cd8f12 0xd2e1a5812c919f 0x1984468c6a30d41))))) (q (q (q (q (w 0x191a46ac4b311a7 0x191e18d85ef8bde 0x196a46bc8750965 0xee446cc6ef0de2) (w 0x5640ae801091b7 0x237e37d868c91bb 0x17cc32948e18d36 0x193e378864e91c7)) (q (w 0x238c34a48e58c22 0x1e0c46e87d891c7 0x1e363c6801091cf 0x239c0af815702b6) (w 0x23a646f86ec91cf 0x42475c8d50771 0x1e0c00847a58f4a 0x23b646983b88f07))) (q (q (w 0x190a31bc5f10c6d 0x21e418d48ef8df6 0x23ce43085a891e3 0x196247ac6630771) (w 0x23e618d88f791de 0x192247dc2c306c1 0x185c18d88fd8be6 0x2406371868691ff)) (q (w 0x241622589038c26 0x1b74483c6fb0d05 0x242e2f786129213 0x42486c0bd0231) (w 0xce4402477f8efe 0x11843e8490f8f86 0x241c34d49118f86 0x245637886ee9227)))) (q (q (q (w 0x16d230bc5f30c2d 0x2134341491788de 0x17cc35084b2909b 0xb442f3863e8be7) (w 0x1e240f845e78c42 0x246633383c68f13 0x17b60f185ed0c49 0x1232312c6830895)) (q (w 0x16342da491b8182 0x247e2108454923b 0x1912490c0c30021 0x16342bc49238c9e) (w 0x249e25e8522924b 0x1a3a494c1630021 0x24b6342892b8de2 0x102423d492f88f6))) (q (q (w 0x24ce2c685b09263 0x24d640084fd0ff9 0x80449bc4ff09d9 0x24ee1f584889273) (w 0x1dc449ec5430edd 0x2506204880a927f 0x250e1bf837d0eb1 0x25163ee837d0e9d)) (q (w 0x251e3aa837d0fc5 0x25263a1838b0f79 0x424a5c85d032d 0x105c22a494d8ef6) (w 0x141c2b0494f88da 0x15242a2882c8a0f 0x1db409d874e92a3 0x17c436449538fba)))))) (q (q (q (q (q (w 0x20b42a587b68be3 0x151c2a187b48d93 0x149c26146c98d92 0x11843dd495580c6) (w 0x9e429349578f5a 0xa8c1dd495984d6 0x1b4637186d092b7 0x1bec366495d8ca2)) (q (w 0x15824b0c65912bf 0x7bc1ab49638a56 0x8b415f496583d6 0x25a646c83b692cf) (w 0x1bc4322496b8b8a 0x1b324b7c6cf12db 0xf3c20048cf919e 0x12de43484b692e3))) (q (q (w 0x21a608481050021 0x17724b9c8bd06c1 0x78c001861b0dd2 0x25de27885a692eb) (w 0x1dd24bcc4690b51 0x1bc4367497b8b02 0x17dc36685688d9f 0x25fe19c883092fb)) (q (w 0xa4bdc97b0eed 0xc622efc5df0bba 0x15aa4c0c5f70c86 0x21e42d549838b02) (w 0xf5420049858636 0x26261bb83b6930f 0x262e19b83390e75 0x1eea4c6c8bd06c5)))) (q (q (q (w 0x1e9a4c7c7e5047e 0x17d432a49918672 0x19562c085c48beb 0x12dc4bcc33d12f1) (w 0x77c260499388d2 0x265643e86ec8983 0x265e03080630a51 0x14a24ccc3e90801)) (q (w 0xeea02ec05d00be 0x14d4291499b8672 0x267e2bf8568933b 0x17524d0c57f0ba1) (w 0x17424d1c57f06ee 0xb2c2b649a58a6a 0x26a62528488934f 0xedc4d5c8f70631))) (q (q (w 0x12542bf85d4935b 0x248e491835e935f 0x26c62eb83090ba1 0x14f24d9c2cb06c1) (w 0x10dc2eb49b58aba 0x19ee374867a936f 0x15fc2d449b98cce 0x19de37486769377)) (q (w 0x2532494c9291025 0x124a4dec08f0126 0x13c427549bf87d2 0x270e2cc85d49383) (w 0x27163db82a30e29 0x27124e3c27f054a 0x7cc18d48419082 0x272620f8492938b))))) (q (q (q (q (w 0x169a4e5c3cd0801 0xc422d48f191e2 0x10c422a49cd805a 0xb060f782c0939f) (w 0x116a4e8c42908b1 0x25b434749d3879e 0x17dc366856692db 0x275604784008d9b)) (q (w 0x16a24ebc6f10d09 0x8d428249d988ca 0x169a282c5b10b6a 0x24c20049db8afe) (w 0x1c8e391801093bb 0x17de2fb86ed0b8d 0x277e16282c912e9 0x175a0f2c1e50021))) (q (q (w 0x10cc2e849e186ee 0x1fe409f874a93c7 0x1e9c19b872493cb 0x23b647684b093cf) (w 0x68c4f4c0630801 0x107c22a49eb8116 0x27be23688a493db 0x12344f8c4370aed)) (q (w 0x8d42da49f38832 0x1dc38349f58b62 0x17543de49f78f4e 0x179e2f381e293f3) (w 0x11221b4c3690ba5 0x21d425849fb9206 0x12544ffc19313fb 0x107c4e484890272)))) (q (q (q (w 0x280e07081929403 0x1842502c4e50981 0x23940ca4a078de2 0x28261bf81b106c2) (w 0xd8a505c4bd0aed 0x9e42e84a0d91ca 0xc644858196941f 0xc0413c81f09423)) (q (w 0x284e2da89f50ba2 0xeda50ac38b076d 0x17dc34648f391e6 0x15fc2d245f788f2) (w 0x285e273857709e2 0x12d250cc4090f85 0x28762258a1b9226 0x214c347ca070d1d))) (q (q (w 0x12d2503c14908fa 0x28860ca8a1f90ea 0x2412511c13b0325 0x289650180e108c6) (w 0x11f2513c3cd08b5 0x23842584a298932 0x1b4a516c47b1457 0x28be34a85670d46)) (q (w 0x19e2119c2330079 0xc1f385eb0cae 0x12cc1d985c69463 0x7c429b85088767) (w 0x15ea519c5970b1e 0x23f43444a358586 0x28de0e1870491fb 0xc6251cc57f1469))))))) (q (q (q (q (q (q (w 0x242c18c4a3b8586 0x1ef251fc193147b 0x14dc0f84a418a6a 0x1a1c43384b09487) (w 0x192426e831c8d0f 0x219e07786a10d46 0x29162248903032d 0x64a50fca1f0325)) (q (w 0x6f43a14905920a 0x292627f84e8948f 0x90c1b24a4b8406 0xe042e382cf0706) (w 0x1a8435186530dee 0x14d43de84990962 0x1a6431886411086 0x3b407380030bd2))) (q (q (w 0x14ac28587790f56 0x38450f43818292 0x29360d787248707 0x12741bb818d0e85) (w 0x210a527c5c10b86 0x294624c8a419482 0x183c37d869b0962 0x183e3af87a910a6)) (q (w 0x1ef4529c3970e85 0x189252ac4990936 0x189634d88670df6 0x125424c8a5513f1) (w 0x3bc31284b090cf 0x27e60da875e8c4b 0x1c92336c66d078d 0xcbc08e81a50262)))) (q (q (q (w 0x1a142d484b10896 0x1bbc37886df0d3a 0x10ec3de84990b82 0x4762bf84330b26) (w 0x36437789d70895 0x1ef424c811d0b82 0x29224ebc57f0b26 0x29260f88541040a)) (q (w 0x28cc273803109d1 0x165c2c98a4903d6 0x115252bc4bd0aee 0x11ac2bd8a598652) (w 0x6bc3074a5b8b1e 0x11a41d18a5d8ebe 0x364081810b0e4a 0x297e3dd843308aa))) (q (q (w 0x28b2530c5351085 0x195c340840f14a2 0x37406d80030bd6 0x11b43928a5d035e) (w 0x10fc3bc87ab08aa 0x3763d4875f0292 0x3640818a5d0e49 0x37601f83ab01ba)) (q (w 0x11a422a81030e49 0xb6c00880dd08ba 0x1eec52f857b05ba 0x3762b1877b14b6) (w 0x290e4fa8a430a09 0x290a528c8b90b69 0x115405f8a5105ae 0x290e2c7846b0af6))))) (q (q (q (q (w 0x26442d384d50635 0x1bbc37886df0c8a 0x1e9c29584990b82 0x1ef406c857f0f66) (w 0x296e21984550b26 0xc64258887b0c85 0x297e06f81af10f7 0xedc531c8d90b8d)) (q (w 0x1ea4532c37f0382 0x297c3af8a67874e 0x210c29a87bd0932 0x297e19e82c30a56) (w 0x1c92534c08b0801 0x1e9c22e846d14be 0x21ea52fca5b0af6 0x21ee3d38991036a))) (q (q (w 0x210c29a87bd0932 0x299a535c2c30ebe 0x210c29a87bd0932 0x29ac07e8725067a) (w 0x115406c87a70a56 0x29ae34d84b294cf 0x6d418c86430df6 0x1ef424c87a71322)) (q (w 0x3f43af88430a6a 0x36453384690e4a 0x15ec1618a5f08aa 0x1dec52187bb14b6) (w 0x189206ec7af01ba 0x1d7c52e81af10ce 0x2992321c0e30f66 0x1ef42d98499065e)))) (q (q (q (w 0x1ea420285350ab6 0x1c9432183a7010e 0x163c295845d08e2 0x156c2d846438586) (w 0x190c52dc8431487 0x190e3d3858f0f5a 0x10142ad831f0b65 0x190c16e80110102)) (q (w 0x10043bd858f0af6 0x232c2e0464387aa 0x164c3de8499095e 0x6cc3124a5d8afe) (w 0x29961bf87a894bf 0x297c533c75f074e 0x1a8435186f70b8e 0x1ef43828499095e))) (q (q (w 0x14ac42185350806 0x1eb43d382c30f66 0xe043074a6d92ae 0x2043af87050366) (w 0x443d4803f0116 0x29b418682dd05b6 0x1eb42b1877b0af6 0x14ac4ab8a5d0f76)) (q (w 0x37432183d50802 0x1a8c34440dd8f5e 0x183e06c844a8703 0x171a321c24f05bd) (w 0x1ea41c28361132a 0xb0c061801102da 0x1dec46e87430272 0x129421b87bd0af6)))))) (q (q (q (q (q (w 0x3742498489092a 0xfb400840dd8a56 0x237622a80bf0d13 0x47426b84430639) (w 0x2fc2d284790f4e 0x1b7c322868d05ba 0xfb437886fb0022 0x12642e086ef0dda)) (q (w 0x15fc1f0852b0ef6 0x163c3dd857d0586 0x14642bb85930f7a 0x163c4ab87af0f66) (w 0x110e3d685190aee 0x110c1f789210919 0x15f4219843711ba 0x37428c877b0aee))) (q (q (w 0x1a943318a1481bb 0x135e4c885aa8887 0x1152325c6650c95 0x1002536c453005e) (w 0x274c1e78a6f804e 0x29961d18a6494e3 0x171c5338a5f0f4e 0x1a8416186a30dee)) (q (w 0x126452e84af0af6 0x255c2c78a4294bb 0x29c43d68a5d08ba 0x14ac42184030e0a) (w 0x29043d780dd0f66 0x134c307811c9483 0x1bc436f86850b4a 0x15fc24c85c10dde)))) (q (q (q (w 0x164c3de858f0f76 0x1eb44ab811d8f66 0x15dc219858f14da 0x14ac3d78a410a32) (w 0x1bdc2e3460f81ba 0x12c4520c6a10d46 0x1d0c2958949037a 0xe141b04a5d8f7a)) (q (w 0x297452d895694bf 0x1294218843714da 0x3742448495094e 0x37630783e90c1e) (w 0x15040f88a4b05c1 0x183e25e826f0c86 0x83252dc31d0f4d 0x12f451984e90656))) (q (q (w 0xca40f98a5a8657 0x7ac2a084ff09d2 0x1bbc37886450656 0x14a402c8063149e) (w 0x36405f80110c1e 0x1dec52b852b08aa 0x10ec21985970afe 0x1ef42be82c3086e)) (q (w 0x37425e85770b26 0x8341f688868657 0x9bc519852909d2 0x275a307c4bd03d6) (w 0x13fc27383c912ae 0x1eb4307854103e2 0x295c29587af0656 0x1eec2be85970ef6))))) (q (q (q (q (w 0x12f42bb85930b1e 0x18c490432b81ba 0x10dc19589f30912 0x12f452b85770afa) (w 0x1d7a06ec77b01ba 0x12c2195c705010e 0x2384259460f88ba 0x5240da847b0ddf)) (q (w 0xe8c1d587a90ebe 0x275e0778a669243 0x1bdc34185c70892 0x1a6c3d386a30df6) (w 0x14ac25789210d42 0x6243a14a338932 0x6941bb813902ea 0x28ce4ab8a32949f))) (q (q (w 0x10a421687ad1486 0x210c29a87bd082a 0x1d7a52bc0dd080e 0x64a52dc7050366) (w 0x10643d74a5d81de 0x295e06e8a5714e7 0xf1c35386e90ccd 0x12741f085f68ccf)) (q (w 0x29d63a189490a52 0x29de34f89010891 0x16da53cc31f0b69 0x29ee28084e90452) (w 0x13a253ec42d0b69 0x2a062808a7f8406 0x2a0e2c882d30af1 0x10a42158a130ba9)))) (q (q (q (w 0x1a6c2574a138b1a 0x1a34543c6fb150b 0x9bc29483e108f2 0x37420384990a82) (w 0x29cc2dd8a57097a 0x1dec06e8a130f7a 0x9ec0c68a749513 0x10ac1b8836f06ce)) (q (w 0xbe417081f1085e 0x10b42bc80c7063e 0x101c2958a7b14fa 0x284c3de8a57097a) (w 0x2a2422e877b01ba 0xb82509c0dd14e6 0x1a2253ac2030c86 0x14a427384e90062))) (q (q (w 0x1a260f5826f0a12 0x13a416983d10419 0x2a2628481f109ce 0x139c27483d114e9) (w 0x1a0a53ac1ed097a 0xf242228a8b950e 0x2a2453a822b09de 0x2a3625e85290ef6)) (q (w 0x814547c3d109dd 0x2a34548c3ed0022 0x255c3d684071512 0x1054344842d0af2) (w 0x12f450980dd083a 0x12d2546c77b14ae 0x1bec0c3869b034a 0x44341806100ae)))))))) (q (q (q (q (q (q (q (w 0x13bc1e483d1088a 0x12f42948a750456 0x1d0c25e8a891522 0x15e43448a8d0936) (w 0x10b421587ad12ae 0x1dec20e8415085e 0x295c25e80dd080e 0x223427746839426)) (q (w 0x1a0c539468989ce 0x13f42d8468381ba 0x14d451987bc911b 0x10b43d7888d0f5a) (w 0x1a0c20c84150852 0x37652b80dd080e 0x1742341c37f06bd 0x29343af4a138b1a))) (q (q (w 0x4443480f71467 0xf8429348698ef6 0x5241b24a4d8472 0x15fc2e24a578f52) (w 0x1644169857a94e7 0x2a262bf85c094eb 0x112a546c14908f9 0x19ac1e34a8b9516)) (q (w 0x2a464c883b68cd7 0xcae0da81c30655 0xeac4c881c3076d 0x4f452987a89527) (w 0x26e41e34a538292 0x93c1948a509373 0x2fc46e80110a4e 0x1dec235845514da)))) (q (q (q (w 0x1ea41d187a6952b 0x18960a48625152f 0x8e41b786830f51 0x11c42da4a998586) (w 0xedc19789e71537 0x18943af8a670756 0x1e9a54ec4990b1e 0x16d4197831f0632)) (q (w 0x11e454e844108ba 0x2a6429383e11452 0x198432486530d1a 0x1a8434d86a30df6) (w 0x100c38281c30966 0x1eb442182c30b1e 0x2a7624c80dd0f66 0x11f234ac6a30d29))) (q (q (w 0x4fc1f0836111c6 0x1d0c0f887a912b2 0xddc17d836713ea 0x174c24a84310956) (w 0xb0c2c7877b1426 0x2a7c54e87bc953f 0x15ec06e8a9501ba 0x5b42494a958b1e)) (q (w 0x10c453c8a50953b 0x124c244836f0186 0xe9c3af4a518a4e 0xfa45284a798f52) (w 0x37454a87af0ef6 0xc62528c58f0af6 0x1bc0c64a9581de 0x4f4124824f0e86))))) (q (q (q (q (w 0x64c1bb87a90272 0x1bdc30c85c510a6 0x1a8435286a30cca 0x1c1424c81b30966) (w 0x1c940e189928c33 0x1d7c1d580fd0f4e 0x100c29387050c32 0x114c06c884307f2)) (q (w 0x186624c87bb08aa 0xc29983e31451 0x22c42ee86bb0c4a 0x3b407386e90db6) (w 0x6cc30d861f01de 0x299c13381e31516 0x171411182f309a6 0x1bdc34685a90b4a))) (q (q (w 0x1a6c35186fb0dca 0x100c25787050d42 0x255c08e88430aa2 0x1de43d586190f5a) (w 0x37428585630f62 0x15fc3d98a510f76 0x126421b843b0866 0x1eba08ec5930f7a)) (q (w 0x10dc08e83e39116 0x8e41b78a56823b 0xca443d45dd8586 0x149c1fc845b01b2) (w 0x177624c82c30bba 0x1d7c53383ab1521 0x198432985dd0c33 0x126425886a10d46)))) (q (q (q (w 0x1c940e083e30f76 0x11742bd8a5108da 0x47421885d10f7a 0x6cc31243e381ba) (w 0x1d7c5338a928bbb 0x149c1f08a290bba 0x1984329868d1532 0x1a8434d86a30df6)) (q (w 0x210c20184af0e0a 0x1eec3d980dd0932 0x1ebc2eec7ad0586 0xf8c22e857b1116) (w 0x37421885d10f7a 0x29e21f1ca51023a 0x10f2312c13d027e 0x255c2ee468d81aa))) (q (q (w 0x177608e857b14a2 0x18941b08a870c99 0xd9c3a187a912ae 0x174c24a84ab06ee) (w 0x3742ee87bd0ba2 0x4742bd82c314a2 0x141c20182be8bbb 0x92c17081ed1086)) (q (w 0x23740088527049e 0x115453680bf0652 0x294406e877b0bba 0xafe1f1811d0af6) (w 0x9441d581ef05c1 0xdbc03080c302de 0xfa425385270926 0x12942e843e39116)))))) (q (q (q (q (q (w 0xafc1f187ae8bbb 0x4742bd80dd0ef6 0xafe43f8360823b 0xf8e0da81490962) (w 0x1712221c4430961 0x1bcc2588a29149e 0x193624c869f0d22 0x16ac350c861076d)) (q (w 0x21862e887bc8df7 0x148243dc4950932 0x13c42b0487f87c2 0xeec2d5829d11bb) (w 0x9424c9c9910386 0x26421b6c36d04d6 0x285c2d483d1110e 0x255c32686e30dc2))) (q (q (w 0x15dc2bf857d0ef6 0xf34229464d8f76 0xfa43d7864d0dc3 0x10ec21b858f0f7a) (w 0x249c03284330b26 0x12f429083e10aee 0x171208ec11d01ba 0x18943a1464d932a)) (q (w 0x12fe0ef84be8ef7 0x832173c1dd05cd 0x764108420d83b2 0x130e0ef84c28423) (w 0x942172c1dd05c9 0x76c129425183b6 0x9560ed825484a7 0xba2107c1d9041d)))) (q (q (q (w 0x77417142e983ba 0xb860ee82e085c7 0x26f2443c1dd1171 0x7741b648b98116) (w 0x90e0e9824286db 0x162227dc4c709f5 0xefc1f345898996 0x9160e9824487cf)) (q (w 0xb422c5c4cb0b15 0x75416742d183aa 0xb360ea82cc859f 0x1042299c4c90a65) (w 0xf0420644118782 0x103e1e0840e881b 0xf2a0fec1d103f9 0x75c25d43cb877a))) (q (q (w 0x253e07b894e8977 0x22c2494c7a11251 0xefc51848b183aa 0x25560ef8954937b) (w 0xa50bc0091491 0x17ac00145e98bd2 0x17862f080028bd7 0xa2f1c5e30005)) (q (w 0x186c0f140038bca 0x186e30e81e28bcb 0x78a30ec61f03c5 0x188c0f1461f8c42) (w 0x896316822483c7 0xf7a1e3c669078d 0x1b142a743df8cea 0x188e361854e8c43))))) (q (q (q (q (w 0x182a2a7c6c10a9d 0x1b8c301460b8de2 0xf7e37183de8c07 0x18122fdc6cb0bf5) (w 0x1a8c30646058d46 0x17f633285fc8c1b 0x1a9a303c6650c0d 0x1ba4337462d8dd2)) (q (w 0x189e37486268ccb 0x1aa22a7c6e90a9d 0x1bac2f046698dd6 0x186e375861a8bc3) (w 0x178a337c6db0d55 0x1b6c30e45e38db6 0xe36380028c3b 0xf1a30fc6c70c3d))) (q (q (w 0x1a6433f43c78d8e 0x17a634c85e88ceb 0x18ca335c6990cd5 0x195c2f546338cae) (w 0x7660ec80108bd7 0x420f4c1e90021 0x76c00841df83be 0x7760ee801083b7)) (q (w 0x420f3c1e70021 0x1d7400846578f0a 0x1a663c880108cff 0x42351c79d0021) (w 0x1d0400846a78f32 0x1aae3d080108d53 0x42360c7950021 0x240f840118e06)))) (q (q (q (w 0x3600681f08013 0x12ea007c00f03e1 0x25520f8c4c50786 0x6bc51244bb80c2) (w 0x1b1619687a68d87 0x1ed2363c20b05c1 0x4fc52f46cb8a92 0xc8619088868db7)) (q (w 0x772371c9950b85 0xeda374c00d0012 0x13d444146eb86fa 0xeac3af44f389e6) (w 0x1bc6347819489eb 0x1eca381c5e90c81 0x1d763da87418a92 0x29723c2c64b0631))) (q (q (w 0x10ac4f84791827a 0x15e4216857c8f2b 0x1e760ca875e8f33 0x14f23d0c68f08fd) (w 0x17b2441c5d504f2 0x23a423e49558712 0xe1424e813f0b8e 0x26562c7888c91d3)) (q (w 0x1aba4f8c4150dc1 0x244a64a258bd6 0x15ea518c00d001e 0x293e1618a49880e) (w 0x294627881f309d9 0x295e083810d1299 0x1d0c1bf815f0f51 0x1c9252fca15076e))))))) (q (q (q (q (q (q (w 0xeda543c75f1406 0x1a3c23d4a8b8cc6 0x2a4e42383b69523 0x2a6620083c90899) (w 0x171254fc2cb147d 0x64c3af48db91b6 0x2a8e1cb85d49543 0x2a96294826f0a81)) (q (w 0x38c2244aa78a42 0x2aae2bf85669553 0x26943de4aad8972 0xedc4d185a8955f) (w 0x1a2c48386630dba 0x14cc33586bc9563 0x186c35984fa8d7b 0x289651281f08d67))) (q (q (w 0x1114559c4d90acd 0x2ade1f4848e956b 0x253255cc88b0d91 0x18c22a8a6d017a) (w 0x104c55dc489091a 0x59c0b1894c957b 0x14e41808a30957f 0x27d42da85d10baa)) (q (w 0x220c2e84ac18b32 0x123a561c5991107 0x16642e84ac58272 0x2b261f48aa6958f) (w 0x1152565c13914b9 0x15fc2da4acd880e 0x16044304acf865e 0xc242eb48618afe)))) (q (q (q (w 0x2b4e368869095a3 0x23b2517ca2f08f1 0x29542eb4ad5837a 0x9641b14ad7892a) (w 0x2b6e0f984e895b3 0xb2c2d588b309e2 0xe9c3d389910f52 0x13ea56ec75f0756)) (q (w 0xb2c3d34adf8446 0x1152570c3ab0f52 0x12ac2eb4ae381fa 0x4f4529874315cb) (w 0x2ba625c856c95cf 0x1484575c3e108f1 0x2bb608e84bd080e 0x2bbe2c984150d19))) (q (q (w 0xeda4f1c43113c5 0x24542e04af18382 0x1714133853295e7 0x1aec29942678b82) (w 0x2bd6203847a8d77 0x83257bc0d908a9 0x3f422c4af98206 0x22961e988a495f7)) (q (w 0x15da57ec4bd0a41 0x80c2764aff882a 0x2bfe2c98afe9603 0x123a581c5950af1) (w 0x106408e4b0582aa 0x169456f85a8960f 0x2c260ac894c95bf 0x2c2e2b384b909cd))))) (q (q (q (q (w 0x15a42b380b70819 0x4240808a32961b 0x107c55d486990d2 0x2aee1e28ade9467) (w 0x13d44c84b0f84ce 0x2c462d481b509eb 0x1714589c8cb0961 0x1d7c1bf81b5162b)) (q (w 0x2c5e1d183ab0f52 0x2c661db88d30961 0x1c924dcc9b91619 0x18ac0fe4b1b8382) (w 0x2c7e06e8afc963b 0x3e40aa80830345 0x70c39287430e0a 0x1d7c0d281c1037a))) (q (q (w 0x29de53b84b09643 0x1162591c37d15a9 0x235c0c94b2587a6 0x1e9c19e8318964f) (w 0x2cae16182db1653 0x2cb608080f71299 0x23ea597c0cf0191 0x2cc6246857b0272)) (q (w 0x1112599c4e70f65 0x2cde4838b35880e 0x2b3259cc4b90acd 0x7c42b34acd81b2) (w 0x2cf61ca8a309677 0x17ca59fcacd08f5 0x258a5a0c6530946 0x24541dc85c7053a)))) (q (q (q (w 0x12cc352869d0cc6 0x2d0e19783b692c7 0x1d0a5a2c5b514ce 0x90a5a3c1bd094e) (w 0x258a317c61d0c5e 0xdf41b0496389fa 0x1ea43d382cb1693 0x15825a5c3a70756)) (q (w 0x7ac113853f8a7e 0x13a41d58031041a 0x12ca5a6c4fd09ce 0x128c1c28b4f9482) (w 0x2d4e018820c96a3 0x139a570c3a715c1 0x12d25a9c4e916a6 0x11742da4b5588ba))) (q (q (w 0x2d6619783ba96af 0x223243fc53510fd 0xc8c5a94b5b885a 0xc8e2748a7b0b6e) (w 0x2d625aec06104a1 0x10dc4464b598cc6 0x2d725b0c43116bf 0x2b3c1db4b5d86e6)) (q (w 0x1ea4567c37f0b8a 0x25642eb4b638746 0x2d742944b658a72 0xdfc1db4b5d96ca) (w 0x2da60ac848c96cf 0xc8a5b5c37f0771 0xd242d94b6d89fa 0xe542eb4b6f8b36)))))) (q (q (q (q (q (w 0xe442ea4b718a72 0x18a40fe4b738b36 0x2d765ae848e8c53 0x64a5bac5f30ded) (w 0xe6c2eb4b3f967e 0x2aaa5bcc53916ef 0x8b42db4aab83e2 0x2dee29a85030ac2)) (q (w 0x28c25bec59b1461 0x2a825bfc3990736 0x23b2550c0d90216 0x2de43a14b8186fe) (w 0x11f25c1c4950936 0xdec2f24b8591c2 0x2e265bf85da970f 0x15f25c5ca7b16a5))) (q (q (w 0xdfc4b14b8d884a 0x17545bf8742971f 0x12d25c8c4950936 0xdc41704b9391a6) (w 0x2e5617c80c3063e 0x12d25cbc0df0325 0xd3c2da4b998382 0x1c942318b989737)) (q (w 0x12545624b99869e 0x2a1624c8a84973b 0x2c6e51883511635 0x2a25cfc4bd0645) (w 0x14ec2e94ba180da 0x2cf61808b3c9747 0x15b4071835d0599 0x11c42c284d90e4a)))) (q (q (q (w 0x19042e085c70796 0x17a41e283f50ce6 0x2c402789bd0bd6 0x112423c847b0042) (w 0x237c4af8915088a 0x12bc34d869d120e 0x1eac23587ad0812 0x142c3dc845d0ef2)) (q (w 0x10c4214888a974b 0x2e965d287af174f 0x13f43d94ba98f7a 0x2eae3da85490d92) (w 0xf342734ba99752 0x2ebe4838a84975b 0x1ef45d8c409088a 0x2afc2388a869767))) (q (q (w 0x10c41fc848b0272 0x224c4838445080e 0x117425886a50d36 0x1c92543c3d10792) (w 0x100c3828471037e 0x2ecc3d78a87157f 0x139c5d683c90f5a 0x130c2a486c90f66)) (q (w 0x1ee45d48ba50f6a 0x1742543c7bd08ba 0x2dfc3bd4ba58862 0x210c46f850108f6) (w 0x12bc4d285d50d36 0x11742d68bab0862 0x13344d288428ef7 0x26f41e283cb0866))))) (q (q (q (q (w 0x15245994ba98a16 0x2ea43da84c31667 0x13c05885eb0ce6 0x11e423d83c90042) (w 0x241c46f84450892 0x1dec21884af0d36 0x1eac23587ad0812 0x2a1c22e87b90ef2)) (q (w 0x1c445c879c8ef7 0x14f42ad8b328f3b 0x9e43da84c307f2 0x278c2ea888b0912) (w 0x1ebc21884330852 0xf2a3bdca870ef6 0x17ac4de8673078a 0x8402783c58162))) (q (q (w 0x1124222847908f6 0x1a6c48388df0ce7 0x9bc1284a87895e 0x2ea602883649667) (w 0x18e25d9c59d0b69 0x141230dc2b10c36 0x12ac56046398b32 0x15245d687b2976b)) (q (w 0x2ede3da84c31756 0x2b025dcc0810801 0x1d7a5ddc6e10856 0x2044a64bbd95c2) (w 0x21a43774bbf810a 0x10041f083ed08f2 0x105c4468405177e 0xf342038459085a)))) (q (q (q (w 0x22e442c48698dc2 0xf842008525004e 0x1164203841708f2 0xfe4290452588a6) (w 0x1a6c46f85258a4a 0x156c0e18bc18966 0x2bca5e1c4030e0a 0x12cc5e0869d0a56)) (q (w 0x16c42bf81c315e7 0x210c20187051786 0x2f063bd88690982 0x12ac1b483010739) (w 0x148c2e985b51176 0x1ef429a85991582 0x21a45e084c11086 0xf9a1b4c77b176e))) (q (q (w 0x1c1233bc9190cee 0x3540c281c300da 0x16d44fa87431636 0x171c2bf837702ea) (w 0x69409c87bd0b82 0x21a6260852082eb 0x159c2b682f10b15 0xb2c0da8a789783)) (q (w 0x15fc2da8b990f4e 0x156253cc5670ada 0x13f43db852f0766 0x2a242d843b389e2) (w 0x19ac1d986230a5e 0x29e40f886ad0cd2 0x237c2f886d10dda 0x1eac3d886930d22))))))))) (q (q (q (q (q (q (q (q (w 0x12bc22f84b3099a 0x22343348aaa8767 0x14be26687b70c46 0x111422480210789) (w 0x1b40c243c5809e 0x28c44a480d50396 0xddc2da89f506a2 0x10142e085c70afe)) (q (w 0x118c33b872507ea 0x13c2a883c508be 0x11e423d852f0272 0x241c46f895f122a) (w 0x1eac3d8869b0d3a 0x1ef426684090ef2 0x2b842c2856a8d27 0x6d4156875f0bda))) (q (q (w 0x1de43d88b1b04ae 0x36404f8a988b0b 0x16d421d8131026e 0x2d4c27885589513) (w 0x1abc5448b990b0a 0x12e40f8840514f6 0x17c42978a790aa2 0x1bb437a890712be)) (q (w 0x13c33b83f502ea 0x11e423d872507c2 0xecc0d2845f08c6 0x1ef434984b3095e) (w 0x1ee420487ab0f62 0x2ed43a14175899a 0x102446f847b0c4a 0x12cc5da8a468767)))) (q (q (q (w 0x1ee40ba83b30d36 0x142c3bd83690f5a 0x15fc521852082eb 0xf8426c85670767) (w 0xfd41d985c08a5f 0x14bc222845f0cee 0x11e423d83e1009e 0x241c46f895f122a)) (q (w 0x1eac3d8869b0d3a 0x11e2027c50b0812 0x13c46f87bd10fe 0x1c140e184b30d36) (w 0x1ecc26088430806 0x1eb43dc840902ea 0x1112027c77b06d2 0x1c9423181c10d0e))) (q (q (w 0x139c5c583c9069e 0x2eac2a485b70f66 0x102402787b50986 0x1dec3dc83690f5a) (w 0x6cc43b84b2809f 0x2efc0d087050ebe 0x3641f4840100e2 0x108422c8bb702eb)) (q (w 0xda63d686e1079a 0x222a1d9c4a51581 0x1d7a297c437085a 0x4e43a18a5d1696) (w 0xfa44458493094e 0x16162318aa88ab3 0x198c5a28a6714e5 0x17c634e89150d4a))))) (q (q (q (q (w 0x189622680711135 0x101c2f880ef032e 0xfa45b187a70ab2 0x1a942fa88930cc6) (w 0x1a7448a869b120e 0x2efc26f84008ab3 0x106c2028ac90b62 0x2d1c4458b5b085a)) (q (w 0xfa43de85590be3 0x13c3d787b906d2 0x17c425943698ef6 0x1ebc1f483b306d2) (w 0x2e2a1b4c77b009e 0x2b0a2acc5b7069e 0x130c19184fd094a 0x130c5d583228be3))) (q (q (w 0x2d721b4c77b06d2 0x14bc5214677894a 0x9bc1d985410d27 0x13041f485210a52) (w 0x1bd62528ac68767 0xda43d983b30d95 0x13e3bd804f0f5e 0x1e721b4c1970ebd)) (q (w 0x129c24743b38272 0x21fe36b8bc08ef7 0xf2a523c403146d 0x299e22484450042) (w 0x16042d285530b81 0x3640d083688aa7 0x14640e0840100e2 0x1a24236872508b6)))) (q (q (q (w 0x19ca0d0c429079a 0x6843d683698812 0x217c2a987bd13c6 0x224c48388df122a) (w 0x1a9434d869d0d3e 0x1de43d5845d095e 0x1edc3dc850b0f76 0x218451741a1899a)) (q (w 0x2efc20083e10a32 0x101421584170972 0x1b841e684070d12 0x116e3d787b90f76) (w 0x1eb44ab8409150d 0x1eac26681a108b6 0x1ebc285804f0ef2 0x2c3a0d0c8430f72))) (q (q (w 0x1ae4557845b8b02 0x245442f854f0d62 0x12bc34e869f0866 0x1544285845d0862) (w 0xfd41334673899a 0x28bc36886f30b82 0x1ae433481f10ace 0x1ef42c0854f0c46)) (q (w 0x101c215842d134a 0x142c26686730dc2 0x99e2a887b90f5e 0x1ef42c083450b51) (w 0x10cc392885f134a 0x10c4257846d0d3e 0x19ce3dc87bb08ba 0x149253cc58115e5)))))) (q (q (q (q (q (w 0x237c53c87bd0a6a 0x1c140e184b30d36 0x99c26086730806 0x99e3dc87af0f76) (w 0x2ad2292c53513c5 0x1604542890712be 0x19a459d46738812 0x19cc542862312be)) (q (w 0x19ce20485510b02 0xf141f084cd10d1 0x241c46f8a2d08f2 0x12bc382869b0386) (w 0x19cc3de85350806 0x99c3d689570812 0x1de43d587af0342 0x142c3dc804f0f76))) (q (q (w 0x1a6c25c86cc8343 0x2ae42578689080e 0x117442183cd0862 0x99e3dd87b90b02) (w 0x1b8422c842102e9 0x99c4218175879a 0x5d4260867684cf 0xfa413387bd174e)) (q (w 0x245442f855284cf 0x154e257869d0d3e 0x226a339c7b70f72 0x3142028445177e) (w 0x1294445848f080e 0x12bc34d890707d2 0x255c33987bd0f5a 0x13c133804f0f76)))) (q (q (q (w 0x2e9c0ba42678342 0x100c51b84b282eb 0x16042e086f711a2 0x148429585350f7a) (w 0x13c3dd81750982 0x99c0d083e90f72 0x1ef425289a482eb 0x153c35886b908b6)) (q (w 0x1a7c297891510be 0x1ee426684af0d3a 0x12c222dc5510a16 0x1bcc468885f1622) (w 0x1ef42c085c10dee 0x1304290852b0a6a 0x99c0ba895708b6 0x13c3dd81a107d2))) (q (q (w 0x2efc20241758f72 0x99e37084170343 0x1d7c51380d9032d 0x1c45df8087082e) (w 0x1164596872488b7 0xeea2a7c45d08d2 0xeca339c5ab0aae 0xfa4445848f0842)) (q (w 0x19de46585c48767 0x314222879d1135 0x222c24784070272 0x2b9c59f46b187d2) (w 0x1ef456e89e30386 0x2eb427885a50b02 0x224c32588df10be 0x12bc352869b0d3e))))) (q (q (q (q (w 0x156c3d787b90f76 0xf3434484030e0a 0x5d42618bad009e 0x1c940028af88d73) (w 0x1174234854f08b2 0x1b844f187bc8d9b 0x217c2d284130b02 0x12bc344869f0ab6)) (q (w 0x13c411586cd0d72 0x1eec1e68bad09de 0x5d426187b9009e 0xb340a48bbc8d73) (w 0x160c320820d061a 0x15b42f4822b0052 0x13bc27384010ace 0xf8428983e50162))) (q (q (w 0x11e423d83c90042 0x237c4af84450892 0x1024257869b120e 0x1ed43bc87ab0f5e) (w 0x218425287bc8043 0x13c42ad85a50b02 0x1ef44a48654859b 0x12222c1c4a5094e)) (q (w 0x1114203858307f2 0x1b2416684e70792 0x1a7c483891510be 0x84257869b0d3a) (w 0x1eec35c87ad12ae 0x1ee40ba84c3009e 0x860ba87b50e82 0x13e15482ad0bd9)))) (q (q (q (w 0x5d63af81390329 0x65a2c1c5650631 0xf24585464181de 0x14542b646b9888a) (w 0xbb445846f3880e 0x11e4203811c8def 0x2c7c1f083e90f5e 0x237c01088430f3b)) (q (w 0x107408e48698d36 0x27e244dc3d1129a 0x21a425748cb8756 0x12f457f48698d92) (w 0x1c9423789f09293 0xe9c4fc4a798382 0x2a1625e868893f3 0x2802543c6c9079a))) (q (q (w 0x1c941f5875f0382 0x3640818a570216 0x295e1f48b1e9403 0x2a663d78a898d92) (w 0x22cc528ca510b55 0xb0c16d87a71322 0x2aae58386c89553 0x1a6c46f879d0d91)) (q (w 0x29e653c84b28f3b 0x4cc557c32f062d 0x82c01680250f4e 0x1a5c4a682c30c96) (w 0x2bb4217841d0f32 0x13bc0f9811d01ba 0x295c1f687af1136 0x1c9436484bd163e))))))) (q (q (q (q (q (q (w 0x1e7453c87ad08c6 0x15da3cec7bb08ba 0x295e20a889b8b1e 0x29e6212816b0925) (w 0x21a4010879d1085 0x168c54389568f3b 0x1e7401088691086 0xcbc4e284ec8f3b)) (q (w 0x163c22585b30792 0x21a63d6872501c6 0x15ea4e2c4290239 0x10a43d385b3063e) (w 0x1a9432588690b1e 0x12c4238869b120e 0x1e7401084fd08d6 0x1b2a434c79d157e))) (q (q (w 0x8443487b3138a 0x1b842b78bac90d3 0x472543c4fd111a 0x1ecc3658ab5882a) (w 0x84543ca871573 0x2e7a55fc8690f3a 0x24843d34ac789fa 0x241c5a2844901de)) (q (w 0x101c3d7858f0cc6 0x2c1c352869b0386 0x100c2578705023a 0x26543a04add8f5a) (w 0x21a455f8add0f6a 0x21a63de879d0042 0x2a1e3dd845d150d 0x2afe2f280b50bbd)))) (q (q (q (w 0xaac18c804700ea 0x3bc52e8197070e 0x2d141db83bb04ae 0x224c32587a71462) (w 0xcbc1a783510cc6 0x12cc2da89f50d4a 0x100c38281c30b1e 0x2a1c3d684630e4a)) (q (w 0x1ec43de886908ba 0x1eec01087790f56 0x216c35248698f3a 0x198c5a185b290b7) (w 0x70c2ad8377150f 0x1c1450985d50d4a 0x11742018431095e 0x10ac08e4add8b1a))) (q (q (w 0x12fc3ca4ae7934a 0x22345218a1315ce 0x1eec4348add0b1a 0xc6a434c79d0042) (w 0x42c3d3833d14a2 0x289c06c88530ebe 0x28045944a51879a 0x2cac3d48a510f5e)) (q (w 0x12fc1618a2701b2 0x217c0e085770af6 0x105421988930c96 0x2ad4352869f0e4a) (w 0x21a401084af08da 0x8543144a0188ba 0x3c445983bb0bc2 0xb7c3d38991007e))))) (q (q (q (q (w 0xb0c3bc87ab0746 0xeac1f1875e8c53 0x171c288835e95bb 0x2cc3144aed86fe) (w 0xf241e88319088a 0xb6c55487a71322 0x15ec1618aed0f52 0x15dc25f81c3099a)) (q (w 0x17d4483891510be 0x10a43da86630c96 0x1a6c34e869f0866 0x12bc38289c50d4a) (w 0x117450087ad0806 0x1ef4434879d0042 0x27164f88ab885b7 0xcbc07780290d89))) (q (q (w 0x22e42d5875f10b2 0x149c20084d30aea 0x3641f083c50a42 0x111422484790792) (w 0x241c46f885f08f6 0x1a6c34f841d0f5e 0x101c20184af160e 0x1eac285811d01ba)) (q (w 0x168c4ab87ad0ef2 0xf1617d82e08053 0x2aa44c889bb0af5 0x28e42e246c58746) (w 0x1b143d4837f15da 0x171a4ddc5490f66 0x248428787a713ae 0x106422487af08f2)))) (q (q (q (w 0x1a6c46f8907080e 0x275e257869d122a 0x2bb415382ab1161 0x2c5c3d488ed0b0e) (w 0x3bc3d383a314ca 0x112c22280b30c32 0x1ec44eb89bb0792 0x17d432586630ac6)) (q (w 0x1a7448a89070d4a 0x12bc34d869f10be 0x1c140e184030e0a 0x1ef401487b50806) (w 0x27142d189570f5a 0x21a43ce802105b6 0xca459487248053 0x1b84513846d01b2))) (q (q (w 0x192c2bd84bf0586 0x1a942c9841515fe 0x2b7216dc4b3156a 0x174c4c987af06ee) (w 0x1e9a30cc5930bba 0x13b40f983271166 0xb0c3d486190ab6 0x100c382857b0d8a)) (q (w 0x24844c843278b26 0x17543d78377076e 0xc9c203842b0832 0x217c352864b0cc6) (w 0xb6c4ab84b10d3e 0x13d2193c5930b46 0xddc3d783b707c6 0x1a9433185d50912)))))) (q (q (q (q (q (w 0x4fc5a444f58962 0x129425587af0e86 0xb0c31487a909ea 0x112c20380b30af6) (w 0xf241fc83d1088a 0x2b9c3ae84cd064e 0x192c2fa89070b26 0x12c4352869b0cc6)) (q (w 0x168c16d87ad12ae 0x1e744348029148e 0x237c1b440218042 0xa6258869b120e) (w 0x12d216dc6f108f5 0x13f45d6432788c2 0x13d643585a486d3 0x2eb427784ff0d99))) (q (q (w 0xf442004619879a 0x10144a68bbf0c53 0x123c26080c502ba 0x1b2444583e91592) (w 0x12643d784950d8b 0x1ef401084a30e86 0x224c48386b08d9b 0x125425a86a50d36)) (q (w 0x14dc12846b18042 0x223426085210a52 0x2e9c3d686b112ae 0x57c0ae84130a5e) (w 0x125444583e9091e 0x12643d784a30e86 0x160427a46f18042 0x2eb41b484f10f76)))) (q (q (q (w 0x1eb43da87bd0e82 0xda430c87ba8ebb 0x1eb43ae87410c33 0x11c4392475d8f6a) (w 0xc8c1e48a1d01c2 0xc8e26184fd09ce 0x12323cec69b0969 0xf44203893b1612)) (q (w 0x169427884e70d72 0x21a646884b48d73 0x1d0c24a886b0d71 0x241c24c87af0946) (w 0x842c0879d12be 0x130c3ae83230f76 0x1ee436687bd0de2 0x1ef437887b50e82))) (q (q (w 0x2db43a043238d9a 0x10fc191845d12ae 0x1bc43da84c30eba 0xc8e3de87b90d9a) (w 0x1ae61bf82cb1359 0x554366c4130919 0x128c3a183230ebe 0x1ef424c87af092a)) (q (w 0x2b842b546f18042 0x1eec2c0879d12be 0x101c36484c3169a 0x55424783e9091a) (w 0xc8c3af87af092a 0x126425187430f72 0x1b2a3aec7bd0042 0x1d0c0aa848f07d2))))) (q (q (q (q (w 0x12643d784950946 0x2d34364479d8042 0x1e743d9875d12ae 0x123c1f484c30de2) (w 0x1254191875f02aa 0x12643d784a30e86 0x287a191c0210f7a 0x25344e986f181b2)) (q (w 0x4e40aa81590ebe 0x107c22e893b091a 0x128c3a184951466 0x1ef424c87af0646) (w 0x82c547475d8042 0x24862128b688f3b 0x82c4c9c3d109d9 0x26ee20c848c935b))) (q (q (w 0x18fc1b082ed059d 0x1cc001837f14be 0x198c44985f5032a 0x1c1435280ef01ce) (w 0x4c20184b5143e 0x5543d4894d0ebe 0x26ec09c815f02ba 0x1de43d586b10d92)) (q (w 0x24843ae87ad0ac6 0x1ebc25187430646 0x8424a87bd0932 0x275e35886ca938b) (w 0x12643d789951511 0x1ed2500c0210f7a 0x1ecc51cc549160e 0x271422e89571402)))) (q (q (q (w 0x12643d783230eba 0x2eea191c0210f7a 0x684200475d88d6 0x1ea24e2c3cd07da) (w 0x146452885d914aa 0x125434484290866 0x217c352864b1126 0xf3420087bb0d3e)) (q (w 0x64c52985d89403 0x1a2406c842d0a32 0x1c94500845914da 0x224c3ae840113de) (w 0x8424a83cd0d4a 0x25340d083230f5e 0x10a459241a1938a 0xfb44a68109144e))) (q (q (w 0x6843af88b90802 0x22dc54b41a1879a 0x11b439245d99152 0x30437049c59402) (w 0x1012500c3cd08b2 0x1d7450089c508b6 0x8435288930342 0x12d419187af0f5a)) (q (w 0x89c27641a18d92 0x175c5bf84ff0ac2 0x10cc370445b8a6a 0x156c2ed875d885a) (w 0x13bc273822b16fe 0x12540d0845b0986 0x1ebc24d87430646 0x6863d683cd0042)))))))) (q (q (q (q (q (q (q (w 0x271606280bd144d 0x294c06781cb0311 0x1d7c2ec81950e4a 0x2ed22ecc071010e) (w 0xfb41284a5388d6 0x2b5c52ac5210a46 0x1b2c52fc5351706 0x6843d984c11086)) (q (w 0x68601083230f5e 0x10043dd83ed0a9d 0xf3422d826714a6 0x297c421426788ba) (w 0x99c2a7c4c108b7 0x12543d7849b0e86 0xc942da42678042 0x1a24115802d041a))) (q (q (w 0x139c30c8459085a 0x11741e686e109de 0x99c3da84c30e82 0x68619187ad0342) (w 0x99e28085ad1721 0x159c4f38a8b0da9 0xddc5bf857f0406 0x12e428c85d710f6)) (q (w 0x11c413384e709da 0x99e24d8743092a 0x1b7c1dc85570b49 0x159c36a86cf0cc6) (w 0x14642eb886106ee 0x8424a86890972 0x1ebc3dc81a10812 0xc963dd87b70646)))) (q (q (q (w 0x61a30cc4f709e9 0x21c560843502ea 0x1c420280a1013a 0x126c3a184950802) (w 0x2841338bb48143 0x8424d87430646 0x21c0ba85d88143 0x299a0bac071177e)) (q (w 0x1002133c9190cca 0x12542028175064a 0x84191849b0e86 0x102435288930142) (w 0x12d43dc87af0342 0x5d61bb83b88143 0xc961e48a1b0889 0x1ee40d084090142))) (q (q (w 0xe0436940a18f5e 0x198c14e81748bb3 0x159c27f86d50ac2 0x12e42eb857f16fe) (w 0x28452f8535134a 0x8424d8743092a 0x1ebc3dc81a10812 0x84191854f0646)) (q (w 0xc9427340a18f5e 0x156c5c4432589fa 0x264427784e70406 0xf5c2d585a50afe) (w 0x217c22282670792 0x12d434d869f120e 0x1eec26687ab0f62 0x14ec518454f864a))))) (q (q (q (q (w 0x2dfc5c885d70b3e 0x126c3a1849509fe 0x12542a786c88ccb 0x126c3a184970646) (w 0x1ee40d084090042 0x1d0405084c30f5e 0x16da050c0a10f6a 0x2e422a7c50106a6)) (q (w 0x1b22430cb8316fa 0x2184261855909fa 0xc8a2acc0210a9e 0x1304365802108b6) (w 0x118c39285590f66 0x10fc050845d12ae 0x28619187af0342 0x9c34d8b551649))) (q (q (w 0x16c1d9894d108a 0xfa4210848f0802 0xf3401084951116 0x4e4550820c8343) (w 0x104c2468a27139a 0x12d422e8abc8767 0x8ac1d988450d36 0x6842618bad09de)) (q (w 0x2840108495079a 0x117456089568343 0x28401084950d62 0xece0d087ad0646) (w 0x2b0c27e83f909cd 0x15661d986c888b7 0x1ee4273886b0599 0x101c244845b0f76)))) (q (q (q (w 0x8424a83b30986 0xfe405083230ab2 0x125405084070912 0xb34273445b8042) (w 0x1b241e483250f76 0x1a7c483885f088a 0x1eb405084b50d36 0x1ee41d984c30342)) (q (w 0x17c44ab42cd88b6 0x6841d982cd08ba 0x14820d0c0a10646 0xc8c05083e914c2) (w 0x1ecc36581a10982 0x37450940a18342 0x99e50d82668343 0x99c30c80dd1341))) (q (q (w 0x47420381a10f76 0x297c3db89490f5a 0x1eac3d884cd097a 0x1ebc0108497092a) (w 0x4720d0c3230142 0x125452f89a50ade 0x4740d08842823b 0x8419180a10f5e)) (q (w 0x14041a685b2823b 0x219c52887a88343 0x1054449864b10be 0x1eec352869f0b26) (w 0x11b423584b50e4a 0xc8c050802113e2 0x1cc2ef42678f5e 0x214c45480ed01ce)))))) (q (q (q (q (q (w 0x26442f283ab0ebe 0xcbc2d987bb0682 0x1eac3d883b7054e 0x84c3d488930ef2) (w 0x2e44433837702ea 0x1a942c986630baa 0x1eb420184b50e0a 0x1254364866504ce)) (q (w 0x843d783230142 0x4743da8741023a 0x16344fa8b90823b 0x11a4577872482eb) (w 0x12540ba87bb12ae 0x126c3a180a10646 0x47422e80210f5e 0x42450f875e823b))) (q (q (w 0x289c4e280d9129a 0x12fc57f41758272 0x24ec246888b02ea 0x1254519841f08ba) (w 0x47419180a10042 0x47455580a082eb 0xf44105893684cf 0xbec4a682e11462)) (q (w 0x12342bd836b0186 0x175429d84191276 0x125413385930ba2 0x28408e83230042) (w 0x1ecc4eb811c84cf 0x4760ba87ad04ce 0xd4459e82790739 0x16d439285d516fe)))) (q (q (q (w 0x118c2c68a1313ea 0x4743d6845d12ae 0x125419180a102ea 0x100c36240a18042) (w 0x28424a81c30e0a 0x128c3a184990f5e 0x2a6208ec0210f7a 0x1ef408e80210932)) (q (w 0x2efc45c8a5a82eb 0x284523817484cf 0x1ebc51c811c82eb 0x1ecc01087bd0932) (w 0x1024224411d82ea 0xb362368afa82eb 0x192c5574323879a 0xcc34b812d03e6))) (q (q (w 0x4e44a6847f006e 0x10040d189eb07c2 0x111422483c901b2 0x1eec27b84d6864b) (w 0x10f435684710cd6 0x15ac2b6857f03e2 0x1a1448386cf0dba 0x1eb42138409064a)) (q (w 0x354165875f0646 0x1e9c39287a9036a 0x150c46581c113f2 0x6943d587b104ce) (w 0x1ee43db8497095a 0x126c3a184cd092a 0x99e05080210f5e 0xebc191c1510345))))) (q (q (q (q (w 0xfe4294432581b2 0x15b40f984b909de 0x1a1432586cf063a 0xc921d9c4490d16) (w 0x2e0c12883b30656 0xb2c3d684090d92 0x1e9c39287a9129e 0x2c46581c113f2)) (q (w 0x1ee425681a504ce 0x843d7849b0e86 0x28451b80a1023a 0xc96204844484cf) (w 0x14f2133c2671085 0x17442ea80dd0736 0x47424d87430b26 0x1ebc1338021092a))) (q (q (w 0x253208ec0a1148e 0x2c8424780f307d6 0xebc0da81550346 0x1c944fc88cb034a) (w 0x8424a811d0382 0x1d0c050832b0142 0x23ca010c0a1037a 0xf2419240a18b02)) (q (w 0x11e4496844c823b 0xcae471836284cf 0x16c21d9c59b0b69 0x284222dc5d10862) (w 0x128c58a44d781be 0x156625e857889ef 0x7622f8c13f08f5 0x236a30cc02d0182)))) (q (q (q (w 0xf3c22c46658b02 0x1b162a287c88d63 0x126c3e983970e89 0x12645c046cb8932) (w 0xd1442d84b48e0b 0x1d0e0a8877e8e83 0x1f3a221c4a30885 0x128c47647798af6)) (q (w 0xd143e847a98716 0x1ec607e87268f5f 0x1ece24c88d516d5 0x1f4448884690f61) (w 0x1ed625e85288f63 0x10023dbc5470f99 0xe142e347bb87e2 0x274c1e789d08f7b))) (q (q (w 0x21862b288b090b7 0x2daa3a1c1530e85 0x16043bc486794c6 0x150c3e547798afe) (w 0x11a41a28b1890d7 0x22e62a687c890f7 0x17aa465c54b0f95 0xeda46dc141028a)) (q (w 0x171249bc341070e 0xbd61c383b705ea 0x252614f82a10bc9 0x25361bf898d16d5) (w 0x255e0a181470bd1 0xeda4c8c49b1645 0x270a19fc379067e 0x15243e449a18956))))))) (q (q (q (q (q (w 0x343bf49c38f96 0x16042b349cd801e 0x275e24d8a2c93a7 0x15da4e6c0091399) (w 0xa24f3c4330852 0x12e44e949eb8932 0x27e61d6876093a7 0x1f4c0e182a30f65)) (q (w 0xe9c4d287a70f7e 0x10cc5d387c5075a 0x284621884030e0e 0x151c518c3ad0f4d) (w 0x1f4a508ca110f9a 0x289c4d287c313d6 0x1a94449819701b2 0x100c38381b3096a))) (q (q (w 0x1334285877d0f82 0x28ce25e89e693d7 0x28de20489bd08fd 0x27ee20489fb10a5) (w 0x36423f8a271431 0x52434d8a1f11be 0x1efc0da886f07c2 0x2241d287cf0802)) (q (w 0x151c3e487a71466 0x11743e684050a8a 0x1d845d387c50852 0x2cc4304a199422) (w 0xaac51683e30b8a 0x5241bf8853054e 0xe943df8b6b05ea 0x2ce24c81b30f8e)))) (q (q (q (w 0x1f2451989eb0f9d 0x2cc3d389f70a9a 0x1a743318893122a 0x1f4c0d984b50d4a) (w 0x286420189a50e0e 0x2e9c3e284330852 0x10c422e8a110ec2 0xd8451a84c290c3)) (q (w 0x17542ad837709ce 0x1efc3e9814913c6 0x1e9c21883a50166 0x10cc2a487c90a96) (w 0x17d444986630852 0x12d434e89150d4a 0x117420187070366 0x21843e585430f9a))) (q (q (w 0x1f442c085a493d7 0x130c27384f109fa 0x1f242a187cd0f9e 0xd924fbc7cb0a92) (w 0x27ac4fc4a118a2e 0x21843e5854b0f4e 0x1f2c2a58a3093d7 0xd943df4a1990c2)) (q (w 0x157c14d83a50472 0xb0c3bf820909da 0x15ec1fd81390186 0x278a51ac489091a) (w 0x27dc27387d30ab6 0x152c3d38a350986 0x1a7c42f86a50bea 0x28643b081b3096a))))) (w 0x1f1422e84030e0e 0x1f24219842913d6 0x1f2c2a187cd0a92 0x4fbc43110c2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,1425454),(20,19109802627393729415829663466138124320),(39,15089945614031377539106),(46,129207784038539),(80,37783396492985339107278880),(89,517282372640877670813039879282078051983377),(110,1094505017350930478),(142,12618469225971206258775),(186,12618090910408166268950),(208,1121530463137489065),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(248,194620672491619),(254,10847144907794660253702),(262,819750800968704134),(263,1035927981128999046),(264,1035927981531652230),(274,125732122414916735919767560),(281,101714490368134),(289,10994736874783114616842),(290,10994736881380184383498),(296,837765199746654346),(297,1053944579064430763),(298,1053944578930204810),(307,27808651550416138681237526),(351,1589803657770450970),(352,1080963428250878096),(358,118210788843673),(359,11289920813158069854226),(360,11289920815357093109778),(365,27808651527870649867649038),(367,1094477525801844870),(368,837769598330101906),(369,1089973376620331187),(370,1089971177462849682),(371,1089973376486105234),(372,1089973376620322962),(378,14020966716625668972576),(400,837771247530205330),(401,5903674262249538740366),(402,12618090910408166268998),(403,193522167373856),(405,1562782060006162458),(415,1441184319908610073),(421,55314591967526261657600136),(436,1121528813870399703),(438,851278747542053002),(448,3514711),(449,3247018787734728949785),(473,1139547609419415733),(482,851282596369686674),(483,1805998431257821250),(485,1468229558448218118),(495,15532626932808100134920),(497,27808651554907642673905695),(499,1486246156249423882),(518,1522266157846519826),(519,1522279351986053138),(520,1522279352254488594),(545,562998335691292701),(557,1139547611298889960),(603,207264116572192),(605,1090000867430719627),(607,15705358563),(608,16242229475),(609,16242262243),(619,16926990841650492131713038),(633,2454431560583631597356648434597922),(634,544999333566283808),(635,4612208484366701297693),(637,13282160193960348811304),(642,1121530463741853912),(643,9150670557827942449320),(658,139104396075225),(663,16443597019),(665,13429734148749316948012),(671,9298244509318241452204),(679,1121523315305160857),(681,4612231017211802386520),(684,1099011915513651378),(705,93696068076206599713513494),(706,1540278906819895321),(708,1675407238955417652),(709,1675407239156768820),(748,3039575),(750,139104597410011),(751,14351864145614343323654),(752,14499438098204019736582),(753,14647012050793696149510),(754,14315123789751604543522),(755,2312442300355490579888528234397714),(756,14942159955973048975366),(757,15089733908562725388294),(758,15089887040847405711394),(759,3449143),(760,12765561280206010277917),(761,28790456352),(762,3547451),(763,37782916774058281973399612),(765,3481873),(766,3547409),(769,3449113),(770,3514649),(771,3547417),(773,3416349),(774,3514653),(775,193528609865760),(779,3514655),(780,116009685147786),(781,2271877479334687806636249575604240),(782,14647165183078376472610),(783,14794739135668052885538),(784,1783487032204247086),(785,1765472633694765102),(786,12618482721376321060879),(787,3186983),(788,127007150162055),(790,3187043),(791,2150183021712667094620374800023562),(793,3350827),(794,3383599),(795,3481903),(796,1139547611030405336),(798,3186995),(800,10551929453568162258958),(801,8966176068551625236614),(803,1896046233139855382),(805,3547447),(806,1418702609883824188),(807,3416379),(810,14020088512500852293692),(811,80273610948675),(817,3547457),(818,37783396492987538130468896),(819,1598832848398778434),(820,3219811),(821,1824012829767303234),(822,1837523628649414722),(823,3252579),(825,113650833504979999760252960),(826,3318099),(827,1589839395723903036),(829,3187027),(831,711649014735487006),(833,1414199006430904362),(835,188572418900000),(836,1117024664487215302),(838,9003002018649632645273),(839,2842911),(841,9187564046525453263064),(842,3514715),(844,1035908187906162790),(848,207261968826400),(849,1089951383434608754),(851,1080944184179867760),(852,702641815480746012),(853,1116972981198831736),(856,118761685434503),(857,2271889873848535090615370251567138),(860,37783174879837282938126358),(861,14610325769466728251436),(862,277331515939669825597850796076),(864,1053922586415644778),(865,391851652568793113),(866,126456051933238),(867,69822329082286605218234503),(868,16108044462),(869,6973711533054328791094),(870,120960977658010),(871,3416435),(872,3449203),(877,11585118278274758623261),(880,127008090284242),(881,1418702609883955260),(884,810746350761476242),(885,1441184320109936669),(887,23287529504),(888,680091924392304666),(889,13651540937295543025707),(890,139104932954331),(891,282280554205729115229634494482),(893,4464580488581496635424),(897,11326598117525976858630),(898,4612095894375950057504),(913,684627416971264024),(928,544983936644939801),(929,6715331001493094449206),(942,16443564247),(956,63475320946320323218677814),(957,120410080518298),(959,819735405792378934),(961,837749804301860922),(962,1950089428668399638),(964,963869287847886934),(966,981864992377716826),(968,86441553801710807428620317),(970,16309305565),(972,16309305522),(974,127008761110663),(976,1292583126337929242),(978,1134987379708313724),(980,562998335154421789),(983,1116992766971658265),(984,9150404803113427607606),(985,562999985160192032),(986,1094503917571096746),(987,131953609588783),(989,1053962172860842122),(990,14020088505352482938909),(1056,131953073455153),(1057,16108011694),(1058,3383583),(1059,2629919),(1060,1445673074652561430),(1061,1117019161626460249),(1062,2810177),(1063,157783945510944),(1064,1117024659184681049),(1065,10551947470165694996502),(1066,1288079525166702614),(1067,86447346669393529881427990),(1068,6420237140058287759494),(1069,14429634695),(1070,157783677075488),(1071,3449209),(1072,1058465222732726326),(1073,1445722008624889912),(1074,1094503917638443206),(1075,37782916774041237999452192),(1076,28790423584),(1077,128655075188790),(1078,544999332492279840),(1079,23623041055),(1080,126454441320478),(1081,8486484160886587252763),(1082,2892063),(1083,1589788262728384526),(1084,3088695),(1085,544986136473501721),(1086,3383611),(1087,120906233110589794748743762),(1088,1589803657770385434),(1089,1139544862251368668),(1090,23623041041),(1091,837771247731761298),(1092,117659422040150),(1093,129207382008018),(1094,1121530463808970968),(1095,136354877866097),(1096,136355549855864),(1097,3547423),(1098,15975290227836303171598),(1099,1080983767806247005),(1100,2482463),(1101,136905506963666),(1102,86441553801713007995387935),(1103,10551947485560669921311),(1104,1080949679992578107),(1105,131956831895610),(1106,1040450275608043655),(1107,16108011627),(1108,10551947470165694996494),(1109,1288079525166702606),(1110,131953878458426),(1111,896295497529737232),(1112,282280554095039643588122443794),(1113,1396182408629731366),(1114,1441220604195176496),(1115,1288059732078305294),(1116,126456051449903),(1117,139104596893867),(1118,2629947),(1119,1445688469694595114),(1120,4611951761595084128287),(1121,1121523864993988761),(1122,1139547611231568050),(1123,1139543212648317130),(1124,2213825479221526577166),(1125,128655074705455),(1126,963850593868234838),(1127,3121523),(1128,3514721),(1129,2892097),(1130,21542699040),(1131,19260997664),(1132,3121473),(1133,123615100291544634567647238),(1134,132506990280809),(1135,3383643),(1136,2892123),(1137,2842939),(1138,2580767),(1139,707150362641645626),(1140,4612172457219889520669),(1141,50581561802784),(1142,414379548256632864),(1143,3383607),(1144,36574286156372784414244886),(1145,4464634531777025081376),(1146,238048294338592),(1147,2629943),(1148,1445686270402805782),(1149,1414228693312036890),(1150,2810167),(1151,1292563883072208918),(1152,3449175),(1153,2810143),(1154,26599578080260235488083990),(1155,3383639),(1156,3088727),(1157,2547999),(1158,7896026205551691227270),(1159,1117010367546572857),(1160,1117010367546597430),(1161,2892119),(1162,3416445),(1163,1121530462063755417),(1164,1747451636102004802),(1165,990912324880752787),(1166,1139547611231617208),(1167,986407080079573139),(1168,1094495670428213395),(1169,1400652473420890154),(1170,1139547611231699122),(1171,1094504467595583658),(1172,74959267578856266007511130),(1173,3416411),(1174,2842967),(1175,1544785255830536218),(1176,12765664863547799822362),(1177,1139547611231748312),(1178,9187528005075795230806),(1179,1441220608355901472),(1180,1085494517078286505),(1181,120960977617035),(1182,128653464576030),(1183,131957100101662),(1184,8486484121853924925523),(1185,138548934582331),(1186,1035930179346415677),(1187,1089973374874959933),(1188,14315123789751940145186),(1189,2066251526631850164238),(1190,4611951757196500664346),(1191,14429659283),(1192,16108044391),(1193,8486340030308973068315),(1194,123617277192007761833295906),(1195,122407096840658888262115334),(1196,129206173802669),(1197,1441182670238515217),(1198,3039547),(1199,3383667),(1200,3039553),(1201,75264524642054433703165984),(1202,136351858475181),(1203,833263249520951440),(1204,209460992081952),(1205,4612208486565724749856),(1206,2842935),(1207,3039543),(1208,118211057139847),(1209,1445688469694595098),(1210,2028404384168011861222355525255174),(1211,1693481561117065272),(1212,1693419988129865753),(1213,9298275992726473170974),(1214,1860050425496748082),(1215,1117021357562339383),(1216,1860017436120989718),(1217,13651153631026661179442),(1218,36573843362457421347078166),(1219,1035945575596540038),(1220,175934544478240),(1221,136349642858551),(1222,1445688469694529562),(1223,9150422825756194070571),(1224,409875948562153501),(1225,127558852329607),(1226,1121529914053157080),(1227,129207784136843),(1228,129207314727054),(1229,1441218404903419936),(1230,1139543212648317098),(1231,1666466560019808306),(1232,139104932561053),(1233,139102985822269),(1234,1139544862318485724),(1235,13651108582383788974135),(1236,139102919475402),(1237,1445686270402904086),(1238,127558852468871),(1239,139100838338653),(1240,139104060407989),(1241,11585073225236054728730),(1242,130307832815788),(1243,139104664518844),(1244,61479147849322818512665293072917659714),(1245,133605428519066),(1246,32039338462675541940060166),(1247,129207314825370),(1248,1040455772025438313),(1249,128658296979510),(1250,127008022683795),(1251,131951059410991),(1252,1094495120404332698),(1253,127008023068814),(1254,819754099772031030),(1255,121510464995478),(1256,118211661578390),(1257,13651613000388079149138),(1258,111063963263111),(1259,3357703783264471457818),(1260,13872496542762007986201),(1261,1693488158186733624),(1262,111063963394207),(1263,16616688732438838669006218255830958086),(1264,139104060407869),(1265,16980476121),(1266,8043744272225300602907),(1267,16309305561),(1268,108862054187147),(1269,977389983005106230),(1270,1094495120471548054),(1271,118210788794503),(1272,133606166692055),(1273,133605831172250),(1274,136905573990569),(1275,977389983005491254),(1276,100067302621214),(1277,284753715345052498618726211606),(1278,157786093322272),(1279,3394597243924032733206),(1280,127008090284179),(1281,10551929440923711389721),(1282,133056142303399),(1283,27808651491856696322809878),(1284,37781108803954884980383758),(1285,1099011915513651410),(1286,1292566082363932698),(1287,1139544860908822701),(1288,11585037204685372932122),(1289,1139547611231781084),(1290,1441220603993653277),(1291,76171071432868347151483015),(1293,23019061280),(1294,396364600662294550),(1295,396334361475235862),(1296,396334361475235854),(1297,10551803340134145040406),(1298,262474119589653374185372729350),(1299,127008023134358),(1300,1558314196654440474),(1301,190771442155552),(1302,3394610785512663023642),(1303,35063091961364546388115530),(1304,100066228879406),(1305,133606435250393),(1307,470969905621178990970151087914569603039238),(1309,1396214294534086678),(1310,1292563883072307222),(1311,16926990841650492131721238),(1312,1589839395187032124),(1313,1121530463809020120),(1314,26599578134303431016497166),(1316,134156727500883),(1317,1085494518957400233),(1318,129758143275051),(1319,134156726722611),(1322,8707921672960638042284),(1323,136905506963671),(1324,972895731106373811),(1326,10551929453568162258970),(1332,111063963263115),(1333,27649605664),(1334,118761685926023),(1335,111063963197575),(1336,118211594502279),(1337,1711502556964552764),(1338,1121529911972389045),(1339,3394597274164025098262),(1340,1094495119531794579),(1341,1121523315976634537),(1342,136903694901432),(1343,1044962122311065769),(1344,1121523315976364201),(1345,1121529913046130869),(1346,9150679567226556440774),(1347,15976001898295675289632),(1350,12765561280205473407007),(1351,127008760971399),(1352,1292583676697788442),(1353,157783945576480),(1354,11437373169657520209951),(1357,136905573728409),(1358,986403780672577675),(1359,284744042757759830836367278102),(1361,1139544860908806301),(1362,9298240007368083259594),(1363,1135039063265132746),(1366,1666466567536140370),(1368,103674724075314193145200672),(1369,13651113095330674655303),(1371,129207382007962),(1373,931039717331005828323848421453),(1375,16616688715106468934918845048620662790),(1377,1139547611030438108),(1378,120960977551387),(1379,75264598474127207284015278),(1380,1135039063265132763),(1381,10552235715936553009183),(1382,118761684885527),(1383,940931153109909574209830871072),(1384,1139545411738632373),(1385,3039579),(1386,414379548256632861),(1388,11584825526706122367002),(1389,127558852821031),(1391,931039717331005828323848421448),(1392,783713754054811694),(1393,972895731106177177),(1394,139104060145821),(1396,1666456664415027250),(1397,1558357077675171922),(1398,114859537981676844663398450),(1399,76473524199155797849251993),(1400,175925887434777),(1402,1558361475721682970),(1403,118761685925911),(1406,1094504467595583690),(1407,139104530219223),(1408,1044962120432017577),(1409,1139544311555596466),(1410,990912328102043805),(1414,111838108835827811588194390),(1417,209463139827744),(1418,4612208486567603830816),(1420,414379548256698400),(1422,14905428604010761609222),(1425,414379548189523997),(1426,1040450275608019079),(1427,414348759984717846),(1431,63475173277808086433841299),(1432,777500098112323837167787278395),(1433,1067455377946534026),(1434,1540347076943732806),(1435,1860102650487038022),(1436,1666456664482406482),(1440,173181470244893),(1447,563009333223718944),(1448,563009331008897053),(1449,8560329705972183711912),(1450,23624097824),(1451,136905573728345),(1452,238056682946592),(1453,1121528813870317779),(1455,1121528813870358744),(1456,136905372786909),(1458,1139539913106604205),(1459,1441220604195176480),(1461,1441220604195110944),(1462,9187564043226314375342),(1463,1139547610493149365),(1464,1139539913106481325),(1465,1139547609687875765),(1466,25569230880),(1467,1139540462862180509),(1468,1139539913106366621),(1469,9335174030111171870889),(1474,1589821252104175642),(1475,117269494126185788209430562),(1477,75264192600716640590938286),(1478,1094498968963268755),(1479,75264524642054433703157792),(1481,21542666272),(1482,12416606363),(1483,10551785325735635533849),(1485,1121530462130856089),(1486,120410079993883),(1488,53199119357155448965939336),(1489,1139544862318100653),(1490,139104597410009),(1491,15772377305),(1492,11584893080700599877643),(1494,127558852821207),(1495,188574633517144),(1496,4612203982418220867654),(1497,136903694680245),(1500,111063963148427),(1503,783706609243250734),(1504,112443752373287390525800530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac50cc08d0801 0x1e9c4f587c513ee 0x218643087cb0a96 0x27ae21884291275) (w 0x27de483869b10dd 0x1f3c1d683250ec2 0x1f0c1e4845d097a 0x9342948861079a)) (q (w 0x15142a187c90f96 0x28d64f587c50f9a 0x1f4c2bd83c50ba9 0x245419280b30f9e) (w 0x1a7c48086631126 0x1d8443786a50d3a 0xf343e183ad074a 0x2c43083c908ba))) (q (q (w 0x100c38384310f8a 0x1f4a51cc4290866 0xeb44d287610166 0x1a743318893122a) (w 0x1c9c0df84b50d4a 0xf542a4846d0f96 0x1c1c2198a390f92 0x11742188a350806)) (q (w 0x27ac3e2800510c2 0x27ae17d85d48167 0x2ce43083f90165 0xc94483869b1109) (w 0x117451988858f9e 0x1f143e488610792 0x1f0c2018707174e 0x1f2c3e487cd079a)))) (q (q (q (w 0x1e9c2a5854d0a8e 0x12ba059c8610166 0x102449744af8932 0x2ec43e2492f864a) (w 0x21841e4845d174e 0x1f0a51ac9e30fa6 0x11745d387c51762 0x28e643083c90f9e)) (q (w 0x1444de80ed10a9 0x24bc23f836307e6 0x1df41cb87bf0292 0x1a2c2fa88930812) (w 0x1f4c19286851256 0x126c497485586ee 0x2ac42a8745027a 0x15143e483d10efe))) (q (q (w 0x1f4c29285d50f9a 0xf2422e87c31472 0x10c428580b310c2 0x1f3c5d387c50866) (w 0x12641bf887a90ab 0x14941d287d30f7e 0x15340d787cd0f4e 0x1f2439387d10a8a)) (q (w 0x21541e6846d08d6 0x21565d387c510c2 0xf343e4854d1461 0x21544fc492f90c2) (w 0x14ac24c85c693f3 0xe9c3df837f146a 0x151c3e685250fa6 0x1a1448a89f90f4e))))) (q (q (q (q (w 0x1d8449787c3064a 0xf2422e87cf10aa 0x21565d387c510c2 0xb0c1bf849907c5) (w 0xe942bd87610f7e 0x10a4219845d075a 0x1e9c29287d307c7 0x1f242a2854d0f9a)) (q (w 0x2e9c3e288551466 0x24be2b18a0490ab 0xd8c4fcc5110b85 0x28c61fc8860940b) (w 0x122233bc5810ced 0x28c451ac48f018a 0x15243e483d10efe 0x2cc43088550f96))) (q (q (w 0xe642ea4a318862 0x152c1f187a69473 0x1a6c48383250f9e 0x11741e687c3095e) (w 0x21841e48a310f8a 0x21543e585490f92 0x95414d43e38fa6 0x14ec4f383a509ca)) (q (w 0x221421985d10aba 0xff4201870707c6 0x1e9c05983c908ba 0x1f0c2a187cd0a96) (w 0x1f2c2a487c9079a 0x28c43e2886110aa 0x80427440b38862 0x12be1bf80a087c7)))) (q (q (q (w 0x12c442ac8e108f1 0x11fc496844490c3 0x2386115820e910b 0x28c657e84bd1549) (w 0x291e3bf82df1719 0x61c0c4827700dd 0x294e09e819494a3 0x12320ddc1bb0e7d)) (q (w 0x16c2454a5b894a 0x297e1f584010862 0x15a2530c4370b61 0x25bc18d4a638596) (w 0x16dc2bf832f0ace 0x186422c4a658b62 0x7cc4c24a6788a6 0x261627384ef09e2))) (q (q (w 0x2a260f582b50a0d 0xee2545c4310919 0x23e41dd4a97931a 0x2a8605f81dc9533) (w 0x124c552c42b091d 0x15dc17f82e09553 0x107c2be4aab8afa 0x15dc17f857c955f)) (q (w 0xb842be4ab5883e 0x2a6255ac41f156a 0x8ac1064a99866e 0x1cba55cc4e709de) (w 0x6e41dc4abd8382 0x33c0984ac186fa 0x2b76217813095af 0x2b9e2948b330a41)))))) (q (q (q (q (q (w 0x1c8a545ca8b08a9 0x13ba579c72d020a 0xf3455c4af9879a 0x2c1e1f4852895f7) (w 0x15aa584c4070ad9 0xa9454c4b0b8596 0x2c461658316961f 0x27461e689d1144d)) (q (w 0x2c5e1e184c512e9 0x2c6e32c88ef062d 0x2daa1ffc3ff15cd 0x2a9454e4b1f8546) (w 0x140058114953b 0x2ca620c8a5a9643 0x16ca595c4fd09d1 0x2cce1148b2d8866))) (q (q (w 0x2cee2748b531716 0x1ba429c83950ba5 0x16d44fa888705f2 0x15e42bb80c713ce) (w 0x3bc2244b3d8b1a 0x1dc409d8752967f 0x128c2584b438fc2 0x2d1e29b8522968b)) (q (w 0x1f3449a8a5d0ee1 0x2d2448583169693 0x13bc0f985470f9a 0xb0c1f681dd07a2) (w 0x4f43a94b49899a 0x2d242a3880f0ee2 0x1864012812f034a 0xfb40ee83d109de)))) (q (q (q (w 0xdc406e8355031a 0x106421783a7074a 0xcbc2828a570f2a 0x9ec13c8529168e) (w 0x1ba444382490a46 0x16c44fa85b505f2 0x15e42bb80c713ce 0x3400486a281bb)) (q (w 0x34004878294af 0x3433f4b49801e 0x174a5a5c00f0012 0x12dc2d44b4d886e) (w 0x2d761e88032896f 0x13a25b1c4bd09dd 0x2d345b84b69897a 0x2a225bec3950a72))) (q (q (w 0x14e42914b7f8a76 0x16825c1c2471703 0x126c3ac4b89936e 0x11a438e4b8b8932) (w 0x11a43974b918eae 0x126c3a34b999026 0x2eae29a8560973f 0x20525d8c581096d)) (q (w 0x2e2e5c5874d0946 0x5d25dac58d0ba5 0x15fc52446878d0e 0x14f629e85d29493) (w 0x2ede22a8a6d021d 0x2d2a58dcb1b0769 0x1d7a5ddc2b9056a 0x2d1a5dec76d0a9a))))) (q (q (q (q (w 0x8b42b04bc3848e 0x14d456889a4978b 0x2f1e4db85d295a3 0x13d25e4c4fd0ac1) (w 0x15fc3ae876708c2 0x1bd42e887750a0e 0x1d762b084f1094a 0xf8428b89590edd)) (q (w 0x17d446f836308fa 0x4fc25986a50d36 0x6e43ae87690936 0x9c41bb81eb0e02) (w 0xe543b1839b0e7e 0x5ba0dcc53b178e 0x100c0dc475d80c6 0x166c1c885d28373))) (q (q (w 0x2f2e2a4876c92b3 0x14d43b78431111a 0x25662cd8b7312b2 0x27d42db85c91789) (w 0x1dba2e4c4310a06 0x2f3e5d58bcd8a92 0x1c7c0e08b93076d 0x1754197835306ee)) (q (w 0x166422e85030b66 0x16644fa45c98b92 0x25645a585c917a3 0x8a42748bca8b93) (w 0x2dec2db876f0986 0x2f3a4acc58d0a06 0x22342dc876d045a 0x2f324acc50312b2)))) (q (q (q (w 0x23541db4bcb934a 0x12ac39f837d179f 0x1c7c0e08bcb092a 0x22343b6832f06a2) (w 0x14d42e94bd38b36 0x166c5e985b497ab 0x17243b189591696 0x1db42d68bca8b93)) (q (w 0x25662e4843109fa 0x1dba5e5c4310b91 0x2a1c3524bd38a96 0x17541bb81c1096a) (w 0x1174238871f0b32 0x17265e589590b92 0xdb24acc9150d09 0xdb64938afd00ca))) (q (q (w 0x1da2543c5470ebd 0x2c5734bcb8932 0x2f5e101820105c2 0x2cf41698a811695) (w 0x31c33f83ed1462 0x28cc2c78579111a 0x19fa5ecc3d1097a 0x2f641258bdb883a)) (q (w 0xfb45ed4bd987a2 0xf4425e8bd90a52 0x2f6e28084e897b3 0x2f6625e8bd91135) (w 0x12c439f81a5030d 0x241c2fa869b0db6 0x126423084450d16 0x151c3b84bdd8eee))))))) (q (q (q (q (q (q (w 0x1d7c5ee853517bf 0x93403080570ec6 0xfb457e85290c86 0x10bc20e87690cfe) (w 0x1e543b384070832 0x2f7625e87990586 0x2d2c27f8bd709d1 0x14a4518826f0c86)) (q (w 0x164c1fc84bd15fa 0x1e645ee85770b2e 0xf341e88bd90eea 0x1e625ebc3c9097a) (w 0x2ae45a58bd985a6 0x8ac002824d0496 0x2f5c43284bd09de 0x19fc10482508497))) (q (q (w 0x15dc2bc80c705ae 0x12f427781ef0b2e 0x19fa5eec24b17ae 0x1e6406386c78d8e) (w 0x2f745a582490496 0x219425e84ef0456 0xb7455c4be197ae 0x1b1e27786c7000e)) (q (w 0x15f25f1c4950bad 0x91c12486c717c2 0x8ac1258bdd1696 0x2f5c43284bd09de) (w 0x8241f6867e8497 0x14d43b885470ebe 0x148c2948bd709de 0xb82363c4bd0496)))) (q (q (q (w 0x2a1c0f78207074a 0x13bc3b885410f32 0x12f4125852317ae 0x38c4c2475f8d8e) (w 0x4cc38f8461067a 0x13bc55c802d004a 0x632543c7670ec2 0x82433f805900c6)) (q (w 0x1da4474873f150e 0x15dc3b184150832 0xb5c17d82f905fa 0x28cc3cc859705a6) (w 0x2d1c3ba8b4b0f2a 0x1b1c3bb875f09fa 0x2f5c43284ef0456 0x148c295852907c2))) (q (q (w 0x1e62363c4bd0496 0x8ac5a38b4b05b2 0x92c5eb886509de 0x2a12125c6c7097a) (w 0x2f5c06385770b1e 0x1e6412586c7097a 0xe6c2ed424b897a 0x102413346c78956)) (q (w 0x1184231873a8ebf 0x2a16234872c91d3 0xb9a543c4690e3d 0x15ce17f8573018e) (w 0x2f5e4748a851009 0x1ce25eec4630e69 0x92c3b94be188c6 0x2cb659685b697cb))))) (q (q (q (q (w 0x10240ba85d90ad9 0x2fa6281853e97cf 0x19e20d3c1a7172d 0x70c38046798c66) (w 0x34c09b4b97836a 0x2fb62cf85d497d7 0x17525f7c1ef0a82 0x2fce2188bf18866)) (q (w 0x23ae1be81bd11d5 0x2fd6238835117d5 0x4bc180819f0309 0x1dfa5fbc0d317d6) (w 0x26d25fcc0f301f2 0x16403749b584ea 0x2efe0448bbe97f7 0x2a12570c3ad15c1))) (q (q (w 0x3ec5fc4a8588c2 0x17762c985dc97f3 0x2bba374c00f0dd1 0x75c58b4aef88da) (w 0x1ea60de87a883af 0x2fda58bc1eb17d1 0x131c2794be9838a 0x44c003811689e7)) (q (w 0x45e2558aee8227 0x1f243dc1c110f5 0x5ba03ec5e30bf2 0x25aa2fcc005000e) (w 0x12542464aef8716 0x2ff61f48aa897ef 0xc601884e311c1 0x1474032826f04a9)))) (q (q (q (w 0x81c0ff850689c7 0x1476032898683ff 0x942470c50909d1 0x249c57e806504d2) (w 0x300618485b297ff 0x300e048808d0cfd 0x1aaa602c5410a45 0x301e004800d001e)) (q (w 0x302600283ed130d 0x302e4018581100d 0x159a606c51b0ac1 0x2e245d14c0f8812) (w 0x3c0ef4c118a76 0x762609c009001a 0x16043e84c15801e 0x18a60488628982f))) (q (q (w 0x123a536c41f14d9 0x16c33f4c1982be 0x2e265c485d29837 0x306a4e0c3c91381) (w 0x40c38f4c1b804e 0x307e3678568983b 0x19525fbc40717ed 0x29242e248cf919e)) (q (w 0x19dc2584a4988f6 0x3086125876e8cef 0xb2c18c4c238ee6 0x2cee27e8b3a984b) (w 0x2bce21f810915e5 0x1b02507ca0f0ba9 0x309e007800d0012 0x30a6007800903b5)))))) (q (q (q (q (q (w 0x30ae2a6854b1045 0x2d4a616c13b0e99 0x16342d94c2f89fa 0x30b60a48c2c9863) (w 0x30ce07780df0e59 0x24354849b0f19 0x1ba354c00d001e 0x1560c7818900aa)) (q (w 0x30d609f81490e7d 0x1f5a61bc13d0e8d 0x30e6394876301c2 0x30cc39380e10f85) (w 0x7e406f87329867 0x3c00486989877 0x3c52b4c3d801a 0x30fe20f8a8a94af))) (q (q (w 0xc6a620c2a30771 0xb5c5814c4381de 0x2e061248b80988b 0x311e19b81ad076d) (w 0xd7c1b0804d0485 0x3dc08081da9893 0xa8c03b894a9897 0x2c2e2048b0a989b)) (q (w 0xb825abc57f16ad 0x2fc22a4c4f8016 0xcae195847c98a3 0x314e3e18c33153d) (w 0x31563ff85431001 0x1d0262bc4950315 0x1d06396880517ae 0x198c2558b6b100d)))) (q (q (q (w 0x12cc47586a50e96 0x8242754c59892a 0x15242a587fd0042 0x174446687ff0ab6) (w 0xfac1f483f90986 0x123c594842d0836 0x126c3fc849514b6 0x234425984a3100e)) (q (w 0x70c1bb83b90cc2 0x316e3a584030e1a 0x200c1d482cb0f85 0xc1c010843d0832) (w 0xd8c1ce8361047e 0x26942e887ff04f2 0xc1e09c835906ee 0x843e181ff0535))) (q (q (w 0xfec1b0823f0596 0x26a4138826b06c6 0x10b41ce87ff1006 0xc2429785930b32) (w 0x316c09c83070b96 0x117432c887d06b2 0x126c3fc8495096a 0x234425984a3100e)) (q (w 0x70c1bb83b90cc2 0x7fe3a584030e1a 0xe94183c54b0f59 0x123c1f483098ffe) (w 0x1fe40ff87d706d6 0x234425984950936 0x70c1bb83b90cc2 0x7fe3a584030e1a))))) (q (q (q (q (w 0x172e0a480770329 0x2bc262dc0770ecd 0xe1c4aa4c5d8cc6 0x317e2a687ac92ab) (w 0x19b2630c5451001 0x127c3354c63893e 0x319e2a3880098cb 0x170a547c209151d)) (q (w 0x13fc1f14c698a1a 0x31240f081fc98d7 0x30941658b11003e 0x17b2624c87d11de) (w 0x2332199c33b0666 0x1ac0c2415782ae 0x2ade0af8ab698db 0x298a637c23906c9))) (q (q (w 0x1ff2531c8031816 0x189c0fe4c71897a 0x31d600f8c738bca 0x12ca63bc247124d) (w 0xfa451a4c798932 0x31f62f58c6298f7 0x1ff263fc54d0ff9 0x15243ff4c818a92)) (q (w 0x127c4af89b89907 0x25ac32c84670932 0x194a4dcc3b70142 0x5241b18c858be6) (w 0x321e0da837f0932 0x16ca644c1450bbd 0x141c6304c8b89fa 0x16d2646c7fd03da)))) (q (q (q (w 0x1fe2646cc8d0852 0x11744374c8f9552 0x243c649c5b51923 0xd7c32988d11182) (w 0x24d42d94c9586fe 0x230448785430a92 0x326609c8aa8992f 0x21f43fc8c9b86c6)) (q (w 0xdfc1db8659190e 0x323264ec1b50472 0x15ec64e832f0526 0x15e425e851f0a36) (w 0x140c6304c8d8ffe 0x3274197890f0b66 0x12f43fe8c8d0f12 0x1ffc12385790a3e))) (q (q (w 0xc6c00e819698c3 0x21f41b188db01d6 0x1964631884511de 0x23cc1db896b08ce) (w 0x1fec3f48805121e 0x6d41bf87c30f0e 0x2f6e1008bda991b 0x31842bf858f1919)) (q (w 0x187435d4c618472 0x9942aa849f0d77 0xee42bf85c30b8a 0xcc432c86ed192a) (w 0x230443e832f066a 0x318440182cb06be 0x1f0c3c387fb036a 0x31863b3823906fe)))))))) (q (q (q (q (q (q (q (w 0x52464ec4190ff1 0xedc32c887d06c6 0x6d411c837f121e 0x2f24137853e993f) (w 0x32862668801126a 0x150c40084291119 0x142c25f8767193e 0x1f5c63085790af6)) (q (w 0xae415a8788993f 0x32042a188011942 0x8e42dd8c8d0b22 0x318464f857f0a16) (w 0x31a264fc7d70ece 0x16ec4028a631816 0x13a2634c7c306fe 0x1ff449a8ca10522))) (q (q (w 0x150c28585bb0a92 0x21f436886ed18d2 0x130c165835f0ca2 0x31842858c9f1006) (w 0x1f5c1bf87c30472 0x1fe40a48a288523 0x15ea630c3e107d2 0x171c2bf8499193a)) (q (w 0x3184293852b0b86 0x196432d88df122a 0x31a61bf81b5076e 0x16d264fc90f0ece) (w 0xcdc39684710b1e 0x1e22634cc69065e 0x31a43b34ca180da 0x12f43cc4c698ffe)))) (q (q (q (w 0x1f0c6348c9e9947 0x1a546304c698ffe 0x1fe40a483610ca6 0xdfc260852907d2) (w 0x1aba64fc8030596 0x298c00f81f111b6 0x257c4598c2506c2 0x1e1c3f488ef10fa)) (q (w 0x200c165837f0b76 0xfdc2aa86bc94c7 0x19542e1826507b6 0x1bb445a85a90b4e) (w 0x302c53186590dba 0x1fec3f48805121e 0x1f0c401837f0b76 0x18ac3188c4887ef))) (q (q (w 0x7c072804d0bd2 0x21f418b8c2506c2 0x23041db865911de 0x1fa4165837f036a) (w 0x327c26688030f0e 0x11c42db46bd8ffe 0x124a624c4fd14c7 0x14a43fc84b91612)) (q (w 0xd8463081390292 0x2c2643e88df12be 0x15544378b570b85 0x196434d86ed0772) (w 0x6d462488011612 0xcbc19b872d06fe 0x327c26683f70d7a 0x1f0c40182cb0ffe))))) (q (q (q (q (w 0x9fc634876707ef 0x6d42de84b28d7b 0x171c24c8c9c8b7b 0xdfc2bf857b0b7a) (w 0x170c2888c8c8b7b 0x245446885bd06fe 0x6d41db865b0cc2 0x4e44dd4b0986fe)) (q (w 0x170a634c51106c6 0x12643fc8c690b7a 0x6d41bf8963092a 0x150c40085490ffa) (w 0x2c2448a88d110fa 0xedc32c865b0cc2 0x322a2dec1b506fe 0x16f4197890f0b1e))) (q (q (w 0x150c2a488010ffa 0x10322dec6bd0ece 0x52446d856d0d02 0xd8407280eb0a2a) (w 0x21f44af8c2506be 0xdfc1db865911de 0x10cc2db4b098596 0xcbc48789351916)) (q (w 0x150c40081b51612 0x1f0c40187870fd2 0x16f4584cc81099a 0x1d9c3eb82910d7a) (w 0x9342944291875a 0x24544958a488b7b 0x52464283608d7b 0x662634c4991493)))) (q (q (q (w 0x149a640c36311ca 0x2bb429587ff07d2 0x2fea646c37f0b8e 0xbf40c4818d0146) (w 0x123c17081ef05f6 0xa4c64684951242 0x1fe409c865b122a 0xd8409d874b0292)) (q (w 0x6d41dc865910fa 0xa44161837f053a 0x2c243b340a38fae 0x28c11c83f71613) (w 0xee432c887d06be 0xb0c13f829d036a 0x1d9c3eb837f0522 0x3ac2338c7c8147))) (q (q (w 0xc6457685ab01ca 0x23bc43e891510be 0xedc32c865b0cba 0x13c449a8805121e) (w 0x1fec3f485510a7e 0xdfc2dd87c30f0e 0xd82576c7ff0a92 0x1d2c5a0c13b1682)) (q (w 0xcdc4d58c4698fb 0x26ae3e1872d1866 0x15d4646c4a71115 0xbe464a82390a52) (w 0x15d61f482c305fe 0x31c64fc159137d 0xa443eb857505c2 0x2bb41208c968aeb)))))) (q (q (q (q (q (w 0xb0c0f782ff05f2 0x129c4904aed8ffe 0x1fe42ba8aed05c2 0xb0c0da837f18d2) (w 0x28c22bac7d70522 0x15143ff87fd07d2 0x16ec2ba88010a86 0x6d41bf8c690ff2)) (q (w 0x28c3eb82910586 0x6d41bf8c7d0ece 0x1f5c14882c30ece 0xfdc11c8c948147) (w 0xb8c58482ff05f2 0xa44161827f0146 0x177a051c7670fae 0x8e414d429181d6))) (q (q (w 0x28e1d680a287ef 0x2c9a2bac3851681 0x2bb60a48a318932 0x15143ff8b690ff9) (w 0x8c411388010a86 0xe6c3c44b098572 0x140c4004b418732 0x31f627f8baa98d3)) (q (w 0x2b9264ac8d50775 0x14e463b4c978a76 0x150c2a287ff0ffa 0x25da63bcc971002) (w 0x2bd42bd49778afe 0xeec0a4865911be 0x1254254832f0ff2 0x165406985d50616)))) (q (q (q (w 0x2d0414e82b50f12 0x163454d4af59612 0x329e197890f194b 0x201c654cb091681) (w 0x16344bc88049957 0x12a465585d50afe 0x211442f88530ff2 0x201c1dd86590cba)) (q (w 0x1e22655c29d066e 0x175413a85951612 0x311a654cca90bae 0x4ec0d388450cb2) (w 0x24944704cad86fa 0x15143ff87fd097a 0x2c2457a88010a86 0x28c40387d7052a))) (q (q (w 0x26ec3fc42958ece 0x320a470c1390292 0x1ff42a288011756 0xfda4ddc2010456) (w 0x21140ca836300e2 0x12a43fc43f790fa 0x19641fb814911c2 0x329c5a089bb076e)) (q (w 0x15241f487fe91c3 0x12342b784e90ffa 0x4e40a487f9091e 0x169c4dd84f107ee) (w 0x16342ca88050f12 0x12ca2b7c5d50afe 0x23442b78af5892a 0x196432e866110be))))) (q (q (q (q (w 0x17522b7cc77076e 0x15bc487858d0956 0x164c2ea456f91c2 0xddc584c4ab11c3) (w 0x123c3fc456f8ade 0x15ba63bc1390292 0x201c3b387d7052a 0x32ac3b342958146)) (q (w 0xfa412a456f8f86 0x1c43fc829b00ca 0xfdc45b885318ee 0x311c4dd8659108a) (w 0x1f5c1bb839b1682 0x1cb461980a3100e 0x28c40388e10f86 0x1cb43b38c330ade))) (q (q (w 0x2f5a032c7d70146 0x11ec2588407118a 0x1844422892b0d36 0x12a43fc814910a6) (w 0xa546198065092a 0x28c40387670fae 0xa5624d85f080cb 0x150c2a28c710ffd)) (q (w 0x1fe446f82948adf 0x329c1db84190cb2 0x31c61be857b080e 0x246406584a102f1) (w 0xb1402485df0bfe 0xd841b180e501d6 0x21f43058a23032a 0x119c32c865b108a)))) (q (q (q (w 0x201448788f3076e 0x1fa4638857f0b1a 0xdf43e187870ff6 0x201c3a5811b0276) (w 0x1d9c03287d70146 0x1d2c656872c8197 0x1f5c03280cb0ece 0x14542b440658f86)) (q (w 0xddc2ea88068197 0x135410c8c748237 0x243c2d388b3184a 0xb2c3c387fb100a) (w 0xde41bd87c31006 0x150c5bc87fe82f3 0x13a411889350f12 0x12e40f984db0ffa))) (q (q (w 0xd9402481948433 0x39407581d7028a 0x2c4418e833518e3 0x15a40bc859b0432) (w 0x257c42f811b0afe 0x197442288ef10fa 0x200c16588070cb2 0x46e1bc837b0f86)) (q (w 0x15a410c8c710639 0x2114477887d12be 0x16da10cc8030596 0x3152118c23116aa) (w 0x1e2262ac2b516f2 0x86434d8c550462 0xcd42ea857f0b36 0x46c1dd832f121e))))))) (q (q (q (q (q (q (w 0xa74403827f0f86 0x1d9c1bc837b06ee 0x123437987fe8237 0x52463b87f907d2) (w 0xd8410cc35f0272 0xee432c887d12be 0xb2c3b3811b053a 0x1e2208dc7c31006)) (q (w 0x21bc5bc845d0a9e 0x150c2a287ff0ffa 0x257c10c83f68463 0x86640182cb10fa) (w 0x243c2d9823118d1 0x196434d83b7065e 0x17545a089bb0432 0x1fe210cc7c31472))) (q (q (w 0x4e40a48407091a 0x21f44af83610ad6 0xedc2cc890e8463 0x8642bf82310cb2) (w 0x200c16580a3100e 0x25f210cc7d70f86 0x169c35786dd03e2 0x243c1dd8557009e)) (q (w 0x150c3c387fb100a 0x16640bc42318a8a 0x196432e88ef10be 0x31ca0bcc57f04fe) (w 0x22cc612801f042a 0x7e1bc837b0596 0xd9427383f918ed 0x15a42d3851509e2)))) (q (q (q (w 0x23bc32786cf0dba 0x15243fe801f0c8a 0x200429a87ff0986 0x201448782310776) (w 0x200c16587870ff6 0x15fc2eb83790f86 0x5e42cc83770baa 0x1f5c10c83770baa)) (q (w 0x7e051880704fe 0x5e61a9850314c5 0x28c3eb811b003d 0xac200fc0650ece) (w 0x18ec03987ff0a86 0x9ac30e81d70a46 0x1fec2eb839d04ae 0x1e220ebc4b90f0e))) (q (q (w 0x7c20bcc1790a76 0x151402782318d5e 0x75c0bc88010a86 0x324c2bf859b0ad2) (w 0xcd419880e501d6 0x288c0ca832f121e 0x1e1c3fd83b70772 0x2344051880704fe)) (q (w 0x21f432c86510da2 0xb2c1b086530c2e 0xdf409d87c31006 0x7c0ebc7d70e96) (w 0x46a00fc0650ece 0xd8409d874b1952 0xa741dc865910fa 0xb8208dc767100e))))) (q (q (q (q (w 0x1fe447089210732 0x196443e83610292 0x201c3eb890f076e 0x15da158c2c30146) (w 0x5e406388010ade 0x284c2ea839905c2 0x201c10c82b10b1a 0x163464941798146)) (q (w 0x19641db832f121e 0xd84329887d11a2 0x5e43a581d70276 0x28c40387d70236) (w 0x46e00f82c30ece 0x6340bcc1cb00dd 0x30c05c81ef0312 0x75e17482e30016))) (q (q (w 0x6340e5827b00dd 0x2c06180b90312 0x175c2b885731556 0xdf43a581d70baa) (w 0x1f5c00f811b06ee 0x200a00fc0a3100e 0x1f5c16182cb00ca 0x26ac3b340658f86)) (q (w 0xddc470880680df 0x28c032801f00de 0x314c09c848c8237 0x192430b88530ff2) (w 0x1b3c2bf856b080e 0x1f0c6198c250c8a 0x46c40185d50fae 0x1cb419b806f06ee)))) (q (q (q (w 0x28c40387c3003e 0x1fe200fc0650ece 0x12543b384a91492 0x46e09d897280df) (w 0x39407580410bbd 0x179409d8a23032a 0x183430b817b04c6 0xcd419883610ca6)) (q (w 0x1fec3f483b9076e 0x4ec24a87c30f0e 0x1d9c037874b0236 0xdf4255874a8083) (w 0x1f5c032801f0082 0x1d9c0da80a3100e 0x4e4637401f875a 0x1962bf89a48083))) (q (q (w 0x26ca037c58d0ba9 0x16da051c65910fa 0x2cb208dc9351922 0x7c1d741d7926a) (w 0x7c424f86668433 0x2844dc896b08ce 0x1fec3f488031816 0x59c5544263900e)) (q (w 0x1fe2158c3e915ce 0x98c25e82b118f2 0x1ffc1db866111a2 0x1eb42a5854d0ffa) (w 0x98e3eb880706fe 0x70c158c4030e19 0x151c400826305d3 0x7c402890f0f5a)))))) (q (q (q (q (q (w 0x12f459d42638432 0x1d2c1f48b0487ef 0x125424c84a30ff2 0x15bc17489628adf) (w 0x153440087ff0ffa 0xdfc3d685470a96 0x7c3eb826305d3 0xc5a10cc219100e)) (q (w 0x22543fc42639246 0x15be63083e90d2e 0xa422b8c1411911 0x18b40f8429181ca) (w 0x183600f8c5e8ae7 0x12f45e3836d0f31 0x152c40087ff0a6a 0x86400f87ad0a8e))) (q (q (w 0x2c6c141826286db 0x1f5c1b688030596 0x98e00f87ad0f86 0xed21b6c36d0ff9) (w 0xb2c1428289117e 0x1f5c131836d1006 0x1ff400f87ad0f86 0x116a131c60d121e)) (q (w 0x24d41b6c5350b32 0x15a230ec5471002 0x18b436c81f10b16 0x1ffa2c5c5e50bda) (w 0x1eb430ec54b0c3a 0x2cf231dc219003e 0x18ec1314667897a 0x14d457242638c1a)))) (q (q (q (w 0x152c40087ff0c1b 0x86400f87ad0a8e 0x98c1be874b06ee 0x152c3ff401f8fae) (w 0x98e2a6861c8433 0xb8230ec4870a51 0x30cc3b3463b818e 0x12640a486bc8de7)) (q (w 0x22561d4801e8d7b 0x8e40308c87191d 0x12f46308ae70a52 0x152c2a687ff0ffa) (w 0xedc32c88df0f5a 0x22543eb837f036a 0xeac3b348e1900e 0x238600f88e11247))) (q (q (w 0x1ab428684cf03e1 0x217c63285c30b4e 0x196c32e8467122a 0xedc4b580a11372) (w 0xeac00f44cf836a 0xdfc40184cf0ece 0x302c3f487fb0fae 0x133e402880711c2)) (q (w 0x8e4145856f0f69 0x15343fe854b0ffe 0x14a40308aa88adf 0x25f61f48ae711c3) (w 0x12f42b78c870ff2 0x152c2a687ff0ffa 0x22543d681b50fae 0x7c1d588070ece))))) (q (q (q (q (w 0x321c14186648adf 0x26ae0da837f0932 0x18b433d81f11619 0x1994376894912be) (w 0x8c09946658caa 0x23341e880ff1332 0x28d45d380d502ba 0x128c3a583e9091e)) (q (w 0x26ac3fc8665092a 0x152c2a687ff0ffa 0x1fec0da88950f5a 0x1f5c1bf801f0f0e) (w 0x302c4918803100a 0xd141a0872d0ade 0x7c40284cf065e 0x23ec35e4023900e))) (q (q (w 0xd343c444cf8292 0x9d429343498692 0xaec3c4466584d2 0x2d437b46bd857a) (w 0x1eb237bc36306be 0x2e3a44ac01f0752 0x2d1c0c584c1092a 0x65409c813b0e96)) (q (w 0x9cc38681cf00ee 0xd2415d826904e2 0x15bc011801f069e 0x19644228767112a) (w 0x201c1bf829d0772 0x153408d42bb8fae 0xee433088d10576 0x1f5c403837f053a)))) (q (q (q (w 0x20043b388950046 0x14dc5e48c7e8237 0xaee011801f0692 0x46c15d854d03ad) (w 0x151c44a80231002 0xba444a8219112a 0x201c3eb889504fe 0x6d449140238046)) (q (w 0x8e00f80230237 0x75e18283010ba5 0x304215dc0f51199 0x2ffc174c78904e2) (w 0x75e29a81d7045a 0x12cc2bf84951349 0x198442f88d10b4e 0x2f1c1bb83b70cba))) (q (q (w 0x31fc0eb8bab09e2 0xcbc402827f0a6a 0xd2611a8a7e83af 0x22520ebc1d718cd) (w 0xb4c581456f98fe 0x293423e42d3897a 0x196443e88df06c6 0x27943a5837d0772)) (q (w 0x125425284ab0ff2 0x2794141888091f7 0x12ac47d84b306ee 0x2b4424a8bc7094a) (w 0x8c29a88950fae 0x1e241358bc691f7 0x14d45ff892718fa 0x10ec06c81329247))))))))) (q (q (q (q (q (q (q (q (w 0x26941bb80771192 0x31643a08bc70ece 0xaf4117870d0756 0x149429a81d70fae) (w 0x248c174829d003e 0xa8c15841d784fe 0x31f45e38b4103fe 0x14d42b788fb03ae)) (q (w 0x22546338023112a 0x7fe2c485a683af 0x98c44a81d70431 0x7c08d8023112a) (w 0x1d542c087588047 0x229c4a888228237 0x8be19c83b683af 0xb42131c3390e89))) (q (q (w 0x126440942b18e06 0x16fc2d442bd907e 0x2732174c6dd076e 0x266a2b7c38f0726) (w 0x10242b545898546 0x1a642a486c08ad7 0x1d442a187528b7f 0x178c304814e8e07)) (q (w 0x178e2a28752829f 0x20c2304c54d1051 0x211c0ca47418a92 0xef41e0844c912b) (w 0x75405a82b0914f 0x23ee2a1880e8563 0xeea491c8cb0041 0x266e19a89518556)))) (q (q (q (w 0x21c24d5c54d0041 0x92e49f87710496 0x29724dcc54b0041 0x26024ddc0ef147a) (w 0x202a4c0c65901de 0x12642e249e58a9a 0x28f62a6882a8b8b 0x2cfa464c0771191)) (q (w 0x9c45e44a49920e 0xa8c4644a4d84f2 0x27fe09e89fe9193 0x16d253fc50109d9) (w 0x12643434ae58862 0x262c3d787268d0f 0x30cc071871e8f5f 0x9245a34b05887e))) (q (q (w 0x2c6e1d48020961b 0x30a259dc2870775 0xd442da4b41801a 0x27f2614c59b17ff) (w 0x26f23c8c7910936 0x226432049fd87e6 0x1dc429a876e9133 0x27fa629c5470a96)) (q (w 0xce438349ff8936 0xedc1518c558e32 0x12544f04c598772 0x1c6c24c870e93c3) (w 0x2f2e5e5877698c3 0x319e3a9838b1071 0xee2634c32f0b6d 0x193c32c83630506))))) (q (q (q (q (w 0x2c2a637c611108a 0x2c624aec9b312ba 0x652638c4610672 0x2f2c5c74c7398de) (w 0x1db263bc77718eb 0xa2c1b14c839846 0xa2c4a64c8790fa 0x52463788a9050e)) (q (w 0xa2c54b494d86fe 0x31bc0ca8c89850e 0x32461138560991f 0x183a649c37d18dd) (w 0x13f42db460f8932 0x1fe407787c4994f 0x177c11085e49953 0xeec47b8c428443))) (q (q (w 0x191a656c1b51957 0x65c4a58613050a 0x32be06c8b268c8f 0x3fc042820b16b9) (w 0x56c0ab4b5d806e 0x56e036818a82af 0x1b220c5c95518c5 0x9f2658c843097a)) (q (w 0x5243df4cb386ee 0x32de2cc85b4996b 0x4b20adc39b02b5 0xe640c44cb981a6) (w 0x6d46394cbb81a6 0x31cc643865898e7 0x20c2643c1b50772 0xa1c643498f931e)))) (q (q (q (w 0x15343b64c7398e6 0x6f40e186fe990f 0x32fe07a867e997b 0x16461a885910b69) (w 0x330619c84610b55 0x330e2188439025d 0x1d5a1c7c38f0f11 0x118458c426384c6)) (q (w 0x331606a818e9633 0x34004800f0d4d 0xb2c204856c998f 0x9f6036827c9993) (w 0x332e2b082790a7d 0x333641984991019 0x9de1cf8277030d 0x12c247ac8f50da9))) (q (q (w 0x31c44348819102 0x2a2667c5770af2 0x5342f4427584ea 0xd4c609414b8296) (w 0x47622e811c829b 0x1c4a668c34f1891 0x334e3ef876f0b96 0x335624d88d714a5)) (q (w 0x335e0d581b30dfd 0x1e6266cc02d025d 0x6ec3804cdb8dd2 0x6ac51141bb99ae) (w 0x334e669880c99af 0x1cda3c8c1ab0f21 0x70438f4cdd8382 0x304c66d4cdf836a)))))) (q (q (q (q (q (w 0x34004878c99b7 0x11a43f24ce1801e 0x1ed41378afc99c7 0x1cf4234883e99cb) (w 0x338e671872899cf 0x201a674c4a30ead 0x20fa675c73d08c6 0x6fc38f4ce999d2)) (q (w 0x6bc37e41bf8366 0x1cca0dfc1bf0e02 0x6dc3a94ced88c6 0xfa457341b78e6e) (w 0x33c6374892499df 0x3022679c53514a9 0x52440a4cf580ba 0x5243844cf78fce))) (q (q (w 0x65c0c980770e1e 0x41c08681de99f3 0x33f61e6868899f7 0x62267fc3ed1771) (w 0x10b43704d0186ee 0x34161e684589a07 0x3052127c24f0a51 0x1f8a60ac00d0012)) (q (w 0x2e7c3ec4d078292 0x342627f853e973f 0x342e51188530e99 0x4ca686c1db0a51) (w 0x118c4004d0f885e 0x2f743ff4d118e6e 0x1ca423187d697bb 0x300e0498c029a27)))) (q (q (q (w 0x2bca60dc19d1835 0xc345824af381fa 0x30460f78c10960b 0x232235dc4c90d75) (w 0x6c462648c98362 0x15d60d585749a2b 0x306a4efc1d513bd 0x6ac4ff4c1b817a)) (q (w 0x110e0de844293ff 0x2d0266ac1ab19a9 0x4fc4eb426f84de 0x345e45387e893af) (w 0x34663a7813f1015 0x20aa3ebc4610fad 0x209a68dc8330a92 0x201a68ec82f0a92))) (q (q (w 0x15243ee4d1f88c2 0x15243a84d218fbe 0x15244064d238e9e 0x1dc3894d259016) (w 0x34a620f84889a4f 0xe14695c13b06c1 0x34be03889989a5b 0x101c698c4951115)) (q (w 0x20dc23088009a67 0x34de3eb87e49a6b 0x1da269cc49b1025 0x12d269dcc35185a) (w 0x76c60241b38366 0x247e083891e9a7b 0x34fe35385450d31 0x2c4e24c8b130b89))))) (q (q (q (q (w 0x1dea6a0c0811811 0x72c6364d4382ba 0xaee08182ba98db 0x29da07dc0fb197d) (w 0x124c2478407092a 0x6241cc800e94ef 0x33c01d84ab02b6 0x118422a8022997f)) (q (w 0xaec3914d4588ba 0x10542bd42bb817a 0x351e0e581848e47 0x1a7c331885f0ce5) (w 0x1cfa339c4b50d4a 0x12326a4c1bd036a 0x6d43b64d4b8952 0x4b26a7c5451a9b))) (q (q (w 0x6d433f4d51807a 0x35561d488429aa7 0x2e326abc2fd0319 0x30ac0104b8d85ba) (w 0x356e24b866c9ab3 0x200a6aec549184d 0x12645d84d5f88c2 0x25461a189509763)) (q (w 0x1f726b0c3a91ab1 0x35960108d638a9a 0x15344a683ab0ed9 0x359e1d18d650042) (w 0x359e6b38a3d0041 0x31cc6b4c377178d 0xeac2a6876d0292 0x846aa8d670a6a)))) (q (q (q (w 0xea41d18d611aca 0x35962a5873498e7 0x33cc4ce826b1821 0x16041bf8b129acf) (w 0x77c0ee87989ad7 0x1a8c6b587a49adb 0x357461e4d6f8f06 0x35c63d088a89abb)) (q (w 0x31cc4f2c9e51635 0x35ce2a68b1a98e7 0x33ce4ce826b19e5 0x2b9a6bac54d0d31) (w 0x33d626083e919ea 0x123c21083ef1ae9 0xdfc33b4d77891a 0x1f74413882b1af3))) (q (q (w 0x33d46bb84950a9a 0x31cc1d180211ab2 0x35de1f78aa899eb 0x8c48f8c2b1aea) (w 0x8467a845d08c2 0x4c267acc730746 0xea467a4d7b8396 0x27ae17f89ea99eb)) (q (w 0x35540108d671855 0x33d667a83a30982 0x33d26bec37d06c5 0xfbc34c4cf58752) (w 0xea4010854d1856 0x33d4246848f084a 0xa8c3884d7f98e6 0x1a642308d4111da))))))) (q (q (q (q (q (q (w 0x124c4e484250046 0x1f74415837f07d2 0x1254010854d1856 0x31cc67a8d7f0746) (w 0x2ca467a4d418752 0x1e3267acd4118e6 0x265c67a4d419ade 0x22c26b7cd610982)) (q (w 0xd841b1834304b2 0x1a9433185f5076e 0x12c433b84cb0b0e 0x1c141bf84991626) (w 0x2c4c6b987dc9627 0x35cc4154b13861a 0x350405581391626 0x279467a83a31ade))) (q (q (w 0x3141d581709627 0x118423482bb1a8a 0xe8c67a8d6f1626 0x13041f48d0c9627) (w 0x35be1c286769a83 0x2c5227bc38b09ed 0x13dc3a389431a62 0x17d456c88b089ef)) (q (w 0x1f8c35283430aea 0x2d143d484430ee6 0x46c2c385810716 0x220208dc4f70996) (w 0x222c29484950472 0x46c3f3894307d2 0x2ac062816302b2 0x13044cb81391a82)))) (q (q (q (w 0x35140ed861c8237 0x11a401182bb123e 0x265c08d845d08c2 0xc346b083a31626) (w 0x1db208dc4c119ea 0x73c02a42bb979a 0x35841d48d6689ef 0xe8c6aa811b0982)) (q (w 0x18c02d89868237 0x30c062857c8c3b 0x10dc194857a8f53 0x302420f8489139e) (w 0x33d46b6806300b6 0x2206639811b1ac2 0x30c062852f0af5 0x46c6b08cf51102))) (q (q (w 0x70437e411b98e6 0x15346a648818386 0x46e08d80210756 0x46a48fcd750041) (w 0xf44260411b8752 0x141f4899915ce 0x1c8e2c9872295b3 0x2be254ec16d1539)) (q (w 0xf345008a6703be 0x25a64b485c29403 0x1bca54ec3eb1539 0x36451346f3960a) (w 0x2c1643587cc95cf 0x25aa589c1e71a79 0x2c4a5a2c38b0b02 0x89c58b4b1383be))))) (q (q (q (q (w 0x2c5e61784fd09d2 0x5860b081650d4d 0x20320b2c3c31449 0x25cc1da48fb91f6) (w 0x9c22c49739286 0x52423d402b8056 0x1a3e429868f144b 0x1c4a5e6c1c30e1d)) (q (w 0x6d43b44c738386 0x34c60da876e99eb 0x34f609f83850655 0x21226a0c94d1635) (w 0x12ca6a2cc4701be 0x140c6704d738d3a 0xcec0fa831a9aff 0xc8605f83208677))) (q (q (w 0x1844267c64f099d 0x16c426f85769b03 0x6d43778a8c9b07 0x36161d680208ddf) (w 0x28ae0da8a2b1519 0xcae09f837d0655 0x115455580bf0af9 0x362647f81929b0f)) (q (w 0x288a6c5c3410bc9 0x20b26c6c37d1526 0x36462a38d8f8a96 0xeea6c9cc3506c1) (w 0x293c23d4d958f5e 0x1a942fa8c351b26 0x1f7a527c69b11be 0x31445db48ad915a)))) (q (q (q (w 0x31460f58d08976f 0x13ba53fc20114fd 0x3172684c3d30412 0x6f43a94c5d866e) (w 0x36660da87749b2f 0x2f1a6cdc1b50ec1 0x304c6784d9d8a6a 0x1c40f9829a99e3)) (q (w 0xeec0cb831b053a 0x367e33188930c96 0x1bce61986f30ec1 0x113224ec49d1a79) (w 0x238c2f849039206 0x64c4298c368be3 0x30de62d870c9867 0x280262dc077032d))) (q (q (w 0x299c57c4d3d88d6 0xf341f4846b0986 0xac5004da187d6 0x198c5b3883c8057) (w 0x369603581869b47 0x2daa566cacd08fd 0x22545604da78cb2 0x72c56b48958276)) (q (w 0x1ac608686b095af 0x6326d4c59d14ad 0x9ec0c640bb8176 0x36ae09d819484f7) (w 0x36b6002800b0221 0x289a00bc0170441 0x166444642218842 0x2bbe2518aee9b5f)))))) (q (q (q (q (q (w 0x2f226d8cb9312b5 0x185c0c94db38a6e 0x2b40c94db58ae2 0x4ba056c0db023e) (w 0x151c41a40db8862 0x36e63dc84031b6f 0x1dcc0e18717075a 0x36dc3dc4dbb836a)) (q (w 0x296052818e9b7b 0x61a6dfc545104d 0x20ba6e0c06b02a6 0x20d44d28dc38a96) (w 0x371621884330a8e 0x2cce2808b3309d1 0x38c225884d15e1 0xd3427687cf0792))) (q (q (w 0x14042d9832f0452 0x200c238873908ba 0x31743e7434d88d6 0x1ee425883a90d4a) (w 0x1d546e281c10936 0xddc1a68a570732 0x2e9c2ea8b651022 0x11c439c84330862)) (q (w 0x244351434d88ba 0x4fc5c284b0909b 0xe643f187550936 0x14645998a5716e6) (w 0x10cc4f185d50a72 0x11741a683e10862 0xfa41a64af19b76 0xd345788810869b)))) (q (q (q (w 0x2bc6495847e869b 0x662103c20709dd 0xb2c4dd4b659206 0x2e161c0832496e7) (w 0x175262ec40908fd 0x166c2da8dc58602 0x17662ec844c9b8f 0x2d026e4c5c90ee9)) (q (w 0x16d418089f504d6 0x14046851c9b97 0x2d02129c25304aa 0x26ea28ec35306a2) (w 0x29726e6c2cb0292 0x2ec2464dcf91ca 0x125423c40bb82b2 0x307e60f86849ba3))) (q (q (w 0x26926e9c2cb0639 0x2dda6eac453085a 0x2dec2614b778a76 0x29ee281893314f6) (w 0x1b1e29d85990d8d 0x16fa5bdc1491ae1 0x340048b41133a 0x3562006cc13001e)) (q (w 0x12942ea400f875a 0xddc5cb8bce9ae3 0xcbc65b4dd78806 0x16642d84dd79bae) (w 0x375c6eccbc70ab6 0x30ce61987d89baf 0x30ca6edc3010b69 0xe6c6ae4c339a16))))) (q (q (q (q (w 0x1aa429d85d09a17 0x12544d28d0b092a 0x1bd2354c30113ea 0x17542da86a91486) (w 0x36bc6eb84950b32 0x140c5e285b88d53 0x290c6ed800c9487 0x2f3a006c5cf0b9a)) (q (w 0x149c1fd81a3034a 0x12fc17080c30642 0xcbc21587950af6 0x9ac0f785cf123a) (w 0xddc2e6800d072a 0x267400745cd8756 0x3413585cd0982 0x16644d2400d9bb2))) (q (q (w 0x17361d680211856 0x12542e6400d801a 0x366d786a9001a 0x173606f81ad1531) (w 0xc2a2e7c1ad1a89 0x19e41214a438732 0x1441f983e787ce 0xd84512847f04b6)) (q (w 0x1b4c2fa869506ca 0x96e0a4856d0daa 0x30c4529890f1525 0xddc0b983a10352) (w 0x294e1d280208cf3 0x256c5294a938a8e 0x1d9c61b8194978b 0x35161d387669a17)))) (q (q (q (w 0x8a6aec1b50046 0x3fc1a54daf874e 0x1264258434b8072 0x4dc22e8a1e9baf) (w 0x1d9c06c81570072 0x8c6ae81391b5e 0xa145294dd981aa 0x376419783bb1b12)) (q (w 0x3640c988450cb2 0x4e46d787671aba 0x20026ecc0230f86 0x151c3868ddb8806) (w 0xe943d68ddd8546 0x19646ae832f0776 0x35743074ddf908a 0x1a6c63c4de18d36))) (q (q (w 0x57c3fc8d5d108a 0x151c6ed4de38046 0x4e41d287ad1a16 0x8c6d78de31aba) (w 0x2fc62558bf09bc7 0x37966ae8d0b14a5 0x2a45f8817d025d 0x35740ca80711bca)) (q (w 0x36bc1b581390ece 0x8b401181570072 0x378c4038dd91bbe 0x3540964bf18046) (w 0x55c01c8dd917e2 0x9d43c440398046 0xd5a13ac0d302fa 0xc5a2d7c5af060a)))))))) (q (q (q (q (q (q (q (w 0xeec20782150aca 0xe24197867d0bca 0x9d409680030522 0x12c2e082f50b8e) (w 0x245403880d901ca 0x6540c9847d0cc6 0x23bc46f86a50d3a 0x37846eb8a2d108a)) (q (w 0x11745f988070932 0x35743f487870ff6 0x57c3fc81390ece 0x1f0c6d7836b0026) (w 0x8c0ab80370072 0x9d409740138a56 0x6540c9807101b2 0x328213ac1391aba))) (q (q (w 0x35409b818f060a 0x357425984950baa 0x1a6c63c8807006e 0x35740098275108a) (w 0xdac0af87f90ece 0x55c01b80391b5e 0xcbc64a40138046 0x201c24c8caf026a)) (q (w 0x4e46ae817f0bae 0x55c01b815f0ff2 0x36442483ba826b 0x4d409b812f065e) (w 0x55c01b81391aba 0x201c4688dd6826b 0x16bc1dd85d30cc2 0x9d622e8d5d065e)))) (q (q (q (w 0x4e43b38d5d0de1 0x1792207c45d1b5e 0x12c1dd8291066a 0x6540c98a290cc6) (w 0x211446f86a5070e 0x12646f08dd711da 0x1e242eb8257100e 0x103c09680d302fe)) (q (w 0x1fec09a845d04ea 0x1d9c6ae87e90f0e 0xdac0af87f90272 0xdc01c87c31b5e) (w 0x4d6009802302ae 0x11c410f85ab1009 0xbd414883890bca 0x245442f804b076e))) (q (q (w 0x6540c98a290cc6 0x237c352869d0d3e 0x12646f08dd7108a 0xcbc2d785d3100e) (w 0x1fec22e840f025a 0x1d9c6ae87e90f0e 0x1f0c0af87f90272 0x4d406a8157006e)) (q (w 0x36bc1b580390026 0x175c40340398046 0x2a459381830932 0xe409780d9004e) (w 0x4c09a829d01aa 0x1fe409c87671aba 0xdc6d7836b02be 0x652009c02302ae))))) (q (q (q (q (w 0xe4c1c7403990ba 0x55e0e58012826b 0x20120bfc0cf030d 0x4dc19783530ce6) (w 0xeda0c1cd5d01aa 0x11c448780d51a02 0x1a9433181830862 0xec0e58d5d10de)) (q (w 0x60e6ed876702ae 0x7402382ef157d 0x192c0cb83190636 0x12cc59386a51126) (w 0xddc1308189092a 0x356a13ac3bb076e 0x11c05a814f0bd6 0xc6418d84b3003a))) (q (q (w 0x23bc46881970326 0x9d432c8661108a 0xd4c06c880508ce 0x1fec09b812f065e) (w 0x1f0c6ae87e90f0e 0x84c0e5817306b2 0x1d9c0ab801f0076 0x36bc06a818308ba)) (q (w 0x5ce1d2801e82af 0x4d403680d50309 0x72c009801f02ae 0x23bc146831a8307) (w 0xdae1dd894b0cb2 0x3641b582a51bb5 0x2fd44878431025e 0x36bc3b387c31aba)))) (q (q (q (w 0x1e2406981890f5a 0x55c09a81cb0026 0xdae0b98183003e 0x10ac18581290191) (w 0x233416a836b086e 0x34c0c4818500d6 0x55c09a81830f12 0x34e0e58013003e)) (q (w 0x198c1dd82a104e9 0x1fec19784b30d4a 0x1f0c6ae87e90f0e 0x3643d68daf0ece) (w 0x5cc0098189092a 0x7c0ab81350396 0x60c2188bea8307 0x6240c2806d0f12))) (q (q (w 0x4c00f8157026a 0x35406980370396 0x36e06d818880db 0x34c01b806d01aa) (w 0x4c00f8157026a 0xc0460040138396 0x34e26f85b080db 0x1bcc0abc3371295)) (q (w 0x1d9c3e18d5d0e5a 0x61617785e68307 0x14f213ac49b08f9 0x222216ac1ef0b36) (w 0x1aca177c01f074a 0x218c50a436b843e 0xe1e2d18d5d121e 0x31f411383f909d9)))))) (q (q (q (q (q (w 0xe543c4838f89fe 0xe4e29a85d30722 0xe3e177838f1001 0x1e22207cb7d0985) (w 0xe4c1c7840f0b3e 0x14d400f84c10a4e 0xe3e17788010986 0xe4e1778d9d1001)) (q (w 0x175c5c4843114f5 0x130c26081ed0a6a 0x269429787f8881f 0x234425984950936) (w 0xe5c1dc874b0cc2 0x130c6ae840f06ee 0xe441c9440f853a 0x31f21c9c01f0f12))) (q (q (w 0xbbc4008393081e 0x7c1c782490982 0x4e4685438f8986 0xce460589688727) (w 0xee2207c8071aba 0x357437c86631bba 0x10a40af84908a7b 0x15fc44684990ff2)) (q (w 0x14f42e385c3092a 0x14dc1d0840f100a 0x1304261852b0a32 0x329a1d0c377100e) (w 0x259c207cc8b0866 0x20145e48a4d0d7a 0x2e2c3468a848923 0x257c2b384071116)))) (q (q (q (w 0x25ac22e8659092a 0x302c2d080a1076e 0xe8424885a30672 0x1eb44018d5d06ee) (w 0x201c26084c30972 0x11dc021814e8743 0x342c2b380990966 0x17ec46880eb01ca)) (q (w 0x198468a884512be 0x1d9c61b86590cbe 0x1c346d782a30b12 0x1e1c4368a850026) (w 0x7c1ac8d5d0fd2 0x12e40b987ad1006 0xe3c60587c30672 0x201c6ae8aef0e96))) (q (q (w 0xe3c60587c30672 0xdd41d383928087 0x5cc3d68d5d003e 0x146c4b38bc88133) (w 0x15a416180990492 0x2f1432c884512be 0x12e44018d5d0e1a 0x1f0c0b983a10986)) (q (w 0x10c402840f003e 0xbbc40084c1071e 0x26617788010806 0x23446eb8ba70ff1) (w 0x100c3868bc50cc2 0x2642bf888d08ba 0x10c402840f065e 0x130c17788011aba))))) (q (q (q (q (w 0xe3c40384c1003e 0xe9c61b81828133 0x200427e8b2d06a2 0x26400f84c105de) (w 0x5cc3d6870d0546 0x26402188048133 0x10e17788010806 0x128c3fc8c190e95)) (q (w 0x201204cc4950932 0x129c55b414f8b12 0x2d4c59985b08307 0x17042bf8581100a) (w 0x10c401852b0ab6 0x5cc3d6854d0ffa 0x12cc34e8915100e 0xe3e17788011aba))) (q (q (w 0x1e2427f820509d5 0x35e06880d7119a 0x6342188b5f029d 0x11f45fd813901ae) (w 0xf841f683f90492 0x237c1c785210a46 0x12cc352869b0cc6 0x35740c187f90932)) (q (w 0x100c38680430f86 0x3674403854d0ffa 0x1eb42a587ff003e 0x35e177880102e6) (w 0x53e23e813d1a89 0x237c1f083e90ff2 0x12cc1c7869b0a42 0x201c06b874b0946)))) (q (q (q (w 0x20040218d5d1b3a 0x1eb42a587ff05de 0x53a06bc01f02e6 0x126c259869b11be) (w 0xe3c648414f9aba 0x201c27f849909d6 0x53c3a58397026a 0xf841f483f90ff2)) (q (w 0xbbc4008043003e 0x152c3ff854d0ffa 0x35e06b81730f5a 0x14d41c78099100d) (w 0x152c3ff80d70a42 0x1eb41778801003e 0x2e8a021c04302e6 0xbbc40083950b26))) (q (q (w 0x10a04cc01f0086 0x14d418440d78b26 0x200400f80d70ba6 0x10a42bd40d785de) (w 0x16342818933026b 0xc265d58218829f 0x19e464e438f845a 0xe3c18486bd186e)) (q (w 0x10c17788010af6 0xe943d683a70ece 0x1e241cb874b06ce 0x35c04c801f0722) (w 0xc2427f8c7e8613 0x35c1c887890b26 0x20041d287ad0132 0x26600f804305de))))))) (q (q (q (q (w 0x152c3fe85590ffd 0x153449a40d78a9a 0x171c287847c8613 0x35e06b8042871f) (w 0x198c00985890e19 0x169c1c386e70e96 0x26440387c31aba 0x12f45a3401389e2)) (q (w 0x152c2a687ff0ffa 0x35c1b782d70f12 0x200402180130afe 0x7c1d287ad05de) (w 0x135c05a82d08027 0x18f414282871b12 0x2d649b8d951292 0x11c00e85870561))) (q (q (w 0x65c18c831b0b4e 0x2114477885f0326 0x1bcc05a86590cba 0x1d9c3d680130e5a) (w 0x1e1c3fd83a7074a 0xd643e18d5d0fd2 0x26440380430ac6 0x243c40284f1003e)) (q (w 0x1ffc25e8b0c8027 0x2d62a6854b0ffa 0x13fc3fe817318bd 0xc2400982ef1002) (w 0x4e00f8a5305de 0x35e3ff8173060d 0x10c3fe84bd16a5 0xc1e06b81730026)))) (w 0xc1c25e822709d1 0x35c00980430ffa 0x35e0b987ad0a9a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,139104932995288),(7,15705358495),(8,657604719695413264),(9,128107467423830),(11,16616688727486171559200523809223426057),(15,117660227911766),(16,1425454),(17,14362820694),(20,19109802627393729415829663466138124320),(21,1040450275607961738),(24,128106460790951),(28,2066251526631850197006),(32,1414224301640867890),(33,133055269748822),(39,15089945614031377539106),(42,66497856829283426775498896),(46,129207784038539),(50,1139543212648267893),(54,136904768463029),(55,1139547611231649980),(62,163421989087055435124835434502),(76,139102583701590),(80,37783396492985339107278880),(81,11843327642267988451354),(82,66497856851801424912351377),(86,708186330525489717430808944659),(89,14564114486),(90,73451135836105386572300335),(93,8117553784115227156620),(101,13651113095330942828587),(105,9187577554025263595719),(107,117659959435350),(109,465513817597058846139180286088),(110,9187577560622870315190),(125,6752197464743073595422),(137,963870386419859607),(139,1139544310817202329),(141,1117019163707097209),(142,12618550336945597931607),(154,134156727820466),(165,122407096840672632358789126),(166,9187500967539676381337),(167,9335174031211085840553),(171,16624501051264459453153294),(173,76472675437228434505547921),(176,8855279415932480438384),(178,32040297801453765893636102),(186,12618090910408166268950),(188,6346405127218023997578),(191,66496823744058005826723980),(193,129207314636957),(194,2312442301262406305528384630046738),(197,309515236398254127625273671714),(208,1121530463137489065),(211,10551785325185745502233),(217,193519952322577),(219,1080949682677350433),(220,1139543208487010334),(221,86871888756769),(223,86871620321313),(235,16108044518),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(248,194620672491619),(254,10847144907794660253702),(255,931043344219167655751412285492),(259,1040455772025577647),(262,819750800968704134),(263,1035927981128999046),(264,1035927981531652230),(268,128657222451247),(272,1040451924875460755),(274,125732122414916735919767560),(279,1441218405239021600),(280,224307486441571),(281,101714490368134),(289,10994736874783114616842),(290,10994736881380184383498),(293,133606770196510),(295,1058470170803527819),(296,837765199746654346),(297,8634112172070593200299),(298,1053944578930204810),(301,2332739577330310856679650824142879),(305,1116992773615460380),(307,27808651550416138681237526),(311,130304208887976),(314,1558295503815548954),(315,5111711970866114490478215791067284),(317,71636972226331059042861204),(318,71333560125763489681875089),(328,117570471175457090184601610),(330,1558295504352665629),(344,282270278373146871828672757766),(349,128658296782878),(350,1135043460169924701),(351,1589803657770450970),(352,1080963428250878096),(358,118210788843673),(359,11289920813158069854226),(360,11289920815357093109778),(361,9335147005214604058805),(362,9335174029561348718773),(365,27808651527870649867649038),(367,1094477525801844870),(368,837769598330101906),(369,1089973376620331187),(370,1089971177462849682),(371,1089973376486105234),(372,1020159311048953521966351319072),(375,117659958911062),(378,14020966716625668972576),(400,102266997989527),(401,5903674262249538740366),(402,12618090910408166268998),(403,193522167373856),(405,3394610777814538207261),(409,123617129618052973334986786),(413,11437526317883373985814),(415,1441184319908610073),(420,1040455771153162409),(421,6752269527285920596103),(422,76473745659174320600719474),(436,1121528813870399703),(437,2271889873848535090615370587144226),(438,1139547611097555176),(448,3514711),(449,3247018787734728949785),(455,940939006552453628518105317402),(473,1139547609419415733),(482,851282596369686674),(483,1805998431257821250),(485,1468229558448218118),(495,15532626932808100134920),(497,1044962122311000233),(499,32039338462682140754927626),(507,75264598474127207283736750),(511,71032730726999372837544074),(518,1522266157846519826),(519,136905372786872),(520,1522279352254488594),(545,68725382774813),(557,1139547611298889960),(590,4612095886679368613917),(599,37783396492985339040170016),(603,4464634533977927385120),(605,1090000867430719627),(607,15705358563),(608,16242229475),(609,16242262243),(615,126039482375444899532595231),(619,16926990841650492131713038),(625,130305752514731),(633,299613227610198499584645627938),(634,544999333566283808),(635,544750443145480824945900683408),(637,13282160193960348811304),(642,1121530463741853912),(643,9150670557827942449320),(654,1121498023584948377),(658,139104396075225),(663,16443597019),(665,13429734148749316948012),(671,9298244509318241452204),(679,1121523315305160857),(681,4612231017211802386520),(693,13651113095329869389874),(695,6973711533059362496566),(696,117570471193471488694116358),(697,213862125977699),(698,562982392370028573),(705,93696068076206599713513494),(706,1540278906819895321),(708,11806461172968749006865),(709,4125806661722910743014263376384913609589063714),(712,1121529912375025817),(734,1058470170803429515),(735,1053968766440915078),(738,1711436585662898236),(740,9335174030106943537182),(741,86441553675605619815735313),(742,247724370334834713),(743,270246216292581401),(748,1670883296013762582),(750,139104530301147),(751,14351864145614343323654),(752,14499438098204019736582),(753,131951865159708),(754,14315123789751604543522),(755,2312442300355490579888528234397714),(756,14942159955973048975366),(757,15089733908562725388294),(758,15089887040847405711394),(759,3449143),(760,11621863147636018077725),(761,28790456352),(762,3547451),(763,37782916774058281973399612),(764,837756402579759239),(766,3547409),(769,3449113),(770,3514649),(771,3547417),(772,136354877866031),(773,3416349),(774,1139543212648005789),(775,1585386374235381792),(779,3514655),(780,116009685147786),(781,2271877479334687806636249575604240),(782,1035945572442398854),(783,14794739135668052885538),(784,1783487032204247086),(785,1765472633694765102),(786,12618482721376321060879),(787,3186983),(788,127007150432391),(790,3187043),(791,2150183021712667094620374800023562),(793,3350827),(794,3383599),(795,3481903),(796,1139547611030405336),(797,950361788171845811),(798,3186995),(800,10551929453568162258958),(801,8966176068551625236614),(803,16926990828139693249576974),(805,3547447),(806,1418702609883824188),(807,3416379),(810,14020088512500852293692),(811,80273610948675),(817,3547457),(818,129206173704365),(819,9335174031210683621558),(820,3219811),(821,1824012829767303234),(822,1837523628649414722),(823,3252579),(825,544997683224838176),(826,3318099),(827,37783396492987540009615392),(829,3187027),(831,711649014735487006),(833,1414199006430904362),(835,37783175023970065347510294),(836,1117024664487215302),(838,9003002018649632645273),(839,27808651527885493341773846),(841,9187564046525453263064),(842,3514715),(844,1035908187906162790),(848,207261968826400),(849,1089951383434608754),(851,1080944184179867760),(852,1139547611097399454),(853,1116972981198831736),(856,118761685704839),(860,37783174879837282938126358),(861,277331515939561726010775109666),(864,1053922586415644778),(865,391851652568793113),(866,126456051933238),(867,1139547611097047197),(868,16108044462),(869,6973711533054328791094),(870,120960977658010),(871,3416435),(872,3449203),(877,11585118278274758623261),(880,127008090284242),(881,1418702609883955260),(884,98968060395688),(885,1441184320109936669),(887,414381198463688735),(888,680091924392304666),(889,963870386419859479),(890,139104932954331),(891,52174511276858908223245567086349860904),(893,4464580488581496635424),(897,131957100085276),(898,4612095894375950057504),(913,139104530129074),(928,136355146301543),(929,6715331001493094449206),(942,7490215850328657715346),(943,34760011924705551143452694),(956,63475320946320323218677814),(957,120410080518298),(959,819735405792378934),(961,837749804301860922),(962,1950089428668399638),(966,981864992377716826),(968,3357703786014794047517),(970,16309305565),(972,16309305522),(974,127008761110663),(976,1292583126337929242),(978,1134987379708313724),(980,133605830647955),(983,136351656902713),(984,9150404803113427607606),(985,562999985160192032),(986,1094503917571096746),(987,131953609588783),(989,1053962172860842122),(990,14020088505352482938909),(1003,963872582959571002),(1056,131953073455153),(1057,16108011694),(1058,3383583),(1059,2629919),(1060,1445673074652561430),(1061,1117019161626460249),(1062,8929012341884159344754),(1063,157783945510944),(1064,1117024659184681049),(1065,10551947470165694996502),(1066,1589821252104241226),(1067,86447346669393529881427990),(1068,6420237140058287759494),(1069,14429634695),(1071,3449209),(1072,3394610785512663367712),(1074,1094503917638443206),(1075,37782916774041237999452192),(1076,28790423584),(1077,128655075188790),(1078,544999332492279840),(1079,23623041055),(1080,126454441320478),(1081,8486484160886587252763),(1082,2892063),(1083,1589788262728384526),(1084,3088695),(1085,66526627987481),(1086,3383611),(1087,120906233110589794748743762),(1088,10201727009),(1089,1139544862251368668),(1090,27506309415048039130251290),(1091,837771247731761298),(1093,129207382008018),(1094,1121530463808970968),(1095,136354877866097),(1096,136355549855864),(1097,3547423),(1098,17833426870879088896253966),(1099,1080983767806247005),(1100,11179118752074287013902),(1101,136905506963666),(1102,86441553801713007995387935),(1103,10551947485560669921311),(1104,1080949679992578107),(1105,131956831895610),(1106,1040450275608043655),(1107,188022327369750),(1108,10551947470165694996494),(1109,1288079525166702606),(1110,131957100331066),(1111,896295497529737232),(1112,282280554095039643588122443794),(1113,1396182408629731366),(1114,1441220604195176496),(1115,1288059732078305294),(1116,126456051449903),(1117,139104596893867),(1118,2629947),(1119,1445688469694595114),(1120,4611951761595084128287),(1121,1121523864993988761),(1122,1139547611231568050),(1123,1139543212648317130),(1124,270241818246037521),(1125,128655074705455),(1127,13688047119174080364604),(1128,3514721),(1129,2892097),(1130,21542699040),(1131,19260997664),(1132,3121473),(1133,123615100291544634567647238),(1134,132506990280809),(1135,3383643),(1136,1058470171944501387),(1137,2842939),(1138,2580767),(1139,707150362641645626),(1140,136349643120727),(1141,50581494693917),(1142,414379548256632864),(1143,3383607),(1144,36574286156372784414244886),(1145,4464634531777025081376),(1146,203963433877536),(1147,2629943),(1148,1445686270402805782),(1149,131957100593242),(1150,2810167),(1151,1292563883072208918),(1152,3449175),(1153,1292580927314640918),(1154,26599578080260235488083990),(1155,3383639),(1156,3088727),(1157,2547999),(1158,7896026205551691227270),(1160,1117010367546597430),(1161,2892119),(1162,3416445),(1163,1121530462063755417),(1164,1747451636102004802),(1165,990912324880752787),(1166,1139547611231617208),(1167,1035923581605855366),(1168,1094495670428213395),(1169,128655075688502),(1170,1139547611231699122),(1171,1094504467595583658),(1172,74959267578856266007511130),(1173,3416411),(1174,2842967),(1175,124807925784691),(1176,12765664863547799822362),(1177,1139547611231748312),(1179,1441220608355901472),(1180,1085494517078286505),(1181,120960977617035),(1182,128653464576030),(1183,131957100101662),(1184,8486484121853924925523),(1185,138548934582331),(1186,1035930179346415677),(1187,1089973374874959933),(1188,14315123789751940145186),(1189,2066251526631850164238),(1190,4612095878432226017311),(1191,14429659283),(1192,1441218403963764753),(1193,8486340030308973068315),(1194,15089999657227509891106),(1195,122407096840658888262115334),(1196,3121495),(1197,1441182670238515217),(1198,287236849089221411937397956634),(1199,3383667),(1200,3039553),(1201,75264524642054433703165984),(1202,136351858475181),(1204,4612208495361817772064),(1205,4612208486565724749856),(1206,2842935),(1207,3039543),(1208,118211057139847),(1209,76168082285615803082866714),(1210,2028404384168011861222355525255174),(1211,1693488165703065656),(1212,1693419988129865753),(1213,9298275992726473170974),(1214,1058470171944370350),(1215,1117021357562339383),(1216,11843201539279130345503),(1217,13651153631026661179442),(1218,571996609764109550677930729494),(1219,1035945575596540038),(1220,175934544478240),(1221,136349642858551),(1222,1445688469694529562),(1223,9150639005139001606187),(1224,409875948562153501),(1225,127558852329607),(1226,1121529914053157080),(1227,129207784136843),(1228,129207314727054),(1229,1441182120080048145),(1230,1139543212648317098),(1231,1666466560019808306),(1232,139104932561053),(1233,139102985822269),(1234,1139544862318485724),(1235,13651108582383788974135),(1236,139102919475402),(1237,1425511),(1238,127558852468871),(1239,139100838338653),(1240,139104060407989),(1241,11585073225236054728730),(1242,15906717873),(1243,139104664518844),(1244,1425515),(1245,26296202859679909463449626),(1246,32039338462675541940060166),(1247,129207314825370),(1248,1040455769877454919),(1249,128658296979510),(1250,127008022683795),(1251,131951059410991),(1252,1094495120404332698),(1253,127008023068814),(1254,819754099772031030),(1255,121510464995478),(1256,15503909014),(1257,13651613000388079149138),(1258,111063963263111),(1259,3357703783266283421725),(1260,13872496542762007986201),(1261,1693488158186733624),(1262,111063963394207),(1263,2028404386284037923462673126735878),(1264,139104059367485),(1265,16980476121),(1266,126458468425818),(1267,16309305561),(1268,108862054187147),(1269,139102986346675),(1270,1094495120471548054),(1271,118210788794503),(1272,133606166692055),(1273,133605831172250),(1274,136905573990569),(1275,23019061279),(1276,14020088509751536091179),(1277,284753715345052498618726211606),(1278,32039965651974048064815110),(1279,409875946682949654),(1280,1040450275607920774),(1281,10551929440923711389721),(1282,940929335145937252125610827802),(1283,27808651491856696322809878),(1284,37781108803954884980383758),(1285,1099011915513651410),(1286,1292566082363932698),(1287,139104597278893),(1288,11585037204685372932122),(1289,1139547611231781084),(1291,76171071432868347151483015),(1292,111063963394187),(1293,23019061280),(1294,396364600662294550),(1295,396334361475235862),(1296,396334361475235854),(1297,10551803340134145040406),(1298,12765561280206010277919),(1299,127008023134358),(1300,1558314196654440474),(1301,3394610785512126373919),(1302,3394610785512663023642),(1303,35063091961364546388115530),(1304,4612095863587745251350),(1305,133606435250393),(1306,120960977551507),(1307,470969905621178990970151087914569603039238),(1308,1139544860908757149),(1309,1396214294534086678),(1310,138553901154351),(1311,16926990841650492131721238),(1312,1589839395187032124),(1313,76473560930495114746503316),(1314,26599578134303431016497166),(1315,601707171482019217629267410998),(1316,15237406969485557424159),(1317,1085494518957400233),(1318,1121528813870096557),(1319,7160294778276284340555670570369083),(1320,66496823744058005491155082),(1321,1531950),(1322,8707921672960638042284),(1323,1089970077414260850),(1324,972895731106373811),(1325,139102919475354),(1326,10551929453568162258970),(1327,986407629500235915),(1328,136904768725208),(1329,136904768422041),(1330,5050894460773731803735194545209366),(1331,972895730300936330),(1332,111063963263115),(1333,27649605664),(1334,1094495120471548039),(1335,111063963197575),(1336,118211594502279),(1337,1711502556964552764),(1338,1121529911972389045),(1339,66196141802109452939427862),(1340,1094495119531794579),(1342,136903694901432),(1343,1121523314097250473),(1344,1121523315976364201),(1345,1121529913046130869),(1347,711652312129151006),(1348,9150670557827942441133),(1349,986406529988247702),(1350,12765561280205473407007),(1351,127008761045127),(1352,1292583676697788442),(1353,1532017),(1354,11437373169657520209951),(1355,2213875027614258954266),(1356,2029358041783033077782),(1357,136905573728409),(1358,14698373259),(1359,284744042757759830836367278102),(1360,98416425255046),(1361,1139544860908806301),(1362,120410684866714),(1363,1135039063265132746),(1364,14698496154),(1365,8966135548799832473746),(1366,1666466567536140370),(1367,1094498968963571890),(1368,103674724075314193145200672),(1369,13651113095330674655303),(1370,73450582456316567458594962),(1372,8523413684433464967302),(1373,931039717331005828323848421453),(1374,119856968712225),(1376,1441184319573041169),(1377,1139547611030438108),(1378,120960977551387),(1379,75264598474127207284015278),(1380,1135039063265132763),(1381,10552235715936553009183),(1382,104580053358429218768371735),(1383,940931153109909574209830871072),(1384,1139543212648267957),(1385,3039579),(1386,414379548256632861),(1387,65288783368158364753354897),(1388,73148683042790293212610695),(1389,127558852821031),(1390,7969943800529709899926),(1391,931039717331005828323848421448),(1392,87418892345390),(1393,972895731106177177),(1394,136905574031544),(1395,127008023134231),(1396,1666456664415027250),(1397,1558357077675171922),(1398,4612095878431219376150),(1400,1878051077896093722),(1401,968361341193633816),(1402,23624130592),(1403,118761685925911),(1404,127008761372838),(1405,8523413693779313803398),(1406,1094504467595583690),(1407,139104530219223),(1408,1044962120432017577),(1409,1139544311555596466),(1410,131957100298294),(1411,129207784661162),(1412,139104529907869),(1413,111829918476942290041921591),(1414,1085496717980688557),(1415,34154183757651457591156758),(1416,11437499272096421175334),(1417,9298240006262598221958),(1418,4612208486567603830816),(1419,623997044324487282064853745838),(1420,4464526444836212375584),(1421,1499182),(1422,14905428604010761609222),(1423,11806479189566281744401),(1424,963870386017198219),(1425,414379548189523997),(1426,1040450275608019079),(1427,414348759984717846),(1428,139104530161818),(1429,1121528813870399654),(1430,16712007864),(1431,63475173277808086433841299),(1432,777500098112323837167787278395),(1434,1540347076943732806),(1435,1860102650487038022),(1436,1666456664482406482),(1437,1441182670238515215),(1438,9335174031210683580598),(1439,12617969311018801094687),(1440,98967590625448),(1441,8855274911783164182555),(1442,37783396492987537861902365),(1444,837768498281513018),(1445,810742502202261534),(1446,139104060416188),(1447,563009333223718944),(1448,563009331008897053),(1449,8560329705972183711912),(1450,23624097824),(1451,136901546647641),(1452,238056682946592),(1453,1121528813870317779),(1454,1040432129505370247),(1456,136905372786909),(1457,1094503917571063974),(1458,26297162157915291007500302),(1459,1441220604195176480),(1460,1094503917638443174),(1461,1441220604195110944),(1462,9187564043226314375342),(1463,1139547610493149365),(1464,1139539913106481325),(1465,284752505349182113926925770778),(1466,25569230880),(1467,1139543211641249949),(1468,1139539913106366621),(1469,27506087995559712257204238),(1471,9335169526511208620205),(1472,1139539913509134509),(1473,1139539913509036205),(1474,15827824379233628250182),(1475,117269494126185788209430562),(1476,9335169527061367193780),(1477,138553096110173),(1478,1094498968963309715),(1479,75264524642054433703157792),(1480,1116978479696125980),(1481,21542666272),(1482,12416606363),(1483,10604380193),(1484,1117012564556595289),(1485,1121530462130856089),(1486,120410079993883),(1487,981886983817895994),(1488,53199119357155448965939336),(1489,1139544862318100653),(1490,139104597410009),(1491,15772377305),(1492,11584893080700599877643),(1494,127558852821207),(1495,188574633517144),(1496,37783396492986990253768736),(1497,136903694680245),(1498,1139547611231781052),(1499,65289927304997659861041304),(1500,111063963148427),(1501,8892141388779454971934),(1502,126455515430942),(1503,80274080784430),(1504,112443752373287390525800530),(1505,1085496717980590253),(1507,16980476092),(1508,1121528814205984944),(1509,1135026963468754974),(1510,119856431841313),(1511,50581561868320),(1512,139104932790441),(1513,128653464035358),(1514,1139544862318485692),(1515,136353804386393),(1516,133605830877365),(1517,1121523315976298665),(1518,1053959970750283865),(1519,131951998918686),(1520,1089954680358510679),(1521,139104060145757),(1522,1058472916629209118),(1523,34760233285634986286137366),(1524,65288672696703320975310984),(1526,139102986404021),(1527,1080994217462300853),(1529,16980320444),(1531,120406858768467),(1532,716156463526002742),(1534,15772377242),(1535,1121530462130839705),(1537,96217066496030),(1538,9298240006267967209642),(1539,1116991675178483832),(1540,1058472370631721099),(1542,8892389116999019921579),(1543,13651113095330339184727),(1544,9335169527061702738093),(1545,124806650757288),(1546,98967590600871),(1547,9150404784419448447030),(1549,85222285762590),(1550,7932924197298468274200),(1551,1544798451580813362),(1552,1094501713648107550),(1553,1040418382992457758),(1554,11437499272096421175318),(1555,1053941280395296874),(1556,1139547609419391129),(1557,15705358383),(1558,981870484633411611),(1559,75264524642109965081100456),(1560,1139547611231748280),(1561,86446239720617418101612566),(1562,711654509138894875),(1564,7896044219949998620695),(1565,69518842685763405895426071),(1566,1035926881885814886),(1567,1094495120403939478),(1568,1441184869261770769),(1569,11437373169657520111647),(1570,1139544311555645621),(1571,1441184869798633497),(1572,1121528813870055577),(1573,968367938397724810),(1574,2066247023032222793745),(1575,837769598330101899),(1576,9298244509318174343337),(1577,1139541008456212510),(1578,1116992772810154000),(1579,6936696433977169379421),(1580,96723215973965194959642656),(1581,10551749296938616537105),(1582,12765664862997775466522),(1584,1135026962529230864),(1585,15053106169082238533698),(1586,14942425704639981224002),(1587,1135039057962598461),(1588,136904768684089),(1589,1085494518957334697),(1590,56825306493165181198278795),(1591,10588701346725672255514),(1592,4464526444836212367392),(1593,128652524994593),(1594,41875732783973081707533576202543693854),(1595,5111783787106089075626652821880862),(1596,193522435842080),(1597,129207382007955),(1598,9335137998015349260457),(1600,18136064199188363872485390),(1601,711631420401696798),(1602,21140045856),(1603,126454440779806),(1604,2213875027063832002575),(1605,1121530463808970936),(1606,129207314825373),(1607,2213875027063832043546),(1609,10588696836527968460826),(1610,50581293367328),(1611,1139543209493766301),(1612,14698496027),(1613,11585541677662693974058),(1615,1058466323049455763),(1617,133606435250354),(1618,1139547611231355033),(1619,1121528813870317752),(1620,8043744286519219970071),(1621,26296202859678810354483231),(1622,3209985700644386029599),(1623,680094123415560218),(1624,133606770761902),(1625,8707655931444491026493),(1626,6863008500583537827867),(1627,139104932790456),(1628,55617266144289887205113992),(1629,76472675473257231524511897),(1630,10470162465),(1631,626446022704158281875865084041),(1632,1693419987324821559),(1633,995383488847986824),(1634,8117414157133615931532),(1635,1080962878159519856),(1636,111829881506892948957519927),(1637,9298244509318241558704),(1638,1135035763588415581),(1639,9003105606937009922230),(1640,1121528813870047385),(1641,5801348568476083368658189708288032),(1642,50029859676174),(1643,1288061931101593622),(1644,65288156192370657376403591),(1645,133602743779496),(1646,131951596797985),(1647,10604445729),(1648,981883686357368922),(1649,1116994972370542650),(1650,1094503917571096749),(1651,1135043455740772441),(1652,1135043456009175133),(1653,1135024764043100249),(1654,1035911484024758359),(1655,8670987648568281907338),(1656,9335174031206992150696),(1657,76473450479738993235148974),(1658,119857371365409),(1659,9298140900131283918875),(1660,708167595791243854139286085654),(1661,1022435325195247754),(1662,1117024664487215319),(1663,129205905006731),(1665,134705678319831),(1666,127008090284182),(1667,8929061863884383838235),(1668,1040455773166362759),(1670,8670987639219748421766),(1671,7969943800529240113288),(1672,1080981568514555993),(1673,963872585039945786),(1674,252227419736555537),(1675,188030850195478),(1676,8486484144393913065499),(1677,138554170458236),(1678,133056612319346),(1679,1135024762164027481),(1680,128658297012282),(1681,128658296766492),(1682,128658297274458),(1683,8633724803119682150415),(1684,1094495670428688586),(1685,11584825526706189361181),(1686,11585118260681968443421),(1687,129207314726927),(1688,128653464518689),(1689,129207313866835),(1690,1117024663345430617),(1691,1117010367815032890),(1692,1117012562409136157),(1693,981871590654828571),(1694,1121523315237798022),(1695,1080990364205138054),(1696,6752071330962855952415),(1697,120410080518283),(1699,56825306493165181198278796),(1700,10604478497),(1701,1139531116342124698),(1702,126454441230369),(1703,126454441320481),(1704,455612715245090992391564951686),(1705,711649014735487009),(1706,16108011703),(1707,66497856869826268782346380),(1708,15705358510),(1710,14362001441),(1711,1089988765688938585),(1712,15705358519),(1713,126456319918127),(1714,128653061382168),(1715,626472622208528154501192302766),(1716,16980475965),(1717,37783396492986990253793312),(1718,133600461799558),(1719,309521584070553927758702182429),(1720,139104597270716),(1721,27918041120),(1722,1035908187906162735),(1723,129207314366603),(1724,37783396492987540009607200),(1725,65288783368158364753363089),(1726,1414162721406165018),(1727,75264524651112766155096154),(1728,86749393237969451354644511),(1729,75264635376620353927921863),(1730,1302574),(1731,73450582442805770187129014),(1732,16926990787607296603275286),(1733,117270269065076169429549090),(1734,2176968019871126495254),(1735,131957099724847),(1736,16108044335),(1737,94906506713487256108621874),(1738,11807033199947459985440),(1739,131951865233441),(1740,136350046027809),(1741,100066161770529),(1742,139104396075196),(1743,1072108970797892674968132771862),(1744,9187568546825471975627),(1745,130875518222230543722283040),(1746,66496823744058005491163275),(1747,1855551769913196576),(1748,9187582063668513538162),(1749,10551803340134145040398),(1750,963857191877664907),(1752,396347556688560145),(1753,9187564045425672847533),(1754,8702116857266583530309303027286022),(1755,133057014022191),(1756,133052585091186),(1757,16241279009),(1758,133057014513778),(1759,133056342933617),(1760,66496823753066854013345931),(1761,133056611369007),(1762,1139544860908789941),(1763,1139547609688113333),(1764,9335137963375833579550),(1765,1121530462130905259),(1766,284753715308032908034016804895),(1767,11621840609843316252698),(1768,1558366973212639306),(1769,11437499272096353927190),(1770,76473450479735696512442566),(1771,1585335794418778144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7bc5a984bd0a7d 0x328c10c417383da 0x10c05a801e8433 0x14a205ac2ef1002) (w 0x12f450b83f90c86 0x86405a853f10ca 0x1ff40b98561003e 0x4c06b827f0a9a)) (q (w 0xbbc40080430132 0x4c1d287ac8027 0x128c33b4013803e 0x10dc2bd401f9222) (w 0x26602d8aa88087 0xd8c29582390a4d 0x19b205ac3850f7a 0x118c25a40d788be))) (q (q (w 0x12d4489817482e7 0x1b143e6421988c6 0x9d609f8274844f 0x1f2a177cad10fa5) (w 0xbdc4ba43078a92 0x47c10e801504c2 0x65c09083bb015a 0xa9c1558d8a802b)) (q (w 0x1232056c3b9076e 0x1baa10ec4890eba 0xe5466342618352 0x541db42f78722) (w 0xc2642483b6802b 0xdbe083810d0d4d 0x1da21c3c5451015 0xe4e192844b1952)))) (q (q (q (w 0x1f821d0c3390fc9 0xd7a23bc80f0292 0x1246327891513f2 0x13ae0f5853b0a0d) (w 0x3092283c8e51a59 0x38c225850f91fa 0x1566292800c8a7b 0x11fc22e84070dc1)) (q (w 0x204434b81490ce6 0x147c06c83e91b3e 0x272c4e884c307c2 0xce42a2882719fa) (w 0x1f3c0448dbb1076 0x1dcc1d287e30752 0x11fa2d0c551075a 0x1844370892b080e))) (q (q (w 0x2044429814908d6 0x27441f08da101b2 0x1f8c0448dbb1396 0x16be1d68773074a) (w 0x17ee42981491599 0x16862d085af1b7d 0x16842d7c4031069 0x190e208844c8b43)) (q (w 0x36f232fc5990879 0x2b8c39c4679875a 0x23cc23084691006 0x175c2bf8377085a) (w 0x1f3c19c8dbb134a 0x19f633c85350756 0x23445718d5f0961 0x1bac43d86610e72))))) (q (q (q (q (w 0x12ac2158755128e 0xce41d387e31b76 0x19f424a83ab0f9e 0x19f61d680211b86) (w 0x554359c3e90ef5 0x12643aa88110d7b 0x36ec25946c58946 0x152c468882f0d8a)) (q (w 0x19f441e8b670cc2 0x1f8c1d680211b76 0xeac3e78339074e 0x1c366e180208cfb) (w 0x26946d1472d875a 0x21b425a857f0d4a 0x1f8c6dd845d0862 0xeac3e78339074e))) (q (q (w 0x19e6396867d0cf2 0x34413834d105d 0x258a1a6c54d0a96 0x152c413882f0d8a) (w 0x36ec41e837f0a9a 0xe9c3f183ad0042 0x841a686791076 0x36dc33c883b075a)) (q (w 0x20f21a6c3ad0042 0x1f8c4a3837f0956 0x19f64e888028cf3 0x36ec429889d01b2) (w 0xaa362c34d0ee6 0xf344e58a190862 0x200c64c8a5c8057 0x1b1440883e90056)))) (q (q (q (w 0x209c42283a90f9e 0x151432c87b9105e 0x19e41dc85470a86 0x1f8c1a687731b76) (w 0x19e648181928057 0x100409c84070792 0x20ba396c48f0912 0x1cb43a5c3e90a86)) (q (w 0x36ec1d487cf01de 0x823aec34d0ee6 0xac3ae87878a8e 0x1a8c3a58a348ebb) (w 0x151c3dc808d0122 0x21323a5c02b0eba 0xf3451a89cb1432 0x1ee4417882707d2))) (q (q (w 0x200c2a385430a8a 0x295a3a5c02b0e96 0x2de42388c290a9e 0xce44a387391076) (w 0xeec1dc883d066e 0x1b14422865916d6 0x20bc41383a90f9e 0x151c2a185450f72)) (q (w 0x1d2c40887e31b76 0xde40f1402b8056 0x5245fe88108e97 0x1d761a687730272) (w 0x36ec1f48af50e59 0x168440180ef0112 0xd343b983a90f9e 0x1d5406a865e8e5b)))))) (q (q (q (q (q (w 0x20ec41e84070cbf 0x125424d845d17c2 0x21bc6608aed089a 0x36ec20083c90966) (w 0x168440180ef0112 0xd343b983a90f9e 0x20ec32f883c8f13 0x2bb413a845d17c2)) (q (w 0x3bc6dd886f1982 0x211434d861310be 0xd343b98a8d092a 0x11fc20386111256) (w 0x1cb4408878907c2 0x24ac42f89010d36 0x29743088613108a 0x20bc2d088030eba))) (q (q (w 0xea43e785430aae 0xa9415787b90e2e 0xd343b98dbb0056 0x9d62d7802b8fc6) (w 0xce439c8c491075 0x19f22abc32f066e 0x252a2d0c0d901de 0x36ec68e85a10aae)) (q (w 0x20ea2d7c34d0ee6 0x1b5c27884fd03fe 0xde40f9861f09d2 0x155c5b383b70636) (w 0x211442f85ef0cb2 0x20742d081970c26 0xd343b98dbb0f36 0x16bc15582a71a3a)))) (q (q (q (w 0xeea2d7c4c3106a 0x200a32fcdbb0aae 0x13bc57c83c90c86 0x1a042ab831b03e6) (w 0x1b140c9814111b6 0x1fcc42288ef120e 0x1dcc2d08dbb0f36 0x36d42f24643869a)) (q (w 0xedc18c83790c92 0x197c153855713be 0x168432186591336 0x16bc03a80731a3a) (w 0x36ec3cd881d0fe6 0x130c41a834d0ee6 0x20bc4dc83a90f9e 0x9d438b802b0fc6))) (q (q (w 0xfa43bd87548b5f 0x65440881390276 0xd343b98dbb1152 0x2892321c659108a) (w 0x104c40885fb13fa 0x1ce42368455080e 0x3bc06f80e51006 0x64c1d480d90f9e)) (q (w 0x1dc039875d0f72 0x211446f864300ea 0x1dcc6dd879b0cb2 0x16f22fdc50b069a) (w 0x253c35185bd87da 0x200c39c84c110b6 0x297406c80df0b42 0xd343b98dbb0326))))) (q (q (q (q (w 0x2e1a2d0c3a90f9e 0x177c39c85cf067e 0xf3c35180ab129e 0x36ec3cd881d0fe6) (w 0x2cb219fc34d0ee6 0x14a4290851d0ab6 0x11841fc883b17c2 0xcfc40180ef0896)) (q (w 0xd343b98bc30b7a 0x184c48083a90f9e 0xcfe1e4875d0b42 0x197c14e8c0d0535) (w 0x1f3c26084e509be 0xcfe19f851d8752 0x156440184611075 0x28a422e883d08a6))) (q (q (w 0xf8423f840710de 0x190e4cc84011022 0x2114495869b067e 0x1f3c4cd85a10c22) (w 0x1dc03987b90752 0xd343b98dbb00ea 0x1dca19fc75d0bf6 0x16863ae834d0c86)) (q (w 0x20f411c837f1901 0x20ec1fc800d0a52 0x3bc225846108ba 0xea43e786131202) (w 0x1a6c2d0851d0792 0x654308892b108a 0x36ec1a687730eba 0xddc6ce883c8c87)))) (q (q (q (w 0x1ce419b85cf16ce 0x200c1e786a3129e 0x168428e85bd0c86 0x24ac2fd83a90f9e) (w 0x654422869b0c22 0x20d413a8717067e 0x1f8c2d7875d0056 0x14766dd834d0ee6)) (q (w 0x20f41bb860d128d 0x14740108b1f18de 0x36ec3ae833f032a 0x16bc2fd834d0ee6) (w 0xac41a82750e2e 0xddc306433f8fc6 0x22541dc883d0eaa 0x36ec01082a3163e))) (q (q (w 0x14763f1834d0ee6 0xfee29a83fb0a4d 0x16d45e185031b51 0x20ec26084710b6e) (w 0xcbc19c85570e72 0x20f41bf8b67188e 0xea414c87cf07f6 0x17ec19f80710a3a)) (q (w 0x36ec13a87170b5e 0x20d43f1834d0ee6 0xd6c1db402b8056 0x9d610a821b062e) (w 0xcfe252852f1349 0x246a1adc3e911c1 0x37c4a543fb817a 0x6b426b451d866e))))))) (q (q (q (q (q (q (w 0xa7463e44d7866e 0x29605380a48aaf 0x316a2d0c5990b65 0xf2450e45af8362) (w 0xee446c85c48bf7 0x190e23186fc8c1b 0x1d3c388838b1191 0x2324388465f9056)) (q (w 0x1c443b467d8eda 0x118c071844a8d03 0x1876002861c8d47 0x1712283c5071445) (w 0xd84362ca250aca 0x1844327892b122a 0x1cb624c88a90292 0x330239cc6631881))) (q (q (w 0x1184258475d90be 0x1eb62098a5a8f13 0x1ef62c984190af5 0x29223e1cd4b1a91) (w 0x3fc07d47cf880e 0x1fe62c6857681f7 0x14723ffc1c71b81 0x74c317451d835a)) (q (w 0xdae263836a83a7 0x46a1c9c43f0725 0x213c0ca411b8b46 0x1122263c0770546) (w 0x118425b462f9562 0xe541c88c129007 0x201e19c8760900b 0x315a413c8710ee1)))) (q (q (q (w 0x20be23f84790272 0x1d1a296c52d16a1 0x1254251848f11ce 0x17c554483b88ea) (w 0xc842bd484980b6 0x33ac24c872e8643 0x10fc25a84b308c6 0x213e2c78d82909b)) (q (w 0x22aa42ec9eb0dd1 0x1f12431c37f1b02 0x622437c72f01be 0xd143f2418984ee) (w 0x313c12842778e52 0x21de4cb817090e3 0xac243dc05b02e1 0x6d43b8488985da))) (q (q (w 0x23364038774912b 0x20da1d0c3a10f7d 0x284a46cc7cd0672 0x2d9a470c06f04f2) (w 0xdfc2e7490f8672 0x1d1c1c587e69237 0x165451c49359286 0x14c43d818c9287)) (q (w 0x219e1bf886690f7 0x9be290826f0a51 0xd924a3c3eb1a85 0x1024165847f11c6) (w 0xc7447e844c92cf 0x27e61d58b9692eb 0x20e44fec5451055 0x28961d68842942b))))) (q (q (q (q (w 0xd941bf82cb1079 0x3bc3b64a2986c6 0x11bc22a4a498f92 0x29ee1598b9694af) (w 0x2a1601b81c9025d 0x2ac606280c31189 0x336c2ca89eb0269 0x13412c81d2826b)) (q (w 0x1dd255bc36106be 0x307255fc71f068a 0xdf46c9410b8216 0xadc5a54acd8e7e) (w 0x151c58d42b78566 0x2b8e1d489b895a3 0x26ca577c7731842 0x178c4a24b2d91c6))) (q (q (w 0xea43e645e386fa 0x2d1e1d28d209667 0x1f6409e8c350e8d 0x2a440c94b5f985a) (w 0x2df62c689f49523 0x193c4d989a31615 0xcdc39749a38d9e 0x2f1665a87c49757)) (q (w 0x31f25f0cb7d19e1 0x6a43a94beb8572 0x119438f4bf18ee2 0x6d44a644658eea) (w 0x2fee1828dc497eb 0x2e9c2bd8b950b69 0xfa4554858f0832 0x2df41808cf0972b)))) (q (q (q (w 0x1ea2600c06f123a 0x26341304c0b897a 0x11b422a498d86fa 0x16d260cc415181b) (w 0x1a9425a4c1d999e 0x30b61d68b969843 0x3002326c64d06c5 0x16345724c0191c2)) (q (w 0x30d611b803c95cb 0x286261bc54d0e21 0x16045854c4187da 0x1a942fa835e989f) (w 0x316e01b8cd898af 0x317e04180f90345 0x2ff420c8c8d0bf1 0x31fe0a4847e8bf3))) (q (q (w 0x75a640c429025d 0x303c3fd4c918806 0x132c2628809103a 0x1fee2308324898b) (w 0x210a607c4610889 0x1dc3b84c9984fe 0xc9c4144c9d8e2a 0x15343994ca18ffa)) (q (w 0x32d61d486c89947 0xb9a667c5470fc1 0x11c42da82ff0b1e 0xd3c07f832d000e) (w 0x10ec2da42ff8746 0xd3c07f84710266 0x26b217fc2ff004a 0x1f843ee8cd989fa)))))) (q (q (q (q (q (w 0x1cda680c5470a9a 0x32c21c1c7710706 0x342e66c879d0752 0x26640428cd90809) (w 0x1e7468584c307a2 0x1467d885a9a17 0x11dc1c14d1d8f3a 0x337a1c1c7711a22)) (q (w 0xe0c0114d438756 0xbfc66f80210a8e 0x34741d183ab0752 0x214a1c1ccd91a16) (w 0x1c6a423cb67108e 0x25344054cd980ee 0x347651e8d0b8eda 0x1ac26a2c54d1a15))) (q (q (w 0x118c6514d5b88d6 0x2c7c4154ca38046 0x153461587110ab2 0x1a9433184031a02) (w 0x846a18ca3096a 0x356c1d182ff0752 0x198c58f42ff8706 0xedc14e8cb29947)) (q (w 0xbfc6aa4cb38776 0xd1c65c42ff8706 0x4bc21880a4868f 0xe0e5d0827101aa) (w 0xe0c00480d50695 0xdc1d58d49068e 0x3fc0d289f9010a 0xd1e2178c808013)))) (q (q (q (w 0xe72004c0091a85 0x26fa1a5c5d5141e 0xb021c1c0c1017a 0x14dc29342c183da) (w 0x8de11b8508873b 0x1a2c483866305d1 0x15562aa8b4e85d3 0x68a021c3c50085)) (q (w 0x2aaa4fcc15300fe 0x2d9a5a7cab908a2 0x304c5954ba191a6 0xb442d4c81982a) (w 0x27c265ccaf915f6 0xc842da49f18862 0xc8620a858f08aa 0x355a680c0df10a5))) (q (q (w 0x27e26a1c2e1078a 0x34c22949f9838e 0x114e34a847881a7 0x20da6abc5431061) (w 0x1d42b84d5b8a86 0xaa6afc1970326 0x14ec2eb402b874a 0xd343b94d81872a)) (q (w 0xd142348db0869b 0xe2c26347738382 0x60c55487550272 0x1ee419f883d07d2) (w 0x360e6dc87171b76 0xdfc6c5c139098d 0xcfc1f4883d1552 0x1c5c6dd8d830fc6))))) (q (q (q (q (w 0x1ee46db87b91b72 0x51c00b47e38e1a 0x26c17a83890162 0x256c1dc8197032a) (w 0x198c44985fd122a 0x126425986a50d3a 0x131a00bc0770546 0x36741bb83971a0e)) (q (w 0x33543aa8017107a 0x1f8c4088547106a 0x36e438b80770e1a 0x1ee440e87f30f36) (w 0xae015834d1b76 0x26e69688e51b55 0x90c29986330d7d 0x11403483e68163))) (q (q (w 0x5ec1b1847d04ba 0x116305864f1256 0x32b2034c3510615 0x244200417b8672) (w 0x9761f48243879e 0x2c2185cb9316d5 0x11f412f805107ea 0x2dac32c88df10ce)) (q (w 0x2c6204825a80a3 0x15ea12fca4d073d 0x220a1a6c4370856 0x100c39b43e7885a) (w 0x14ce1d687250a8e 0x11ea2fecb630055 0x246223dc4ad0882 0x14cc66f460b892e)))) (q (q (q (w 0x10d43ff45339102 0x1afe59e802a8c67 0xb2c588828106bd 0x1c36557802a8503) (w 0x1f32267c4cf0055 0xaa38bc73701c6 0x1254347457d8afa 0x231401547259346)) (q (w 0x7d40fd89de8eab 0x1d063a088288f37 0xe3e4958915071d 0x1aea15bc1b5056d) (w 0xc0402a47b984ca 0xdfc1b040558606 0x165c50543038292 0xb2c1988ab68b2f))) (q (q (w 0x6ac29647e38436 0x14b6493802a8357 0x1dd23f9c3850eed 0x107c0154811950e) (w 0xb9e2b182e6883f 0xaa16bc2d70055 0x165401542d985b2 0x15e62bc802a8b2b)) (q (w 0xaa2bbc5770055 0x12f4015457b8af6 0xb7e16f802a897b 0xb92261c5630985) (w 0x163401542e58ac6 0x164e2c9802a8b1b 0xaa20ac4150055 0x107401544198832)))))))) (q (q (q (q (q (q (q (w 0x109e2b18426883b 0xaa212c4250055 0x158c17144238846 0x163e2c7802a85c7) (w 0x12ea16ec2dd0055 0x272401544bb8ac6 0x13062b184c0903b 0xaa41ac9f30055)) (q (w 0x29d4015483d9426 0x249e4ca802a918b 0xaa4cacaff0055 0x45c015486590ca) (w 0x1e563ca802a822f 0xaa3ccc7990055 0x2b1c01545dd8bba 0x272657e802a9347))) (q (q (w 0xaa4f9cb310055 0x279c0154a1394f2 0x28ce519802a93cf 0xaa490c9210055) (w 0x3740154a75956a 0x29e6594802a81bb 0xaa523ca470055 0x29b40154925924a)) (q (w 0x2a1e2b18c1094db 0xaa557cbb50055 0x158c5c44ab59606 0x2bf6618802a958f) (w 0xaa555caab0055 0x31140154aff987e 0x1be037802a9607 0xaa48ec91d0055)))) (q (q (q (w 0x2a0c01542d385a6 0x199e333802a9507 0xaa1fbc3f70055 0x92c01547b58f6a) (w 0x2ca6658802a8497 0xaa598cce50055 0x2e340154a0b9416 0x1c8e391802a967b)) (q (w 0xaa5b1c5631acd 0x158c56c4b899ada 0x1ea63d4802a95b3 0xaa5c6cd870055) (w 0x293c0154bb59a52 0x304666d802a949f 0xaa3fcc7f90055 0x329401549339266))) (q (q (w 0x53e0a7802a9863 0xaa5b4cb690055 0x213c01547bd8f7a 0x226e44d802a909f) (w 0xaa470c8e10055 0x33c40154ab19562 0x2f865f0802a987f 0x28a24a1c9430055)) (q (w 0x2df40154a298ac6 0x2e565ca802a96fb 0xaa09ac1350055 0x27c4015486390c6) (w 0x2c26584802a93e3 0xaa572cae50055 0x302c0154bd997b2 0x10e021802a9817))))) (q (q (q (q (w 0xaa262c5630989 0x30040154563969e 0xc86190802a969f 0xaa4f6c9ed0055) (w 0x30740154c019832 0x17e62fc802a9833 0xaa1a6c34d0055 0x165c01545918b22)) (q (w 0x165e45087e08057 0x228600580071a79 0x1b6a5a2c3391689 0x23bc61245f18be2) (w 0x118440946db8cb2 0x1b8e371835e983b 0x1d5a622c8b31025 0x10a42444ca5852a))) (q (q (w 0x336e0e087269963 0x33960de84ab0e89 0x20c3a1817f0efd 0x4b2041c09d00fe) (w 0xe6c5fc89cd045a 0x3540c787ff0732 0x2a1204ec0830152 0x1d0c0be818117e6)) (q (w 0x2740358bf90346 0x32ec4e640838106 0xdc01d874302b6 0x33940d28d9b0106) (w 0x2760de87448107 0x1c1a041ccdb0106 0x20e041815b8386 0x10c46cd87ff17f1)))) (q (q (q (w 0x2740d28137025a 0x15ea0bfc09d01aa 0x317c3bf418f8186 0x2fe409780cf02fa) (w 0x27403580b3034a 0x9c41cf417d9b36 0x2a41d38be91a8e 0x366c5fc807f02a6)) (q (w 0x2cc04e8083034a 0x1fe0bf812502fa 0x1fc092c0d5025d 0x1fe04e80b3034a) (w 0xc041ab409f813e 0x19544ac817482fb 0x10dc2da87d10f62 0x129c3e2842b0086))) (q (q (w 0x3cc00987ff092a 0x4a409180fd17f2 0x1d0c0d180d90256 0x6941bb856f1b36) (w 0xdc04e80830fa6 0x10e04f807f0076 0x68c0918c6d17f1 0xdc04e81a50e86)) (q (w 0x366c021809f00fe 0x1bca021ccdb02b6 0x1e9a03fc0d91a0a 0x20e3e68547074a) (w 0x27ac2ea836705c1 0x1f941d08802813b 0x48e29d85dc813f 0x32094c27109d5)))))) (q (q (q (q (q (w 0x16b4006412b8862 0x283c138815b8ac2 0x5fe29d812b0bae 0x48c0bf8129150d) (w 0xce414083b4845b 0x192c3318021131e 0xd5e16585f506be 0x4a1cfc3ad1a91)) (q (w 0x4e44e289b31b9e 0x6e41868a5b043a 0x283c216839f075a 0xe6c1ca8377094a) (w 0x48c0bf8a87045a 0xce44ed8a0e8373 0x26e43738831094a 0xe541bb81b906ae))) (q (q (w 0x9c429d856109e2 0x6e6091817f150e 0x1b842bf8d3711e5 0x283c4f1842d073e) (w 0xe843ef84a51372 0xddc18681b90fca 0x8b429d839b072a 0xcfc091817f150e)) (q (w 0x2c2c4b78c2482ff 0x8b62018cbc8373 0xd5e116839b150d 0xe7e0f78395158d) (w 0xd5c29d85930ba5 0xd5c1cd822c86af 0xed62018b9686af 0x31cc2b7c54b1b09)))) (q (q (q (w 0x174e238800c8b5b 0x8b61ab86c70459 0x30ba1abc5990bb5 0x176e0f58bc9056a) (w 0x1d8a2eec39b192d 0x1d1c3ec87d70f22 0x26e232ac30d0026 0x30ac52946c7856a)) (q (w 0x1e9e3ee8b810e87 0x15340108bc3168d 0x323d3c4c10f4e 0xad4544815b174a) (w 0x56e29d854d0042 0xce441489e30019 0x26cc43e86590dd6 0x56c68c874f06fa))) (q (q (w 0x5fc2ee822d0a76 0x3674261415b8f4e 0x1e9e29d85db149a 0x169c2bf8af50ba1) (w 0x1974330885f11a2 0x13c43f283a1076e 0x4fc40947d78ac2 0x17d44d982630672)) (q (w 0xc345e784b30d4a 0xddc13887d7092a 0x17743d3839f150e 0x14ec116815b02fe) (w 0x1a842d348f3861a 0x19443ae88128d43 0x31124acc9b312ba 0x257c1af856b0512))))) (q (q (q (q (w 0x316432c88ef10fa 0x256469d83ad0042 0x15fc68184030026 0xb2c47989e3141e) (w 0x9c42b084f10fae 0x1e9c543839f06ee 0x5fc29d830d02b6 0x1a820adc5dd045a)) (q (w 0x4ac470439f8672 0xeb42c98a4e8257 0x20c469c89b90966 0xe7c2b5c7571026) (w 0x13c42ee822d02fe 0x2f1c135852d0ac2 0x4ac0ad853b09d6 0x9c45e346a182b6))) (q (q (w 0xe7a350c53b0d42 0x175c3f2827111ba 0x1e9e116853b1b02 0x1f7c1cf86c711b9) (w 0xe545a646c78fca 0x1e9c116853b0d8e 0x282c09446c78d42 0x1b1c2c9842b17aa)) (q (w 0x4ac350815b0f4e 0xe845e7412982b6 0x15aa1cac3950256 0xe54259869f0eba) (w 0x1584278822d092a 0x27c400988bb0a5a 0x2e8c13885dd09d6 0x15fc0bf853b0ba2)))) (q (q (q (w 0x4ac186815b0252 0x4a629d8d6902b6 0x10e409882331985 0x8b61d68d4c8257) (w 0xcdc41485d30e65 0xea43e442718672 0x26246b8427184e2 0x864352880b0cc6)) (q (w 0xea43e480e3096a 0x166421482710ff2 0x11c423587330ffa 0x11744dc822d097e) (w 0x8660eb8823001a 0x14ca116c3ab0085 0x6f43a742718382 0xa6c2718400872b))) (q (q (w 0x2fc57f44398122 0x13ae53a870d0f52 0x291c2b5c0b314d9 0x13ac3ca848d02da) (w 0x2cc4f645d3883e 0x18c2b5877f017a 0x15ae20f8bb5091a 0x2c9c3b045dd8862)) (q (w 0xe0c09c877f02ce 0x10c37084bf137e 0x15ac24a85d3083e 0x17744f680d914da) (w 0x305c35a8ade8ad7 0x1f443e087c718ca 0xbec17145d390be 0x1a861a88b488bbb))))))) (q (q (q (q (q (q (w 0x1ad6588896f1991 0x1b4a363c8cf189d 0x2cb414a475d8be6 0x1f843a987cd0b2e) (w 0x22341828c808f4f 0xad615c82b5194e 0x2af45d586b91029 0x1ea62048584860b)) (q (w 0x1f5e2a185551065 0x2c42467c6ed159d 0x118433948f391de 0x216a4aec33912b3) (w 0x2046a9410d821a 0x300c5de496f972e 0x2aa421349898182 0x17c60d89b91846))) (q (q (w 0x17e01380c10cfe 0x842a38b5b0ee1 0x1c0408587730eea 0x262402f844f0042) (w 0x119202fc0c11806 0x42e33f80fb05fe 0x262407d8c090575 0x1da45e5826688cb)) (q (w 0x266421583e1134a 0xaec200857f09a6 0x1b743b889d90b56 0x1dd455f89070a8a) (w 0xbfc01780270892 0x36b4088871f0216 0x30420380d908ca 0x2bba133c7670eda)))) (q (q (q (w 0x11960608267084e 0x13c422489090b55 0xbfc4d68775157e 0x3646d681110216) (w 0x99c3b380c1080e 0x100423085fa8217 0x334402f8b970eea 0x3642a387710806)) (q (w 0xea401082670ece 0x42c07d846507d6 0x10041f6893c81f7 0x99e04087710217) (w 0x1dc4133805f0215 0x304358867f08a2 0x12ca085c0fb089e 0x1cfc24d826790aa))) (q (q (w 0xf8402c8063030e 0x101c02f81cf0802 0x113c358867f08a2 0x10bc0818cdf0182) (w 0x3ec20987690856 0x35d202fc10b0806 0x10040408bbf1402 0x3ee22786b10182)) (q (w 0x26e44068cd50ea1 0x26945c584b28217 0x73c20281870216 0x3640cb88450d36) (w 0x1c402f80fb0206 0x10ac216842f0826 0x1196029805b1432 0x11940d281870375))))) (q (q (q (q (w 0x10bc07d805b00a6 0xea404a40538856 0x3ec22786b100a6 0x5243d040538802) (w 0x1c3c3848cf9012b 0x30ac1f6869881f7 0x20bc08544658a9a 0x24ac4dc880d039e)) (q (w 0x1dc464861106ee 0x1c4a085c27f0b5e 0x16408584d39372 0x119450083eb07da) (w 0x14c1f0840704fe 0x17c22786b10206 0x214a081c0d90182 0x40c58d4095812a))) (q (q (w 0x40c2018cb48207 0x82081c05307da 0x40c50083a908ca 0x30422786b100a6) (w 0x9c4cc8d6080a7 0x40e02980c10222 0x77c0ed8b070b7d 0x3fe060810301fe)) (q (w 0x1f7468589a51479 0x842a68c2b1086 0x10b421583a30752 0x17f43dd40ff81fe) (w 0x130c20c4103884e 0x42e01384ef1332 0x13bc0ef80270206 0x186402980c101fe)))) (q (q (q (w 0x61a07fc05f036a 0x25bc5cb806b13d2 0x40e6a481a5000a 0x61e02c8063030d) (w 0x40e215842f0205 0x1f643a6823f1af9 0x193c495847f101a 0x8fe6198b5f0c22)) (q (w 0x72c1bb88c901f5 0x8411f8187031a 0xfb402c80630752 0x40c20380d907c2) (w 0x10bc215805f1b5a 0x30402980ff0746 0x8fe4dc880c81f7 0x10022fdc9b90fbd))) (q (q (w 0x84464837710f6 0x2ee450c84d31432 0xddc2a6867c8d63 0x100442c887b0f6a) (w 0x840028bb90d62 0x251433e46b19432 0x20442c87b50a9a 0x286401080050802)) (q (w 0x1f7c64987508f43 0x2d7c3d0882f9372 0x286401086b11866 0x109c21783a301f6) (w 0x3fc08180d90856 0x3ee060805f00a6 0x20c403884611489 0x10a45cd89b90802)))))) (q (q (q (q (q (w 0x40c20380d9085a 0xfac50c805f1b5a 0x3fc07d83a30046 0x2662029c0530182) (w 0x3fc07d80531092 0x3ee1f58aa880a7 0x352433c40ff8906 0x3fc247813902ba)) (q (w 0x8c1f583c9080e 0x844dc8d2681ff 0x3641d180fe8207 0x3fe029845100be) (w 0x30ca241c1cb1b49 0x64c09c84830746 0x1ac61d180228cf3 0x1a2c44981b50cf1))) (q (q (w 0xf2420386b1089a 0x25233cc42f0856 0x240c67c46b187c2 0x101c1d480230042) (w 0xee23d0cb970792 0xe8c3d048499082 0x17c06c80ff0cf2 0x1144060802f0222)) (q (w 0x109c608405f80a6 0x7a40f3845103ca 0x304029802f00be 0x4464dc86c081ff) (w 0x33bc08841e597fa 0x77c1d183a903d3 0x14c017805f01fe 0x4ec4c640538182)))) (q (q (q (w 0x49c35c81890e8a 0x221c6908069065e 0x8e46e585b5172e 0x16c42af829b074a) (w 0xaec6158d1b0042 0xb406c8405001a 0x100424084871332 0xbc013811308e2)) (q (w 0x10bc21680530232 0x9c4cc8c910182 0x14c0608119005e 0x347c41f405f8832) (w 0x26e41d2843880d3 0x328207fc5d1136a 0x15246908b6b11a6 0x94c14d829d1a36))) (q (q (w 0x26d421c41899512 0xbc01683a50312 0x101407f89b9004e 0x12044cc802d085a) (w 0x464013802f0802 0x2e5c02f80530182 0x62650d844881ff 0x10e6418825388c2)) (q (w 0x101c06c8b9701fe 0x9c01789990026 0x17c02980c10232 0x9c01789991922) (w 0x17e02980c10232 0x17a07fca510375 0x464017802d0216 0x294202fc0530182))))) (q (q (q (q (w 0xe1c40744818856 0x12cc23082bc870f 0x2114480869b0892 0x94c42b44878c26) (w 0x147c14d4253890e 0x94c2d88c190abe 0x3641d28401172e 0x94e013802f005a)) (q (w 0x197a07fc1a501fd 0x2bc440544878a9a 0x4e40c9854d0c22 0x49c5cb848714a2) (w 0xf84010842f14fa 0x10ac4d282530802 0x101c0098429085a 0x1014213802d0bfa))) (q (q (w 0x14017802700be 0x30402981130232 0x1184430411381b2 0x20a44158499024f) (w 0x318425944879016 0x2e5c2a684868a3f 0x8420083e10226 0x9c009840704a6)) (q (w 0x10b420289a50852 0x109c01685fd0856 0x30408c802f00be 0x143dd411380a6) (w 0x99a129c027005e 0x9c017840107c2 0xe940b880ff04cf 0x1db45e587691356)))) (q (q (q (w 0x94c2fe89a50226 0xb40028407080a 0x10ac0298119005e 0x17c216842f084e) (w 0x27dc22440ff8182 0x34da129c4610227 0xe940da8113012a 0x17f412580d91086)) (q (w 0xf8400283f1005a 0x100c013802f0802 0x14c08c801301fe 0x10ac2138b4f080e) (w 0x121e060805f0852 0x121c129c2531025 0x100c12580d9169e 0x10a4215842701fe))) (q (q (w 0x14c060801300be 0x2ebc2244487880e 0x20a441584610cf3 0x4c06c82530a8a) (w 0x34d433c883884a7 0x4c06c8253101e 0x17f412584870a0a 0x14203840107e2)) (q (w 0x109c013802f005a 0x3fc2148403085a 0x14c060811900be 0x3fe24c826680bf) (w 0x2c9a129c41500bd 0xcdc35c448796be 0x1d843bb871f0ec6 0x73c5288b8b090e))))))))) (q (q (q (q (q (q (q (q (w 0x6fc06c83a502e2 0x10b44d2810f000a 0x2f2c13341718182 0x2eac62642678ed2) (w 0x55a33cc7c50e1e 0x1f4c38d80770546 0x99c33c80ff0e7a 0x10144d281710042)) (q (w 0x101c06c810f037e 0x10bc060842d00a6 0xaf20abc2530856 0xcbc53e84b30b12) (w 0x1f0400b87d282e3 0x252c0b887c70efa 0x211432c869b0546 0x100200bc077032e))) (q (q (w 0x31841f684b30d02 0xe9401080170022 0x1a6c00b851e82e3 0x1e0a00bccf9108a) (w 0x8462087a515da 0x204a00bc171002e 0x202c4468ab913a6 0x65c308854d0d9e)) (q (w 0x3104200802100e2 0x5c3c6881507da 0x5e202842d080e 0x223455c897b1671) (w 0x153434d876d12be 0x310401084050966 0x101c00b8bcb0cfe 0x26942024017885a)))) (q (q (q (w 0x55c0808b97002e 0x304216805301b2 0x113c22882530856 0x269469f401780be) (w 0xf841bb85f682af 0x148c29483750a56 0x2a4434781390f06 0x1e340ab87a50932)) (q (w 0x19fc0ef8aa11402 0x101c06c81011896 0x113c21580c1085a 0x2a4c3f3415780be) (w 0x36404a80ff1072 0xe9418287d881ff 0x1f1440785470042 0x101c06c826701fe))) (q (q (w 0xf8400b840304a6 0x55c08780270802 0x17c22880c100a6 0x2be428c85d081ff) (w 0x10042a2880b02e3 0x99e0b88638837f 0x215a0dfc1bf101d 0x841d287af0ce6)) (q (w 0x52182c0d90a8e 0x1cdc41b8147067a 0x1f3440d87f10f2e 0x237c23f83050ee2) (w 0x1a6c33188930c0e 0xc1606c84b50d4a 0x10042a281711095 0x10041f0830510a2))))) (q (q (q (q (w 0x3fc1338027037e 0x43c01384030802 0x10b4029840702ae 0x113c228842b0182) (w 0x3fe30c801700be 0x17c07f81011aa5 0x33fc07f8cdf0182 0x104c02f8451002e)) (q (w 0x104c02f401780be 0x55e00b82ba81ff 0x2e5c46686b90eed 0x156c1d287630ba2) (w 0x2bec49f83690806 0x10ac57c84e7005a 0x55c129842d0986 0x114402980d90ec2))) (q (q (w 0x1ae20abc01700be 0x5c604a88130672 0x1f941d0858111e1 0x2543f3417182e2) (w 0x2543df41bf902a 0x2e5c0df81710f8a 0x28641d283e10ba2 0x2bec1b484f10ab6)) (q (w 0x5c620184c309ce 0x6fe69080951a49 0xe9450c83e1172e 0x7cc20181710422) (w 0x25447d417194ce 0x842129c487173e 0x84601683a515f6 0x120c1088d4904a5)))) (q (q (q (w 0x20420083e100c6 0xb40878171080a 0x14c20380d914ce 0x130c060842d02ae) (w 0x1144215842f002e 0x14e07f805f089e 0x6fc0d281871a91 0x3646ac8a1907c2)) (q (w 0x10ac2178157080e 0x14c57c80ff08a2 0x55e00b84c300be 0x55c1f88a6f0b7d) (w 0x2be407f84510182 0x5c261805f00a6 0x130c0298af90e86 0x17c20a801700be))) (q (q (w 0x12d44898446802f 0x2204321818880a7 0x220202fc4070806 0xeac00b40ff8806) (w 0x5c61d68ab882af 0x4240dfc3ad15f5 0x622108c157002e 0x101c06c801317ae)) (q (w 0x6345c8425382ae 0x12cc1bb8b990936 0x196434d83b7096a 0xc642328ae084cf) (w 0x18c02c826711de 0x10bc215841307e2 0x30406c84c30422 0x105400b82530212)))))) (q (q (q (q (q (w 0x2234007421184a6 0x5c1088429085a 0x1ec400687d28423 0x234423c84b50932) (w 0x256c6c242678d2a 0x1c1c1338661060b 0x1dfc1f587c50806 0x3042038109089e)) (q (w 0x99e1f08157002e 0x99c00984630311 0x101c06c82110e4e 0x10a453e418982ae) (w 0x55c0c4832f0f5e 0xcbc53e87ae8313 0x21343528663060a 0x10ac216805f134a))) (q (q (w 0x55c00b80d90026 0x17e0c483e90852 0x2804108c3ad123d 0xfb4214805f0212) (w 0x17e00b80c10312 0x1a6401081f9161d 0x280457983ad0efe 0x55c06080d90d4e)) (q (w 0x62622780170212 0x6fc26183ad1651 0x5c084815703ae 0x62602f818907da) (w 0xbc016810b07e1 0x3040ab81151642 0x6fe02f81d70312 0x17f4216850504a5)))) (q (q (q (w 0x6fc1f48429084e 0x62408a802d005e 0x17e0ab80c100be 0xfa41f684271711) (w 0x17c07e80f90182 0x126c0934115802e 0x26e440687511062 0x12fc44686c8824f)) (q (w 0x66c0c381271832 0x10bc21683a7075a 0x101c214842707e2 0x10ac0ab801307c2) (w 0x30400b805f01fa 0xeb40884127822a 0x3e408a812707d6 0x17e00b80c100be))) (q (q (w 0x44600b819f1551 0x2ae208ac05f1551 0x49e0ab8401004e 0x5c0ce805f0801) (w 0x77c0f44189822a 0x59c0c4802f075a 0x5c060811502d2 0x26e44938438822b)) (q (w 0x101c06c83ad0d92 0x109c0098429002e 0x1144060811507aa 0x2fba0b4c157005e) (w 0xf140f68b530ab6 0x9343cc824f05c2 0x1ed425e89c903b6 0x109c1ea81690313))))) (q (q (q (q (w 0x304228802f0856 0x45608a805f02ae 0x1004013808b03bd 0x4544ee80c1024e) (w 0x35d2013c01700be 0x4544ee80210182 0x9e013801700be 0x5c02f811514d1)) (q (w 0x49c4ea8026824f 0x9e08a805f002e 0x5c02fc3ad1355 0x77c2138798822b) (w 0x1a6457d819f03ca 0x5c1d68157022a 0x45606081df1542 0x13bc21384bd07e1))) (q (q (w 0x42430c80c10216 0x454047802f0802 0x100c512402f802e 0x5c01380f91102) (w 0x9a017c115005e 0x100c364410b84e2 0xfb40c383ad197a 0x45604581a50802)) (q (w 0x100c093c3ad0d91 0xfe40c485ad02d3 0x10ac217811507aa 0xbc00280c1084e) (w 0x9c00b810b01fa 0xfac088401782ae 0x230a00bc02f002e 0x15fc2bd40278a06)))) (q (q (q (w 0x6a40778d8c805f 0x26e42a68c828217 0x3bc68b41118042 0x5c68241158fd2) (w 0xe944dc41878dc2 0x66e0c387e88313 0x1d920cec46b030d 0x229c077819f875a)) (q (w 0xb2c2b686d30702 0x2a520d4c3c10786 0xd741db41bf86ba 0x79654a81b514ba) (w 0xcbc19c840f0fe9 0x198c449864b03ca 0x1d9407788a70d16 0x7a60c487d50ade))) (q (q (w 0x1d220fcc46d030d 0x73c09c813b14a2 0x10c421a8403143e 0x11741e6842914be) (w 0x2543f58191030e 0x6b41e083bf01be 0x7a43f481f90e56 0x26e40cf81890faa)) (q (w 0x7a619b8b3a8313 0x2c9a129c3a50fa9 0xddc6ce4267892a 0xe7a1aec22f060b) (w 0x13c41bb84ab00ca 0x19629a85611b3a 0xda61e083c3134d 0xcbc19c8ca70fe9))))))) (q (q (q (q (q (q (w 0x198c449864b03ca 0x1fa407788a70d16 0x2e9c3f541e5830e 0x79451982cb04b6) (w 0x6243f783c10786 0x345a0f2c25304fe 0x524077847f125a 0x25f40c387eb0fd2)) (q (w 0x7941e083bf1466 0x6243f784bd06b2 0xf041df8c7e8787 0x2e9c077819a878b) (w 0xb2c1b2828b0332 0x1eac36a85f51126 0x1a541e287eb03ca 0x1fbc1e183690da6))) (q (q (w 0x2a944df41998312 0x1fac1f481990272 0xda43698695078a 0x6660c487ef0786) (w 0x66e0c48bfd0fdd 0x2d921e1cba7030d 0x195c07783d11a5e 0x5b41e1816b0fd2)) (q (w 0xf041de819b0272 0x6643ea81890fde 0x16bc201870a8333 0x1a2c44981e50f56) (w 0x66e21f80ef1a2e 0x1fdc66f849910c1 0xf041df852508da 0x1fa40c381e588ba)))) (q (q (q (w 0x6440c487ef0336 0x1d920ccc1990fd6 0x1d220cdc199074e 0x20d40c687eb093a) (w 0xb8405c80c30f2a 0x9ac13687990fee 0x295411c81ef0252 0x12f418683bf0a5a)) (q (w 0x1fbc1d6819b0faa 0x2e60cc87650312 0x21c455c83f90f69 0x14d425e8799142e) (w 0x156c5a9426b8a6e 0xeb405c826b03da 0x12f40cc8765061a 0x2e60cd81890fde))) (q (q (w 0x56c14288b50fed 0xd4464087ab1622 0x329c2a783ad065e 0x38c39584610fea) (w 0xef422288a708ba 0x198c0cc87650782 0x1b4c1c086d50c96 0x61a0adc0b906d2)) (q (w 0x12643fb419b8a4a 0xf0c3f584790336 0xf041df815b0fd2 0x1b4c34a81890fde) (w 0x1f5205cc0b906d2 0x6643b280b9074e 0x56e20f8c8c8173 0x1faa0c4c5490fdd))))) (q (q (q (q (w 0xe945fe87d5113a 0x66607781930272 0x9ae1f485f9130d 0xe943ea83c50fd6) (w 0x6c4385426d8eca 0x24ac0cc826d0112 0x345c34586851126 0x2e41d6876501de)) (q (w 0x2bdc04a41998fd2 0x1d941e083bf03ca 0x125465789ce8363 0x222c5cb813903cb) (w 0x107c3b28403137e 0x2e5c20a81b084db 0x1f5413687eb0806 0x6660cc83ad074a))) (q (q (w 0x1fac0d8c3c5033d 0x2aa4020852884db 0x6c43f5804187d2 0x1b5436985f50d2a) (w 0xe943ea82cb06d2 0x66605c81990982 0x6641eac54d0f55 0x1fb40c480b90fda)) (q (w 0x8142fe40b98172 0x66625e897c8313 0x8161e083bd181d 0x109e25e89e7030d) (w 0x107c21fc3e91351 0x1fc42a387aa888f 0x1fb2232c0b9089f 0x120e05c87f10a8a)))) (q (q (q (w 0x289c0d8892d0229 0x121e4df80bf0fd6 0x1fac342892b0361 0x11942118425022a) (w 0x6c4243857c8363 0x195c60583ad0eca 0xda425e85bd151e 0x1fbc369848308ca)) (q (w 0x94c05c87f10a86 0x150c3f741b188ca 0xda61d2846484a7 0x2441e8899904d9) (w 0x6a43f4426d8fde 0x195c04683ed1396 0x1f542a187ef04da 0x119405c87f106d2))) (q (q (w 0x6a60d886950906 0xe042328115033d 0x6bc68041158362 0x1cac3f587d50eca) (w 0x11b44cc83a5020a 0x6c430b846513a2 0x120c08a83cd030e 0x1d940d9870a833f)) (q (w 0x11940cf80930112 0x61c22e81b111a2 0x1a22049c483022a 0xf3404984c31142) (w 0x120c05c81a9022a 0x16f45478656822b 0x45425e84650126 0x2e43f882530906)))))) (q (q (q (q (q (w 0x2e64dc87ee8127 0xf5404983a90f81 0xeac3e041158fda 0x28cc4d1419f8126) (w 0x6c61d487aa8353 0x94e04983a30f81 0x1fc2136c60f159d 0x329c22743698a8e)) (q (w 0x1fd4395834f0752 0x1114102845d08c6 0x1f041e083bd0fd2 0xdf469542058126) (w 0x24044e88204877b 0x2541e280d90d22 0x1d940da83c1077e 0xda21dfc115033e))) (q (q (w 0x1d9403b870b0806 0x4e44df4369833e 0x55e06c81570326 0x6543a481390ef5) (w 0x1a2c44983691b56 0x1fac1f483c3040a 0x67c3b281b5077e 0x61a08ac7d5022a)) (q (w 0x94c08a419f8862 0x1f040d8827f0172 0x107444d40938126 0x123c51a816e8173) (w 0x6c61f4881c822b 0x64a102c413139d 0x11c4444253941a 0x2974320831d1886)))) (q (q (q (w 0x11e04988930c96 0x20c21b4c14904a5 0x41c11043bf9ab6 0x20cc1fb882a820f) (w 0xf0613f89b90a9a 0x2c921e2c9770af1 0x105422a43d59466 0x2742227ca3307ef)) (q (w 0xc6c009846581b2 0xeec32c88ef1886 0x3412241c28d050e 0x3bc39b801308da) (w 0x191c3e680d901be 0x326446c87cd0906 0x71e0e383228907 0x1ff213ec39b04f9))) (q (q (w 0x15d43a7432399da 0x35ba243c82b0eda 0xf4c2fe449d8946 0x272a016c3d5005a) (w 0x11bc67e43d387e2 0x8840eb43d5830e 0x1dc42cb85ce8a0b 0x200452b88d88a33)) (q (w 0x185c32c8a5d04c2 0x2fc41de865310fa 0x2f409c85190e6e 0x1d4c0b18771018a) (w 0x5ac3f082cb02b2 0x297440042618f9a 0x31bc6448daa8a5b 0x1d4c3f087710272))))) (q (q (q (q (w 0x58c5f8816b0b2e 0x2b222b0c02102b2 0x130406281d7087e 0x27b45d384be887f) (w 0x15be06180bd0e1a 0x125446b8a5d1002 0x10fc6a481d71116 0x31409c8d550f9a)) (q (w 0x10fe0ac81630ee2 0x2ac441b8597045d 0xea43e6815902d6 0x20e41c28a048aeb) (w 0x193c48a86590aea 0x1f3452e8611108a 0x15ec1d488010afe 0x302c41686c90a0a))) (q (q (w 0x31406180bd0272 0x5ac3f081630ee2 0x31621f81590ea6 0x3142b083a904c1) (w 0x3160b1815917e2 0xee41db821b0ded 0x15ea0b1c6630bea 0x123457f80bf086e)) (q (w 0x49a0b5c425018a 0x165c424421b937e 0x86a130c1c9038a 0x235a10dc425018a) (w 0x1094062848d092a 0x29742538b42887f 0x5ac4008771087e 0x86c21280c5091a)))) (q (q (q (w 0x29cc2bd416b8f9a 0x141c30882c3122a 0xe161c280ef1446 0x5ae0b5821b1129) (w 0x2ca210dcd4b0b2d 0x5ac59e843f8752 0x15f41d28b2882d7 0x10940b5800705be)) (q (w 0x1adc27d416b8016 0x1d4c5f8850689f7 0x2c55085048ac3 0x31c06289bf000e) (w 0x15d64df8cb48a0b 0x1f8425385610ee1 0x1f343b880ef091a 0xc222b0c8010aea))) (q (q (w 0x86c3e18b4311b2 0x158441c8d4b05aa 0x841d6877101de 0x1f342ee82e31b1e) (w 0x3144df82c30aea 0x1414400816b018e 0x106c4df86c88437 0x15861d68505818a)) (q (w 0x1ae21fdc4a707f5 0x6b619b80df035a 0xfec06480cf0e6e 0x15843b887e102d6) (w 0x106c6a588390436 0x2d0c28c421b818a 0xf5430b852c87f7 0x1cdc1de81d70ca6)))))))) (q (q (q (q (q (q (w 0x1d4c5f88b4307f6 0xb2c2b087710436 0x31420d89bf0986 0x141459987e102d6) (w 0x106c4df86c9074a 0x23941de40c5818a 0x1b6c375416b99ae 0x1d4c09f87a68437)) (q (w 0x4c209fc359038a 0x12ca1dec0cf08e2 0x3143a98897037a 0x12f41ff8ab8837b) (w 0x1c364854d104a 0xe9c1eac0210016 0x68c0d2826087f7 0x3cc1d683fb074e))) (q (q (w 0x5c2130c6a50cc6 0x12e40d1817187fe 0xe9c3f08cc9027e 0x10242a5882d1086) (w 0x314407800b000e 0x8440087cd01e6 0xf540d1413f92be 0x9841d381bd038a)) (q (w 0x21c0d141bd81e6 0xef446c41c98392 0x1d4c0e1895b065e 0xf5409f86591582) (w 0x841d381a30fc2 0x3cc0e488410e2a 0x29ac09f81bc8393 0x7240d281c5112e)))) (q (q (q (w 0x210a09fc3ad018a 0xeb423680f31a0a 0x225a09fc3ab027e 0x6f609f8151018a) (w 0x302c16584090be1 0x31440788430d92 0x271451241c58fc2 0x1e9a0e4c13f1002)) (q (w 0x20e441b8ab10812 0xeb42cb81c518e2 0x58409c80c5101e 0x1f340a88753000e) (w 0x6f40a88d970392 0x113a09fc13f0756 0x6dc2584161820a 0x34421e41b7912e))) (q (q (w 0xcf44ec857f083a 0x125435f883708e6 0x203c6eb84b11072 0x241c34d81b70dba) (w 0x1c55c83c90d46 0xeac3e687371002 0x31409f81611a22 0x210c3648b2919ba)) (q (w 0x1e12068c13f075a 0x1614165868b066e 0xe9c3e687170fc2 0x102409f87370756) (w 0x31440780d11002 0x126446a8b6681a3 0xeb44e88842827f 0x246a068c0d1020a))))) (q (q (q (q (w 0xe20dbc7e108ee 0x1dc40108841193a 0x1f8423b8a9e837b 0x7261c78610838b) (w 0x1f3446c80ef0611 0xb74594879884c3 0x101c3aa43bd8752 0x1f841b08b3f0586)) (q (w 0x2d3c551837708ba 0x126441c858d00de 0x193c4078495112e 0x2c9c30989010c22) (w 0xf5640080ef14ba 0xef43e680c5036a 0x287a1fdc0d10ee2 0x1f340da83ff81de))) (q (q (w 0xfec282cd3508e7 0xef406887711002 0x108c06c8c0c87f7 0x1dc450f80df0e6e) (w 0xfec1de87cd01a2 0x14660688771036a 0x2144296c0f708a9 0xfec211851908ba)) (q (w 0x20e40d78a308a33 0x2fc07b87550e6e 0x203c22e845501b2 0xfec21180d10ee2) (w 0x173a2b0c519018a 0x125441c806f06ee 0x211434d84b11bae 0x15d60d780df0326)))) (q (q (q (w 0x15d439b846f0a59 0xfec21185190ac2 0x31440783bd0f9a 0xa1dec0d10ee2) (w 0x24c2f440038126 0x146604985ea87f7 0x19aa1e3c093078d 0x24c48c45618126)) (q (w 0x15e6049866c8aeb 0x17822c4c0930bbd 0x24c4ab45ad8126 0xa604980288b5f) (w 0x13ca2eec09311b5 0x24c63144f38126 0xa4604982908bbf 0x15c22f0c09313bd))) (q (q (w 0x24c15845718126 0x52e049814a8563 0x35a00ac0930029 0x24c03e40d78126) (w 0x17a60498d5e80fb 0x182a0c5c0930315 0x24c3cd45eb8126 0x17c60c388428127)) (q (w 0x1a6c08f81770961 0x69c30988450c06 0x6d419b80df0b9e 0x69e04686a682ef) (w 0x2d7a2fcc3590045 0x7bc02a46038322 0x8d4173832c80ab 0x82c4d6850903da)))))) (q (q (q (q (q (w 0x31417f83a91086 0x323a105c80f0746 0x4e40ae8bf10b2e 0xeac55480210ee2) (w 0xfac1d187e10752 0x203c062820b0d4e 0xfac20c84928417 0x302419489ce846b)) (q (w 0x16c3ca834d097e 0x1064005815d043a 0xb9e1d583a3046a 0x57410e843f0f29) (w 0x10641d583a30016 0x131c389421d846a 0x100c2a583298ede 0x1ed41d48021043a))) (q (q (w 0x35244d4893505ce 0x4e4030815d0832 0xfac1d183ab046a 0x8d61d485fa843b) (w 0x2f74418834f194d 0x234425a845d08c2 0x31cc0118b1f0cc2 0x2b8c41980991396)) (q (w 0xfac1d480210806 0xea420184d3046a 0x1dda04ccd61153a 0x1bfa173c71b098e) (w 0x1cfa21fc70916a2 0x10fc263876316a2 0x6ec010852b05ce 0x5741d484bb126a)))) (q (q (q (w 0xeac54e8aa90272 0xfac201809906b6 0x55c1054099843a 0x1f843b886c918de) (w 0x26410e84750a8e 0xea401081670272 0x3ec0b38d49126a 0x122204cca9d128e)) (q (w 0x55e1f584a50826 0x26e4194420b8132 0x220c2018d49043b 0xc0419684e512fa) (w 0x17541a5837705f6 0x57409c80210756 0x5c30e8401085a 0xe8c10580990912))) (q (q (w 0x129407d805b07d6 0x24ea04cc3a90132 0xd6c15d841303ca 0x272c6a481390982) (w 0x5740b3808d07d6 0x15042ae829a8417 0xb840f681ef041e 0x13ac25f8527069a)) (q (w 0x1840ab820b176a 0x272c1d2800b000a 0x2aa404c808d07d6 0xabc62a415787d6) (w 0x23a4482420b876e 0x22b45b98b04841f 0x10b421485b5065e 0xb2c4b942e78026))))) (q (q (q (q (w 0xa6c14e88ad160a 0x29842da8031065e 0xb9c49d8431086e 0x5b40ae80610272) (w 0x24ec218884e8063 0xc449f42e78832 0x2972018c16705ce 0x2862173c0ef1206)) (q (w 0x55c4c380990062 0x35241f58005011a 0x2d6a018c15d02ce 0xc45b084891962) (w 0x140468157130e 0x32c4354403187d6 0xfac01884a51586 0x1bcc107403182ce))) (q (q (w 0x1bcc4748052841f 0xd2c18081ed1aa2 0x734216842f0baa 0x129420383e70806) (w 0xfac50c83c91352 0x14005811902da 0xc40ae81671a92 0x14e04c81570026)) (q (w 0x1cfc4bd84a312d5 0x4c2194c8cd0eee 0x10a421783470466 0x1064194820f065b) (w 0x2872107c1cd0026 0x4ac194c6f311d2 0x734107893b0862 0xfac50c83c90806)))) (q (q (w 0x1400581190272 0x4c01881671a92 0x14c49a809902ae 0x1dba107c16d02ba) (w 0x34d42a1897f0612 0xf9e0098a1d1222 0x10b64668b190ee9 0x10b413080ef10d5)) (w 0x1f3c01307ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,12282028065),(6,139104932995288),(7,15705358495),(8,657604719695413264),(9,14362787926),(10,3568508561317665567574710873074544053856681994),(11,1728663),(15,41210408755635531213860133589288747037),(16,1425454),(17,14362820694),(19,9187564034427402395801),(20,2332739578539273610330769465819168),(21,1058472920119418994),(22,1058472920454586482),(23,115460667252850),(24,9187532511428429963403),(28,2066251526631850197006),(32,11585613748461541744690),(33,12214255649),(34,567608602161276513951392656056229189337105),(35,71946777681972486200700469567958466566),(39,15089945614031377539106),(40,170159794802573447013452860155303324549146),(41,9335106464018106376331),(42,8117400657879807271056),(46,129207784038539),(47,1302631),(50,626470506329796635004422774816),(52,1135043459901522009),(54,136904768463029),(55,1139547609687883890),(62,13903901385238838151036934),(63,8523368639639487447063),(65,131953946181686),(73,255045873415242229076319330314),(74,27506087995559712257204246),(76,14698340491),(77,37781108803955435071840270),(78,9335151500564605853842),(79,614074481251298007577015042080),(80,37783396492985339107278880),(81,11843327642267988451354),(82,8117414166479464726673),(86,960738189015586722443776229393),(88,2332739577330310879197648960995359),(89,14564114486),(90,7708093146764150929878369727389722),(92,136904365465714),(93,8117553784115227156620),(98,131956093378672),(101,13651113095330942828587),(104,131952066846832),(105,75264635322574959376261330),(107,1837523629521952844),(109,465513817597058846139180286088),(110,9187577556224219463794),(125,14698102923),(127,16174481441),(129,1053937979980242959),(131,1040451924875731091),(133,3209999211993493659677),(134,14429905031),(136,95668115750942),(137,396364601467592726),(138,66499000662538279307149450),(139,1139528913762066546),(141,126456119214201),(142,12618550336945597931607),(145,1139543211574141042),(146,7969714102104837243016),(147,16108044447),(148,139104395567159),(149,66801121247808167515127942),(154,9335043412523610341490),(159,562999985160257568),(165,14942272559708702466054),(166,9187500967539676381337),(167,9335174030107346280562),(171,120410953080971),(173,1058466323385000050),(176,8671010164365583343730),(177,8782565638935489725668479102959648),(178,32040297801453765893636102),(180,15704776849),(181,265739867886166038),(184,39050758172405466825419785308021538950),(185,193519885221913),(186,12618090910408166268950),(187,3246874671996763062297),(188,6346405127218023997578),(189,4464503909245084024863),(190,1116996623853338792),(191,1139543211574140983),(193,129207314636957),(194,2312442301262406305528384630046738),(195,15503917271),(196,8671010155020405497970),(197,37782621630646255477915682),(199,1098993768202395762),(204,8671010166566418759794),(205,1139543212648358103),(206,16711999703),(207,15503958231),(208,1121530463137489065),(211,8855225365589321105520),(212,9187564045425672831090),(213,4612194984013112533021),(214,4612203964823819771929),(216,1058466323384975474),(217,193519952322577),(219,594277112176903336191318024217),(220,287236849089221411387440816150),(221,86871888756769),(222,594263812959955475535648522266),(223,767549120744280908782603853851),(226,39881261899389527615064919489227513878),(227,5866771763054372855950),(228,86745039725303814443991066),(233,262473513392659557448776220682),(235,16108044518),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(241,14905419600110310195234),(242,8154429269950375125018),(243,95117554827398),(244,11806163930994289352719),(248,194620672491619),(252,15503909017),(254,10847144907794660253702),(255,931043344219167655751412285492),(258,121510733471894),(259,1040455772025577647),(261,792356585258722906247323328544),(262,819750800968704134),(263,8892384606249077137547),(264,1035915335268647046),(268,1139547610627752038),(269,34758794281953104350126102),(270,579408532488530883648952729626),(272,1040451924875460755),(274,125732122414916735919767560),(275,131956831862838),(278,10670751777),(279,1441218405239021600),(280,224307486441571),(281,101714490368134),(282,128655344197690),(283,136355549880457),(287,128657491607642),(289,118211057410183),(290,10994736881380184383498),(293,131951999467550),(295,1058470170803527819),(296,837765199746654346),(297,18136064199188913963876374),(298,1053944578930204810),(301,2332739577330310856679650824142879),(302,1058466323385147527),(303,76171514199764861837590708),(304,5030631847934728502655163365056538),(305,1116992773615460380),(307,995313111915511830),(309,581901339779394347250360631410),(310,7708187255898544279533062868918304),(311,1058470170803470504),(312,1245217),(314,792375319070627035314632597536),(315,1116994972370288697),(317,71636972226331059042861204),(318,76473265746556739791331473),(320,6369444173129812637842476311650351),(328,14351814606019314769930),(330,1558295504352665629),(344,34456525915544701768908806),(346,9187564043225642967215),(347,6641625099887354978337),(349,128658296782878),(350,1135043460169924701),(351,1589803657770450970),(352,131953543487632),(358,118210788843673),(359,11289920813158069854226),(360,11289920815357093109778),(361,9335110974215340597362),(362,9335174029561348718773),(363,102816485367922),(364,99517816004722),(365,27808651527870649867649038),(366,100617327632498),(367,842271545871089778),(368,837769598330101906),(369,837769598330101875),(370,819754100241612915),(371,26297162157928485549760538),(372,103670001262959567227519008),(375,72846451592388036992663606),(378,14020966716625668972576),(379,9335133469124001595504),(383,16711606407),(385,11585118278274758623263),(386,139104396075069),(387,128655075106870),(388,2213861508018545573910),(389,562998335892750368),(400,1121515068900982898),(401,1035945572240769113),(402,12618090910408166268998),(403,193522167373856),(404,614082943732224494150936477728),(405,3394610777814538207261),(406,7785246659168517095558),(409,123617129618052973334986786),(413,11437526317883373985814),(415,139104396075227),(419,950347492574281864),(420,1040455771153162409),(421,9335151500564874297500),(422,14832517234),(427,1139547610761887932),(429,129207784661131),(430,96723400707168341942788128),(436,27505276271257128777539606),(437,277330306866150144393750085666),(438,1139547611097555176),(439,8855405529915917942896),(448,3514711),(449,129207314342035),(450,34894770472832635583444979328982704157),(451,131956832157786),(455,126035128862779262621941786),(457,846816880043695580120248672326),(458,126454307012641),(462,1085496716369961130),(463,4464634540573118095392),(464,1116994974383554617),(473,1139547609419415733),(474,16174530593),(478,1080944732324888602),(479,136355549888632),(480,76171514199737919440044079),(481,129208120205527),(482,113647624244424871515144248),(483,220458792878152),(485,1468229558448218118),(489,8634116677871189737610),(490,41377089686916921811170006811160076314),(495,15532626932808100134920),(497,1044962122311000233),(499,337599989572058243835114124708008421490714),(507,118761685434482),(509,1823976541990764550),(511,3247018800379179819034),(518,1522266157846519826),(519,136905372786872),(520,1522279352254488594),(522,14430134386),(524,14698569842),(526,14161174642),(527,120410953375858),(529,118211661160562),(530,120410684416114),(531,129208120172658),(540,74962034369762899662209046),(545,68725382774813),(547,1139539913039601778),(551,1058472920454709362),(553,1932094823784398922),(557,1139547611298889960),(562,15503908887),(569,72542264296172123375001626),(571,8855419042361449373723),(573,104575441104955036557066263),(576,63776740649925089848066186),(577,74962256072979097403523103),(579,76170812849650054277324850),(584,126035128903319903525101618),(590,37783396492985339039973405),(599,37783396492985339040170016),(603,4464634533977927385120),(606,129208120270962),(607,15705358563),(608,15436898419),(609,15705333875),(610,1666451723256750181),(611,2213820975621899239441),(615,126035128894303908177338399),(619,247725469376651278),(625,130305752514731),(629,8338914727845095194738),(633,36573880323510558091739170),(634,544999333566283808),(635,544750443145480824945900683408),(637,15053047625036465766440),(642,614090802930751674358807388186),(643,37781108803955435071840278),(647,12654984380961251581974),(652,1841990940500246534),(654,247724369865023502),(655,12987642854854053068816),(658,139104396075225),(662,972895731106128019),(663,16443597019),(665,10200817688),(670,284752808613717738307371589657),(671,9298244509318241452204),(679,1121523315305160857),(681,4612231017211802386520),(682,4612194975766842581024),(683,9335137998015349202993),(684,139104932995307),(688,222657816133704),(689,38386042735230309766337391595998986354),(693,986406528108871734),(695,8486488680432690946162),(696,14351832620417824284678),(697,213862125977699),(698,213311967297608),(699,134155586912370),(700,224307083575368),(701,134154512908402),(702,124258908258418),(705,93696068076206599713513494),(706,1540278906819895321),(708,1751918947952836614),(709,4125806661722910743014263376384913609589063714),(710,139104933027954),(711,16712114290),(712,1121515066619011186),(713,16980549746),(714,139104664068210),(720,139104932921528),(726,1769933346462318598),(727,14942272545964605792262),(734,129207784300683),(735,1053968766440915078),(738,1711436585662898236),(740,9335174030106943537182),(741,86441553675605619815735313),(742,247724370334834713),(743,270246216292581401),(745,573076715654437772499558063172485774901302),(748,1670883296013762582),(749,75264524664630714949877933),(750,15089702383366206349318),(751,1837537374155546696),(752,247605841542286926641138581510),(753,8855473085559930855483),(754,14315123789751604543522),(755,2312442300355490579888528234397714),(756,963203790936997240536834424849),(757,1747451637243011144),(758,15089887040847405711394),(759,3449143),(760,131955892609198),(761,28790456352),(762,3547451),(763,37782916774058281973399612),(764,14362001467),(766,1058472919313989746),(769,981886983817388059),(770,3514649),(771,3547417),(772,136354877866031),(774,4612208486015968870432),(779,3514655),(781,2271877479334687806636249575604240),(783,14794739135668052885538),(784,1783487032204247086),(785,1765472633694765102),(786,12618482721376321060879),(787,3186983),(788,127007150432391),(790,3187043),(791,5131994359914411246737366922297366),(793,8117544760973053796491),(794,3383599),(795,3481903),(796,1139547611030405336),(797,950361788171845811),(798,3186995),(800,10551929453568162258958),(803,16926990828139693249576974),(805,3547447),(806,37783211921946417352228890),(807,3416379),(810,539806541522675632447970295863),(815,623991298790492225148673056790),(817,3547457),(818,129206173704365),(819,9335174026812368273522),(820,3219811),(823,3252579),(825,544997683224838176),(826,3318099),(827,37783396492987540009615392),(829,3187027),(830,69519064447542895225200662),(831,711649014735487006),(833,1414199006430904362),(835,37783175023970065347510294),(838,9003002018649632645273),(839,27808651527885493341773846),(841,9187564046525453263064),(842,3514715),(848,75262495293066586417733690),(849,1540278906014588953),(851,1080944184179867760),(852,1139547611097399454),(853,1116972981198831736),(856,61356343022191452939870230),(857,129207314391194),(858,284755831075917288663650066470),(860,37783174879837282938126358),(861,277331515939561726010775109666),(862,129207314407581),(863,9335174026812032729202),(864,1053922586415644778),(865,391851652568793113),(866,63145347823026137274167280543772074015),(867,2535600816705977789725482202652727),(868,16108044462),(869,6973711533054328791094),(870,120960977658010),(871,3416435),(872,3449203),(881,37783211994004011390222378),(884,98968060395688),(885,1441184320109936669),(887,414381198463688735),(888,680091924392304666),(889,963870386419859479),(890,139104932954331),(893,4464580488581496635424),(897,131957100085276),(898,4612095894375950057504),(907,8855256894083166822423),(913,139102650777714),(914,4650049758758457268843672161872494016852082710),(918,309519769796236659144075239438),(924,1950091627154636817),(928,136355147202680),(933,122105197404644304371384354),(938,1139547609016713330),(942,24898142240),(943,34760011924705551143452694),(953,66523607801873),(956,63475320946320323218677814),(957,120410080518298),(959,819735405792378934),(961,837749804301860922),(962,1950089428668399638),(963,1425521),(964,1585333595462623264),(966,981864992377716826),(968,3357703786014794047517),(972,15168061554),(974,127008761110663),(978,1134987379708313724),(980,12618090910408098897945),(982,139102919516314),(983,136351656902713),(985,562999985160192032),(986,1058472919582457970),(987,131953609588783),(988,277331515939561726011110653986),(989,1053962172860842122),(990,139102919213170),(999,15237960912789815353375),(1003,76170960220905473531322400),(1009,52174531574135881641439197620817240110),(1017,9297870615429802868765),(1020,1139547610090717298),(1021,12618117945200271351878),(1023,8117283551094550700171),(1025,4464634533977860276256),(1026,1139535512979595432),(1027,819742001720664094),(1032,1116979579207753758),(1043,131956831666206),(1047,710648311573228241118994628634),(1050,124259512041586),(1053,66196141946249932333359162),(1054,1139547610761887858),(1057,16108011694),(1058,3383583),(1059,37782289436121743336136726),(1060,11806997166751857737760),(1061,1117019161626460249),(1062,12987642854854590390304),(1065,10551947470165694996502),(1069,14429634695),(1070,1139531664017686696),(1071,3449209),(1073,4612199478816646881294),(1074,1058473471284658290),(1075,4612172457768638611488),(1076,28790423584),(1078,544999332492279840),(1079,8043600154838469697559),(1081,8486484160886587252763),(1082,2892063),(1083,71032730812567764683939986),(1084,3088695),(1086,3383611),(1087,120906233110589794748743762),(1088,10201727009),(1089,1139544862251368668),(1090,27506309415048039130251290),(1091,837771247731761298),(1093,129207382008018),(1094,1121530463808970968),(1095,136354877866097),(1096,136355549855864),(1097,3547423),(1098,131951999451169),(1100,11179118752074287013902),(1101,136904365981810),(1102,86441553801713007995387935),(1103,10551947485560669921311),(1105,131956831895610),(1106,1040450275608043655),(1108,10551947470165694996494),(1109,1288079525166702606),(1110,131957100331066),(1111,896295497529737232),(1112,282280554095039643588122443794),(1113,1396182408629731366),(1114,1441220604195176496),(1115,1288059732078305294),(1116,126456051449903),(1117,139104596893867),(1118,2629947),(1119,1445688469694595114),(1120,4611951761595084128287),(1122,1121511768218574962),(1123,1139543212648317130),(1124,270241818246037521),(1125,128655074705455),(1126,1116992773749678110),(1127,1020159315624173911803374821408),(1128,3514721),(1131,19260997664),(1132,1117024661197946937),(1134,132506990280809),(1135,3383643),(1136,1139547609687761010),(1137,2842939),(1138,2580767),(1139,707150362641645626),(1141,50581494693917),(1142,414379548256632864),(1143,3383607),(1145,15237528551280588808230),(1146,203963433877536),(1147,2629943),(1148,1445686270402805782),(1149,131957100593242),(1150,2810167),(1151,1292563883072208918),(1152,3449175),(1154,26599578080260235488083990),(1155,3383639),(1157,2547999),(1158,7896026205551691227270),(1159,11806479223651947700256),(1160,1117010367546597430),(1162,3416445),(1163,1121530462063755417),(1166,1139547609419415666),(1168,990912325082046578),(1169,128655075688502),(1170,1139547610090455154),(1171,1121528813870317682),(1172,74959267578856266007511130),(1173,3416411),(1175,124807925784691),(1176,12765664863547799822362),(1177,1139547610493419634),(1178,138550948626493),(1179,1441220608355901472),(1180,1085494517078286505),(1181,120960977617035),(1183,131957100101662),(1184,8486484121853924925523),(1185,1139531664151781490),(1186,1035930179346415677),(1188,14315123789751940145186),(1189,2066251526631850164238),(1190,4612095878432226017311),(1191,14429659283),(1192,1441218403963764753),(1193,8486340030308973068315),(1194,15089999657227509891106),(1196,544997683157729312),(1197,1441182670238515217),(1198,544997683157721120),(1199,3383667),(1200,3039553),(1201,75264524642054433703165984),(1202,136351858475181),(1203,284753715308100463677694885914),(1204,4612208495361817772064),(1205,4612208486565724749856),(1206,2842935),(1208,118211057139847),(1210,26297162157928486757777430),(1212,1693419988129865753),(1213,9298275992726473170974),(1214,1058470171944370350),(1215,1117021357562339383),(1216,11843201539279130345503),(1217,13651153631026661179442),(1218,571996609764109550677930729494),(1219,1035945575596540038),(1221,136349642858551),(1224,409875948562153501),(1225,127558852329607),(1226,139103389278322),(1227,129207784136843),(1228,129207314727054),(1229,1441182120080048145),(1230,1139543212648317098),(1231,1666466560019808306),(1232,139104932561053),(1234,1139544862318485724),(1236,139102919475402),(1238,127558852468871),(1239,139100838338653),(1240,139104060407989),(1241,11585073225236054728730),(1242,15906717873),(1243,139104664518844),(1244,1425515),(1245,26296202859679909463449626),(1246,32039338462675541940060166),(1247,129207314825370),(1248,1040455769877454919),(1249,128658296979510),(1250,127008022683795),(1251,131951059410991),(1253,127008023068814),(1254,819754099772031030),(1256,15503909014),(1259,3357703783266283421725),(1264,139104059367485),(1265,16980476121),(1266,126458468425818),(1267,15168381042),(1269,139102986346675),(1270,986407080079573106),(1271,118210788794503),(1272,127008425828466),(1273,777500097263769101223275757627),(1274,136905573990569),(1276,716158662482206859),(1277,284753715345052498618726211606),(1278,138553901154417),(1279,409875946682949654),(1281,10551929440923711389721),(1283,27808651491856696322809878),(1284,37781108803954884980383758),(1285,1099007517198532722),(1287,139104597278893),(1288,11585037204685372932122),(1289,986399381619105906),(1290,138554573111420),(1292,111063963394187),(1294,396364600662294550),(1295,396334361475235862),(1296,396334361475235854),(1297,10551803340134145040406),(1298,16108011679),(1299,127008023134358),(1300,94909974516707936260407322),(1301,3394610785512126373919),(1302,3394610785512663023642),(1303,35063091961364546388115530),(1305,129208120189042),(1306,120960977551507),(1307,470969905621178990970151087914569603039238),(1308,1139544860908757149),(1309,1396214294534086678),(1310,138553901154351),(1311,16926990841650492131721238),(1312,1589839395187032124),(1313,76473560930495114746503316),(1314,26599578134303431016497166),(1316,8486322015906839584791),(1317,1085494518957400233),(1318,1121528813870096557),(1321,1531950),(1322,8707921672960638042284),(1324,972895731106373811),(1325,139102919475354),(1326,10551929453568162258970),(1328,136904768725208),(1329,136904768422041),(1330,5050894460773731803735194545209366),(1333,27649605664),(1336,118211594502279),(1339,66196141802109452939427862),(1340,139102919016562),(1341,797233352923136033),(1343,1121523314097250473),(1344,1121523315976364201),(1345,1121520564311597170),(1347,9335169526508390031475),(1349,986406529988247702),(1350,12765561280205473407007),(1351,127008761045127),(1352,27808651527870649867649046),(1354,11437373169657520209951),(1355,2213875027614258954266),(1356,2029358041783033077782),(1357,136905573728409),(1359,284744042757759830836367278102),(1363,1135039063265132746),(1364,14698496154),(1365,8338874179505261527154),(1366,1666466567536140370),(1367,1139547610761625714),(1369,13651113095330674655303),(1370,1139534962686836850),(1371,52174349017582079009859655311515041832),(1373,931039717331005828323848421453),(1377,1139547611030438108),(1378,120960977551387),(1379,9335169523759611019379),(1380,1135039063265132763),(1381,10552235715936553009183),(1382,94906506713487256041439262),(1384,1499249),(1385,3039579),(1386,414379548256632861),(1387,65288783368158364753354897),(1388,71032472414028946530689139),(1389,127558852821031),(1390,7969943800529709899926),(1393,1499243),(1394,1139547609754959986),(1395,127008023134231),(1396,1666456664415027250),(1397,1558357077675171922),(1398,4612095878431219376150),(1402,23624130592),(1404,127008761372838),(1405,8523413693779313803398),(1406,1139547610493157490),(1408,1044962120432017577),(1409,1139534963089514610),(1410,131957100298294),(1411,129207784661162),(1412,139100838666354),(1414,1085496717980688557),(1416,11437499272096421175334),(1417,9298240006262598221958),(1418,4612208486567603830816),(1419,623997044324487282064853745838),(1421,1499182),(1422,14905428604010761609222),(1425,414379548189523997),(1427,414348759984717846),(1429,1121528813870399654),(1431,63475173277808086433841299),(1432,1058472919582482546),(1434,1540347076943732806),(1435,1860102650487038022),(1440,98967590625448),(1442,37783396492987537794793501),(1444,837768498281513018),(1445,810742502202261534),(1447,1139547609688113266),(1448,563009331008897053),(1449,8560329705972183711912),(1450,23624097824),(1451,136901546647641),(1452,238056682946592),(1453,1121528813870317779),(1454,1040432129505370247),(1456,136905372786909),(1457,626472622171607639805522198643),(1459,1441220604195176480),(1460,1058473471284396146),(1461,1441220604195110944),(1462,9187564043226314375342),(1463,1139547610493149365),(1464,1139539913106481325),(1466,25569230880),(1467,1139543211641249949),(1468,1139539913106366621),(1469,27506087995559712257204238),(1470,1139547609419292786),(1471,9335169526511208620205),(1472,1139539913509134509),(1473,1139539913509036205),(1474,15827824379233628250182),(1475,117269494126185788209430562),(1476,80273610948722),(1477,138553096110173),(1478,68312278770055771986509938),(1479,75264524642054433703157792),(1481,21542666272),(1482,136904970035314),(1483,10604380193),(1484,1117012564556595289),(1486,120410079993883),(1487,981886983817895994),(1488,1589839391898402848),(1491,15772377305),(1492,11584893080700599877643),(1493,981868287690743863),(1494,127558852821207),(1496,37783396492986990253768736),(1497,136903694680245),(1498,990912328974811250),(1499,65289927304997659861041304),(1501,8892141388779454971934),(1503,80274080784430),(1504,112443752373287390525800530),(1505,1085496717980590253),(1506,8043618185727237677083),(1508,1121528814205984944),(1509,1135026963468754974),(1510,119856431841313),(1512,139104932790441),(1513,128653464035358),(1514,1139544862318485692),(1516,124257096343666),(1517,1121523315976298665),(1518,1053959970750283865),(1519,131951998918686),(1520,9335174016363585175666),(1521,139104060145757),(1522,1058472916629209118),(1523,34760233285634986286137366),(1525,9335137998015349252265),(1526,139102986404021),(1529,16980320444),(1530,562999985160183839),(1531,120406858768467),(1533,139102986379445),(1534,15772377242),(1535,1121530462130839705),(1536,118207768871026),(1538,9298240006267967209642),(1539,1116991675178483832),(1540,1058472370631721099),(1541,1058472916428152946),(1544,98967590600818),(1545,124806650757288),(1546,98967590600871),(1547,9150404784419448447030),(1550,1117012560395837527),(1551,1544798451580813362),(1552,28991750176),(1553,1040418382992457758),(1554,11437499272096421175318),(1555,1053941280395296874),(1556,1139547609419391129),(1557,15705358383),(1558,11745230881),(1559,75264524642109965081100456),(1560,1139547607271678066),(1562,128102769434758),(1563,126453501255696),(1564,7896044219949998620695),(1565,69518842685763405895426071),(1566,1035926881885814886),(1567,9335173996571838972018),(1568,129205905252491),(1569,11437373169657520111647),(1571,1441184869798633497),(1572,1121528813870055577),(1573,968367938397724810),(1576,9298244509318174343337),(1577,1139541008456212510),(1578,1116992772810154000),(1579,1589803657770450986),(1580,96723215973965194959642656),(1581,65288156192370657376477319),(1582,12765664862997775466522),(1583,5903674260600472608903),(1587,1135039057962598461),(1588,136904768684089),(1589,1085494518957334697),(1591,10588701346725672255514),(1592,4464526444836212367392),(1593,128652524994593),(1594,41875732783973081707533576202543693854),(1595,5111783787106089075626652821880862),(1596,193522435842080),(1597,129207382007955),(1598,9335137998015349260457),(1600,9187564043223227007144),(1602,21140045856),(1603,126454440779806),(1605,1121530463808970936),(1607,2213875027063832043546),(1610,50581293367328),(1612,16108011567),(1613,11585541677662693974058),(1615,1058466323049455763),(1617,15975443350224640409617),(1618,104581233684353502224728123),(1619,1121528813870317752),(1620,8043744286519219970071),(1621,26296202859678810354483231),(1622,3209985700644386029599),(1625,96722773211589328304013344),(1626,16108044471),(1627,139104932790456),(1628,1040455773166420142),(1629,76472675473257231524511897),(1630,10470162465),(1631,626446022704158281875865084041),(1632,1693419987324821559),(1634,8117414157133615931532),(1635,1080962878159519856),(1636,111829881506892948957519927),(1637,9298244509318241558704),(1638,1135035763588415581),(1639,131953878057007),(1640,1121528813870047385),(1641,5801348568476083368658189708288032),(1642,50029859676174),(1643,1288061931101593622),(1644,9297807599668830658575),(1647,10604445729),(1648,981883686357368922),(1649,1116994972370542650),(1651,1135043455740772441),(1652,1135043456009175133),(1653,1135024764043100249),(1657,76473450479738993235148974),(1658,119857371365409),(1659,9298140900131283918875),(1661,1022435325195247754),(1662,1117024664487215319),(1668,1040455773166362759),(1670,8670987639219748421766),(1671,7969943800529240113288),(1672,1080981568514555993),(1673,963872585039945786),(1674,252227419736555537),(1677,138554170458236),(1678,623991301077951540684246081568),(1679,1135024762164027481),(1680,128658297012282),(1681,128658296766492),(1682,128658297274458),(1688,128653464518689),(1689,129207313866835),(1690,1117024663345430617),(1691,1117010367815032890),(1692,1117012562409136157),(1693,981871590654828571),(1695,1080990364205138054),(1696,6752071330962855952415),(1697,544749839051600474697813344396),(1698,69521278119894779471192096),(1700,10604478497),(1701,1139531116342124698),(1702,126454441230369),(1703,126454441320481),(1704,455612715245090992391564951686),(1705,711649014735487009),(1706,16108011703),(1707,136355146301553),(1710,14362001441),(1712,15705358519),(1713,126456319918127),(1714,128653061382168),(1717,37783396492986990253793312),(1720,139104597270716),(1721,27918041120),(1722,1035908187906162735),(1723,129207314366603),(1724,37783396492987540009607200),(1725,65288783368158364753363089),(1727,75264524651112766155096154),(1730,1302574),(1732,16926990787607296603275286),(1733,5718760904668274221073),(1736,16108044335),(1738,11807033199947459985440),(1739,131951865233441),(1740,136350046027809),(1742,139104396075196),(1743,1072108970797892674968132771862),(1747,1855551769913196576),(1749,10551803340134145040398),(1753,9187564045425672847533),(1763,1139547609688113333),(1764,9335137963375833579550),(1766,284753715308032908034016804895),(1767,11621840609843316252698),(1768,1558366973212639306),(1769,11437499272096353927190),(1770,76473450479735696512442566),(1771,1585335794418778144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc3a281ab0fa5 0x150c21c41ab8f96 0x24d413081ab01de 0x12542448407127e) (w 0x14c49a820f07ce 0xfac50c83c90062 0x4e404c81570026 0x5740b38d4902da)) (q (w 0x29c09883288063 0xd2c21783010582 0x15044d484a50baa 0x14bc2ae86650b62) (w 0x137c497829b174e 0xc41ad85270f6a 0x4c50c83c91a92 0x1841f5808d130e))) (q (q (w 0x59c08c816d02ba 0x55c04c80050016 0x24fc0778b048063 0xfac0188aa880a7) (w 0x1f7c48788308063 0x26a046c8330f96 0x1dbc3a882cb0206 0x26e441987cb0fbe)) (q (w 0x6ec0f281108137 0xb840f785410806 0x2ed420f84a5069a 0xd6c2938c090982) (w 0xc404c83eb0016 0x16c0ae80610272 0x30ac07d816702da 0x3522053c0310042)))) (q (q (q (w 0x55e07d816702ba 0x17d44d98c530fe5 0x2d443bb41ab8daa 0x6ac2b684071352) (w 0xd6c29384b90a56 0x842a582cb0ede 0x55c03081390062 0x1cfc1f580990ec2)) (q (w 0x5b40b3876302ba 0x59c018811101f6 0xe143a841ab81f6 0x6ee2a587cb1066) (w 0x6ec0f2c54b0fbd 0x10644d4893b092a 0x5b40ae80310042 0x26402d89cb0026))) (q (q (w 0xfac3da81ab02ae 0x6ee05380fb00c2 0x26a420382e71245 0x10041e481390062) (w 0x272c00981ab02ae 0x26402d83eb014e 0x100c04d41ef81f6 0x57401881ef0d92)) (q (w 0x6ec0ab816702da 0x222a04dc09901f6 0x3bc173840704ce 0x55c20083c90272) (w 0x2644e580130356 0x3ec02d83eb0136 0xcfc3db405b814e 0x1d143df8b510fa6))))) (q (q (q (q (w 0x26c293852b00b6 0x1840ae816d02ae 0x264018802101f6 0x25f4615403187d6) (w 0x31ec686405b8042 0x28d401881df0062 0x26e0da87768133 0x68a053c41f0919)) (q (w 0x151c41c40fb932e 0xce42c185a882af 0x1cf4181872e82bb 0x6ae45f8b6a82db) (w 0x6ee1af804d06c1 0xd941bc837b03a5 0x654308864f1366 0x28c1dc41ef8596))) (q (q (w 0xcdc06f81c48147 0x2543278a10841f 0x274401142618c22 0x7144dd82c181b2) (w 0xc0623b87e10596 0x32da194c04903a5 0xdfc41c834b88e2 0xcbc10787370fc2)) (q (w 0x1a9a1a6c30d11b2 0x1f422a803f082e 0x364072846f10b6 0x29740c9801b0046) (w 0x26cc3298617032a 0x11dc3f08797069a 0x25c13f820f0e6e 0xa9c38a830d11b2)))) (q (q (q (w 0x8443e8659076e 0x194c30b8195050e 0x11dc3f080a31366 0x186c0398290807f) (w 0xcd4198803f0bca 0x6540c983b7050e 0x194c43e86170cb2 0x1e5c40d89b30146)) (q (w 0x1cda01fc4770fc2 0xc3419788d90696 0xfc1bf8839041e 0x2fdc258420f8fc2) (w 0x198448388d10892 0x21a4324434d8cb2 0x37c0d7831906b7 0xf9e0d78868870b))) (q (q (w 0x51c24b85651459 0x18f42c483c705a2 0x2bc06685ff0c02 0x48408f83dd0032) (w 0x308200cc2f1035e 0x16ac18d80190c0e 0xf9c372864912f2 0x11a40d780df070a)) (q (w 0x2be14380208033 0x3612066c5890bc9 0x70c38a811f8a8e 0x8cc0974121972e) (w 0x5c20d7ca330262 0x36a0b8c3a70756 0x13b427e8c3502fa 0x36e1068d5107fa)))))) (q (q (q (q (q (w 0x7b417184810191 0x33c0d181af01b6 0xeac00880f302a2 0x10242ec4011874e) (w 0x32625c84bd1992 0x10242ad8adb12e9 0x32455585210596 0x36400b8d5d0792)) (q (w 0x2f340d189cb0802 0xc4045815307da 0x1c4c65e81a50016 0x10c2a687111372) (w 0x841d387090756 0x36e5cb8121185a 0x156c096896514a9 0x13bc273802509fa))) (q (q (w 0x33245698c5c804b 0x4e401284b9097a 0x3541f08bcd1aba 0x10044cc89ef0346) (w 0x4404783d101f2 0xe9c021870901b6 0x153438987110756 0x69461680211372)) (q (w 0x32f45cb81c10a66 0x22c07d40118242 0x460e18010804b 0x2a9a045c4bd1555) (w 0xf243ff80c90956 0x203c20080d51aba 0xc41f680d901fa 0x21c1d5804313f2)))) (q (q (q (w 0x2c4206dc3a70fc2 0x28cc62e832f12da 0x357440783e1025a 0x4e406a81f318b6) (w 0xcc16689990802 0xf4407c803718be 0x1f8406880db0d4e 0xe9c1d680210a8e)) (q (w 0x69404383ab0086 0x36c08f8d9681b7 0x100c00881c10a66 0x12b422940db8022) (w 0x12e46648be70da6 0x4046ae840909de 0xb2c67a83e101b2 0x10c4cc84010066))) (q (q (w 0x241e880370412 0x1d8c5f281c10a66 0x22542a38021074a 0xc92019c0db0022) (w 0x1b4c1c0869508f6 0x21dc25c80c91992 0x19c6ae80430272 0xf241e683a919ea)) (q (w 0x934035803107da 0x1d8c019867f1882 0x846a48be5074a 0x36c20188950a8e) (w 0x151c5df81b50022 0x36c0088403112a 0x19e0da87628067 0x21745fd859f1485))))) (q (q (q (q (w 0x292035c201182a 0x2966a482b70732 0x337c06a806b1a9d 0x1742035cd4916f2) (w 0xb2c3cc85930a36 0x1fec6ae40f38586 0x35345ed8af91b32 0x194c67a83810a8a)) (q (w 0xf240c0835f17fa 0xec3cc84010152 0x2d0428d84e306ee 0x69451c85d10baa) (w 0x35245bc8cdf0112 0x19c07982970472 0xea402183a5075a 0xcbc0dc8d5c8153))) (q (q (w 0x4bc09b80d91896 0x167c67a8b410076 0x15fc2c984330a5e 0x352466f80d5034a) (w 0x31c17185768077 0x1744054851b013a 0x10c126803b1472 0x2de41d280670752)) (q (w 0xa6a01dc3ad1a92 0x354052803b00d6 0x225466f8d490956 0xee2018089075a) (w 0x24c2035cc1304dd 0x58a052c36311c6 0x175c5e540a984ca 0x13442b440c7892a)))) (q (q (q (w 0x3e606f8a3e81e7 0x8ba07dc2cb067a 0x2fb208fc9b3117a 0x327a090c3990956) (w 0x11ac190412d8842 0x54622885fc825f 0x63a0a9c4bd16a5 0x7743cc417d8846)) (q (w 0x63e0e187108303 0x2e5c084c10910b5 0x6bc01b8cde835f 0x40409241af8212) (w 0x6946a48cdf035e 0x42466f846d0212 0x15344e883948203 0x9c407e83ad0042))) (q (q (w 0x6be22e8186824b 0x8420dcc0fd04e1 0x6e44fc89d1038e 0x4960928101010e) (w 0x11520c7c54d031d 0x3f408081a5065a 0x406092888108da 0x2252092c29b0041)) (q (w 0x61c0dccd4d0a8a 0x7762c7857a8387 0x11b40e1420d882a 0x40466f8b970806) (w 0x70e04480208203 0x10e01083a90085 0xdd2108c2b70041 0x2bec6ba423385ca))))))) (q (q (q (q (q (q (w 0xeb401083ab03be 0x21c0e341098212 0x18ca043c109020a 0x21c20185f10862) (w 0x100c4164087875a 0xf443dd4105854a 0x5a46984005800a 0x35c25a410998e6)) (q (w 0x7418e4169893e 0x3bc42288ef0c82 0x192c51d857a838f 0x12c440186a50afe) (w 0x10841e786c0849b 0x996018845508b2 0x198c2ea8377045d 0x12d443686a50afe))) (q (q (w 0x4241ad8c2484e3 0xa960848270852f 0x20cc15bc58110d9 0xa960848495054a) (w 0x8203fc3a900fd 0x136412d42cd94fe 0x5d440942d185ce 0x224c303801485c7)) (q (w 0x287c35281450cc6 0x81c4dc417382e6 0xb9e287817485cb 0x287a178cba11bad) (w 0x11cc12543218292 0xa45598324865b 0x241c24c84090b02 0xc966eb869b12be)))) (q (q (q (w 0x17bc480815d0891 0x106444d415d90be 0x1f6434387e6867b 0x280c0a38014870b) (w 0x198c4498607066e 0x1a2c3df87810fb6 0xe56070817513f6 0x181430b86590029)) (q (w 0x28fc32488ef028a 0x1f6419b82cb184a 0xe543c588090f8a 0xfec315401581c2) (w 0xec43f1439583fa 0x28821d6cc25074b 0x1a7c19343b18272 0x19640e385dc87bb))) (q (q (w 0xb2c0278b6b0146 0x34dc1c243eb86fe 0xc9424a82ee8847 0x142c3e2877d0052) (w 0x57417142ef88c2 0x17ac54842e39202 0x3bc2048149103e 0x244460e846108be)) (q (w 0xbbc3e8442d8bf2 0x243c1ae881485df 0x27ec17188130cba 0x2a42217c5f901de) (w 0xeb45b54433892a 0xeb6331864b0bea 0x13c42d588791621 0x10e60778dd2886f))))) (q (q (q (q (w 0x35aa21fc0c50d4d 0x223c69a445188c2 0x19cc3b8445988c2 0x1842234c775119a) (w 0x3bc4fd44738e4a 0x2924077830688f7 0x227c3ef43078576 0x1f9a240c80d0f96)) (q (w 0x124e40a87d3113a 0x1d5c24fc4610641 0xce408544ad81de 0x12c63e2874d1026) (w 0x1a6a25dc49b164d 0x243a126c24d0f9e 0x150c41944d19726 0xe645ea44d39072))) (q (q (w 0x29043c444d98b2a 0x3d40ac8b2e89c7 0xee207ac42505ba 0x1184268420b8416) (w 0x13962c480ac89a3 0xe6c1dc8557180d 0x13be6ce83770732 0x143e5bb89b11825)) (q (w 0x1f4441f837f1365 0x14be1bf811e8a37 0x339c39e80df143d 0x113c0a88b8c8aaf) (w 0x362422e8d1f03e6 0x8a0a8c4bd143e 0x157606c80ef089e 0x5242ae884702a1)))) (q (q (q (w 0x30408c41518672 0x30609b8131006e 0x1cbc5cc83450141 0x6bc01141199026) (w 0x159c14e88f48acb 0x143c2bf837718fa 0x2e7c4d285d70a1f 0x1e0469b8029092a)) (q (w 0x12e429a850b099a 0x31ba2bbc0230812 0x52445482db13c2 0xddc4db8bd48b07) (w 0x160c143828b152e 0x160e0a480210a6a 0x66c01184090aee 0x28822cac3a916c6))) (q (q (w 0x61c22e85978292 0x40e20181028b3f 0x81e1e682070b3e 0x20c423081030b2d) (w 0x81c01183a91372 0x81e2ca84c3046a 0x3322cac82f19a5 0x19641b2824104ea)) (q (w 0x184c422864f0bde 0x39445480390c22 0xb8a13aca3f01d6 0xd74077865d1a6e) (w 0x167e01187e50f7e 0x273424a8b790e89 0x2444177802913ae 0x7c412d81d50596)))))) (q (q (q (q (q (w 0x9fc5f586210cde 0x10242858551099a 0x167c204819b0b06 0x756103819b0046) (w 0x37c177c46d0e51 0xf3422e8583930a 0x167e3df87e5030e 0x8c0778d370225)) (q (w 0xe842cf80230812 0x75426182070f7e 0x11b406f873a8bb3 0x26c22f8c45d143e) (w 0x4a42ad8c150862 0x2be45d680b309fe 0x9822adc4c3030e 0x20c444f82cb01de))) (q (q (w 0x98620481490fa2 0x2b44a8837b0e95 0x198c056c58907f6 0xc9c38386a500e6) (w 0x39c07685970806 0x11ec4fd87c70efa 0x118423d45f988c2 0x8c2fc82608bf7)) (q (w 0x81c0ea85d90ab6 0x12dc236827683ab 0x1f940c3845d0932 0x34dc24c8028840f) (w 0x142c10380230f02 0x81e3f28581099a 0x9860ea87e7046a 0x288213bcd41107d)))) (q (q (q (w 0x25342adc40319b2 0x11740a483a90042 0x156c01045d9830e 0x118422885ff8752) (w 0x17662ec80230292 0x2b8c300cd411065 0x9842ec82768c0b 0x3bc211426183aa)) (q (w 0x81c261859f0046 0x7543df83a10fce 0x2274160420784c2 0x146c329861710a6) (w 0x1cf213bc1490fa2 0x3ec29782c188da 0x8a211c1870166 0x9dc211859f8bf2))) (q (q (w 0x75413082070292 0x105452c872283ab 0x98627f8b00840f 0x9de5bb89431691) (w 0x28b44ff840715cd 0x9dc3018b9f0e8e 0x11744f883cd04c2 0x4a409a4261830e)) (q (w 0x9841d787bf1272 0x6440c383cd13e2 0x33cc6ce426183aa 0x1f7c211c4bd04ef) (w 0x13fe1d480210a96 0x1f942558d3704e1 0x1efc1d086550f7e 0x6443f2826109fe))))) (q (q (q (q (w 0x9e44f1426183aa 0x108a09acbf3026a 0x152c2ca42798752 0x840a481910956) (w 0x17541bb821c8847 0x52420185930846 0x64413083a90042 0x4d210ec1d504f2)) (q (w 0x61c1e689f11272 0x2e2416c8ab4826b 0x2f0c2de8a8f1822 0x12b216cc4bd17d6) (w 0x193c28b836306fa 0x22740778611140e 0xa9c0b144238292 0x1e4227fc5170d4a))) (q (q (w 0x20c43e5875108c2 0x108c24d84ac8b2b 0x1e2427f8a2a8847 0x1d1424d837d1322) (w 0x1f1c3e889110e0e 0x8c2ca80230846 0xe044888b348847 0x350c32980ef0af6)) (q (w 0x15c1b183690016 0xa6c11c825500c2 0x80449c83c907fa 0x17446088377136a) (w 0x12ac0908b771612 0x9840a485930846 0xb6409a80230806 0x75410e8191075e)))) (q (q (q (w 0x2f64598806a80af 0x1e62030c4bd07da 0x1e740308b8905ba 0x8d4030c4bd1496) (w 0x34dc6eb412183aa 0x18430281208403 0xbba090c1d500ae 0x1f6c22e84430032)) (q (w 0x1f9c3df83a10f02 0x1bc4513421d8fca 0x5240c3845d082a 0x15c0ea8187043a) (w 0x87c2f3421d8242 0xe241dd8a951982 0x161c331864b10be 0x1a9434f8c710286))) (q (q (w 0x80424c83ff1006 0x1e043ed80231a6e 0x1efc1d082018fca 0x48402b81d50fce) (w 0x20fc0a887d284c3 0xac6358c1082a3 0x16f45478b89083a 0x1f4a015c4bd1786)) (q (w 0x1a7216cc06907fe 0x244424c8dd7071e 0x2bb2177c7cb0292 0xb641bf82ef01de) (w 0x118450f42ef8292 0xac177436981de 0x75410e802304c2 0x6441d7812100ae)))))))) (q (q (q (q (q (q (q (w 0xb94406402b8242 0x15e1e6819b0986 0x1c3c1bb87390d49 0x204c2018d9d064e) (w 0xea411f80210243 0x15e01580570046 0x9e40eac3a9047d 0x46202bc02b00ae)) (q (w 0x1a9208cc18708da 0x100c193870f1946 0x46401180211026 0x20541d487d906fe) (w 0x46403081d48233 0x8a02bc02b00ae 0x1f640cd842f183a 0x18601580570f8a))) (q (q (w 0x2eb422e81f3086d 0x204a08cc18715f2 0x2a5432488d1064e 0x18426181190046) (w 0x1f1416588130672 0x18601587d900ae 0x1ae405081af1951 0x1f64030881506fe)) (q (w 0x204c02b87c50672 0x307450e40618056 0x250c67089390792 0x8c65484b10956) (w 0x64409483af026a 0xac02b87c50fb2 0x2d540c3406180c2 0x28426880228143)))) (q (q (q (w 0x2054487866111a2 0x204c02b87c500c2 0xed2015c02b0fb2 0x34da015c02b0322) (w 0x1f8202bc45d030e 0x33ea030c02b15a2 0x2864e889cb07da 0x165a09acad1106d)) (q (w 0x1cdc0fc81af9a6a 0x840de8077068a 0x5240c887150752 0x6bc1b789d0837b) (w 0x33f2040c0710102 0xd0c11240a18142 0x78c1ec83d71256 0xdec1bc8c5d110a))) (q (q (w 0x26f41fd85890aea 0x1ec24b80e7152e 0xa1c145828d00f2 0x6bc204802913f6) (w 0x20405080231a6a 0xea401086c91372 0x13343cb881b037a 0x61c01140818292)) (q (w 0x202050c45d08c2 0x184015813515a2 0x206568880e80c3 0xc02030c02b00c2) (w 0x18401587cd11b2 0x1f941d08672835f 0x15cc21641bd80ae 0x8c204847b04b6))))) (q (q (q (q (w 0x61a0eac7d10596 0x13343e881d50be2 0x6f40a485470a86 0x28da0eac061035e) (w 0x1cc073849711be 0x27ec014869b00ea 0x8c48883270b2e 0x31543be80b3030e)) (q (w 0x6f40a484cd0672 0x8962b28672843b 0x6ca11fc70712ba 0x3644e8802308c2) (w 0x198442288d110a6 0x8fc15783bb0cb2 0x35ea0d9c1bd043a 0x275c06c874501aa))) (q (q (w 0x8c488840913f6 0xce43d780b303f2 0x36454f421d865e 0x8fe0c389d10166) (w 0x87411f89590045 0x6f40a481d50366 0x6be03081af0a86 0x6ce4ae83390449)) (q (w 0x6bc409880f0f8a 0x1860da80610056 0x8dc06c8d0f0e6d 0x2da450f86c31416) (w 0x34d41e48a330b26 0x100410183490046 0x174598806b1396 0xb4c3ce86a707da)))) (q (q (q (w 0x20e465a83bd097a 0x2b443f084771a82 0xac04080610056 0xf4c005810e80bb) (w 0x22400289d103f2 0xac0de87e0800b 0x113c69a400b80ba 0x2aac2ae80170642)) (q (w 0x17401583bd0f9a 0x2c0a48061097a 0x22607b844e8103 0x12d41bd85ed01ad) (w 0x207c259820b092e 0x32fc09b410f8f3e 0x54413180cf0396 0xcbc605837f06fa))) (q (q (w 0x3042be41378f5e 0x98c16180cf0396 0x28cc09b84bb06c2 0x1ebc0448023021e) (w 0x64419783350662 0x1964308864f0292 0x1aac42988450d36 0x151c0108a8f0b7a)) (q (w 0x2c02e87d10aba 0x30603084bd0102 0x30451f82c30f31 0x17425e87d10aba) (w 0x306005814900c2 0x198c2c48b870415 0x12d451086a500e6 0x43e3be87c70e0e)))))) (q (q (q (q (q (w 0xaa419388b1057d 0x264456b874482a3 0x3b4087813702a2 0x2444059832101b2) (w 0x1dfc04480ab0046 0x1ebc1a083430f8e 0x52402e832f0672 0x2a3c06080810016)) (q (w 0x22603084bd0b7a 0xf12087c9110ce5 0x184c1618b6910be 0x362444e89bb03e6) (w 0x52425e810f0aba 0x2243c341378046 0x2040608cfd026e 0x18401584bd0016))) (q (q (w 0xac456400b80ba 0x1420240818016 0x1624180210322 0xac00285050045) (w 0x2040a4800b00ba 0x20619c8b04800b 0x2260c3845d0ce6 0x8c040895d021d)) (q (w 0xac0028d570112 0x69a002c00b00ba 0x2574011400b8122 0x204c40784bd19fa) (w 0x17400287c511f6 0x160da80610056 0x179430b82910bd1 0xa9c1d283310ca6)))) (q (q (q (w 0xfec318402b8556 0x1862ef84b280bb 0xc9a040c5190bbd 0x2ff2044c66111a2) (w 0x1c6426380c18272 0xdfc1d484030042 0x43e3f2833f107e 0x2644d684f109e9)) (q (w 0x24d433b413787d2 0x160409b8495094e 0x1dec09c85fe826f 0x2ba0a8c33f07d2) (w 0x2c8c46b81950752 0x1d6408a813b092a 0x118409b87e702a2 0x6441e1833f0046))) (q (q (w 0x1408783e90062 0x43e03883b0815f 0x2b6209ac0af0269 0x10fc554810f821e) (w 0x11842a3803107d2 0x8409a83c30046 0x2be00280af0752 0x4e419f8dcf0a35)) (q (w 0x3bc0b587570ef6 0x1f441e182cb0046 0x141f480af0fca 0x29dc3098aca826b) (w 0xf0c01180ef02ba 0x5461f480570f7e 0xb2c19c81391375 0xdfc49a87d30ef6))))) (q (q (q (q (w 0x19dc63887d2834f 0x69e0d381af88c2 0x18a404c8495094a 0x6f61f483c30046) (w 0x125404c810f091d 0xcfc01181a708c2 0x2bc0a881bd0786 0x43e09a800507d2)) (q (w 0x3bc0b584a70ead 0x18a404c819f0046 0x1f4441b82cb0f0e 0x57209ac3e90fca) (w 0x12943e9415181de 0x1a7c0a887cd0aa6 0x67c01184610f12 0x151c241419f892a))) (q (q (w 0x2643148021034f 0x43c09a83e9033e 0x26fa057c005015e 0x2a3c0ed84251816) (w 0x2bc25e87b512fa 0x2be00283e90062 0x22a087c139143d 0x12f441a84191816)) (q (w 0x5c01b8346826b 0xfa4253888b0132 0x352466f81a5000a 0xde0c880af172e) (w 0x1f92057c4a70131 0x1e4c040419f8f12 0x41c0ec40819032 0x41e3ce803115f2)))) (q (q (q (w 0x61c05983390231 0x6f657188308233 0x15c20eac6a5064d 0xa1c0ca819701da) (w 0x5e465d42039292 0x309c0ac84a90176 0xddc1be8a870ea2 0x198c44982030772)) (q (w 0x1e743608a4b03aa 0x2daa05dc0310986 0x75433188930406 0x26e439a80bb1066) (w 0xd141a083a90042 0x2ee26181070046 0xedc1dd83790405 0x840ea86631126))) (q (q (w 0x8c11a80bb0752 0x2ee0de84c3020e 0x1e4a0bccae31031 0x32d40bc80bb15c6) (w 0x1ebc35c883e8177 0x271406c80f714b6 0x34240ec82210842 0x3de3e8803115f2)) (q (w 0x5e60ac841b1a95 0x130c0bc8a8f0d55 0x2c7421c41d58062 0x51447781c707f6) (w 0xb2c1dc80a30cb2 0x82e35284b2838f 0xa9c10ec4030e31 0x8960b4820a8443))))))) (q (q (q (q (q (q (w 0x17a442288930d36 0x8842f685e50c36 0x3bc3cf881f0aa2 0x1f441988335107e) (w 0x28c0a081c68443 0x1f443cf83350442 0x20fc35c883f06fe 0x3bc0b5875703aa)) (q (w 0x26e416580f70046 0x1f9441887d10a96 0xdc05d84c3099a 0xf342c140f7800a) (w 0xddc4d741d5830e 0x1b9c117819f0b52 0x5446cf865d0d3e 0x9540ea802301de))) (q (q (w 0x15c01884c302fe 0x67e15b87e682ff 0x1efc1d089b902fe 0xdc05d87df00ae) (w 0x1dfa0bfc0f7000a 0xdf43a28179151e 0x36aa0eac0310986 0x78c1fd8cd70036)) (q (w 0x196411e8241108a 0x6e09d83b9152e 0x3b402484e500f9 0x17d466b8dab06c6) (w 0xc9c35286631126 0x2ac0bc87450276 0x1df43e380310efe 0x26e40ea8a8f0672)))) (q (q (q (w 0x8c19c87cb0a96 0x3dc05d817f0232 0x5e600280370986 0x1f2c23080ef052d) (w 0x75404483b68443 0x75626181190046 0x7540a8c15107b9 0x130c08c802308c2)) (q (w 0x8c0bc82211372 0x1405d817f0232 0x5e601b84c301ee 0x13d434f83d70ba5) (w 0x16042a88327143a 0xae462841d588c2 0x4cc09881cb007a 0x1dfc06781d501b2))) (q (q (w 0x6bc0598031099a 0x1f4c24e874506fe 0x1f2c4dc8a8f08c2 0x8c19787af0672) (w 0x1405d817f0232 0x5e401b84c301ee 0x12bc0a887d2807b 0x5e401e80cf88c2)) (q (w 0x3dc0bf81190046 0x1401b80bb0986 0x8842a1843e807b 0x8c54783bf0672) (w 0x2c1467e88ad0d92 0xdc26180bb007a 0xf60da80050062 0x289a05dc13b143d))))) (q (q (q (q (w 0xc420f810719f6 0x41e01b81bc81ef 0x2ee0c3845d0175 0x1d5c253810f014d) (w 0x117451380d90176 0x143f28187083e 0x35c2088a448177 0x78c2f680750cea)) (q (w 0x6c250861b0bc2 0x235c19a823d0482 0x94c2a582c9058a 0xdf40b58cd70216) (w 0x24e200dc0ef0276 0x248460386ab07a2 0x48c2548943075e 0x4e412941198062))) (q (q (w 0x106414d848d0472 0x8241e884ed0abe 0x129c49086ab0122 0x46441f837f1372) (w 0x8c077801b0eae 0x11d40c885510176 0x20c43f2879f103e 0x1401887d1006e)) (q (w 0x6446cc8107077e 0x65a048c03d006e 0x2ee35288930206 0x323a083c5930ba9) (w 0x29e409c810706ee 0x41e1d48021094a 0x1a942c388930405 0x11843c48b1511da)))) (q (q (q (w 0x2ec193411986fe 0x1c4c151830a8177 0x2ec070873516ba 0x128c3a889210d82) (w 0x1e4c4198119092a 0xea401089b91032 0xdc2308235020e 0x1407b80230062)) (q (w 0x32d205dc091007a 0x354a05dc0bb006e 0x337c6a4800901ea 0xc401e81910176) (w 0x30c04e4009800a 0x129453c87bd0b26 0x1444054409d800a 0x1e2427188ed0d4a))) (q (q (w 0xbf417040a986fe 0x13d43bc857f087a 0x82427684f10832 0x1d14490877f07a2) (w 0x26e405484950946 0x24443e980b30046 0x15ac3df87c70f96 0x117408740a98062)) (q (w 0x29a05dc0d9030e 0x107c51380bb0862 0x9343c440a7830e 0x123205dc0ef08c2) (w 0xffc09c80c38832 0x8c05d849508c2 0x2740548339014e 0xf40488009006e)))))) (q (q (q (q (q (w 0x1c0a002c1b5000a 0x24d418488ad0276 0x13041d48b628013 0x180c5cf847c807b) (w 0xa4c03240918fb2 0x196446f8091013b 0x1f9401e87bf06ba 0xfa41f08b63133a)) (q (w 0x2a600284c1118e 0x375207ac49b0655 0x149446384ab07f2 0x3d43a2859f0982) (w 0x267411c87d10f8a 0x130446383e907c2 0x3d43ab403d807a 0x21f432c835d1026))) (q (q (w 0x115a07bc60306ca 0x11fc06c840707f2 0x194c30b86950326 0x5244b383650046) (w 0x14941f0899d0472 0x41e16584c1118e 0x3dc083809d1025 0xfa4054803d0596)) (q (w 0x2674463823907c2 0xf600284c116c6 0x27601e80051a41 0x3582054c0050e81) (w 0x144e1803d000a 0xaac01c40f7807a 0x15e414885ed00e6 0x125c15284670bd6)))) (q (q (q (w 0x28fc20186ef0e26 0xdec1bc82cb0672 0x5243c98819023e 0xd940fa8328820f) (w 0x43e477887d1166 0x18c06ac0d50319 0x16625583f100b2 0x254427c83df0cb9)) (q (w 0x17ac2f28467006a 0x1bbc45780730522 0x1c420084030792 0x205c3c7827500b2) (w 0x17ec08385490e66 0xb2c19c8a3f01f6 0x348c1bd837906ee 0x34940a4811f06fa))) (q (q (w 0x193c5d481ee806b 0x22a401c86110556 0x179202cc1490596 0x12c32c829112a2) (w 0x100c3898059021e 0xb2c40c87931046 0x47c1bd83790672 0x19644a8404b8292)) (q (w 0x9d443e85e500fa 0x205c3c783650522 0x12c2a4851707ca 0xdec07580e5006a) (w 0x52408f8a3f06f2 0x2a419c8d251856 0x3dc165803d000a 0x4e43d64035813a))))) (q (q (q (q (w 0x36423682648097 0x12c07d8a3f0e6a 0xce416582210046 0x32c1b240599386) (w 0xdaa031c64f0d9e 0xeec2d485a708ce 0x15fc031865b0dbe 0xdec4a284a90baa)) (q (w 0xb2c08f837706f2 0x18e2a4878f0672 0x101c07784610c5d 0x254c6a580230952) (w 0x152403181390096 0xea44e1833900b2 0x14260819100b6 0x27401a80a90aa2))) (q (q (w 0x144514035807a 0x105c69f403d806a 0x11b4025c85b08aa 0x130442185bd0e6e) (w 0xce451f80d901f6 0x16616583870292 0x164339845d0095 0x17ec51f802301b2)) (q (w 0xea411382cb0672 0xe1c0a488430b7a 0x1401e88910982 0x34d459a403d806a) (w 0x25c44d483c90046 0x31400586a71332 0x102025c3e90062 0x106025868b0bea)))) (q (q (q (w 0x97402cc4a50131 0xb2c020895d0046 0x228c42183a9044e 0xf41f484c11122) (w 0x8a01ec035000a 0xf40eb404194ba 0x179201ac005006a 0x1b14181403d8ae2)) (q (w 0x196c43e88df122a 0x146a031c37f0cb2 0xaf40a483a9190a 0x171a03ec7e51026) (w 0x21f448a8363173a 0x10204ec6590cb6 0x264247825d0272 0x185c37685c7092a))) (q (q (w 0x1f441d2865310fa 0x2745b38b6b0752 0x1484294852b0472 0xdfc010807d07d2) (w 0x20a43f2883f0a9a 0x142c00284c1103e 0x217c46e85a68083 0x170429584b30d3e)) (q (w 0x126414e8b750932 0x12641d483a1192a 0x1f742a680210b02 0x4b412e878280fb) (w 0x34cc224409d8062 0x34dc077809f05d2 0x27e1d087bf0046 0x27441d8b450e8d))))))))) (q (q (q (q (q (q (q (q (w 0xea43df809f04ba 0x8403e87d907d2 0x1f9c3ee85810a9a 0x1f601a8041000a) (w 0x14a44a7824303b5 0x854194409f8b7a 0x17d445488b31452 0xde416588930c96)) (q (w 0x27a054c11f06f6 0x2a434b8a8d07c2 0x196204fc0210a16 0xce401c83bb021e) (w 0x3de201871a8197 0x119c2b081e30556 0x1b9c24b84f30b56 0x1cf406580a9013e))) (q (q (w 0x47c07d837906f6 0x167c3e982cb0672 0x1e8c2a680210752 0x20544158cf71042) (w 0x10428580050982 0x279204fc07d006a 0x46c086802308a2 0x24dc1a181d28153)) (q (w 0x25ac3e3804904b2 0x1834297864d00c6 0x16040a484990e5a 0x1354479404986fe) (w 0xce4487839f0cb2 0xdfc2c0880b0f8a 0x1264a680488197 0x1404f80a90196)))) (q (q (q (w 0x1f401a80410a16 0x24d409c811e813f 0x76c210812d137e 0xce4067802304ba) (w 0x17d464d40a98062 0x305c1bf85c30df2 0xea411c80a90fa6 0xfa429085290a56)) (q (w 0x10403e809f00b6 0x10601a80050982 0xe1a03ec0051aa9 0x14448807d0092) (w 0x13044518a151592 0x1042858035000a 0x1401a8d1b0083 0x140208740806b))) (q (q (w 0x3ac24880808093 0x196c0a2814107b6 0xe7c25786b912d6 0xb2c19c890f0a5e) (w 0x1242c08d611386 0x104690803506fe 0x14ac4b44035800a 0x1261d482268083)) (q (w 0x1ca203ec1f51165 0x36406f80231802 0x1964422819314ba 0x62040c7bf06ba) (w 0x1f6c3948ce302ee 0x265204fc7e50f02 0x149410340a9897e 0x14941fb40cb8152))))) (q (q (q (q (w 0x1cc05640cf8152 0x3ee30b8194815b 0x41e19d81850631 0xa44158807d0bc9) (w 0x51c0a1810701d6 0x132c26485c280fb 0x19415c8b48821b 0x43e1d487bf09b2)) (q (w 0x204087833f0c05 0x1f9401a8b7f0752 0x15340108d211146 0x17ca040c0050fba) (w 0xe2403e410f8932 0x198432483b7126e 0x1e043ed87d9021e 0x153401083a90f7e))) (q (q (w 0x4e45fe87e50fba 0x17bc083407d9a42 0x2a443098389016e 0x2de0c98309147e) (w 0x2dc083c0d91801 0x1e043ed809f0932 0x1f43df82010fca 0x153401083a90742)) (q (w 0xd404087e70fba 0x15fc0be409f800a 0x5bc41d80b792d6 0x56c0d8825d126a) (w 0x43e1f480310fce 0x64408783690045 0xe8403e809f0fb2 0x2043f383a90f7e)))) (q (q (q (w 0x1f74690854d0042 0x1f601a80050fca 0x288c040c0d9019d 0x98a04fcd3911ae) (w 0x45e04f810f822e 0x46625585931349 0x34e401188d7113d 0xdf42e7873b022e)) (q (w 0x45e40981490fa2 0x27c08b810b0045 0x4643ab833f0fa2 0x1d042a680210752) (w 0x27e414883f1122 0x1a6c1bb8be30f11 0x1c4208bc84518de 0x45c2e5811b8806))) (q (q (w 0x14d440580230292 0x84615854d0196 0x35ca065cd550752 0x45e1be849b008a) (w 0x31545e287c5021e 0x100c13f87af0672 0x1f406580a90a16 0x3382087c005006a)) (q (w 0x2f1426c80650572 0x1d12091c1490c06 0x64a08bc707022e 0xc141db40818102) (w 0x48c04088450cb2 0x1f406580a9021e 0x2060028b7f006a 0xce43e28119022d)))))) (q (q (q (q (q (w 0x2a6201850b04fe 0x198c3be80ad0e0d 0x132c07780e701da 0x21b450f8a210d4a) (w 0x100c0548461064e 0xd403e80cb0246 0x204011800516fe 0x3494183849e8153)) (q (w 0x64404080230152 0x1401a807d0196 0x1f40658191075e 0x1c8a040c005006a) (w 0x21f41b080a98586 0x178a056c3b70cb2 0x52405683771612 0xcb2056c2270672))) (q (q (w 0x2b4011845912ba 0x89c01a809f0322 0xe1c03e8149000a 0x1f404f80cb0102) (w 0x3622040c005006a 0x1b640ff84d5020e 0x217c32c899b0bda 0x2b619c8613108a)) (q (w 0x32e67b81070325 0xedc1bc837b0159 0x1c6c06588450cb2 0x33dc3d188210806) (w 0x841d487d30672 0x20ac2a288390a9a 0x2b416c8022815b 0xea43e98cf70aae)))) (q (q (q (w 0x27c415854d0042 0x1401a807d0102 0x2b609c834c8103 0x16a41708407005d) (w 0x1b9c49089430c5e 0x42c6cf84951a46 0x8c18384610176 0x35844e184eb0672)) (q (w 0x2dfc12a84bf0322 0xc419f84bf00b6 0x204002807d013e 0x2574024402f806a) (w 0xc9c34d89070096 0x210c0eb84470046 0x1403e809f005e 0x5ba017c0350102))) (q (q (w 0x56c0d880498ade 0x2972025c0310322 0x1f4c19c822f037e 0x198c449864b0752) (w 0x12c01183270d4a 0x20ac68d854d0042 0x1404f8081005e 0x35ca017c07d006a)) (q (w 0xbc1bf804b899e 0xaf4409803500fa 0x12a040c02f0b76 0xce43e2804b8932) (w 0x119c030409f86fe 0x1d426a85dd0df6 0x23bc42281970636 0x43433088d10cb2))))) (q (q (q (q (w 0xdfc5b3865b122a 0x364600886e80c3 0x100c38780610177 0x133c3e2878b1016) (w 0xdfc04f8b670cb6 0x18405d830880c3 0x27c5b3865b099e 0x8404083a906fe)) (q (w 0x1403e802f1a8a 0x196a030c0350322 0x1ee204fc90f099e 0x1c142718a2b07ea) (w 0xd043e2877d0932 0x11841bf83430672 0xbc426887c48177 0x2041d484610176))) (q (q (w 0xbc6a280210a16 0x15440c8800500fa 0x270a040c0610046 0x349424c8d6118e2) (w 0x18401180810e82 0x1f4017837f000a 0xea404f822680c3 0xbc6a2802106fe)) (q (w 0x22441c3819100fa 0x18601a800500c2 0xc40c8815b0091 0x171c2f681688093) (w 0x149c5b5852b04b2 0x8e448a86590d36 0x184442283350662 0x3bc52e830904a6)))) (q (q (q (w 0xea43e880490046 0xfa40108bfd0272 0x1e7c41487410a9a 0xc22024c37f103e) (w 0x125405b4081815a 0x15ac5da8b890672 0xfa401881b104ba 0x64c09c8a76813f)) (q (w 0xc0a28362815b 0xb3c458863f04b2 0x2adc05680e701da 0x198c44985f516d6) (w 0x1df448883270d4a 0xd0c19c83410f8e 0xe1f4850b06fe 0x8c001808916cd))) (q (q (w 0xdfc13f83a9013e 0x1f401780610092 0x2aa2001c005006a 0xfa420187111b16) (w 0xdfc00180210a9a 0x1403e802f00c2 0x118418380808007 0x13ac48783390046)) (q (w 0xc25f8d611386 0xdfc00281910092 0xd4030807d005e 0x9742b78b128007) (w 0x234419380230362 0xea4113890f0cc2 0xd401785bb00fa 0xc444881d71086))))))) (q (q (q (q (q (q (w 0x6d403080050006 0xcd415683ba8007 0x193c1768360805f 0xc2406b8611009e) (w 0x2f2201aca1f0326 0xdfc197857f0082 0x1f4c653888d056a 0x15fc48b40418166)) (q (w 0x1862a187928093 0xc7410b81d10729 0x1f61658c250282 0x2b205bc46f13d9) (w 0x163c54d40ad90ea 0xc9c23080ac8177 0x160440940ad87d2 0x22a065c569102a))) (q (q (w 0x101200bc017017e 0x3140ef8ad9010a 0x84364854712fa 0x2d6c44540bf8062) (w 0x3522073cb61174e 0x26e408440ed8952 0x43e206856c821b 0x8c12e80590a81)) (q (w 0xd94329861714ba 0xb2c29085290472 0x332208cc3e90982 0xc92091c0f102ca) (w 0x59c6bb412d88c2 0xb2c66480ca8263 0x4ce210852c8197 0x123c2038ae9132d)))) (q (q (q (w 0x4cc33f83ef0912 0x50654786a68267 0x1fe2099c8a50265 0x20520a8c9250c76) (w 0x169a0b2c73d0f52 0xb2c2c08b1101e6 0xfa4018811481e7 0x59e1238020822b)) (q (w 0x9420b7c2090041 0x9fc1d7417784fe 0x5f614c802082f3 0x2d4a0bfc2b30041) (w 0x9fc5b6418584fe 0x6465dd8020831b 0x30ba0d7cbc30041 0x9fc5b141bd84fe))) (q (q (w 0x72e13f897c837f 0x9da0eac27f15b1 0x9fc58b41ef84fe 0x8066cf802083ff) (w 0x82101cbdb0041 0x16f401042079706 0x8561f180208413 0x158a10bc27f1971)) (q (w 0x974010422184fe 0x8de13f8848846b 0x8211fc2b50041 0x9fc0884241951e) (w 0x6a613f81a88223 0x8202dc27f00b5 0x9fc0a9424394f6 0xee01d802082a7))))) (q (q (q (q (w 0x5c203fc07f0041 0x2fac010417184fe 0x66613f8198848f 0x82086c27f0219) (w 0x9fc05f400b8016 0x46608c8020817f 0x82081c27f0205 0x18a401041418282)) (q (w 0x1060208020849b 0x8204ec09d0041 0x4046ae4021813e 0x12e466484bc813f) (w 0x118c0c380128203 0xc413425188ba 0x52e0a581e284a7 0xbac0fd81f506f6))) (q (q (w 0x644588835f06ca 0x196403288ef10fa 0x2e5c07a835d0e7e 0x1d6c19f84030ed2) (w 0xf8411c82cb0ed6 0x13040df88c70a46 0x23343b687750ec6 0x94c29a830d0006)) (q (w 0x13640c8806481eb 0x126c1be804480cb 0x1c04032873f1a76 0xd7432d854d0806) (w 0x142c19f8769076a 0x1dd412980f50ec6 0x1b8a022c0030eda 0x14a429082390a56)))) (q (q (q (w 0x1b1c04f406587d2 0xdfc3b48bcb12d6 0x25ec03280f58eee 0x1ddc1bf82cb0982) (w 0xc3446680450ec6 0x4a0c8c0030eea 0x234401081e3864e 0x1dd45b386610a9a)) (q (w 0xc3b1837f119a 0x86001876d076a 0xed43b488cd027d 0x1dc43b187770042) (w 0x1142a281910006 0x86001830d0eda 0x6fc6c24045944a 0x64601080450982))) (q (q (w 0x1a6c4d483c9166d 0x11841f483271332 0x7d66c28020837f 0xc620dfc08f037d) (w 0x78c06780d90152 0x23bc19c8191061a 0xd7433088d10cb2 0x2a60fa8609008a)) (q (w 0x2a40fa8403031d 0x17c01040a9808a 0x1d6404486ea80bf 0x171440540cf8672) (w 0xb2c2c080f300ca 0x125405a40658982 0x6c45da874f0272 0x300205ac3e902b6)))))) (q (q (q (q (q (w 0x202c6eb884b01fa 0x1941938013016a 0x245442f88d10a9a 0x1984477887d12be) (w 0xdfc32c865b0cba 0x7d451e8d63121e 0xce40548021061a 0x19620180108043)) (q (w 0x20a2010c0450042 0x18e2010c02100be 0x2ff4439404588d6 0x2b1202fc9bb0272) (w 0x81c1f481190952 0x11cc0c940a98982 0x2a4439880b1282 0x11400980ef0e9e))) (q (q (w 0x71205ac30d0042 0x15143a980a9041e 0xb2c077816b016a 0x8402280131146) (w 0x840978045861a 0x12541bb806e8153 0xe1c439868f0612 0xb0c3aa84070f7a)) (q (w 0x3bc451802100be 0xcdc618873280bf 0x17e010805f065e 0xddc5d384770611) (w 0xf52037c06f169e 0x1bc25480b588ee 0x3bc451810b0ea6 0x1be010830d0026)))) (q (q (q (w 0xcbc19b8c310e6d 0x4c02f854500de 0xc3441380450152 0x32646c281b90042) (w 0x740e8803c808b 0xf6320843914ba 0x26cc1c381390d65 0x2d9c32c887d0606)) (q (w 0x114243882b06fe 0x2c1a02fc8270596 0xdfc460803f0472 0x11402f85451072) (w 0x209c45182cb0982 0x17e1f480ae807f 0x21cc24c85550145 0x27f41bf8545070e))) (q (q (w 0x209c01f8ac9041e 0x361445184c1008a 0xfe51281b91932 0x37c00980b70e65) (w 0x1be18680d901de 0x6c45da813904cd 0x13c0b440a987d2 0x1a6c1988b6b0aaa)) (q (w 0x64c42283090cb2 0x2a40098bfd0272 0x15143c7881700de 0x9aa027c37f061a) (w 0x31469f800b046a 0x92c0108031009e 0x2e0228a15007e 0xdfc005804b070d))))) (q (q (q (q (w 0x114451824b142a 0xbc2005cc99007e 0x3614005403f866e 0x2894413400b9932) (w 0x2972005c00b036a 0x2f410240458182 0x8d408a8aa90f06 0x12e01883e9013a)) (q (w 0x1e0c027c3cf13dd 0x1d4066406f929e 0x266c45b82f50712 0x198c4498915188e) (w 0x1a9434e81470286 0x37c24c84b3164e 0x1c2403780758e52 0x1f6c3c082090806))) (q (q (w 0x12c3ec87630fce 0x842ac87dd0a9a 0x1002025c4c10016 0x11e403883c907c2) (w 0x241c46f8197089a 0x1be352869b1126 0xfa45d386930a41 0x1bc259409d8982)) (q (w 0x2743ec84990812 0x1d8c025801301de 0x2c2ac830d0fce 0xe0c22a404b8042) (w 0x8d4209852903b6 0x1e92054c03107d2 0x3e2057c94f009e 0x2bc67b873d066e)))) (q (q (q (w 0x126437740af8eee 0x1e3429483e10cfe 0x2de4a7804f03b6 0x21f424c8659119d) (w 0xb2c0d6816d0e5e 0x1c7c19b813e817b 0x2a405b80bd0ed2 0x2a4057846b0ab2)) (q (w 0x12c165855908d6 0x130410480210016 0x33dc20482d0815f 0xb2c3bb882b102a) (w 0x22744728302816f 0xf8429585f6817b 0x35fa060c5290a46 0x11c42da85b70b3a))) (q (q (w 0x1ae419780bd0e5e 0x33616580ef035a 0x234432c86ed04d9 0x302079c65310fa) (w 0x3cc1af80f98472 0x3345e587690812 0x27405b837f035e 0x142c18680af0026)) (q (w 0x8400584c10ab2 0x3472057c04b0596 0x12c057854d00b6 0x8400584c10ab2) (w 0x344c07183848097 0x2be18680130e52 0x1a2c19b80e30f09 0x12a05bc1650e7a)))))))) (q (q (q (q (q (w 0xa0c3d9404b9b0a 0xdfc24c80f306be 0x1f74415880b0596 0x1564025854d00b6) (w 0x12e010800b0982 0x13742f680d71209 0xc246c482c506f6 0x1cf202dc0ef1376)) (q (w 0x16c19783370176 0x19644cd8b27092e 0x1c6c67b80ef108a 0x1e8c41588150926) (w 0x843f388210eee 0x82a02dc30d0026 0xd4c5a481670402 0x11c42c880bb065e))) (q (q (w 0x126407780750042 0x1f6c3b187d90e12 0x1d618680130f02 0x23bc54a80931885) (w 0x338432c814504ae 0xcbc1a98b670612 0x202423885910176 0x5ca049c0ef06fe)) (q (w 0x24c3978bab08c6 0x1e2c404880b01de 0xcbc09f40938ed2 0x118c17840d78176) (w 0x1bcc576871f066e 0x4bc6c2801301ae 0x1d40498021061a 0x36142018b9500b6)))) (q (q (q (w 0x12c09780130ab2 0x16e18680210016 0x35c3998323007d 0x15343ee8b951016) (w 0x4bc2ac805b0782 0x84005830d0096 0xfe6c28b968043 0x194005404b8806)) (q (w 0x351451e400b8042 0x16e1bb8bd48043 0x19619b80e30d71 0x141a03ac981076d) (w 0x1184234409381de 0x3f60098d850eea 0x61c22e8d8508d1 0x2c01b80fc8217))) (q (q (w 0xdc186810b061a 0x129c63d40fd8016 0x1dd44bd80f48217 0xcc085803b01eb) (w 0x201c07e8b971a92 0xdc3b1830d0eea 0x4a019cd850016 0x1ddc0cd835d0112)) (q (w 0x1dd440380a1095e 0x2c01b8763061a 0x36741cc8b4a8077 0x4ca07ec129048e) (w 0x1174408895f092a 0xdfc257865912d6 0x1ddc4bd80f5121e 0xc343ba880701fa))))) (q (q (q (q (w 0x2241ae40f58596 0x118425787770113 0x34ec10286cc81fb 0x86c08f80d90272) (w 0x4c07a873f06fa 0xc343ba880701fa 0x2c01b8763076a 0x333c019cd850066)) (q (w 0x1984050886881eb 0x4564e383bb01fb 0x21c3a984650435 0x2c01b8bdf022a) (w 0xcc07a85470672 0x33040f989c0810f 0x217c45984450202 0x1974477890712be))) (q (q (w 0xa1435a41158cb2 0xde44a4862d03e2 0x102408a822f0776 0xce416584cd0a16) (w 0x4c40df86a6822b 0x12bc41c8115101e 0x34404380131a6a 0xce42a387971036)) (q (w 0xdc0198bdf061a 0x20da043c0f50016 0x21e01980870a8e 0xdc01980db17bd) (w 0x22d2043c0870016 0x198c32585f50502 0x15dc3ec40f586fe 0x67c0f7819b067e)))) (q (q (w 0x15e3f283a100ae 0xa242bf805b06bd 0x21f44af88b30ad2 0xb2c1ae865911de) (w 0x1a542778ca480b7 0x332436a86d30cc6 0xcfc00988130812 0x7bc25c805b0336)) (w 0x2c019808700ae 0x5b861a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16644522015),(2,136354945515551),(4,5111761502068101268210215920328726),(5,129208052826167),(6,139104932995288),(7,15705358495),(8,1179681),(9,14362787926),(10,4422025862301046253849942012715033),(11,71032915135891116089598066),(12,20106601902529836385319151595296096281),(13,1271294940597079006938285885404485231847923741),(15,41210408755635531213860133589288747037),(16,76170813119867128545402912),(17,14362820694),(18,8670987616130876752011),(19,9187564034427402395801),(20,2332739578539273610330769465819168),(21,10505725093934137828693320891634392985916177260554),(22,1058472920454586482),(23,1441214006856851488),(24,1794187),(25,9150643508734669021230),(26,1260128231120644648743629255047734877374070806),(27,1117021915707818015),(28,2066251526631850197006),(29,614091105936987868801058398240),(30,3457004807909685036328169793717562286308327455),(31,9664053281),(32,5111783787106088913442640075538464),(33,3624255521),(34,86446867058496780321947679),(35,71946777681972486200700469567958466566),(36,1121514517064523893),(37,16173613089),(39,14429659271),(40,170159794802573447013452860155303324549146),(41,8855491097759551512599),(42,8117400657879807271056),(43,41210956511948512905810177971624206368),(44,1139539913039495302),(45,76473708734134029969186848),(46,1346594981489491974),(47,129207314391174),(48,15704399907),(49,97020909228056959447949343),(50,37783175005939721771941913),(51,102265185058849),(52,1135043459901522009),(53,1058456975187476648),(54,136904768463029),(55,874013476387028890214644047894),(58,26296350438138848754270239),(62,421969244703354975981790823339307602886662),(63,8523368626444944392215),(64,6511195727108971237884906900283414),(65,131953946181686),(67,9150666053675605975095),(68,76473450479681262028513312),(69,71032915243979706371031154),(70,792357796619918102712984354848),(72,104580127014836858540998687),(73,309511306134885213076501815325),(74,27506087995559712257204246),(76,1058466873409618054),(77,138549069316129),(78,9187564045425606090867),(79,704545),(80,127006076248153),(81,34758831188952051725107226),(82,284754017687187867269845041178),(83,8523382168577357643807),(84,8670987648570295509038),(86,71032472121247134612971542),(87,5111707026661743595423013313896480),(88,2332739577330310879197648960995359),(89,14564114486),(90,41377089686916924467510191962215153695),(91,623987671865369363828435247154),(92,136904365465714),(93,136901546942578),(94,309512516093740512981907931167),(95,1080984319575351343),(96,581900129045392941349270601788),(97,120960977158258),(98,131956093378672),(99,8707845090874372104222),(100,4766938253766190357717882698653718),(101,7505115550092362003010017387044919),(102,338961284868618912952945665364519935016991),(103,623968932482134142754568462368),(104,131952066846832),(105,75264635322574959376261330),(106,8117414155484147163276),(107,75261277537709852939739168),(109,129208119713825),(110,9187577556224219463794),(115,1121528814138876123),(118,1139532216457740321),(121,95212095336201291928395808),(122,130870832177248432049020975),(123,138554639351824),(124,581900127385037355377347756075),(125,1932061834408574990),(126,1445782486462177312),(127,16174481441),(128,916146661986501892092209881143),(129,1085496156211109903),(130,1053922034511650863),(131,118207768576023),(132,15704342561),(133,129207314391187),(134,15703859233),(135,916177787546131378791088799762),(136,86869069389854),(137,396364601467592726),(138,21468381199083842168729384889822212298459608006688),(139,30243101316563776975130216719710421018),(141,132506587021328),(142,12618550336945597931607),(144,5132063720829809749205258435158048),(145,4125794409231288888138392282597397246993645578),(146,792727004046802990),(147,16108044447),(148,139104395567159),(149,66801121247808167515127942),(150,309521584070616979804631875616),(151,136903627587698),(152,129207314407563),(154,8671010166566418825330),(155,343043676614461045477393701543554868510752),(159,562999985160257568),(160,72544072590533593691717678),(165,2028466283285891480484579008274438),(166,9187500967539676381337),(167,9335174030107346280562),(168,76473745587089785239273586),(169,71032952232041246001872943),(171,138554572242991),(174,127243907144467899847467030),(176,8671010164365583343730),(177,8782565638935489725668479102959648),(179,129204227498030),(180,123323420671525002588905504),(181,265739867886166038),(183,127004801294382),(184,581901642268855946319240413231),(186,12618090910408166268950),(187,837764100167647279),(188,102266796490799),(189,4464503909245084024863),(190,11476787246),(191,97318390079534),(192,1017893789396680818),(193,129207314636957),(194,8560329705972183662639),(195,15503917271),(196,8671010155020405497970),(197,37782621630646255477915682),(198,9187564043226314375215),(204,8671010166566418268207),(205,1139543212648358103),(206,16711999703),(208,1121530463137489065),(211,9150666024529219026975),(212,9187564045425672339503),(213,37781145737985875882885152),(217,8523233498112540991520),(219,594277112176903336191318024217),(221,1414163272303001611),(222,75264524642109965081051183),(225,9731956782),(226,39881261899389527615064919489227513878),(227,10505680474749223881622529739658394045558305316882),(228,86745039725303814443991066),(229,1058470171944370223),(233,262473513392659557448776220682),(234,71032472414011353874718767),(235,16108044518),(236,91819019944070),(238,136903291977842),(239,124804368777350),(242,128655343173679),(243,95117554827398),(244,11806163930994289352719),(247,9335137998015013797935),(248,194620672491619),(252,15503909017),(254,10847144907794660253702),(255,623997044324487282064853745711),(256,1072107455434755999328456925206),(257,1121523315976249390),(259,1139539913509019694),(260,129207784005678),(262,136903627522162),(264,6641625090540632916001),(266,1044962122310950958),(267,1040455773166420015),(268,1139547610627752038),(270,136355616063504),(272,38386042735230309766233806054984925231),(274,130579042646879892885135392),(275,131956831862838),(278,10670751777),(279,1441218405239021600),(280,224307486441571),(281,465521978768795551508016021619),(283,11806997150253546070048),(287,9187564043225642967086),(288,127008760717358),(289,797232252403957793),(290,10994736881380184383498),(291,9335137998015349202990),(294,127007150104622),(295,1058470170803527819),(296,127005807550489),(301,2332739577330310856679650824142879),(303,76171514199764861837590708),(306,8634062633576149729386),(311,1058470170803470504),(312,76472675203001664684875808),(317,71636972226331059042861204),(318,76473265746556739791331473),(328,14351814606019314769930),(330,1558295504352665629),(349,128658296782878),(350,1135043460169924701),(352,1135026417538400280),(358,1121523314097201198),(362,9335174029561348718773),(363,102816485367922),(365,27808651527870649867649038),(366,100617327632498),(367,842271545871089778),(368,837769598330101906),(369,1042420474522404676952757035030),(371,284753715345052498620337020950),(379,9335133469124001595504),(383,16711606407),(385,11585118278274758623263),(386,139104396075069),(387,8634112154476527411223),(389,562998335892750368),(402,2535600816706494298560097637646368),(403,193522167373856),(409,123617129618052973334986786),(414,136904366055538),(415,139104396075227),(421,139104932528281),(427,1139547610761887932),(429,20871577632),(430,96723400707168341942788128),(438,1139547611097555176),(448,3514711),(450,5111707018196643132216373019934742),(455,126035128862779262621941786),(457,846816880043695580120248672326),(462,1085496716369961130),(466,6368961373795883984928796530057262),(470,71947000857817277339193358803594903574),(473,1139547609419415733),(474,16174530593),(479,136355549888632),(481,129208120205527),(483,220458792878152),(485,1468229558448218118),(499,235851149991961),(501,4560672553392917500983468556426638774195453983),(519,136905372786872),(522,14430134386),(524,14698569842),(526,14161174642),(527,120410953375858),(530,120410684416114),(531,129208120172658),(537,66796509210442440751923222),(540,93695994163116321102151711),(543,1080984316354281584),(551,1058472920454709362),(553,1932094823784398922),(557,1139547611298889960),(562,15503908887),(571,8855419042361449373723),(573,284753715345052498620269723679),(576,708172432675303158779747164191),(577,74962256072979097403523103),(599,37783396492985339040170016),(603,4464634533977927385120),(606,129208120270962),(607,15705358563),(608,15436898419),(609,15705333875),(610,1666451723256750181),(611,2213820975621899239441),(617,138554573144188),(619,247725469376651278),(631,6490997545790706143305672766193696),(635,544750443145480824945900683408),(637,15053047625036465766440),(647,189339458024678531891439141770923914436534361813303328),(654,247724369865023502),(655,12987642854854053068816),(665,10200817688),(670,284752808613717738307371589657),(671,9298244509318241452204),(679,1121523315305160857),(682,4612194975766842581024),(684,139104932995307),(685,623994622155652312844783050778),(688,222657816133704),(696,14351832620417824284678),(706,1540278906819895321),(709,4125806661722910743014263376384913609589063714),(710,139104933027954),(711,16712114290),(712,1121515066619011186),(715,3357703770620087754766),(720,139104932921528),(726,1769933346462318598),(727,14942272545964605792262),(735,1053968766440915078),(740,9335174030106943537182),(742,247724370334834713),(743,270246216292581401),(749,75264524664630714949877933),(754,14315123789751604543522),(756,963203790936997240536834424849),(757,1747451637243011144),(758,15089887040847405711394),(759,3449143),(762,3547451),(766,1058472919313989746),(768,623992508712264876925814833183),(769,981886983817388059),(772,136354877866031),(779,3514655),(783,14794739135668052885538),(785,1765472633694765102),(786,12618482721376321060879),(787,3186983),(790,3187043),(794,3383599),(795,3481903),(800,10551929453568162258958),(803,16926990828139693249576974),(805,3547447),(815,623991298790492225148673056790),(817,3547457),(819,9335174026812368273522),(820,3219811),(827,37783396492987540009615392),(829,3187027),(830,69519064447542895225200662),(831,711649014735487006),(833,1414199006430904362),(838,9003002018649632645273),(842,3514715),(848,75262495293066586417733690),(849,1540278906014588953),(851,1080944184179867760),(852,1139547611097399454),(856,61356343022191452939870230),(858,284755831075917288663650066470),(860,37783174879837282938126358),(861,277331515939561726010775109666),(862,129207314407581),(863,9335174026812032729202),(864,1053922586415644778),(869,6973711533054328791094),(871,3416435),(872,3449203),(884,98968060395688),(885,1441184320109936669),(889,963870386419859479),(890,139104932954331),(897,131957100085276),(898,4612095894375950057504),(907,8855256894083166822423),(913,139102650777714),(918,309519769796236659144075239438),(938,1139547609016713330),(942,24898142240),(943,34760011924705551143452694),(953,66523607801873),(959,819735405792378934),(961,837749804301860922),(972,15168061554),(983,136351656902713),(987,131953609588783),(1003,76170960220905473531322400),(1026,1139535512979595432),(1050,124259512041586),(1054,1139547610761887858),(1058,3383583),(1062,12987642854854590390304),(1065,10551947470165694996502),(1069,14429634695),(1071,3449209),(1073,4612199478816646881294),(1074,1058473471284658290),(1075,4612172457768638611488),(1079,8043600154838469697559),(1081,8486484160886587252763),(1086,3383611),(1087,120906233110589794748743762),(1088,10201727009),(1089,1139544862251368668),(1091,837771247731761298),(1094,1121530463808970968),(1097,3547423),(1098,131951999451169),(1100,11179118752074287013902),(1102,86441553801713007995387935),(1109,1288079525166702606),(1110,131957100331066),(1116,126456051449903),(1117,139104596893867),(1122,1121511768218574962),(1124,270241818246037521),(1125,128655074705455),(1126,1116992773749678110),(1128,3514721),(1131,19260997664),(1135,3383643),(1136,1139547609687761010),(1137,2842939),(1139,707150362641645626),(1141,50581494693917),(1143,3383607),(1146,203963433877536),(1147,2629943),(1148,1445686270402805782),(1149,131957100593242),(1150,2810167),(1151,1292563883072208918),(1152,3449175),(1155,3383639),(1157,2547999),(1158,7896026205551691227270),(1160,1117010367546597430),(1162,3416445),(1166,1139547609419415666),(1170,1139547610090455154),(1171,1121528813870317682),(1172,74959267578856266007511130),(1173,3416411),(1176,12765664863547799822362),(1177,1139547610493419634),(1178,138550948626493),(1183,131957100101662),(1188,14315123789751940145186),(1189,2066251526631850164238),(1194,15089999657227509891106),(1197,1441182670238515217),(1199,3383667),(1200,3039553),(1201,75264524642054433703165984),(1203,284753715308100463677694885914),(1205,4612208486565724749856),(1213,9298275992726473170974),(1215,1117021357562339383),(1217,13651153631026661179442),(1221,136349642858551),(1225,127558852329607),(1228,129207314727054),(1229,1441182120080048145),(1230,1139543212648317098),(1231,1666466560019808306),(1232,139104932561053),(1234,1139544862318485724),(1241,11585073225236054728730),(1245,26296202859679909463449626),(1247,129207314825370),(1249,128658296979510),(1254,819754099772031030),(1259,3357703783266283421725),(1267,15168381042),(1269,139102986346675),(1273,777500097263769101223275757627),(1274,136905573990569),(1277,284753715345052498618726211606),(1279,409875946682949654),(1284,37781108803954884980383758),(1285,1099007517198532722),(1287,139104597278893),(1289,986399381619105906),(1303,35063091961364546388115530),(1305,129208120189042),(1308,1139544860908757149),(1310,138553901154351),(1318,1121528813870096557),(1321,1531950),(1326,10551929453568162258970),(1328,136904768725208),(1329,136904768422041),(1330,5050894460773731803735194545209366),(1333,27649605664),(1336,118211594502279),(1344,1121523315976364201),(1345,1121520564311597170),(1349,986406529988247702),(1352,27808651527870649867649046),(1354,11437373169657520209951),(1356,2029358041783033077782),(1366,1666466567536140370),(1367,1139547610761625714),(1373,931039717331005828323848421453),(1377,1139547611030438108),(1379,9335169523759611019379),(1380,1135039063265132763),(1382,94906506713487256041439262),(1386,414379548256632861),(1390,7969943800529709899926),(1394,1139547609754959986),(1397,1558357077675171922),(1398,4612095878431219376150),(1402,23624130592),(1406,1139547610493157490),(1409,1139534963089514610),(1410,131957100298294),(1412,139100838666354),(1414,1085496717980688557),(1416,11437499272096421175334),(1417,9298240006262598221958),(1421,1499182),(1429,1121528813870399654),(1440,98967590625448),(1444,837768498281513018),(1445,810742502202261534),(1450,23624097824),(1451,136901546647641),(1452,238056682946592),(1456,136905372786909),(1459,1441220604195176480),(1461,1441220604195110944),(1463,1139547610493149365),(1464,1139539913106481325),(1468,1139539913106366621),(1469,27506087995559712257204238),(1470,1139547609419292786),(1472,1139539913509134509),(1474,15827824379233628250182),(1476,80273610948722),(1477,138553096110173),(1479,75264524642054433703157792),(1481,21542666272),(1482,136904970035314),(1483,10604380193),(1491,15772377305),(1493,981868287690743863),(1496,37783396492986990253768736),(1497,136903694680245),(1499,65289927304997659861041304),(1504,112443752373287390525800530),(1506,8043618185727237677083),(1508,1121528814205984944),(1509,1135026963468754974),(1512,139104932790441),(1513,128653464035358),(1518,1053959970750283865),(1519,131951998918686),(1520,9335174016363585175666),(1522,1058472916629209118),(1530,562999985160183839),(1534,15772377242),(1535,1121530462130839705),(1538,9298240006267967209642),(1541,1058472916428152946),(1545,124806650757288),(1546,98967590600871),(1550,1117012560395837527),(1551,1544798451580813362),(1553,1040418382992457758),(1554,11437499272096421175318),(1556,1139547609419391129),(1557,15705358383),(1563,126453501255696),(1564,7896044219949998620695),(1565,69518842685763405895426071),(1566,1035926881885814886),(1567,9335173996571838972018),(1572,1121528813870055577),(1579,1589803657770450986),(1580,96723215973965194959642656),(1587,1135039057962598461),(1588,136904768684089),(1594,41875732783973081707533576202543693854),(1595,5111783787106089075626652821880862),(1596,193522435842080),(1600,9187564043223227007144),(1603,126454440779806),(1605,1121530463808970936),(1612,16108011567),(1619,1121528813870317752),(1620,8043744286519219970071),(1621,26296202859678810354483231),(1622,3209985700644386029599),(1625,96722773211589328304013344),(1630,10470162465),(1632,1693419987324821559),(1634,8117414157133615931532),(1635,1080962878159519856),(1636,111829881506892948957519927),(1637,9298244509318241558704),(1638,1135035763588415581),(1639,131953878057007),(1640,1121528813870047385),(1642,50029859676174),(1647,10604445729),(1648,981883686357368922),(1652,1135043456009175133),(1653,1135024764043100249),(1658,119857371365409),(1659,9298140900131283918875),(1672,1080981568514555993),(1673,963872585039945786),(1674,252227419736555537),(1677,138554170458236),(1680,128658297012282),(1682,128658297274458),(1692,1117012562409136157),(1696,6752071330962855952415),(1698,69521278119894779471192096),(1700,10604478497),(1702,126454441230369),(1713,126456319918127),(1714,128653061382168),(1720,139104597270716),(1724,37783396492987540009607200),(1730,1302574),(1736,16108044335),(1738,11807033199947459985440),(1742,139104396075196),(1747,1855551769913196576),(1753,9187564045425672847533),(1763,1139547609688113333),(1764,9335137963375833579550),(1766,284753715308032908034016804895),(1768,1558366973212639306),(1771,1585335794418778144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563851 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc160877301ed 0x3de19c818708ba 0x33c08a86bd1029 0x4c3d1882100d2) (w 0x1b544c140cf861a 0x12bc35c80f50882 0xce407b8013019e 0xec165800b061a)) (q (w 0xa0c62b40cf8066 0x117440987051bae 0x3de1bf81870786 0x2ff2047c08f03a9) (w 0x11d4018808f1252 0x21f40dd8122822b 0x3d432c80e90daa 0xdfc1658b670d72))) (q (q (w 0x2524298886681d3 0x1abc31685610bda 0x1d7406540f58d5a 0xcd419880f503e2) (w 0xaf4014845f01d2 0x3dc00981151026 0x33c3cf881f107e 0x15c165805b0076)) (q (w 0x2c266850b061a 0x19a019c033010e 0x7dc18e403b81b6 0x36c1da405781e2) (w 0xce00580870066 0x2c01b8d8517c9 0x584110405b8066 0xb625e802d089e)))) (q (q (q (w 0xb840f6850902a5 0x12f42a380d10f32 0x7bc043c03717ca 0x2c019805b097a) (w 0x21c6c2405b861a 0xdc0198be5061a 0x107417040878016 0x15fc0c28a0b03da)) (q (w 0xce466085a909e2 0x2f94016801308c2 0x12f43cc830d006e 0xc5a065c0330016) (w 0x198c32583bb050a 0x1e6416180cb0dce 0xdc5f28d85097a 0x32e19c800b0066))) (q (q (w 0xd7c1b0823b0295 0x29ac477887d00ae 0x4fc02bc3350662 0x20fc1bf87990586) (w 0xaf43f2879f103e 0x12f409a80cb1026 0x16c6c2802d0026 0x2c019803717ca)) (q (w 0x23f418d402d861a 0x22c4438adc80b7 0x68a045c4bd0f32 0x940038c0b02e2) (w 0x3fa003c4bd034a 0x1e6400b80070116 0x2f946c281a5097a 0x21c0168a33006e))))) (q (q (q (q (w 0x1e186800b0066 0x1aa00bc46f030d 0x11c4614402587d2 0xce2528dc6805b) (w 0x81c1018025174e 0xc34003800b02f2 0x2c0ce8006806f 0x2d246e68ce0810f)) (q (w 0x32e01680068117 0x4c68980150e51 0x1e2c017858a802b 0x52436786591012) (w 0x26ec32288ef06f6 0x541658c2500ea 0x71404582eb0196 0xc34043801301de))) (q (q (w 0x16ec2d184cd0a16 0x81c00580070406 0x1bcc23182e6805f 0x67401680130e3e) (w 0xbc3b18b4b0ed2 0x5e41038203006e 0xbe18680070016 0x1c0128ba70765)) (q (w 0x2c0bc82070406 0x1ac201bc30d000e 0x2d24670806b0812 0x2eac23d801480d7) (w 0x1ac1d980cb08ba 0xc34043801301de 0x81c00580070406 0xb438f406b865e)))) (q (q (q (w 0xcdc01b806b1696 0x80c103802f065e 0xc34003800b02f2 0x9429c86f4805f) (w 0x960038ba70066 0x1c0128ba717a1 0xce21580d2804b 0xde2cd846b1b8e)) (q (w 0x283a035c00b000e 0xce23585990066 0xb32045c00b000e 0x1c00580cb879a) (w 0x33c0458c12819f 0x2684301406b80d6 0x1c03a89bb06ee 0x33e01680148117))) (q (q (w 0x11ec3a684ab1471 0x22c19783b308ba 0x166c06782cb02d6 0x94035801301de) (w 0xc340038179005e 0x10246e88b78819f 0x22a048c7d90122 0x80434b80910596)) (q (w 0x149c1f0801301de 0xbc03581670a72 0x22e1868179004a 0x1a4436b86d11781) (w 0x1f64048861f0812 0x95c2dd87810fb6 0x2eac20480948123 0xcd419880910696)))))) (q (q (q (q (q (w 0x149c1f0808b065e 0x12e42d1853902ce 0x94035801301de 0xc340038179005e) (w 0x153c22e81128117 0x1c3ec80150812 0xc3400980ef0016 0xde4367858a802b)) (q (w 0x1914404878b06f6 0xb2c61280c900ea 0x168c266850b002a 0x1ac00980ef0b76) (w 0xb341e48213061a 0x307a048c00b000e 0x117400a83930596 0xcbc2d985b70afe))) (q (q (w 0x140416683c90122 0x4c067808b1826 0x1c005817900d6 0x9401784b9061a) (w 0x32c0198c12802b 0x4742a74033806e 0x2bac2934037859a 0x59c1cd80c700d7)) (q (w 0xb401b8c130a72 0x1a5456685850e3e 0x1b5436985f50702 0xcc00981010812) (w 0x543b187690596 0x2c0bc802f004a 0x116a00ac30d000e 0x14d41238c810b36)))) (q (q (q (w 0x5e400a84fd0252 0x560058007061a 0x151c068808f0d4d 0x9600a8d850262) (w 0x140427482290b41 0x1c5c19b82e6805f 0x203c01687371a22 0xbc2a387e1198e)) (q (w 0xc34009800b000e 0x148c2cc88ba805f 0x36140ce802f0a72 0x94003800b002a) (w 0x304c5aa854e805f 0x23442c28737005a 0x102466486d30702 0x12e42a387e1101e))) (q (q (w 0x2c6c280870026 0x54012802f000e 0x2bd45bc4033861a 0x1a5446882950ea6) (w 0x203c2048cc90da6 0x4c01985470fc2 0x9401784b9010e 0x5600a8d85061a)) (q (w 0x1c00a84fd06d9 0x36c0bc40158016 0xb40da8b4a804b 0x3614101820719be) (w 0x2c1868024805f 0x540058007005e 0xd2c5bc814c805f 0x9f2019c02d01da))))) (q (q (q (q (w 0xdc609853902ce 0x33d408086d30702 0x352401682110066 0x36140338b9719be) (w 0x5404f800b000e 0x2c186802f004a 0x39c5648015802a 0x112012c00b000e)) (q (w 0x149a017c76300ce 0xce01883e902ee 0xbe017806711ad 0x298201bc10b1a91) (w 0x5f404c899909be 0xfa45d38527049a 0x1c00a80250a82 0x542a080330016))) (q (q (w 0x96005800701ce 0x237c34d803b18f1 0x1f6424c840908f2 0xce00a800b0fce) (w 0x1ddc40a8cf712cd 0x22e63c87688077 0x297423b82a90079 0x2d9c5b583350116)) (q (w 0x17bc3688659098a 0x194443e861711a2 0xec1bf835f0ca6 0x4c01982cb002a) (w 0x2d041758d85061a 0x1c60282030472 0xee012800b002a 0xf63bb80b11029)))) (q (q (q (w 0x5a42058555038d 0x1a9436a83eb0ada 0x1d41d68331066a 0x20243b4878b1952) (w 0xb2c1868013101e 0x155447a408b86fe 0x2f424c81010ee2 0x4c266850b0116)) (q (w 0xdfc25c82cb061a 0xc34009850b007a 0x3614048c4b90596 0xcc00580150076) (w 0x94186801307c2 0x11e4471835e8077 0x259c0a48bcb06fe 0x114a04ac4090596))) (q (q (w 0x40412d86d31796 0x25411c85230972 0x142c67a809b0812 0xcc01d8d850596) (w 0x2c012801507c2 0x190201dc30d0026 0x1a6c44989070c4a 0x25607784b30d4a)) (q (w 0x254058cd850ec5 0x102400a87e70932 0x2c0ce80130fb2 0x19a064c30d000e) (w 0x32606480679b0a 0x40436a85f50d05 0x361401e809119ea 0x12e411c80c90596))))))) (q (q (q (q (q (q (w 0x4c01d85210a4e 0x1c285830d033a 0x542a080250016 0x3262388bfe8077) (w 0x1e2c04583eb0461 0x4c4078809102a 0x15c074408b861a 0x15e24c837f0596)) (q (w 0x203c02b819d0025 0x151c3cb881b1072 0x1334285830d199e 0x32e00a80070016) (w 0x36c067c5471129 0x32e00580cb01a3 0x1a8201dc0250076 0x2bc2388ca70a9e))) (q (q (w 0xec0ce8025002a 0x31d2069c00b000e 0x19a40f8803d019a 0x54266850b0c46) (w 0x6740098551004a 0xc34005803b000e 0xfc6c280d30596 0x2e3a01fc03b0806)) (q (w 0xd4464040cd8932 0x3a62388ca70a9e 0x1cbc398872100ad 0xb2c07480b700ca) (w 0xc340ce80d30026 0x9400a84cd0a16 0xfc00580070076 0x9407480fe804b)))) (q (q (q (w 0x96003800b0076 0x3bc0ac816b0eb1 0x155201dc77717fa 0xb2c01d886706fe) (w 0x4c0628495005e 0x6746c281e70132 0xfa4293824d0a56 0x1c005830d0062)) (q (w 0xbe0128167002a 0x102401983e10129 0x36140ce87630026 0xc343f387d90932) (w 0xbc00a80070016 0x2a4422f85ea8067 0x52423d80ef0c5a 0xf43bb840903e2))) (q (q (w 0xee1658821102a 0x2f403a83310115 0xdfc18680130596 0x2f2c20480c0807b) (w 0xec1bf803d0ed2 0x4c0128167099a 0xcc2858091061a 0x2c00a802f010e)) (q (w 0x2fc065402f9b0a 0x198c659402f805e 0x12cc65386a5065e 0x1f64057849908e2) (w 0x14dc00a80e70fce 0x36cc1348273033a 0x940058007005e 0x1b545ac8ca68067))))) (q (q (q (q (w 0x205405b810108e2 0x3545c5403b8596 0x4e45c780cd0e5e 0xec1bf80650146) (w 0x9cc0098b610066 0x29340ce85db053a 0xbc07385371b66 0x540058007061a)) (q (w 0xdc0f3402f804a 0xfa4018824d1b0a 0xbc00380e701a2 0x1ad2019c00b004a) (w 0x30425c84e118d2 0xdfc238812503e6 0x90c5e584090386 0x27c67a8b970136))) (q (q (w 0x70429981b502ce 0x1c005806701b6 0xcc0178025002a 0x22046628cbc802b) (w 0x2934201827316c2 0x1c00a80cb1b66 0xbc0d280250016 0x2e458940158066)) (q (w 0x9625e82410412 0xbe25e858f01b9 0xc340058007002a 0x1c21085be800f) (w 0x5600381d68017 0x29740a2801d00f9 0xce21c80ef0c82 0x1401bcd85127d)))) (q (q (q (w 0x2b0a002c007002a 0x14c0b587030956 0x140ce8013127e 0x1c00a88ad0596) (w 0x24fa002cd85061a 0x1f5a01dcd85036a 0x2ac35281c702d2 0x206436083ad07d6)) (q (w 0xcd419880610a86 0xf6165837f00ea 0xf401880c50281 0x14c05e88fb0062) (w 0xc120819d0026 0x1334261830d127e 0xb2c00284d3002a 0xec6c28007115a))) (q (q (w 0x160038d91000e 0x24940a882fb05a9 0xf60028007061a 0xefa01fc0071159) (w 0x14e00a80070366 0xc02bcd850ee1 0x14e00380531b22 0x422030c4ab1105)) (q (w 0x14e00380530a86 0x1c02981270ee1 0x163403040538006 0xee2030c005000e) (w 0x235c32c84a1006a 0x4c0778a5d108a 0xdf42e78735002e 0x1c0c40c87930276)))))) (q (q (q (q (q (w 0xfc18680610a86 0x14c003803d097e 0x220a01ac007006e 0x2d201bc58d0952) (w 0xd46c28771025e 0x1d4a01ec00500a6 0xf423a80370036 0x20b440d8797007e)) (q (w 0x36143b8812f0026 0x140298007006a 0x3644003803b061a 0x10643464035800e) (w 0xde2c784a708e2 0xf6003803509a5 0x3bc01a80370011 0x14c00a819d0026))) (q (q (w 0x261868007000a 0x14c004832f0175 0x2045b34009800a 0x15546d3406186fe) (w 0xc342408ccd108a 0x19e2a1837f000e 0x2f7439a833700c1 0xd407780670012)) (q (w 0xf42a1819d0026 0x1c01f8053002a 0x15544754009861a 0x308a01ac37f0946) (w 0x142a180091b0a 0xdc3814009802a 0x206c3cb84750036 0xc3400b8013105a)))) (q (q (q (w 0x227424c81c88037 0x4c00d88fb08ee 0x14c002830d002e 0xfc01e837f002a) (w 0x5e0038009105a 0x94403080a70025 0x1cdc19b80df036e 0xfc002830d002e)) (q (w 0x15c004803d002a 0x160038d910012 0x1c0028d910075 0x2600180b0800b) (w 0x1baa00ac4ab04e1 0x5439f80179726 0x23343ba82bb0142 0xc003830d0ec6))) (q (q (w 0x6e002804b1b0a 0x56418897f0029 0x28400a80170ea1 0x152c3ef897f1062) (w 0x43400d80071856 0x27aa00ac01b000e 0x24940a882f915ca 0x6f4114840e802f)) (q (w 0x322a00dc4fd09d2 0x7cc2cd8b11065e 0x130c10184e91902 0x1cd201bc4fd0252) (w 0x2a5406f801308de 0xd6c165830d184a 0x5c006845d1a42 0x1c25f82190a92))))) (q (q (q (q (w 0x5e1868005002a 0x4a400b8d850b91 0x1400a80071856 0xcdc2388734802f) (w 0x8642a4800d002e 0x5e00a8005000e 0x1ca4071805b0d45 0x19245c2872e8077)) (q (w 0x4c01d80370a7a 0xcbc1a88d7108d6 0x1b44468c8b08ba 0x7cc1e48c810b36) (w 0x13a400d84e7042a 0x4a4003830d0986 0xde002801509fa 0x2a5416184290ea9))) (q (q (w 0x13f457e832f1266 0xd6c186819d0026 0x168c0948d851b92 0x13f401b893308ba) (w 0xee00a8005002e 0x241c07486a31ac9 0x13b41dd83c90cb2 0xcbc09481f3050a)) (q (w 0x67400984fd15fa 0xd4461f403d861a 0x38c1618735029e 0xcbc094831b062e) (w 0x256c0828712807f 0xfc47786590776 0x4c01d854b007a 0xdc57e832f033a)))) (q (q (q (w 0x1c186801709fa 0x86200bc015000a 0x5400381090a92 0x361466f4037802e) (w 0x5c01b80e9021a 0x140038129002a 0x5e6c282ba802b 0xde0038c2b0006)) (q (w 0x4e4018800b1515 0x4c4d98d2510b6 0xaec183887d0606 0x1ae46c2865901b2) (w 0xdfc615830d16ce 0x348416580151a36 0x1174132400b800e 0xc74185801301b2))) (q (q (w 0x5244778d250872 0xc345b580a30cb2 0x3ea01dc2cb06fe 0xac329814500e6) (w 0x2d5c185402b874a 0x196426d895f0ad2 0x1c4c0158b6b0076 0x30ac40c87931046)) (q (w 0x4a015c32f0596 0x1bb401985c30092 0x194443e86170bde 0x143428a835f0ca6) (w 0xce2a482cb061a 0x1a6c3968225021d 0x224c000801d0d9e 0x17a40fe8611108a)))))))) (q (q (q (q (q (q (q (w 0x17942f686270cf6 0x8f415381aa8003 0xc4c000401d86fe 0x1cc50440018596) (w 0xee07582910ae2 0xec18e890b0bd1 0xcc00e85e50002 0x1e3c40b87330e22)) (q (w 0xdfc615802b0a92 0xcdc198832f0596 0x100c0058017066a 0x346c6908037000a) (w 0x60038c2b002a 0x4342a48d851a99 0x600380010212 0x1c00084bf0679))) (q (q (w 0x1cc431400b806e 0x14412c82ab03a6 0xc0c0a482c506c6 0x2c6928ccd01e6) (w 0xdfc2a888190e26 0x469080151a36 0x1c61580370806 0xc444294001800a)) (q (w 0x196c308830316ce 0x21cc24c838f01e6 0x42a4800b1a4a 0x348400a8d1b06fe) (w 0x3a000c037000e 0x1c00082bb000e 0x600284030022 0x1dda005c95509f5)))) (q (q (q (w 0x434025400f9b0a 0xc00a800e8023 0x1dd407e8b66801f 0xc000830d119a) (w 0x266c28009001e 0x152c04680fd1061 0x54003830d0012 0x1400380110002)) (q (w 0x3e1fc848a8013 0x3a008c16f1325 0x239c3c1800f8836 0x13f427384750062) (w 0x2400384c316c2 0x299200bc001000a 0x1264204875f0a26 0x5c1c287d908ba))) (q (q (w 0x1f7c3f3876301de 0xc340ce8013002a 0x139c1e48b2b03e6 0x2427e80070986) (w 0x9ea00bc0050002 0x10ec5e4853f1996 0x4e422e888d047e 0x185c1c08a5d0896)) (q (w 0x7cc07784390c92 0x130c27383c91656 0x564007401d89fa 0x1da4018867f001f) (w 0x5c00e8777019a 0x139c008819d0026 0x242618b6109fa 0x1c00280150002))))) (q (q (q (q (w 0x128c4b14011861a 0x400287e70e8e 0x5e00a89350012 0x1ddc3ac80ef02d5) (w 0x1c741978c48803b 0x2e3a015c09300ea 0x194015873f0946 0x24d400b82cb003a)) (q (w 0x67400980150022 0xc3400080050012 0x7623889268023 0x764595402b909a) (w 0x7ac27b403383be 0xc3402a825f06aa 0x240008015000a 0x27cc0154037839e))) (q (q (w 0x1964330887d11a2 0xdc49a8017076e 0x10d42148c8b065e 0x249c2c7843108e2) (w 0x67420180130022 0x140048015061a 0x12008cd850002 0x30a008c0110096)) (q (w 0x128c3a8817902aa 0x2e3c261880d092a 0x7fc3ef8833019a 0xc34008854b021a) (w 0x140048015000e 0x1611380018002 0xc0008b1b0ec1 0x2c6c00240079b0a)))) (q (q (q (w 0x1d1401a87d2800b 0xfa404c805f094a 0x2c143e683e9049a 0x371c03f84328013) (w 0x1384092401186a2 0x27340b3820702fe 0x16d42d889f50022 0x2732008c7610b32)) (q (w 0x80c10384ab1b8e 0x10240088404802b 0x1f145828bc50026 0x1efc3b08009030e) (w 0x400380050166 0xf1c25c887e8023 0x117c1f980150d9e 0xb6c5bd81170c22))) (q (q (w 0x1c40e188ab0b2e 0x1f1c2d185bb0022 0x2c140098409178a 0x2cc0c387c50a86) (w 0x1c3df87610012 0x4600087cd000a 0x12642aa806316d5 0x1f1400887d306fe)) (q (w 0x1efc3e687610012 0x361458d80050002 0x2c1433380248013 0x400380050012) (w 0x1600080431636 0x216c22a84170efd 0x2a43e28aed01b2 0x3e405240078166)))))) (q (q (q (q (q (w 0x1f145e284090932 0xdfc0038023013a 0x130410487bf0fa6 0x1400180010ab2) (w 0x2bb2003c0010ec2 0x2e543e280d70de6 0x1f4c3df8007025e 0x143b080030ab2)) (q (w 0x102003cd850002 0x43df80050ab2 0x36143b04007800e 0x400380098006) (w 0x1c00089c2800f 0x2cc0068040800f 0x43df80050012 0x11ac5d94005800e))) (q (q (w 0x10c58d8004800f 0x2664c80058002 0xc008cc870009 0x1400088b8802b) (w 0x1200ac0150756 0x2f2c6bc40179ac6 0x2f940cd83c30eee 0x1cfc28789a4804b)) (q (w 0xa44eb8495018e 0xcfc25c81210812 0x9401181ef0a6a 0x2f942a387710142) (w 0x14266875b0a16 0xc00a87750ec6 0x19dc09b8bca804b 0x94050877706fe)))) (q (q (q (w 0x1d8c3ba801517ca 0x2f4c00180010ec2 0x12012c003000a 0xed4012402b8a8e) (w 0xe001802b0ee2 0x96000802b0f99 0xa01acccf0009 0xee01280378756)) (q (w 0x2643e984951af1 0x1404783e9067e 0x5405080030f7e 0x316201ec0010fa2) (w 0x100c1bb856712c2 0x26946ce84b90afe 0x10243e9849503de 0xf43e283250052))) (q (q (w 0x1405981870046 0x2843be850b099a 0xf600087d1002a 0xa7c14181630d49) (w 0x1f4c1bf87051bae 0x12f40cc81ef0f8a 0x1f1c3df8005007a 0x43e880150142)) (q (w 0x1200ac0370076 0x5400087cb0a96 0x7940024015806e 0xc1168014806f) (w 0x5e400240038002 0xee1f48058802b 0x27ea01ec34f0695 0xf4688873701c2))))) (q (q (q (q (w 0xd40158771101e 0xbfc01d819d0046 0xee0048003002a 0x140188547087d) (w 0xf6001801505fe 0xac41c8bf5101d 0xd401e803b000a 0x602015c00517be)) (q (w 0x2a0c05c826f07da 0x2401584bd1502 0x6d4001801505fe 0x2382004c00517be) (w 0xc7c374891d0862 0x16340d08755118a 0x140048d908057 0x156451e80048013))) (q (q (w 0x5c6a280030012 0x30ac26080050396 0x29341ab4035800a 0x2cac5408c150a76) (w 0x2dbc21885590986 0x1d4201dc4fd0d52 0x20cc5c784a3001e 0x7645b080370a96)) (q (w 0xc42618b2b09ce 0xec27e82ff01ce 0x540048005006a 0x344c1c2400f8006) (w 0x156a01ec0231872 0x6740028cf719d6 0x100c387403f8006 0x1cbc07088c90083)))) (q (q (q (w 0xf401f8d4106fe 0xec0ce802319a2 0x540048005006a 0x2032007c00f0006) (w 0x8e01b854b0c02 0xd600185590011 0x1aa401a84bf13cd 0xa01ac0090006)) (q (w 0x8400b4037972a 0x3c01a8005006e 0x5c6158004802f 0xb7421281dc802f) (w 0x8617f80310066 0xae35484290055 0x6a400a80210046 0xc00b8005001e))) (q (q (w 0x46008800f8012 0x152c5e580e70edd 0x5e01d8777171e 0x5c010802b18ed) (w 0xc00787630022 0x3e0048005002a 0x2600783b50011 0x3e00483ab0049)) (q (w 0x400180b30019 0x33407387c4801b 0x1400688b90fa6 0x232c00087bf0006) (w 0xe00780050002 0xe00183ab0011 0xa002c58f1915 0x60008009045a))))))) (q (q (q (q (q (q (w 0xb5c000400386b2 0x361c880008013 0x2007c2490001 0x57c000401185be) (w 0x5e1ba8000802b 0x912010c3970001 0xe8c00040238006 0xae5298000804b)) (q (w 0x2019c3a70001 0xdcc000403586e2 0xee1b38000806f 0x201eca130001) (w 0x1b2c000403f96e2 0x12658180008087 0x2025c24f0001 0x201400040518306))) (q (q (w 0x1565c0800080a7 0x202bcb0d0001 0xc02340598106 0x16e17b8000808f) (w 0x62000c2330001 0x7c3a240038006 0xaa00cc7d10fa6 0xcc418b401f9932)) (q (w 0x1dc66a405f858e 0x1db43a7880b0e22 0x842a6833f0806 0xac00f8535158e) (w 0x9a030c02b1856 0x18e009802786a6 0x30aa032c0ef0e66 0x7c01580610ab2)))) (q (q (q (w 0x37c47f819680c3 0x2e1ed800a80cf 0x26fc35685af1015 0x260c2b4840703e2) (w 0xe432c831512be 0x7dc14283bb1296 0x16042a6878f0a16 0x2c2d4406d8672)) (q (w 0x196436e822f0b4e 0xe244b5400b8672 0x51c14884990bca 0x202c0ca819700be) (w 0x211419c806d17fa 0x20ac2c0800b11de 0xac2a6878f102e 0x1dc08d405f8aa2))) (q (q (w 0x30f4109805f00e7 0x184015854d1052 0x321c00f84c100ae 0x30ac01588b90056) (w 0x153401540758056 0x1fe201851e80fb 0x18e07780631875 0x11c40f8899f0b71)) (q (w 0x135c4aa87330d5e 0x1e3c18c832f0cfa 0x1b3c2818213102e 0x65c30985ef0c22) (w 0x252a040c02b00e6 0xa140318081061e 0x18e01580730806 0x5a032c0df00c9))))) (q (q (q (q (w 0xa8c1bb828f0472 0x18dc18e82c30cfa 0x65c30986150bde 0x100c388806300ca) (w 0x1f44158c3d00e6 0x15c28580610056 0x321c260801f00ea 0x22e40158c2b0056)) (q (w 0x1f46a640178056 0xaa00bc01700c3 0x11c45d940639856 0x1474399807586a2) (w 0x206015876d051a 0xa3a003c0070025 0xd4400380731132 0x20401585cd0e66))) (q (q (w 0x1e00f876d002e 0x324399833700cd 0xac14282870b3a 0x1e3b68017000e) (w 0x1ccc14182890b99 0x5c015800700ea 0x1b414740078eda 0xce41dd86590c6a)) (q (w 0x1dc5fe807e80cf 0x1984468802b0eda 0x8a036c3390776 0x394075804d00ba) (w 0x65c01c806703c2 0x1964422806d00be 0x142c00f802b0776 0x20a419c876d0f1e)))) (q (q (q (w 0x17a011c82b000e 0xac01182a1050e 0x1c414876d003e 0x1c0068d9c800f) (w 0xac2a6801f002e 0xac615802b1172 0x62c498400780c2 0x544058dd708be)) (q (w 0x25c4cd84c70cbe 0x205c3c781390056 0x1964308892b1056 0xc6a006c8450d36) (w 0x37c19b851d050a 0x2c10f83ba802f 0x20a42c083390b4e 0x196400b873300ea))) (q (q (w 0x184c422885f0bde 0x205c3c78551032a 0x1c09c802b1056 0x2a011c02b00e6) (w 0x34388400b8b02 0x19401384030026 0x5c399800b1052 0x65430988450bde)) (q (w 0x20ac40b878f0aa2 0x1cc10981390056 0x130402b8023187a 0xac2a680070056) (w 0xac45c802b190e 0x2672005c02b1932 0xac64c84c1006e 0xac615800b000e)))))) (q (q (q (q (q (w 0xac0818d90800f 0x366c8802a8017 0x3bc39a81f90025 0x152c4bf864701be) (w 0xac005800d0036 0xac5e984c3000e 0x1d9a005c02b1196 0x1984468819b064e)) (q (w 0x2c0948dc906ba 0x6e0158bdf000e 0x14e400084850a4d 0x16c663800f007e) (w 0x314238802d0a9e 0x14e424a806a8003 0x153c663800f007e 0x10240ba845d1852))) (q (q (w 0x5c39b8001101e 0x24ac2f789010a8e 0xac32086110c26 0x32b2000c01301de) (w 0x173439b834b065e 0x42a3828d050e 0xac0ce80130ab2 0x600d80070016)) (q (w 0x2c015819b034d 0x5e000801b000e 0x4011c1a70055 0x34e4548402d8036) (w 0x13bc2048757027a 0x211432c835d1026 0x365201bc0ef0c82 0xa34143831b11ee)))) (q (q (q (w 0x23e41ae40399316 0x1dc146821d0672 0x3bc016833f006e 0x6c00080170026) (w 0x6003800b0056 0x2cc01586a90f6d 0x151c01540178002 0x125402185d68037)) (q (w 0x4c3be89110052 0x1f3429a833f0f8a 0x2c28584cd0036 0x2cc0038187002e) (w 0x55c01540018002 0x100404282368017 0x77c00a83d118ce 0xc456480c517fa))) (q (q (w 0x31e4407401787d2 0x211432c869b002e 0x120c0ce80130c82 0x3644005802b0a8e) (w 0x7e401c40178056 0x6e003802b033a 0x3144cc83d103bd 0x29aa016c0311592)) (q (w 0x117c1e5844d120e 0x16b433884990052 0xac03d80790286 0x203c20480ef0f2e) (w 0xdc24c8a90806f 0x3bc016880f0812 0x151c241819d0026 0x2c266802b0a16))))) (q (q (q (q (w 0x1c000801700e2 0xa005c02b1b22 0x20fc19b80df13fe 0x1e8c41082c1102a) (w 0x2ec439d400388ba 0x262c32380df10de 0x67422e800308da 0x401583c3030e)) (q (w 0x2ab44464003800e 0x10240ba845d031a 0xcbc5318baa802f 0x13f407380170c8e) (w 0x184436780ef0056 0x5e32086131202 0xb6034815d107d 0x2640e68ba70255))) (q (q (w 0x2ff41e88403121a 0xde1f480511332 0x191c19c8ce914d5 0x2114077802b00a2) (w 0xfe00980170c82 0x1a6c0168c791839 0x184c07782e3108a 0x5c01f80130c82)) (q (w 0x400580030026 0x119400d4003800e 0x100c37e4017800e 0x15c25c8a648037) (w 0x102400d80e908e2 0x13f407385cd0082 0xe200dc01301de 0x1c4003802b006e)))) (q (q (q (w 0x5ec409402d802e 0x1dc037807e806f 0xaf419c8caa8073 0x3bc01b84090072) (w 0x4c077801b005a 0x1dc1468287002e 0x4005802b0006 0x33a42594003800e)) (q (w 0x25fc3234017815a 0x25fc656401b8a96 0x6c2a5828d050e 0x85c00dc01301de) (w 0x2c01584c303fe 0xe00380030002 0x2e0018bdf0055 0xccc35d86b71575))) (q (q (w 0x1694179838d0446 0x217c33b84b70b82 0x1a7434f84a3122a 0x14423083270e7e) (w 0x39c3b3897b0eea 0x1dac3ad84cd0786 0xc00380010eee 0xb600585510a16)) (q (w 0x25ec3ba88cd096d 0x61c0ce8bcb08ba 0xb40018001000e 0x28bc1f0839c806f) (w 0x3a425c857f001e 0x634446871f0073 0xa43ba845d04a2 0x13340158bcb025a))))))))) (q (q (q (q (q (w 0x1c00087770eb6 0x1d9c204800b0a16 0xc0168769006e 0xe015800317a6) (w 0xe2c00c400b80b2 0x1f4c07380510e8a 0x1c9a00cc0b3030e 0x9440c6888d0072)) (q (w 0x4b420480290fa2 0xac00c87c50932 0x4c3e9877d099a 0x232c28580b3030e) (w 0x1c00080030016 0x12a000c0250056 0x33c015400387da 0x2005c001000f))) (q (q (w 0x6019800b076a 0x2e00084bd0f31 0x4437483d10311 0x2c024800300aa) (w 0x1c8a005c001097a 0x660008d9d0076 0xa668a8403186d 0x401584271b21)) (q (w 0x191c33081e8805b 0x1cdc688833707ce 0xac5f287b70a8e 0x4012802d0de6) (w 0x1c4a016c02b1b22 0xcbc68a854b0806 0x401581a9000a 0xb40ce86f30222)))) (q (q (q (w 0x1600080250056 0x2e52016c41f14e1 0x11ac5db40378002 0x40128415041a) (w 0xa1c1468a988073 0x1ccc19b803b8c8e 0xac088802b0a9a 0x22e400080250de6)) (q (w 0x9401580050072 0x40088798800b 0x2411586e88073 0xf443cc88650bfa) (w 0x191a004c0570072 0x1cd43e5810301be 0x152c0008025084e 0xec3e540398056))) (q (q (w 0x2201fc54b0e6a 0xfc001c4bd0006 0x151c24180390de6 0x9400287af0056) (w 0x401581110002 0xb60168b888013 0x1f2439980df0075 0x243d7802b0a9a)) (q (w 0xaa002c025000a 0x14004c0010222 0x5a002c03319be 0x5600a88450d36) (w 0x12f441a80350f31 0x14e455740178002 0x16445be8be100a6 0x7a01ac0050002))))) (q (q (q (q (w 0xc4016401f802e 0xb600083e9007a 0x3bc5fe80150089 0x240168013067e) (w 0xac45c8037003e 0xba00ac025002e 0x8c0158c990002 0xac64c800117ca)) (q (w 0x10c401a4017804a 0x14d400086bf107a 0x1d140108b08803f 0xc1456a40218002) (w 0x24443e280210936 0x1c1a010c01f0032 0x22401082a30806 0xac00c80130c12))) (q (q (w 0x5c00f80150016 0x40d4802a8017 0xfb4008820c8033 0x3c29b8527009e) (w 0x9c2c8854d187a 0x4002802b08de 0xa2007c0170032 0x4c07780bb065e)) (q (w 0x64002802b001e 0xac45c8001002e 0xac08880170032 0x4001400f8002) (w 0x345408d4003802e 0xac2a688290672 0x22e40008005020e 0x3c00180170056)))) (q (q (w 0x1ec14680468023 0x11846eb86470d4a 0x20a4405882b0672 0x401580ef00fa) (w 0xc00880131172 0x3c00580150056 0x1c001c0250012 0xe0018b970806)) (q (w 0x3400280010039 0x12003c00300c6 0x1c015801b03f2 0xc01588cb0006) (w 0x444001802b1856 0x43401280010056 0x1980030056 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h48 h55 h59 h61 h95 h96 h97 h103 h104 h106
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u106 (R u98 Z1736 98) 106)
  have u102 := (R u106 (R u98 Z1739 98) 106)
  have u114 := (R u106 (R u98 Z1742 98) 106)
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3417⟩,⟨(R u103 Z330 103),Z1130,Z2307,Z3706⟩,⟨Z547,(R u82 Z1325 82),Z2682,Z3897⟩,⟨Z705,Z1507,Z2966,Z3985⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4151,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z984 18),Z2103,Z3493⟩,⟨(R u104 Z388 104),(R u32 Z1187 32),(R u48 Z2344 48),Z3762⟩,⟨Z590,Z1370,(R (R Z2747 u119 119) u125 125),Z3920⟩,⟨(R u95 Z767 95),(R Z1552 u96 96),(R Z3013 u114 114),Z4014⟩⟩,⟨⟨(R u1 Z195 1),Z1043,Z2174,Z3560⟩,⟨(R u65 Z447 65),(R Z1234 u96 96),(R (R Z2538 u97 97) u114 114),Z3818⟩,⟨Z630,(R u32 Z1407 32),(R (R Z2805 u102 102) u114 114),Z3942⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 (R u1 Z1668 1) 34),(R (R Z3198 u61 61) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1087 18),(R u48 Z2229 48),Z3618⟩,⟨Z519,Z1282,Z2624,Z3860⟩,⟨Z656,(R (R Z1470 u31 31) u61 61),(R (R Z2907 u119 119) u128 128),Z3964⟩,⟨(R u18 Z890 18),Z1852,Z3319,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z2076,Z3445⟩,⟨(R u103 Z336 103),(R u55 Z1142 55),(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨Z556,(R u82 Z1332 82),(R (R Z2699 u100 100) u114 114),Z3902⟩,⟨Z720,(R u32 Z1515 32),(R Z2990 u42 42),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),(R u106 (R u98 Z2145 98) 106),Z3500⟩,⟨Z400,(R u32 Z1197 32),Z2365,Z3767⟩,⟨Z599,(R u95 Z1379 95),(R (R Z2752 u119 119) u125 125),Z3924⟩,⟨(R u32 Z780 32),(R u127 (R u95 Z1597 95) 127),(R (R Z3094 u59 59) u64 64),Z4018⟩⟩,⟨⟨(R u1 Z206 1),Z1058,(R (R Z2193 u47 47) u59 59),Z3578⟩,⟨Z455,Z1247,(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z634,Z1424,(R u63 (R u55 Z2817 55) 63),Z3947⟩,⟨Z808,Z1746,Z3220,Z4044⟩⟩,⟨⟨Z262,(R u82 Z1103 82),(R u48 Z2242 48),Z3637⟩,⟨Z528,Z1287,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z660,(R u95 Z1475 95),(R (R Z2934 u59 59) u61 61),Z3971⟩,⟨(R u82 Z903 82),(R u103 Z1892 103),Z3325,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4130,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z969,(R Z2089 u42 42),Z3462⟩,⟨(R u103 Z345 103),Z1156,(R Z2327 u125 125),Z3737⟩,⟨Z560,Z1344,(R u55 Z2704 55),Z3912⟩,⟨Z724,Z1533,Z2995,Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u106 (R u98 Z2154 98) 106),Z3524⟩,⟨(R u1 Z417 1),Z1205,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3793⟩,⟨Z614,(R u32 Z1395 32),Z2773,Z3932⟩,⟨(R u32 Z785 32),(R u32 Z1617 32),(R (R Z3118 u123 123) u128 128),Z4026⟩⟩,⟨⟨(R u1 Z213 1),Z1070,Z2211,Z3593⟩,⟨(R u106 Z492 106),Z1260,Z2598,Z3837⟩,⟨Z645,Z1436,Z2859,Z3956⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1791 103),(R (R Z3224 u125 125) u128 128),Z4048⟩⟩,⟨⟨Z300,(R u82 Z1113 82),(R u106 Z2265 106),Z3644⟩,⟨Z532,(R u18 Z1297 18),Z2647,Z3875⟩,⟨Z670,(R u95 Z1485 95),Z2947,Z3977⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1903 u97 97) u102 102),Z3335,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z974 18),(R u106 Z2096 106),Z3467⟩,⟨(R Z377 u40 40),(R u95 Z1169 95),(R u48 Z2332 48),Z3756⟩,⟨Z564,(R (R Z1364 u31 31) u59 59),Z2732,Z3916⟩,⟨(R (R Z750 u31 31) u47 47),Z1545,(R u106 Z3003 106),Z4010⟩⟩,⟨⟨⟨Z175,Z4164,Z175,Z175⟩,Z1023,(R u106 (R u98 Z2161 98) 106),Z3546⟩,⟨(R u65 Z440 65),Z1215,Z2488,Z3810⟩,⟨Z618,(R u32 Z1401 32),Z2788,Z3937⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z3123 u128 128),Z4031⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1077 18),(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z512,Z1271,(R u55 Z2606 55),Z3849⟩,⟨Z651,Z1447,(R (R Z2885 u40 40) u64 64),Z3960⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R Z3228 u125 125),Z4055⟩⟩,⟨⟨Z314,(R u82 Z1120 82),(R (R Z2297 u47 47) u61 61),Z3670⟩,⟨Z543,(R u82 Z1316 82),Z2667,Z3879⟩,⟨Z694,(R u32 Z1501 32),(R (R Z2960 u123 123) u125 125),Z3981⟩,⟨Z935,(R u104 (R u103 Z1985 103) 104),Z3385,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u104 (R u103 Z2047 103) 104),Z3434⟩,⟨Z331,(R u55 Z1133 55),Z2309,Z3716⟩,⟨Z548,(R u82 Z1328 82),Z2691,Z3899⟩,⟨Z706,Z1509,Z2969,Z3986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4153,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z985 18),Z2106,Z3495⟩,⟨Z393,(R u32 Z1190 32),(R u48 Z2345 48),Z3763⟩,⟨Z593,(R u95 Z1372 95),(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1592 95) 127),Z3071,Z4015⟩⟩,⟨⟨(R u1 Z199 1),Z1046,Z2185,Z3572⟩,⟨(R u65 Z449 65),Z1235,(R (R Z2539 u97 97) u114 114),Z3820⟩,⟨Z631,(R u32 Z1412 32),(R u63 (R u55 Z2808 55) 63),Z3943⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 (R u1 Z1669 1) 34),(R (R Z3199 u61 61) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1088 18),(R u48 Z2230 48),Z3619⟩,⟨Z522,Z1283,Z2630,Z3861⟩,⟨Z657,(R (R Z1471 u31 31) u61 61),Z2912,Z3965⟩,⟨(R u18 (R Z900 u2 2) 18),Z1861,Z3321,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z2080,Z3452⟩,⟨(R u103 Z341 103),(R u55 Z1145 55),(R Z2324 u111 111),Z3724⟩,⟨Z557,Z1337,Z2700,Z3904⟩,⟨Z721,(R u32 Z1516 32),(R Z2991 u42 42),Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u106 (R u98 Z2148 98) 106),Z3505⟩,⟨Z406,(R u32 Z1199 32),(R u106 Z2374 106),Z3769⟩,⟨Z600,Z1381,Z2753,Z3926⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1598 95) 127),(R (R Z3096 u59 59) u64 64),Z4020⟩⟩,⟨⟨(R u1 Z207 1),Z1059,(R (R Z2195 u47 47) u59 59),Z3579⟩,⟨(R (R Z483 u2 2) u42 42),Z1248,(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z637,Z1428,(R u63 (R u55 Z2821 55) 63),Z3950⟩,⟨Z814,(R Z1769 u39 39),Z3221,Z4045⟩⟩,⟨⟨Z275,(R u82 Z1107 82),(R u106 Z2252 106),Z3639⟩,⟨Z529,Z1288,(R Z2643 u119 119),Z3868⟩,⟨Z663,(R u95 Z1476 95),(R (R Z2935 u59 59) u61 61),Z3973⟩,⟨(R u82 Z906 82),(R u103 Z1893 103),Z3327,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z970,(R u106 Z2091 106),Z3463⟩,⟨(R u103 Z346 103),(R u95 Z1157 95),(R (R Z2328 u111 111) u125 125),Z3738⟩,⟨Z561,Z1349,(R u55 Z2712 55),Z3913⟩,⟨(R (R Z747 u31 31) u47 47),Z1534,(R u106 Z2997 106),Z4007⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R u82 Z1010 82),(R u106 (R u98 Z2157 98) 106),Z3525⟩,⟨(R u1 Z421 1),Z1211,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3794⟩,⟨Z615,Z1398,Z2776,Z3934⟩,⟨(R u48 Z786 48),(R u32 Z1620 32),(R (R Z3119 u123 123) u128 128),Z4028⟩⟩,⟨⟨(R u65 Z221 65),Z1071,(R (R Z2217 u111 111) u123 123),Z3595⟩,⟨Z497,Z1265,(R u55 Z2600 55),Z3840⟩,⟨Z646,Z1440,(R u55 Z2860 55),Z3957⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,(R (R Z3225 u125 125) u128 128),Z4049⟩⟩,⟨⟨Z302,(R u82 Z1114 82),(R (R Z2274 u100 100) u112 112),Z3651⟩,⟨Z539,(R u18 Z1299 18),Z2655,Z3876⟩,⟨Z671,(R u95 Z1487 95),Z2948,Z3978⟩,⟨Z917,(R u34 Z1910 34),Z3337,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4145,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u106 Z2097 106),Z3488⟩,⟨(R Z378 u40 40),(R Z1178 u119 119),(R u48 Z2333 48),Z3758⟩,⟨Z565,(R (R Z1366 u31 31) u59 59),Z2733,Z3917⟩,⟨(R u95 Z756 95),Z1546,Z3004,Z4011⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,Z1025,(R u106 (R u98 Z2163 98) 106),Z3547⟩,⟨(R u65 Z441 65),Z1224,Z2511,Z3813⟩,⟨Z621,Z1403,Z2794,Z3938⟩,⟨(R u48 Z792 48),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3177,Z4032⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1081 18),(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨Z513,Z1274,(R u55 Z2607 55),Z3854⟩,⟨Z652,Z1452,(R u104 Z2897 104),Z3961⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R Z3229 u128 128),Z4057⟩⟩,⟨⟨Z317,(R u82 Z1121 82),(R (R Z2299 u47 47) u61 61),Z3697⟩,⟨Z544,(R u82 Z1319 82),Z2670,Z3881⟩,⟨Z695,(R u32 Z1502 32),(R (R Z2961 u123 123) u125 125),Z3982⟩,⟨Z937,(R u104 (R u103 Z1988 103) 104),Z3395,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),Z3437⟩,⟨(R u103 Z333 103),(R u55 Z1136 55),Z2311,Z3718⟩,⟨Z551,(R u82 Z1329 82),(R (R Z2696 u100 100) u114 114),Z3900⟩,⟨Z718,Z1510,Z2972,Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,Z995,Z2109,Z3496⟩,⟨(R u104 Z395 104),(R u32 Z1191 32),(R u106 Z2361 106),Z3764⟩,⟨Z594,Z1375,(R Z2749 u119 119),Z3922⟩,⟨Z777,(R u127 (R u95 Z1594 95) 127),(R (R Z3092 u59 59) u64 64),Z4016⟩⟩,⟨⟨(R u1 Z200 1),Z1048,(R (R Z2191 u47 47) u59 59),Z3574⟩,⟨(R u65 Z450 65),Z1236,(R u34 (R u18 Z2551 18) 34),Z3821⟩,⟨Z632,(R u32 Z1413 32),(R u63 (R u55 Z2811 55) 63),Z3944⟩,⟨Z804,(R u34 Z1719 34),(R (R Z3200 u61 61) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1089 18),Z2233,Z3620⟩,⟨Z524,Z1285,Z2636,Z3863⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),Z2922,Z3967⟩,⟨(R u82 Z901 82),Z1872,Z3323,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R Z2086 u42 42),Z3456⟩,⟨(R u103 Z342 103),(R u55 Z1148 55),(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨Z558,Z1341,(R u55 Z2701 55),Z3907⟩,⟨Z722,Z1520,Z2992,Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u106 (R u98 Z2151 98) 106),Z3509⟩,⟨(R u1 Z411 1),(R u32 Z1200 32),(R u48 Z2448 48),Z3773⟩,⟨Z612,(R Z1391 u123 123),Z2755,Z3929⟩,⟨(R u32 Z783 32),(R u127 (R u95 Z1599 95) 127),Z3111,Z4023⟩⟩,⟨⟨(R u1 Z211 1),Z1065,(R (R Z2196 u47 47) u59 59),Z3589⟩,⟨(R (R Z484 u2 2) u42 42),Z1256,Z2594,Z3833⟩,⟨Z638,Z1429,(R u63 (R u55 Z2824 55) 63),Z3951⟩,⟨(R (R Z827 u96 96) u112 112),(R u103 Z1789 103),Z3222,Z4046⟩⟩,⟨⟨Z287,(R u82 Z1108 82),(R u106 Z2253 106),Z3641⟩,⟨Z530,(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨Z664,Z1478,(R (R Z2938 u59 59) u61 61),Z3975⟩,⟨(R u82 Z907 82),(R u103 Z1894 103),Z3328,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4132,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),(R u106 Z2093 106),Z3464⟩,⟨Z347,(R u95 Z1160 95),Z2329,Z3739⟩,⟨Z562,Z1355,(R u55 Z2713 55),Z3914⟩,⟨(R (R Z748 u31 31) u47 47),Z1535,Z2998,Z4008⟩⟩,⟨⟨⟨Z160,Z4162,Z160,Z160⟩,(R u82 Z1011 82),(R u106 (R u98 Z2158 98) 106),Z3536⟩,⟨(R u1 Z423 1),Z1212,(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3799⟩,⟨Z616,(R u32 Z1399 32),Z2781,Z3935⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z3120 u123 123) u128 128),Z4029⟩⟩,⟨⟨(R u65 Z225 65),Z1074,(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨(R u106 Z498 106),Z1267,(R u55 Z2601 55),Z3841⟩,⟨Z648,(R Z1441 u96 96),(R u55 Z2863 55),Z3958⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1796 u97 97) u100 100),(R (R Z3226 u125 125) u128 128),Z4051⟩⟩,⟨⟨Z305,(R u82 Z1115 82),Z2276,Z3654⟩,⟨Z541,(R u18 Z1303 18),Z2656,Z3877⟩,⟨Z674,(R Z1498 u125 125),Z2958,Z3979⟩,⟨Z926,(R u34 Z1911 34),Z3339,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4147,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),(R u106 Z2100 106),Z3489⟩,⟨(R u104 Z383 104),Z1182,Z2339,Z3759⟩,⟨Z571,(R (R Z1367 u31 31) u59 59),Z2736,Z3918⟩,⟨Z761,(R Z1547 u96 96),(R u106 Z3007 106),Z4012⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4166,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1032,(R u106 Z2166 106),Z3553⟩,⟨(R u65 Z443 65),Z1227,Z2525,Z3816⟩,⟨Z622,Z1404,(R (R Z2802 u102 102) u114 114),Z3939⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 (R u1 Z1663 1) 34),Z3194,Z4033⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1082 18),Z2223,Z3616⟩,⟨Z517,Z1277,(R u55 Z2613 55),Z3858⟩,⟨Z653,Z1453,(R u104 Z2901 104),Z3962⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),Z3317,Z4059⟩⟩,⟨⟨(R Z323 u39 39),Z1126,(R (R Z2300 u47 47) u61 61),Z3703⟩,⟨Z545,(R u82 Z1322 82),Z2678,Z3895⟩,⟨Z702,(R u32 Z1503 32),(R (R Z2964 u123 123) u125 125),Z3983⟩,⟨Z940,(R u104 (R u103 Z1991 103) 104),Z3399,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z2064,Z3439⟩,⟨(R u103 Z335 103),(R u55 Z1139 55),Z2320,Z3719⟩,⟨Z554,(R u82 Z1331 82),(R (R Z2697 u100 100) u114 114),Z3901⟩,⟨Z719,(R u32 Z1513 32),Z2978,Z3995⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),(R Z2116 u97 97),Z3498⟩,⟨(R u104 Z399 104),(R u32 Z1196 32),(R u106 Z2362 106),Z3765⟩,⟨Z597,(R u95 Z1378 95),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨Z778,(R u127 (R u95 Z1595 95) 127),(R (R Z3093 u59 59) u64 64),Z4017⟩⟩,⟨⟨(R u1 Z205 1),Z1053,(R Z2192 u47 47),Z3575⟩,⟨(R u65 Z452 65),Z1239,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z633,Z1423,(R u63 (R u55 Z2815 55) 63),Z3945⟩,⟨Z805,(R (R u34 (R Z1729 u2 2) 34) u42 42),(R (R Z3201 u61 61) u64 64),Z4042⟩⟩,⟨⟨Z244,(R u18 Z1094 18),(R u48 Z2240 48),Z3632⟩,⟨Z525,Z1286,(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨Z659,(R u95 Z1474 95),(R (R Z2933 u59 59) u61 61),Z3970⟩,⟨(R u82 Z902 82),(R Z1875 u39 39),Z3324,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R Z2088 u42 42),Z3460⟩,⟨(R u103 Z344 103),(R Z1150 u31 31),(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨Z559,Z1343,(R u55 Z2703 55),Z3908⟩,⟨Z723,Z1532,(R u106 Z2994 106),Z4005⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u106 (R u98 Z2152 98) 106),Z3521⟩,⟨(R u1 Z414 1),(R u32 Z1202 32),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3774⟩,⟨Z613,Z1394,Z2767,Z3930⟩,⟨(R u48 Z784 48),(R (R u95 Z1600 95) u96 96),Z3113,Z4024⟩⟩,⟨⟨(R u1 Z212 1),Z1069,Z2200,Z3591⟩,⟨Z486,Z1259,(R u55 Z2595 55),Z3835⟩,⟨Z643,Z1430,(R u55 (R Z2829 u39 39) 55),Z3955⟩,⟨(R (R Z828 u96 96) u112 112),(R u103 Z1790 103),Z3223,Z4047⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u82 Z1109 82),Z2259,Z3642⟩,⟨Z531,(R u18 Z1293 18),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨Z665,(R u95 Z1484 95),Z2946,Z3976⟩,⟨(R u82 Z910 82),Z1898,Z3333,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4141,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z972 18),(R u106 Z2094 106),Z3465⟩,⟨Z353,(R u95 Z1166 95),(R u48 Z2331 48),Z3741⟩,⟨Z563,(R (R Z1363 u31 31) u59 59),(R u55 Z2716 55),Z3915⟩,⟨(R (R Z749 u31 31) u47 47),Z1536,(R u106 Z3001 106),Z4009⟩⟩,⟨⟨⟨Z172,Z4163,Z172,Z172⟩,(R u82 Z1012 82),(R u106 (R u98 Z2160 98) 106),Z3540⟩,⟨(R u1 Z426 1),Z1214,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3800⟩,⟨Z617,(R u32 Z1400 32),Z2783,Z3936⟩,⟨(R u48 Z790 48),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z3122 u123 123) u128 128),Z4030⟩⟩,⟨⟨(R u65 Z226 65),Z1076,(R Z2220 u123 123),Z3613⟩,⟨(R u106 Z504 106),Z1268,Z2604,Z3847⟩,⟨Z650,(R Z1442 u96 96),(R u55 Z2866 55),Z3959⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z3227 u125 125) u128 128),Z4054⟩⟩,⟨⟨Z308,(R u82 Z1119 82),Z2283,Z3661⟩,⟨Z542,(R u18 Z1305 18),Z2664,Z3878⟩,⟨Z690,Z1500,(R (R Z2959 u123 123) u125 125),Z3980⟩,⟨Z934,(R u34 Z1922 34),Z3341,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),Z2102,Z3491⟩,⟨(R u104 Z386 104),(R u32 Z1184 32),(R u48 Z2343 48),Z3760⟩,⟨Z588,(R u95 Z1368 95),Z2745,Z3919⟩,⟨(R u95 Z762 95),(R Z1548 u96 96),(R u106 Z3010 106),Z4013⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z1038,Z2170,Z3559⟩,⟨(R u65 Z446 65),(R Z1229 u96 96),(R (R Z2537 u97 97) u114 114),Z3817⟩,⟨Z628,(R u32 Z1406 32),(R (R Z2804 u102 102) u114 114),Z3940⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1666 1) 34),Z3196,Z4034⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1083 18),(R u48 Z2228 48),Z3617⟩,⟨Z518,Z1280,Z2623,Z3859⟩,⟨Z654,(R (R Z1469 u31 31) u61 61),(R u104 Z2904 104),Z3963⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1824 u40 40),Z3318,Z4060⟩⟩,⟨⟨Z328,Z1129,(R (R Z2302 u47 47) u61 61),Z3704⟩,⟨Z546,(R u82 Z1323 82),Z2680,Z3896⟩,⟨Z704,(R u32 Z1504 32),Z2965,Z3984⟩,⟨Z948,(R u103 Z1997 103),Z3412,Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
