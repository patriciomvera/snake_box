import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117660227125306) (lf 90119) (lf 90119)) (lf 1368103) (lf 8560262142083443769480) (lf 207815348928570)) (node (lf 43433863553039) (lf 4094042157) (lf 8855446076609906933904) (lf 3277117)) (node (lf 954862087250813074) (lf 6863008549520194945170) (lf 1585320401323032608) (lf 3342709)) (node (lf 103364831715468) (lf 4094124077) (lf 16175177933) (lf 95668115193886))) (node (node (node (lf 4764852231) (lf 16241279043) (lf 4764852231) (lf 4764852231)) (lf 127005338427527) (lf 1941709) (lf 3482023)) (node (lf 113810124972175) (lf 1433647) (lf 1745045) (lf 3211591)) (node (lf 84023517438318590189256710) (lf 12685058197) (lf 958565) (lf 86871082516496)) (node (lf 2214846493) (lf 175925887434800) (lf 132506722107568) (lf 12214255651))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 44535523155985) (lf 3391773)) (node (lf 82209907429036952849055752) (lf 3288719377) (lf 53332287348761) (lf 3318163)) (node (lf 7896026205551422750854) (lf 3825655861) (lf 66528037642343) (lf 86871619387416)) (node (lf 88521357598865) (lf 56630687899719) (lf 16712114419) (lf 16107462768))) (node (node (node (lf 11476787339) (lf 16242221170) (lf 11476787339) (lf 11476787339)) (lf 129204361732267) (lf 132505178595529) (lf 3162411)) (node (lf 3422724115) (lf 1080961229026328720) (lf 136904298930389) (lf 3211625)) (node (lf 17044376608787) (lf 1531963) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 1400995) (lf 5973352521) (lf 1761463) (lf 133052584837166)))) (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 1679499) (lf 1999036)) (node (lf 25840603750407) (lf 7315234829) (lf 1745043) (lf 3440961)) (node (lf 30238650343447) (lf 4094074931) (lf 15101198496) (lf 3449251)) (node (lf 18144022454287) (lf 11658617006051033448476) (lf 1974385) (lf 113260301500446))) (node (node (node (lf 9597689991) (lf 13825253454) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 15906480269) (lf 3211529)) (node (lf 113811198697611) (lf 1360113478899384334) (lf 48934106488855) (lf 3457359)) (node (lf 87421443301511) (lf 31339772698647) (lf 2007269) (lf 102264245534736)) (node (lf 6509830175) (lf 1441184869865881632) (lf 7852679219) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 15369764960) (lf 92919001391241) (lf 92919001391241)) (lf 15637815465) (lf 53331750412305) (lf 3490079)) (node (lf 114909770817679) (lf 3288670225) (lf 66526963769417) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 8120639543) (lf 66528037642313) (lf 102264782405656)) (node (lf 123705863938201) (lf 98531217821732469624815622) (lf 16712114357) (lf 16644333688))) (node (node (node (lf 24740957888523) (lf 131956831289446) (lf 24740957888523) (lf 24740957888523)) (lf 129205167055019) (lf 132505178595473) (lf 3440943)) (node (lf 10134659219) (lf 32439284441139) (lf 123709622395033) (lf 3342701)) (node (lf 1286173) (lf 4094124059) (lf 7181459499) (lf 10469531676)) (node (lf 434217) (lf 5973286921) (lf 1693419988130267224) (lf 113261912113206)))) (node (node (node (node (lf 89070240874630) (lf 136351925076026) (lf 89070240874630) (lf 89070240874630)) (lf 88859811120682653817520134) (lf 1925259) (lf 3187075)) (node (lf 81605370651179753903570950) (lf 15906218155) (lf 133055269994642) (lf 3547567)) (node (lf 30238650327059) (lf 4094074901) (lf 63229100089443) (lf 3187075)) (node (lf 1288046537603203086) (lf 12685107373) (lf 1657386792259289136) (lf 15369224222))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 183623811194894) (lf 3490065)) (node (lf 113811198828687) (lf 96768768688294) (lf 188022327394326) (lf 3244369)) (node (lf 118207768879239) (lf 1396146674501730326) (lf 1612345848116297766) (lf 123154966773776)) (node (lf 6509830173) (lf 1679561) (lf 2007283) (lf 14362632278))) (node (node (node (lf 900812294115631238) (lf 133055940280416) (lf 900812294115631238) (lf 900812294115631238)) (lf 8560118009301034123400) (lf 62128917192777) (lf 3227941)) (node (lf 6493974569610265067656) (lf 132503030849709) (lf 123709622509781) (lf 3309923)) (node (lf 119307280490633) (lf 8120639529) (lf 132506789404841) (lf 123155503644696)) (node (lf 1008894837821505688) (lf 118210990497927) (lf 2040039) (lf 113261375242286))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 132506252353737) (lf 3277107)) (node (lf 1237139) (lf 63225610002451) (lf 9150593986187843240088) (lf 3457393)) (node (lf 51131384569883) (lf 103916399648939) (lf 129758144512170) (lf 15369207836)) (node (lf 1482915) (lf 15638012103) (lf 16712114409) (lf 15369420854)))) (node (node (node (node (lf 2617319431) (lf 1876035) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 7315529805) (lf 3293443)) (node (lf 87420906365063) (lf 12684992653) (lf 7852499029) (lf 3260741)) (node (lf 47830836371463) (lf 12148170901) (lf 1089999767986790562) (lf 3416479)) (node (lf 87971601760398) (lf 851282596235411612) (lf 132506789224625) (lf 133051511095326))) (node (node (node (lf 13356032135) (lf 14362124374) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 114363102445710) (lf 3326231)) (node (lf 1187857) (lf 96218677297294) (lf 53332287348821) (lf 3490135)) (node (lf 100615985488007) (lf 12282388647) (lf 128108608643239) (lf 131951059927056)) (node (lf 6509830161) (lf 1876173) (lf 2007157) (lf 15436374118))) (node (node (node (lf 2885804043) (lf 15705350250) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 123709085573325) (lf 3162407)) (node (lf 7674638256168252850312) (lf 132503030833297) (lf 136904298930391) (lf 3457383)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 132506789159081) (lf 131951596797976)) (node (lf 352291) (lf 1646665) (lf 1990871) (lf 15369355310))) (node (node (node (lf 918828892453707914) (lf 136355683172466) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288703019) (lf 8855446076609906966728) (lf 3424567)) (node (lf 10182981059645284720658) (lf 133603213615283) (lf 53332555702301) (lf 3359091)) (node (lf 103914654638221) (lf 103366643826858) (lf 132507057873101) (lf 133051376877596)) (node (lf 1482925) (lf 14027399305) (lf 1121530463204868280) (lf 133053121708086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123157785346106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724216359) (lf 1695949) (lf 16443613373)) (node (lf 25840603750411) (lf 7315267629) (lf 1761493) (lf 3350935)) (node (lf 954862087519248530) (lf 8929043885775664726162) (lf 1585320401054597152) (lf 3252619)) (node (lf 103364630315148) (lf 4094124061) (lf 16175177901) (lf 100066161770526))) (node (node (node (lf 2617434119) (lf 16643981379) (lf 2617434119) (lf 2617434119)) (lf 8486322024707362447522) (lf 1679501) (lf 3514795)) (node (lf 113811198713999) (lf 26941189316623) (lf 16443449557) (lf 3342663)) (node (lf 87421443301523) (lf 16443220149) (lf 1876195) (lf 10939924496)) (node (lf 2214846489) (lf 175925887434784) (lf 1085497268139327664) (lf 12215148598))) (node (node (node (lf 92918464454791) (lf 133055269191766) (lf 92918464454791) (lf 92918464454791)) (lf 15637749927) (lf 53331750412361) (lf 3359007)) (node (lf 97316511015053) (lf 7583703087) (lf 66526426882121) (lf 3375457)) (node (lf 1253401) (lf 66524279136309) (lf 62129454243913) (lf 10939990040)) (node (lf 123705863954585) (lf 56630687948871) (lf 16443662549) (lf 16241279011))) (node (node (node (lf 1171595) (lf 16643981413) (lf 1171595) (lf 1171595)) (lf 102815948431499) (lf 114912858284177) (lf 3244331)) (node (lf 1812127763) (lf 1080961229026295952) (lf 123709622493337) (lf 3309929)) (node (lf 17044376608779) (lf 33539064487963) (lf 1925227) (lf 95667980976156)) (node (lf 1466531) (lf 7047094345) (lf 1117025763931635894) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 56628540137479) (lf 1925327) (lf 1933500)) (node (lf 43432789794823) (lf 11879686315) (lf 1990871) (lf 3473729)) (node (lf 47830836387863) (lf 7852171315) (lf 123709555343520) (lf 3473785)) (node (lf 1288047087694594070) (lf 103916399665309) (lf 1657386792527921232) (lf 117658348077086))) (node (node (node (lf 10134560903) (lf 15369617486) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 1695823) (lf 3326217)) (node (lf 96217938911367) (lf 1360112928808026126) (lf 188022394642502) (lf 3490127)) (node (lf 100615985504407) (lf 30239992635415) (lf 1892455) (lf 9664225296)) (node (lf 2214830105) (lf 581699) (lf 7718330419) (lf 13825064995))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 12416524425) (lf 62127843434513) (lf 3522847)) (node (lf 114910844559503) (lf 7583703081) (lf 66526963769369) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 108807456308923179341512744) (lf 10201096216)) (node (lf 123705863938193) (lf 118211393167559) (lf 16443416757) (lf 100067235512366))) (node (node (node (lf 24740957921293) (lf 133056342933606) (lf 24740957921293) (lf 24740957921293)) (lf 129204361715851) (lf 132506252353741) (lf 3457327)) (node (lf 12013707411) (lf 63225610018867) (lf 136904298930329) (lf 3285391)) (node (lf 33537051025429) (lf 3959840811) (lf 15906726115) (lf 113260167282716)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 1693419988130267192) (lf 117659958689846)))) (node (node (node (node (lf 1105927) (lf 13825065027) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 128656686547082) (lf 3195139)) (node (lf 87420906365067) (lf 12685025453) (lf 1744981) (lf 3178821)) (node (lf 47830836371475) (lf 7852236853) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 87971601760398) (lf 12685107357) (lf 132507057856721) (lf 126454441230366))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 1504246261309030414) (lf 3522833)) (node (lf 7600770206283894702214) (lf 792729753094504590) (lf 1777879) (lf 3359063)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 1612345848116068390) (lf 15369109520)) (node (lf 2214797329) (lf 1745097) (lf 16443662563) (lf 15033172003))) (node (node (node (lf 1138699) (lf 136354475212896) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 62128917192721) (lf 3260709)) (node (lf 7674566190327676371080) (lf 97318524493969) (lf 136903762043093) (lf 3342691)) (node (lf 119309428007061) (lf 8120639513) (lf 136904835915977) (lf 15369175064)) (node (lf 1008894837821505680) (lf 127007083520135) (lf 2040023) (lf 117659421818926))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 8633913990596238000266) (lf 123709085524113) (lf 3309875)) (node (lf 1466515) (lf 92487031319405306755432466) (lf 9150562459341049888920) (lf 3482023)) (node (lf 51131384569869) (lf 103366643826858) (lf 1941613) (lf 126454307012636)) (node (lf 1417385) (lf 13490512009) (lf 16712114393) (lf 126456051843126)))) (node (node (node (node (lf 4764803079) (lf 15435874371) (lf 4764803079) (lf 4764803079)) (lf 127004935774343) (lf 7315628109) (lf 3326211)) (node (lf 96216999387271) (lf 15906349229) (lf 7852433429) (lf 3293509)) (node (lf 47832447049751) (lf 16443154611) (lf 827491) (lf 3383707)) (node (lf 10671538318) (lf 4094107697) (lf 132506990739664) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 15369683030) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766601) (lf 1712209) (lf 3490073)) (node (lf 82208726765350394861289480) (lf 1450033) (lf 66526426882133) (lf 3539287)) (node (lf 118208171532423) (lf 12282388631) (lf 128108608413863) (lf 133050571571216)) (node (lf 88521357631641) (lf 125358554317000) (lf 66528306159701) (lf 15704342563))) (node (node (node (lf 2885902347) (lf 16107044965) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 132505178595533) (lf 3211559)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 123709622509721) (lf 3506535)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 136904835670185) (lf 133051108442136)) (node (lf 417827) (lf 5436416071) (lf 1990839) (lf 126455514972206))) (node (node (lf 1171471) (lf 4094009387) (lf 8265082710607389065360) (lf 3473719)) (node (lf 86321931657363) (lf 102816619585683) (lf 1567303803253391388) (lf 3195253)) (node (lf 846764701413179532) (lf 12550815914) (lf 132507057873069) (lf 136349911810076)) (node (lf 1876141) (lf 15638143177) (lf 942187) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 12483076154) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 15772278989) (lf 1999084)) (node (lf 43432789794827) (lf 4094009357) (lf 14430150803) (lf 3375425)) (node (lf 1237015) (lf 1482805) (lf 15101264080) (lf 3375481)) (node (lf 1302559) (lf 4094074909) (lf 15906480301) (lf 102265185058846))) (node (node (node (lf 4764917767) (lf 117661569302606) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 15906513101) (lf 3547567)) (node (lf 96217938911371) (lf 1360113478899417126) (lf 14564368533) (lf 3359055)) (node (lf 100615582834835) (lf 16443154581) (lf 1908965) (lf 95667175669776)) (node (lf 53328528793625) (lf 175925887369248) (lf 1990771) (lf 12482723875))) (node (node (node (lf 92919001325703) (lf 136353804124246) (lf 92919001325703) (lf 92919001325703)) (lf 12416589993) (lf 62127843434569) (lf 3440927)) (node (lf 114908697059469) (lf 62125695688721) (lf 66526426882073) (lf 3440993)) (node (lf 48929945346057) (lf 3825655849) (lf 66527500755017) (lf 95667712540696)) (node (lf 123705863954577) (lf 98530627489893313900199942) (lf 16443662517) (lf 16241680498))) (node (node (node (lf 1400971) (lf 16644874360) (lf 1400971) (lf 1400971)) (lf 129205167038635) (lf 132506252353743) (lf 3309867)) (node (lf 3422740499) (lf 1080961228892078224) (lf 136903762026649) (lf 3342697)) (node (lf 32437673631771) (lf 4094124083) (lf 7315742819) (lf 100066027552796)) (node (lf 1859747) (lf 5436416009) (lf 2039929) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 131953878499386) (lf 1335435) (lf 1335435)) (lf 88858040197222780681601030) (lf 1695883) (lf 16376496316)) (node (lf 43433863536647) (lf 12684992683) (lf 1761427) (lf 3506497)) (node (lf 47830433718279) (lf 4094107701) (lf 123709555343520) (lf 3506553)) (node (lf 1288047087694594062) (lf 12685107381) (lf 1657386792527921200) (lf 123155906297886))) (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 44535523106831) (lf 3211535)) (node (lf 113810124955783) (lf 97318524510351) (lf 188022394642454) (lf 3539279)) (node (lf 118208171548823) (lf 1396146674501828646) (lf 57731273252903) (lf 113259361976336)) (node (lf 2214830097) (lf 811075) (lf 1666395641519816754) (lf 13825761358))) (node (node (node (lf 110512261177481) (lf 128657893703776) (lf 110512261177481) (lf 110512261177481)) (lf 15637881001) (lf 62128917192781) (lf 3178789)) (node (lf 97317584773257) (lf 7583703057) (lf 103971162662587912732344344) (lf 3539297)) (node (lf 101715094462613) (lf 66524279136281) (lf 108807751456828358694338600) (lf 113259898847256)) (node (lf 123705863905425) (lf 127007486189767) (lf 9150688575524852891828) (lf 102266258800686))) (node (node (node (lf 42333143965709) (lf 136354877866086) (lf 42333143965709) (lf 42333143965709)) (lf 129205167022219) (lf 123709085556881) (lf 3506479)) (node (lf 1220755) (lf 32439284424723) (lf 136903761928345) (lf 3375473)) (node (lf 33537051025421) (lf 3959840795) (lf 15906726059) (lf 117658213859356)) (node (lf 1384611) (lf 14027399367) (lf 1693419988130136120) (lf 123157516910646)))) (node (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 96218610196615) (lf 1679437) (lf 3227907)) (node (lf 96216999387275) (lf 11879686285) (lf 6241853525) (lf 3195205)) (node (lf 47832446984211) (lf 12416622771) (lf 133606435250403) (lf 3277179)) (node (lf 10738720918) (lf 12685058205) (lf 132507057856689) (lf 128653464518686))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 183623744012302) (lf 3326229)) (node (lf 7600842263877932630150) (lf 96768768688270) (lf 1761431) (lf 3424599)) (node (lf 100615985488019) (lf 12416639155) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 53328528744465) (lf 1876169) (lf 16443662515) (lf 15033720928))) (node (node (node (lf 1812045835) (lf 15435874405) (lf 1812045835) (lf 1812045835)) (lf 32438747504683) (lf 101553310987325458780586000) (lf 3309861)) (node (lf 7674638247921714299016) (lf 132503030849705) (lf 119311441764505) (lf 3359079)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 136905372803273) (lf 126454038577176)) (node (lf 1008894837687255184) (lf 127007486173319) (lf 2039991) (lf 123156980039726))) (node (node (node (lf 918820095555379338) (lf 133057014022256) (lf 918820095555379338) (lf 918820095555379338)) (lf 8633913991695749628042) (lf 132505178546321) (lf 3326259)) (node (lf 29139004497941) (lf 102816619602099) (lf 9150593986187843141784) (lf 3506545)) (node (lf 85835946946058649289785356) (lf 12617998514) (lf 13429720636300764741676) (lf 128653330300956)) (node (lf 1482921) (lf 14564335817) (lf 16712114361) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 15704342595) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 7315496973) (lf 3350935)) (node (lf 113809185431687) (lf 15906218125) (lf 1777877) (lf 3342661)) (node (lf 47832446984199) (lf 12685090997) (lf 860261) (lf 83572547584016)) (node (lf 1318945) (lf 3825606689) (lf 132506990739632) (lf 11677319203))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 11879653543) (lf 53331750412365) (lf 3522841)) (node (lf 82209907429036952849072140) (lf 3288719405) (lf 53332287348809) (lf 3211609)) (node (lf 118209782210711) (lf 828762948696850582) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 88521357631633) (lf 1630279) (lf 66528306159669) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 102816082665643) (lf 114912858316945) (lf 3309863)) (node (lf 1204243) (lf 797232803100295312) (lf 136903762043081) (lf 3539303)) (node (lf 7969822190145161576584) (lf 1116994424628740264) (lf 9150666052579048063144) (lf 136349643374616)) (node (lf 811043) (lf 7047028807) (lf 1892567) (lf 128654538260526))) (node (node (lf 25840603766799) (lf 3020251149) (lf 8855378520966094717072) (lf 3506487)) (node (lf 99516339658901) (lf 133603213631667) (lf 1843297) (lf 3277173)) (node (lf 87971467526284) (lf 1548349) (lf 15906726093) (lf 10603487262)) (node (lf 1876149) (lf 14564270217) (lf 942139) (lf 12482797626))))) (node (node (node (node (node (lf 1204359) (lf 15369453626) (lf 1204359) (lf 1204359)) (lf 30239724199943) (lf 1925325) (lf 16376496316)) (node (lf 43433863536651) (lf 7315365933) (lf 1990869) (lf 3408193)) (node (lf 17044108140563) (lf 3825639475) (lf 15101264032) (lf 3424633)) (node (lf 18144022454295) (lf 4094009373) (lf 8855504637150434525356) (lf 10603749406))) (node (node (node (lf 4765048839) (lf 123159127523406) (lf 4765048839) (lf 4765048839)) (lf 8486322021408760414342) (lf 14027432077) (lf 3383707)) (node (lf 113810124955787) (lf 1360113478899417102) (lf 1761367) (lf 3440975)) (node (lf 118207768879251) (lf 1499191) (lf 1941733) (lf 100065222246416)) (node (lf 2214846481) (lf 175925618933792) (lf 7852679267) (lf 12483584058))) (node (node (node (lf 110511187370119) (lf 15033213024) (lf 110511187370119) (lf 110511187370119)) (lf 11879653513) (lf 62128917192783) (lf 3473695)) (node (lf 97317584773263) (lf 7583703085) (lf 66526963769429) (lf 3473761)) (node (lf 48929945329673) (lf 3825655833) (lf 66527500754985) (lf 100065759117336)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 16712114389) (lf 16643981347))) (node (node (node (lf 15944059559947) (lf 128658296356966) (lf 15944059559947) (lf 15944059559947)) (lf 102816082649227) (lf 123709085573265) (lf 3359023)) (node (lf 3422773267) (lf 1466419) (lf 136904298930377) (lf 3244397)) (node (lf 10404224881745549475850) (lf 4094124075) (lf 7315742763) (lf 102265050841116)) (node (lf 368681) (lf 7047159881) (lf 66527500640313) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 133053390143546) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 15772278923) (lf 3162371)) (node (lf 43433863667727) (lf 11611234445) (lf 1990803) (lf 3522881)) (node (lf 47832447000599) (lf 7852204085) (lf 1859683) (lf 3539321)) (node (lf 1288047087694561294) (lf 103916399599773) (lf 1657386792527724592) (lf 10604027934))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 2751782921) (lf 183623811194950) (lf 3457297)) (node (lf 113811198697607) (lf 792729753094504590) (lf 1540279456911376406) (lf 3211601)) (node (lf 100615582834823) (lf 1396146674501828630) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 16443662563) (lf 14362001443))) (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 15637749897) (lf 53331750395921) (lf 3195173)) (node (lf 114910844690577) (lf 97318524526737) (lf 103972048106303450790821912) (lf 3162467)) (node (lf 119307280507029) (lf 8120639541) (lf 132506789404873) (lf 117657945423896)) (node (lf 725166411895472272) (lf 113812943986823) (lf 2040051) (lf 11677491246))) (node (node (node (lf 86321394720907) (lf 131957099724906) (lf 86321394720907) (lf 86321394720907)) (lf 6862972516324592599178) (lf 132505178579089) (lf 3522863)) (node (lf 12013723795) (lf 63225878470707) (lf 9150593986187843240136) (lf 3441009)) (node (lf 51129237069837) (lf 3959775259) (lf 15772442795) (lf 123155772080156)) (node (lf 1417379) (lf 14564270279) (lf 1693419987324829752) (lf 12214640694)))) (node (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 6241787981) (lf 3285391)) (node (lf 113809185431691) (lf 15906250925) (lf 7852466261) (lf 3227973)) (node (lf 30238650327047) (lf 12685058227) (lf 1089997568963535010) (lf 3342715)) (node (lf 10738720910) (lf 12684992669) (lf 132507057660081) (lf 131951999451166))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 3825541129) (lf 14027448463) (lf 3162391)) (node (lf 7600842271574514024582) (lf 96768768655502) (lf 1777753) (lf 3473751)) (node (lf 118208171532435) (lf 100617327796375) (lf 15638257891) (lf 128652524994576)) (node (lf 6509830169) (lf 1745101) (lf 1990835) (lf 15435874339))) (node (node (node (lf 1812062219) (lf 15704342629) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 101553901283135817486237712) (lf 3326245)) (node (lf 7674638256168252850316) (lf 132503030849681) (lf 123709622509769) (lf 3424615)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 136905372803241) (lf 128653061865496)) (node (lf 319523) (lf 963883583378350214) (lf 1990887) (lf 11677769774))) (node (node (node (lf 918828891648401546) (lf 136355548954736) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 132506252353681) (lf 3359031)) (node (lf 46731190542357) (lf 102816485367955) (lf 53332555767837) (lf 3539313)) (node (lf 103914654638229) (lf 12617998506) (lf 16175177963) (lf 131951865233436)) (node (lf 1876137) (lf 15638077641) (lf 136905641238745) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (lf 127005875364007) (lf 1712333) (lf 3449251)) (node (lf 96217938927759) (lf 8707709976289488486540) (lf 2007253) (lf 3162439)) (node (lf 84022336846697872777953286) (lf 12416622741) (lf 893029) (lf 85771570872336)) (node (lf 18144022470681) (lf 1441184869865881632) (lf 132506990543024) (lf 11678277678))) (node (node (node (lf 9740205152083657170950) (lf 128657222615126) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524455) (lf 62127843434573) (lf 3244315)) (node (lf 82209907429036952849072136) (lf 3288719401) (lf 66526963769431) (lf 3244381)) (node (lf 7896026202252887867526) (lf 1515577) (lf 1908841) (lf 85772107743256)) (node (lf 123705863954589) (lf 47834058006599) (lf 13724904574675183108148) (lf 16107044899))) (node (node (node (lf 1155211) (lf 16241279077) (lf 1155211) (lf 1155211)) (lf 96218878664843) (lf 123709085573321) (lf 3326247)) (node (lf 1812111379) (lf 1080961229026328744) (lf 119311441666201) (lf 3178857)) (node (lf 7969822190145161560200) (lf 1116994424494424216) (lf 8855486620552901755048) (lf 86871887822876)) (node (lf 1368227) (lf 4899528713) (lf 1892535) (lf 131953073193006))) (node (node (lf 43432789811215) (lf 7315234859) (lf 8855446076609906966672) (lf 3522871)) (node (lf 117108525703317) (lf 133603213598867) (lf 1585320401323098144) (lf 3309941)) (node (lf 103364831715476) (lf 4094124085) (lf 15906726061) (lf 10940039198)) (node (lf 1026919682631073954) (lf 15638012041) (lf 876603) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9243dc51f0ae9 0x10ba43ec2cd0586 0xeb4297487f888e 0x77429848818756) (w 0xfd41dd488383ae 0x221e43e8590910b 0x1b52444c07d054d 0x1c6c321488b8e36)) (q (w 0x62c446c6850c87 0x22463848668911f 0x150442948938dae 0x132c3aa48959096) (w 0x1a1244cc541112f 0x132c3ac489b8e36 0x1a3a44ec877109e 0x1c24322489f8c4a))) (q (q (w 0x225c42548a18dae 0x188c346489790da 0x1c1a451c649074e 0x229e34488a58e12) (w 0x1c2437748a98bd6 0x137c1dd46ef8e0e 0x22b638d86669157 0x22be0c786430e09)) (q (w 0x1c1e38387090d89 0x22ce2f688b18a06 0x17a245ac1a90a05 0x190c36148b78a82) (w 0x22ee38d87049173 0x1cd245ec88b0e09 0x1c8245fc86908a6 0x1952460c79708a6)))) (q (q (q (w 0xebc0f5869b0d82 0x231638486889187 0x199a463c6210db1 0x22ec33b46679136) (w 0x221620f88849177 0x1c6c37648c98872 0x117423183ba9197 0x192e312864a919b)) (q (w 0x1944467c7030dcd 0x1a5a468c1eb0aea 0x15d61d78575119e 0x1bd4318c6cb0c61) (w 0x234e13482b8919f 0x1bb246ac2090549 0xb0c1d348d7915a 0x19ac379864691b3))) (q (q (w 0x2376094819891b7 0x1cc2443c541110d 0x164246fc1a9034e 0x1bb41d385030bce) (w 0x42470c6850d86 0x662471c1e305fe 0x4f40cd48e5838a 0x23a61a4832c91cf)) (q (w 0xfc61f8853b0ac1 0x162c29dc8cb0da9 0x23ae46d818c8dab 0x23b614682910c0d) (w 0x2212477c5770b35 0x23c62838509093a 0x63a479c7030d2d 0xdd247ac3a5111a))))) (q (q (q (q (w 0x4b40cc48f78726 0x23ee3d8801091f3 0x23f63e580b10fd1 0x1f2c3d180a50021) (w 0x240636586c891ff 0x1bcc35449038d1a 0x241e36586aa920b 0x187c33c49098cda)) (q (w 0x243645c85009217 0x423dac7b50021 0x116428447a78f4e 0x141c27484e30776) (w 0x22ae26a88aa921f 0x19aa488c90f1049 0x1a2c154866b8c42 0x245622c83ba9227))) (q (q (w 0x17b248bc71b0ced 0x245c3424919914e 0x1a5248ec3311237 0x13341d786bd0e26) (w 0x247e311867c899b 0x1812490c6490662 0x2214491c5270a52 0x249e38486b4924b)) (q (w 0x24ae25789298c8a 0x1c14496c71b0d65 0x24c64858644925f 0x24ce2c886250ded) (w 0x1a3c25886250d75 0x24d63d180108d1f 0x1a9a312c6250cdd 0x10cc2578937924e)))) (q (q (q (w 0x24ee1a488449273 0x12fc3fd493d8fd6 0x1b0a49fc7ed0fd6 0x188c3244941925a) (w 0x192644d86b28c47 0x1ace3f6834910a5 0x19c2053c0a7032d 0x185e32982f30c2e)) (q (w 0x19c641d87b103fd 0x181a3d8c693075d 0x195a44dc5270a52 0x65230ec1eb0c3a) (w 0x1e8c00886578246 0x250e48183a48f47 0x66a4a2c2690561 0x2c40cd4947814a))) (q (q (w 0x145628a85709293 0x1a924a5c9130749 0x253e361894d8e36 0x241432349518866) (w 0x1ada4aac43312a7 0x224433c4957918e 0x1f444aa818e9123 0x24ac0c749558f02)) (q (w 0x25663c087d31257 0x24e63c589390f11 0x256e40483830ee5 0x25763bc8383101d) (w 0x20924afc8a3031d 0x1ad435484af0866 0x1914323861f0c42 0x4230fc939031e)))))) (q (q (q (q (q (w 0x1eb400846b58f3e 0x1eb618c81028f3f 0x63a49cc2670569 0x8924b0c2a911b6) (w 0xfdc2b0422583be 0x16824b1c59f0b3a 0x1bc24b2c3f507f6 0x12fc3f149678c42)) (q (w 0xf5421c49698fa6 0x25ae16083a687ab 0x1be246bc8d70b19 0x6ec0ca46f98e36) (w 0xd724b6c12d0e37 0xb724b7c1f303f2 0x120c1dd4971848a 0x25d6173837292e7))) (q (q (w 0x21aa4bbc24d0801 0x210a4bcc5dd0bb2 0x25e64bc883d0bae 0xc5618a831d06e9) (w 0x183a4bdc8910555 0xc326897d8e22 0x14fc2f5497f83d6 0x260e2dd85ec9303)) (q (w 0x40a4c2c4cb0bd9 0xff402844a5894a 0x17442e9883c930f 0x173c2e988429313) (w 0x26362ec88449317 0x210a4c7c98b10f2 0x1fe24c8c7eb0bb6 0x26464c885e10bb2)))) (q (q (q (w 0x264e15386670749 0x183e308860f0005 0x18463138677065d 0x66a313c0370871) (w 0x22ec2f7467781e2 0xa2c13948bb8662 0x265e15c82b7132b 0x1a144ccc37d0745)) (q (w 0x78415c499b86ea 0x265e4cb899d83be 0x267e1a383490eb9 0x1f2a111c1df0445) (w 0x11841dd49a18692 0x26961a685ec9347 0x66a4c2c34d1309 0x82429a49a7820a))) (q (q (w 0x79429185169353 0x26b6310867a9357 0x11ea4d7c5730ae1 0x26c62ce859f07ee) (w 0xe9c4d9c91b11d1 0x26de1a483a6936b 0x15c24dcc5410bdd 0x232c35249bb8aee)) (q (w 0x1a2a465c5910d4b 0x16e430246218c42 0x188631086f0937b 0xdf430446f1874e) (w 0x15dc30249bf8b72 0x17542e987ea9383 0x17442e785169387 0x176c2ef8516938b))))) (q (q (q (q (w 0x235e46b82a6938f 0xcba4e4c0f10329 0x27361d189cb9236 0x18124e7c5731379) (w 0xad24e8c60b0646 0xad24e9c28d0526 0xd411349d5847a 0x275e15a82b9047a)) (q (w 0x181236cc9ad0db1 0x16e430349ad8ae6 0x16c430249d98ae6 0x277624f849093b7) (w 0x14f24efc4610871 0x165c2c349e1842e 0x279616982b693c7 0xdf44f3c5730c15))) (q (q (w 0x153e2a7859a93d3 0x19e633c88c50745 0x14ba462c5b90bd9 0x119428249eb8a7e) (w 0x27be05688dc93db 0x1ce24f8c99906e9 0xb0c4f9c7df0582 0x21f44f949f58542)) (q (w 0x2b401a819a93e7 0x1b5e38486d693ef 0xb92288c5110a69 0x9242b0470983f2) (w 0xeea4fcc59b0b3e 0xe624fdc4d109ae 0x6fc28449fd8526 0x224644882a493ff)))) (q (q (q (w 0x2312273c4e70775 0x13142f648c58e0a 0xb8c0f982e09403 0xb8e29f825085c3) (w 0x1bb2501c2e706f5 0x1b641984a05922e 0x16e42f546d98a66 0x282613582b8940f)) (q (w 0x19ba48ac45f1229 0x1d0c008466f9266 0x24ce485832e8e87 0xebc001897d0d25) (w 0xba4176897e8d27 0x7b60f6801092fb 0xeea505c4710775 0x24c0cb4a0d87ee))) (q (q (w 0x284617e837a941f 0x284e28483f50a0d 0x1d12251c4a30c09 0x65a50ac7cb068e) (w 0xeea50bc093038a 0x13fa026c1f7009a 0x114c28149439286 0x286e36586f49433)) (q (w 0x195a355c6ab110e 0x130427f48878386 0xcbc48d83a6943b 0x1f2c03e8726943f) (w 0x185e30b81ea9443 0x12b2511c30b0b52 0x230a512c18b1252 0x42c0c54a278512))))))) (q (q (q (q (q (q (w 0x17642ee85169453 0xcbc498818e8a2f 0xc6c2da85cc9457 0x246648c83a2945b) (w 0x141428381cb08f9 0x140a517c3b70766 0x28c625789419282 0x11541d788f30d61)) (q (w 0x13a427183ba88ab 0xaec29f85a08d63 0x23ce1a983a70bde 0x282a273c4e109cd) (w 0x1942094a0b88d6 0xc6c19183729467 0x22e645c8502946b 0x17ba51bc1650315))) (q (q (w 0x22c62a084cb1162 0x6624eac9d50571 0x286c3644a398382 0x150c228858a8d93) (w 0x140c4a7842e8a87 0x247e48f86b89437 0x62a51dc931065d 0x111c2c548b99172)) (q (w 0x28fe1368a10947b 0x892520c4430a05 0xe4c3b14a43847a 0x1a7634e83ae948b) (w 0x150429788bd0bdd 0x14ba523c7db0fbe 0x6dc51846d58daa 0x111c36a4a49821e)))) (q (q (q (w 0x1b2c35c46d58a82 0x1fc08d89548d73 0x70c21d87250f02 0x141c282819d039a) (w 0x1bbc2c549558fa2 0x19fe348867e9497 0x111c43f86a50b15 0x293e0ce8508949b)) (q (w 0x62a528c4470b1d 0x10942824a538236 0x1c141a985ee94ab 0x296624383ba94af) (w 0x16fc34d86c10dfd 0x15042974a5b875e 0x1a5e34b83ae94bb 0x1d1252fc5c10c09))) (q (q (w 0xeba530c4af0216 0xa0c2ba469b8d36 0x1bcc323818c94c7 0x1fc21986a98d52) (w 0x25464a8850294cb 0x299e08581a51461 0xe8a534c11b065d 0x1812535c5ef114e)) (q (w 0xf0c2174a6d8b86 0x29c61e1887e94df 0x632539c92f0955 0xd1c1d34a7580fe) (w 0x3ae07587ac94ef 0x14622e6c5290b99 0x78c181451983ca 0x9be0f0826e8607))))) (q (q (q (q (w 0x9c2139c1e104e5 0x77c113427183c2 0xfc629283f0844f 0x9d2180c1e30601) (w 0x149c2c3427583c2 0x1576292855c8b0f 0x15822afc5250abd 0x7944e245618a4a)) (q (w 0x26560f089948f5b 0x28b24e2c1e5138d 0x79428b49c78a52 0x152e28e854a8a2f) (w 0xf222dfc5210b7d 0x76412d43c98756 0x153628e854c84b7 0x832179c1db05e5))) (q (q (w 0x75c108420d83ae 0x83e0eb820e8423 0xf121e3c3ab078d 0x77428943c58756) (w 0x278e29389e28a27 0x275a504c0a51411 0x1484511499d933a 0x288e2608a4893af)) (q (w 0xa30cc6190005 0x184c001461b8c36 0xe30a80028c27 0x7aa30ac64d03d5) (w 0x19440f5464d8c9e 0x194632981ea8c9f 0xeba0f5c65503d5 0x1a641d746538d2a)))) (q (q (q (w 0x195638a8600875f 0x1902300c7170c01 0x1bcc31746418e32 0x18ee365863a8c5f) (w 0x18f2319c6910c65 0x1c44367463d8d22 0x1a56388869e8d23 0x196231bc7110c6d)) (q (w 0x1c4433046598e22 0x1a6638986fa8cc3 0x1932309c7130c25 0x1c4c329464d8e26) (w 0xe38180028ca7 0x1a5a327c7030c9d 0x1bac32846978e06 0xebe37583ae8ca3))) (q (q (w 0x1a6a30cc6c10c31 0x1a0c315469b8d82 0x18d634186348c57 0x197a31cc6830c71) (w 0x1a0c33a465f8d06 0x186e341861a8ceb 0x420efc1df0021 0x79400841f183e2)) (q (w 0x7860f0801083cb 0x420f1c1e30021 0x1ea400841ef83de 0x1a7e3bf80108d07) (w 0x42360c7b90021 0x1f0400846cb8f8a 0x1bae3b080108d9f 0x42379c7c90021)))))) (q (q (q (q (q (w 0x1c8c00846fb8f7a 0x2600481fe8023 0x7fa006c00d03fd 0xeb4289400f801e) (w 0x148c28c41ff8a36 0xfc612183f08a27 0x278a28cc49f138d 0x76c4eb451b884a)) (q (w 0x1c463ec8a588e07 0x1c4e26184bb0d35 0x162a38aca73116d 0xe6c2f54717935a) (w 0x3400481e28e33 0x1d861c183a28e47 0x230a3bfc2bb0749 0x4fa2a2c5450a8e))) (q (q (w 0xa3413847a9805e 0x2c3dcc37b06ea 0x1f0644f83a48f7b 0x1f161d286210b1d) (w 0x19ca3e4c07f12b1 0x24bc25646738c32 0x17fc3e648c38bda 0x19fc1a3832e92b3)) (q (w 0x1f2c08784ad0d76 0x7aa4ebc2e705fa 0x16044fc49e38e26 0x1c9408d87c8945b) (w 0xf0c0e181cd0f02 0x1f440ce84b709e6 0x107c20185090a0a 0x1f2c3e98711076e)))) (q (q (q (w 0x1f6c2ed85d90b9e 0xa6c2c347c98bae 0x163a524c6050c12 0x29ce21d846710fa) (w 0x63c08c81130c35 0x65c02e817c94f3 0x29f61a98a6a94f7 0x142253fc9670b1d)) (q (w 0x2a0e2368a818396 0x17ba542c06104e1 0x2a261d38a87914e 0x167c2cd82bb0a7e) (w 0x3c00486b49517 0x1aa42184a8d801a 0x190c03d818c8d53 0x1fc2258430951f))) (q (q (w 0x2462548c685129a 0x2a4e30585b906fa 0x230a54ac1050961 0x22341d148c3821e) (w 0x162c352842e952f 0x2a6e24f86089533 0x1c5a54ec10f0959 0xf0c25586b712ce)) (q (w 0xd3446147178a82 0x227c1be83a89187 0x1b8e34d86e28753 0x2a7e1d189bf0bd9) (w 0x24b444f8aa18e0a 0x1b842a54aa38d76 0x2640cc464d8c9a 0x2a962fd87dc8dc3))))) (q (q (q (q (w 0xe94345896714e5 0x1824302837d0ae6 0x73443e847d093e 0x1f641dd84c50e8a) (w 0x25ca539c19d0fbe 0x2a8c2564aa78fb2 0x42c555c3531553 0x7140e687810e8a)) (q (w 0x1f4c539819d08fa 0x29ce2838505154e 0x181414d840b0b0d 0x29cc24f8aa78c12) (w 0x29ce3f187d90776 0x127c30285771549 0x1f243f087d90776 0x1f641dd849d14e6))) (q (q (w 0x23e60e188f894e7 0x141a556c1050331 0x1f641dd8a7309c2 0x2ac62e38a48955f) (w 0xe8a559c5c70c09 0x18241be8a150d1e 0x25543a2810f0b8e 0x1f6c27087d10786)) (q (w 0x1f4c2ea87cb0ba2 0x171c553468f8ba6 0x2abc0ce868f13da 0x1f641dd8a7309c2) (w 0x1a3e2bd859c89c3 0x28561d386210b21 0x1732539c3230c15 0xb9c1ba4aa78646)))) (q (q (q (w 0x6540a7817c955f 0x1814553860a956b 0x2a363ec8a8c954f 0x841e44ab78526) (w 0xf2604586928043 0xe8a349c4a3154d 0xfdc2ce4ab9836e 0x842174abb8b3e)) (q (w 0xc3c2df40218862 0x104a187c5e90bde 0x1afc27d4abd8842 0x106c53144fb8d2e) (w 0x1a5e2a0858b0b22 0x13fa35fc61d0dc9 0x183a372c3a31206 0x172c5534a6380a6))) (q (q (w 0x167c2a882d9151a 0x1c942bb89c111de 0x10ec22384490fbe 0x65401786b4951b) (w 0x6743c08657032e 0x10c235ac503116a 0x46c3c0819b00f6 0x253449684ad020a)) (q (w 0x6dc3a24abf8d86 0x104455f85030d6a 0x1f4c2ef87cb151a 0x1f842fd87dd12d2) (w 0x27e41d98aa68d6b 0x10ec22387df0aee 0x127c5534a8d8fb2 0x2b062bb89c1157f)))))))) (q (q (q (q (q (q (q (w 0x1f7c38b85b90e29 0xf0c4b487e31582 0x1ad454687d30fb6 0x1ad63f085fb0fba) (w 0x16d41bd839104e1 0x104c21086050c16 0x18242da83748e2b 0x2a362eb86b48e2f)) (q (w 0x2aec2e28559156d 0x15dc4e088ef0c16 0x2ade21d84470fbe 0x10ba4f5c9eb11dd) (w 0xf0c2038711156e 0x12ac35b89050fba 0xe8a388c7db0786 0xe4c3b189a10362))) (q (q (w 0x194508837706fa 0x1aec44f842b0e2a 0x1c442b185ff0f9a 0x1f8c3ed83c30956) (w 0x1f4c54689690d6a 0x1c4618b83028d6b 0x25a61bd871586ee 0x1f342f08a8d8ada)) (q (w 0x1f842fd87dd0bfa 0x1ad42468483154e 0x62a35ac6b50bb2 0xfec477490d921a) (w 0x22a41d14ab787ea 0x2b0e50585089583 0x298625b84e914c1 0x1ef2562c3c30955)))) (q (q (q (w 0x2b1e24887bd81e6 0x2b2656184d10a0d 0x1414238846b09c1 0x10941db8aa69597) (w 0x1f54509850909c2 0x15f45524acd8d6a 0x13841db87e1154e 0xdd2270c6b50faa)) (q (w 0xdf430485cd0636 0x163c37b889f074a 0x1f34567c19d10fa 0x10ec2398ad18bfa) (w 0x1f8456585050fbe 0x1f545538573159a 0x2b4e27083b30d6a 0x2b56248800b0825))) (q (q (w 0x2b3a56bc10b0959 0x1e040e287250896 0x6741a98aa315ae 0x1f341d98aa70ae6) (w 0x138427487450bfa 0x2b4c25b86b50faa 0x1f7c3f087e3159a 0x10ac5538ad50aee)) (q (w 0x1f4c27083b30762 0x15cc56887e0959f 0x10ec1d98acd154e 0x14142398acb0fbe) (w 0x1f542708acf09ae 0x284c3e444e18d6a 0x2b3635a87d509c2 0xb2c087810d0419))))) (q (q (q (q (w 0xe9c25785330cbe 0x227c496888b0da6 0x291c387870503fe 0x15040d583530bde) (w 0x40a086c7df0fb6 0x3a60ae815f01d2 0xe8a086c4c50219 0x28cc1bd465f937e)) (q (w 0x17fc3e689d7137f 0x2adc3e987450fba 0x2b2c25b84d709d2 0x13843e483b10856) (w 0x1d12519c6b50faa 0x6fc0e18763021a 0x1fc3558432821b 0x1f6c1e1810d0f02))) (q (q (w 0x16943f185630bae 0x10ec51987df159a 0x13843e484730e4a 0x275a086c6b50faa) (w 0x70c4df8745098a 0x2682355c7c90762 0x1e0454883a70bb6 0x17fc3e6887d0d56)) (q (w 0x11cc392810d0fba 0x1f243f1842b0a0a 0x67435a87d509c2 0x43651987df159a) (w 0x138408685d90fa5 0x17b44e7858e821b 0x1a2434588a512ce 0x21f42258353074e)))) (q (q (q (w 0x1aae0ce81c50e4a 0xf0c530892d14ad 0x12dc35587810a82 0x1f8c5668a330fbe) (w 0x13a43a284d70fa6 0x1f5427087c9021a 0x175c3ed410d8d6a 0x652086c4e1021a)) (q (w 0x1dfc55d44e1952a 0x171c1be84070776 0x1f642bb89c10c16 0x6c4522826e8d57) (w 0x182c2b88411051a 0x155447746b58aee 0x10ec22387df0eff 0x1b8e371854c8f93))) (q (q (w 0x27023e6c5810c09 0x1f7c1dd89a1893e 0x1f263ec84470f92 0x25344dfca6f0fa5) (w 0x1f6c35586850ba6 0x2f24ebc10d0ba2 0x66c1d2807b02e6 0x4143b1872510fa)) (q (w 0x12c428081bb0382 0x249c363874509c2 0x2414260889f0c66 0x29c450d86ad0d4e) (w 0x101c3e489d70fbe 0x4342e887db0786 0x1a9c49384e082e7 0xf0c0b9842f033a)))))) (q (q (q (q (q (w 0x101c3e485d30fa6 0x1f7408685d10fb6 0x1f543f087810bf6 0x138608984b082e7) (w 0x134e26e84d30775 0x137627684e50775 0x10d425c80850791 0x110c1e184e1158a)) (q (w 0x15e42cd43c9887a 0x139635a86aa89c3 0x1ae448383c9085d 0xe4430543c98786) (w 0xe3430445798afe 0x174408646ab8b92 0x13941e4868c8d6b 0x4343ce87cf0fae))) (q (q (w 0x1a9c49384b08793 0x1f2c08d8a7109cb 0x26ac1e487df0baa 0x1f4c35a87db0786) (w 0x174c08687d50fba 0x5cc3f085fb021a 0xf2608784b082e7 0x25543538745124e)) (q (w 0x1f6c3e589bf0786 0x10ac3e985d10baa 0x5cc08685050876 0x1c9603f895e8d6b) (w 0x1ad608685d30d69 0x1ad427384071549 0x1f8408687d902e6 0x1ad61cb860a82e7)))) (q (q (q (w 0x282c47747458afe 0x138650584e08ec7 0x18223c0c9030a05 0x4240c5479d8536) (w 0x1f5e2c186068f93 0x43608685cf02e5 0x65a0b9c6910c29 0xeea3ecc0a1037a)) (q (w 0xc741cc47db880a 0x21f62608a9c8fbf 0xeea4aacab10775 0x58c53c49bf9566) (w 0x1b242c749d7831a 0x43420587d09467 0x291e3f08aa5148b 0x12b42558025078d))) (q (q (w 0xeec2be8aa6878f 0x2adc25184ee94af 0x14643064a618aee 0x1c1e38384fe94f3) (w 0x2a4616382cb0c39 0x8142984a95874e 0x46c0c745478a8e 0x2ac621d88ee954b)) (q (w 0x268a565c4210b35 0x128c1dd49a388b6 0x13ba566c577156e 0xdea567c3b1076e) (w 0x100c1dd4ad185fe 0x2b6634d86fe95a7 0x162c56dc6c90a05 0x2b7e25f850295bb))))) (q (q (q (q (w 0x2b861db8581154d 0x2562571c3b70b0d 0x16dc206827106f6 0xa6c08687d10fba) (w 0x291c52286050c12 0x1642086ca470b62 0x1f762298a190d92 0x18224acc1350329)) (q (w 0x19fc1984a458b72 0x2b960798490948f 0x160430285f70b35 0x114c5198a188bef) (w 0x2b9e09581989467 0x1242574c1ff0a5d 0x2bae1dd810109be 0x77a211c42300ed))) (q (q (w 0x7fa576c03501e2 0xdda2d3c5a70aca 0xd4c3fd4aef84ce 0x2bce134837a95e3) (w 0x2bd6342894d0865 0xdea57bc1ad0ec9 0xd4c3724af984da 0x199c15346e58996)) (q (w 0xaf415f861495f7 0xaf415f81ea95fb 0x2c0618b837a95ff 0x3449a4b0386ee) (w 0x1c9a582c7f1001e 0x245824b078892 0x2c2635881ce960b 0xada585c3930c15)))) (q (q (q (w 0x9a41bb4b0d8136 0x2c46091819a961f 0x2c4e4ea82270571 0x24aa58ac3170c11) (w 0x6fc0cb492b8216 0x2c660588438962f 0x2c6e0cb809f0e4d 0x10c258eca1309e5)) (q (w 0xecc27a4b1f929e 0x2b6418744f189e2 0x13d61c98716861f 0x142238bc7f11609) (w 0xe4c0bf4ad988ce 0x17442ee893e960b 0x13044e187fa9643 0x28c15b4b238996))) (q (q (w 0xb0c2a08a88964b 0x17bc45e85329513 0x182a593c541117b 0x89a594c293052e) (w 0x85c1584b2b8486 0x23f404f8b06965b 0xa6403b48fd8f96 0x173214cc17d02fe)) (q (w 0x2cbe2d88b07893e 0x2cc618586ff0b7d 0x1b6c483843f085d 0x2cd618d83029667) (w 0x2cde077802f03c5 0x2ce60f982d112c5 0x11ea337c66f0551 0x24741d34b3b883e))))))) (q (q (q (q (q (q (w 0x2cf607781e2923b 0x25fa59fc1370329 0x99c4b44b4184f6 0x7840ef82b89687) (w 0x2d1e0ad81d4968b 0xe9248ec3471239 0x1d0a5a4c383035a 0x280a5a5c74f026e)) (q (w 0x280e152833304a6 0xcb25a6c6610c29 0xb0c53b4b4f85de 0x199e33382a494ef) (w 0x2d4634289170659 0x264a5a9c53f0b19 0xdf44c94b558586 0x2d6621d858e96af))) (q (q (w 0x2d6e002800b027d 0x277a5aec2091095 0x80415249df879e 0x2d8603d819a96bf) (w 0x19e033806b12fd 0x15c2035c5550b35 0x112c5324b638842 0x235e16188d694cb)) (q (w 0x2d96040808f0e41 0x2d943c4807d0e59 0x2d9e1e1843296cb 0x2b725b4c44b0b21) (w 0x2d743f64add888e 0x2c7e58f850296bb 0xf0c4954b6b888e 0x2dbe08d84ac96db)))) (q (q (q (w 0x257a5b8ca770e9d 0x15ec2b84b738212 0x2dd608d8a2a8af7 0x10d25bbc4470861) (w 0x20c44348b798786 0x3400486ca96f7 0x243d34b7d90c2 0x6625bfc807001a)) (q (w 0xac25c0c1290156 0x3400481e103be 0x2dfe0078b7e9707 0x1a7a5c1c00f1705) (w 0x3c3c88009001a 0x2ac0f04b858f22 0xb4415882b704be 0x1c1e38385ec84bf))) (q (q (w 0x2e1e122823f0561 0xdda5c4c1c10dc1 0x1e743024b8b8722 0xae413089968f3b) (w 0x2ce62c18b38971b 0x9845c7c57f0ae1 0x9744e9837684c3 0x112422988309723)) (q (w 0x2e560e181989727 0x22c25cbca0b0b41 0x10c25ccc1b508a6 0x15dc2ce4b9b929a) (w 0x27c0528010973b 0xb3c3914b9f8156 0x66a5d0c8590e6e 0x2e9609d8ba38156))))) (q (q (q (q (w 0x99c5d2848d03c1 0x2ea62248502974f 0x66a5d5c30306e9 0xc545d54bad816a) (w 0x65c0308376975f 0x2ece181837a9763 0x2cde0cb8b3706e9 0x2cda5dac3c30fd1)) (q (w 0x12940aa4b379762 0x4a402284a582ba 0x2ee61c68372976f 0x2c325ddc23f056d) (w 0x26c1574bbd842a 0x2f061698bbf842a 0xeea5e1cb510741 0xada236c46d08e6))) (q (q (w 0x2e125e2c02f006a 0xfa5e3c2d505a2 0x120200cc3e90032 0x11ea23fc47f0762) (w 0x27434f4481876e 0x111c2804bc9812e 0xadc03082729797 0x91411f81f3170e)) (q (w 0x2f3e2a0858c979b 0xb6c5c24bd18586 0x12c0ab4bd385b2 0x12ac49b842e97ab) (w 0x2f5e1c98376926f 0xe945ecc9e90b1d 0xfa400d803e97b7 0x112405f85030866)))) (q (q (q (w 0x15dc53989c08037 0x2f762fe879894e7 0x2f7e2e4838d0c0d 0x1e542e785fb0f31) (w 0x2f8e5ef857717c3 0x23bc5f2c5fb0f29 0x155c5ce8be097cf 0x2fa6505850497c3)) (q (w 0x1d025f3cbe70f31 0x74c07483c31446 0x165c4d18b0b0f12 0x2fa43c68be70876) (w 0x91412385f90b8e 0x155c3c88be117a6 0x1e2c2ea87830b9e 0x2f862e887930ba6))) (q (q (w 0x2f842f989c117c9 0x1e625f0c5cf0f32 0x2f845c24be597ca 0x173c5ee4be197c6) (w 0x181a5f0cbe10f0a 0x164c3024be38aee 0x2fae23a83ba97cf 0xaa25f6c3950c11)) (q (w 0x13144614bef9212 0x204426287489187 0x1d1c2f0874e97e3 0x1fec262874697e7) (w 0x1d0c26286f297eb 0x12fc262875097ef 0x1d74260885297f3 0x132c3a74bf997f2)))))) (q (q (q (q (q (w 0xedc23e4bfb906e 0x107c56a4bfd8766 0x2fe45fd884497ff 0x1d34260882497f7) (w 0x300e2f088fa9803 0x301642684c10ead 0x301e3ad84c110a1 0x1412604c0610561)) (q (w 0x302415b4c0b8876 0x119423b8b649813 0x303e2eb8798981b 0x30461248243056d) (w 0x24e20cfc19f0f91 0x99c59e47c9814a 0x1b8a49cc37506ee 0x1b8e28e83ab077e))) (q (q (w 0x237c39081b90f19 0x304e4f3858e91bf 0x30563fb84470fd1 0x1fa260bc9fb0a15) (w 0x111c2814c19811e 0x172e2e583ba9837 0x307609181291269 0x27123d6c5230f59)) (q (w 0x148c28b49c58a46 0x146e14b851a8a2f 0x2c82211c05f0845 0x8bc00c4b218bbe) (w 0x8be0508bc88033 0x1c8a5e4c12b1839 0x16a45984723801e 0x3076230806a9663)))) (q (q (q (w 0x2ce25c4c1291711 0x13045334b3983f6 0x2ede0fa8bb694cf 0x1512371c3c30dc5) (w 0x2c5a145458a3a 0x2ede0038bb69687 0x161a372c1b70dc9 0x201c5bf4c1f8522)) (q (w 0x308603d89a696ff 0x194611c29104e5 0x222c2994c258ada 0xac46048c22984f) (w 0x30a61e185329847 0x309a615c6d303fd 0x149c2ce4c278a7e 0x177c1124c2d8a4a))) (q (q (w 0x11f42824c2f83ea 0x652618c3b3076e 0x1941374c338256 0x1afc2a6426f8ae2) (w 0x1afe05689de8a9b 0x30d609a81391689 0x30de398844b104d 0x189a472c09f11c9)) (q (w 0x150443c4627815e 0x15044394c3990d6 0x3c5a24c3b90ce 0x3400786f2987b) (w 0x2b2a61fc8650012 0x10a403c4acb883e 0x28e05180d49883 0xfc615b83f10871))))) (q (q (q (q (w 0x17aa621c5830c15 0x1d414f4a4b9496 0xa7e46780be80eb 0x24006800f03c9) (w 0xbd439141e58a46 0x1cec22588328a47 0x1a063288680919f 0x17e428283f70abd)) (q (w 0x311e5fa87ea988b 0x186a624c5410bd5 0xad2625c16302c2 0x26c15c4c4d85ae) (w 0x314617e8372989f 0x1732629ca910d39 0x2b8e304860b15c6 0x234a62ac3c30961))) (q (q (w 0xf0c3c44c5780c6 0x131408788ba98b3 0xe341ba4c5b869a 0x129c09d8b4a98bb) (w 0x317e48983a09697 0x1d4c006800f0e85 0x1bea3a9c7530012 0x2164007800d0012)) (q (w 0x318e12e837698c3 0x3196007800903c1 0x3c00680090f3d 0x8541584c679056) (w 0x20b410487e898d3 0x224e44982a898d7 0x20ca03ac27500e9 0x17ec40542758102)))) (q (q (q (w 0x4243a7480b8bfa 0x82436c4c6d8236 0x3c00487b48db3 0x9cc15a4c6f801a) (w 0x2002638c0050062 0x31ce3a487850216 0x31b43a3810b0fd5 0x31de006801098eb)) (q (w 0x2df2424c84918dd 0x8244b04b7d801e 0xa9c484843098df 0x1fec104886c98f3) (w 0x31f623485a098f7 0xf0c63fc08f0869 0x320e08d83309903 0xaa415280591681))) (q (q (w 0x321e33383a0990b 0x2e3a378c6f116d1 0xbc0ca4b8f84ca 0x322e16183a49913) (w 0x32361a381a30745 0x2582647c08f104d 0x17f44284c91811e 0xb0403e895e9927)) (q (w 0x19d633a8700992b 0x29da380c24505bd 0x313264bc3471396 0x85415b4c4d813e) (w 0x326e03e878a9933 0x2ae264ec40b1049 0x229c1d04ab986a6 0x9a45eb4c9f8bde))))))))) (q (q (q (q (q (q (q (q (w 0x2cde59b81949943 0x2902651c6970a01 0x24f41d14a418992 0x329e2fd8842994b) (w 0xd0e1a583430c39 0xf521a5c4471939 0x27c0cb43d5813a 0x15d620d85749953)) (q (w 0x210a655c26b0569 0x2a415a4cad8bfa 0x32c605588fa995f 0x32ce16a82d10ce1) (w 0x2a0c65ac6b10a0d 0x20dc397876d196f 0x6740d481a70342 0x32e60d1874f1076))) (q (q (w 0x2da265dc50f135d 0x195c3a74cbd859a 0x29439788fb0366 0x32fe0ce809f0156) (w 0x65a660c2010665 0x24f265fccbf033a 0x272c6464cc38b9e 0x1fac3a78c75068e)) (q (w 0x331608b860e9397 0x331e1ca83970ce1 0x2e72664ccc30745 0x106c27d4ccb8aa2) (w 0x28642c784950992 0x240422988450a02 0x1a3442085cf12ce 0x331c1d282d50d16)))) (q (q (q (w 0x5a441c881506fa 0x17143044ccd8576 0x333e16882d50ce2 0x334634589671825) (w 0x114c6688cc3074d 0x3334667884119a7 0x16e44c04cd58576 0x18142ce8845127a)) (q (w 0x17fc41f4cd794be 0x335c66dc57719b3 0x125427d4cdd9002 0x1644280841b07ce) (w 0xb342298a190b1e 0x259c4808cdd1082 0x1a24345868d114a 0x20e440a837d1992))) (q (q (w 0x336c3054cdd82d2 0x335466e880119bf 0x72441b81c70e5e 0x21041668cd299c3) (w 0x1cbc66a8cdd19c2 0x334e0e481c7106e 0x17ac66ac54112f1 0x112c488883699bb)) (q (w 0x163a488c83b08a6 0x33742dc8911135a 0x1a2434588a512ce 0x1cbc422893d1992) (w 0xb5416988410b9e 0xaec2d2837d198e 0x259c488858e99c3 0xe9c169868b0e5e))))) (q (q (q (q (w 0x15cc14b893d0ce2 0x182430585c10b8a 0x333c488c8410576 0x2ca670cce119c7) (w 0x13bc237815d178a 0x30244d18a0b0776 0x90c608824f0b86 0x2aec3028a5f049a)) (q (w 0x336c41d859f0b3a 0x3372672ccc71002 0x24f41d18689114a 0x181452f85b9108a) (w 0x33542c54cdd8b4a 0x17fc4b3883f0696 0x211449e83a30d16 0x15f465a4cd58b4a))) (q (q (w 0x20dc65ac5ff107e 0x33742b985cf19aa 0x21041be88011076 0x33766698ce119ca) (w 0x5740af80fb0281 0x2f344b2804f18e2 0x15dc1dd86711846 0x182c2e185c50b02)) (q (w 0x2f3641d8c430c12 0x25e2672c57f19b1 0xd2c2c54ce78b4a 0x15042f5870b12ce) (w 0x33a641b857319ce 0x33a42c384290301 0x16e42e0884519ca 0x182440088410c16)))) (q (q (q (w 0x150421d8a4a8853 0x15f43588ce70a1a 0x10a466c85731076 0x182c2dc85c1108a) (w 0x24f430488011082 0x314a214c6090b82 0x2f34214450d889a 0x10a66698ce119ba)) (q (w 0x3362525ca7319b1 0x2f3625b88b50696 0x240451b810502b6 0x20dc342868d0c86) (w 0xb940e680cd074a 0xc741908a4b1082 0xe0c149839903ea 0xaec400878b0eda))) (q (q (w 0x314e2eb883c819b 0x15cc422858d0a82 0xaec304860b0b82 0x21041d2868b12ce) (w 0x1db41c180cd199e 0x33615d88010852 0x5640aa802d130d 0x26524c3c31d0642)) (q (w 0x14415c8a73000a 0x5640aa898707fa 0x28dc0c6810500f6 0xe0c1d286850c86) (w 0xc7415d880102ca 0x1e2c16b81f50642 0x4145e6815880a3 0x1a143218837146e)))))) (q (q (q (q (q (w 0xe0c1d2868d1202 0x18142be883e87fb 0x4140ac86b10bfe 0x1a1432183fd146e) (w 0x17140288841074a 0xa4c1cc831d0642 0x33415d83831076 0x20043c584290eda)) (q (w 0x171466d860680a3 0x244416882d50ce2 0x14640080cd00a2 0x2004066c9c119b1) (w 0x167c06489d282b3 0x5642e286030732 0x282c2cf43fd83a6 0x20ec0ac85c30c06))) (q (q (w 0x173c66a415987fa 0x1db41c186050ae6 0x20f21fec8411002 0x240428a834b1946) (w 0x1a2c346883f12ce 0xa342ff84c9098e 0x24f41cc89190746 0x17042e28603108a)) (q (w 0xe0c41c88150b72 0xff441b88010eda 0x564420883707fb 0x133228ac42900a2) (w 0x164424b841907c2 0x24f42f58c9f0b1a 0x20f42e7898f0a82 0x1a2c45289670bae)))) (q (q (q (w 0x1cbc16683a50d12 0x210428a84fd039a 0x169441c881502b2 0x1db41c180510286) (w 0x20fa0acc8010852 0x211449e85ff19d2 0x182430585b90b82 0x2caa1f0ccdf1082)) (q (w 0x15dc61184cd8062 0x173c2d0859f07e2 0x33221f8c5d708ca 0x209453a86430d0a) (w 0xfc60e6872f07e2 0x24f42f589d90b19 0x20f42e7898f0a82 0x1a2c45289670bae))) (q (q (w 0x21041668cc90d12 0xf840e6872f07e2 0x5941c185a502b2 0x20043c584290eda) (w 0x29cc1cc405180a2 0x17fc4e9883f02b3 0x1a14321818d00f6 0x5941c18cc30746)) (q (w 0x21021f8c8010eda 0xfc641b83f107fa 0x18141fec83b1969 0x2a3c34245159002) (w 0x24f41cc83a313a6 0x5941c185c10b8a 0xfc428a88010eda 0xfc6028878b0852))))) (q (q (q (q (w 0xfc41f083fd0c15 0x1cba028c80100a2 0x20dc66382d3199a 0x17044c2884487c3) (w 0xf861f086090b72 0x15042f589cf0b19 0x190c1b6818a87e3 0x31d41d186851396)) (q (w 0x1fac3a783470f16 0x19141b2893287fb 0xff41b484298316 0x1e2c63a87eb068e) (w 0x14640080510e9e 0xff632186851919 0x1ac20cfc165033e 0x337c4204515884a))) (q (q (w 0x24ce48a85049223 0x261e1ad85570bf1 0x32b24caccad1001 0x32b2028c80100a2) (w 0x32e402849cb8b9e 0x18c47d40518f16 0x195c0cb8b8113b3 0x20da547c0510376)) (q (w 0x165c42043e187c2 0x13cc64f8a6d0a82 0x12dc41e85cf108a 0x141c50985090bae) (w 0x229415d83e1037e 0x1d3c1a383a30d12 0x27042a0884087c3 0x263c5fd85b10bde)))) (q (q (q (w 0x17fc41f85cf12f2 0x12742794b2b9086 0x6fc2838a130b9e 0xe8c34488a51656) (w 0x210c547874f068e 0x1443f5880105de 0x2a3c1f0805085df 0xf864008cad0fd6)) (q (w 0x28242478cb1056d 0xcb410085ff107e 0xf8465687eb1002 0xd1c1d18685122e) (w 0x20041778a8f0e9e 0x14465f80510fd6 0x6fc58e850685df 0x15dc1a5884087c3))) (q (q (w 0x2fec45985ff107e 0x170c42283e1106e 0x182430585b90b82 0x16e44e043e19002) (w 0xd1c1f08cac963b 0x1443f58a8f0e9e 0x32fc40082ef06fa 0x33417242ef80a2)) (q (w 0xa4c1cc81f50646 0x163a066c80105de 0x21042b983e188a6 0x33441b8cdf0c16) (w 0x1cbc5a4868b12ce 0x1440e182bb0382 0x2a3e177876d1002 0x2f3c42082d70199))))))) (q (q (q (q (q (q (w 0x173c41e8573108a 0x1a2c4b385d70c0a 0x1db41c183a5019b 0xe6419182bb1002) (w 0x17f4421829305de 0xb544204b2b9002 0x210c5958ce2979b 0x2a3e4008a8f0bfa)) (q (w 0x141c28484e308d9 0x14465f8a8e9657 0xd1c066839e951f 0x2a3c3a781ab0fd6) (w 0xaec400876d0706 0xa4c17783990646 0x2f32066c801195a 0xa5c4228671179e))) (q (q (w 0x20f42e085c50ae6 0xaec2eb86090c16 0x1a2c4b380cd195a 0x6ac3f58347073e) (w 0x1db41c18a8f0e9e 0x33615d880105de 0x259c2c88541131d 0x114c16683a50d16)) (q (w 0x292c1cc439f8706 0xe7c42085cf1672 0x1db42d285d7107a 0x70c41b880105de) (w 0x32b402881c10e5e 0x7d4113439f9002 0xa6c6118c710732 0x3341778cd70aee)))) (q (q (q (w 0xd2c458898e819b 0x169441b85ff107e 0xfc42e788449497 0x292c0e2872f059a) (w 0x175c41e80cd1082 0x259c34488a500a2 0x1d3c1a383a30d16 0x1db41c187eb073e)) (q (w 0x2004656880105de 0x173c44f8ca4873f 0x1db41c180cd0e1e 0x3362eb880105de) (w 0x263c39782cd07e1 0x20f42d28197013e 0x1a2c45289670bae 0x173c49e83a30d12))) (q (q (w 0xe0c02880cd1082 0xe7c40082ef0eda 0x2442066c801195a 0x1a2445285eb0a82) (w 0x1704422893d0746 0x175c304883d0b72 0x2004177876d0706 0x3364008cad019a)) (q (w 0x332177c5c10c11 0x22c2028c051197e 0x9640ff40cd888e 0x7401282ab0a6a) (w 0x2bf434886370242 0xcc45a782e905da 0x2602090c209065a 0x8d42984259914a))))) (q (q (q (q (w 0x183c369861503fe 0xaac04180890c36 0x33121cfc209054a 0x30ac2a343f18222) (w 0x151e176897d0c36 0xdac1cf82bd0549 0x222c47482e905da 0x17f434288ad122e)) (q (w 0x8240d483a30bfe 0x210458e8984873f 0x229415282c30242 0x1a2445689171116) (w 0x17fc41f82090d0a 0x1ebc41b8815073e 0x101c52c41219072 0xb0c42085771576))) (q (q (w 0xe7e41d83a10576 0x48448b836b11d1 0x20fc421839f0d0a 0x211449e85ff0bfa) (w 0x2102090c7eb0412 0x173c421439f973a 0x1f4c4e581208c6f 0x25e2090c80100a2)) (q (w 0x48609088010bfa 0x23a2348c5c71345 0x24461048bd1140a 0x25e2448c89111d1) (w 0x15cc2bb88411222 0x17f41b2883f0c16 0x1f4c3f588450bfe 0x2004090837d00a2)))) (q (q (q (w 0x18242e088429223 0x4841be89110bfa 0x15041cf41219002 0xaa429982bb0a7e) (w 0x16fa00ec01d004a 0x170c30440258dfa 0x1bf62bb859e873f 0xb04420872f08ee)) (q (w 0xcc2488c2bb0586 0x245c4458547003a 0x1a1412b8255115a 0x20fc48883a1190e) (w 0x8243d78839102a 0x95623b8508803b 0x31d43c54257838a 0x25f61f886148a8f))) (q (q (w 0x142428385150d25 0x260623285a08a2b 0x17f4421801d18a5 0x824629401d8bfe) (w 0x210c02887d30fd6 0x2f0a4e5c8010bfa 0x17fc41f8911003a 0xd941b38890803b)) (q (w 0x211449e89cb003a 0x17fc41f89110fd6 0x1443e981211002 0x7640085fd1316) (w 0x133a028c8db054d 0x2faa090c6530d7a 0xb6433844cf88de 0x17f44c846bd85b6)))))) (q (q (q (q (q (w 0x7419388011123 0x272e20389be9223 0x23ea502ccd91001 0x2042184a4b824a) (w 0x153e23a854e951f 0x17ac2f784970b7d 0x2bf623a85a0892f 0xeea5a7c46f137d)) (q (w 0x1c645e74bc38ab2 0x139c28347198a82 0x2cae0e68b2a979b 0x2fae1608081054d) (w 0x1d92611c3490745 0x19cc1794c2b8692 0xe2c1c787168ce7 0x26de16089b698a7))) (q (q (w 0xcba498c9311905 0x18fc0b34aaf955e 0x18fe07381678006 0x236e0c788db0555) (w 0xfa638c43b01a9 0x2ee05d80bd07ca 0x12c21f2c88d0319 0x9a40864c878756)) (q (w 0x328e15b810c993f 0x19ce0ed80e70ce5 0xe9a652c89f12d5 0x294a658c3450592) (w 0x18fa51dc11b1476 0x1a041c4463f80ae 0x2a605489d48713 0x26a2340c07d11e9)))) (q (q (q (w 0x22c0b34cb58786 0x9a46274cbf810a 0x12f42218a30998b 0x2bc15c4cc7877e) (w 0x1a0616086809993 0xdec15882e71981 0x333605789d49983 0x1ce2667c4bf09fd)) (q (w 0x2e4e5c9872d088e 0x334e1a3810f1399 0xad266ac2db0b41 0xeea66bc25d059e) (w 0x30643c14cd980e6 0x267c57887469833 0x31d4087874095e3 0x9942bd4cdb894e))) (q (q (w 0x3376047818e8af7 0x84c15b4cdf8216 0x346324ce185a6 0x338e1ad815a98cb) (w 0x17ec4194ce58092 0x17ec43a4ce7905e 0x2df2675c86f19d3 0x33b62fd8b7d90c2)) (q (w 0x2044c94cef98c2 0xd243934cf18582 0x29fc3234cf38e7a 0x33d62fd87f894ff) (w 0x19455ec56d1579 0x33e61618a5099ef 0x213267dc5fb10dd 0x17ec37d4cfd8bf6))))) (q (q (q (q (w 0xb6c6654cff8d96 0x21662fd88589a03 0x340e43585fb10cd 0x240c46c4d058786) (w 0x9ec11683889a0f 0x13dc34e4d09861a 0xe141d14d0b89f2 0x343e2fd883e9a1b)) (q (w 0x2d9a449c8930a65 0x17a25f7c20917de 0x18522f4c5210a3a 0x320a688c60f046e) (w 0x1cc0694d139236 0xe9a22ec4dd08ba 0x60268ac1a91a26 0x148c62e4d1780e2))) (q (q (w 0x16c0b34d19801a 0x240078c769a37 0x347667a87f498ef 0x345a68fc5fd1065) (w 0xe540bf4d21872e 0x25ec1994d2381fa 0x349603780d292f7 0x349e0d881b90e3d)) (q (w 0x2b12694c1250d3d 0x8246144d2b925a 0xd2425f85ee9853 0x34be1e185349a5b) (w 0x1dea698c38b0ce1 0xd2441a4c2b9856 0x3fc0af4d338fd2 0xe5c1ca8b7e9a6b)))) (q (q (q (w 0x2400786ce9a6f 0x6c43b54d39801a 0xdcc17383329a77 0x34fe1458c649a7b) (w 0x35065bf85ff18c1 0x202c40785ff10e1 0x343e687884290e3 0x350e3ff85ff105d)) (q (w 0x20244068c491021 0x20442ff88729a8b 0x1e542ff87849a8f 0x1f942ff87f49a93) (w 0x1ffc04787849a97 0x353e20881ec9a9b 0x1d026a8c1b70eb1 0x34e26a9c1a9036e))) (q (q (w 0xf0c4344d3990ba 0x1d3426588349aab 0x356626588109aaf 0x1d2263bc73318ed) (w 0x111c44e4d599ab2 0x13f427f85011aae 0x35762ff880c9ab7 0x15dc1374d5f90de)) (q (w 0x2db60478b6c9ac3 0x358e40485ff10cd 0x2b961ba8a9b15c9 0x1cea6b2c55704a1) (w 0x2daa6b3c8330892 0xdf40bf4d69811e 0x1b0c2248b9a9ad7 0x35be2a0882c9adb)))))))) (q (q (q (q (q (q (q (w 0xa9a3eec2c50fb9 0x12840ad48eb91d6 0x10ec21c8b929ae3 0x3016602883e9ae7) (w 0x1cea6bac1390dc1 0xa74620427584ea 0x2d2e0968b4a9883 0x34da66dc32719b5)) (q (w 0x6f45074d378726 0x13861dc84e09aef 0x258a077c0ef06e9 0x14742a64963985a) (w 0x30b624e8c308a9b 0x32da2bac51f0ae9 0x69c3404c31838e 0x32560d38c948d03))) (q (q (w 0xc3a572c39315c9 0x170c524430f8bd2 0x35e62248430996f 0x782240c3b30901) (w 0x104a6bdc139026a 0xdea6bec491076e 0xa446324d7f83c6 0x182457085ca9b03)) (q (w 0xa2c13845cb83fa 0x316662c87929b07 0x18223ebc5b90fad 0x17f43944d85960e) (w 0x1d226c4c73b1b0f 0x36363ad8d8b8bfa 0x363e3ab85ff0e91 0xdca6c8cd770f69)))) (q (q (q (w 0x2fc44004d93866a 0xc5c617833c9b2b 0x141c2718ac2985f 0x366664388149b2f) (w 0x366e41f84c50ead 0x1bbe5e786ef116d 0x200a6cec2fb03c5 0x1d52400c801097e)) (q (w 0x29926cfc83d098a 0x347c3ff4a6582ca 0x2f765ee87849a3f 0x36865bf85fd16f9) (w 0x21ac6d1c5fd1011 0x324e64988029b4b 0x21d46d3c5fd1019 0x210425f884e9b53))) (q (q (w 0x17f44084dab90ee 0x20026d7c8791b5b 0x324c6d784bf195a 0xf0c2238a30995b) (w 0x36ce40187ff1b63 0x17fc4178db11099 0x20044084db19b66 0x351c2ff8d9a9003)) (q (w 0x17fc4264db39b2a 0x31926dbc8031b6b 0x84c6044db984ba 0x32ae04a8caa9b77) (w 0x2a226dec44716cd 0x1b3c3a18dbf86a6 0x9041124dc18d82 0x3640bc80d4844b))))) (q (q (q (q (w 0x90616182a482f3 0x2e7a683cd070a05 0x6740cb8dc38372 0x6746a989591aa6) (w 0x371e0db87489b8b 0x6626e4c1bd12b1 0x372e0ce812b1b86 0x1e5a6e6c1c10cad)) (q (w 0x372a6e7c1a91866 0x28e26e5c19d0cae 0xe4468c4dd1813e 0x372c6e24dd386ee) (w 0x375e133837a9bab 0x34666e982631a31 0x2a243ee83530e39 0xd4c6834dd38a82))) (q (q (w 0x22fe6e98755117e 0x23c4708643031d 0x1d326e9c2c3088e 0xd4c3a08dd3081a) (w 0x20b26ecc1051512 0x37643c98dd3081a 0x17ec20887569bb3 0x376e54483530eb6)) (q (w 0x20b42fd840f10cd 0x21ac1a98d07088e 0x4342ed8ddb0eaa 0xd7c12580d8881f) (w 0x66c19e81d10e02 0x140c100843b01e2 0x1ec4568901054a 0xe944c986850d1a)))) (q (q (q (w 0x94c1be8393117e 0xdec62e837504ca 0x103c6e082fb0f72 0xd7e08682c309fa) (w 0x1d046e9840d1aad 0x1c061e58ad2881f 0xd7c25f84cb17e5 0xe4c59b435f864e)) (q (w 0x6dc6a9873f117f 0xd7e1af819d0362 0xdd4569c25316ad 0xf0c50d4bf386f6) (w 0x339c6e9c4471a0f 0x1784208840d1a1e 0x10444334ddb8bb6 0x176c6ed886b0bf6))) (q (q (w 0xdd417d81e09bb7 0x273c5e84ddd86ee 0x102c4164ddf916e 0x1b0422387bd1bc3) (w 0x259c4808ddf0a06 0x1a24345868d114a 0x376c6ee837d074a 0x21826edc10d0586)) (q (w 0x1044687485990b2 0x376c25f85db0bc2 0x292e0998a4a9bbf 0x1a1419e88ad16bd) (w 0x94c63283a506ae 0x317441d837d0722 0xbec2f08ddd06f6 0xb0c6ef8a4b1806)))))) (q (q (q (q (q (w 0x376c25f835f021a 0x9b417e8be49497 0xe4c1bb83751bba 0x6741af8c330ebe) (w 0xd7e52581a90362 0x33ea525c12b1a51 0xd7c2ed88750822 0x300e2b6860496bf)) (q (w 0x34a61a989190b72 0x373403d89f51295 0x199c1d24ddb8336 0xf0c6388a1a8ccf) (w 0x27d42058831016e 0x376c20380790cce 0xcf41008a43044a 0x34a43ac8357024a))) (q (q (w 0xe4c1c8825318ca 0x31744208dab06fa 0x17846ee87b906f6 0x13f45af86cf05f6) (w 0xd7c434885d021a 0x6746e78d50816f 0x363a05bc35f016e 0x89654483530822)) (q (w 0x2fec11284111ac5 0x2dc08684fd027a 0x414265840e827b 0x414086813d1bb2) (w 0x12fc27e8db0827b 0x2444208840d1ac6 0x2dc082813d0266 0x4f6031819a8267)))) (q (q (q (w 0x20ba112cadb0b21 0x10343ff85ff0822 0xb0c112835f888e 0x1784488440f8a82) (w 0x103c521c4bf10bb 0x35a4416440f821a 0x103c3c98a43081a 0x2dc0868133027a)) (q (w 0x30cc507871c8267 0x103c2088d48881f 0x6740dc81a9036e 0x3682099c0b70266) (w 0x7b40f781f10bb6 0x2b6e2058870881f 0x176c4194b5f8bb6 0x111c5af87ff0bfa))) (q (q (w 0x4342a082c3044a 0x123c4354b5f9486 0x2d7c40486c10bfa 0x6525afc133016e) (w 0x292e3a1869f1496 0x31c64ac848f17b9 0x6740d481b71496 0x4ce05b813316be)) (q (w 0x20342fe85db10e9 0x2de05b813316bf 0x2e41698ced1741 0xcdc0ea8c57055e) (w 0xdec1c9838d0722 0x2c13385db1272 0x10346d88d628267 0x2fec09989110822))))) (q (q (q (q (w 0x239c0cb81050256 0x2dc27e80a50336 0x2f2c5488d0a8267 0x84c2938d189273) (w 0x2e861338c570ae2 0x84c62bc0630571 0x26ac5d088591a32 0x33b6133837b05fa)) (q (w 0x13f4208840d1b61 0x35462ed8bdc9a53 0xb1c29885a7179d 0x185432d86d3041a) (w 0x184c30d8351069e 0x17a445b85ef0c1e 0x259c45288811106 0x1b0c36386c51116))) (q (q (w 0xd7c281420d8a82 0x464089820c86bf 0x21741af80531a52 0x21aa106c2a1064e) (w 0x20242fe835f8bb6 0x290c6a8820d0b4f 0x4ce05b813319da 0xdea106c5db10e1)) (q (w 0xdea369c26905f6 0x103c42ec1e303c2 0x1d5c2fd875a881f 0xcf419f8a6a9103) (w 0x84c25f82fb01e2 0x176c687885918ca 0xdec62e837d0722 0x220e17d86d31bba)))) (q (q (q (w 0x347a521c5fd0ffd 0x8342ed840b1ba6 0x15044418911097e 0x219c2fd835e841b) (w 0x178410685a70da6 0x4ce09980b7081e 0x8360d881a90ebd 0xe4c57781a91495)) (q (w 0x37146e58143041a 0x6a43c9435f833a 0x219e0db8a4a8b4f 0x1a7a525c3931bb9) (w 0x6a46a8469f8352 0x31c21afc00b06be 0xd7c2078a4b0352 0x4cc6ea820d033a))) (q (q (w 0x2e8467d4133816e 0xdec17e89ab10ea 0x33a217ecb5f04ce 0x1b4c1afc86f0bb6) (w 0x2dc17e8b5f0d9e 0x29447340b78266 0x17ec20888728267 0x20d217ec5db10f2)) (q (w 0x1a144a6840b14e2 0x1f8c13882c3074a 0x103e1bd884510da 0x21cc2fd85db10f1) (w 0xdec146840f0da6 0x1bcc6ee82fb06fa 0x103e05b887705fa 0x1bcc207848f1b5d))))))) (q (q (q (q (q (q (w 0xbf62f080b705fa 0x1e6c4ac8d770de5 0x6e40d4877b0e7a 0x2dc17e819d0362) (w 0xbf602480d4816f 0x35fa18ac315185d 0xcf2207c6d304d2 0x28b41dd4125824a)) (q (w 0x239e16a8dba8fc7 0x28b64dd828d1885 0x84c1584a4b9ac2 0xa346b04b5f85aa) (w 0x2bbc6ee4ba19376 0x3774032837695df 0x31c60f187b8985f 0xbf639d82fd0eb5))) (q (q (w 0xeec4d185590b41 0xc6e18d8b1499d3 0x2c564e08a73165d 0x124430784930f61) (w 0x56a676c00b00a6 0x1ee21f9c3ef07e6 0x17846874d299b3a 0x20742a24d51897e)) (q (w 0xbf42fd85330f76 0x10d415d82bd0546 0x231c1a78353074a 0x1adc551889f120a) (w 0x10ec224843d0d76 0xf0c2498a1b0956 0x339c2f08d0f0922 0xddc1be8d031aa2)))) (q (q (q (w 0x19402f840d1a32 0x43469487bd00c6 0xa8e05b8b151246 0x2dc1518a4b10e1) (w 0x239c68c42a39356 0x14fc16a85a085fb 0x220c244800f1346 0x2b8417e885d0826)) (q (w 0x21c442c8aef071a 0x2dc15185e11672 0x1002151c0b7162a 0xa8a17ec559009a) (w 0x6dc38e42a38bb6 0x4ac50784938372 0x25640ca8867033a 0x30ba2a2c19d030a))) (q (q (w 0x21762a2820d0726 0x151442e81a917b9 0x1412151c5db0546 0xc7419e454588be) (w 0xae41228db890bb 0xbec3dc4867856e 0x1494293859a9107 0xcee19d837a8a4b)) (q (w 0x149e46c82c31225 0x1f12489c2c30b19 0x100c4fd4d298ae6 0x35a61668a149aa3) (w 0x24522a3ccdb0a8d 0x1c7265bc459196e 0x4ec3704cdb835a 0x248c2458a568dc3))))) (q (q (q (q (w 0x2e9c1bd448b89a2 0x36c6262874c89a3 0x36e60d581b30e3d 0x1d6266dccdb0e7d) (w 0x66a6ddc7390366 0x227c3b04dc596b6 0x373e0d980109b97 0x1fa43938cbd0fed)) (q (w 0x376631083a09bab 0x25526edc42514bd 0x3b40804ddf88be 0x378e03181968203) (w 0x1d9a66dcdb919b5 0x1c7a6f2c7490356 0x1c926f3c1a70342 0x1ca41668109068e))) (q (q (w 0x6740e481cb0e92 0x37a60d4884c8e4b 0x37ae41381b90e59 0x223a6f6c1a30e7d) (w 0x14026f7cc8d0212 0x6cc3984d6d9ada 0x1ed2249c4930ea2 0x6846f64df1836e)) (q (w 0x37ce04080109bdb 0x37d623981cd0a15 0x37de3c481a70e59 0x8343b781a10f19) (w 0x37ee16b82b69bf3 0x1e5a6fec5771575 0xe826ffc789088e 0x2a5c51b4e018586)))) (q (q (q (w 0x2bc41d34a378706 0x1d0c50b871c952f 0x36e2701c1ab035a 0x380c39f86eb142e) (w 0x1d040d5875e9b73 0x66404c8cda9c07 0x336e59f8db90276 0x1a126dccded1c05)) (q (w 0x5b405e4b9b9736 0x1cd410487269bdb 0xbe412e87229c07 0x2c32702c37706ea) (w 0xb6c5bf4b0d8442 0x238c3dc4e0785b2 0x382e5788c5e9c13 0x3372706cd770e85))) (q (q (w 0x6fc59b4e0f8212 0x384e13381e09c23 0x38561d1837d06ed 0x385e43482090fed) (w 0x248466e4e198586 0x386e16686f09243 0x387603f82cd12bd 0x1c822b2c565179d)) (q (w 0x28e270fc75f035a 0x34ec4134a39825a 0x214c0d4879a9a77 0x1fb40d487829c43) (w 0x38962bb860a9c47 0x387a713c5570b35 0x8041594de79bce 0x63c19882bb00f6)))))) (q (q (q (q (q (w 0x227c325867f074e 0x78c01782b89c3f 0x139a714c2fb066e 0xad40864e2b8bee) (w 0x31d42a387829c5b 0x38be047892a8a8f 0x1002494c9290961 0x1fca718c0330052)) (q (w 0x38ce41e879316ea 0x89a523ca470d75 0x133415a4e358062 0x31bc41e44cd8562) (w 0x1cba637c78b0fd6 0x1fc0c74c9b9936 0x38e66e8810c9c6f 0x1fc71dc2cd11e9))) (q (q (w 0x5941f28b489c7b 0x140420d858e9c7f 0x390622686c30dda 0x2fa721c08f0865) (w 0x33441d34e4588a6 0x391e1a9895e99a3 0x3442028c051031d 0x38c02a8285002e)) (q (w 0x63c05e80bf031a 0x2d02142c30d00fa 0x38c02d8023045a 0x63c0c682a9054e) (w 0x2d06186864b0c4a 0x38c011805b0c35 0x33740c682a9054e 0x34460478643115a)))) (q (q (q (w 0x140c39d8ca50d99 0x39260de8194994b 0xe922a6c2390a99 0x2d0644f83a71682) (w 0x41c0a480df0315 0x41e0ce819481bf 0x1b2a725c1a90f32 0x21c2726c0990126)) (q (w 0x35dc3654e4f8822 0x1cec72581230252 0x6e43cc875b0ef2 0x392e0d481b70362) (w 0x65409481230d95 0x25e04b8d249ca3 0x1cc0be815101b5 0x21444308b2a82a3))) (q (q (w 0x109c55a4d259c96 0x6b43bc81a70f32 0x21843588d250e76 0x392c428819d0a0e) (w 0x392c428819d0a12 0x142424e846c884f 0x1d6c0d9873b0a0e 0x6747258851084e)) (q (w 0x4244c8442790c2 0x34960de8076956b 0x20cc13a8d6718f1 0x1cec3f082c10816) (w 0x21440de825304d2 0x38467088b3706ee 0x3842725c26913a9 0x2e9c2484e118726))))) (q (q (q (q (w 0x2f5c1ba827101e6 0x2e9e24e8e110726 0xddc708c2910c15 0x5fa5d3cba7071e) (w 0x1242692c1831a4a 0x1d1469280ed0966 0x21840768aea9ca7 0x1e06223878095d7)) (q (w 0x1d6c42888791572 0x218445589fb09a6 0x2d845b54e55896e 0x124407889ff10a2) (w 0x21d4729837d1caa 0x101c4428833159a 0x21845d388710816 0x27fe24e84b7084e))) (q (q (w 0x21ac2ef8b6f0ff1 0x286c36183c3125a 0x2b3443a84470a06 0x21c420584071066) (w 0x2e9e25b842710c2 0x1244729c0f306e9 0x12745d38e558726 0x214442189ff0f32)) (q (w 0x395e325818e974f 0x21d44798e2b10f1 0x24143428431119e 0x19143238643114a) (w 0x2184419807f1c6e 0x3966085873b096e 0x2294342865f1401 0x197e1a986450c86)))) (q (q (q (w 0x100c2738aab10f1 0x7243ad810b1cb2 0x210c5d385090396 0x27fc3cc84b7084e) (w 0x27fe24e8861110a 0x190c4528685153d 0x1a145504a018c8a 0x12ce25989fe953f)) (q (w 0xaa41d38d090749 0x191c321866b0d0a 0xb0c047818d11d6 0xde418c8aea93ff) (w 0x127402f80650306 0x104443883930812 0x141442843198966 0x2542259c43b088e))) (q (q (w 0x19d41794951888e 0xb1444442f38b7e 0x2df42918bb88ceb 0x6fc0ca488990c2) (w 0x1ab431980be9543 0x2bae49684ac9557 0x2e9e133833718ad 0xbec0f183391991)) (q (w 0xcd619a837a9773 0x1672684c6a50861 0x39662ab8ad50842 0x2d3a6b6c4491ad9) (w 0x15443f1447588ea 0xec41db846b09c2 0x2d3e5e1876289c3 0x1e6a5e1c31d0c11)))))))))) (q (q (q (q (q (w 0x1aac3384e5b97c2 0x19dc2484e5d9222 0x340048c3c9cbf 0x77e13381de801b) (w 0x30f606a805f1881 0x1682730c06504e1 0xb92731c557048a 0x398c2fc4e6583ea)) (q (w 0x38c44ef4e638aae 0x242648482aa9ccf 0x337a734c46d0a11 0x72c2834e6b8346) (w 0x39be469810c9cdb 0x141a738c5c91785 0x1945d94e73837e 0x2eec5c14bb38016))) (q (q (w 0x18242fc831d1777 0x171c2c185930b2e 0x303450589bf021a 0x1414491846b08e2) (w 0x46c494459380f6 0x15dc4e54e75954a 0x1ad62c186b49397 0x2f0e2e48bc30bf1)) (q (w 0x141473bc43b0861 0x2f9c2fc4e79920a 0x1414304831d17cf 0xddc4384e7b8b92) (w 0x39fe24483ba9cfb 0x21c260ecc1d137d 0x15dc29280090d56 0x3a062c185c71cc6)))) (q (q (q (w 0x3a04677848903e1 0xeec20685c71cc6 0x30742c185770b9e 0x33ba740c5250806) (w 0x15dc2c186031cc6 0xb547308e7c9cc7 0x10347318cff001e 0x160c2bb85cf0a4a)) (q (w 0x15547338bc30b42 0x14942018c1d1d02 0x30762e386089787 0x1a4267eccfd10a1) (w 0xd6c67745298a52 0x240445a84c11102 0xcfc68783a30d1a 0x2f842e785d319fa))) (q (q (w 0x119446f843b0f3a 0xc741be89c108d2 0x2f0c294860917ce 0x33be29486088d23) (w 0x39fc388837b10e1 0x173c677892308b6 0x18142c182a11cc2 0x116e23085d50a52)) (q (w 0x18142c185971775 0x14a45f3831d0bea 0x14a44e044618162 0x33bc230810d08b6) (w 0x116e5e186911246 0x118641589cb19cd 0x31ac333837d0c15 0x1ffc6f582690fa2))))) (q (q (q (q (w 0x17f43b182bb099e 0xecc2aa8dfd00d6 0x26ec230883304a6 0x1eb42bb882b0b9e) (w 0x1ae2e8845b0baa 0x1ac230c5cf19cd 0x141c69d445b88b6 0xdf43338529833a)) (q (w 0x1f4463582c30c16 0x15c4572825304d2 0x116c41885d50ba6 0x173c41985fd0ffe) (w 0x68c48e459788c2 0xddc3ff46918212 0x1d8e2e788330bfa 0x91412580d51725))) (q (q (w 0x14fc28285f9104e 0x259c2c7858d0876 0xe944a5868b00f6 0x17544188c6b0586) (w 0x92412189448497 0x92c3e88b870bf2 0x319c2088c410a52 0xdf43018393071a)) (q (w 0x17f43ff845b0ec6 0x15fc2b985cf1066 0x165c2b684610b2e 0x90e2e887ad08c2) (w 0xe92125c1a31bdd 0xb0c4184461859a 0x165e124855c8a53 0x163a3b1c4c515ad)))) (q (q (q (w 0x68c51447d1859a 0x2eee04781909057 0x2f0e48880f306f5 0x167a677c40b1a1d) (w 0x176c6614cfd88d2 0x166429c82b099ff 0x1e2c64d818c9bdf 0x14e434786709cc7)) (q (w 0x9a465982b1165a 0x35dc6e688fa8a73 0x32e43c5468f9712 0x2e2450b88fa9973) (w 0x68441b878b110e 0x1a3c3c54e678362 0x20dc0db81a90e9e 0x6ac733874e8d1f))) (w 0x23ec1c980ee9ccf 0x2c5c50b8e490132 0x32e4733876d1222 0x3be733876d0d1e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(12,1188999232510689289),(13,3925385817382702699704222881551757502893400078),(14,117660227911766),(16,100957333674372041076760648),(18,1801504180029521972),(38,954875282531164297),(40,14508844018487257410486286),(51,16616688715103144019930474951534026758),(53,1121528814138753102),(58,321265438430319699119964784956359499186314),(75,62871780292669494613074056),(81,62871780364736984255660168),(83,113810192195723),(84,932341341543014539),(91,9150666050926625734753),(93,45199106531676837930013731261190864902),(102,299615645461932311582263738393),(111,708186330525489717430808944659),(116,534854176828936409132123234440),(117,116560246309013),(119,117657475661857),(128,116560313385109),(131,10671538209),(134,1425454),(144,2434136767347830231678982132613144),(146,6789226075724599992467),(153,968374536943952011),(158,10671538315),(168,537328848756432791750105571473),(172,8892389093356768428188),(179,163425615864559321056148537350),(185,13097638680886774136866),(188,62871116281940435107168392),(207,2213875031461811429401),(239,6899870507521614692486),(240,94018043199622),(241,98416089710726),(242,124806650757288),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,194621209395299),(262,86871888371745),(263,10847144907794660253702),(264,10847144912192706764806),(273,1035927981531660455),(274,34155991763778153507848224),(275,1035927981128999046),(279,932325396946477086),(288,1360149213027319846),(289,136903694860366),(293,270246216292581401),(298,132506251952273),(299,132506251944081),(300,1896143544348737592),(301,10994736881380184383498),(303,8892118868581690892434),(304,129207784300717),(311,8707921672960638042284),(312,1053937981860438154),(313,1053944578930204810),(314,8929151952371149299727),(322,26127374804763130214761429541334613198299161944081),(332,7526992244335472410762),(335,111526358554691710335696904),(337,9150620989088540336225),(368,131953275027600),(369,6789194545579405934697),(375,16712097980),(377,35365286459710967164330002),(382,4888595568657767060404891605606545),(384,837769598330101906),(385,1089971177462849682),(391,7626485626920758319577906935300162),(394,57128644883333045166456966),(396,133055470870642),(397,1482931),(410,102816753836202),(413,102816619511959),(417,123617129618052973334986786),(421,8670933547092663779409),(431,131957100306544),(452,247606446115881701997610811420),(463,16309199036),(468,1950162546258739232),(471,14794739153262386675778),(482,12027664488512367419398),(483,103375185313602399407554632),(484,1540278906014588953),(490,1040445877024596103),(496,13577312604388260708369),(498,1445673074652561422),(504,117570471175457090184601610),(505,7416487435122425118868),(510,1292566082095407129),(519,8670811988390866665606),(529,11543904397),(531,16241279009),(532,151046518514938761147261861910),(554,2028478670243140771177216585777168),(557,136905372663886),(558,41376846295523683989673003941455052936),(560,1441214007192322065),(566,1026944424327389329),(570,9187564045975227605137),(575,1080987069898670224),(576,1008923428546789520),(581,9150643530181992177864),(585,123155504037921),(587,113652751966364216383176756),(593,15839469781),(594,455616342022563348727372857480),(601,8929196971874681757775),(614,8597218666330316988586),(615,1085492868750647441),(616,968376736168665247),(617,1121521666105204940),(622,1121521666105114777),(624,74962293205221808694468777),(626,184174036697110),(627,1121521666642092236),(632,1117015867454570648),(634,16308986013),(637,30226576963107594317611036),(646,18777373921608059924081185396179214370),(648,13208386729563971436582),(649,16242262243),(650,9150675057029187633305),(651,1859799),(652,16645005491),(653,130307833077937),(657,8412557571359201657000),(658,16175112400),(659,4169216388078565064718),(660,1080977165501472815),(668,4888642616122358569327925799542870),(669,3023207),(673,13577312604388663763017),(674,123709555335369),(675,963870386419859479),(677,13282160193960348811304),(678,297137347494716231541116469282),(679,1085497268072161425),(686,1117024664621465768),(687,1080992019110232232),(688,1117020816129196200),(690,111225640025577310462435376),(698,32947139713123221101887532),(700,15772115117),(701,1085496717980688557),(707,1080994218401956012),(713,9187564039927107928079),(715,1117024664621465777),(723,1035914782559707169),(735,1675403390463148084),(741,9150675064174335721653),(742,1117027414004367540),(756,206716307021912),(763,1121528812930728141),(768,224308023345210),(775,14351864145614343323654),(776,1860017436120989718),(777,14499438098204019736582),(778,14315123789751604543522),(779,2312442300355490579888528234397714),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,4340945734233459909459250740641806),(784,3023169),(785,3514655),(786,3547439),(787,936862533691826311),(789,3350793),(791,3481873),(792,3514641),(793,3547409),(794,3350805),(795,136903559888982),(796,3350807),(797,3514649),(798,3547417),(799,163425616491775641710397349894),(800,3416349),(801,3383583),(804,2810177),(805,3547423),(806,2271889873848535090615370251567138),(807,14647165183078376472610),(808,14794739135668052885538),(809,14499591248083033849922),(810,219909976834106),(811,87971601784979),(812,3186983),(815,1292599619347546137),(816,3186987),(819,2213825487468602114080),(821,3481903),(823,34155991687194967395319822),(824,963869287847886934),(825,282270278373146871828672757766),(826,11142342353119804121105),(827,10671513742),(828,170978085109792),(831,3547447),(832,270241818246037521),(833,80273610948675),(840,247724370334834713),(841,136355684122841),(842,3187015),(843,500915750973232424705161973518060919259202),(844,3219829),(845,14942313105852063088706),(846,15052993570294320398402),(847,5829828728713110102049),(850,3023183),(852,2951834853758357159950),(853,16711639221),(856,1026944424662892697),(857,1117015865104793657),(858,16174653597),(860,3514711),(862,8892294512816187121750),(863,1085481323139948679),(864,1035908187906162790),(868,3023201),(869,1089951383434608754),(871,1080944184179867760),(873,1058448729051619475),(874,299615645646426784365235789894),(875,3449191),(876,31435871654542306642878486),(880,968361891486376071),(881,297137346941367964621597106216),(882,544988887400284185),(885,702641815480746012),(887,36574286196933771584536624),(888,34155991682695765881520145),(889,1116972981198831736),(892,3383667),(893,1053922586415644778),(894,132506923434160),(896,1026938926769234119),(897,4316799350066922192914),(899,36574286124867380446691360),(900,1080963428250878096),(904,1089975025887764626),(905,122408203798455938494070850),(906,8929066404873313271954),(907,819754099772031030),(908,931042135182645058132356423741),(909,87421711753366),(913,1026919683100868776),(914,4564002723181297032928555589623839),(929,684627416971264024),(930,15772000413),(937,810742502202212376),(944,1441184320109936669),(945,1540297598852915225),(959,1121528814138687689),(960,11843318655411645177888),(974,1999021),(975,927821796849270862),(977,55012028466725677159202870),(979,837749804301860922),(980,7896026202252887867535),(982,2040035),(984,14315123807345938333762),(986,1008886590141939808),(988,1053945129088696458),(990,128655411232915),(992,238048294338592),(994,4169450593402606714912),(996,842269899086880907),(998,16376537293),(1000,1657386792527724561),(1003,132503769030773),(1004,113810125070481),(1005,1058471270986408136),(1006,34155991763778151293124625),(1007,851282596570955932),(1009,74962293182703809685225672),(1024,9150593984536695742522),(1029,15704998003),(1045,1288077324264357913),(1060,1008905284121591904),(1068,16242262245),(1070,6973693518111768363158),(1075,68915671633582329186009230),(1080,16242262202),(1085,1639370194860736556),(1086,1540284404713578521),(1087,1504264404458922054),(1088,133056611680280),(1089,8633918500243380527242),(1090,125358889926865),(1091,123705729687699),(1092,73146911993221933660700786),(1093,3383655),(1094,2629919),(1095,1445673074652561430),(1096,5771845686),(1097,31435871654537908059422734),(1098,9150621011627119288416),(1099,9150621011629736509529),(1100,69518842983037269615321177),(1101,1876156),(1102,9150666047626010296409),(1103,3547457),(1104,2941215),(1105,157783677075488),(1106,3449209),(1107,3088705),(1108,1445722008624889912),(1109,1026940026482163865),(1110,3383599),(1111,1697874653785276430),(1112,299615645461932312132019552281),(1113,36574286124865180886564896),(1114,1585320401054597151),(1115,13872496542763753201752),(1116,29319698112917294823981078),(1117,36573843362457421347078166),(1118,36573843430029008950460454),(1119,102815075917981),(1120,8855148803293056737310),(1121,544999332425162777),(1122,1855617744771940408),(1123,3481959),(1124,8412692695292820635790),(1125,1508768004556062768),(1126,1026937277300465809),(1127,8929151952371149840465),(1128,269902968788123804504984715298),(1129,1058448728514674830),(1130,11142297321521979711530),(1131,4169450606595873783822),(1132,1441214006924009504),(1133,14206428078128464511811598),(1134,720663361822507143),(1135,123155906691105),(1136,124523824041332732282142752),(1137,1094477525801844870),(1138,1013406134097330321),(1139,1085468127255666827),(1140,1396182408629731366),(1141,14508844018487257410519054),(1142,16375980203),(1143,132506923630800),(1144,15302664352),(1145,931027632500442595834974175257),(1146,2213825479221526577166),(1147,12550815901),(1148,1013428124329910414),(1149,963850593868234838),(1150,55011991501149145550733358),(1151,55011991514685236757053486),(1152,3514721),(1153,2892097),(1154,3481935),(1155,3514703),(1156,1508731716511252494),(1157,3449143),(1158,29319845686869884500394006),(1159,1026944423991443609),(1160,14362820694),(1161,1657386792527921199),(1162,1026944424327389391),(1163,3383607),(1164,4464634531777025081376),(1165,2629943),(1166,2029358041783033077782),(1167,2810167),(1168,195611453197918226425913270294),(1169,229),(1170,14564360401),(1171,3449175),(1172,157785757630486),(1173,26599578080260235488075790),(1174,3383639),(1175,3088727),(1176,10588822942266880737311),(1177,1026944424595849423),(1178,819735405792378934),(1179,396364601333768262),(1180,3925084979188555473755063791684960530970443805),(1181,1117010361103884343),(1182,1117010367546572857),(1183,9150593984536427307062),(1184,1544788004408262688),(1185,3579082729847909646368),(1186,1058448728581857446),(1187,96217938968715),(1188,113811198828694),(1189,2213825487468333629454),(1190,3383631),(1191,2892111),(1192,34155733468823776454246414),(1193,2744607),(1194,9187559541276088565960),(1195,2941271),(1196,100616052662419),(1197,1035930179346415677),(1198,1089973374874959933),(1199,2066251526631850164238),(1200,14508844000472858901004302),(1201,9150670557827942449320),(1202,132505715417264),(1203,3481969),(1204,1089973926376063122),(1205,1441182670238515217),(1206,118208171581593),(1207,136351858475181),(1208,833263249520951440),(1209,125358755643592),(1210,103366643761203),(1211,65289669010057027776749704),(1212,7651246166),(1213,16624574905800796888285198),(1214,16616688722534411402086030355577626634),(1215,2028404384168011861222355525255174),(1216,1085495068646301872),(1217,13872496542212319518776),(1218,13872496542762679066649),(1219,9187577559522083152025),(1220,16710942806),(1221,16711041110),(1222,136355750281302),(1223,8053997654),(1224,7651115062),(1225,2213825487468602064910),(1226,133055269781590),(1227,8633913992245169733770),(1228,175934544478240),(1229,1855585862759677984),(1230,8486322025257252348046),(1231,136349642858551),(1232,16175161557),(1233,1085492868750647503),(1234,13872496542762075086873),(1235,10671472663),(1236,13208332681418425950255),(1237,16242229475),(1238,1998957),(1239,129207784259693),(1240,72846488503903778604712080),(1241,1445722004530806822),(1242,36572072326404258522251296),(1243,11806461172968749006865),(1244,13872496541113814548536),(1245,132506923581610),(1246,1933429),(1247,1121526064889823432),(1248,16376537323),(1249,16710811702),(1250,1859767),(1251,136355885252787),(1252,10738720915),(1253,1121528814138851528),(1254,2213861520664204410902),(1255,958573),(1256,1933493),(1257,103915594293390),(1258,96218677321870),(1259,8296213655892576140887563882962958),(1260,963850594203779158),(1261,1990892),(1262,134706416500882),(1263,1085481323139809415),(1264,8560329705973257461929),(1265,20106601897586841678289148997976522786),(1266,788222854663643278),(1267,1540205),(1268,892989),(1269,108207753244613107694452806),(1270,132506252411087),(1271,932333094467477639),(1272,1441254697041592352),(1273,131953073455153),(1274,131951059410991),(1275,113810661957767),(1276,74962293209726508034818248),(1277,1026944424662982860),(1278,851282596235452572),(1279,18777373877034359237430247918978433050),(1280,1292599619414851616),(1281,767614105155646682878458511382),(1282,128657223270486),(1283,1693488158186733624),(1284,1058442130840871051),(1285,1085492869623087313),(1286,1049464071731683532),(1287,87971601719435),(1288,133603213631658),(1289,15101141152),(1290,4169432579003828797472),(1292,12987016787981636993041),(1293,3579064711052628901920),(1294,12986944727638752886809),(1295,2066283061725987340310),(1296,6715398548333900587023),(1297,3579060207452397428761),(1298,3247018787734728949782),(1299,18112759891526742782501742838389424141),(1300,10551929440923711389721),(1301,16926990841650492131688462),(1302,132506923581613),(1303,8855450584058294812829),(1304,29319698144468883111936022),(1305,34156139337730741036646417),(1306,134702725243050),(1307,2176968019871126495254),(1308,968361341327909006),(1309,26296202859679909463449626),(1310,13577312604388730871887),(1311,1094503914618151051),(1312,12987052816778052313120),(1313,113262180851790),(1314,1540213),(1315,1544765462204956694),(1316,134156526633164),(1317,1085496717980680366),(1318,4169450606599229530182),(1319,15101198369),(1320,13577312604388260962352),(1321,10551929453568162258970),(1322,130307229155533),(1323,9150675060877680083144),(1324,133605965267144),(1325,289712427268365160154757873716),(1326,13208413754460270772294),(1327,16712098028),(1328,9150670557277784318166),(1329,14352192925980401221638),(1330,279798327746243231345021263889),(1331,3579060207452397232153),(1332,11437373169657520209951),(1333,4464580488581496635424),(1334,16309387477),(1335,1504258906229702735),(1336,12322934004627232448591),(1337,16175161525),(1338,10551893412126692425745),(1339,11806425144171730042905),(1340,136355281076403),(1341,720663362090991755),(1342,4464580488581496438809),(1343,1292595222710714416),(1344,123709018054801),(1345,123708816728209),(1346,1053937981860438159),(1347,1445722007819452472),(1348,36574175471422334782791712),(1349,72846488431799447536992288),(1350,8929291613992276902034),(1351,1504246261308842001),(1352,15089945614031377539106),(1353,9039967512156099248160),(1354,1012731670370424786612371341344),(1355,11807033199947459985440),(1356,4169450606598088679494),(1357,1745084),(1358,1540279456911253529),(1359,1855549572836163616),(1360,123705729720470),(1361,1544801198547599392),(1362,10551929453568162258958),(1363,136355684122836),(1364,4464508430437434261526),(1365,101250489087967362350694408),(1366,87971601694743),(1367,11437828105237963399190),(1368,132506923630673),(1369,16712040661),(1370,513457638600810519),(1371,132506923507913),(1372,1441218407722090521),(1373,132506990485680),(1374,130305953718410),(1375,136355885498604),(1376,4464634540573118103584),(1377,1085492869623087264),(1378,1540287703315832911),(1379,8929278091650200461486),(1380,1085492869623111840),(1381,16175136973),(1382,1085496718115152076),(1383,1117015867454570701),(1384,133603213525139),(1385,6973639401789924311054),(1386,8929278091650200617164),(1387,1540279456911056921),(1388,123708950970513),(1389,16242041018),(1390,34156139369260888915304480),(1391,12987052816778589241376),(1392,136355684163789),(1393,74962330121231250302075052),(1394,133055269789853),(1395,824246703410585742),(1396,108211921663782136115421254),(1397,227055057428502),(1398,11208417418),(1399,846779546565206150),(1400,136351656902713),(1401,129205167079599),(1402,1445699466153213966),(1403,819740897712545809),(1404,129205167079563),(1405,1445681871819456526),(1406,1085495067035435153),(1407,14905419600110645796898),(1408,103916399665322),(1409,12550840490),(1410,102815075901588),(1411,136355885498548),(1412,564568667998292479080297365648),(1413,15839223965),(1414,1040428282691068039),(1415,129205234262191),(1416,87421443268750),(1417,8486322025257252274310),(1418,16644972779),(1420,936862535235526815),(1421,6715403060736667598864),(1422,16175161461),(1423,3579064711052628590606),(1424,127008626122806),(1425,819708464468508697),(1426,932341891634348177),(1427,36574175471422335722389542),(1428,1450157),(1429,125359426314385),(1430,1040428282691272873),(1431,16645005492),(1432,222109201236019),(1433,1616854393935208518),(1434,1103514961828012178),(1435,103366643679391),(1436,1117025214175502509),(1437,1008921229322158224),(1438,98416425255046),(1439,118208238706835),(1440,8782530966338077492384473463119886),(1441,1089973926376104075),(1442,788210208669253766),(1443,4543794596931473715751632397009032),(1444,1441184319573041169),(1445,968361341193633816),(1446,11031603344631304355874),(1447,72846451628440475592655017),(1448,1445686270402904102),(1449,1657452763561164848),(1450,4169234402477342982158),(1451,6973085458485666381838),(1452,1657439569421631536),(1453,963870386017198219),(1454,8486511180284925698087),(1455,1085468127255675049),(1456,10671538191),(1457,129207784546474),(1458,927828394320977935),(1459,12322888959833724805134),(1460,13577312602188029493265),(1461,4169401058206027087886),(1462,255042247670909137507758366745),(1463,1540279456911253535),(1464,792346308282311911044574208032),(1465,16926990832643292876972046),(1466,26296202859679909463449614),(1467,1504264404458921998),(1468,1504258906229694478),(1469,100954161410918088182521870),(1470,1089970077414260850),(1471,837768498281513018),(1472,788217906391621767),(1473,8412526042313250930856),(1474,810742502202261534),(1475,101716571013289),(1476,87421443252359),(1477,12550774954),(1478,6862977020473640075402),(1479,129207784399021),(1480,102816082665614),(1481,1080977169931051089),(1482,1013397337601654926),(1483,8892375604000980631728),(1484,36574175471427282584936465),(1485,176476985614350),(1486,132506923630768),(1487,788217355763310608),(1488,8892389113697934983342),(1489,96217938968711),(1490,118209245339783),(1491,6899906540717217079435),(1492,12986944725439192760337),(1493,8929070911221921120402),(1494,62266099893245867210129542),(1495,8929070911222122463378),(1496,846779545021571211),(1497,1089973926376145035),(1498,7600878270131204579382),(1499,55616823422433217888854151),(1500,62568811071597777008279690),(1501,10551893420373029634070),(1502,792729753027223687),(1503,6494042137350382952583),(1504,788223404620783751),(1505,117659153883222),(1506,96768768532615),(1507,8892141388779454971934),(1508,716156463526002742),(1509,12987016787981905813536),(1510,1121521666641985696),(1511,13577348635934797389872),(1512,13577348635934797389871),(1513,8892141388778314014750),(1514,65289410570967669760229521),(1515,12550750365),(1516,1657386790648520752),(1517,13578244852258764619808),(1518,133053390503966),(1519,136905036882101),(1520,1121528809910419486),(1521,134156593750204),(1522,133056611729438),(1523,9187577559522083479736),(1524,1085492869623120084),(1525,1360130521329647633),(1526,16376045725),(1527,255041945181199821217651351566),(1528,9150422813659485626426),(1529,6899883950692477698062),(1530,9150404799260976144438),(1531,74959009283906837427200087),(1532,1117015863091470423),(1533,1117015867252736089),(1534,1080981022584717456),(1535,8929278091650200641742),(1536,7896134288640320413774),(1537,16376488107),(1538,8634085150470546735193),(1539,8929233021562488823895),(1540,96768768655499),(1541,15101263953),(1542,8892344068353730928655),(1543,127004197142558),(1544,128104850071694),(1545,1657428024549310512),(1546,8855364996965891448886),(1547,8412728725739174199456),(1548,7600878300365559554063),(1549,12987016787981637378080),(1550,16711852220),(1551,1080994218401956011),(1552,10670497807),(1553,1441218405239021600),(1554,15906324651),(1555,1860114746121437222),(1556,108202698242195238399959087),(1557,1116992773615460380),(1558,1080987619922919568),(1559,103366643867782),(1560,1026944420635943057),(1561,100616052662425),(1562,6752296548333794738314),(1563,8265069165717538734161),(1564,9150675058121249792105),(1565,9150639029324163661929),(1566,71636529450420747830935688),(1567,1116991675178483832),(1568,130302598029450),(1569,16174776493),(1570,616567892894588976283856076968),(1571,9150548930945954291766),(1572,13872496542763753201720),(1573,123615100178952994481725446),(1574,1085463728873529489),(1575,788223404419457159),(1576,1094478076094898346),(1577,6973711533059362496566),(1578,1540287703248658454),(1579,96218677297291),(1580,8486430102296889712670),(1581,4464580488031405129753),(1582,12550840498),(1583,2213861516815712436238),(1584,1053941280395296874),(1585,103366643802285),(1586,1026919682631098536),(1587,927840490828922958),(1588,792729753094529159),(1589,8486430115490425069607),(1590,963853886832238615),(1591,38219645765129442846264554911344803854),(1592,8633918495293699080326),(1593,7896044219949998620695),(1594,963870386016215063),(1595,810742502202146832),(1596,2951834862555524055054),(1597,9150620988537844391975),(1598,1085495067438088337),(1599,1504245710949048351),(1600,12322888959833657434143),(1601,11437373169657520111647),(1602,3367548648892260790728930442054176270729756678),(1603,188022327369750),(1604,87971601703047),(1605,1441214007192444960),(1606,1441184869798633497),(1607,8265069139324829949967),(1608,23878056036510077672480790),(1609,133055940870240),(1610,252227419736555537),(1611,34154183771167204275593238),(1612,792729753027199111),(1613,7895918111459421577231),(1614,129206978265166),(1615,129205167022126),(1616,129205167055005),(1617,96768164479022),(1618,4908699685272983355842388323328032),(1619,133055269134422),(1620,96218006151313),(1621,1058442681200550027),(1622,9150675054829426393177),(1623,932341891634380939),(1624,1441182120080048145),(1625,8892294512816187367510),(1626,108202661326189092844003375),(1627,73451099032711775179645135),(1629,129204025663587),(1630,1657386792259280913),(1631,1602473784304346536324238242103311),(1632,93698650895147081505628182),(1633,1094492369409720377),(1634,8670811983992216232071),(1635,3579060206902842753046),(1636,932341341542989959),(1637,1085496718316142761),(1638,932341341543014535),(1639,12987052816778924843040),(1640,6936484722456907874336),(1641,3210003715043029680153),(1642,1085495067505139857),(1643,842269349196734606),(1644,8412670170694258139277),(1645,68010010173937948208332833),(1646,10551893420373096783894),(1647,86441406191725022686732313),(1648,824254950418817166),(1649,75263602025642968384438408),(1650,75263602025642968384438417),(1651,133056612122702),(1652,72846193301955953479254185),(1653,133057015005296),(1654,40213487652326443483866365099767906310),(1655,133055269953622),(1656,2914855805465093472273),(1657,1116992772810154000),(1658,133053121650742),(1659,15906488491),(1660,13577312604388260962351),(1661,131957099749488),(1662,1085497266461343889),(1663,133605024776249),(1664,1085496718316085393),(1665,133056612319334),(1666,8929278100437903990855),(1667,31133418919791602235465760),(1668,202865264680974),(1669,123314123386407213708361757),(1670,1441182670641168413),(1671,133056612188246),(1672,8377647825138995449960361045000223),(1673,11843201539279130247199),(1674,29319661111355401872654367),(1675,846771848440160401),(1676,1026923531659968651),(1677,163425616196627736531044548614),(1678,133056611926070),(1679,133054732910670),(1680,95118494507153),(1681,99516541018265),(1682,61662153550824360320860298),(1683,85771571437601),(1684,8744265641680712368160),(1685,1860043276859138127),(1686,13872496536165609562167),(1687,13208332681419566997542),(1688,64684505060910222651138134),(1689,1117005969499996217),(1690,65289853400915678606860424),(1691,103915124400186),(1692,1080962878159519856),(1693,1008919576698273825),(1694,93698687838172068329078806),(1695,1026919682966642856),(1696,1053944579467083944),(1697,128656686399566),(1698,931005871798895159290219675704),(1699,136355146842232),(1700,128655343992862),(1701,128655344189494),(1702,7600896314764337471503),(1703,129203958857862),(1704,1026944424662982863),(1705,86871619936289),(1706,8855473044873370263623),(1707,9150512885652569923662),(1708,9150422813660022513722),(1709,871584749913088801011032358944),(1710,131953878499435),(1711,131957100331120),(1712,8892389113697733558444),(1713,128658297012326),(1714,75264524430413293931511944),(1715,8929151952371149709393),(1716,4169432579003828666385),(1717,87971467526205),(1718,3579082724898228019214),(1719,8486430081957669707854),(1720,7969952807728494854280),(1721,8855328947281171587153),(1722,824246703410520199),(1723,87421711687819),(1724,1504255607157432334),(1725,824252750724522122),(1726,8929278091649797472394),(1727,842266598605668486),(1728,1067478468093370536),(1729,1053939631262097546),(1730,136355683729588),(1731,102264246001680),(1732,133053390389264),(1733,102264782872600),(1734,133053390454808),(1735,128655343943704),(1736,67705712670180088998838368),(1737,846779546699489450),(1738,9150548933144977547322),(1739,1085492869622661273),(1740,188030850195478),(1741,8634040080387332194393),(1742,842273747645841542),(1743,8486466127797655748697),(1744,1089973376486047912),(1745,126456320385126),(1746,133056343523430),(1747,131953878524016),(1748,133057014612080),(1749,9150666047630171045977),(1750,136351925076083),(1751,136355683713144),(1752,7600743172038122463310),(1753,9150639020532969963609),(1754,128657893621819),(1755,128657894359136),(1756,86871888822305),(1757,1080947483117223969),(1758,100949475365906288218857486),(1759,36574175471422334178689049),(1760,39881505204134218898388170430679998496),(1761,6457076578413041164321),(1762,7896026206101245640843),(1763,837753100084658209),(1764,824246153520504977),(1765,1950091078002802717),(1766,87421443268753),(1767,5387097863744825597977),(1768,788217356233130129),(1769,34155954870290006558760992),(1770,111230030769542853118722102),(1771,102816284008587),(1772,202863922315312),(1773,136905506824397),(1774,846779546564903046),(1775,616566683747399425570442436812),(1776,129208052138062),(1777,10738720907),(1778,837755302798901281),(1779,86871888756769),(1780,1053965465220816927),(1781,1008919575892967457),(1782,5517013501037429796842940047433742),(1783,72846377854976078946623658),(1784,8264798946442770391065),(1785,44131105699797614385815567),(1786,1013428676904296593),(1787,927828394321231905),(1788,123155906789409),(1789,1085463728604979342),(1790,132506923376816),(1791,8855364983771751915550),(1792,1441214007192518703),(1793,8486322008206566809616),(1794,8966144543904526360744),(1795,8892168412026620747834),(1796,8966171564951662051462),(1797,614073271218421522754194161678),(1798,48060594291948071934803992),(1799,86441110935733452277014553),(1800,12617883819),(1801,842269349062525062),(1802,1441254696504721440),(1803,8855473083357954695207),(1804,8855473083353726836775),(1805,4169432578454072852497),(1806,34155069241896093693952017),(1807,1072108970797892674968132771862),(1808,1117015863494377505),(1809,1008906382692761633),(1810,16175161532),(1811,1121528814205796521),(1812,56524034381555443589898378),(1813,9187564041576979833040),(1814,96768432914478),(1815,217903743965704388027491803161),(1816,8560262142083443318919),(1817,4665484102188652763256395961466894),(1818,1035927981128999055),(1819,10551893412126692392977),(1820,716156463458951214),(1821,34154368157534351314264078),(1822,34155069259910492203434001),(1823,17833426870879088896253966),(1824,15200626076826045120544),(1825,12322785372643577421855),(1826,673473537104535523494402834440),(1827,36571777074905840835805198),(1828,87421711728785),(1829,1058448728514699406),(1830,8928940284290255675506),(1831,16241868939),(1832,8928944795037245456498),(1833,12617998483),(1834,1089988771796443293),(1835,1950076232918024206),(1836,5050919227134694731510702908244137),(1837,1085462078800461854),(1838,1121513966503526486),(1839,1089988771796213902),(1840,128654538801323),(1841,708166385832406592823859871770),(1842,1080963428250910864),(1844,1026944424326987921),(1845,10551929466763308425241),(1846,123709554925713),(1847,1058448727910498350),(1848,16711622837),(1849,123709554942109),(1850,3210048751038095417358),(1851,183632468238350),(1852,1914153551186747406),(1853,1121528813467664565),(1855,125358017413267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc39781b9106d 0x67409481948d1f 0x285c0d3878a942f 0x1d3a50bc0ef0e5e) (w 0x3bc3978a170366 0x141c0a78a7a942f 0x1e2c32b819511f6 0x6b40d3874f0eda)) (q (w 0x1cbc3478a170366 0x2762077c19d01de 0x195c0ca81970252 0x228c0c6414f8376) (w 0x228e1c78d308d1f 0x5f24ecc83b1861 0xa041c44a17818a 0x190c34283a30612))) (q (q (w 0x4140c78a2b12be 0x20e40af8157067e 0xd843f580ef0f5e 0x1e2c00e822902d2) (w 0x18c0f64a7b80f6 0x12453d80fb162f 0x100466c4cb9838e 0x346a698c0db19b3)) (q (w 0x190c66e818d0222 0xb0c47088ad054e 0x34c421d84cf1082 0xd6c122824d108a) (w 0xcc3e9882502ba 0x4c04d809d005e 0x1ebc53d80ff1972 0x1fac077883b102a)))) (q (q (q (w 0x20dc0e3816906c2 0x1e2c00e804913b2 0x344434e4a7b80f6 0xe9c2f686850932) (w 0x54426e8845127a 0x111c21e88410d7a 0x140c27f843b0886 0x20e45a086cd0e1e)) (q (w 0x3bc41d88150f5e 0x7d44ec8837038e 0x15442d04151896e 0x55407f84ee8887) (w 0x1682126c24d07f6 0x9341288153142e 0x35920a9c049038e 0xb0c420815306b6))) (q (q (w 0x1f4c41281510576 0x26c04e802f0062 0x54e03d804913b2 0x11be039846f01b5) (w 0x71c50b80ff099d 0x17bc08288ae9973 0x32e42d0853f049a 0x11bc26e8845127a)) (q (w 0x27640e380ef1076 0x29ec25b807b0092 0x35ac1d1424d8f16 0x7b407d8b04915f) (w 0x740e3805d160b 0x32e63c58a7b02a6 0x227c04a8c8b0fa5 0x3ec366837d03da))))) (q (q (q (q (w 0x10ec50b88b50302 0x9344208cb901b6 0x276441b81c701de 0x29ec0a984b70092) (w 0x3ec0be424d8f16 0x209404b81ed02fb 0x30c06587d302a2 0x54c12682bb05a6)) (q (w 0x1240e3807b14f6 0xf5458240978f16 0x211449e8a89107a 0x2094037807309ba) (w 0x140c21d844701a6 0x20dc0e380ef1076 0x25c00e804913b2 0x2092061c2d30fa6))) (q (q (w 0x2364047893d08ba 0x30c366889f1682 0x20ec40a87af1072 0x1e2c02481c701de) (w 0xb4c3e982bb012e 0x24f42e78baa8187 0x3bc64588d906fa 0x336406940cb803a)) (q (w 0x1a3448085030876 0x3ec0a080370196 0x30c0af815d01fe 0xb4c12282490fa6) (w 0x20dc0e380ef1076 0x25c02481f513b2 0x57c07d80ca8187 0x54607788d9067e)))) (q (q (q (w 0x85401d814d04a1 0xeec0f683f707da 0x19ca0a9c0ff01f6 0x15c00f83130b52) (w 0x63c459832f0662 0x4141d188451172 0x57c0ab833f06b6 0x20540a8810d02a6)) (q (w 0xd843f580ef1076 0x19fc325889f03ea 0x7421d88b50d9a 0x24f407f88ae82a3) (w 0x5441fa84dd0776 0x1cc45a86cd113e 0x364068843b00de 0x71c077883b0186))) (q (q (w 0x1e2c02489d9106e 0x24f44cc40c3812e 0x3bc41d84dd02fe 0x3374433810c82a3) (w 0x57c0ab823f020a 0x1b3444f864b02a2 0x11a445a80ff104a 0x11bc06c843b099e)) (q (w 0x20ec06188410d7a 0x276441b81c701de 0x1e2c00e804903ea 0x7c31f40c3812e) (w 0x63c0c5832f0662 0x22bc3428643122e 0x57c0ab833f020a 0x1fac07788150f5e)))))) (q (q (q (q (q (w 0x1240e3816906c2 0x30c25b878b003a 0xeec1f6803a82a3 0x344037807303da) (w 0x71c0a68245047e 0x53607d80ff0092 0x34412880731419 0x1a143218cdc81a3)) (q (w 0x1f4c46680cb104a 0x50401a80d105a6 0x21040a6815d020a 0x71c077883b099e) (w 0x25c3c5804903ea 0x3ec07f80c3096e 0xdc20040cb82a2 0x1cc0ae81ed0776))) (q (q (w 0x34c122824900de 0x3fc07d80cb01b2 0x25c06184b702a2 0x53c02481c71076) (w 0x25c451817e812f 0x19c2061c1c7003a 0x228c06180fd1a2e 0x25e0e3801d012e)) (q (w 0x30e1388a851b89 0xada019c03307ad 0x23c57d40cb842e 0xac2068c2c311b2) (w 0x1a420a0c2b51c6a 0x269c48e414d8586 0xb0c03d80ef0e9e 0x5460e08196829f)))) (q (q (q (w 0x66c094840d11f5 0x5443978081104a 0x1fac104814f1622 0x280a0a7c07b0fa6) (w 0xf120a9c6250cfe 0x15a42b385350a86 0x57c205883e82bf 0xcc408886130d42)) (q (w 0x245c4458967054a 0x2364342868b115a 0x82407788150f5e 0x23c41280890106) (w 0x169467740898586 0x22449e863702bf 0x1e2c04788250fd6 0x1d3a044c7d3029e))) (q (q (w 0x65c08281c3123a 0x243a0a7c0ef0336 0x53c64d424d8386 0x24720a7c2c300f6) (w 0x5440cc874f020a 0x2a220a8c0ef038a 0x12dc2758845127a 0x1d3c23381cd0a16)) (q (w 0x1e2c047814d104a 0x20dc161814f02a2 0x824077807b0112 0xfc2044c7d30fd6) (w 0x1e2c637818d02c6 0x1fac07788150f5e 0x2e245d888fa829f 0x18540a781c10cae))))) (q (q (q (q (w 0x188c04b876d070e 0xd04336837d0e9e 0xaa44a58347068a 0x20e400e82c30a4e) (w 0x82429580ef0f5e 0x53e04487d30fd6 0x19bc11d83eb007d 0x19b431884531c8a)) (q (w 0x149a01fc2c50552 0x32c41c381eb0682 0x3bc3d788391296 0xb1415488ad0d0a) (w 0x20543d781630c32 0x19b43118e6301c6 0x31bc08b82090552 0x53c39782c50112))) (q (q (w 0x1fac077852b0fa6 0x72428441518f16 0x10ec2298837054b 0x1db4293894b050a) (w 0x1e2c637854702a2 0x3bc40a87af1072 0x19b431186310a56 0x53c39782c50552)) (q (w 0x2243e987eb0412 0x2dc40e1819482a3 0xa1608287d301de 0x125401f862b0d39) (w 0x140400b83eb028a 0x39047228a190cde 0x20e4142883708a6 0x240431880ef102a)))) (q (q (q (w 0xaa445686850cda 0x1f4c104872f058a 0xfac24a8a26802f 0x163c28080bd0476) (w 0x39047228a190cde 0x19b4480863108a6 0xb1415488ad0dda 0x21ec2e78ca6807f)) (q (w 0xa24422864f0dce 0x19bc2c78541083a 0x22b437687af1072 0x2f411b82090552) (w 0xaa43368631017e 0x5160778209058a 0x20ec077824d16e1 0x20dc0a2844b104a))) (q (q (w 0xcc41998307007e 0x242c3428151002e 0xb141548669115a 0x824044814f0e5e) (w 0x3bc40a87af1072 0x2a3a00bc7d30fd6 0x343c20588250896 0x1cbc53b8685129a)) (q (w 0x3bc0e181c50e9e 0x1f4c41d87eb11e2 0xfe00b883d0bae 0x24ec668834b1a1d) (w 0x1f4c16180ef0ba2 0x15cc55f86048113 0x1744205882519f2 0x322c687868b12ce))))))) (q (q (q (q (q (q (w 0x1fac077808906fa 0x5c41e85d70fa6 0xc0a01fc03f106e 0xddc18b808981e6) (w 0x22b4153825317e6 0x174449e88d90d0a 0x743e982c301de 0x51600b883d0bae)) (q (w 0x5140478cef1049 0x175c01f878b0fa6 0x140200bc017107a 0x13a46fa403f88a6) (w 0xe8c1848616828b 0x1c0c2f5870f113e 0x14c20a7c2cb058e 0x1a2c44589670aca))) (q (q (w 0x15040a783a70d0a 0x20e407285cf108a 0x54642180ef0f5e 0x8de2a08a070c11) (w 0x54641e8151107d 0x53c2988cbb179d 0x1a2c2a0888b12ce 0x9a470a898f0d0a)) (q (w 0xcb419880e502a2 0x1ebc0778361107a 0x9a470a40e59072 0xdf411b898e829f) (w 0x1a1438281518746 0x20f407780e5122e 0x13ac60d883681cb 0x39211bc0ef096e)))) (q (q (q (w 0x1fac42185d719fe 0x15c2072c01d002e 0x8f472e423b8f5a 0x7413488d3056a) (w 0x10c46058836849b 0x15fc126807b16ee 0x9a420384dd0476 0x169400b883b1a1e)) (q (w 0x1fac1a3874f127a 0x343c64e801d129a 0x100c412424d8b4a 0x8de41d84dd046e) (w 0x2a4437485fb10f5 0xf9c51e85910506 0x209422385030242 0x20e427b84f902be))) (q (q (w 0xd2407788150f5e 0x93436186ed0682 0x4863f5834701ca 0x4845e5815f1049) (w 0x93436180ef106e 0x304a090c76d01ca 0x24520afc2cd0896 0xa0e28286090b8e)) (q (w 0xe941be815f104a 0x484595872f059a 0x1bb4342883b01de 0x39412686c3046e) (w 0x24f43f583470e9e 0x57e0e485068243 0xa1c0af83e1106d 0x1cbc16683a50712))))) (q (q (q (q (w 0x8dc0908169012e 0x93434286c30dda 0xd1c1a283410e9e 0x3bc3d78839127a) (w 0x39400e83610fd6 0x1a140a78d0e812f 0x3942d2809701de 0x2bca090c01d002e)) (q (w 0x343c196815f85ce 0x5c3f58121122e 0x25c07285a5003a 0x39641d8b2a812f) (w 0x80400b809f056d 0x151c5574121812e 0xaec00e87eb0242 0x15cc38c40e581ca))) (q (q (w 0x330c0a841218b72 0x17ec68785d7107a 0x158c07786850e0a 0x54448b80e482a3) (w 0xb3439783a306fa 0x28f441b80ef074e 0x2c94412860b0ae6 0xe9c15d82cd0e5e)) (q (w 0xdf400b80970402 0x1c2c4b380ef0746 0xdf430485b90bd6 0x20f42a080ef0746) (w 0x3962b18d0f0bae 0x15cc52a8a3d106d 0x5462c486051492 0x209411bc4031491)))) (q (q (q (w 0x17bc2dc84b702a2 0x1a2c45289670bd6 0x15042c480e50d12 0x158c68785d7107a) (w 0x297c2108a4881cb 0x3944c741518b82 0x158c6878cc30bf6 0x2f0c3888af281cb)) (q (w 0x7413485cf06ee 0x93600b80e5107e 0x741348bc30e21 0xa1600b80e5107e) (w 0x39441f8b0f0039 0xa145794289802e 0x39441f82858512 0x2f3a144c01d002e))) (q (q (w 0x175c41e85af135a 0x9a415882bb0512 0x259c42280970402 0x93449e814f0d16) (w 0x3bc00b80e5107e 0x175c1424289803a 0x15c42b98bcf107a 0x53c34589670512)) (q (w 0xaec1268845127a 0x39441f82690562 0x7400b80970402 0x28d4303401781de) (w 0x9a44dd4097871a 0x93611a864c81cb 0xadc29e83ed0065 0xce2a882170886)))))) (q (q (q (q (q (w 0x343a142c4dd0bf1 0x5c420801d01ca 0xc1e0e48d968513 0x14e41348577012d) (w 0x7414485131356 0x3272144c0171082 0x152c36f86950042 0x2c742f685eb07ce)) (q (w 0x25344528845127a 0xe9434286890ba2 0xdf447782bb0876 0xddc11485511996) (w 0x3bc04b8b8b0ce2 0x15dc00e89ab0a56 0x25e00b88410a26 0xcce00b8e251081))) (q (q (w 0x268a1a5ce250a25 0x33c441283c59342 0x23bc397834b06fa 0x20ec077855105b6) (w 0xcca1a5c9ab0a26 0xcce00e8671071a 0x1f4c199834b1995 0x26ac00b88410512)) (q (w 0x7404b826504a6 0x1540b340978a26 0x96612c868880ab 0x133a1a5c3931535) (w 0xdf4678872f093e 0x20ec07789c10c16 0x5c42085770fa6 0x26ec205882504a6)))) (q (q (q (w 0xa2400b88411a1e 0x9241994289812e 0x26ec37e88ef04ca 0x7404b80171082) (w 0x104a04bcd0f0512 0xeec2ac85a11346 0x99c2e1883b0b02 0x1714659837704d2)) (q (w 0x18242e286710c16 0x5c420801d012e 0x63c08b8c4a84cb 0xcce03f8289831a) (w 0xccc3c587c90825 0x1404412872f1a16 0x20dc21d89a3099e 0x25942ac8be90b42))) (q (q (w 0x1f3424383bb07b2 0x20543d788391382 0xe4c3b6883b0fd6 0x1a14321838d1966) (w 0x24f41d1868d1202 0x5c42080970b9e 0xcce077837d003a 0x24f42ce82590745)) (q (w 0x16e42e08603108a 0xe343388cb30666 0x3bc00e826506fa 0x96604b80171082) (w 0x25a132c62b1a15 0x9140ad43338b62 0x12dc21d804f0b42 0x1b9427f85010e9e))))) (q (q (q (q (w 0x6a1eac55901de 0x209439780810582 0x9142d089a3099e 0x12dc5fd804f02b6) (w 0x18ac59885ed130a 0x13e427b8d0b0d36 0x205441c883707aa 0x22944a682291076)) (q (w 0x2404345862f0d12 0xe8c34285e50d1a 0x6e2ac83d901de 0xaec2a38b611c15) (w 0x6c5f48b970d62 0xeec08181050ab2 0x82424388e90662 0x1fac2eb848f107a))) (q (q (w 0x25c00b88411076 0x1a142f289170eda 0x1f4c3e680ef0746 0x2104304837d0726) (w 0x16944c7801d002e 0x19c41998cc3012e 0x317200dc259012e 0x7404b801b05f2)) (q (w 0x25e26785a28037 0x210400d83911885 0x2e0a00bc01d002e 0x73a00dc38f0716) (w 0x259435f89df018e 0x13d449a84870776 0x352c2fd87f9091e 0x1604284840d0d62)))) (q (q (q (w 0x11943fa87f113da 0x9662eb87e2803b 0x27b434984a307f6 0x11943f8801d0b36) (w 0xcce2fe87f8803b 0xf5625c84bd0d39 0x142e985cf1af9 0x26e43f943d7800e)) (q (w 0x1c1447943e18ff6 0x10fc34e43ed8d0a 0x17ec3fa43fb888a 0x10fe2eb8d1c883b) (w 0x234c57980351679 0x11762eb8332888b 0x99c5a185d71339 0x11bc078893488df))) (q (q (w 0xb9225cc9490162 0x14f2285c5991822 0x3812298c5d70a26 0x7416a81d518a6) (w 0x245200ec5cf0fe2 0x1fdc5cc87ed14da 0x173c3fd8af1003a 0x142c29887f319ea)) (q (w 0x1fc422287f50a36 0x33c39387471292 0x265a00ec0b1032e 0x3324145801d0816) (w 0x4a401b8bc50c4e 0x14058894913ee 0x7425c8d4a803b 0x2bc43b0401d8816)))))))) (q (q (q (q (q (q (q (w 0x267201bc19d0386 0x19dc49a819b00ca 0x251a067c7e508ba 0x19dc49a80cf08de) (w 0xdd41d486ba819f 0x311c57885b7095e 0x1c0028d7d07ae 0x10fc3f983c3002e)) (q (w 0x67400287e9088a 0x2f1415d8017020a 0x1fe42b689da8753 0xea43f289970bfa) (w 0x70c09d80350572 0x1400e81970336 0x175c3f940cf819e 0xf5e3fc83a98786))) (q (q (w 0x10fe53983990c15 0x23c225cc2d51931 0x2bcc20e450b8fe2 0x14c62fe87e4883b) (w 0xdc342894d0869 0xf0c2fe87f90b9e 0x1fa422e80170fe6 0x129c448403780f6)) (q (w 0x10743fc4037806e 0xdc3f2848f01e6 0x29405589350a16 0xde00e8765019e) (w 0xdc067c1bf0a15 0x10764a6842e806f 0x14443fa445d8786 0x12c408f8af30046)))) (q (q (q (w 0x249c36b80dd01e6 0x66c35380ab11fe 0xa845a18bc9085e 0xf0c3a385a5030a) (w 0x18e4298801d0fd2 0x117436185011a16 0x7043b287270892 0x12f43f987470376)) (q (w 0x1f9c3f78b211646 0xdc3f6801d0fd2 0xaec5964023833a 0xdf41c68717074a) (w 0x1fd41348b0f0af2 0x227c2fe87e50bf6 0x1b0c22e87f30d9a 0x11240ce80230a06))) (q (q (w 0x743f480370fda 0x47e2bb8aa68047 0x2d0c22280f11af9 0x27c29884458336) (w 0x169400e80230e4e 0x23fc0cb4023894e 0x6d43a386571702 0x6d601b87ed0542)) (q (w 0xa840cb89c911fd 0x2ac22240238046 0x129c2d2801d0046 0x66a011c5fd0fca) (w 0x2ac01180170276 0x2d0c2468934888b 0x5c22285fd0fca 0x1fe2011c5a50046))))) (q (q (q (q (w 0x1e2222c023091e 0x158406a8e490762 0x24d410a802d006a 0xb5c13382b70b42) (w 0x1c9c3fb8cd7189a 0x10ec47e8449088e 0x1fb400e87e90542 0x1fe42e785d7006e)) (q (w 0x24d222ec4450046 0x11144a3819b0156 0x6740da8b1a888b 0x117422281051462) (w 0x17642e7893f0fda 0x175c3f983c3006e 0x264400e87e90ff2 0x1ec0cb41b58046))) (q (q (w 0x28c45b3819d088b 0x12bc35b89050fda 0xdc2ec85cf127e 0x1fe42eb87f30786) (w 0x8c4c8801d0fd2 0x1fdc16b86fc88bb 0x10ec22484470e4e 0x743f48d4b08ba)) (q (w 0x6d60da80370fda 0x16841f68201184d 0x70416b8747056e 0x66439387f7033a) (w 0x10ec47e8449088e 0x24fc3fd87ed0542 0xf0c01b85d90b9e 0x1fa43fc85d70fe6)))) (q (q (q (w 0x4140118991003a 0x41c68343ed836a 0x24fc0da810507da 0x17642eb85cf0fe6) (w 0x1fb401187f91322 0x7600e87e9006e 0x54140831112fd 0xe9c06f81490466)) (q (w 0x122a011c18f0296 0x6a4427403789ae 0x6d610e8aee820f 0x6d41c683911a71) (w 0xce41bd41b58426 0x99c0da8c568467 0x2e1c1498d388623 0xcf219cc31d0562))) (q (q (w 0x251467d43ed9b26 0x2c3c675445d90ea 0x1a144a68b7a8917 0x2ac3cb81a7074a) (w 0xdc466482b900f6 0xb4c39c848b06fa 0x33aa22ec45d0576 0x97415882970ae2)) (q (w 0x1784420845d1a72 0x6d42ed85df1356 0xc4417d86cf05ea 0xcf419c83ec852f) (w 0xd7a0dac1b5052e 0x6d60da829784d2 0x24aa011c0230745 0x223c1d14311898a)))))) (q (q (q (q (q (w 0x1e5c0d388f48673 0x25415d80a50e72 0xae41588e2900f6 0x4141be837b066e) (w 0x25614b8377036a 0xb7a0dac3491021 0x1dea14bc1ef03da 0x109c55242df8342)) (q (w 0x1c5219bc7f90f32 0x2b921afcaf904da 0x33340f143ed89ea 0x18c4ea445d8826) (w 0x17fc401445d88ba 0x7cc2c189628917 0xf4e1e9853c89eb 0x1aa288c2d51659))) (q (q (w 0x188467c406b959a 0x14f614e860a8a73 0x18941d2836711a9 0xda44c94543913e) (w 0xf941d2454b91d6 0x152c1b3836f07cb 0x17403c436f811e 0x17602480d901b6)) (q (w 0xd14042897d0315 0x10c41b4838106fe 0x192c4a683a5074e 0x163c37b86ed113e) (w 0x152e161836e8703 0x10e22a8cd090b1d 0x129c55a45618e02 0x101c72a88708acb)))) (q (q (q (w 0x12b22b3c8610776 0x301c08585699282 0x39e432345a38eb6 0x7243ad810b1c6e) (w 0x109c39d829900fe 0x102c51745af8632 0x18241c988711382 0x1fc2a845c1893e)) (q (w 0x1f845e0873b059a 0xe544078da10a96 0xd2c3a285730ada 0x21d421386050c12) (w 0x111c20588331382 0x270420588751066 0xd2c438454b893e 0x214424486cb0a96))) (q (q (w 0x60a1a5c3190b82 0x17c43883930942 0x17e2b3834b0822 0x2f5c30682911a49) (w 0x15fc692434b8726 0x14e4645454b8c1a 0x2ac10a82b88a73 0x15cc2b685390fc2)) (q (w 0xe541cb8da10c0a 0x21d4419854b06fa 0xd2c43889c10816 0x214425084270d96) (w 0xedc73f83190b82 0x159c24f805f0f32 0x2f5c727405f90c2 0x56a02fc05f00ca))))) (q (q (q (q (w 0xaec1c0434b808e 0x1e6404787e1056a 0x2534218807b0336 0x12cc61c858b0dda) (w 0x47c2b9856d10ea 0x12d42e98991154e 0x217c41087c30bba 0x20cc18c880f084e)) (q (w 0x120c25388710816 0x35e44a785028703 0x6ec39d8d67180e 0x65403d8851037a) (w 0xc642138e5f1ce6 0x124407888431066 0x32b22a5c05f0766 0x1b0c19b85030baa))) (q (q (w 0x10c4356894d0c96 0x159e4288843084e 0x168c2e0c1c717a9 0x168e2138e6d10a2) (w 0x1cec2d7807f0acd 0x20cc20383190b46 0x124407680f11086 0x152c3cc805f0766)) (q (w 0x152e438840b0702 0x12cc43a877f023d 0x17c1d9854b0876 0x21c420588330632) (w 0x381c37e405f8702 0x324c223880d14e6 0xc6621d88711502 0x324c4068acd0a09)))) (q (q (q (w 0xc646c484490896 0xc6621d880710e2 0xc641c0c40b0ffd 0x23c218cc871080e) (w 0x270423c8bfd0396 0x102c40384070776 0x101c1dd849f10e2 0x11e22a5c80710e2)) (q (w 0x9244774479945e 0xd4c45945678dfa 0x34d22d1cd8d1ab2 0x2ae41d28d8d033a) (w 0x36bc2c786f7113e 0x127c30285f90ae6 0x20341be85051926 0x91415d88710ace))) (q (q (w 0x127469b8249048e 0x101c24e83ba8493 0x15422d7c80710e2 0x364086807b0586) (w 0xa643d380431782 0x15cc25084890ada 0x21c469b8567101a 0x1812021c05f0bfa)) (q (w 0x1ffc0218617893e 0xeec18c82490816 0x152c4038871080e 0x432021c05f0bfa) (w 0x15cc2b6853918d2 0x127c24486050f4e 0x14146498043033a 0x159c40682490b5e))))))) (q (q (q (q (q (q (w 0x101c1dd837d1a6e 0x102c3ff8319100e 0x17c2fe854b10e2 0x21c420383bb1536) (w 0x10e02f85fd100e 0x2032124c2150565 0x35344ff86a91562 0xace3ff87a5100a)) (q (w 0x1f9218cc1571b19 0x174c248454b8496 0x18861d980070b5f 0x1f941fa824b0631) (w 0x1aa403d8ce102f2 0xb4c6fe880d088e 0x3c40768299009a 0xacc086862103da))) (q (q (w 0xec40b48aa70ab6 0x1ffc69b837d0766 0x6a40c288710816 0x17f40218a131926) (w 0x33842a5404d80be 0xa662ea87e482f3 0x137467142b38496 0x3c41598d8d009e)) (q (w 0x5dc553862103da 0xecc1d88807009a 0x17f469b837d0086 0x3b40ad404d80be) (w 0xd6c2e9849101e2 0xecc1d8804f09ba 0xbc465f818e82ef 0xd1c34289cd0c86)))) (q (q (q (w 0x68c2fe8c8d0212 0x5dc6c682990567 0x1e943fe8807154e 0x22d2178c3b30bfa) (w 0x36346ac8ab91206 0xbc402643199b5e 0x34dc1be804302d2 0x17f4438840b0ffe)) (q (w 0x5dc553404d80be 0x16ba178c3b3100e 0x2e4c511454b8766 0x6f464983c31bfa) (w 0x1f941378571055a 0x19dc0ca8e731012 0x17cc2e885d50f5a 0x152c24680f1132a))) (q (q (w 0xecc3a28605154e 0x3634438840b0ffe 0x34dc0268bdd05e2 0x13602f85fd0086) (w 0x1ffc0e384470b45 0x60c0bf840b00ee 0x2f740d48daf10e2 0x13430541c79a4a)) (q (w 0x71e1d881c6809b 0x2032137c1c91425 0x17c2fe8577038e 0x180c2e683250b72) (w 0x21c41d98745009a 0x1dc0c141c78086 0x71c6498a130396 0x1d141d885cd064a))))) (q (q (q (q (w 0x180c43880430766 0x1c943f24077809a 0x6fc2ea87ff17ba 0x201c50984e70506) (w 0x174440441838762 0x174c4ca8a670786 0x21c42bb880d088e 0x102c3ff8d8d0bfa)) (q (w 0x180c03b81831926 0x1342bb880d0086 0x60e02f85fd10e2 0x60c5ee81011a49) (w 0x10c1d987450762 0x1724026860310e2 0x17246d0817700ee 0x10c3a2880700ee))) (q (q (w 0x1de02f85fd10e2 0x278440441018c12 0x286c29f8541077a 0x38c20c1c44715ba) (w 0xec5e0859708fe 0x4c41e885dd0562 0x32b424687a7042a 0x14e40868183096e)) (q (w 0x15b42b58daf0ffe 0x324c0d481770816 0xdf469b804f04de 0x15cc02188070202) (w 0x21c40268577101a 0x13ea027c05f0bfa 0x1b9418c8983082e 0x17f43fe88051ab2)))) (q (q (q (w 0xd4c1d18689114a 0x60e6c681a31b5e 0x362428282cd16b1 0x324c50981cb09ae) (w 0xe8c34589670306 0x5a42e98daf06a6 0x60e6c681a307b2 0x338451482b30fc9)) (q (w 0x3534342810d0c86 0x1ff447a83a500f6 0x1ffc0d181850f4a 0x32fc0bc41c78bfa) (w 0x5e63d287fd00f6 0x1a146d78c8d0531 0x5e40c786430cbe 0x4345df81ed01ba))) (q (q (w 0x36240e382bb0586 0x102c2b687ff1c7a 0x68c0c1899518e6 0x10c0b4837d1a6e) (w 0x1342bb880d0ae6 0x61402f85fd10e2 0x1dc304804f1b1a 0x1de0df8a12809f)) (q (w 0x1ec6c482cd0aa1 0x2f220bcc9d5013e 0x64c6d783a10692 0x1bdc03d8177113e) (w 0x33e42a8819d1b8e 0x5e408682c30a72 0x34dc03b8c93088e 0x15b43ff810106fa)))))) (q (q (q (q (q (w 0x20340278bdd0816 0x10c02685730aee 0x21c402f85fd100e 0x2f2c5a086cc8087) (w 0x2dca026c08f0586 0x1ab4218404f868e 0x20843e1808f1682 0x26d202fc42710be)) (q (w 0x7d444440778692 0x150450a410183f2 0x60e1618bf282f3 0x140c1ef82650031) (w 0xaa421980bf0a02 0x22b44a6862f1202 0x1124342868b0d1a 0x138c2748a568033))) (q (q (w 0x9961368376838f 0xa12137c5a91185 0xd645ef85c90afa 0xa161a383308507) (w 0x1bdc2c842998212 0xbc60d38e3c8567 0xac418cc2d10e45 0x1c82192c2f516be)) (q (w 0x38ba1acc79716d2 0x1e320d2c3c3034a 0xef66a987510346 0x135e54181cb1799) (w 0xa3e06a828f04e1 0x31fa274c2c30f2d 0x1e4a2a5ccdd12a6 0x30dc427456b811e)))) (q (q (q (w 0x9a42b8457d9726 0x168e22584328b2f 0x12ba2a6c3e30a99 0x188626085af821e) (w 0x1d5a232c4650a11 0x6840d587951866 0x151456a4627833a 0x23622a2c3bb09ce)) (q (w 0x127c524462b9152 0xc8c1ba46378806 0xc8e24f85cd138e 0x127e570849f15a9) (w 0x2b52191c32310e1 0x171c22d842b1596 0xc8c2e985f30be2 0x2e1c6048abc8647))) (q (q (w 0x2b5424e8be7047e 0x16843e686050ba6 0x116a31cc55705aa 0x18e421589a3093a) (w 0x2df416a85570b42 0x21c442c86ab0f3a 0x10dc15b463f8646 0xb542218033042e)) (q (w 0x10de0578d7c8067 0x84c15182b7000e 0x144c01985e311ce 0x2bc25c444385aa) (w 0x19365a186cb0826 0x193424680330bc5 0x2c24232464d8a26 0x2c9442880b113da))))) (q (q (q (q (w 0x84c2218413056e 0x216432685e111ce 0xe4c31f8ae110f2 0x18241c88b7d05aa) (w 0x1822221c8710646 0x21c4221838d0646 0x1c0028d7c8647 0xeec24e8d708887)) (q (w 0x4bc128855908cb 0x30f22acc357008a 0x1cec2348cfd013a 0x17bc387889f12d6) (w 0x3292127c53f049e 0x168463e88510876 0x22041a9824f1302 0x222422184030ab2))) (q (q (w 0x178427a83ed1cc2 0xc8c08688590bbe 0x2222127c5e510e2 0x93c27a82191cc2) (w 0x21c419185e50bbe 0x2b8410c8558849f 0x1314730875b1112 0x93c2ef899109ea)) (q (w 0x21c4193832310b2 0x1ab2127c5d510f2 0x1cec5b382c11682 0x734673843b181a) (w 0x141c4f685050eb6 0x20843e184b7098a 0x2f94191810d10be 0x2d043568b6687db)))) (q (q (q (w 0xb0403e8ce70876 0x1ac439d89ed0a0a 0x20843e188591656 0x110e191810d10be) (w 0x339c206888303d9 0xfb4221888116da 0x340c191810d17ca 0x1b2a1f6c8710bbe)) (q (w 0xfb43de833b027a 0x21447308ae11112 0x177c151899109ea 0x175443c8427049e) (w 0x93e1918871064e 0x1ee41f6c31b0605 0x15663de896900ca 0x93e12788710646))) (q (q (w 0xaec213804f0ff1 0xf0c188463f849e 0x17544c88d0310f2 0x23c31f83270bbe) (w 0xc461918427021a 0x264443c810b1c8d 0x109c31f83270baa 0x172a31fc24f0576)) (q (w 0x82468183cd0ba2 0xe3408087f90d22 0xb6c21c8d8316fa 0x1cec234840d05b2) (w 0x339c31f807b00fa 0xaec08688710622 0x3452188c323049e 0xf2c6818d0f0412))))))))) (q (q (q (q (q (q (q (q (w 0x21e42e58349079a 0x21c41c68323021a 0xf3426e845a879b 0x2df420181010ff2) (w 0xb6c42884391b06 0x2cac234840d05b2 0x23c03e8ce70e76 0x434438885900f6)) (q (w 0x1d6c191824f0576 0x100c26e43cd8622 0x11a642c8ce708b6 0x824648811b1315) (w 0x43423485d11a06 0xc8c12782bb084e 0x172e3fc83110eb6 0x22b4154820912f1))) (q (q (w 0xe9c4af86850236 0xaec213810d0692 0x1fe41e68323049e 0x12921e6c5cb10f2) (w 0x914003812f03a6 0x40415182db048e 0x110c73088511112 0x340c43c8ae11652)) (q (w 0x17542f0899115ca 0x1d6c1e683270bbe 0x109c43881850622 0x2d1a080c323049e) (w 0xb6c12381950a0a 0x222419a833b0a36 0x3984572849d0c0a 0x1ef456384a113ba)))) (q (q (q (w 0x1e642ac8b290bc2 0xc8c12788710202 0x74e4fd8be88203 0x2582123cae112e5) (w 0x12fc45b424f8586 0x307c30183728623 0xec45248aa7166a 0x2e2c2c343238766)) (q (w 0x262c19143cd983e 0xc9c4388101000e 0xc8c25384908647 0x1242191c3b3000e) (w 0x1fe42f083b3000e 0x7e418143238646 0x1c00287b904e2 0x1c4ee86048887))) (q (q (w 0xf364388101079a 0x1c1e683b70921 0x1c2218968879b 0x31742e985cc8887) (w 0x181400383b7166a 0x25cc43883cd0842 0xf3642c8323079a 0x216408086370775)) (q (w 0xf32191c3230806 0x1c0028d7d0bc2 0x23c0c143238646 0xf3644186ca8307) (w 0x4042048b2f1491 0xf3442c8d1903ea 0xf3643883230542 0x194524851906f5))))) (q (q (q (q (w 0x17541e644a58812 0x14661c88b7c879b 0x1ef22e5cb5111b1 0x317443846378542) (w 0x21c400583ed1766 0x1ef443843cd879a 0xa8419183cd0d96 0xdec204845c879b)) (q (w 0x2c5a182671a32 0x21c41e6810d10b2 0x227c230873a88bb 0x10bc60386ad19ca) (w 0x12cc28283c3126e 0x107c2e885f31a06 0x40443a8ce70826 0x343c07680f1084e))) (q (q (w 0xe445be837d091a 0x317424485cd06ea 0xc8c22e86cb01e6 0x1924646446190e2) (w 0x5dc428888110fa 0x25241dd854517ca 0x17543fc84610806 0x3c424488590b9a)) (q (w 0x2df41be848d1a1e 0x3cc1ba839118ba 0xf34086845d0d96 0x1812191c8710646) (w 0xc8c1e6ca490842 0x1b8c21741018202 0x140c2c8849509f2 0x1b3435684471796)))) (q (q (q (w 0x2acc5ff43238dee 0x141421d858f0ae6 0x13ac56b888088bb 0xc8c426845d096e) (w 0x17ec43883930eea 0x1aec21584a70202 0x1512191c5e50dee 0x304a22ec60b0842)) (q (w 0x171c22e884d088e 0x216443783230c12 0x1bdc25381010bf6 0x16042e38ad48647) (w 0x10ac253860b0c12 0x112466a873688c3 0x107c2cd44b38876 0x261c2e3860315aa))) (q (q (w 0x15162ab84b7180a 0x11842a284b30a05 0x129c08085fb09fa 0x11862ab86cd0856) (w 0x17442c98b671a05 0x216421d846b09ce 0x11ac715850488d7 0x8a41918461109a)) (q (w 0x4042fd885918c2 0x1172191c6ad030a 0x21ba22ec6090b8e 0x182c2b9858314a2) (w 0x21641c8845d109a 0x129c08085fb10e2 0x1aac191445d8dee 0x1682191c87108ba)))))) (q (q (q (q (q (w 0x127c437445d85ae 0x10842c34461888e 0x129c304860b093e 0xe34583446b8856) (w 0x33b46be44b390e2 0x10cc08c83df00da 0x38dc05f80bd01c6 0x11dc39b8a7500fe)) (q (w 0x122424e85050876 0x18142108ad51492 0x17ec40e87bb10ae 0x1b621584a70202) (w 0x342c4eb842d0955 0x290425f850309fe 0x18bc259806d109a 0x1dd4342868b0c86))) (q (q (w 0x21c41be8393074a 0x1ab440e87bb10ae 0xc8c43986cd0d76 0x2c1a036c1010bf6) (w 0x1b4304846b03f2 0x23c5a0406d8646 0x177c5628d02817f 0x1fd425f86c3125a)) (q (w 0x4042fd88730692 0xc8e036889f074e 0xc8c28184610c11 0xdf421584a7097e) (w 0x1b444f8873074a 0x37b2191c1010bf6 0x21bc2258a7500fe 0x72424f87370eea)))) (q (q (q (w 0x21343048b2b0a2a 0x21cc1a987570646 0x129c08085fb10b2 0xe9c319864b0856) (w 0x1b444f83a506fa 0x4640b6805480db 0x1fc71b80bd01c6 0x1744681405594ea)) (q (w 0x191c4828b6701c7 0x25c39b4119954a 0x25e16182c110de 0x21c2191c00b1105) (w 0x2b40cd43df8676 0x96c13e80ba885b 0x184c00186290cc6 0x190c317818d02c6))) (q (q (w 0x44c08586850d16 0xb0434083a51326 0xd8403d809d0e6e 0x1dd41be881d0f76) (w 0xe4463082290726 0x21c41c681010bf6 0xf3c23240038026 0x2ee20180450076)) (q (w 0xe8c342892d0ec5 0xc05d888106a6 0xf7c6be842d17ca 0x1754439837d10b2) (w 0x17847308d0f021a 0x318419181ed0432 0xe3408085fb0722 0x189c3ba400390e2))))) (q (q (q (q (w 0x21c408085fb0726 0xb0423b87368177 0x2f9424e806d0a0a 0x21340cd84a515aa) (w 0x18c19d840919ce 0xc002840d0546 0x177c6878e610176 0x175443983910bc2)) (q (w 0x21c408681010bf6 0xc73083348007 0x492001c8710722 0x2ee46be406d85f6) (w 0x7b4097833d06e2 0x1b6109835700da 0x84c036826718ad 0x17ec1c88c610006))) (q (q (w 0x1784438838d0202 0x177c6828ce680db 0x1d8c0828be51292 0x1a1449684ab095a) (w 0x22046cd83530746 0x2ec2f08d0f00da 0x17ec2ea887306fa 0x377a001c0030202)) (q (w 0x1414417845b0806 0x1b41e180e280db 0x12c443984b7180a 0x334c087826f095a) (w 0x24b40a188591a1e 0x1fd41a383a30d0a 0xe4c3ba81ab0006 0x21c41be81010bf6)))) (q (q (q (w 0x21ba071c5d30177 0x12dc2a0884d17d2 0x24642f58985041e 0x120c30985a90cb6) (w 0x58c0b089cd003e 0xa641258109031e 0x123418184d117ca 0xa8405d80e310e6)) (q (w 0x8a440e87bb10b2 0x190c1c6839118c2 0x1a244528685122e 0xc3fa83470746) (w 0x17ec1c987750356 0x1564438837d0202 0x31c200fc8710006 0x2ee22187bd1766))) (q (q (w 0x38e4388003071a 0x70c6738d791099 0x6544a4807b0e6e 0x2534082819b1ba2) (w 0xe8c2d48685139a 0x7c3ab837d1232 0xc3fa834901c6 0x2132092c1010bf6)) (q (w 0x4be0ce81b10a2a 0x29542c3848303a5 0x74e1c884db0c0a 0x186c07c806902e9) (w 0x342c31a861d1896 0x213445a84ff07c6 0x46c2f7801703a6 0x229448081170222))))))) (q (q (q (q (q (q (w 0x1a345f289cd0c82 0x16f42dd86870d12 0xe8c09285b90b52 0x21cc1a4812f1232) (w 0x20743dd885710b2 0x8a41c9877506fa 0x21c41c6839118c2 0x7c3ab80030fea)) (q (w 0x339a034c1010bf6 0x118c05140f9958a 0x100c2c38079137e 0x1cdc5a1804901f2) (w 0x24b41d282bb059a 0xdf436686c3113e 0xe341c88c610726 0x1a42e98d0f0006))) (q (q (w 0x2164438801f0eae 0x3e608085fb10de 0x12420680790145 0x1cdc417840305a6) (w 0x140c50c8c1b0876 0xe44630886f01f2 0xe4c3ba81b1071a 0x4042fd801f0eae)) (q (w 0x1a42e88d0310e2 0x10ac301863880f3 0x155c16a84690b3a 0xe341c88c6100f2) (w 0x17ec00f875710e2 0x1e607180690202 0x10ac1e1807f0c3d 0x174c687806d0236)))) (q (q (q (w 0x6740e1843b17ca 0x141c28287371a06 0x21342758b2b0ba2 0x1fd442c806900f2) (w 0x17ec00f87570006 0xf0c73a40698202 0xecc1238bfc80db 0x5c0e985d30b9a)) (q (w 0xe3442c842b00da 0x1d5c00187f510e2 0x141408085fb003e 0x5e203cc069096e) (w 0x26fc16688730692 0x116422f886f0b0e 0x10ec03c882f13da 0x21c41c888590a0a))) (q (q (w 0x1a425b80030fea 0x1e608085fb0e6e 0x342c34e844f0a01 0x1a3432189010512) (w 0x132426383a30d0a 0x112408c40a38692 0x23d4166886f08d2 0x21cc2e98d0f0236)) (q (w 0x1cdc03c884d0146 0xdf440e87bb10ae 0x1fd443883930eea 0x17ec00f87570006) (w 0x168203cc0690202 0x11341ea40a38aae 0x10ec051886f1522 0x28e40e87bb10ae))))) (q (q (q (q (w 0x342c22d8a9110dd 0xd0405185010232 0x190c34286c30746 0x12f408d8aa511ea) (w 0x1eec42b85d31a1e 0xe44630837d103a 0x21c41c98775071a 0x1a425b80030fea)) (q (w 0x28e08085fb109a 0x20bc43783cb05f9 0x10f422683bb0876 0x1a742418501082a) (w 0x190c48082891a16 0xe8c00b86850d1a 0xd2425f84c9098e 0x216442680a310e6))) (q (q (w 0xdf440e87bb10ae 0xc3fa83930eea 0x31841698069096e 0xe3408085fb0722) (w 0x1d5c42c8b2b10e2 0x28e08085fb003e 0x343c437811b1c75 0xdf428985dd0066)) (q (w 0x1fd41c6839118c2 0x17ec39b88710006 0x28c03c8d030202 0x21cc25f8d0e8067) (w 0x4042fd85d10bba 0x268c524407980d2 0x178c24185610b9a 0x5dc4df40a38806)))) (q (q (q (w 0x1e4051845b0b0e 0x318442c882f0806 0x1d5c001838d0722 0x12dc08085fb003e) (w 0x339203cc87100d2 0x2d0c2488aed01da 0xb4c12885f90b8e 0x174c608835b0092)) (q (w 0xc1c6839118c2 0x1a425b801f0eae 0x1e403f873710e2 0x4042fd803300f6) (w 0x111c34b8bca8147 0x21bc57e824681c7 0x259c4808c1101c6 0xe8c00b868b0d1a))) (q (q (w 0xd2425f84c9098e 0x216468180a310e6 0x1fd41be881d10ae 0x1cdc16980690006) (w 0xcc03d807900fe 0x4042fd839118c2 0xb4c0658871071a 0x318403c807f0e6e)) (q (w 0xe3408085fb0722 0x1e6019807b10e2 0x117c5248955165d 0x1fc41789ed08b2) (w 0x21342828b2b0e6e 0xe3442c803300f2 0x4042fd801f0eae 0xce4388069096e)))))) (q (q (q (q (q (w 0x66c588812903d9 0x2d9c1668aaa80f3 0x174472c8d0310de 0x21c41c6839118c2) (w 0x343c67381010bf6 0x21cc1ad815b007a 0x343c22482ad097e 0x1234244884d06f6)) (q (w 0x3c444380ed01e6 0x27c37d8ce70e6e 0x1e403d80ab0162 0x31840198be51686) (w 0x1d5c001838d0722 0x12dc08085fb003e 0x1cda019c87100d2 0x6c40d6884d1656))) (q (q (w 0xc05d403d8eea 0x7c3ab803d0066 0x17ec4388393071a 0x652001c8590202) (w 0x66a00fc12d0382 0xdd2019c0ab0272 0x12e201ec8710006 0x9c457185e1086e)) (q (w 0x21641bb8d810522 0xbd4305800505f6 0x1a62ea800310e2 0x229403cca450bd9) (w 0x2ee16686ee8147 0x21c461780690079 0x1040e8403d8006 0x29d2034c0d701aa)))) (q (q (q (w 0x277a065c2cd14fe 0x3cc1f6409d813a 0xf4001887106ea 0xf604483748007) (w 0x200206acaeb0d09 0x70c28340d79b6a 0x244425f80d681c7 0x1ff40b340d78bca)) (q (w 0x15c00a816b0f4a 0x37c0a5814906d2 0x192c31e83a3031e 0x289425686bb113e) (w 0x25a00ac10b0346 0x122a04bc2c31aba 0x1cda06fcde90352 0x10d2076c7290bfe))) (q (q (w 0x3e625586b7120a 0x15a2080c5831abd 0x4665028db701ae 0xa092c5db0005) (w 0x2cbc302412f890e 0x4bc1dd842513a2 0x139a0b5c9231426 0x141c491816b1bb6)) (q (w 0x173c001416b8006 0x7460dc80ec82f3 0x248c52481d3899e 0x3a46c74213884a) (w 0x6740c0896f036e 0x180c0e98587053a 0xfd41fc82130b8a 0x36dc00184250776))))) (q (q (q (q (w 0x25c08640e99246 0x12b40828dd1099e 0x227c49683a10576 0x363c076870f0e0a) (w 0xd240db81b90bda 0x5c25f80df1a92 0xc1dd83f70bb2 0xdf44918db71a96)) (q (w 0x107c30285b90c16 0x5e40978d4701d2 0x25e0ce816b024a 0x3a63b385ff0ee9) (w 0x1cc03787d90825 0x264049829683a7 0x36c06982d305b6 0x348c6a0804903a6))) (q (q (w 0x67406f8d491a42 0x3a4001848f09fa 0x363a06fc1d10362 0x36da06fc0df036e) (w 0x67404b80df0a12 0xbc4e481e0812f 0xdec0ca819700c2 0x23c2030c19d1bf2)) (q (w 0x67403080df9246 0x13a030c09711ee 0x14944fc404f8346 0x7460ce8cda812f) (w 0x1382109c1f7169d 0x68471f42478772 0x93628e824c84a3 0xa0a0bbc1f702ed)))) (q (q (q (w 0x13ac0e3427183fa 0x9f61d98478838f 0x32a141c00b06bd 0x6a402640cb8896) (w 0x660408018809b 0xa8a148c2690569 0x69c70e42978bca 0xde26c80368533)) (q (w 0x32a13ec3b704f9 0x6bc00c40cb834e 0x1f416083e48033 0xa762ec8016835f) (w 0x39d2151c5d70005 0xe8a17ec3c300fe 0x4a45d1432381aa 0x181428d8504866b))) (q (q (w 0xadc19184b717f6 0x2bc41be84a700c2 0xc2d88375024a 0x173c0cd8035020a) (w 0x494253813f0006 0x4fe0cd80f10336 0x2ac15bc48f03c1 0xdec1338003027e)) (q (w 0x126c07082f2827f 0x26940a4832f0616 0x18f4262810f069a 0x24b438286bb0cfe) (w 0xdec1c880c281c3 0x129c092813f06ea 0x4fe2eb884a8187 0x1961bd80650f71)))))))) (q (q (q (q (w 0x1941338335056d 0x196061800306f6 0x40c0ad84b700f1 0x108a03cc129000e) (w 0x30e0dd818103a6 0x104a03cc1f300f2 0x57447880ad159e 0x1e41cc81bb0326)) (q (w 0x9141d38689114a 0x351c09480050576 0x3b203cc1f703e6 0x36dc06b8d431752) (w 0x240447880ad0132 0xe8c0dd868d0326 0x7cc094837d0732 0x7cc06141d383ee))) (q (q (w 0x350c4808ba88187 0xec4db80ad0d1a 0x13bc02e83ef01da 0x4a42848db7159e) (w 0x2e0408681f31a8e 0x17625b8bb7047e 0x1740b583f509dd 0x4946a5806102ae)) (q (w 0x92202ec12f0252 0x28c34440ad8156 0x3b4056810d136e 0x1740e181c101ae) (w 0x1e40e980c30206 0x1403081f304e6 0x351c1a4812f000e 0x40202ec1251a96)))) (q (w 0x2b3c48080751432 0x40c4db815b0d1a 0x6ec6db80d701da 0x1c00281c30382) (w 0x1d61508d470252 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1982698),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,6862585160019675963417),(11,14362787926),(12,53337301812014360908795231627752177681),(13,68915745429563624255717533),(14,100067303481398),(15,118208171548817),(16,100957333674372041076760648),(17,29233222134314316329596796922178171858345584148490),(18,1801504180029521972),(25,100617059295367),(27,129207717535959),(30,1089974476467519668),(31,12987016787981905428497),(33,133053390495882),(38,2292159902540341516345996864667679),(39,247724369865023502),(40,14508844018487257410486286),(42,26127374787068447398556334898398461925613466017809),(46,337598992245343887829251363860113446207623),(47,73144218304665274968039455),(48,15704932385),(50,1053945129088573527),(51,16616688715103144019930474951534026758),(52,4543774787472882829970784222544007),(53,9187564045425471750222),(54,31133049944360135990435854),(58,835854619445970992084088886204501383261413937134453859617884351094816),(59,4464359791308229099552),(68,133053122248883),(74,1080966727188471920),(75,9150670557827942711496),(78,1085481323139833991),(83,113810192195723),(84,932341341543014539),(91,9150666050926625734753),(93,36574286196933771584536593),(95,8782530970267750493429418411950111),(101,4169450592850904563729),(102,299615645461932311582263738393),(103,1013409982388084790),(104,34155069241904340769439775),(106,176477522550806),(107,8634085150472828559449),(111,1843360),(112,849263441162063704976221536281),(113,123709554942105),(114,1085496717980688559),(116,128655343976476),(117,116560246309013),(118,128655343878160),(119,14362001441),(124,396364601266585614),(131,1080987063387693087),(134,1425454),(140,579423646127500587490775138326),(143,1117025764670005460),(144,931042139757982528365619109949),(146,1917111),(151,1917141),(153,968374536943952011),(158,10671538315),(159,133605695996000),(160,8486322025807343861928),(162,123708548259985),(166,4169211884478937686041),(167,11806974655902626807840),(168,136905507078378),(169,130873119303291546473119766),(172,8892389093356768428188),(175,129205167054899),(179,163425615864559321056148537350),(181,128657961656480),(185,13097638680886774136866),(187,1121529361612480665),(188,2040042),(190,720662262310920332),(193,56523849616824346274431007),(207,2213875031461811429401),(210,255044967790932804961032200217),(215,2213820975621899239441),(218,1116994966062047287),(227,8929282602947281887385),(232,8302003194510827520033),(239,6899870507521614692486),(240,94018043199622),(241,98416089710726),(242,124806650757288),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,194621209395299),(262,86871888371745),(263,10847144907794660253702),(264,10847144912192706764806),(265,8892389113149722820777),(273,1035927981531660455),(274,34155991763778153507848224),(275,1035927981128999046),(279,932325396946477086),(281,102816619511975),(283,134156526633167),(285,136905037275306),(288,1360149213027319846),(289,136903694860366),(291,9150670557277851328681),(293,270246216292581401),(294,277330306866150144393750085666),(295,34153888569210582989979662),(296,2176931990524217401358),(298,132506251952273),(299,132506251944081),(300,74962367019219700424507592),(301,10994736881380184383498),(303,8892118868581690892434),(304,129207784300717),(306,129205234262155),(311,4464630027627306311705),(312,9187537022175688433817),(314,8929151952371149299727),(318,8855410050012112601245),(321,1090000314990772363),(322,1396146123604959254),(324,8296213649545309759541139105619982),(327,4746598883509989897574609851596936),(328,1058448728581857422),(331,1035928528602734689),(332,4169319975817327067153),(334,16308944982),(335,111526358554691710335696904),(337,1917159),(338,123709018054809),(345,1945617168411000880),(367,1116978477548183583),(368,131953275027600),(369,6789194545579405934697),(375,16712097980),(376,4169319978016350322705),(382,31133049944360135990435857),(384,837769598330101906),(385,1089971177462849682),(387,1085492869622636697),(391,7626485626920758319577906935300162),(392,113643491678320666228826199),(394,57128644883333045166456966),(396,72846193157825370428661928),(397,1482931),(402,596756014607177867081553363110),(409,133053121257526),(411,86447125146319662665621518),(412,2213861508018545573910),(417,123617129618052973334986786),(421,65289410679054060817121415),(428,911196410293036462894704099358),(439,2914851302415557459999),(448,129205099151418),(452,247606446115881701997610811420),(463,16309199036),(468,8965937322789081505846),(471,14794739153262386675778),(478,123155906756641),(482,1085496718115086543),(483,103375185313602399407554632),(484,1540278906014588953),(486,16376529130),(489,8560329705973458714759),(491,6715128301021855014966),(496,931005871429744064899861381174),(504,117570471175457090184601610),(505,7416487435122425118868),(509,123314603015258981840576578),(510,1292566082095407129),(519,8670811988390866665606),(526,227054520492102),(531,16241279009),(532,151046518514938761147261861910),(534,113810125013127),(543,8892393622245163237532),(546,10738720783),(554,2028478670243140771177216585777168),(558,1085495067505189009),(566,1026944424327389329),(567,6899902034916955766923),(570,9187564045975227605137),(575,1080987069898670224),(576,1008923428546789520),(585,123155504037921),(587,113652751966364216383176756),(593,15839469781),(604,1085463728806281351),(614,8597218666330316988586),(615,1085492868750647441),(617,1121521666105204940),(619,1121521666641600657),(622,1121521666105114777),(626,184174036697110),(627,1121521666642092236),(628,1080950775276232734),(632,1117015867454570648),(634,1117025214175510701),(637,30226576963107594317611036),(645,123707273248822),(646,18777373921608059924081185396179214370),(648,1085494515534741673),(650,9150675057029187633305),(651,1859799),(652,8929075414821414174834),(657,8412557571359201657000),(659,4169216388078565064718),(660,1080977165501472815),(664,102266796138550),(668,34156139337725794039750688),(669,3023207),(670,12617883789),(673,130870020268305410135810080),(675,963870386419859479),(677,2914900841460696080406),(678,297137347494756763937762803746),(679,1085497268072161425),(680,4169450593403881783310),(686,1117024664621465768),(687,1080992019110232232),(690,968336594128019479),(691,132506923434153),(693,8486213898727913283599),(698,32947139713123221101887532),(700,15772115117),(701,1085496717980688557),(702,1080987069696835665),(707,1080994218401956012),(715,1062978719843836079),(721,12322933991431280402446),(723,1035914782559707169),(727,12617969311017995788313),(735,1675403390463148084),(736,65289410557456870878118033),(741,34154220687175000105730080),(742,1117027414004367540),(756,206716307021912),(763,1121528812930728141),(768,224308023345210),(775,14351864145614343323654),(776,1860017436120989718),(777,14499438098204019736582),(778,14315123789751604543522),(779,1933525),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(784,12618009843414642122777),(785,3514655),(786,3547439),(789,36574286196931569406828576),(791,3481873),(792,3514641),(793,3547409),(795,128655411011631),(797,3514649),(800,3416349),(801,3383583),(805,3547423),(808,14794739135668052885538),(809,14499591248083033849922),(810,219909976834106),(811,87971601784979),(812,3186983),(815,1292599619347546137),(816,3186987),(819,2213825487468602114080),(821,3481903),(823,34155991687194967395319822),(825,282270278373146871828672757766),(826,11142342353119804121105),(827,10671513742),(828,170978085109792),(831,3547447),(833,80273610948675),(839,2066251526631850197006),(841,136355684122841),(842,3187015),(843,500915750973232424705161973518060919259202),(844,3219829),(845,14942313105852063088706),(846,15052993570294320398402),(847,5829828728713110102049),(850,3023183),(852,2951834853758357159950),(853,16711639221),(856,1026944424662892697),(857,1117015865104793657),(858,16174653597),(860,3514711),(863,1085481323139948679),(864,1035908187906162790),(868,3023201),(869,1089951383434608754),(871,1080944184179867760),(873,1058448729051619475),(874,299615645646426784365235789894),(875,3449191),(876,31435871654542306642878486),(880,968361891486376071),(885,702641815480746012),(888,34155991682695765881520145),(889,1116972981198831736),(892,3383667),(893,1053922586415644778),(894,132506923434160),(897,4316799350066922192914),(899,36574286124867380446691360),(900,1080963428250878096),(904,1089975025887764626),(905,122408203798455938494070850),(907,819754099772031030),(909,87421711753366),(913,1026919683100868776),(929,684627416971264024),(930,15772000413),(937,810742502202212376),(944,1441184320109936669),(945,1540297598852915225),(960,11843318655411645177888),(975,927821796849270862),(977,55012028466725677159202870),(979,837749804301860922),(980,7896026202252887867535),(982,2040035),(984,14315123807345938333762),(986,1008886590141939808),(992,238048294338592),(994,4169450593402606714912),(998,16376537293),(1000,1657386792527724561),(1003,132503769030773),(1004,113810125070481),(1005,1058471270986408136),(1006,34155991763778151293124625),(1007,851282596570955932),(1024,9150593984536695742522),(1029,15704998003),(1045,1288077324264357913),(1060,1008905284121591904),(1070,6973693518111768363158),(1086,1540284404713578521),(1087,1504264404458922054),(1090,125358889926865),(1093,3383655),(1094,2629919),(1097,31435871654537908059422734),(1098,9150621011627119288416),(1099,9150621011629736509529),(1100,69518842983037269615321177),(1101,1876156),(1102,9150666047626010296409),(1103,3547457),(1104,2941215),(1106,3449209),(1107,3088705),(1109,1026940026482163865),(1110,3383599),(1112,299615645461932312132019552281),(1113,36574286124865180886564896),(1115,13872496542763753201752),(1116,29319698112917294823981078),(1117,36573843362457421347078166),(1118,36573843430029008950460454),(1119,102815075917981),(1120,8855148803293056737310),(1122,1855617744771940408),(1123,3481959),(1124,8412692695292820635790),(1125,1508768004556062768),(1126,1026937277300465809),(1127,8929151952371149840465),(1128,269902968788123804504984715298),(1129,1058448728514674830),(1130,11142297321521979711530),(1131,4169450606595873783822),(1132,1441214006924009504),(1133,14206428078128464511811598),(1134,720663361822507143),(1135,123155906691105),(1136,124523824041332732282142752),(1137,1094477525801844870),(1138,1013406134097330321),(1140,1396182408629731366),(1141,14508844018487257410519054),(1142,16375980203),(1143,132506923630800),(1144,15302664352),(1146,2213825479221526577166),(1147,12550815901),(1148,1013428124329910414),(1152,3514721),(1153,2892097),(1154,3481935),(1155,3514703),(1156,1508731716511252494),(1157,3449143),(1158,29319845686869884500394006),(1159,1026944423991443609),(1160,14362820694),(1161,1657386792527921199),(1162,1026944424327389391),(1163,3383607),(1164,4464634531777025081376),(1165,2629943),(1166,2029358041783033077782),(1167,2810167),(1168,195611453197918226425913270294),(1169,229),(1170,14564360401),(1171,3449175),(1172,157785757630486),(1174,3383639),(1175,3088727),(1176,10588822942266880737311),(1177,1026944424595849423),(1178,819735405792378934),(1179,396364601333768262),(1180,3925084979188555473755063791684960530970443805),(1183,9150593984536427307062),(1185,3579082729847909646368),(1186,1058448728581857446),(1187,96217938968715),(1188,113811198828694),(1189,2213825487468333629454),(1190,3383631),(1192,34155733468823776454246414),(1195,2941271),(1196,100616052662419),(1197,1035930179346415677),(1198,1089973374874959933),(1199,2066251526631850164238),(1200,14508844000472858901004302),(1201,9150670557827942449320),(1203,3481969),(1204,1089973926376063122),(1205,1441182670238515217),(1206,118208171581593),(1208,833263249520951440),(1209,125358755643592),(1210,103366643761203),(1211,65289669010057027776749704),(1212,7651246166),(1213,16624574905800796888285198),(1220,16710942806),(1221,16711041110),(1222,136355750281302),(1223,8053997654),(1224,7651115062),(1225,2213825487468602064910),(1226,133055269781590),(1229,1855585862759677984),(1231,136349642858551),(1232,16175161557),(1234,13872496542762075086873),(1236,13208332681418425950255),(1237,16242229475),(1238,1998957),(1239,129207784259693),(1240,72846488503903778604712080),(1241,1445722004530806822),(1243,11806461172968749006865),(1244,13872496541113814548536),(1245,132506923581610),(1246,1933429),(1247,1121526064889823432),(1248,16376537323),(1249,16710811702),(1250,1859767),(1251,136355885252787),(1252,10738720915),(1253,1121528814138851528),(1254,2213861520664204410902),(1255,958573),(1256,1933493),(1257,103915594293390),(1258,96218677321870),(1259,8296213655892576140887563882962958),(1262,134706416500882),(1263,1085481323139809415),(1265,20106601897586841678289148997976522786),(1266,788222854663643278),(1267,1540205),(1268,892989),(1269,108207753244613107694452806),(1270,132506252411087),(1271,932333094467477639),(1272,1441254697041592352),(1273,131953073455153),(1274,131951059410991),(1277,1026944424662982860),(1278,851282596235452572),(1280,1292599619414851616),(1284,1058442130840871051),(1285,1085492869623087313),(1287,87971601719435),(1288,133603213631658),(1289,15101141152),(1290,4169432579003828797472),(1292,12987016787981636993041),(1293,3579064711052628901920),(1294,12986944727638752886809),(1295,2066283061725987340310),(1296,6715398548333900587023),(1297,3579060207452397428761),(1298,3247018787734728949782),(1301,16926990841650492131688462),(1302,132506923581613),(1305,34156139337730741036646417),(1307,2176968019871126495254),(1308,968361341327909006),(1309,26296202859679909463449626),(1310,13577312604388730871887),(1311,1094503914618151051),(1312,12987052816778052313120),(1313,113262180851790),(1315,1544765462204956694),(1316,134156526633164),(1317,1085496717980680366),(1318,4169450606599229530182),(1319,15101198369),(1321,10551929453568162258970),(1323,9150675060877680083144),(1324,133605965267144),(1325,289712427268365160154757873716),(1326,13208413754460270772294),(1327,16712098028),(1328,9150670557277784318166),(1329,14352192925980401221638),(1330,279798327746243231345021263889),(1332,11437373169657520209951),(1333,4464580488581496635424),(1334,16309387477),(1335,1504258906229702735),(1336,12322934004627232448591),(1337,16175161525),(1339,11806425144171730042905),(1340,136355281076403),(1342,4464580488581496438809),(1345,123708816728209),(1347,1445722007819452472),(1348,36574175471422334782791712),(1349,72846488431799447536992288),(1350,8929291613992276902034),(1352,15089945614031377539106),(1353,9039967512156099248160),(1354,1012731670370424786612371341344),(1355,11807033199947459985440),(1356,4169450606598088679494),(1357,1745084),(1358,1540279456911253529),(1359,1855549572836163616),(1360,123705729720470),(1361,1544801198547599392),(1362,10551929453568162258958),(1363,136355684122836),(1364,4464508430437434261526),(1366,87971601694743),(1371,132506923507913),(1373,132506990485680),(1376,4464634540573118103584),(1377,1085492869623087264),(1378,1540287703315832911),(1380,1085492869623111840),(1382,1085496718115152076),(1384,133603213525139),(1385,6973639401789924311054),(1388,123708950970513),(1389,16242041018),(1391,12987052816778589241376),(1392,136355684163789),(1395,824246703410585742),(1396,108211921663782136115421254),(1397,227055057428502),(1400,136351656902713),(1401,129205167079599),(1402,1445699466153213966),(1403,819740897712545809),(1407,14905419600110645796898),(1408,103916399665322),(1409,12550840490),(1413,15839223965),(1414,1040428282691068039),(1415,129205234262191),(1416,87421443268750),(1417,8486322025257252274310),(1418,16644972779),(1419,92918531612806),(1420,936862535235526815),(1422,16175161461),(1423,3579064711052628590606),(1427,36574175471422335722389542),(1428,1450157),(1429,125359426314385),(1430,1040428282691272873),(1431,16645005492),(1433,1616854393935208518),(1435,103366643679391),(1436,1117025214175502509),(1437,1008921229322158224),(1438,98416425255046),(1439,118208238706835),(1440,8782530966338077492384473463119886),(1441,1089973926376104075),(1442,788210208669253766),(1444,1441184319573041169),(1445,968361341193633816),(1446,11031603344631304355874),(1449,1657452763561164848),(1450,4169234402477342982158),(1451,6973085458485666381838),(1453,963870386017198219),(1454,8486511180284925698087),(1455,1085468127255675049),(1456,10671538191),(1457,129207784546474),(1458,927828394320977935),(1459,12322888959833724805134),(1460,13577312602188029493265),(1461,4169401058206027087886),(1463,1540279456911253535),(1466,26296202859679909463449614),(1467,1504264404458921998),(1468,1504258906229694478),(1469,100954161410918088182521870),(1470,1089970077414260850),(1471,837768498281513018),(1472,788217906391621767),(1474,810742502202261534),(1475,101716571013289),(1476,87421443252359),(1477,12550774954),(1478,6862977020473640075402),(1479,129207784399021),(1480,102816082665614),(1482,1013397337601654926),(1485,176476985614350),(1486,132506923630768),(1487,788217355763310608),(1488,8892389113697934983342),(1490,118209245339783),(1491,6899906540717217079435),(1494,62266099893245867210129542),(1495,8929070911222122463378),(1498,7600878270131204579382),(1501,10551893420373029634070),(1502,792729753027223687),(1504,788223404620783751),(1506,96768768532615),(1507,8892141388779454971934),(1508,716156463526002742),(1509,12987016787981905813536),(1511,13577348635934797389872),(1512,13577348635934797389871),(1513,8892141388778314014750),(1515,12550750365),(1516,1657386790648520752),(1517,13578244852258764619808),(1518,133053390503966),(1519,136905036882101),(1520,1121528809910419486),(1521,134156593750204),(1524,1085492869623120084),(1525,1360130521329647633),(1526,16376045725),(1527,255041945181199821217651351566),(1528,9150422813659485626426),(1529,6899883950692477698062),(1530,9150404799260976144438),(1531,74959009283906837427200087),(1532,1117015863091470423),(1533,1117015867252736089),(1534,1080981022584717456),(1536,7896134288640320413774),(1537,16376488107),(1541,15101263953),(1543,127004197142558),(1544,128104850071694),(1546,8855364996965891448886),(1547,8412728725739174199456),(1548,7600878300365559554063),(1549,12987016787981637378080),(1550,16711852220),(1552,10670497807),(1553,1441218405239021600),(1554,15906324651),(1556,108202698242195238399959087),(1557,1116992773615460380),(1558,1080987619922919568),(1560,1026944420635943057),(1561,100616052662425),(1562,6752296548333794738314),(1563,8265069165717538734161),(1564,9150675058121249792105),(1565,9150639029324163661929),(1567,1116991675178483832),(1568,130302598029450),(1569,16174776493),(1570,616567892894588976283856076968),(1571,9150548930945954291766),(1572,13872496542763753201720),(1573,123615100178952994481725446),(1574,1085463728873529489),(1575,788223404419457159),(1576,1094478076094898346),(1578,1540287703248658454),(1579,96218677297291),(1580,8486430102296889712670),(1581,4464580488031405129753),(1582,12550840498),(1583,2213861516815712436238),(1585,103366643802285),(1586,1026919682631098536),(1587,927840490828922958),(1589,8486430115490425069607),(1590,963853886832238615),(1592,8633918495293699080326),(1594,963870386016215063),(1595,810742502202146832),(1596,2951834862555524055054),(1597,9150620988537844391975),(1599,1504245710949048351),(1600,12322888959833657434143),(1601,11437373169657520111647),(1602,3367548648892260790728930442054176270729756678),(1603,188022327369750),(1604,87971601703047),(1605,1441214007192444960),(1606,1441184869798633497),(1607,8265069139324829949967),(1608,23878056036510077672480790),(1609,133055940870240),(1610,252227419736555537),(1611,34154183771167204275593238),(1615,129205167022126),(1616,129205167055005),(1617,96768164479022),(1620,96218006151313),(1621,1058442681200550027),(1622,9150675054829426393177),(1623,932341891634380939),(1624,1441182120080048145),(1626,108202661326189092844003375),(1627,73451099032711775179645135),(1630,1657386792259280913),(1632,93698650895147081505628182),(1634,8670811983992216232071),(1635,3579060206902842753046),(1637,1085496718316142761),(1639,12987052816778924843040),(1641,3210003715043029680153),(1646,10551893420373096783894),(1647,86441406191725022686732313),(1652,72846193301955953479254185),(1656,2914855805465093472273),(1657,1116992772810154000),(1659,15906488491),(1660,13577312604388260962351),(1664,1085496718316085393),(1667,31133418919791602235465760),(1669,123314123386407213708361757),(1670,1441182670641168413),(1673,11843201539279130247199),(1674,29319661111355401872654367),(1679,133054732910670),(1680,95118494507153),(1681,99516541018265),(1683,85771571437601),(1684,8744265641680712368160),(1685,1860043276859138127),(1686,13872496536165609562167),(1687,13208332681419566997542),(1689,1117005969499996217),(1692,1080962878159519856),(1693,1008919576698273825),(1694,93698687838172068329078806),(1695,1026919682966642856),(1696,1053944579467083944),(1697,128656686399566),(1698,931005871798895159290219675704),(1699,136355146842232),(1700,128655343992862),(1701,128655344189494),(1702,7600896314764337471503),(1703,129203958857862),(1704,1026944424662982863),(1705,86871619936289),(1706,8855473044873370263623),(1707,9150512885652569923662),(1709,871584749913088801011032358944),(1711,131957100331120),(1712,8892389113697733558444),(1713,128658297012326),(1715,8929151952371149709393),(1716,4169432579003828666385),(1718,3579082724898228019214),(1719,8486430081957669707854),(1721,8855328947281171587153),(1722,824246703410520199),(1723,87421711687819),(1724,1504255607157432334),(1725,824252750724522122),(1727,842266598605668486),(1729,1053939631262097546),(1730,136355683729588),(1731,102264246001680),(1733,102264782872600),(1734,133053390454808),(1735,128655343943704),(1736,67705712670180088998838368),(1738,9150548933144977547322),(1739,1085492869622661273),(1740,188030850195478),(1742,842273747645841542),(1743,8486466127797655748697),(1744,1089973376486047912),(1745,126456320385126),(1746,133056343523430),(1747,131953878524016),(1748,133057014612080),(1749,9150666047630171045977),(1750,136351925076083),(1752,7600743172038122463310),(1753,9150639020532969963609),(1755,128657894359136),(1756,86871888822305),(1757,1080947483117223969),(1758,100949475365906288218857486),(1759,36574175471422334178689049),(1760,39881505204134218898388170430679998496),(1761,6457076578413041164321),(1762,7896026206101245640843),(1764,824246153520504977),(1765,1950091078002802717),(1766,87421443268753),(1767,5387097863744825597977),(1769,34155954870290006558760992),(1770,111230030769542853118722102),(1771,102816284008587),(1772,202863922315312),(1774,846779546564903046),(1776,129208052138062),(1777,10738720907),(1778,837755302798901281),(1779,86871888756769),(1781,1008919575892967457),(1783,72846377854976078946623658),(1784,8264798946442770391065),(1785,44131105699797614385815567),(1787,927828394321231905),(1788,123155906789409),(1789,1085463728604979342),(1790,132506923376816),(1791,8855364983771751915550),(1792,1441214007192518703),(1793,8486322008206566809616),(1795,8892168412026620747834),(1796,8966171564951662051462),(1798,48060594291948071934803992),(1799,86441110935733452277014553),(1800,12617883819),(1801,842269349062525062),(1803,8855473083357954695207),(1804,8855473083353726836775),(1805,4169432578454072852497),(1807,1072108970797892674968132771862),(1808,1117015863494377505),(1809,1008906382692761633),(1810,16175161532),(1811,1121528814205796521),(1814,96768432914478),(1817,4665484102188652763256395961466894),(1819,10551893412126692392977),(1820,716156463458951214),(1825,12322785372643577421855),(1829,1058448728514699406),(1830,8928940284290255675506),(1832,8928944795037245456498),(1833,12617998483),(1835,1950076232918024206),(1837,1085462078800461854),(1840,128654538801323),(1842,1080963428250910864),(1844,1026944424326987921),(1845,10551929466763308425241),(1846,123709554925713),(1847,1058448727910498350),(1848,16711622837),(1849,123709554942109),(1850,3210048751038095417358),(1851,183632468238350),(1853,1121528813467664565),(1855,125358017413267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x554081853d0301 0x1d6094800700ea 0x12dc03cc9bd0bd9 0x40c344815b114a) (w 0xdf41cb829b0746 0xf0c5938d5e8147 0x8846a18d631672 0xfd401d8b190402)) (q (w 0x35c0ad84ef07e6 0x2ac38d8b950206 0x351c0948007094e 0xb843eb85ec815b) (w 0x5540ad81c1096e 0x40c0dd81808187 0xe9c34488a50186 0x43403a82bb052a))) (q (q (w 0xd746a080a3015a 0x1c253806100ba 0x351c1a4812f0252 0x17609280651a96) (w 0x1d634488a500f1 0x1e625b80e301ad 0x434166825f1abd 0x161403a89b7074e)) (q (w 0x3b46a081fb0776 0xb40238041008a 0x4bc003806100ba 0x1e40928d4b0692) (w 0xb625380651a8e 0x18341be80750745 0x1422023c0030b8a 0x1084023405d8386)))) (q (q (q (w 0x352c1a480610776 0x358a023c1fd024a 0x12ac1e180758bae 0xc25380791546) (w 0x7e42c386bf1a86 0x171430240a38762 0xb402380a30006 0x351c097834900f2)) (q (w 0x4946a584a700c2 0xb600185cf00ca 0xd1c08780611551 0x351c0928d4b1b1e) (w 0xb403281791b66 0x1ff434d402d894e 0x105c24c83e303d6 0x75c11583650612))) (q (q (w 0x13fc2f485ed0bde 0x1b0c3828331065e 0x12b435d892d0cfe 0x12fc27e84a70232) (w 0x298c30a40478502 0x28e3d287a700f3 0x17fc3dd80790df5 0x38e407640798146)) (q (w 0x64a051c2c9057e 0x1e9c07481bb00c6 0x2012056c37f070a 0xe9a061c8570bfe) (w 0x1aec44f83a3008e 0x11e25f8349095a 0x207406bc5ff0ff9 0x105c24c8a5a81d3))))) (q (q (q (q (w 0x17b427f850307b6 0x24b445289010956 0x12fc34286890d1a 0xa0405180788203) (w 0x169408083a3074e 0x1e607480c30006 0x12ac2f7852d00e9 0x245c49688a5065a)) (q (w 0x246434286890616 0x363c03c80ad0746 0x4140878115023a 0xd24001848f008e) (w 0x351c0168061097e 0xb609280651a96 0x1760e1816b00b9 0x363c6d9810f1551))) (q (q (w 0xd240168db700ba 0x352c25380611a8e 0xc2e78065024a 0x1760b58508805b) (w 0x52032c4bf0e0d 0xa646a14015898a 0x2fa42828d5f122a 0x7340768aa9096e)) (q (w 0x17449180151b1e 0xc24380471b6e 0xb46a4811b00c2 0x11e0928d4b0692) (w 0xc02385cf1a8d 0x1cf403d89e4808f 0x1761e182fd1cea 0x8dc3e682d519d1)))) (q (q (q (w 0x8f40ef82b480eb 0x1b402e807b042a 0x123c4328075106a 0x30fc4368003090e) (w 0x1763048391071a 0xe4402e8e6106f5 0x11c03085d70c12 0x4943fd802d0f36)) (q (w 0xc2d8800302f2 0x1aec44f89f080bb 0x2f0461f407596de 0x28e1a4878280f3) (w 0xe8c1f383090499 0x229434285eb0bda 0x190c0eb82bd0586 0x24844af8b750c8a))) (q (q (w 0x2b608d808f19ba 0x3152061c2bd0499 0xea425540e98236 0x278a0aac92d0233) (w 0xe8c14085210626 0x75c047895f015a 0x190c34289210406 0x83a056c11b19ba)) (q (w 0x320c258865d0786 0x245c496861903d2 0x1a140ed80e70ce6 0xdd41be83a3139a) (w 0x2a9452980570116 0x15e08d836119ba 0x1a64329851d092d 0x1054056820f0cb6)))))) (q (q (q (q (q (w 0xdf4184889b0776 0xe8c01383c30456 0x320c53484b1074e 0x229448589270d0a) (w 0x46c02b86450c86 0x9e03a84c30976 0x39d403f8b2b0e55 0xeac40c874b102e)) (q (w 0x1d426284bf004e 0x17402380610b4a 0x1412013c003090e 0x129c25b893f083e) (w 0x2b455184aa815b 0x1fc41dd83a90bca 0x1740308125004e 0x462013c003090e))) (q (q (w 0x17403080031546 0x12a457a40ad824a 0xb3414c807f074e 0x2fa4393843b0fee) (w 0x24fc5fa8b2b0a0a 0x18409280ad096e 0x121c02e85e5094e 0x2b601383b50006)) (q (w 0xec400185b11491 0xf0c09f40e7804e 0x1aec32580568233 0x2fa408c88170962) (w 0x11c03085a501ce 0x9c1da8003090e 0x12fc25b80ad0236 0x184056807500ba)))) (q (q (q (w 0x306c3c64027808e 0xb0400c896a80af 0x12ac2eb8c58815b 0x39e2158a9f125a) (w 0x28542a085d70f25 0x1e5c390843b059a 0x1e345f48b2b0a0a 0x12dc26284bf0e82)) (q (w 0x184013879101ce 0xc243805d005a 0x18cc02a83a4804f 0x1bdc166889f0c96) (w 0x14146ea87f70876 0x12dc49f85e717d2 0x1fc43f3842b094e 0x179467983490f42))) (q (q (w 0x1fc1d480f880ab 0x17941b08cf300aa 0x310403440558692 0x375c16b89350b3e) (w 0x3e403d808f021a 0x133c2eb87f30786 0x1a63f88487091e 0x1fdc60d81550d85)) (q (w 0x2cac3f688f700d2 0x121c01680a300aa 0x1fc40018061008e 0x9c1a485e515e2) (w 0x2cac49f812500ba 0x1841a487f100aa 0xc2438047094e 0x9c05185e515e2))))) (q (q (q (q (w 0x9e092802d00ba 0x1564f68cb70a09 0x2252034c3cf0871 0x1cc41668a150bae) (w 0x36ac034843b119a 0xc552807b13be 0x24fc25f86b300c2 0x129c02e85e5024a)) (q (w 0x1a4321899a80d3 0x2964243840d0f6a 0x11c24780610806 0xc25b80550d66) (w 0x1742f28125097e 0x28542eb8d6e80d3 0x282c3968831059a 0x141459584870876))) (q (q (w 0x1a4413874d1a66 0x12dc26284bf1246 0x179403081250006 0x2aa2034c02700ba) (w 0x4943f48d330236 0x9c02e85e500c2 0x18403a40e780d2 0x2a5203ac069008e)) (q (w 0xe142288d0b113e 0x246445980650e1e 0xe1c3e040658bda 0xc3c548861d0e1e) (w 0x105c27b84510d3a 0x8da07ccccf0a06 0x1b1445288b70b72 0x16943f9854101f2)))) (q (q (q (w 0xd441a780610006 0x179402388f71856 0x1fdc3f787a10fce 0x175c02e8349024a) (w 0x3e600180e700d2 0x312c0868387035d 0x342c67980af0c3a 0x4c1ec809d13be)) (q (w 0x4fe20180e68233 0x280418683510231 0x342c62589d7035e 0xb045a086cd199e) (w 0x1c9c03d80af021a 0x24d4009809d13be 0x1f9c1ec85e5081a 0x19204ec7ef0f42))) (q (q (w 0x1fdc07c8a490b72 0x1e843f78765013a 0x17403081250fce 0x23dc001848f00d2) (w 0x4bc09f83bb008e 0x2aa2032c0e71246 0x184032811b0692 0x1d2032c06900ba)) (q (w 0x1ac203ac05d0692 0x12b463a809d8806 0x2bc207cc4a71546 0x1fb402a80f9013a) (w 0x39c032892300ea 0x184092800300d2 0xe8a032c05d0bca 0xe14185852d1366))))))) (q (q (q (q (q (q (w 0x1bfc25585bf078e 0x1ec434d84fb0d2a 0x17b420b849907c6 0x1c3c66785030bde) (w 0xc2d286bb0d9a 0x1e1c3c1802700c2 0xb403280a30f1e 0x1a602e84bf024a)) (q (w 0x18743578cb108ad 0x105c68586531522 0x9643cb407589ee 0x10ec03a83d908a2) (w 0x1e442f28ccf0a06 0x12fc3c787870efa 0x14b438188e880eb 0xf7425683c7022a))) (q (q (w 0x8d430e86a30956 0x24b445285ef0bda 0xe1403a86c30d8a 0x4bc02383610006) (w 0x9c3c7877d0f06 0xe9c140867f097e 0x28c034889f0746 0x494016805d00ca)) (q (w 0x8bc464405d80c2 0x1ac41dd81cf07de 0x123c28487910806 0x1743c68055122a) (w 0x1e443c488f70ebe 0xc013812f00ca 0xa74013c047005a 0x2b0a016c003024a)))) (q (q (q (w 0x2e12023c923093a 0x1ce202acc7700fe 0xf0c2a5405d8102 0x1962d3884a80c3) (w 0x1a63a483531021 0x1d6003800b0165 0x1e6a04ec1070f2d 0x6d43f240a38146)) (q (w 0x1fdc1a488768167 0x3e61a988b081cf 0x41e177829b14bd 0x4662188b77186d) (w 0x4be3cb82cd0e41 0x36fa09fcc8f0f19 0x20c43a688351aae 0x23c4184155905a))) (q (q (w 0xd34066416b8f2e 0x6be2e28bec819b 0x27320dac2d50631 0x245c54f41cf8692) (w 0x20c20e9c8e90692 0x46c3c941df9aaa 0x43c6c641e98fe6 0x7ae25b84dd095e)) (q (w 0x36a20fcc3330fc9 0x1adc649890510fe 0x101c0f58acd09ce 0x102c68f83c303f2) (w 0x17542e980170006 0x36820f5c5d11b4a 0x7de0fe81f703f6 0x101c00141eb83d6))))) (q (q (q (q (w 0xc208804283f7 0x17f40d8876683fb 0x1822107c1fd084e 0x102c68f422b8b92) (w 0x15544e5422f8006 0x8de4a68a70846b 0x1a1436189390749 0x217c3bc8237047f)) (q (w 0x12c211bc8210f86 0x56c082823f125a 0x20143b38a231b1a 0x8dc2fe87a50ffa) (w 0x157c22383d907fe 0x8bc1e182351b52 0xdf4190831d0bf2 0x7dc001820f0456))) (q (q (w 0x172418281f503fa 0x36940f585d503f2 0x83e2e989950ba2 0x324c7388e7b1889) (w 0x7d42e485d1041e 0x15fc1cc420f83d6 0xc1dd89bf183a 0x83c0fe81fb03ee)) (q (w 0x17c447685708457 0x156c4d58da10afe 0x83c001822b0aa6 0x15fc146860a8457) (w 0xc1078da1045f 0x10bc6058c92846b 0x102c68f83c314e2 0x8d411d42378006)))) (q (q (q (w 0x83c0018da10afe 0x1f7c2fa8608846b 0x8fe11a81fd03e6 0x7dc0fd81770775) (w 0x8fc2fc85c7046a 0x432115c1eb0456 0xf246c64235842a 0x1a9c1e189270456)) (q (w 0x265420582371a3e 0x7e42e885d31b4a 0x7ac0018da90baa 0xa2c16a8d6083d7) (w 0x2aec3d6823b1a7e 0x83c0f58577137e 0x7ae00181f703f6 0x12b43f9810f0ea9))) (q (q (w 0x6b439841f7958a 0x20320fccd270ede 0xb4c46f420f888e 0x8de44f8c8a8457) (w 0xe8a0f5c5cf03d5 0x2fbc43441018202 0x2ed40f4423b9062 0x316425684ab16de)) (q (w 0x2f3c41a41e98956 0x8fe2c78447105a 0x2972124c2c316a5 0x65a12ccbcf0a76) (w 0xd4c3cd425f8376 0x176448842738e82 0xe4c6dc4281897e 0xa563c88b2a8517)))))) (q (q (q (q (q (w 0x119c236847704f9 0x9f65418c1713f6 0xa6e2a088cb16cd 0xa763c881a10ee1) (w 0xade1e1811b0db1 0xb2604082c517dd 0xbce0ae831f02ad 0x319a185c1a1074d)) (q (w 0xb9c016405580aa 0x15dc5368212861f 0xc4e0d387268427 0x1dda18cc2d51995) (w 0x163a18ec7970342 0x112c3e8431f9bb2 0xc8e161858e8643 0x3142196c5790005))) (q (q (w 0xcb61c8832d1c22 0xcce3cd84c50e81 0x1d7439e8b2b10a5 0x21940d581ad0362) (w 0x214c0dc873c866b 0xd5e35880e28677 0xd6e00182f90059 0x16421afc3e70ae9)) (q (w 0xa7e1f383e9053e 0x240401f816f0179 0x1d420b7c4530c62 0x1dba1bfc73f0362) (w 0x2b8456643978356 0x1bf42b382dc8753 0xa8e2b182a2876b 0x237a1dcc8e315e5)))) (q (q (q (w 0x1e5a1e3c19d032e 0x1e0a1e4c739034e 0x1ccc18343138626 0xf2e0d181a70e3a) (w 0x65a1e7c09911b9 0x1f45a043d59912 0x20843cc873b07b3 0xf6616083d887b7)) (q (w 0x1d6a1eec40b0249 0xf7e3cc88431056 0xa147cd83051d 0x12fc25543e38816) (w 0x21b456f884a87cb 0xd5419e43e9907a 0x4321aacd3f0a46 0xb0c11243ed93aa))) (q (q (w 0x131454388d887df 0x7d408143f386a6 0xb4415843f582b6 0x4321fbc21d04ba) (w 0x7d438443f9978a 0x100e3c088d887ff 0x10260de80930325 0x282446980ab03c5)) (q (w 0x32a20f1caf30da6 0x1a945b44415838a 0x1d4462d8852883f 0x72c13e44238fda) (w 0x23ac0b7866c84fb 0x5be03e82c50cea 0x27bc32b80a70d95 0x10ce2058832858b))))) (q (q (q (q (w 0xc21bc9011836 0x6dc3f088d90d1a 0x270221cc4cb06a6 0x10f600185771526) (w 0x110e2dc837d17c5 0x132c21c843d10e9 0x10e63ad81b706a6 0xdf400185b917c5)) (q (w 0x21f40878a46887b 0x1744435444d931e 0x1f842268209089f 0x17543fc8879068e) (w 0x10e63ad843910f2 0x1fe2226c3e31065 0x175443c445787ba 0x11661a383530ff2))) (q (q (w 0x131454e445b8eb6 0x17442ee88791086 0x1a14496820910d6 0x1cec3f081b312d6) (w 0x26445bc886a88bf 0xaa422f87f90bbe 0x2534205883304ea 0x116c4b58685115a)) (q (w 0x1f8439d82c10366 0x15dc545445b8eb6 0x175443c8991098a 0x116c23b875b064e) (w 0x1e6222fc43910a2 0x117c3fc8e0f04ae 0x1d6c1d386850c86 0x1f8422d843910a2)))) (q (q (q (w 0x1bf212bc4270866 0x214423b82570576 0x210a12bc45b0872 0x190c7358cdd0aca) (w 0x95c43a88d90d0a 0x95e3ad84270fc2 0x7144e48e4d032d 0x214422d82570f32)) (q (w 0x1d6c22c84330872 0x71c00142578006 0x141473b88328873 0x1ab403e843913da) (w 0x217c0e1879907b2 0x73439d87c31042 0x109c12b88611b2e 0x185c48a44598fc2))) (q (q (w 0x17c19188330ae6 0x1e641ed843b0dee 0xb0c59580e30a0a 0x217c3e1845910ea) (w 0x95c21c84270fc2 0x111c02f43db90c2 0x1f8416183db10a2 0x1ab45bb405f889a)) (q (w 0x11362ef87f88873 0x26ec69f838d0c15 0x1bf42b385771496 0x21d400189ab10c2) (w 0x12fc257445980be 0x9342f5445b8786 0xe9c21e8309057a 0x1f0c1a48a2b0746)))))))) (q (q (q (q (q (q (q (w 0x14ac047805f10ea 0x1a1432288a508b2 0x337432186c31482 0xf8c41988510fc2) (w 0x116422683db084e 0x1fe408d8978849b 0x1164295824d0bbe 0x9344d084ce849b)) (q (w 0xc02f887510c2 0x39d41e1844e80bf 0x17543fc8427131e 0x20cc047805f10f2) (w 0x35e202fc7e107c6 0xf1441983d90d5a 0x218442f88210f86 0x1f41ed842710a2))) (q (q (w 0x9363f0805f0e76 0xf6c126840b08fd 0x5ba126c00300be 0x106c2ba84fb04fe) (w 0xfc191829f092a 0x1f416084531432 0xed4149860a82df 0x93414fc5770dfa)) (q (w 0x1b3437b816f10ea 0xc2b187c307b2 0x2144213805f0e76 0x208442f87e107b6) (w 0x7045078e5080bf 0x5be02f879904ae 0x195c0ca812d0921 0xed600c8b48849b)))) (q (q (q (w 0xf6c16284810499 0x5bc02f879904ae 0xb1616083b4849b 0x263c4c883870685) (w 0x642b183a50c02 0x20843e18003015a 0x109c428814310be 0x1cec160825707b6)) (q (w 0x124425387e102de 0xb144078bf301e6 0x208441982750902 0x109c428814310be) (w 0x5bc39d82c107b6 0x9340dd87790fc2 0xf8c12b805f0f32 0x13ec00c843280bf))) (q (q (w 0x286420d849507ce 0x114c3e2803f0b22 0x2404001829f10ea 0xe94345868d12ce) (w 0x20840b7873b0582 0x95c0a187e110be 0x17c1ed842710a2 0x1254143835e8033)) (q (w 0xfc50c83230b22 0x114c16086cd0dee 0x102c1648832807f 0x262c2ea886b0ff2) (w 0x114c2f388790ba2 0x21d401f889f12d6 0x642b1805f053e 0xf6c213882110a2))))) (q (q (q (q (w 0x2b60b7873b0fc2 0x28cc143841b11a1 0xb0442f87c3015a 0x227c4b58239061a) (w 0x17c14f8875007e 0x208442880190ac6 0x1cec3f083db084e 0x7f44ae40ad82de)) (q (w 0x18743008361049b 0x1b1c4b38323050e 0x1f0c11c80ad0a02 0x25ac186845310be) (w 0xa7c43a803f113e 0x2084428856300be 0x1cec3f083db084e 0x2642056c01902de))) (q (q (w 0x214443c89b7097e 0x1f8439d83db084e 0x172401e4257913e 0x95c30485d503d6) (w 0x21d401f80ad0fba 0x21444108563053e 0xdf402f83db084e 0x1f840b7873b0032)) (q (w 0x1bb45ec40198006 0xfe021895c807b 0xfc1be82650499 0xfe1be8019161e) (w 0x10e1b48b0f101d 0x182a02fc41911a1 0x2cf457940ad99ee 0x2bcc5d3896882df)))) (q (q (q (w 0xc00c82670016 0x99616b887484af 0x5bc01a802f11a5 0xd600c82570006) (w 0xe8a0b7c34d0661 0x245c3428003007e 0x12b212bc34d084e 0x1b2c09d8843098a)) (q (w 0x1ae40c587991412 0x21e408280190c46 0x1a341d142678402 0xc01f836d04ce) (w 0x1d6c01a880f084e 0x95c197833101e2 0x21e43ad834d020a 0x99e26285ae84af))) (q (q (w 0xe6213ac38d0a31 0xd0e0f982c583fa 0x2df4130828d1bdd 0x3894539834312c6) (w 0x15dc00c8b9d0dfa 0x2df21a1c1eb0006 0xd0c16882d514e6 0xd7e1b080190006)) (q (w 0x21d401f8d2913a1 0x197c1ef43b586be 0x27ec3ad81c51086 0x1414595850903f6) (w 0x20cc1da844710a2 0xd7c43a886115b6 0xf161b081eb10f2 0xc1e2843b0769)))))) (q (q (q (q (q (w 0xaec1af82e516fa 0x7f44fe43b59652 0x7d41b081eb1b0a 0xf41d243b5876a) (w 0x10c001403d8d0a 0x2df2021c37d0032 0xb3e00c82cf05a6 0x87e10e821f052d)) (q (w 0x1a5c3d886950041 0x140452084c709f2 0x25344b389010a06 0x111c342868b0d1a) (w 0x1d841a489908043 0x10ca1e2c4a7084e 0x1de443c83c50042 0x208440781fd03d6))) (q (q (w 0xc2b1842710be 0xf7404443c5894e 0xc5c2f0808887b7 0xc1e28b0f15e6) (w 0xd2433c43178032 0x87c17387f911d2 0xdf41588af30402 0xc2138b0f04d2)) (q (w 0x262c43c83430032 0xc5e253831710ea 0x1ec2058b6b1065 0x64001842713a6) (w 0x20cc6e9886a878b 0xd243fc83dd0bbe 0x109c42f88210202 0xf141cc83050203)))) (q (q (q (w 0x934421834310ea 0x7ac656887903fa 0x4021a1c4fd062e 0x4060f58879049a) (w 0xd3c1d184370d19 0xd0c71288750202 0x9340f58879195a 0x210c00184fd084e)) (q (w 0x3cc3654101862e 0x18c158837b0062 0xc080829104d2 0x111c13241018032) (w 0x93621580191ace 0x996080838d059d 0x2dda18bc2931cc9 0x392c03d803d129a))) (q (q (w 0x642c4831716fa 0xa4c15d8003084e 0xf6080824d04ca 0xf443a82d504e9) (w 0xc21981010032 0xf60018019161e 0x40415d84270749 0x8408f887484cb)) (q (w 0x140c65684bf0906 0x10c132868d1202 0x13f4213885f1042 0x7f43bc80030ac6) (w 0x93401e81eb10f2 0x40421383b50202 0xc219803d101e 0x10e2958978807b))))) (q (q (q (q (w 0xedc1d8886114ad 0x273c18f41018ba2 0x1cec46782cd1232 0x95c262834d11ca) (w 0x6443083570eb6 0xf44288879084e 0x92c1b68cd2823f 0xbc439d424b884e)) (q (w 0x2184125875b1656 0x1e6408d803d10a2 0x102c4078833023e 0x7ac2ef803f0ff2) (w 0x10e43a80430202 0xd241d188cf1735 0x2cb472582cf00f6 0x9a42138275071a))) (q (q (w 0x10c2ef87f9007e 0x20cc00c85d110f2 0x9a41bb88750816 0x62021c0430032) (w 0x9a42888275161e 0x141a080c0430032 0x10a08fcae1159a 0x10e080880f06be)) (q (w 0xa080c5d1023d 0x15cc55340438086 0xb343e2811f83d6 0x1cec43a8427007e) (w 0xb343e2424b8006 0x92c2cb8573007e 0x11c423988750e76 0x214421380190876)))) (q (q (q (w 0xc02189ab007a 0x102c467424b8766 0x109c39d82cd0f8a 0x4240af89cc849b) (w 0x23943ad8799068e 0x15cc01f824d028a 0x109c00c80350b2e 0xc43a80431356)) (q (w 0x1de201ac03d10a2 0x72c3ad8799033e 0xf44288145038a 0x57c08f824c82bf) (w 0xc43a83b3007e 0x2fa201ac035101e 0xd408fc3b3156e 0xc01e885110c2))) (q (q (w 0xf4428824b0a12 0x295c24185e2806b 0xc9c43085e50086 0xcda01ac0350006) (w 0x70c39d879900fe 0x53c1a3875b039a 0x10bc356889f0c96 0x141428383c30876)) (q (w 0x2d8c20584e71066 0x21840f58269131e 0x10c4d5886b084e 0x21e400c8003064e) (w 0xd601e8851006a 0x25a0afc5950999 0x47e2bb811f0baa 0xb120cfc03508ad))))))) (q (q (q (q (q (q (w 0xc0728e2514e6 0x10c4d580191672 0x6601a87f90baa 0xd4c2628d2b153d) (w 0x218423e8b2b0eb6 0x20cc021886b084e 0x175443c8991033e 0xf442884070032)) (q (w 0x73601a87f90006 0xecc55385731531 0x26441e1843b039a 0x30e40cf883310d6) (w 0x1754021801910ea 0x29f200cc0350ff2 0x1d6c43a803f0a82 0x1ac408f8879096e))) (q (q (w 0xc20385d50a0a 0x214421388610032 0x1fe4021886b007a 0x107c2d14019806a) (w 0x12345468aa6806b 0x17642f080030906 0xf62ec8d8d0ba6 0xfe2f5839d0b21)) (q (w 0x15dc55b84a309e5 0x47e2eb80188087 0x35dc3708b3f0e85 0x7365ad8408833f) (w 0x92e6ba89591c19 0x1d0a126c5cf0031 0x92c0e683d501e2 0x354c0ce81950926)))) (q (q (q (w 0xdfc0cf837f0ea2 0x1d440ce84931aa6 0x7362ec8018833f 0x92e393807f0fd1) (w 0x95e39e807f1069 0x209a132c94d1c85 0x1fb4398884f0592 0x9d62be87d51096)) (q (w 0x1914129890b1a79 0xb16104818f11b6 0x212c42785410845 0x1fda167c85316ba) (w 0xc0218bc759021e 0xc7e016831b01e6 0x80c64182310551 0x191c33586451216))) (q (q (w 0x11e02385068407 0x1fdc39c80810475 0x42401e42318856 0x8c611888308477) (w 0xb2211dc23b18d9 0x63c3cd42c98896 0x30fa19bc07b0162 0x33021a1c9d31602)) (q (w 0x191447a890b0576 0x1ec05883370f36 0xf741be87fb0686 0xf6c1bd433786ee) (w 0x2bc3798ad103ea 0x2112054c9d50152 0xb7c2ee83370236 0xa4c1c7879b0282))))) (q (q (q (q (w 0x2cf461f87fb1292 0xddc1bd8b0305f6 0xbee05480070016 0x274c65780af03dd) (w 0x2c0c1bb8c3f0526 0xad2054c2fb0152 0x14113823d00c6 0xac2113cc571422)) (q (w 0xe4461f423d8576 0x263210ac21505f7 0x8f403d88f50236 0x1fec5818215055e) (w 0x8561bb837d1422 0x190c12b8aa51319 0xe9461f86851782 0x2a410a82bb0526))) (q (q (w 0xddc3fd879b06fa 0x1cf210aca111606 0xb7c0d3838f00f2 0x1e6c1bb8b03042a) (w 0x85605589d280f3 0x2ac10a89d5187d 0xddc11388e300f2 0xa03cc37b1606)) (q (w 0xa10ac21d11a6 0x69c22587c5135e 0x1e6c10a809b0e7a 0xc9411e88770066) (w 0x21941be8711043a 0x1e44d580a9106a 0x1bca10ac377000e 0xa10ac21501e6)))) (q (q (q (w 0xdec03c82150822 0x2c0c17d837680f3 0x392c5c88c3e842b 0x852113c2691606) (w 0x177c388421584d2 0x78c044423d80ea 0xddc581837b047a 0xb4c10b85d7044e)) (q (w 0x2a410a8079165a 0x238c00140a984d2 0x78e0058007005a 0x8560ce85071bf1) (w 0x379c14e819d1cd1 0x37e410ac21509c6 0x2bcc08642179b72 0x1c840d1871c844f))) (q (q (w 0x6cc0d38740847b 0x75c4bd423d847a 0x21ba0edc1d903b6 0x37cc3cf429d9876) (w 0x17602e8830855f 0x6216fc5db0031 0x171400c42f985f2 0xcde2d285cc85f7)) (q (w 0x621a1c8e30031 0x1694181435f8b66 0xdfe2e180188607 0x12421c7c4870031) (w 0x123c00c439d8b4a 0xf162db8018876b 0x178a1eac5b50031 0xbfc00c43df8b4a)))))) (q (q (q (q (q (w 0xf8e2d289dc85ff 0x62204c5a51355 0x297c00c441b947e 0x108e5368018883f) (w 0x1a4a213c5a5154d 0x169457044338b4a 0x10f652c8018886f 0x2eba226c5a51685)) (q (w 0x169428a444f8b4a 0xbbe177801888af 0x324a22cc5a51b09 0x16945ee445f8b4a) (w 0x118e2d28cac88c3 0x62232c5a50e21 0x54400c44679c12 0x11a62d8801882a3))) (q (q (w 0x5da141c5a50505 0x16944b441778b4a 0xe2d2800288d7 0x7ea0e3c5a5038d) (w 0x41c00c41fb8b4a 0x84e1098018820f 0x7f20d7c1af0031 0xa0400c41fd8b4a)) (q (w 0xe7e1cf80188503 0x22200cc3b90031 0x16941d440898b4a 0xee62d283da8753) (w 0x2352080c5a50201 0x11ac00c43db84fe 0x178449a447184d2 0x78c369801c88e7)))) (q (q (q (w 0x732239cba508e6 0xc9c24684710006 0x11ba238cba508e6 0x11c40998947014a) (w 0x2941358b128267 0x15342c6426b800a 0x1144286446f8b1e 0x11ce3708d9088e3)) (q (w 0x43223cc4471435 0x7ec455447f829e 0x843f444878fe2 0x53c3fb87ed0816) (w 0xc2fd83a9006e 0x129c3f887e70fde 0x4cc3c181a10ff6 0x121e2438af10eca))) (q (q (w 0x1fc424381fb09a5 0x36fc21b87f6890f 0x1fec243810d096e 0x6ac2ee87f30ba6) (w 0x1fc44fd84db007a 0x2b34001403d8eca 0x22ac3a38dbf0fee 0x122e3fd84b70fe2)) (q (w 0x111c3f487db0005 0x1fdc1618541044a 0x122c1d883b7086e 0x1fcc01e87ed0362) (w 0x4342e987fb0bba 0x1d9425b87f1090e 0x2984001403d8a62 0x2b32112c4fd007a))))) (q (q (q (q (w 0x1fdc11280030bee 0x12dc281843b0fe2 0xede2058002844b 0x12dc1128c1b0fd2) (w 0xe1c2a48574844b 0x121e1d285910b1e 0x18744a883bf1a15 0x9a415a834f00f6)) (q (w 0xb2c163810d029e 0x111c24382bb0586 0x298420587f70fd2 0x1f9c3d087ef0ff6) (w 0x13dc27e8017096e 0x1ec5b387f2858f 0x43413482b5165a 0x2f6c1dfc2bb0586))) (q (q (w 0x101c5664487888e 0x102c3f484870fee 0xb1c35585790e2e 0x17ec4b387e50006) (w 0x1b1c44f894d0bfa 0x1fc411286cd0d86 0x6c43b2803d002e 0x35b439342258eca)) (q (w 0x102c0e0807b0fd2 0x10445e481950336 0x8943b281b10006 0x250c1be8b0e858f) (w 0xe3438b4487896e 0x2e2c24383bf161e 0x111c026810d04d2 0x1e843f78acd0fee)))) (q (q (q (w 0x1b0c4a687f10fce 0x6c4001853109fe 0x89425b803d002e 0x101c20587e90eca) (w 0x17440fb404d8006 0x1343c182c709e2 0x13fc361892d09fa 0x6c4001840b0fd2)) (q (w 0xf400b82250eca 0x2cac393404d896e 0x3cc2b6837a844b 0x139c219849d073a) (w 0x1fc40018531080e 0xf601e804d0fda 0x2c2a026c1c315e1 0x1fc427381fd0842))) (q (q (w 0x3cc1bc42c7807a 0xdc2b68a9b073a 0x7f400184330726 0x23c2163c03d058e) (w 0x6ac3b243bf837e 0x6b411287ec8357 0x2f22112c7f10362 0x34e0c980d300de)) (q (w 0x10863f88b2b1c45 0x24c04c817d1269 0x3160698197018a 0x3140498bc90329) (w 0x34846918716818b 0x67421080c50092 0x12411287648093 0x1240d587468093))))))))) (q (q (q (q (q (q (q (q (w 0x6dc1df87ec818b 0x31402487470fe2 0x3140d18782818b 0xc4c024c0490e8e) (w 0x39cc2718884818b 0x6cc3f687470a12 0x6743f880c50372 0x1c9c57b80490e4e)) (q (w 0x26449a40498092 0x229c1f040c58126 0xdf408f8af10746 0x11dc23687f7073e) (w 0x135c6188c470092 0x1fc473682c704fa 0xc7a069c1cb0a12 0x151c55441ab8816))) (q (q (w 0x311c57888f1037e 0x1fec02487f1002e 0x120c6a88932844b 0x1fa2112c2250fe2) (w 0x15cc2058a210aa2 0xc1c9860b1942 0x1c9c21d82cd0a62 0x1e0c3fb8e6d0a0a)) (q (w 0x2fa2189c2c7019e 0xb1c3f880031342 0x72448743138626 0x38da112c7f1044a) (w 0x182a1f0c5470cbe 0xa961c982a5084a 0x1fa40e683e1002d 0x1e0c02487fb044a)))) (q (q (q (w 0x34c3938313019e 0x93428581c90e8e 0x47c27a40cf8626 0x9342c1860b0526) (w 0xc2bd81ea81a7 0x8962e880d30812 0x102459c8a4b0005 0x34c1128c430722)) (q (w 0x34e00180d2844b 0x167406985370ae1 0x310c149828d044a 0xcd43bd40d38b06) (w 0xc4e0d68010844b 0xcd63b381b11005 0x5060f9825d0281 0xe5a0f9c3491581))) (q (q (w 0x1c9a12ec19f036e 0x33c595876514ca 0x24fa1cbc7f10092 0x25343618c1b03d6) (w 0x13f40e6804910fe 0xb5c1b787ca87c3 0x112437e87270576 0x93449f8d070876)) (q (w 0xf843fb811f0fe6 0x5c3f2804909fa 0x13d40ac436f839a 0x15dc305811f049a) (w 0x1c9c12582510576 0x151c21587f11656 0x33c3b281cd030a 0xe5c3fb41598fca))))) (q (q (q (q (w 0x1f941b787ed02b2 0xf5c0e681850a8e 0xe220acc1cd002e 0xfbc1438239061a) (w 0x111c67c88d91916 0x1b1c4b386cd113e 0x32843fb87cb1836 0xc1db87e9159a)) (q (w 0x1fbc25b85310bfa 0x5a43f880490f42 0x7ec16387ed007a 0x2ac6e187b4807b) (w 0x6e43da40a5814a 0x88415c41698022 0x300441342218156 0x92e21888268473))) (q (q (w 0x8846bf80f315e5 0xc2ef844d04d2 0x4cc0864221821a 0xb1e13f825a84a3) (w 0x2392186c43b0b15 0x248c595436f820a 0xe5e34f87b48713 0x12b41ebc92f0bdd)) (q (w 0xfbe491890e87c3 0x102c210c3c50059 0xc02212c40b0006 0xeea180c02d0636) (w 0x248c45543bb9246 0x121e49189fa889b 0x282a245c92312e5 0x248c273448f9246)))) (q (q (q (w 0x125e49186b08923 0x22007c923001d 0x248c4df40099246 0x126e4918acc8933) (w 0x137224fc9231591 0x248c39144a39246 0x10f6491843c894b 0x2fa2236c92308d9)) (q (w 0x248c29144a99246 0x115e49184568967 0x319225ec9231861 0x248c23a44c79246) (w 0x133649184ce88eb 0x39fa006c9230019 0x248c00d44cf9246 0xc1e49183068037))) (q (q (w 0x1aa268c9231a7d 0x248c192406b9246 0x71e49181c6864b 0x6d21abc92306ad) (w 0x248c13e41b59246 0xd56491835484fb 0x4021d4c9230751 0x248c1df41019246)) (q (w 0x5be087816e877f 0x134e0d0811b146d 0x23045398bc70df9 0x135e25f85030876) (w 0x136640a811b1b31 0x3234415836314d1 0xd8c1d144dd868e 0xc1c40b81a914a6)))))) (q (q (q (q (q (w 0x1d2c2698a690ed2 0x6c587436389ba 0x39d42ee88148037 0x13761be8e2489a7) (w 0x2c740f944e19846 0x1674712853f06fa 0x174441141f38aee 0x192c33f83630692)) (q (w 0x46c64386bb113e 0x6a1b1c5dd102a 0xd8c3fe82690a22 0x134a00dc2a3103a) (w 0x20741d5829100f6 0xd8c3fe42918546 0x1da40d0829106c7 0x387c35d401b8036))) (q (q (w 0x208c08d83491b32 0x9a42ee85d1102a 0x1cac0d382a3103a 0x6e1b1801b05ae) (w 0xa8c148c40b1039 0x1adc4828c7f1026 0x177440a811b1b32 0x6e1d5801b0f9e)) (q (w 0x1d2c40b81c30201 0x2702080c4c5097e 0x404255892d118a 0x174441183ab0692) (w 0x1e1c08f85dd102a 0x6e151881d0036 0x10ec29f845d0e55 0x10d4217852f00fe)))) (q (q (q (w 0x366435b8905118e 0x20541d683ab0236 0x23ba080c01b1036 0x10bc297843b0a7e) (w 0xa8e35b8905118e 0x206c1d683ab1b32 0xeac15143638036 0x93441142a3875a)) (q (w 0x11765ca8817097e 0x10d435386d713d5 0x12ac1d6845d00f6 0x205a22ec3ab0546) (w 0x6b40dc8769060e 0xaec16b872b074e 0x1b5c297853f173a 0x10bc35686a7113e))) (q (q (w 0x43c3a5845d0876 0x4043c38363020a 0xeac40a840b1026 0x73400d881b075a) (w 0x1ff21b1c5fd0203 0x404204836301ca 0x102407241018036 0x1176205881286c7)) (q (w 0x204c63f819b0f0d 0x134e1d5807b0816 0x241c269843508b9 0x19fc19881050db6) (w 0xeac1d685350dba 0x206c08087cf0412 0x1ac41141018036 0x208a202c4050692))))) (q (q (q (q (w 0x57c2cb83490f5a 0x57e134801b064e 0xca46cc83630399 0x10bc35386d70a6a) (w 0xa8c0af88ef0876 0x206c08083ad0756 0x2ab46cc415f8036 0x1d2a151ca390382)) (q (w 0x1e1c39582a3068e 0x10d463f807b0102 0x14d436d86b9120e 0xeac1d687cf0412) (w 0x208a00dc01b1036 0x101440942a38692 0x6e080801b0653 0x40400d815f0651))) (q (q (w 0x6e08082a303d6 0x40601680030789 0x2974411401b8036 0x47c126881b02bf) (w 0x1822151c3ad0756 0x158c080432987aa 0xeb41d589a886c7 0x134e4ba88e8880b)) (q (w 0x1cac40b83890e95 0x69c0d481a309c7 0x10142ee881a89cf 0x24b426c868b118e) (w 0xb0c27383a70d0a 0x181a277c01b103e 0xdd454d89c70ada 0x17746cc44f186ee)))) (q (q (q (w 0xdec12982410656 0x207c1d685ad05ce 0x1be449688ad0036 0xcae44584051036) (w 0x10d45f983b91025 0x66c0ca807b033a 0x13bc3c344fb8756 0x16a4197810509f6)) (q (w 0x1a1448b894d0656 0x13c41be838d0742 0x207c16188230692 0x152c22e432b8036) (w 0x139c2e988150236 0x13be3c387cf0756 0x18940a98c210551 0x206c10484050dba))) (q (q (w 0xb0c19584ef0ba2 0xd8c40e801b103e 0xcae12681538f9e 0x23541be825309a5) (w 0x227c312867f1c02 0xeac1048a5d0dba 0x6c40f82c3075a 0x47c40d43638692)) (q (w 0x1f3c195882306c6 0x714284415382a6 0x20421d872b102e 0x17f40e6432b8f0e) (w 0x205a1b1c1530ffa 0x12fc3c3874b01c6 0x12ac26c8267096e 0x10ba071c8150756))))))) (q (q (q (q (q (q (w 0x31fc21a887f0656 0x208c07186b7120a 0x1f3c1d5836303d6 0xcae0a9801b103e) (w 0x204c0a980d70521 0xeac1f240d78656 0x231c126815e82a7 0x25240828c870d6e)) (q (w 0x207c40d83ad0756 0x35c0e688150036 0x29744ab80e282bf 0xeac0f580e39046) (w 0xa4600d881f075a 0x136435b88c70545 0x207c0e6815f0f0e 0x1e1a0afc3b70036))) (q (q (w 0x35c26c8d9906de 0x17f40e682908547 0x2a62148c81b0ffa 0x1414411843b0a82) (w 0x101c2b984870ba6 0x73420480030b2e 0x206c00d881f0756 0x208a195c0d71026)) (q (w 0x1a9c36b8a5d0ba6 0xeac195881710fe 0x6c40f881b075a 0xcae148815f1026) (w 0xeb41d5815101c5 0x1caa071c01b103e 0x10bc40b844b0546 0xeac48386b910fe)))) (q (q (q (w 0x57c409801b103e 0x2ac00c41518656 0x249c26c878704d6 0x234c03d84350d4e) (w 0x57c40980d7064e 0x14d4100832b0522 0xeac1d681510db6 0xcac40d80e31036)) (q (w 0xb4c007868281c7 0x1aac190872b198a 0x9a45c785730562 0x102400185970822) (w 0x14d4411820101c6 0x54436d86f514ba 0x206c0af88130522 0x6c40f83ad0756))) (q (q (w 0x21fc27140e381ae 0x39d4482834700fe 0x139c35d86b71c3e 0x8843c384d90236) (w 0x6c40f83ab102a 0x177406b80e30542 0x1ff4001826901c6 0xc22e80d70bfa)) (q (w 0x10bc60588168037 0x47a06bc3ab10fe 0x12a200dc0e30036 0x1f9a071c3b3156e) (w 0x1c6a0a8c01b05be 0x1f9a0afc74b0256 0x1f9a148c01b0bc2 0x10d2151c01b07ba))))) (q (q (q (q (w 0x1cac48281bd088a 0x24dc25584490d6e 0x204c14888150756 0x13040af42a38546) (w 0x205400d87e70546 0x2cba0afc8170522 0x207c4e08a730baa 0xf74001881308f2)) (q (w 0x6c3f381b10756 0x175441141b182a2 0x1f9c0d884bf0547 0x178440a41b18036) (w 0x1f9c0af87690362 0x208a0afc8170036 0x17842ea881502a6 0xa8a0a9c01b0fce))) (q (q (w 0x3942b9881f0daa 0xc1d683ab0b2e 0x6c3f383dd1026 0x6c60a885fd0ffa) (w 0x31fc353892702a5 0xf7440981b10f9e 0x1f9c0af87870756 0x206c20488170036)) (q (w 0x6c3f385df02a2 0x6c2ef87e682a7 0x12dc06b881282bf 0x241c35c84ab07ba) (w 0xeb41d58a5d0db6 0x17544118291102a 0x6c3f3815f1036 0xdf4678872a81af)))) (q (q (q (w 0x3894129819d08ee 0x38c4dd8047012e 0xf7400188130aee 0x5442ea840902a6) (w 0x6c3f387cf02be 0x251204bc0d7103e 0x207c12c82bb0466 0x206c2cb80e50ae6)) (q (w 0x17542ef8823138a 0x17f400187fd04d2 0x6c3f38151012e 0x103a00dc3ab075a) (w 0x35e10e80978822 0x10543a4876308c1 0x7ac6d685fd0712 0x38c23184aa81c7))) (q (q (w 0x1ae43768cbd1b0e 0xf0c29986db1116 0x17846d689110a82 0x80406b81eb1486) (w 0x162405b845e81c7 0xb920a8c1eb0a56 0xae41588b87018e 0x3cc19e8427184a)) (q (w 0x54406f80f10912 0x7ac2c485fd0f4e 0x30b46128c4e82a3 0x17841f1839d0c0a) (w 0x2e7c0cb4153800e 0x6740d481b908c2 0x7ac22f84631ba6 0x162400381531222)))))) (q (q (q (q (q (w 0x5442f08a4301c6 0x14ac204841104c2 0x31c397415181c6 0xf0c21d844b0a12) (w 0xaec03d84350aa2 0xe941be845882a7 0x33140198df707fe 0x227c4a68153012e)) (q (w 0x2a45e786f70dda 0x234c2f085890baa 0x14ac20485970ae6 0x54413482b10576) (w 0x12fc054415381c6 0x331439685d51466 0x34ec4138825012e 0x165c2b98bd70bc2))) (q (q (w 0x25e13482b10576 0x15442be809b081d 0x1ec15d8153012e 0x165c46982b10ae6) (w 0x1044071815104d2 0x25e29584090b12 0xa94284830708f9 0x38e509838907de)) (q (w 0x20320a8c4cd0b3d 0x21741b94153812a 0xc04b815282bf 0x54e6d183dd0bfa) (w 0x6c60d183471241 0x8ce0d183fd1c1d 0x4ec12cc0990335 0x2e7460889628523)))) (q (q (q (w 0x290c03f872905ae 0x17f42bb85dd0816 0xa8e00181eb00f6 0xb4c5de848d0f4d) (w 0x274400642a58bfa 0x290c03f8729054a 0x145c130807b0816 0x17f45b087850006)) (q (w 0xa9661282b484c3 0x2cc37b889f0615 0x1e1415282bb179e 0x7f43b381eb1b5a) (w 0x9842b98da30bfa 0x369c03d85e10bba 0x17f45b087850546 0x4342058d4c84c3))) (q (q (w 0x2d8413085fd0006 0x109c67b846a84c3 0x1234001840b0766 0x174c2f084070916) (w 0x31aa130c00304c2 0xc6c18142a38ad6 0x29cc16d8008854b 0x104425a8260856b)) (q (w 0x2c0c00642618006 0xae61348e4b1722 0x432172c13b0859 0x37245d642d385a6) (w 0xc2e09a800b000e 0x109a0c9c1bd0325 0x34bc3db431b99ee 0x14c20eec1d703ba))))) (q (q (q (q (w 0x1ec15c432b8bbe 0x4240d8433d954a 0x6c615d89928213 0x78c0798c0306f5) (w 0x3cc205802c86c7 0x1fdc2ef886886df 0x1d64085823300c2 0x210420383bb02ee)) (q (w 0x2dea030caf3021a 0x1ec1298e171212 0x19dc1bd85d10baa 0xcdc246884106de) (w 0x2bcc086848906c6 0x394c1da838d03c6 0x1e5c18e80608467 0xe3419b8d390466))) (q (q (w 0x78c1b183930722 0xdf41b78831076a 0x3cc244848d1ca6 0x78e1da8da700c3) (w 0x5ba119c1bd1951 0x7241f7416f8412 0xcde00d87128393 0x186a1b1c01b0c31)) (q (w 0x6c1d7436f8036 0xeae00d869a86e7 0x1a721d6c01b0f61 0x6c30743af8036) (w 0xfbe00d861287cb 0x312a033c01b00cd 0x6c64243fd8036 0xfc600d83f087ff)))) (q (q (q (w 0x342a202c01b0ae9 0x6c0b3440f8036 0x116600d8b4082cf 0x8a144c01b0511) (w 0x6c22a40238036 0xfee00d83fa88ab 0x11c205fc01b017d 0x6c1ec445d8036)) (q (w 0x6e00d802087b3 0x692010c42b0231 0xf2c6f341198982 0xb3467941a591be) (w 0x24a452943cb8746 0xf941d644718236 0x11de04d8dfa875b 0x54a23ccc2d0739))) (q (q (w 0x175458a82df0bbe 0xc940af800888fb 0x57e10e83f716be 0xb7c0af85e108f1) (w 0x26c057847d04d2 0x54a04dc007005e 0x54a0afc60b0aee 0x177c0af839914e6)) (q (w 0x234c0028b8d03fa 0x26e16f821d0136 0x68c42784bd0eb1 0x1e5c18e83c90352) (w 0x68e1f2861482bf 0x99a0c9c1230325 0x1c5a10ec75903be 0x104179426994e6)))))))) (q (q (q (q (q (q (w 0x2cfc239431d8262 0xfde26d85068793 0x2640fc813b0e35 0x212a239c19d07ee) (w 0x66223ec7350372 0x11ce0ce813b08e6 0x124c0ce80370a0d 0x66423980990006)) (q (w 0xde0e6813b033a 0x7f401b83931bf1 0x67422680730302 0xef446f8df9039a) (w 0x25da0c0c037149e 0x1c41dd800907a2 0x17841ae400980e6 0x2406d85d3048a))) (q (q (w 0xc740ab815d01fe 0x237c09880410302 0x67452783bd1bf2 0xfdc46f4009806e) (w 0x1c601b819d047a 0x1041de827d1b71 0x8f2038c03700e2 0xdc06dcdb904fa)) (q (w 0x19ba0c0c19d07ee 0x43410482c304c2 0xd742a08245177a 0x7342e980491c42) (w 0x57418e843b0bc2 0x67409885dd00ca 0x60446f83bd00e2 0x13340af8009006e)))) (q (q (q (w 0x674098815701fe 0x237c6fc83bd00e2 0x1c600480370302 0xef403884d51249) (w 0x2601b80090302 0x43201bc19d01bd 0x6843c24071989a 0xb5c08640ff8ece)) (q (w 0x7f42fe83348263 0x57601b81cd02af 0x3fe0fe85fd01fd 0x3f607e838b02f5) (w 0x17840afc30306f1 0xe4c0ce815d01fa 0xef46fc800b039a 0x9b400140fd82ba))) (q (q (w 0x3f60e6815d01fa 0x67407e817d072d 0x3f66fc83bd0012 0x3ec2e084850775) (w 0x1cc1cb844d024e 0x37e446f80fd00de 0x141a037c009077a 0x1bc26d8073833a)) (q (w 0x378a037c06f01b6 0x1d4a06dc06f033a 0x7b40f781b311f2 0x4cc00880b503e2) (w 0x6740ae806f167e 0x7c03740118012 0x7c5eb81d0803f 0x2406d81e10022))))) (q (q (q (q (w 0x574037819d167e 0x1f646e78b4a8023 0x2cfc00880a71542 0x36e004819d00de) (w 0x744375801f0625 0x2400880a701b6 0x260ce806f167e 0x67412e812d0329)) (q (w 0xf22008c00900de 0x25b40cf8493036e 0x67403780090022 0x105c1b980248013) (w 0x17bc07b80f507d6 0x52c28184ff134a 0x18ec48087050292 0xb9c197867d122e))) (q (q (w 0x132c1a6802d0006 0x287457586c28023 0x9621d8a8a803f 0xcf2037c611153d) (w 0x36e086814f111a 0x12b207ac2b90219 0x25c08640f7924e 0x188c342802281fb)) (q (w 0x78c36740238c76 0x4b61688140824f 0x4ce0ec81d70555 0x50617d839517c5) (w 0x1fa20a4c2d702a1 0xe920a5c11b02b2 0x333c41a414f8796 0x24c455241599796)))) (q (q (q (w 0x5ee1be81b082bb 0x1a1439486431c6d 0x6060e6891082fb 0x13843f441a18236) (w 0xd2451d41b1906a 0x1ad40d781e48367 0xb3422988e083a3 0x147428f858c83af)) (q (w 0x37f44d083ba83df 0x120421341f1886e 0x2dfa122c577053e 0xc64069826d94e6) (w 0x2dfa122c5fd048a 0x34c5398e071996 0x9162fe824504fb 0x1a3400d890115bd))) (q (q (w 0x22c72b401b888e 0x2f2c1f883e50d9a 0x5c60b8816302c2 0x243445c84c9081d) (w 0xfc404286a88573 0x2a4430a81710572 0xe9c1c383850596 0x1d9c00d80859846)) (q (w 0x177c3f280b303fa 0x20443d288050ac6 0x20343ff8803088e 0x5c608f85fd048a) (w 0x353416184590871 0x9163d28805030a 0x5f20b8c40b02e1 0x1f9408d84e104fa)))))) (q (q (q (q (w 0x17746d689110ffe 0x2aa20bec5fd0bbe 0x1ca408d838917e2 0x1f94059811b0532) (w 0x24442fe87ff101a 0x177c0be8dad0bba 0x5c6205811f02e2 0x47c0b8818501fd)) (q (w 0x61412a81a482e3 0x56443b417d833a 0x5c40014159999e 0x45c0c741a5823e) (w 0x27cc1c48758822f 0x8f20c7c10d0586 0x7260ce81c915b2 0x200403f8449163d))) (q (q (w 0x87c23b85e10e52 0x204440187e5052e 0x102452585fd0ffe 0x35e210fc003034a) (w 0x7c416b872900fe 0x200c2708685129a 0x292c10f87ff1022 0xc2fe81a50812)) (q (w 0x43210fc0030816 0x20343ff8153048a 0x1f940598084848b 0x7f43b3801b048a) (w 0x36b42b187ff088e 0x87c40687a5100a 0x117c2fe840b034a 0xa1c02f40858006)))) (q (q (w 0xd441cd8bcf0b22 0xc3202fc541069e 0x13d41cc421f8ae6 0x9165398e2513fa) (w 0x14c411d8cf71c3d 0x18ac387810d012e 0x102c2fe80691a8a 0x368c6d385410006)) (q (w 0x25e30485b90c16 0x1bdc0b686330179 0xb345b480cb00fe 0x25c1c487290896) (w 0x1d9c1be860b0ae6 0xc20587ff03fa 0x368c6d385410bfa 0xff)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917043),(4,1761313),(6,810744151738220686),(7,98967590600851),(8,4746383458970722347661785047441430),(10,6862733778807379189785),(11,14362787926),(12,8670811983990337093746),(13,6510953098417758832383788214124573),(14,100067303481398),(15,29319845722928918156222486),(16,12323433926726932619278),(17,583992998906572181208902639073678942453770),(18,72846488039968137544138784),(19,15704932439),(22,1917106),(25,100617059295367),(26,34155991682703462462791694),(27,1843233),(30,119309226369078),(31,931042135182645058132087799841),(33,9150670557277314531480),(35,16175079584),(36,12214255649),(38,9150598470542459920441),(39,247724369865023502),(40,14508844018487257410486286),(42,62266321312731443424788495),(43,871577493332486215196691660830),(46,8855364976076176875535),(47,7464226349789387355821755966365730),(48,131953945895024),(50,1035951070201561121),(51,2028369718219765427300904573444102),(52,1116994972370288697),(53,1121528814138654798),(54,31133049944360135990435854),(55,36573252922531324474163222),(56,1085460979356147758),(57,15101263905),(58,927828394523099279),(59,4464359791308229099552),(60,9150620991290315456632),(63,41210936217157695472281809754551222303),(66,9150593969138767757343),(68,100067639189619),(74,1080966727188471920),(77,1058469619772547207),(78,1080987066475348001),(81,1116992773749678110),(82,8264929562377642434593),(83,113810192195723),(84,1117021912754937976),(86,13825966251),(89,1116994974383554617),(91,9150666050926625734753),(93,36574286196933771584536593),(95,1072086300081431446061037387807),(97,277330306866150144393750110242),(98,6715330995445109481526),(102,299615645461932311582196629529),(103,123707273224246),(104,34155069241904340769439775),(105,1974445),(106,176477522550806),(107,1058448729051619495),(109,581888338956181413760757661727),(111,1843360),(112,849263441162063704976221536281),(113,1013412731234263193),(114,1085496717980688559),(115,1117024661197946937),(116,12618036865013010325535),(117,116560246309013),(118,128655343878160),(119,14362001441),(122,129205166784558),(123,231453103939606),(124,36574175471427284195606553),(126,71031992785139793660796974),(127,102265185525793),(128,234),(131,16711524466),(132,2914833287466688176153),(134,1425454),(139,10551785325735635435527),(140,31133418915283602346598425),(143,1892466),(144,931042139757982528365619109949),(146,1917111),(147,131950657454192),(150,8892366574258851537069),(151,1080950781651591198),(152,132503030603822),(153,166029410197518),(158,10671538315),(159,8265069173412978876431),(160,1085496714960543858),(162,123708548259985),(164,1085497266796880017),(165,581894085006847395835221893143),(166,4169211884478937686041),(167,96723215973965198516518944),(168,1085497266796888209),(169,8855473085561743728755),(170,5030631862445306618670890688569376),(171,123157785501729),(172,871584749913088770774127009824),(174,26296202859673312393682958),(175,56826413423925238221127795),(179,17530678889124769464139782),(180,8264798949741574537249),(181,8855364983772758269967),(183,93696215596118192817561625),(184,1117021915707818015),(185,13097638680886774136866),(187,1121506819476496499),(188,2040042),(189,6973666422837597175822),(190,132506250911775),(192,12483182678),(193,56523849616824346274431007),(199,1080987617304387608),(201,5866771764703640297614),(207,123155503128600),(208,837732206544936983),(209,247603725516224686323537100806),(210,136354945515551),(213,13893058742),(215,12147990642),(216,792356587435848585646619344928),(217,36573216024536827440652314),(218,1085466478256726191),(227,1058469622054068339),(228,1013423726216323105),(230,1761394),(231,4464382312055279190038),(232,1085492316041617522),(233,4464508412844845613088),(235,15200662114420499152913),(237,247723820377620494),(238,1612415116274950179),(239,8855473096552094556231),(240,94018043199622),(241,16107331696),(242,124806650757288),(244,103371644007166290231492695),(245,2039994),(246,92918531571846),(247,202317723639856),(248,1117025214511054963),(249,8892389086205579812896),(251,103371643899063401802555471),(252,123155772473377),(253,1679475),(254,12483534963),(255,194621209395299),(257,86743637538542289527496718),(262,86871888371745),(263,8855274878243026100282),(264,10847144912192706764806),(265,8892389113149185663090),(266,1013396788047192097),(267,10604478497),(270,6937178365188563638535128731017271),(271,1657454969026912360),(272,1040434328931033134),(273,1035927981531660455),(274,136349911810081),(275,129205167079470),(277,8264938578374533824545),(279,15772000427),(280,39881505337842623694847602782835703855),(281,96217939026065),(282,92919940833326),(283,1950120765085311008),(284,8265105228602035347534),(286,86871620321313),(287,911198830801286066893874798640),(288,1360149213027319846),(289,136903694860366),(290,9150670557278186717340),(291,9150670557277851328681),(292,1657452763561164847),(293,12323433960810652237838),(294,2039922),(295,34153888569210582989979662),(296,118210050646062),(299,9150512881256066441231),(300,87421241925767),(301,10994736881380184383498),(302,123155772538913),(303,87421711753358),(304,14429347855),(306,15237370936289686577183),(307,12618117929805699014681),(308,8892389089507538174006),(309,8671005642625087955083),(310,8892389091706561429562),(311,4464630027627306311705),(312,9187537022175688433817),(313,1116979579207491614),(314,4868347825001918953402195382108247),(320,837736058795597913),(321,1058448728984215667),(322,1396146123604959254),(324,1012721392360838498943123038222),(325,851283144514666529),(327,579418808948415062281202778248),(328,118208171483271),(330,1013396787845799966),(331,1035928528602734689),(333,299615645461887276137289482254),(334,9150666053128802877545),(335,1085496716772622480),(337,569514684466311547505743290383),(338,100067571810419),(343,62265066808017147323080719),(345,1945617168411000880),(346,8892389086758758916231),(347,257522661221303457866307723295),(354,3813556026193075980536481566605326),(355,10994750418568285085706),(356,34155954825249060334985233),(359,5030631862445970836595770831593519),(361,97318121644078),(367,1499250),(368,131953275027600),(369,6789194545579405934697),(370,118211392823431),(375,16711647346),(376,4169319978016350322705),(377,7969808679346279465096),(380,102816485367922),(382,31133049944360135990435857),(383,102816350888050),(384,128655344189586),(387,132506251927705),(389,7600882812768327278739),(391,1916979),(392,113643491678320666228826199),(394,57128644883333045166456966),(395,8855256894083166822423),(396,1085496718316134569),(397,1117009269646254195),(399,15704998070),(400,1657386792527716369),(401,1657386792527724591),(402,72844680538322124993282214),(404,12617932914),(405,127006076198966),(406,12550856877),(409,9150296712869919252510),(410,1008908581581832225),(411,14942407690241203429452),(412,2213861508018545573910),(413,1117015862554853409),(417,842271545871089778),(421,65289410679054060817121415),(426,3793263735438554786575352534868118),(427,123708749635737),(428,911196410293036462894704099358),(429,15705006261),(431,16443531378),(433,1823976541990764550),(439,1841990940500246534),(447,16443416690),(448,129205099151418),(452,15100747921),(455,1745010),(459,8264852994036614610977),(462,117661972447347),(463,14295728242),(468,1117025214511390835),(469,1824012830304206920),(470,247613398103517339262421909510),(471,1837523629186318408),(474,1204338),(475,1695859),(476,113811534536819),(477,14228750536),(478,123155906756641),(479,15100797085),(482,1466482),(483,123154967150625),(486,16376529130),(487,720663361822531719),(489,8560329705973458714759),(490,16443138162),(491,1544801199621603384),(492,130869909533786226404089873),(493,91277921235013572783104045),(494,1695927),(495,1117019165787865203),(496,4464580488583308574742),(497,134704536895603),(500,871584749544235018415329902624),(502,93469830922286),(503,1769933346462318598),(504,14351814606019314769930),(505,36574175475925384050245657),(506,4381525416582241217224683948228744),(508,96767157788718),(509,15053052125886106181711),(510,15089589791726120427526),(511,411077715827796721407849408258558233034758),(513,34155733468823775514845216),(514,4021867640762111950892),(516,15436898419),(522,123706803478673),(525,1058448729051324530),(526,227054520492102),(527,16712040562),(528,1917042),(529,15839436914),(530,207),(531,136355281272947),(532,151046518514938761147261861910),(534,113810125013127),(537,136355281313907),(542,13691846770),(543,8892393622245163237532),(545,132506922688573),(546,10738720783),(550,119311441690777),(551,6936818046562150269043),(554,247617025176164644919093821456),(555,1117016413384679539),(556,1072086298937728802744458010638),(557,103367622153040725921095702),(558,279804675603033005058632851490),(559,123157785501792),(560,102265185525790),(561,9150593984536695955545),(562,851280397144834163),(563,8633918495293162176626),(564,2007154),(565,842273197286113395),(566,123709286916241),(567,61146921975065661993044060364001869858),(568,3210048751038095417370),(570,1121528814205804689),(572,72543851175594499534618739),(574,1035951069262037025),(575,11806974655894640771104),(576,1008923428546789520),(583,132506252378321),(584,136904298930380),(585,123155504037921),(587,123709622419609),(588,136905037021384),(589,132506923507916),(591,132506252402848),(593,136903761952921),(594,98968060395688),(596,132506252411092),(601,842273747646120104),(604,1085463728806281351),(611,98967590625448),(614,132505379938449),(615,13691846803),(616,98967926169768),(619,58490798614119928183282294438897123358),(622,16175161405),(624,11807001703885046210592),(626,184174036697110),(628,1080950775276232734),(659,4169216388078565064718),(660,1080977165501472815),(664,102266796138550),(668,34156139337725794039750688),(673,130870020268305410135810080),(675,963870386419859479),(679,1085497268072161425),(680,4169450593403881783310),(686,1117024664621465768),(691,132506923434153),(700,15772115117),(702,1080987069696835665),(715,1062978719843836079),(741,34154220687175000105730080),(768,224308023345210),(778,14315123789751604543522),(784,12618009843414642122777),(785,3514655),(786,3547439),(791,3481873),(795,128655411011631),(800,3416349),(801,3383583),(805,3547423),(808,14794739135668052885538),(810,219909976834106),(811,87971601784979),(812,3186983),(815,1292599619347546137),(816,3186987),(819,2213825487468602114080),(821,3481903),(827,10671513742),(831,3547447),(839,2066251526631850197006),(853,16711639221),(857,1117015865104793657),(858,16174653597),(864,1035908187906162790),(868,3023201),(871,1080944184179867760),(875,3449191),(876,31435871654542306642878486),(888,34155991682695765881520145),(889,1116972981198831736),(894,132506923434160),(909,87421711753366),(930,15772000413),(944,1441184320109936669),(975,927821796849270862),(977,55012028466725677159202870),(980,7896026202252887867535),(982,2040035),(986,1008886590141939808),(994,4169450593402606714912),(1024,9150593984536695742522),(1029,15704998003),(1060,1008905284121591904),(1093,3383655),(1097,31435871654537908059422734),(1098,9150621011627119288416),(1099,9150621011629736509529),(1100,69518842983037269615321177),(1102,9150666047626010296409),(1103,3547457),(1104,2941215),(1106,3449209),(1110,3383599),(1117,36573843362457421347078166),(1118,36573843430029008950460454),(1119,102815075917981),(1130,11142297321521979711530),(1131,4169450606595873783822),(1132,1441214006924009504),(1133,14206428078128464511811598),(1135,123155906691105),(1140,1396182408629731366),(1141,14508844018487257410519054),(1143,132506923630800),(1146,2213825479221526577166),(1147,12550815901),(1152,3514721),(1153,2892097),(1154,3481935),(1155,3514703),(1160,14362820694),(1161,1657386792527921199),(1163,3383607),(1164,4464634531777025081376),(1165,2629943),(1166,2029358041783033077782),(1167,2810167),(1168,195611453197918226425913270294),(1171,3449175),(1174,3383639),(1183,9150593984536427307062),(1188,113811198828694),(1189,2213825487468333629454),(1190,3383631),(1196,100616052662419),(1197,1035930179346415677),(1199,2066251526631850164238),(1200,14508844000472858901004302),(1201,9150670557827942449320),(1203,3481969),(1208,833263249520951440),(1220,16710942806),(1225,2213825487468602064910),(1231,136349642858551),(1232,16175161557),(1236,13208332681418425950255),(1238,1998957),(1240,72846488503903778604712080),(1244,13872496541113814548536),(1245,132506923581610),(1248,16376537323),(1249,16710811702),(1250,1859767),(1254,2213861520664204410902),(1255,958573),(1256,1933493),(1267,1540205),(1268,892989),(1274,131951059410991),(1287,87971601719435),(1289,15101141152),(1290,4169432579003828797472),(1295,2066283061725987340310),(1298,3247018787734728949782),(1301,16926990841650492131688462),(1302,132506923581613),(1309,26296202859679909463449626),(1310,13577312604388730871887),(1313,113262180851790),(1317,1085496717980680366),(1318,4169450606599229530182),(1328,9150670557277784318166),(1333,4464580488581496635424),(1335,1504258906229702735),(1336,12322934004627232448591),(1337,16175161525),(1339,11806425144171730042905),(1340,136355281076403),(1345,123708816728209),(1348,36574175471422334782791712),(1349,72846488431799447536992288),(1352,15089945614031377539106),(1355,11807033199947459985440),(1356,4169450606598088679494),(1357,1745084),(1361,1544801198547599392),(1362,10551929453568162258958),(1378,1540287703315832911),(1385,6973639401789924311054),(1391,12987052816778589241376),(1395,824246703410585742),(1396,108211921663782136115421254),(1397,227055057428502),(1400,136351656902713),(1407,14905419600110645796898),(1409,12550840490),(1414,1040428282691068039),(1416,87421443268750),(1419,92918531612806),(1423,3579064711052628590606),(1428,1450157),(1430,1040428282691272873),(1431,16645005492),(1433,1616854393935208518),(1435,103366643679391),(1436,1117025214175502509),(1437,1008921229322158224),(1438,98416425255046),(1439,118208238706835),(1442,788210208669253766),(1444,1441184319573041169),(1446,11031603344631304355874),(1450,4169234402477342982158),(1451,6973085458485666381838),(1453,963870386017198219),(1454,8486511180284925698087),(1458,927828394320977935),(1459,12322888959833724805134),(1460,13577312602188029493265),(1466,26296202859679909463449614),(1467,1504264404458921998),(1472,788217906391621767),(1474,810742502202261534),(1476,87421443252359),(1487,788217355763310608),(1488,8892389113697934983342),(1501,10551893420373029634070),(1507,8892141388779454971934),(1512,13577348635934797389871),(1513,8892141388778314014750),(1515,12550750365),(1519,136905036882101),(1520,1121528809910419486),(1525,1360130521329647633),(1527,255041945181199821217651351566),(1530,9150404799260976144438),(1531,74959009283906837427200087),(1532,1117015863091470423),(1533,1117015867252736089),(1534,1080981022584717456),(1541,15101263953),(1543,127004197142558),(1546,8855364996965891448886),(1548,7600878300365559554063),(1549,12987016787981637378080),(1553,1441218405239021600),(1556,108202698242195238399959087),(1557,1116992773615460380),(1561,100616052662425),(1562,6752296548333794738314),(1567,1116991675178483832),(1571,9150548930945954291766),(1572,13872496542763753201720),(1578,1540287703248658454),(1580,8486430102296889712670),(1582,12550840498),(1583,2213861516815712436238),(1585,103366643802285),(1587,927840490828922958),(1589,8486430115490425069607),(1592,8633918495293699080326),(1594,963870386016215063),(1596,2951834862555524055054),(1597,9150620988537844391975),(1599,1504245710949048351),(1600,12322888959833657434143),(1605,1441214007192444960),(1608,23878056036510077672480790),(1610,252227419736555537),(1611,34154183771167204275593238),(1615,129205167022126),(1617,96768164479022),(1620,96218006151313),(1621,1058442681200550027),(1626,108202661326189092844003375),(1630,1657386792259280913),(1635,3579060206902842753046),(1637,1085496718316142761),(1641,3210003715043029680153),(1646,10551893420373096783894),(1647,86441406191725022686732313),(1657,1116992772810154000),(1659,15906488491),(1664,1085496718316085393),(1667,31133418919791602235465760),(1670,1441182670641168413),(1673,11843201539279130247199),(1674,29319661111355401872654367),(1686,13872496536165609562167),(1689,1117005969499996217),(1693,1008919576698273825),(1699,136355146842232),(1701,128655344189494),(1703,129203958857862),(1709,871584749913088801011032358944),(1716,4169432579003828666385),(1721,8855328947281171587153),(1722,824246703410520199),(1723,87421711687819),(1724,1504255607157432334),(1725,824252750724522122),(1731,102264246001680),(1733,102264782872600),(1738,9150548933144977547322),(1742,842273747645841542),(1743,8486466127797655748697),(1745,126456320385126),(1747,131953878524016),(1749,9150666047630171045977),(1750,136351925076083),(1752,7600743172038122463310),(1755,128657894359136),(1756,86871888822305),(1757,1080947483117223969),(1758,100949475365906288218857486),(1760,39881505204134218898388170430679998496),(1762,7896026206101245640843),(1765,1950091078002802717),(1766,87421443268753),(1769,34155954870290006558760992),(1774,846779546564903046),(1776,129208052138062),(1777,10738720907),(1778,837755302798901281),(1781,1008919575892967457),(1784,8264798946442770391065),(1788,123155906789409),(1790,132506923376816),(1791,8855364983771751915550),(1792,1441214007192518703),(1793,8486322008206566809616),(1801,842269349062525062),(1803,8855473083357954695207),(1804,8855473083353726836775),(1805,4169432578454072852497),(1808,1117015863494377505),(1810,16175161532),(1811,1121528814205796521),(1814,96768432914478),(1817,4665484102188652763256395961466894),(1820,716156463458951214),(1837,1085462078800461854),(1840,128654538801323),(1847,1058448727910498350),(1849,123709554942109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc302821f0a09 0x259c62485ef0b72 0xe8c344868b114a 0x1bdc5b440978a82) (w 0x4340c7872907b2 0x1a41a981530712 0x150403f80970166 0x102c3ff82451b4e)) (q (w 0x7f46d188050f4a 0x6946d680030bfa 0x91c109407f810a 0x182c0908608810b) (w 0x72c2368508817b 0x48603f82de8197 0xca20b6c3d50799 0x308c01681cb86fa))) (q (q (w 0x46c25f80d509c2 0x101c24d84a88427 0x84c401831f071e 0x84e3f289111022) (w 0x87e08d84bf07c1 0x1d240a282fd0e51 0x102c00a843d0ffe 0x87c401831f080e)) (q (w 0x2cc109880d0a82 0x73448881210fca 0x1fc0d288111012 0x101c6fe843c802b) (w 0x182c1af8ba08427 0x273210fc5771382 0x8ee61587650342 0xb5416b805511e9)))) (q (q (q (w 0x84c10f814b0576 0xed448883010816 0x6140d781cd0d6a 0x214c4828a7080ab) (w 0x1cf425883890d6e 0x20d43ae82f10786 0x1fec2058cd30236 0x87e4368d4710ee)) (q (w 0x308c123cc1515bd 0x1aec496889f0d86 0x29aa12ac4bf03d2 0x102c3fa829d0692) (w 0x1fb212ac4bf04aa 0x102c0a581cf019e 0x244410f82550602 0x8ec02a81cd076a))) (q (q (w 0x5941b683690242 0x6940c280150bfe 0xdf405e401580fe 0x2f62298d6880ab) (w 0x212c3aa83890e69 0x87e16b81f282cb 0x2cea11dc4290671 0x37f437e8151091e)) (q (w 0x244212ac5770846 0x21b403f81cd00da 0x1b609087fb034a 0x95c0a4c1490219) (w 0x15dc211806d011e 0x1b6215807f1a8e 0x116c3f680cf0489 0x10ac270814b0fe6))))) (q (q (q (q (w 0x7344888645124e 0x69403f86430d0a 0x52c0c04257863e 0x352a0c0c42b00fe) (w 0x62c0c081a18342 0x5403f806d04ae 0x102c41a406d8242 0x102c0d841819a8e)) (q (w 0x352c17381b28363 0x73448881b1005a 0x52a0c0c07f0302 0x6840e689110816) (w 0x60434286430316 0x48400a807f00da 0x1fec1e1847080db 0x5409081a510da))) (q (q (w 0x116c60d88688303 0x1acc11d41a1897e 0x53a0d8c8030fda 0x1fdc3a380550712) (w 0xc2454840558fe6 0xe9c402880d0c02 0xd24611823b1476 0x6840d8865f00aa)) (q (w 0x1a1436181dd0302 0x229449386d712ce 0x62c32286470c86 0x10ac0e689110296) (w 0x1fc0908015034a 0x8ea02ac56300da 0x1fa43ff8d330296 0x734488840b00fe)))) (q (q (q (w 0x1fc090801500aa 0xd2451d891080ab 0xb46a581cd05ce 0x5409080551a8e) (w 0x108c254401580fe 0x159c21184cc80ab 0x139421a406d8aee 0x3bc1e181870312)) (q (w 0x3154032407f8012 0x48600480ef030a 0x1ec086822b01b1 0x1aec32581911776) (w 0xef4020819d0242 0x52a020c18511be 0x36600480ef05be 0x1bb430285b9007d))) (q (q (w 0x1a9c4a68573114a 0x10421d842f1532 0x209c1e1807f01b2 0x3884032800901de) (w 0x22541da8411072e 0x1d14424806d109e 0x36dc46f8217035e 0x540d4818501fe)) (q (w 0x6a46db840b034a 0x101c1dd403f802a 0x1424509804197fa 0x32a03fc19d01da) (w 0x1fc06cc217071e 0x61401f80ff02fa 0xfc0e48015034e 0x5600a8185042e)))))) (q (q (q (q (q (w 0xfe312813308b1 0x45a03fc20f0ffd 0x128c3a6408b8116 0x45e0f5801481db) (w 0xb0c4c989e911ad 0x15dc23a86fc8243 0x15dc20389b08267 0x53e6d888348297)) (q (w 0x26e20bec3d704cd 0x20b441a899f029e 0x10c02a41819062 0xfbc31640558aee) (w 0x43c57540918122 0x7dc0c041858e9a 0x1b0c362892d114a 0x6064888bfb0a06))) (q (q (w 0x5be0b785410eb1 0x88a0c3c5410439 0x2bc08641898542 0x2ae055810c815f) (w 0x43205ac2a10169 0xb54086418b8562 0x68615082dc8323 0x43204fc09f0219)) (q (w 0xab408640b18162 0x69e15082e0834b 0x4320d7c2a112e1 0x2cb408641b1968a) (w 0x7265c0810c8367 0x4320eecb390219 0x2e7c086420f978e 0x8ae4a4810c8447)))) (q (q (q (w 0x43211dcc350219 0xa84525425798c6 0xa1e1508c7084fb 0x43214cc2a10629) (w 0xa84233429d9956 0xac6586810c855b 0x398215ccca90219 0x3408642cb8542)) (q (w 0x7600e810c801b 0x43204ac0950219 0x39408642d18b2e 0xb5625c810c81cb) (w 0x432019c0330219 0x6d408642d7864a 0xa7e150829e836b 0xa3a00cc0190219))) (q (q (w 0x1054086428f8542 0x9d6150827485bb 0x43203cc0790219 0x384c08640a98152) (w 0x4b6096810c85c3 0x432135c26b0219 0x135c08640a5814a 0x35e06b810c85e3)) (q (w 0xc2a0a9c1530219 0x8cc08642fb8542 0x26e04d810c8467 0x43217ec3190219) (w 0xa840c7410d843e 0x3be00480ee831f 0x6740ca87a9032d 0x2b14077421f8012))))) (q (q (q (q (w 0x1c3449689011836 0xa862a085ef0e0a 0xa8425f81cd0f15 0x1e5c230840b0f12) (w 0x28c3c9879b0f1a 0x1182180c327002a 0x83c0f94303802a 0x2f4c0a841f38282)) (q (w 0x1e3410688df0282 0xbc400b420d8aee 0x24043c6810d039a 0x108c10684e10d1a) (w 0xc9c18083030aee 0x5a107c0150f36 0x9f40e6850f196a 0x1384342888b041e))) (q (q (w 0x15dc1938423041a 0xc04181840b0f12 0x83600a879b0f26 0x6f46b9889d0a05) (w 0x328c0cc80390376 0x1b0c1d382bb07f2 0xaec65140398d0a 0x70415c41998402)) (q (w 0x236405e8d8b1b0e 0x1d9c19a801b019a 0x20343ff854103fa 0xd2440288031012) (w 0x102c10685630bfa 0x9846bc40cd9b5a 0x4343428729129a 0x200c40887ff09c2)))) (q (q (q (w 0x102413e83df0012 0x17f4066840b064e 0x2a240e68800819b 0x6f640883270166) (w 0x6c2100c3cf0de5 0x27c71c8b890246 0x3e405e87490e52 0x1fe404807f0a82)) (q (w 0x19fc4748199074d 0x29ac3878365113e 0x73400b84bf1a5a 0x88a07cc349064e) (w 0x150405e80f9076a 0x372c3b940bd8692 0x6041f4825f0d9a 0x83419380cd039a))) (q (q (w 0x48e205882d088e 0x48c05583b50d81 0x3341a4807f017a 0x834205832704d6) (w 0x2f61da81b080ff 0x48e2be8d690e61 0x20dc3a88bfb02f9 0x27c5c480bc82fb)) (q (w 0x20dc1e1812302fa 0x212c4138895039a 0xc9c135834900fe 0x1fe10680cd0816) (w 0x227c01c87610eed 0x2e240c386bb125a 0x73400b8d070afa 0x1b3c05580f90502))))))) (q (q (q (q (q (q (w 0x213c0f188691062 0x3341a4807f101a 0x834193826b0816 0x195c05281b08073) (w 0x6740db819f0392 0x72432b87b480ff 0x209c44a83c302fa 0xd2403f884b109e)) (q (w 0xe40ce800901de 0x834193826b0816 0x1fe1da86f28073 0xc9c10680cd04d6) (w 0x107434240bd8072 0xf0c12f877b0ec2 0x2ac0e680170302 0x214c41a8447017a))) (q (q (w 0x334205886d10ee 0xe44088327041a 0x7345388016817b 0x2d24342894d01f3) (w 0x97c39e877b059a 0x267c03f80ab1712 0xc9c13580cd017a 0x20d44368811041a)) (q (w 0xe443b88530816 0x27c12f819e817b 0x2f419d8225036e 0xe6106803910a6) (w 0x6f446a836b0b95 0x1a1445682c30412 0x7341f440bd91b2 0x240405e882d088e)))) (q (q (q (w 0x102c06688d90d1a 0x247c10e41238072 0x15f45c4886902de 0x5c1e18d07117a) (w 0xd243678281039a 0xc9c70b886903c6 0x83409184111062 0xe420580cd0692)) (q (w 0x212c05e884e8247 0xe406683490246 0x48e1b288e8817b 0x227c33f87ff1c02) (w 0x34b445e870f0786 0x12fc1a485410412 0xed41e786c082df 0x5f60ce847d0822))) (q (q (w 0x1ce420883cf0d9d 0x67c0be816f03c6 0x67410681b9036e 0x102c01c80bd01de) (w 0x130c1d6416f819a 0x4740438b330976 0x224c61488bd022a 0x225416183c30db2)) (q (w 0x212c4278b5d104e 0xd240b787b3108e 0x102c19380bd01de 0x1ab407c40bd8072) (w 0x20d440883270a86 0x3e643b82c310da 0x1ec0c984110401 0x8940db8bef033e))))) (q (q (q (q (w 0x3e40ce80ef0676 0x21dc43684470586 0xe405e8853106a 0xe6066820d0816) (w 0x9625f802515bd 0x2f60e68a6f002d 0xcdc29f86d115d1 0x10ec22088ef1516)) (q (w 0x209c39883c3017a 0x240401288471096 0x1a14346894d1116 0x102c1a484e1021a) (w 0x73400b85770ac6 0x2f619380cd0072 0x124c1e386570149 0x2f40ce84230292))) (q (q (w 0x33410680390aee 0xb54539800c817b 0x9ac05e807f0156 0x34c066820d064e) (w 0x3340e6407f8072 0x212c65a8826817b 0x102c05e8017004a 0x1a14346888b1202)) (q (w 0x15dc19384e10692 0xe403f827d0a1e 0x150c36e8cb4817b 0x9540e682bb002e) (w 0x2044436840b106a 0x143c0668327017a 0x2f601c807f04fa 0x37ac0a082db18cd)))) (q (q (q (w 0x110c2f640f99a76 0x222c44f87050742 0xaec07c8cb50dba 0x9541a480ef01a6) (w 0x6dc25f819f02fa 0x3e613e850f01de 0x227c33f81230741 0x32d412a86dd0576)) (q (w 0x200c4258b5d104e 0xc9c1a4840b01f2 0x9f428780cd041a 0x2f4077803900fe) (w 0x5040368c3e80ff 0x2f403f833b044a 0xe6066803901a6 0x32c390812f0de1))) (q (q (w 0xe0c304875f06fe 0x1e5c2a0809706fa 0x1fc0f9824480ff 0xe4230840b0f12) (w 0x5405187930f0a 0x36402040bd864e 0x11c284840b1426 0x2f4020c19d01fe)) (q (w 0x74412240478072 0x1e2403f827d010a 0x1e1401c84610816 0x1e4c02383270146) (w 0x10601c8041002a 0x6fc24f83070085 0x37c01c40439ce6 0x1ca42a08e1a808f)))))) (q (q (q (q (q (w 0x2f6404880d0ffe 0x16e42b984c50175 0x1824305873f0e3e 0x2ee04b837d0706) (w 0x1d6410e84c51545 0xd2405e83490176 0x16e44d687c48177 0x1cd448c82cd0896)) (q (w 0x21a4416895b1b3e 0x17f40e680170176 0x11c0e181c5017a 0xc9c1df83490816) (w 0x912023c0390082 0xe402380bb8086 0xd5c6f240418082 0x11e0fd85fd03fa))) (q (q (w 0x284c203849d0775 0x1040ce80cd8a0e 0x51c06040418072 0x5d41e1844b095e) (w 0x8142058067106a 0x24b4320862f0416 0xbb4174836d123a 0xb3434286870d16)) (q (w 0xe0c3b0810f19a6 0x1343bd875d0e7a 0x5c0ce81c3038a 0x36b40e680cd077e) (w 0x204401c832710ee 0x218c3e380150f36 0x1e6c05d804110da 0xe600a80390082)))) (q (q (q (w 0x124411e8a831b71 0x1ca2020c07309d6 0x200c19a81b90466 0xe60f5803880cf) (w 0xa7415886770361 0xaec1668d87013e 0x7f43b3801b074e 0x2cc40687ff0f0a)) (q (w 0x158c40288031022 0xe420585fd02e2 0x5c42304073864e 0x177401c40bb8072) (w 0x9bc087806e8183 0x101c1ab8d8b1b2a 0x5c03988110166 0x17f405d83270182))) (q (q (w 0x2ec2fe806680df 0xb74394406780de 0x2ec0fe8767035a 0x19e2fe806700de) (w 0x5c037c9030049 0x1be03784e080e7 0x15dc27085dd00e5 0x200c40880b3064e)) (q (w 0x9b2039c039064e 0x19c01c80d305fa 0x6c1c040678bfa 0x204440285631006) (w 0x30608780f68177 0x362c2ee80171b2a 0x1d9c05d81fb06ae 0x203446c81fd0d12))))) (q (q (q (q (w 0x19c23083270166 0x19e2fe803902e2 0x17f403381fd0669 0xe40b88461008e) (w 0x17f4039406780ce 0x10c21f407380ce 0x1cc03380d30aee 0x17f401c81710f0a)) (q (w 0x1e12033c1570087 0x10c01c8171008e 0x2d6a021c5fd00ce 0x10c08f40678382) (w 0x124a01cc1eb0072 0x27c0ce80a50cae 0x128407d839c8087 0xc9c18f407382fe))) (q (q (w 0x15cc20f40398072 0xdf417740a58a72 0xe429840a5814a 0x103411d822a8167) (w 0x45c3c140b18162 0x3665fb8dc08177 0x2ea07cc3dd0355 0xe418180fb8baa)) (q (w 0x5416f8782821b 0xe407d810d0072 0x2ee01c80ba81f7 0x177c404411785be) (w 0x17f42318a431ba6 0x2cc2f0891101f2 0x48e22f81eb1b4e 0x732097c0b51621)))) (q (q (q (w 0xe400e41418246 0xb7c0a3c0fb003b 0x29449f41498246 0x1fa460a87f31a0e) (w 0x52409180f90072 0xb7a052c1411222 0x47c05281418246 0x5043fb40a58246)) (q (w 0x1fb2052c039014a 0x48c01c80a505be 0x48e0a980b2814b 0x2f403481c308ad) (w 0x17f407c80a51022 0x2f6091811680d3 0x2f409182df0039 0x1fec0268096803b))) (q (q (w 0x2ec6a581eb019a 0x33c3b283830fe6 0x29401c87f70fca 0x1bdc1b38236809b) (w 0xe245b283590242 0x1504161807f04e6 0x1e4c3c287890f2e 0x3e405280150f36)) (q (w 0x1fe0f5810d003a 0x1bcc488838901b1 0x256450785e11aea 0x74026807f038a) (w 0xb7c03f8069014a 0x47a00ec1eb009a 0x177c00e80390a62 0xd4390401d803a)))))))) (q (q (q (q (q (q (q (w 0x13607f801c806b 0xe4034c2df0091 0xd2026c01d009a 0xb7a01ac78916ca) (w 0x6746ba80b708be 0xe400e8049009a 0x10c161829a80ff 0x11f42be8ae700f6)) (q (w 0x3e46f584930676 0x7402480ef033a 0x11c026807f0072 0x12416f801d009a) (w 0x1242ef801d0072 0x1b3a021c039003a 0x78c0ce8d75141e 0x7402480150f2e))) (q (q (w 0x1c6c3bb40478072 0x36ec39c812b035a 0x12400a8797008e 0x7ac0218039003a) (w 0x760838be0802b 0xa74021cd7b0335 0x3ec04f80b300e2 0x11e40580150262)) (q (w 0x6940c889d10019 0x7742bb89bb0296 0x1ed2026c01501f2 0x10240264071852e) (w 0x52023c80b008e 0x202c023840904fa 0x1361d58afe808f 0x11e02385df0165)))) (q (q (q (w 0xefc19582451015 0x11c07d80150072 0x35d46bb8df0808f 0x1fe0ce8493033e) (w 0x792023c1eb008d 0x9f403682d913a2 0x1c9c6a582550aee 0x244449f8d070892)) (q (w 0x3e43f48015039a 0x11c01c87ed028e 0x541228d4a80db 0xe43f9806d019e) (w 0x5402382de802b 0xe40348047023e 0xd8400ac1eb008e 0x16f42dd845c8073))) (q (q (w 0x259c624823f0b16 0x1504344868b114a 0x1eac414882708fe 0x15cc6998831106a) (w 0x11e00a840905a2 0x253400b826116ed 0x28f452686ed0786 0x18423540698a82)) (q (w 0xfea030c015193e 0xa242188c490b76 0x984321894d114a 0x11fc00b86850d12) (w 0x1ecc3b786b301b6 0x1a43f6878d108e 0x11c03c80151bf2 0xb442b9840b00c2))))) (q (q (q (q (w 0x327c2048bd71bf2 0x6c23f4047802a 0x212c034c7730692 0x1fcc4368855105a) (w 0x102c6fc8061008e 0x5464f856317ae 0x36c0e68824808f 0x102c69987e90f12)) (q (w 0x36c4204061802a 0x1fdc0e6879701ce 0x12fc683406d802a 0x25e22381cd002e) (w 0x1acc0e680db002d 0x27e00a87ed0f1a 0x5403680970151 0x21b442a8068812f))) (q (q (w 0x1b404f80970fe6 0x158c5eb8df900c2 0x11e00a8047193e 0x18600a80fd0129) (w 0x212c41684470aa1 0x102c03d82bb00c2 0x35c2b98e6f0316 0x25464f840905a2)) (q (w 0x11c16f8015008e 0xdec07982a4808f 0x934030c015193e 0x11e02385d5008e) (w 0xe4c47b8cf714f1 0xbd400a4069802a 0x25e17b801480db 0x5204fc2f90029)))) (q (q (q (w 0x327c00a40a5871a 0x2ce1a180148153 0x5205dc3770029 0xe4c00a40bd86ea) (w 0x33e1bd8014819b 0x5206cc03904b5 0xdc400a40db85fe 0x3e6131801481e7)) (q (w 0x5207dc3910029 0xe432a40ff8836 0x4362bc8014820f 0x5208bc6ab0029) (w 0x2f7c00a4121889e 0x4ae5eb80148247 0x52098c4b30029 0x95c00a414198ba))) (q (q (w 0x52601c8166828f 0x520a5c2870029 0x377400a41538532 0x59e156801482af) (w 0x520b7c2270029 0x25400a4171966e 0x3960728014812b 0x520bac6370029)) (q (w 0xb5c00a417d8506 0x606235801482ff 0x520c3c8f70029 0xe4070419184e2) (w 0x60e0c1801481c3 0x520c9c32d0029 0xa2c00a419986b6 0x6600c8014834b)))))) (q (q (q (q (q (w 0x520d5c3550029 0x2c0c00a407980f2 0x6c645f8014835b 0x520dcc2c50029) (w 0xe416341bd85c2 0x4b609680148073 0x520dfc2510029 0x35c00a41c98442)) (q (w 0x7466ce801481af 0x52071c0e30029 0x57c00a40f581ea 0x2b606680ac802b) (w 0xa006c3ed0019 0x3cc194415f808e 0x11c0af81dd805a 0x345948e2c83cb))) (q (q (w 0x66401680b3015e 0x10340f2815f008e 0x2be0af81cc801b 0x1fcc3f4893f1ba5) (w 0xa820ccc0170fee 0x1e4c3cd80a3097e 0x73a0f5c7970f12 0x1e40e7c0bb06fa)) (q (w 0xb9c0cc81eb0236 0x2ea03cc017005a 0x46c0e741f386fa 0x1e43f6878d10a6) (w 0x93400b802d05ce 0x7940af8047015e 0x1a410b4079801a 0x85a006c00d00f2)))) (q (q (q (w 0x93403c800d0256 0x36023812502be 0x1e6c43680e91069 0x5c0f4893f097e) (w 0x1e6054802c808f 0xf14057c0a90005 0x1024072407980f2 0x8d46a740e5801a)) (q (w 0x36c0da84a50316 0x4b407280cf013e 0xc072c079001a 0x38b411a8b1681d3) (w 0x36c0da84a50316 0x394074802d013e 0x36e006812d00f2 0x2a40b780d702fd))) (q (q (w 0x36c00680d7824a 0x1c603886f2801b 0x3e00780fb028d 0x36e00681bf07bd) (w 0x9ac00c80ab01e9 0x3406d84210157 0x396070826681b7 0x49407e80ff0031)) (q (w 0x35c04a80b71096 0x36c00680330162 0xce03f825c8033 0x2ac0b781ad0111) (w 0x62006c00d0152 0x4aa006c00d02f2 0x1754006407f815a 0x12340de400d8032))))) (q (q (q (q (w 0x6424681808033 0x2bc0c0401987be 0x5ba00cc019000e 0xf140674095878a) (w 0x6404a81dc8153 0x50200cc0190152 0x1840014095813e 0xb200cc019049a)) (q (w 0x18c0e8406182de 0x3404d80f502de 0x1224213400d8032 0x6400681248137) (w 0x6604581a2801b 0x22e0c382151b71 0x27e3fb8c2310ed 0x6cc16983b900e9))) (q (q (w 0x6b407a800d001e 0xc03080790302 0xe8a007c00d023e 0xd240ae40619a26) (w 0x342ef800e80eb 0x3c0e4800c801f 0x37e2006c00d023e 0x9845aa400f8116)) (q (w 0x334007800d07be 0x1e6129837d01e6 0x22b400b82610555 0x27c073868500c2) (w 0x1e43cb87f71c2e 0xdf407980cd001e 0x2f2007c253001a 0xa8a007c00f0112)))) (q (q (q (w 0xb0c12082a711aa 0x22e04480ce80f3 0x19940b280390641 0x259c42a83630036) (w 0x81c088805b0292 0x1a3c3458c6b0412 0xd2446c852712be 0x34161804f03b2)) (q (w 0x27e1c488268037 0xffa007c00f0115 0x5a00ac01501ba 0x236c08d808b8ba6) (w 0x90c276874c8153 0x5c552808f0816 0x188c54d83bb0ba6 0x534333866d06fa))) (q (q (w 0xb0c203820911aa 0x58c00c40ab801a 0x23ac1a0838702c2 0x3443b986231326) (w 0x20b4056866d011e 0x1edc42a83b700f2 0x8bc26382290156 0xb0c001800f04a6)) (q (w 0x7cc4a54019801a 0x90a055c00d00f3 0x534055808f01da 0x341618003080e) (w 0x46c0f988f48157 0x31ac104808f1312 0x3c00c840b0156 0x6600682c30006))))))) (q (q (q (q (q (q (w 0x36f45b38c0b0fd9 0x306405f86ad1386 0x1fcc01e840b0fd2 0x3c00c87a10fde) (w 0x6600682c30006 0x29dc1dd81770e81 0x22b41be86851536 0x8bc46a8667170a)) (q (w 0xc203800f04a6 0x1e0c3c982090586 0x1e2055c00d0032 0x1e3203cc00d0586) (w 0x29c41dd8741028a 0x241c3428a9b14ee 0x199c33688ad06fa 0x3410482c311aa))) (q (q (w 0x16ac44589a8815b 0x82446c85cb0d0a 0x9fc5a68038815f 0xdf431280148073) (w 0xe419185390dee 0x1d041c4878d1bfe 0x2bc1a08345068e 0x23400b8c59015a)) (q (w 0x1e41308b65010e 0x824055840b0f12 0x1df43c787930f06 0x17ec20382c30032) (w 0x2a200ac00d0006 0x3c129840b02d6 0x3470b87f70f2e 0x540f18181002a)))) (q (q (q (w 0x33403940158006 0x10400ccdf9077a 0x5401cc009033a 0x5ec305400f801e) (w 0x26ec2bb81f104a6 0xc00ac409001a 0x1ce13083de8083 0xaec63c40418082)) (q (w 0x131c7138dfd0876 0x15dc035849904a6 0x1e6516800d1376 0x1aa043c00303f6) (w 0x340208087011e 0x106204800303f6 0x1045f080730029 0x10240078003145a))) (q (q (w 0x2401c83de801f 0x642007c00f0073 0x1bdc48987550a7e 0x48c2b9803f009e) (w 0x1064348855001a 0x22b4153840b0035 0x21b41a488d90d0a 0x6e434800d0082)) (q (w 0x106006808f1bc1 0x1e4c0208a730035 0x389416188688037 0x6e00680a50036) (w 0x6b2020ca730005 0x120c2e9840b0636 0x8244b0811b002e 0x90a027c003001a))))) (q (q (q (q (w 0x209c68a8d330946 0x20c40a6874d0712 0x1f420580170e5a 0x101c0278261011e) (w 0x13e00682090006 0x48c0c885730491 0x149c53b80a30e82 0xaa445686850dda)) (q (w 0x1ae3cb800d0412 0x316405781170145 0x1ac130840b002e 0x34020804f0f2e) (w 0x3c00185fb0036 0x5c08d81b8809f 0x1ae052800d0ba6 0xf4401d80c90801))) (q (q (w 0x12c17980530d9e 0x1d6408283f109be 0x102c41881091242 0x1d400b84830776) (w 0x1ac2ae887701ce 0x1efc42d81e30c2a 0xc1416182bf057a 0x6c10481f50312)) (q (w 0x6e00689f5080e 0x6c047840b0a51 0x3c00185fb0082 0x13a200dc04f001a) (w 0x13c00d80a51c4a 0x6e001800f001a 0x45c3fd89e717a1 0xfc37b87f7014a)))) (q (q (q (w 0x102c60c403b8fde 0xec0064041801a 0x29cc3fb80410586 0xc00d87f30f06) (w 0x3e01c800d001e 0x943c689a10951 0x15dc1d485dd0f16 0x1384346890117c2)) (q (w 0x2f8405180d31cb6 0x6e007800301a6 0xe625b849700ad 0x109a01dcdff15bd) (w 0x1c845fe83210ae6 0x1e5c01c83890a0a 0x9bc64b40398f12 0x1e3401c87410a8e))) (q (q (w 0x7ec2ee878b0076 0x1a2c34689671202 0x1e5c051879b11b2 0x1744006800f0036) (w 0x6e001840b001e 0x332c71280a5187d 0xee26e83a28073 0x23d4020c25303e5)) (q (w 0x138401c82bb054e 0x191c321866b0d0a 0x177400b811b154a 0x6c00780d3001a) (w 0x340463340398006 0x23c5b28e25014a 0x6c007800d0072 0x3c2e8800301a6)))))) (q (q (q (q (q (w 0x12e2ee800e8073 0x17b42f584c30185 0x23642d482eb10ee 0x229408d8b7512be) (w 0x2a9432186850c8a 0x9ec4f3846e809f 0xb0c645805106fa 0x13c07383490682)) (q (w 0x191c32189670d0a 0x5c08d8aa503b6 0x6c007852b0096 0x27a025c00d0072) (w 0x46c07b814f097e 0x9841d380170d12 0x2d9429488351a66 0xe400d804b011e))) (q (q (w 0x1744007401b801a 0xc205801b0073 0x84400080d88037 0x9ec30a86590cc2) (w 0x23d4028822d069e 0x362000cc9112be 0x1974332821103ce 0x149c347805b06c6)) (q (w 0x109a025c2c301a2 0xc842b9850517fa 0x91c3f683890e4e 0x177400b800118ea) (w 0xb0c22c86cd0dee 0xf42b1852b0fee 0x1fa43fd87ef0f42 0xf8c4e0403d801a)))) (q (q (q (w 0x1462bb809b009f 0x2b7c21d856704d1 0xf42ee805080a7 0xc3c1800d1832) (w 0xedc00d8039001e 0x6e034812a801f 0xff41b781131449 0x13e427b8451075e)) (q (w 0xe625f815915be 0x3a01ec5df001d 0x175400740518bc2 0x16e25f8dd280af) (w 0x2cbc30285730aa1 0x31fa034c08f088e 0xfc035c3c30d5a 0x1a44258847106e))) (q (q (w 0xb0c047818300da 0x273c1884069801a 0x1ce37b870f047e 0x20c02f86c90071) (w 0x1cc44f803f1916 0x2dc25f80131512 0x209c41a88250ed6 0x1a441688290f56)) (q (w 0x6c2b1800d0586 0x17e1a78d0c8073 0xd8c02f8aff017d 0x33740c6811302c6) (w 0x4c035889f0c96 0x21044348777024e 0x1efc0b5883110ee 0x6c208803910b6))))) (q (q (q (q (w 0x14401e800f001a 0x10cc282403980ae 0x244c2c885730876 0x20e42a0803f0dee) (w 0x1a61618845107a 0x11465e81a705c5 0x1d540b2833f0712 0x1bdc089810b0096)) (q (w 0x2154436803f0002 0x23c16184fd0f6e 0x7ba000c013001a 0x1ab44a6803f0dda) (w 0x86403480011902 0x60c03681d1094a 0xb0c0c98327011e 0xfc1594001801a))) (q (q (w 0xe242828b650876 0x15041f9874d038e 0x20b44148835104a 0x158c00682c30002) (w 0x104402b8051007a 0x63a000c039001e 0x1ab4325803f19be 0x20c442088691902)) (q (w 0x34000885b02d6 0x601c8051007a 0x1e2c2ea805b0f35 0xf43c9800f0bc2) (w 0x4e00087970f12 0x31643a082950069 0x17842a0878b07e6 0xf43c985d50f36)))) (q (q (q (w 0x3400787970586 0xc00080130f1a 0x159c09880bc8003 0x31e44c9843b06fa) (w 0x26ec0f882530576 0x23c009ca2d001a 0x50201ac00d0812 0xfe63380398262)) (q (w 0xb6c3058b6516ad 0x7c412982bb007e 0x28b401a89bb0aee 0x102402b8001001e) (w 0xd6001800d007a 0x2d9416d803917a5 0x1e24007801303e2 0x28b402b800d006a))) (q (q (w 0xc000803d0812 0xdc000c00f07ba 0x4004819d0032 0x3e0f081808003) (w 0x2d2009c5d50115 0x660cb8195005e 0x340cb80930295 0x7040498dc4806b)) (q (w 0xe600680350296 0x3405a8b3d0335 0x33c56980bc807b 0x25c1618089007f) (w 0x3c40cd807b007e 0x3400781e30586 0xe72022c00102fa 0x60467b84990766))))))))) (q (q (q (q (q (q (q (w 0x129c2038045000e 0x752009c0030026 0x2d400781871622 0x340008019007a) (w 0x4e2ea8012807b 0x24c0cd8067032d 0x5f407c82ca808b 0x12e006800f0302)) (q (w 0x3a009c3b70025 0x7e412e80451b9a 0x65c01780090362 0x146000819d032a) (w 0xb0c1a38b5d18bd 0x78c32b819f036e 0x5c4007837d0ba2 0x1ec024800d00c6))) (q (q (w 0x6740ca8197005e 0x4e2ea80130002 0x100c34281850fd1 0xb0c5fc8af1152e) (w 0x2c6e6812e80af 0x1fb4060875080b7 0x2fe454b80570d12 0x16c0f180130586)) (q (w 0x5a031c00d0002 0x18e0258063091a 0x1194075812102b5 0xfc01481d5089a) (w 0x65400d84070906 0x4ec14882610336 0xc0038001001a 0x20d40eb872c80cf)))) (q (q (q (w 0x1ec1538c79115a 0x2e24094857d0336 0x3da02bc2c300ae 0x66c5c4810517f2) (w 0xa9c5f5807b0e62 0x23643428689115a 0x5c02b88270d66 0x4c00682c300ce)) (q (w 0x18c003818104a6 0x27d403340578002 0x4c031800d0522 0x17c02640678002) (w 0x35427c84f7152e 0xc5c3ac8cc7003e 0x7e43b87bf10b6 0x27d42be805d18f1))) (q (q (w 0x6c3bb801f1712 0x213c03380171b56 0x60412980571062 0x4c0318007001a) (w 0x10a00fc3b70002 0x74401f80cf00f6 0xc000800d0822 0x78c20886ce8087)) (q (w 0x3400180430586 0x12fc4124043803e 0x1b342188503106a 0x104153404d8d5a) (w 0x10644f86251916 0x104356804d0495 0x66c03d842d0bc2 0x9642be89f50272))))) (q (q (q (q (w 0x2c7a026c139085a 0x15f403d85e11b56 0x964026884f1062 0x10c09c842d0336) (w 0x7c0098001001a 0x7e2ef80708027 0xca021c0510025 0x10c0ce89591866)) (q (w 0x1d32009c0130002 0x1342019cc6b050a 0x33c099814105b6 0x4ca021c00b167a) (w 0x10c0cd8195018e 0xf4000800d02ea 0x1342021c0130016 0x26ec23a81230ace))) (q (q (w 0x12a026c1330aee 0x5f400740438086 0x31c37e8002801f 0x2cfc0cd80b50192) (w 0x133a028c00b026e 0xf42bb84070a9e 0xc025800b0026 0x10c009805107be)) (q (w 0x2e00680010096 0x1fc02681d50031 0x4c00287ad001a 0x1e2002c0010016) (w 0x66c0d0807b03ea 0x145c481291362 0x8bc00684070ada 0x1eb400580070302)))) (q (q (q (w 0x52002c0010026 0x40cd807b0bba 0xf4a00ac0010276 0x6842cc847b0436) (w 0x7c41ef82b5053e 0x101c1178013001a 0x5400381810ade 0xc00280130016)) (q (w 0x131c0648566800b 0x54c146819b03aa 0x4d417d805b019e 0x7c0e8815712b2) (w 0xfd2005c5d5001a 0x15c40d581af0902 0x7c414f81d5138a 0x1fc2bb83a9021a))) (q (q (w 0x65400985d5001a 0x66c01480310002 0x2c003813904b2 0x1400980010822) (w 0x16001840b0006 0x782005c1bb0cad 0x378c59e80cf01e2 0x6740ca8197005e)) (q (w 0x5a2002c001000a 0x2840fc84930016 0x29c0ca8197005e 0x2640cb400b833a) (w 0x2d40e281948027 0x3c33b80f1002b 0x42088005001a 0x35ec00a819a801f)))))) (q (q (q (q (q (w 0x104400781d1019e 0x3e0028001001a 0x3a00ac1e1019d 0xc6a007c0030816) (w 0x1c0c082e50906 0x6600780010ba6 0x11e2009c1c50025 0x1c00c801f809e)) (q (w 0x4002800f0026 0x7a00cc0030816 0x10b400980070bc2 0x1400780190272) (w 0x934000c0030002 0x1fb408c87468007 0xb7a002ca2b1c66 0x40e6400f8002))) (q (q (w 0x66000811e8027 0x5ac3fb8e1702b9 0xb3c0aa84030f2e 0x2fec08f83bd15e2) (w 0x40068013002e 0x1a1401d401f8006 0x1882014ccdd0c86 0x1e0c62c879b01c2)) (q (w 0x2a2a017c7410f1a 0x1cb441a8423099a 0x640178c950052 0x4c00b854717f6) (w 0x341de801f0aee 0x7e0018af10002 0x23c4908e1912bd 0xa6199814f17ea)))) (q (q (q (w 0x245c60c808f0065 0x2364161868512be 0x1fdc70b80748063 0xc6018816b10ee) (w 0x1e5c3c98a890f35 0xa657880290062 0x8f40d2839f0195 0xa2018c001042e)) (q (w 0x5c2a3803100aa 0x3400f80190026 0x416f80030002 0x1d341a387e8803f) (w 0xee1268af08053 0x249c1a38c550ea9 0x1d1c08c87f2807b 0x3374322803d0fda))) (q (q (w 0xc3c64b403d801a 0x9c17380048087 0x5c006808f007a 0x20c01140058a8e) (w 0xcc0ae867d122e 0x1fa463580290472 0x1441487ab0e9a 0x6400980170a8e)) (q (w 0x161de801f001a 0x34c5f0811f005d 0x5c2a380430f2e 0x143a087830026) (w 0x3400f8001077a 0x401d8a2a800b 0x3401382e7011e 0x197c12687fa8047))))) (q (q (q (q (w 0x3466e80230e8e 0x72c4e640238002 0x1fa4014802705ce 0x5c00f80010046) (w 0x1401880130a8e 0x47c62c80e48047 0x10c3cb801d0f36 0x400980170a8e)) (q (w 0xc43c18741001a 0x49400f80050046 0x1c0b34005803e 0x342498045043e) (w 0x6dc0cf40078002 0x10141ed87fa803b 0x225c24a83e71132 0x111c201823f142a))) (q (q (w 0x1a1445682c31ab6 0x1a34480868b12ce 0x39443b401f91b2 0x7c3fb875903be) (w 0x34167800102aa 0x5c08f82cf003a 0x158c0018af10026 0x10a00ec00d0002)) (q (w 0x1d443f6801f821e 0x1d3400f87e88047 0x1dda00fc0230806 0x21dc42d801b0022) (w 0x1fdc4278759062e 0x5c0038bfb003e 0x740018af10026 0x2702008c005001a)))) (q (q (q (w 0x76008800108d2 0x334c1be82cb0175 0x7e01382e7001a 0x1d743aa820903a5) (w 0x9c173800d003e 0x645fd801701a6 0xc009801d000e 0x7da00fc0050022)) (q (w 0x8e1d18685125a 0x13340cd802b051d 0x75406280450072 0x8c1be81710176) (w 0x1fa408f801b071e 0x440008175003e 0xc5fd801715e2 0x4c00e8007001a))) (q (q (w 0x20401f4007800a 0xcc19882e71c06 0x1c72008c00d065e 0x43c3a687550592) (w 0x246c008401b862e 0x2bc44fa801b152e 0x71406f4011801a 0x40e680170022)) (q (w 0x1400380030032 0x1c00081cd00aa 0x4600380370006 0x311c54480550fed) (w 0x1fec024800d039a 0x44000811f0fe6 0x46003800315e2 0x73400b816d004d))))))) (q (q (q (q (q (q (w 0x4f200dc0110002 0x13cc1d8841316b6 0x41c781cd0952 0x1c00280030036) (w 0x1e6a002c00f0022 0x15dc3c1878d00de 0x162128004800f 0x2d7409f824f109d)) (q (w 0x23c63540118f1a 0x26a200dcd1512be 0x77c4348aa51142 0x5ca00ec79702d6) (w 0x24840ff82790682 0x2a9410188db1922 0x385c42d801d0236 0x1e5c0b587bf1062))) (q (q (w 0x324200ec00d0002 0x6c699834918f6 0x3408d80110586 0x7ac3c64011802e) (w 0x4c00b801d0022 0x4600180190ac6 0xb0c60a829b002d 0x1fdc3f487f31832)) (q (w 0x443f681cd0ff6 0xc00c8001001a 0x249c02340118816 0x46c0068cdd0c8a) (w 0x1374030401b802e 0x3400d8d3318d6 0xc0088013002e 0x2484413401b8032)))) (q (q (q (w 0x46c00d86b316ba 0xc0098017001a 0x28c003401b8032 0x4400980170036) (w 0x10ec13240078006 0x6e0128a8b0d86 0xaec16081510e4d 0x9dc029401f801a)) (q (w 0x2fc08386cd0ca2 0x6c1a8834f003e 0x400685770846 0xf0c3f787a10ac6) (w 0x1fec49f87e90fe6 0x5c00387830fda 0x4400180190026 0x1e00082df0816))) (q (q (w 0x4663d8c911069 0x23c48b8c6b0661 0xd2446c895f0d0a 0x258a008c2c30022) (w 0x342bb80850342 0x6400283890002 0x34008801c8037 0x112c14d40118236)) (q (w 0x1fcc39387f70fd2 0x102c5b280110ff6 0x43400c801b031e 0x341c481cd002e) (w 0x158c00281430002 0x1e5a008c003000e 0x5c08682c90036 0xe240e687210006))))) (q (q (q (q (w 0x1e4c3c18005001a 0x102c3c48001181e 0x416f8011000e 0x164420c8454800f) (w 0x19ec25d896717a2 0xcc445d82b70782 0x1945ae88950db2 0xd2416188470032)) (q (w 0x237c05c811b0352 0xc71080ef0092 0x85c0668e25013a 0x242008c00d000e) (w 0x189415488d500b2 0x1c3c08e81150786 0x150469688bb117a 0x28c16184bf0412))) (q (q (w 0x1df4607878d0f26 0x3884712809d0022 0x85c00680cd0006 0x12446f80b90002) (w 0x3c071800701de 0x14003819d042e 0x82003c0010842 0x3e16180410d5a)) (q (w 0x1c9c6798105143d 0x3c03d80810336 0x46161802d05ce 0x78c5c480450d9d) (w 0x1ec2238bee8037 0x65c360879f0f46 0x2e240e0800d008a 0x1ed400b80051b9a)))) (q (q (q (w 0x6c161801d808a 0x345c48dcd0026 0x7e00c8007000a 0x415780b3007d) (w 0x86006800500b6 0x3c3668adf1069 0x4a40cd807b0082 0x1400684110042)) (q (w 0x9d42be89f5000e 0x340018013002e 0x6c2007c019003e 0x8c2010c0050376) (w 0x15f40098017001e 0x64006801f13ea 0x373401a400f8816 0x1c00281c11712))) (q (q (w 0x20d46358076803f 0x9d411881990022 0xb40e682e7002e 0x6400380010afa) (w 0xc007801f13ea 0x6a001c425001a 0x3e0028001039a 0xb0c0028b890039)) (q (w 0x2400c800d001e 0xc0ce86570016 0x2fba004c007000a 0x27d46f5857d088a) (w 0x124005800908fa 0x34001819d01de 0x52001c019000e 0x400980450166)))))) (q (q (w 0x1c0028dcd1712 0x7b4094834a8013 0x40c14981a1035e 0x25421e8607076a) (w 0x104423484230426 0x14000800d080e 0x29842bb80070042 0x24000824d0026)) (w 0x37a001c1010006 0x1400380030386 0x105be 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h59 h61 h77 h95 h96 h97 h109 h110 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u105 := (R (R (R (R u109 (R Z2325 u77 77) 109) u110 110) u111 111) u125 125)
  have u101 := (R (R (R (R u109 (R Z2326 u77 77) 109) u110 110) u111 111) u125 125)
  have u37 := (R u101 Z1852 101)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4054,(R u1 Z8 1),(R u1 Z8 1)⟩,Z917,Z1850,(R (R u61 (R Z3149 u45 45) 61) u62 62)⟩,⟨Z310,(R u18 Z1087 18),Z2062,Z3602⟩,⟨(R Z509 u66 66),Z1282,(R (R Z2459 u47 47) u64 64),Z3849⟩,⟨(R (R Z721 u77 77) u110 110),(R u32 Z1502 32),(R u126 Z2793 126),Z3963⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4097,(R u1 Z101 1),(R u1 Z101 1)⟩,Z962,(R u101 (R u98 Z1937 98) 101),Z3335⟩,⟨Z335,Z1129,(R u105 (R u98 Z2152 98) 105),Z3644⟩,⟨Z534,(R u82 Z1331 82),(R u34 (R u18 Z2561 18) 34),Z3897⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2910 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,(R u82 Z999 82),Z2015,Z3452⟩,⟨Z379,(R u32 Z1190 32),Z2230,Z3756⟩,⟨Z564,(R u32 Z1395 32),Z2652,Z3919⟩,⟨Z808,Z1754,(R u126 Z2992 126),Z4010⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1053,Z2043,Z3517⟩,⟨(R u1 Z414 1),(R Z1232 u96 96),Z2261,Z3794⟩,⟨Z619,Z1447,Z2697,Z3942⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R u127 (R u123 Z3063 123) 127),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R u109 (R u101 Z1887 101) 109),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z317,(R u18 Z1095 18),(R u109 (R u105 Z2097 105) 109),Z3616⟩,⟨Z518,(R u18 Z1293 18),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3861⟩,⟨Z726,(R Z1525 u62 62),Z2859,Z3969⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u98 Z1950 98),Z3352⟩,⟨Z342,(R (R Z1154 u31 31) u55 55),Z2179,Z3684⟩,⟨Z543,Z1349,(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R u32 Z787 32),(R (R u32 Z1632 32) u64 64),(R u61 Z2919 61),Z3991⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,(R u82 Z1009 82),Z2020,Z3465⟩,⟨Z388,(R u32 Z1199 32),Z2240,Z3762⟩,⟨Z588,(R u32 Z1401 32),Z2664,Z3924⟩,⟨Z816,Z1770,(R u126 Z3004 126),Z4014⟩⟩,⟨⟨⟨Z255,Z4154,Z255,Z255⟩,Z1064,Z2047,Z3539⟩,⟨(R u65 Z434 65),Z1236,Z2267,Z3817⟩,⟨Z671,(R u61 Z1457 61),(R u61 Z2718 61),Z3947⟩,⟨(R u18 Z891 18),(R u34 Z1814 34),(R (R Z3092 u59 59) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4063,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z941,(R u109 (R u101 Z1898 101) 109),Z3318⟩,⟨Z322,(R u82 Z1109 82),(R u105 (R Z2114 u97 97) 105),Z3620⟩,⟨Z524,(R u18 Z1305 18),Z2499,Z3866⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1535 126),(R (R Z2884 u55 55) u64 64),Z3974⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),(R (R (R Z1982 u37 37) u47 47) u55 55),Z3397⟩,⟨Z346,(R (R Z1177 u95 95) u119 119),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3691⟩,⟨Z547,(R (R Z1366 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3909⟩,⟨(R u32 Z793 32),(R u98 Z1735 98),(R u123 (R u105 Z2941 105) 123),Z3996⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4138,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1021,Z2028,Z3491⟩,⟨Z400,Z1212,Z2250,Z3773⟩,⟨Z606,(R u32 Z1412 32),Z2680,Z3931⟩,⟨(R Z826 u96 96),Z1781,(R u127 (R u123 Z3049 123) 127),Z4022⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,Z1072,Z2054,Z3559⟩,⟨(R u105 (R u65 Z447 65) 105),Z1251,Z2272,Z3829⟩,⟨Z681,Z1478,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R u123 Z3099 123),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,Z951,(R u34 Z1917 34),Z3325⟩,⟨Z331,(R u82 Z1119 82),(R u34 Z2134 34),Z3637⟩,⟨Z530,(R u82 Z1322 82),(R Z2539 u97 97),Z3875⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1547 u96 96),Z2904,Z3978⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R (R Z2009 u111 111) u119 119),Z3430⟩,⟨Z353,(R (R Z1181 u95 95) u119 119),Z2224,Z3722⟩,⟨Z555,(R u123 Z1382 123),Z2624,Z3914⟩,⟨(R u32 Z797 32),(R u98 Z1740 98),Z2965,Z4006⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4144,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,Z2039,Z3498⟩,⟨Z404,Z1224,Z2255,Z3789⟩,⟨Z614,Z1436,Z2692,Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R u127 (R u123 Z3056 123) 127),Z4027⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4165,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1077 18),Z2058,Z3575⟩,⟨(R Z483 u2 2),Z1268,Z2344,Z3833⟩,⟨Z711,(R (R Z1498 u77 77) u125 125),Z2782,Z3958⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R Z3123 u128 128),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4056,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z922,(R u109 (R u101 Z1880 101) 109),(R u126 Z3221 126)⟩,⟨Z314,(R u18 Z1089 18),(R u109 (R u105 Z2091 105) 109),Z3613⟩,⟨(R Z510 u66 66),Z1285,(R (R Z2460 u47 47) u64 64),Z3854⟩,⟨(R (R Z722 u77 77) u110 110),(R u32 Z1503 32),(R u126 Z2794 126),Z3964⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,Z965,(R u101 (R u98 Z1938 98) 101),Z3337⟩,⟨Z336,Z1135,(R u98 Z2157 98),Z3651⟩,⟨Z539,(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨(R u32 Z783 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2911 u128 128),Z3984⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,(R u82 Z1000 82),Z2016,Z3460⟩,⟨Z382,(R u32 Z1191 32),Z2231,Z3758⟩,⟨Z565,Z1398,Z2653,Z3921⟩,⟨Z810,Z1763,(R u126 Z2997 126),Z4011⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4149,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1057,Z2044,Z3521⟩,⟨(R u1 Z417 1),(R Z1233 u96 96),Z2262,Z3799⟩,⟨Z620,Z1453,Z2700,Z3943⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R u123 Z3068 123),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,Z937,(R u109 (R u101 Z1892 101) 109),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z318,(R u82 Z1103 82),(R u109 (R u105 Z2102 105) 109),Z3617⟩,⟨Z519,(R u18 Z1297 18),(R (R Z2486 u111 111) u128 128),Z3862⟩,⟨(R (R Z747 u31 31) u47 47),Z1532,(R (R Z2880 u55 55) u64 64),Z3970⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),Z1958,Z3359⟩,⟨Z343,(R (R Z1155 u31 31) u55 55),(R (R (R Z2191 u41 41) u47 47) u59 59),Z3686⟩,⟨Z544,Z1355,Z2594,Z3904⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1663 1) 34),(R u61 Z2930 61),Z3993⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,(R u82 Z1010 82),Z2021,Z3467⟩,⟨Z389,(R u32 Z1200 32),Z2242,Z3763⟩,⟨Z590,Z1403,Z2670,Z3926⟩,⟨Z818,Z1777,(R u126 Z3010 126),Z4017⟩⟩,⟨⟨⟨Z261,Z4155,Z261,Z261⟩,Z1065,Z2051,Z3540⟩,⟨(R u65 Z440 65),Z1239,Z2268,Z3823⟩,⟨Z677,(R u61 Z1465 61),(R u101 Z2732 101),Z3949⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R (R Z3093 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,Z4079,Z88,Z88⟩,Z948,(R u101 (R Z1901 u97 97) 101),Z3319⟩,⟨Z328,(R u82 Z1113 82),Z2117,Z3632⟩,⟨Z525,(R u18 Z1306 18),Z2513,Z3868⟩,⟨(R (R Z772 u77 77) u111 111),(R u126 Z1536 126),Z2897,Z3975⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),(R (R Z1983 u47 47) u55 55),Z3399⟩,⟨Z348,(R Z1178 u119 119),(R u123 (R u105 Z2199 105) 123),Z3716⟩,⟨Z548,(R (R Z1367 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R u32 Z794 32),(R u98 Z1736 98),(R u105 Z2946 105),Z3999⟩⟩,⟨⟨⟨Z194,Z4139,Z194,Z194⟩,Z1023,Z2031,Z3493⟩,⟨Z401,Z1214,Z2252,Z3774⟩,⟨Z607,(R u32 Z1413 32),Z2681,Z3933⟩,⟨(R Z827 u96 96),Z1782,(R u127 (R u123 Z3050 123) 127),Z4023⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,Z1074,Z2055,Z3560⟩,⟨(R u105 (R u65 Z452 65) 105),Z1260,Z2273,Z3830⟩,⟨Z691,(R (R Z1495 u95 95) u125 125),Z2753,Z3955⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),(R u123 Z3100 123),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4091,(R u1 Z92 1),(R u1 Z92 1)⟩,Z953,(R u34 Z1922 34),Z3327⟩,⟨Z332,(R u82 Z1120 82),(R u34 Z2137 34),Z3639⟩,⟨Z531,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R u32 Z1617 32),(R (R Z2906 u119 119) u128 128),Z3979⟩⟩,⟨⟨⟨Z139,Z4117,Z139,Z139⟩,(R u18 Z986 18),Z2011,Z3437⟩,⟨Z374,Z1182,Z2226,Z3724⟩,⟨Z556,(R u123 Z1383 123),Z2630,Z3915⟩,⟨Z804,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2968,Z4007⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4145,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,Z2040,Z3500⟩,⟨Z405,Z1227,Z2256,Z3791⟩,⟨Z615,Z1440,Z2693,Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R u127 (R u123 Z3057 123) 127),Z4028⟩⟩,⟨⟨Z300,(R u18 Z1081 18),Z2059,Z3577⟩,⟨Z486,Z1273,(R (R Z2354 u45 45) u62 62),Z3843⟩,⟨(R Z718 u77 77),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2783,Z3959⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R u63 (R u61 Z3135 61) 63),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4057,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,(R u101 Z1881 101),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z315,(R u18 Z1093 18),(R u105 Z2094 105),Z3614⟩,⟨Z512,Z1288,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3858⟩,⟨Z724,(R u32 Z1512 32),(R u126 Z2799 126),Z3965⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4103,(R u1 Z103 1),(R u1 Z103 1)⟩,Z966,(R u98 Z1943 98),Z3339⟩,⟨Z340,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3680⟩,⟨Z541,(R u82 Z1334 82),(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨Z784,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2912,Z3985⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,(R u82 Z1007 82),Z2017,Z3463⟩,⟨Z383,Z1192,Z2233,Z3760⟩,⟨Z574,(R u32 Z1399 32),Z2655,Z3922⟩,⟨Z812,Z1768,(R u126 Z2998 126),Z4012⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4150,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,Z1058,Z2045,Z3524⟩,⟨(R u1 Z420 1),(R Z1234 u96 96),Z2265,Z3800⟩,⟨Z621,(R u61 Z1454 61),(R u61 Z2705 61),Z3944⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),Z3071,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4061,(R u65 Z29 65),(R u65 Z29 65)⟩,Z938,(R u109 (R u101 Z1893 101) 109),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z319,(R u82 Z1107 82),(R u109 (R u105 Z2103 105) 109),Z3618⟩,⟨Z521,(R u18 Z1299 18),(R (R Z2487 u110 110) u128 128),Z3863⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1533 126),(R (R Z2881 u55 55) u64 64),Z3972⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),Z1965,Z3384⟩,⟨Z344,Z1158,(R (R (R Z2193 u41 41) u47 47) u59 59),Z3688⟩,⟨Z545,(R (R Z1363 u31 31) u59 59),Z2604,Z3906⟩,⟨(R u32 Z791 32),(R u34 (R u1 Z1669 1) 34),(R (R Z2936 u41 41) u59 59),Z3994⟩⟩,⟨⟨⟨Z186,Z4136,Z186,Z186⟩,(R u82 Z1011 82),Z2025,Z3488⟩,⟨Z396,(R u32 Z1202 32),Z2245,Z3764⟩,⟨Z594,Z1404,Z2671,Z3928⟩,⟨Z821,Z1778,Z3015,Z4018⟩⟩,⟨⟨⟨Z262,Z4156,Z262,Z262⟩,Z1069,Z2052,Z3542⟩,⟨(R u105 (R u65 Z441 65) 105),Z1247,Z2269,Z3826⟩,⟨Z679,(R u61 Z1466 61),(R u101 Z2736 101),Z3950⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R (R Z3094 u59 59) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4081,(R u1 Z89 1),(R u1 Z89 1)⟩,Z949,Z1905,Z3321⟩,⟨Z329,(R u82 Z1114 82),(R u34 Z2128 34),Z3633⟩,⟨Z528,(R u82 Z1316 82),Z2525,Z3870⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u126 Z1545 126),Z2898,Z3976⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),(R (R (R Z1984 u37 37) u47 47) u55 55),Z3420⟩,⟨Z349,(R (R Z1179 u95 95) u119 119),(R u123 (R u105 Z2212 105) 123),Z3719⟩,⟨Z550,(R u123 Z1371 123),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z795,(R u98 Z1737 98),(R u105 Z2948 105),Z4000⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4141,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1025,Z2033,Z3495⟩,⟨Z402,Z1215,Z2253,Z3784⟩,⟨Z612,Z1423,Z2690,Z3934⟩,⟨(R Z829 u96 96),Z1791,(R u127 (R u123 Z3051 123) 127),Z4025⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4162,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1075,Z2056,Z3561⟩,⟨Z471,Z1262,Z2274,Z3831⟩,⟨Z692,(R (R (R Z1496 u77 77) u95 95) u125 125),(R Z2778 u62 62),Z3956⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R u123 Z3101 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,(R u34 Z1924 34),Z3328⟩,⟨Z333,(R u82 Z1121 82),(R u105 (R u98 Z2145 98) 105),Z3641⟩,⟨Z532,(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3895⟩,⟨Z777,(R u32 Z1623 32),(R (R Z2907 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u82 Z997 82),Z2013,Z3439⟩,⟨Z377,(R u32 Z1184 32),Z2228,Z3726⟩,⟨Z557,(R Z1388 u95 95),(R Z2643 u119 119),Z3916⟩,⟨Z805,Z1746,Z2969,Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1051,Z2041,Z3505⟩,⟨Z406,(R Z1229 u96 96),Z2257,Z3792⟩,⟨Z616,(R Z1442 u96 96),Z2695,Z3938⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u127 (R u123 Z3061 123) 127),Z4029⟩⟩,⟨⟨Z308,(R u18 Z1082 18),Z2060,Z3578⟩,⟨Z497,Z1274,Z2435,Z3847⟩,⟨(R (R Z719 u77 77) u110 110),Z1500,(R u126 Z2787 126),Z3961⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R u63 (R u61 Z3137 61) 63),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u109 (R u101 Z1886 101) 109),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z316,(R u18 Z1094 18),(R u109 (R u105 Z2096 105) 109),Z3615⟩,⟨Z513,(R u18 Z1290 18),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3860⟩,⟨Z725,(R u32 Z1514 32),Z2802,Z3967⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4105,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,(R u98 Z1944 98),Z3341⟩,⟨Z341,(R (R Z1153 u31 31) u55 55),Z2170,Z3683⟩,⟨Z542,Z1341,(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u61 Z2917 61),Z3986⟩⟩,⟨⟨⟨Z176,Z4133,Z176,Z176⟩,(R u82 Z1008 82),Z2019,Z3464⟩,⟨Z387,(R u32 Z1197 32),Z2235,Z3761⟩,⟨Z580,(R u32 Z1400 32),Z2656,Z3923⟩,⟨Z814,Z1769,(R u126 Z3003 126),Z4013⟩⟩,⟨⟨⟨Z249,Z4153,Z249,Z249⟩,Z1063,Z2046,Z3536⟩,⟨(R u1 Z423 1),Z1235,Z2266,Z3813⟩,⟨(R Z643 u45 45),(R u61 Z1456 61),(R u61 Z2709 61),Z3945⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),Z3091,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,(R u101 Z1894 101),Z3317⟩,⟨Z320,(R u82 Z1108 82),(R u109 (R u105 Z2109 105) 109),Z3619⟩,⟨Z522,(R u18 Z1303 18),Z2488,Z3864⟩,⟨(R (R Z749 u31 31) u47 47),Z1534,(R (R Z2883 u55 55) u64 64),Z3973⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z973 18),(R (R (R Z1979 u37 37) u47 47) u55 55),Z3395⟩,⟨Z345,(R Z1176 u95 95),(R (R Z2195 u47 47) u59 59),Z3690⟩,⟨Z546,(R (R Z1364 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),(R u123 Z2940 123),Z3995⟩⟩,⟨⟨⟨Z187,Z4137,Z187,Z187⟩,(R u82 Z1012 82),Z2026,Z3489⟩,⟨Z399,Z1211,Z2247,Z3765⟩,⟨Z595,(R u32 Z1407 32),Z2679,Z3929⟩,⟨(R Z824 u96 96),Z1779,(R u127 (R u123 Z3045 123) 127),Z4020⟩⟩,⟨⟨⟨Z275,Z4158,Z275,Z275⟩,Z1070,Z2053,Z3543⟩,⟨(R u65 Z446 65),Z1248,Z2270,Z3828⟩,⟨Z680,(R u61 Z1467 61),(R u101 Z2745 101),Z3952⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4085,(R u1 Z90 1),(R u1 Z90 1)⟩,Z950,(R u34 Z1916 34),Z3324⟩,⟨Z330,(R u82 Z1115 82),(R u34 Z2131 34),Z3635⟩,⟨Z529,(R u82 Z1319 82),(R Z2538 u97 97),Z3872⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R u126 Z1546 126),Z2901,Z3977⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z984 18),(R u101 Z1988 101),Z3422⟩,⟨Z352,(R (R Z1180 u95 95) u119 119),Z2223,Z3721⟩,⟨Z551,Z1381,(R u123 Z2622 123),Z3913⟩,⟨(R u32 Z796 32),(R u98 Z1739 98),(R u123 (R u105 Z2954 105) 123),Z4005⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4143,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,Z2034,Z3496⟩,⟨Z403,Z1218,Z2254,Z3787⟩,⟨Z613,Z1428,Z2691,Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),(R u127 (R u123 Z3055 123) 127),Z4026⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4163,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,Z2057,Z3572⟩,⟨Z472,Z1267,Z2342,Z3832⟩,⟨Z709,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u126 Z2781 126),Z3957⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z3111,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4095,(R u1 Z100 1),(R u1 Z100 1)⟩,Z961,(R u101 (R u98 Z1932 98) 101),Z3333⟩,⟨Z334,Z1126,(R u105 (R u98 Z2151 98) 105),Z3642⟩,⟨Z533,(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨Z778,(R u32 (R Z1627 u31 31) 32),(R (R Z2909 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4119,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z998 82),Z2014,Z3445⟩,⟨Z378,(R u32 Z1187 32),Z2229,Z3745⟩,⟨Z562,Z1394,Z2647,Z3918⟩,⟨Z807,Z1751,(R Z2990 u62 62),Z4009⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4147,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1052,Z2042,Z3506⟩,⟨(R u1 Z411 1),(R Z1230 u96 96),Z2258,Z3793⟩,⟨Z617,(R Z1446 u96 96),Z2696,Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R u127 (R u123 Z3062 123) 127),Z4030⟩⟩,⟨⟨Z309,(R u18 Z1083 18),Z2061,Z3579⟩,⟨Z498,Z1280,(R (R Z2458 u47 47) u64 64),Z3848⟩,⟨(R (R Z720 u77 77) u110 110),(R u32 Z1501 32),(R u126 Z2788 126),Z3962⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),(R u63 (R u61 Z3139 61) 63),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
