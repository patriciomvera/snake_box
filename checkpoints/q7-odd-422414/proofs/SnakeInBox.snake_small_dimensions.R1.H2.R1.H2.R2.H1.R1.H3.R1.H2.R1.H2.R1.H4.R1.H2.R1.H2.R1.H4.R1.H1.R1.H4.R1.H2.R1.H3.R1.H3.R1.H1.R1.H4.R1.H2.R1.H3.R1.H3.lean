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
private def s2568064 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825606697) (lf 62128917192783) (lf 3522875)) (node (lf 25840603750407) (lf 96218677297294) (lf 1859683) (lf 3506553)) (node (lf 30238650343447) (lf 12416639155) (lf 1080994218402152620) (lf 117658348077086)) (node (lf 1318945) (lf 1630279) (lf 1121530463204868280) (lf 128655343566906))) (node (node (lf 9597689991) (lf 58827026554891) (lf 12470512450370236071954) (lf 3293515)) (node (lf 96217938911367) (lf 132503030849705) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 118208171548823) (lf 8120639529) (lf 7852679267) (lf 13825064995)) (node (lf 6509830161) (lf 1035945575462789254) (lf 3326211) (lf 126457662455886))) (node (node (lf 92919001391241) (lf 1417261) (lf 14564384967) (lf 3440993)) (node (lf 114909770817679) (lf 102816619602099) (lf 108807751456828358694338600) (lf 10201096216)) (node (lf 84628054252200188107210772) (lf 11584825526706189451290) (lf 1099011914909499570) (lf 100067235512366)) (node (lf 1417379) (lf 15638012041) (lf 3359007) (lf 15704342624))) (node (node (lf 13624270987) (lf 15906218125) (lf 66526963769369) (lf 3342697)) (node (lf 5570256915) (lf 12685058227) (lf 7181459531) (lf 13825064988)) (node (lf 12550660251) (lf 11658617006051033448476) (lf 1892567) (lf 117659958689846)) (node (lf 100617059377319) (lf 1504246261309063238) (lf 3244331) (lf 133056342933606)))) (node (node (node (lf 1335431) (lf 11879653543) (lf 53331750395921) (lf 3408193)) (node (lf 87420906365067) (lf 3288719377) (lf 1089997568963535010) (lf 3244411)) (node (lf 47830836371475) (lf 828762948696850582) (lf 1657386792527921200) (lf 126454441230366)) (node (lf 53328528793625) (lf 56630151012359) (lf 207815348928570) (lf 13825065027))) (node (node (lf 11208351879) (lf 102815948431499) (lf 133055269986450) (lf 3457359)) (node (lf 6420178585566483398790) (lf 797232803100295312) (lf 128108608643239) (lf 15369109520)) (node (lf 100615985488019) (lf 136901614297257) (lf 7718330451) (lf 786467)) (node (lf 10805772432) (lf 5973352521) (lf 3514795) (lf 136353267253326))) (node (node (lf 1138699) (lf 7315234859) (lf 14430036119) (lf 3539297)) (node (lf 7674638247921714299016) (lf 133603213631667) (lf 136904835915977) (lf 15369175064)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 13724904574675183108148) (lf 117659421818926)) (node (lf 1876137) (lf 43435877294091) (lf 3490079) (lf 15435874405))) (node (node (lf 7453250302387237781643) (lf 25841409253391) (lf 136903761928345) (lf 3457393)) (node (lf 12013707411) (lf 12416622741) (lf 129207851638955) (lf 15435874332)) (node (lf 10478020867438799962132) (lf 4094107697) (lf 2039929) (lf 126456051843126)) (node (lf 127004935774343) (lf 113813078204559) (lf 3457327) (lf 136355146301546)))) (node (node (node (lf 89070240874630) (lf 12416589993) (lf 114912858284177) (lf 3522881)) (node (lf 96216999387271) (lf 7583703085) (lf 958565) (lf 83572547584016)) (node (lf 47832447049751) (lf 3825655849) (lf 132507057660081) (lf 136350046027806)) (node (lf 2214830105) (lf 118211393167559) (lf 1941693) (lf 15704342595))) (node (node (lf 13356032135) (lf 129205167055019) (lf 7852433429) (lf 3342675)) (node (lf 1187857) (lf 1080961228892078224) (lf 15504007335) (lf 133050571571216)) (node (lf 118208171532423) (lf 1116994424628740264) (lf 13651113095330339110962) (lf 15704342563)) (node (lf 811043) (lf 14027399367) (lf 3457297) (lf 126458199326806))) (node (node (lf 5033287691) (lf 7315365933) (lf 66526426882133) (lf 3342691)) (node (lf 1204243) (lf 3825639475) (lf 136904835670185) (lf 133051108442136)) (node (lf 1269787) (lf 846779546229620890) (lf 1117027414004498612) (lf 126455514972206)) (node (lf 1026919682631073954) (lf 13893197963) (lf 3227941) (lf 16107044965))) (node (node (lf 1171471) (lf 1360112928808026126) (lf 1728667) (lf 3359091)) (node (lf 14161207443) (lf 16443154581) (lf 1062978719843958954) (lf 16643981340)) (node (lf 1288047087694594062) (lf 175925618933792) (lf 1693419988130267192) (lf 136351656640566)) (node (lf 6715398561535624495238) (lf 114363102445710) (lf 3277107) (lf 6715398561535624495238)))) (node (node (node (lf 2617368583) (lf 8560118009301034123400) (lf 131955422773392) (lf 3342661)) (node (lf 113811198713999) (lf 7583703057) (lf 2007269) (lf 95667175669776)) (node (lf 100615582834835) (lf 66524279136281) (lf 132506990543024) (lf 12215148598)) (node (lf 6509830173) (lf 127007083520135) (lf 3195139) (lf 117661569302606))) (node (node (lf 84122371432583) (lf 8633913991695816810658) (lf 1540279456911474710) (lf 3490135)) (node (lf 82209907429036952849072140) (lf 32439284424723) (lf 66528037642343) (lf 10939990040)) (node (lf 7896026202252887867526) (lf 4094124059) (lf 16309313747) (lf 16241279011)) (node (lf 1859747) (lf 14564335817) (lf 3490073) (lf 136353804124246))) (node (node (lf 11476770955) (lf 15906218155) (lf 66526426882121) (lf 3506535)) (node (lf 1812127763) (lf 3825639445) (lf 1925227) (lf 11677319196)) (node (lf 102815008776339) (lf 4094124077) (lf 2039991) (lf 136351119769646)) (node (lf 56628540203047) (lf 7315497035) (lf 3162407) (lf 16643981413))) (node (node (lf 43433863553039) (lf 96768768688294) (lf 193520556769360) (lf 3375481)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 16175177963) (lf 100066161770526)) (node (lf 87971601793174) (lf 811075) (lf 16712114393) (lf 12483035194)) (node (lf 8486322024707295297670) (lf 62127843434573) (lf 3424567) (lf 8486322024707295297670))))) (node (node (node (node (lf 9518817198302440800262) (lf 3288670217) (lf 53331750412305) (lf 3277117)) (node (lf 43432789794823) (lf 1450033) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 47830836387863) (lf 100617327796375) (lf 1974385) (lf 10603986974)) (node (lf 2214846493) (lf 47834058006599) (lf 942187) (lf 131953878499386))) (node (node (lf 10134560903) (lf 90068884532266470469812234) (lf 16309215443) (lf 3342667)) (node (lf 113810124955783) (lf 132503030849681) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 100615582834823) (lf 8120639513) (lf 7852679251) (lf 13825761358)) (node (lf 88521357598865) (lf 1035945575865442438) (lf 3350935) (lf 128656685744206))) (node (node (lf 110511187435657) (lf 3288703019) (lf 14564384919) (lf 3473761)) (node (lf 114910844690577) (lf 102816485367955) (lf 108807751488355205353373736) (lf 113259898847256)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 2007157) (lf 102266258800686)) (node (lf 1482915) (lf 8560262142083443769480) (lf 3408159) (lf 16107044960))) (node (node (lf 11476885643) (lf 8707709976289488486540) (lf 136903762043081) (lf 3244397)) (node (lf 5570453523) (lf 12148170901) (lf 7181459499) (lf 14362001436)) (node (lf 12550627475) (lf 12685107381) (lf 1892535) (lf 12214599734)) (node (lf 96218610196615) (lf 1504246261309063182) (lf 3309867) (lf 136354877866086)))) (node (node (node (lf 1204363) (lf 12416524455) (lf 62128917192777) (lf 3440961)) (node (lf 96216999387275) (lf 7583703087) (lf 1089999767986790562) (lf 3342715)) (node (lf 47832446984211) (lf 1515577) (lf 1657386792527724592) (lf 128653464518686)) (node (lf 2214846481) (lf 98530627489893313900199942) (lf 2007277) (lf 14362001475))) (node (node (lf 13355835527) (lf 129205167038635) (lf 7852433491) (lf 3490127)) (node (lf 7600770206283894702214) (lf 1080961229026328744) (lf 15638257863) (lf 126453501706256)) (node (lf 118208171532435) (lf 136901614297241) (lf 7718330419) (lf 1335392)) (node (lf 319523) (lf 7047094345) (lf 3547567) (lf 14362083414))) (node (node (lf 1006739467) (lf 4094042157) (lf 972895731106496662) (lf 3162467)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 136905372803273) (lf 126454038577176)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 16712114419) (lf 11677728814)) (node (lf 1482925) (lf 58829174300683) (lf 3522847) (lf 15436914790))) (node (node (lf 9664831626) (lf 1360113478899417126) (lf 136354006221000) (lf 3482023)) (node (lf 14161191059) (lf 16443187381) (lf 129758144512202) (lf 15704342556)) (node (lf 10478020867438799962124) (lf 175925887434800) (lf 66528306077753) (lf 128655075131446)) (node (lf 100617059360903) (lf 114363102478534) (lf 3506479) (lf 133057014022256)))) (node (node (node (lf 1105927) (lf 11879653513) (lf 132505178595473) (lf 3547567)) (node (lf 113809185431687) (lf 62125695672337) (lf 1876195) (lf 9663905808)) (node (lf 47832446984199) (lf 3825655833) (lf 132506789224625) (lf 11677319203)) (node (lf 53328528777241) (lf 127007486189767) (lf 16376496316) (lf 16107044931))) (node (node (lf 7305658333200028598407) (lf 129204361715851) (lf 1761367) (lf 3359063)) (node (lf 44531361898509) (lf 1466419) (lf 15503777959) (lf 136349106503696)) (node (lf 118209782210711) (lf 1531963) (lf 16443662563) (lf 15704809578)) (node (lf 1368227) (lf 14564270279) (lf 3522833) (lf 128657222615126))) (node (node (lf 2885902347) (lf 11879686315) (lf 53332287348809) (lf 3359079)) (node (lf 1812111379) (lf 4094074931) (lf 9150666052579048063144) (lf 136349643374616)) (node (lf 17044376608787) (lf 102816283967642) (lf 2040051) (lf 128654538260526)) (node (lf 1368103) (lf 129206509461643) (lf 3260709) (lf 16108003440))) (node (node (lf 17043571204107) (lf 97318524510351) (lf 1663131) (lf 3309941)) (node (lf 12013756563) (lf 1499191) (lf 129207784521898) (lf 10603487262)) (node (lf 1288047087694561294) (lf 581699) (lf 1693419988130136120) (lf 12482797626)) (node (lf 8486322024707362447522) (lf 113813011087502) (lf 3309875) (lf 8486322024707362447522)))) (node (node (node (lf 4764852231) (lf 1400875) (lf 1728595) (lf 3211591)) (node (lf 96217938911371) (lf 97318524526737) (lf 1892455) (lf 100065222246416)) (node (lf 118207768879251) (lf 3825639449) (lf 132506722107568) (lf 12482723875)) (node (lf 2214797329) (lf 127008023109831) (lf 3227907) (lf 13825212494))) (node (node (lf 110510650499207) (lf 8633859947400709554314) (lf 1540279456911376406) (lf 3539287)) (node (lf 82209907429036952849072136) (lf 63225878470707) (lf 62129454243913) (lf 95667712540696)) (node (lf 7896026205551489900678) (lf 3959840811) (lf 16309313715) (lf 16241680498)) (node (lf 434221) (lf 15638077641) (lf 3522841) (lf 827488))) (node (node (lf 13624254603) (lf 12685025453) (lf 66526426882073) (lf 3539303)) (node (lf 3422740499) (lf 4094074901) (lf 7315742819) (lf 12214255644)) (node (lf 10671579283) (lf 4094124061) (lf 1990887) (lf 102266795671606)) (node (lf 56628003266567) (lf 7315529805) (lf 3211559) (lf 16644874360))) (node (node (lf 25840603750411) (lf 792729753094504590) (lf 193520556769312) (lf 3424633)) (node (lf 12080816274) (lf 1396146674501828630) (lf 132507057873069) (lf 102265185058846)) (node (lf 87971601793166) (lf 696397) (lf 16712114361) (lf 12483076154)) (node (lf 1384489) (lf 44535523155985) (lf 3473719) (lf 1384489))))) (node (node (node (node (lf 1138823) (lf 7046832169) (lf 62127843434513) (lf 3350935)) (node (lf 43433863536647) (lf 3288719405) (lf 133606435250403) (lf 3187075)) (node (lf 47832447000599) (lf 12282388647) (lf 62129454063665) (lf 10604027934)) (node (lf 53328528793629) (lf 56630687948871) (lf 942139) (lf 133053390143546))) (node (node (lf 11208302727) (lf 102816082665643) (lf 14430134419) (lf 3359055)) (node (lf 113811198697607) (lf 132503030833297) (lf 1612345298024710182) (lf 9664462864)) (node (lf 118207768879239) (lf 101717107974297) (lf 7852679219) (lf 14362001443)) (node (lf 10805821592) (lf 1646665) (lf 3449251) (lf 131955220676686))) (node (node (lf 110512261177481) (lf 4094009387) (lf 118211661586583) (lf 3490145)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 132506789404873) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 66528306159701) (lf 11677491246)) (node (lf 1417385) (lf 1663051) (lf 3440927) (lf 16241279072))) (node (node (lf 13624369291) (lf 1433647) (lf 119311441666201) (lf 3285391)) (node (lf 10134659219) (lf 16443154611) (lf 7181262891) (lf 786460)) (node (lf 12550627467) (lf 12685107373) (lf 1761463) (lf 12214640694)) (node (lf 127005338443943) (lf 1504246261309030414) (lf 3359023) (lf 131957099724906)))) (node (node (node (lf 1335435) (lf 11342766217) (lf 62128917192721) (lf 3473729)) (node (lf 113809185431691) (lf 62125695688721) (lf 827491) (lf 3416479)) (node (lf 30238650327047) (lf 3825655861) (lf 1657386792259289136) (lf 131951999451166)) (node (lf 53328528793617) (lf 98531217785703672605851654) (lf 16443613373) (lf 786499))) (node (node (lf 11208417415) (lf 129204227498123) (lf 7852466261) (lf 3539279)) (node (lf 7600842263877932630150) (lf 1080961229026328720) (lf 15638257831) (lf 128652524994576)) (node (lf 118209782145171) (lf 136901614280857) (lf 7718199347) (lf 15435874339)) (node (lf 352291) (lf 5436416009) (lf 3383707) (lf 14362124374))) (node (node (lf 1812062219) (lf 3288702989) (lf 1777753) (lf 3228003)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 136905372803241) (lf 128653061865496)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 16443662517) (lf 11677769774)) (node (lf 1876141) (lf 12175328511995280900106) (lf 3178789) (lf 15704342629))) (node (node (lf 11543879818) (lf 1360113478899417102) (lf 136354006220952) (lf 3506545)) (node (lf 10403111059) (lf 12685058197) (lf 129758144512170) (lf 16107044892)) (node (lf 1302559) (lf 175925887434784) (lf 66527500640313) (lf 131953610063926)) (node (lf 127005875364007) (lf 936862535504150670) (lf 3522863) (lf 136355548954736)))) (node (node (node (lf 1006706695) (lf 15637815465) (lf 132505178546321) (lf 3178821)) (node (lf 96217938927759) (lf 3288670225) (lf 1908965) (lf 86871082516496)) (node (lf 84023517438318590189256710) (lf 8120639543) (lf 132506990739664) (lf 11678277678)) (node (lf 2214830097) (lf 113812943986823) (lf 3162371) (lf 16241279043))) (node (node (lf 1122313) (lf 129205167022219) (lf 48934106587159) (lf 3424599)) (node (lf 44533509398543) (lf 32439284441139) (lf 1044962122311188646) (lf 10200776728)) (node (lf 118209782145159) (lf 4094124083) (lf 16443662515) (lf 16107044899)) (node (lf 1400995) (lf 15638012103) (lf 3162391) (lf 131955757547606))) (node (node (lf 5033385995) (lf 12684992683) (lf 66526963769431) (lf 3424615)) (node (lf 3422724115) (lf 7852171315) (lf 8855486620552901755048) (lf 10603446300)) (node (lf 17044376608779) (lf 1548349) (lf 2040039) (lf 131953073193006)) (node (lf 30239724216359) (lf 15772246155) (lf 3309861) (lf 16241279077))) (node (node (lf 25840603766799) (lf 97318524477583) (lf 14161633435) (lf 3342709)) (node (lf 14161240211) (lf 31339772698647) (lf 1941613) (lf 10940039198)) (node (lf 1288046537603203086) (lf 614467) (lf 1693419987324829752) (lf 113262180548666)) (node (lf 8486285992611741450374) (lf 1712209) (lf 3326259) (lf 8486285992611741450374)))) (node (node (node (lf 2617434119) (lf 58827026571307) (lf 47834460741651) (lf 3293511)) (node (lf 113810124955787) (lf 132503030849709) (lf 57731273252903) (lf 102264245534736)) (node (lf 87421443301511) (lf 8120639541) (lf 1085497268139327664) (lf 12483584058)) (node (lf 53328528744465) (lf 118211393151111) (lf 3285391) (lf 13825253454))) (node (node (lf 92919001325703) (lf 8633913990596238000266) (lf 1540278906820018198) (lf 3318163)) (node (lf 88520417992841) (lf 63225610002451) (lf 66528037642281) (lf 100065759117336)) (node (lf 7896026205551422750854) (lf 3959840795) (lf 16309182643) (lf 16643981347)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 3391773) (lf 1876064))) (node (node (lf 10403045515) (lf 11879686285) (lf 66526963769429) (lf 3211625)) (node (lf 5570224147) (lf 7852236853) (lf 7315742795) (lf 12482723868)) (node (lf 102815008776331) (lf 4094074909) (lf 1990871) (lf 12214362166)) (node (lf 88858040197222780681601030) (lf 5436448781) (lf 3309863) (lf 128658296356966))) (node (node (lf 43432789794827) (lf 96768768688270) (lf 193520556703776) (lf 3449251)) (node (lf 1237015) (lf 1396146674501730326) (lf 15906726061) (lf 10603749406)) (node (lf 87971601760398) (lf 11953940565911115726914) (lf 16711884985) (lf 15369453626)) (node (lf 3288670247) (lf 53331750412361) (lf 3506487) (lf 3288670247))))) (node (node (node (node (lf 1204359) (lf 7046897705) (lf 62128917192781) (lf 3375425)) (node (lf 43433863667727) (lf 3288719401) (lf 1053968771944571042) (lf 3219847)) (node (lf 30238650327059) (lf 12282388631) (lf 1657386792527921232) (lf 15369224222)) (node (lf 2214846489) (lf 47834057990151) (lf 876603) (lf 136351925076026))) (node (node (lf 10134610055) (lf 129204361732267) (lf 16309182611) (lf 3440975)) (node (lf 113811198828687) (lf 132503030800529) (lf 15638257891) (lf 9664503824)) (node (lf 118209782161559) (lf 101717107875993) (lf 64329148424243) (lf 14362632278)) (node (lf 10805821584) (lf 7047028807) (lf 3482023) (lf 133054732320846))) (node (node (lf 110512261243017) (lf 3020251149) (lf 14430134423) (lf 3514795)) (node (lf 7674566190327676371080) (lf 102816619585683) (lf 132506789404841) (lf 10201333784)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 66528306159669) (lf 113261375242286)) (node (lf 1482921) (lf 58829174317131) (lf 3473695) (lf 16643981408))) (node (node (lf 13624500363) (lf 26941189316623) (lf 136903762043033) (lf 3375473)) (node (lf 10403094675) (lf 12685090997) (lf 130307900137643) (lf 1875996)) (node (lf 33537051025421) (lf 103916332548268) (lf 1117025763931635894) (lf 15369420854)) (node (lf 100616656707719) (lf 1504245711217672206) (lf 3440943) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 15637749927) (lf 132505178595529) (lf 3506497)) (node (lf 87420906365063) (lf 3288702993) (lf 860261) (lf 3383707)) (node (lf 47830836371463) (lf 66524279136309) (lf 132507057856689) (lf 133051511095326)) (node (lf 6509830175) (lf 98531217821732469624815622) (lf 2007229) (lf 15435874371))) (node (node (lf 13355901063) (lf 102816082649227) (lf 5973385237) (lf 3293523)) (node (lf 7600842271574514024582) (lf 1080961229026295952) (lf 128108608413863) (lf 131951059927056)) (node (lf 100615985488007) (lf 136901614182553) (lf 63228563054643) (lf 15436374118)) (node (lf 417827) (lf 7047159881) (lf 3211529) (lf 15369683030))) (node (node (lf 2885804043) (lf 7315267629) (lf 53332287348821) (lf 3309923)) (node (lf 7674638256168252833928) (lf 1482805) (lf 132506789159081) (lf 131951596797976)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 16712114357) (lf 15369355310)) (node (lf 1876149) (lf 15772278987) (lf 3195173) (lf 15705350250))) (node (node (lf 11543904397) (lf 1360113478899384334) (lf 1728715) (lf 3539313)) (node (lf 12013723795) (lf 16443220149) (lf 129758144315562) (lf 16241279004)) (node (lf 1288047087694594070) (lf 175925887369248) (lf 1693419988130267224) (lf 133053121708086)) (node (lf 127005338427527) (lf 114363102478478) (lf 3162419) (lf 136355683172466)))) (node (node (node (lf 1543626759) (lf 15637749897) (lf 114912791167120) (lf 3293509)) (node (lf 113810124972175) (lf 7583703081) (lf 1941733) (lf 10939924496)) (node (lf 87421443301523) (lf 66524279136297) (lf 132506990739632) (lf 12214255651)) (node (lf 53328528777233) (lf 118210990497927) (lf 3187075) (lf 16643981379))) (node (node (lf 9740205152083657170950) (lf 6862972516324592599178) (lf 1540279456911474758) (lf 3473751)) (node (lf 82208726765350394861289480) (lf 63225610018867) (lf 1908841) (lf 86871619387416)) (node (lf 7896026205551489900690) (lf 4094124075) (lf 134706483585203) (lf 16107462768)) (node (lf 1466531) (lf 13490512009) (lf 3424537) (lf 133055269191766))) (node (node (lf 9597722763) (lf 11611234445) (lf 53332287348761) (lf 3457383)) (node (lf 5570207763) (lf 4094107701) (lf 9150634525732254580904) (lf 1335324)) (node (lf 32437673631771) (lf 4094124085) (lf 2040023) (lf 133052584837166)) (node (lf 56628003282983) (lf 128656686538890) (lf 3326245) (lf 16242221170))) (node (node (lf 43432789811215) (lf 792729753094504590) (lf 14094516378) (lf 3252619)) (node (lf 14161436819) (lf 30239992635415) (lf 13429720636300764741676) (lf 95668115193886)) (node (lf 87421577519247) (lf 680003) (lf 16712114409) (lf 117660227125306)) (node (lf 8486322021408760414342) (lf 53331750412365) (lf 3359031) (lf 8486322021408760414342)))) (node (node (node (lf 4764917767) (lf 58827831894059) (lf 63227757748243) (lf 3342663)) (node (lf 113811198697611) (lf 97318524493969) (lf 1612345848116297798) (lf 9664225296)) (node (lf 100615985504407) (lf 3825541145) (lf 1990771) (lf 1335363)) (node (lf 6509830169) (lf 127007486173319) (lf 3293443) (lf 15369617486))) (node (node (lf 110511187370119) (lf 8633913991695749628042) (lf 14564384979) (lf 3375457)) (node (lf 97317584773263) (lf 92487031319405306755432466) (lf 108807456308923179341512744) (lf 102264782405656)) (node (lf 1253401) (lf 3959775259) (lf 133605898215603) (lf 16644333688)) (node (lf 1384611) (lf 14564270217) (lf 3522845) (lf 15435874400))) (node (node (lf 11476787339) (lf 15906250925) (lf 66526963769417) (lf 3309929)) (node (lf 3422773267) (lf 12416622771) (lf 7315742763) (lf 548892)) (node (lf 10671579275) (lf 4094009373) (lf 1990839) (lf 113261912113206)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 3162411) (lf 131956831289446))) (node (node (lf 43433863536651) (lf 96768768655502) (lf 1585320401054597152) (lf 3473785)) (node (lf 17044108140563) (lf 1396146124410372118) (lf 16175177901) (lf 113260301500446)) (node (lf 87421510402190) (lf 1867976) (lf 136905641238713) (lf 126456320278586)) (node (lf 3825541159) (lf 62127843434569) (lf 3522871) (lf 3825541159))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fc6352828d0e95 0x1fce14c828b0d31 0x127a3fac40107c1 0x12823fbc37306f2) (w 0xdfa3fcc1ab0362 0xec41f747fb8772 0x1d413647fd87e6 0x200634786528fff)) (q (w 0x181c2e0c68f0b81 0x179a402c16f1007 0x202632a88078cfa 0x202e3df84b90f8d) (w 0x181a406c4610d95 0x1184367480f8d1e 0x2a2408c7ed0f86 0x3b41a6481380be))) (q (q (w 0x18462d58610902b 0x19f42e2481786e2 0x20343df48198caa 0x16a4307480d8fc6) (w 0xd3240dc5c906e2 0x19f433d481d82a2 0x15c4410c60b103f 0x11941bf482386e2)) (q (w 0x209e34785e4904b 0x20a633d867d0c81 0x20b62b9882b88fe 0x15ba417c18f08fd) (w 0x170431f48318972 0x20d634786789067 0x19ee2d2867b0ae5 0x19e241bc68f0c7d)))) (q (q (q (w 0x18f42ea48399002 0xdc241dc1bd0c2e 0x195a41ec5731042 0x203c2f2483f8b4e) (w 0x20d641a85f6901f 0xfc2420c3cf09d5 0x1a3c33348438ff6 0x211e208837e908b)) (q (w 0x198a2e5c5ab0b95 0x6f427b85d10cee 0x1746118828089ef 0x199a331c1d904d5) (w 0xa2c1b84849904e 0x17a433585c69097 0x213e1ad86ec909b 0x1a92428c11d02f9))) (q (q (w 0x1432429c18f0316 0x199c1b8847f0ada 0x4242ac6070c7e 0x17ba42bc1b70596) (w 0x4cc0bf45ef8d0a 0x216e18a82f890b3 0x141c329c8450ca5 0x217e426817090bb)) (q (w 0xdb40b883551039 0x16b42d386070b8e 0x5ca2d6c5e50bd2 0x164a2f2c1890202) (w 0x145240ec25504b2 0x13e4275486189f2 0xdbc401817290c7 0x219e053817a90cb))))) (q (q (q (q (w 0x1d7a434c7270021 0x42435c741014e 0x21b63a087190136 0x1912437c3270289) (w 0x21ce30788718c8e 0x19ac314487588fa 0x18ae323862a90ef 0x16942fc48798bd6)) (q (w 0x21ee419847c8b4b 0x4243ec87506dd 0x1c74008472b8e56 0x21fe1cd83ea8e3b) (w 0x9bc2f4c5a70bd1 0x1a3c2fb48818c1a 0x221641a82fc9107 0x181a443c8210ae5))) (q (q (w 0x222e17e88899106 0xbf4446c5a90bf9 0x19f431a488f8b92 0x10ec448c5c50c6b) (w 0x18ce34786329127 0x16942e248958cf2 0x172444682fe912f 0x226e38c80109133)) (q (w 0x9bc2f6c5ab0bd9 0x227e31a8626913b 0x1d84450c3150f71 0x1d8422a87709147) (w 0x18cc31f48a58ec6 0x16a62d485c8914f 0x1d8c2e4c3150f8d 0x22ae053827c9153)))) (q (q (q (w 0x17c2456c15d0021 0x16762e982bf0b3a 0x17c63d7872703a1 0x164a457c61506f9) (w 0x175a458c4970932 0x20ea2d1c1bd0b46 0x5ea16cc37d05b2 0x45c0bc45d78136)) (q (w 0x22b2459c1591077 0x18c1a547278e4e 0x22cc00848ad869a 0xdba38cc75b0e32) (w 0x5840bf48b590e6 0x22e61188278916f 0x57445dc09b02fd 0x22fe11884ee917b))) (q (q (w 0xdba460c0a702fd 0x56c0bc48c39102 0x231e0ad8010918b 0x18fc464c68f0c49) (w 0x233643b85c69197 0x17e2467c83f0c6d 0xbb407d45f9900e 0x23464498172900f)) (q (w 0x1ba2469c1ed0501 0x1e1246ac77f06b6 0x5ca46bc6ef06b6 0x1c5400848d99036) (w 0x1c8e39180108e2b 0x9f246dc2e301f5 0x21340b948dd845e 0x6cc0fa48df84de)))))) (q (q (q (q (q (w 0x145c1dd84d683eb 0xef428d48e18a32 0x169c33448e38772 0x1d2422a875891cb) (w 0x23a61cf83f091cf 0x1422475c28906e1 0x145c3e148ed9092 0x19c6347867091df)) (q (w 0x29c347c3d708ed 0x23ce10882a891e3 0xca47ac20b03e5 0x209422548f7873a) (w 0x46c23b83e911f3 0xacc1a543e9884a 0x23f61ce83f291f7 0x1f8247fc3f507e1))) (q (q (w 0x1eda480c5610aba 0x240e48087b10ab6 0x241616f82e70699 0x1652483c5f904e1) (w 0xc2e689098d0a 0x874110890b837a 0x1bec04b869c8443 0x11842b9490d8eea)) (q (w 0x15542ab87b0921f 0x154c2ab87b69223 0x24562ae87b89227 0x1eda48bc9130fde) (w 0x1dba48cc7610abe 0x246648c85650aba 0x246e136880f06dd 0x16562cb85950005)))) (q (q (q (w 0xfc22cbc3b10741 0x56c395491d805e 0xbf441a8574923f 0xfcc2cb83ee9243) (w 0x9fc129823c8b2f 0x6d414049238502 0x248e49189258366 0x249e18983150da5)) (q (w 0x1d020f9c1b303e5 0x103c1bf4929862a 0x16ae2d586009257 0x1ea2300c3190ae5) (w 0x243a496c7990aae 0x1184415890f8632 0x24c607e817e925f 0x1222499c1d90949))) (q (q (w 0x5f249ac1b90926 0x169c2fd49378146 0x18c03284f28bf7 0x24ee27a84ec9273) (w 0x105a49ec3cf07e5 0x24fe28b85190776 0x250602f806109e5 0x250e1b8888910b5)) (q (w 0x15d24a2c31506e1 0x13e427649478972 0x189642286249293 0x169c30648458a1a) (w 0x252e018827e8b4f 0x23de104821311ed 0x5322d3c5a70cd1 0x155c3b04669904a))))) (q (q (q (q (w 0x1644275494d8ab2 0x15542a98488929f 0x157c2b1848892a3 0x23b6476826c92a7) (w 0x58c4aac42508ed 0x2566078817892af 0x256e0e585511039 0xdb44aec88905f5)) (q (w 0x209408d844a92bf 0x256e4ad823a92c3 0xfcc4b1c39106fd 0x95412d827c92cb) (w 0x25a6104827c92cf 0xa04104802d03ed 0x18c140496b84fa 0x17ec32b496d9246))) (q (q (w 0x195e22384768bf7 0x103c1f8496f82fe 0x25ce20881a892e3 0x9fa288c5110a01) (w 0x131428a4975853e 0x25e6424826c92ef 0x127a4bdc16106a5 0xf3c23b497d896e)) (q (w 0x2146051885092ff 0xa2c3aa82890d5d 0x108c23b498184ca 0x195633e86549307) (w 0x15c24c2c39b07e5 0xe441f54885910a 0x26260e582b0930f 0x145428c821509ad)))) (q (q (q (w 0x262e1d9837e89af 0xab24c6c45b0ae5 0xd4a156c2af038a 0x220c33342af8566) (w 0x128c2fd82fc931f 0x26462a185708bf7 0x11da4c9c2330501 0x25e4285499587aa)) (q (w 0x1ae635c801092f3 0x18524cbc5a505f5 0x18561be80031212 0x5ea0dfc1bf0021) (w 0xb241a949098112 0x121e24984869333 0x266e0e4804506fd 0x11fa4cec8b508f5))) (q (q (w 0x191c336499f881a 0x160c4ca87529343 0x268e1e783ea932b 0xdc24d2c45708f5) (w 0x1a6a4d3c2fb1112 0x16740de49a980ea 0x26ae16a85250b3b 0x26b60b788910871)) (q (w 0x5ba4d7c83308f5 0x158424449b18206 0x225c0b944898aba 0x221c1b649b385f6) (w 0x26d60b0834c910f 0x11e24dbc4e906a5 0x10041f189b99196 0x10ec453847e9377))))))) (q (q (q (q (q (q (w 0xa0c25b851a937b 0x26fe19183710aea 0x270617282ef0695 0x5c44e1c83308fd) (w 0x271e03b8403138b 0x15d24e4c15702dd 0x20ae25c84611056 0xfba4b4c9690501)) (q (w 0x5f24e5c06500ba 0x268432249cd8346 0x12ec20585068c8b 0x26861ea84f28977) (w 0x273e23f88cb07c1 0xbea446c88d0c71 0x225c17d49d18566 0x10e4448817293a7))) (q (q (w 0x270e4e1816e93ab 0x5ba4ebc4010a0d 0x1b62449c1111126 0x8d44cc49d98332) (w 0x27761fe847e93b7 0x1b624efc20903e9 0x18641be49e1830a 0x5444f0816e8c33)) (q (w 0x279609386ba93c7 0x11ec2fbc8370bed 0x127a4f3c2fb106f 0x67c4de485d90ba) (w 0x100442e49e9820a 0x191c31c485d8972 0x27ae49485748c73 0xfaa2ffc6130bfd)))) (q (q (q (w 0x11e24f6c3ef0056 0x141a4f7c5070c8a 0x27c620087f50c4a 0x27ce34c80970ded) (w 0x27d61f589ed0741 0xdfa4fbc4010a15 0x4440b749f98e9e 0x27f625c849e93f7)) (q (w 0x27fe32086350871 0x15ba1bec61706f9 0x24a41b646179052 0x63c0d089f29403) (w 0x280e465847c93e7 0x171c0b84a0587c6 0x11da314c6290cd6 0x26e43fa4a0782ca))) (q (q (w 0x40c0c489bc9373 0x282e08882fa9413 0x28363a889fd0ea9 0x2796494832313c9) (w 0x283e2ba882106d9 0x1432508c3c509d5 0x12dc28b4a1387ea 0x6841b885750506)) (q (w 0x10044dc4a159252 0xf141e78747070a 0xe143fa49b988ee 0xd0c12a8236942f) (w 0x286e03b81709433 0x236a50ec31306e1 0x6e424348db81d2 0x7c60d981f0890f))))) (q (q (q (q (w 0x15420fcc1b303f1 0x6e424545518932 0xb360db82cc8917 0x8e211bc1b5046d) (w 0x6d411e4239836a 0x8ee0da823a847b 0x8fa0fbc1b303ed 0x125c280423f836a)) (q (w 0x134e24a84d28a03 0x23d226ac49509a9 0x6e44a848f58366 0x254e0dc895292a3) (w 0x2862244c1b90911 0x123c25f4a19836e 0x15262488548897f 0xf321c7c373071d))) (q (q (w 0x6b411143cd86ea 0x130624784c08447 0xafa261c48f0985 0x6ac0ee42bf835e) (w 0x10861bb842083bb 0xe320efc1ab03bd 0xdcc1c5438d86e6 0x120e0d884828717)) (q (w 0x264a288c4970a21 0x24944b549938136 0x231e39f88c6924b 0x8824b5c4911355) (w 0x6d44ad4221835a 0x26ae22b89e892b7 0xa2cfc59f0005 0x166400145a18b42)))) (q (q (q (w 0xe2cd80028b33 0x6f22cdc5cd0379 0x174c0de45cd8b9e 0x6f62ea81bc8b9f) (w 0x16222e9c6890b11 0x1a342de45898d16 0x16de33e85b68b7b 0x16e22d8c66b0b61)) (q (w 0x184c2d945b98c8e 0x16ee30985ba8b67 0x192a2dfc6130b7d 0x1a142da45d58d0a) (w 0x176634285d88b6b 0x16622efc6850bbd 0x1a1c2e645998d0e 0x184e33b864c8b9b))) (q (q (w 0x173a001c6770005 0x18f430e45cf8cca 0x188631e86208c3b 0x167a317c63d0c5d) (w 0x18f41be459f8c7a 0x17d630285f486fb 0x422d0c6050b41 0x70c00841b38366)) (q (w 0x6e60dc80108387 0x420dac1b50021 0x70400841b7836e 0x181638f80108383) (w 0x4231ec6f50021 0x1cec00846478e5e 0x193639b80108c97 0x42332c6d70021)))))) (q (q (q (q (q (w 0x1ccc008466b8e7e 0x4634b80108cef 0x742004c00903a1 0x3c0e8400d801a) (w 0x12341bc8482801f 0x120e249848a83a3 0x271a245c1af12d5 0x11441be448d831a)) (q (w 0x240db467d88b2 0xd6c1b64685801a 0x1a26031823a8d0f 0xd4c1a682550475) (w 0x1a3600580f50d17 0x142a34bc61106dd 0x1bd61b786d78b4e 0xf9a38fc59f0be5))) (q (q (w 0x3f4038843b113e 0x1cce31483e68e5f 0x142a39bc1710ded 0x17c11d473b91ca) (w 0x25ae10285a28e7f 0x20861b888210ae9 0x146428a8283096e 0x3c0048714938f)) (q (w 0x18a41f149e9801a 0x287e03b84050c53 0x26b2510c4dd0a15 0x13d42754a238206) (w 0x289e01481b2944b 0x1d421bec37d0cbd 0x197425f465f8ac6 0x23c0be44bf8b9a)))) (q (q (q (w 0x28a62c187528cbb 0x288c2e285230cf5 0xe0449e467b9362 0x197e32f89289363) (w 0x28ae4b081250e29 0x1c52516c0fd02f9 0x145a517c15f02b6 0x169c2864a3189f6)) (q (w 0x1d3c4f44a3386e2 0x28d60cc899c93d3 0x11f251bc8a7086d 0x28ee2008a3993b2) (w 0x28f60c7817d0ded 0x15c251fc19f06d9 0x290625e850d0402 0x290e1da83b10a29))) (q (q (w 0x291628c83bb0a2d 0xdc2523c2f10295 0x5c2d04a498506 0x292e1f283e100a2) (w 0x10dc21d80dd0841 0x10845258630949b 0x37621b843b01ba 0xf941f080510799)) (q (w 0x29461aa899c949f 0x168c3304a538506 0x2184262837e8cc3 0x295e439847a94ab) (w 0x28ac2254a5986da 0x1d3c1bf8a431457 0x24d427583d508de 0x165252dc4f90ac2))))) (q (q (q (q (w 0x14b421c4a5d8092 0x1d0c0b2899494bf 0x148c41849958b0a 0x1904319881f086e) (w 0x292c3114a618c7e 0xb942a84a63949e 0x100452a875494cb 0x1bda52ac74f07ea)) (q (w 0x299e0a8816113f6 0x207c20a8a150d31 0x192432088610c22 0x13e41bf8479098a) (w 0x45c38a4a158e9e 0x26ec038817f023a 0x29a60b08477078a 0x290417f85dd03bd))) (q (q (w 0x148c29683870b3e 0x10e421d815502a6 0x1d14088818513f6 0x265453441df8e26) (w 0x2b21c3c5850e86 0x3c4459817f0346 0xe1c21480070016 0x16143a1816107be)) (q (w 0x148c21c43878eae 0x1aec082890f0bbb 0x207c0ef86f7070e 0x172c2ff863311ca) (w 0x192431f86430c82 0x28543aa84790db2 0x126c2b1874114aa 0x1d4c47387490eb2)))) (q (q (q (w 0xd320efc7570b06 0x27a4160836308e6 0x146415382a509d6 0x100c3aa869909f2) (w 0xe1e49a83f50802 0x1d541f084f91421 0x18fc53088c91423 0x159c1c2838708f2)) (q (w 0x1d4c0ef8751126a 0x1d5c2c285830e86 0x77e47387490eb2 0x1bdc0c289af13f5) (w 0xd321c3c15102c2 0x27fc23d49af8b1e 0x29062ad81de93ff 0x37421b842b1061))) (q (q (w 0x19044648633103e 0xe1420084790c7e 0x5ec397817894ab 0x29861ad8a348e5f) (w 0x1d4c27c8a450506 0x25f44304a698b0e 0x273c31f83f51002 0x1cbc37b4a6b88f6)) (q (w 0x7445358181030a 0xe1426c85d30c26 0x1d143898a550eaa 0x133c52985168e5f) (w 0x16441b289e90332 0x19c1a9834f058a 0x11dc1e2872f07ae 0x1b645348743070e)))))))) (q (q (q (q (q (q (q (w 0x1d3c2af874106fe 0x1d4452a875507be 0x239c0ef851f1482 0x1d1438987590e92) (w 0x135c267851483bf 0x1cbe4ec847a870f 0x106c21b86350c82 0x29043a8838503be)) (q (w 0xb320efc8e70e92 0x294e1a78a4185c2 0x21ec0b74a5586a6 0x16142ae875694d3) (w 0x27940cc89c694d7 0xfd443083bd0896 0x21824f2c4f91486 0xbea1dec3b9077a))) (q (q (w 0x3f449783190a4a 0x6642b287410896 0x279423c86490bfe 0x1d4c1de84f91486) (w 0x24d2497c7570b06 0x24bc23784eb0ac2 0x1aec27c86d90eb2 0x1d3c1bf83bd14b6)) (q (w 0x77c3ab85830ea6 0xef452d86bb08c2 0x160c3a981df0eb2 0x24be3a7875706fe) (w 0x166c2ec831503b9 0x128412782010712 0x14342838575141a 0x20c425c85210a8e)))) (q (q (q (w 0x1c4c3a685610ea2 0x239440f87550802 0x18fc32186411002 0x93e3aa840108f2) (w 0x28ea1c4c74f1455 0xf143fa88770c86 0xe5c38a816308ee 0x118435d83890702)) (q (w 0x1d544ca824f089a 0x12e45128506849f 0x23942b08751126a 0x11bc0cc847d0c86) (w 0x24bc3aa8401049e 0x160c3a9837f0db2 0x29ac3a1874f0eae 0x77c2ae875903be))) (q (q (w 0x93e1c2843683bf 0x1a321c4c41b086d 0x1a3621485d981ee 0x5340a780e501f5) (w 0x53e2d1867481cb 0x21820efc1df0e95 0xfd420087550996 0x1d2422b86ba925f)) (q (w 0x22438a812b022e 0x26560bc817b004e 0x26e61c283891371 0x10a24f2c591069d) (w 0x11dc35d817f022e 0xf941e2845700e2 0x1d241c28a171372 0x28424dcc6331192))))) (q (q (q (q (w 0x155c3a489b9070a 0x24d43a881611192 0x24bc2c287430aaa 0x160c3a9874f06fe) (w 0x265434c49b98eae 0x11f423c8181032e 0x24bc36c89b90c7e 0x1d0c3a9816106fe)) (q (w 0x1d3c37b85850b06 0x26563a5875703be 0x107e20f81090879 0xdfa4dcc46306fd) (w 0x15540ef4a0d88d2 0x1aec4d587409423 0xb32194c32f0652 0x28ae1a5834f01e6))) (q (q (w 0x12dc26585070ea9 0x278c48289e89477 0x13f408885810652 0x156427587410b16) (w 0x188c52783d91476 0xf1403e80830b42 0xe141f083e5083e 0x28443a887130e8a)) (q (w 0x18cc46486490b96 0x11f432188e50c7e 0xdfc49786d9030a 0xca60ef87530e9e) (w 0x24d419485570e91 0x1d0c4ca874b1422 0x77c3ab85830b0a 0xe142aa87508653)))) (q (q (q (w 0x118c35d87491412 0x11341bf892f08d2 0x26542c187530652 0x1d5c0ef874f0e96) (w 0x107e1e28a248653 0x27ba231c87308fd 0x5841a746d989ea 0x265627f8592925f)) (q (w 0x77e0ef85530651 0x27d2194c5d50b35 0x1cda4f1c3eb0766 0x106c23b8151145e) (w 0x27b41c08071086e 0x8da39bc3eb07de 0x16441a649e984b2 0x8dc0b1847701ee))) (q (q (w 0xfbc4f6805f0e2a 0xf3c27984eb04b2 0x2846322850a9413 0x1a643f981a108fa) (w 0x13d43aa837f0822 0x1d1c1e784eb07ea 0x13e43a7895103be 0x1d1c1e784eb1412)) (q (w 0x1d2c3a7895103be 0xe32504c7571452 0x289621c8437003e 0x13cc517c05f07dd) (w 0xef42354a3b87a6 0x29b61c983ea94d7 0x27b411b89570e29 0x13ac27982591476)))))) (q (q (q (q (q (w 0x20a423d4715879e 0x13ac1fa86d894df 0x1d5425c83cf0e2a 0x29c63a881df0e8e) (w 0x29c4420c4f91081 0x1d643a581df0e8e 0x15843a784891412 0xa4414b85a294e3)) (q (w 0x19b44388a3894e7 0x13ac1fa84f50a0e 0x1d5425c83cf0e2a 0x1d3c24481df0e8e) (w 0x1aec52d85610ea2 0x1d2c538844d08c2 0x1d5c5148a090eb2 0x149e29382fa8cdb))) (q (q (w 0x1d6235dc11102e5 0x197a38ac5631252 0x207c3aa85731062 0x173232fc7590c82) (w 0xdc430d84bd0526 0x126c38a838d0aea 0x18443aa87130e9a 0x1a641d28641103e)) (q (w 0xf3c39b89f90822 0x19242e5863f0c66 0x197c2a381df0e8e 0x13aa149c7590eae) (w 0x1d4449a84b90db2 0x10dc21c801f0526 0x1cdc1fa865f0a46 0x19b447387490eb2)))) (q (q (q (w 0x1d4c1e7874b1412 0x77c3a387570b06 0x18cc32485cb0eaa 0x1cbc3a589d90c7e) (w 0x1d2c504866d11ce 0x28541fa88608527 0x13ac49a8953094e 0x1d4c1e7829309f2)) (q (w 0x1d6433688e70b06 0x1d1c3a787571412 0x1bda149c74b03be 0x28f225ec09713c2) (w 0xfaa2e6c18101fa 0xf4c1f7465f876a 0x109c0b184768cdb 0x1c4e20789868db3))) (q (q (w 0x19221dec3bd06fd 0xb2c1a94715902e 0x17341c0843a8e5f 0x21c423d84bd07e2) (w 0x15d433c86810c66 0xfd420686991252 0x1d242af81df0e8e 0x1d5425c855d11ce)) (q (w 0x154c3ac855b0ea2 0x190440f89ea897b 0x12e425e84790b9b 0x156c3a8855f0eaa) (w 0x154c3ac855d11ce 0x12dc2e6847a897b 0x103c1f8851513e6 0x157c27c89f91486))))) (q (q (q (q (w 0x154c3ac855d11ce 0x14d440e823a8b9b 0x280234cc34d069e 0x299c34c474d86aa) (w 0x103c39b83d10e9a 0x172c319874306fe 0x192431f85870c22 0x157c3a0874f08f6)) (q (w 0x1d642ae88e70e92 0x12f42e687530aa6 0xa4c4ec81df0e8e 0x191423f41df8e96) (w 0x11fa25ec5070527 0xe0447f45cd88aa 0x185e30b847e8e6f 0x14320f8c20903e1))) (q (q (w 0x10344cf87438c8a 0x1d3e09481788e9b 0x164a3a8c1011365 0x97c2c947538a9a) (w 0x1034508899e91cf 0x24a608f817c91ff 0x7424c3c1d1093d 0xd3a4ecc52109b6)) (q (w 0x10bc16c49e1845e 0x5a4100824d07ba 0x5843ad424d82d6 0xf76191877085b3) (w 0x6d24f5c23106a5 0x65436d49f380c6 0x280611a835293f3 0xfba504c3d107dd)))) (q (q (q (w 0xc8c52c4a11879e 0x203c1364a1588c2 0xa14143859a9453 0xa1414381bc9473) (w 0x296e0b08476947b 0xd3c533c2e106a5 0x3c006889a94e3 0x100c34d4a758ece)) (q (w 0xa413a81f094ef 0x29d60048a7483e3 0xd3a53cc09104fd 0x24d42794a7b8462) (w 0x56c08b817e94fb 0x25a40fb828094ff 0x2a0e01882809503 0xfc2468c10311a1))) (q (q (w 0x25434d4a85814e 0x15042b34a8782f6 0x53c2a44a89890e 0x5740ac889a829f) (w 0x2a3646583e29517 0x1b6a53ac76714e9 0xb2c1a64a8f8332 0x262e4c583f09523)) (q (w 0x2292547ca8f0ec5 0x1dc2549c5550ac2 0x2a562308457129a 0x208254bc09904fd) (w 0x7da410c28b0972 0x20e42514a998966 0x2a6e25c88398aea 0x226a54ec20f03ed))))))) (q (q (q (q (q (q (w 0x9e254fc093011a 0x3cc1a54aa183ca 0x96c28c4aa3869e 0x21ac04a8a76954b) (w 0xe4c1bf486b8e82 0xb54339854894ef 0xf841ec85068ce7 0x199c32c862b07f2)) (q (w 0x24c1f84aa79002 0x16441a84aa9873a 0x2ab620783ea9557 0x1282557c2e50599) (w 0x9c0db46538ca6 0xa744704ab181de 0x56c0bf4ab3838a 0xdc255bc12b156b))) (q (q (w 0x3bc0db488b9116 0x2aee09588c49573 0x295255ec2451215 0x6cc1404abf845e) (w 0xc4c4454ac1836a 0x2b0e098817c9117 0x2b161ad819506dd 0x13aa48fc15f123d)) (q (w 0x5e24f4c4f313d2 0xec41bf4ac78256 0x13ca564c3f307de 0x75c4854acb879e) (w 0x13d427741db83b6 0xbfc10d82ae959b 0x177c2cd42af84d6 0xaee15d82f88bbf)))) (q (q (q (w 0x9aa50ec28b1439 0x220c17c4acf901e 0x12dc2844ad18c0e 0x2b56145891a95a7) (w 0x5fa56bc3551235 0x2b3256cc15b01e2 0x10a45034acd8436 0x14005813895b7)) (q (w 0x2b760ec87be8273 0x9aa4b8c39512e1 0x1c40bf4adf83a6 0xe861d983a095c3) (w 0x23b2571c4cb0a29 0x21c34a48ed8516 0x1d43504ae580f2 0xf92572cae50dfe))) (q (q (w 0x100425e4ae7870a 0x2b7656e8762897b 0x2342546ca8d08fd 0x44421c4ae9870a) (w 0x2bb608088d895d7 0x26ca27dc4fb09d9 0x10041f14aef8222 0x1f7c1c283e695e3)) (q (w 0x14a424f4af38f4a 0x18cc40084370a53 0x243254af5870a 0x1c7257bc7d7001a) (w 0x2be63be800d0012 0x2bee08e80a102f9 0x289a41dc15b1075 0x289e13e827900ba))))) (q (q (q (q (w 0xd3a57cc00f15f1 0x2a8c5134afd82ba 0x2c061128aff869e 0x1c1c004800d0c79) (w 0x164a581c707001e 0x5640bf4b058aa2 0x29bc2b94b07822e 0x2c2607b847694df)) (q (w 0x9e2585c2e70695 0x2c12586c2110416 0x1972587c36509fa 0xd945154b118346) (w 0x2ace27f8ab29627 0x89c58ac4fd09d9 0x8944b3834e962f 0x2c2e16f8b0a9633))) (q (q (w 0x2c6e201840d0f49 0x1de40ae81590e55 0x674206882a963b 0x2c7e46483e2833b) (w 0x2b1a590c4f90a2d 0x26c0084ac782b2 0x1a12591c0a1012a 0x2c963e786ad0536)) (q (w 0x4c4593c0a102fd 0x10944788ab69653 0x8bc0b08b29036a 0x100c23f48f18462) (w 0x2414166834c9657 0x5ec02f834e965b 0xb341a94b2f82ba 0x5ec558834c9663)))) (q (q (q (w 0x2cce2a585929563 0x1da259ac3850ebd 0x2cbc5584b37870a 0x2ce607d81449563) (w 0xd2a59dc11d007a 0x8c42794b3d86c6 0x2a262ad8a88967f 0x256600589590d1d)) (q (w 0x1504118855b090d 0x3d654880f51546 0x29e25a0c5010b25 0x24413b4b4383c6) (w 0x9fa5a2c29f03c6 0x2c0a5a3c027005a 0x11f25a4c2a1053a 0x12e42844b4b8802))) (q (q (w 0x2c0a5a7c28b169b 0x1c3a5a8c2a5054e 0xd8c2c94b538b0a 0x160c3874b558a9e) (w 0x2d5427c870b0aa6 0x162c108858096af 0x2d6626685150a36 0x21845adc5830e15)) (q (w 0x2d7626687070ff6 0x24ac3248ae51139 0x1bdc0d081d908fa 0xa0c5a88b490d2a) (w 0x1bde1fa86f90e0e 0x2d6437b8b2116b5 0x1554387870916ba 0x133438185590aa6)))))) (q (q (q (q (q (w 0x1c1e5ad870e8def 0x1bde5ab86f71605 0x1bdc37d855316a5 0x227627c85928def) (w 0x9ba5a4c41506fd 0x116c35f4b5790f2 0x15943624b598f0e 0x116c35e4b5b8d7a)) (q (w 0x116c3354b5d8ee2 0x116c3634b5f8d72 0x115c3e34b6188aa 0x1b125b0cb610da6) (w 0x1ada5b1c7ab08c2 0x57c0d94b6588c2 0x2d8c3dc4b6782b6 0x115c3cc4b6396c2))) (q (q (w 0x15944344b698d86 0x1f0422b86cc96d7 0x1b4422b87c496db 0x2dc602f827896df) (w 0x159438884550e01 0x2dc413f4b738ab2 0x854107827e96e3 0x2dd604d88dc841f)) (q (w 0xd341a7822f1571 0x1a540d0870296ef 0x8c44e0485390a6 0x1db4200875e96f3) (w 0x2df602d806c96f7 0x11fa5bfc0870ebd 0x66443e4b818802 0x47444d4b8386b6)))) (q (q (q (w 0x124c4a84b85822e 0x254e249895292a3 0x1442244c4930911 0xc454c451184be) (w 0x2a4e2b18a929533 0x1a125c2c11f1709 0x14943394685801e 0x2e1e2078ae28ce7)) (q (w 0x2aca588c11d1621 0x72c5874ab3839a 0x2cee0e38b3a961f 0x76a4acc15b12b1) (w 0x1c09d41db8356 0xb2c07a4137826e 0x4ee3fd898a81eb 0x2cea4c5c00b157d))) (q (q (w 0x67c50a4abf800e 0x2cee12c8500942b 0x2be2532c53514c9 0xb40be477d8efa) (w 0x24c6038893095f3 0x2a725c4c3cf1591 0x8f2257c031095e 0x20042514b8b84b2)) (q (w 0x9e45b88b8a971b 0x2e3e1c284a29717 0x145a5c6c4b71719 0x7d25c8c495092e) (w 0x165a5c9c1c70ac6 0x47c0bc4b9580ce 0x13ac0338236972f 0x1984260423789da))))) (q (q (q (q (w 0x198605189708983 0x2e66094812f1581 0x2e6e35284050f35 0x1fba5cec0a51239) (w 0x1fa25cfc7e10972 0x2b025d0c7dd0972 0x3c3354ba3801e 0x2e963ed8009001a)) (q (w 0xf4e00283d30b2d 0x3225d3c23115fd 0x15444ca4ba98132 0x1ae03582629757) (w 0x24006800f0371 0xb0434242638926 0x2ebe00781b2975b 0x16022e7c5cf0c05))) (q (q (w 0x252c1f94603896e 0x2d743b0494b814a 0x13541dd865e96bb 0x2ec625c85708cbf) (w 0x2c260b18b090699 0x2ece0aa81530b41 0x9f25dac3d5140d 0x2441404bb78546)) (q (w 0x2eee53986189773 0x10f25dec5511681 0x7ac1404bbf870a 0x2f0e4a085d09783) (w 0x1bfa5e2c163144d 0xe1406e4bc7870a 0x116c082892081bb 0xd8c1a649218632)))) (q (q (q (w 0x2f2e440836a9793 0x3c00680090ced 0x8945514bcd8f9e 0x3c00481b4979f) (w 0x34004872297a3 0x1d7a5e9c79f001e 0x9ba5eac7a103b2 0x11ec3e248099012)) (q (w 0xdf42614bd78b06 0x130e07b868e86fb 0x1e9a035c23f00d5 0x160c3c0423f80f2) (w 0x40436247818b0a 0x7642fd4bd98222 0x3c004872a8bf7 0x8f413e4bdb801a))) (q (q (w 0x1d825eec0050052 0x2f665ec86bd0206 0x2f6a5efc00d0021 0x243234bdb8f7a) (w 0x1f2e3e5800d001e 0x237a57bc00f15ed 0x21e41f14be183b2 0x7643f1487984da)) (q (w 0x104c28d4be38ee2 0x2f9e04383e697cb 0x44417e4be9870a 0x9ac0278abc97d7) (w 0x14842504bed84de 0x8ac58a4bef8ae2 0x2fc61c28732962b 0xdb25f9c28b06dd))))))))) (q (q (q (q (q (q (q (q (w 0x6d25fac313030e 0x1e6a5fbc11b024a 0x21c46f4bf9810e 0x2ff62c287c497f7) (w 0x2ffe144807511b1 0xaaa2fac5f50ce9 0xcbc5e942ab8422 0x257450e4c01865a)) (q (w 0x2545db4c038626 0x30160f1827e976f 0x28fa603c0750e01 0x2ac40bc4c098646) (w 0x302e53986749563 0x17c2027c04f0445 0x9ba606c29b053e 0x2772027c26b009e))) (q (q (w 0xc3c2d149dd88be 0x264508430f862e 0x100420687990d46 0x1c4508431787ea) (w 0x304607689ea981f 0x9f2609c09502f5 0x16143db4c158466 0x237604588dc982f)) (q (w 0x2bc260cc09f04f9 0x7ac13f4c1b878a 0xf3c4f64c1d814a 0x30860468a08983f) (w 0x109c2a084e908ed 0x30960528ac89847 0x309e150829d0be1 0x24ea614c18f0f55)))) (q (q (q (w 0x18c4344c2b8902 0x30be0e982fe985b 0x3b413e8b471859 0x30c631f8b4a985b) (w 0x228a619c0950d45 0x25745fa4c358aa6 0x1d843628bd90626 0x2fd6086859492bb)) (q (w 0x11f261bc4c71641 0x161c3d94c3990e2 0x240a61ec4f91877 0x1ecc18b85070972) (w 0xdb4306858711ca 0x30fe28f87b91146 0x69a5ddc4071775 0xc5c61d4c418546))) (q (q (w 0x1852621c44d105e 0x434025840b085e 0x21d4203899d020e 0x1e2c3d589c902e2) (w 0x181c2e087250f5a 0x16f40ab816902d6 0x1ed41ad836f0c12 0x1b8c3b08c4102d3)) (q (w 0x10be14187770e02 0x16f40b580b31705 0x5c41ad836f0c12 0x1eac1b786070b82) (w 0xa0c3bb815706b6 0x2ce38082a30d46 0x272407e8c430291 0x21c430385c10f56))))) (q (q (q (q (w 0x1ed41ad836f0c1e 0xd9c17382ed0166 0x1b8c217828304b6 0x164a059c7770e02) (w 0xa842f8854d187a 0xa0c0598169053a 0x1ddc38086e30ec2 0x5a6522837e8167)) (q (w 0x154c61f442f8b22 0xc5c23e460989ea 0x161c30787b310e2 0x18562a588a306da) (w 0x5aa61ec3171705 0x16fc2ca81710096 0x1924083810d0b96 0x166c18b847d14d2))) (q (q (w 0x1e2c61e82970522 0x55c1ad87250f5a 0x12e3b08c3b059e 0x1ecc0b5c4f902d1) (w 0x164a18bc7af0b0e 0x1b8c1ad87ab0c12 0x1b8c1ad87ab0c2a 0x2a722dfc3170f6a)) (q (w 0xc5c3bb46098052 0xa42ad81f6862f 0x71412a896704f2 0xc5c3da804b06ce) (w 0x1c043bb86e30f56 0x1ddc05985bf0166 0x170419e816e8097 0x2f641b6860712ba)))) (q (q (q (w 0x1d8436283130e02 0x171419a89968167 0x2cc19c831782de 0x1c045ec87610626) (w 0x12e3bb804b0d8a 0x305a059cc170eed 0x305a025c7770096 0x30a402545bf8aa6)) (q (w 0x30b40bd404b8e02 0x12ac26b461582fa 0x14543cc8a851486 0x1eac5c183f50806) (w 0xc5448b44ab8f5e 0x1924308836d0b0a 0xfd43d5819908fa 0x18524aec6e30a32))) (q (q (w 0x1e6435180a70346 0x21c423e8b4b081a 0x28541b686c50c1e 0x244a30ac7b91146) (w 0x19c49149978b0a 0x12ac54c84f90502 0x2e0c2018799014e 0x265c02587770f56)) (q (w 0x1e640538a8507de 0xa8c15086a30806 0x1eac5c183f50096 0x12ae14187770dc6) (w 0x248e1f7847302f5 0x248c0d1899716c5 0x10043518799012a 0xfd425587b5081a)))))) (q (q (q (q (q (w 0x12c3d58b8314c2 0x12ae14187770dc6 0x146c5ee84ad1539 0xfd427c84ff1716) (w 0x183c438847d12ba 0x66430a836d0f6a 0xd6c02587610f56 0x228c25587770dc6)) (q (w 0x20aa025c777132e 0x87c0e844ab8802 0x5c00f8271094a 0x28e42ea85b5022a) (w 0xbf415d82b50572 0xdfa00bc1d905f2 0x814250401f91c6 0x1654328859b03a2))) (q (q (w 0x9c403d80810b42 0x2fd208ac1d904d6 0xa14135421f820e 0xad415c833b022a) (w 0x209c441880110b6 0xdb42c385850c0e 0x5a08ac1d9031e 0x220c400826b142a)) (q (w 0x4540ec8607104e 0x1eb439287ab0f16 0xdb40cc86e2802f 0x220c19d885a822b) (w 0x228c08a8607002e 0x1d840ec87ab0f72 0x4562a987b6802f 0x12c3a485bf002d)))) (q (q (q (w 0x161448140178eee 0x216a00bc0170eee 0x12e0ec8b4f131e 0x1ddc00b835b0dc5) (w 0x20403d859e802f 0xae627c8518856b 0x9b215dcbd90e01 0x250456444ad909a)) (q (w 0x94c12f84ee8b6b 0xa9c15285f08b7f 0xbac17385928bab 0x1ddc2c2891885d7) (w 0x21a230ac01705e6 0x10544bb49238232 0x15d421685489283 0x105428d442d8ae2))) (q (q (w 0x1842df495d898a 0xa2403c826c8b7f 0x265e18a836c931f 0xafa51cc3150db5) (w 0xa244a2471f8e3e 0x2a760388864928b 0x9c244bc89717d5 0x322426c173109a)) (q (w 0x1d446f4b8b87ea 0x2e41d6803697bb 0x200c0b84037816e 0xdcc1bb843c816f) (w 0x2fd611881de875b 0x99c614c27f03bd 0x99e141807103a6 0x37e0d780df0e3d))))) (q (q (q (q (w 0x77a38fc61111d5 0xa541b84c2d944e 0x4444e989fa9877 0xd862e7836093a7) (w 0x21922e7c09f12d1 0x10c0644c3d80ea 0x31061c28932987f 0x2baa621cb1903bd)) (q (w 0x8c45dc4c458c66 0x114c1fe89bc9773 0x29414043fd8706 0x31262d28c2e988f) (w 0x30ba61ec2891879 0x30be1a982790566 0x11ea624cc490b89 0x10043574c4b88aa))) (q (q (w 0xbea626cb1b0d42 0x4144af45f78bee 0xa9c28d4c4f8626 0x89414d827c98a3) (w 0x2dfe5bf86f898a7 0xf7649383dd0d79 0x10cc5ec81050d6d 0x13ee11584fa98ab)) (q (w 0x2f4262bc08702e5 0xcbc0a54bd1801a 0xd8c5ed4c598082 0xd7c0de4bdb86ca) (w 0x212c1b78321063a 0xa9c3424c5b8516 0x13e43564c5d854a 0xb5406f4c5f8d5e)))) (q (q (q (w 0x1e8c2c187a698c3 0xd2c456823a98c7 0x31962c187ea915b 0x1f5c57b4c678fca) (w 0x2f34634c58315ef 0xa2403c891a98d7 0x1acc18a869a98db 0xdbc1b6828918df)) (q (w 0x1cee39d85c698e3 0xf5a639c5830edd 0x27da63ac06709ce 0xf5427749f78516) (w 0x31e62c187e498ef 0x192c63dc5830ced 0x31fe1538c3698fb 0x1f72640c5830f9d))) (q (q (w 0xe14641c7e10b06 0x27dc3228b4a990b 0x2d2c32289d6990f 0x39e07380fa9913) (w 0x322e20087431695 0x2d2c646c8731095 0x3246023814a991f 0xdb2649c23b069d)) (q (w 0x17e442d4c9586ba 0x160c3d945f984e2 0x202640484a2992f 0x2d5e0ec8b5715cd) (w 0x326622a831514b1 0x1246248848f0add 0x11f2444c88917d5 0xd7c2cd47438e86))))))) (q (q (q (q (q (q (w 0x32760ec8bea9937 0x327e0c7888906e1 0x2f22650c3f514d1 0x1c8a651c00d175a) (w 0x1f4a652c16502c6 0x3c5ef4ca79722 0xb943424bdf8012 0x32ae2c287a69953)) (q (w 0x2f92656c87108f5 0x37a657c2a7099e 0x241c17f4cb185a6 0x6640d08692920f) (w 0x32d608c863c9967 0x376464863301b9 0x15d25c7c1d9171d 0x129265bc31508aa))) (q (q (w 0x28e43784cb9870a 0x1d7c18a87a89473 0x29d418a8ba49977 0x32fe22a8a58997b) (w 0x1932660c19914b1 0x330e0068009001e 0xbfa662c1990dc1 0x33261a58cc78566)) (q (w 0x2f32665c25317a1 0x1f9a666c77d0b0e 0x333e3c087850b0e 0x1e8a668cc970f6d) (w 0x1e1a669c7750b0e 0x33563bf87831762 0x335e3c385870fd1 0x336638585870df5)))) (q (q (q (w 0x336e3ad85870ed5 0x33763ba80870df5 0x25e24e4c1851391 0x6fa4bcc21b09ea) (w 0x67c35b4cdf87aa 0x1f4c6614ce1831e 0x338e1c287de9987 0x339636184610f51)) (q (w 0x2f7a673c4610f0d 0x339c35f4bdf8d52 0x3394200881099cf 0x1e0a408c47b08fa) (w 0x8da674c7e50b0e 0x21c574423789f2 0x1dfc2c387dc95d3 0x21fe1fa887e99d7))) (q (q (w 0x33b63d384030d61 0x2c7e31f8403163d 0x2eba677c23509e5 0x2d025d7c00d0012) (w 0x2bd431f48e791ce 0x52a57ac40108fe 0xa342864cf185c6 0x1d32679c4b9081a)) (q (w 0x6d4279474d851a 0x217e42f826c99eb 0x33de36784570f69 0x1dda5b6cb6d0f65) (w 0x5ea67cc6bf08ae 0x197267dc08902be 0x56c3a74cfd825e 0x8fe11f86b099ff))))) (q (q (q (q (w 0x1b2680c09d02fd 0xbc4073426184c2 0x31561798c5481cf 0x238240ac0ef1029) (w 0x123c26048e19722 0x2eae0e58baa8983 0x2ffa61ec18b1879 0x11cc1a74bff8316)) (q (w 0x7e5c8801e9a07 0x2b6a682c40307c5 0x4a40da4d0780c2 0x10a43474d09825e) (w 0x3436129873e9a17 0x3424687c1b706a5 0x5e43a780271a0e 0x2f42688c16102f6))) (q (q (w 0x73c1bf4d1384b2 0x345e129823a9a2b 0x1c2268cc00b1a0d 0x150c4ca4bc7978e) (w 0x34762c2869c9a37 0x161435f4d1f8d62 0x1afa691c6d11a43 0xd2a692c6cd0b0e)) (q (w 0x4bc49b4d278602 0x2d665ac8776926f 0x2e4e1708b930611 0x1e2a694c40515cd) (w 0x116c3664d2b875a 0x78445c4d2d8f66 0x34c616381b69a5f 0x1de2699c1230611)))) (q (q (q (w 0x1b2a3bbc77708aa 0x32269ac7b108b6 0x32ac3ba4d37808a 0x2d4e5a986fa9957) (w 0x1df63be858515ed 0x1f8469cc5850efd 0x2ff65fe87789a77 0x1e0a69ec0711279)) (q (w 0x35063f58d3f8b0a 0x1fb43da84550f85 0x35162c287869a87 0x305c3bb4d478fde) (w 0x305e5fe8d4708aa 0x35261c284011379 0x1f026a5c7790eea 0x352c2c387a31a92))) (q (q (w 0x352e3bb87869a93 0x2d6466b85871a59 0x35362c387c096b3 0x2d9c0bd4d4f8ef2) (w 0x30560458c1496cf 0x20826a8c40115cd 0x193435c8d538646 0x8340fa4d558c8e)) (q (w 0x355e145826a83eb 0x11fa6acc1590e9d 0x6845914c8d991a 0x35760cf86b89ab7) (w 0x6046ad817b02ba 0x6046708d5919c2 0x357e0cf86be9ab3 0x60408f8d5b02f9)))))) (q (q (q (q (q (w 0x358e0d188b29ac3 0x35826b2c1990dd9 0x27326b3c1811166 0x2341e94d69812a) (w 0xd3c1b28ca29ad7 0x35be04a81a89adb 0x13ba6accd671ab1 0x8a465149e593ca)) (q (w 0x160c3664ca39ada 0x35b6145899c9acf 0xd541a782351acd 0x208419186d11ada) (w 0x160c51d87dc9acf 0x32341fa84010f42 0x359c36587e10646 0x28ee0ef855f126a))) (q (q (w 0x35541638a510699 0x28ee0ef828b1476 0x28ec0b281631aa9 0x11845ad4a3b83be) (w 0x28ee1798a3b08aa 0x2d6e0cc819f0d69 0x86c56b4a3b9476 0x359e1a9834d191b)) (q (w 0x2b6a6b8c385139d 0x2c0338d738aca 0x35d4528834e9aeb 0x35d60ef828b0abe) (w 0xd3c1a682c70369 0xa2c6ba8a511aef 0x35d60b28a5183be 0x13d4038821b11d9)))) (q (q (q (w 0xf3c275859709e6 0x192c57a872318f6 0x12e42af8b6b0aca 0x35d40b181b90c8e) (w 0x1f5a476c1df14a2 0xf546684a519902 0x157c2b2800b15b6 0x248a57ac8ed08aa)) (q (w 0x209c56f4127824e 0xdbc19386070612 0xd541b2821b17a2 0x35dc1a98bc90f5e) (w 0x49c5b582c70aca 0x28ec0ef828b15ea 0x2daa093c8ed08aa 0x1154093816502c6))) (q (q (w 0x2e5c36a412791da 0x63c0cc81811476 0x57436a48ed824e 0x28ee08f8cb49247) (w 0x1b5456fc1590cc9 0x6640c788ed1246 0xf5463c4127824e 0x15943f5800b15b6)) (q (w 0x230a476c1270abe 0x5fc6b180711302 0x2b3e567836e9247 0x2bc1c28b8b139d) (w 0x253c1e283cf0f4a 0x248c0368acf1302 0x254c0e989df03ea 0x1b3c19381190612))))) (q (q (q (q (w 0xd9410d8bd1142a 0x2f243da8d4306aa 0x15946bb868b06a6 0x77c476864d058e) (w 0x2be09387df0fa6 0x5940fac1630c99 0x359409380af11db 0x298434940af824e)) (q (w 0x106c4ff41278d3a 0xa4c286492388ee 0x19b6046866c8527 0x260c23d8a370c29) (w 0xfb4667841b0702 0xf44046866d08ee 0x1dd453086e093bf 0xfd4200812713be))) (q (q (w 0x12e4145874d0526 0x277e2b28614824f 0x77c0938a3788aa 0x298646a899c824f) (w 0x77c0938a370516 0x24243484127815e 0x63c0cf86d5172e 0x49c0c081990342)) (q (w 0x70c2af877c824f 0x27a257ac1bf0382 0x24d46678b6b879e 0x157c3d34c7b8abe) (w 0x31ec640c7750b0a 0x12e414582930802 0x32d651b81df18f7 0x2bc65a8a3714c1)))) (q (q (q (w 0x32d60ef828b024e 0x1ae431e8a3b02f1 0x1ae43a786d48d73 0x6040cc818f033e) (w 0x3202093c127196a 0xa4c1fa840107de 0x174032828b0972 0x298409381df015e)) (q (w 0x28dc0ef80af0516 0x31ec5304a3b815e 0x28ec51b81df0516 0x47c35a4a3b815e) (w 0x1b5402e817d14c3 0x1b540ad866498f7 0x6640c7819f18f6 0x49e0938a3b0302))) (q (q (w 0x1e0c2c2855f0fd5 0x2be05781271477 0x2c414f8c691649 0xc0c0d48bc304ee) (w 0xd4c49a836306ca 0x2c117855f16ee 0xf446a48cea8163 0x2c430a892307aa)) (q (w 0x5ec07e811f16c6 0x2bc04d817f10b2 0x78424b8ca28163 0x49e1178bc309da) (w 0xd541b7828316e1 0x2d2a592c22f069e 0x31a63078bc390e2 0x7842e78c63164a)))))))) (q (q (q (q (q (q (q (w 0x24d40938a511946 0x2c9611783530592 0xdc416e8c0b0859 0x3522605c57106da) (w 0x31ee49183d507a2 0x2d32640c55f16a5 0x77414884a113b2 0xc742cd85db0ca2)) (q (w 0x16542cc85a10642 0x1fe424888310aea 0x2004472881f0fee 0x12e431f86430c82) (w 0x12463d810f0212 0x99417989df08f6 0x12462af87e083bb 0x7742d0c77f0b0a))) (q (q (w 0x8cc4d041dd9902 0x2c9451b81dc8bb7 0x1e82058c0af0162 0x7761fa84011396) (w 0x14223fbc55f199d 0x13cc27a84810ca6 0xa0c0e987f709de 0x2c25c8a270502)) (q (w 0x594031805d00ca 0x1bd2329c0af0162 0x289c27a88d50506 0x194c67581dd09de) (w 0x2c4032806302ca 0xd4a031c0af0016 0x77611880b1858e 0x194e0db81b506a5)))) (q (q (q (w 0x160c36847f995ea 0x46450a88d58d9a 0xc241858a0e9343 0x78422a82c71342) (w 0x157c6688a5117a2 0xd4c5e4835506ca 0x268616381dd1aee 0x13d468f840d13dd)) (q (w 0xf3c2cb84eb0132 0x107c4e749d9926a 0x277e2008385097a 0x32aa4f7c5850ee9) (w 0x276649a89d913be 0x185422a87f70abe 0x12423fbc4b91342 0x16840ee87dd0b06))) (q (q (w 0x2bc3fc85650fee 0xf3c652449180c6 0x19dc11889df09e6 0x11542af864b0b06) (w 0x2bd425c81b910d2 0x18523fbc6470aca 0x157c2b28ccf13b2 0x58c2d08a370972)) (q (w 0x2bc03184910fee 0x6640c786d480c7 0x16860cf86b88923 0x1ae60058d6116b5) (w 0x1fde3a785d715e9 0x1ae40ad8d611ab9 0x12440c08d590fee 0x31e2031c0af00c6))))) (q (q (q (q (w 0xb2449a87eb024e 0x49e51d822f06a6 0x1ae63f2855f18c9 0x49c51d864d03ba) (w 0x28ea057c063015e 0x18e03180af11da 0x1fa2057c09b10b1 0x1fbc56d858307aa)) (q (w 0x2e0a093c00b0abe 0x27c35987f3081a 0x1d623fbc3d31ad6 0xa6414586b3182a) (w 0x1ea42008b830506 0x1e1c66b86f10fee 0xf3c2cb4127824e 0x1fdc5a587a88fef))) (q (q (w 0xdbc038860f10e2 0x1d6411d828b1ace 0x157c3f7475986a6 0x1d640ee87e90b06) (w 0xb1c1aa835304aa 0x1fb4093866b1aee 0x232c50b475980c6 0xf141e787a91696)) (q (w 0x335c6a3842708ee 0x1ee4093866b0eb2 0x159403187e30fda 0x5640ae866a824f) (w 0x1fde0b2866a8eb3 0x49e093806302c6 0x18c093855f1a8d 0x49c0cc86f0824f)))) (q (q (q (w 0x19c517406380c6 0x1fe64828b92824f 0x232e0ee82311a1d 0x30ea476c1190611) (w 0x9545d549a18642 0x9e24ecc2371292 0x2b6a4efc2a103c2 0x28de0338a2f8016)) (q (w 0x2b6a4f0c9e11aed 0x7744658adb87aa 0x35dc51b834e95eb 0x2b6e0058ada964b) (w 0x2e4e06080bf0571 0x34441e788b7015a 0x159427582351a12 0x1a2a61dc4f91292))) (q (q (w 0x2e442174c65836e 0xd544ce828318f7 0x22ec46083d69903 0xecc1db814a9177) (w 0x1ac42c186ac996b 0xa0c144851d082a 0x133c1aa8591133a 0x29440338ca3069e)) (q (w 0x1a2c16386529947 0x11542b28cd08ca7 0x29441bf86531946 0xa0c6b34ca383be) (w 0x1ebc3cc8087085e 0x2864640845516e6 0x30ec5da83cf164a 0x11dc65189490aca)))))) (q (q (q (q (q (w 0x2dce0ef8063126a 0x11bc32985d91ae5 0x2dcc237886316e6 0x333a329c93500c6) (w 0x24d4031865313b2 0x278422a8c808ca7 0x194c2b28ccf19a2 0x4646914b7380c6)) (q (w 0x15cc178832301f2 0x150c5328551103e 0x320423d85930c82 0x13ac60b81b508de) (w 0x13e44a48af50bb6 0x24d4329856516e6 0x266c1e1411980c6 0x24ac1f542f1899e))) (q (q (w 0x4662af81188ca7 0x6d24cdc3cf19e9 0x59463e89491272 0x18c49a811902c6) (w 0x11cc2754939999e 0x24d449c8af589f2 0x4662af811900c6 0x1a460d0819f0d21)) (q (w 0x16840c0811f1212 0x6040b6874f02f2 0x5740cc8ade823f 0x6640cf8a608b43) (w 0x24e60c0805d02fa 0x1992530c4130cd9 0x33fc08f89390332 0x46608c84910302)))) (q (q (q (w 0x24d208fc4131841 0xf3c49e89e9073e 0x354c35b4665800a 0x57c68049398e1a) (w 0x2dce0538ac095bf 0x1452610c2c70d15 0xd4a24ac495092e 0xa2c4404307860e)) (q (w 0xa2c2844c3b9096 0x328e1e88a2e9903 0x180a67ac2991465 0x315415d46038616) (w 0x31560ec885a8577 0x1972558c1611561 0x4846b4465d8262 0x340622d86c299ff))) (q (q (w 0x31563b68c550fbd 0x1a1a687c13902fd 0x9740364d118c22 0x1d52063c0c7019a) (w 0x574326425d98aa 0x8bc540475582b2 0x347e2a98a2a98ab 0x13aa6a4c39f1279)) (q (w 0x3ea6acc493092e 0x35760a3814d05d2 0x358635f81910db9 0x1a826b2c18f0f81) (w 0x1ad26b5c79b0342 0x2c7c23e4d73830e 0x35d62018079163f 0x1a44363819b0d49))))) (q (q (q (q (w 0x1a4643d8a1a8337 0x60c6b94d798806 0x4603c80109ae7 0x1c0a6bdc2831721) (w 0x35f624886e50306 0x5ba6bfc2a304fd 0xa8c4ae4d81911e 0x361627c8a449b07)) (q (w 0x361e37f84010e19 0xdaa6c4c31d0b35 0xf741b84d8b8516 0x1adc0c886d49b1b) (w 0x86c42f4d739ae6 0x1aac0ec869a9b1f 0xb1411286849b23 0x29e26c9c34f069a))) (q (q (w 0x215c3454a7983de 0x365e1ee8bca9b2b 0x1b0c0cf8a571439 0x36663cd87a50ebe) (w 0x2bfa4f4c48113d1 0x366e1b6828306aa 0x9c42fc82b30b59 0x1f7c0ec876c8b5b)) (q (w 0x223e4478c569b3b 0x273226dc4db1699 0x366c1b849cd8242 0x3316662879a9b37) (w 0x367e37681990f85 0xdfa6d0c0910065 0x35bc0bf4da39162 0x133428a4d6f82f2)))) (q (q (q (w 0x369e4018bf29b4b 0xc0c0db80270501 0x9c5e04da9858e 0x2f6415d86f89783) (w 0x2f6604388d08577 0xf0a6d5c8910879 0x1da26d6c02b0042 0x36be3d8870915de)) (q (w 0x9f26d8c02903ed 0x1ec2304c2790c12 0x2f86380876117c2 0x5ca603cc070d45) (w 0x9442604db380ee 0x77a6dac50d0a16 0xa644324db79ad2 0xf443254db980ee))) (q (q (w 0x11f2474c3ef11d2 0x6940624dbb8c7e 0x36f643a8370818b 0x23626dfc0990d61) (w 0x12b40b94dc18646 0x1e9c1c083f0895b 0x740ff8abc9b87 0x9bc13680d900a6)) (q (w 0x172c2f6817302e2 0x13fc552401d85ae 0x1ac438f864880a7 0x118c47541ff88fe) (w 0x130610384c08e3f 0x18441b8801d06dd 0x504069816e803b 0x66437740d381fe))))))) (q (q (q (q (q (q (w 0x47408b864a81ff 0x28060ae8a00954b 0x231655288c50c95 0x1f1255ec3150edd) (w 0x40448c40ff81fe 0x371e11889689b8b 0x5ca231c40108c5 0x1f5c1bf4dc98b96)) (q (w 0x15242fa82be9b97 0xee41d989a28a93 0x1ffe14687fe8beb 0x2cf254ec2831539) (w 0x2cf63eb8af7175a 0x2ee31685b30175 0x10e22d9c1eb0ba1 0x27c0db4dcd8c66))) (q (q (w 0x3b41a94dcf988e 0x3c43474dd1858e 0x16fc1404dd382c6 0x8bc1818bad04f2) (w 0x6dc1828c468b7f 0xc041a94dd5858e 0x2c644b4800c8603 0x18941f14dd7845e)) (q (w 0x2c7e2018b1e8c4b 0x1a3a6ecc47307d9 0x1bdc3884ddb9182 0x2b6656c84289bbb) (w 0x3600680091745 0xfbc064805b04c1 0x1404f8b949747 0x2e526efc239047a)))) (q (q (q (w 0x2e5611d873f000a 0x3786197832d17a1 0x378e26682110a35 0x16026f2c1c70561) (w 0x16026f1c4cd1bc6 0x36b44b84de7865a 0x49c04f80689bd3 0x8ea034c3d11396)) (q (w 0x254c5444a37946e 0x17440ef4a898a82 0x15fe2bf83c29bd7 0x2cc600580671661) (w 0x1cca11cca370471 0x28ac6674a3782a2 0x3c2c58de29bdb 0x25c41bf4def892a))) (q (q (w 0xf446f78c7d092a 0x37be27c855307de 0x3c6f1858d1bd9 0x2740518b9518fa) (w 0x154c24a8def014e 0x13e42aa85570ab2 0x16044828cce8b1b 0x70c0ad837f0996)) (q (w 0x153c27c8553092a 0x274504458d8b1a 0x1634330837e9413 0xdfa2c6ca09092a) (w 0x12541bf4a09970e 0x162c6f18c6a970f 0x31f627c84ff0aa6 0x3e6237847301f1))))) (q (q (q (q (w 0x3e607c8b09199d 0x10a44e583d108ed 0xcb409b80f90386 0x160416f82e905ce) (w 0x132c6f48c7d0a9e 0x13fc27c858d170e 0x154c2ac85571412 0x7341bf40f9892a)) (q (w 0x23541978c6a85bf 0x183c438882f08ae 0x16361858cd106da 0xd540d0828310f9) (w 0x1ef445886a91722 0x1aa61fa84131256 0xa7458040f981f2 0x21f63cf837e905f))) (q (q (w 0x2f541358c390bd5 0x1e6c6b582310e8e 0xa0c1fa8b490eea 0x86c6c28ae30b0a) (w 0x154c4a4887d0f4e 0x15644a884f90f3e 0x318a43ec55501f2 0x3e443e88b18aa6)) (q (w 0x2da46cc87469397 0x16042768c010462 0x1e6c26885590aae 0x272c2c9836517a6) (w 0x2c063cf837f16aa 0x3bc6268c590d85 0x11f44d28aaf01d2 0x11cc3cd8cc5069a)))) (q (q (q (w 0x9ac2f588710b1e 0x8c43a38bd50516 0x24b427684eb0436 0x1e942b48bd30ab2) (w 0x1dd45808b551396 0x22c42a987a70b0a 0xd9468184f081df 0x16143ba80ef0456)) (q (w 0x3be45885530f4e 0x24b61a7847309e5 0x2c0608081871115 0x1e9c2c2892d0ee9) (w 0x22c407785910aa6 0xdc43018508925b 0x2f52301c6070cce 0x180c413826b0ab2))) (q (q (w 0x1d1c145858b198a 0x13d4496821b0462 0x1e9c2c2877501de 0x22c44e587a50aa6) (w 0x1e92077c55512a2 0x40c21c46038516 0xa64285474788b6 0x65461987009163)) (q (w 0x2bc43d5492d8306 0x9e461387b5170f 0xb8407b8477078a 0x181c464807106a6) (w 0x29c3cc892d06de 0x284434861502b2 0x2844348aa30136 0x9e2496c6150136)))))) (q (q (q (q (q (w 0x33425c8c0ab181a 0x3dc5c88477079e 0xd4c17080070016 0x5c40a88615069e) (w 0xdbc30385c10e02 0x13d445f4b9180e2 0x30ce20985189803 0x228a61cc55f1869)) (q (w 0x5c2635c5630aaa 0x1eaa63ec701180e 0x28c42f84d9988fa 0x309c13c8aa10952) (w 0x6643d544a98462 0x48c4374a318dc6 0x206c0b8486f807a 0xdc4282847e9037))) (q (q (w 0x207c303863f0aea 0x343a282c5c50b82 0x1ffa6f1c23b0e7e 0x28a23ffc50b09be) (w 0x37b6145884b010e 0x36c613e8db104f1 0x22da6f7c28b1601 0x28c4362888b01fa)) (q (w 0x5ea6f8c28b00e2 0x2c1c0d18b110e4e 0x1844451884a8e4f 0x328c23e86490aa6) (w 0x5840bf811d10d2 0x1a8c20680790f32 0x28c46f88b070e4e 0x1c43a4876103b2)))) (q (q (q (w 0x17fc1574727802e 0x6ec15f42af8bda 0x209c441804f05f2 0x6ee145884b0c0e) (w 0x137c25284bb0715 0x147c53e438b89c6 0xe2c3d981bb079e 0x16642f185f30c36)) (q (w 0xbf410d8107056a 0x220c40088e504d6 0x212c303860d104e 0x126c518878b0e4a) (w 0x1e64040807b03b2 0x28420ddc28b010e 0x147c66887af108e 0xccc0dd88a3022a))) (q (q (w 0x1e6460380710ec2 0x1d243938701010e 0x87a08ac7ab002e 0x1c045f0817102aa) (w 0x1d84518878b0e4a 0x2c4459788688377 0x166c0dd81a31166 0x1b142d486e306be)) (q (w 0xc4418685eb06aa 0x30ec13788c30626 0x1c943d680170516 0x1d840ec849b1462) (w 0x11f20ddc1150e92 0x12ee3d5838b881a 0x9bc2f588710715 0x1a8c3d584e3851a))))) (q (q (q (q (w 0x28c40ec81150376 0x284208ac7490ec2 0x10343cc86a3012e 0x36f466883f50802) (w 0xa2c51885551142 0x1ec42ad87610e92 0x1eaa0ddc7ab022a 0xb322f1ca311696)) (q (w 0x211c53645f381ee 0xdfc2f18799079e 0x186e3d7864919a2 0x186c3088c6b1095) (w 0x4543d88a310ab6 0x12ec35141158e92 0x454603801d0c92 0x1e2c0dd87010f5a))) (q (q (w 0x1d24518828b0e4a 0xdb4169859c822b 0x122c2b886830c22 0x12820ddc2970522) (w 0x183440088e509b6 0x12e40dd83710c0e 0x1eb406d85530f72 0xa463db8a310e4a)) (q (w 0x12ee25c89911681 0xa463d882910f65 0x6ec2508c2b1699 0x183425c880111ca) (w 0x8c46cd89170c0e 0xbe417e80db0522 0x1c9451883330f62 0x8c46cd40db8f5a)))) (q (q (q (w 0x245c11284ba8377 0xdb41aa85031b36 0x220c30386790376 0x30e43d88a3101b6) (w 0x4543b087b70ab6 0x254427640db802e 0x17c41b18d028523 0x13cc2e8827d0412)) (q (w 0x12ee00b823112a2 0xf1425d8071170d 0xa4427e895109e6 0x147c08a8cd10462) (w 0x12ee00b88c91146 0x45411889511595 0x228c25d8799002e 0x325a25dc51f19a2))) (q (q (w 0xfd435180991422 0x2d2c23e838b0f32 0x18fc08a8a310f56 0x23ea25dc0db0976) (w 0x220c66882f90462 0x181c0dd8cd089b7 0x36c28f84bb1462 0x17422cec017022a)) (q (w 0x1c04104817100e2 0x27ac0a88161178a 0xd941b182b30be2 0x334426d82f90462) (w 0x28c42ce85c11106 0x147c00b81150ec2 0x311a06dc4bb01b6 0x5c438044bb83de)))))))))) (q (q (q (q (q (w 0x72c2a78b4089b7 0x2a5c2f187988b3b 0xdc414182990d46 0x45406d81d31462) (w 0x239c1b18c0c8c37 0x1eac1c586a3152e 0x15c42a185e30f32 0x28c430d860b103e)) (q (w 0x12e406d81d30a06 0x1364668855b0f62 0x302a2f1c017022a 0x19243208611103e) (w 0x1c943d684b90bc6 0x156c3d885831462 0x160c48b84d919a2 0x178e26c8cd1186a))) (q (q (w 0x13cc2c8847314f5 0x4544a8823109da 0x186e2f187b3002e 0x5c4371892d0e01) (w 0x27ac1a5815106aa 0xa0c2e880711462 0x2e42392c23104f2 0xd5452086e3125a)) (q (w 0x9e414185d11462 0x36c0e980170462 0x1b8e08a85e30f66 0x71c393cbb90561) (w 0x2a8c515805d10d2 0x14ec58786e314f6 0x9e42e885030e4a 0x170406d81d30462)))) (q (q (q (w 0x186c45181bb0c0e 0x28c408a85e30f66 0x72c393453b802e 0x28ac02e8869038e) (w 0x17442818a7b1546 0x74c00b823104f2 0x4542f187b301b6 0x1c9e05087008e4b)) (q (w 0x54402e817110d2 0x17440388a4113d6 0x181c2e080db03a6 0x1ecc30d88a30376) (w 0x5c51881150bc6 0x56426d47ad8e4a 0x27aa26dca3102a2 0x1c943d684db0dc6))) (q (q (w 0x13d45a687b10ab6 0x1704472853b09da 0x228c0dd86070c1a 0x1c4141861b0f72) (w 0x1ecc11885d104f2 0x45406d81d30bc6 0x164a06dca31002e 0x252208ac3631382)) (q (w 0xbac58244db8462 0x12ce25983f28a77 0x160225fc205097d 0x136c66845e3941a) (w 0x186e06d87b5002e 0x12a411884f90229 0x5c30d8483126a 0x3662254c0db0f6a))))) (q (q (q (q (w 0xfd41b7860f10e2 0x30dc1aa88610506 0x2c4c2f88a2b098e 0x5c49a8a31022a) (w 0x36c3da848309f2 0x2d241548d848c37 0x12dc41146e386fe 0x145628c85150506)) (q (w 0x153c3dc88a30dc6 0x150c3d78a310be2 0x36c3da84f90b26 0x13e42aa8b048dc7) (w 0x1c962418935038e 0xd54636892b0f31 0xa9c43086a30e4a 0x120c3d78a31098e))) (q (q (w 0xd8c37144c7926a 0x30da371c0170be2 0x12a43a486e3098e 0x86c49a80db0f6a) (w 0x120c00b861b0456 0x5440b08c7c898f 0x35d4351461b9462 0xf3c3cc8b490f56)) (q (w 0x334427c84eb078a 0x36c3da87af1462 0x1c9626384a90e92 0x218411582150dc5) (w 0x36c3da89490572 0x1c9400b84c70952 0x2d5428785e28953 0x12a466844c78a9e)))) (q (w 0x12d40f883f08953 0x241427c868883e3 0x1c9a392c2eb1616 0x3d42e588690bca) (w 0x20b423f85430c92 0x1ee451887ab16c6 0x2f2c0710d8a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,44131105699797614385815567),(11,117660227911766),(14,8782530966338077492384473463119886),(15,16175014064),(27,45199106531676837930013731261190864902),(37,36574175493948579189768239),(39,747805852612901954708832616486),(41,132505111339181),(49,9150666050926625734753),(52,936862533691736203),(53,4787228079226556281432398797865098),(87,7932924206644854997131),(88,842273747041992851),(89,133055269781590),(91,1445673074652561422),(93,101250489087967362350694408),(98,53198565918797843389317256),(99,7674566190327676354696),(105,708186330525489717430808944659),(109,117659958911062),(110,68623707732133345900019043124610875426),(111,282270278373146871828672757766),(114,7969822201140747640968),(115,16442941589),(119,136903694860366),(122,9003105586046356021395),(124,136905372664015),(127,16241279009),(138,129754922918058),(140,9150620989088540336225),(143,132505043869835),(147,114363102224523),(155,963870386419859607),(156,963870386017198219),(157,125358889885838),(167,289712427268365146958739079202),(180,132506990706864),(181,132506923598000),(205,10201727009),(206,36574175471427282584936465),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,11806974655902626807840),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,194621209395299),(237,2089335797133173826439968242941962),(238,8670811988390866796691),(239,1425454),(248,574474002033364376239985836209),(249,1035927981531660455),(250,8855279413732316332144),(251,1035927981128999046),(252,1035927981531652230),(255,4908699685272983355842388323328032),(263,128104850071694),(271,117570471175457090184601610),(272,2170465435547780508135207559380998),(273,10994736881380184383498),(283,8892389113697733558444),(284,8929278091647650201771),(285,1053937981860438154),(286,1053944578930204810),(287,8929151952371149299727),(294,25942769221037435847080815516898551768567796441114),(295,12618036865563303231567),(302,767595368392434672892147269682),(304,15905955978),(305,124806650757288),(307,3288653839),(328,136905037275306),(329,34155991763778153507848224),(341,1080965627274182828),(342,131953275027600),(343,1072112596985051201050039861270),(346,122406174417886809864421391),(348,132506923434160),(349,963870386419859479),(351,11289920815357093109778),(358,1089971177462849682),(364,819742553758187574),(367,1638573),(373,15839207605),(376,72845750562080487002939537),(384,842274847426166938),(387,842273747041992855),(391,123617129618052973334986786),(395,151046518514938761147261861910),(404,13097638680886774136866),(432,247606446115881701997610811420),(446,2434166482744992868098160277864488),(451,74962293209726508034818217),(452,1540347076943732806),(453,1585329197751205905),(454,12027736546106405347334),(455,12027736550504451858438),(464,1035947225669755014),(470,188022327369750),(478,132506923598041),(486,1486246156249423882),(489,8671005660219421343883),(494,136351656902713),(500,68916704750315353595338895),(510,3579060206902842753046),(527,129207783759947),(528,1522279351851835410),(534,113652751966364216383176756),(535,132506453516464),(561,11843318655411645177888),(577,16242262243),(579,15705358563),(580,1859799),(581,4316799350066922192914),(582,3579064710499651502097),(584,10603995169),(586,16175112400),(596,133055269748822),(597,299615645461932311582263738393),(598,14508844018487257410486286),(599,128106460790951),(601,1040445326933418126),(605,1040445325121503367),(606,34156139369260888915304480),(607,2271889873848535090615370587144226),(608,297137347494716231541116469282),(609,8634004066435935133834),(611,616566985757308730216631640217),(617,1117024664621465768),(618,1080992019110232232),(619,74962293209726508034818248),(621,1085496717980688559),(625,34155733284153649193426958),(635,269902968788123804504984715298),(637,1085496717980688557),(640,131957302050988),(642,86744892178375571109511200),(648,130307833077937),(650,72846488431799449416040480),(659,93696068076206599713513494),(660,13208386727914704101446),(669,1117025764334076089),(676,35365286459710967164330002),(680,136355885498548),(703,616568194240501072015941640328),(708,224308023345210),(710,2776772209432501820010022755062010714068877343),(714,14351864145614343323654),(715,8486466158039661658246),(716,14499438098204019736582),(717,14315123789751604543522),(718,1121528264315601077),(719,14942159955973048975366),(720,6899798441129268748321),(721,15089887040847405711394),(722,3449143),(723,3023169),(724,3514655),(725,3547451),(726,31073158711700359245413194597228863502),(728,3481873),(729,8670811988390866698375),(730,8670996659617236861067),(731,3449113),(732,3514649),(733,3547417),(734,3416349),(735,4766930814040091064588401508540555),(736,3383583),(740,136345884762167),(741,3547423),(742,12987052816778589241376),(743,932341341543014539),(744,1058448728514674830),(745,217710953578554),(746,8892294512816187121750),(747,788217906391629963),(748,1053958323832209555),(749,129207784300683),(750,12618099930801560543254),(751,11031603344631304355874),(753,9187577554575086256281),(754,22655985210483563438337002585604205087473308991543),(756,3481903),(758,3547439),(759,3186995),(760,963869287847886934),(761,1089987120515678387),(762,129207180583113),(763,1589801458478759958),(764,36572035410396463296200718),(765,31435871654542306642878486),(767,3547447),(768,13872496542762075086873),(769,1080977165501472815),(770,80273610948675),(772,8597218666330316988586),(776,3547457),(777,3252579),(778,14362820694),(779,36574286156395326617550880),(780,15052993570294320398402),(781,86446092151167885813399599),(782,3318087),(784,3318091),(786,1661872248267030542),(788,24181431311140196295327758),(789,3514703),(791,3318099),(793,3383639),(794,3449175),(796,3514711),(798,711649014735487006),(802,3023201),(803,1035908187906162790),(805,1089951383434608754),(806,1080944184179867760),(809,1085492868415045830),(810,3449191),(811,118211057238167),(814,968361891486376071),(815,8855486620551492485288),(816,1085481323139948679),(817,11142297321521979711530),(818,73148682988747097684164743),(820,68916704646735860700725384),(821,1116972981198831736),(822,1058460275534078091),(824,3383667),(825,222109201236019),(827,1053922586415644778),(829,2454456314850465775970684909076505),(830,122408203798455938494070850),(834,1026919683100868776),(835,1441184320109936669),(836,1053937981860438171),(837,8633918497494601515146),(838,8929278091650133352622),(839,1053957775351300234),(840,29319402960508515843784721),(843,238048294338592),(844,73450877464594764394610826),(852,16174948559),(860,131957100306544),(861,10551929453568162258958),(875,1445717610041311280),(876,133604220297363),(881,71032287928573812939227222),(890,4169450593402606714912),(891,1121528809910419486),(899,133056611729438),(905,1085485721589465289),(906,194067560792096),(908,450658537199416747288189943862),(910,837749804301860922),(911,29319698112930490037305361),(913,927821796849270862),(914,8892172918375295860908),(917,80273610948704),(919,1094477525197996179),(921,23879015370781403396653070),(923,113808983597127),(925,1292595222710714416),(927,1053937981860438159),(929,4169432588351288246304),(931,12618117929806504124441),(934,34155991763778151293124625),(935,824246703410593939),(936,16926990841650492131713038),(937,133606502006965),(938,8855279415932480438384),(940,9150427321111833264248),(955,963872582959571002),(958,1089973376486047912),(960,15704998003),(997,1035926881885814886),(1016,783705507583754289),(1017,95667176218673),(1018,12322934001327489499206),(1019,9150427318912206028920),(1020,467997858884264306003884032134),(1021,15302598865),(1022,113813011112078),(1023,7464674484083645453358037196857361),(1024,3383655),(1025,2629919),(1026,1445673074652561430),(1027,12684796050),(1028,31435871654537908059422734),(1029,1117019159009239136),(1030,1117019161626460249),(1031,2629935),(1032,106394622792125097779666976),(1033,6420237140058287759494),(1034,103366643605651),(1035,238048025903136),(1036,2941215),(1037,2066251526631850197006),(1038,16375980203),(1039,3449209),(1040,36574175471422334782791712),(1042,125358889951385),(1043,3383599),(1044,3088737),(1045,299615645461932312132019552281),(1047,1085470876840091821),(1048,13872496542763753201752),(1049,2892063),(1050,3088695),(1051,170980568399904),(1052,36573843430029008950460454),(1053,87971601784979),(1054,4464634531776756580384),(1055,3481959),(1056,132506923581647),(1057,1026940025945243790),(1058,1508768004556062768),(1059,125358353014929),(1060,3023151),(1061,1441214006924009504),(1062,14206428078128464511811598),(1063,131948912025659),(1064,932333094467477639),(1065,10604380193),(1066,124523824041332732282142752),(1067,1094477525801844870),(1068,968374535870169230),(1069,1396182408629731366),(1070,299615645646426784365235789894),(1071,14508844018487257410519054),(1072,132506923630800),(1073,132506923581642),(1074,2213825479221526577166),(1075,932341340871843994),(1076,963850593868234838),(1077,55011991501149145550733358),(1078,55011991514685236757053486),(1079,6752269527285920596103),(1080,3514721),(1081,2892097),(1082,176478126473248),(1083,3481935),(1084,24181431311148993462222862),(1085,157786428801056),(1086,1121528814138753102),(1087,1040449725315760209),(1088,1445681871819423758),(1089,3383607),(1090,36574286156372784414244886),(1091,4464634531777025081376),(1092,11843201539279130247199),(1093,2029358041783033077782),(1094,2810167),(1095,195611453197918226425913270294),(1096,2810143),(1097,26599578080272879938953242),(1098,3088727),(1099,10588822942266880737311),(1100,1292563332980850710),(1101,819735405792378934),(1102,134156593750204),(1103,2810191),(1105,1117010367546572857),(1106,1117010367546597430),(1107,2892119),(1108,136351656443961),(1109,932341891634380959),(1110,8633923006042299809964),(1111,14315123807345938333762),(1112,1657386792527724561),(1114,194067829227552),(1115,102815008735374),(1116,1058448728581857446),(1117,8633990553438365368470),(1118,842269348257251467),(1119,1062978718233223343),(1120,932341340804694166),(1121,2213825487468333629454),(1122,73145915760945114779795570),(1123,9150301218122102784120),(1124,3383631),(1125,71031291808897980798419078),(1126,2744607),(1127,2941271),(1128,26599578080260235488075790),(1129,1040432130981970062),(1130,133056611680280),(1131,133053390143549),(1132,2066251526631850164238),(1133,1466517),(1134,842269899086766219),(1135,14508844000472858901004302),(1136,9150670557827942449320),(1137,132505715417264),(1138,3481969),(1139,1099010266178748593),(1140,73148535419309650628165746),(1141,1441182670238515217),(1142,6789226075724599992467),(1143,1062977067220336736),(1144,968376735967305887),(1145,833263249520951440),(1146,1035929631336022183),(1147,64987400553562886739443847),(1148,8412683686993449918614),(1149,103366643761203),(1150,968387732895285383),(1151,34156139337730741036646417),(1152,14429339750),(1153,7651246166),(1155,16624574905800796888285198),(1156,720663361889640587),(1157,2028404384168011861222355525255174),(1158,6862832853051513225232),(1159,13872496542762679066649),(1160,16710942806),(1161,16711041110),(1162,136355750281302),(1163,8053997654),(1164,7651115062),(1165,2213825487468602064910),(1166,936862532081139847),(1167,87421577379936),(1168,4464580488031405129753),(1169,61056435924611024069853206),(1170,8486322025257252348046),(1171,136349642858551),(1172,824246703410585742),(1173,132506453680335),(1175,103366643761311),(1176,87421509361679),(1177,13208332681418425950255),(1178,16242229475),(1179,932345738918355079),(1180,4868169539872460803255098067386398),(1181,129207784259693),(1182,129206509420686),(1183,1085497266394235024),(1184,1085497268072161425),(1185,36572072326404258522251296),(1186,11806461172968749006865),(1187,13872496541113814548536),(1188,132506923581610),(1189,932356185352691847),(1190,16710811702),(1191,129207784521917),(1192,2040035),(1193,1859767),(1194,118211057238163),(1195,118211057508499),(1196,1053955573241077907),(1197,74962330094206353063370890),(1198,1085494517279621265),(1199,2213861520664204410902),(1200,8412683686993449918611),(1201,125358755668167),(1202,1026938926433648782),(1203,103915594293390),(1204,96218677321870),(1205,123616539322239865447612450),(1206,8633913992245169840270),(1207,968384981230633102),(1208,1085481323139809415),(1209,941366135064109208),(1210,788222854663643278),(1211,1085497268072218825),(1212,71635164107590728847581198),(1213,102816283967647),(1214,1612416766616289350),(1215,129206710821018),(1216,131951059410991),(1217,133605092835482),(1218,1040449725315760270),(1219,108211921663782136115421254),(1220,1080963428250878096),(1221,8929066404873044705419),(1222,13872496542762007986201),(1223,1360130521329647633),(1225,1058442130840871051),(1226,134156593365165),(1227,1441218405239021600),(1228,1094477526070542490),(1229,8670987641968527491206),(1230,436897546393485344),(1231,12987016787981636993041),(1232,1441218403963764753),(1233,129206576603334),(1234,1585320400987095065),(1235,2066283061725987340310),(1236,6715263390866586460175),(1237,3579060207452397428761),(1238,26599578134303431016529942),(1239,134702725218458),(1240,129206508961863),(1241,16926990841650492131688462),(1242,103366643826847),(1243,8670992143371883397274),(1244,136904500256983),(1245,4169401058206027431950),(1246,29319698144468883111936022),(1247,931027632500442595834974175257),(1248,134702725243050),(1249,29319698112917294823981078),(1250,29319698112917294823981070),(1251,72846488431799447536992288),(1252,10551974491763392094230),(1253,136905372663886),(1254,968361341327909006),(1255,29319698112943136233275424),(1256,1396214294534086678),(1257,26296202859679909463449626),(1258,26599578134303431016497166),(1259,13577312604388730871887),(1260,74962330125735402235445422),(1261,8966176068551893532811),(1262,12987052816778052313120),(1263,1085468127255675049),(1264,6936818045462168944774),(1265,8486479672687237652682),(1266,1058456975657222298),(1267,29319698004843549425926166),(1268,8670879544034477555811),(1269,1058448728716075162),(1270,114363102478471),(1271,113262180851790),(1272,34156139369260888311283782),(1273,94018647244934),(1274,8486466158589753508040),(1275,13577312604388260962351),(1276,100059182276625),(1277,10551929453568162258970),(1278,13208413754460270772294),(1279,3579064714901120614422),(1280,1058448728715944075),(1281,184174707867680),(1282,3579028681705518268430),(1283,115462278439051),(1284,1121528814205960399),(1285,11437373169657520209951),(1286,136904500256921),(1287,4464580488581496635424),(1288,129206576603278),(1289,1657439569421598768),(1290,66526963531801),(1291,100949475365906288218857546),(1292,851278747542053002),(1293,10551893412126692425745),(1294,11806425144171730042905),(1295,34155069322960886986653713),(1296,13577312603837364265008),(1297,26599578134303431016529945),(1298,846849518089030855946956030024),(1299,792729753094414482),(1300,1445681871819456526),(1301,8929070911221921120426),(1302,87971601694743),(1303,1089988771125354635),(1304,14362001441),(1305,4169432579003828797472),(1306,436897546393485341),(1307,46848790428935384109146126),(1308,136351656124444),(1309,131953879081072),(1310,14905419600110645796898),(1311,1441205211099496473),(1312,1089975025887764626),(1313,132506990485703),(1314,132506990485680),(1315,74054676273597726984421512),(1316,175933739171872),(1317,8296332496021207130562548075782162),(1318,103375628089503363965288518),(1319,100957481266335730660638790),(1320,16242262245),(1321,73146911988722182323912850),(1322,8929066404872709161106),(1323,176478126538784),(1324,436897546393550880),(1325,115462278439071),(1326,14352192925980401221638),(1327,12618090908758831423510),(1328,1085496716705276043),(1329,55497418957532510145617503549334413330),(1330,16645005491),(1331,851283146058317978),(1332,3579028655864109285398),(1333,1117025214511390934),(1335,4464634536726706454560),(1336,102816485294234),(1337,15089945614031377539106),(1338,819754099772031030),(1339,127008895525063),(1340,1040428282691068039),(1341,1058449279075868826),(1343,87421443268750),(1344,8486322025257252274310),(1345,896312544523829383),(1346,936862535235526815),(1347,55012581873554787681091600),(1348,74962403921718345767469234),(1349,6899902026121131114550),(1350,29319698112943136232964110),(1351,12214255649),(1352,1094478076094660755),(1353,15502876726),(1354,819708464468508697),(1355,932341891634348177),(1356,109413622153383),(1357,36574175471422335722389542),(1358,6530791449827391823894),(1359,7637771781922016583734),(1360,1040428282691272873),(1361,103366643761299),(1362,8928940288138948984946),(1363,13245271208861257801798),(1364,968388282986668167),(1365,1067455927970775194),(1366,1085481323207401670),(1367,1103514961828012178),(1368,103366643679391),(1369,1117025214175502509),(1370,87421241942158),(1371,118208171499662),(1372,98416425255046),(1373,118208238706835),(1374,1089971173502894137),(1375,6789163015433742393479),(1376,788210208669253766),(1377,968361891486351495),(1378,1441184319573041169),(1379,968376734960574611),(1380,125358218756238),(1381,129207784562858),(1382,129206173147179),(1383,2213825487468602114080),(1384,1445686270402904102),(1385,1657452763561164848),(1386,4169234402477342982158),(1387,6973085458485666381838),(1388,1089988771729105038),(1389,1090000316802752651),(1390,1035927976296177703),(1391,113810125013131),(1392,87421510402063),(1393,1121528814205796553),(1394,927828394320977935),(1395,12322888959833724805134),(1396,255042247670909137507758366745),(1397,12617969311018801094687),(1398,16926990832643292876972046),(1399,26296202859679909463449614),(1400,12322934001327489499150),(1401,827016490278240978391219650574),(1402,132506923581595),(1403,1089970077414260850),(1404,752189109372567687),(1405,788217906391621767),(1406,846779545692659851),(1407,846779546095444138),(1408,247724370334834713),(1409,810742502202261534),(1410,1117025764334076084),(1411,842260551761551502),(1412,111063292403859),(1413,102816753819818),(1414,101716571013289),(1415,1117025764266959021),(1416,87421443252359),(1417,8929066404873380405418),(1418,129207784399021),(1419,129207784300717),(1420,842269349196808334),(1421,1080977166776803345),(1422,716157561896435770),(1423,3579024175354293133326),(1424,132506923630768),(1425,788217355763310608),(1426,73147908139928159322849414),(1427,788217356300238983),(1428,968370137823658119),(1429,12986944725439192760337),(1430,73146948904731627220058258),(1432,73147502307052189104947339),(1433,136905507045564),(1434,7600878270131204579382),(1435,8486321976872633163830),(1436,55617229250799540561395848),(1437,131957302050987),(1438,73146911993221933660700786),(1439,1058470170803527855),(1440,1099010266178748588),(1441,792729753027223687),(1442,788223404620783751),(1443,96768768532615),(1444,132506453680273),(1445,1585329197751590944),(1446,13577348635934797389872),(1447,13577348635934797389871),(1448,8892141388778314014750),(1449,133053390503966),(1450,136905036882101),(1451,255041945181199821217651351566),(1452,9150639020532969963609),(1453,10201341985),(1454,9150548930945954291766),(1455,74959009283906837427200087),(1456,136349643120727),(1457,136353804386393),(1458,5829855740962542395422),(1459,752189109372567686),(1460,7896134288640320413774),(1461,8670987641971212140682),(1462,1053959970750283865),(1463,1089954680358510679),(1464,96768768655499),(1465,7637740263871517638790),(1466,842269899086880907),(1467,6936818041062713122950),(1468,1103511113872875695),(1469,8855364996965891448886),(1470,13624508557),(1471,7600878300365559554063),(1472,12987016787981637378080),(1473,436893148279865373),(1474,716156463526002742),(1476,129207918780558),(1477,6493907013966452818001),(1478,1860114746121437222),(1479,108202698242195238399959087),(1481,1085496713618268303),(1482,70730646913613844503167147),(1483,824246703410593945),(1484,6752296548333794738314),(1485,927820695659610193),(1486,936862533691826311),(1487,9150675058121249792105),(1488,9150639029324163661929),(1489,71636529590043331395698824),(1490,1116991675178483832),(1491,1058449279075877039),(1492,62871780364736984255660168),(1493,1117025764669620397),(1494,8412557571359201657000),(1495,1026919682631073959),(1496,13872496542763753201720),(1497,123615100178952994481725446),(1498,129206710657163),(1499,1085463728873529489),(1500,8670811983992216232071),(1501,18777373921608059924081185396179214370),(1502,74962330121231250302075052),(1503,12618036865013211848726),(1504,824254950485975175),(1505,1932106369059119136),(1506,842269899086971035),(1507,8486430102296889712670),(1508,102816485359770),(1509,2213861516815712436238),(1510,1053941280395296874),(1511,846779546028318867),(1512,1026919682631098536),(1513,927840490828922958),(1514,8486430115490425069607),(1515,1585400116922744864),(1516,217903743965704388027491803161),(1517,103916399558752),(1518,14508844000472858901004305),(1519,810742502202146832),(1521,9150620988537844391975),(1522,1085495067438088337),(1523,12322780866295170981919),(1524,100949106358957323512569887),(1525,11437373169657520111647),(1526,3367548648892260790728930442054176270729756678),(1527,931039112868091513011654033446),(1528,255041945144283802426570653710),(1529,1441214007192444960),(1530,129205167022126),(1531,968367938397724810),(1532,927794302950825999),(1533,23878056036510077672480790),(1534,16241868896),(1535,252227419736555537),(1536,1058456975657263213),(1537,34154183771167204275593238),(1538,792729753027199111),(1540,1441218407722090521),(1543,129206576603151),(1544,8670811985642087702675),(1545,788217906391629969),(1546,1058442681200550027),(1547,1117025762857664601),(1548,932341891634380939),(1549,12323339334091253866510),(1550,932345739992227975),(1551,129206576603271),(1552,70729060353993773749002378),(1553,73753441172555982942978195),(1554,1026934528051372167),(1555,8892294512816187367510),(1556,96768164479022),(1558,792727003308638254),(1559,767579348133044891700750114838),(1560,1855545175393820704),(1561,1085497266461343889),(1562,1094492369409720377),(1565,4169216388078565064718),(1566,270241818246037521),(1567,62871559003796005113151628),(1568,108202661326189092844003375),(1569,842268248410013742),(1570,15237406969485557424159),(1571,932341341542989959),(1572,1292624905967648790),(1573,1585333595798167584),(1574,1080977169931051089),(1575,3210003715043029680153),(1576,1085495067505139857),(1577,842269349196734606),(1578,69520134529876093897367686),(1579,10551893420373096783894),(1580,75263602025642968384438417),(1581,8194885798074592952539619394846749),(1582,8892357563211104788625),(1583,1067432284041068560),(1584,289712426013869455805281026054),(1585,133056612122702),(1586,70729060313450381449445510),(1587,133057015005296),(1588,1445717609303105568),(1590,2914855805465093472273),(1591,1116992772810154000),(1592,96723215973965194959642656),(1593,133053121650742),(1594,130305953980587),(1595,129758144053387),(1596,131957099749488),(1597,16174784688),(1599,1085496718316085393),(1600,1657386792527921199),(1601,133056612319334),(1602,8929278100437903990855),(1603,4169450602749730611232),(1604,4169450606599229530144),(1605,4169432588351221137440),(1606,6973639401789924311054),(1607,4169401053256681381920),(1608,65289410679062857111486612),(1609,70729097265496320885604490),(1610,1441182670641168413),(1612,4464548962834349219872),(1613,117269494126181939113377821),(1614,93695551441256902805544991),(1615,29319661111355401872654367),(1616,7711175889568714145814),(1617,1089988771460898955),(1618,927844337978490958),(1619,15369371760),(1620,1103507265045233832),(1621,133054732910670),(1622,235851754438688),(1623,1085481323140030609),(1624,282270278483854357868694290438),(1625,9664471073),(1626,7416487435122425118868),(1627,13872496536165609562167),(1628,13208332681419566997542),(1629,1117005969499996217),(1630,9150404814659709632569),(1631,4464548962834349228064),(1632,436897546393550877),(1633,1080962878159519856),(1634,13825064993),(1635,1396214294466838550),(1636,93698687838172068329078806),(1637,1026919682966642856),(1638,1053944579467083944),(1639,16242262202),(1640,133056612188246),(1641,128656686399566),(1642,931005871798895159290219675704),(1643,136355146842232),(1644,128655343992862),(1645,128655344189494),(1646,7600896314764337471503),(1647,1058457524204880006),(1648,86871619936289),(1649,8855473044873370263623),(1650,9150512885652569923662),(1651,9150422813660022513722),(1652,131957100331120),(1653,128658297012326),(1654,8929151952371149709393),(1655,1058470170803527819),(1656,65288783476259049662759048),(1657,111225640025575111036100625),(1658,4169432579003828666385),(1659,8855401009271242760281),(1660,7896044216647773003834),(1661,87971601719435),(1662,824246703410520199),(1663,968370137823649937),(1664,7600743172038122463310),(1665,111613048217770),(1666,12322861933837510909966),(1667,8929188004809816531083),(1668,824252750724522122),(1669,73148646126795141430788234),(1670,1053939631262097551),(1671,64684246680382504472526987),(1672,1950091078002802717),(1673,1067478468093370536),(1674,1638581),(1675,1053939631262097546),(1676,1089988770118361227),(1677,132503769030773),(1678,102264246001680),(1679,9187325328253854843050),(1680,102264782872600),(1681,133053390454808),(1682,128655343943704),(1683,846779546699489450),(1684,100949475365900790123339790),(1685,188030850195478),(1686,8634040080387332194393),(1687,8670811988390934077609),(1688,842273747645841542),(1689,6789226075724599992455),(1690,8486466127797655748697),(1691,62871559003804801206173836),(1692,126456320385126),(1693,133056343523430),(1694,129206509420559),(1695,131953878524016),(1696,133057014612080),(1697,1117024663345430617),(1698,136351925076083),(1699,136355683713144),(1700,1058472919917772935),(1701,1117010367815032890),(1702,15704260667),(1703,15704997984),(1704,100949475365906288218857486),(1705,36574175471422334178689049),(1706,39881505204134218898388170430679998496),(1707,1360149213027319846),(1708,15772459210),(1709,6457076578413041164321),(1710,7969714099905612628104),(1711,837753100084658209),(1712,102264782405665),(1713,842260551761551505),(1714,128649974259743),(1715,56523849801454888566390798),(1716,788217356233130129),(1717,113259361976353),(1718,4169401058204752142368),(1719,788217356300255382),(1720,255044967790932805512935850016),(1721,10604445729),(1722,3579024175355299889169),(1723,6936818045460759527558),(1724,3579024152264481914897),(1725,16175112241),(1726,1294369),(1727,1085463728604979342),(1728,16926990787607296603275286),(1729,1085494517279613073),(1730,132506923376816),(1731,8855364983771751915550),(1732,117270269065076169429549090),(1733,1441214007192518703),(1734,11807033199947459985440),(1735,51683349887643250088689678),(1736,8486322008206566809616),(1737,73450656103665879947215002),(1738,73450877460084016599351430),(1739,614073271218421522754194161678),(1740,1585384722350604320),(1741,11806758476523107713056),(1742,8855473083357954695207),(1743,16107044897),(1744,59848285179029953738506375),(1745,1638588),(1746,1121528814205796521),(1747,1292595219489218592),(1748,56524034381555443589898378),(1749,1292580927314640918),(1750,8560262142083443318919),(1751,4665484102188652763256395961466894),(1752,8486322025807343861928),(1753,10551893412126692392977),(1754,500915584819723041118006952914951292125218),(1755,716156463458951214),(1756,34155069259910492203434001),(1757,226505905537056),(1759,8929156473015153606672),(1760,36571777074905840835805198),(1761,8929160958470892666951),(1762,513457638600810519),(1763,1058448728514699406),(1764,1950076232918024206),(1765,16241983602),(1766,1860035030454779926),(1767,62568515887658852229988495),(1768,842273747041968275),(1769,8634004070833780318346),(1770,62568811071597777008279690),(1771,68915671611061580860604555),(1772,936862535235362958),(1773,70729908868184121032229002),(1774,1085462078800461854),(1775,70730646913613845308473515),(1776,9187505471138766872729),(1777,4746613740603850056077746822660248),(1778,1080963428250910864),(1779,9187577554574280925337),(1780,72846340893923491622494343),(1781,1058448727910498350),(1782,34155069241904340769439775),(1783,4169211884478937686041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb146c984711511 0x51c2f246c5838e 0x3ec0d388e30806 0x1a8c3cc837f0f56) (w 0x24401080a1014a 0x8bc4348b47180a 0x1b142f88c2715fe 0x1ebc2c980f509f2)) (q (w 0x309c2c5816881eb 0x1d8445180f50a9a 0x1ed400b84a90f5e 0x3d6254855301b6) (w 0x5c40b9810d1765 0x14641fa8d9882d3 0xdb430788710b22 0x12a451885531146))) (q (q (w 0x5c1b18c2706aa 0x3d607a80db0f6a 0x1a8c3d588751289 0x28c428a83f51692) (w 0x2d2428d45158f5e 0xdc435182830bcb 0x162c28a46c5928a 0x150c2a587b91146)) (q (w 0x12a406d87b50ec2 0x1b122a5c0f50e92 0x1e62362c7af1462 0x100c34c834f024e) (w 0x146c2ea86a30c36 0x21c43d5847d07ea 0x1b14303860f0b82 0x1ebc518837f099e)))) (q (q (q (w 0xc543a4859309f2 0xe1a2eac51f122e 0x1eac23e855b07ea 0x15a43d78a310b22) (w 0xd541b6860f10e2 0x36c3da84a90baa 0x245c51880170ec2 0x152c61a84a90a3e)) (q (w 0xe1e07a84a90be2 0x1b8c5e486890695 0xe1c0e382c506c6 0x3d607a80170952) (w 0x1d243dc88a30a29 0x26544178b330a86 0x1d8407a836509fe 0x5c25480db0f6a))) (q (q (w 0x36e547847a802f 0x2bfc27a8b4f0e81 0x2d04473859304b2 0x239440f856f0a86) (w 0x1db425c86430c82 0x16143b740db81b6 0x113c229861881eb 0x1dc44a38768870f)) (q (w 0x181c33c89be88a7 0x10ac2918a4c8953 0x186228ac631086e 0x2ae21fcc3ff07f2) (w 0xffe2e889eb005a 0x4c4095898b1135 0x156c492454b8aba 0x2a222eac22f1316))))) (q (q (q (q (w 0x3c463985530b1e 0x152c5bb8ab91136 0x29c2ea83ff0ed6 0x6a230dca8b1182) (w 0x2e74053817b0186 0x30e460811d168e 0xf3c3fe876706fd 0x58466d8689814e)) (q (w 0x186c66d40c38186 0x25ba061c6890186 0x156c3b4461b80ce 0x1a663b78689870a) (w 0x2562362c2a11809 0x16143ad46e393d6 0x1d26213868e8e4f 0x1c40b08ad908ed))) (q (q (w 0xf84573875b078a 0x10cc28f88c90b0a 0x100c6dd8761870a 0x1da435e81a30d36) (w 0x30c3af8a93152a 0x2a823d6c1810ec6 0xd8c53a836f0506 0x8c453d8b0f06aa)) (q (w 0x155428f85830ed6 0x1d6c0b085850eb6 0x1da432486110b0a 0x1eb423f863f0ec2) (w 0x1d7c3b184030302 0x374c68547618186 0x58445b898b07fe 0x1a6c04a872707ff)))) (q (q (q (w 0x10cc28f80c30ec2 0x226c5b389928ec3 0x99441d8afb10da 0x1ebe0cb86da8f5b) (w 0x5e44368ab90dc5 0x994545817b0bae 0x16143ad87610186 0xffe05083fe8baf)) (q (w 0x10cc28f80c30bae 0x21b22ebc5850eb6 0x1b8e0bd81790256 0x9943718a8b0e4d) (w 0x2b0a371c5d7002e 0x175c00b86e30142 0x5fc2c282d88dc7 0x2842eb80170262))) (q (q (w 0x34141e2895485b3 0x1a6c23e863f1192 0x5fc038886b012a 0x2a2c4c5854b1136) (w 0x60416c85850eb6 0x147c2eb80170dc6 0x1d8c061875f04ca 0x1cbc118874885b3)) (q (w 0x30c3b7800b02b2 0x1b4064454b85b2 0x8bc13f889b004a 0x1db46298bb70546) (w 0x21ac20184010d36 0x30c3af826507ea 0x226a2ebc54b0ec6 0x152c45e88b70142)))))) (q (q (q (q (q (w 0x6044fc8a868a97 0x5842a580fd137a 0x154c45287630bae 0x156c3b483850aba) (w 0x2464061875f0ede 0x64c35e454b85b2 0x26f40c087ad0db6 0x22942a5876319b6)) (q (w 0x1da41c2855d0aa6 0x30c3af876f0ab6 0xae20c9c2d91232 0x100434d876d0546) (w 0x336c0c983f50806 0x152c3b180c30ebe 0x12a40e98b8c8327 0xa8c35e827f0a36))) (q (q (w 0x1a6c3b681810346 0x21ac201840102fa 0x1dc43b1826507ea 0xe142ae8553114a) (w 0x1d7c3b7855b0ed2 0x3f416c89190186 0x344432445d78326 0x60423f83dd0db6)) (q (w 0x1d8c04a8d6902fa 0x1dbc2ae8553114a 0x3f42a5875b05b2 0x298a371c5d70326) (w 0x37421b837b083a 0x18fc2c388c90c66 0x1ebc06ec38508fe 0x64c2eb86e30d36)))) (q (q (q (w 0x1da4452854b0eb6 0x24642ae855b0aa6 0x1d7c3b182d90ede 0x30e38b875d0186) (w 0x5412582db1215 0xdc406981410406 0x362200ac1730286 0xdbc1b6828f052a)) (q (w 0x11fc2d886428287 0x59432640b98172 0x7ac4f08aa30327 0x80c11781f48407) (w 0x330a0fac1eb13c2 0x7840fa836306ca 0x80e683828083eb 0x2c0fa855f0aca))) (q (q (w 0x96c661428f845e 0xb661738279161a 0x31e216dcd270611 0x2fc220ec7eb1172) (w 0xf1438687a50316 0x1c405080a502a2 0x17441188a7b09e6 0x152e49a87df18ce)) (q (w 0x1f9457983c509e5 0xdbc30385831192 0x1c4050870d0316 0xd541a18c470502) (w 0xa0c14f86af0a96 0x107649a87eb083a 0x9e412f84ed18cd 0x1ed420e8cc3044a))))) (q (q (q (q (w 0x157c2b189350aca 0xb1c32682c103ea 0xb6416d428f851e 0x7d60fa828f0612) (w 0x7d4147c2310d71 0x5600a836c83eb 0xdb216cc45b11a1 0x17432642db900a)) (q (w 0x10760fa82811782 0xd4c20e81eb0325 0x21920c9c1f51ba2 0x26c357870d0316) (w 0x36a4038808b0506 0x64c181828104f2 0x64e0fa80fd06aa 0xc0c140805d1b51))) (q (q (w 0x7d40c9834b069e 0xc543c34193851e 0xa3e0c186f083eb 0x1dbc38780ff0d75) (w 0x1fbc18a884a8607 0x8d4529441d8ede 0x14d44d7454b9402 0xd2c29a85928baf)) (q (w 0x161c2c187790f8a 0x1f0412d825f04a6 0x71427f88e08d73 0xd2c159804a8dc7) (w 0x7145ed84f504b2 0x12c6d881de8097 0x7145ed8593103a 0x1d2a025c7bf0ec6)))) (q (q (q (w 0x89438185ff193a 0x15c41a581610d06 0x12c2a185350bae 0x1b8c3e1880b1152) (w 0x1d8c3e387bf0f56 0x2f6c2a9855b0aba 0x160c3bc87c50abe 0x1f040e286b90b0e)) (q (w 0x12d61cc84b48097 0x21f235cc2a11541 0x28446674749877a 0x169e2d389f68ec3) (w 0x17b41b783370cc5 0x15843db47ad8c22 0xd5e1ab81bc8f5f 0x246a3d9c1110f5d))) (q (q (w 0xdba402c85f0672 0xcdc19f80b7816e 0x1b219bc087100a 0x10406680cf00ae) (w 0x32402181a480af 0x32e1bf806d0196 0x142a066c3cf0b69 0x176434740cf8c4a)) (q (w 0x371219fc00b02c6 0x169c5f945b58866 0x189601f814a8b4f 0x201615c821510c1) (w 0x9ea411c28103bd 0x3ac0a5482d83c6 0xcbc2ab842901e2 0x1ff2434c047141a))))))) (q (q (q (q (q (q (w 0x74324486b879e 0x21b6043828b1696 0x2bb243ec5911545 0x29c18148a18626) (w 0x22ce03a885e9147 0x250a468c3c51801 0x2e7c28648e3862a 0x72c0e38b3c91cf)) (q (w 0xc4c0c38750920b 0x5241df837e924b 0x2f40a4492d828a 0x5446c741498296) (w 0x5c24a1cd670696 0x250c0a883551b4e 0x21d24a1c28b1ace 0x8d457e49558806))) (q (q (w 0x28744078d569323 0xcb42a785e2901f 0x278618982fc8bc7 0xa2403a888111d5) (w 0x115429285729103 0xe0c6da49f99416 0x196c3418bee8707 0x4446d586ba949b)) (q (w 0x298e0c58db894a7 0x9e4536c29d0d09 0x2f6253ec2c113be 0x8ea543c3850312) (w 0x1c3212bc0c904ae 0x33dc3e14a8b8516 0x315c4668be69527 0x2a560438708919b)))) (q (q (q (w 0x2b0e6268b9b0f85 0xf9256cc23109d9 0xeac2604aed880a 0x2bce084816e8757) (w 0x115c57ec1050875 0x219c076817c961b 0x237c3814b2f814e 0x1b323f8c7c30fe2)) (q (w 0x60c0c8870b172e 0x2834312470b8302 0x2944b8432b8656 0xd340b1864b16cf) (w 0x1544532837f05de 0x2e1e6bc870685df 0xa8c0a881610d62 0x29943e28a45069a))) (q (q (w 0x29442c7837f0b16 0x2e3607f8c63199e 0x24ac17781271381 0x333c5288b8d0aa2) (w 0xbbe1508af6824f 0x163c2c5882f148a 0x49c2a7882f86fe 0x2f12093cccf14a2)) (q (w 0xbbc28d4347868e 0x282449589c189fe 0x2b8a5c6c37f0996 0x1dba4e0c4cb1382) (w 0x244c46a8385161a 0x15546f08c830ab2 0x18443198d9b044a 0x1604324863f0616))))) (q (q (q (q (w 0x27041fa87fb08fa 0x132c6678b8d18c6 0x1bbc0cc8a5106fe 0x26ac46a49c18f8a) (w 0x320c571c32d070a 0x15544e585811226 0x153c3e283f50ff6 0xdfc26585590ede)) (q (w 0x100c5714b8d94a2 0x272c2c08c831226 0x1dbc2a787c50aaa 0x29441bf84cb0ab2) (w 0x1924189881695c7 0x11345068bd711aa 0xa0c15186b115c6 0x15643b78b8d0a36))) (q (q (w 0x29441bf84cb0fce 0x205e3e286ef0332 0x294440b882f1381 0x2946854817999e) (w 0x318c2078dc2905f 0x44403880770876 0x1ac43b787070606 0x29441bf85671b06)) (q (w 0x18fc31986490b96 0x1fbc668845508f6 0x270607f87c5102e 0xd8c1b282ef085d) (w 0x5440b08b8685df 0xf5c58482cd069a 0x2d2449586b118c6 0xa84267822f0a36)))) (q (q (q (w 0x1f141bf8af71456 0x333c1778bab01fe 0x279a571c81714a2 0x235449384610b6a) (w 0x2cb415982e30c4a 0xe5c2258471069a 0x205c3f787071382 0xbbc07f87c506fe)) (q (w 0x2b8c3b78a51199e 0x16d447883fe8b6b 0x2c24325894b168e 0xbbc57f822f003e) (w 0x6da1ffcccf14a2 0xf5c1a682c316ce 0x2bfc11783ff08e6 0x294466782ef06fe))) (q (q (w 0x10944b043ff95c6 0x5c0e183910b6b 0x11540348de90da2 0x2f5c676844d08c2) (w 0xdc4307887108fa 0x143c288806f062a 0x2b8c1ff82830546 0xdfc3f787e70ede)) (q (w 0x205c5d580ff0f8a 0x49c52882ef0b26 0x34cc3684069999e 0xdc45d689bf0616) (w 0x2eac14182a10a22 0x49c52882ef0b26 0x18442b1811903d6 0x11ec320881f0c92)))))) (q (q (q (q (q (w 0x1a4179891908aa 0x1f1440b87ef199e 0x33b4573406f81fe 0x1c4052809118c6) (w 0x18fc464806f04fe 0x320c0f5845508f6 0xbcc2b181191232 0x1fbc3e280ff00d2)) (q (w 0x25f410c4069902e 0x1714193803d0caa 0x1ccc0b886d109c2 0x584383808715d2) (w 0x318c685838502a2 0x1c00287e7199e 0x864267837e80df 0x2e8a093c327007a))) (q (q (w 0x1ac42098c330126 0x15d4341861111d6 0x7fa0e1c4b7042e 0x146c5f287c507ea) (w 0x49c46a83230386 0x1b8c11c8b3d00de 0x158c2b289191906 0xbcc03481df14a2)) (q (w 0x2cf2037c569199e 0x159437181e70472 0x1a42b4856300de 0x11543e2406f999e) (w 0xbcc0378919024f 0x1f12037c5590fde 0x3fc03785630232 0x2c4a037c5590fde)))) (q (q (q (w 0x7641c741c38396 0xf94138810d0c3e 0x139462b830302d2 0x35d42f685cb1192) (w 0x11f435886490c7e 0x1e5439c83f51692 0x21c0b680ff0ede 0x22b43928cf083ff)) (q (w 0x223c07e81010da2 0xc546418af703b2 0x146c26284cf0782 0x77c3f38ccf03fe) (w 0x3fc037876f00d2 0xe9400f87c50fde 0x10bc5d586ef06fe 0x24c0db421794a2))) (q (q (w 0x22041a886b10586 0x76423983d10e7e 0x320c57b865307e2 0x131426783b5062a) (w 0x85c631840f0a36 0x1dbc03481df199e 0xdfc3f780ff00de 0x85e528842f1756)) (q (w 0x8e411d873f0c35 0x85c3878161125e 0x333c528842f1756 0x13fc11c421780d2) (w 0x10bc2ab8a45125e 0x7fc28d42ef86fe 0x132c3e286ef1396 0x1c1c1bf801f074a))))) (q (q (q (q (w 0x333c528821705de 0x1bc03481df0fce 0x3fc450876e803f 0xb62037c01f0506) (w 0x246464187ef070a 0x1bc17985630ab2 0x1a407f81df010e 0x1fbc0818dc083ff)) (q (w 0x1bc17985591232 0x1be00f828301fe 0x76464183931a29 0x2bdc482876f1602) (w 0xa9415383f11a2e 0x1d43588413023e 0x7fc631806f00e2 0x7c14181df199e))) (q (q (w 0x76464f406f80d2 0xe4c1c88c8319a2 0x77c3f78d15062a 0x28344e541ff80d2) (w 0x24143b781ff042f 0x1f141f88d1715ee 0x104c08f82a5054e 0x21c03a8c630d62)) (q (w 0x77c6678a5100e2 0x1b44034801f0506 0x294410b411f80de 0x2fec088891283ff) (w 0x7fc2aa8c8303b2 0x7c14180ff03be 0x1dbc03786d100d2 0x9bc0ec890280df)))) (q (q (q (w 0x23643038111104e 0x3fc0ef831506e2 0x47c034801f0506 0x1be03787ef0ede) (w 0x11542e0863f17ad 0x85e3e280ff0606 0x1924093c12717ad 0x156448c87ef003a)) (q (w 0x1ce408f806f05e6 0x77c3f387d50f2a 0x1a400f828301fe 0x14330868e80df) (w 0x158c2b281190d1a 0x295208fcccf02c2 0xb6619f83d700ce 0xb642078a7703e1))) (q (q (w 0x159c34684c508ee 0xd546cb41f18906 0x192c038892f12c2 0xf4423783f11a2e) (w 0x1984389840f0722 0x5840f8890103b2 0x1fbc08f876f03be 0x333c528837f0f8a)) (q (w 0x7c141806f0e1e 0x34344b742ef80d2 0xbbc19f82d914aa 0x5843f7811f03e2) (w 0x7c667806f0e1e 0x1f14528837f00d2 0x164468b892e823f 0x11dc16c8a091946)))))))) (q (q (q (q (q (q (q (w 0x47c2ac85570d1a 0x7c037870f02c2 0x7e0348ccf14a2 0x237a034c1650c95) (w 0x11c452a406f8516 0x2094225891312b6 0x4443688017072e 0x1c00280fd0202)) (q (w 0x155420e411f85e6 0x320c07f801f0fd6 0x1bc2e081d90c0e 0xbcc07f87eb02e6) (w 0x333c00f8265023e 0x1154418411f94a2 0xe5442383f083e3 0x21c03a8c630d62))) (q (q (w 0x47e528811f00e2 0x100404883f118c5 0x67441586b107ea 0xbbe07f801f0fd6) (w 0xe3e59d81c30a01 0x164a177c31905dd 0xf5e29d8b05148e 0x51c0f18da1034d)) (q (w 0xd8c1b2880715ee 0xfc412812507ae 0x245c3e282ef0da2 0x5b40038a511226) (w 0x7c08f81df071e 0xbcc00b8397199e 0x54453442ef9206 0x141ef84011a16)))) (q (q (q (w 0x16342c043ff800e 0xd3458c83550b1e 0xfcc1fa83bb08e6 0x2941ca83f11086) (w 0x3fc3f583ff18c6 0xbbc21987c50222 0xe3c5aa82cd14a2 0x333c00f811f03be)) (q (w 0x318a207c2f3000e 0xeec03883ff11d2 0x7bc25a82170f8a 0x44420787ef0ace) (w 0x47c0ef82ef0866 0x1fac3f3848305e6 0x5b400380ff003e 0x320c27089fc823f))) (q (q (w 0xcc1c08399139e 0x1b440f58071007e 0x3f408181df02e2 0x10041ff886d02a2) (w 0x1e5439c8c631a16 0x1400f87eb0faa 0x172c3e28455000e 0x49c31f88010c92)) (q (w 0x1dbc2ac87ef19a2 0x85e3f380ff023e 0x158c14183f511cd 0x7ac052827f07e2) (w 0xad40a98af285df 0x77c1458c5b003a 0x239410b839505de 0x192432186110b96))))) (q (q (q (q (w 0x1e5439c81270dde 0x7c3f587e70faa 0x15643f78cd101fe 0x1dbc2b2811f0ede) (w 0x1594685411f823e 0x14097817f0146 0xb3210bc161000e 0x14345823b0396)) (q (w 0x25cc5ce42ef800e 0x5fc0bd8d0b154a 0x295417780a111e2 0x47c3878161042e) (w 0x47e0038005199e 0x1c0b082ef14a9 0x294408f837e842f 0xe660b18c20823f))) (q (q (w 0x18a1ffc5651945 0x1f1400f811f0ac6 0x58c034440f8ab2 0x120e1b28af680d3) (w 0x13162bb84d10b26 0x52c1c580430d61 0x203c2f586d110e2 0x163c551821b0cc6)) (q (w 0x13960ec828b0b02 0x1b42288cad11095 0xc2c18984e5141a 0x7643e284c50a22) (w 0x3a41bf8c83071e 0x155415982c31572 0x7c3f58a510d16 0x103c3b7826501fe)))) (q (q (q (w 0x47c3258ccf00d2 0xd941148350898b 0x155c5988a2e89cb 0x47c034850116aa) (w 0x333c00f84c5081e 0x72c16684e48a03 0x1a4262800b0a02 0x13162078ccf023e)) (q (w 0xa2c5a784df0cc5 0x1f9c093890289cb 0x239443884e501fe 0x181c306860f104e) (w 0x1dbc26287ef083a 0x7c3f587e7081e 0x1564031440f81fe 0x7c4c587c50ac6))) (q (q (w 0x103c0ef811f00d2 0x292c1c3441d999e 0xf8421b843d078e 0xe1431f88c90c66) (w 0xe2a1e3c4011696 0x2643588299116a 0xd541e38c630b2e 0x106c07b846f069a)) (q (w 0x1f9c3ea87950e72 0x1a407f801f0fd6 0x344667840f03be 0x1f1408f841d0c96) (w 0x34da1e3cc8319a2 0xa6435880990822 0x2bdc1b7806d0506 0xd345e4835506ca)))))) (q (q (q (q (q (w 0x2d5414f8cca898b 0x314c1c78a810196 0x1ac42ac8d630132 0xe2c3f78b6f07ea) (w 0x29440938bd708fa 0x3fc00f87eb0fce 0x1f14325840f03be 0x10741e3868f19a2)) (q (w 0x1396667811f00d2 0xc4c57b8c910da1 0x282c58c813b0616 0x1dbc181870700e2) (w 0xb1c16180e91176 0x17fc26282b31572 0x139432486110b96 0x1fac1e3868f08ee))) (q (q (w 0x192c03480ff003e 0x29441bf811f083a 0x333c20781df19a2 0xdb41aa85928607) (w 0x192453786110a86 0x1fbc0938455062a 0x158c2aa876f071e 0x7c3f38cd10606)) (q (w 0x49e3e28ccf01fe 0x11842ba882917ad 0x246446a8927173e 0xe444b08913122e) (w 0x10cc21285610d1e 0x29441bf87c5024e 0x3fc00f87eb0fce 0x10743258ccf00d2)))) (q (q (q (w 0x19245a5401f823e 0x1f945a587c0823f 0x49e324801f0b06 0xfd42018c510d59) (w 0x7c2c184cd08fa 0x2f3409387c10c92 0x1f92093c01f0b06 0x1ab2181c9951696)) (q (w 0x100c265851d054a 0x2d2c23e87e507ea 0x1f04181837f0b16 0x160c6678a5106ca) (w 0x379a181c649003e 0x269423d86cd089a 0x16741bf84cb0f82 0xc0c09383630a9e))) (q (q (w 0x7c2c18ccf14a2 0x312c3e041278c92 0xf1e00f85830607 0x312a207c2a30a35) (w 0x1924181441d8c92 0x7c2c181270fd2 0xc0e043801c824f 0x21dc57385551905)) (q (w 0xe62262c6bb0b8e 0x18cc2ee43998016 0x221c2918a2289cb 0x34b40a887070646) (w 0x48c183812f11aa 0x15643f48ccf06aa 0x1594668801f0b06 0x1406051817e860f))))) (q (q (q (q (w 0x17841118247006d 0x5542cc80030b5e 0x18342e085b102e2 0x246c08481030c0e) (w 0x1ab41448c3d06de 0x1cc419980710126 0x7ec37583550f22 0x7c2c18365179a)) (q (w 0xe0098ccf06c6 0xf4019839506fd 0x34b42918886806f 0xdb430386330e8e) (w 0xc01b88d50646 0xd1468585010e0e 0xd5452883070612 0x33440ef85590fd2))) (q (q (w 0x6fc0f385650472 0x160c1b28bcd0732 0xe6678363003e 0x1c2c0c181610e0d) (w 0x333c00f85830dd6 0x1408c87c0806f 0x1fa42b180370006 0xe00f85830ab2)) (q (w 0x40e2b282390601 0xa123ca150f81 0x333c0b283650206 0x5842808d0a8207) (w 0x1d1c21c870701fa 0x3344696898d0a46 0x235400f8583199e 0x207c08181bf0aca)))) (q (q (q (w 0xdb4303860b0c66 0xc2c19388d50322 0x2f341aa83990006 0x333c375836306ca) (w 0x7c2c185590fd2 0x40e16388ec8007 0xd141a18dd51a15 0x40c0df81230612)) (q (w 0x80a180c1e1064e 0xc9c0818301045e 0xd945e6800303c2 0x333c1b1801f0b06) (w 0x321463141038aca 0x1c1c0b088c10ac6 0x10dc21c874701fa 0xdb429186070c66))) (q (q (w 0x23546968323110e 0xdc2b28cd10206 0x15643f48ccf06aa 0xe001801f0b06) (w 0x4142968b6d0871 0x18cc09f8cd1189e 0x1dac189836d0c0e 0x160c37581910006)) (q (w 0xde2ab8355003e 0x160c01b82470fd1 0x1f0201bc355003e 0x160c37583551982) (w 0x1dac3f48315003e 0x40e00f85830006 0x318c34783850711 0xdfc2088ba8827f))))))) (q (q (q (q (q (q (w 0x262c020813f00da 0xa0c14c83470d5a 0x18fc308863306de 0xd945e683550c92) (w 0x155c668800306c6 0x333c01b86cd0206 0x7c2c187e514a2 0x160c375819908f6)) (q (w 0x40c2aa8c83003e 0x4fc150842e827f 0xd8c1b28bcd14a2 0x4fe00f8583199e) (w 0x5440b088930e0d 0xcfc6418a55070a 0xf7c66882390aaa 0xc3b581ff0aae))) (q (q (w 0x1bac0cc83650206 0xdc366813f199e 0x1f92081c01f0b06 0x4fc0ef81031ada) (w 0x160c37583550332 0x7c2c187c1003e 0x1864204847c8207 0x183c2e0887102d2)) (q (w 0x117c22e836d0c0e 0x100c262413f862a 0x219414c87e503fe 0x1fa42ab8cd10222) (w 0x1f3435687c1027e 0x1bac1aa87910e62 0xdc36680030ed6 0x786081801f0b06)))) (q (q (q (w 0xe1a0ffc4cd0a35 0x7fc3f28a73080e 0x1e4439887cd07ea 0xdb4186847d03ff) (w 0x21942e086070c7e 0x155c66881110d76 0xd8c1b28bcd06aa 0x40c001876b199e)) (q (w 0x80e00f85830f82 0x1e8c3f2839105e1 0xfdc203837f07ea 0x21c40b4861908fa) (w 0x5c303860f0b82 0x115422f845d06da 0x1f0410187e9062a 0x1e4439887cd14a2))) (q (q (w 0xc3b586eb06aa 0x2f3414f8103089a 0xd8c00f858306ca 0x15543f44203999e) (w 0x78610181e08473 0x15843f4845519a1 0x40c00f85830aaa 0x91e237844a8407)) (q (w 0xc062b38bf712c6 0xcbc183c58f0b01 0x2b241018301070f 0x1e8c4b4820f045e) (w 0xd8c1b28bcd14a2 0x160c01b86cd0006 0x333c081844d003e 0x2f3410783868407))))) (q (q (q (q (w 0xdc366836306ca 0x1c46678103089a 0xc0600f858303c2 0x83c5a585e50fc9) (w 0xc541b6860f10e2 0xd5452883010fd2 0x1ab414f80030ed6 0x784038820300ee)) (q (w 0x7c2c18365179a 0x160c3e08ccf06c6 0x4740df41e1803e 0x2ea101c17f160e) (w 0x320c3f28ae70532 0x160c5288555085e 0xd46688c63003e 0x11543f4832f0296))) (q (q (w 0xd4c668840304e6 0x3ac07b84250f82 0x318c34786ad1ba6 0x28405380950cee) (w 0x5844c5820300e2 0xd945e681e10e0e 0xdc366800306c6 0x40c226801f0b06)) (q (w 0x6643e04035999e 0x1d409f40bb8dd6 0x25dc0ec8c8281d7 0x1c41fa87e51796) (w 0x16440bf847d0716 0x1c1c0b0812106fe 0x1cc43e6828901d6 0xd40ef86eb0f22)))) (q (q (q (w 0x21c43e08455002e 0x1dac18a836d0c1e 0x1b3408180bb0006 0x294400f8583006e) (w 0x5e2075cccf06aa 0x4fe0b081210346 0x3ec46d800b0d15 0x17644b1896083c3)) (q (w 0x11141e14203867e 0x32410882150296 0xdfc503847d07ea 0x1a2c39f80591662) (w 0x78410182cd14aa 0x1f0422a8017006a 0xc541b6860f10e2 0x113405d80030ed6))) (q (q (w 0x1041aa8a510206 0xd945e680eb0d5a 0xdc3668ccf06c6 0x11f202cc01f0b06) (w 0x1e8c47b806d1716 0x19dc038808701fa 0x58c0b2817102de 0x2ec01a81df02a2)) (q (w 0xd8c1b28bcd0082 0x160c01b86cd199e 0x4fc3838059003e 0x170443880eb0d5a) (w 0xdb400b86070c1e 0x1dac1aa831508aa 0x40c05d87c10006 0x160c66780370d9a)))))) (q (q (q (q (q (w 0x155c3f44003803e 0x106528837e806b 0xcbc02084d1060d 0x40c22680030fd2) (w 0xd945e680370d9a 0x7c2c18ccf06c6 0x284097817e8007 0x19ea020c161006f)) (q (w 0x160c46a8d2d0646 0x5843838151003e 0x34ca02cccd1199e 0x15643f48059064a) (w 0x72c45681eb0aca 0xd340b281630cee 0x7c2c18ccf0006 0x79c193830881d7))) (q (q (w 0xcac1bf41038246 0x344c40e8b0501ce 0xd2c0918103179a 0xd340b281630cee) (w 0x159402c87e88207 0x3ac081834d0ab2 0x333c00f85830006 0x15643f440eb94a2)) (q (w 0x159441786c48207 0x344c12c823b177a 0x141638a51069e 0xc66782c1160a) (w 0x7842b2805883c3 0x3ac00f85830fd2 0x15640f040598ab2 0x2d3c32283c683c3)))) (q (q (q (w 0x97c3f28aff03be 0x1fa40018ccf1756 0x79e27a801f0b06 0xe041c28aad0f45) (w 0x15ac24f837f08e6 0x7c2c18a510a42 0x69c07d886e8407 0x15bc25b8219054e)) (q (w 0x2f345de803d0406 0x158c1828c8303ce 0xd24163881f0caa 0x2c143f48cd103c2) (w 0x160c02c830b0ab2 0x333c07582c1003e 0x19041e341e78006 0x160c2ac87e903ce))) (q (q (w 0x3220f3ccd1003e 0x1c41fa86ad0072 0x5c423f8283016a 0x182c2e2864106e2) (w 0x80e0f581de816b 0x1c40de8033056a 0xdb40b8824b040a 0xfc30885cb06e2)) (q (w 0xdfc32483810212 0x151c1e38437135a 0x18d42b985750a46 0x2c1413080b5103e) (w 0x1cc43e68a510fd2 0xc00f85830f22 0x79c2ac8123000a 0xb0400f85830f82))))) (q (q (q (q (w 0x3ac0f0815100b2 0x1660b68ccf19a2 0x1643e084550205 0x1594668801f0b06) (w 0x3ac0f081610e0e 0x15945924059999e 0xb1c02c867702ca 0x7c2c18ccf01d6)) (q (w 0x359438340598006 0x333c02c81811562 0x166001801f0b06 0x2d614c873b1435) (w 0x333c02c8503071d 0x40e049897081d7 0x5c22683970785 0xc0c324812708f6))) (q (q (w 0xa0c28782a303be 0x160c3c887310f9a 0x3342091c03b003e 0xf0c22584b7171e) (w 0x195431f847b089a 0x5c40ef85c50b82 0x24401580271906 0x48c065895d00e2)) (q (w 0x26545a4810318c6 0xc01d80eb0fca 0x19dc0a880590ed6 0x1bac0c1816302ca) (w 0xdfc66781610e0e 0x160c3e0847114a2 0xe3a015c58b003e 0x35e43d183950ca6)))) (q (q (q (w 0x54402c802b0d5a 0x60c0b181650cee 0x333c0b087070dd6 0x1f042398a5106fe) (w 0x23e2015c01f0b06 0x4443668017072e 0x3ae3b580fd0202 0xfc1eb857f0295)) (q (w 0x11342c9844b16da 0x1fa418a85708247 0x318c20087e50996 0x9c1e18dd9096e) (w 0x150c3b581230046 0xc015859301ce 0x171440f8a6907ea 0x170431f847b089a))) (q (q (w 0xdfc23880eb02de 0x1640b181650cee 0x1bac0c1815114a2 0x1f0466781610e0e) (w 0x318a015c01f0b06 0xe5c1ca8cd1024e 0x3ac0b785cb0056 0x19dc0c1837f08e2)) (q (w 0x5840b287070dd6 0x333c528815102c6 0xae02c801f0b06 0x2441518d6f0195) (w 0xbbc5d588db0c4a 0x155c1a7834d165a 0x10fc1bf8007000a 0x100420187e50d5a))))))))) (q (q (q (q (q (q (q (q (w 0xc02c8ccf07ea 0x7c2c187c114a2 0x1a3c0038d0b18c6 0x24ba073c0050056) (w 0x1d42075c21711e2 0x216c46a8d8d04ce 0x10fc3f48625062a 0x2cb415988db0aae)) (q (w 0x29441bf876b069a 0x342c07587070d1e 0x1640158005000e 0x17fc3088ccf0006) (w 0x664073847d0c92 0x7c2c186eb0f82 0xac685868f088e 0x164a073c007000a))) (q (q (w 0x25c41a6838f155e 0x49e1bf80070247 0x228418586690d99 0x320c0ec82891102) (w 0x15840ef86ad034e 0x8405280270126 0x3ac383812700e2 0x1643b58ccf14a2)) (q (w 0x1f040cc80030056 0x39c00f85830dd6 0xd4446d892c81d7 0x228410d830b0d9a) (w 0x44414484ad17fe 0x77c38386ad034e 0x29401380a30126 0xc6678a5100e2)))) (q (q (q (w 0x160c37587c10332 0x3ac6688123003e 0x1dac667800701ce 0xdfc001802b00b2) (w 0x39e00f858314a2 0xad40de82411925 0x44414581d911be 0x155438387e51906)) (q (w 0x1fa45838a0d01f2 0xc4418683150d9a 0x1e4439887cd0626 0xc01580590ed6) (w 0x1bac3e0819914a2 0x328c33b80d119a2 0x7c2c180e7199e 0x27e411c40eb83be))) (q (q (w 0x764441881f1906 0xdc464f86070c16 0x1f040cc80590ed6 0x77c00f85830dd6) (w 0x1f9427f8c3281f3 0x3e4141828b0196 0x4445ff86ad108e 0x1643b58a510e0e)) (q (w 0x160c6678ca319a2 0x32e07581df003e 0x1fa2075c81502fd 0xdc422a828303fe) (w 0x21c4303847b08fa 0x257c2fe888306ba 0x3e608881991416 0xc2c1898c910d99))))) (q (q (q (q (w 0xb0c09d8bcd01f2 0x2f3c1a682b301d2 0x3ac38380cb16ee 0x333c6688ca30cee) (w 0xac02c876b0006 0x1bac3e08a5106fe 0x32e073801f0b06 0xe443fe8843048d)) (q (w 0x205433b40eb86fe 0x32c07587fd07a2 0x29441bf8003199e 0x32e073801f0b06) (w 0x194c35684e30fc9 0x66452883d1011a 0x32c03886eb0f82 0x160c02c876b03b2))) (q (q (w 0x256c1a740eb803e 0x158464180eb0aae 0xc0158ccf03be 0x3ae528837f0722) (w 0xacc1f4892511a9 0x29c1a686770e0e 0x333c52880eb1316 0x160c02c876b0006)) (q (w 0x1c4073802b003e 0x24b436640eb8196 0x3a457789250616 0xd3438381a70566) (w 0x294404c8b77014e 0x1f040cc8003199e 0x1c400f85830dd6 0x1b340a486ac81f3)))) (q (q (q (w 0x320c0ec880f09c6 0x1f942bc85550af6 0x3a41618a45160a 0x345c11d8259103a) (w 0xd3c1a688150436 0x664528837f0006 0x77c03886eb0f82 0x333c651867701f2)) (q (w 0x39c06580eb19a2 0x160c02c876b0056 0x130c33b40cb803e 0xcfc075c98b069a) (w 0x16401580e70196 0x333c00f85830006 0xc015834c81f3 0x118446a4123999e))) (q (q (w 0x1c1c438813f08f6 0xa2404385fd0d5a 0x66447185f910b6 0xacc63186eb0f82) (w 0x320c0ec834f0436 0x19dc16c8a2f0ac2 0x3ac0ef80f90246 0xc01580e70196)) (q (w 0x160c02c876b199e 0xb645178035003e 0x32c07580f90cee 0x7c2c18ccf01ce) (w 0xe01580590006 0x7e0c180871099 0x181a015c4971a25 0x35346a540359b9a)))))) (q (q (q (q (q (w 0x1662b4861508aa 0x32e34e85870d59 0xa073c4ff19d1 0x154c00140eb8abe) (w 0x48e20d8c4481f3 0x49e36e85870dd5 0x256209dcd4f0332 0x9c39f81b510ce)) (q (w 0xd4c0bc817b00be 0x6041b28d7d02c2 0xd340b08d7c80bf 0x228202fc13b00be) (w 0x156468f4149830e 0x79e0c5888083c3 0x35e20ffc49509ad 0x123c25f418d831a))) (q (q (w 0x85e0e48868842b 0x375a11cc1cf0bc5 0x2c2a5424182ba 0x2d620280b4848f) (w 0x9f212cc18f10d9 0x15a408c425f8462 0x99e20a82f08233 0x2d2120c09b0481)) (q (w 0xcb426340b58316 0x65e0cb895485b3 0x2a22177c55d002d 0x6463042f1935e) (w 0x1345f58a0b0ae6 0xc1604381de8603 0x1502183c55b0005 0x1dc52943278bae)))) (q (q (q (w 0x294602432b870a 0xd601a836c870f 0xd21c4c11d164d 0xd54219805f16c6) (w 0x106c1a680eb07ba 0x10cc00185d71512 0xc2a9817f01fa 0x1a3c21381b4806b)) (q (w 0xc01a80a70142 0x152201ac353045e 0xbec16a843101aa 0x41418c86010282) (w 0x18ec2ff85bb08b6 0xd206ac6330cf2 0xd946f1403582c2 0xd40b089b506a6))) (q (q (w 0x2f8a01ac43301d6 0x1efa1c7c4550ab6 0x10e40ec838f0ab6 0x181c441863305fa) (w 0xe3c567439986da 0x172463789230512 0x229421c438f8732 0x31c43038633071e)) (q (w 0x3f40d1841b0aa6 0x19c0bf817b14b6 0xc0ef868b0e7e 0xd4219805f01d6) (w 0x86c4da836506aa 0x376a1c7c16106a6 0xe240da8117084e 0x5841a9838f045e))))) (q (q (q (q (w 0x353a01ac0350006 0xe66226838f88f6 0x47400380fb0296 0x8441b8860f10e2) (w 0x21c459543c78506 0x2514051860f19a6 0x15c1d980cb0066 0x335c08e8d4f08d6)) (q (w 0x82c57d81df038a 0x11aa02bc44d157e 0x17c0a380570772 0x15e08e80eb19b6) (w 0xe3a105c0a11059 0x77c4a2860f10e2 0x68c02c80cb0416 0x8f41e380fb00ae))) (q (q (w 0x1c002805f038a 0x3ac66d8cd7062a 0x1ac4cf80e680af 0x32c4a2860f10e2) (w 0x140d18d4f00b2 0x1c59c826519ae 0x21c41cc406b823a 0xdb407d860f0296)) (q (w 0x2a6c67440e786aa 0x334c6758ab3070a 0xcc54281d303de 0x52c2358cb50772) (w 0x10cc05080fb00b2 0x82e66b811d000e 0x11341568d1b0ae5 0x3ec0a2814b0346)))) (q (q (q (w 0xa0c1b8860b103e 0x39c10581df00d6 0x17c02b8331199a 0xc5408e80070866) (w 0x3ac01a8cdb19ae 0xf416f8ccc80af 0xf601a8057007e 0x85201fc55b19d5)) (q (w 0x15d41af871b070a 0xdb41b88687086e 0x19043088633103e 0x49c1c786490c7e) (w 0xb3c281866119a6 0x35a434e4057874a 0x212c343829903be 0x2e04324861106e2))) (q (q (w 0x77a035ccd3024e 0xdc442582831156 0x33a46a7806b14ae 0x2a2420d8d1500ae) (w 0xf40e5854d047a 0xc66b831500b2 0x3ac66d843300be 0x154c08e8005006a)) (q (w 0xc4c537403d8006 0xdb419a82fa80af 0x18ec06a86110bfe 0x150c544841b0872) (w 0x335c5ac8d4f00ae 0x3494082831301f2 0x17c001851f007a 0x3ac01a8cdb0866))))))) (q (q (q (q (q (q (w 0x18cc31f847a807b 0x1ae22a89fe80af 0x1c74073ca5d0b35 0x39c33b41458e36) (w 0x39e0a285870e62 0xa541438db70195 0x5161ae81268197 0x82e3e685870ef5)) (q (w 0x1e4411ec5870ee5 0xab622a8a56852b 0xdc412580cb01cd 0xa5410582ad06da) (w 0x15d424e803e8197 0x18cc40f82f9086e 0x181c30582d51106 0x32c0a2836d110e))) (q (q (w 0x41408581131a4a 0x106c213806b01fa 0xfe22a83150006 0xfc544854314dd) (w 0x10cc02f800308aa 0x336c66b8315007a 0xd46a780eb006a 0x29ba01ac0030aa6)) (q (w 0x1ac6a7403d88aa 0x3364088805f0836 0xfe0758cdb006a 0x242a035c43300b1) (w 0x13400d81ab05a6 0x10ec12581fd01c2 0x1aec17e82fb15d6 0x17fc319837113f6)))) (q (q (q (w 0x1a0c33c86110b96 0x150c03588870ae6 0x15a418a803f1512 0x82c219805f0006) (w 0xd466c8111052a 0x335a01fc0eb19b6 0xfe001803f0aa6 0x1ae1b2836304c5)) (q (w 0x2e540ec801f0f51 0x7e10d87e303be 0x294c359807112e9 0x1ea2065c3850656) (w 0x6d40f180cb184a 0xd945d2801f045e 0x11bc1a68bc906a6 0x106c219805f08e2))) (q (q (w 0xd438881110fb6 0x1f8c21380eb0ee2 0xfc00186f10ab6 0x32841f5401f81f2) (w 0xdfc23983950f8e 0x32e38881510fb6 0x38652282a31a2d 0x2d2c0c687ed0d66)) (q (w 0x163c2c5834b0f8e 0xc2a987a900be 0x170431f80cb06fe 0x5940b189fb0cd6) (w 0x2a2408885d702a2 0x154c3ed87110ee2 0x17c0758003003e 0x7e01f80350866))))) (q (q (q (q (w 0x123406d80e10d35 0x15a43b488a50ec6 0x12dc25c88ee8197 0x22a41b885710506) (w 0x181c31f8c4b0f7e 0x27ec2e285c1103e 0x163c2c5834b0196 0x150c02f80eb06fe)) (q (w 0x5940a8855b0932 0x15a42198a890bae 0x32e01f8003003e 0x1be418a803d0e05) (w 0xd402f80eb0196 0x15a42198a890a86 0x1be2065c003003e 0xa1410a40db862a))) (q (q (w 0x39e65f870281c3 0x1efc0a2c111177d 0x18cc4388c4b0ec6 0x39c1b686070c1e) (w 0x39c1aa834c81cf 0x17c07580030ab6 0x106c00f803f006a 0x10da073c0cb08e2)) (q (w 0x18fc08886330d12 0x36c22a8c4b1246 0x3ac00180e71152 0x7c2b4803500be) (w 0x32c23784710836 0x39e18086ba8197 0xe32105c19711d5 0x38c21e42ad893a)))) (q (q (q (w 0x11cc17840e3855a 0x15a401f800308de 0x326a156c01f0866 0x26842ca814306ba) (w 0x1a6c087810902aa 0x1c454f817302e2 0x1c5c3ae87fd0db2 0x18442e582ad0eca)) (q (w 0x1b6c1bf8c4b0c92 0xc3b3875f0ec6 0x7c01f805f01d6 0x17fc07342ad8196) (w 0x248c31d878d0b96 0x11c42378aeb135a 0x15cc2a18a890836 0x10cc02f80030a3e))) (q (q (w 0x4442b4803f0666 0x39e00f82ad062a 0x10ec026801b1961 0x1aec4fd8a0b1a56) (w 0x172c2ff863306da 0x39c34186790c22 0x10cc02f80030a3e 0xc54088803f0666)) (q (w 0x37a00dc01f055a 0x282c1ae804d0032 0xdb435d89fb17d6 0x6630885cb0bfe) (w 0x5443fe846f05e1 0xc35d89fb00e2 0x15a401f843300be 0x11543de837f055a)))))) (q (q (q (q (q (w 0x38a073c01f0036 0x17bc21682bf0002 0x168c2cd861d0cea 0x7f4169835f037a) (w 0x2fac505836d06e2 0x17142e085a50c0e 0x1a0c07383150222 0x1ca437280190c76)) (q (w 0x115422c87bb0f1a 0x17c001851f0036 0xc54065803f0666 0x1922000c01f055a) (w 0x1e6c3708c4b0032 0xab418a80010f12 0xccc02f80030a3e 0x6065801f007e))) (q (q (w 0x6e00f805f0839 0x42c24e848b10b5 0x106c1d38439144a 0x168c544861f0a2a) (w 0x15d42b982050a86 0x18fc3208633103e 0x10cc001835d1896 0x1be42b4803f0666)) (q (w 0x115406587050de6 0xdb41b8824b0bfe 0x406d801b0c22 0x17c0758035003e) (w 0xd400086d50e06 0x6e14488b28003 0xbba00fc8471551 0xd600180eb0002)))) (q (q (q (w 0x1e1a01fc0790d5d 0x2aa02fc6bf0646 0x1c42055c0070016 0x7d43ad40cb81b6) (w 0x1db418a87ec81c7 0x7d6191882a81cf 0x7f638489390e21 0x8161f18af11735)) (q (w 0x354a156cbf90e05 0x1e9436187a919ca 0x21c3d242bf8f42 0xc6425542d58e1a) (w 0xbbe1508a6c85bf 0x58c1658c2306a5 0xc0618a895e85e3 0x11da195cdcf0501))) (q (q (w 0xac279438d8852 0xf44564402b89d6 0xe6667187a4871f 0xe963b481110e11) (w 0x283421d81051a45 0x3d43ad43a7889a 0x21dc3fa8d4081eb 0xe9c1de863717fa)) (q (w 0x32ac1c283c501ea 0x155c00b8003079e 0xece2aa8d3b0ab2 0x73c0e481cd0ef9) (w 0x4146af89bc8773 0x28345fe8d230802 0x13e407a844d0f06 0x25441dc83b309d6))))) (q (q (q (q (w 0x155c00b83850006 0xf1e2aa8d3b0ab2 0x2ff4319863f1701 0x16143f580ff074e) (w 0x278a1d3c385078e 0xecc2ab85550ff6 0xe9c65543c78772 0x5c27584f9078e)) (q (w 0x155c1d98d3b01ea 0xc2aa855912a2 0x1b721d3c44d0772 0xece07f85850332) (w 0xed464489a31955 0xeee00184b70776 0x2cc3c28cf914bd 0xf1c19a8a3e878f))) (q (q (w 0x18442ff863305f6 0x4144d286490c7e 0x1604185832d1a46 0x227427a8d410776) (w 0xee4001837f0b26 0xe9c2ac80f50a9e 0xcb61d985570166 0x32ac4e583cf0cbd)) (q (w 0x15540e383a70006 0xf1e265837e8777 0x29cc52783d90de9 0x193c3288621142e) (w 0x2324400849f03a2 0x1f546188401070a 0xf6600184d90e72 0x18cc40085290879)))) (q (q (q (w 0x348c0a580fd1862 0x10041e083d91356 0xe141e38d4109aa 0xb9c2c084b70776) (w 0xecc196835505da 0x153c16781c70772 0x34ec1d3855901ea 0x2ff42ab80b30aaa)) (q (w 0xece1dc837e865b 0x13f42bb881d09d9 0x132426889350efa 0xece19680030766) (w 0x285c31685ed1aad 0x2cc0ec802b078a 0x25442ab8d3b01ea 0x350465585550ab2))) (q (q (w 0x2ff411381df0436 0xeee001832d0efa 0x89c1dd895116d5 0xc196877d045a) (w 0xf1450b8bfc844f 0x8b600183cf1956 0x1df427e82270521 0x3582113c32d0006)) (q (w 0x235a1ddc0ff0b0a 0x28fc17d84390a5a 0x18fc30885ff0c66 0x41422b89a50c92) (w 0xeec5fe85570166 0x3d4185832f1a46 0x392197c2270ab2 0x2d2c6918181008e)))))))) (q (q (w 0x10041c2863f1356 0xf3c1168cab1192 0xc2c58bfd09d6 0x8b60f181de808f) (w 0x34ec059804706fd 0x16042aa89510aae 0x89c2ac80f5065e 0xe9c1dc8d410766)) (q (w 0xa8411b4047865a 0x25441488ccb04a6 0x11c27c837f148a 0x11e00183b9065a) (w 0x10e43b481050d95 0x65435240b3849e 0x7accb30dca 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932439),(1,1982698),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,44131105699797614385815567),(10,29233222134314316329596796922178171858345584148490),(11,14362787926),(12,71946777681974904163101240706308759581),(13,1734183111707314044945),(14,8782530966338077492384473463119886),(15,1026938926433181831),(21,1058470170803470504),(26,1917106),(27,824254949747802247),(30,4464634536726639345696),(31,8855085735304879267855),(32,842273747377578119),(35,16712089786),(37,15704891488),(39,747805852612901954708832616486),(41,132505111339181),(43,188572754444320),(44,1053959973032108121),(47,1116994972370288697),(49,9150666050926625734753),(52,1089973924563828850),(53,124807254859944),(55,34153888569210582989979662),(85,927828394523099279),(87,7932924206644854997131),(88,842273747041992851),(89,846820506821127387566534443087),(90,4169450592850904563729),(91,2213825479221526609934),(92,240186966941090537341242687500),(93,15704342561),(97,100067303481398),(98,53198565918797843389317256),(99,7674566190327676354696),(101,1116992773749678110),(102,1058471271925932171),(103,34156139261164601313984526),(105,708186330525489717430808944659),(106,849263441162063704976221536281),(109,819742001720664094),(110,1271282688770091462077457424766480533688680471),(111,282270278373146871828672757766),(112,277330306866150144393750110242),(113,1116994974383554617),(114,7969822201140747640968),(115,1117024661197946937),(117,1917111),(119,136903694860366),(122,1179681),(124,2040042),(127,16241279009),(129,1085481323139833991),(138,129754922918058),(140,1035928528602734689),(143,1945617167941230624),(145,15237960912789815353375),(147,15704997916),(155,963870386419859607),(156,963870386017198219),(157,15704997921),(159,968376734893416593),(161,960738189015586722443776229393),(162,103366957998188231465033759),(164,247724369865023502),(167,289712427268365146958739079202),(180,8296213649545309759541139105619982),(181,132506923598000),(198,436892596644823057),(201,1080966727188471920),(203,1445708812001714193),(205,10201727009),(206,36574175471427282584936465),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,11806974655902626807840),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,1089973926376087722),(232,194621209395299),(237,2089335797133173826439968242941962),(238,8670811988390866796691),(239,1425454),(240,1121499673859096746),(243,252227420206391313),(248,113643491678320666228826199),(249,1035927981531660455),(250,36574175471427284195606553),(251,1035927981128999046),(252,1035927981531652230),(254,5030631862443535731234864688791582),(255,9150670557827942711496),(257,100616522227758),(258,100952906644960378473758734),(261,29319365963445823399501841),(263,128104850071694),(266,277330306866150144393750085666),(267,9187568535829147361433),(271,117570471175457090184601610),(272,2170465435547780508135207559380998),(273,10994736881380184383498),(278,92919940833326),(283,8892389113697733558444),(284,136904768397465),(285,1053937981860438154),(286,12483125315),(287,8929151952371149299727),(288,8412557569709665673355),(291,73148682898672905106964619),(294,25942769221037435847080815516898551768567796441114),(295,12618036865563303231567),(299,4746598883509989897574609851596936),(300,279804675603010478813823123487),(302,767595368392434672892147269682),(303,1058448728581857422),(304,15905955978),(305,124806650757288),(307,8892303531561723437201),(327,136347495178271),(329,34155991763778153507848224),(330,15704997955),(341,1080965627274182828),(342,927828391099752463),(343,1072112596985051201050039861270),(346,122406174417886809864421391),(348,132506923434160),(349,963870386419859479),(351,5030631862445306618670890688569376),(358,1089971177462849682),(362,8855364983772758269967),(364,75264524628577725655163033),(365,2213861508018545573910),(367,299615645461932311582196629529),(373,15839207605),(375,8892357563211104788655),(376,1099011915513290899),(384,4464382312055279190038),(385,8782530970267750493429418411950111),(386,95662813470735),(387,1917159),(391,123617129618052973334986786),(395,151046518514938761147261861910),(403,8966135548799899549850),(404,13097638680886774136866),(405,7637758287067730985106),(411,2914851302415557459999),(415,1053955575053140115),(419,851283145722814619),(427,122105197404644304371384354),(432,247606446115881701997610811420),(446,2434166482744992868098160277864488),(449,33615875857147258226051416261281351975910085296162),(451,932341891634372743),(452,788217356300263559),(453,1585329197751205905),(454,1089988771125084306),(455,125358218264715),(460,8855473096552094556231),(464,1035947225669755014),(466,8486322015906839584791),(469,297137347494756763937762803746),(470,188022327369750),(478,132506923598041),(486,1486246156249423882),(489,8671005660219421343883),(491,614091408205471385089817624712),(494,136351656902713),(508,123314603015258981840576578),(510,3579060206902842753046),(511,1089984921827991691),(519,1085495067505189009),(526,1945621565987807264),(527,129207783759947),(528,1522279351851835410),(553,931005871429744064899861381174),(561,11843318655411645177888),(577,8929075414821414174834),(579,15705358563),(580,1859799),(584,10603995169),(596,124528251687765581851000857),(598,14508844018487257410486286),(599,128106460790951),(601,1040445326933418126),(602,8560329705973458714759),(605,1040445325121503367),(606,34156139369260888915304480),(608,297137347494716231541116469282),(617,1117024664621465768),(621,1085496717980688559),(625,34155733284153649193426958),(626,15237537589268316872726),(635,269902968788123804504984715298),(637,1085496717980688557),(640,932332544376094855),(642,86744892178375571109511200),(648,34154220687175000105730080),(650,15054083459546891345990),(659,93696068076206599713513494),(680,136355885498548),(708,224308023345210),(714,14351864145614343323654),(717,14315123789751604543522),(719,14942159955973048975366),(720,6899798441129268748321),(721,15089887040847405711394),(722,3449143),(723,34156139337725794039750688),(724,3514655),(725,3547451),(726,31073158711700359245413194597228863502),(729,8670811988390866698375),(730,1026938925829267603),(731,3449113),(732,3514649),(733,3547417),(734,3416349),(735,4766930814040091064588401508540555),(736,3383583),(741,3547423),(742,12987052816778589241376),(743,932341341543014539),(744,1058448728514674830),(745,217710953578554),(746,56523997470041351514079371),(747,134706483388570),(749,129207784300683),(751,11031603344631304355874),(756,3481903),(758,3547439),(760,963869287847886934),(761,1089987120515678387),(762,129207180583113),(763,1589801458478759958),(764,36572035410396463296200718),(765,31435871654542306642878486),(767,3547447),(769,1080977165501472815),(770,80273610948675),(772,8597218666330316988586),(776,3547457),(777,3252579),(778,14362820694),(779,36574286156395326617550880),(780,15052993570294320398402),(786,65289410679054060817121415),(788,24181431311140196295327758),(789,3514703),(791,3318099),(793,3383639),(794,3449175),(796,3514711),(798,711649014735487006),(802,3023201),(803,1035908187906162790),(805,1089951383434608754),(806,1080944184179867760),(809,1085492868415045830),(810,3449191),(811,118211057238167),(814,968361891486376071),(817,11142297321521979711530),(818,73148682988747097684164743),(821,1116972981198831736),(822,1058460275534078091),(824,3383667),(825,222109201236019),(827,1053922586415644778),(830,122408203798455938494070850),(834,1026919683100868776),(835,1441184320109936669),(837,8633918497494601515146),(839,1053957775351300234),(840,29319402960508515843784721),(843,238048294338592),(844,6715128301021855014966),(852,16174948559),(860,1085494515534741673),(861,10551929453568162258958),(866,1085463728806281351),(875,1445717610041311280),(876,133604220297363),(890,4169450593402606714912),(891,1121528809910419486),(906,194067560792096),(908,450658537199416747288189943862),(910,837749804301860922),(911,29319698112930490037305361),(913,927821796849270862),(915,102266796138550),(917,80273610948704),(919,1094477525197996179),(921,23879015370781403396653070),(923,113808983597127),(929,4169432588351288246304),(932,1121528814138851406),(934,34155991763778151293124625),(935,824246703410593939),(937,133606502006965),(938,8855279415932480438384),(940,9150427321111833264248),(944,1089985472926007438),(955,963872582959571002),(960,15704998003),(982,130870020268305410135810080),(983,133056410042454),(985,8929264525865199591447),(997,1035926881885814886),(1016,39880369404051088863440824376135696398),(1017,95667176218673),(1018,12322934001327489499206),(1019,9150427318912206028920),(1020,467997858884264306003884032134),(1021,15302598865),(1023,7464674484083645453358037196857361),(1024,3383655),(1025,2629919),(1026,132506923434153),(1027,12684796050),(1028,31435871654537908059422734),(1029,1117019159009239136),(1030,1117019161626460249),(1032,106394622792125097779666976),(1033,6420237140058287759494),(1034,103366643605651),(1036,2941215),(1037,2066251526631850197006),(1039,3449209),(1040,36574175471422334782791712),(1041,93469629595694),(1042,125358889951385),(1043,3383599),(1049,2892063),(1050,3088695),(1051,170980568399904),(1052,36573843430029008950460454),(1053,87971601784979),(1054,4464634531776756580384),(1055,3481959),(1056,132506923581647),(1057,1026940025945243790),(1058,1508768004556062768),(1059,125358353014929),(1060,3023151),(1061,1441214006924009504),(1062,14206428078128464511811598),(1063,131948912025659),(1064,932333094467477639),(1065,10604380193),(1066,124523824041332732282142752),(1067,1094477525801844870),(1068,968374535870169230),(1069,1396182408629731366),(1070,299615645646426784365235789894),(1071,14508844018487257410519054),(1072,132506923630800),(1073,132506923581642),(1074,2213825479221526577166),(1075,932341340871843994),(1077,129206509445262),(1080,3514721),(1081,2892097),(1082,176478126473248),(1083,3481935),(1084,24181431311148993462222862),(1085,157786428801056),(1086,130304678641811),(1087,1040449725315760209),(1089,3383607),(1090,36574286156372784414244886),(1092,11843201539279130247199),(1093,2029358041783033077782),(1094,2810167),(1095,195611453197918226425913270294),(1096,2810143),(1098,3088727),(1099,10588822942266880737311),(1100,1292563332980850710),(1101,819735405792378934),(1102,134156593750204),(1103,2810191),(1105,5801368372192018433410412634103822),(1106,1117010367546597430),(1107,2892119),(1108,136351656443961),(1111,14315123807345938333762),(1112,1657386792527724561),(1115,102815008735374),(1116,1058448728581857446),(1118,842269348257251467),(1119,1062978718233223343),(1120,932341340804694166),(1121,2213825487468333629454),(1122,73145915760945114779795570),(1123,9150301218122102784120),(1124,3383631),(1125,71031291808897980798419078),(1126,23879015370789649801011222),(1127,2941271),(1128,1058448728514207819),(1129,1040432130981970062),(1131,133053390143549),(1132,2066251526631850164238),(1133,1466517),(1134,842269899086766219),(1135,14508844000472858901004302),(1136,9150670557827942449320),(1137,4464359791308229099552),(1138,3481969),(1141,1441182670238515217),(1145,833263249520951440),(1146,1035929631336022183),(1149,103366643761203),(1150,968387732895285383),(1151,34156139337730741036646417),(1153,7651246166),(1155,16624574905800796888285198),(1156,720663361889640587),(1158,6862832853051513225232),(1159,13872496542762679066649),(1160,16710942806),(1161,16711041110),(1162,136355750281302),(1163,8053997654),(1164,7651115062),(1165,2213825487468602064910),(1166,936862532081139847),(1167,87421577379936),(1168,4464580488031405129753),(1169,61056435924611024069853206),(1171,136349642858551),(1172,824246703410585742),(1173,132506453680335),(1175,103366643761311),(1176,87421509361679),(1177,13208332681418425950255),(1178,16242229475),(1179,932345738918355079),(1181,129207784259693),(1182,129206509420686),(1183,1085497266394235024),(1184,1085497268072161425),(1185,56523849616806753081745422),(1187,13872496541113814548536),(1188,132506923581610),(1189,932356185352691847),(1190,16710811702),(1191,129207784521917),(1192,2040035),(1193,1859767),(1195,118211057508499),(1199,2213861520664204410902),(1202,1026938926433648782),(1203,103915594293390),(1204,96218677321870),(1205,123616539322239865447612450),(1206,8633913992245169840270),(1212,71635164107590728847581198),(1213,102816283967647),(1215,129206710821018),(1216,131951059410991),(1217,133605092835482),(1218,1040449725315760270),(1219,108211921663782136115421254),(1220,1080963428250878096),(1221,8929066404873044705419),(1223,1360130521329647633),(1224,1058449279075737739),(1225,1058442130840871051),(1227,1441218405239021600),(1228,1094477526070542490),(1229,8670987641968527491206),(1230,436897546393485344),(1232,1441218403963764753),(1233,129206576603334),(1234,1585320400987095065),(1235,2066283061725987340310),(1236,6715263390866586460175),(1237,3579060207452397428761),(1240,129206508961863),(1241,16926990841650492131688462),(1242,103366643826847),(1243,8670992143371883397274),(1244,136904500256983),(1245,4169401058206027431950),(1246,29319698144468883111936022),(1249,29319698112917294823981078),(1250,29319698112917294823981070),(1251,72846488431799447536992288),(1252,10551974491763392094230),(1254,968361341327909006),(1255,29319698112943136233275424),(1256,1396214294534086678),(1257,26296202859679909463449626),(1258,26599578134303431016497166),(1259,13577312604388730871887),(1260,74962330125735402235445422),(1261,8966176068551893532811),(1262,12987052816778052313120),(1263,1085468127255675049),(1264,1396146123604959254),(1266,1058456975657222298),(1268,8670879544034477555811),(1269,1058448728716075162),(1270,114363102478471),(1271,113262180851790),(1272,34156139369260888311283782),(1273,94018647244934),(1274,8486466158589753508040),(1275,13577312604388260962351),(1277,10551929453568162258970),(1278,13208413754460270772294),(1280,1058448728715944075),(1281,184174707867680),(1282,3579028681705518268430),(1285,11437373169657520209951),(1286,136904500256921),(1287,4464580488581496635424),(1288,129206576603278),(1289,1657439569421598768),(1290,66526963531801),(1291,100949475365906288218857546),(1292,851278747542053002),(1294,11806425144171730042905),(1295,34155069322960886986653713),(1296,13577312603837364265008),(1299,792729753094414482),(1300,1445681871819456526),(1301,8929070911221921120426),(1302,87971601694743),(1303,1089988771125354635),(1304,14362001441),(1305,4169432579003828797472),(1306,436897546393485341),(1307,46848790428935384109146126),(1308,136351656124444),(1309,131953879081072),(1310,14905419600110645796898),(1312,1089975025887764626),(1313,132506990485703),(1314,132506990485680),(1316,175933739171872),(1317,8296332496021207130562548075782162),(1318,130568453148416927244681254),(1321,26297162157928485549760526),(1322,8929066404872709161106),(1323,176478126538784),(1324,436897546393550880),(1325,115462278439071),(1328,1085496716705276043),(1329,4169319978016350322705),(1330,16645005491),(1331,851283146058317978),(1332,3579028655864109285398),(1333,1117025214511390934),(1335,4464634536726706454560),(1336,102816485294234),(1337,15089945614031377539106),(1338,819754099772031030),(1339,127008895525063),(1340,1040428282691068039),(1341,1058449279075868826),(1342,596756014607177867081553363110),(1343,87421443268750),(1344,8486322025257252274310),(1345,896312544523829383),(1347,255044967790932804961032200217),(1348,74962403921718345767469234),(1349,1080950775276232734),(1350,29319698112943136232964110),(1351,12214255649),(1352,1094478076094660755),(1353,1080981568514555993),(1354,8486213898727913283599),(1355,932341891634348177),(1356,109413622153383),(1358,6530791449827391823894),(1359,7637771781922016583734),(1360,1040428282691272873),(1361,103366643761299),(1362,8928940288138948984946),(1363,13245271208861257801798),(1365,1067455927970775194),(1366,1085481323207401670),(1368,103366643679391),(1369,1117025214175502509),(1370,87421241942158),(1371,118208171499662),(1372,98416425255046),(1373,118208238706835),(1374,1089971173502894137),(1376,788210208669253766),(1377,131955220938833),(1378,1441184319573041169),(1379,968376734960574611),(1380,125358218756238),(1381,129207784562858),(1382,129206173147179),(1383,2213825487468602114080),(1385,1657452763561164848),(1386,4169234402477342982158),(1387,6973085458485666381838),(1388,1062978719843836079),(1389,1090000316802752651),(1390,1035927976296177703),(1391,113810125013131),(1392,87421510402063),(1394,927828394320977935),(1395,12322888959833724805134),(1397,12617969311018801094687),(1398,12322933991431280402446),(1399,26296202859679909463449614),(1400,12322934001327489499150),(1402,132506923581595),(1403,1089970077414260850),(1404,752189109372567687),(1405,788217906391621767),(1406,12617969311017995788313),(1407,846779546095444138),(1408,247724370334834713),(1409,810742502202261534),(1410,1117025764334076084),(1412,111063292403859),(1413,102816753819818),(1414,12618009843414642122777),(1415,1117025764266959021),(1416,87421443252359),(1418,129207784399021),(1419,129207784300717),(1420,842269349196808334),(1421,1080977166776803345),(1422,716157561896435770),(1423,3579024175354293133326),(1424,132506923630768),(1425,788217355763310608),(1428,968370137823658119),(1430,73146948904731627220058258),(1431,932341340871843987),(1433,136905507045564),(1434,7600878270131204579382),(1435,8486321976872633163830),(1439,1058470170803527855),(1440,1099010266178748588),(1441,792729753027223687),(1442,788223404620783751),(1443,96768768532615),(1444,132506453680273),(1445,1585329197751590944),(1446,13577348635934797389872),(1448,8892141388778314014750),(1449,133053390503966),(1450,136905036882101),(1451,255041945181199821217651351566),(1453,10201341985),(1454,9150548930945954291766),(1455,74959009283906837427200087),(1456,136349643120727),(1457,136353804386393),(1458,5829855740962542395422),(1460,7896134288640320413774),(1461,8670987641971212140682),(1463,1089954680358510679),(1464,96768768655499),(1465,7637740263871517638790),(1466,842269899086880907),(1467,6936818041062713122950),(1468,1103511113872875695),(1469,8855364996965891448886),(1470,13624508557),(1471,7600878300365559554063),(1472,12987016787981637378080),(1473,436893148279865373),(1474,716156463526002742),(1476,129207918780558),(1479,108202698242195238399959087),(1481,1085496713618268303),(1482,70730646913613844503167147),(1483,824246703410593945),(1484,6752296548333794738314),(1488,9150639029324163661929),(1490,1116991675178483832),(1491,1058449279075877039),(1493,1117025764669620397),(1494,8412557571359201657000),(1495,1026919682631073959),(1496,13872496542763753201720),(1498,129206710657163),(1499,1085463728873529489),(1500,8670811983992216232071),(1501,18777373921608059924081185396179214370),(1505,1932106369059119136),(1506,842269899086971035),(1507,8486430102296889712670),(1508,102816485359770),(1509,2213861516815712436238),(1511,846779546028318867),(1512,1026919682631098536),(1513,927840490828922958),(1514,8486430115490425069607),(1518,14508844000472858901004305),(1519,810742502202146832),(1521,9150620988537844391975),(1523,12322780866295170981919),(1524,100949106358957323512569887),(1525,11437373169657520111647),(1526,3367548648892260790728930442054176270729756678),(1529,1441214007192444960),(1530,129205167022126),(1533,23878056036510077672480790),(1534,16241868896),(1535,252227419736555537),(1537,34154183771167204275593238),(1538,792729753027199111),(1540,1441218407722090521),(1543,129206576603151),(1544,8670811985642087702675),(1545,788217906391629969),(1546,1058442681200550027),(1547,1117025762857664601),(1548,932341891634380939),(1549,12323339334091253866510),(1550,932345739992227975),(1551,129206576603271),(1556,96768164479022),(1558,792727003308638254),(1559,767579348133044891700750114838),(1565,4169216388078565064718),(1567,62871559003796005113151628),(1568,108202661326189092844003375),(1569,842268248410013742),(1571,932341341542989959),(1572,1292624905967648790),(1573,1585333595798167584),(1574,1080977169931051089),(1575,3210003715043029680153),(1577,842269349196734606),(1578,69520134529876093897367686),(1579,10551893420373096783894),(1580,75263602025642968384438417),(1582,8892357563211104788625),(1583,1067432284041068560),(1586,70729060313450381449445510),(1588,1445717609303105568),(1590,2914855805465093472273),(1591,1116992772810154000),(1592,96723215973965194959642656),(1594,130305953980587),(1595,129758144053387),(1597,16174784688),(1599,1085496718316085393),(1600,1657386792527921199),(1603,4169450602749730611232),(1604,4169450606599229530144),(1605,4169432588351221137440),(1606,6973639401789924311054),(1607,4169401053256681381920),(1610,1441182670641168413),(1612,4464548962834349219872),(1615,29319661111355401872654367),(1618,927844337978490958),(1619,15369371760),(1620,1103507265045233832),(1622,235851754438688),(1623,1085481323140030609),(1625,9664471073),(1627,13872496536165609562167),(1628,13208332681419566997542),(1629,1117005969499996217),(1630,9150404814659709632569),(1631,4464548962834349228064),(1633,1080962878159519856),(1634,13825064993),(1635,1396214294466838550),(1636,93698687838172068329078806),(1637,1026919682966642856),(1642,931005871798895159290219675704),(1643,136355146842232),(1644,128655343992862),(1645,128655344189494),(1646,7600896314764337471503),(1647,1058457524204880006),(1648,86871619936289),(1651,9150422813660022513722),(1653,128658297012326),(1654,8929151952371149709393),(1655,1058470170803527819),(1657,111225640025575111036100625),(1658,4169432579003828666385),(1659,8855401009271242760281),(1661,87971601719435),(1662,824246703410520199),(1663,968370137823649937),(1664,7600743172038122463310),(1665,111613048217770),(1666,12322861933837510909966),(1668,824252750724522122),(1671,64684246680382504472526987),(1672,1950091078002802717),(1675,1053939631262097546),(1676,1089988770118361227),(1678,102264246001680),(1680,102264782872600),(1684,100949475365900790123339790),(1685,188030850195478),(1687,8670811988390934077609),(1688,842273747645841542),(1689,6789226075724599992455),(1690,8486466127797655748697),(1692,126456320385126),(1693,133056343523430),(1694,129206509420559),(1695,131953878524016),(1696,133057014612080),(1697,1117024663345430617),(1698,136351925076083),(1699,136355683713144),(1700,1058472919917772935),(1701,1117010367815032890),(1703,15704997984),(1704,100949475365906288218857486),(1706,39881505204134218898388170430679998496),(1707,1360149213027319846),(1708,15772459210),(1709,6457076578413041164321),(1710,7969714099905612628104),(1712,102264782405665),(1713,842260551761551505),(1715,56523849801454888566390798),(1716,788217356233130129),(1717,113259361976353),(1719,788217356300255382),(1720,255044967790932805512935850016),(1721,10604445729),(1722,3579024175355299889169),(1723,6936818045460759527558),(1725,16175112241),(1726,1294369),(1727,1085463728604979342),(1728,16926990787607296603275286),(1730,132506923376816),(1731,8855364983771751915550),(1733,1441214007192518703),(1734,11807033199947459985440),(1736,8486322008206566809616),(1737,73450656103665879947215002),(1738,73450877460084016599351430),(1742,8855473083357954695207),(1743,16107044897),(1745,1638588),(1746,1121528814205796521),(1750,8560262142083443318919),(1751,4665484102188652763256395961466894),(1752,8486322025807343861928),(1753,10551893412126692392977),(1755,716156463458951214),(1757,226505905537056),(1759,8929156473015153606672),(1763,1058448728514699406),(1764,1950076232918024206),(1765,16241983602),(1774,1085462078800461854),(1775,70730646913613845308473515),(1776,9187505471138766872729),(1778,1080963428250910864),(1780,72846340893923491622494343),(1781,1058448727910498350),(1782,34155069241904340769439775),(1783,4169211884478937686041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a113c4010f05 0x2d5c3ef40478aa6 0x2cd41d242918f4a 0x2f1c21c843715d6) (w 0x2d343d4432d886e 0xcbe28584010f42 0xe965c088a7049d 0x9321d3c28b15a5)) (q (w 0x157430a424d8752 0x211457343a988aa 0x2d7422943b38972 0x1e41468b568773) (w 0x53417481468777 0xba653d81de828f 0x12a21e3c2b30069 0x60c37643d988b6))) (q (q (w 0xa2c28543e98e1a 0x11f4126847a880f 0x181c31f836f06da 0xd6c2e185c10b7a) (w 0x10260cc87c6849b 0x10b63e381a10d65 0x10e2217c18102f1 0x10c631988830a4e)) (q (w 0x10fe00182c50069 0x111635a81990d8d 0x1c0a0c8c1910dc9 0xdfa229c76313a6) (w 0x45c4f9446b8bea 0x35a46098bb715f6 0xae440282a888e3 0xc1e26c83068917)))) (q (q (q (w 0x18fc0b9843508f5 0xf9c31688c90b96 0x10d620d8477078a 0x13ca246c85713d5) (w 0x215a24ac4eb12f2 0xc21f8baf1686 0x97c629827f006a 0x4bc280449d91ba)) (q (w 0xc05285b28953 0x1d400e44ab8abe 0x58425444bf8512 0x5bc08481da8953) (w 0xd7c2f685cb1aae 0x1bd4337807b06ba 0x317c3f9850b1286 0x1a7c35186930d56))) (q (q (w 0x6c27a81df0d4e 0x13ac279821b0692 0x54426c81df126a 0xe3442989ed07ea) (w 0x1c4564401b879e 0xa24495870d092a 0x13ac24b801b0d2a 0x27b41fa8563126a)) (q (w 0x12ac0ef80eb079e 0x2b2200dc4a90abe 0x158c49a84eb092e 0x12a6049855f079e) (w 0xa12bcd1704ad 0x1c00d855f0952 0x1f8c2e687be8037 0xc9418444a98f62))))) (q (q (q (q (w 0x2472184cccb175a 0x24dc6be4325804e 0x356449544ab8302 0x130e07583cf13da) (w 0xa4a262c96903bd 0x30740ef42938516 0x239428682930506 0x34ea263c47f0c86)) (q (w 0x305c26384b90ac6 0x15646a384c31a82 0x157c2b28bfd0956 0x71c07d44ab87ea) (w 0x12ac60f44c38296 0x159400d44ab81d6 0x58c05844ab8956 0x253a058c4f30372))) (q (q (w 0xffc6bb84c792a6 0x157c00184ab079e 0x13240b181b48993 0xc1e783ff0162) (w 0x462058c4ab0abe 0x351c5fe83ff8ac6 0x157c05880470956 0x161c56586768163)) (q (w 0x312a255c1b90e3a 0x18cc21b44c990e2 0x3c4076897e899b 0x13560da84aa81db) (w 0x135e002809f18a9 0x262227ecb4703bd 0x1c4529451d838e 0x118c42545218702)))) (q (q (q (w 0x9041178a6688c7 0x2840db452996ee 0x27ac0ee89930ba2 0x1b1c49087c68a77) (w 0x27c33545418ec6 0x19cc31784208a93 0x15364bf80028a97 0x1eba2b5c0cd16d5)) (q (w 0x212a2b7c7ef08aa 0xc8c0cf875714ae 0xd5444e457788c2 0x29bc50a857f8a86) (w 0x11842bb87eb0006 0x15de368819f0646 0xd5400185431139 0xa0c5a482b88b17))) (q (q (w 0xc0cf87d706e2 0x165e2ac876e8b1b 0x16222c6c58d0626 0x1e9c64382510b46) (w 0xc7c18d876f0162 0x1fac4258a1d17e6 0x11ec32486110b1a 0x67c3ab87d50e72)) (q (w 0x11c199800309b2 0xc6c5b789128637 0xc6e2bb87ef0da2 0x1c7a18fc5550fc1) (w 0xc8e0cf832308c2 0x67c189887511d5 0x1f822c6c7570aef 0x9bc3db81d90736)))))) (q (q (q (q (q (w 0x28441c08071161a 0x18cc2c683f51346 0xc4c4758607104e 0x1e9c00180b10ede) (w 0x1ac414486d1033e 0x15da1cdc7570636 0x1fbc2cb87570806 0x1d5c35884030646)) (q (w 0x1f14368831b0736 0x1e5439c82588637 0xe6e3ab87c50faa 0x1eda2bbc7d7108d) (w 0x109420d858d94a6 0x1a432583810a9a 0x307c4d1866d00e2 0xc07f85771422))) (q (q (w 0xe6c3d380b10ede 0x14143d989c88aef 0x1fbc49a83150ade 0x1f5c3c280470ad6) (w 0x1dbc00180ff0f8a 0xe6e1cd87a70162 0xe6a282c7d71711 0x1dba1cdc6ef0aee)) (q (w 0x1f5c53b456f8ac6 0x218a2bbc0031346 0xc1e78577126a 0x93a2bbc39b0fd6) (w 0x115421a8be9113e 0xf5a127c087070a 0x332c0ff83c106c6 0x13e443089d91292)))) (q (q (q (w 0x1f5c15c8805077a 0xc49a85690636 0x12b21e0c39b0fd6 0xae44a482830436) (w 0xe1422a843a87af 0xf0407e83d6886b 0x1fac00180ff126a 0x15dc3d380870736)) (q (w 0x8542b843c18eae 0xdc42c582d3050a 0x1ce418a89b306da 0x126c043839b0fd6) (w 0x181c2e2881f0782 0x315c2e0863f13ba 0x15dc3d387c50eae 0xb4e1e0856f01fe))) (q (q (w 0x158c3b781111205 0xb4e1e0849b05a6 0xf0623b83c51409 0x1fac3eb8b4905a5) (w 0x21ec0b842d38736 0x2bda1ebc3c102a2 0xae440282a505b2 0x21c1eb83f50fae)) (q (w 0x11c07f87c50eae 0xb4c3f7831b0006 0x1532152c39b0fd6 0x1e9c2098c1f00d2) (w 0xc1cd87eb054a 0xa9616987ef008e 0x192c1c084250b19 0x284460f89a300e2))))) (q (q (q (q (w 0x1dbc07f841314c2 0xb4c3f780030ab2 0xa9420d839b0fd6 0x294c1c2831e85b3) (w 0x15643b780ff122e 0xa9420d82d30fde 0x1d5c16c87a7010e 0xb4e324847c854b)) (q (w 0x1f543ca8739097e 0xa9435880ff0f8a 0xc7e1fa82d98eae 0x13ba1cdc6490715) (w 0xf3c60f881309f2 0x1fac16c8ced1422 0x1ce425f86490716 0x1f143ab87d50f2a))) (q (q (w 0xa94358816d01fe 0x2eaa152c31f0006 0x2312029c48b00a6 0xc6c0d18b1119f6) (w 0x2b1216cc2a50e1e 0xc3a18fc289032e 0x162448b891906be 0x82c0cb84d906de)) (q (w 0x1f143ea87390006 0xb64358828901fe 0x3dc21484330eae 0x1e140b08d670782) (w 0x1f143d3823f063e 0x1ac414483f501fe 0x1c3c377875705b2 0x14043254197854a)))) (q (q (q (w 0x26445848161154a 0x1c3c18d835511ae 0x2fca105c3cf054a 0x24ac3f5820b10ea) (w 0x1f143eb81970006 0x65e3ab83f501fe 0x21841bf84cb00a5 0x82c1c587ea8417)) (q (w 0xdbc30788710006 0x1f5c16c86b10512 0x65c07f87c50eae 0x162419988d6847f) (w 0x239420382510b46 0x1ce4103847d0c86 0x23ac16b840d0faa 0x82c3f5839b0c22))) (q (q (w 0x1f1426c87d7032e 0xb64358875701fe 0x1fac2068743047e 0x3fc3e287d70416) (w 0xb643588289032e 0x15b41be41978eae 0xa103c207075e 0xb42e84197832e)) (q (w 0x8fe53d87848417 0x27aa152c3db09ed 0x65c3258ab902b2 0xb64050820a85b3) (w 0x14a2105c003032e 0x1f5c0cb815d000a 0x2a74697420b8416 0x29541aa85bf1b8e))))))) (q (q (q (q (q (q (w 0x3f43eb8a7b13d6 0x1a40cb822f0016 0x14105870f01fe 0xa8c3f5420b8006) (w 0xb401385d085b3 0x192c55c8c10805b 0x65c1058003005a 0xc3e18c82fc8417)) (q (w 0x120a18dc45b15f9 0x5c4387431f86c6 0xdf60cb8071014e 0xe6e00187d702d5) (w 0x2e0c1fa89a319d9 0xdfc3e286ef1486 0x13e41cd82830546 0xf6e0cb87d70006))) (q (q (w 0x10043d3837d0ec1 0x1bbc1268b8307ea 0x1f543ca87390f8a 0xa0c1ed87eb0666) (w 0x6746df886a86fb 0x11c3f78dcb0632 0x1dbc3f081970006 0xacc6248172833b)) (q (w 0x8c44f5807104f2 0xf6e0888003093a 0x65c0018339047d 0x2bda11fc35502a2) (w 0xa6e0cb829b053e 0x10a60f581ed0231 0x120e13f84af07e1 0x122e0cb80711145)))) (q (q (q (w 0x122c2b384b304fd 0x305c23f86490b96 0xf3c0cb80ff0f6e 0x16d2245c0470006) (w 0x372c368864b0762 0x1584244819d0bb6 0x252c3eb83f50916 0x6760cb8003079e)) (q (w 0x3fc34383151231 0xe446e5448b8866 0x1e9c058819d1346 0x1bbc3f7848b18d2) (w 0xc07f8785008e 0x2c42f9897e833b 0x15942f9448b8006 0x122c3d384010782))) (q (q (w 0x2f1403889eb05c2 0x6745d3825f0462 0x6760cb800301fe 0x6760ce839b0fd5) (w 0x158c3d383a50fc1 0x32fc18a876f0162 0x7b455e439b81fe 0x18443f0827f0d0e)) (q (w 0x26ec324838500e2 0xf142008b81139e 0x106c2a684770f4e 0x34cc1ff41ed8736) (w 0xc54368876f0852 0x3fc0cb86871812 0x127607f8c4a8737 0x3cc1a0821b144d))))) (q (q (q (q (w 0x18442d5839b0566 0x65c0a8849d0c92 0x1fbc377878511ae 0x3fc0f64341808e) (w 0x235c3c28341032e 0x7b602387ef0dde 0x3fc0f6830b197d 0x1fac02387ef11ae)) (q (w 0x1f5c0238c1702d6 0x7b60ce87b70006 0x33b404a83db0e1d 0x77407b83c10ede) (w 0xb84245864b0f4e 0x1c413c83530052 0x97c1188d19178a 0x6743db81ed174e))) (q (q (w 0x65c00180ff0fae 0x33b420082d8833b 0xa6a0f6c3df032e 0x379212fc19d06c6) (w 0x306c45f42d984b6 0x1bd46dd84f51192 0xb6457b8dc700e2 0xc07f81970a06)) (q (w 0x97c12d83550506 0xc7a12fc19d03da 0x65c12f87eb0542 0xb84245425f833a) (w 0x24d425d806913d6 0x97c3d383cf167e 0x97e0cb80030462 0x6c58d86910f4d)))) (q (q (q (w 0xa6c1778a2b0d62 0xd2c0ce80ff0fae 0x1c3c53d806902a2 0xc118825f125e) (w 0x6343d342d9832e 0x74c5dc832b0d62 0x27ec2e285a505fe 0xb64160876f0222)) (q (w 0x54455180ff0866 0x1c3c1a582b300d2 0x97c53d8231125e 0x63216cc1970006) (w 0x8c4497870f02a2 0x65c001825f14f6 0x1fbc233814a863f 0x9458088e30da2))) (q (q (w 0x65c3588bb903a6 0x82c141800301fe 0xe7405283f28417 0x82c3b7432b879e) (w 0xa6c1608b0b05c6 0xcac3d3831f0d62 0xacc38782d90f6e 0x29ec1a5892f00d2)) (q (w 0xc0cb823104be 0x3fc1b74069833a 0x8fc43a819d0506 0xdf40ce81ed01fe) (w 0x1a43c2819d01fe 0x3fc0ab837c83db 0x1a43778785033a 0x1c3c053850480d3)))))) (q (q (q (q (q (w 0xc0f687a700d2 0x120c28d4069832e 0x10ec39b847e81ff 0x17142e086350c7e) (w 0x6760f78bb8832f 0x1822034c0690f89 0x169466341ed8a1e 0x8fe2ad80688417)) (q (w 0x1a212fc55300d1 0x1dc3af429b8aba 0x1dc3d442c18d36 0xeec3cd42d98d66) (w 0x1efc3b186a50f86 0x3322171cac30e96 0x21342e2821b0b4a 0x150218fc1d902e6))) (q (q (w 0x2b743df87c30972 0x3dc4bf43418f8e 0x2b7c280823b036e 0xdf60b089b5125e) (w 0xe6e36781050ed9 0xeee0b08b090719 0x1a9408880750fe1 0x9ba03ac76315ba)) (q (w 0x16940ea8beb0402 0x7562e385e90b8a 0x1db435780790521 0xfc4572420187be) (w 0x1264654429180e2 0x119e297825e87b7 0x1a2100c2010f49 0x1dc69444838a66)))) (q (q (q (w 0x12be2ae8002893b 0xe761ce80a5127a 0x1fa2259c4bb0fed 0x1a449a8583167e) (w 0x19603284d70abe 0x27ec2e2820b0069 0x584388828f0222 0x82e3b8893d02a2)) (q (w 0xe743dc81d30036 0x19ac6238031014a 0x1c4200dc4b300ca 0x1960a8816f02c2) (w 0x1c405381730e21 0x170403283528997 0x2e941b782e10c0e 0xd5413e89670506))) (q (q (w 0x16941418c2e80cb 0x1c442e2816310ca 0x29c05284cb0cd6 0x1dc40328071013e) (w 0x1961a780b106aa 0x9d40e980b10415 0x1ee40188163144e 0x12cc5408065073a)) (q (w 0x58c51380b104ea 0x1524140420b80ca 0x1940b1820b188e 0x71c245835280cb) (w 0x29433581630e5e 0x1ee2105c9690b9e 0xa3c2b080650222 0x230412d87111b62))))) (q (q (q (q (w 0xb1c55c8ba50ee2 0x58c551835314e2 0x19610580070016 0x259c60c80a50381) (w 0x29c41a78ba504b6 0x19400d80650416 0x4444c187b88037 0x1acc3f68a6300cb)) (q (w 0x9e4045806105de 0xd4c00d87a90502 0x904388834f06aa 0x26643b887db14e2) (w 0x82e44c8db28383 0xacc3d4818b00ca 0x29c4120871106a6 0x1840e987710fb6))) (q (q (w 0x82446e86b304fa 0x7044cc800503ee 0xa0c13c40658036 0x9d61b28ba48383) (w 0x44448a41e383c6 0x9dc0e0807110ca 0x26643b88a7103c6 0x24520f1c34f06aa)) (q (w 0x2d142e082d90d76 0x96c1b78ba50c0e 0xd5400d81e30506 0x29c41a787710e22) (w 0x78e388828f1332 0x2e9213bc0a112cd 0x78c050827712d2 0x29c41a7806510ae)))) (q (q (q (w 0x1744001406586a6 0x24ec00141e383d6 0x1acc0c584050dea 0xdc38881e30122) (w 0x7ac53e81c10fda 0x1ea43ed83551482 0x1c03289350036 0x2a8c3354037869e)) (q (w 0x16442764037806e 0xdc03289350006 0xdc2ed8002806f 0xde1a98065126a) (w 0x1965388275069d 0x70650f84dd0169 0x29c46e38b191749 0x8c403241e38462))) (q (q (w 0x2ac2b18a4080cb 0x10bc1e087c684eb 0x28429d8ab90be6 0xd3c538835304ea) (w 0x7942ad81e300e2 0x1acc35c87ed080a 0x19401b8aa1053e 0x196118801b0f52)) (q (w 0x156c03285631315 0x2272032c231006e 0x2e9c3ed82ef16f2 0x2d20f1c065068a) (w 0x1fb40c58a1f11a2 0x1943d4815103c6 0x8c400d86b30e22 0x3cc33580a10122)))))))) (q (q (q (q (q (q (q (w 0x2da05ac06500ba 0x2ac51382830316 0x54400d80710e22 0x2d41a5835500ca) (w 0x1d6200dc6b30462 0x58c33540b58142 0x2d402e801b0122 0x2a44001401b80ca)) (q (w 0x1941a1803480cb 0x284335801b016a 0x3dc4bd40658136 0x29c05a80650d1e) (w 0x26c050866b0036 0xd442b800280cb 0x6c05ac00b000e 0x244045866a816f))) (q (q (w 0x1acc0c587108117 0x78e00d84ae81e7 0x2f1213ac01b0005 0xd421f82ef0692) (w 0x1f6c0a881c10fda 0x1a3a0e0c7a90fd2 0x9de1778b710a7a 0x298c24e838315d9)) (q (w 0x9dc3f684050532 0xc340e988e510ee 0x2bbc10585c70622 0xb243b881110d76) (w 0x1cf401a843f0566 0x9d40e087a90fb6 0x1acc07981e30f72 0x6c03880b70116)))) (q (q (q (w 0x19aa032c0650e22 0x19404f80a5016a 0x206425240658036 0x2de4f581de8117) (w 0x6b40d781ab120d 0x6be5d087e481e7 0x1e92008c0110e45 0x2d94388403f807e)) (q (w 0x78e21180688383 0x1a2105c55f00d1 0x12140344275858a 0xa3e28f855084ef) (w 0x1a2162c85700d1 0x14e403442c98a7e 0xb3628f82cc85c3 0x1a21a2c42700d1))) (q (q (w 0x14dc03443838a7a 0x101628f8566873b 0x1a2211c53500d1 0x260c03442cb8596) (w 0x10be28f8934884f 0x1a2242c9db00d1 0x147c4c5449d8db2 0x12ce28f8b2c895f)) (q (w 0x2eaa265c51f161d 0x2ccc03444f78a3e 0x143e28f8b048a0b 0x3462294c51f1455) (w 0x147c5fe452f8a3e 0x14d628f89d88a67 0x199229bc51f16a5 0x147c60b45398a3e))))) (q (q (q (q (w 0x14f628f8a2e8a77 0x290229fcd9300d1 0x365403445418a3e 0x154628f8ada8a93) (w 0x1a22a9c99900d1 0x175c034455b9512 0x91e28f82468abb 0x295210bc51f042d)) (q (w 0x147c001455f8a3e 0xc9e19380688007 0xe320e1c51f0385 0xea4034438d8a3e) (w 0xbc617880688753 0x1a2029c51f00a5 0x147c2f9448d891a 0x153628f854c8acf))) (q (q (w 0xeea245c51f0915 0x1d4c03443bb8a3e 0xa2c6c287ec80d3 0x213c3c1451f8506) (w 0x15b64f580b48ad3 0x157a2b7c1611651 0x78c3474577836a 0x8c42af848c83c7)) (q (w 0x16362b2889a8b17 0x163405a81dd0185 0x2b620eec1610ade 0x1584217858d8b22) (w 0x15bc05a848d14f6 0xc0f1459782c2 0xbcc2cb8b730b16 0x7760b0856f03ba)))) (q (q (q (w 0x2bc45e809b0ba9 0x2a02057c16103ba 0x776002809b0466 0x14220bac89902e9) (w 0x2eea0f1c50b0756 0x10044e743ab8816 0x14263b389b88817 0x323c2b7c1bb03bd)) (q (w 0x17d43b6875f07ba 0x18441bf83bd08ca 0x113423d86490006 0x1d8c0cc87670ec6) (w 0x142639386db0a12 0x1da22c5c46b0005 0x9f4550807115ce 0xa0c14581df0462))) (q (q (w 0x26741aa83ba84fb 0x1a6c58f8299078a 0x68c038876d0ebe 0x5e40bf83bd08d6) (w 0x1d9c2a88161170a 0x1b6c0cc87270006 0x2e22a8c44d0a12 0xa640c6899d02ce)) (q (w 0x1db43af8c4d0582 0x1d9c34d83bd08d6 0x6da05cc44d0332 0x2a8c3b48165033a) (w 0xd5425c834b14f6 0x190c472899d0a1a 0x59e118844d08f6 0x9f45d3836314e9)))))) (q (q (q (q (q (w 0x8c40e181670506 0x1dc4200825903be 0x1d941de8a0d0eda 0x23243b3875d0e2e) (w 0x1c9c05c847b0c7e 0x142400b81990006 0x2cda05cc6db089a 0xaec236843b0aaa)) (q (w 0x18fc319816d0172 0xc235875f08f6 0x142400b86db0332 0x296a05cc767089a) (w 0x2cc50b841b078a 0x154423685550ed2 0x232439380b90df2 0x1db423d863f0c66))) (q (q (w 0xc235875f077a 0x142400b86db0332 0x2e63b18767089a 0x59e044808f1135) (w 0xf20c6c2e70661 0x9f63c3877901c6 0x291412d84830b25 0xb060e6837f09fe)) (q (w 0x25242c98a650001 0x7140e58ccb04b6 0x5c52284ff039a 0x7341bf84ff05e6) (w 0x72e12f829b0582 0x10bc00184fb008d 0xa160c5550396 0xd942178ab30a6a)))) (q (q (q (w 0xb9e0e582c109ee 0x13b2198c0030395 0xb9c28b8331094e 0xb0427b825b04aa) (w 0x1bc20e5c4ff0396 0x6643bc42c18812 0x8946d842e78dba 0x67c0c84331838a)) (q (w 0x6643744191888a 0x11c45244098f7e 0x18fc45284cc88d7 0xdec2108b4b04be) (w 0x1443118631079a 0x1c5c3fa83e51496 0xa6c00b8a8f0eba 0x2e02028c40109b2))) (q (q (w 0x144464863f08d6 0x1d02028c29b151e 0x1a6c14182a3066e 0x3741fa84030572) (w 0x8fc3b4825f114a 0x1d7438b80510eda 0x5c084875b151e 0x5c34c87630536)) (q (w 0x356c39540518536 0x12ba04dc09b0142 0x7bc140415d82ba 0x2da43cd42818142) (w 0x5645388bae866f 0x8c456c81b3092e 0x7940f784b10006 0x25220f2c56302ba))))) (q (q (q (q (w 0x1e6a158c2b100d6 0x21c423d837b87c6 0xdbc303860f1192 0x6a4561814b089a) (w 0xa841098a5b078a 0x5e40c082b10422 0xd5455c80e901ee 0x5740ac8aa313d6)) (q (w 0x29c03882310506 0x6dc4bd4159812a 0x8c42e8828102b2 0x7942b1815d1172) (w 0x1c720acc1df0006 0x1f4a0aec15b02be 0x2bc0ef41e59af6 0xa0c1458ca6815f))) (q (q (w 0x7340e783668503 0xac624b84990b26 0xd9e2f88c990ecd 0x97c14d820b0fb6) (w 0x164c373819906aa 0x7243de84970932 0xf362c181cd039e 0x17c4588824f1605)) (q (w 0x11cc1e285650232 0x13b410d8c6d17be 0x2b640ef86e70332 0x1f3c01583cf0f3e) (w 0x28543648493079a 0x125c24c859306aa 0x7343e582b10f7a 0x2b3a127c1cf0392)))) (q (q (q (w 0x32f40ec8c8f03ca 0xd543e5824f0ece 0x7343de86e70332 0x2b640ef84ed0436) (w 0x1f3c01583cf0f3e 0x124c0e481cf079a 0x125c24c85930562 0x15841b3402b8fb6)) (q (w 0xd543ed802b0ac6 0x12642c986e70332 0x73c0e487bd092e 0xa04567402b839a) (w 0x15643e5876703b2 0x86c0ef802b0aaa 0xf343e784ed15b2 0xd5415886e70332))) (q (q (w 0x72424981cf0b26 0x1ef424b81cd0932 0x72612482228057 0x12e433185ed1499) (w 0x73e20688b0839b 0x2ae40da83530955 0x7960788027013a 0xd2111c8950ae9)) (q (w 0x9c017893d0706 0xc05880f1027a 0x4f4013802f127a 0x2f72127c0b101e2) (w 0x1ab43ee81d9051a 0x13ca140c7e50ed6 0x93a158c1b50372 0x24ac192424f888e))))))) (q (q (q (q (q (q (w 0xac1c743678056 0xac2378ac8871f 0xfca0f2c24f03ca 0x794127817708de) (w 0x5dc01784d482ef 0x3c40f2816102be 0x270c3df4177849e 0xdfa0f2c80d0e12)) (q (w 0xac3fd424f8056 0xf36015882486ff 0x210a1f2c02b12c9 0xac00744218056) (w 0x260158008801f 0x2b22223c02b1419 0xac342444d8056 0x124e0158a7688d7))) (q (q (w 0x2f4224bc02b1759 0xac32944998056 0x12ae015853e894f 0x2d22257c02b18b9) (w 0xac6f044b18056 0x36015800c899b 0x332a120c02b0481 0xac42344d58056)) (q (w 0x33601580cc89ef 0x7a284c02b0e91 0xac53e401f8056 0xbbe01582ee8a2f) (w 0x5aa29fc02b1711 0xac184416b8056 0x1546015856a8613 0x162a1dec02b0779)))) (q (q (q (w 0x414187402b8056 0x15ae4548a0a861f 0x190c2f688e50ffd 0xa36146847d0c92) (w 0x162e3c581111a55 0xdc42cbc28302d5 0x6143c64599862a 0x6643c641858dbe)) (q (w 0x18ec30885990dbe 0x1e5c1bb8373086e 0x1e442b0878b0aaa 0x11543c64307860e) (w 0x15543cb83070b3b 0x66a183c5610f16 0x181442883250826 0x29c0c08b2f02fa))) (q (q (w 0x12dc524851a864b 0x19e423f857507ea 0x18ec31986110c7e 0xddc1b98455086e) (w 0x97c3cb83250f1a 0xc9618382f303ba 0x294c2d1c0710a7d 0x28422d5c37706e6)) (q (w 0x62c34f45af8d52 0x1bf42d585af0132 0x1a7a0c5c78b064a 0x1dc1fa84b7081e) (w 0x20fc1f383e1093e 0x444695863710ee 0x1e2c1bc837506e6 0x2182192c3070f1e))))) (q (q (q (q (w 0xf8424f83f5096e 0xdcc31b8877107e 0x1e5a207c37906ea 0x1e3422a849f84be) (w 0xdcc1bb840f086e 0x1e3c3c5818b0f12 0x16140c5c29b060e 0x16ac26d87728b57)) (q (w 0x62e183818b085e 0x1dca2d5c42f09b5 0x165c13545b18b0a 0x1e22135c7730676) (w 0xdcc1fa83e10a7e 0x1bf22d9c07106ea 0x28443c48be7116e 0xdd41b980710b66))) (q (q (w 0x4444bd86fc8b67 0x13cc217829b0f16 0x9c43c4821b079e 0x18ac1ba85b307ce) (w 0xbf407e82b30cb2 0x17b42ff82f904d6 0xdcc1bc84a50cb6 0x1e3c0c5874503b2)) (q (w 0x14243cb418b860e 0x25443cb426b862a 0xbcc0f68ad9062a 0xa6a0f6c231060e) (w 0x129417a8d2b0b56 0xfd41f086270caa 0xdcc20781ed10c2 0x1e3c0c5837906ea)))) (q (q (q (w 0xc5424f41ed860e 0x68c5168d2a85eb 0xc4c360440f939a 0x1e437e869f081e) (w 0xdd41f38be700e2 0x129432c86390c56 0xdcc1bc874503b2 0x1e5a207c3070f1e)) (q (w 0x103c135449f862a 0x7b4135440f8316 0x127c023818b081e 0xe0c347418b8316) (w 0x1bf45ba816103db 0x10fc177829b064a 0xf7c14a80350006 0x3014004426b8316))) (q (q (w 0xb1417781cb014a 0x62c01a8003087e 0x9ac3c482f309ae 0x260c58295060e) (w 0xd415982f505f1 0x160c252865b0bfe 0x1e44004874503b2 0xdcc183878f0316)) (q (w 0x27f43cb400986f2 0x8fc12f878f0317 0x2004135c37906e6 0x1e340cc836f0c0e) (w 0x243c983550dbe 0x238c0cc804a852b 0x1e5c36f8b4103b2 0x8fc12f84230f1e)))))) (q (q (q (q (q (w 0xd400182b3052a 0x136400487930516 0xde41b989328097 0xbd647d885a852b) (w 0x20fc14a85610f1d 0x181c319858b0c1a 0x1e4c145818506e2 0x15841dd43078012)) (q (w 0x7642c9878f09ce 0xacc0c0851114ca 0x1bf449789b51562 0xc540048793060e) (w 0x15842c543258f2e 0x200414a878f0c66 0xbdc2b08d2a8777 0x1bf44bd821b1aae))) (q (q (w 0xde429882b30776 0x209c004879306ee 0xa543c786710c66 0x122c3c442f79002) (w 0x1c40c083e71ace 0xdcc0b0817f02f2 0xc1c37e43bb86ea 0x149417d80fd0776)) (q (w 0x181c44188c905ee 0xc941aa836306d6 0x1e4c1458797062a 0x21ac3c442f78012) (w 0x294c12788cd00e2 0x6142ab878b0222 0x1d141bb837506e6 0x24c413741858dfa)))) (q (q (q (w 0xa5432d85ed055e 0x5842aa878f03b2 0x1e4c14582f7030a 0x1d1402587910012) (w 0xbd20c2c25f0097 0x362c33183550436 0x196c30885ed0bfe 0xde41b981d913fa)) (q (w 0xc5400487930516 0xabc11f878e855f 0x12c3a281850f2e 0x1dcc2c2829a8097) (w 0x12c2d841858096 0xdcc2ce8436855f 0x1e3217ac78b06ee 0xbde31b88770fea))) (q (q (w 0x614023879705ea 0x243c9837506e6 0x9dc2a841858096 0xa543c8878f04ef) (w 0x12c3a2823d055e 0x18dc41f81850f12 0xc960258046860f 0x33cc34f80970a7d)) (q (w 0x1e3c14a88010cce 0x1e441928797047e 0x1e4c3a2823d055e 0x6143c4804b0012) (w 0xa6c2c5404b8f1a 0x12c37e82af060e 0x20fc12f818a8097 0x230407e83ad0c6e))))) (q (q (q (q (w 0x1e4c3c7837906e6 0x12c14d878b0012 0x27f446782f4830b 0xde41b980470f2e) (w 0x6140b080090f26 0x9aa0c2c29b0f1e 0x1bf42c58637107e 0x243c9829b030a)) (q (w 0xc1e78b3e830b 0x61421785b10096 0x10040cc8a02830b 0xdcc3c686df0fea) (w 0x1e24004879306ea 0xbdc2c54185830a 0xdd41b981590dfa 0x61413280090f26))) (q (q (w 0x158402582f30386 0x1dcc0018231030a 0x1812004c04b0b0a 0x158445f853d10fa) (w 0x243c484bb079e 0x161400187730462 0x61411f81850096 0xdcc02b84368013)) (q (w 0x1e5a025c19906ee 0x1d7402584550ab2 0x15943c5404b8012 0x243ae86df0096) (w 0x58c0d940098f1a 0x12e0f585db1196 0x7c421a8a4b0a29 0x19e4299853b0802)))) (q (q (q (w 0x1964400862b0c72 0x185425c83850946 0x27bc06885651a8a 0x12c38d871d008e) (w 0x176c2c281d303d6 0x15e004849b085e 0x12e41d285230c2d 0x14ec17381858802)) (q (w 0x11c6a285850a66 0x62e2b289ef0c2a 0x7ae2ed8ca51195 0x156447f84550035) (w 0x1e640f58bb90d42 0x17442b28cc50f36 0x9e41418ad909ea 0x28dc38141eb8462))) (q (q (w 0x2541c288cb1afa 0x100456187ab0122 0x1c414181eb019e 0x174413c84f5078a) (w 0x8c456c8b3f0aca 0x140c2ed80570316 0x146202bc49b085e 0x64c3c1418b8962)) (q (w 0x2c42c2800300ae 0x8c42af41eb9a72 0xc4c44741f18006 0x15842174187830e) (w 0x11ec29285f6847b 0x4040c4826b94de 0x23c0bf41898632 0x14d2157c131052b))))))))) (q (q (q (q (q (q (q (q (w 0x8f60238003047a 0x161429982e7191d 0x1e434e8b1100be 0x14e411e89ef1a7e) (w 0x574023800303be 0x1c42c288b715c2 0x34e416f8d2080bf 0x9fc34e81ef19fe)) (q (w 0x38c1b882830532 0x161463485650e4e 0xcac4f780471a8a 0x22dc2c287790006) (w 0x2bd211ec17d0302 0x17c11e87830912 0xc45b8ae102ba 0x238202fc0710b0a))) (q (q (w 0x1a741518b21041e 0x218c1e789ef00ee 0x161427c85610912 0x83e001804700e2) (w 0x93c1bf83b10895 0x1c7410684250192 0x161414f8b4304fe 0xc2448b1700da)) (q (w 0x9fc54c844a841b 0x322c35f8283079a 0x11bc6be853305be 0x27bc03b869d041a) (w 0x1c9c03884eb079e 0x34e425c84890aca 0x11c6a280030ac2 0x17c37d820f1a7e)))) (q (q (q (w 0x3224299420d8b0a 0xf9211ec9ef1afa 0x13d411e827f879e 0x158469c84b9041a) (w 0xc0238d4500e2 0x17c37d820f1a7e 0x2614217420d8b0a 0x77c66e83cf0aa2)) (q (w 0x83e03885850006 0xc12106c05f041a 0x1c4391863d1582 0x7cc10480c4847b) (w 0x77c57280c58066 0x7c6038800703e2 0x2b94063c1a5018d 0x371c0fb41a580e2))) (q (q (w 0x6940ef81f78ba2 0xf341bf83bf03e2 0xf3c02f80710896 0x11bc12784730aca) (w 0x15842178b1500da 0x2f520f8c003041a 0x2b3c0ec82f5952a 0xd4c1a6821b06aa)) (q (w 0xa0c155814b11b6 0x2b945bf81a50192 0xed443081f703be 0x11041cb83b70762) (w 0x93c6be806d03e2 0x10bc2b28b1508e6 0x83402f80710ac2 0x7f2036c003079e))))) (q (q (q (q (w 0x10ba0d2c2bf010e 0x17445608b3f03de 0x3ec0a580c483e3 0x82413080c906fe) (w 0x159447a81f3038e 0x23f4572842f09d6 0x255c0f881df00be 0xc038820d00da)) (q (w 0x962b080250062 0x93a062c397049d 0x9406280330076 0x77c02f88fd15ca) (w 0x834036895703e2 0x255c158800300e2 0x96001820d00da 0xc1201dc9570561))) (q (q (w 0x18f40d987230ba2 0x2aac276406d80e2 0x69404381c0818b 0x110c2248267057e) (w 0xd8c24c85610aae 0x6ce57282ad049e 0x46c58a80c5102a 0x35f40ef848902c6)) (q (w 0xf3c036816313d6 0x940018ab90076 0x4ac0b085768077 0xee012803b0266) (w 0x348429984610311 0x46c036c7270df6 0x351438e812d0256 0x9401d8585008e)))) (q (q (q (w 0x6946c081c08077 0x7940ec8b7f07ba 0xab45bf85610aae 0x33840a8813501fa) (w 0x1c4017893d055a 0x4c4001802d03be 0xfd4012803b024a 0x49401180c7082a)) (q (w 0x4c401681df15ca 0x1c4012802f127a 0x31601d824f0006 0x1c2af84e70cad) (w 0xc0628025026a 0x29941a640c78076 0x155c11581b30b26 0x49409a80070abe))) (q (q (w 0x77c038802f127a 0x35f400180c5005a 0x31c012803b0262 0x11c0368d44805b) (w 0x4d40988125005a 0x962c280250076 0x16540e981531b01 0xa5c2cd827b043e)) (q (w 0xdc4125835d0506 0x20c2998c69132e 0x38c39389ef0306 0x13e446989851a7e) (w 0x8cc2ed84ef085e 0x12403886fb041e 0x3514001802507aa 0x1b743bd871b008e)))))) (q (q (q (q (q (w 0x9aa016c0090b0a 0x1c9c18c853319ce 0x216407e8d210322 0xb40af805f0242) (w 0x1c42c280471a8a 0x5944f2402d804a 0x941ea802d046a 0x29c400640258006)) (q (w 0xb61188dc71632 0x16b2017ca2906e1 0x147c386876d1b3a 0x15842ab802f0516) (w 0x4c4280402f8aca 0x17e14f81de8077 0xe2a036c5f71349 0x2a32062c1a10e2a))) (q (q (w 0x32e439640c7878a 0xb208dc1ab0362 0x1aec4fd807102a2 0xe6c5498922824b) (w 0x1b2096c7c30866 0x1b63b686cf0736 0x972099cc4b0f85 0x61a09ac5a50ac2)) (q (w 0xb7410a41018202 0x942fc4183850a 0x61e0ef876d1b3a 0x28ea0c4c1631a7d) (w 0x4cc3f641a582c6 0x27ec2e080470c7e 0x58c0a8829b0f6a 0x6943b6815b0e1a)))) (q (q (q (w 0x6260ad8d7d0312 0x1a2a0d2c2831235 0x15a464c41b18326 0x1f0c3da87ed0eda) (w 0x82c6cf80470536 0xb144db83268367 0xd1423b81b3000e 0x6cc05a800b0312)) (q (w 0x70641a85728367 0xfa20f2cd3f0365 0x6ca0f8c18102f2 0x6240f282c30916) (w 0x7f62c68a7a83ef 0x182c2948355132d 0x7f40c381350436 0x10bc347876d03e2))) (q (q (w 0x1fb40d9800b0ac2 0x2ae415981890aae 0x7dc16382c3000e 0x4d60f280f70016) (w 0x326427689510fd9 0x29ec11883550b22 0x1fb42238c58830f 0x330c6278c990d9e)) (q (w 0x1db429481c306aa 0xd0c63a859283e3 0x66423b82b303e2 0x35d435786ed0f86) (w 0x1f0c0cc818703be 0x1a3c09a87b50dda 0x1db41e281f70f4a 0x79416382c308ee))))) (q (q (q (q (w 0x1c0748ab901ee 0x4d60d981890016 0xf0c36783f51355 0xa0c10c857d099a) (w 0xe640fc8d9d159e 0x1554268876d0746 0x86c3da81df0ab2 0x32641ff876c830f)) (q (w 0x1140c387ed0333 0x2f2411583551986 0x1c3da8353069a 0x1f0c6ba86af049e) (w 0xf1405a89eb03be 0x6242a687a508ee 0x4fc36740458366 0x86c1aa8a15005e))) (q (q (w 0x39c1a9834d0fda 0x1142b280250aae 0x1f0c1e28d750d5e 0x153423b824f0f4a) (w 0x2d44f581df0366 0x4b2017c189026a 0x6643f682170ab2 0x6cc003835508de)) (q (w 0x62412784250f6a 0x2f241158cc30f86 0xbc09a8353069a 0xbe6cf80b50312) (w 0x15b2022c53f0069 0x4b607b81e50312 0x2c00380a90089 0xba022c12d01ee)))) (q (q (q (w 0x1144da802f8b1e 0x14844d1404581ee 0x106c01a812d8a7e 0x25c45b413f81ee) (w 0x35dc1e784c6830f 0x62400580070362 0xfa409f419981ee 0x3c427b81870e1a)) (q (w 0x6643b684250f6a 0x15340d98d3f008a 0x1b2022c1b30312 0x1abc62c86cf0626) (w 0x1f0c6cf8d750af2 0x1a3c11583db051e 0x1143d281b30312 0x2ae407482b30eda))) (q (q (w 0x4d407b80070016 0xf143da81df0586 0x1c0058d7708ee 0x1160c4834f01ee) (w 0xa036c55714c9 0x4d4036804514f6 0x6241a681890366 0x6cc69f802f805e)) (q (w 0x1b60ec830e808b 0x3a64cb88030d75 0x19f2078c0090441 0x242cf41358012) (w 0x61e00488ae827f 0x16520c4c0090c31 0x240ed41998012 0x6ce0048bec8363))))))) (q (q (q (q (q (q (w 0x87a0edc0090569 0x2406f41e58012 0x76004801c81bf 0x520b4c00902d1) (w 0x2412c40158012 0x7de00483f883e3 0x6206ec00901b9 0x2418140198012)) (q (w 0x83600483aa83fb 0x81a107c0090499 0x2425f42078012 0xc401483ec8013) (w 0x81e24782068063 0x81210ac5a10921 0x115c543420587be 0x27e04f838e843f))) (q (q (w 0x1d60ef80750e05 0xe3c04e808d10a5 0x8c617080cc8443 0x158421780cd0005) (w 0xa32125c3d1084e 0x1a6c3b6876b081a 0x248c4ea8702849b 0x97c6ae82bb16c2)) (q (w 0x1c424983a1076e 0x1409e80170442 0xe341c7809d0162 0x11dc20d824b0016) (w 0x138a09ec3d1049e 0x1c3434a870903b2 0x23940e742598df2 0x171c26f8d911b3a)))) (q (q (q (w 0x1aec14084ad11be 0x9344c080710222 0x129c11f807504b2 0x27c0ef81a7027a) (w 0xe3c04e808d00e2 0xe3405880170442 0x8c41e8824b0016 0x92c005838d08ee)) (q (w 0xfd443d407587a2 0xbfa046c12d0d76 0x1741c7409f857a 0x6640c3405d80ea) (w 0xc54293857280eb 0x4f655689f4825b 0x166a048c0911afd 0x29c35041878332))) (q (q (w 0x2be45b941cf812a 0x8c608b8d688443 0xf5a0c7c18f0df5 0xe6418d424b8802) (w 0x8cc63b424d8d9e 0xb5c1d784c08467 0x18fc1b783711702 0x242439542598c0e)) (q (w 0x19741998ac7163a 0x23e04780f484bb 0x98635581a10f7d 0x604098808f02f9) (w 0x63c3bc408f9afa 0x63e27b83ee82fb 0x77a133cbb703bd 0x1614173426b8546))))) (q (q (q (q (w 0x5f2140c29b04f7 0xb341a8417d8b0a 0x97410a8178851b 0x6040c880f50242) (w 0x23e1408d7d011e 0x150c2ff89d10ab5 0x48623d803d0c92 0x77a12ec29d03bd)) (q (w 0x119c17f4225844a 0x18fa140c1d91882 0xf64d2803d09ca 0x26f2147c3f5138d) (w 0x4940ef40dd81ba 0x6ec4018124853f 0xb40ef412583be 0x18d40968438805b))) (q (q (w 0x77a096c81f0b4a 0x181c00a405780ae 0x77a00ac5b90b52 0x11432641bb967e) (w 0xa7614e83308557 0x9c2158c13f1479 0x18fa15ac1ad0356 0x62a090c1210246)) (q (w 0x1443af41238546 0x312c3d440518222 0x225c35d42bd9696 0x62622e8188858f) (w 0x18520d2c3550349 0xc0e08882f78536 0xc163d485990ebd 0x50c4d0835906ad)))) (q (q (q (w 0x274a0a1c199027e 0x103442a4307862a 0x15846a543258532 0x100412c850c8657) (w 0x3474201847c84b3 0x183c43889ef0a66 0x158c3c3875b0b32 0x250412743318b0a)) (q (w 0xcc619884f906af 0x66432480831b91 0x5540a98b4b03ca 0xf2422f81888333) (w 0x79403e8629138a 0x29cc2cd819914d2 0xdc41af835d052e 0x1b74634807d932e))) (q (q (w 0x1dec2b1875b01c6 0x1de420087870e36 0x62619887830eea 0x6220ccc66704b1) (w 0x2bc20c4c23f0b0a 0x125400e83c50c5a 0x1dec0b68cdd0516 0x303a12cc4010e36)) (q (w 0x2c40c4433187ea 0x1c9c088812c8313 0x185422a8c4b0c82 0x6246a285330ac2) (w 0x5b40be4189847e 0x10441f541898312 0x62411f43598726 0x1e1c62587788313)))))) (q (q (q (q (q (w 0x312c15e87ec86bb 0x8fc0c4800286e7 0x436086817286eb 0x6ae0d58d570e69) (w 0x44422a81211895 0x1dc2018a8c8243 0x2442b2869d1a96 0x1de43ad81190852)) (q (w 0xf142c287750f0e 0x10bc27c853509d6 0x3412048c00306ea 0x5ac151869d00ee) (w 0x1de42cc86071192 0x14d404887750f0e 0x10bc27c84eb078a 0x1de001858506ea))) (q (q (w 0x1dc1ba842f1081 0x9640ef40778006 0x1e0c3ba842f03d6 0x1d6c071807c8123) (w 0x100436e8c690122 0x1c6c3bd8d450eea 0x1f61ba80770f06 0x1a74048c2990189)) (q (w 0x2c4071844d0132 0x1e0c03e8551079e 0x16141ba8077085e 0xa9203bc0030a66) (w 0xda45a6850d04a2 0x1f625c831d0642 0x482062c0770415 0x1de422a8a570b32)))) (q (q (q (w 0x4863ad86150f0e 0x32dc34180190db9 0x4843c184b90ef2 0x1854062875b01c6) (w 0xdd43c3877f0536 0xc0c4af401980ee 0x1732090ca390db6 0x31409041eb96f6)) (q (w 0x640ab833d0672 0x103467a401980ee 0x55e1da81fe8243 0x2182039c0730285) (w 0x5aa0a1c4f902ae 0xc5c16d41578546 0x12f426e840a83ff 0x83e10786f084a3))) (q (q (w 0x185408881ff1152 0x1dc00c81710536 0x1dc43c3873d0fb2 0x48c0ef4259818a) (w 0x96404382d90247 0x9661ef8cd709f2 0x1443b484350ec5 0x171431a83df0b32)) (q (w 0x1704303829b0c2a 0x10d2151c37500ee 0x33ac66d8d4f0222 0x18d414d86150546) (w 0xa8e03b83750b8a 0xf7c03b805105ed 0xb661818cda854b 0x964151816f054a))))) (q (q (q (q (w 0x966062801900ee 0xa8e35481431345 0xc12152ccd70f52 0xacc18342a38546) (w 0x1854151803519b6 0xdd403b82a50536 0x18542d780508547 0x5c403882d90536)) (q (w 0xa8c30385c102de 0x31400c807704b2 0x1fb412587c684b3 0x9641b987c68547) (w 0x5bc2e0863f07be 0x2e043ef42a58032 0x7fa16cc455086a 0xb643bc87631152))) (q (q (w 0x170431a863f054a 0x1854028816f0b8a 0x641ba83df0536 0xa9612c8077018a) (w 0x1f1c39e87d9041d 0x1dc414d861513f6 0x1440ff420f8f0e 0x1dc3af87751976)) (q (w 0xdc416e8a7280a3 0x1e0c2c48cd5132e 0x1dec38d875b01c6 0x170430385c5103e) (w 0xb6e625876285b3 0xbde0b785c10c7e 0xb6417b831503fd 0x136403b837502de)))) (q (q (q (w 0x284427b869a83ff 0x172c0b8807100e6 0x1d8c62586490c22 0x4243ad87650e2e) (w 0x1440ff810f0222 0xa94107829b0c2a 0x96403b80c50032 0xc544e9861480a3)) (q (w 0xd466d829b0566 0x64062805119ae 0x290c09e401980ee 0xa6c27c824f0d52) (w 0x5444914051879e 0x2644f4407382de 0xfac1f7838113fa 0x640b68d7c80ef))) (q (q (w 0x17b415a801c8033 0x4f614b8370818b 0x4f20b6c2270ee9 0x20c086413d8622) (w 0x43622386c28107 0x5aa0ffc0470031 0x83e4a4823704a6 0xae2113c4ff14e9)) (q (w 0x13e449f42378962 0x1154419807284a7 0x1ea2039c3cf1896 0x2a0c54042599a02) (w 0x13dc03b429787e6 0xf3c625863f1002 0x26407f407780ba 0x106c04640998826)))))))) (q (q (q (q (q (q (w 0xbf416880de811b 0x1340ec808105fe 0x17fc0b78173009b 0x88c18d40ff8b96) (w 0x249c12c894682e7 0x88e3d287a10f52 0x25b212cc0a70a7d 0x219c0538b2f0442)) (q (w 0x2cbc0ee8b728443 0x13e452189a2854b 0xe3215cc6a9049e 0xb46005815f07aa) (w 0x50417d80d70a95 0x29c13f40d78856 0x50621784050aa2 0x249c0828431121d))) (q (q (w 0xe1406e427f8d86 0x41406b890e81bb 0x2cc36587e30632 0x207c111811b01ba) (w 0x16ec2ff86331002 0x11fc324863f0c82 0x1b3a059c61516c6 0x93206bc06d0972)) (q (w 0x9940f9411b8972 0x7e613281f883e7 0x77a052c0a503bd 0x2840ef41ef83de) (w 0x2b613280ac8143 0x77a054c2650151 0xa840ef422384f2 0x8ee132823a84f3)))) (q (q (q (w 0x77a150c2650551 0x2540ef422f845e 0x29e05381de812b 0x23ca139c27303bd) (w 0x99450c42a984ca 0xbde45f81de85b3 0x77a181cac103bd 0x2bec0ef43059542)) (q (w 0xc5e57f81de860f 0x77a19ccb2303bd 0x2e640ef433d9182 0xdd65e781de86d3) (w 0x14d21bbcbc503bd 0x9942a8437984ca 0xe2e4ef81de86ff 0x83a1c7c26518c9))) (q (q (w 0x9943fc420f84ca 0xe8660a81de8727 0x77a1d1cd6f03bd 0x9942a443a58956) (w 0xeb653c81de8757 0x2e521d7cc1303bd 0x340ef43b184ca 0x90612081de801b)) (q (w 0x77a1dac86703bd 0x64c0ef40c38186 0xede56c81de8327 0x77a1ddc4db03bd) (w 0x99419f43bf952e 0xf2636281de867f 0x77a1e8c6b903bd 0x1040ef43db8976))))) (q (q (q (q (w 0xd1e1a381de8083 0x77a1f2c51703bd 0xe1c0ef43898712 0xbbe17781de870f) (w 0x77a029c26500a5 0x12340ef43e988e2 0xfbe26b81de87db 0x77a12bc26504ad)) (q (w 0x994171419d833a 0xde01b81de85c7 0x77a032c06503bd 0x9941be401b8036) (w 0xfce54081de86fb 0x77a14ec29d03bd 0x26c0ef41dd83ba 0x12e02581de8137))) (q (q (w 0x77a119c23303bd 0x8c40ef41cf839e 0x96612c81de8463 0x77a132c26504ed) (w 0x55c0ef40998132 0x88611081de82af 0x77a13bc2a503bd 0x23c51841df852e)) (q (w 0x27604e83d2852f 0x312a110c05d0441 0x32dc34088710922 0x1c0c179829b002e) (w 0x1c3429b87090972 0x11e2152c0190e22 0x12e42ba868110e2 0xfe600c853687a7)))) (q (q (q (w 0x5a1ffc4910e05 0x103614d840b9896 0x166430788710e06 0xbcc15283f907fe) (w 0x30a2152c0190e22 0x5021ffc1d30506 0xeba0a0c2a505e6 0x347458881a302ba)) (q (w 0xb7c42581211a42 0x1dd425c82e718d2 0xc543bc877f0f06 0x35140a082a50b0a) (w 0x23240128d0485bf 0x16640ab86070d3a 0xf143bc87870eea 0xde4202808f10c6))) (q (q (w 0xb7c0a082f3085e 0x1dc00b41418b0a 0x48434e80778536 0xbcc07187790282) (w 0xb7e3bf87870972 0x6046b0830704ed 0x9de15282f305be 0x38c410829b1a95)) (q (w 0xfc216fc78705e6 0x19fc1c088e51426 0x1ddc65b890d1072 0xb7c04782970342) (w 0x12e413b81d90516 0x1dfc3c1878701c6 0x50400c82f30ef2 0x96415241a187be)))))) (q (q (q (q (q (w 0x183c438840c84ef 0xde618a82f31096 0x17432680a30a7d 0xa940a08379008a) (w 0xcc4519437984ee 0x2b74405828b1876 0xc5417983790f86 0x26c441c433184ee)) (q (w 0x3d425c81d9012e 0x11546cf83150812 0x18441b54379852e 0x1b94250835b0cb6) (w 0x202c145837f0902 0xde43df87c315ba 0xbcc18a82770662 0x230a198c1a1054a))) (q (q (w 0x12941ad83811a7a 0xdfc32d84810de2 0xb043f6828b0f5a 0xcc43f1827717c6) (w 0xc0a0d0c2f30342 0x2546db8b11022e 0x7d409086bf0d3a 0x7d63bf816d0972)) (q (w 0x17fc42d83ff06e1 0x283c34183350c22 0xa6c00b8455196e 0xf0213bc31505e6) (w 0x73c561815b068a 0x9dc03880950672 0x73e18a84b90242 0x12a43248d110dd1)))) (q (q (q (w 0x1e8420081410536 0xc540fa81cf0342 0x68417981dd0282 0xd6c50741cf854a) (w 0xc0c53f8b630dca 0x2b0c67a86a483eb 0x1b1c5b181728663 0x2c440fa41738f56)) (q (w 0xe141988173012a 0x1e6c405829b0f56 0xc540e787790f7e 0x5040d082f303ba) (w 0x1a1c37641cf854a 0x2c4408d863b0c22 0xa6c00b80dd1586 0x193405082770752))) (q (q (w 0x1cd402287df0f4a 0xc540e787830f86 0xbcc0ee81a10282 0x26c181411b854a) (w 0x67c22283071076 0x36dc07a409b8302 0x5cc183872b022e 0x1f0c3cd880b070a)) (q (w 0xa5c18a809b0f7e 0x68408d8181011e 0x26e15282f303ba 0x1c453f829b0165) (w 0x231c33583450782 0x1fb43e387a90802 0xa940a081a103ba 0x45e04d878705e6))))) (q (q (q (w 0x2cc58880910d65 0x1ea420081170536 0x5040d087ed0f8e 0x26c3c382f3054a) (w 0x29fc03883c08123 0x2ce463866b068a 0x1bc414c8c691589 0x249c0598b110d66)) (q (w 0xbcc0ee81410122 0x1ea42008787054a 0x26c3f687c70342 0x1442048c09b0582) (w 0x76416f86630676 0x212c30388270516 0x100414d84a88137 0x183c438809b0f42))) (w 0x2440d081411096 0x22f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(1,1917043),(4,130869909533786226404089873),(6,810742502202130478),(7,98967590600851),(8,62265066808017147323080719),(10,583992998906572181208902639073678942453770),(11,14362787926),(12,16644522015),(13,9150643509286304415790),(14,1072086298937728802744458010638),(15,118211392708743),(18,14429347855),(21,14564319347),(22,1058448727105191982),(23,131953945895024),(24,936862535503896711),(26,1917106),(27,74961887160647514367918126),(29,968387730009702535),(30,2454456317570585903216530626387990),(31,8855364976076176875535),(32,842273746303639598),(34,16107331696),(35,2039994),(37,8670987630975894478894),(38,51509897286393485911977136659542229007),(39,747805852612901954708832616486),(40,1085496718249287794),(41,74962293205210808141635631),(43,71031992785139793660796974),(44,1053959973032108121),(46,1695883),(47,97318121644078),(49,9150666050926625734753),(50,1116995521522630702),(52,129754990026866),(53,124807254859944),(54,93696215596118192817561625),(55,34153888569210582989979662),(57,581894384839842749094849404950),(58,247613398103517339262421909510),(59,319899822453051930635319680836431027904544),(62,7464226349789387355821755966365730),(65,10551893424771143294983),(69,1292589724481404966),(70,4766888730120211205354377225429006),(71,1761313),(72,74962256311734758168518702),(74,87420906364974),(76,8892262988718240047150),(77,5030498129858783713680322267045920),(78,8671005660219421483147),(79,11437499269896189689875),(80,87420772081710),(82,113809051148334),(83,113810124955694),(84,5829819724262903169071),(85,927828394523099279),(86,7600707155339020124207),(87,118210050646062),(88,1695927),(89,337586529495537562271632602688895591243808),(90,15705006227),(91,1058448728715903022),(92,119309226369078),(93,15704342561),(97,100066228879406),(98,130869909538296972857040910),(99,61356564410153483244929038),(101,1116992773749678110),(102,129207784562827),(103,34156139261164601313984526),(105,708186330525489717430808944659),(106,849263441162063704976221536281),(107,6288141234294520544311937390272559),(109,819742001720664094),(110,18943588268311194510422012578471624736),(111,34456525915544701768908806),(112,277330306866150144393750110242),(113,1116994974383554617),(114,7969822201140747640968),(115,1117024661197946937),(116,36573216047057574356574222),(117,1917111),(118,129206509035667),(119,136903694860366),(120,264949393471234821048244518918),(121,247723820377620494),(122,1179681),(124,2040042),(127,8782565639842110285384908540207126),(128,2914833287466688176153),(129,1085481323139833991),(134,1121515618051932184),(138,129754922918058),(139,41210936229538607022374092097051877408),(140,1035928528602734689),(143,1945617167941230624),(144,4169432588349677502481),(145,132506990026798),(146,581888338956181413760757661727),(147,15704997916),(150,127243907144467899847467030),(153,12987588758330063642656),(154,14942407690241203429452),(155,963870386419859607),(156,963870386017198219),(157,15704997921),(158,1441214006856851488),(159,1823976541990764550),(160,9150643532928690053175),(161,9150670557278186897607),(162,103366957998188231465033759),(163,7969808679346279465096),(164,247724369865023502),(167,289712427268365146958739079202),(171,132506922917934),(172,8523238029752802369582),(174,837756952268292154),(179,6715330995445109481526),(180,1012721392360838498943123038222),(181,16175161520),(182,8855364999164914704442),(186,16624574865262352122691598),(187,14161666199),(190,102265185525793),(193,2373319253934111589751169952899106),(194,2454456322406842629050850762940448),(195,247603725516224686323537100806),(196,1117021915707818015),(197,132506990280849),(198,1116996623853338792),(199,113813010653326),(200,1245217),(201,1080966727187955758),(203,710640149700285549333606301718),(204,68457675951880885720917213507196567584),(205,10201727009),(206,8671010148971480932398),(208,74962256311734759578878007),(210,6973666422837597175822),(213,1360219032015683619),(215,9150666053128802877545),(216,255045873156951779398740230154),(217,411077715827796721407849408258558233034758),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,1058470170803527726),(222,14905419600110310195234),(223,92918531571846),(224,1400686012351053880),(225,842273197487636595),(228,10994750418568285085706),(229,16174653495),(230,20106906193156853304402915175497547814),(232,194621209395299),(234,86743637538542289527496718),(237,14942074387581001416719),(238,8671005642624014049326),(239,69520872489714884996612142),(240,1121499673859096746),(241,61146921975065661993044060364001869858),(242,14351814606019314769930),(243,252227420206391313),(245,7140002453970639841746503871152160),(246,8634004066435935060082),(247,127004801294382),(248,34155844189820613814403103),(249,1035927981128998959),(251,15053052125886106181711),(252,1035927981061619759),(254,1072086300081431446061037387807),(255,1523743),(256,39881505337842623694847602782835703855),(257,100616522227758),(258,12323073621712031006734),(259,4132543599405718667321),(261,1499250),(262,279804675603033005058632851490),(263,1085496717980680239),(266,842258351462817825),(267,9187428918740993122419),(271,31133418915283602346598425),(272,8634008573884255952942),(273,96768433111086),(274,102815948431406),(275,8892398096707329785910),(278,92919940833326),(279,102815813951534),(280,716156463257624622),(281,129758143799342),(283,132506923171985),(284,136904768397465),(285,1053936882281431087),(286,7600770207383070752783),(287,1892466),(288,842272097036230702),(291,71031291804385585078034547),(293,63472774930821286742712334),(294,6937178365188563638535128731017271),(295,200),(296,279806791481530298336880934944),(297,1085496716638421136),(299,579418808837617502599097942063),(300,129206509101102),(302,132503030833198),(303,2039922),(304,126453501706273),(305,124806650757288),(306,8671010159969348501551),(307,1085460979356147758),(309,132503030603822),(313,97318255845422),(314,102816485367922),(316,132503030800430),(317,12483190817),(318,74960263824621338479771680),(319,4605615709386669192257265234823796636101754935),(320,59489240974877389944358554225391034390),(326,465521978768795551508016021619),(327,72846488039968137544138784),(328,7674737334260475486223),(329,34155991763778153507840032),(330,716157013214765191),(331,704545),(333,1761394),(334,8892366574258851520558),(335,708172733762614003680923615263),(336,797231703320035375),(337,614090802782898480446601158670),(338,9150643532928690405431),(340,833263249386504239),(341,131950657454192),(342,927828391099752463),(343,968361341395017863),(344,247603725700723652258024210438),(346,166029410197518),(348,16175161551),(349,963870386419859479),(350,106394622638951579467309088),(351,5030631862445306618670890688569376),(352,16643981345),(354,842271545871089778),(355,26296202859673312393682958),(356,124808731189362),(357,102816350888050),(358,819754100241612915),(360,1058463570847686771),(361,237501021814816),(362,8855364983772758269967),(364,851278747340455983),(365,12987327549549998161952),(367,5030498129858783713681421778673696),(368,15235440754),(369,594280739692488665800922292271),(371,12482723873),(372,1058449279075696686),(373,15839207605),(375,1085466478256726062),(376,1099007514245226610),(378,569514684466311547505743290383),(379,1062978718233223214),(384,4464382312055279190038),(385,657603620183785518),(386,1040428282355720238),(388,3793263735438554786575352534868118),(391,11437526309087280939033),(395,846779546095403054),(397,12618117929805699014681),(399,3813556026193075980536481566605326),(401,4464548958985185861649),(402,15200662114420499152913),(403,8338874180054748971122),(404,13097638680886774136866),(405,1117019713663868986),(406,846820507706706249576388157522),(407,911198830801286066893874798640),(411,963883580156223566),(414,932332544376094766),(415,1053955575052918831),(416,614090803521047506708350033967),(419,851283145722650670),(427,132506990731409),(428,1040445326933696657),(430,12987624822859532550176),(432,247606446115881701997610811420),(435,132505043918983),(436,6752224486341106286638),(441,106394622792125094088597536),(442,846779545893888046),(443,842269898751303726),(445,12323352835543146250254),(446,62568847983096473572261935),(449,14161436786),(451,932341891231440942),(452,716157013416009774),(453,1085468126920122414),(454,963881381267652723),(455,70729060223373990318620719),(457,467997858884264295008499187759),(460,8855473096552094556231),(461,8855256894083166822423),(462,134704335839346),(464,1058442679187234862),(465,716157013349023790),(466,6936818037214422122542),(467,1657452763561164847),(468,837736058795597913),(469,70729060223369592003510319),(470,1040428280677720110),(472,70730646913613844368941103),(473,299615645461887276137289482254),(474,932333094467485742),(475,1062978719843835950),(476,7626800098753644282063944331755574),(477,1085496717980688430),(478,16175161561),(479,932341891030196270),(483,1916979),(484,1085460428459401262),(486,14564384921),(488,1085494515199189038),(489,36574175471427284732870712),(491,63472184558449734371762190),(492,124528251687765581783891993),(493,1040445324785672238),(494,136351656902713),(498,72844680538322124657705006),(500,8892051306889826410542),(502,71031291678273249297186862),(503,8486434621845811585070),(505,8486322022506594091054),(508,136351925387379),(510,3579060206902842753046),(514,1117019165787865203),(515,1657386792527724591),(516,15435874337),(517,12987471698275460718624),(526,1945621565987807264),(527,129207783759947),(528,119310904770702),(531,118211057238130),(534,136349106503713),(535,15436898419),(538,103367622153040725921095702),(543,15705006261),(546,10200817688),(547,16711884953),(553,450657930411919904025178538010),(561,34155733468823775514845216),(565,98968060395688),(577,16443531378),(578,8670811988389457387634),(579,15705358563),(581,932344090925940851),(586,581900130225930512271197724686),(587,842273747646120104),(588,98967590625448),(590,111063224967282),(596,106394622747093496196890656),(598,14508844018487257410486286),(599,1085466478256726161),(600,16174948497),(601,56826413437437135541125235),(602,8560329705973458714759),(609,65288783422201560281792648),(610,93469830922286),(612,1932110767105695776),(613,1117021912754921587),(617,1117024664621465768),(618,98967926169768),(635,14027448465),(637,1085496717980688557),(638,96767157788718),(640,932332544376094855),(642,136905036890226),(644,136905372819534),(647,1117022462577901683),(648,34154220687175000105730080),(650,15054083459546891345990),(654,131953543487632),(660,6936818044912748806259),(663,963873134192189555),(665,12483190880),(669,1117010367815245913),(671,15772278926),(672,851280397144834163),(678,115462613713011),(681,842273747041992818),(686,134702725021810),(687,6899902032168378056819),(691,950359589014364275),(693,767597784472799113673240363039),(695,11806974655894640771104),(703,132506922688573),(715,16175161393),(716,11807001703885046210592),(717,14315123789751604543522),(721,15772278799),(722,3449143),(723,34156139337725794039750688),(724,3514655),(731,3449113),(736,3383583),(741,3547423),(742,12987052816778589241376),(745,217710953578554),(751,11031603344631304355874),(756,3481903),(758,3547439),(765,31435871654542306642878486),(767,3547447),(769,1080977165501472815),(776,3547457),(777,3252579),(778,14362820694),(786,65289410679054060817121415),(789,3514703),(793,3383639),(794,3449175),(798,711649014735487006),(802,3023201),(803,1035908187906162790),(806,1080944184179867760),(810,3449191),(817,11142297321521979711530),(821,1116972981198831736),(825,222109201236019),(839,1053957775351300234),(843,238048294338592),(852,16174948559),(861,10551929453568162258958),(875,1445717610041311280),(891,1121528809910419486),(908,450658537199416747288189943862),(913,927821796849270862),(915,102266796138550),(917,80273610948704),(921,23879015370781403396653070),(934,34155991763778151293124625),(935,824246703410593939),(938,8855279415932480438384),(960,15704998003),(982,130870020268305410135810080),(1024,3383655),(1026,132506923434153),(1027,12684796050),(1028,31435871654537908059422734),(1029,1117019159009239136),(1032,106394622792125097779666976),(1034,103366643605651),(1036,2941215),(1037,2066251526631850197006),(1039,3449209),(1040,36574175471422334782791712),(1041,93469629595694),(1043,3383599),(1051,170980568399904),(1052,36573843430029008950460454),(1053,87971601784979),(1054,4464634531776756580384),(1060,3023151),(1061,1441214006924009504),(1062,14206428078128464511811598),(1063,131948912025659),(1064,932333094467477639),(1069,1396182408629731366),(1070,299615645646426784365235789894),(1071,14508844018487257410519054),(1072,132506923630800),(1073,132506923581642),(1074,2213825479221526577166),(1077,129206509445262),(1080,3514721),(1081,2892097),(1083,3481935),(1084,24181431311148993462222862),(1086,130304678641811),(1087,1040449725315760209),(1089,3383607),(1090,36574286156372784414244886),(1092,11843201539279130247199),(1093,2029358041783033077782),(1094,2810167),(1095,195611453197918226425913270294),(1096,2810143),(1100,1292563332980850710),(1101,819735405792378934),(1102,134156593750204),(1106,1117010367546597430),(1108,136351656443961),(1115,102815008735374),(1121,2213825487468333629454),(1124,3383631),(1132,2066251526631850164238),(1133,1466517),(1135,14508844000472858901004302),(1137,4464359791308229099552),(1138,3481969),(1141,1441182670238515217),(1160,16710942806),(1165,2213825487468602064910),(1167,87421577379936),(1169,61056435924611024069853206),(1171,136349642858551),(1172,824246703410585742),(1175,103366643761311),(1177,13208332681418425950255),(1182,129206509420686),(1183,1085497266394235024),(1184,1085497268072161425),(1185,56523849616806753081745422),(1188,132506923581610),(1190,16710811702),(1191,129207784521917),(1192,2040035),(1193,1859767),(1205,123616539322239865447612450),(1213,102816283967647),(1215,129206710821018),(1216,131951059410991),(1219,108211921663782136115421254),(1223,1360130521329647633),(1224,1058449279075737739),(1227,1441218405239021600),(1229,8670987641968527491206),(1230,436897546393485344),(1235,2066283061725987340310),(1236,6715263390866586460175),(1241,16926990841650492131688462),(1251,72846488431799447536992288),(1257,26296202859679909463449626),(1259,13577312604388730871887),(1264,1396146123604959254),(1270,114363102478471),(1271,113262180851790),(1272,34156139369260888311283782),(1275,13577312604388260962351),(1277,10551929453568162258970),(1280,1058448728715944075),(1285,11437373169657520209951),(1287,4464580488581496635424),(1288,129206576603278),(1290,66526963531801),(1291,100949475365906288218857546),(1294,11806425144171730042905),(1296,13577312603837364265008),(1306,436897546393485341),(1310,14905419600110645796898),(1318,130568453148416927244681254),(1323,176478126538784),(1324,436897546393550880),(1325,115462278439071),(1333,1117025214511390934),(1336,102816485294234),(1338,819754099772031030),(1343,87421443268750),(1349,1080950775276232734),(1351,12214255649),(1359,7637771781922016583734),(1363,13245271208861257801798),(1368,103366643679391),(1370,87421241942158),(1371,118208171499662),(1372,98416425255046),(1373,118208238706835),(1377,131955220938833),(1381,129207784562858),(1382,129206173147179),(1383,2213825487468602114080),(1385,1657452763561164848),(1386,4169234402477342982158),(1387,6973085458485666381838),(1390,1035927976296177703),(1394,927828394320977935),(1395,12322888959833724805134),(1397,12617969311018801094687),(1399,26296202859679909463449614),(1400,12322934001327489499150),(1402,132506923581595),(1408,247724370334834713),(1409,810742502202261534),(1412,111063292403859),(1414,12618009843414642122777),(1416,87421443252359),(1440,1099010266178748588),(1445,1585329197751590944),(1448,8892141388778314014750),(1450,136905036882101),(1451,255041945181199821217651351566),(1453,10201341985),(1454,9150548930945954291766),(1455,74959009283906837427200087),(1456,136349643120727),(1457,136353804386393),(1469,8855364996965891448886),(1470,13624508557),(1471,7600878300365559554063),(1479,108202698242195238399959087),(1481,1085496713618268303),(1483,824246703410593945),(1496,13872496542763753201720),(1498,129206710657163),(1505,1932106369059119136),(1507,8486430102296889712670),(1508,102816485359770),(1509,2213861516815712436238),(1513,927840490828922958),(1514,8486430115490425069607),(1521,9150620988537844391975),(1523,12322780866295170981919),(1524,100949106358957323512569887),(1529,1441214007192444960),(1530,129205167022126),(1533,23878056036510077672480790),(1535,252227419736555537),(1537,34154183771167204275593238),(1551,129206576603271),(1556,96768164479022),(1558,792727003308638254),(1565,4169216388078565064718),(1567,62871559003796005113151628),(1568,108202661326189092844003375),(1569,842268248410013742),(1573,1585333595798167584),(1575,3210003715043029680153),(1579,10551893420373096783894),(1588,1445717609303105568),(1591,1116992772810154000),(1592,96723215973965194959642656),(1594,130305953980587),(1597,16174784688),(1599,1085496718316085393),(1600,1657386792527921199),(1603,4169450602749730611232),(1606,6973639401789924311054),(1607,4169401053256681381920),(1610,1441182670641168413),(1612,4464548962834349219872),(1615,29319661111355401872654367),(1622,235851754438688),(1623,1085481323140030609),(1625,9664471073),(1627,13872496536165609562167),(1629,1117005969499996217),(1634,13825064993),(1643,136355146842232),(1644,128655343992862),(1645,128655344189494),(1647,1058457524204880006),(1653,128658297012326),(1655,1058470170803527819),(1659,8855401009271242760281),(1661,87971601719435),(1662,824246703410520199),(1665,111613048217770),(1668,824252750724522122),(1671,64684246680382504472526987),(1678,102264246001680),(1680,102264782872600),(1688,842273747645841542),(1690,8486466127797655748697),(1695,131953878524016),(1697,1117024663345430617),(1698,136351925076083),(1700,1058472919917772935),(1701,1117010367815032890),(1703,15704997984),(1704,100949475365906288218857486),(1706,39881505204134218898388170430679998496),(1707,1360149213027319846),(1713,842260551761551505),(1717,113259361976353),(1720,255044967790932805512935850016),(1721,10604445729),(1723,6936818045460759527558),(1726,1294369),(1728,16926990787607296603275286),(1730,132506923376816),(1731,8855364983771751915550),(1733,1441214007192518703),(1734,11807033199947459985440),(1742,8855473083357954695207),(1743,16107044897),(1745,1638588),(1746,1121528814205796521),(1750,8560262142083443318919),(1751,4665484102188652763256395961466894),(1774,1085462078800461854),(1775,70730646913613845308473515),(1780,72846340893923491622494343),(1781,1058448727910498350),(1782,34155069241904340769439775),(1783,4169211884478937686041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7c06b888d0499 0x37441c8ac31622 0xea414d8017070a 0x1cd43c183150c9a) (w 0xbcc6ce87df008a 0x326400b40d78f4a 0x57c1ea8427109e 0xa9408b878301ae)) (q (w 0x2440d08141062a 0x26c3e140d785e6 0x50418a80d70f7e 0xcd442d409b8122) (w 0x17fc3ba8d8b01af 0x20e434183850c22 0xc5425c81d9196e 0xa5c2048d9f08aa))) (q (q (w 0x45e0d080910136 0x2a9c228845900e9 0x20e4085811300fe 0xe142fd8809171e) (w 0x2b743cd880b0516 0x1ca43dd87bf0f86 0x26c14b8315022e 0x1d604881a105e6)) (q (w 0x1ea43c387ad023d 0xb043f6828b0fc6 0x68404880750f8e 0x2460a0805100eb) (w 0x26e22a828f0b99 0x22740c688070c49 0x120c1e4811d049e 0xf1453f88630e56)))) (q (q (q (w 0x29ac57383e100e2 0x42e14d8017070a 0x4d425b864f130d 0xfd41fd8861138e) (w 0xe1418d86c70216 0x1eec3df879b0d4a 0x18cc40088710136 0x55c303860f1192)) (q (w 0x136404883150b32 0xa6c00b81dd09f2 0xbcc0a082a500ea 0x11141f48cb28217) (w 0x3d2089c181033e 0x1d427c810b0246 0xbb4312824e8217 0x474006806905d6))) (q (q (w 0x2d8405980a10792 0x48c359840301ba 0x1f8c08980510f52 0x42c3c387c70e7a) (w 0x77414d801714d6 0x72c0a082a505e6 0xa6a034c07509f2 0x31043cd40b38282)) (q (w 0x2cc00b809b0f7e 0x183c40088710122 0xbcc2cc83150c0e 0x1a4107848109f2) (w 0x196c62040b380ea 0xa6c14180170f5a 0x1f8c02887a902d6 0x50417980b30f0e))))) (q (q (q (q (w 0x1d4034820f0902 0x25c0a183f08167 0x15fc2b9410b8826 0x2004308867906d6) (w 0xa0c6628c410cb6 0x10240b58315052e 0x83c240829708aa 0x17fc06b836a8227)) (q (w 0x5ac32d82830c22 0x1efc56e879b1882 0xc5404881130ef2 0x1a4107848105e6) (w 0xb04059829700ea 0x184452640698166 0x5a03ac4b91096 0x1c404640918536))) (q (q (w 0x544046c53f12fe 0x9ac04c40b393f6 0x35e22782068133 0x1bea034c04700d1) (w 0x1a42c2818904b2 0x5c07e803c8227 0x15841d18b631a42 0xeb4181815d0462)) (q (w 0xa6468e80950742 0x1bec63483710506 0x1e1c07187830eea 0x44c2c281890ef2) (w 0x44e13d82f300d2 0x5c08bc8730135 0x45e08b85988237 0x13e42cc85610235)))) (q (q (q (w 0x1de43c380e305e6 0x44c08dc06905e6 0x5a089c27b0b0a 0x312c1e7847f10fe) (w 0x1de463487750656 0x47e30788710f0e 0x212a091c1050259 0xbcc0718783023e)) (q (w 0xb9c2c280690226 0x161408d41138b0a 0x4e2089c27b0226 0x44c11f411b8346) (w 0xcf2034c04700d2 0x13d40f1411382b6 0x4d604a80f4823f 0x5b209cc0690f01))) (q (q (w 0x173414181d3077e 0x17fc438837110b6 0x32dc34186810c22 0xa6c09080170d3a) (w 0x1e0c09c8ceb0972 0x1a401a82b319ae 0x8fc02382f301c6 0x1dfa090c1390ef2)) (q (w 0x1e0c09082df047e 0x31a45f941218272 0x141427a8c868283 0x4820a0c14106aa) (w 0x49a090c2e7008e 0xa6c02c8a0f06b6 0x161c18a81af0176 0x4e4090806919ae)))))) (q (q (q (q (q (w 0x1660238139047e 0x2ee034801919b1 0xfcc0ef84730711 0x88404c8ddf0352) (w 0x72c03482f3014e 0x25ac2ba405980b2 0x18cc40f83710a2a 0x19041af82dd0c22)) (q (w 0x326413e86490c7e 0x1643ba838506ba 0x1de43bf8d4b0dba 0x1c6c3bd878701c6) (w 0x2ec14d8017047e 0x326202cc2f30272 0x1a46a7812706b6 0x16466b82f3002e))) (q (q (w 0x4ec09c829b00d2 0x13242fe405980d2 0xa6c0ec801710b6 0x353c02c82f319d6) (w 0x1a401a82b30f02 0x1a43c0823e80b3 0x1660348cd700b2 0x16602c80690275)) (q (w 0x1a610e82850cc5 0x30a02cc04700b1 0x2c437c40998162 0x16404c801900b2) (w 0x2ee02c8cda8133 0x262071c0590e4d 0x44c1814099808e 0x44e053805d06d2)))) (q (q (q (w 0x1a6a090c1ff0df1 0x1d8c03b88a50e9a 0x1dc425c8a8f0132 0x1da407180590536) (w 0x2ec05880590eda 0x1c9c02840778162 0x2c403b805919b6 0x264071826480ef)) (q (w 0x2c405d80b100ee 0xd640544077808e 0x1741e7824f10d6 0x2a62ac81208133) (w 0x1be205dc05907f2 0x2ec02c80190416 0x1dfa054c0590152 0x14ec4f781850ac6))) (q (q (w 0x185403b8d450b0a 0x11c69f80e30aca 0x2b453f40bb8a66 0x49e05d829a8243) (w 0x82c05480590185 0x50445240c38176 0x1d7c5bd876901ba 0x1dc02c875b0e2e)) (q (w 0x49c30a80c30176 0x37605d820a8187 0x30e05d823f0186 0x16406180dd0ed9) (w 0x30c10587628187 0x5f405dc0bb00b2 0x1641058a8e8187 0x82a061c0bb0186))))) (q (q (q (q (w 0x60467e80630a66 0x16405d8a8f0186 0x4d414583b281bb 0x984561892900e2) (w 0x1dc6b5819b085a 0x2ec54782970302 0x158c06180dd00b2 0x30e02c80bb151e)) (q (w 0x60467e8cfb0c99 0x2a3c00c870d008a 0x1bb200cc0590176 0x2ec00c86af032a) (w 0x285c38140198186 0x11c00c40bb97d2 0x342455a81b48033 0x38c10182670742))) (q (q (w 0x9ac05480951852 0x5fa04ac7810032 0x94c1398d0908e6 0x13e443189490466) (w 0x1de00c80a900ee 0x1da054c1190e55 0x1e0404a80e3085e 0x10bc107801880ef)) (q (w 0x38a03bc78100ee 0x28d203bc0770ac6 0x229466d816b0506 0xd6c3b180190536) (w 0x1dc02c875b0db6 0x6403b820a8033 0x11e1998019808e 0x141c2a385450419)))) (q (q (q (w 0x207c4728bb1065e 0x15bc25c860b0c1a 0x1ea4390879d0f36 0xedc27a8cbb0f4a) (w 0x2bc202cc019085e 0xe144648017004a 0x12e44eb89f10cce 0xa0c012881a80ef)) (q (w 0x4940a88377002e 0xbc38680e70abe 0xbe00c8bf50eda 0xf8c5d8854503ed) (w 0x1704464881f02d2 0x5c303860b004a 0x1b9445481250ade 0x1d8c38187bb0e52))) (q (q (w 0x1de00c8d7d00ee 0x19bc3dc85cb053d 0xa0c125850b004a 0x1f1c1bb84750802) (w 0x1dc3b880370e22 0xf141e7802f00b2 0x35f41db84f509e6 0x16600c8bf5085e)) (q (w 0x1de18a8c690add 0x1da43f187a10f7e 0xf3c6be802f00b2 0x645fa842f09e6) (w 0x6ec05281b8805f 0xfbc1e781df093a 0x1e6202cc01917ea 0x1d7c37f81250536))))))) (q (q (q (q (q (q (w 0x16600c80591976 0x24642e83850121 0x1c3407381250f69 0x25600c876d0536) (w 0xa6c00b84551ae1 0x100427a82f7078a 0x5a048c0190122 0x1c0c454829b024a)) (q (w 0xa7a061c0190ec6 0x74c00b83850116 0x1c4400d88230536 0x2545fa80910ee2) (w 0x1dc3f1401b8032 0x254061801b0ed2 0x35f430981d100b2 0x6401784d90ba6))) (q (q (w 0x15c0c9401b808e 0x1004067402f8032 0xa0c01787bf0f42 0x88c1e283cf00e2) (w 0x12c27984f51bd6 0x64c5fa842f076e 0x6c10580190036 0x64239855e8037)) (q (w 0xedc279801910fa 0x97c00c8bf5085e 0x6e00d85590036 0x62017c2c30031) (w 0xd8c00c405984ea 0x22e115801880ef 0x62048c2350031 0xb1400c409597ea)))) (q (q (q (w 0x33e0b280188187 0x6206ec1630031 0xd2400c40e382c2 0x4961a580188233) (w 0x62093c34f0031 0xd3400c413586a2 0x4ee1a980188273 0x620a0c2250031)) (q (w 0xb2c00c4143845e 0x56e1a1801882af 0x620aec2290031 0x11c38c415f86ca) (w 0x58e242801882c3 0x620b2c49d0031 0xc5c00c4169925e 0x5ce259801882db))) (q (q (w 0x620bec4cb0031 0x2d5400c41899886 0x65624b8018831b 0x620cdcbb50031) (w 0x2c2400c41a1902a 0x13e023804e835f 0x620e7cbc90031 0xddc00c41d386ea)) (q (w 0x7d6023836083c7 0x6206fc04701bd 0x14bc00c41f79a06 0x80e1c7801883ff) (w 0x62103c3930031 0x35dc00c420d9ac6 0x8761d28018841f 0x62110c7550031))))) (q (q (q (q (w 0x33bc00c42258756 0x8ae2a980188453 0x62117c5290031 0x280400c423185d2) (w 0x2de05b80188467 0x6211ac2410031 0x45400c42419562 0x64e0c98018822b)) (q (w 0x62126c55d0031 0xeec00c4253876e 0x98619f801884b3 0x62123c2470031) (w 0x264400c41e183c2 0x99e52d801884cb 0x62035c06b0031 0xd1c00c40418082))) (q (q (w 0x9ce1f2801884d7 0x6213ac55f0031 0x13ec00c41bb8376 0x9ee4a1801884ef) (w 0x6206ac04701a9 0x70c00c427d864e 0xa3e21f80188387 0x6214bc2f10031)) (q (w 0xc2400c429987da 0x2d605a8018853f 0x620cec19d0031 0x29c400c4037806e) (w 0x1960328018854b 0x62160c97b0031 0xdf400c4215842a 0xb1618f80188587)))) (q (q (q (w 0x620e4c0470391 0x2bc00c429d853a 0x5660ac8018815f 0x62025c04b0031) (w 0x22dc00c42cb9a62 0xb6016801885bf 0x13200cc28d0031 0x11c07f404d808e)) (q (w 0x3fe262800c808f 0x4da146c01b0005 0xe54019842101ca 0x844109824f034e) (w 0xe1c116829b00be 0xa3c0da8499014a 0x504146801b016a 0xe745a040e58286))) (q (q (w 0xd408c815b0d1e 0xa340a180e50282 0x57c0fb40e58036 0x30c05281df01fe) (w 0xa3400d828f006a 0xa6a052c05d01ca 0x18fc15e40ff851a 0x27ec4e985c101ce)) (q (w 0x12e41c28250826f 0x1da43af876b114a 0x50600b876d0ee2 0x361c065845507a5) (w 0x77e38687090e22 0xdc09383550601 0x77c09b811102a2 0x5c01a82b30282)))))) (q (q (q (q (q (w 0xd540a88126806f 0x22a4088830108a6 0xdc3b187030f8e 0x97c00b80350566) (w 0x394146801b01fe 0x6c0758d7d014a 0xde13c83868037 0x1c443f181450f51)) (q (w 0x5c19688a508aa 0x39604a8034814b 0x7b207fc0950005 0x3fc061821d006e) (w 0x50c072811902b6 0x96201bc01b012a 0x2522072c01b085e 0x9ac13c806b80d6))) (q (q (w 0x8a209bc1250276 0xa6466f819b05c2 0x11ac1118c2d045a 0x4dc02c815705de) (w 0xdc00d829d01ca 0x5b209bc00301cb 0xd402c82ef18f6 0x6c01b80e5026e)) (q (w 0x9cc217804a806f 0x12e04a80b70456 0x9740ca806b0249 0x2541c5804b03c6) (w 0xdc00d804b81d6 0xde054866a8037 0x74a035c1190069 0x1012007c00f02be)))) (q (q (q (w 0xb2054c01b015e 0x2860ee82990142 0x13f41c4805f0351 0x9f402c80c3001a) (w 0xed419e818902ee 0x28424380a700ba 0x3600d80a901c6 0xa3c1c182350d1d)) (q (w 0x38c05080e3006a 0x36006801b0152 0x247a053c0d50635 0x58c14c40a9842a) (w 0x18c3df80eb00ae 0x38c089804b0326 0x36006801b0082 0x8c4217859104a5))) (q (q (w 0x6e00d80e30142 0x6e00d80f90019 0x6a020cd0902fd 0x73a006c00d0ab2) (w 0xee43b6401b80b2 0x15e05b80348097 0x1fb202cc083030d 0x1d8a031c76d132e)) (q (w 0x3fc11f40838ad6 0x122c05540a1801a 0x34007830500be 0x28413a82a5005a) (w 0x11aa007c00300ae 0x8fa016c1c3054a 0xdb2007c00d001e 0xb409d40579112))))) (q (q (q (q (w 0x17e18a82c6805b 0x1ae04a806b001d 0x37406781b90375 0x3c00683db079e) (w 0x3a400b409580d6 0x6dc092856106aa 0x19ac11e889b0c7a 0x33c06e806b001a)) (q (w 0x3a438140ab801e 0x192456185cd0ec6 0x15841aa80170d2e 0x78c141851d045e) (w 0x194038819d001e 0x3403581ef1046 0x19600180950156 0x252427c811504c5))) (q (q (w 0xf4400781e304ba 0xc006806b00ca 0x158c006823f1afa 0x3e0068555001a) (w 0x3405081c302b1 0x158c006823f001e 0x9456a400d801a 0x294041400f880a)) (q (w 0x19600b85a50c6a 0xd546be800f0019 0x94138400f8436 0x181c02b8827002e) (w 0x1db46ce806301ce 0xd546be800f0e1a 0x143a007c21b001a 0x159c0d7897f18ea)))) (q (q (q (w 0xc0078139059a 0x9b433182f4801f 0xa8a035c28b1aae 0xc5409a80870ace) (w 0x2fcc42583551976 0x2b2c03588270c0e 0x19bc03e4083885e 0x2dfc0fe8ded1236)) (q (w 0x1d943b487710ebe 0x2b2c26c80830e2e 0x732041c28b085e 0x1be438880db03b2) (w 0x3414580830e12 0x181c0314083801e 0x9c400c882706aa 0x20c6ce804505aa))) (q (q (w 0x10bc007800d1596 0x76463487be80c7 0xc544258c3b17aa 0xd541174083801a) (w 0x2b2c0418be31186 0x256006828b085e 0x5c65d8c9f0f35 0x2540128269010e)) (q (w 0x18c217800f1596 0x1d8a04ac00d0516 0x19bc050c50d16f6 0x1dc45bf801d0972) (w 0x2b2c04a87650ed2 0x18c0d6842f001e 0x1d2031c00d0516 0x1be438880db03b2)))))))) (q (q (q (q (q (q (q (w 0x18e00680630e12 0x3c031804504e9 0x6ca007cd7d0006 0x13a00cc01901a2) (w 0x5a027c2450bbe 0x213408880638aae 0x3bc23486c280eb 0x1aec03880870a7e)) (q (w 0x16a41278557002e 0x7643318def0bd6 0x1b2a04ac00d0516 0x1c40a4824f042e) (w 0x2ae001854d0a7e 0xd7c0a9815500b1 0x16a448d885f061a 0x17ac0438ded0dd2))) (q (q (w 0x1f24055806b0f42 0x12640fd80950e5a 0xc007821b0116 0x78202cc00d0516) (w 0x34461809586aa 0x21c08680ee8157 0x341458def0156 0x44404a88648157)) (q (w 0x2f540ec80871222 0x10bc02c8acb0156 0x341458003001e 0x14fc038827a80b3) (w 0x256001800d0916 0x6f400b810f027d 0x55406c835f0aae 0x217c25686db05ae)))) (q (q (q (w 0x1d7c5bf8ded1236 0x22c53a81fb012a 0xa2c001800f0436 0x1643b28717001a) (w 0x2ae1aa8126812b 0x18b44a68d510ec5 0x2b2c3af8b7f03fa 0x1c5c3b28769012a)) (q (w 0xc007842f00b2 0x2ea02cc00d0516 0x25fc23b86ff078a 0x1adc2ab8217002e) (w 0x18ac3038a1d049e 0x198c58185eb104e 0xc007821b0116 0x16437c87090516))) (q (q (w 0x2ac4614095801a 0x1c0a057c00d0516 0x198c2f588711696 0x24ca05bc00d0516) (w 0x1444303852b1002 0x72205dc1d91096 0x62068c2490bbe 0x169c33783550bda)) (q (w 0x1c0c6c380d1080e 0x2dc05d830d0622 0x1fc0428017178e 0x2b2c37f80af004a) (w 0x1c2437c81d9012a 0xa2c02c86f30e0a 0x3421780030b06 0xf3c2ab838c8033))))) (q (q (q (q (w 0x16416a807480b3 0x1db4386800f0436 0x6400680451b3a 0xc00c804504ea) (w 0xadc18682f8801f 0x3e6be800e8033 0x5ac10d81a50a1d 0x10bc006894909f2)) (q (w 0x101203ac00300b3 0x1d603a8085804a 0x36141fa828310f1 0x86c24c8da5078a) (w 0x13e42848863049e 0x25613b800d1292 0x21c28440af8006 0xc0068075015e))) (q (q (w 0x21402c4075885e 0xc13b80750dee 0x3e6be842f001e 0x320436584b70471) (w 0x13d4569858080eb 0x1f43b8818d0a9e 0x21618587650e2e 0x73a04fc107013d)) (q (w 0x2be03b889d05ca 0x3140a4866f00e9 0x1f24006818d09ea 0x2b2c04140758fbe) (w 0x181c413826d0436 0x1d43f183151096 0x1e8203ac7df001a 0x3403880870a7e)))) (q (q (q (w 0x2dc0578074816f 0xa2c3ef40758e12 0x3403a828302d6 0x2de057800280eb) (w 0xe4424a83f507d5 0x7c445440db879e 0x1cf43f680db1976 0xdc418a85570fb2)) (q (w 0x4443038017049e 0x76413788df104e 0x3ba06dc003001a 0x1e6c64f8cbb088e) (w 0x5c3d28def0d86 0x1c401280870a7e 0x764001842f01b6 0x13d41d340db801a))) (q (q (w 0x32c35b818d0472 0x181c3338c3b143a 0x340ec826f104e 0x321c38140e58e1a) (w 0x2ec065818d09ea 0x14fc00b86ff178e 0x1c340728071004a 0x1d400680b701b6)) (q (w 0x2de217800f0006 0xb1206dc16b0005 0x342ab80170222 0x7c0da40e580ee) (w 0xf0a00fcacb019a 0x19341cb80330182 0x119402181470092 0x223c36780fd03ca)))))) (q (q (q (q (q (w 0x93c00f87a50202 0x1fb4073805f002e 0x1142cd80e509a6 0xa1c14287350fa2) (w 0x71c0f982cf0516 0x344c0807503b2 0x21c29f8602803f 0xc06d801f00e2)) (q (w 0xa0c006842f001e 0x5ac545401f816e 0x3405b8283003e 0xd7c0d8401f8006) (w 0x12b436d80d902aa 0x2b2c10d885f1236 0x27dc3b140438eca 0x282024c18d09ea))) (q (q (w 0x1d7c02487710972 0x21461d40498eda 0x19bc02480431186 0x1db43b282cf018a) (w 0x1c429f8b7e8087 0x10c0064049801a 0xa2c05c85830006 0x1be4057876d0092)) (q (w 0x10bc001801f0ed2 0x3e6be800d001e 0x63a00fc2810879 0x54442f89810126) (w 0x6d410d83cf10c6 0x3406780dd1596 0x13b2024c42f0b46 0x20c186835f023e)))) (q (q (q (w 0x212c5f9828b0436 0x343ef86e900d6 0x181c2e385e911ca 0xa2c1cc405f8b82) (w 0x5d4137852d087a 0x34079805f03b2 0x4442178af50092 0x171c2f485c50c6a)) (q (w 0x3c0a8801713f6 0x6404f81b280d7 0x1c845f9828b027a 0x20416a8bd50f3a) (w 0x17a4303806b010e 0x17142e385c10b4a 0x544006801713f6 0x10bc0078af50092))) (q (q (w 0x3f41e6844a8033 0x39c0808d810d9e 0x2f9c1c0828b001a 0xf1423a85570c06) (w 0x9bc138821b09e6 0x21dc15a805f03b2 0x940b885c70bd2 0x1240a8800d0032)) (q (w 0x66217800f15ea 0x4f46ab804f17e5 0x212428540498516 0x86c1fa84f50cc6) (w 0xf3c5658c1f09d6 0x18c6a88702809f 0x30ec2f580cb0c56 0x13c37f81d904de))))) (q (q (q (q (w 0x1b5a02fc00d0516 0xa2c6ab804901a2 0x1ac5e185ea80d7 0xc4418687031b0e) (w 0x1fc00b8bc70176 0x13c37f805f004a 0x2bd431e870d0516 0x1c240ec80dd019e)) (q (w 0x3400c86f30e0a 0x6626c800f085e 0x9ea027c42f15e9 0x13642178043059a) (w 0x1db414587690172 0x13dc5084043801a 0x10c0388b7f1352 0x6437c804f01ba))) (q (q (w 0x6aa007c00f001a 0x3c0014019835a 0x1c0404d8702801f 0x183c43884f90ac2) (w 0x32c0e58ddd0b32 0x3c00181cb0dee 0x1c0c6c385cc8087 0x183c43885610e02)) (q (w 0x1c3406587111096 0x1554006800f0086 0x2b34203404f801e 0x183441388e504da) (w 0x32a02fc28b0c0e 0x1a5402f88eb0aaa 0x307c49e83f50126 0x13c1e78099073e)))) (q (q (q (w 0x1c340078003001a 0x352404c40438086 0x10c038804f00bf 0x10e0078003001a) (w 0x8ba027c59711b1 0x219410d8355022a 0x17a40b5828304da 0x5c08886bb0b8e)) (q (w 0x1ae27c800d0ac2 0x1d61ea809109dd 0xc021806b001d 0x1dc63f8bd280d7) (w 0x21c57289411b46 0x10c007800d00d6 0x1ae00184f90396 0x38203bc561001d))) (q (q (w 0x1fb42b9857108b2 0x23644258525056e 0x171440f811115de 0x1fe35d85c10c0e) (w 0x12b412281990f8d 0x39c18a828b17e6 0x1704303807f1976 0x5c08886bb01e6)) (q (w 0x10c007849b00ee 0x1e6a040c00d00d6 0x182c088812d08aa 0x32ec0128371002e) (w 0x20404386030f52 0x1ae006806b0086 0x1ac040c555001d 0x20e038805e80d7))))))) (q (q (q (q (q (q (w 0x8401581a70299 0xc2c49380270126 0x126c03f809900be 0x17a400c808100d6) (w 0x5c02186bb0b8e 0x34007800300ee 0x3c001800d0106 0xc03582b900d6)) (q (w 0x5c0f587628057 0xa2c00e86490ac2 0x1dc43b287170eda 0xb6c00b4043801a) (w 0xa0c00e86490ee2 0x2dfc021856102d6 0x1d9438b86f9001a 0xac040800f0006))) (q (q (w 0x7432482da8087 0x1c5c37c800d0516 0x5c04087710eca 0x76015800f0ac2) (w 0xc00e82b90ed9 0x10c041802b0086 0x3e007800d0006 0xc3c22d83190381)) (q (w 0xae2b1800e803b 0x49a021c565001d 0x24406780750b22 0x1ae2ac800e80bf) (w 0x125203ac4550309 0x21c200824b08de 0x2f9c20f8c8080ef 0x3141c2862d0cde)))) (q (q (q (w 0x202c3df87bb0f56 0xa2c217808700ee 0x19141b94077801a 0x10743088bf300fa) (w 0x1ea43cc84551042 0x1e843ce87210f36 0x1de26c800d00ee 0x325203ec6490265)) (q (w 0x28f40fe407f863a 0x4240aa813f00fe 0x18442e58c5702e2 0x1bb4155801300fa) (w 0xb543d287ed0f6a 0x17c03b87d10e6a 0x1ac021802b001a 0x156403a87108087))) (q (q (w 0x1c2400785650e02 0x10c38686ff0056 0x10e00180430e06 0xd5440281950271) (w 0xa0c43c891b07ea 0x2bd40b583c50436 0x9dc00688631292 0x315c448843480eb)) (q (w 0x10bc043807480ef 0x6540e7407d801a 0x2b5a041cbd30103 0x71c153850f15ca) (w 0x5ac10d82830106 0x1f44a48af509f2 0x1ac021800f04ee 0xc006802b085e))))) (q (q (q (q (w 0xa9c0408b5080d7 0x2bd403a816b15ca 0x3403586ff001e 0x10c015842f04ee) (w 0x35f400780b10006 0xae0da8274801f 0x2b2021c55900c5 0x18e0bd8179004e)) (q (w 0x340bd80890405 0x68c0448d0e80d7 0x1d6006806b0406 0x183c56e8bc317a9) (w 0x86c03ec36f159e 0x2ae40d082c106aa 0x4e2040c00d0516 0x2f52041c2c1191a))) (q (q (w 0xc2c042cadd191e 0xd5426882191186 0xb6145822f005a 0x164c268857b0431) (w 0x22c16c8c750932 0x91c2b38267005a 0x20c017828b0106 0x5e403880bd017e)) (q (w 0x93c145808102fe 0x340fc802b008a 0xb600782470aaa 0x2962017c28b00f9) (w 0x1b3c3b68cf70626 0x4e41aa802f0f86 0x86c63a818d059a 0x1c5888275071a)))) (q (q (q (w 0x10cc007800d005a 0xc07185550086 0x29fc0d4402d801e 0x3c03180ad0056) (w 0x134424c402f801a 0x634127817f1b5a 0x6a463a811d088e 0x1c13a808b071a)) (q (w 0x341238063005e 0x10c2198003001e 0x3c071802d0832 0x46c0bd402d8ab2) (w 0x5fa021c08902fe 0x34056802b0256 0x20a03ec00f048e 0xec2040c0f700e2))) (q (q (w 0xac13a824702ba 0xb4007800d0aae 0x253c16140898aaa 0x2b2c076808b079e) (w 0x3c00680890006 0x2262aa842f005a 0x24e28081770a99 0x38c016800f0112)) (q (w 0xb601680b1001e 0x644021820d0055 0x5ec013808f01ea 0x226007818102f2) (w 0xa2c1898add1795 0x11441d8445033e 0x90401583550aaa 0x2a3c047800d03fe)))))) (q (q (q (q (q (w 0x5e40bd802700e2 0x1564016800f0302 0xa016c00f01c6 0x266007802b048e) (w 0x1c41ee80851875 0x2aec55b807d0346 0x3c00682610ac2 0x1d7c40f827e80fb)) (q (w 0x118c303860b0f52 0xa2c5b083dd1b1a 0x2c1068120810b 0x1d8c09186c68137) (w 0x3634042860b0f8e 0x114016828b16c2 0x27e006800f0136 0x11404f807d002d))) (q (q (w 0x52a03ec02d0132 0xf342a088db02e6 0x5e404180210352 0x4c4157802502fe) (w 0x27e003800f001a 0x209c3d483250d41 0x5fc038826d10f2 0x214588811d1586)) (q (w 0x2d8409640858516 0x1a940bf8b1101fa 0x209c136898f00e2 0x1d8c42586070c16) (w 0x2143cd87c71152 0x27c00b838d078a 0x86c016800d0516 0x3c03e800704ea)))) (q (q (q (w 0xabc4c0809e810b 0x27e007807d001a 0x1fb41cd803d0d9d 0x2b0c01f8878807b) (w 0xf1401e8b111302 0x27c00b838d1a86 0x2143d287c301ce 0x1c00682750436)) (q (w 0xf6007802d00fa 0xc2a680810a7d 0x114145800f001a 0xf4006805d0056) (w 0x38c007803d0126 0xb2c041403d801e 0x3c006802500be 0x1c402040258006))) (q (q (w 0xb4416580830582 0xc007800d004a 0x11402f864c804b 0x3400180250516) (w 0x11543cc4025807a 0x19241f1847f0f52 0x86c0b4403f8c5a 0x17b45f9826d06aa)) (q (w 0xfc1bd40418c22 0xe341e280410c5a 0x1c428080070aca 0x2b0c4c0812f02fe) (w 0xfe0978501052a 0x15946a180c70719 0x1e945618071000e 0x5fc14a803f0f86))))) (q (q (q (q (w 0x34012812f0a02 0x9601e802d001e 0x92016c563006d 0x222012c00f01c6) (w 0xde007802501c6 0xdc0c08b970321 0x96012800f01c6 0xde5ea89e10d85)) (q (w 0x8dc0e782a709a9 0x2c0078ab90582 0x5fc5c98178807b 0x3c0068261007a) (w 0x2e012800b005e 0x12c40c6880509a9 0xbe11b84f91292 0xaa005c00b0131))) (q (q (w 0x18a015c00f048e 0x2544006802f0352 0x3c0058025000a 0x1c40e38094800b) (w 0x47449f817f0542 0xe3427380051622 0x1c13a808b001a 0x944a885570016)) (q (w 0x71c1504005801e 0x342b0816b00b2 0xabc007817f00e2 0x1c13a808b0262) (w 0x7a425a402f801e 0x14c1508513082e 0x340b5840506ae 0x139c274808b004a)))) (q (q (q (w 0xbc0038275071a 0xc00280250016 0x2012005c565000b 0x5fc0d484990182) (w 0x26c160820704aa 0xb2c107874f0252 0xb62ac800d005a 0x13b414f82a90985)) (q (w 0x5f40b581a912a6 0x156400684f9077a 0xa40078179004a 0x4bc14a817f0042) (w 0x2c168802d000e 0x160028025001e 0x3c016856505a1 0x140014007804a))) (q (q (w 0x1415c8024800b 0xe1400f40058006 0x3c07180048017 0xac04d8190800b) (w 0x5ec013800d000e 0x3c002818102f2 0xe00780e30006 0x6040bd809701e9)) (q (w 0x64458880a8800f 0x14001800701ea 0x6d409d4003801e 0x3e001825e800b) (w 0x36bc3b1821f0d79 0xc105401f9366 0x96001829a8043 0xb1a013c003047d))))))))) (q (q (q (q (q (q (q (w 0x1c3416a876d1b3a 0xf741a082bf08c6 0x5c5b1823f1ae6 0x3c001800d004a) (w 0xae043804e8053 0x2f1c38880d51619 0xb635b87030df2 0x1a843d484b1138d)) (q (w 0x9c0168bff0056 0x9400b82bb16c6 0x346b9802909f2 0xa600783dd0006) (w 0xae5af8d550cd5 0xa6001820b0051 0xbe36183130ebd 0x34189800b0d95))) (q (q (w 0x2e32a86350b4a 0x1d8c35e821f0ed1 0x3462b85c50016 0xf1c601400b87ba) (w 0x4159801e807b 0x5c00680870016 0x1ec00a400b8576 0xdc16385fd1106)) (q (w 0x1d7c5ea802f066e 0x2c3ce87210d86 0x9c01280170576 0x2e6b98029001a) (w 0x72c37b823f0059 0x5c15d803d0e1a 0x2c35b86f9004a 0x3401480031ae6)))) (q (q (q (w 0x2042005c02901d6 0x56425860f10e2 0x1b3c1cc80a70fd9 0xd0400180150eda) (w 0x8fc1a08b5b001a 0x3c1ee8025002e 0xc3a00ac00d0006 0x1b1c3b187c715ba)) (q (w 0xd54303899d1106 0x644141889d1b1a 0xc006816b049a 0x940138b63002e) (w 0x2c0718015001e 0x5a4033823a803f 0x414627892306aa 0x415980e3001a))) (q (q (w 0x76441b82f88053 0xacc00680290d96 0xe1405340298002 0x1b1c3cd87c70f7e) (w 0x5c0e580030052 0x7c0c8802716c6 0x5400783dd004a 0x8c12b40298016)) (q (w 0x10c03a84b105be 0x9040b481a902ce 0x1d8c3b88a1506aa 0x38c13080290d7a) (w 0x7c006800f002a 0x2e010800b004a 0x212c38680730fd9 0xaec00b834114ae))))) (q (q (q (q (w 0x3400783dd16c6 0x2c01380030416 0x76c3394015804a 0x10e421588d901a6) (w 0x34d441e87090d96 0xbec17e8be303b2 0x207c2db80190096 0x170441388830c66)) (q (w 0xa2c42586070c16 0x6600b83dd0576 0x1be438181170e21 0x14400a401f89f2) (w 0x56001800b004e 0x2bac21582dd029d 0x35400e8285050e 0x3674580805708b6))) (q (q (w 0x1b3c3e887350fda 0xf7400c870d0eda 0x5c0068027001e 0x66001820b004a) (w 0x11ac06184cf1bd1 0xc0e58001051e 0x32bc14782268003 0x43b8869b138e)) (q (w 0xc105800d17fe 0x220c036400180ba 0x1be4384871107b2 0x1aa412780010d6e) (w 0x3400c82bb002e 0x82c1ee8027002a 0x11b45b180030016 0x66b9800f004a)))) (q (q (q (w 0x38c02e85010405 0xec0614015801a 0xc01a80e300ba 0x594051802a8033) (w 0xc00683cf0a7e 0x3c01380010016 0x5c0138001013a 0xc005820b004a)) (q (w 0x1acc144888a803b 0x1b4254402197c6 0x183c1fa888310e2 0x842cc89c70c0e) (w 0x8600b84f9020a 0x8436981170d8d 0x42c27c801716c6 0xf74000800d0536))) (q (q (w 0xc1058027001e 0x1d8a00ec01d0016 0x1a6c4e383f50646 0x20843b6810b09f2) (w 0x1da43b8829b16ba 0x4006801d0d7a 0x82c013800f07ba 0xd0200ec0030016)) (q (w 0xbec2fe8b63195a 0x2d4159801501fa 0x3400c8017006a 0x9c00783dd0002) (w 0x74001800b0416 0x541b382248043 0x3405a80e300ba 0xc0058001002b)))))) (q (q (q (q (q (w 0x2082010c021003a 0x343b6801916ba 0x1da400e83dd0002 0x3c0108771004e) (w 0x66001800b0416 0x7400c80030029 0x266a000c00b0002 0x14fc0b280a30372)) (q (w 0x9404e8003079e 0x60c880008017 0x565f1807315b9 0x2b74156806f0f85) (w 0x21c5ea40198e06 0x24ca00ecc9f11b2 0xe643ef86bb1032 0xca2010c70d05aa))) (q (q (w 0x223c0e88243061a 0x1aec0ea884d17f6 0x36743e880210222 0x1c3416a87350f4a) (w 0x2fea010c00d0006 0x7465d831517c6 0x3408880190516 0x77c3814019802e)) (q (w 0x9400b80210032 0x66007802709b2 0xa2c5bd83b3002d 0x1db43af876916fe) (w 0x643b1829b0ee2 0x3c0138003001a 0x181c18680488033 0x171c2e08d810bd2)))) (q (q (q (w 0x1f6439e87ed02a2 0x34039808d0166 0x37a010c11109b2 0x221400982dd00f6) (w 0x15c16385111b02 0x1f1c3e1880b0e56 0x44400a80211152 0xf3c0b2805d001a)) (q (w 0x5601280170006 0x1c3438884551041 0x8606587030e12 0x12e414983f513d9) (w 0x22943b687691136 0x8400a87630ee2 0x1740b28025002e 0xc0068019079e))) (q (q (w 0x15ca00ac00f004e 0x3a465b801d0306 0xff43f1831508aa 0x171440f808701e6) (w 0x10ea00cc11118ae 0xe145c7888f01ae 0xf5c1fb801903b2 0x18d432a80a50836)) (q (w 0x340438c570b8a 0x7200cc0170222 0x3400c8cbb0b2e 0x9400b81110a06) (w 0x66013800f002a 0x22a456e888f0f35 0x5c00681110032 0x66013800f004a))))) (q (q (q (q (w 0x5c00c80cb003d 0x660078015004a 0xa0c144818b0d35 0x7f420e401d801a) (w 0x1c5c00684f9003a 0x1d8c3b8875f0eca 0x9400b80190df2 0x5415c8015001e)) (q (w 0x27ea00ac0030416 0x2dec1d94019809a 0x1d7c3b48b7f0516 0x763b187710eda) (w 0x17ac2d285a90031 0x444001800d0bce 0x7e18a8be28033 0x52010c8d911be))) (q (q (w 0x226462b40159afa 0x8c00f89b28047 0x11c20e401f810e 0x7c3d087a90f36) (w 0xc00680350566 0x54c078401f8222 0x355c4fd8bf303ea 0x642d4860700d2)) (q (w 0xc4418685fd1106 0xa2c28882ff0042 0x1cf43f487ed17c6 0x44400687d90fc6) (w 0x4ca00cc0350566 0x269c2fe828b10e2 0x3400c83151416 0x6601a82b30222)))) (q (q (q (w 0x146c14882830041 0x93c26783950206 0x640e5846b0d52 0xd414780c30026) (w 0x174088800d0006 0x540128017003e 0x312a009c00f004e 0x6600b80650c82)) (q (w 0xf2c303807f0361 0x1ccc36d85c1050a 0x1d940a881711036 0x18402d8c3e803f) (w 0x86347824f08ee 0x100c34d801f095e 0x6420d83d707ea 0xe145bf876b0002))) (q (q (w 0x1d7c03b8109003a 0x1da400787710ec6 0xa6c00b800d004e 0xacc14780030026) (w 0x6c200cc015006a 0x5c41f3828500aa 0x18ec2e28627018a 0x5c1c280a500ca)) (q (w 0x217c1e582b0803f 0x54401040238e66 0x100c34d84af0046 0x7c20d83d707ea) (w 0x75c00c831d01e2 0x1dac3b287170002 0x43c1c2801d16fe 0x1d8c3af80770212))))))) (q (q (q (q (q (w 0x9c3b4800f0ee2 0x4c14d8017001a 0xd4159828f0006 0x12c428d4019802a) (w 0x20e434d84b7095e 0xe14452877103ce 0x3c00e87690ebe 0x34009829b002e)) (q (w 0xd41478003004e 0xf9a00ec019002a 0x195431584a509c2 0x3c413885e70bd6) (w 0x6400e8321063a 0x2dfc00a876b0eca 0x1dc084810f070a 0x3c3b887630ebe))) (q (q (w 0x5c00680270ed2 0x6600180130536 0x3452b80ab17e5 0x5440cb816e803b) (w 0x2df4064401d803a 0x7cc0188209038a 0x7e0008039001a 0x3f40198395049d)) (q (w 0xe412b801f003a 0x1d341fa869b153e 0x400684b90526 0x5c3b487710ec6) (w 0x30c05a829b114a 0x7602e8003006a 0x40c34d80090839 0x30c00e876d049e)))) (q (q (q (w 0x540068027006a 0x1dc43b187650e2e 0x4c14d8017001e 0x2600c805d0006) (w 0x17f443880250815 0x9c38481d910b6 0x1be400680350566 0x243818711002a)) (q (w 0x540754009801e 0xb4a004cd7d0012 0x1402009c28b0082 0x28841024015823a) (w 0x4c316866f0f82 0x269a00cc28b0082 0xb7c34d8c6f01fa 0xacc00c807100f2))) (q (q (w 0x89200cc28b006a 0x193200ac05d002a 0x11458882210086 0x340718014803b) (w 0x2a200ac0010006 0x1e0c0800710a2 0x584038840116ad 0x10c0bd86470e46)) (q (w 0x83458881a3001a 0x10c39580170002 0x7414580e3003f 0x34588820d004a) (w 0x8601380090002 0xc00880c30105 0x34000809b01c6 0xb242c884f08023))))) (q (q (q (q (w 0x9940cd83d50122 0x1c400940238466 0x8c008811d05be 0x240008003001a) (w 0x5c1718ac31302 0x9c010800d004a 0x2b0c01280170402 0x9c00680211302)) (q (w 0x4600480270016 0x2c4410680e300d5 0x4e00480010346 0x643d48bd511c5) (w 0x5c17182010282 0x2b0c01a829b0566 0x260401380090006 0x3400780110026))) (q (q (w 0x460048011002a 0x4001829b0039 0x4588801e8027 0x2c44009828b0152) (w 0x1c0478027001a 0x400881811076 0x1e00880f50012 0x38c02180c30009)) (q (w 0x8345888003004a 0x1892002c0090002 0xa8415481bf023a 0x164c14b80fb04b6) (w 0x9340b5801b049e 0xc00680e30046 0x29ac27c80090002 0x14001825f004a)))) (q (q (w 0x2f8c17f4001800e 0x181c45284551106 0x4600b8c71133a 0x443b183010f8d) (w 0xd5463d80fd0506 0x19c030816902fe 0x38c1c1868f04ce 0x9400380090006)) (q (w 0x340138005001e 0x600080350566 0x2400080270015 0x3d40048001002a) (w 0x1820b000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h32 h59 h61 h95 h96 h97 h109 h110 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2365 109) 110) 126)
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
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z981 18),Z2019,Z3596⟩,⟨Z317,(R (R Z1181 u95 95) u119 119),Z2488,Z3863⟩,⟨Z518,(R u123 Z1371 123),(R Z2802 u102 102),Z3970⟩,⟨Z777,Z1746,(R Z3123 u128 128),Z4060⟩⟩,⟨⟨(R u65 Z115 65),Z1039,(R Z2089 u45 45),Z3668⟩,⟨Z343,Z1215,(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨Z545,(R u32 Z1412 32),(R u61 Z2917 61),Z3993⟩,⟨(R u32 Z797 32),(R Z1796 u97 97),Z3327,Z4108⟩⟩,⟨⟨Z184,Z1076,(R u123 Z2204 123),Z3760⟩,⟨Z388,Z1262,Z2671,Z3926⟩,⟨Z588,(R Z1468 u31 31),(R Z2963 u125 125),Z4017⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z3460,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1121 82),Z2242,Z3800⟩,⟨(R u1 Z424 1),(R u82 Z1319 82),(R u61 Z2717 61),(R Z3949 u78 78)⟩,⟨(R u109 Z660 109),(R Z1525 u62 62),(R u127 (R u123 Z3061 123) 127),Z4039⟩,⟨Z948,(R (R Z1979 u47 47) u55 55),Z3521,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z997 82),Z2026,Z3615⟩,⟨Z328,(R u32 Z1190 32),(R Z2538 u97 97),Z3869⟩,⟨Z525,(R Z1388 u95 95),(R (R Z2881 u55 55) u64 64),Z3975⟩,⟨Z784,Z1765,(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4079⟩⟩,⟨⟨(R u65 Z126 65),Z1057,(R (R Z2114 u97 97) u106 106),Z3684⟩,⟨Z347,(R Z1229 u96 96),Z2624,Z3911⟩,⟨Z550,Z1429,(R u61 Z2929 61),(R Z3999 u112 112)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R u34 Z1810 34),Z3337,Z4112⟩⟩,⟨⟨Z194,(R u18 Z1083 18),(R u123 Z2216 123),Z3764⟩,⟨Z402,Z1274,Z2681,Z3933⟩,⟨Z614,Z1490,(R Z2990 u62 62),Z4023⟩,⟨(R u82 Z909 82),Z1856,Z3465,Z4141⟩⟩,⟨⟨Z244,Z1141,Z2269,Z3829⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),Z2745,(R Z3955 u78 78)⟩,⟨(R Z694 u46 46),(R u32 Z1617 32),Z3071,Z4044⟩,⟨Z953,Z1997,Z3540,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1007 82),Z2044,Z3619⟩,⟨Z332,(R u32 Z1197 32),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z531,(R u32 Z1399 32),Z2901,Z3979⟩,⟨(R u32 Z789 32),Z1777,(R u126 (R u110 Z3223 110) 126),Z4093⟩⟩,⟨⟨(R u65 Z130 65),Z1064,(R u34 Z2137 34),Z3706⟩,⟨Z353,(R Z1234 u96 96),(R u123 Z2635 123),Z3915⟩,⟨Z556,(R Z1442 u96 96),(R Z2936 u59 59),Z4007⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z3395,Z4118⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1094 18),Z2226,Z3774⟩,⟨Z406,(R u18 Z1290 18),Z2693,Z3937⟩,⟨Z618,(R Z1498 u125 125),(R Z3015 u106 106),Z4028⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1893 109),Z3491,Z4145⟩⟩,⟨⟨Z300,(R (R Z1155 u31 31) u55 55),(R u110 (R u109 Z2309 109) 110),Z3833⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R Z2751 u125 125),(R Z3959 u78 78)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z3093 u59 59) u64 64),Z4048⟩,⟨Z964,(R (R Z2009 u111 111) u119 119),Z3559,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1021,(R (R Z2061 u102 102) u112 112),Z3641⟩,⟨Z336,(R u32 Z1202 32),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z541,Z1404,(R (R Z2909 u119 119) u128 128),Z3984⟩,⟨(R u32 Z793 32),Z1782,Z3319,Z4103⟩⟩,⟨⟨Z172,Z1071,(R (R Z2193 u47 47) u59 59),Z3722⟩,⟨Z377,Z1247,Z2652,Z3921⟩,⟨Z562,(R u61 Z1457 61),(R u123 Z2952 123),Z4011⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),Z3437,Z4122⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1109 82),Z2231,Z3791⟩,⟨(R u1 Z417 1),(R u18 Z1302 18),Z2700,(R Z3943 u78 78)⟩,⟨Z656,(R u32 Z1502 32),(R u127 (R u123 Z3051 123) 127),Z4032⟩,⟨Z935,(R u34 Z1911 34),Z3498,Z4149⟩⟩,⟨⟨Z310,(R (R Z1177 u95 95) u119 119),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3858⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R u126 Z2781 126),Z3964⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R u123 Z3100 123),(R Z4056 u112 112)⟩,⟨Z969,Z2014,Z3575,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z982 18),Z2020,Z3602⟩,⟨Z318,Z1182,Z2513,Z3864⟩,⟨Z519,Z1381,Z2859,(R Z3972 u112 112)⟩,⟨(R u32 Z780 32),Z1751,(R u63 (R u61 Z3135 61) 63),Z4061⟩⟩,⟨⟨(R u65 Z116 65),Z1048,(R u109 Z2102 109),Z3670⟩,⟨Z344,Z1218,(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z546,(R u32 Z1413 32),(R u61 Z2918 61),Z3994⟩,⟨Z808,(R Z1798 u97 97),Z3328,Z4109⟩⟩,⟨⟨Z185,(R u18 Z1077 18),(R u123 Z2206 123),Z3761⟩,⟨Z399,Z1267,Z2673,Z3928⟩,⟨Z590,Z1478,Z2965,Z4018⟩,⟨(R u82 Z903 82),Z1850,Z3462,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1126,Z2257,Z3813⟩,⟨(R u1 Z426 1),(R u82 Z1322 82),(R u61 Z2718 61),(R Z3950 u78 78)⟩,⟨(R u109 Z663 109),(R u126 Z1533 126),(R u127 (R u123 Z3062 123) 127),(R Z4041 u112 112)⟩,⟨Z949,(R (R Z1982 u47 47) u55 55),Z3524,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z998 82),Z2028,Z3616⟩,⟨Z329,(R u32 Z1191 32),(R Z2539 u97 97),Z3872⟩,⟨Z528,Z1394,(R (R Z2883 u55 55) u64 64),Z3976⟩,⟨(R u32 Z785 32),Z1768,(R u126 (R u110 Z3220 110) 126),Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1058,(R u34 Z2125 34),Z3686⟩,⟨Z348,(R Z1230 u96 96),(R u123 Z2628 123),Z3912⟩,⟨Z551,Z1430,(R u61 Z2930 61),(R Z4000 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z3339,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1087 18),(R Z2218 u111 111),Z3765⟩,⟨Z403,Z1280,Z2690,Z3934⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R u126 Z2992 126),(R Z4025 u112 112)⟩,⟨(R u82 Z910 82),Z1868,Z3467,Z4142⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R (R Z1151 u31 31) u55 55),(R (R Z2270 u106 106) u112 112),Z3830⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),(R (R Z2747 u119 119) u125 125),(R Z3956 u78 78)⟩,⟨(R Z695 u46 46),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3086,Z4045⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),Z3542,Z4162⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1008 82),Z2047,Z3620⟩,⟨Z333,Z1198,(R u98 (R u82 Z2577 82) 98),(R Z3896 u78 78)⟩,⟨Z532,(R u32 Z1400 32),Z2904,Z3981⟩,⟨Z790,Z1778,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4095⟩⟩,⟨⟨Z139,Z1065,Z2170,Z3716⟩,⟨Z357,Z1235,(R u123 Z2640 123),Z3916⟩,⟨Z557,Z1447,(R u123 Z2940 123),Z4008⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),Z3399,Z4119⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1103 82),Z2228,Z3784⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),Z2695,Z3938⟩,⟨Z619,(R (R Z1499 u95 95) u125 125),(R u127 (R u123 Z3045 123) 127),Z4029⟩,⟨Z917,Z1894,Z3493,Z4146⟩⟩,⟨⟨Z302,Z1158,(R u110 (R u109 Z2311 109) 110),Z3848⟩,⟨(R u65 Z449 65),Z1341,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R (R Z3094 u59 59) u64 64),Z4051⟩,⟨Z965,(R (R Z2010 u111 111) u119 119),Z3560,Z965⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1023,Z2064,Z3644⟩,⟨Z340,Z1211,Z2594,Z3901⟩,⟨Z542,(R u32 Z1406 32),(R (R Z2910 u119 119) u128 128),Z3985⟩,⟨(R u32 Z794 32),Z1789,Z3321,(R Z4105 u112 112)⟩⟩,⟨⟨Z174,Z1072,(R (R Z2195 u47 47) u59 59),Z3724⟩,⟨Z378,Z1248,Z2653,Z3922⟩,⟨Z563,(R u61 Z1465 61),(R u123 Z2953 123),Z4012⟩,⟨(R u18 Z894 18),(R u98 Z1837 98),Z3439,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1113 82),Z2233,Z3792⟩,⟨(R u1 Z420 1),(R u18 Z1305 18),(R u61 Z2705 61),(R Z3944 u78 78)⟩,⟨(R u109 Z657 109),(R u32 Z1503 32),(R u127 (R u123 Z3055 123) 127),Z4034⟩,⟨Z936,(R u34 Z1917 34),Z3500,Z4150⟩⟩,⟨⟨Z314,(R Z1178 u119 119),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3860⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R (R Z1364 u31 31) u59 59),Z2783,Z3965⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1723 34),(R u123 Z3101 123),Z4057⟩,⟨Z970,Z2015,Z3577,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z983 18),Z2021,Z3613⟩,⟨Z319,(R u32 Z1184 32),Z2525,Z3866⟩,⟨Z522,(R u123 Z1382 123),Z2878,Z3973⟩,⟨Z781,Z1763,(R u63 (R u61 Z3137 61) 63),Z4062⟩⟩,⟨⟨(R u65 Z117 65),Z1051,(R u109 Z2103 109),Z3680⟩,⟨Z345,Z1224,(R (R Z2620 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨Z547,Z1423,(R u61 Z2919 61),Z3995⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z1799,Z3333,Z4110⟩⟩,⟨⟨Z186,(R u18 Z1081 18),Z2211,Z3762⟩,⟨Z400,Z1268,Z2679,Z3929⟩,⟨Z612,Z1479,Z2968,Z4020⟩,⟨(R u82 Z906 82),Z1852,Z3463,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1129,Z2258,Z3823⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R u61 Z2720 61),(R (R Z3952 u78 78) u112 112)⟩,⟨(R u109 Z664 109),(R u126 Z1535 126),(R u127 (R u123 Z3063 123) 127),Z4042⟩,⟨Z950,(R (R Z1983 u47 47) u55 55),Z3536,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z999 82),Z2031,Z3617⟩,⟨Z330,Z1192,(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z529,(R u32 Z1395 32),(R (R Z2884 u55 55) u64 64),Z3977⟩,⟨Z786,Z1769,(R u126 Z3221 126),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1059,(R u34 Z2131 34),Z3688⟩,⟨Z349,(R Z1232 u96 96),(R u123 Z2629 123),Z3913⟩,⟨Z554,Z1436,(R u61 Z2931 61),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z3341,Z4116⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1088 18),Z2223,Z3769⟩,⟨Z404,Z1285,Z2691,Z3935⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R u126 Z2998 126),Z4026⟩,⟨(R u82 Z912 82),(R Z1877 u45 45),Z3488,Z4143⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R (R Z1153 u31 31) u55 55),(R (R Z2272 u106 106) u112 112),Z3831⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R (R Z2748 u119 119) u125 125),(R Z3957 u78 78)⟩,⟨Z724,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3091,Z4046⟩,⟨Z961,(R Z2006 u111 111),Z3543,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1009 82),Z2056,Z3632⟩,⟨Z334,(R u32 Z1199 32),(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨Z534,(R u32 Z1401 32),(R (R Z2906 u119 119) u128 128),Z3982⟩,⟨(R u32 Z791 32),Z1779,Z3317,Z4097⟩⟩,⟨⟨Z141,Z1069,Z2174,Z3719⟩,⟨Z363,Z1236,(R Z2643 u119 119),(R Z3918 u78 78)⟩,⟨Z558,(R u61 Z1454 61),(R u123 Z2942 123),Z4009⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z3422,Z4120⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1107 82),Z2229,Z3787⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),Z2696,(R Z3940 u78 78)⟩,⟨Z620,Z1500,(R u127 (R u123 Z3049 123) 127),Z4030⟩,⟨Z922,(R u109 Z1898 109),Z3495,Z4147⟩⟩,⟨⟨Z308,Z1161,(R u109 Z2320 109),Z3849⟩,⟨(R u65 Z450 65),Z1349,Z2753,Z3962⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z3096 u59 59) u64 64),Z4053⟩,⟨Z966,Z2011,Z3561,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1027,Z2068,Z3649⟩,⟨Z341,Z1212,Z2604,Z3902⟩,⟨Z543,(R u32 Z1407 32),(R Z2911 u128 128),Z3986⟩,⟨Z795,Z1790,Z3324,Z4106⟩⟩,⟨⟨Z175,Z1074,(R (R Z2196 u47 47) u59 59),Z3756⟩,⟨Z384,Z1251,Z2665,Z3923⟩,⟨Z564,(R u61 Z1466 61),(R u123 Z2954 123),Z4013⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z3452,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1114 82),Z2235,Z3794⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),(R u61 Z2708 61),(R Z3945 u78 78)⟩,⟨Z658,(R u32 Z1512 32),(R u127 (R u123 Z3056 123) 127),Z4036⟩,⟨Z938,(R u34 Z1918 34),Z3505,Z4153⟩⟩,⟨⟨Z315,(R (R Z1179 u95 95) u119 119),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3861⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R u126 Z2788 126),Z3967⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u123 Z3107 123),Z4058⟩,⟨(R u18 Z971 18),Z2016,Z3578,(R u18 Z971 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z985 18),Z2025,Z3614⟩,⟨Z320,(R u32 Z1187 32),(R Z2537 u97 97),Z3868⟩,⟨Z524,(R u123 Z1383 123),(R (R Z2880 u55 55) u64 64),Z3974⟩,⟨(R u32 Z783 32),Z1764,(R u63 (R u61 Z3139 61) 63),Z4063⟩⟩,⟨⟨(R u65 Z125 65),Z1053,(R u109 Z2109 109),Z3683⟩,⟨Z346,Z1227,(R u123 Z2622 123),Z3910⟩,⟨Z548,Z1428,Z2922,Z3996⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u34 Z1802 34),Z3335,Z4111⟩⟩,⟨⟨Z187,(R u18 Z1082 18),(R u123 Z2212 123),Z3763⟩,⟨Z401,Z1273,Z2680,(R Z3931 u112 112)⟩,⟨Z613,Z1481,Z2969,Z4022⟩,⟨(R u82 Z907 82),Z1855,Z3464,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1135,Z2259,Z3826⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),Z2736,(R Z3954 u78 78)⟩,⟨Z679,(R (R Z1547 u78 78) u96 96),(R u123 Z3068 123),Z4043⟩,⟨Z951,(R (R Z1984 u47 47) u55 55),Z3539,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1000 82),Z2043,Z3618⟩,⟨Z331,(R u32 Z1196 32),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z530,Z1398,Z2898,Z3978⟩,⟨(R u32 Z787 32),Z1770,(R u126 (R u110 Z3222 110) 126),Z4091⟩⟩,⟨⟨(R u65 Z129 65),Z1063,(R u34 Z2132 34),Z3704⟩,⟨Z352,(R Z1233 u96 96),Z2630,Z3914⟩,⟨Z555,Z1440,Z2932,Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z3352,Z4117⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1089 18),Z2224,Z3773⟩,⟨Z405,Z1288,Z2692,Z3936⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R u126 Z3004 126),Z4027⟩,⟨(R u82 Z914 82),(R u109 Z1892 109),Z3489,Z4144⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u102 102),(R (R Z1154 u31 31) u55 55),(R u110 (R u109 Z2307 109) 110),Z3832⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),(R Z3958 u78 78)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z3092 u59 59) u64 64),Z4047⟩,⟨Z962,(R (R Z2008 u111 111) u119 119),Z3553,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1012 82),(R (R Z2059 u102 102) u112 112),Z3639⟩,⟨Z335,(R u32 Z1200 32),(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨Z539,Z1403,(R (R Z2907 u119 119) u128 128),Z3983⟩,⟨Z792,Z1781,Z3318,Z4099⟩⟩,⟨⟨(R Z165 u2 2),Z1070,(R (R Z2191 u47 47) u59 59),Z3721⟩,⟨Z374,Z1239,Z2647,Z3919⟩,⟨Z561,(R u61 Z1456 61),Z2948,Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z3434,Z4121⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1108 82),Z2230,Z3789⟩,⟨(R u1 Z415 1),(R u18 Z1299 18),Z2697,(R Z3942 u78 78)⟩,⟨Z621,(R u32 Z1501 32),(R u127 (R u123 Z3050 123) 127),Z4031⟩,⟨Z924,(R (R Z1901 u97 97) u102 102),Z3496,Z4148⟩⟩,⟨⟨Z309,(R Z1176 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3854⟩,⟨(R u65 Z452 65),Z1355,(R Z2778 u62 62),Z3963⟩,⟨Z761,(R u34 (R u1 Z1668 1) 34),(R u123 Z3099 123),Z4054⟩,⟨Z967,Z2013,Z3572,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1038,Z2080,Z3651⟩,⟨Z342,Z1214,(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z544,(R u32 Z1411 32),Z2912,Z3991⟩,⟨(R u32 Z796 32),Z1791,Z3325,Z4107⟩⟩,⟨⟨Z176,Z1075,(R u123 Z2199 123),Z3758⟩,⟨Z387,Z1260,Z2670,Z3924⟩,⟨Z565,(R u61 Z1467 61),Z2958,Z4014⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),Z3458,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1115 82),Z2240,Z3799⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),(R u61 Z2709 61),(R Z3947 u78 78)⟩,⟨(R u109 Z659 109),(R u32 Z1514 32),(R u127 (R u123 Z3057 123) 127),Z4038⟩,⟨Z940,Z1958,Z3517,Z4154⟩⟩,⟨⟨Z316,(R (R Z1180 u95 95) u119 119),(R (R Z2460 u47 47) u64 64),Z3862⟩,⟨Z513,(R (R Z1367 u31 31) u59 59),(R u126 Z2794 126),Z3969⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106),Z3112,Z4059⟩,⟨(R u18 Z972 18),Z2017,Z3579,(R u18 Z972 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
