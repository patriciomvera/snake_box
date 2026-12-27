import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2082677 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15638012103) (lf 1917034) (lf 141838208024582)) (node (lf 119307817394327) (lf 120960373571738) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816082649227) (lf 925807) (lf 102816082649227) (lf 102816082649227)) (node (lf 35737953558581) (lf 4722929499901061201980) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 84122371432583) (lf 15906611405) (lf 105565599039546) (lf 84122371432583)) (node (lf 12550627475) (lf 70374650413088) (lf 12550627475) (lf 12550627475)) (node (lf 495422350444281894) (lf 4501537042520553046066) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 136352328261784) (lf 8658067521) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 1140973579) (lf 16309199059) (lf 138553901154406) (lf 1140973579)) (node (lf 4362346525) (lf 127008761233574) (lf 4362346525) (lf 4362346525)) (node (lf 11879702673) (lf 139104664576213) (lf 11879702673) (lf 11879702673)) (node (lf 68723839311901) (lf 3342661) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013707411) (lf 729173) (lf 12013707411) (lf 12013707411)) (node (lf 127005875298439) (lf 129758144315562) (lf 127005875298439) (lf 127005875298439)) (node (lf 133603213598867) (lf 4722911483303528431672) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115288670369) (lf 95667712540696) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 1543577607) (lf 15638012041) (lf 2064508) (lf 1543577607)) (node (lf 7969822190145161576596) (lf 6241755165) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1450155) (lf 7449960495) (lf 1450155) (lf 1450155)) (node (lf 66524816023607) (lf 139104597278908) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 5033287691) (lf 1712209) (lf 136351925076026) (lf 5033287691)) (node (lf 51131384569869) (lf 15705358563) (lf 51131384569869) (lf 51131384569869)) (node (lf 96768768688294) (lf 134706483585203) (lf 96768768688294) (lf 96768768688294)) (node (lf 103916399648939) (lf 8657969217) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 96216999387271) (lf 7852433429) (lf 138554169589866) (lf 96216999387271)) (node (lf 88521223381137) (lf 136905372803303) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030849681) (lf 138554908754132) (lf 132503030849681) (lf 132503030849681)) (node (lf 12685107357) (lf 3342701) (lf 12685107357) (lf 12685107357))) (node (node (lf 12013756563) (lf 8120901657) (lf 12013756563) (lf 12013756563)) (node (lf 7046766631) (lf 139104396091627) (lf 7046766631) (lf 7046766631)) (node (lf 7852204085) (lf 136905574121656) (lf 7852204085) (lf 7852204085)) (node (lf 106115221553312) (lf 100066027552796) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208302727) (lf 128656552321162) (lf 136351119769646) (lf 11208302727)) (node (lf 1269787) (lf 16980353229) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 1974385) (lf 1548465) (lf 1548465)) (node (lf 66524816023577) (lf 1056879) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 13624270987) (lf 7583965201) (lf 131954281152576) (lf 13624270987)) (node (lf 8117288054694580748428) (lf 4353927054535982596134) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1450033) (lf 134156727763122) (lf 1450033) (lf 1450033)) (node (lf 103366643761306) (lf 3350935) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 2951695242168969052172) (lf 14832836821) (lf 136355683172466) (lf 2951695242168969052172)) (node (lf 88521156264080) (lf 131957033582792) (lf 88521156264080) (lf 88521156264080)) (node (lf 132504104607889) (lf 991351) (lf 132504104607889) (lf 132504104607889)) (node (lf 16980123837) (lf 1179664) (lf 16980123837) (lf 16980123837))) (node (node (lf 117108525703317) (lf 119311240331416) (lf 117108525703317) (lf 117108525703317)) (node (lf 1342130966160039946) (lf 16980484331) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 531454995955236886) (lf 8389615723) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14228750536) (lf 133051376877596) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 11208417415) (lf 14832738507) (lf 131953610063926) (lf 11208417415)) (node (lf 10537361555) (lf 139103053652125) (lf 10537361555) (lf 10537361555)) (node (lf 1941693) (lf 132506990739632) (lf 1941693) (lf 1941693)) (node (lf 136902151184537) (lf 70376932425838) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 86321394720907) (lf 114912656949392) (lf 128658296356966) (lf 86321394720907)) (node (lf 1318945) (lf 128108608413863) (lf 1318945) (lf 1318945)) (node (lf 35737416572945) (lf 13724918087124272185396) (lf 35737416572945) (lf 35737416572945)) (node (lf 68723839311931) (lf 3326251) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7674638256168252850316) (lf 16443416725) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 56628540203047) (lf 4501501009324950700074) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225878437907) (lf 974951) (lf 63225878437907) (lf 63225878437907)) (node (lf 576496490458316832) (lf 131951059927056) (lf 576496490458316832) (lf 576496490458316832))) (node (node (lf 3691175955) (lf 14832787611) (lf 3691175955) (lf 3691175955)) (node (lf 15772016811) (lf 16175177933) (lf 15772016811) (lf 15772016811)) (node (lf 101167352135830) (lf 8255266875) (lf 101167352135830) (lf 101167352135830)) (node (lf 13423403142) (lf 1490998) (lf 13423403142) (lf 13423403142))))) (node (node (node (node (lf 1204359) (lf 14564335817) (lf 1966192) (lf 1204359)) (node (lf 101715631349909) (lf 1810525) (lf 101715631349909) (lf 101715631349909)) (node (lf 129205167055019) (lf 7584210991) (lf 129205167055019) (lf 129205167055019)) (node (lf 31339772813337) (lf 4722929499900524331068) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 110511187435657) (lf 60478508843078) (lf 128655343566906) (lf 110511187435657)) (node (lf 12550627467) (lf 1859683) (lf 12550627467) (lf 12550627467)) (node (lf 495422350444281870) (lf 4501537042520552914994) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 1531963) (lf 1056889) (lf 1531963) (lf 1531963))) (node (node (lf 1140973575) (lf 16309182611) (lf 131957099724906) (lf 1140973575)) (node (lf 2214797329) (lf 1908841) (lf 2214797329) (lf 2214797329)) (node (lf 16174686383) (lf 139104933028053) (lf 16174686383) (lf 16174686383)) (node (lf 12953559227) (lf 3342675) (lf 12953559227) (lf 12953559227))) (node (node (lf 14161191059) (lf 729161) (lf 14161191059) (lf 14161191059)) (node (lf 100067236438150) (lf 129207784521898) (lf 100067236438150) (lf 100067236438150)) (node (lf 102266796662930) (lf 4722911483302723125304) (lf 102266796662930) (lf 102266796662930)) (node (lf 106115490054320) (lf 105563317338136) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 2617319431) (lf 1663051) (lf 102266258800686) (lf 2617319431)) (node (lf 7969822186296669536392) (lf 8389369885) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548459) (lf 909415) (lf 1548459) (lf 1548459)) (node (lf 31339772715033) (lf 139104060407996) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 11476770955) (lf 663625) (lf 138550948364346) (lf 11476770955)) (node (lf 3394471143134332141588) (lf 16242229475) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 96768768688270) (lf 133605898215603) (lf 96768768688270) (lf 96768768688270)) (node (lf 102816351084699) (lf 1056833) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 79174434898054) (lf 14564368595) (lf 133057014022256) (lf 79174434898054)) (node (lf 106113677893785) (lf 132506789404873) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953460881) (lf 138555110105300) (lf 12953460881) (lf 12953460881)) (node (lf 16980091067) (lf 3309941) (lf 16980091067) (lf 16980091067))) (node (node (lf 14161436819) (lf 136903762026649) (lf 14161436819) (lf 14161436819)) (node (lf 1400875) (lf 132507057873101) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 136905573990584) (lf 1499191) (lf 1499191)) (node (lf 178126521466952) (lf 102265050841116) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 10134610055) (lf 1679437) (lf 102266795671606) (lf 10134610055)) (node (lf 32437539397651) (lf 14832738461) (lf 32437539397651) (lf 32437539397651)) (node (lf 1450125) (lf 62129856716849) (lf 1450125) (lf 1450125)) (node (lf 106115288719513) (lf 1007735) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11476885643) (lf 132505178579089) (lf 133053792796736) (lf 11476885643)) (node (lf 8117414157133615939724) (lf 4353927054535982366758) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35737416622097) (lf 133605831098546) (lf 35737416622097) (lf 35737416622097)) (node (lf 102816283967642) (lf 3178789) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 88520417992841) (lf 16443449557) (lf 138554706460786) (lf 88520417992841)) (node (lf 105563922071696) (lf 136355080093896) (lf 105563922071696) (lf 105563922071696)) (node (lf 1466419) (lf 7986896999) (lf 1466419) (lf 1466419)) (node (lf 139101174472861) (lf 100065222246416) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 116558702747794) (lf 1810643) (lf 116558702747794) (lf 116558702747794)) (node (lf 1342130966965346314) (lf 15906726093) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 101717107957927) (lf 8389615675) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630279) (lf 136349911810076) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13355901063) (lf 15906480331) (lf 133053121708086) (lf 13355901063)) (node (lf 102814874558603) (lf 70374918914128) (lf 102814874558603) (lf 102814874558603)) (node (lf 1941645) (lf 132506990543024) (lf 1941645) (lf 1941645)) (node (lf 105565532897432) (lf 8658067577) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 10537246859) (lf 7718215763) (lf 131956831289446) (lf 10537246859)) (node (lf 2214830105) (lf 127558852821190) (lf 2214830105) (lf 2214830105)) (node (lf 62125695639569) (lf 13724936103172250435636) (lf 62125695639569) (lf 62125695639569)) (node (lf 33539064504349) (lf 3350935) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 7674638256168252833928) (lf 64877092290630) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617059360903) (lf 130307900137643) (lf 100617059360903) (lf 100617059360903)) (node (lf 102816619585683) (lf 7986798647) (lf 102816619585683) (lf 102816619585683)) (node (lf 576496490458251296) (lf 136349106503696) (lf 576496490458251296) (lf 576496490458251296))) (node (node (lf 3691175943) (lf 1728715) (lf 3691175943) (lf 3691175943)) (node (lf 12550758539) (lf 16980484301) (lf 12550758539) (lf 12550758539)) (node (lf 101167352037526) (lf 2072701) (lf 101167352037526) (lf 101167352037526)) (node (lf 5973352521) (lf 1523770) (lf 5973352521) (lf 5973352521))))) (node (node (node (node (lf 1204363) (lf 15638077641) (lf 1982578) (lf 1204363)) (node (lf 119307817394325) (lf 8389369941) (lf 119307817394325) (lf 119307817394325)) (node (lf 129204361715851) (lf 7449960551) (lf 129204361715851) (lf 129204361715851)) (node (lf 66524279136309) (lf 139104597410012) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 109960827576454) (lf 60478508843022) (lf 131953878499386) (lf 109960827576454)) (node (lf 51129237069837) (lf 63229100089443) (lf 51129237069837) (lf 51129237069837)) (node (lf 495422350444249102) (lf 134706483716307) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 549472143847866410) (lf 8658034753) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 3154255887) (lf 133055135768722) (lf 133056611369066) (lf 3154255887)) (node (lf 4362346521) (lf 66528037642343) (lf 4362346521) (lf 4362346521)) (node (lf 106114751783057) (lf 138555110105330) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187741) (lf 3318163) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10403111059) (lf 991321) (lf 10403111059) (lf 10403111059)) (node (lf 126455515504774) (lf 68727060930667) (lf 126455515504774) (lf 126455515504774)) (node (lf 133053122240658) (lf 136905641238713) (lf 133053122240658) (lf 133053122240658)) (node (lf 106115490054304) (lf 136349643374616) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 1543626759) (lf 15772262603) (lf 126455514972206) (lf 1543626759)) (node (lf 7969822190145161576584) (lf 16980353237) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1400973) (lf 7449927727) (lf 1400973) (lf 1400973)) (node (lf 66524279136297) (lf 1056891) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 10403045515) (lf 925777) (lf 126456722931776) (lf 10403045515)) (node (lf 121506840682651) (lf 16242262243) (lf 121506840682651) (lf 121506840682651)) (node (lf 96768768655502) (lf 134156727894226) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643826858) (lf 3162371) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 95667109314694) (lf 16443416787) (lf 136355548954736) (lf 95667109314694)) (node (lf 106113677893777) (lf 136904835915977) (lf 106113677893777) (lf 106113677893777)) (node (lf 16174817457) (lf 8121147507) (lf 16174817457) (lf 16174817457)) (node (lf 139100906021021) (lf 3187075) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7748434236364146507923) (lf 136903761928345) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 58827831894059) (lf 16175177963) (lf 58827831894059) (lf 58827831894059)) (node (lf 531455546046693414) (lf 136904768684216) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 1745097) (lf 105563585773596) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208351879) (lf 7315529805) (lf 105565330604086) (lf 11208351879)) (node (lf 32437539397643) (lf 16980353181) (lf 32437539397643) (lf 32437539397643)) (node (lf 1941681) (lf 132507057856721) (lf 1941681) (lf 1941681)) (node (lf 136902151184567) (lf 1007727) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13624500363) (lf 132505178546321) (lf 136352327729216) (lf 13624500363)) (node (lf 8117414155484147122316) (lf 4353927053985891008550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 62126769446959) (lf 2007157) (lf 62126769446959) (lf 62126769446959)) (node (lf 1548349) (lf 3326245) (lf 1548349) (lf 1548349))) (node (node (lf 6493974569610265067656) (lf 14564368533) (lf 138555109113976) (lf 6493974569610265067656)) (node (lf 19596214312) (lf 136355549880520) (lf 19596214312) (lf 19596214312)) (node (lf 63225878454323) (lf 974963) (lf 63225878454323) (lf 63225878454323)) (node (lf 16980091037) (lf 105562780467216) (lf 16980091037) (lf 16980091037))) (node (node (lf 1237015) (lf 1810635) (lf 1237015) (lf 1237015)) (node (lf 12550791339) (lf 139104396091597) (lf 12550791339) (lf 12550791339)) (node (lf 100617327796375) (lf 8255332459) (lf 100617327796375) (lf 100617327796375)) (node (lf 843847) (lf 138548935098396) (lf 843847) (lf 843847)))) (node (node (node (lf 13356032135) (lf 14832771277) (lf 136351656640566) (lf 13356032135)) (node (lf 10537361547) (lf 70374918914080) (lf 10537361547) (lf 10537361547)) (node (lf 1062952877965000844) (lf 132506722107568) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 136352328261814) (lf 8658067569) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 10537279629) (lf 7718199315) (lf 133056342933606) (lf 10537279629)) (node (lf 35736342732817) (lf 127558852821158) (lf 35736342732817) (lf 35736342732817)) (node (lf 62126769446929) (lf 139104933028083) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723570860061) (lf 3178821) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 5570224147) (lf 64877092192278) (lf 5570224147) (lf 5570224147)) (node (lf 127005875364007) (lf 129758144512202) (lf 127005875364007) (lf 127005875364007)) (node (lf 133603213631667) (lf 974903) (lf 133603213631667) (lf 133603213631667)) (node (lf 576496490189815840) (lf 138548129792016) (lf 576496490189815840) (lf 576496490189815840))) (node (node (lf 100615582834835) (lf 1728667) (lf 100615582834835) (lf 100615582834835)) (node (lf 15772115115) (lf 7584211051) (lf 15772115115) (lf 15772115115)) (node (lf 100617260679318) (lf 68727732084797) (lf 100617260679318) (lf 100617260679318)) (node (lf 14027399367) (lf 1572928) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 9799024774) (lf 15638143177) (lf 2031736) (lf 9799024774)) (node (lf 6789122479188201341064) (lf 8389369933) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129205167022219) (lf 909419) (lf 129205167022219) (lf 129205167022219)) (node (lf 35737953558569) (lf 139104597409980) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 2885804043) (lf 60478508810254) (lf 133053390143546) (lf 2885804043)) (node (lf 51131384569883) (lf 133606435250403) (lf 51131384569883) (lf 51131384569883)) (node (lf 495421800352890894) (lf 134706483716275) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 549472143847866394) (lf 1056881) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 96216999387275) (lf 6241820755) (lf 136355146301546) (lf 96216999387275)) (node (lf 4362346513) (lf 13282196226605859799080) (lf 4362346513) (lf 4362346513)) (node (lf 132504104607919) (lf 136355885498580) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472891) (lf 3309929) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12013723795) (lf 729113) (lf 12013723795) (lf 12013723795)) (node (lf 126456052375686) (lf 1639378441600868428) (lf 126456052375686) (lf 126456052375686)) (node (lf 133053390676114) (lf 136905574121688) (lf 133053390676114) (lf 133053390676114)) (node (lf 106115489988768) (lf 1277980) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 9597689991) (lf 15772246155) (lf 131953073193006) (lf 9597689991)) (node (lf 7969822190145161560200) (lf 14832803997) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1941675) (lf 909359) (lf 1941675) (lf 1941675)) (node (lf 66524279136281) (lf 1056887) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 11476787339) (lf 663569) (lf 128655746220096) (lf 11476787339)) (node (lf 121508719763613) (lf 4353927054535982596166) (lf 121508719763613) (lf 121508719763613)) (node (lf 96218677297294) (lf 134156727894194) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826842) (lf 3326211) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 2951623176328392572936) (lf 14295916693) (lf 138554572243056) (lf 2951623176328392572936)) (node (lf 106113677861009) (lf 136905372803273) (lf 106113677861009) (lf 106113677861009)) (node (lf 16174686353) (lf 8121147495) (lf 16174686353) (lf 16174686353)) (node (lf 12953559197) (lf 85771570872336) (lf 12953559197) (lf 12953559197))) (node (node (lf 86321931657363) (lf 136354006204616) (lf 86321931657363) (lf 86321931657363)) (node (lf 58827026554891) (lf 139104127639757) (lf 58827026554891) (lf 58827026554891)) (node (lf 531455546046693398) (lf 8389615731) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 1745101) (lf 126454307012636) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13355835527) (lf 14027432139) (lf 126456051843126) (lf 13355835527)) (node (lf 102814874558611) (lf 139103053717661) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548429) (lf 132506990739664) (lf 1548429) (lf 1548429)) (node (lf 136901614297241) (lf 974959) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 7453250302387237781643) (lf 131955422757064) (lf 138551351017536) (lf 7453250302387237781643)) (node (lf 8117414157133615890572) (lf 128108608643239) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62125695688721) (lf 68727597867123) (lf 62125695688721) (lf 62125695688721)) (node (lf 35738222026781) (lf 3162411) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7674638247921714299016) (lf 16443482325) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1368103) (lf 1925227) (lf 1368103) (lf 1368103)) (node (lf 63225878470707) (lf 7986896951) (lf 63225878470707) (lf 63225878470707)) (node (lf 1581121) (lf 126453501706256) (lf 1581121) (lf 1581121))) (node (node (lf 3691192343) (lf 1810587) (lf 3691192343) (lf 3691192343)) (node (lf 11745452171) (lf 16980517101) (lf 11745452171) (lf 11745452171)) (node (lf 101167352135846) (lf 8255332411) (lf 101167352135846) (lf 101167352135846)) (node (lf 127007083520135) (lf 1425454) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 22541129293831) (lf 15906513101) (lf 138550679928886) (lf 22541129293831)) (node (lf 12550643867) (lf 70374918848544) (lf 12550643867) (lf 12550643867)) (node (lf 1433647) (lf 1990771) (lf 1433647) (lf 1433647)) (node (lf 136351858475160) (lf 1056893) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 1171471) (lf 1522279351851835410) (lf 136354877866086) (lf 1171471)) (node (lf 2214830097) (lf 127558852591782) (lf 2214830097) (lf 2214830097)) (node (lf 12953460911) (lf 136905641320661) (lf 12953460911) (lf 12953460911)) (node (lf 68723839311925) (lf 3293509) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10134659219) (lf 1777753) (lf 10134659219) (lf 10134659219)) (node (lf 127005338427527) (lf 129758144512170) (lf 127005338427527) (lf 127005338427527)) (node (lf 133602945163411) (lf 2039929) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115557171377) (lf 1245208) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 100615582834823) (lf 1663131) (lf 100615582834823) (lf 100615582834823)) (node (lf 15771984011) (lf 7584211047) (lf 15771984011) (lf 15771984011)) (node (lf 1515577) (lf 4722929499901061333052) (lf 1515577) (lf 1515577)) (node (lf 14564270279) (lf 1884262) (lf 14564270279) (lf 14564270279))))))
set_option maxRecDepth 65536 in
private def p2082677 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115e11683010445 0xad222cc20303e1 0xa9c15d445b81b2 0x100c11883d088bb) (w 0x1fc06d817a88bf 0x118e075812088c3 0xd82232c13503b9 0x40c1fd446784ca)) (q (w 0x30c150446987ee 0xbf4182843a88d7 0xd441ac843e88db 0xd441ae841c88df) (w 0x11c60768122883b 0x1a239c2650541 0xc4170447582c2 0x50c17684778256))) (q (q (w 0x43c1c3447981f2 0x274003447b8216 0x4440f4447d8132 0x4540f3447f83ca) (w 0x1052240c1d10716 0xd741fc448386ba 0x121e07b812a890b 0x744244c13f03cd)) (q (w 0x12361ae841e8917 0x7c2247c0dd02f9 0xdbc1c044918522 0x12561a884068927) (w 0xed224bc3010805 0xdaa1d8c0d50762 0x28c0d843b5867a 0x78c08481ac8933)))) (q (q (q (w 0xcc0d6449b8386 0xa9c16f449d835e 0x128619e8366893f 0x10d2251c3a3080d) (w 0x79a252c3ab0746 0xafa253c1d1029a 0x37409744a981ba 0x12b618583fe8957)) (q (w 0xfea257c3070801 0xdbc1b9840502ba 0x6dc1fa44b18812 0xb2424b43f58372) (w 0xa9420044b3895a 0xc6410282d2896b 0xbfc22142d38636 0xe8c22642ff860a))) (q (q (w 0x56c0bc4305874e 0x81c18e415b80fa 0x46417044b78406 0x7040ec44b98216) (w 0x12f60ab81a68977 0xae015802f00a9 0x12fe0d7810b0365 0xecc1d6c3cd0759)) (q (w 0x3be07780d50002 0x13062048337080d 0x48a261c1c103b5 0xcd41bf44c58266) (w 0x131e09881da86ff 0x772264c1b503b1 0x81411c44cb8262 0xb8a266c3190636))))) (q (q (q (q (w 0x772267c02f0062 0x6dc0ec44d18312 0x13560ab816c89a7 0x48226bc2e90709) (w 0x6241fe44d9826e 0x1246146849089b7 0x137608581110255 0xc5a26fc24d0489)) (q (w 0x95c1c544e18596 0x1396161836289c7 0xfb2273c1c70711 0xeb41de41bd837a) (w 0x7921d6c1eb0002 0x4dc09243bd833e 0x13a60ae81b287db 0xe12275c1c30361))) (q (q (w 0xeac21b44ed867a 0x8c415044ef873e 0x13c60db81da8463 0x13ce1c481190709) (w 0xe6227ac1b9034d 0x7f415f44f7869a 0xe8425d44f9840a 0x13ee1d281d88977)) (q (w 0x79227ec2c90639 0x9a41b144ff8196 0xc3c1cc42c5858a 0x140e10782e28a03) (w 0xaba282c07704b9 0x8bc15045078586 0x142e141829c8a13 0xa72286c1f504b9)))) (q (q (q (w 0x12e40d6450f8516 0xf061e081ea8a23 0xa7a289c3730731 0x6407245158452) (w 0xdb228bc17702f2 0x8b414d45078a0e 0xbce17981f08a33 0x88a28dc1b90349)) (q (w 0x740fc451d8416 0xaea28fc2bb057a 0xb241b3452185aa 0x149624884ec8a47) (w 0xdb224dc1950935 0xefc0f5452785a2 0xefe1a5832c83d7 0xb1a294c2330635))) (q (q (w 0x3a615782b501d2 0x115a157c25f0539 0x145418d42b583ea 0x14ae1468384858f) (w 0xa7a296c0c10541 0x8340f8452f8506 0x14ce16483168a63 0x5da29ac39d0731)) (q (w 0x1ca29bc1790032 0xe9c118453980c2 0x14ee1d5829c8463 0xb1227ac37309e9) (w 0x99c282453d8746 0x14fe1ae83988a0b 0x352000c3af0001 0xf341db40d58766)))))) (q (q (q (q (q (w 0x7ae1e281ea875f 0x21d9c3bb0771 0xd3c29e40018776 0xee61ae8504876f) (w 0xc6a1ddc0e102c5 0x6e40ed43c58442 0x14161b88398879b 0x936197824d0665)) (q (w 0xc7229ec3510731 0x7622a0c317022a 0x4641c445438322 0x151e19f85228a8b) (w 0xcc22a4c1cf03cd 0x3840bd454b8696 0x132e265831a81c3 0x131e16484c70639))) (q (q (w 0xe622a6c1c70715 0x43c171454f86f2 0x154e00a80068aa3 0x79a2aac3750731) (w 0x15660a685578386 0xe122adc3550731 0xbb418c455d8686 0x1586060853a8abf)) (q (w 0xa5e14b829903e1 0xc621e4c3b10791 0xb722b1c31b040a 0x340004565854e) (w 0xf0c11382230052 0x96c12e805d047e 0xa610d8210801b 0x17612181f7000d)))) (q (q (q (w 0xa9c11fc5510ac9 0xb0410082bc84bb 0x159e11682a08787 0x158a2b4c1cb0715) (w 0x82c22b456b8222 0x15b604d81b088af 0xb8a036c06f00d9 0x3f40d8456f81fa)) (q (w 0x15022b9c1c30ae3 0x5740bb45418596 0x23c02f80728aeb 0xa3c0f8405f811a) (w 0x5440f4408f8526 0xb762a882dc8aef 0xa7a263c515098d 0x6540f14551845a))) (q (q (w 0xaec00e80e28af3 0x97c150457b857a 0x5fc12f836a8afb 0x15fe19a81d9053a) (w 0x147a2c0c2cf03e1 0x7c20ffc2bb03fe 0x7a22c1c26d04d6 0x87422c45858332)) (q (w 0x12e41c5445984a2 0x6641b6458785e2 0x15a617885688b13 0x162e0d8806902c9) (w 0x7541c5458d835a 0xcca2c8c2f10b1f 0x6e426345938486 0x38603f80e08b2b))))) (q (q (q (q (w 0x13b619e854509d9 0xe1a2a2c03d00a9 0x70c0f1459785ee 0x166e16480e48b33) (w 0xe1a2cec34303e1 0x65c2bd459f85e2 0x15740f845a186da 0xcdc249455d8922)) (q (w 0x7ac1e58338866f 0x124e19f832c8673 0x16822d1c2410659 0x54c0bb45a18592) (w 0xe2417a859c8b4b 0xbd616781d10716 0x167617b814d0635 0x7c22d3c1d103c5))) (q (q (w 0x74410e838704ae 0xbd6102831505ea 0xbd417b814d0631 0x94c1a442f58b3a) (w 0x14822cec369062b 0xa2c29d4521854e 0x16ae075812a8b53 0x76a2d6c2670541)) (q (w 0x5a41c045af826a 0x6c20b4c1bf03b2 0x92c19641bf813e 0x124096424b84a6) (w 0x16ce164855e8b63 0x6c22dac1490255 0xa9c12545b78206 0x16e60a1812a8497)))) (q (q (q (w 0x16ee0968109025d 0x7c22dec14b0a91 0xa9c12581ff040e 0x6c403481ac8497) (w 0x16fe088831a80d3 0xb622e0c0bf07cd 0x35c09242d981da 0x171616182b08b87)) (q (w 0x8e22e3c14305a5 0x19c00345c9842e 0x4f609e83cc8b97 0xb022e6c10f0631) (w 0x2f427840e381c6 0xdfe1bf836a8b9f 0xac206ac3af01a9 0x3b40d242b1854a))) (q (q (w 0x5400b82c0875f 0x169606b85a48ba3 0xe2a2e9c121034a 0xa9419045d585f6) (w 0xb3e16783168643 0xb8c0d482730711 0xcb4035816304f6 0xb8a0d4c33d065e)) (q (w 0x144a10dc2df0436 0x1141e845d7873a 0xb4610382d08bb3 0x15ba2b3c3a70acd) (w 0xcb4035816304f6 0xbb416f456f865e 0x100c15a83fe8bb7 0x177625d83e6856b))))))) (q (q (q (q (q (q (w 0x146a2efc0c107cd 0x115c171451b86e6 0xb4050800688af 0x17860958129002a) (w 0x179607a85e38362 0x4ac094802d0aa5 0xe1c12b83468aa7 0x5f22f4c38b0bcf)) (q (w 0xd2a2f5c0db00fe 0xa7a2f6c32f049a 0xf0c0fc45ef845e 0xbc42f385688be3) (w 0x8bc23945e78396 0x17d60e5858c8be7 0xb7a271c4e3068d 0x17e607c85f785e2))) (q (q (w 0xe1a1a2c4e30689 0x40c17144e3867a 0x17f602380068bf7 0x6409645ff8092) (w 0x5ec0bb85cb0026 0x180e248838a8c03 0xdcc20080fd07f5 0x4542f2460586e2)) (q (w 0x3e42ed46078232 0xda4168836a8c13 0x94c0f6852685a3 0x8e2293c2d10692) (w 0x454094460b83de 0x65c1fc460d821e 0x6fa307c49506ba 0x71c0f141bf839a)))) (q (q (q (w 0x184e1d184728c23 0xc6230ac3ab03b9 0xeac14f46178592 0x162406881e68c33) (w 0xa7c1d584a307fa 0x186e1e883e7017e 0x186c0a6861907f9 0xa0c14a83e7017e)) (q (w 0x80c11482f70716 0x15ac11a83d1040a 0x161c20040bf85ee 0x172410e812301da) (w 0xc3c0e583fb0472 0xff41e881330bb2 0xbdc05f860303a2 0x9402f83de8247))) (q (q (w 0x1374094801504ce 0xa8412f81d902fe 0x8e406983ab03de 0x6d4114812307ee) (w 0xf4405e81110216 0x7441fe81d507ce 0x9617b80bf0c06 0xeac2ae8473080d)) (q (w 0xff401282330182 0x180c0ea81d107ce 0x9617b8229017e 0x7c202fc3ab0731) (w 0x8040fc40bd846a 0xc0af80f90af6 0x14041fb40bf854e 0x12c41cd80f90247))))) (q (q (q (q (w 0xcb41a081630812 0x125410681f10482 0xa9c05f800703ee 0x2fe07e8035080e) (w 0xccc126805d0a61 0x1761538035017e 0x2fe121820f000d 0xefc17484570805)) (q (w 0x7cc0f681f7017e 0x7ce153805d05be 0x7cc28f85db05a9 0x159202ec2a700ba) (w 0x17411f41f3821e 0x2fc11f405d854e 0x86a05fc2a703ee 0x2fc0f8853103e6))) (q (q (w 0x2fe02e833f054e 0x15ec00e815f000d 0x5ec0b1401d857a 0xd940fc80030036) (w 0x3f407c801d0572 0x17419f81f10436 0x14d200dc2a70666 0x743048403092e)) (q (w 0xfe41ae8373054e 0x1c23a815f07f6 0xccc00d82cd03ee 0x102402e82a7017e) (w 0xcb413d82dc8037 0x127a00dc01b054e 0x7619e82f108f6 0x7400d80ff0a05)))) (q (q (q (w 0xdb200dc2a700ba 0x7616683c302e6 0x1ac02ec3bb000d 0xd2c1668530817f) (w 0x3fc05f832f049a 0xdec07e810f0aca 0x6c22e82a70582 0xc0af80e2817f)) (q (w 0x164c02ec2c100ba 0xa9c07e80ff01f2 0x9418d41f38036 0x15c26c83d083ef) (w 0x81410480070ba2 0x100c16a81f30606 0x2fc204833d03ee 0xfdc02e832f0666))) (q (q (w 0x42408680f901fa 0x35c07580ff021e 0x6c22e82a70582 0x3fe15385f7017f) (w 0x7ce06e860702c5 0x15c1e885d907d9 0xb0406b805d099e 0xfdc18182a70036)) (q (w 0x6140c680d480bb 0x4940b6802701e6 0x15c1e881370242 0xfe420e80e30ba2) (w 0xc0c02e81a302ba 0xcbc0a981f307ee 0x7b410282090696 0x35c16b840705aa)))))) (q (q (q (q (q (w 0x100c00d845d0582 0xb7c07f811b022a 0x168a013c2a7017e 0x9c16681f1067e) (w 0x2fc10d801b08ba 0xa9c05f85db054e 0xa9c05f85da804f 0x7b419f852080bb)) (q (w 0xefc16681f081ab 0x1ac19682f101aa 0x86c16f801b08ba 0x17401382a7017e) (w 0xb34178834a804f 0x9c197824d03e2 0x117405f82df0436 0x102200dc2a70036))) (q (q (w 0x1662013c3fb06e6 0xe8c22a405d832a 0x81416a40bf873e 0x99413383e481ab) (w 0x3ce09f85a681c7 0x59a017c02f0251 0x3fe0bd817700ce 0x11da0c2c13f03c5)) (q (w 0xbc096418d820a 0x7ce00d8404805f 0x31c1e841f987fe 0x8061848470818f) (w 0xff210dc0c103b5 0xd0429540c7818e 0x9061d083cc847f 0x154215cc39b066d)))) (q (q (q (w 0xde416c4337874e 0x4f61d4813c85b3 0x13da1a0c0c10b51 0xe8c2a1439b8736) (w 0x5a61d081688753 0xa821d0c2fd0a69 0xe9426543bb8746 0xdfe1ce837e877f)) (q (w 0xe6a16cc30905b1 0x3141d4439b86de 0xe861b883a0873b 0x131a1d4c3ab0b29) (w 0xd542aa43cd8756 0xfb60bf84ba87cb 0xf7222bc19f03c5 0x8bc1e743dd845e))) (q (q (w 0x59c00180e4879f 0x59e06e82d281cb 0xb42009c01302f5 0x154a168c17b01ba) (w 0xf0c16a40338066 0x17c416042bd857a 0xb5627284a88583 0xe22034c0f500d1)) (q (w 0x11761b08335052a 0x4a20fbc2f703ed 0x53402e447181f2 0x11de17b838a80bb) (w 0xd1617b83450b2d 0x166224fc10f0359 0x40c2f144a9827e 0x131e14583368977))))) (q (q (q (q (w 0x1a265c1c303c9 0x6c2267c15b08c2 0x5740d644d98392 0x15d400c817889cb) (w 0x9fc170401982ba 0x3f427285e689ef 0x1fc04545218386 0x14c613b81b08a57)) (q (w 0x4a29ac14b01a1 0x80c1b64013802a 0x5741a44203840a 0x6cc01684dc840b) (w 0xd2628783e6805b 0xf42016c02d0359 0x3740bb4137826e 0x150e18783f68a1f))) (q (q (w 0xa72006c1f50019 0x6c200455184ca 0xdbc1b8855d880a 0x5ec03f80d08acb) (w 0xb6615282d88ad7 0x15d60e8814d03c5 0x12f22bdc33d06d1 0x8cc0f844bd86ee)) (q (w 0xd6c06c84d48b0f 0x16560e3838689ab 0x168e1bb83750845 0x5ba1adc35b0879) (w 0x102a2d4c15706ae 0x3f4272440b8a02 0x17de0a281e68be3 0x181e0d681730251)))) (q (q (q (w 0x89a30cc14b03cd 0x1832113c1f50616 0xa140f5461b81ba 0xbf41cc4285850e) (w 0x18761848398850f 0x1262016c1010059 0x4140954499820e 0xbf617e85d68c3f)) (q (w 0xda22ebc5d10581 0x43c30b46218592 0x189606585488c47 0x8540fd82490671) (w 0xe0c14f80ab0702 0x1892055c28b053a 0x5a405541fb827e 0xe2c2b182968157))) (q (q (w 0x54073416985ee 0x85612f823081cf 0xe22118c11b0169 0xbc42714249867a) (w 0xe0e0a983ae8673 0x9b42c182ef0a49 0x149615381a885df 0x161a270c4f909c1)) (q (w 0xba418d8563047e 0x1ae0358162847f 0x17a27cc2e90635 0xbb418d462586e6) (w 0x18a607c82e08c4f 0x18ae084811505c1 0xc6c18e82f90b01 0x2f611980bc85f3)))))))) (q (q (q (q (q (q (q (w 0xbc300423385f2 0x180a2c0c0dd05f3 0x81c14b46018ac6 0x15ee1da857b0492) (w 0x18b62b1810b0c05 0xc72173c3c905cd 0xe2a165c2cb046a 0x9b41b6431d8a5e)) (q (w 0x164a1e4c197059a 0xbfc21c452f82be 0x6240ec42ff88da 0xd441aa845088db) (w 0x18be27785088b27 0x2e43178265080d 0x18c609984d08c5f 0x15b2319c101099d))) (q (q (w 0x42426c456d8202 0xc6c08784d88c6b 0xa84114822d07b2 0x27c31a43d9813e) (w 0x99405c80d307b2 0xf66277862f07b6 0x136626c810d0169 0x13bc1a4462f8392)) (q (w 0x324203840904ca 0x4aa1a4c0b907b2 0x40402383d98282 0x18de08781b08c6b) (w 0x12e21f2c30907c9 0x41e08381b1041e 0xe0231cc1c9035d 0xc2420043818afe)))) (q (q (q (w 0x15fe07a80fd07ee 0xda41b6801b0629 0xe6425784b3095a 0xa0218ac34909de) (w 0x97c1b583290a3a 0x176426244b3845e 0x12cc0d980eb08d2 0x27c11781f50542)) (q (w 0x1594200840507fe 0xc541ca837106de 0x13bc05c81a307a2 0x13620d9c0c90692) (w 0x20c05c809f0992 0x121427781b302fe 0x38400340838812 0x6ce1ac8355087a))) (q (q (w 0x65c1b580850c5d 0x814038862e810b 0x20c04f8639010a 0xcfc29c40838692) (w 0x106a042c36b0116 0x116a18ac35d06aa 0x70405544b383ea 0x12bc00d84ac8157)) (q (w 0x14641758402898b 0xc9c1b5825f0b06 0x10040d582e305c2 0x144422d846885c7) (w 0x7d417183330546 0xdc42b2840107fe 0x68c18f84c50156 0xf9c145809106be))))) (q (q (q (q (w 0xe02055c35d0812 0x9f4055840506de 0x70414584ef04fe 0xfb4055c40907ce) (w 0x2e420483e707f2 0xdaa13ec0830692 0xa2c1c042e3855e 0x100a1c0c3e90382)) (q (w 0xc3418183ff079a 0x125c1e684ac87db 0xd741f381c10732 0xdaa22dc0b909de) (w 0xb7c10683270b06 0x12fc0d881190972 0xdc420086050993 0xd2422d836f080a))) (q (q (w 0x177213ec27d0106 0x20c05c827d02fe 0x136614583e684fb 0x20c26c827d07f1) (w 0x464088861684fb 0x147610685828a23 0x149a13ec27d0811 0xe62293c0dd0b6a)) (q (w 0xfdc00c830f0366 0x13bc05184cf000e 0x12fa00cc19702b6 0xf3422544cf82ba) (w 0x84295462f887a 0xdac1028259000e 0x48a295c19702b6 0x6c41f8863306aa)))) (q (q (q (w 0xfc627781b50382 0x11c0808527025d 0xc3c1fb8461000e 0x18ba080c19702b6) (w 0xe641ac8355066e 0x34c26c80b90202 0x133c0cb84ef07e2 0x9ac17940198032)) (q (w 0x14ac22282e104da 0x1a080c15d0356 0x9fc080817900fe 0x65c0ad80d30146) (w 0x40600c836f06e2 0x14ac0d8851d0971 0x1114069810701fa 0xdbc08084cf097e))) (q (q (w 0x8ca00cc01906e2 0x6420440fd829e 0xff41a4808304fa 0xf441cf85ee8033) (w 0x2e4041c40909b2 0xf6a080c0cf0196 0x4be2f7829d04ca 0x6ae1f983cf08e5)) (q (w 0xa2c22a83dd08e5 0x100a097c12f0356 0xf5a0d5c401050e 0x162422f82c9045e) (w 0x9b614f829d04be 0x9f62cc810909d5 0x62143c0bf025d 0x18141cc40198202)))))) (q (q (q (q (q (w 0x2bc05681b10afe 0x102427780d3015f 0xd740b842f386ba 0x21412f83408693) (w 0x8406c834900ea 0x1324083800708d2 0x100420283ff02c2 0x116c1b8836f0aca)) (q (w 0xbcc06480ab07ce 0x6414180b90346 0xfe41fe840902a6 0x2162a8840680eb) (w 0x6414180b900ea 0x9dc25f407589de 0x1d600c80750157 0x177430780af0811))) (q (q (w 0x1d40bf840907fa 0x1d627780190172 0xb8a057c2570409 0x13bc14180b9032e) (w 0x21400c8075015e 0x6427782830172 0x6608080190156 0x1d61ae8359082d)) (q (w 0x9c2042c30f00bd 0xdac1b48251040e 0x2be07a83d88157 0x15a03bc07707bd) (w 0x43c1c541018a2a 0x586285838a820f 0xc6a102c0fb0361 0x18c41e8420785ee)))) (q (q (q (w 0xba42004251880e 0x9c618183090806 0x41a171c1cb093d 0x41e0df8295039a) (w 0x97c2b342f381a6 0x14c42794349876a 0xf3e0e58369821e 0x43c2c543d7867a)) (q (w 0xf5e1eb81cb07bb 0x4021f8c1cb09c5 0x1244084810d0046 0x72c1c581b10506) (w 0xe2c13b81ae8203 0x15c21f9c1cb021b 0x13408044558396 0x59400180050142))) (q (q (w 0x40605c83d707e2 0xbcc08082e307e5 0x72c31b41018032 0xf5e22f82a085e7) (w 0x18021f8c45f053d 0x72c17981b10212 0x116e0e5847687e7 0xe9c21883f304ee)) (q (w 0x6408084698756 0x62423284028203 0xfdc17b840707f2 0x9940e58160893f) (w 0xff405c849f080e 0x40600c8101094a 0xa0401a82db0051 0xe24124838b09be))))) (q (q (q (q (w 0x6fc14a81cd013e 0x10042aa84048053 0xd6178810f09ca 0x43c05184e50365) (w 0x65c01a815b05e6 0xd60e583f7061e 0x22c03f80fb0b95 0x65c2c181f10046)) (q (w 0xa4412b81b100e6 0xe2c1c3810d04ee 0x3ee0cb815b0052 0x3ea0d9c20f05c1) (w 0xa406980350396 0x64080819702b6 0xf5201ac01908d2 0xbcc2f44045808a))) (q (q (w 0x15a07dc1af02ba 0x8dc00380210026 0x454272834703da 0x43c22d811b05f6) (w 0x28c1c5838902b6 0x640e580fb04ee 0x6401a810701a6 0x155422140138202)) (q (w 0x10d202bc5930896 0x164c02b846508ce 0xcd4187810f09ca 0xe241c5845b0ad2) (w 0x5fc25280fb04ee 0x40401a80130396 0x4e00c80b907ee 0x8e201ac2590a71)))) (q (q (q (w 0x15e2b1831b043a 0x3ee1fc846d080d 0x14ca080c5c302f5 0x9c420183ff004a) (w 0xe62012c303061a 0x144a0dfc3ab07da 0xfe411cc40906ba 0xc3c29f4257861e)) (q (w 0x13bc12b83fa84e3 0xde42c8840084af 0xfe414a835d0732 0x95c1fd802501a6) (w 0x95e1d5801307ee 0xe0211cc30f0471 0xfec11c841f06e6 0x4d40fb84028473))) (q (q (w 0x6dc0ed82db8262 0x2e411c83fb07ce 0x95c1d580c907ee 0x2e412841db8026) (w 0x76c25283f707f2 0xfec0db846c8473 0x3241f3840707f2 0x2e40ed84a50472)) (q (w 0xfea0edc3fd0026 0x8541da42398026 0x8542ad8404842b 0x2e4120840884a3) (w 0x90409983d08483 0xd641d483fe8483 0x16bc1b983990806 0xfd41f384090516))))))) (q (q (q (q (q (q (w 0xc3c05c82410192 0x95e0ea84768483 0xf4414a82510806 0x90418780b901a6) (w 0xfdc0ed8239032e 0x85426b840284a3 0x10142008295067a 0x34e05c80d307a2)) (q (w 0x34a10ac57d0769 0x904128837706f2 0xfdc0ed8239032e 0x76e0a781f681a7) (w 0xf9c0db85af0806 0x8e412080d30192 0x1642069c3f70172 0x17cc1e84239852a))) (q (q (w 0x90606980b9080e 0x90406484f107cd 0x90600983fb0172 0xde4202823f0801) (w 0x1894204839906ee 0x4cc1e884950806 0xfec1208131026a 0x34c00983f7061e)) (q (w 0x2042cd836c8027 0x65c0bc81770a6e 0x4e1d580128103 0x1722069c2ef0769) (w 0xba417084f90ac6 0x4e00983fc847f 0x17a120c3dd05c5 0x72c102425186ba)))) (q (q (q (w 0x21c12a8538840b 0x14dc0bd8011011a 0x172418d401180fe 0x6d408e40878ac6) (w 0x9560a7855e823b 0x1c614780710161 0x82428b81750119 0xdac1a181f10792)) (q (w 0x2360cb858306da 0x5d60ea82990ba9 0x5d4046857b01fd 0x3fa046c19703aa) (w 0xdb41b5859b067e 0x8260cb823304d6 0x8ce24e8537000d 0x432051c0a30409))) (q (q (w 0x384104410d85c6 0x16940934205832e 0x3ba093c0ed075e 0x1e60c3818100f2) (w 0x3be1d580c10985 0x9c20c0c1ff0b41 0x6c20c3c3f90756 0x3bc1f3809f08c6)) (q (w 0xffc06c8409061e 0xfe420481870aca 0x1e20c3c3f707f6 0x54c0b8816d00f6) (w 0xd7409080eb035a 0xe2c0b282e280f3 0x1ee13b80a10492 0x48619e83cf09c5))))) (q (q (q (q (w 0xab40b280030581 0x35c03d81af0242 0x1342090c0d907fe 0x48420381070bbe) (w 0x100418783ab00f2 0xf9c060861480f3 0x48620381070312 0x1e20b2c3750809)) (q (w 0xfdc090807b08aa 0x1e60c383fb07f2 0x8cc03dc15d0809 0x4860cb815b06aa) (w 0x56c11984b10109 0x1012042c121032e 0x27c0d7815d0736 0xd041f384010612))) (q (q (w 0x1024042840704ca 0x48404f85708243 0x101c132834107ce 0x432042c0850812) (w 0xf94202409f82ba 0x27e1d58401013e 0xa40088499000d 0xf9a008c19702b6)) (q (w 0x100c11681070a5a 0x9942f885e905d2 0xeac04f8011080e 0xfec00983f7010a) (w 0x1414204401180f2 0xc241fc835d0756 0x4c40fb80298802 0x95203cc1350806)))) (q (q (q (w 0x3640fa82b30586 0x27e1ae801b07fe 0x6c2083c25107f1 0x48630282ed09ee) (w 0x41a0b6c2eb0a51 0x1e420485430242 0x41e1fb81350806 0x13e417482350c05)) (q (w 0x100c1e88079020e 0x4cc09a813107f6 0xd8a03cc3f70022 0xd74259410784ca) (w 0xfdc04283fa8243 0x441fb82db00f2 0x1e60e483e68023 0x89a042c40901de))) (q (q (w 0x3be1e885d9045e 0x17c1b7809f0809 0xfe41ae84090a86 0x100c014813307a2) (w 0xfec04283f7026a 0x86c1f340298022 0xb6c0e681b50756 0xa400883fb07ee)) (q (w 0x12c42b285168053 0xf9c26c80c1037e 0x65c20481b50392 0xa61fb80110052) (w 0x994204834100f1 0x72c0088029080e 0xdfa014c3fb0022 0x100c172853b04be)))))) (q (q (q (q (q (w 0xf9c26c80c1079a 0x101400d84010392 0x183c1ac835507fe 0xe4c0da8409092a) (w 0xd641aa843c80f3 0x440e58078810b 0x1022008c3fb0052 0x1012014c30f0c4a)) (q (w 0xe6420083770672 0x961d580250a9e 0x9940c483ab08b9 0x134a03cc40707f2) (w 0x62403c83e70182 0xfe40148025080e 0x9600883f70756 0xa6008802907ed))) (q (q (w 0x16bc27182e90805 0x153c1bb8401080a 0xf9c06081b700be 0x1e60d183ab011a) (w 0x1464006824704b5 0x360fa8265045a 0xa0c14a856107cd 0x3420182e90716)) (q (w 0x6c1ff82650756 0xde41bb8401080a 0xc3c03c840700be 0x94008801307ee) (w 0xa8c09040258052 0x101400d81a907fe 0x17c1bc83770802 0xa4008830f07f2)))) (q (q (q (w 0x34c202407987ee 0xde41bb8401013f 0xc3c03c819700be 0x1e61fb80110052) (w 0x34201811103ed 0x101400d83ff0756 0x17c1bc83770802 0xfdc1878079080e)) (q (w 0x3601480250022 0xcba012c10b05bd 0xf42014c32d00d6 0x12541ff8403040a) (w 0x4c409a8133090a 0x440d1835907ee 0x177c1a4405f801a 0xcf43108403011a))) (q (q (w 0x121424a860f0346 0x10240dc85d280d7 0x6c20080ed00d6 0x121430783ff080a) (w 0xfdc1ac835500be 0xe4c1cb80110026 0xb240c0400d801a 0x4e08c82de8023)) (q (w 0xeb2006c00d07f9 0x9d41c5401b8476 0xd5c1a9841680bf 0x1ac1ad841a80d7) (w 0x111203cc12300d7 0x2362d1842706f2 0x71c30881090b19 0x3060068079011a))))) (q (q (q (q (w 0x100a069c0ef07fd 0x128c17a80ed874e 0x306060800d0243 0x1ac187808d0731) (w 0x71c12085e88247 0x4d60e883448267 0x4cc0918181860a 0xfdc00680c10332)) (q (w 0x48e2ce85888183 0x1e41b783750891 0x48a03cc4050182 0x112406c82a50b8a) (w 0xe7c20f844108a6 0x2fc0cc806b061e 0xfdc00680c100f2 0x101c117861280d7))) (q (q (w 0xc542aa407987a2 0x10141fb830f0802 0x110c17a84468183 0x48406040d98892) (w 0x442274121801a 0x4841cf83a7017e 0x46060806b055a 0xfea035c1d103c9)) (q (w 0x1402060c40106f2 0xbd41fb8121883a 0x66410a4123801a 0x2e4067845f0242) (w 0x4840cc806a8267 0xfdc00681230266 0xde422341218022 0x30409041238852)))) (q (q (q (w 0x74414882488243 0x128c0cc83b50b06 0x486008800d0242 0x1204084827709d5) (w 0x116a099c1c703ce 0x15e0a682f700ae 0x9f408a82770a99 0x3409081878c22)) (q (w 0x4de09b84028347 0x6a60e383690b29 0xaf406b81370249 0x34c08681a9064e) (w 0x176402b81a30332 0xfdc1878133019e 0x3409081c70022 0x15e0a685848023))) (q (q (w 0x48a069c47f0019 0xb0c20e8501020e 0x5340f381190632 0x3402b80d302fe) (w 0xdcc211405787ee 0xc3c0608398820f 0x78c28880750243 0xfdc0068199029a)) (q (w 0x2e406580cf025e 0x15e008800d00ae 0x15c092c39f0811 0xdc421540578022) (w 0xe7c227413386f2 0x121409081a3874e 0x15e00883f700ae 0x4400c85590019))))))))) (q (q (q (q (q (q (q (q (w 0x664265412180ae 0x6be0d181aa8353 0x6c620083710811 0x6a40d8841d035d) (w 0x440908057001a 0x4600880570032 0x102a02bc19300d5 0xfdc2c9806b824e)) (q (w 0xfdc237806a8243 0x440c985a680d7 0x49e006814d001a 0xc720d4c1d10019) (w 0x117c0d481e3022a 0x15c05c80cf024e 0x6be008800d0326 0x6bc1d382010849))) (q (q (w 0x10040d481e30262 0x15c06785d9024e 0x34008819307ee 0x49e067857680af) (w 0x54c1fb83af07f5 0x100409980810353 0x64c0f481e3036a 0x6be02b800d0022)) (q (w 0x6a40bb82b70bd9 0x1ac09081190632 0x4cc0da83f7061e 0x78c02b8401035e) (w 0x440c981270bb2 0x202035c3f7001a 0x2fc06c842b0706 0x1ac1c683a3073e)))) (q (q (q (w 0xfdc0f481e3036a 0x440c9831100ae 0x17041e84057801a 0x340a6805680d7) (w 0x64c067847e80af 0xfea040c00d0022 0x10042ec81370402 0x15e1fb80570102)) (q (w 0x8cc03f80a30b95 0x4040c9815b038e 0x17643088131061e 0x64c0e381e5019e) (w 0x15c006801107ee 0x340e1805680ff 0x20400c81e48103 0x440c9805700fe))) (q (q (w 0x1ac03c4011801a 0x1fe1bb840480af 0x53411f810b03c5 0xbb404384b88103) (w 0x1364077826c810f 0x2e406580790812 0x20400683f7019e 0x3400880d3019e)) (q (w 0x33c0088081024a 0x7e2040c00d01a6 0x28e1fd80ef06ee 0x28a06cc4850731) (w 0x4406c83f7019e 0x34c04080ed001a 0x8fa040c3f7061e 0x129c06781e10c5a))))) (q (q (q (q (w 0xa2c15c40a385d2 0x10241f38407080a 0x42c2ed82d3054e 0x6d40cc854905da) (w 0x34e067815103ce 0x15a06cc08703cd 0x34c06c80cb0332 0x3400880810146)) (q (w 0x8da051c00d029a 0x16402a82170046 0x9ec0f6854a80ab 0x85c15f82370556) (w 0x5c0b1805b01aa 0x1340018015001e 0x12e401280550062 0x79c0e88119022e))) (q (q (w 0x6640518011019e 0xfc2007c00d0102 0x15a00ac283060a 0x2e403c4025839e) (w 0x664007802503ce 0x2ca007c00d0102 0x77c0f0827504fe 0x34040862b0226)) (q (w 0x52c02b8011001e 0x340408199001e 0x18ac00c81e6801f 0x15cc13b827f0ad2) (w 0x3c00680110386 0x49c0888086801f 0x34008800f0326 0x33c22f82248033)))) (q (q (q (w 0x14dc03e8006804b 0x15ac2e5404d82f2 0x82c012405582f6 0x176400c830f0972) (w 0xfdc08881e9019e 0x34008800f0326 0x1342e180548033 0xc3c08481150366)) (q (w 0x78c06781310bb2 0xfdc00c81e509fe 0x3400781930022 0x3e06283de801b) (w 0x101419e80ab0491 0x74424a8355032a 0xf7c05d83e68023 0x78c0a880d08033))) (q (q (w 0x14d40f1402583ca 0x594200405583ca 0x434290815d00b7 0x582040c1d1032a) (w 0xe6404080c105e2 0x101c13481d10022 0x152008c3df032a 0xc3c00881d1001a)) (q (w 0x3400c811f001a 0x3342404011823e 0x47c00680e307ae 0x74c14a838b05ee) (w 0x206066861880ab 0x20417b814d0999 0x152043c1d302ea 0xc7202ac011032a)))))) (q (q (q (q (q (w 0x74c043811508be 0x74c0f181e5019a 0xf4202ac01100aa 0x2e406181e70296) (w 0x74c1ef8055010f 0xff408f800d0022 0x8bc04083d08023 0x136420440558542)) (q (w 0x38c02a829d0103 0x1560ca811f001a 0x3402a808707bd 0x99c2844055823e) (w 0x47c00683df07a2 0x1540f280b9019a 0x100c26c8336810f 0x21c01280a38812))) (q (q (w 0x3402a81e50172 0x13641634025823e 0x4440e784090146 0x6202ac0250232) (w 0x47c0068055039e 0x30c1ef4025804a 0x941fe405587a2 0x4cc08340118022)) (q (w 0x110c1bc8424804b 0x4cc0128448810f 0x73c01d80b4804b 0x28e06685bc8077) (w 0x2ae1a6834f0879 0x2ac21f835308a1 0x2d60e8859e8157 0x2ee28b80e501fd)))) (q (q (q (w 0xfba008c1d70021 0xbd409a40c386b2 0x32e1d18360818b 0x182a066c1d502d1) (w 0x7d41ff40d383da 0xc04185843a81ab 0x3960e7848881b3 0xfea077c1cf0309)) (q (w 0x11c30f407f80fe 0x3e00783fc8203 0x772082c1050a05 0x232083c2a10626) (w 0xe62046c2a90a5e 0x177c1fe4107820e 0x48404b80068243 0x49e02385b4812f))) (q (q (w 0x10e2099c2ed0b8d 0x10ca09ac30b060e 0x10bc216842105b2 0x48404d8096826f) (w 0x1640118586812f 0xe4023802b00e2 0x6a011c149024e 0x4f4209401b847a)) (q (w 0x4f4226402b87a6 0x110a01cc3db0852 0xff202cc3070602 0x26e20183d1027a) (w 0x864315821d0789 0x4f60a482ca824f 0x100a0a6c2e90ac5 0xeac2184151845a))))) (q (q (q (q (w 0x54414f415b874e 0x2e42fb805482c3 0x5a606f85b082cb 0x76409881b50bc5) (w 0x1dc1fc417783ba 0x4a4073812a80ef 0xb0407c82ac82f7 0x6160a081690252)) (q (w 0x13f20d4c2f70b7d 0xa6a0d7c533022a 0xca0d9c3a304ca 0x9dc22a4033800a) (w 0x18ac088805e836f 0x50c05d405f85e2 0xc6c299831706ca 0xfdc02282008177))) (q (q (w 0x180c2b181310286 0xd0c0ad80bb017a 0x108425284ef070e 0x66c0a1800c808b) (w 0x2ee30185630406 0xf8c0c1818b05cd 0xfdc00684d5026e 0x7c410981270286)) (q (w 0xc6c29982cf085a 0x10cc1bd84150176 0xd0c1c5815b074e 0x108425284ef070e) (w 0x2ec022842e8177 0x56c301856300be 0x129427784e309de 0x11413b83f2808b)))) (q (q (q (w 0x116277838b02b6 0x8fc0ab8321085d 0xd0c19e80bd0866 0x12941c7838d066a) (w 0x4a205dc15b09de 0x66c00685b901ce 0x2ec1c2845906d6 0x1084088810b02d6)) (q (w 0x56c288842d0396 0x2ee2778045094a 0x4442b184910709 0x39e277804502b6) (w 0x8fc06b82b1085d 0xd9405e843301fe 0x10540738343067a 0xc6421682c30176))) (q (q (w 0x42c08881cb0a22 0x1140ad8391071e 0x1140d484a509de 0x1161d584ef02b6) (w 0x13bc02282f702b5 0x50c2e685b8808b 0x2f617486028177 0x5da06bc1430bc9)) (q (w 0x7f415d40e78206 0x3e41ec40ff8a3e 0x4de09f812c824f 0x2c2009c0f90025) (w 0x4fc2f1415780de 0x35a0adc0f50386 0x45425d40d78a22 0x138c2c6416b8232))))))) (q (q (q (q (q (q (w 0x13ea0bbc109022a 0x38c1dd41838312 0x98413183c08317 0x6fe08481e68353) (w 0xa94286825f0a0d 0x1140d541cd83ea 0x1140c080be8357 0x3d40e186068303)) (q (w 0x2220e7c4a9027e 0xe2a029c08b00a6 0x11fc08a80d1015a 0x2260e5827d0c22) (w 0x10141ff81cd0801 0x52c044408b810a 0xe9c00840898c22 0xfdc0d18010815b))) (q (q (w 0x4202ec1cf00ba 0x73c02e83f7017e 0x103c162840c80bb 0x2ac006841107c2) (w 0x60415682bd0022 0x5fc0b981950bce 0x2240ae80c5039e 0x17602e81cf001a)) (q (w 0x126a044c10305bd 0x70c08640ab80ba 0x2ac00880bf00ba 0xa7202ec1cf07ee) (w 0x64c07181650746 0x2ae1c5828301e6 0x2aa081c2730659 0x117c0c540ab83a2)))) (q (q (q (w 0x52e24580b905ee 0xbfc1d1808d0a79 0x4ac0a58047000e 0xbc4087819301b6) (w 0x4fc30682f70c36 0x101c02e80ab01e6 0x7a40a2806a811b 0x39400c80b90326)) (q (w 0x101c2a880ab8172 0x8420a5c08d017e 0x1941a5828103de 0x90c0af817d0662) (w 0x5fc00b82d480cb 0x61200bc0dd05f2 0x5c003804b00ca 0x4a407c802f0506))) (q (q (w 0x38c06e8137027e 0x37409f82f90326 0x159c201401786a2 0xaa409980ab01c6) (w 0x2fc203814b002e 0x6340254065811a 0x7a40f180cf0232 0x4a406d80650326)) (q (w 0x5c09f82a901f2 0x23405f84070296 0x7a4067812e80cb 0x2ac09f819301de) (w 0x59616983d6825f 0x93c122417d817e 0x5cc06885ed0076 0x5f408c81e303ce))))) (q (q (q (q (w 0xbc01980310502 0xa0c055813f000a 0xee04680bf025e 0x12c06d860d02c9) (w 0x38c055813f0076 0x52c00b8065025e 0xee04680bf080e 0x196114831b02a1)) (q (w 0xe7c08c813f053e 0x34607984090516 0xdcc18580c30731 0xe7c06883eb07de) (w 0x30e07980ef0812 0x42c055812901ba 0x4fc02e81950af2 0x4fc06181e281a3))) (q (q (w 0x43c0b340c38156 0xec22f81370256 0x64c07182a1027e 0x2fc20380170186) (w 0x23402e80ab0296 0x28c040401781a2 0x344046814b002e 0x2e4072806a802f)) (q (w 0xe7c2ba84088077 0x65400b83f70022 0xfdc056840280bb 0x4202ec05d002e) (w 0x5c1fb805d0946 0x1884135819a8023 0x5e07e833f0a8e 0x37416085d10b75)))) (q (q (q (w 0x23606f83c280bb 0x1242055c2650195 0x143c00640ad859a 0x30e0df81ac817f) (w 0x222065c33d0659 0x4440bb408982d6 0x38e1d5810681a3 0xe62011c0c90045)) (q (w 0x4d404540ef874a 0x8e04e80228117 0x138a04ec0ab080d 0x72c0f883890442) (w 0x302079c33d059a 0x30408681b10396 0x136c1fc41078362 0x4361ac83fe8217))) (q (q (w 0x5ea097c01107f1 0x14025413781f2 0x3402a40038006 0x1560858406800b) (w 0x2ba061c1c30185 0x3c063800d0092 0x12fc05c80c3012e 0x30e129834a812f)) (q (w 0x2e405180e50009 0x28e0a08100800b 0xfd41f581c10855 0x4061bb83fa81cb) (w 0x9d417884b909c5 0x42e01380c100fe 0x42c03f84ed004d 0x42e1d0840280ff)))))) (q (q (q (q (q (w 0x52e00781c50031 0x52c05c81e7001d 0x52c0a2800e8297 0x4840a285568297) (w 0x842a241658172 0x1a400380218092 0x5940e4856d0282 0x41a034c0b90296)) (q (w 0x65c070414b82a6 0x185c10f84fc81c3 0x114239843482cb 0x5ae117846a82cf) (w 0x7740ec81310239 0x5ce06f82bc823b 0x5e205ec14d0179 0xb2407f414d832e))) (q (q (w 0x96411840ff835e 0x5e600883fc82ef 0x44003807d0341 0x9e419484e682fb) (w 0x31407681608303 0x153414181bf0172 0x442fa81c7021e 0x42419e845682c3)) (q (w 0x6160e3801108f6 0x440f380d10779 0xcd404e40d1838e 0x66408a841d070e) (w 0x71c0f281e702fe 0x5fc04e418b8022 0x2760088199083a 0x165c14183050aa1)))) (q (q (q (w 0x71c04e833509ce 0x101c0cc818b0172 0x138c00a409d8332 0x18442ba81150a9a) (w 0x62c05c80cf013a 0xd9a00ac161038e 0xa0c14680f3055e 0xcf405a82a901da)) (q (w 0xbd412481810196 0x2e40c384eb033e 0x540c281ad01a2 0x5600881c702c2) (w 0x49402282f50945 0x2761998404808b 0x3b205ac31f0189 0x5540d34045808a))) (q (q (w 0xa420240c58376 0x32e02283988053 0x6c419e810309d9 0x72c1e7838681a3) (w 0x344193807f0362 0x4fc2c240d1820e 0x3ce09f855681db 0x34420084850c39)) (q (w 0x40e022815d07ee 0x40c0798069018d 0x3a034c0970172 0x1400c4097801a) (w 0x25e00680970033 0x3b2079c019001d 0x50406340ed8172 0x12140cb810d0b02))))) (q (q (q (q (w 0x3b6079809701da 0x16aa081c1410b01 0x54c0af851b0bfe 0xda092c01107fa) (w 0x3dc023803304f6 0xf40928333009a 0xfec08182a90282 0x25c03481210812)) (q (w 0x31c07981970022 0x1403540338022 0x5142c24005818e 0xfec17e84028207) (w 0x1a40a484010812 0x49604b800501da 0x102420080ed0215 0x54c12680fc81db))) (q (q (w 0xaa40bd80eb0a36 0x10241fd80ed002e 0x40c034803307fa 0x2e404b80f3000a) (w 0x50c2384005824a 0x1a619884048067 0x101204bc2a70809 0xc7c15640eb88ea)) (q (w 0x3f6193840481db 0x1012085c32b0809 0x1141504125864a 0x576022829c827f) (w 0xa7a0b0c2430809 0xcfc202417b808a 0x57e0af84048303 0xaaa0c2c04503b1)))) (q (q (q (w 0x11429f4187863e 0x6362b784048317 0x179a0c9c0450b9d 0x17c42024195863e) (w 0x66e29284048333 0x3ea0cfc4c50809 0xc7c2c940fb808a 0x21618f80848343)) (q (w 0x10120d1c25d0809 0x13a420241a78a5e 0x6c62508404835b 0x39a0ddc0450b59) (w 0xc7c04540e7808a 0x5e00b84048117 0x16a0dfc4cf0809 0x124c202405b863e))) (q (q (w 0x71627684048383 0x4720e3c24b0809 0x1140b5411d808a 0x3460688404808b) (w 0x572002c0050809 0xa0c0bd416b8506 0x22604b80888393 0x32a0e5c07f0195)) (q (w 0xb340d841cd826a 0x1cc031809c839f 0x3b201ac259006a 0x4b409485d701f2) (w 0x5940f8406381ba 0x12dc27e80d304de 0x34e11781ba80e7 0x3b607281bd086d)))))))) (q (q (q (q (q (q (q (w 0x1082094c14b02dd 0x41a072c0ed01ca 0x6d405e40ed82c6 0x62430a81830262) (w 0x4b61768628817b 0x3941fe81210309 0x58e06880ca8297 0x72a06cc0d90395)) (q (w 0x18ac088827f0b6e 0x58a088c075026e 0x446006811100ea 0x18416f82310295) (w 0x1c07c801302fe 0xb34046836d01d6 0x9fc0c081f1013a 0x414106827504f6))) (q (q (w 0x66c04b81a3031a 0x7c40c0806880c3 0xb4c2b1818702be 0x9ec06e80db000e) (w 0x18240198143041a 0xce1768479025a 0x1a622f8613080d 0x81a046c1430b65)) (q (w 0x2040bd40db8286 0x20e03580828103 0x22a0a5c1550761 0x3c40cb806305ae) (w 0x52c0b881a507f2 0x4c4004801f0016 0x29c0008051009e 0x47c0498095014a)))) (q (q (q (w 0x7141aa807f001a 0x261d983fb0506 0x4e420180b507f9 0x4ba005c3b10276) (w 0x64c05483fd097a 0x24062800b00a2 0xfec14181c500fe 0x31419d83228013)) (q (w 0x400d809302b2 0xf2c00480410086 0xfec1e881a903d6 0x7141aa83e70512) (w 0x5ec13182610506 0x1fc1af806b027e 0x6041837b00ae 0x411480db08bd))) (q (q (w 0xf7a000c00d0106 0xf44000806b01a6 0x5440ed84088013 0x6e06781028017) (w 0xb4200fc0eb097d 0x2aa020c00d032e 0x10740d5404386a2 0x1461aa80ca809f)) (q (w 0x120c246802b0831 0x44c01b402b86ba 0x4242c0403781ee 0x15e00681970956) (w 0x612031c05b01a1 0x75405b406b82fe 0x6bc0a84083807a 0x2f4257408b8452))))) (q (q (q (q (w 0x2560dc84fa8127 0x20a013c0270195 0x164065408380de 0x18c2b4807e814b) (w 0x2a613383de814f 0x2b60e280ad0361 0x32a05ac1a10195 0x6541fd40b7883a)) (q (w 0x16c1b783770812 0x8a41df40b5816a 0xfda05ec1bb05d2 0x100c257830f0066) (w 0xe540d0819101c6 0x5e405a80a9080e 0x101c0c783f8818b 0x51c25d40d3818a))) (q (q (w 0xfec07383fd0386 0x12bc18783f70b52 0x2d406983f9092e 0x31607980c500ee) (w 0x6441ce837d0085 0x100a021c3510196 0x7cc1ff83b7017a 0xff40c880430812)) (q (w 0x10e2038011018a 0x3bc083807b0181 0x101c02183fd06a2 0x3140cf8011018a) (w 0xfe4008c011001e 0x2f609480ca8087 0x7cc069c0d50771 0x2f206dc043018a)))) (q (q (q (w 0x10c06d8407031e 0x67c0088077083a 0x29a008c3df018a 0x7c2021c063036e) (w 0x70404e8061003a 0xb74106827b038e 0x10c204401d812e 0x22c09f404386de)) (q (w 0x3a2030c0110152 0xa1431383c7096a 0x544115800b029e 0x4fc2b383d10452) (w 0xd7c054804502ba 0x2141ff80d50022 0x2e03084ad00c2 0x44054816b0389))) (q (q (w 0x6b413f84b8808b 0x34403f86050332 0x43402284090196 0x2e030800b0022) (w 0x18400580d307f1 0x4da005c061095a 0x3c00540118286 0x1fa005c00b0032)) (q (w 0x2c1ef400f8086 0x6602a80e68017 0x3e05a800f00a1 0x661fe80330031) (w 0x1022021c093092d 0x1541fc8043012a 0x101c00c83fb0066 0x23424b84af07fa)))))) (q (q (q (q (q (w 0x2c00684af092e 0xf40384019801e 0x5b400381f10132 0x52409e802302d2) (w 0x48405c800f092e 0x2c0068019018e 0x32007c00f095e 0x3c0c3800b0c12)) (q (w 0x12b408080ca8033 0xad2021c00f010a 0x6402185fb0416 0x3c0c3800b001a) (w 0x16c04281cc8033 0x2a007c00f0032 0x5fc055401983f6 0x7a424584070982))) (q (q (w 0x40a280cf0036 0x34007835503f6 0x2c006815b0016 0x186c2c7400f801e) (w 0xa5c2c181ce8087 0x3c00581c502ea 0x2740338052808b 0x17e401a80c3000e)) (q (w 0x5cc13d8127033a 0x1743048029020a 0x34007809705ba 0x123a01ac00b0002) (w 0x5a4003817d02be 0x3740a0802f05f2 0x67c05b4051801e 0x16e007802500a7)))) (q (q (q (w 0x48c04382650acd 0x16c0ed8059016e 0x4006803500a2 0x160201ac1210016) (w 0x3c00b405b832e 0x2c006814100b6 0x7141488582802f 0x186007800b015a)) (q (w 0x62c1f484c70831 0x5c02c80610812 0xd403f801d00b6 0x2c000800d0282) (w 0x3ea01ac00f0242 0x5dc1a540598372 0x17e416f827f04ea 0x3e402e80290026))) (q (q (w 0x34007809705ba 0x13d421440138016 0x42c14080910c26 0x102402585eb02a6) (w 0xbc14982290b92 0x133418d84e1019a 0x1740bc800f0286 0x3406e85bb0c36)) (q (w 0xa5402140298016 0xe2017c00b001a 0x117c01784090c26 0x5e402880c70052) (w 0xa601a800b001a 0xbe00180ed009d 0x32404185530165 0xbc1c5810f0016))))) (q (q (q (q (w 0x43c08a811b0256 0xa540ea82570716 0x1502017c00b001a 0xa0c047817b0452) (w 0x10e02c83fa8073 0x10c1ea822f02cd 0x13e04c81568087 0x8c0b48039000e)) (q (w 0xd402180c9007a 0x2c00681430812 0x1c047804e8087 0x8401e8023027a) (w 0x50c02180b9018e 0x29401a800b001a 0xa420e802f004a 0xa02009c0350026))) (q (q (w 0x1c085847d0062 0x15c05f808f02be 0x65c07083c900ba 0x8e005800d001e) (w 0x12c01880390501 0x148c2a980df024a 0x1cc31180030c1a 0xb240a180bb0632)) (q (w 0x14005800d01fe 0x292001c045001e 0x1403f80030056 0x114005800d003a) (w 0x4c01a800f0046 0x137403785fc8007 0x8b40e480b30162 0x341ae841908fa)))) (q (q (q (w 0x9601e800b0192 0x9420183a10ab9 0xc0a08169002e 0x2c006801d000a) (w 0x3c01180450812 0x472001c013006a 0xe2c026811702fe 0x124003827502be)) (q (w 0xbc409380a305c2 0x409083fd01f2 0x8e4005800d001e 0x57c035804c800b) (w 0x49c0518049000e 0x409083fd01ca 0x3c002800b001a 0x31c0998068800b))) (q (q (w 0x4e001800b001a 0x57c03e809900d9 0x28c010800702c2 0x1400980c90282) (w 0x16007800b001a 0x2c006805f026d 0x9a002c003000a 0xc237800f033e)) (q (w 0x27c0054005800a 0x57c0264013801e 0x118400780a3000e 0x2c0cb800d0016) (w 0x10407e8104802f 0x5340af8033000e 0x340cb8461001e 0x26c1fd401d8016))))))) (q (q (q (q (w 0x1f4003820f025a 0x102400b80c7003a 0x340cb84610026 0x32009c0050016) (w 0x1d406c800b0022 0x1600180050026 0x1409a80c10195 0x121a008c00308de)) (q (w 0x121a009c0470282 0x88c01f820b006e 0xf4423e822f044e 0x35400380130012) (w 0xaa40d3813507fe 0x11840078003000a 0x2c0068011032e 0x4c03a80ca8027))) (q (q (w 0x1fc0018005026a 0x2840df40038022 0x1ec01685eb000e 0x16005800d001e) (w 0x2c006800f0111 0x12402380ea800f 0x14a008c00f015e 0x4403c4013801e)) (q (w 0x340098011820e 0xc00380050016 0x1242f0801e802f 0x3d431a80af0282) (w 0x76005800d001e 0x3424280d70149 0x1c06880050016 0x1e0018017001e)))) (q (q (q (w 0x4400580e70019 0x341fe80550026 0x4600180050016 0x3c005819f0221) (w 0x440018005000e 0x1400e80c6800b 0x19404040038006 0x33c0f3848b0232)) (q (w 0x2c0068001028a 0x7414340018006 0x3400c8001002a 0x22000c0030016) (w 0x64000801b02b6 0x6001800b001a 0x101c03284d90365 0x6424581190812))) (w 0xec0a2801b0bee 0x3400180010172 0x16 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2082677 : (runProg 5 (evenMask 217) (s2082677,get4 s2082677 0) p2082677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h15 h31 h86 h95 h109 h111 h125 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2082677 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1828 98),(R (R Z3976 u15 15) u79 79),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z598,(R (R u109 Z2327 109) u125 125),Z598,Z598⟩,⟨Z1063,(R u63 (R u39 Z2814 39) 63),Z1063,Z1063⟩,⟨Z1395,(R Z3200 u190 190),Z1395,Z1395⟩⟩,⟨⟨Z172,(R u98 Z1948 98),Z4050,Z172⟩,⟨(R u109 Z663 109),(R (R u48 (R Z2460 u47 47) 48) u176 176),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1151 u31 31) u151 151),(R Z2934 u185 185),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R (R Z1446 u84 84) u90 90),(R u63 Z3268 63),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u39 Z304 39),(R u109 Z2096 109),Z4157,(R u39 Z304 39)⟩,⟨(R u48 Z793 48),(R (R Z2646 u119 119) u123 123),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u86 Z1211 86),Z2997,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1516,Z3641,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z440 65),(R u48 (R u43 Z2224 43) 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z963,(R (R Z2750 u119 119) u125 125),Z963,Z963⟩,⟨Z1280,(R Z3094 u188 188),Z1280,Z1280⟩,⟨Z1649,Z3922,Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u98 Z1841 98),(R (R Z3980 u15 15) u79 79),(R u1 Z90 1)⟩,⟨Z614,(R u48 Z2344 48),Z614,Z614⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u63 Z2821 63),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1401,(R (R Z3226 u125 125) u128 128),Z1401,Z1401⟩⟩,⟨⟨(R u1 Z207 1),Z2011,Z4063,(R u1 Z207 1)⟩,⟨Z691,(R (R (R Z2537 u81 81) u97 97) u114 114),Z691,Z691⟩,⟨(R (R Z1177 u95 95) u119 119),Z2948,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1478,(R u63 Z3273 63),Z1478,Z1478⟩⟩,⟨⟨Z332,(R u34 Z2137 34),Z4161,Z332⟩,⟨Z814,Z2678,Z814,Z814⟩,⟨Z1218,(R (R Z3016 u90 90) u114 114),Z1218,Z1218⟩,⟨(R u86 Z1534 86),Z3817,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u65 Z449 65),(R u48 Z2242 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z974 18),Z2781,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),(R (R Z3119 u123 123) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3944,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1901 u97 97) u103 103),Z4032,(R u65 Z117 65)⟩,⟨Z618,(R u109 Z2363 109),Z618,Z618⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2859,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1413,(R u63 Z3234 63),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z233 65),(R u48 Z2031 48),Z4075,(R u65 Z233 65)⟩,⟨Z719,(R Z2616 u179 179),Z719,Z719⟩,⟨Z1182,(R (R Z2961 u123 123) u125 125),Z1182,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),Z3328,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z377 u136 136),(R u98 Z2154 98),Z4165,(R Z377 u136 136)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2696 u84 84) u114 114),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1228,(R u63 (R u43 Z3024 43) 63),Z1228,Z1228⟩,⟨(R u86 Z1541 86),(R (R Z3897 u15 15) u79 79),(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨Z498,(R (R Z2271 u107 107) u112 112),Z498,Z498⟩,⟨(R (R Z1046 u17 17) u22 22),(R u86 Z2788 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z3126 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3958,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1936 98),Z4046,(R u65 Z128 65)⟩,⟨(R u109 Z651 109),Z2375,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2907 u119 119) u128 128),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1439,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1439,Z1439⟩⟩,⟨⟨Z275,(R (R Z2059 u103 103) u112 112),Z4153,Z275⟩,⟨Z777,Z2630,Z777,Z777⟩,⟨Z1199,(R Z2989 u50 50),Z1199,Z1199⟩,⟨Z1504,Z3525,Z1504,Z1504⟩⟩,⟨⟨Z403,(R u98 Z2163 98),Z403,Z403⟩,⟨Z935,(R Z2722 u181 181),Z935,Z935⟩,⟨Z1254,(R u63 (R u43 Z3035 43) 63),Z1254,Z1254⟩,⟨(R (R Z1629 u31 31) u160 160),Z3914,(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩,⟨⟨(R u43 Z528 43),(R u109 Z2309 109),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u86 Z1053 86),(R u86 Z2795 86),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3139 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z3964 u15 15) u79 79),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1836 98),(R (R Z3977 u15 15) u79 79),(R u65 Z25 65)⟩,⟨Z603,Z2329,Z603,Z603⟩,⟨Z1064,(R u63 Z2815 63),Z1064,Z1064⟩,⟨Z1397,(R Z3201 u190 190),Z1397,Z1397⟩⟩,⟨⟨Z185,(R (R (R u39 Z1979 39) u47 47) u167 167),Z4060,Z185⟩,⟨(R u109 Z664 109),Z2488,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z2935 u185 185),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1447,(R u63 (R u48 Z3270 48) 63),Z1447,Z1447⟩⟩,⟨⟨(R u39 Z307 39),(R u109 Z2109 109),Z4158,(R u39 Z307 39)⟩,⟨(R u48 Z795 48),Z2647,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u86 Z1212 86),Z3003,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u86 Z1528 86),Z3706,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R u65 Z441 65),(R u48 (R u43 Z2228 43) 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2752 u119 119) u125 125),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z3096 u188 188),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3925,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1852,Z4018,(R u1 Z91 1)⟩,⟨Z615,(R u48 Z2345 48),Z615,Z615⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u63 (R u39 Z2823 39) 63),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1402,(R (R Z3227 u125 125) u128 128),Z1402,Z1402⟩⟩,⟨⟨(R u65 Z226 65),(R u48 (R u39 Z2016 39) 48),Z4064,(R u65 Z226 65)⟩,⟨(R Z694 u142 142),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z694 u142 142),(R Z694 u142 142)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2958,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1490,(R u63 (R u48 Z3274 48) 63),Z1490,Z1490⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z2145 98),Z4162,(R (R Z348 u79 79) u103 103)⟩,⟨Z815,Z2679,Z815,Z815⟩,⟨(R u86 Z1222 86),(R (R Z3017 u90 90) u114 114),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u86 Z1535 86),Z3848,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u65 Z452 65),Z2265,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1023,Z2782,Z1023,Z1023⟩,⟨Z1341,(R (R Z3120 u123 123) u128 128),Z1341,Z1341⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3945,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1905,Z4034,(R u65 Z125 65)⟩,⟨Z624,(R u109 Z2364 109),Z624,Z624⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2869,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1426,(R u63 Z3237 63),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z237 65),Z2053,Z4076,(R u65 Z237 65)⟩,⟨Z721,(R Z2619 u179 179),Z721,Z721⟩,⟨Z1190,(R (R Z2964 u123 123) u125 125),Z1190,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),Z3488,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z384,(R u98 Z2157 98),Z4166,Z384⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2697 u84 84) u114 114),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1235,(R u63 Z3029 63),Z1235,Z1235⟩,⟨Z1542,Z3901,Z1542,Z1542⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u111 (R u109 Z2303 109) 111),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u86 Z2789 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1369,(R u63 Z3128 63),Z1369,Z1369⟩,⟨Z1746,Z3959,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1937 98),Z4047,(R u65 Z129 65)⟩,⟨Z652,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z652,Z652⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2909 u119 119) u128 128),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R u63 Z3265 63),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u86 Z281 86),(R u43 Z2067 43),Z4154,(R u86 Z281 86)⟩,⟨(R u48 Z790 48),(R (R Z2641 u119 119) u123 123),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1201,(R Z2991 u50 50),Z1201,Z1201⟩,⟨Z1506,Z3613,Z1506,Z1506⟩⟩,⟨⟨Z405,(R (R (R u43 Z2191 43) u47 47) u171 171),Z405,Z405⟩,⟨Z960,Z2736,Z960,Z960⟩,⟨Z1273,(R u63 Z3036 63),Z1273,Z1273⟩,⟨(R (R Z1630 u31 31) u160 160),Z3916,(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩,⟨⟨(R u43 Z532 43),(R u111 (R u109 Z2313 109) 111),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u86 Z1057 86),(R u86 Z2799 86),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3177,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1810 34),(R (R Z3965 u15 15) u79 79),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1837 98),(R (R Z3978 u15 15) u79 79),(R u65 Z28 65)⟩,⟨Z604,(R u48 Z2341 48),Z604,Z604⟩,⟨Z1065,(R u63 Z2817 63),Z1065,Z1065⟩,⟨Z1398,(R (R Z3224 u125 125) u128 128),Z1398,Z1398⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R u39 Z1982 39) u47 47) u167 167),Z4061,(R (R Z190 u66 66) u84 84)⟩,⟨Z680,Z2499,Z680,Z680⟩,⟨(R (R Z1154 u31 31) u151 151),Z2946,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1469 u31 31) u157 157),(R u63 Z3271 63),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z2114 u97 97) u107 107),Z4159,(R u39 Z310 39)⟩,⟨(R u48 Z796 48),Z2652,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1216,(R (R Z3013 u90 90) u114 114),Z1216,Z1216⟩,⟨Z1529,Z3756,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z443 65),(R u48 (R u43 Z2229 43) 48),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z2755,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z3112,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3938,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u109 Z1886 109),Z4028,(R u1 Z99 1)⟩,⟨Z616,(R u109 Z2361 109),Z616,Z616⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u63 Z2824 63),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1403,(R u63 Z3232 63),Z1403,Z1403⟩⟩,⟨⟨(R u65 Z231 65),(R u48 (R u39 Z2019 39) 48),Z4073,(R u65 Z231 65)⟩,⟨Z701,(R (R (R Z2539 u81 81) u97 97) u114 114),Z701,Z701⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2959 u123 123) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3317,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z2151 98),Z4163,(R (R Z352 u79 79) u103 103)⟩,⟨Z817,Z2681,Z817,Z817⟩,⟨(R u86 Z1223 86),(R u63 Z3019 63),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z1536,Z3866,Z1536,Z1536⟩⟩,⟨⟨Z455,Z2269,Z455,Z455⟩,⟨Z1038,(R u86 Z2783 86),Z1038,Z1038⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z3122 u123 123) u128 128),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R u98 Z1736 98),Z3946,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1917 34),Z4035,(R u65 Z126 65)⟩,⟨Z626,(R u109 Z2365 109),Z626,Z626⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2897,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1427,(R u63 Z3238 63),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z239 65),Z2056,Z4077,(R u65 Z239 65)⟩,⟨Z722,(R Z2620 u179 179),Z722,Z722⟩,⟨Z1191,Z2965,Z1191,Z1191⟩,⟨Z1500,Z3496,Z1500,Z1500⟩⟩,⟨⟨Z400,(R u98 Z2158 98),Z4167,Z400⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R Z2699 u84 84) u114 114),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1242,(R u63 (R u43 Z3030 43) 63),Z1242,Z1242⟩,⟨(R u86 Z1546 86),Z3903,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨Z512,(R u111 (R u109 Z2304 109) 111),Z512,Z512⟩,⟨(R u86 Z1051 86),Z2793,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1381,(R u63 Z3135 63),Z1381,Z1381⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3960,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1942 98),Z4048,(R u65 Z130 65)⟩,⟨(R u109 Z653 109),(R (R u48 (R Z2458 u47 47) 48) u176 176),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u86 Z1126 86),(R (R Z2910 u119 119) u128 128),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u63 Z3266 63),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u86 Z287 86),(R u43 Z2080 43),Z4155,(R u86 Z287 86)⟩,⟨Z791,(R (R Z2642 u119 119) u123 123),Z791,Z791⟩,⟨Z1202,Z2992,Z1202,Z1202⟩,⟨Z1510,Z3632,Z1510,Z1510⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R u43 Z2195 43) u47 47) u171 171),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z961,(R (R Z2747 u119 119) u125 125),Z961,Z961⟩,⟨Z1274,(R u63 (R u43 Z3037 43) 63),Z1274,Z1274⟩,⟨(R (R Z1631 u31 31) u160 160),Z3917,(R (R Z1631 u31 31) u160 160),(R (R Z1631 u31 31) u160 160)⟩⟩,⟨⟨Z541,(R u111 (R u109 Z2315 109) 111),Z541,Z541⟩,⟨(R u86 Z1058 86),(R u63 Z2808 63),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3184,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),(R (R Z3966 u15 15) u79 79),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1839 98),(R (R Z3979 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z612,(R u48 Z2343 48),Z612,Z612⟩,⟨Z1069,(R u63 (R u39 Z2820 39) 63),Z1069,Z1069⟩,⟨Z1399,(R (R Z3225 u125 125) u128 128),Z1399,Z1399⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u39 Z1983 39) u47 47) u167 167),Z4062,(R u1 Z206 1)⟩,⟨Z681,Z2525,Z681,Z681⟩,⟨(R (R Z1155 u31 31) u151 151),Z2947,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨(R (R Z1470 u31 31) u157 157),(R u63 (R u48 Z3272 48) 63),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z329,(R u34 Z2122 34),Z4160,Z329⟩,⟨(R u48 Z797 48),(R Z2673 u50 50),(R u48 Z797 48),(R u48 Z797 48)⟩,⟨Z1217,(R (R Z3015 u90 90) u114 114),Z1217,Z1217⟩,⟨Z1530,Z3799,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z446 65),(R u48 (R u43 Z2230 43) 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2779 u22 22) u50 50),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3118 u123 123) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z3940 u15 15) u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z1898 109),Z4030,(R u65 Z115 65)⟩,⟨Z617,(R u109 Z2362 109),Z617,Z617⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u63 (R u39 Z2826 39) 63),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1404,(R u63 Z3233 63),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z232 65),(R u48 (R u39 Z2020 39) 48),Z4074,(R u65 Z232 65)⟩,⟨Z713,(R Z2615 u179 179),Z713,Z713⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3327,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z375 u136 136),(R u98 Z2152 98),Z4164,(R Z375 u136 136)⟩,⟨Z820,Z2690,Z820,Z820⟩,⟨(R u86 Z1224 86),(R u63 Z3023 63),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u86 Z1540 86),Z3896,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨Z486,(R (R Z2270 u107 107) u112 112),Z486,Z486⟩,⟨Z1039,Z2787,Z1039,Z1039⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3125 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R u98 Z1739 98),Z3955,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1932 98),Z4044,(R u65 Z127 65)⟩,⟨Z650,Z2374,Z650,Z650⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2906 u119 119) u128 128),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1430,(R u63 Z3241 63),Z1430,Z1430⟩⟩,⟨⟨Z244,(R (R Z2058 u103 103) u112 112),Z4078,Z244⟩,⟨Z723,Z2624,Z723,Z723⟩,⟨Z1192,Z2966,Z1192,Z1192⟩,⟨Z1503,Z3517,Z1503,Z1503⟩⟩,⟨⟨Z402,(R u98 Z2160 98),Z402,Z402⟩,⟨Z917,Z2700,Z917,Z917⟩,⟨Z1248,(R u63 Z3031 63),Z1248,Z1248⟩,⟨Z1606,Z3912,Z1606,Z1606⟩⟩,⟨⟨(R u43 Z522 43),(R u111 (R u109 Z2306 109) 111),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u86 Z1052 86),(R u86 Z2794 86),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3137 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1782,(R (R Z3963 u15 15) u79 79),Z1782,Z1782⟩⟩⟩,⟨⟨⟨Z147,(R u98 Z1943 98),Z4049,Z147⟩,⟨(R u109 Z654 109),(R (R u48 (R Z2459 u47 47) 48) u176 176),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1129,Z2912,Z1129,Z1129⟩,⟨(R (R Z1444 u84 84) u90 90),(R u63 (R u48 Z3267 48) 63),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z300,(R (R Z2089 u33 33) u45 45),Z4156,Z300⟩,⟨(R u48 Z792 48),(R (R Z2645 u119 119) u123 123),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u86 Z1210 86),Z2994,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1513,Z3639,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z434 65),Z2223,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z962,(R (R Z2748 u119 119) u125 125),Z962,Z962⟩,⟨Z1277,Z3071,Z1277,Z1277⟩,⟨Z1643,(R (R Z3919 u15 15) u79 79),Z1643,Z1643⟩⟩,⟨⟨Z546,(R u111 (R u109 Z2317 109) 111),Z546,Z546⟩,⟨(R u86 Z1059 86),(R u63 Z2811 63),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1394,(R Z3199 u190 190),Z1394,Z1394⟩,⟨(R u98 Z1827 98),(R (R Z3975 u15 15) u79 79),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2082677 ok2082677)
