import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 14362280022) (lf 548875) (lf 548875)) (lf 1482925) (lf 14832738445) (lf 68727597867093)) (node (lf 2080497671) (lf 1450033) (lf 7852499029) (lf 1056893)) (node (lf 47832446984211) (lf 8120639543) (lf 1135030266232406172) (lf 131951059927056)) (node (lf 103914386186381) (lf 614467) (lf 130307900137643) (lf 15436374118))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 1712209) (lf 7986896999)) (node (lf 79724190736521) (lf 32439284441139) (lf 4353854987594686316566) (lf 3244315)) (node (lf 118209782145171) (lf 67624059232299) (lf 576514084926357536) (lf 133051108442136)) (node (lf 423355409148067854) (lf 127007486189767) (lf 139104127639725) (lf 123157516910646))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 132505178595529) (lf 8255332443)) (node (lf 7674638256168252833928) (lf 1482805) (lf 123159665246360) (lf 3293509)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 133056612294818) (lf 10469965852)) (node (lf 2214830105) (lf 15638012103) (lf 909415) (lf 131953878499386))) (node (node (lf 112710479093899) (lf 11879686285) (lf 1728595) (lf 139104597278908)) (node (lf 7748434236364146507923) (lf 1499191) (lf 53332555816989) (lf 3342709)) (node (lf 87421711769739) (lf 139100905906333) (lf 1908841) (lf 10604183582)) (node (lf 725166411895472272) (lf 129206509461643) (lf 4501537042520553046098) (lf 13825163342)))) (node (node (node (node (lf 1335431) (lf 15435874394) (lf 1335431) (lf 1335431)) (lf 3691307015) (lf 4058707078566841499718) (lf 139104664576213)) (node (lf 87420906365067) (lf 925745) (lf 1810645) (lf 8657969249)) (node (lf 47832446984199) (lf 8120639541) (lf 6510338127) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 16241279077) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 62128917192783) (lf 7986798647)) (node (lf 114908697059465) (lf 92487031301390908245950482) (lf 118211661586583) (lf 3309861)) (node (lf 6715326495144419672198) (lf 549472143847866410) (lf 15101304993) (lf 10940022812)) (node (lf 10671546511) (lf 127007083520135) (lf 1135039063399415980) (lf 131953610063926))) (node (node (node (lf 13624254603) (lf 138554706460786) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 132505178595473) (lf 8255135803)) (node (lf 5570224147) (lf 4094107701) (lf 51133398212635) (lf 3342667)) (node (lf 50029859676187) (lf 4094074909) (lf 958565) (lf 100066161770526)) (node (lf 6509830169) (lf 1908937) (lf 132507057856721) (lf 13825065027))) (node (node (lf 112711552966797) (lf 15906218125) (lf 63227757748243) (lf 1056879)) (node (lf 99516339658901) (lf 531455546046693398) (lf 68725987057749) (lf 83572547584016)) (node (lf 102815008776339) (lf 1532063) (lf 132506789404841) (lf 12482723875)) (node (lf 417827) (lf 128656686538890) (lf 134706483716307) (lf 128656685744206)))) (node (node (node (node (lf 89070240874630) (lf 983130) (lf 89070240874630) (lf 89070240874630)) (lf 127005875314855) (lf 114912858300615) (lf 138554908754132)) (node (lf 113810124972175) (lf 7583703057) (lf 14832803989) (lf 3187075)) (node (lf 118207768879251) (lf 101717107974297) (lf 6376087583) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 14228750536) (lf 68727060930667) (lf 1335416))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 62128917192777) (lf 4722911483303528562744)) (node (lf 114910844559501) (lf 133603213615283) (lf 15101255881) (lf 3162419)) (node (lf 84122774184073) (lf 12685107379) (lf 1859683) (lf 113260167282716)) (node (lf 18144022470673) (lf 127008023044231) (lf 7584211051) (lf 12482797626))) (node (node (lf 11476885643) (lf 1417261) (lf 132506252353737) (lf 4722929499901061333052)) (node (lf 12013707411) (lf 12148170901) (lf 4501428942933745877066) (lf 3318163)) (node (lf 50029859659795) (lf 8389107741) (lf 4353927054535982366758) (lf 117658348077086)) (node (lf 123705863954589) (lf 50033081294923) (lf 132506990739664) (lf 827459))) (node (node (lf 1171471) (lf 3288653839) (lf 133604958691475) (lf 1007711)) (node (lf 1237015) (lf 101717107957927) (lf 139103322218701) (lf 100065222246416)) (node (lf 837756402579759242) (lf 4094107681) (lf 1925227) (lf 13825761358)) (node (lf 1466531) (lf 14027432139) (lf 134156727894226) (lf 138552290541646)))) (node (node (node (node (lf 4764852231) (lf 128657893703776) (lf 4764852231) (lf 4764852231)) (lf 1035920284480454790) (lf 936862535504150670) (lf 8121147507)) (node (lf 927820697673220230) (lf 131953275011240) (lf 47834326425623) (lf 3326211)) (node (lf 100615582834823) (lf 1531963) (lf 1843297) (lf 123155503644696)) (node (lf 17044242358287) (lf 56630687948871) (lf 139104396091627) (lf 12214362166))) (node (node (node (lf 900812294115631238) (lf 131957099724906) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831877675) (lf 123709085573325) (lf 8389615723)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 15101141145) (lf 3277117)) (node (lf 12416393367) (lf 12550758555) (lf 106994141370980030466244642) (lf 126454307012636)) (node (lf 2214846489) (lf 1646665) (lf 7449960551) (lf 123157785346106))) (node (node (lf 86321394720907) (lf 12684992683) (lf 8855446076609906966728) (lf 139104664395965)) (node (lf 14161207443) (lf 12685058197) (lf 1810525) (lf 3342691)) (node (lf 50031738707987) (lf 103916399599773) (lf 127558852821158) (lf 126454441230366)) (node (lf 88521223381137) (lf 99740291233316286277107722) (lf 132506722107568) (lf 16241279043))) (node (node (lf 5301739535) (lf 60476361097254) (lf 133055135768722) (lf 576527830432464990)) (node (lf 47830836387863) (lf 3825655861) (lf 139103053652125) (lf 9664413712)) (node (lf 121506840682651) (lf 70372771168288) (lf 4501501009324950503466) (lf 1335386)) (node (lf 1417379) (lf 14832771277) (lf 133605831098546) (lf 126458199326806))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138552827412566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 98967590600866) (lf 15906480269) (lf 68727597867061)) (node (lf 43432789794823) (lf 401453) (lf 1745107) (lf 8658034801)) (node (lf 30238650327047) (lf 66524279136297) (lf 1135028616360984732) (lf 133050571571216)) (node (lf 121506572230797) (lf 680003) (lf 129207851638955) (lf 15704342563))) (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 53331750412365) (lf 7986896983)) (node (lf 97316511015053) (lf 63225610018867) (lf 14430134471) (lf 3178789)) (node (lf 118208171532423) (lf 67624059232283) (lf 4722803383716721328160) (lf 10201530392)) (node (lf 10805829783) (lf 113812943986823) (lf 139104396091597) (lf 12214640694))) (node (node (node (lf 2885902347) (lf 16107110512) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 114912858284177) (lf 8255332411)) (node (lf 1204243) (lf 3825639475) (lf 123159531028632) (lf 3342661)) (node (lf 1269787) (lf 4094124061) (lf 827491) (lf 138548935098396)) (node (lf 2214830097) (lf 13490512009) (lf 909391) (lf 133053390143546))) (node (node (lf 95118293082253) (lf 15906250925) (lf 50033618231379) (lf 139104060407996)) (node (lf 86321931657363) (lf 65424767508519) (lf 51133398294557) (lf 3252619)) (node (lf 102815008792731) (lf 851282596235411612) (lf 66528037642343) (lf 138549069316126)) (node (lf 1008894837821505688) (lf 128656686547147) (lf 4501537042520553046066) (lf 123159127523406)))) (node (node (node (node (lf 1204363) (lf 15704342618) (lf 1204363) (lf 1204363)) (lf 6912663591) (lf 4058707078566841499662) (lf 139104664576181)) (node (lf 113809185431691) (lf 7583703057) (lf 2007253) (lf 1056881)) (node (lf 84023517438318590189256710) (lf 8120639529) (lf 6510338079) (lf 86871619387416)) (node (lf 8117414157133615939732) (lf 1679561) (lf 129758144315562) (lf 16241279011))) (node (node (node (lf 13355901063) (lf 983141) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 53331750412305) (lf 7986667575)) (node (lf 97317584773263) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3326245)) (node (lf 7896026202252887867526) (lf 549472143847866394) (lf 123709890896033) (lf 100066027552796)) (node (lf 720663361889681550) (lf 127008023109831) (lf 1080994218401956012) (lf 133053121708086))) (node (node (node (lf 10403045515) (lf 16912449656) (lf 10403045515) (lf 10403045515)) (lf 837764100167843978) (lf 132506252353741) (lf 2072701)) (node (lf 3422773267) (lf 7852236853) (lf 67626206978075) (lf 3244369)) (node (lf 32437539397651) (lf 8389107765) (lf 1892455) (lf 102265185058846)) (node (lf 6509830161) (lf 1646729) (lf 132507057856689) (lf 14362001475))) (node (node (lf 774704907479523466) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 1056863)) (node (lf 117108525703317) (lf 531455546046595094) (lf 68725987057741) (lf 85771570872336)) (node (lf 102815008776331) (lf 1499295) (lf 132506789159081) (lf 12483584058)) (node (lf 811043) (lf 1679437) (lf 134706483716275) (lf 131955220676686)))) (node (node (node (node (lf 1105927) (lf 16912449626) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 114912858300559) (lf 138554908754100)) (node (lf 113810124955787) (lf 132503030833297) (lf 16443416725) (lf 3227907)) (node (lf 87421443301511) (lf 101717107875993) (lf 6376054863) (lf 113259898847256)) (node (lf 1302559) (lf 1630279) (lf 68727060930637) (lf 16912449571))) (node (node (node (lf 92919001325703) (lf 133056342933606) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 53331750363153) (lf 576527280676700216)) (node (lf 114910844559497) (lf 133602810945683) (lf 15101255833) (lf 3277107)) (node (lf 10268893333) (lf 12685107371) (lf 63229100089443) (lf 117658213859356)) (node (lf 2214846493) (lf 963883583378350214) (lf 7584211047) (lf 113262180548666))) (node (node (lf 13624369291) (lf 4094009387) (lf 123709085524113) (lf 4722929499901061201980)) (node (lf 14161191059) (lf 16443154611) (lf 4501428942933745877018) (lf 3162467)) (node (lf 32437673615371) (lf 95509714816837451367415836) (lf 4353927053985891008550) (lf 10603937822)) (node (lf 88521357598865) (lf 58829979639883) (lf 132506990739632) (lf 15435874371))) (node (node (lf 17043571204107) (lf 7449485351) (lf 133605092909203) (lf 974959)) (node (lf 17044108140563) (lf 12282388647) (lf 123709890863261) (lf 102264245534736)) (node (lf 837755303000948874) (lf 4094042145) (lf 61030211084363) (lf 14362001443)) (node (lf 1859747) (lf 14832738507) (lf 134156727894194) (lf 14362034262)))) (node (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 114363102478478) (lf 8121147495)) (node (lf 927828394321764490) (lf 131953275011216) (lf 531476438915366982) (lf 3350935)) (node (lf 118207768879239) (lf 33539064487979) (lf 53332555735073) (lf 126454038577176)) (node (lf 423355959239458838) (lf 47834057990151) (lf 132507057873101) (lf 113261912113206))) (node (node (node (lf 900812294652502150) (lf 133056611369066) (lf 900812294652502150) (lf 900812294652502150)) (lf 3959775243) (lf 132505178595533) (lf 8389615707)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 123159665344712) (lf 3350935)) (node (lf 10805780629) (lf 846779546229620890) (lf 133606435250403) (lf 128653330300956)) (node (lf 53328528793625) (lf 5436416071) (lf 7449960527) (lf 12483076154))) (node (node (lf 95117487743115) (lf 11611234445) (lf 8265082710607389065360) (lf 139104127525053)) (node (lf 12013756563) (lf 16443220149) (lf 53332555817045) (lf 3178861)) (node (lf 50031738707979) (lf 139100906021037) (lf 1044962122311188646) (lf 128653464518686)) (node (lf 123705863938201) (lf 129206509478091) (lf 1085497268139327664) (lf 983107))) (node (node (lf 2080497675) (lf 60476361097230) (lf 1744981) (lf 8658067577)) (node (lf 47832447000599) (lf 66524279136309) (lf 1135030266232471756) (lf 123154966773776)) (node (lf 86322065875085) (lf 70372771102752) (lf 4501501008774590709802) (lf 15033172003)) (node (lf 1482915) (lf 15906513101) (lf 2007157) (lf 128657222615126))))) (node (node (node (node (node (lf 1138823) (lf 15033172058) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 8707854109071898132620) (lf 112434676543674628493180980)) (node (lf 5301723143) (lf 401449) (lf 14832804051) (lf 8658034785)) (node (lf 47830836371463) (lf 66524279136281) (lf 6510338139) (lf 9664659472)) (node (lf 121508719730843) (lf 811075) (lf 129758144512202) (lf 15704809578))) (node (node (node (lf 11208351879) (lf 15704342629) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 53331750412361) (lf 7986896951)) (node (lf 114908697059469) (lf 32439284424723) (lf 14430134423) (lf 3195173)) (node (lf 118209782210711) (lf 32439015923739) (lf 576514084926259232) (lf 138548666662936)) (node (lf 10805829775) (lf 127008023060679) (lf 139104396091565) (lf 126456051843126))) (node (node (node (lf 10403029131) (lf 138554572243056) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 132506252353743) (lf 8255266907)) (node (lf 1812127763) (lf 4094074931) (lf 51133398278219) (lf 3162439)) (node (lf 17044376608779) (lf 8389107771) (lf 860261) (lf 10603487262)) (node (lf 6509830173) (lf 1712329) (lf 1974385) (lf 12483231802))) (node (node (lf 112710479126669) (lf 12684992653) (lf 63228026216531) (lf 1056891)) (node (lf 117108257235091) (lf 65424767508503) (lf 51133398229021) (lf 3187075)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 62129454243881) (lf 12214255651)) (node (lf 319523) (lf 113263389532298) (lf 4501537042520552914994) (lf 13825253454)))) (node (node (node (node (lf 1335435) (lf 16107044954) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 4058707078566841466894) (lf 134706483601589)) (node (lf 87420906365063) (lf 3288670225) (lf 1745045) (lf 1056865)) (node (lf 87421443301523) (lf 8120639513) (lf 6376087639) (lf 10939990040)) (node (lf 8117414157133615939724) (lf 1745097) (lf 129207784521898) (lf 16241680498))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 62127843434513) (lf 66528440393785)) (node (lf 114909770817679) (lf 133602945179827) (lf 15101255893) (lf 3162407)) (node (lf 7896026205551422750854) (lf 549472143847800858) (lf 15101206689) (lf 102265050841116)) (node (lf 1318945) (lf 118211393151111) (lf 1135037413930401964) (lf 12214796342))) (node (node (lf 11476787339) (lf 1053936882281627786) (lf 123709085556881) (lf 68727732084797)) (node (lf 5570256915) (lf 12416622771) (lf 67626072694811) (lf 3277139)) (node (lf 50031738724379) (lf 4094009373) (lf 4353927054535982596166) (lf 10603749406)) (node (lf 88521357631641) (lf 15638012041) (lf 132507057660081) (lf 737347))) (node (node (lf 918828891648401546) (lf 3288686631) (lf 133605092925651) (lf 1007735)) (node (lf 954862087250813074) (lf 531454995955236886) (lf 139103322218709) (lf 86871082516496)) (node (lf 711654513434574986) (lf 12483739806) (lf 128108541313192) (lf 548899)) (node (lf 1368227) (lf 5436448843) (lf 134706483585203) (lf 133054732320846)))) (node (node (node (node (lf 1543626759) (lf 15033213024) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 113813078204559) (lf 134706416484532)) (node (lf 113810124955783) (lf 132503030800529) (lf 1761367) (lf 3285391)) (node (lf 100615985504407) (lf 101717040857256) (lf 6376054815) (lf 117657945423896)) (node (lf 18144022454295) (lf 47834058006599) (lf 68727060930605) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 15436021862) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 62128917192721) (lf 576527280676601912)) (node (lf 114910844690577) (lf 133603213631667) (lf 14430052505) (lf 3309875)) (node (lf 101715094462601) (lf 103916399648939) (lf 106993846205060452603936802) (lf 10469720092)) (node (lf 53328528793629) (lf 1035941177416278150) (lf 7584211023) (lf 117660227125306))) (node (node (lf 13624500363) (lf 7315234859) (lf 132505178546321) (lf 4722929499900524331068)) (node (lf 10403111059) (lf 12685090997) (lf 4501428942933745811482) (lf 3260771)) (node (lf 50029859659787) (lf 103916399665309) (lf 128108608643271) (lf 123155906297886)) (node (lf 123705863954585) (lf 50033081278475) (lf 1085497268139327664) (lf 15704342595))) (node (node (lf 2080514063) (lf 7449485327) (lf 133055269994707) (lf 974943)) (node (lf 17044108140551) (lf 828762948696850582) (lf 139103322218653) (lf 113259361976336)) (node (lf 837756402512576650) (lf 3825606689) (lf 4501501009324950700106) (lf 14362632278)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 134156727763122) (lf 123159664394326)))) (node (node (node (node (lf 4764917767) (lf 133055940280416) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 114363102445710) (lf 8121147479)) (node (lf 927828394321764486) (lf 131953274978448) (lf 531476438915366934) (lf 3162391)) (node (lf 118209782161559) (lf 67624059232307) (lf 576514084926357584) (lf 128653061865496)) (node (lf 423355959239458830) (lf 98531217785703672605851654) (lf 132507057873069) (lf 117659958689846))) (node (node (node (lf 1812062219) (lf 15704457322) (lf 1812062219) (lf 1812062219)) (lf 7181131819) (lf 114912858316945) (lf 8389615675)) (node (lf 7674638256168252850316) (lf 8929061901273753084066) (lf 123159665344664) (lf 3178821)) (node (lf 10268876937) (lf 1548349) (lf 128658297348258) (lf 131951865233436)) (node (lf 2214846481) (lf 14027399367) (lf 909419) (lf 126456320278586))) (node (node (lf 112709673787531) (lf 15906218155) (lf 8855378520966094717072) (lf 139104597410012)) (node (lf 14161240211) (lf 16443154581) (lf 53332555817037) (lf 3260781)) (node (lf 85232590831888008332066826) (lf 139100906021021) (lf 127558852591782) (lf 131951999451166)) (node (lf 123705863938193) (lf 113813212455051) (lf 1990771) (lf 16912449603))) (node (node (lf 43432789794827) (lf 60476361064462) (lf 6241820755) (lf 8658067569)) (node (lf 30238650327059) (lf 3825655849) (lf 1008927826794610844) (lf 126453501706256)) (node (lf 103914386186389) (lf 70372502667296) (lf 130307900334283) (lf 15033720928)) (node (lf 1417385) (lf 14027432077) (lf 68727597867123) (lf 131955757547606))))) (node (node (node (node (node (lf 1204359) (lf 827482) (lf 1204359) (lf 1204359)) (lf 3691323431) (lf 1695823) (lf 112434676557187076642734132)) (node (lf 5301854223) (lf 401425) (lf 16443416787) (lf 1056889)) (node (lf 47832447049751) (lf 3825639449) (lf 6510338135) (lf 138548129792016)) (node (lf 6936696433977169445004) (lf 630857) (lf 129758144512170) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 16107044965) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 62127843434569) (lf 7986798679)) (node (lf 97316511015049) (lf 63225878470707) (lf 14430036119) (lf 3260709)) (node (lf 118209782145159) (lf 67623924883483) (lf 15101305041) (lf 86871887822876)) (node (lf 10671579279) (lf 118210990497927) (lf 139104127393965) (lf 128655075131446))) (node (node (node (lf 11476770955) (lf 16241328242) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 123709085573265) (lf 8255266875)) (node (lf 3422740499) (lf 7852171315) (lf 51133398278171) (lf 3293515)) (node (lf 32437673631771) (lf 68723570860061) (lf 893029) (lf 10940039198)) (node (lf 2214797329) (lf 15638077641) (lf 62129856716849) (lf 138550948364346))) (node (node (lf 112711552868493) (lf 15906349229) (lf 50033618214931) (lf 1056887)) (node (lf 117108525670547) (lf 531455546046693414) (lf 68725718605853) (lf 3219847)) (node (lf 102814874558603) (lf 1532087) (lf 132506789404873) (lf 12215148598)) (node (lf 352291) (lf 128656552321162) (lf 4501537041969656250418) (lf 126457662455886)))) (node (node (node (node (lf 1335443) (lf 16241279066) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 4058707078016750108686) (lf 139104664330421)) (node (lf 113809185431687) (lf 7583703081) (lf 16443482325) (lf 3162371)) (node (lf 100615582834835) (lf 94300641405253634983526424) (lf 6376087631) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 1745101) (lf 1941613) (lf 983075))) (node (node (node (lf 7305658333200028598407) (lf 128658296356966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 62128917192781) (lf 576527280676700264)) (node (lf 97316510998665) (lf 102816485367955) (lf 14430150809) (lf 3162411)) (node (lf 1253401) (lf 549471593488007194) (lf 123709823778976) (lf 10469531676)) (node (lf 18144022470681) (lf 127007486173319) (lf 1135039063399170220) (lf 138550679928886))) (node (node (lf 13624270987) (lf 1053944578863022218) (lf 132505178579089) (lf 4722929499901061333084)) (node (lf 10403094675) (lf 12685058227) (lf 67626072629275) (lf 3293523)) (node (lf 32437673615379) (lf 8389107757) (lf 4353927054535982596134) (lf 113260301500446)) (node (lf 88521357631633) (lf 1663051) (lf 132506789224625) (lf 15033172035))) (node (node (lf 918828892453707914) (lf 3288686607) (lf 118211795902611) (lf 1007727)) (node (lf 954862087519273109) (lf 12416639155) (lf 123709890928797) (lf 10939924496)) (node (lf 837756402579759250) (lf 4094107697) (lf 131957033337000) (lf 13825064995)) (node (lf 1400995) (lf 6241787981) (lf 133605898215603) (lf 13825409102)))) (node (node (node (node (lf 2617368583) (lf 126458870415456) (lf 2617368583) (lf 2617368583)) (lf 819747502366670982) (lf 114363102478534) (lf 138554908508340)) (node (lf 711647915559436422) (lf 97318323159184) (lf 52232641470487) (lf 3293443)) (node (lf 118208171548823) (lf 101716906541208) (lf 6375989279) (lf 10201284632)) (node (lf 18144022421519) (lf 56630151028807) (lf 110016824881924623227781164) (lf 102266795671606))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 3959791659) (lf 101553901283135817486237712) (lf 8389615731)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 15101239449) (lf 3211577)) (node (lf 10268893321) (lf 12550824107) (lf 106994141352965631956762658) (lf 123155772080156)) (node (lf 18144022437905) (lf 1035945575462789254) (lf 925807) (lf 12482986042))) (node (node (lf 7453250302387237781643) (lf 11879686315) (lf 132506252353681) (lf 139104664527069)) (node (lf 12013723795) (lf 16443187381) (lf 4501428942383386017818) (lf 3309923)) (node (lf 50031738740763) (lf 139100906021045) (lf 127558852821190) (lf 10604027934)) (node (lf 123705863954577) (lf 99740291179273090748661770) (lf 132506990543024) (lf 16107044931))) (node (node (lf 43432789811215) (lf 7449403407) (lf 117661972979858) (lf 909407)) (node (lf 30238650343447) (lf 1515577) (lf 139103053717661) (lf 117657408552976)) (node (lf 1286173) (lf 70372771168304) (lf 4501501009324950700074) (lf 737315)) (node (lf 1384611) (lf 13758980237) (lf 1099011914909499570) (lf 14362124374)))) (node (node (node (node (lf 11208302727) (lf 15033368672) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 113813011087502) (lf 8121147447)) (node (lf 927828394254614662) (lf 1466419) (lf 531476438915268630) (lf 3293463)) (node (lf 118208171532435) (lf 33539064422427) (lf 436900847076114464) (lf 131951596797976)) (node (lf 423355959239426062) (lf 118211393167559) (lf 139104127639757) (lf 12214550582))) (node (node (node (lf 2885804043) (lf 138554169589866) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 123709085573321) (lf 8255332459)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 117661972889752) (lf 3227973)) (node (lf 12416393365) (lf 4094124085) (lf 133056343859362) (lf 133051376877596)) (node (lf 6509830175) (lf 1646791) (lf 7449927759) (lf 128655343566906))) (node (node (lf 95118293049483) (lf 12685025453) (lf 8855446076609772716176) (lf 139104597409980)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 68725987057755) (lf 3285391)) (node (lf 87421711769747) (lf 139100905971869) (lf 127008761233574) (lf 133051511095326)) (node (lf 123705863905425) (lf 129206375243915) (lf 67627817787443) (lf 117661569302606))) (node (node (lf 5301723147) (lf 60475958411278) (lf 7852433491) (lf 8658067553)) (node (lf 47830836371475) (lf 3825655833) (lf 1135030266232471708) (lf 128652524994576)) (node (lf 121506572230805) (lf 581699) (lf 130307900334251) (lf 15435874339)) (node (lf 1482921) (lf 15906611405) (lf 66528306159669) (lf 133055269191766))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21362d985b50fcd 0x106a427c3c50721 0x1532428c41f077a 0x16dc418454d8c36) (w 0x9ea42ac5c110a7 0xa1c1be485780ea 0x216e105855290b3 0x217640b8563103d)) (q (w 0x6fc42fc1570335 0x20443b087c50a0a 0x218e026809690c3 0xdf2432c43d0835) (w 0xc0431848678522 0x21ae0ab87b890d3 0x155a436c3c50985 0x12d41c8486f8a76))) (q (q (w 0x6fc285852490e3 0x21d6324867890e7 0x21de41884350df9 0x21e63ae84350dd9) (w 0x186c43dc5b30cf1 0x21fe18082e690fb 0x213a440c2270add 0x221620e888387e2)) (q (w 0x221e21e84430721 0x126a444c3dd0721 0x82c13c488b8726 0x223e2108524911b) (w 0xdf2448c23504f1 0x138439e48938512 0xd0c39e4895901a 0x22661c9841c912f)))) (q (q (q (w 0x1eda44dc887082d 0x1fe244ec6450c8e 0x20c244fc61b0c3a 0x1fca450c5b10b72) (w 0x2002451c5050a0e 0x229644f88350c4e 0x228c3fa850d1009 0x229e0ab819c9147)) (q (w 0x18ac3d648a9837e 0x187c3ce48ab8c3a 0x107a456c8ab1002 0x187c3d24885910a) (w 0x18a441a48af8c36 0x1d4a457c8af0f5a 0x1d52458c5050a16 0x22ce45888050a22))) (q (q (w 0x1bea45ac23d04f5 0x1bf245bc1bf037a 0x4245cc6f70756 0x202245dc1f10572) (w 0x107245ec7f30756 0x1b9435848bf888e 0x7d415486a30d63 0x230e1a283769183)) (q (w 0x1542462c28904f1 0x158c31a48c78ac6 0x232e30d867b1193 0xef41da843b0721) (w 0x233e07b819e919b 0xb3415d48d18376 0x96412e865e91a7 0x235e1a2837891ab))))) (q (q (q (q (w 0x220a46cc5990ba1 0x1dd400848db8906 0x237e189814091bb 0x1f1a470c50d0ea5) (w 0x1ee2471c7b70c76 0x1de400848e58d1a 0x1edc0b281670ef3 0x1e563ca801091cf)) (q (w 0x423bec77d0021 0x57c0b0876b8ed6 0xe2434d86c291d3 0xeac20b48eb8d56) (w 0x13c421c852e91db 0x23be25c84b70722 0x23c627884ed0721 0x1f82438c4af10e1))) (q (q (w 0x144c3f948f391de 0x24c3f048f58a1e 0x24c3f148f78ef2 0x2c0b748f98efa) (w 0x10e41c8416f82e2 0x1d3c28a87de82e3 0x145c289875091f7 0xa7c19548fb91f6)) (q (w 0x200c30e884a91fb 0x18541fd865c91ff 0x187c3cd49018722 0x18ac3a849038fde) (w 0x1d9c00849058e92 0x1e7418088008ecf 0x1e84180881e920f 0x1fd430e881e9213)))) (q (q (q (w 0x1e6c47787ae9217 0x243e31b8652921b 0x1a9c15586950d65 0x1ace3ba82028d2b) (w 0x1f123bac6bd0711 0x1d82488c7b50c3a 0x22b2489c7510c3a 0x187c3b049158966)) (q (w 0x16d43a749178e92 0x1a6c35549198eba 0x187c40f469b83ea 0x14ec2c346ab8f42) (w 0x247633d87629237 0x107248fc6870ec1 0x11942694921873e 0x249634388009247))) (q (q (w 0x249e3f884451089 0x24a633f867b103d 0x207a495c5a30bad 0x25a496c68d0d0e) (w 0x24be20e8417009e 0x14bc20b83f30721 0x1efc324880a9263 0x10e4498489d913a)) (q (w 0x238647087509267 0x238428a85110fe5 0x1d742d8875a91c3 0x1d642df874e926b) (w 0xd141a18742926f 0x24ee31b86789273 0x24f63de83430e71 0x24fe39f83430f85)))))) (q (q (q (q (q (w 0x25063b085111021 0x63a3b8c7710021 0x8624a1c4f906c2 0x89c2ec421983da) (w 0xf1c2b649458442 0x20e24a3c5d70ba6 0x17624a4c5b90b66 0x117a4a5c3c50792)) (q (w 0x107420f83c507e2 0x16dc2de883888bf 0x253e2de8818929b 0x254612c82670b15) (w 0x10724a9c5fd0c65 0xd441bc4955875e 0x256611e832c92af 0x19ac42c495b868e))) (q (q (w 0x257e153832a92bb 0x2586023804d016d 0xc524b1c22f128d 0xa5a4b2c1fd0402) (w 0x257437c49678452 0x142428287e10122 0x1e7c105880892d3 0x25b60e5895c92d7)) (q (w 0x23224b7c28104f5 0x8f413f49718cd6 0x1f8c287880492e7 0x25de372868e92eb) (w 0x25e60fa80030d46 0x1d824bdc5610c61 0x3dc175497d8bfa 0x179424b82e892ff)))) (q (q (q (w 0xa0413e44978ce2 0x260e1e580389303 0x1d8a4c2c3011079 0xd441bd497d92fa) (w 0x2626143827a930f 0x1a3c001498b8cee 0xef41db468f8d22 0x263618286328d23)) (q (w 0x10724c7c5910ca9 0x17ec32849918056 0x26562fe85e49327 0xbaa4cbc30505d5) (w 0x1a4420d499985fe 0xa7c1744691883e 0x267619e83789337 0xdf24cfc20505d5))) (q (q (w 0xc0439149a18502 0x8f43e249a385fe 0x141428487e0934b 0x82c175497592ea) (w 0x26a62208390934f 0x14fa4d5c20b04fd 0x14c2c6453f83e6 0x13c2c649ad80a2)) (q (w 0x17f424b49af809a 0x26c6105827c892f 0x25b24d9c30106f9 0x16642c3496d8602) (w 0x26de1a18378936b 0x19724dcc2a705cd 0xa2c13c49bb8b32 0x26fe15385e6937b))))) (q (q (q (q (w 0x122c30a49c1903a 0x271607b82e89387 0xa9c17449c7860a 0x198c16d865c9393) (w 0x2736220841c9397 0x17422e6c5cd0b55 0xcf41bd49cf8ace 0x23e428288f693a3)) (q (w 0x23de4ba8407012a 0x1ee247cc30112b9 0x20224e9c7b70a0a 0x202a4eac8170a0a) (w 0x198a4ebc8190a0a 0x17f43f849d9891e 0x27762b0863493b7 0x1c02433c66b10cd))) (q (q (w 0x25c24efc289050e 0x12b41c849718cea 0xe424f0c4ab073e 0xeac20f49e38906) (w 0x279e025841a93cb 0xe424f4c39f0721 0xfe41e289eb8912 0x27be1cf841693db)) (q (w 0xed24f8c4b10721 0x8b42b649f3877e 0xe424fac5d10bae 0x12b44f849f78916) (w 0x27e612f836293e3 0x14ba4fdc3ad0955 0x7f418b49fd83a2 0x27fe2428390862f)))) (q (q (q (w 0xa6e14e81fd0535 0x179214ec07904f5 0x19d42a84a01854e 0x14c42ba4a038cee) (w 0x5c621f8170940b 0x105a21fc6771169 0x1c340084a07888a 0x17d42fd86328e1b)) (q (w 0xc4bb86bc9413 0xa944bc46bd8712 0xb6c30b49778542 0x2042506c6591417) (w 0x42507c7ef0a1e 0x11441c841f783ee 0x1e7c287879a9423 0x1c4c28787169427))) (q (q (w 0x285e29885f2942b 0x28661c5838f097d 0x23d43f0850d0fbd 0x286e145827c91eb) (w 0x14ba475c8eb03e9 0x122c32e4a1d878a 0x1ed428687b6943f 0x1fcc0a687329443)) (q (w 0x2896335837c9447 0x289e3fc850d1011 0x28a638a850d0e2d 0x2032515c4e70ca9) (w 0xeca516c7fd0a1a 0xe3c2804a2f877e 0x10d429244ff89fe 0x6ac029841e8a03))))))) (q (q (q (q (q (q (w 0x123c2f84a318126 0x28d61a1837a9467 0x12aa51bc66506f1 0x1d43784a39877e) (w 0x1a5634a81f49477 0x2632163c2c70bbe 0x3e40cd45df8c3e 0x186433c4a3d8a2a)) (q (w 0x141433f8678947f 0xf441ea86bc9483 0xf1c1de855c87a3 0x290e29d85f087ab) (w 0x255a522c2670cb9 0x1a1c1bc49578d02 0x29261ff85ac948f 0x18ba525c68b0cf1))) (q (q (w 0x15d2526c5610bf6 0x293e31c85b10b22 0x294601083c30075 0x1af2529c15709a9) (w 0xe42231c46708c6 0x2842233c4b9096e 0x52426a4a118896 0x292252ac64507a6)) (q (w 0x295e2ec85d104c6 0x67252cc3d30af5 0x51c0cd4a5b80ee 0x297e1d584aa94bb) (w 0x298631d84df09a9 0x298e20e8025125d 0x19e24f3c05313cd 0x1aec3644a658b86)))) (q (q (q (w 0xf5e00183d70d32 0x19e2364c30d0c69 0x167c2c24a678c36 0x24420e4a6987b6) (w 0x29b614f85f494d7 0x29b2537c0fb093d 0x5240cd4a6d8bf6 0x29ce03b819e94e3)) (q (w 0x127a53ac0eb0281 0x13842904a77820e 0x29ee083819a94f3 0x29f610885690ab1) (w 0x148253fc4250a49 0x13642904a8189be 0x2a1611082189507 0xe22543c4df0c9d))) (q (q (w 0x18f433c46c38d86 0x2a2e13481909513 0x1532546c0310281 0x1084291454d8ac6) (w 0x2a4631d8678951f 0xcaa549c2491175 0x105a54ac347029a 0x148254bc41b004e)) (q (w 0x6b42974a99838a 0x2a7633e86789537 0x2a7e20b8a97076d 0x1472550c6290cf1) (w 0x55c2694aa38852 0x2a9e1cc849a954b 0xeca35fc6bf0711 0x155c554c559005a))))) (q (q (q (q (w 0x2ab61d7855e9557 0x22062ab88810abd 0x2a7a557c157065d 0x4742614ab187b6) (w 0x1b041c44ab38956 0x17e416986168713 0x1a0c31746c18be2 0x27d255ac5630c36)) (q (w 0x112c4fa4ab78876 0x2aee08382e89573 0x1352529c64914a5 0xf9255ec649029a) (w 0x2afe2c3858500aa 0x1824560c4ed0cb9 0x2b16244852e9587 0x1972563c5610ba5))) (q (q (w 0x9641254ac991e2 0xc345234acb866a 0x2b3e17f837c959b 0x85a29ec1f30a79) (w 0x7cc2a0421783da 0xafe0f882be8a83 0x932125c1ef0495 0x7c415e424d83de)) (q (w 0xaee0f882ba857b 0x234a127c1ef049d 0x23dc45948d383e2 0x28362478a0c91ef) (w 0x1812565c1f11595 0x1a3443946058a92 0xf661c083d890e7 0x181a120c1e70481)))) (q (q (q (w 0x7a415546078a92 0xaa60f482a88557 0x11aa2a3c5470b2d 0x794106446b8706) (w 0xe761bf839c841b 0x14d229bc1eb0a6d 0x7ac29c453583d6 0x165e28588d08a73)) (q (w 0x177a468c0691285 0x144442f45df8d0a 0x29862828a609287 0x22a2280c6890a01) (w 0x7a446048a98a16 0x125e30e84969183 0x29024adc63d12b5 0x15241634a418c76))) (q (q (w 0xf5e1c083d6858f 0xf42458c9691161 0x18ec26843d18702 0x2b46346852092d3) (w 0x296a569c5090a49 0x14145404a5b8a2e 0x118e1c184629503 0x134a285c50b0335)) (q (w 0x18ac53b4ad58a0a 0x24ce1c5893294ef 0x232249dc6811275 0x18ac33c4ad78d0a) (w 0x1a5e34b800295b3 0xa34cc6990005 0x1a8c0fa40038d26 0x1a8e35281f48d27)))))) (q (q (q (q (q (w 0x7d2352c6a703e9 0x1b9436941f58d52 0x1aa637286c48d4f 0x1ab234ec6e50d39) (w 0x1b9435746ad8dca 0x1a8e37386a28d5f 0x1afa001c6e30005 0x1b7c36a46bf8dc6)) (q (w 0x1b4e36f86dc8d8b 0x1a7a352c6df0d49 0x1b44363469f8da2 0x1b3e36886ce8d8f) (w 0xe2234bc6d10d2d 0x1aec34c43898da2 0x7b60f680108d33 0x420fdc1fb0021))) (q (q (w 0x7bc00841f383e6 0x7c60f8801083df 0x420fcc1f90021 0x1e0400846bb8e8e) (w 0x1b563c680108da3 0x4236ec7890021 0x1e4400846df8e52 0x1b963c280108dc7)) (q (w 0x80a008c6ef0021 0x3410140098012 0x3e0078202801b 0x14d2101c3850a6d) (w 0xe1429c4535870a 0x80e2a182028a6f 0x14da29ac5430a69 0xfec2e645378a86)))) (q (q (q (w 0x173634088c28a73 0x29ea373c61f10fd 0x7a416346ef8a2a 0x1ca62888a52858f) (w 0x2a023a3c5b71189 0x145453b47818cfe 0x1e2630d8ad68f0b 0x105a3c6c62b14dd)) (q (w 0x85415d47918726 0x92c2af820110ff 0x7c419b84770762 0xec423b48c381be) (w 0x19e2462c0df03e2 0x15b42ec4a538b72 0x27d42d6826303fa 0x3400481f094df))) (q (q (w 0x29ee0ab8a3c94ef 0x19e256bc3f30835 0x37c2f94adb8c8a 0xffc2eb4add88ee) (w 0x2b862d189f495bf 0x1ad2571c34506f5 0x2b9e1548ae58d2e 0x28ca574c1490ddd)) (q (w 0x121c2fc4a33890a 0xf4c52744878be6 0x2bb62dd8ada95d7 0x105c577c04f07cd) (w 0x98c2d64af1883a 0xde22d6c5d10bb2 0x3e452e4af3861a 0x198413385aa95eb))))) (q (q (q (q (w 0x1a6a560cac115ef 0xd1c5154af9869e 0x2bee2738a549457 0x17e257ec0d908ed) (w 0x7742974aff8a62 0x2c0e279844d1603 0x1952582c04d0499 0x26842eb4b0786a2)) (q (w 0x2c2e23085f49613 0x19e2586c58f1409 0x1c0b94b0f8c3e 0xa7c2308afe9623) (w 0x2c4e0a48a3c95ff 0x28f250bc29f142d 0x89401c4b158372 0x2c5e1a28af28073))) (q (q (w 0x19e258cc107033d 0x97c14b4b1b8c8e 0x17442eb86630ad2 0xcf45234b1d8b46) (w 0x2c8623984aa963f 0x14ba591c3b10955 0x16d433c4b25888a 0x25a61e98968964f)) (q (w 0x2ca632a858f0bad 0x1072595c14d09a5 0x2cb60278005076e 0x3e424e4b2f87ce) (w 0x139c1a886529663 0x1982599c5fd0c82 0x9742d74b3586ba 0x254a59cc58d166f)))) (q (q (q (w 0xc3446449538c32 0xe6c1ca83d09193 0xe6e2fd85e0872b 0x6721e8c599157d) (w 0x11945534b3b8292 0x2cf631f8678954f 0x19e259fc2f706f9 0xf4c2044b418c86)) (q (w 0x164c4754b438b76 0xd4456645938b2a 0x2b3623285e091d7 0x19725a2c0f9033d) (w 0x139c2694af795ee 0xb6c3314b478292 0x2d2e16d86149693 0x12aa5a6c64109a1))) (q (q (w 0x2d2c3314b4f804e 0xfcc2c24b4b8cba 0x15d412a854696a3 0x2d4e0e28ad084ab) (w 0xe425aac2050ab1 0x198c5abc4f709f2 0x2d6e29885e696b3 0x287a5aec25f0cc5)) (q (w 0x2d865a58b5f8912 0xe945b1c5670aad 0x2d9e1c58abe96cb 0x2da61e083bd0ba1) (w 0x2dae2eb83c70ba5 0x80c23586cf0dad 0x2db61e485d08d9f 0x16125b7c53b0d81)))))))) (q (q (q (q (q (q (q (w 0x11b42f84b718a76 0x2dd6108855c96e7 0x15725b9c60916e5 0x182c2f94b77874a) (w 0x12aa5bdc2ad16f3 0x1041ec4b7d8236 0x2e21ecc40d0812 0x49c5914b7f87ee)) (q (w 0x2e060df83789647 0x8ca5c1c2590495 0xf042ac4233806a 0x10a42924b858abe) (w 0x97402a824c970f 0x2dc41f98abe9713 0xb3c15f4b8b8a76 0xf141e488d8971b))) (q (q (w 0x2e4607180e0971f 0x17325c9ca110a5d 0x21ba5cac28f0616 0x2c23b4b97877e) (w 0xa3c1bb4b9987ca 0x180c30085930616 0x16ba147c6550ca6 0x164e2c68585048a)) (q (w 0x16b2300c4ad1725 0x2d2a2d6c38b0ace 0xf4c2054b9b8b46 0x2e7e4ef837c973b) (w 0x2cda5d0c2f706f1 0x2cde2c2858d07fe 0x85a5d1c4290a45 0x2e962ac8557005a)))) (q (q (q (w 0x2aaa5d3c59b0b09 0x17425d4c557077e 0x25443314bab8b36 0x167c1c849518b42) (w 0x2ebe1ab8660975b 0x16845d8c3610cc5 0x2ed612b82969767 0x23625dbc15714b5)) (q (w 0x7245684bb99422 0x2a9e3108aa69777 0x176a5d5ca111755 0x18c05b4bbd8526) (w 0x2f062d2865e977f 0x1e4256ecadd0be1 0x126c2688791879e 0x2f162cd83909787))) (q (q (w 0x126a5e3c3ab0aad 0xefc54f4bc988ca 0xccc1254bcb882e 0x2f3e1ed8390979b) (w 0x294a5e8c25d0495 0x741ce4a538c7e 0x2f0a1cec49d0936 0x167c5a54bc388ca)) (q (w 0x13420d4b4b8722 0x2f561f0858d17a7 0x16645c78b5f0975 0x2e9e1ed8ba697af) (w 0x3825e1c6411785 0x17f448740e581ca 0x2f661c684fc921f 0x106a5edc2c31181))))) (q (q (q (q (w 0x9410b4bdd879e 0x2f861f989ea97bf 0x106a5f1c3c91101 0xf6c4324be587c2) (w 0x2f9e1ed841690cb 0x27ba4d4c43b1351 0xe2c55849ef8882 0x2fa65af83909563)) (q (w 0x10725f5c599171e 0x2bbe1d588ed15de 0x2fb61c5838f0975 0x2bc25f7c1071285) (w 0x2fce1c58bf1873e 0x2daa5fac2cf0575 0xfcc4ff4bf78b32 0x2fee14f85f297f3))) (q (q (w 0x2ab25fec5fd0c5d 0xebc2ae4aad842a 0x120c23c4bff842a 0x300e110855c9803) (w 0x301606e80d514bd 0x2e6a5f1cbe30aad 0x88410b4b9b871e 0x30261fd8390980f)) (q (w 0x222a605c4650939 0x57c0d5488b88ca 0x303e21e8870981b 0x302a608c8a50cf1) (w 0x1762609c62301f2 0x23c45a54c159342 0x305e1df8af09697 0xe2c1df8b8f15e1)))) (q (q (q (w 0x2d362328b4c9833 0x306e1c883ff0ba1 0x30761e4822d0add 0x1e9a60fc53b1101) (w 0xeac4574c218c8a 0x57c3b34c23915a 0x309e11a827a984b 0x1632614c30d0f59)) (q (w 0xd443d74c2b8a76 0x107c21e83e6985b 0xeb42418884985f 0x5846124c3193f6) (w 0x30ce31e8796984b 0xdea4c7c639131d 0xd2c1bc4c358512 0xa143494c378612))) (q (q (w 0x55434b4c398506 0x13bc1c84c3b82a2 0x13845a94c3d89e6 0x24ae227892a987f) (w 0x3106141828503e9 0x310e007800d0ecd 0x13cc2788c2d0e55 0x311626f879e985b)) (q (w 0x1ea2623c5bd0f4d 0x946034c498b6e 0x301c2ec8c48980f 0xf1420e87a50aba) (w 0xefc1e485c30f36 0x17043d24c4b8b82 0x310e0048c42989b 0x17f43378669150d)))))) (q (q (q (q (q (w 0x19bc334864e950f 0x7446098748989f 0x1e7462784e70e56 0x119c4f8852f0e1e) (w 0x12242fe8a870f42 0x166c2cc83910f5e 0x311c62586770b1e 0x19a45fe4a878f56)) (q (w 0x17442b087ab0ce6 0x1e6a543c7ad150e 0xfcc20b8c4f8b86 0x2a1c3d78beb1736) (w 0x17c2543c79f188e 0x313a628c48b0906 0x14ec6288391174e 0x311c6258a87189a))) (q (q (w 0xa1c5714a879892 0x1ebc62ac1cb18a7 0x122c1b489bb0f2e 0x10ec3d086f10722) (w 0x312c33484450892 0x170c3cd8a8713da 0x14ec6284c579892 0x316e2228c4898b3)) (q (w 0x1e84439c42110e5 0x1e6c62b874918b6 0x2a1e6238a870b86 0x2a1a62bc2cf0cc1) (w 0x1e7433b86731116 0x166c2aa85d09117 0x31346248ba70876 0x222c3cf4c49950e)))) (q (q (q (w 0xeac626488b8f56 0x3132445ca871116 0x31241c8888b18b2 0xd7c330488b9896) (w 0x313c4458c46950f 0x2bf62418afc9117 0x1302623c3f107cd 0x14ba25ec4bd071a)) (q (w 0x2c0c23344c1888e 0x2f41158a509893 0x33c0c84c4b8172 0x98c33140cf831a) (w 0x22c3b34c4d84be 0x14ec59c4c5b811e 0x97c2eb4b3996e2 0x1bc4048879a98bb))) (q (q (w 0x302a62fc4350852 0x9940364c0b8c46 0x256a630c1890316 0xf4c26a495b829a) (w 0x524288819c98c7 0x319e1d0839098cb 0x15da634c3c51811 0x23c20c4577847a)) (q (w 0x23c20e4c6b875a 0x14c42bd4c6d875a 0x1ae130806a98df 0x31c61bd833d0cbd) (w 0x153a639c2d3057d 0x267c2ae4c758ac2 0x31de11e857a933f 0x9f2613cc270b15))))) (q (q (q (q (w 0xbfc4ae4c798cee 0x262e11e898a98f7 0x1df222dc3f108b5 0x35c0f84c7d8246) (w 0x17c416982ba98ff 0x311c20e4c818bf2 0x320e46d841c988f 0x25e2642c9f30955)) (q (w 0x8141764c8784a6 0x20342b18a029913 0x32363358ace9917 0x1de2647c6751331) (w 0x85a648c123023e 0x324e2ab855f044e 0x11cc40782a716b6 0x120c44288f7012a))) (q (q (w 0x19c433a8a5f08c2 0x228c4ba83ab1166 0x31dc4054c958f3e 0x107c29883cf07c2) (w 0x48c64881a91926 0xdac1b487b7192a 0x22cc33886770756 0x1be263bc8a312ea)) (q (w 0xa24143880d0892 0x1c5c0e48ace9923 0x10741f88c9110e2 0x25b44084c95883e) (w 0x19ac64a80910df2 0x1be264ac36b0f3e 0x106a4b6c09112da 0x322c46689f507ea)))) (q (q (q (w 0x21c4257881112da 0xe7c1d683930416 0x15b411880be92db 0xa1c64885d90df2) (w 0x23244068a250502 0xbfc33a866b1022 0x1c5c0e482ff1162 0xe7c1b5879f12da)) (q (w 0x228c4ba88b3192a 0x22c663b89d5100a 0x2062464c1c90e2d 0x28d263bc32d047a) (w 0x11cc5c84c8b8386 0xa1c0388c789723 0x22cc4ba80910df6 0x270263cc8b10a0a))) (q (q (w 0x297c298846108e6 0x82c40b83ab1926 0x25d4338867518f2 0xda43dc836b0f42) (w 0x47c00388b10a0a 0xdda4e0c8a31166 0x1ba63cc3430cd6 0x106c05e83f504d2)) (q (w 0x206c37d84490bae 0x31e41408289050e 0x6ac0af87371212 0x25d4005811f1382) (w 0xda43dc836b1146 0x270645885051166 0x112463689e70ef9 0xa1c40d86fb18f3))))))) (q (q (q (q (q (q (w 0xeb43be4c978512 0x27ea64cc41d13ce 0x24245124c9b8906 0x1df40b087370386) (w 0x1bec21d83911936 0xf1464b836b18f2 0x23dc45981ab1932 0x25d445885051382)) (q (w 0x21745014a259146 0x152c4ba8a310726 0x22cc1b587a10416 0x22c42828a251036) (w 0x280c1d588169407 0x22cc618877d1462 0x22c428288a312ea 0x219a501c9c111ee))) (q (q (w 0x269c4ea4a25838e 0x3c44ba86750756 0x280c08b871905fe 0x22cc1b587a11146) (w 0x1bea63cc8b10a0a 0xa1c40d8c978892 0x19d41754c998512 0x205c6378c92993b)) (q (w 0x206411e8c9d0416 0x31e420f83cf07c2 0x45c3be871905fe 0x23dc50180f10246) (w 0xda43d087b91382 0x228c458850506d6 0x22cc338867712ea 0x1ee464587369163)))) (q (q (q (w 0x270604a895491ef 0x280e2c68bd10b09 0x157a5e8c3c90ab9 0x241c1be4c6f8756) (w 0x32761d2839098f3 0x154a64fc3ab1925 0x68c4594ca18a62 0x1abc3494ca39162)) (q (w 0x329e1448ace994b 0x1e7a465c30d1195 0xdac654c7a10a0a 0x141437c4cab9166) (w 0x141438b4cad8df6 0x19ac6534caf8e32 0x23da658c8b1035a 0x325247bc66b0a0a))) (q (q (w 0x32b447b880512da 0x32c465781cd03a6 0x32ac2a588b10512 0x297a47bc8b306d2) (w 0x279420e8ca311b6 0x236e47b89d50756 0xeac4f28c8314bd 0x120c251888491ef)) (q (w 0x206c282880c92db 0x8f414082789907 0xf6c1fa89d70bae 0x19dc1c888cd0836) (w 0x274c61888db1906 0x23dc4ea820b06d2 0x28e4255836b1952 0x203a46dc8b312da))))) (q (q (q (q (w 0x14c42fb881d0a0a 0xb9c2a9829f054e 0x268c10586750cee 0xe4c46d84af0916) (w 0xdac654896d0956 0x23dc4ea836913a6 0x82c2a845f79166 0x22f645e855c8aa3)) (q (w 0x17da46dc3ab0ab9 0x25d445988b10346 0x17de11e83288347 0x25d6255802713e5) (w 0x274e01280270abd 0x280a4eac28904f5 0xf145f849d7882a 0x252c1c849f38716))) (q (q (w 0x22cc0d281a29907 0x2c09541a39162 0x28d4399412b800a 0x68e0d188a29163) (w 0x125a451c20504f1 0x82c40b4497854e 0x32561a88a469167 0x28a24e6c3a31399)) (q (w 0x75c0ea86f918f6 0x23840d18c7b835a 0x71c6464ca38a1a 0x32a6279852e991b) (w 0x32ae25b846702e2 0x70c4c34cad8346 0x23bc4098cad0e6a 0x68c3358c8d0e2e)))) (q (q (q (w 0x261e651850d11ea 0x2442978ad708cd 0x323a56bc1a3088e 0x1be456b8a2901f6) (w 0x143447a88e1130e 0x8c452849879946 0x2b5c2ec80bf083a 0x324437c8a2d0122)) (q (w 0x261c14082870512 0x328c28688f511c2 0x265e07d8996930f 0x32b451481c7194d) (w 0x23d43358c8b0e6a 0x1be41b48a210516 0x68c2228447145a 0x28b647a850d11c2))) (q (q (w 0x14ba56bc3011021 0x10741d08c8b97c2 0x202a646c1a30836 0x125c4078b711316) (w 0x2b5c1b48a211022 0x105404886f900e2 0x82c5138c8d1262 0x204c47088f5130e)) (q (w 0x12241c883ff11e2 0x14340d18a2d0a5e 0x125e1d08bd0882b 0x82c5138205082a) (w 0x68c63d88f5130e 0xdea20ac50d11c2 0xdac3cf4987850e 0x105628688e1082a)))))) (q (q (q (q (q (w 0x2f124c5c3a111e1 0xeda510c5d71296 0xc042e64a27877e 0x2f161a18a46945b) (w 0x31ee2c383f50b19 0x1bb2646c67d1511 0x1bd2647c079010e 0x3246647874f00ea)) (q (w 0x328e3f887810fc1 0x67a5c3c689170d 0x22cc3d04cad810e 0x41c315849c9167) (w 0x32c62ce8586995f 0x1b52659c68b1089 0x1daa65ac00d0012 0x32de007800d0012))) (q (q (w 0x1aea65cc4650bc9 0x32ee0078009001a 0x32f61a884e7131d 0x148a327c4e70c9d) (w 0xebc0174cbf8856 0x330e5c283b29983 0x1562662c53b0abd 0x276430a4cc78a76)) (q (w 0x16744a346138c26 0x1cb453c87b693b3 0x15b61e4856c9993 0x1cb2665ca110bb1) (w 0x174a666c7b909c2 0x11cc6424ccf8b32 0x334e237839099a3 0x1e924edc9db0fd9)))) (q (q (q (w 0x17ec5854cd58a66 0xe2c1c685029617 0x1134229839099af 0xfe447884fc88a7) (w 0x1aea66cc48f16ae 0x1d4a66dc08b011e 0x23c466ec7630c76 0x155c1de894499bf)) (q (w 0x32ea670c56b0ab2 0x14fa671c293052a 0x19043a94ce58bd6 0x28442d64ce78ebe) (w 0x1a341be45ad871a 0x33ae243839099d3 0x2d262cc8b491375 0x336632f8cd90cc5))) (q (q (w 0x10840e5868d0a45 0x1bb422887550346 0x169433184d908aa 0x114412f8b6a88a3) (w 0x143c5ce44518b4a 0x23c450f8a1099db 0x149250fc5a508a2 0x68c3aa8cef8d1a)) (q (w 0x1bb40e18421143e 0x114466c83610e4e 0x7146774a1f8b4a 0x287c22b81a30eaa) (w 0x114466c83610e4e 0x2caa228c5a50842 0x1a3433c4a1f8c92 0x33be24484fc9657))))) (q (q (q (q (w 0x33c628c81a31775 0x197a32bc6570ba1 0x11942f34cf38b32 0x33de3468ace99eb) (w 0x15ba67cc4550721 0x2b2a67dc22f0792 0x33f648d8b7100aa 0x2e5a67fc4df0ea5)) (q (w 0x2c5014b978792 0x1c9a680c2110576 0x1d4c0c7863b0c9e 0x2f5435d464f81ba) (w 0x185c16d864e9a07 0x340c0698add0bf6 0xfec2cf87630d82 0x1a0c2c783ff0806))) (q (q (w 0x2e9c1ed875d16e2 0x193e3b0853b071e 0x32ec2b48d010ab1 0x163459c825d1526) (w 0x1c9a549c53b16e2 0x28ac1348267031e 0x1d8c31d858f0b5e 0x7f42b78ba49a03)) (q (w 0x193c62c83909a07 0x193e1d583af0742 0x1b02682c0550495 0x2e2c1f28663071e) (w 0x14ec06f8d0504b2 0x341e02a85810c9e 0x198c2eb825f1975 0x7f41254d098ad2)))) (q (q (q (w 0x2b743058d090ade 0xe3c1f888c50d82 0x2aac2c08b8b07ca 0x341c35d83a90762) (w 0xea629d864f00aa 0xe3c46286630d81 0xea419a8b8b07ca 0x1542c0864f0a76)) (q (w 0xecc00384768753 0xec423986ba918b 0x2aac5b388c49557 0x1541d485f9090e) (w 0xea6327853b0b02 0x12405d8c8f081d 0x8841f283cf135e 0x16642d089191976))) (q (q (w 0x17c42fc86c105a6 0xf0c5c288fb1732 0xe4c1c683bd074a 0x31ec2c3864f0e9e) (w 0x2e921e1c53b0752 0x15bc680874b056a 0x28cc2c38cbb1962 0x14ec63d8391090e)) (q (w 0x23ee3b087630cf6 0x1564108891714c9 0x23ec0fe85af0ad2 0x1834249867b0c76) (w 0x11b45b985f10ec6 0x143c00280530766 0xf0c1c8875307ca 0x14ec1d4858718f6))))))))) (q (q (q (q (q (q (q (q (w 0xea63b0864f0e9e 0x2dcc2f8860d1525 0x14ec1c7848708da 0x124e25186c08787) (w 0xecc1e183910b3e 0xea45b8864f000a 0x2eb436048fb8a76 0x14ec1d88aab0786)) (q (w 0x1b021e1c3a916e2 0x14ec1c888c50b3e 0x193c47d83c318b2 0xea61df83a916e2) (w 0xf0e2cd85670721 0xf0c2b7838b1671 0x17cc243864f8c16 0x2dc46498cbb055a))) (q (q (w 0x89c0028055048e 0xea4437853b0abe 0x17cc158824a91f7 0x2994306864e94cb) (w 0x89c12e85811976 0xea4437853b0abe 0xd9c125464f91f6 0x21bc2b088689527)) (q (w 0x1d843b1867b0bf6 0x182c54989170e92 0xea447d820114ca 0x21fc35d48698a76) (w 0x185a06fc0df10ff 0x37c532c5f3090e 0x32ec325824511f6 0x14ec2af822710d2)))) (q (q (q (w 0x324a06fc3a910de 0x157c43f8007056e 0x134426c866290ff 0x9643278b71079e) (w 0x1d8c23988e108c2 0x17e43a9864901be 0x9143a588fb10fe 0x157c11388691976)) (q (w 0x2aae1d4886f0a76 0x1bb2228c4510bad 0x1aec4e980bb137a 0x2aac2db83c7079a) (w 0x1d8c228875d0ade 0x91443f85f901be 0x21a465d825704b6 0x81411a88fb0c9e))) (q (q (w 0x21bc29d855f044e 0x16645f140df8752 0x14ec06f85870752 0x1bb46488a1a88a3) (w 0x21fc4d783e10176 0x16341d4855f040a 0x193e2db853b01be 0x90417d83031949)) (q (w 0x9e413e82e7007e 0x274c05d86ed0516 0xad43a489171926 0xa7c2db864f0632) (w 0xf1c1e686170be6 0x1d143b0856f071a 0x89c10285710eae 0x1d741d4886f0abe))))) (q (q (q (q (w 0x9a413182510402 0x161c2288c7b0b5e 0xf0a134c53b01be 0xea4437826918b2) (w 0x37e29d80df0b0e 0x212a134c05302e9 0xbee49488210d0a 0x15ba1d4c1c919ed)) (q (w 0x138450f43c7878e 0x11461c58466879b 0x193e22284571921 0x1d64434c0df0ebd) (w 0x23ee30d861910ff 0x2142494c67f18a9 0x1d2a4dec38b07ce 0x1d5250dc36706d6))) (q (q (w 0x22de45b86ed0396 0x2a1a555c06510e1 0x167c3314a878c16 0x1ea4214879a96cf) (w 0x28ec21e879a9733 0xfec2c54a3b810e 0x31562798466975b 0x1e7a647c4ad02e1)) (q (w 0x21c3cd4ca58a22 0x183e307839099ef 0x27da45ac5bd1169 0x27b466c866107f6) (w 0x7141bd4d01878a 0x44c3b34d078686 0xd8c3314d09821a 0x1052685c40300ca)))) (q (q (q (w 0x98c29c4415892a 0x12962528afc8a73 0x342257ec09119b5 0x1a045714cdb822a) (w 0x29de0078a7695c7 0x263a487c67b121d 0x1454657498f8cfa 0x302e2868c0a995f)) (q (w 0x2d1a52ac50f14a9 0x18ec54a4b478a22 0x2bee2878afa952b 0x2a9a453c511114d) (w 0x188c5e44aa78a1e 0x2c4e0d78b129793 0x30da60cc3c51831 0x145458c4c378cf6))) (q (q (w 0x2e1e2848b869633 0x15da5d1c6891745 0xe3c49945778c8e 0x141e283878c9267) (w 0x28aa3c6c67b12a5 0x7f44ec49538c7a 0x28ae315898c93b3 0x2cca684c67b147d)) (q (w 0x1a245934b338cf6 0x2cc628a8b30964f 0x2bca686c6810ca5 0x143426b4af38d0a) (w 0x344628684d09a1f 0x304a689c5050a45 0x14545a24c138a22 0x2d163458cbc8a2b)))))) (q (q (q (q (q (w 0x2a7265ec5bb19d9 0x144c24d4a9d8b62 0x3456342852499db 0x19e2033c0671a15) (w 0x1a1c5844d0b8cf6 0x346628285209a2f 0x26e04d80050139 0x2f2204ec63b168d)) (q (w 0x14245d14b478a1a 0x15de2de85769747 0x314a5e4c505187d 0x1a2c6534c3f8d02) (w 0x329e31b8d0898a7 0x2c9a52cc5bb14b1 0x143c5764b278a12 0x2cc630e8b3095db))) (q (q (w 0x2a72579c1c915e5 0x18845294a9d8c72 0x2d362868b4c94a7 0x19a684c68b1125) (w 0x14345e140678802 0x2cf63118b3c9787 0x34325a7c023169d 0x16cc2a64d1b86a2)) (q (w 0x21bc29d8aa88a9b 0x2c460028b109553 0xf921a3c347121d 0xe646764d1d87e2) (w 0x106c1e78d0e99db 0x15645c2856e9a3f 0x341668285849a43 0x95c1254d238b0e)))) (q (q (q (w 0x349648d8b7100aa 0x343a693c0951399 0x31ec2d74d2988ca 0x3c37145af8b0e) (w 0x157a695c009001a 0xf843484cc39986 0x302c3fa4691800a 0x200a696c81d100a)) (q (w 0x2f02697c7ff0bfa 0x27c2698c5a50c26 0x3c0f94d3389e6 0x7b269ac009001a) (w 0x17f44204d37801e 0x1a9435c4d39908a 0x1ae607d8c0a8d4b 0x1a6269dc52d1795))) (q (q (w 0xd444c74d3d81ea 0x3506309865e9a7f 0x2c2e2698b0b0ca5 0x1d626a1c90f0ec1) (w 0xe643a74d458b66 0x352606f875a9a8f 0x18dc31c8d4b8ebe 0x10fc613871c9a9b)) (q (w 0x1ba41b4828b0e22 0x27d403880910e3e 0x1c2c47686770836 0x27c45f083ff0a22) (w 0x1c5c50a8a290962 0xfcc4f8428b8a4e 0xa2e14581a2887f 0x1c32514c4b111e1))))) (q (q (q (q (w 0x353e004800d001e 0x1b92522ca450cc1 0x3546007800d0012 0x354e007800903dd) (w 0x3c00680090ee1 0x1f9c105879a9aab 0x17042de882e9aaf 0x356e0a387349ab3)) (q (w 0x9f26aec19d114e 0x16f42bc4d5f80ea 0x20126b0c647047a 0xcb26b1c7e307a6) (w 0x190c4af4d658c8e 0x356e0ab8d5a92bf 0x1efa6b3c3d30e51 0x1c526b4c6430c7e))) (q (q (w 0xba26b5c10701ee 0x148a6b6c2a70c4a 0x1a142904d6f8d0a 0x1de26b8c1a30f72) (w 0x35ce36f877d09c2 0x3400780090ef9 0x35de31289b89aeb 0x35e60a681570e4d)) (q (w 0x35ee28785110e9d 0x1ed26bec1490e59 0x35fe388874b01f2 0x35ac38780f90f39) (w 0x1e9c5ce879a9b03 0x3c00486d0973b 0x3c65a4d83801a 0x361603a88b4996b)))) (q (q (q (w 0x361e3d6820b1069 0x103a6c4c4490bb1 0x21c2074d8b8a2e 0xbaa6c6c5c10732) (w 0x17ec50b4d8f820e 0x285e31886e70a9e 0x34226c8c29f0dcd 0xbb26c9c30d0372)) (q (w 0x365e0628d95854a 0x9f26ccc0870fc5 0x67a6cdc5c3010e 0x11945004d9d80ea) (w 0x18444d488d89403 0x367e0d186788c23 0x22d43d3820b105d 0x173441f4da184fa))) (q (q (w 0x173465983769b47 0x170c2de87e89967 0x369e11482989b4b 0x36a634586871085) (w 0x2f405c822b0531 0x1c6c0dc87589b57 0x36be24584be9b5b 0x36c61cc85bf0819)) (q (w 0x135218bc201062d 0xc241bb4db38c92 0x6326dac667067e 0x1a344e84db789b2) (w 0x11143fa81cb1b73 0x6726ddc4490dee 0x229a6dec15700ea 0x1d43a84dbf80e2))))))) (q (q (q (q (q (q (w 0x370e69786309b83 0x2be26e2c4e90711 0x13a43614af98696 0x17ec5fd44e989d6) (w 0x13ae2758dc497f7 0x8326e2c5bd0cf1 0x83613c827b002e 0x371e1bb862d0ca1)) (q (w 0x1ca26e4c16511b9 0x2e141c84dcb879e 0x1a4c356820c9b9b 0x1ab6038841c841b) (w 0x2f726e7c08f12a9 0x8d44514bdd80e2 0x18b631683789ba3 0x18b6316866d0ca5))) (q (q (w 0x2b8a6e9c1530d1d 0x55c3f94dd58502 0x376614085cc9baf 0x376e1a2868106f1) (w 0x175a6eec48b0c2d 0x1a045444ddf88ae 0x163c4c985f29bc3 0x1a0431e891b0a76)) (q (w 0xf6c2c54993868a 0x1cca6f2c59b1bc7 0x6cc3fa86f71892 0x6e438a81bf037a) (w 0x17e424384769bcf 0x37ae1808dda9bd3 0x119a6f6c1030d1d 0x15a46674def8872)))) (q (q (q (w 0x198c5b58b569be3 0x17ec4bd4df38b4a 0x37de52d87de9beb 0x26ca547ca8f0bb1) (w 0x1a341bd4df98d0e 0x37f6345837c9bf7 0x14ba683c68d1a0d 0x11fc3034dff9a02)) (q (w 0x181e321832a88ff 0x114a700c48b0cc1 0x2682701c52f096e 0x170433c4e058392) (w 0x2b8a704c6291c0f 0x14c42bb4e0b8512 0x383e1e98d609c1b 0x376c4014e118b22))) (q (q (w 0x4346064e138f6a 0x24420d83e111ba 0x1c5437b84491b9e 0x7140e481cb0e66) (w 0x1fe43ef8e13035a 0x17042e187fd0ff6 0x384e3fa85b70b7a 0x9fc2a9823d0a6d)) (q (w 0x1a740858015003a 0xa841528c390d4e 0x82c17382eb1372 0x68c6f08802803b) (w 0xdb445689071c26 0x365c195469d8f6a 0x163c2bb42a5854a 0x115c5628a209b2f))))) (q (q (q (q (w 0xa1c3fe86f703ae 0x1a742e682810512 0x241c3da880306da 0x37861ff83909443) (w 0x2e4c709c5d71296 0x75c22b8e15958a 0x173414082870dee 0x200c10587470ffa)) (q (w 0x15da70bc7fb047a 0x37845c945778406 0x75c22b85d7158a 0xa1c3fe86f70b5a) (w 0x1fe42e682810512 0x1e744838a211c2e 0x1ed4401836d0d3a 0x28864dc87fe8d3b))) (q (q (w 0x2e9270bc20705cd 0x19cc4dc4e198b96 0xc0c70b4e1b84e6 0x374e0a78dd28607) (w 0xcb270bcb970721 0x3f46f64e1d8c7a 0x1a340d18e089bdb 0x9fa704c79d0fea)) (q (w 0x19243f94e1f810e 0x38263da8e091c43 0x26a466c8cfd090d 0x14ec69285d716d6) (w 0x1ff43fd87df0b32 0x1a742db85bd0b86 0x1fec2cc891a99fb 0x5413f8235047a)))) (q (q (q (w 0x1ff40fa869f0216 0xa2414282830542 0x2bcc1bb86e705d6 0x1fdc67e8b81054a) (w 0x1a743ce87b50ee6 0x1ed451087f50d1a 0x56c3f9410b8f3a 0x9b4194832d12ee)) (q (w 0x1fdc3e583770506 0x1fd434687b50ee6 0x42c3ce82070412 0x20044568e210ff2) (w 0x42e3da89071c12 0x179a152c5a30721 0x1b8429a85e308fe 0x11fe349869b0d4e))) (q (q (w 0x177c5dd84810c09 0x1a6c03d86e1003a 0x9e400a828512ee 0xbac4dc831b04fe) (w 0xd042e0820b0dce 0x37d42ac401d867e 0x19e2240c53b0be6 0x743fc868d19fa)) (q (w 0x42c40088ad120e 0x1a7432581a30fea 0x1fdc3b987b50f3a 0x159c30846058f96) (w 0x198c32f84f716ae 0x1ff43fd87df0b32 0x19e42db85bd0b86 0x1f2c00e87f90c0a)))))) (q (q (q (q (q (w 0x192c3ce87730fee 0x1fd434681a30d3a 0x42c1a18733067a 0x241c45688010f6a) (w 0x42e10586e6803b 0x763da8e210039 0x178a302c3d5139d 0x1b5c0fa85350bfe)) (q (w 0x184600a89768bff 0x1a7e040807b0d2d 0xe4436bc6090cc1 0x26e62cc85d68dc3) (w 0x359413f803d0c21 0x115c4dc87fb047a 0xa1414187fd0dee 0xbac1408289050e))) (q (q (w 0x1fdc3e583770dce 0x82c2e086870ee6 0x1bdc22b89b89443 0xa0414482870ffa) (w 0x1fec6fac3771703 0x2e0413c4e098d0e 0xa143084e238b82 0x9e413f82eb0082)) (q (w 0x388c3fd85798af2 0x1f2c18d86630b1e 0x82c2e087730fee 0x1ccc27a8341067a) (w 0x14ba308ca210686 0x1b9a510c1d708ae 0x37d2308c20b0c22 0x163c2bc4df58d0e)))) (q (q (q (w 0x1ff437b84570bae 0xa0414482870506 0x37d43fd823d06ee 0x1a1c3b987f70f96) (w 0x1fe415387ff19fa 0x200445689070c22 0x1ed43ce869d003a 0x120634384809beb)) (q (w 0x115c1018d970bad 0x30e43fe86f70d4e 0xddc1408289050e 0x37d410284810ff6) (w 0xa7c15382a10ffe 0x1fe434387730fee 0x200445689070c22 0x1ed43ce869d003a))) (q (q (w 0xa842fb8e088543 0x1a7400e8801120e 0x167c70b42a18f6a 0x22b448386110ff2) (w 0x198430486631002 0x741a1873309ea 0xa9c3ff82a1067a 0x120634e87b50f3a)) (q (w 0x1dcc3fb87cb0af1 0x1a4c35385768af3 0x12043fd8579040e 0x1ffc67e86630b1e) (w 0x1dcc3fb82a70636 0x22b448386110ff2 0xd0419e879d1002 0xd0c39984f5067e))))) (q (q (q (q (w 0x7434e87b50542 0x14ec3048dcc8637 0x12042f187fe8903 0x81c34986a70a6a) (w 0x1dcc3fb86e7040a 0x167c2fd87fb0ff2 0x18443fd86630cc2 0x115c580453589ea)) (q (w 0x23d40e88b248aef 0x15e627a87fd11c2 0x1d42308c4f50cc5 0x7440ed86a79b02) (w 0x123454585aa9603 0x28741fd8467097e 0x18441748b010a5e 0x13d42b885790b8a))) (q (q (w 0x16f433c879d115a 0xcfc399831b0a6a 0xa8419e83410686 0x1e743da89070d0e) (w 0x22b4400801d0d3a 0xa862448e12803b 0x7218dc31d0dcd 0x2c2a00ec7b51c42)) (q (w 0x14d631e84df02ae 0x367a2bcce0b0ff9 0x36ca2d5c7f50d1a 0xdac3a8461187a6) (w 0x2a2e26f890e8d3b 0x2a2a580c53b1985 0xd144874a8b868a 0x55c47e85349617)))) (q (q (q (w 0x112459445358c7a 0x2b8c61f82810dee 0xd1431e868d09be 0x1ed43f987f5037e) (w 0x162a47ec7511006 0x30d2592c25704c6 0x15e2594c68d068a 0x6fc3da880311fa)) (q (w 0x1fca2bcc7f50ea2 0x15e43ef8087114e 0x1ed43fa8751037e 0x23f62278cf88af3) (w 0x330e14a82930d65 0xcb419480cb17b5 0x741b5857897b7 0x33e603180bc8af3))) (q (q (w 0x197a67ec1bf0d39 0x1ffa6cfc2d705aa 0x18645a04a3f947e 0x18642d54b418ffe) (w 0x1a344d04dcd8ffe 0x382630c87fe9beb 0x333a6fac2f71be9 0x258e2cc8df512c6)) (q (w 0x37d6359825f1a61 0x16646cf82291a4a 0x2dac4ce8cd89b3f 0x16644b18d9f1372) (w 0x1ff24b1c2f70d1a 0x1a3417b89631126 0x182c63849638fea 0x34144da499d8d1a)))))))) (q (q (q (q (q (q (q (w 0x251c140899d0a7e 0x16643fa81ff0402 0x36e43fa499d8af2 0x198c26c8d6e98e3) (w 0x8b446c842118e2 0x16643fa81a30d66 0xbd2682c2810af2 0x67c078827d040a)) (q (w 0x17ac1b5875100ea 0xa4c4da8bc10dee 0xa04682825704be 0x1fe42e085790346) (w 0xa1c6384d05803a 0x18241c8844f0dee 0x33641b18b571376 0x26e44a38b6b03fa))) (q (q (w 0x16644b188011a0a 0x34c24b1c99d0af2 0x161402a824b04b2 0x26744b1853f136a) (w 0x2dea4b1c5790b32 0x2d5c458499d8a76 0x31c622a89ce9163 0x166414082971162)) (q (w 0x26e42108d6e9163 0x8045a484d91162 0x1a340d187b503fe 0x3362458c5790fea) (w 0x37c45b586b304b2 0x1664692891b1372 0xf544e88cd89a0b 0x1a342b4822111b2)))) (q (q (q (w 0x37d414085990fea 0x170c3ef43d59a0a 0x68c6dd8d6f8cf2 0x35ba6cfc7f50d1a) (w 0x367c14386f70892 0xf544dc8b6b19b2 0x34143ff86190c86 0x1ed42cc89631162)) (q (w 0x20043fa868d0346 0x388459543d58af2 0x1fd40d187b5114a 0x22c61ea87fd0b6e) (w 0x1984240c59f0901 0xd0c3998b570cc6 0x8445c2837b067a 0xa2434687b50d66))) (q (q (w 0x258e00e899d0a76 0x16846908dd11235 0x16dc29d896303fa 0x22c45a087fd0512) (w 0x1ed41ea87fd0b6e 0x15e43fa868d0346 0x1d434e43d59002 0x1a340d18c108d3b)) (q (w 0x16f43da86470fea 0x191c2d548b18ff6 0x197a2d5c5bd0f6a 0x2dec2988db91b2e) (w 0x258e00e87b50c16 0x86c6fd83410419 0x16ac6da89630d66 0x1fd417087730fee))))) (q (q (q (q (w 0x1ed411e85bd1002 0x9ea2d5c01d0a96 0x37cc14986f70d3a 0xdec19e83430e66) (w 0x1fd4346801d0b56 0x28fc3da823d0b7a 0x20043fa868d0346 0x16ae3da85bd0c8e)) (q (w 0xca4196814b1181 0x1fdc160835f0e66 0x8f4323801d05c2 0x38320a5c5dd0f6a) (w 0x8442e985590b1e 0x11542ec42c18ad2 0x168c4ff469d8ace 0x52c2fa865f0cc2))) (q (q (w 0xb0435982ad0c16 0x52e34e801d0f6a 0x19842d186090721 0xd0c3998b570cc6) (w 0x136430842c1867a 0x182432e87f31446 0x113c1b087df0722 0x16942eb8cd90892)) (q (w 0x1a743da82c10296 0xa1414186f71b9a 0x68c2d58281050e 0x1fec2de86471002) (w 0x8320a5c8b10f6a 0xdf2106c23d0b7a 0xd04144820d0616 0x1a342a58c35067e)))) (q (q (q (w 0x7417088010ffa 0x52c3fb87730f6a 0x1fd41ea87fb1162 0x2a0c331414b8af2) (w 0xb066388b58841b 0x1fd400e8cfd0295 0x1fe44528e068297 0xf563da86810c7a)) (q (w 0xcac11a829f1325 0xd1431e8157065a 0xdac3a887b50fe6 0x38722bcc3d5003a) (w 0x1d422d5c23d068a 0x1fec2d5836b1bae 0x200c3da801d0af2 0x77c56283c28af3))) (q (q (w 0x115c38a85d70bb2 0xde414086f7061a 0xd143408ae3187e 0x16ac6e287fa8b57) (w 0x1ffc30c8e0b0ffa 0x18f40a583d50af2 0x20043da88030d02 0x15e61b588e087ab)) (q (w 0xf561ea85ab803a 0x1172308c087114d 0x287462485990b3e 0x76c33188ef0a5e) (w 0xc34399871509ea 0xdec1be833d0686 0xf540a58b810d0e 0x2b9a0a5c7b51002)))))) (q (q (q (q (q (w 0x1ec040833f018e 0x229c4a18d65065e 0x18641b5875102ae 0xb843b987cb0cf2) (w 0x16f43248687003a 0xe42197c7b5047a 0xcbc3fd43d58ad6 0x52e3f988010296)) (q (w 0x52a197c36b0039 0x27742ec414b8b56 0x1ed60ef8e028b57 0x52c6f3832f0ea1) (w 0xcbe14485cc8297 0x22c639f85fd0e85 0x22864508949105d 0x230631c863b1015))) (q (q (w 0x211a4a4c637101d 0xaaa4b1c61d0c46 0x137c408499395ca 0x1e043cf49dd9096) (w 0x288e14389b293ff 0x2cf251fc5691b11 0xe0c2504ae58b7a 0x32c4c94ae786fe)) (q (w 0x2c643d3499383d2 0xa36146837c967b 0x37c6a24b4185fa 0xd4a49ac9350eba) (w 0x119465743538d4a 0x2d66023818e8d4b 0x25225c0cba30f51 0xd4439849498c76)))) (q (q (q (w 0x30fe5d188389823 0x1eba67ec39910b5 0x246c39d4d058dde 0x35162e085bd0e72) (w 0x2c626b7c62b1575 0x170c3f14d89810e 0x36e62d8880c9b3f 0x36ee2dd85b10fd5)) (q (w 0x252440986411091 0x170c2e087e69293 0x18ac31387a49b8b 0x1e6c5c387a89b9b) (w 0x33de67b87489ba3 0x30a64d18c290e1d 0x12546c080fb0e15 0x37d64ff87ae9baf))) (q (q (w 0x354a658c2451961 0x167c6f14d53801a 0x1904322883a9bc7 0x380e5e785849bf7) (w 0x2aea4d8c5c11361 0xa5453b4abb8602 0x138468c4e0d8526 0x387618088929c27)) (q (w 0x14840cd84c70939 0x388e32288189c43 0x1fa2712cb190f51 0xa72713c7e10c8a) (w 0x2bb440c429d850e 0x170c2db87ea9c53 0x1c1418086f09c57 0xdec1bc82871c5b))))) (q (q (q (q (w 0x38c6576875a9c5f 0x1be2689c4df1a25 0x3192719c70709be 0x33fc3b14e35810e) (w 0x1cf41a8884499ff 0x1cf40a4880c9c6f 0x1b6e34786da9c73 0x243a71dcaed0e75)) (q (w 0xe642a84e3d86a2 0x19cc3378cb88aa3 0x38fe6a587589973 0x229a720c63d1025) (w 0x28d439a4e4380ea 0xcb413788a6946b 0x19240ab834515c6 0x15242a2862e84df))) (q (q (w 0x391e11085d29c8b 0x3926395861f0e81 0x1e7a725c1bf0ddd 0x1baa726c7f3020e) (w 0xa4c67c4e4f95d2 0x39460388c6499f3 0x1352674c1bf19d1 0xfb626e852307da)) (q (w 0x203a729c4e10e7d 0x37ee6fd880b0c7e 0x46404782151981 0x59c6e44cc18062) (w 0x3956031818c9b93 0x212a72bc2d314ed 0x5d272cc74106a2 0x253272dc005000e)))) (q (q (q (w 0x1f0272ec8550a76 0x1e5a72fc8450c7a 0x1940c44e6182ae 0x39561b08e549cc7) (w 0x622732ca890f81 0x3a40a04e6781d6 0x39ae1438d849cd3 0x39b6074835f0315)) (q (w 0x20f2720c6491c81 0xb8c6cd49a5934a 0x39be2b485d885c7 0x1fb2738c30119d1) (w 0x18443f74e738c32 0x38763438e1c9ceb 0x28fa55dc61d1575 0x1a2c61a4a3f852a))) (q (q (w 0x39e62108cbc9cef 0x1baa73dc1b318c9 0x200273ec1c50396 0x19824b1c9631c12) (w 0x7ca704c65f07fe 0x21fa73fc53d042a 0x20fa43fc6290c4a 0x230646088130c8a)) (q (w 0x18d2740cda50cf1 0x3a163468e838602 0x3a1e41c86451019 0x203267ec62b19f9) (w 0x622744c8450c76 0xd543594e8b93da 0x1e6c18087ee9d1b 0x1fe4314879c9d1f))))))) (q (q (q (q (q (q (w 0xd7c65b47f99b9a 0x186c3ac4dcd86c2 0x3c36e4e918ec2 0x1cc2749c00d0012) (w 0xa9c67a4e95838a 0xa0403880bc99eb 0x20fc26f880a9d2f 0xd9413281889d33)) (q (w 0x3a7614083769d37 0x20120adc15b0d2d 0x5640ad4e299c52 0x56e2e08a6682b3) (w 0x66434c83ed0d85 0x3a7e03d8081032e 0x2aba750c6271c0d 0x138452a4aaf847a))) (q (q (w 0x302c0ca84d29d47 0x95c6a9419588ca 0x1e92752c22d09a7 0x20ea753c6250c42) (w 0x35a66b487c30c8e 0x18fe3ff863f0ff5 0x1efc3ad8dbd0dfd 0x3aa645786789b7b)) (q (w 0x3aae408861f0f3d 0x3ab63e286471079 0x3abe3ad86470e95 0x3ac641e86451021) (w 0x3ace41786451011 0x37a275ac2171a41 0x18f43df4eb794ee 0x2cc05784049d73)))) (q (q (q (w 0x191c31c87c6815f 0x1e5c32387a68167 0x1f1c45387629d77 0x1ebc30f884a9d7b) (w 0x1d6c31c87629d7f 0x1ecc043874a9d83 0x3b16321875e9d87 0x38d2471ce4111c5)) (q (w 0x21fc3a44e35836a 0x1cb463287b690ff 0x1d2c32487529c83 0x190c31e88489d8f) (w 0x1f1c31b87c29d93 0x187c3e24ec99d92 0x18ec37c4ecb8f2e 0x3b3e31d88089d9b))) (q (q (w 0x1fba766cecd0e0d 0x36f44054ed18c3a 0x3b4e0e4871e9b7b 0x3b5632086490f85) (w 0x3b543db8643101d 0x6fc0e4870a9dab 0x1c5c32487109daf 0x3b6e30f88429db3)) (q (w 0x19043904edd8f52 0x19243cb4edf8e2e 0x3e47104ee18f3e 0x3c69a8eb69c43) (w 0x3400487789d6f 0x3e43914ee3801e 0xe644184ee58c3a 0x318e3228c629dcf))))) (q (q (q (q (w 0x3ba6615825d16e1 0x1f7a775cba31019 0x18743f94ed19da2 0x18743994eed9022) (w 0x18744214eef8e82 0x2cc75c4ef18ffa 0x1ecc4a187e09d73 0x16646914ef3995a)) (q (w 0x2cc75c883e9deb 0x3ae626f8ba28167 0x204a77bc3f300ad 0x55c4094ebd9d7a) (w 0xfd42eb4ef98f8e 0x1f1277dcaef11da 0x130a77ec7bd0c36 0x49c0f94eff871e))) (q (q (w 0x186c4194f018242 0x18844234f038c32 0x3c1630c87048c43 0x10ac3814f078e06) (w 0xeac5f14f098fda 0x3c0c31088349e17 0x210a786c6790c43 0x39cc3f74f0f8c32)) (q (w 0x3c46124858c9ce7 0x34de00680091a6d 0x1f82789cd590cf1 0x130a78ac7b30c92) (w 0x221278bc4ab077e 0x33343db4f198756 0x3c6e30d8b26999b 0x1d6278eca6318dd)))) (q (q (q (w 0x2e1c3a74f1f94ce 0xac2538a2e9e43 0x3c8e4c7875c8057 0x297652e89430e69) (w 0x3c96108822d0ab1 0x1fba793c61b1079 0x375a794c70500f2 0xd746e64dd785c2)) (q (w 0x36c62898db09b9b 0xf325a1c50f1685 0x191452c43cd8a0a 0x144e2898d8c94b3) (w 0x29fa6c6c62b1b1d 0x187c18145098a12 0x29fe30f8e848607 0x2b0267ec5bf19f9))) (q (q (w 0x8046984ac189da 0x265e30f89969a63 0x17da500c6411401 0x170c14e45f78c8e) (w 0x363e0de8986853b 0x15426cec1bd1b39 0x190467a45518b7e 0x2abe3228aae99eb)) (q (w 0x9ea742c6850c65 0x7a44bb4f2b8b86 0x29c62828a7092ef 0x18d2656c5171959) (w 0x188c5e14f2d8c36 0x3cbe287840e9787 0x652316c6670c59 0x18642ff41958a1a)))))) (q (q (q (q (q (w 0x141628285348a1b 0x1422147c68b051d 0x143c63145358d0a 0x2b063048ac08bff) (w 0x288a500c62b1401 0x189c2a84a238d0e 0x318e3158cf48aa3 0x29c267acd591b41)) (q (w 0xd846f94a71836a 0x65632081949b43 0x384a282c67f0a09 0x30045a741b5836a) (w 0x354e12e8d528cff 0x37ce37b861d0e09 0x1d62709c2570499 0x191c3884d479a8e))) (q (q (w 0x192437c46478e3a 0x2b1425f4f318de6 0x3cd60a687429e67 0x3cde3b181af0e85) (w 0x3ce63ae81af0e79 0x14ba79dc4b71725 0x3cca480c8f11202 0x10b46d84c17982e)) (q (w 0x286650c8c16885b 0x1faa06cc0d90bf1 0x213642688310b7e 0x1cf260bc5fd0e49) (w 0x2bd638f875d15ea 0x3cf641f85b9106d 0x3cfe40b85bf0fc5 0x1f027a0c5bf0fe1)))) (q (q (q (w 0x1ef257ac7fd15ea 0x1cea7a1c7bf0b72 0x202a7a2c7390b72 0x1f127a3c8090b72) (w 0x1d437f4f498c6a 0x3ce679c871e9e97 0x205a7a6cb870f65 0x21c45a4f4f90fa)) (q (w 0x113622689f09ea3 0x3c727a9c0f11959 0x1b0278ec3ab088a 0xa0445a4f559466) (w 0x3d662dd87e69eaf 0x20227a0cf41106d 0x1d2a7adc7bd0c92 0x13844084ec59d8a))) (q (q (w 0x3d367a687b89ebb 0x3d7e6bc8d5b0ea5 0x15327b0c14d0bfd 0x16cc41a4f638726) (w 0x7bc2d74f659086 0x3d262b18f488b5f 0x4842fa848b1e2d 0x36c27b3c473056e)) (q (w 0xc346844f698852 0x89611282189ed7 0x20da7b6c1c90e21 0x19e477e861b1652) (w 0x3dbe1b587589653 0x2ca40df8f7194ce 0x3dce04586909653 0xd9c42a88e31651))))) (q (q (q (q (w 0x186c42a8e649653 0xd9c59488451062 0x39967b5871a9653 0x3dd63f686410fc1) (w 0x34241868ed914cd 0x3cc47b9889c9eef 0x39967bb8e649ef3 0x3c547bdc08b17c9)) (q (w 0x227429284210852 0x186c2808a4b1e62 0xdc5ab8e549efb 0x1647bfc0b91b56) (w 0x108443b808b03b2 0x1ce429284290fce 0x39947be88091792 0x3e06594836710aa))) (q (q (w 0x10f45ab8e670721 0x1640458f7f0886 0xdac7638f1e9ccf 0x3e0442a8f1f837e) (w 0x19243bc4f7f86ce 0x7640a04f818ed6 0x192451a4f8381c6 0xbd41128f831992)) (q (w 0x3b647c082b7021e 0xbdc1868ed51e62 0x8961448d090a02 0xadc5c8450194ce) (w 0x227c78181211ece 0x20243de851910ea 0x21d45e4873890eb 0x215428086d11012)))) (q (q (q (w 0x3b1a280cf7f06ce 0x3c7c280487586d6 0x2ba280c36710aa 0x36ac5ab839104c6) (w 0x10641cf80bd0172 0x10a443b87e703b2 0x227c29284af0842 0x2f2439c8e650cf2)) (q (w 0x12c02280531012 0x2ca442a850114ce 0x3df47ad40af86ce 0x2be42a8367015e) (w 0x19c2cf83db0809 0x182c29e839116ae 0x108443b8a390c12 0x1ce464285f50bf2))) (q (q (w 0x2f2444f8f030a4a 0x202442a8a670cf2 0x1b4406d80d501ba 0xd9c280885514ce) (w 0x2bc11280af1652 0x21547b8406786ce 0x6fc43a8067037e 0x399a033c36700ce)) (q (w 0x192440640af83b2 0x1f0442a8a67044b 0x19e033883106ce 0x17d2280c36b0eb9) (w 0x7640c3487588da 0x14942e3837c946b 0x6fc39345c78cf2 0x6fc3a74b29838a)))))))))) (q (q (q (q (q (q (w 0x33260df87589723 0x1aea4c1c9830281 0x8943e046bb837e 0x399601b80b8844b) (w 0x210a733ce0b1095 0xa246834f1f90f6 0x372c20c4f718f8a 0x13645ab839f0886)) (q (w 0x16405780ed031e 0x361413d870500e2 0x20f44d28b7316f6 0xa2441a85b30a7a) (w 0x1884452800b1086 0x390c38240af8f8a 0x21945ab86e08887 0xf84221808b10a2))) (q (q (w 0x3dc43a08621015e 0x399c78f86110fde 0x274442188350f8a 0xa24408836b0ec2) (w 0x2be03383671086 0x3d9a221c5b31495 0x20445e4874101c6 0x48415b847301c2)) (q (w 0x1b8c22188a50c42 0x20d44218519015e 0xd0434d40af80ce 0x19241b387c48887) (w 0x2bc03386e19022 0x1d0453c8810815f 0x2bc033816713a3 0x39d444789e69497)))) (q (q (q (w 0x5843b088110f8a 0x204429084e10e82 0x223e03380af1496 0x223c371816513a1) (w 0x229a057c0af00ce 0x217c26d84311d3e 0x1f6c3c785210a4a 0xdac3b080c31056)) (q (w 0x1b8c3e288111086 0x2be0578067111e 0x217e3e286491021 0x2be03386e1015d) (w 0x2bc0df836b0ec1 0x7ac2f3406780ce 0x1545e940af83d2 0x223e3108f128dc3))) (q (q (w 0x1d642cc826f106d 0x1f9c1f0836b0b0a 0x3c342e085c30f7a 0x19c1b3853f111e) (w 0xf5e1eb8d0e93a3 0x3c4a146c30b0519 0x2b841c84a4b914a 0x2f4e1a2862c94f3)) (q (w 0x2fcc53c4dcb89be 0x18443f38e9f9352 0x2dcc786c36b1d22 0x3bf430d8dcb106e) (w 0xd9c0338a4b1e26 0x1ef2525c53d13a2 0x3dba78fcefd1c0e 0x3c7c52085c104de))))) (q (q (q (q (w 0x381c41b4f6f86ce 0x293446c4e079ede 0x345426c84211376 0x19c7038a4d8a42) (w 0x233453c4e079496 0x3bd42f48b8f1566 0x26ec39c86091766 0x148428c84d909c2)) (q (w 0x227c30d8dcb106e 0x27441b38f1f1c0e 0x20da4e8c0671496 0x11cc3604a4b9d42) (w 0x31446e58f0d0f2a 0x3c4c44f8efd0c36 0x2744033853d111e 0x964698488f86ce))) (q (q (w 0x20da6e5cef5136a 0x17043de88331516 0x14fc3108dcb0cf2 0x2a2e033888f06ce) (w 0x292e52687811495 0x7ec0f889b514c9 0x52a526c1f303de 0xd9c03388a51496)) (q (w 0x166c55b4a4b911e 0x321455bc871096a 0x292c23981211ece 0x14644478a8b149a) (w 0x27d2447c9d100ce 0x2bc420b838b07ea 0xe3c21d8a7893a3 0x223c0ad88089497)))) (q (q (q (w 0x22742cc820c82b7 0x8bc17a488f91c6 0x16646678947044e 0x474542c2f5150a) (w 0x333e1b38ed49517 0x3bca106c33d0419 0x3b1c0788d8f1ef2 0x26d412c8ef49b1f)) (q (w 0x43c6c78f809c0f 0xbdc7038ce5150a 0x13644dd866306f2 0x8345798ed915a2) (w 0x238c44e836b0b32 0xbdc545420d80ce 0x26ec1bc8ed919ca 0xcf470384d915e6))) (q (q (w 0x2274106888f15a2 0x56c1b3806711c6 0x1ef42df87b282b7 0x223e1698c56841b) (w 0x105a542cf59105d 0x16fc3f44a8b9352 0x17e2542ca850b72 0xf92579c0db01ba)) (q (w 0x72437444138826 0x6fc7634c578396 0x170430d867919cb 0x11247bd4d8f9992) (w 0x56c1b58d8e9d43 0x71436f415b86ce 0x3c3651984fa9b1f 0x1412789c4490839)))))) (q (q (q (q (q (w 0xd8c3304505868a 0x145c3f04f1f948a 0xdac28bcd7b0ea6 0x3d6618688589af7) (w 0x1c2a7b3c9f10345 0x1c4a7b7c75d1ed6 0x26042ed4f718372 0x162c592824a9303)) (q (w 0x202428887589ef3 0x204c28887629efb 0x20347b587169eff 0x24cc0d68f6f0a22) (w 0x12cc25889410722 0x145c1d68c9b0346 0x27ea7b7c579024e 0x3e160038c9b08f2))) (q (q (w 0x3dba33fc0070cfd 0x143c3f54f6f86d6 0x6b47b54f87901a 0x3e2e1d689d09f13) (w 0x35ea7c6c50f0df1 0x68c7b3844b1f16 0x27c27c5cf6f0af2 0x145c1d6844517ce)) (q (w 0x3e2c0d1857906d6 0x33ec17a4f8b9ede 0x33ee63785ef0aba 0x28446e789671df5) (w 0xc5c28b853b0346 0x157c2f782f506d6 0x12cc25684791ede 0x3e2c10a8b230762)))) (q (q (q (w 0x68c0038579024e 0x2034288875c9edf 0x21d630488749f17 0x1b027c7c04f0839) (w 0x1c2a7c8c4ad094a 0x1eda7c9c7170a22 0x11b44f04f958a22 0x14ba7cbc43902e2)) (q (w 0x11cc2fc4f899f12 0xc341bb4f99856e 0x12c466989e09f37 0x202c288875a93c3) (w 0x12cc4658f9299a7 0x3e2c7be88e10346 0x3e4c0b88f889197 0x145c7c584b3095a))) (q (q (w 0x23c44a081a311c2 0x3e260d188e10962 0x3e247bf88cb1281 0x203c288875e9197) (w 0x232e1b588ca8a23 0x3e2625684b114f1 0x3e7e0d18f9d888a 0x286a7d0c8e11196)) (q (w 0x291a50dc3671f2a 0xc341ff852f035a 0x27c44a08f9313ea 0x68c22284b30962) (w 0x27d41ff8a6e9f2b 0x3e52537c9d1073e 0x3e847bf8a1b068a 0x145c1b588e11196))))) (q (q (w 0x204c28787f09197 0x232e1b588ca9437 0x2c825f2c09317c9 0x2c862a081f31e02) (w 0x3bec055836b1e39 0x2f9c59088810c02 0x13c25889f117c2 0x68c47683ab083a)) (w 0x15e62bc88cb1ede 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(14,117660227911766),(21,13826056343),(28,900811744359817350),(51,72544035503384064554704990),(53,797222905616375946),(77,113260302041231),(78,562999986703556637),(87,549504033443430435),(89,138554170097787),(103,8117414157133615882380),(108,1094498966211584147),(111,1094503917570736158),(114,64383048328715367900954771),(133,66527366144050),(149,963870386017198219),(165,14362820694),(172,122407096840672632358789126),(173,69519986739724882174287966),(183,102265185861787),(184,123709286916303),(202,4243165518152532762655),(209,1835103),(218,576514084724531229),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194621209362531),(262,1035941176476033082),(267,100066833784966),(268,126455112851590),(274,131953878589552),(281,70124486732194071539032209),(288,10994736881380184383498),(293,102266125508746),(294,128654404575370),(295,128655344099466),(298,60482389129095748591603422651593867307),(308,914332989542064274),(311,562999985160060959),(325,121506236194840),(326,576527275508629521),(327,20771662187726601369143032175787474978),(333,16107577488),(334,5301944337),(336,132505983910064),(338,1139543212782420168),(340,11289920813158069854226),(341,11289920815357093109778),(349,837769598330101906),(350,1089973376620331187),(351,1089971177462849682),(352,76473450484245341574242449),(355,37178785752499914044407826),(369,4390680905253208326175),(381,16913268865),(385,66524144877609),(395,12416557208),(397,4538444011226526048294),(407,68727060521016),(419,4612231017210392829981),(425,2515266397298923014271456770277404),(452,14942313105852063088706),(458,2028466291749552967052931537059858),(461,9039454100151123853394),(462,807172572689305748030863556680),(468,53330005327897),(481,8892398125847945208020),(483,131957033410728),(486,436899197137412125),(488,9335137998015013961932),(490,1085495617529675945),(491,1360489751955675714276866335415876081542053894),(492,6693467548053696636604553487810630),(502,316949525873647335261576888346),(521,941364485930737802),(522,778327),(534,4169428079254035374094),(543,123709890945227),(545,123616354679162591376637986),(550,123709488242833),(552,15101141145),(553,123709286916241),(557,8265082710607321956496),(559,8855446075509857976462),(561,2028466291749516060052333485178886),(563,15101165721),(565,12470512451469814947858),(575,11327998198126752551818059643479550248442963230754),(576,76473598089726430331855014),(579,133605831123122),(585,9298253512118309126343),(587,127007486189734),(594,1728663),(606,15034138776),(608,1013430876330262673),(617,98967926169768),(628,123315045737123898500644930),(629,122408351372412926619615298),(639,138553499295900),(640,131953677172766),(642,8965680623108684734495),(643,436896997308817433),(644,576514083919568928),(645,436866758121570326),(646,549916578125628597215060713394414268252194),(648,133051511095391),(649,463918595677175839),(650,391830761847857166),(651,13825720415),(666,544988886527975456),(667,194621209395299),(668,130307833077937),(670,15705358563),(671,16242229475),(672,16242262243),(675,13429788193594314162220),(678,544997684231815238),(680,468430991934480439),(694,15638249640),(699,1085491220019650705),(700,114363102322783),(713,76171182131347189529133243),(715,436879402505281550),(725,72845455270019982232043576),(726,9298244509318174744777),(727,623994324019996159026714984582),(739,316949526648496158049974026272),(742,68723436617776),(751,544999333096251417),(763,58827899101234),(767,481935743771074586),(768,1085491220020125856),(770,1085497268072161446),(771,517946946456272922),(775,1139545409590984885),(776,409871000759697439),(777,1103514965451964596),(784,16242229367),(790,4612231019409416093728),(799,1089999767046414422),(803,1053944577587634200),(807,1085491219281461263),(811,9335156015712461103312),(831,133055336538247),(839,14351864145614343323654),(840,8671005660219421343883),(841,14315123789751604543522),(842,2312442300355490579888528234397714),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,1085494517279621265),(847,14942159955973921456143),(849,14499591230488700059682),(850,517963990765592607),(851,7896026205551489368087),(852,3187015),(853,123157517099104),(854,114363102445583),(855,3186987),(856,3186995),(857,963869287847886934),(860,517963990765592601),(861,5829828728713110102049),(862,2028448957264014187361744988487686),(863,14647165200672710262850),(864,1135040711928479954),(865,15052993570294320398402),(866,3285347),(867,3318091),(868,576527280676601881),(871,34458149440711615975153682),(872,1035908187906162790),(873,3285357),(874,1089951383434608754),(875,1139544311153205436),(877,13466420430076284846086),(878,1080944184179867760),(879,702641815480746012),(880,114363102224523),(881,80273610948728),(882,1053922586415644778),(883,66524144877606),(887,391843406298734618),(902,684627416971264024),(916,414381198463688735),(931,7583645734),(947,819735405792378934),(949,837749804301860922),(952,927821796849270862),(954,14315123807345938333762),(956,80273610948698),(958,1008886590141939808),(960,68725987041312),(962,47833453879327),(964,544997684231807032),(966,68727597850680),(968,114363101438023),(970,1134987379708313724),(986,123709823328401),(1020,126458199982199),(1062,131956832059503),(1063,14228791500),(1064,113813011112078),(1065,131956831281254),(1066,16108011631),(1067,495422350108647441),(1068,70372502536209),(1069,4353927053985891008567),(1070,1035951067181686880),(1071,12483256440),(1072,837756400163364886),(1073,770202407363797126),(1074,1058459725644046478),(1075,508958988453543953),(1076,1058472916629209118),(1077,8264979067335235330075),(1078,123159531102360),(1079,1094503917638443206),(1080,14430077081),(1081,14026547231),(1082,1139544310817661106),(1083,8855473062466563088465),(1084,8855148803293056737310),(1085,4722915986902954598494),(1086,4722915988552222040158),(1087,1058445978594369566),(1088,1080990919330169030),(1089,14228791499),(1090,116562125701262),(1091,116562259992721),(1092,954876934080757899),(1093,12214722614),(1094,495452587550965802),(1095,139102986346675),(1096,94015626543142),(1097,70376327938080),(1098,1080949679992873053),(1099,1080949679992578107),(1100,114363101986887),(1101,954876934013632657),(1102,15704998011),(1103,126458199482487),(1104,131957100691567),(1105,91816603287594),(1106,15436791927),(1107,409860003831472142),(1108,436899195593678862),(1109,12214788183),(1110,14362787959),(1111,15436529783),(1112,9298248970029465772060),(1113,1035951071812124711),(1114,58827831902222),(1115,123155906691105),(1116,7637848342013284106256),(1117,1094477525801844870),(1118,70126220865746935122444374),(1119,1013423728900579470),(1120,16913350779),(1121,69823804965945283049775242),(1122,7896161342680993431751),(1123,36574359983911165934223398),(1124,83569394008097),(1126,8892366588004559020166),(1127,3468235601431167705102),(1128,9334975834338937225364),(1129,837771247731761298),(1130,139104596893867),(1131,576529475740041248),(1132,1139543212648366288),(1133,1044962121573064870),(1134,963850593868234838),(1135,55314591967526261657600136),(1136,14362591327),(1137,16912957563),(1138,123157785616442),(1139,707150362641645626),(1140,6862904954082770862138),(1141,563016476022513689),(1142,1040449725382910154),(1143,1139534414675706009),(1144,139103322218696),(1145,9335065899184390094926),(1146,14362984543),(1147,1040449725315334286),(1148,544987785405399057),(1149,1058432781971808286),(1150,132505379938449),(1151,138552827412599),(1152,76473487328183448537301152),(1153,113261912449102),(1154,963870386419589150),(1155,117659958689849),(1156,123157516910649),(1157,123159664582752),(1158,68008792688825782694953014),(1159,563016481593065532),(1160,117660227395642),(1161,117658348347422),(1162,123707273191543),(1163,100066162303006),(1164,1080977170870689822),(1165,1094504467595583658),(1166,1134993976173994014),(1167,10604257310),(1168,968388282987126926),(1169,36876480672772091640733722),(1170,14362353750),(1171,9298172437973059895374),(1172,68725986779153),(1173,1139543210634641553),(1174,1835137),(1175,7674777888648294695046),(1176,68009899709672679297040544),(1177,1013423729370775712),(1178,1094506661450473502),(1179,1035941174596984862),(1180,138548934582331),(1181,563014832325771358),(1182,1035930179346415677),(1183,1089973374874959933),(1184,10604183647),(1185,409860003831472150),(1186,132505111175335),(1187,1085497268004847784),(1188,16913416315),(1189,16174882992),(1190,16108044399),(1191,128657893744736),(1192,1139539913106604205),(1193,4722929492202801815581),(1194,1040445877024571527),(1195,68723235094557),(1196,549497982438301722),(1197,563008783400787997),(1198,52230560677905),(1199,517946946456313882),(1200,6494024117452704669832),(1201,16242098295),(1202,12416630957),(1203,101716705247376),(1204,37782879889577884168896591),(1205,126456051744807),(1206,118211661652110),(1207,97314161377294),(1208,544997684231790648),(1209,495454786842574862),(1210,8486470663288824971407),(1211,2028404386284037923462673126735878),(1212,2028404384168011861222355525255174),(1213,8596759265629327753272),(1214,1134993975368638494),(1215,4353683833213707083801),(1216,72846488539933668825939982),(1217,455612715245090992391564951686),(1218,128649974456375),(1219,70372770971665),(1220,60475958239246),(1221,9335092956520846581959),(1222,4722911483303528161305),(1223,563012083009683516),(1224,936862532081139847),(1225,282270278373146871828672757766),(1226,37783433413511580656222258),(1227,544983387358937113),(1228,531454995149824022),(1229,806209208243904534),(1230,9335147005214604058805),(1231,70126220825188147109748758),(1232,97315369451552),(1233,10201014327),(1234,128655343681579),(1235,531481384637095958),(1236,132505379938511),(1237,495452587550916622),(1238,129207784136843),(1239,129207784038539),(1240,56628540211214),(1241,576527276448284704),(1242,1139543212648317098),(1243,576493191654801437),(1244,1139543212648169648),(1245,1139544862318485724),(1246,1053956125748215946),(1247,36876591447815424003498039),(1248,1040445877024710791),(1249,16443654324),(1250,4353683833214512390169),(1251,4464643520833666670617),(1252,4353949547791953354774),(1253,139104060407989),(1254,1085481323139809415),(1255,1085497268072218825),(1256,8892384612298606108870),(1257,127008760782983),(1258,62129789288462),(1259,71032730763035317487394954),(1260,1085496718249033901),(1261,9298248997517256466510),(1262,138546518958173),(1263,16107307057),(1264,8302003220902327795859),(1265,14161641672),(1266,1040449725315760270),(1267,114363102093451),(1268,968390482010407111),(1269,14832730312),(1270,1810641),(1271,1085485721589465289),(1272,15101255884),(1273,128657290551497),(1274,1085497268005109960),(1275,16443343048),(1276,851282596235452572),(1277,968389382498336903),(1278,1013430876397363357),(1279,819723858168168480),(1280,4280162589091381600311),(1281,1058470170803519626),(1282,8375371309099063795786),(1283,1085491219147604166),(1284,73449991975810790912344120),(1285,138554908508349),(1286,16443482301),(1287,13825409119),(1288,132506252378321),(1289,113261912252470),(1290,113259898986520),(1291,40377896820013243930760189996377235494),(1292,70730462446173659377959064),(1293,138552290541663),(1294,123709823721632),(1295,3468402267056396263453),(1296,1085491220019667089),(1297,66524144730129),(1298,508958988453486609),(1299,126458200121478),(1300,139103322218711),(1301,4722911482202070376473),(1302,563016477834666032),(1303,117661570228358),(1304,7637843847213575487627),(1305,133605831188693),(1306,56825306493165181198278796),(1307,67623992098848),(1308,118211594494102),(1309,7711662360793385787407),(1310,391830761847865369),(1311,1085494517682217105),(1312,563014831990120539),(1313,1099011915513651410),(1314,139104597278893),(1315,66524480471072),(1316,1135037413930541228),(1317,9335137995264959815880),(1318,8966203116535453663366),(1319,563012083009732682),(1320,109412682498185),(1321,576523981403512926),(1322,3948017612972643049501),(1323,9298244509318241820880),(1324,481939042305957930),(1325,355801964828901393),(1326,5755807521800093687830),(1327,1040449725517127830),(1328,563003285842771994),(1329,7674777888648898789520),(1330,1135040711928217778),(1331,4722915988552020713566),(1332,1139539913509298381),(1333,936862535235395729),(1334,133604756594739),(1335,623994626214575615877765005519),(1336,436899193714614294),(1337,3468343687822224572433),(1338,64382089016960390979043464),(1339,98968060395688),(1340,9335137995265295384776),(1341,3357699267020460384281),(1342,1085494518957400233),(1343,66527433596983),(1344,576529478290464800),(1345,995365892903387168),(1346,128658297176175),(1347,1139544311152943261),(1348,4722929497701635309627),(1349,1085484072322023622),(1350,55616491349509745386070151),(1351,596757223126921369024199360544),(1352,4722929497701635309659),(1353,100616858067082),(1354,562999985160208413),(1355,114363102478471),(1356,576514084926357533),(1357,123709823778849),(1358,563014832191529054),(1359,8486466158589753508040),(1360,4722915982504236924983),(1361,4722875442960161013839),(1362,36875705900513246224801823),(1363,517970588104056911),(1364,73450914556265487358607560),(1365,968360241816281229),(1366,1040455772629557383),(1367,481935191867539487),(1368,8671005660219488985293),(1369,67707778953249512037597367),(1370,66528239034471),(1371,8892389115898703241369),(1372,8892393619499001684168),(1373,544983387359035423),(1374,3468402267055859392541),(1375,1062978719843991756),(1376,76473524289237686672859340),(1377,1139544312227045589),(1378,123709354016928),(1379,132506990280809),(1380,1139544861982859464),(1381,103915862712458),(1382,36876591452328370553708631),(1383,576490992094674969),(1384,53332622934048),(1385,576514083986726944),(1386,4501442453732627988506),(1387,6040264759),(1388,4722915982503632887863),(1389,4722897968105995878491),(1390,1099011914909532372),(1391,1085489020191482032),(1392,9335137995265026924744),(1393,68723436552224),(1394,576523981403439191),(1395,531476438915244054),(1396,3357699264821437128733),(1397,4612194984015730270287),(1398,576525630670856271),(1399,8634116676221453066444),(1400,1053956675907190982),(1401,133605830647955),(1402,4868308199434095530357658246430752),(1403,9335151511563212128460),(1404,15089999657227509891106),(1405,4612167953620597465117),(1406,932325396946477086),(1407,133597307232307),(1408,73450914551752541345202310),(1409,123708816728209),(1410,128654404575375),(1411,4722929499900524331037),(1412,8892393607397862998048),(1413,563016481593065531),(1414,8744779075131332714570),(1415,4722915988552020639799),(1416,102265051635847),(1417,409875396927135769),(1418,47830836396057),(1419,4722929499347479691289),(1420,391843406298734606),(1421,4722897968105995878459),(1422,76473450461721297466007696),(1423,103911969456160),(1425,1040449725516931207),(1426,129206173704365),(1427,549504033309335631),(1428,86871888371745),(1429,549504033108009054),(1430,69521130771167260804972683),(1431,579425459516329135913662243016),(1432,544983389170819097),(1433,563016481593057309),(1434,1139544860908806301),(1435,9298240006267967611082),(1436,76171292834334579537576138),(1437,3468397731017753075726),(1438,70728875539728028401917966),(1439,101713415897120),(1440,576490991624912913),(1441,481935193277063238),(1442,563012083009675293),(1443,63228026216518),(1444,1139543212648267957),(1445,9335142501614574272712),(1446,517964540790104138),(1447,118211594018951),(1448,1062978719844114637),(1449,53332622934045),(1450,127558852821031),(1451,139103053611165),(1452,66497856824778177679360139),(1453,8375371313497579864114),(1454,1139540462862213293),(1455,16980476117),(1456,139104463192284),(1457,1085494518957547718),(1458,1085494518957662409),(1459,1139539913106628796),(1460,132506990485703),(1461,132506990485680),(1462,132506990543049),(1463,9298253517067185193170),(1464,1094504467595583690),(1465,1139544311555875029),(1466,1044962120432017577),(1467,1044962121573015718),(1468,1139544311555596466),(1469,1139544311555612853),(1470,968389381894381703),(1471,62871706699349633019265160),(1472,72542264228620327451017248),(1473,103916332474506),(1474,127008761258150),(1475,62128917176352),(1476,130307833028779),(1477,8966180598543021744334),(1478,1089975025887764626),(1479,139104396075209),(1480,927828391167115297),(1481,1085491220020101280),(1482,563016481458577449),(1483,133606435250377),(1484,8855364996965891448886),(1485,1139543762806735053),(1486,4746593933560859955427156911636494),(1487,1080943083996512288),(1488,101713415995424),(1489,508960090381475872),(1490,1044962122311057576),(1491,1085496717980852429),(1492,1044962122311319758),(1493,8892389116998885998797),(1494,1058460825156141226),(1495,1139544860908806325),(1496,1139540462862180509),(1497,1139539913106366621),(1498,97318256050320),(1499,3357663238223441420305),(1500,9335137998015416770772),(1501,53332622934041),(1502,8892393620597372199057),(1503,53199119357155448965939336),(1504,1139544862318100653),(1505,7674777843014132523095),(1506,544967994263207965),(1507,1044962122311327951),(1508,6510305309),(1509,1035945575999725770),(1510,103915392950410),(1511,1058462474557808840),(1512,127007083511974),(1513,4612231019409416085536),(1514,1058470171206344843),(1515,1139543212648300758),(1516,1008927826257715356),(1517,20273039378020927273554197639621591080),(1518,114363101437967),(1519,100066833784975),(1520,14832722120),(1521,131956899332294),(1522,1058460275534192779),(1523,1058460275534569670),(1524,139104060276936),(1525,139104396075212),(1526,15034138829),(1527,3357699267022003896351),(1528,8634044614779057307849),(1529,1053960524265021641),(1530,851282596369686674),(1531,1139543212648112304),(1532,121510196502728),(1533,133605830336563),(1534,4722929499351439794280),(1535,1044962121035997319),(1536,16242073746),(1537,1044962120431968425),(1538,1040449725315375251),(1539,100067437764751),(1540,130306356682952),(1541,63228026216470),(1542,5903674262249538740366),(1543,968388832742547601),(1544,927827293534535741),(1545,517963990765395993),(1546,8892375592999353516064),(1547,9297843626821280489496),(1548,139104395845833),(1549,8892375600151817486536),(1550,16108036273),(1551,8966198612941531054278),(1552,1053942376617959478),(1553,113812809629815),(1554,6715331001493094449206),(1555,8707921659761397202958),(1556,12215058489),(1557,1094503917571096746),(1558,8302030241399103266870),(1559,70729872118832601561677962),(1560,968387729405624455),(1561,837769594638655542),(1562,70376327970848),(1563,68727597342752),(1564,1747451634491203618),(1565,122407096840658888262115334),(1566,123709890822301),(1567,72544182730539139542409248),(1568,1819509228529131554),(1569,819754099772031030),(1570,819723858168487990),(1571,8634008583232654786698),(1572,123705595469969),(1573,62871485144761566481203340),(1574,139102986313901),(1575,113261912383542),(1576,16309305557),(1577,62126098219033),(1578,123709890470041),(1579,83572548182049),(1580,133606435250389),(1581,7637771781922016583734),(1582,1085497266528559277),(1583,55011991501157942717718582),(1584,544755278406032920444406988938),(1585,4243192539750297198647),(1586,409845160357371918),(1587,1040448076048335047),(1588,15906537681),(1589,7933036814230610911367),(1590,968388282986668167),(1591,1040455773166624934),(1592,1085497268072161425),(1593,1103514961828012178),(1594,8596714223584733315110),(1595,70730425138292763723784218),(1596,7896026189054385455136),(1597,129207784546474),(1598,67707778714526292569571424),(1599,98416425255046),(1600,8966135548799832473746),(1601,132505379897520),(1602,8486470663288824971398),(1603,16616688737389691836617105506075492358),(1604,752166012648308758),(1605,1013424278992388256),(1606,4612217505313207337019),(1607,123709488242895),(1608,113260302041103),(1609,1040455772025569414),(1610,563016477633151005),(1611,8892339564757392293904),(1612,1008921229388415025),(1613,968391031765778567),(1614,1040449725651321031),(1615,8523413693780991590534),(1616,8375353294700218466342),(1617,1135020362305224736),(1618,100061933912095),(1619,563016481593213022),(1620,1013424279126278301),(1621,1013423726350540953),(1622,43432857034774),(1623,47834259185695),(1624,1085496717980688557),(1625,9298239910049491648560),(1626,1089970077414260850),(1627,837768498281513018),(1628,4280162600086766542898),(1629,810742502202261534),(1630,481935193277063182),(1631,38689205319407381053177873),(1632,8523328107792261324935),(1633,8892294512816187121750),(1634,1094503917571063974),(1635,1094503917638443174),(1636,1035914782559707169),(1637,1085495068646342832),(1638,1008908581582118970),(1639,16241844347),(1640,73450730012249808406995078),(1641,128653464518751),(1642,8486321992267675230262),(1643,138553297805468),(1644,1139540462124204220),(1645,716156463526002742),(1646,138549069307934),(1647,8302030238648714092574),(1648,1085494518957547689),(1649,8892141388778314014750),(1650,837756400364691489),(1651,133051511169054),(1652,53330072436767),(1653,1094498967956816050),(1654,531481386717691983),(1655,123160135041180),(1656,6510313497),(1657,1139544862318485692),(1658,8634112154469883314190),(1659,927841589400092687),(1660,72845455256526777952116878),(1661,40380168722264981738463213210089865366),(1662,463924643528040503),(1663,1134993974026280990),(1664,16980254908),(1665,8855477611152744562861),(1666,76169041809058652980764698),(1667,53330273763357),(1668,7583760416),(1669,4612235524110300332126),(1670,563017031415988284),(1671,4501415429385480650778),(1672,4501419935184466886730),(1673,4722929486155488034848),(1674,544988887534665760),(1675,8892393607397393236000),(1676,576514084792131616),(1677,563017031415988253),(1678,114912791191690),(1679,515045623493308057539496787994),(1680,1080990919329906854),(1681,1062978719843827884),(1682,8966180598543021457585),(1683,1085481323139948679),(1684,4501523517975896342554),(1685,98967590600824),(1686,1089994269488054294),(1687,9298249001915302977622),(1688,1139543762806472877),(1689,123709890945181),(1690,124806650757288),(1691,98967590600871),(1692,9298249016208954138736),(1693,8486515701484189466785),(1694,1012654900665982928595003260938),(1695,563012083009683485),(1696,1139543762470928564),(1697,5829734140473732726814),(1698,8966180562803859775516),(1699,8486430102296889712670),(1700,1094501713648107550),(1701,1040418382992457758),(1702,1040418383730794526),(1703,810742502202212376),(1704,1053941280395296874),(1705,130304208887976),(1706,927840490828922958),(1707,1035941176207327271),(1708,15705358447),(1709,85765866643483),(1710,5755807521800093687822),(1711,495422349840211985),(1712,59380809154619),(1713,1008919573410086987),(1714,481918149437243418),(1715,3948017612972643278879),(1716,133056611958907),(1717,963853886832238615),(1718,517946396499173398),(1719,391843957598208031),(1720,8264979081079198007328),(1721,8264843986837359870045),(1722,1008905284121591904),(1723,517946396499173414),(1724,711654509138894875),(1725,13825925215),(1726,6862891406993494630427),(1727,7896044219949998620695),(1728,963870386016215063),(1729,1035926881885814886),(1730,481917598943141905),(1731,126456051990567),(1732,391856601981779999),(1733,4058639521273291726862),(1734,391843957598109727),(1735,5756041752418271895585),(1736,98414411309094),(1737,66528037036057),(1738,4353697344012589121555),(1739,130299309342779),(1740,1008919572671356943),(1741,43433930833951),(1742,51679127060497),(1743,123159127646304),(1744,1139543208688459933),(1745,9298212913740494864432),(1746,15705161839),(1747,131953811923116),(1748,1966209),(1749,72543223797119520225738892),(1750,1035914785915191329),(1751,134704537338008),(1752,463918595744325646),(1753,3468402267055859392538),(1754,545000979813539888),(1755,6936696433977169379421),(1756,131948845293658),(1757,131955220668523),(1758,70729023347899139749560352),(1759,644064778452729887),(1760,963857187447382031),(1761,5111766447781489331753722070089784),(1762,15436726383),(1763,316950433490470862504117895216),(1764,7896048723000072126550),(1765,9335142504913780359354),(1766,1139514620849135674),(1767,1040445877024596103),(1768,8855364996965891227680),(1769,117570471193471488694116358),(1770,97315168149536),(1771,711652309847171095),(1772,97315168149560),(1773,68723436617760),(1774,16913440948),(1775,1085497267669303441),(1776,130306960687304),(1777,1139539912234213546),(1778,1085496716705767594),(1779,117653515804703),(1780,1094498968627724434),(1781,563016477834666016),(1782,117570471175457090184601610),(1783,123709085573273),(1784,9335137998015349260457),(1785,117657408823312),(1786,1135007168165494816),(1787,64685131795268191402541073),(1788,66524144861216),(1789,16242262139),(1790,62126165458976),(1791,1139534415548350624),(1792,139102986608828),(1793,8707921672962383143112),(1794,797207509298774041),(1795,9335137998015013822650),(1796,139104597156028),(1797,68727060520992),(1798,1085466478256726161),(1799,486447589735653435),(1800,4612194984015260409915),(1801,128654740119690),(1802,1085491219214500000),(1803,1094503917571178700),(1804,72846525428928117055299752),(1805,4243251068951186563121),(1806,66528037232672),(1807,495439392538935327),(1808,2596440612436604687426136234516505),(1809,1053965466362183771),(1810,72542264296171569928200206),(1811,128656685883470),(1812,8634085103189264957519),(1813,16107815023),(1814,100065222270992),(1815,819734305609056288),(1816,70727990195108728535638046),(1817,1134986277444886544),(1818,436899196935856157),(1819,1135039057962598461),(1820,1080949679992332315),(1821,70727916408132433697431580),(1822,563016481593065501),(1823,711631420401696798),(1824,6862891388849807941646),(1825,409860003831472145),(1826,70376865316965),(1827,1085497268139008167),(1828,100066028085276),(1829,436896996301987866),(1830,963870381855465495),(1831,386280816944244037240253308944),(1832,644064776640782365),(1833,8928926755895965884507),(1834,76472675437228434505547921),(1835,134702188298408),(1836,138548935065661),(1837,102265185853575),(1838,133606770761839),(1839,1135039059975954544),(1840,6863008500583537827867),(1841,66498483964537087903039633),(1842,62871558931738411075223692),(1843,1134973084378816544),(1844,55617266144289887205113992),(1845,58827831762961),(1846,76472675473257231524511897),(1847,1085494517749383337),(1848,544988884917157919),(1849,133054732361806),(1850,7600599040355358474271),(1851,7583793184),(1852,941311152100073486),(1853,50029859676174),(1854,85771571437601),(1855,8634098644228005576842),(1856,8634004038396240904286),(1857,576527280676601911),(1858,545000433883291704),(1859,131957099815024),(1860,138554572234864),(1861,7711459685072970612876),(1862,64684505060910222651138134),(1863,113261912113209),(1864,126454441369630),(1865,1080962878159519856),(1866,927827291655487521),(1867,7674566190327541407759),(1868,1135035756072149085),(1869,5111711970866114490478215791067284),(1870,97315369484344),(1871,76473450475237594376077519),(1872,1085496716705276043),(1873,3948040130970779901981),(1874,128105185681579),(1875,126456051982451),(1876,8486321999415507533918),(1877,12214788186),(1878,128655343706232),(1879,1053944577990287390),(1880,15704481912),(1881,128658296496230),(1882,8855477611151536488582),(1883,1094492369276207272),(1884,4612194978517702271008),(1885,1053944579600900150),(1886,9297996769550045282318),(1887,138550679928951),(1888,1135035759562022942),(1889,927843788423381007),(1890,1089973375009251358),(1891,102265185591326),(1892,138554706968699),(1893,102266796171322),(1894,138548129783824),(1895,126452226809958),(1896,117661569572942),(1897,1080947480969617441),(1898,16241868923),(1899,86871619936289),(1900,102264782938136),(1901,131949382205495),(1902,131953610121328),(1903,133051108515864),(1904,102266796204086),(1905,98967590600794),(1906,684612570140893207),(1907,8855473044873370263623),(1908,1094503917571096749),(1909,8854874055128015036448),(1910,14362271834),(1911,117658214129692),(1912,131955757604976),(1913,7600896279578220421142),(1914,9335137998015013798060),(1915,66800715464475091397607563),(1916,1135009369000501275),(1917,72846414748457629229113520),(1918,126456320417850),(1919,123159061266584),(1920,1022435325195247754),(1921,133056342990967),(1922,79172824096784),(1923,133050571612176),(1924,8929151952371149709393),(1925,1080990919330291919),(1926,9298253512118913179852),(1927,131949382230128),(1928,1058470170803527819),(1929,1085481322938507406),(1930,113262180917326),(1931,8265109735504090431638),(1932,1040449725651345550),(1933,4501550551669362401359),(1935,9335151500564874297500),(1936,7600770189238376595486),(1937,72541378911013826168586270),(1938,1040455771018895529),(1939,128650847273063),(1940,113259362320399),(1941,43433930866702),(1942,576527279737069624),(1943,4058693567217867997198),(1944,102264246067216),(1945,8301998717852187885720),(1946,9297861642867312123931),(1947,9297870667660967288857),(1948,8855148809893817745441),(1949,1085491220019675289),(1950,1135035764393869423),(1951,1035951073422860384),(1952,1135033563760001135),(1953,1053968769125048378),(1954,1053968767111782428),(1955,128658296397914),(1956,460552384705032683119125676088),(1957,1053921484755689487),(1958,8265069188807282606112),(1959,569520122640089334239602671710),(1960,481928594797756447),(1961,83018429759519),(1962,1135040711928553682),(1963,97313960189966),(1964,576527274904592401),(1965,126456320450662),(1966,65977207988253),(1967,86871888060443),(1968,3948017612972643278877),(1969,896282853884354658),(1970,131956831354991),(1971,14430077023),(1972,4169428084752130891790),(1973,66528037044249),(1974,837753100084658209),(1976,927825091356794911),(1977,8671005660219421368459),(1978,133054732394574),(1979,3772904558741244303158967320428576),(1980,8707921659766498533514),(1981,1058460275534078091),(1982,126454441230431),(1983,138549069316191),(1984,837749804301860987),(1985,55616380669045303061651592),(1986,1089989321216409735),(1987,131955220676703),(1988,9335137995266167857360),(1989,131951999451231),(1990,79171213189136),(1991,936862535571259531),(1992,9298253512118980239511),(1993,86871619919896),(1995,8966131047950527881366),(1996,1094498968694874259),(1997,576527276783829017),(1998,9335137995266167857359),(1999,9335137995265496703071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd2465cf8d0de9 0x35ea287c7310a1e 0x323c28b45798af2 0x68a2bcc1a30af2) (w 0x15e44704b218a4e 0x301c2eb457986d6 0x31bc78c8aef07ea 0x32943a44d7b91da)) (q (w 0x26347c94ca58af2 0x68c33a866b0966 0x25042fe8ca511c2 0xf6c4f845118a22) (w 0x27d42cd89f0931b 0x3c76258898d11da 0x3dfa7b7c98d11d9 0x3d9c47045118a22))) (q (q (w 0x3e361808ca49ecf 0x3c2a7cac4391ecd 0x3e2a6bdc5411af6 0x35ec7be8f9f12e2) (w 0x23842bc84ad1f1a 0x25040d185110a2e 0x68c28b88e1191e 0x12b42588b4a9f1b)) (q (w 0x23842888f8d0346 0x3e360d68d168a23 0x1a9a502ca0518a1 0x2b040b846a79bae) (w 0x3df26ebc4450872 0xfd47c6497192e2 0x124c4e84f8d91da 0x12b47c6853d1f3e)))) (q (q (q (w 0x124e0d1852f13e2 0x198a7c6c0f114bd 0x14c45278f7f163e 0xeac5f183cf07ea) (w 0xc144f8851711da 0x23844a084b31f26 0x68c29781ad194a 0x124c7c589711f16)) (q (w 0xc1466985170a22 0x68c4a084b31f26 0x68c6478ca511c2 0x25c2527c8e10a2e) (w 0x3e4c4b8c8ed060a 0x250465284b3131a 0x145c5278f1d1f16 0x145c7ca81a311c2))) (q (q (w 0xfcc5774a4f8346 0x29be5378cd391da 0x238452781a3088a 0x23b44fa4f7f8a2e) (w 0x3e4e4f883f307fe 0x2fc647884f117e1 0x158c33a866b0c61 0x68c5f88f7e8ceb)) (q (w 0x2fc628b88e1149e 0x12cc5f089710515 0x23844a08ca50a2e 0x68c5278bf11f16) (w 0x149c28b88e117e6 0x2cda4b8ca4f0346 0x2fc651986c117f2 0x2fce0d18529149d))))) (q (q (q (q (w 0x68c7b38f631265 0x14ec7be85171282 0x3e4c7c58bf10a62 0x293c0d188f117e6) (w 0x145c4b8851111c2 0x149c47081a30962 0x345a288ca4f0346 0x32543754517861a)) (q (w 0x7440d6895d0e0e 0x23860d1851103ae 0x6b4470895d0e09 0x23860d1851103ae) (w 0x345a499cc951435 0x14bc0d689418b46 0x219c7c3495d8346 0x283c0d6893312ba))) (q (q (w 0x75c46581d10a1e 0x12cc2bc8a131346 0x68c4f885110a5e 0x24ce0e186e890cf) (w 0x284a4aec1c112ad 0x257428749718af2 0x23c450d89f109e6 0x12cc1458a0f060a)) (q (w 0x23d443389710346 0x19ac5378b9e8a1f 0x30a40eb81ad0a1e 0x15e40d1851103aa) (w 0x7040e386ea90cf 0x7c40fd8a6492e3 0x128c5188419012a 0x14f47c886c108e6)))) (q (q (q (w 0x286e28881a311da 0x286a518c0930355 0x68c4338ac5087e 0x30a44ab443f8a1e) (w 0x15e40d181ad03aa 0x23c421f48678a22 0x30a4249443f8346 0x143c21f85790966)) (q (w 0x69478c44938346 0x286e0d184ad0a22 0x293e3d4810b1061 0x6b43358493173d) (w 0x14442978c2903ae 0x15e40d1843f0966 0x219e43387408927 0x14bc0e884931096))) (q (q (w 0x124e0d1843f0a22 0x124c50d8f9f173d 0x12cc0d681d71852 0x68c335843f0a5e) (w 0x10fe28785110af2 0x34e441d8b45101d 0x1ce2249c8b10bfa 0x34341a88e370cea)) (q (w 0x2382249c6710926 0x68c28881d51852 0x136424946718af2 0x21140e08d088927) (w 0x15e461484930e86 0x35ec5378c3d0516 0x19c4562852f0966 0x10fc28785790346)))))) (q (q (q (q (q (w 0x68c0e888668517 0x124e145884b0a22 0x1d044ad83690f89 0x20f4249852f187a) (w 0x68c14588111096 0x30a45cf428b8a22 0x6b40eb8d7b1f3e 0x23c429784b3095a)) (q (w 0x14442bc81a30cd6 0xa2e145843f0a1e 0x1c7a21fc9330e11 0x309a249c701038e) (w 0x14bc7c983ff13be 0x106c0388091034a 0x68c33b898d13e2 0xa2e14585110a1e))) (q (q (w 0x72287c1f90b5d 0xa2c20a85af86d2 0x1442145c5110af2 0x7ca335c01d06d2) (w 0x3482338c53d1382 0xa2a33ac1ed03ee 0x15e42d781a30962 0x143a145c4150a22)) (q (w 0x984037450f83e6 0xdf2037c0b9017e 0x8b45da45119852 0x19de2eb85870ba2) (w 0x1efc3e08d3f0f8d 0x2c8414548678e5a 0x232c0d688f89163 0xa2c0d184570c02)))) (q (q (q (w 0x283c2bc8a1311ea 0x289422688ca91c3 0xc1447a828b0346 0x3e1c50785791426) (w 0x2852458c8b111c2 0x23d40d188b10966 0x22c4647828a9163 0x10542bc866b0346)) (q (w 0x5a40b586dc8347 0x5ae1b487c082d3 0x263a145c0fb1ad9 0x25c421f4415868a) (w 0x1c440e0872c887f 0x19ae30f87a68af3 0x2112458c1a30cf1 0x204a465c6830cf6))) (q (q (w 0x238641f87f10bfe 0x20e247acf351025 0x3caa47ccdbb0b6a 0x26c43de4933847a) (w 0x23d4470495b8f2e 0x25c60d18a5c91c3 0x17fa4c6cc2906f1 0x19f442145ff9af2)) (q (w 0x6cc3754a0f8cf6 0x38c43a74a13837a 0x68c5524a158ea6 0x289630f8aec9437) (w 0x29763f7861b0fcd 0x207a537c62915d9 0x1d52552c7a1161e 0x2c3e40c8d630e52))))) (q (q (q (q (w 0x2062590cb910fc5 0x72c37a4b45837e 0x72c37c4b918fc6 0x2fc60e586fe973f) (w 0x1d4a587cb0f1009 0x2d143ad4bf3837e 0x1fbc58b871297f3 0x1f8c3f884b30d02)) (q (w 0x1c4c0e08730962f 0x1f8c25984b1187a 0x323e14488b4984f 0x32563a981b30e69) (w 0x2af2652c1b90e11 0x392433c4d398346 0x3aac33c4d7b8346 0x32360d18c8c9c63))) (q (q (w 0x148279ac1c90e39 0x2c843c04f678346 0x3df628c87f10fc2 0x2fe41a281bf1e45) (w 0x20f2791c5191ece 0x68c541466b8cd6 0x3dfe0df8ba29507 0x140a548c1a31521)) (q (w 0x2e2c29d83ff1466 0x3e2e11e829c9f0f 0x118404e4f918df2 0x21c0d98d5c9f27) (w 0x68c2ff875b0e76 0xe2c1c684fa8bff 0x15ec57f84d09f2b 0x68c1e9823d0bee)))) (q (q (q (w 0x2fc65f8881895ff 0x1bea65fc1a3197d 0x315e62b8719038e 0x1d6a6eacdd50bad) (w 0x359c5a24f9f95fe 0x2fcc4024d6789b2 0x14ec1ff8f0c9f43 0x186c5484f0d9716)) (q (w 0xa541498ee29f47 0x2b7e1fc8ade9f4b 0x27d27aac5311ea9 0x205a7d3c3f907fe) (w 0x29745484fa99f46 0xfcc5928ade9f57 0x3ebe7d384fa9f5b 0x194a4b4c1a312d1))) (q (q (w 0x1fa25fdc32b17f6 0x1d8247ccdbb11f2 0xe5c1ec4dbb8a0a 0x2e2c0fa88090d8e) (w 0x109c2c785950c06 0xa3c32a8653070e 0x1f342b884d9172a 0x1f842da8777100e)) (q (w 0xc6447181a3068a 0xa3e408880d141e 0xe1e41c8f610e79 0xe5e3f386290f35) (w 0xf6641886290f51 0x2c5a213c1a30a45 0x30a46ec4595984e 0x32ca301c36b0542))))))) (q (q (q (q (q (q (w 0xe1c1a282891852 0x149c26c860306d6 0x14647c385950966 0x3e1c2ca84d90bfe) (w 0xc344ae43878a32 0xe1c40887170e6a 0x27d21c3cd330966 0x7046ed45958962)) (q (w 0x210c38f873d061a 0xdac614832e8bff 0x3292197c4b30bfe 0x3a4470586038366) (w 0x21342ff832f1522 0xcbe34084b30b2a 0x1cd418681c111ad 0xffc19788110e2e))) (q (q (w 0x12cc29384890a06 0xcbe69983870d02 0xdac1c3c9031d01 0x68c18c88e31efa) (w 0xcbc78682fb0fc6 0x17fe17d8a908a4f 0xdac335834515fd 0x2b8c6b38f9e8d8f)) (q (w 0xa0418c88e3068a 0x122427d83f90542 0x17fc36384d91e1a 0x3c3418c88e309b2) (w 0x149c2e1832f0a4e 0x17fe47c85fe8a4f 0x17fc76e84150cd5 0x3c8c587441586d6)))) (q (q (q (w 0xbec26c8527082a 0x207a20ac32f1e1a 0xdac71845279b76 0x68c26c8ad117e6) (w 0x1f84402880b0b76 0xbec18c88e3082a 0x1f8220ac32f1e1a 0x17fe54282fb1f56)) (q (w 0x205c40d861b1919 0x257630d88308d8f 0x25a441c8f1b105d 0x25a441e46c78d8e) (w 0xc6447189f50d8e 0x2340f846c7950a 0x17ec0d585f30112 0x2e7c5fd86530286))) (q (q (w 0xd1429081ad17e6 0x11cc2ff86c7100a 0x14f43608461094a 0x68c17d831911c6) (w 0x194e1b588ae8bff 0x27d442682fb1522 0x1e047d18cc88d8f 0x149e29382fb1f52)) (q (w 0x149c79f8505126d 0x14161ff83f90d8e 0x17fc28289f5051d 0xffc1fc8f9509b2) (w 0x1054197848909f6 0xcbe76b8520851f 0x20dc465887d1089 0x212c4708f871f4e))))) (q (q (q (q (w 0x13642588d3313e2 0x68c147831911c6 0xdac75f8678882b 0x16ec18c88e30346) (w 0x20fc1e987290ec6 0x141640982fb0fe2 0x186c59389f51089 0x212c2828f0d106e)) (q (w 0x1fc418c88e309b2 0xffc7ca882113da 0x1054147848909f6 0xd0c30d8740851f) (w 0x3c9c4174415927a 0x1d3c0de86f48a0b 0x17fe34387ee8a4f 0x3922363c6871021))) (q (q (w 0x2012394c6ab038a 0x1c4a43ec1a30a42 0x3cd440c48cb9776 0x1cdc6b18abc91c3) (w 0x201249ec1a31032 0x1aaa507c735038a 0x21f255ecedd1746 0x29543aa487d9192)) (q (w 0x2562464c8190e6e 0xfe453c4aff8686 0x14f45b984fd0716 0x1cdc0d98754962f) (w 0x3bac4024b959652 0x66e0d1819a9777 0x2caa4aec95d1085 0xc6420a4b2b8346)))) (q (q (q (w 0xffc5b984fc882b 0x66a5fdcb8b0a76 0xe2c5ec4c2781e2 0x1d3c214875c97b3) (w 0x32ce5c7884c994b 0x286a6b3cba31085 0x287c39b4a1b8c92 0x71439a4a1f8346)) (q (w 0x382e5c783909b77 0x66a718cea3122d 0xc0468b4e8181ee 0x192449686789dd7) (w 0x68c1478a291b4a 0x24b439485209e37 0x2e5429047298346 0x24f478d872906d6))) (q (q (w 0xa3c514892d09b2 0x2fec7d347298346 0x2a6439a493d97b2 0x13f449e8729100a) (w 0x122426c8a29125a 0x1f8a54cc1a3051e 0x2c3a78dc81915da 0x136478d86ab06d6)) (q (w 0xa3c54c84f5125a 0x3c8e6788712961f 0x148443888e115da 0x13e449681a309b2) (w 0x228c2ae4f2789ea 0xa841e483bf0502 0x19ac11e89ed16ae 0xcba451c673115e)))))) (q (q (q (q (q (w 0x24b427c84d910e2 0x3c9c451836b09ea 0x2a641478b0f0346 0x2014438887c9147) (w 0x24b45f588a310fb 0x136454c84f509f2 0x71439e48a3851e 0x68c2908e95164e)) (q (w 0x2ad4536832a9533 0x205c0a6834308c2 0x207c39b881b143e 0x2a8c52e4a1f8c92) (w 0x2fec50f8a9912ba 0x36a426c86490e52 0x68c1478a291146 0x20145a987348e53))) (q (q (w 0xa3c26c8a290e52 0x6e430847298346 0x3c6c355836b0eaa 0x3d3a50fc7190fc6) (w 0x2d5c4388a1f172e 0x228c6d4881f1036 0xa3c39484f909ea 0x232a50fc1a30c92)) (q (w 0x14844388ed3164e 0x2a8c76e48cb8346 0xcba536c1a31206 0x68c6d484d906d6) (w 0x21c46d484d914da 0x228c6d484d91196 0x1924147872909f2 0x13d427c887d143e)))) (q (q (q (w 0x13644518da90e52 0x13e449e428f851e 0x1a1c425432f97d6 0x37e472c47298d02) (w 0x2b7c140837b185a 0x23aa43ec72906ce 0x1cb43e287110af2 0x70438545798f8e)) (q (w 0x21f46d286031af6 0x15e4394836906ce 0xa3c24484b30a06 0x14422bcc8c109fe) (w 0x30a41bc8e370512 0x396243ec72906ce 0x228e71b8c2d1c3a 0x1364147887d10cd))) (q (q (w 0x704393487d8af2 0x180c1b488cb8e16 0x180e30188ca91d7 0x15e443388eb10f9) (w 0x1fc22bcc4d9051e 0x34fc3ae48679822 0x13fc259857890fb 0x232e7d389f08af3)) (q (w 0xa3c77e88e31161 0x3e1c465884d0e52 0x23ae66b84ff0af2 0x287e0d1884d1d51) (w 0x228e39488a31319 0x3244536c9df04f5 0x12cc1b388a29547 0x12b428188eb1196))))) (q (q (q (q (w 0x335c27f85791f0e 0x15e60d987428a07 0xda4451c4b30c05 0x13fe27f88eb0a06) (w 0x3a02281c1a310f5 0x1a0440941af835e 0x13cc2d6839090f7 0x14843dc48cb89de)) (q (w 0x3c8c3f148eb8346 0x20643558aec961f 0x6760d1819c964f 0x1efc512ca250f2d) (w 0x32da608c7c50f66 0x23aa616c293052a 0x232c3e3868109b2 0x2a92475c28f09fe))) (q (q (w 0xe1a66bc1a31b4a 0x148466b43878346 0x230427f88cb05f6 0x23ac1b381a309b2) (w 0x1d2c1b58a248a43 0x1efc3e287b9037e 0x2a92475c2fb0f66 0x68c6d288cb05f6)) (q (w 0x6fc48b8678944b 0x28941b48aa58346 0x230447582fb1b4a 0x13fc290828f1196) (w 0x232c29088eb06ce 0x2fca475c28f09fe 0x1edc4028a2586d2 0xa3c29088cb11d6)))) (q (q (q (w 0x3bf4576452189fe 0x19e2475c7b30f7e 0xd9c45781a30e52 0x1ca44758a851182) (w 0xe1a475c28f0a42 0x29bc3d043878e52 0x1342537c819102e 0x68c55044d18346)) (q (w 0x2a841b3879e9543 0x23ac3db880910f6 0x23041478521150a 0x11847aa8aea8a43) (w 0x1efc3e387c112d2 0x7ca43dc4d90f66 0x2af433c48eb82ca 0xda41c38b27154a))) (q (q (w 0x34cc39488f909b2 0x13fc460852110f6 0x21ec1b381a3051e 0x23aa1c3c28f0a42) (w 0x3aac54e487b82ce 0x202c40981a306ce 0x2e8a475c7b7101a 0xe1c4754969944a)) (q (w 0x6721c3c521051e 0x3bf433c45218286 0x13fc6998f0d041a 0x1f1433d88e3070e) (w 0x19e60d1828f0f8e 0x280a27fcd3309fd 0x3db46b848eb8a62 0x3dfc3b14a258f72)))))))) (q (q (q (q (q (q (q (w 0xc0450b4aa19042 0x3e542448fae942f 0x2a961c384ff1e1a 0x1fc217dc2fb143d) (w 0xbec31d8e891542 0x3c3433c84d906d2 0xd9c27f8aa5070e 0x6f452d42fb8cf2)) (q (w 0x162c14088908cf3 0x22461f983ff15be 0x287e418820b0f51 0x285a550cba30f81) (w 0x2032552c20b0ac6 0x136410589691122 0x13ea448c5bf0f6e 0x201440488910912))) (q (q (w 0x1f841c384ff1e1a 0xd9c17d879f051e 0xbee17d828f0f6e 0x239460843879452) (w 0x1ecc751874a89f7 0xe1c27d87b689ff 0x24f455044fb851e 0x1cb40e287b309b2)) (q (w 0x33bc14782fb0f72 0x2d5a448c4fb070e 0x3dda472c2fb172e 0xcbc43887c11eda) (w 0x2d5c65987c50d0a 0x23943de82fb09f2 0xe1c3dc84fb1122 0x67227dc1a3051e)))) (q (q (q (w 0x68c5394891810e 0x233e0d188ce92d3 0x29ce1fc83ff1a2d 0x24b4550cf670fc5) (w 0x13ec1b48b9509b2 0xa046fc4abd870e 0x1d6c71a88189823 0x32ce71d836915da)) (q (w 0x1aac3358e311c91 0x13ec1b4892d1966 0x2a3a55ecabd070e 0xcf45e08ee30ad2) (w 0xac41be83790502 0x29cc27e848f10ea 0x2af440888050602 0xbec26c8369172a))) (q (q (w 0x68c1c3892d09f6 0x2a3e1b484fa94e7 0x10a46528a550e79 0x232461f81a30a46) (w 0x2eea291c92d172a 0x2e545508523172a 0x24b426c8a73151e 0x3a8c3a44523870e)) (q (w 0x1e7c3d0872b06d2 0x13ec291879b0f4e 0x71439d4523870e 0xbec2918b169193) (w 0x3a545504a73870e 0x29ba547c92d0fc6 0x2bb461f4a6f925a 0x2eec457892d14de))))) (q (q (q (q (w 0x2bb44648a6e9543 0x2a8450788af125a 0xe1c2918a73151e 0x13c470b452389b2) (w 0xbec29d8bfb16e6 0x13b42788e0a9193 0x29be07b8cac941f 0x29ce39381c30dd9)) (q (w 0x3a3c547cd090fd5 0x2a6416386329543 0xa0c52782eb018e 0xc0410589b3050a) (w 0x136442188311036 0x207a163c92d115e 0xb1c70e8a999746 0xb1e550828f09b2))) (q (q (w 0xb1c55ecb810f41 0x122427e893d1542 0x148c46482fb09b2 0x3a543f142c7870e) (w 0x1cf40e2881a8a47 0xb1c1b48b949193 0x2c3a163c38709f6 0x2c9c4024387896a)) (q (w 0xa044a5493d925a 0x21c439149b39366 0x26cc3b080870b2e 0xe1c4968369127a) (w 0x387440d493d89b2 0x2bb441c49b3903e 0x359c30f8ba3101a 0x13641c3893d1366)))) (q (q (q (w 0x2d5c27a892d09f2 0xe1e27d82fb058e 0x136427a8f670f41 0xb1c27a892d070e) (w 0x21c438f438785f6 0x38743ae8cad01ee 0x26ce54c8842927b 0xda44d9893d1579)) (q (w 0x13641c38e0b1542 0x13ec27a84f709f2 0x28521c3c2fb058e 0x2c8430f8e29037e) (w 0x207c0df8760927b 0x1e840df87489367 0x26cc496893c9533 0xe1c27d83691532))) (q (q (w 0x24f617d82c709ea 0x187c40b8aa51035 0x3324552875c9543 0x2e5c6e28aa1037e) (w 0x2a6430f893d1c16 0x2d5c1c383691366 0x24b427d84f709f2 0xb1e17d82c709ea)) (q (w 0x1c5a1c3c1a315b5 0x1e7a27dc71d0c8a 0x296c378493d9842 0x166466c89f494b7) (w 0x1ee41b584fe9543 0xb1c17d872d1452 0x13fe14787bf0f6e 0x2d5c3e284b51449)))))) (q (q (q (q (q (w 0xa3c26c84ff09ea 0xd9c16344ff85f6 0x6cc59d44ff89fe 0x1edc1b5874b1d86) (w 0x68c14782c70e5a 0x1f041868f48944b 0x3bf4438832f0e22 0x13e427a88e50f7a)) (q (w 0x1a1c27f82fb144a 0xb1c1b3828f0f8a 0xb1e5098a72851f 0x211a17dc9db0fdd) (w 0x1eb2197c61f0c4a 0x13fe19787ab0c32 0x126a0cfc1a3033d 0x68c292449b8346))) (q (q (w 0x6860d181a08a4b 0x147a26ac1a309a9 0x68c28e451f8346 0x127e0d1849e8a3b) (w 0x1272250c1a30941 0x68c26b449d8346 0x102e0d1840a89af 0x1022206c1a30819)) (q (w 0x68c20744098346 0x23960d1893a881f 0x329a49dc1a315a1 0x68c56c49db8346) (w 0x28960d18d0a9427 0x2a721cec1a30739 0x68c5294a738346 0x2a760d18d1494a7)))) (q (q (q (w 0x2d4a552c1a31635 0x68c5ce4abd8346 0x2b660d18d5c95a3 0x2a2256dc1a31b65) (w 0x68c5724a898346 0xfb60d183ec95cb 0x3672573c1a315cd 0x68c7104b0f8346)) (q (w 0x299e0d18a66962f 0x248a58dc1a31b79 0x68c57a49238346 0x2c9e0d18ef295eb) (w 0x19a0adc1a302b5 0x68c2e340678346 0x171e2dc88b08347 0x67259dc1490335))) (q (q (w 0x1a9c3a44147828e 0xda40f046a79b02 0xbbe17788d296a7 0x127a469c4e71a71) (w 0x2e763338b8181f6 0x103a5ddc4610939 0x11842504bfb8732 0x167459285d69843)) (q (w 0x30fe56f8390964b 0x2e72652cad91c81 0xe6424f4b9d8732 0x112c2e48abe994f) (w 0x66c4a18d7c9967 0x33be03a819e99af 0x1faa685cdc10ded 0xb8c684496992d2))))) (q (q (q (q (w 0x1640c44d158512 0x357633385249a7f 0x6ba6b3c66706f9 0xd9c3e141af8292) (w 0x35ee1b5875e9ae3 0x1cfa6bec071033d 0xdac3d54d8192ae 0x3d643904d9d865e)) (q (w 0x3c1c0de88470966 0x36743af866712c6 0x36f6045841c9b67 0x36743af81b906f9) (w 0x258c2598721061a 0x18026e0c8470cce 0x24fc1bc4e0b8542 0x210422b8e0b03ba))) (q (q (w 0xc346e082810512 0xd9c25987210372 0x211c6ce875f1b66 0xcbc3d5866712c6) (w 0x1f0c453880e927f 0x1eac1b5875f06ce 0x13742134db3865e 0x10842924dc18846)) (q (w 0x1d7c08a87209c17 0xcbc3d581bf0392 0x1d7a08ac93f103a 0x33435e4d9d9b3a) (w 0x199c70540cd88fa 0x45449f881d0d7b 0x1c4253841c9c43 0x258c6ce80870fda)))) (q (q (q (w 0x454078819f1c42 0x87464341159b3a 0x9ec06280430036 0xb240cf819d04fa) (w 0x188447b8962843b 0x357440e4115822a 0xcfc6b842c9927e 0x3d9a643c32f0f56)) (q (w 0x5141a98d9d89d2 0x3143338dd30d2e 0x35c2062c69b195a 0x31400d827f063e) (w 0xde46438c411872 0x199c3c587d91052 0x21c19787ab0ce6 0x24fc40e82c9084a))) (q (q (w 0x1fb46568283050a 0x316274862c8037 0x21242eb869d0549 0x1f644148f03018a) (w 0x35c2062c93f103a 0x31418780f51ba6 0x1a8c1c486b708f6 0x20a46208c390d36)) (q (w 0xcbc3d5878b0fb2 0xdbc14182850502 0x3141848846818b 0x3c242108cad0036) (w 0xb243f68423084a 0x21c0ce893f103a 0x8741bd401b8fda 0x1f6441480c586fa))))))) (q (q (q (q (q (q (w 0x21c33986670f16 0x317200dc01b0fda 0x1c46d940f58b4a 0x6e3af801b022a) (w 0x8442b483130465 0x1eac1b5801a822b 0xc346b3401b865e 0x15045f388710e42)) (q (w 0x10a43f68f0b0756 0x211c29289630842 0xa2449f881d0cce 0x6e310801b1082) (w 0x35ea0a2c0870189 0x24fc40e801b037e 0xdda00dc32f0f56 0x1a5c0fa82f9067e))) (q (q (w 0x81c10482370476 0x3b5210ec27d04f6 0x170c458823386d2 0x57c0d580910fda) (w 0x72c381868d0036 0x1d7c0d681c50e7e 0x22436a42a5837e 0x27b405c42c9811a)) (q (w 0x108428e430f8306 0xcbc6ec80be865f 0x1f0c346814105ee 0xdbe47e80b8865f) (w 0xcba211c0eb02f6 0xb5c330432f89be 0x2e414a8181196a 0x2da23dc0bf19f2)))) (q (q (q (w 0x2d7c5f581810a72 0x11ec47e844f1a02 0x108c0a0832f1092 0x16dc458430f861e) (w 0x3b541878841065f 0x58436a880f0062 0xda415282c90356 0x72c381868d0036)) (q (w 0x72439081c50e7e 0xa960d681bf0ebe 0x1a34187c01b1161 0xdba211c8410b6e) (w 0x22c21b7c13101d6 0x106c3f6847b8b86 0x2e401b839107e6 0x1224346801b11fa))) (q (q (w 0x3b54211836f0312 0x1b5402c816106d2 0xa9408681130592 0x1d7c390873f0e06) (w 0x6fc0e481c50396 0x1a1428e42a5835a 0x108e4f680c08593 0x6420c1c1830171)) (q (w 0x13d46ff40b18162 0x147625c88f089d3 0xc3a29cc2a5103a 0x315439f430f8d02) (w 0x1c0c152881d0386 0x1ade2da88b08d47 0x1d7c1b48ec9065d 0x6c624873f0366))))) (q (q (q (q (w 0x212434082a5103a 0x3a0a36ac6a30a72 0xdac2e887ab0ac2 0x211c23383ff0036) (w 0x14e4424868108ae 0x312439f81b30ebe 0xa9440e86d51082 0x4f406045398d46)) (q (w 0x2072351c0650312 0x1b5629c82a50f6a 0x1eac3e18a2d1091 0x3a41b583691202) (w 0xff442081890522 0x1cfc0de875f0896 0x287436a87030386 0x6b442384b708ce))) (q (q (w 0x14bc152881d0a72 0x14e4152881d035a 0x1a1c71588b09203 0x119c423844b0872) (w 0xa9440e801b0a5e 0x24040b18ed50a72 0x1d7c0d681c30e7e 0x58e36a8703037a)) (q (w 0xc3c2e18a6b0fd9 0x13bc61e8453077e 0x6e43af82a5103a 0x70439f81c70e06) (w 0xc3a277c1630e42 0x13bc51088410b6e 0xa9440e81b90ebe 0x58c39081c70e06)))) (q (q (q (w 0x13be345832e861f 0x212427a8a211082 0x6e43af801b061e 0x71c38182a5103a) (w 0x58c39081c10e7e 0x1cfc27a8949061f 0x20740b187210382 0x5840c44539854a)) (q (w 0xd7476a46d580b2 0xc3c4a489018cc2 0x14e429784530916 0x71c0e087030e7e) (w 0xa9440e81630e42 0x122c4804163835a 0xb4c19d430f9292 0x2d8433085810c2a))) (q (q (w 0xf9420e80710a42 0xd7444181631bf6 0xefc119875f1daa 0x37ec5b3830f0722) (w 0x14e64a48ed506ba 0x2fac3908f6b1081 0x24065b3884710e2 0x105c3d58d890fd9)) (q (w 0xefc48087ff06ce 0x58c5b38391078a 0x1d7c4a4835d1bf6 0xc3e18785390466) (w 0x3b5229cc1ff0add 0x31cc330430f861e 0xd74124833b06ce 0x2c76a81671292)))))) (q (q (q (q (q (w 0x362a187c30f1bf6 0x34244204901810e 0x24ec1878e52927f 0x16dc345801b1162) (w 0xa96152880f0912 0x211c390833d1f35 0xa9440e84b70cc2 0x122c244868b0512)) (q (w 0x6c6fd88b0854b 0x20ec2de88470d0e 0xa9442089bb145b 0x312152c4890916) (w 0xfc42094c878512 0x32d46f8853e8827 0x11241ab835b157e 0x26e45fb844f19b2))) (q (q (w 0xa2438188410b32 0x37ec4a48281050e 0x6c2774d719daa 0x362e1e784d69af7) (w 0x22c26d9c4211539 0x15a453c4dd38c82 0xe2c1c7844b1756 0xf561ea8bb89bb3)) (q (w 0x37fe12f82650181 0x151a710c3d309ad 0xfcc1f245478db6 0x38a62108b428db7) (w 0x1bec40c8d850ea9 0x1a34345881a9b0b 0x23c458e83908d17 0x111425684b114f2)))) (q (q (q (w 0x38c6394892d1b52 0x211a71ac6870f89 0x262c5784e378d0e 0x38ee343883c9317) (w 0x36a2720c6871a55 0x1c8a729c7291832 0x52c28a8e598d0e 0x122c0f0866106ba)) (q (w 0x2c7448f839108ce 0x6b40388e310126 0x394c39488f10a5e 0x1d820f0c92d088a) (w 0x12dc3918515034a 0x3a0e34381ad00e2 0x10140ed806b0bad 0x23c41c884bf0b46))) (q (q (w 0x1a1c741880080d7 0x38c454f81e100d6 0x1ca4478852f0836 0x36a449684451ca6) (w 0xf6c5f58da880d7 0x2cba0f0c06b0e52 0x36a422281e11496 0x394c7188729125a)) (q (w 0x1a1c3a04a9f80d6 0x5340ab891f03a2 0x19841ae8b52965f 0x2cbc6874b538e52) (w 0x2d4c0a58e3508ca 0x358471a4b2f8cca 0x2b0c2c78e3b16a7 0x11145628b2f1c6e))))) (q (q (q (q (w 0x12dc0f086c71b52 0x24b4718806b079e 0xcc424584890e52 0x2cbc71b85f50cc2) (w 0x36a43638445158a 0x122c2448483096e 0x1ac1e78e310e52 0x2c7439441e1925a)) (q (w 0x11142338be11b52 0x394c7188da9097e 0x7844968a9f00d6 0x12fc0558f1880d7) (w 0xe2c1c785a30bae 0x2a7e4e78be883c3 0xefc597c0ab1109 0x39625f4c3910d3a))) (q (q (w 0x52c71a8d5b147a 0x2fa4245866106ae 0x27c454f85a51c82 0x36a448f8a3f03c2) (w 0x7740eb81ad0e52 0x786035852f03be 0xe3c5968beb07cd 0x1ca47ce8d3b071a)) (q (w 0x2cb60f0852f1b52 0x12fc1df8b2f1295 0x1ca46d48f9d165a 0x784035852f03be) (w 0x111c34541e1925a 0x23c2035c06b0892 0x784496868b9832 0x1ae6d4872900d6)))) (q (q (q (w 0x78611f82390a8d 0x20d211fc06b0bfd 0x3ca420545478d0e 0x1b1c1e986690d0e) (w 0x1ca411f8beb1c76 0x115c225842100d6 0x19945024b2d925a 0x8fc36383d30cd2)) (q (w 0x2fac561858f1c76 0x28164968729071e 0x1a1c39180fb0f59 0x163c1b38b52965f) (w 0x2cbc71d83d316c2 0x249411f84b71816 0x1b1c5028e37095a 0x24b4394848917d6))) (q (q (w 0xf245d4423f871e 0x1b1a502c39113e2 0x27c42a38925154e 0x2a9e03585ff125a) (w 0x1eb25a9c4f11735 0x15045024b9b8d0e 0x1ca45a98beb154e 0x24b471b823f00d6)) (q (w 0x1ca42a58a78954f 0x2ea61e48b2d047e 0x151c2b480f51c81 0x198c4e58b2d1752) (w 0x2ea659685d10e52 0x199c5ce899f0a8d 0xefc1e4806b0bfe 0x30a45cd823f0722))))))))) (q (q (q (q (q (q (q (q (w 0x119c4f88925165e 0x288448f4547925a 0x1ac2ff8f29010e 0x119c2a38722933f) (w 0x14544924547925a 0x24b4233872313e2 0x14541b5891e8a2b 0x14bc0d6899f0a8e)) (q (w 0x1ca45d485a3165a 0x281228ac687125a 0x19a43328a9f161a 0x1b1c1e9823f165a) (w 0x23c45c784f11c76 0x24b42ff87290a2a 0x195c56e406b80d6 0x2e3c1e4806b0a7a))) (q (q (w 0x2a9c28a88f11452 0x24b43948b2d047e 0x75c229852e80d7 0x14561b587a8847f) (w 0x3362035c06b1b51 0x1d022a3c5d116d2 0x16945d845ff8292 0x19a603588b08caf)) (q (w 0x256a363c0750339 0x26dc39b472999ea 0x1eda48fc06b0f72 0x2062492c97119ae) (w 0x166466c492d8b72 0x16141f88abe92b7 0x267e32188b092e3 0x26d47d682590cc5)))) (q (q (q (w 0x6e45674a058b4a 0x2a9e7678836953f 0x2132586c67d0fe1 0x1cc2596c8f90a76) (w 0x12642074b2f8366 0xda43a844998342 0x2e7622485d69737 0x109a5d4c8ad1161)) (q (w 0x10841b48751037e 0x1ac42c4be98d1a 0x1d44685819c99af 0x379c5cd814a99eb) (w 0x342e2798e629737 0x3cea687c47b0fbd 0x16ba69dc451187a 0x136449d45af86d6))) (q (q (w 0xcc08c88de9b53 0x2e6c5d0814091bf 0x1ac3598033184e 0xcf41ac835502fa) (w 0x37240a187511736 0x1d445cd8c269743 0x7d26f3c1430b5e 0xde461b834f0d3e)) (q (w 0x2e6c3e587730fee 0x1e7417b880101fa 0x1d440ce819b0436 0x37da718cb9b0286) (w 0x119c29786f70872 0x16bc3a88b9b1892 0x37dc54087f49bef 0x1ac718814102fe))))) (q (q (q (q (w 0xcc0a185af1736 0x52c3f98de71b92 0x2d5c70084ba9bef 0x2e6c67a4e01877e) (w 0x33d46248e0099eb 0x2e6c0ce8071005e 0x16bc5d081430ea2 0x88c0a58dc90066)) (q (w 0x38066fb88031bce 0x330e3fe8cc30181 0x2e6c718c0710339 0x38d62d781430ea2) (w 0x33d62d7814319e9 0x38d467a8c690171 0x3ac0bd817f0cc6 0x37dc4018e010282))) (q (q (w 0x2e846e480331bce 0xc52019c5af0296 0x213c0604c6985ae 0x5ec35982630b4e) (w 0x309c0a045a781d2 0x2e6c2458c690b4e 0x2a0c33045a78286 0x37240188b9b0b4e)) (q (w 0x200a2d3c06b0fea 0x2e6c2d3884f9502 0x16bc5d087f30ea2 0x31243fa814b0066) (w 0xa243fe45a780d6 0x1ac5cd8b3e9503 0x5fc331884e967f 0x2e6c59f8de70282)))) (q (q (q (w 0xc42d78ba10fe6 0x31243fa814b1b92 0x2a020bfc5a700d6 0x3ac0bd80c111fa) (w 0x2a061408dc90062 0x504634865f109d 0xc43f98b9b1bce 0x1ac62487f51b92)) (q (w 0xcc2d3817f1502 0xce0a585af1742 0xca0bfc3591d19 0x29474545a783b2) (w 0x19422780c0909f 0x213c07588fc9503 0x22b448385ab03b2 0x16ae2d3806b1002))) (q (q (w 0x1f2c3b987f7190d 0x241c5cd81a30cde 0x1ac62487f5115a 0x16ac3fe875100e2) (w 0x2cfe07181888b57 0xa543fe85b70189 0x1fdc03885ab0502 0x1ac5cd87cb0ee6)) (q (w 0x2e6c63c45ab8ea2 0x309e140806b1743 0x7646138873017d 0x1d4401a8c490fea) (w 0x1f7a2d5c5af0b56 0x23f444387fd1746 0xe4401b80b90b5f 0x2374121805707e6)))))) (q (q (q (q (q (w 0x63407580e309b2 0x1fd45cd8063030e 0xcc00e85ab02fe 0x2fa439c1d91892) (w 0x241c1be828117d2 0x62c26c87f51736 0xcc35980e900d6 0x16ac0bf81d91892)) (q (w 0x3825d1c873003a 0x123c24282df026a 0xabc5d180370722 0x61c200805911ba) (w 0x21cc35980e90316 0xcc00e85ab02fe 0x13642d7413583b2 0x1acc031818d0172))) (q (q (w 0x7645cd80eb01d2 0x20043428a8285bf 0x4d401882df0316 0x16ac0bf87f51736) (w 0x7646248033003a 0x2e6c6d4818a8067 0x5fc62487f503b2 0x330a09ac01d0b56)) (q (w 0x109c16fc4210852 0x2e6c018808f0fbe 0x109e5cd84268b5f 0x1ff40538037187d) (w 0x1f7c213842905be 0x1ac2d788dd0116 0x1acc031818d09b2 0x4d407580e301d2)))) (q (q (q (w 0x16ac0bf80330b4e 0x740ec8c490fea 0x1fec31587a68067 0x5fe370824c826b) (w 0x359a16fc2e51acd 0x80414c42e385c6 0x19f445842e583fe 0x16ae2fd8e848b4f)) (q (w 0x2a7a1c3c3870fe5 0x138421345af8512 0x21ce4838d088cfb 0x21ca46ec1d511dd) (w 0x14743da48739736 0xb1616286949507 0x255a5d1c5bb1161 0x34ea5f4cb9b120e))) (q (q (w 0xfc45f54c2783b6 0x23f414b8bf6987f 0x30fc2a04c7999b2 0x175c48389a0987f) (w 0x2e6c2c5806b187e 0x21cc3fe85410b32 0x241c63c8b089343 0x198c247806b1736)) (q (w 0x21cc3fe85990cbe 0x8842a3855c987f 0xccc61f85691be2 0x91443987fd0b32) (w 0x14fc2a089a1003a 0x26861808a468a8f 0xcc61fca230ded 0x22b474287f48067))))) (q (q (q (q (w 0x151c697879d0602 0x115c42c86f698f3 0x21cc3fe8c791736 0x31e63ce830100d6) (w 0x305403588ad12f5 0x20044838d2f18f2 0x151c43987fd1736 0x22b4687454780d6)) (q (w 0x1fd4210842692f7 0x21cc3fe897b088a 0x2e6c68987f2884f 0x200c22287f50842) (w 0x1fec4bd844112b6 0x21cc3fe8ba90b7a 0x200c26f8426982b 0x1fcc33e873306ba))) (q (q (w 0x11143fa8421003a 0x305443987fd12f6 0x109c32087f2884f 0x301c20e44278ffe) (w 0x17641408ba08cfb 0x1fce21388730ffa 0x22c23facb9b1611 0x1fec31f87ff8b7a)) (q (w 0x241c3fa8dc30b32 0x20042b08427115a 0x1ac43987fd0fe6 0x2c2447e8c3e884f) (w 0x23f42ec463f9736 0x288c1be86f70502 0x15ae1c8856b1736 0x182440089070c7d)))) (q (q (q (w 0x1e741ad85a51782 0x1ac21388730ffa 0x168c2b546f7803a 0x1acc40089070c7e) (w 0x1ff43ce860b0c12 0x1bdc035842710e6 0x1ac45683868ad7 0x197c2cc87fb0b7a)) (q (w 0xe1e43987fd0ad6 0xe1c19e890706f1 0x1ffa1c3cb9b00d6 0x2fa4401456b8c72) (w 0xcc399463f870e 0xce3ce8b9b0c7e 0x66c4e280cb0555 0x30dc2888c390d62))) (q (q (w 0x1d4401987150d4e 0x2e6c3b987f706d2 0x177445683190f3a 0xe1c401806b084e) (w 0x764838801003a 0x2232019c5c11161 0x1ac2b540cb8b82 0xe1e17f82e68557)) (q (w 0x105a213c91d0ec1 0x8e44bc463f87e6 0x6746b2803f002a 0x2b0c0b8403f8336) (w 0x1ac603585248473 0x126a359c4e11a71 0xefc5f0446388c6 0x1c5620d841d0def))))))) (q (q (q (q (q (q (w 0x106c20e86f70a5d 0x1cce45a88388def 0x1dce0b281670db9 0xc4e18883131d25) (w 0x2d1c24f8e4d0ea5 0x1fce18087c48f3b 0x1d823fac79d02c5 0x222c45848019bf2)) (q (w 0x21ce48a880380d6 0x200643987851001 0x7de0fc81f70531 0x223622384b91915) (w 0x2002483c14909a9 0x21023fac4b30fea 0x1cf440688431666 0x15542c44801908a))) (q (q (w 0x24761498bab0496 0x50410280d105e9 0x16dc3fa810f04fa 0x52c48e81f71002) (w 0x2dc44b189490502 0x151a0fbc3930966 0x7dc70183670fea 0x2f9c4a489630726)) (q (w 0xa044778ab116e2 0x2b1425c8c49111a 0x119c1ff84b3088e 0x22c04780710f6a) (w 0x20ea0fbc091014e 0x20fc41e873b1666 0x16f433445479016 0x23044b185470feb)))) (q (q (q (w 0x24760d987408a8f 0x9ea4bcc61d0cd1 0x245430e8367134a 0x19a448a83670296) (w 0x17e24bdc8c10966 0x3c2aa82b31f26 0x202c41f875b0dca 0x105c51f829314ae)) (q (w 0x35144a685bd1ab2 0x7dc709854712f6 0x223414088ef088e 0x119c1ff84b31892) (w 0x22c04780710f6a 0x6cc68b41f78122 0x16f44a6883d0e76 0x2eac2aa8e028567))) (q (q (w 0x111c20b8b711002 0x151c159875a8a8f 0x111c2db85bd1796 0x258c33442b38122) (w 0x25ec5588b711292 0xbdc15983ff0966 0xa04477807103ee 0x2b1425c8c49111a)) (q (w 0x119c1ff84b3088e 0x2234223841b0f6a 0x20340ab87c083ef 0x1eac70e88468567) (w 0x99c32d8a488a8f 0x200603889b08cb7 0x22360fe85a5128d 0x1e224a3c6251161))))) (q (q (q (q (w 0x1ac01947898602 0x25ee00d86688067 0x27f2524c5091b39 0x26dc140873f0542) (w 0xda43e1816306fa 0xdac3d5830100d6 0x295c70e884094af 0x295e1b587ab02c6)) (q (w 0xdac0b185471081 0x20ec6b487fe8a8f 0x235e46b88489743 0x1ac1b4801b1741) (w 0x345c2cc88d69743 0xda43e181631c16 0xdac3d5830100d6 0x207246bcba10a8e))) (q (q (w 0x1c0a52bc8d714ae 0x207452b845710b2 0x58c180854711ae 0x151e035836b0f56) (w 0x235e5f58a051de9 0x161a2a3c547108d 0x32a52bc66304b2 0x203a5d0c37b0642)) (q (w 0x2fa62a3875f02ae 0x1fd441d886517d5 0x35ec420826f1092 0x58c2a3875f0f86) (w 0x1d7c0b18dbf0036 0x305640787c30a8e 0x6742a380750ebd 0x151c3af816317d2)))) (q (q (q (w 0x151e3e18c150e06 0x151c3f685c312f5 0x19bc13d45479daa 0x2fa4190837a97d3) (w 0xc861448665010e 0x23625bfc3f116fd 0x287260ac9b9045a 0xe2c4384c3983b6)) (q (w 0x32d43208ee2987f 0xe4419e8b6698f3 0x19946b882a506f6 0x25244788dfb1292) (w 0x58c7b542a582c6 0x210425c8edf108e 0x322e4a48dfb171e 0x32d627a81db0a5d))) (q (q (w 0x512152cc8b0549 0x312645c66f0cca 0x8cc3af4cc380ea 0x343e270893a99eb) (w 0x33d44078d13837e 0x1cfa67ac2a5103a 0x256a187ccf5061e 0x207267ac9b917ee)) (q (w 0xc3c26c82a51276 0xd6c63c42a582c6 0xc3e4a48ed506ae 0x9411182f1042d) (w 0x35bc45e880885e3 0x339c04f88110216 0xbdc14f8ed506d2 0xc5411780070f3e)))))) (q (q (q (q (q (w 0xb3417882bf0016 0x2012085c2a50c82 0x34240d68bf311e6 0x27c4e284071dbe) (w 0x1e7c4a4866d19ce 0x2032178c2a50c82 0x333c08548bd9a12 0x6e40a08ede8217)) (q (w 0xbfc4e248f3835a 0x5041e589ea938b 0x31e40d680c498f3 0x1f34403866f0cca) (w 0x271476f810b0eee 0xa7c336879f19ce 0x203414482d100e2 0x223c152864119e6))) (q (q (w 0x31cc32f859f057e 0x25246fd8ccf171a 0x8c438812c9a5f 0x252432f859f1a5e) (w 0x339c4e28edf1bf6 0x19b415286410f3e 0x333c6398b8d053e 0x204418082f0971b)) (q (w 0x27c6f18beb101a 0x25245c680070016 0x333c3cf829f1bf6 0x3b541b482a50c82) (w 0x33cc0468a6c85e3 0x25243378c7303de 0x92411a8ccf00e2 0x3b5417883351bf6)))) (q (q (q (w 0x1c433789d494db 0x35025c6c2f1046a 0xabc5c6880d0b32 0xa94320894914da) (w 0x3b5417883351bf6 0x3054643880c94db 0xd44798141015a 0x35c068800f10c6)) (q (w 0x19bc3328007055e 0x1ddc3e688071292 0x3b5417882450216 0x339c4e28edf1bf6) (w 0x1904667879f14da 0x1c414f866d054a 0x33cc4ea880c815b 0x8d419a80ad18e6))) (q (q (w 0x3b543378ccf05e2 0xa943208dfb1292 0x1c45f440ad80e2 0x1be454188048217) (w 0x6f45f98edf048b 0xa9432089490372 0x39340cf42af99ce 0x5b403888e70cfe)) (q (w 0x42c11a833b0096 0xabc062410b86ce 0x201c33786650512 0xa9432087770f9a) (w 0x104a178cce700e2 0xa046f84335809e 0x8d429f827b0827 0x305419a858b0b0a))))) (q (q (q (q (w 0x1664038866f061e 0x26a19ac9491bf6 0x42a04dc8fd1352 0x123c04d89b90502) (w 0xc6419a866319e6 0x166467380ad1daa 0xa9432082f1101a 0x26e15789491bf6)) (q (w 0x1e7a056c165030d 0x325458483670602 0x33cc40882dd015a 0x28c7d280ab061e) (w 0x16645ce8449052a 0x19044a48ed50cca 0x2c04f8097054a 0x22f46fd809b000e))) (q (q (w 0x1e7c56b82a50c82 0xa943208ed506ce 0xabe47788048217 0x6b40dc8bf31dbe) (w 0x1c005809f0216 0x19044a48ce70136 0x12e45a5409b854a 0xda404d410b896e)) (q (w 0x1994449409b9daa 0x20441808b0885e3 0x2fcc27a8804866b 0x5e40c14863992a) (w 0x2c605a80b082f3 0x32545f984e91009 0x387440840b5835a 0x252411980b50307)))) (q (q (q (w 0x1e7c1528641101a 0xcd2449c2a50c82 0x3dd219ac66511fa 0x201c3378665028a) (w 0xa9432087770f9a 0x516140823319ce 0x19dc20e85550a7d 0xcd40a289a911b2)) (q (w 0x16643318cf3091e 0x37ec4a480b51126 0x19043cf82330136 0x32541bd4145854a) (w 0xa040a2833d06ba 0x8cc4a48ed50cca 0xaba0a2c2a50c82 0xbaa157c1ad17e6))) (q (q (w 0x1e7c180820b0cda 0x91219ac2a50c82 0x2162122c1bd17e6 0x2e7455f46778cca) (w 0x22f42cc89b9089e 0x91418086770df2 0x204419a80f71dbe 0x37ec4a4854b0a7e)) (q (w 0x19043cf823319ce 0x3dd219ac145054a 0x26c2108429083a 0x8cc3328bf30a4a) (w 0x1be2449c2a50c82 0x19bc3328a831986 0x1ddc3e688071292 0x2014144823319ce)))))))) (q (q (q (q (q (q (q (w 0x22f615286411126 0x21c37c88bf1ee9 0x3b7c07b88cf161e 0x8cc673809b117a) (w 0x190444988050f3e 0x1ed437c409b854a 0x6e40de88631dbe 0x20141198ce71292)) (q (w 0x26c15286411126 0x37c41878cd88137 0x20342cc89b917ee 0x252419a88090136) (w 0x51415286411bf6 0x25c420885848137 0x33641878df10a7e 0x25242cc89b917ee))) (q (q (w 0x26e04d81451bf6 0x51640682af0305 0x3dd404382450189 0x201c4a4866f028a) (w 0x3b7c14487770f9a 0x20341198ce70b5e 0x19043cf86650136 0x26e76a8367054a)) (q (w 0x22c20a2c9ed0541 0x6e43aa418390aa 0x1c82119ced70e32 0x2eb2122c7250c6e) (w 0x33fc3aa42a187e2 0xabe61a87ea854b 0x2e5445b81671a7d 0x2dc45b430f835a)))) (q (q (q (w 0x16dc40d4335835a 0x140e30d85028823 0x16be3de863d106d 0x1072320c6491009) (w 0x1faa449c41f07e2 0x1a2c29748bd961a 0x484255468b888a 0x1d3a479c3ab08e6)) (q (w 0x28f43fe49d59ee2 0xd6c121833a94db 0x261e332898695af 0x78a584ca830dfd) (w 0x78e05e80bb0062 0x2eea586cb890675 0x36f44974b898cda 0x2eb61b3889c971b))) (q (q (w 0x2fe261ace231009 0x14641b48bf30c8a 0x2c2438e4c73913a 0xda43ad81b9037a) (w 0x2c266398c35113a 0x70c27d8a830df1 0x2d2643c7350382 0x1914643835d06d2)) (q (w 0x22746398c351612 0x2c261c78baa816b 0x452560c38f1581 0x73c36a4115852a) (w 0x2eae0ee8d0a8dab 0x231a480c5c31201 0x1a140ad48c78b66 0x265630c899482b7))))) (q (q (q (q (w 0x233a0fbc1df03ed 0x1a1c1464c878372 0x19de0de8676851b 0x149257acf3915e9) (w 0x111478e46898d12 0x26ae2e089aa999f 0x127a673c6231ba5 0x189c6534d0b8c46)) (q (w 0x261e0de8986994f 0x2c5a5c6c0051719 0x1a0c31a4b178376 0x34e62d186629a5f) (w 0x1a8a066c3830199 0x12543ce46a383b2 0x68e34681a28f3b 0xdba346ccfb14bd))) (q (q (w 0x79c0f0436f83b2 0x285e3438a1683c3 0x22c2157c8bd055d 0x24420d46878d0e) (w 0x1ac1bd48bd888e 0x231e30d88c699f7 0x140a4cac6371329 0x111465945038d06)) (q (w 0x1e76311879c9967 0x2e82346c3ab0d19 0x1a140da4ba18cca 0x1a163148a16836b) (w 0x7205ac0b51181 0xe8c1c84a178dde 0x3516322882e9a77 0x265a6b2c3691139)))) (q (q (q (w 0x3a1461a4d678416 0x3abc0838b889ad3 0x28245d68ebb1aca 0x37ec33686650602) (w 0x28267568bad1d76 0x2e261ad83571a69 0x1d226b8cd7d0839 0x2d46c44d7b8602)) (q (w 0xf400b89929afb 0x1bbc6c68d6f0692 0x1d4a00bc3791632 0x5fa6b7c75b0c8a) (w 0xa047438da10892 0x5fe332837d1a12 0x2c3c37f88c1016a 0xc046b28d6f020e))) (q (q (w 0xcec7588bad127a 0x1cec1ae86ef0286 0x230405a8e2715d2 0x35bc5d6893d1412) (w 0x35ba574c6451aca 0x2eb449e8d651afa 0x1be2574cae91afb 0x50c19d8b0f02fe)) (q (w 0x2d439a86ef06ba 0x3ac41808a091182 0x24f46b28d6f020e 0x35f47138ae9175a) (w 0x35bc57487cd002e 0xc64758893d0602 0x2eb43328d651412 0x5e05a8dfb0bba)))))) (q (q (q (q (q (w 0x19b434a827105cd 0x3f41428dfb0bba 0xd241a6819b033a 0x2d4332837906fa) (w 0x5fe33686651c8a 0x24f2138c0b51789 0x5fe5d6827102fe 0x7a40f286e70ec9)) (q (w 0x24f20bfcbad02fe 0x2f8a0f2cbad0602 0xda46b742718762 0x7940bf8349913a) (w 0x1cec322873482ff 0x63c09d80ec869b 0x1344f2828f031a 0x4ee0f98055008e))) (q (q (w 0x198c147849716ad 0x9340fe825d042e 0x21ec19d813b0016 0x17d42fc860b0a7a) (w 0x2eb400b801d10ea 0x22746fd88c106ba 0x279414786608277 0x2d5a24bc53d0bd2)) (q (w 0x215a34ac28f10a2 0x76437f8857850e 0x1a540c6818f01da 0x154023849716f2) (w 0x2b5c19d8b05046a 0x4ec23986e502ce 0x5c00e88750cde 0x22741ae8dfb175a)))) (q (q (q (w 0x221c63644979182 0x21ec51186fe90f7 0x21d405a88911c4e 0x24f46fd8017003a) (w 0x191424b88c1175a 0x5fc6b28d6f069a 0x28260388c30892f 0x3a0427d811b033a)) (q (w 0x2d449e8d651ade 0x2b5e5d68017003a 0x35bc56b88911c4d 0x1be256bc0b51aca) (w 0x1a540c681d910ae 0x1de402a8047009a 0x4ec19d8473046a 0x3a0427d8ad711ce))) (q (q (w 0xc641a6835d092e 0x359444e893d1ade 0x230405a866f02fe 0x37ec5d68017003a) (w 0x2c144f2413b9d62 0x235429e828f161a 0x23042f986610cbe 0x37ec5d68017003a)) (q (w 0x227409d81430676 0x19b45148d6882ff 0x327c4e98f18892f 0x7424b88c08d2b) (w 0x3ac40f28bad002e 0x106a0bfc17f0bf6 0x13ea24bc8511812 0x3a1c2d18871190e))))) (q (q (q (q (w 0x125c71380871a12 0x198c586825d160a 0x35bc75881e502fe 0x21d405a833b06d2) (w 0x37ec00b801d1182 0x24f444e813b0286 0x7941bc413b975a 0xcf405a86651d62)) (q (w 0x53439b40b58276 0x1d646a388c68277 0x5fe3a887610eba 0x135c26881431b6d) (w 0x134603c870083cb 0x1996410863d0f71 0x1eda1f1c3f107c5 0x1ee43e388518f02))) (q (q (w 0x231e2928d2c90af 0x239e4058f910fc1 0x174256bcf6d0f71 0x166c4b885d71d4a) (w 0x18ec3d74ae998f6 0x1c5c07b879e960b 0x5bc0228190961b 0x3a6c0c54b7982ea)) (q (w 0x1c4418687c4978b 0x15a472385589813 0x359630f88b09a5b 0x1d3c3f081570f65) (w 0x35f66b184d69ad3 0x362623982b90bf1 0x2e526cec04b02e9 0x1d826d0c1ad031a)))) (q (q (q (w 0x1fcc3cb4d7b9af6 0x1ea418088428fe7 0x370e57483d09b6f 0x3afc4818aeb0cd5) (w 0x3e0a575cedd1d56 0x35ec6fe4dc98222 0x379e10586849ba7 0x1d52593c0f1164d)) (q (w 0xa246e94d999b32 0x1e6c62987129ba7 0x1d7404387ea9be3 0x22bc29d8aea9bef) (w 0x4440704aeb8a62 0x1cb41a887c69c03 0x2c144b549399272 0x62a582caa70416))) (q (q (w 0x16fc41a4b7996f2 0x31bc7594e038fde 0xd22705c2050416 0xa7c33682e901ee) (w 0x24f425984fb060a 0x227404d80b5056a 0x35144b543499d62 0xa1c37c496b8416)) (q (w 0x3a1c70e8eb09a8b 0x17ac7048aee9c27 0xcc46808e0b0a7a 0x2d415a893d1182) (w 0x3a1a2f5c89d0136 0x13ec17888710b46 0x198c75889c50602 0x19b41b483311ade))))))) (q (q (q (q (w 0xad449e829f1182 0xa3c44e809b016a 0x30d404d8c730bd6 0x25ac49e42f18692) (w 0x227404d80b5056a 0xa7c3738eb08bd7 0x26c05a82b5127a 0x26aa15ac2f1113a)) (q (w 0x354c2c642f180e2 0xdac45b458d8b0a 0x271677387ea92d7 0x1eba5c1cb830b15) (w 0x27b460d4c339866 0x70c37d4c1b8912 0x2b5a6a9ce7d0e6e 0x382676c81c90c82))) (q (q (w 0x182c44789e30be9 0x29dc69a8cea93c7 0x158c6974ceb93c6 0x240078f809a5f) (w 0xc343b04e0b801a 0x3e3c4f74e238e16 0xe424f7c39f1352 0x180a69ccb571a72)) (q (w 0x13646a14e3586ba 0x38c0564d438ebe 0x38de58189f0815b 0x27de27a8a1d13ed) (w 0x262271dc2a71529 0x1c457e86ed047a 0x23cc29e85f89313 0x2622720c2b708e6)))) (w 0x23cc78c89898b7a 0x1d2c2568e911a92 0xe4586ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,128654806835287),(13,16241320050),(14,14362787926),(21,13826056343),(25,8188248167),(28,900811744359817350),(31,1193225992035504769351963476334033625973735442),(51,8855473083909187567713),(53,129),(55,515044717463179285298995609736),(77,1982587),(78,562999986703556637),(86,56826413324833400894414988),(87,549504033443430435),(88,66498631664601462463430801),(89,138554170097787),(90,15704932475),(98,2596420806301637274700660959600654),(101,56628540211242),(102,2028471242300489109506482273075206),(103,8117414157133615882380),(108,1094498966211584147),(111,1094503917570736158),(114,64383048328715367900954771),(122,1139543210836074669),(133,1139543762404122777),(138,8892371075658583056529),(149,963870386017198219),(154,1053959972763656298),(157,8264843959346414444571),(162,16175046832),(163,265729972281516046),(165,14362820694),(172,122407096840672632358789126),(173,1035928528602734689),(177,16241279009),(180,8855279415932480438384),(181,131952066560058),(183,102265185861787),(184,123709286916303),(188,66800826086393288456257672),(191,72544035643035237434572830),(193,1080990362997047414),(202,4243165518152532762655),(205,17594266632214),(206,17594266632206),(207,17594266599438),(208,17044175241230),(209,4501537040870077300768),(215,409857804741091353),(218,544988887332937757),(240,20605305834445075151186452002658992134),(241,4543774787472882829970784222544007),(242,465513817596995778698006904906),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(250,14905419600110310195234),(251,1013423727491358865),(252,95117554827398),(253,99515601338502),(257,194621209362531),(262,1035941176476033082),(267,100066833784966),(268,126455112851590),(270,21269879245223012960270768591127855118),(274,131953878589552),(281,123155906756641),(284,9335147005763957432527),(287,1013430876665798801),(288,10994736881380184383498),(290,1135040157205880856),(293,102266125508746),(294,128654404575370),(295,128655344099466),(298,60482389129095748591603422651593867307),(308,914332989542064274),(311,562999985160060959),(312,1080990919330291847),(325,4243142982560129671193),(326,66523205206033),(327,133605495595214),(333,16107577488),(334,5301944337),(336,129206643695786),(338,1135030262003638302),(340,11289920813158069854226),(341,8389574763),(343,9298239990315115577376),(345,1080966172666748955),(346,15705235579),(349,837769598330101906),(350,1089973376620331187),(351,1089971177462849682),(352,76473450484245341574242449),(354,2312442301262406305528384630046738),(355,86871888756769),(356,66526963794000),(367,535958595448340503),(369,4390680904153226805279),(370,16107610289),(375,102266997989522),(376,78621994049578),(381,1135040160829710414),(385,66524144877609),(391,67707963308071667656384545),(393,8855270421928506237040),(395,12416557208),(397,4538444011226526048294),(400,4538407992325111545887),(407,70376932425841),(410,67706339863979995392180257),(419,4612231017210392829981),(420,128657961705595),(422,128653330440220),(425,2515266397298923014271456770277404),(439,596734554919356978718689050764),(451,531454995955236889),(452,14942313105852063088706),(458,2028466291749552967052931537059858),(459,1035941176207663182),(461,9039454100151123853394),(462,98531808189608669443899464),(468,53330005327897),(481,8892398125847945208020),(483,131957033410728),(486,436899197137412125),(488,9335137998015013961932),(490,76473450479738445022986409),(491,1360489751955675714276866335415876081542053894),(492,1080990366620901488),(497,128656887890123),(502,38690127670121315522838554),(516,495439944778072134),(517,495439944778072078),(518,495439944778039310),(519,495439394686681102),(520,131956428628064),(521,9335137998015349202993),(522,1035913684188635195),(529,8154253602084701175944),(531,138549069357086),(534,4169428079254035374094),(543,85772108693537),(545,123616354679162591376637986),(550,123709488242833),(552,15101141145),(553,123709286916241),(557,8265082710607321956496),(559,8855446075509857976462),(561,19608141404119258383118773942665428998),(563,15101165721),(565,12470512451469814947858),(573,70376932425807),(575,11327998198126752551818059643479550248442963230754),(576,76473598089726430331855014),(579,133605831123122),(585,1080947483117223969),(587,1067469673812541582),(588,272373105841875619952715841550),(589,64877025181766),(590,64877025181718),(591,64877025083414),(592,531472590289027094),(594,1728663),(606,15034138776),(608,1013430876330262673),(616,1080943082922958863),(617,98967926169768),(618,549489738181591066),(619,549489187821797402),(628,1139534413400637597),(629,122408351372412926619615298),(631,8188248177),(637,128653062004760),(639,16241836151),(640,131953677172766),(641,67078330392679),(642,128658296463466),(643,436896997308817433),(644,576514083919568928),(645,436866758121570326),(646,549916578125628597215060713394414268252194),(647,9298240006262598221958),(648,819738703655469088),(649,463918595677175839),(650,131952066560054),(651,8892393607397393039385),(654,139103322218649),(655,53332488618016),(656,85214298890254),(657,1008919576698273825),(658,70375254392864),(659,927828394321231905),(666,544988886527975456),(667,194621209395299),(668,131957033337013),(670,15705358563),(671,16242229475),(672,16242262243),(675,16241868914),(678,544997684231815238),(680,468430991934480439),(693,70377133752427),(694,15638249640),(699,1085491220019650705),(700,1134992876326101023),(710,1058470170803470504),(713,76171182131347189529133243),(714,8892393619499001766096),(715,436879402505281550),(723,563017031550378094),(725,1103448437078892600),(726,9298244509318174744777),(727,1135033562417815654),(739,576527830432440423),(742,68723436617776),(751,544999333096251417),(757,128658296496167),(763,58827899101234),(767,702627518674624539),(768,1085491220020125856),(769,86871888822305),(770,1085497268072161446),(771,517946946456272922),(775,1139545409590984885),(776,409871000759697439),(777,1103514965451964596),(784,16242229367),(790,4612231019409416093728),(799,995409880751382726),(800,123153557487675),(803,1053944577587634200),(807,1085491219281461263),(809,15436341367),(811,1139543211641249949),(813,130307833176253),(818,1135030263882932320),(820,8188248174),(821,128655075237994),(824,70730536206127803474788490),(826,8855477611149120323718),(827,67623723458577),(828,43432789884945),(830,7674777888649905578151),(831,133055336538247),(834,73446708149107700602953766),(835,67078330433646),(836,62128917184544),(837,1139543211977072800),(838,601711403165235841136890003606),(839,14351864145614343323654),(840,8671005660219421343883),(841,14315123789751604543522),(842,8523413693781327339702),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,1085494517279621265),(847,14942159955973921456143),(849,544756488992145071750031548561),(850,517963990765592607),(851,963870386419859479),(852,3187015),(853,123157517099104),(854,114363102445583),(855,3186987),(856,6510215200),(857,436899196600541213),(859,576527830432489551),(860,517963990765592601),(861,5829828728713110102049),(862,114906951852064),(863,14647165200672710262850),(864,1135040711928479954),(865,15052993570294320398402),(866,3285347),(867,17594266632209),(868,576527280676601881),(871,34458149440711615975153682),(872,1035908187906162790),(873,3285357),(874,8117283551094550700171),(875,1139544311153205436),(877,121509860958346),(878,1080944184179867760),(879,702641815480746012),(880,114363102224523),(881,80273610948728),(882,1053922586415644778),(883,66524144877606),(887,391843406298734618),(891,1013424279260496014),(902,684627416971264024),(906,121509995208846),(916,8634112156677160960014),(921,8855491059270000443406),(931,7583645734),(947,819735405792378934),(949,837749804301860922),(952,927821796849270862),(953,8855279414832968810608),(954,14315123807345938333762),(956,80273610948698),(958,1008886590141939808),(960,68725987041312),(962,47833453879327),(964,544997684231807031),(966,68727597850680),(968,114363101438023),(970,1134987379708313724),(974,819742001318256710),(986,123709823328401),(1017,102266795671609),(1018,8188248171),(1020,126458199982199),(1023,70376932425835),(1024,78621994049584),(1025,100063746375734),(1062,131956832059503),(1063,63172277740117775260721295),(1064,837738256677683232),(1065,131956831281254),(1066,16108011631),(1067,1135030263882399776),(1068,70372502536209),(1069,4353927053985891008567),(1070,1035951067181686880),(1071,12483256440),(1072,837756400163364886),(1073,1139532212363542561),(1074,1058459725644046478),(1075,1135020366264647741),(1076,1058472916629209118),(1077,8264979067335235330075),(1078,123159531102360),(1079,1094503917638443206),(1080,14430077081),(1081,1013409981985144886),(1082,1139544310817661106),(1083,8855473062466563088465),(1084,8855148803293056737310),(1085,968390482009923719),(1086,72541378911013826168340509),(1087,1058445978594369566),(1088,1080990919330169030),(1089,14228791499),(1090,116562125701262),(1091,116562259992721),(1092,954876934080757899),(1093,12214722614),(1094,1139543212312363181),(1095,139102986346675),(1096,43432857034778),(1097,113813212414094),(1098,1080949679992873053),(1099,1080949679992578107),(1100,114363101986887),(1101,954876934013632657),(1102,15704998011),(1103,126458199482487),(1104,131957100691567),(1105,1013428124262826017),(1106,15436791927),(1107,409860003831472142),(1108,436899195593678862),(1109,12214788183),(1110,14362787959),(1111,15436529783),(1112,70376932425838),(1113,1035951071812124711),(1114,58827831902222),(1115,123155906691105),(1116,7637848342013284106256),(1117,1094477525801844870),(1118,1013423729169129617),(1119,1013423728900579470),(1120,16913350779),(1121,69823804965945283049775242),(1122,7896161342680993431751),(1123,73148277191870781319282710),(1124,1080987066341130273),(1125,76171219020334487509377181),(1126,8892366588004559020166),(1127,247715573772001294),(1128,9334975834338937225364),(1129,562999986166915101),(1130,139104596893867),(1131,1139543212648317114),(1132,1139543212648366288),(1133,1044962121573064870),(1134,1139534414675697817),(1135,6752269527285920596103),(1136,1053965468308422689),(1137,16912957563),(1138,68727396524142),(1139,1053955572166770747),(1140,6862904954082770862138),(1141,1058456975589851235),(1142,1040449725382910154),(1143,1139534414675706009),(1144,139103322218696),(1145,8966158069548157690003),(1146,1134992876326314011),(1147,1040449725315334286),(1148,131957100494959),(1149,1058432781971808286),(1150,132505379938449),(1151,138552827412599),(1152,43435675926559),(1153,113261912449102),(1154,963870386419589150),(1155,4501419935183594053661),(1156,123157516910649),(1157,123159664582752),(1158,68008792688825782694953014),(1159,563016481593065532),(1160,117660227395642),(1161,117658348347422),(1162,123707273191543),(1163,100066162303006),(1164,1080977170870689822),(1165,1094504467595583658),(1166,85769960300575),(1167,8264979100320919912480),(1168,968388282987126926),(1169,4501523518525920698394),(1170,837755294745616406),(1171,9298172437973059895374),(1172,68725986779153),(1173,1139543210634641553),(1174,1053965465556934752),(1175,7674777888648294695046),(1176,68009899709672679297040544),(1177,481928594797756430),(1178,1094506661450473502),(1179,1035941174596984862),(1180,138550948626493),(1181,6510313504),(1182,128655075270710),(1183,1090003058869862432),(1184,76473450358130253859586080),(1185,409860003831472150),(1186,132505111175335),(1187,576527830231138359),(1188,16913416315),(1189,16174882992),(1190,16108044399),(1191,128657893744736),(1192,1139539913106604205),(1193,4722929492202801815581),(1194,1040445877024571527),(1195,68723235094557),(1196,549497982438301722),(1197,9335137998013873062076),(1198,131956831346800),(1199,517946946456313882),(1200,6494024117452704669832),(1201,16242098295),(1202,12416630957),(1203,101716705247376),(1204,72543149739856871349731345),(1205,123157584412705),(1206,118211661652110),(1207,97314161377294),(1208,1062978719844016334),(1209,495454786842574862),(1210,8486470663288824971407),(1211,2028404386284037923462673126735878),(1212,67078330368087),(1213,133049095176302),(1214,1134993975368638494),(1215,4353683833213707083801),(1216,72846488539933668825939982),(1217,455612715245090992391564951686),(1218,128649974456375),(1219,67623991894033),(1220,62567740993788519867965470),(1221,626468390562259068385643585740),(1222,819738703655567392),(1223,563012083009683516),(1224,936862532081139847),(1225,282270278373146871828672757766),(1226,563016481592983602),(1227,544983387358937113),(1228,531454995149824022),(1229,806209208243904534),(1230,9335147005214604058805),(1231,576525631207882811),(1232,66524480462880),(1233,10201014327),(1234,128655343681579),(1235,531481384637095958),(1236,132505379938511),(1237,56628540162062),(1238,129207784136843),(1239,129207784038539),(1240,56628540211214),(1241,123155906494497),(1242,1139543212648317098),(1243,576493191654801437),(1244,1139543212648169648),(1245,1139544862318485724),(1246,1053956125748215946),(1247,36876591447815424003498039),(1248,1040445877024710791),(1249,16443654324),(1250,8855473096552094556231),(1251,4464643520833666670617),(1252,4353949547791953354774),(1253,139104060407989),(1254,1085481323139809415),(1255,1085497268072218825),(1256,8892384612298606108870),(1257,127008760782983),(1258,927828394858102817),(1259,71032730763035317487394954),(1260,1085496718249033901),(1261,68727597850734),(1262,138546518958173),(1263,16107307057),(1264,8302003220902327795859),(1265,9335146996966455050421),(1266,1040449725315760270),(1267,114363102093451),(1268,968390482010407111),(1269,14832730312),(1270,1810641),(1271,8892299034010014261387),(1272,15101255884),(1273,128657290551497),(1274,1085497268005109960),(1275,9335156006914488533149),(1276,851282596235452572),(1277,968389382498336903),(1278,1013430876397363357),(1279,819723858168168480),(1280,4280162589091381600311),(1281,1058470170803519626),(1282,9335137998015013953709),(1283,1085491219147604166),(1284,968387729405566991),(1285,138554908508349),(1286,16443482301),(1287,1139543212648308957),(1288,132506252378321),(1289,576527829895405623),(1290,8634004054889317974046),(1291,7896026148918587023386),(1292,70730462446173659377959064),(1293,414381199000559647),(1294,123709823721632),(1295,1080990366620844071),(1296,1085491220019667089),(1297,66524144730129),(1298,563017031751745646),(1299,126458200121478),(1300,139103322218711),(1301,4722911482202070376473),(1302,16242262130),(1303,117661570228358),(1304,7637672709877644050571),(1305,133605831188693),(1306,56825306493165181198278796),(1307,67623992098848),(1308,118211594494102),(1309,7711662360793385787407),(1310,391830761847865369),(1311,1085494517682217105),(1312,563014831990120539),(1313,1099011915513651410),(1314,139104597278893),(1315,66524480471072),(1316,1010197762295234404173017006112),(1317,9335137995264959815880),(1318,8966203116535453663366),(1319,8855473083358559207474),(1320,109412682498185),(1321,70376462573671),(1322,3948017612972643049501),(1323,9335115480016877224109),(1324,481939042305957930),(1325,55011437810572915323953178),(1326,126457662595150),(1327,1040449725517127830),(1328,563003285842771994),(1329,7674777888648898789520),(1330,1135040711928217778),(1331,576527830633791591),(1332,1139539913509298381),(1333,936862535235395729),(1334,72543444887762050702589977),(1335,355814609279770649),(1336,436899193714614294),(1337,68727396507755),(1338,64382089016960390979043464),(1339,98968060395688),(1340,9335137995265295384776),(1341,3357699267020460384281),(1342,1085494518957400233),(1343,66527433596983),(1344,72845344589573134576918664),(1345,139103321661585),(1346,128658297176175),(1347,1139544311152943261),(1348,576529479699906619),(1349,1085484072322023622),(1350,55616491349509745386070151),(1351,1080977165501530144),(1352,576529479699906651),(1353,100616858067082),(1354,562999985160208413),(1355,114363102478471),(1356,1008906382692761633),(1357,123709823778849),(1358,66526963695648),(1359,576490992094666777),(1360,9335137998015282348220),(1361,8855364983774906269738),(1362,576525630872313915),(1363,138553901146214),(1364,73450914556265487358607560),(1365,968360241816281229),(1366,1040455772629557383),(1367,481935191867539487),(1368,8671005660219488985293),(1369,67707778953249512037597367),(1370,66528239034471),(1371,8892389115898703241369),(1372,8892393619499001684168),(1373,544983387359035423),(1374,6510313501),(1375,1062978719843991756),(1376,9335147007963584798933),(1377,1139544312227045589),(1378,123709354016928),(1379,132506990280809),(1380,1139544861982859464),(1381,103915862712458),(1382,36876591452328370553708631),(1383,576490992094674969),(1384,579418204780378410877723262990),(1385,576514083986726944),(1386,4501442453732627988506),(1387,1008908581313396769),(1388,702593979610554382),(1389,414381198463688730),(1390,1099011914909532372),(1391,132505983885488),(1392,9335137995265026924744),(1393,68723436552224),(1394,70376462573655),(1395,64877025058838),(1396,8892389113699075989684),(1397,76171292834330179813163127),(1398,576525630670856271),(1399,8634116676221453066444),(1400,1053956675907190982),(1401,133605830647955),(1402,72543445221097700750196848),(1403,9335151511563212128460),(1404,15089999657227509891106),(1405,4612167953620597465117),(1406,932325396946477086),(1407,549497982370947098),(1408,73450914551752541345202310),(1409,123708816728209),(1410,1135033562149380135),(1411,4722929499900524331037),(1412,1085496718383653069),(1413,563016481593065531),(1414,819738701105192983),(1415,2080555025),(1416,102265051635847),(1417,409875396927135769),(1418,47830836396057),(1419,38689980096168726517506073),(1420,391843406298734606),(1421,8633913982897844207648),(1422,76473450461721297466007696),(1423,103911969456160),(1424,1008919576832491553),(1425,1040449725516931207),(1426,1085496716772851885),(1427,927843787953405983),(1428,86871888371745),(1429,67078129041505),(1430,1094506666081763439),(1431,927827290380050463),(1432,544983389170819097),(1433,563016481593057309),(1434,1139544860908806301),(1435,9298240006267967611082),(1436,76171292834334579537576138),(1437,409845160357371926),(1438,70728875539728028401917966),(1439,66496823744058005826723980),(1440,576490991624912913),(1441,481935193277063238),(1442,1053965465220816927),(1443,63228026216518),(1444,1139543212648267957),(1445,9335142501614574272712),(1446,517964540790104138),(1447,118211594018951),(1448,1062978719844114637),(1449,1139543762806776013),(1450,127558852821031),(1451,139103053611165),(1452,66497856824778177679360139),(1453,8375371313497579864114),(1454,1139540462862213293),(1455,16980476117),(1456,139104463192284),(1457,1085494518957547718),(1458,1085494518957662409),(1459,1139539913106628796),(1460,132506990485703),(1461,132506990485680),(1462,132506990543049),(1463,9298253517067185193170),(1464,1094504467595583690),(1465,1139544311555875029),(1466,1044962120432017577),(1467,1044962121573015718),(1468,544750443661998666759114227858),(1469,1139544311555612853),(1470,968389381894381703),(1471,7564079388915934544008),(1472,531472589483597849),(1473,8707921659766699933834),(1474,127008761258150),(1475,62128917176352),(1476,1139535512979595432),(1477,8966180598543021744334),(1478,936862535235387531),(1479,139104396075209),(1480,1008919575892967457),(1481,1085491220020101280),(1482,123155906789409),(1483,133606435250377),(1484,8855364996965891448886),(1485,14362001441),(1486,1085497266461343889),(1487,79171347496993),(1488,4538362945333453258784),(1489,576527830432440399),(1490,1044962122311057576),(1491,1085496717980852429),(1492,963870384406347886),(1493,8301958157414907936913),(1494,15704973435),(1495,1139544860908806325),(1496,1139540462862180509),(1497,1139539913106366621),(1498,97318256050320),(1499,3357663238223441420305),(1500,9335137998015416770772),(1501,116006396289046),(1502,8892393620597372199057),(1503,53199119357155448965939336),(1504,1139544862318100653),(1505,7674777843014132523095),(1506,623988277582909994478114914452),(1507,1044962122311327951),(1508,6510305309),(1509,1035945575999725770),(1510,103915392950410),(1511,1058462474557808840),(1512,127007083511974),(1513,4612231019409416085536),(1514,1058470171206344843),(1515,1139543212648300758),(1516,123160135016604),(1517,20273039378020927273554197639621591080),(1518,114363101437967),(1519,100066833784975),(1520,14832722120),(1521,131956899332294),(1522,1058460275534192779),(1523,1058460275534569670),(1524,67623186677774),(1525,139104396075212),(1526,15034138829),(1527,3357699267022003896351),(1528,1053965467771551777),(1529,86867928891425),(1530,851282596369686674),(1531,1139543212648112304),(1532,1053965468711075873),(1533,4058747614811778531342),(1534,4722929499351439794280),(1535,1044962121035997319),(1536,16242073746),(1537,1044962120431968425),(1538,1040449725315375251),(1539,100067437764751),(1540,102264782405689),(1541,63228026216470),(1542,5903674262249538740366),(1543,968388832742547601),(1544,97314899681312),(1545,517963990765395993),(1546,1139543212648169641),(1547,9297843626821280489496),(1548,139104395845833),(1549,132506722214088),(1550,16108036273),(1551,8966198612941531054278),(1552,950324398400258070),(1553,113812809629815),(1554,6715331001493094449206),(1555,132506251927705),(1556,12215058489),(1557,1094503917571096746),(1558,8892168412026620747834),(1559,70729872118832601561677962),(1560,968387729405624455),(1561,1135009372893569078),(1562,128657893843040),(1563,68727597342752),(1564,1013430875927584921),(1565,122407096840658888262115334),(1566,123709890822301),(1567,14430052505),(1568,1819509228529131554),(1569,819754099772031030),(1570,819723858168487990),(1571,8634008583232654786698),(1572,123705595469969),(1573,62871485144761566481203340),(1574,139102986313901),(1575,113261912383542),(1576,16309305557),(1577,62126098219033),(1578,123709890470041),(1579,123155504037921),(1580,133606435250389),(1581,7637771781922016583734),(1582,1085497266528559277),(1583,55011991501157942717718582),(1584,544755278406032920444406988938),(1585,4243192539750297198647),(1586,409845160357371918),(1587,1040448076048335047),(1588,134702591033512),(1589,7933036814230610911367),(1590,968388282986668167),(1591,1040455773166624934),(1592,1085497268072161425),(1593,128651115634721),(1594,8596714223584733315110),(1595,70730425138292763723784218),(1596,66800678634040638034854036),(1597,129207784546474),(1598,67707778714526292569571424),(1599,98416425255046),(1600,8966135548799832473746),(1601,132505379897520),(1602,8486470663288824971398),(1603,30238650343438),(1604,752166012648308758),(1605,304563475724576740966628851743),(1606,563014832191553595),(1607,62129588101134),(1608,113260302041103),(1609,1040455772025569414),(1610,86871888314401),(1611,8892339564757392293904),(1612,1008921229388415025),(1613,968391031765778567),(1614,1040449725651321031),(1615,8523413693780991590534),(1616,8375353294700218466342),(1617,1135020362305224736),(1618,837755294745616398),(1619,56630687948822),(1620,1013424279126278301),(1621,1013423726350540953),(1622,43432857034774),(1623,47834259185695),(1624,1085496717980688557),(1625,8892389117548709028049),(1626,1139534414742790297),(1627,837768498281513018),(1628,4280162600086766542898),(1629,810742502202261534),(1630,481935193277063182),(1631,4722803382616336891921),(1632,8523328107792261324935),(1633,2596420806301637274700660959600657),(1634,1094503917571063974),(1635,1094503917638443174),(1636,1035914782559707169),(1637,1085495068646342832),(1638,1008908581582118970),(1639,1085496717913809103),(1640,73450730012249808406995078),(1641,8634116679520457720015),(1642,8486321992267675230262),(1643,3758358545),(1644,1139540462124204220),(1645,716156463526002742),(1646,138549069307934),(1647,8302030238648714092574),(1648,1085494518957547689),(1649,8892141388778314014750),(1650,837756400364691489),(1651,576523981604741207),(1652,53330072436767),(1653,76473524199149199772975272),(1654,531481386717691983),(1655,17594266599441),(1656,6510313497),(1657,1139544862318485692),(1658,1139543212648005808),(1659,927841589400092687),(1660,72845455256526777952116878),(1661,4026925088),(1662,463924643528040503),(1663,1134993974026280990),(1664,16980254908),(1665,8855477611152744562861),(1666,76169041809058652980764698),(1667,53330273763357),(1668,7583760416),(1669,63227757641750),(1670,563017031415988284),(1671,53332421115933),(1672,4501419935184466886730),(1673,53332421107741),(1674,4390834039735166697503),(1675,8892393607397393236000),(1676,576514084792131616),(1677,563017031415988253),(1678,114912791191690),(1679,515045623493308057539496787994),(1680,1080990919329906854),(1681,1062978719843827884),(1682,8966180598543021457585),(1683,1085481323139948679),(1684,4501523517975896342554),(1685,98967590600824),(1686,1085497268072366249),(1687,545000433682014264),(1688,1139543762806472877),(1689,123709890945181),(1690,124806650757288),(1691,98967590600871),(1692,9335137985368885264541),(1693,954876934147858567),(1694,1012654900665982928595003260938),(1695,66496823744058005491163275),(1696,1139543762470928564),(1697,8929219514062879555614),(1698,9664413745),(1699,8486430102296889712670),(1700,1094501713648107550),(1701,1040418382992457758),(1702,1040418383730794526),(1703,810742502202212376),(1704,1053941280395296874),(1705,123155772473377),(1706,927840490828922958),(1707,1035941176207327271),(1708,15705358447),(1709,85765866643483),(1710,65427452067872),(1711,495422349840211985),(1712,59380809154619),(1713,1008919573410086987),(1714,576527830633791543),(1715,544992185599582233),(1716,927843788423544859),(1717,963853886832238615),(1718,517946396499173398),(1719,128653464657950),(1720,7674777888639838052374),(1721,8264843986837359870045),(1722,1008905284121591904),(1723,517946396499173414),(1724,711654509138894875),(1725,100066161795102),(1726,554659401781048008485229969434),(1727,7896044219949998620695),(1728,8928926761944420384800),(1729,1035926881885814886),(1730,70730425300448741004107824),(1731,126456051990567),(1732,1094498968694907027),(1733,914297800673083418),(1734,391843957598109727),(1735,5756041752418271895585),(1736,98414411309094),(1737,66528037036057),(1738,4353697344012589121555),(1739,130299309342779),(1740,1008919576832638991),(1741,43433930833951),(1742,837756402512576655),(1743,123159127646304),(1744,67707963312575267686416417),(1745,9298212913740494864432),(1746,15705161839),(1747,131953811923116),(1748,14831853600),(1749,72543223797119520225738892),(1750,1035914785915191329),(1751,134704537338008),(1752,463918595744325646),(1753,114907086069792),(1754,545000979813539888),(1755,131953610063929),(1756,131948845293658),(1757,85768417263649),(1758,936862535235281035),(1759,644064778452729887),(1760,4722803382066581446688),(1761,9335137998015013961908),(1762,15436726383),(1763,316950433490470862504117895216),(1764,64986551913254707258335368),(1765,9335142504913780359354),(1766,1139514620849135674),(1767,1040445877024596103),(1768,8855364996965891227680),(1769,819742001183588382),(1770,8892393607397661696032),(1771,9335147004664445804751),(1772,9335137998014946844841),(1773,68723436617760),(1774,16913440948),(1775,1085497267669303441),(1776,130306960687304),(1777,1139539912234213546),(1778,1085496716705767594),(1779,8965662615857873608759),(1780,1094498968627724434),(1781,563016477834666016),(1782,117570471175457090184601610),(1783,123709085573273),(1784,7600878297070984347680),(1785,117657408823312),(1786,1135007168165494816),(1787,1080977170870697999),(1788,66524144861216),(1789,16242262139),(1790,62126165458976),(1791,7674696810111240904840),(1792,64987511238522682488291475),(1793,126457662603375),(1794,797207509298774041),(1795,9335137998015013822650),(1796,1008908581313929249),(1797,837768498281513083),(1798,1085466478256726161),(1799,486447589735653435),(1800,4612194984015260409915),(1801,1080992561684209696),(1802,1085491219214500000),(1803,1094503917571178700),(1804,72846525428928117055299752),(1805,4243251068951186563121),(1806,66528037232672),(1807,495439392538935327),(1808,4501487489178541875226),(1809,86871619608606),(1810,72542264296171569928200206),(1811,128656685883470),(1812,941311152100073542),(1813,16107815023),(1814,100065222270992),(1815,819734305609056288),(1816,78617229123610),(1817,1134986277444886544),(1818,9334903784441547784225),(1819,123709487816849),(1820,1080949679992332315),(1821,4612203982416274448413),(1822,563016481593065501),(1823,711631420401696798),(1824,8966171580347039801491),(1825,409860003831472145),(1826,601706869103080433925942599710),(1828,100066028085276),(1829,436896996301987866),(1830,963870381855465495),(1831,386280816944244037240253308944),(1832,644064776640782365),(1834,76472675437228434505547921),(1835,134702188298408),(1837,102265185853575),(1838,133606770761839),(1839,1135039059975954544),(1840,6863008500583537827867),(1841,66498483964537087903039633),(1842,62871558931738411075223692),(1843,1134973084378816544),(1844,55617266144289887205113992),(1845,58827831762961),(1846,76472675473257231524511897),(1847,1085494517749383337),(1848,544988884917157919),(1849,133054732361806),(1850,7600599040355358474271),(1851,7583793184),(1852,941311152100073486),(1853,50029859676174),(1855,8634098644228005576842),(1856,247715573772009497),(1858,545000433883291704),(1859,131957099815024),(1860,138554572234864),(1861,7711459685072970612876),(1863,113261912113209),(1864,126454441369630),(1867,7674566190327541407759),(1868,1135035756072149085),(1870,97315369484344),(1871,76473450475237594376077519),(1872,1085496716705276043),(1873,3948040130970779901981),(1875,126456051982451),(1877,12214788186),(1879,1053944577990287390),(1880,15704481912),(1882,8855477611151536488582),(1883,1094492369276207272),(1884,4612194978517702271008),(1885,1053944579600900150),(1886,9297996769550045282318),(1887,138550679928951),(1888,1135035759562022942),(1889,927843788423381007),(1890,1089973375009251358),(1891,102265185591326),(1892,138554706968699),(1893,102266796171322),(1894,138548129783824),(1896,117661569572942),(1899,86871619936289),(1900,102264782938136),(1901,131949382205495),(1902,131953610121328),(1904,102266796204086),(1905,98967590600794),(1906,684612570140893207),(1908,1094503917571096749),(1909,8892393607397393227808),(1910,14362271834),(1911,117658214129692),(1912,131955757604976),(1914,9335137998015013798060),(1915,66800715464475091397607563),(1916,1135009369000501275),(1917,72846414748457629229113520),(1918,126456320417850),(1919,123159061266584),(1920,1022435325195247754),(1922,79172824096784),(1925,1080990919330291919),(1927,131949382230128),(1928,1058470170803527819),(1929,1085481322938507406),(1930,113262180917326),(1931,8265109735504090431638),(1932,1040449725651345550),(1935,9335151500564874297500),(1936,7600770189238376595486),(1938,1040455771018895529),(1940,113259362320399),(1941,43433930866702),(1942,576527279737069624),(1943,4058693567217867997198),(1944,102264246067216),(1945,8301998717852187885720),(1947,9297870667660967288857),(1948,8855148809893817745441),(1949,1085491220019675289),(1950,1135035764393869423),(1952,1135033563760001135),(1953,1053968769125048378),(1954,1053968767111782428),(1955,128658296397914),(1957,1053921484755689487),(1958,8265069188807282606112),(1960,481928594797756447),(1961,83018429759519),(1963,97313960189966),(1965,126456320450662),(1966,65977207988253),(1967,86871888060443),(1969,896282853884354658),(1970,131956831354991),(1971,70375254491168),(1972,4169428084752130891790),(1973,66528037044249),(1975,8671010169866900078799),(1977,8671005660219421368459),(1980,8707921659766498533514),(1981,1058460275534078091),(1984,837749804301860987),(1985,55616380669045303061651592),(1986,1089989321216409735),(1988,9335137995266167857360),(1989,58829174169617),(1990,1040449725517127703),(1994,138553499295945),(1995,8966131047950527881366),(1996,1094498968694874259),(1998,9335137995266167857359),(2000,123155906248737),(2001,4722929499350902825051),(2002,1085466478122246234),(2006,1085496717645291693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a42723c2811361 0x26243a540df81be 0x245c3ad83671c82 0x27b420e40df81be) (w 0xa3c06f8e910756 0x136443e40df9226 0x30f439388f10ec6 0x1d8c71e872690fb)) (q (w 0x391414749898ec2 0x1d8c035856b1226 0x30f44c4875f1a92 0x2b7a2b5c4d911e2) (w 0xd4443e86811d3a 0x30f447887630e4e 0x15ac6a48d7b13d6 0x24d406f85a68ad7))) (q (q (w 0x15ac6a140df8eba 0x1d8c1a888f10ec6 0xd4661e872711e2 0x30f426c8d1b0e4d) (w 0x23c44be876319be 0x24dc458456b8ebe 0x3a44478842719be 0x37844fa45a786a2)) (q (w 0xd442d38445158a 0x337c26c8b068b4f 0x109c61e87270ec6 0x23c41a889f50b1e) (w 0x15ac06f85a70a56 0x37e4788cdf0ec6 0x23c21a8c9070eb1 0x30a468b4427877e)))) (q (q (q (w 0x15ae5078a848a57 0x19bc40483510e71 0xf3c34581a50b82 0x15ac2228a07083a) (w 0x215421384f509b2 0x1f042d887be834b 0x109e0a684d486a3 0x1cb22b5cb0f0df1)) (q (w 0x2b6a2d3c1491af2 0x169c3db468187a6 0x16944e745a79ab6 0x21f651e8ed88ebf) (w 0x1e6a483c3430e61 0x26260cd810714b6 0xf562cc8ac307a9 0x1bc24f5c2ff0e2d))) (q (q (w 0x6f437c4a0f837a 0x2b6e730879e94b7 0x1cf2583c0871cf5 0x135a66fc75d0366) (w 0x21c32283d30932 0x98405c829a8933 0x346e1cf8bce8537 0x1c8c3828a83103d)) (q (w 0x350e0e081c3038a 0x352640f81cb0e09 0x3652668c00719a1 0x1e4424d41018202) (w 0x168452b449b89ae 0x51e03a81468f23 0x1b5a52bc53b15e5 0x381440f46d789ee))))) (q (q (q (q (w 0x1b5c69c84b11296 0xd0c1a287411096 0xa3a6adc06b067a 0x168c33183f311da) (w 0x1984577828e9af3 0x15744a28d350c16 0xe942b38b650ebe 0x34046bc839117d6)) (q (w 0x1c240e2871896cb 0x7240e087369af3 0x33543d34d959af2 0x378611e80ca99ab) (w 0x21c425783db1515 0x2f9a71ec3ab1c0b 0x30f44fe4e458876 0x394e2e189da93fb))) (q (q (w 0x39664dc8c15052d 0x39861198e370c05 0x39ee10585c10aa5 0xf4273ec2330f01) (w 0x1d721e8c59916a2 0x1d225a8c701037a 0x309c3744a0f941e 0x286a741c1b9037a)) (q (w 0xa9c65c4e8d88ca 0x316470b4cb98bfa 0x3a4e26f82c89c2f 0x3a5604681130355) (w 0x16407682d90319 0x55c26b40ed8016 0x1c742dc871a85b3 0x330e1438cc29d37)))) (q (q (q (w 0x1fec3ad8b150e39 0x20a456687f68ff7 0x26c2a48543100e 0x29062e08a408fef) (w 0x1d7252dca5b0ea5 0x1d82566c70100ea 0x60a74ec7230372 0x7dc05f418380d6)) (q (w 0x3aa622381df1d4b 0xbc5f6848d1a75 0xa6c14c822111be 0xc47548119017e) (w 0xfcc54b429b811e 0x37fc1b24d3b93da 0x3aa61ed8a029bff 0x1d741598b150e3d))) (q (q (w 0x3ace1b582329d5b 0x2642767c0750e0d 0x9bc40449918046 0x2dfc6354ed38eb2) (w 0xc40478871110e 0x326e08c8c9b035a 0x2c276ac3111cd1 0x2e444380eb0912)) (q (w 0x3b7e5df806304be 0xbc07583a30975 0x3b7c004820f11be 0x326c1b58b951daa) (w 0x6b44b5808f0062 0xffc0c641198232 0x2eb2107c06904d6 0x16645c144bb87b6)))))) (q (q (q (q (q (w 0x2a5c471844112b6 0x2faa4b5c00506ce 0xd9c471896b0976 0x23bc08c496b975a) (w 0x19043dc4c9b835a 0x37bc76fc6b10c83 0x27ea773c4211936 0x12f42418127824e)) (q (w 0x3b9c11c886d90da 0xd8a11ccbad0b42 0x12340368e5b0312 0x14b44f1836b1a02) (w 0x1422381710872 0x3d6a036c3c513da 0xd8e2b0856317fe 0x1b44368c9b1dbd))) (q (q (w 0x892036c4210472 0x8e642f896b06c6 0x3b7c08cc1191d65 0x1b6036809a86c7) (w 0x2a0c65280751e61 0xc3476c88ef03b6 0x21b6144885f1bfa 0x278e0dc8c9b1db1)) (q (w 0xd8c1b58ec710da 0x3b621b1c96b044a 0x3b1c4f18f6b08ce 0x217c4b5822506d6) (w 0x278e0368a970976 0xbd41568be11e3d 0xa6c68481d905ee 0x3b6214dcc6d0c12)))) (q (q (q (w 0xb41c8829b0d92 0x3cc4047841d0746 0x278c08c8641086a 0x264454b84bb06c6) (w 0x89404d866d00d6 0x1b411c885f12d6 0xd9c471402d86ce 0x18ec392402d805a)) (q (w 0x8143a3406d8e2e 0xe445fb8b85044a 0x2d4774853b0976 0x4661b388e3056e) (w 0xc5c68481ad11dd 0x190417a822505ee 0x4640ad8219111a 0x7f412b88d50c12))) (q (q (w 0xadc42f88e30496 0x26c11a8367005a 0x2f2a08cc02d03de 0x56c3208a3902e2) (w 0xb430485e90722 0x238c2cf853b10be 0x86615b80b506ce 0x25c32084471795)) (q (w 0xb41b5815b092e 0x2d42c5836710be 0xd9c08c8f81056e 0x17d42388473005a) (w 0x2d429d858b0432 0xb408c8f81056e 0x23bc301421986ce 0x12e443e4239835a))))) (q (q (q (q (w 0x27842d3814b0472 0x3b1c32088f109ea 0x217c016836b02b6 0xadc05a853b11c6) (w 0x3b6211cc4bb06ce 0x6b42338a47061a 0xcf43048391143a 0x56c331865d0c82)) (q (w 0x86425d857d0472 0x3e0415b80b50a76 0xd9c471885f005a 0x385c55a8f5a8433) (w 0x26d42fd822510be 0x238c10c85f318f6 0x4647c082b7016a 0x46604d802d06ce))) (q (q (w 0x26bc2c28c51092d 0x4645d683e10136 0x166443682248433 0x134798858b037a) (w 0xf8447186911ee6 0x217c2a682248473 0x3e5c5c68393199e 0x19041b58ec70472)) (q (w 0x46442f802d02b6 0x86429d8f5b0a62 0x4661b38bad0136 0x12040a58c210be1) (w 0x8446628c6f0726 0x19b429d899d1c16 0x168404d811901e2 0x8661b388e3175a)))) (q (q (q (w 0x3cc45418d931db1 0x19041b58ec7161e 0x1664112821902b6 0x217c08c80f1005a) (w 0x8665d6836711c6 0x3b6408782391f01 0xdac76381191b26 0x2eb4016815b0c82)) (q (w 0x162a11cc36710be 0x145a14dc3e10dc2 0x8e476c82250372 0xa6c7c08121021e) (w 0x2b0c1b581711d8e 0x464016815b0c82 0x26c1b388e310be 0x36211ccbad0432))) (q (q (w 0x2dc41f08f8118fe 0x2eb410c82390a76 0x4641b3802d0136 0x3664518b94805b) (w 0x126a08cc29f1329 0x187409e80e108c2 0x32542d3816f0182 0xadc2338401123a)) (q (w 0x3645cd81ad06ce 0x7dc0878447005a 0x8663018b95058e 0x464070836702dd) (w 0x32540608465027a 0x12dc2008475123a 0x3645cd81ad08ce 0x15e40fb810f088e))))))) (q (q (q (q (q (q (w 0xb1c3018b951506 0x180c3da821902c6 0x1b7a08cc2c7172a 0x1b8402b42198366) (w 0x22c4f383dd00ba 0x23c0188ea480bb 0x12420d4239888e 0x86404581f7017a)) (q (w 0x6b422381190472 0x4661638603172a 0x1cc410cc06b08f5 0xe4c28343638c76) (w 0x11ee48787428747 0x14ba240c6490e69 0x28342fa449b9bde 0x356c76e44b797ea))) (q (q (w 0x74333837918a6 0xb84312801b0c56 0x38dc38244bb8c3e 0x7040e386ab0e82) (w 0xb84315801d0392 0xb8448a45178c3e 0x58404481aa8b43 0x38c73188708ccf)) (q (w 0x45c3338e950dc6 0x2bac2f48a448d93 0x2e447e88810532 0xbc0328213016e) (w 0xc461f88710956 0x69c0af86e30762 0x199c257828f0d92 0x7143a081cb0e0a)))) (q (q (q (w 0x45c45785a10d56 0x6b430f85170e46 0x6c170862b003a 0x24447b46e18c4a) (w 0x72c38286e10e8f 0x1c8c08b85a10d56 0x22bc315801d0a2e 0x392228bc61f05c2)) (q (w 0x3aac0d386c91792 0x1d1c14785a10d56 0x74457861f022e 0x189400d82e10c56) (w 0x1f14340883c8d93 0x14ec4d686e28d03 0x2c44270868114ae 0x22bc312801b1c92))) (q (q (w 0x50c30f82e11d56 0x27745d882988dc3 0x2e456a88fd07f6 0x1942308213016e) (w 0xc443884ab005e 0x199c0af86e30762 0x1b240d581430dc2 0x19b43a387ef051e)) (q (w 0x12bc30f83691d56 0x168435586250036 0x22bc315801d022e 0x3bd4138402f85c2) (w 0x3afc371853b1766 0x24a40b0815f107a 0xa3c79486e11266 0x740d388f70fde))))) (q (q (q (q (w 0x22bc312801b0c56 0xa1c1b487c505c2 0x20f214cc61f0e0a 0xa1c30f87c5116a) (w 0x1a544e980988d93 0x1c4364853b135e 0xbc38282990356 0xda445785a10d56)) (q (w 0x189400d84af0c3e 0xb84315801d022e 0x39241438d06805f 0x74c0e686ab0e0a) (w 0x1f14170802f03aa 0x3202017c61f06d2 0x12ea14ccc930952 0x145c01787231852))) (q (q (w 0x187c17083690f8a 0x12ee30f8761005f 0xc6428bc2e106d9 0x173c33e45a1805e) (w 0x19f61d58bc718de 0x327c5ef80291861 0x224c1c846c998de 0x21b66df841c8dc3)) (q (w 0x105c6698b9717c1 0x27b420bc28f0756 0xf6c592824a90fb 0x205a451c43b1bca) (w 0x22ba46ac8370f02 0x47c52f492985c2 0x25404981f308e6 0x73c333496b9e32)))) (q (q (q (w 0x1b861d586e08ccf 0x17d42aa80d70955 0x1ffc41d49958be2 0xd6c2d286628fff) (w 0x151e1b38546935b 0x2cd42fd85df108d 0x2124270873f09b2 0x14241c445df89be)) (q (w 0xea41bc833f1882 0x1ffa1c4c2ff0392 0xcbc42084491372 0xea2284c06b0036) (w 0xe243f685090502 0x137442485df0f86 0x1f643c584df09b6 0x203c678806b1052))) (q (q (w 0x1eaa1c4c09b0e42 0x1b0a1c4c3890a8e 0x3d9c29284db084a 0xc3442343a99b82) (w 0x7240358859084b 0xe261c487030e42 0x1c0c284c1c719ad 0x149639084250e42)) (q (w 0x58c1bec06b06f9 0x177e0ee8d808a8f 0x177c1c48e151039 0x151c14089b91092) (w 0xe2440e816308ae 0x10940b1893f0a4a 0x5121c4ca2d0e42 0x1622212c7b503ee)))))) (q (q (q (q (q (w 0x166c1168555176a 0x5145f089311836 0x11142288ac508ce 0x17044198529084a) (w 0x170c3f685bd1076 0x14961c485b71082 0x10142b48261052d 0x166c58483db0bae)) (q (w 0x1114212852508ce 0x20ec42088330fda 0x16f42db85c10b86 0x42c4a442618712) (w 0xe24130897b1bf6 0x66c06484d684c3 0x16dc04d88b08193 0x32200dc06b0036))) (q (q (w 0x1e0440740c982a2 0x58e130881d02c6 0x38f40b18bd71091 0x20cc3f6838904c2) (w 0x16f42e085c31076 0x25ea00dc01b1082 0x396200dc01b0136 0x58e2cc89b916ba)) (q (w 0x98672c80f51a61 0x2f9a116c22d1805 0x13d461c43898872 0x14a61c58ae08a4b) (w 0x2ad22a3c61d093d 0x2f322efcb4b182e 0x198c4a8858b0536 0x3e8c39288f10b3e)))) (q (q (q (w 0xf6c476871b0e2e 0x1c8c34189f10962 0x171c38e47038e26 0x3e7438f86830c36) (w 0xad438d87230e26 0x1c9431c8a248b8f 0x186c38e85b90b8e 0x24ba2e3c7230e36)) (q (w 0x180460380ab06d6 0x19fc7858c6f1df6 0xfcc1d585dd0a82 0x5c42e388ed1e32) (w 0x1c864f88713095a 0x1ba239fc2b51161 0x270443d870b1cd6 0xd9c47987110e1a))) (q (q (w 0x14aa386c7130e3a 0x16c438f8601035a 0x1c3c30f806b0e7e 0xfd4390801b0e1a) (w 0x171c47683dd07e6 0x5c439189f10e3a 0x1c0a295c4ad0e26 0x1c6c667871f0b66)) (q (w 0x5c429583db11da 0x14ae25689f10e26 0x1c8c2cf806d0a05 0x158c6f3870e8b8f) (w 0x1a0c79647038e46 0x1b4197470d8ac6 0x1a0c30d833d0cc6 0x1c2c0de86e88e43))))) (q (q (q (q (w 0x6b4297836b08a6 0xa24381872106f6 0x16fc25689f10b8e 0x101c14787230d06) (w 0x6a1bdc71b0a56 0x12c41bd87230bbe 0x16521bdc71b095a 0xdec38f8a110b36)) (q (w 0x1c3a1bdc4ad13e2 0x95c69183671bf2 0xa042cd853b1236 0x19ec3174595835a) (w 0x2d2c30c87250bfa 0x12c430085950036 0x175c58485610e46 0x12b450889f10b36))) (q (q (w 0x18645fe459586f6 0x1c9443e867b0036 0x2c242b0859511e2 0xdec39189f10962) (w 0x171e4ed801a8b2b 0x23c41ff87251716 0x16d42e387228bbf 0x171e29585950e3e)) (q (w 0x171c60f84a316dd 0xdec25684b10c96 0xf7c5e645c78b2a 0x14ec2c2891b0f22) (w 0x1c945a5859f0cc6 0x16d42ef84ad0b8e 0x101c1bd85950e3e 0x12c44f887230a56)))) (q (q (q (w 0x1c3c30f873e86f7 0x14ac2dd806b06ce 0x1656391837b0e3a 0x16ec2ca86471161) (w 0x171e295837b0e3a 0x171a2efc34512b1 0xa247a8462f80d6 0x187c387836b0e16)) (q (w 0x1c7429587230c5e 0x18be2ca871106f6 0x174407a85691a9d 0x28442d186631396) (w 0x12c4478862f0e3e 0x1ba2317c4ad13e2 0x139c21347039c6e 0x1c2c5db8702884f))) (q (q (w 0x6b4213870913fa 0x191c38884b10c02 0x14ac38b83d30b2a 0x18bc392837b0e3a) (w 0x6a381c4ad1422 0x30f420b8709068e 0x12c4508870309b2 0x16543888723095a)) (q (w 0x2e8a1a3c62f0e4a 0xa446e347038cf6 0x38dc3748703068a 0x1c7c2c889530e12) (w 0x18bc392867b068e 0x165438886470e2e 0x14ac1bd871d0e46 0x165630c8a72868f)))))))) (q (q (q (q (q (q (q (w 0x1c7c341861b0b8d 0x171e1a3871b0e46 0x171c50883471f11 0x186c5d145c7895a) (w 0x19ec38e86390e36 0xd1c29587230e4a 0x27ba1a3c5c706f6 0x1ac4c6437b871a)) (q (w 0x2e3c5af84be8a57 0x131c2f245c78b32 0x17f4153890f12be 0x1562263c63d0c3e) (w 0x161a2acc5d10afa 0x92c2ac85550b96 0x294410b8369017e 0x106c67c836b147e))) (q (q (w 0x29ac7508dcf0122 0x1c6c389871d0892 0x17042e185bd0e3e 0x331400d45598b6e) (w 0x102428d84d48b0f 0xcb41b982788b97 0x136c26e87748bcb 0x191e07686d48c5f)) (q (w 0x58436a848d01d9 0x3b5c1b48e0881db 0xbc595467b8e32 0x156476b836b0e1e) (w 0x1c6476b8d790cf6 0x312a2acc1ad18ae 0x10f4449867b80ca 0xe441cf8a6a8d07)))) (q (q (q (w 0x9b41944703910e 0x179a136c2a71aee 0x1dc3cd470991d6 0x6743a747218de2) (w 0x1c7c07d87a88e7f 0x1e2e51486008eeb 0x1eae22888f11e75 0x1a9c3e1c0f7068d)) (q (w 0x1ae635c88128fb3 0x106a3f6c4451c29 0x17e400d47ff888a 0x175c5b58cd88bf3) (w 0x20764538748901f 0x150e2a485430bc5 0x119a2a4cb8b0035 0x1f0c6b548298b36))) (q (q (w 0x20ce0358ba88f87 0x155c20e85cf078d 0x21060358aec9077 0x262a423ccd10035) (w 0x1ac544484989e2 0x2e6c30e891c90b3 0x2e5430184b31226 0x2a0c66e88b09127)) (q (w 0x2e5444982c7126a 0x337a458c06b0c06 0x3254035863b065e 0xb1c4588a830af2) (w 0xcbe4498b950c06 0x37e22880df0f69 0x2e54458c603058e 0x24760358a9091d7))))) (q (q (q (q (w 0xffc2eb81f706c5 0x1d0c64a87b508ce 0x180c47581b31506 0x2e5419784571126) (w 0x9bc3d94363858e 0x2244449c7f10fc2 0x1c7431c872491d7 0x1fc431c87e89263)) (q (w 0x18e631c882e926b 0x4207dc0fb0ab1 0x6f437e493f8396 0x1ade03586b69293) (w 0x20343d481af0e79 0x1a4031845c92a3 0x1bb40dc86e880d3 0x71c0de870a8dd3))) (q (q (w 0xd144af46e98dd2 0x262458c8ada92a7 0x262666e866892f7 0x262e452853b12c5) (w 0x290a1cac3950815 0x106a205cb6f0c1a 0x1ac4a3460d910e 0x134626887ea928f)) (q (w 0x6a4c6ca730e0d 0x1ac4cf491b9236 0x278e31d87f0933f 0x35924f3c9470f35) (w 0xab400d49ef80d6 0xac6158801a855b 0x6a305c60b0035 0x17c400d45f38be6)))) (q (q (q (w 0x17d62fa801a8be3 0x185229dc53b0035 0x22ec00d46158bba 0x15062ee85409177) (w 0x6a2f7c5ef0035 0x1ac1bb45e98bd2 0xafe2ee82be86ef 0x6a23cc5dd08f1)) (q (w 0x1ac31946098c12 0x18d603586348c67 0x6a318c06b0c61 0x11c400d446d88da) (w 0x11d62ee847488e3 0x6a239c4730035 0x1ac32a45ed8bda 0x194603586508cab))) (q (q (w 0x6a15ec5dd0579 0xadc00d42b98572 0xde60358378856f 0x270a29fc5dd0a7d) (w 0x1b0400d49c38bba 0x27ee0358ad28d83 0x6a509c06b1425 0x2b0400d4a259586)) (q (w 0x291e5b7801a945b 0x6a528cb730035 0x1ac515486f90de 0x28ce519801a9457) (w 0x6a243c4870035 0x2b7400d4a8996e2 0x2a5e2ee8b4a9523 0x6a560c5dd16c1)))))) (q (q (q (q (q (w 0x314400d4ac3983e 0x2b4e62c801a958b 0x2b3a56ec06b1a31 0x2ce400d4acf80d6) (w 0x184e2ee861295c3 0x6a529c06b14a5 0x299400d4aeb972e 0x2a960358aa494cb)) (q (w 0x34c2554caa90035 0x17746a04aed8bba 0x2c66640801a9613 0x6a592cd250035) (w 0x2dec00d499d933a 0x2ce66f4801a9657 0x2b925a5cc2b0035 0x1ac1f64ae580d6))) (q (q (w 0x2d060358b4087db 0x258a5aece5d0035 0x1ac58b49638bba 0x299e0358a66962f) (w 0x39ca310c5dd0c41 0x290c00d4b618bba 0x2dbe2ee8ec89487 0x6a033c06b00cd)) (q (w 0x21d400d4b719f32 0x2dce2ee8dca90eb 0x6a33fc5dd0cfd 0x17747c24a4d949a) (w 0x1a36346801a96f7 0x3b125c5cf970035 0x2bcc00d4b978bba 0x13fe2ee84fe95e7)))) (q (q (q (w 0x6a5d1c06b197d 0x1ac288428f851e 0x1a16342801a8a23 0xbea50ac06b1429) (w 0x17745a942fb8bba 0x31603580c496a7 0x6a5d4c06b19cd 0x1ac54f4bad9d6e)) (q (w 0x876035821c953f 0x38ba4dbc06b136d 0x331c00d4bb180d6 0x2ede2ee8c009767) (w 0x37ea04dc5dd0135 0x17740854bcb8bba 0x9162ee82448217 0x6a479c8f30035))) (q (q (w 0x2a1c00d43d587aa 0x29260358a48950f 0x6a5e6ce410035 0x33ac00d4bf79b12) (w 0x21f643e801a97fb 0x6a5b2cb650035 0x1ac66146d78dae 0x105e20b801a97ff)) (q (w 0x6a52bca570035 0x385c00d4995932a 0x25ae4b5801a9803 0x98225bc4b70035) (w 0x17743fb42618bba 0xea603583a88fef 0x6a14cc2990035 0x17744634c039bae))))) (q (q (q (q (w 0x2c0400d406b80d6 0xcbe197801a8bbb 0x6a1b1c3630035 0x102c00d48c7965a) (w 0x3b84180885e8037 0x225e44b87c08817 0x19a2580ce2b0cd1 0x3d7440f4b2d8c32)) (q (w 0x306e5428668982f 0x19a260fc84d0cd1 0xbfc1bc4c219796 0x30e627f86689857) (w 0x2d62625c09b0cd1 0x168c3074b5980a2 0x19a2307c6630cc2 0x3aac3344c519b4a))) (q (q (w 0x1efc52987bc98b3 0x32066dc880a98ff 0x33e06781750319 0x156264dc6230cd1) (w 0x3d343e04ca58392 0x330e5c3879a997f 0x1942662c4f117d9 0x3a9c3344cc78b1e)) (q (w 0x33462188688999f 0x1eb4445809b0d0d 0xe2c54b4ce789fe 0xe2c77f4a97871e) (w 0x33c654186f099d7 0x34a267cc6231895 0x1a3c0aa819d0082 0x2a7449d83bb0c5e)))) (q (q (q (w 0x10660580ff020a 0x19a2683c13d0171 0x7043954d199dc2 0x7243d084f51a4b) (w 0x33c43d04d318e1e 0x34c4678c1c50386 0x13d40e587a09a83 0x5e26a7cd410e56)) (q (w 0x336a0bcce95011a 0x356e0d580b900b2 0x2fac3d38f571295 0x356c0388c5f0f52) (w 0x1eb41648179184a 0x13641b4879713da 0xdc27a87a109f2 0x140c3d2417996ae))) (q (q (w 0x1bc40bc8a9898bf 0x350439584f51a9e 0x2a620bcc1ad1a62 0x2cfc3b34d319506) (w 0x294044808d184a 0x350409981aa9a83 0x353c0be8d009a9f 0x310c114814082fb)) (q (w 0x1b541af836119b6 0x350405b817d0322 0x6ac0c08d0082fb 0x35040be805919b6) (w 0x19841148c6882fb 0x5ec0c08cdb0282 0x2fc05c8d5b00b2 0x3da43d24c6982fa))))))) (q (q (q (q (q (q (w 0x176400e855d0f52 0x8bc0328871145e 0x310c0c482290446 0x395473680e31f06) (w 0x1e6c66d8c250ece 0x1c40488089011a 0x2a0c3d0817d18d2 0x39547368c4282fb)) (q (w 0x5f40188035184a 0x5f60bc81ad1a62 0x5f60be8cf10e55 0x88e0be8d250e1d) (w 0x1ea47708a4318bd 0x339c3d68483145a 0x8fc510836913ee 0x6b40e487a11606))) (q (q (w 0x88c0be870f02f2 0x5e40dc874882f3 0x283c0bcc17d0e1e 0x1ea477086b682fb) (w 0x24346138369122a 0x72c0e387a10e1e 0x1bc432581ad02fa 0x70c395417d82f2)) (q (w 0x5e60bc86f102fa 0x5f63d7863b0f3d 0x24743d742238cd2 0x1e7c31d8872847f) (w 0x5e40e0870f0f5e 0x157639581c50f42 0x12461c7849118f1 0x6b40a08cdb1531)))) (q (q (q (w 0x5ec6ad8a9890e7 0x19402c846710e6 0x5ee2ae81ad0172 0x1e843d68e930f3d) (w 0x119c21081790f5e 0x1b5466d487387fa 0x6b40a089ed1532 0xda41b2490d8aba)) (q (w 0x27b40c649f784be 0x3de2507c55d035a 0x263c1c887a707f6 0x1e7c68e84df078a) (w 0x1e5c1a28a0f02c2 0x1ea454c89f706d2 0x3ac074888711fa 0x2dc62487a1121a))) (q (q (w 0x1ebc0d6817b10e6 0x1d9a0bdc55d02f2 0x119a439c089011a 0x35454c890d9756) (w 0x8c2ae8cdb0ece 0x27de0bd81ad0282 0x4b40c48ce7051d 0x22402c808b0096)) (q (w 0x50401189f70016 0x12e0bd855d035a 0x1574096cc491531 0x5ec02580e310e6) (w 0x23f46d3404b8aba 0x211a0bdc0b70172 0x213c0c484170122 0x2a640bd887302be))))) (q (q (q (q (w 0x1eb403289db12ca 0x6b425984af10e2 0x222c2ae81790f5e 0x105e025813f0272) (w 0x28d442782d51bfd 0x4e41b4815f0356 0x5e40d6812d027e 0x310a096c04b0aba)) (q (w 0x3040c8822905aa 0x6b422984f312ca 0x2c209cc38f0aba 0x2e40bd89ed04be) (w 0x4e454c8873016e 0x15740d6838f025a 0x19a2025c04b027e 0x2a6445683691866))) (q (q (w 0x5e402580b188ce 0x2c2025c4171116 0x15740bc804b00ca 0xd92025c4171116) (w 0x31143d740b184be 0xa3c0c4412d82f2 0x243c54c887301c6 0x5e43d781ad067a)) (q (w 0x13410741398aba 0x3ac07183910ece 0x5ee2ae81ad030e 0x4e663c813917d9) (w 0x43407180910312 0x5ec18a8a9910e6 0x15740d68201025a 0x4e2096c7ad0f42)))) (q (q (q (w 0x2a644398091021a 0x28d40c482d509b2 0x6b40968c4301d2 0x2a62096c7ad0aba) (w 0xdc2ae812d184a 0x28405380350062 0x4b62ae8c490096 0x157209cc2d50629)) (q (w 0x194233417b9892 0x309409b81aa841f 0xc42ae81ad1532 0x4b60bd812d0096) (w 0x1ada0bdc6b70f35 0x1ea448a879b02fa 0x72c3d08c270936 0x1bc42ae8179035a))) (q (q (w 0x31543d0417d825a 0x4b4378855d0396 0x5e4111412d82fa 0x157471b88ad1116) (w 0x5e40e386f082f3 0x1e820bcc12d0e1e 0x4b438781790392 0x5f6456880282f3)) (q (w 0x222c4568b350445 0x31241e28daf13da 0x32343d744179c6e 0x15763cb87a91116) (w 0x157436b833d0a55 0x5e422b8453082e 0x339c71b88ad1892 0x1ebc31d817c882f)))))) (q (q (q (q (q (w 0x105c297879f09ea 0x335a0bec1dd1c6e 0x5f461486f102f2 0x22b427f828e882f) (w 0x1e945448ad08a57 0x1e6c03c879f085a 0x126c21083f107f6 0x13cc4fe87a9003a)) (q (w 0x119c25c8c270966 0x7444458ce7082e 0x19a203cc17d0de2 0xcf467a442d8b7e) (w 0x15760ed8caa8937 0x12cc20b4803882e 0x1c840bc897a90e7 0x1e43a4880302fa))) (q (q (w 0x1e4439801c80f3 0x32d41fd866280f3 0x119c11f817d86ba 0x1e43cf888b122a) (w 0x200c295817a80f3 0x1ebc31d8c270f52 0x105c3cf807909ea 0x198419882ba80f3)) (q (w 0x1684765417b911e 0x1ee4666851e882f 0xc044d283288a57 0x354c295889d06f2) (w 0x108447e89b51422 0x26b419e80f504b2 0x14ae30486630cae 0x159c4788c350cd1)))) (q (q (q (w 0xf446968ba51b4a 0x30d44a786688e43 0x134c4d489b51092 0x182c304880f0e42) (w 0x3ac2390ca0d1a5a 0x3bac41e48039dd6 0x354c40186690b7a 0x134c4e789b516ae)) (q (w 0x182440789a90526 0x14645068d2d0c16 0x200c33448738e42 0x173c5ab8d5312f7) (w 0xf445d28da50ace 0x146440788730526 0x29dc2958a0d0e42 0x159e14f860b1a5a))) (q (q (w 0x28342b38b651159 0x29dc14f86090a56 0x14ae2fc860b1a5a 0x22bc20b887d1359) (w 0xb84315801d0c4a 0x3a3c2158e2c8acf 0x345a2e7ce85153a 0x207a2e7c5cf1212)) (q (w 0x97c44647218a3e 0x276e22a8bbc911b 0x19a24fbc5fb0c61 0x350c3a04a0d9ab2) (w 0x28b61b08aec941f 0xf242ed825f15d9 0x27b42448cc50722 0x8044e18a450b4a))))) (q (q (q (q (w 0x8041ad8b088bb7 0x2a6610c8522945f 0x2b4632081cb1e61 0x197c2fd85670c65) (w 0x203a581cd490b4a 0x2c0c407c2930b4a 0x2c2627883909607 0x19a41a681c109f5)) (q (w 0x1d7c2288c19150a 0x13d45088b09171e 0x198c32f86091606 0x11462ed85670b4a) (w 0x2894581ca110bad 0x12446ca4b098b4a 0x121425b85f501ae 0x317447e86090cba))) (q (q (w 0x97c18a8b091aa6 0x176c228835b06c2 0x16940fe820105c2 0x21c46ca40d7835a) (w 0x16946a98c5d089e 0xc560d6878b06c2 0x18244d48b6d13e9 0x198c32f828f10fa)) (q (w 0xc54227c5a515da 0x162c29e40d781ae 0x13c3028aed1672 0x6340d58b57009a) (w 0xda40b0805f0576 0x354a02fc5a50402 0x7e410b805f101e 0xb840d6844f03fa)))) (q (q (q (w 0xc561808a0e80bf 0x33d4127826b00c6 0xda400585a50526 0x31e40c5424f81ae) (w 0x354c071815f11a2 0x35c4d182f7049e 0x10ac164424f835a 0x13645ab8d271722)) (q (w 0x38b46a98d490cae 0x9ae06b82e11212 0xc45df836902e5 0x9ac1498e95011a) (w 0x268c127805f000a 0x336202fc0d7035a 0x16c05b80bd006e 0xde2d282930112))) (q (q (w 0x7e401b81cb1c59 0x268c02f8113021a 0xb840d680d71212 0x24240df8d7a806f) (w 0x1eac01b82e101ae 0xde06b81ad1346 0xdc06b83610629 0x1cb40e287b8806f)) (q (w 0x17e5b48b6280b7 0x19a461a83011d09 0x17ec33184f50ace 0x35642d283610cbe) (w 0x15842a8801c81af 0x2e744ed87ef051e 0xd4a0fcc2e10526 0xa1c5a082f91bc2))))))))) (q (q (q (q (q (q (q (q (w 0x7e45d8870519ae 0x1e3c41e88351a72 0xb8432580d71056 0x1b5c0bb803704a2) (w 0xd842d28a2d0cc6 0x273c210872081af 0x13d426c86d71a72 0x7e61b085a50cc6)) (q (w 0x7e469c8c1116d5 0x28b436b803701ae 0x174206bc5a506c2 0x2e8c3f789a918ea) (w 0x207c3828d870b82 0x246c2988df9106a 0xa0414984d3136a 0x80417080d719ea))) (q (q (w 0x1b5c01b856703fa 0x28b433184f509b2 0x18d206bc5a506c2 0x26c4a341f98ac2) (w 0x147c484891e849f 0xe4432e84ed09b2 0x15042f182a10bf6 0x247a128c4210a62)) (q (w 0x23c4484426b91e2 0xb8426c851f04d6 0xa86180863084d7 0x26941358a450bf6) (w 0x10842b08251136a 0x3d419485d316d6 0x2bb419e825f04b2 0x16941708319054e)))) (q (q (q (w 0x26c2b380d7006e 0x9463f9837881eb 0x204209dc13b1009 0x3d412842c9829a) (w 0xdc5178aed067a 0x1fba07ac2e10b4a 0x1d0218ace8f0c62 0x147a164c2a10592)) (q (w 0xa842108741182e 0x158406b80370ace 0xd4e2d285d70ba6 0x15841a982a1103d) (w 0xd4e2b385a50ba6 0xc5447385cf0d01 0x113e2e885610632 0x113c43985551515))) (q (q (w 0x136414980370ace 0x27d42e883f31f5a 0x13f407a8bd907f2 0x97c331865f091e) (w 0xb8406b85a506a6 0x159c2e885610592 0x197c24784fd07f2 0xd4c12f866301ae)) (q (w 0x2b1c15042c98b4a 0x26b433187c504be 0x1fd21a9c5670b4a 0x20f2227c7bf113a) (w 0x19a42b085bd0542 0x13f41fc88030ba2 0x113c1ad865f091e 0x35c01b85670b4a))))) (q (q (q (q (w 0x2232150c2c906a6 0x18242428cf31486 0xd4c1508fad09fa 0xa8616480f501ae) (w 0xd6c2eb842104d5 0x197406b8bd904be 0xa842fd8bc10b4a 0x694334426b806e)) (q (w 0xb2613582a18ace 0x345a1a9c75f11e1 0xd4c164885f0816 0xc64135803705c2) (w 0x16945128a110b4a 0x2c0a164c0f504d6 0x2894164866304be 0x3d607a826b0b4a))) (q (q (w 0x268a128c9ad04a1 0x23c41bc82c98972 0xdc13580f504a2 0x273c15040f585c2) (w 0x197c2478a1111e2 0x169407a833d0cc6 0x2764140837c84a3 0x3ac46c880b484d7)) (q (w 0xdc128826b0bd6 0x123c50888f1139e 0x3d419e86630cbe 0x198c47882c90b4a) (w 0x9462d280f5067a 0x159c4c285bd12f5 0x13f41fc8fad006e 0x198c128865f091e)))) (q (q (q (w 0x169407a833d01ae 0x16f4742883c84d7 0x9ac4018669129e 0x94427e8fad07f2) (w 0x198c32f85fb091e 0xdc06b80f5067a 0x33ea06bc5a50ace 0x20743cf40f5867a)) (q (w 0x21045a242518f2e 0x2d5a135cb21142a 0x18c06042a19832 0x187413542c98526) (w 0x2e3c25a8c191736 0xe4443189b30466 0x9ae5ca84f909ee 0x19a21a9c4ef0eb9))) (q (q (w 0x3274649435b9d8e 0xefc5e8444f800a 0x11462db8946877f 0x2032247c4ef0e3d) (w 0x302c4f544fd9816 0x3ee5cd80fb1ada 0x3ec2b3c36b02f1 0x3ee27a823315ae)) (q (w 0x13d407d83690465 0x16961e580b881f7 0x9b22e7c11f18f9 0x189410c45d186e6) (w 0x1f8c2b3809b0bb7 0x156462b81c90e06 0x13dc27c80fb0466 0x2ee46d240fb89ea)))))) (q (q (q (q (q (w 0x1140d545eb9c56 0x11603780b90256 0x11404885eb1935 0xf2c79983c905c2) (w 0x10fc6ca8603035a 0x180c22985671736 0x23c44f8843f1b2a 0x365427684f10136)) (q (w 0x2f2c4a3404581f6 0x3ee28e804480df 0x2e52095cb9706a5 0x71439c40fb81f6) (w 0x108435843cb902e 0xe76232839c89db 0xaf228ec48308e9 0x1e043f845eb859e))) (q (q (w 0x28aa302c7e10fc6 0x17f431946818bfa 0x1d7e2fe8a008e43 0x1e2e00881cb0ef9) (w 0xf363e083cd0e79 0x19a23d5c9dd103d 0xc040d148038b62 0x1aee35d877c901f)) (q (w 0x2a2a40ec8b70116 0x1062431c37b1112 0x1b4220cc08b110e 0x21ce2e08d5907c2) (w 0x622444c92d102d 0x3d2a446c04900a6 0x76469f48d18b7a 0x247e4ef8cfa91cf)))) (q (q (q (w 0x3182496cec10cd1 0x3632242c38f090a 0x2354404497b8416 0x1bec719851e91ab) (w 0x269647186688a3f 0x22360d6888d1729 0x1ee24ecc7f50dfd 0xe424edc819116a)) (q (w 0x10641ee80491cca 0x2d21eec8870116 0x223c15d44199336 0x2212059c0b50166) (w 0xa3a4eec4a7095e 0x3bdc0c649eb88f2 0xe3c4f5406180c2 0x28b65d38ae89403))) (q (q (w 0x2b72517cdf50f41 0x2e4a522c80b1d32 0x2a2e1c7838b187a 0x10322d0c5a10cd1) (w 0x170471f4395872a 0x128c5134ac78b7a 0x2b5e0838ae6944f 0x1f32573c3690e99)) (q (w 0x187c3ed4ae98c8a 0x16f457486691607 0x2c260388c8695d3 0x126a5a0c28119f5) (w 0xc041be89a10502 0x14ec5d38c008937 0xe1404d89be968b 0xe0416c49bf8706))))) (q (q (q (q (w 0xdfc48042d98706 0x2c0c56b43838702 0x1f7473e87ce95af 0x39145f5887113e2) (w 0x1f5456b87cb0756 0x1f2e3e6819315d2 0xe0e3e583830f91 0x234c39747c995ce)) (q (w 0x36c519818f0f9a 0x1f741c882bb01a2 0x96412d8a2d14ca 0x17c691820101ae) (w 0x14ec17083811236 0x2ba43ea87c90f62 0x3442cd8c0081a3 0x2b02068cae90faa))) (q (q (w 0x18944df40db8b32 0xda43d840d181a2 0x3461c1874d01a2 0x1ec43a6864905b1) (w 0x96e2b089f684b3 0x18a41c2837f1cf5 0x2b9a068c0d10fa6 0x16dc13e82eb032e)) (q (w 0xc0406887d70512 0xb662db8c4a832f 0xe0631280d10fae 0x1f5c1c2837f0a99) (w 0xb2c318437f81a2 0x81c5d986930ac2 0x65c3b687d1040a 0x412982410d5e)))) (q (q (q (w 0xdfc3e983010632 0x7e45d940018faa 0x16dc0008279040a 0xc0406887d70512) (w 0x1f543ed837f0fa6 0x3443eb828906ee 0xc041be87db0602 0x1f5c144866d0fb6)) (q (w 0x61c08ae901a2 0x2c0c06884ef0fad 0x192433440018002 0x1f5c2db87cd032f) (w 0x458187b101a2 0x3464b586948003 0x81e29d8ac50d29 0x33ea120c38913e1))) (q (q (w 0x134c4dc42538686 0x14ec53e899d136a 0xdfe1008a928597 0x1f341b3836b04b1) (w 0x23b2000c0010f32 0x12b4442425993da 0x309c22e43818756 0x2a0c477817d0a5e)) (q (w 0x164a0bec4f5143a 0xe0e29d8a8907f6 0x16741f283c712a9 0x29dc2c6891b18f6) (w 0x17e458c82d3066e 0x1443782270be2 0x85429d89d3000e 0x27472442d38b0e))))))) (q (q (q (q (q (q (w 0xc5219bcebf1d56 0x21a419b82790b86 0x17cc1b481dd0bf6 0x95c1408b25052e) (w 0xf0c2eb82351186 0x2b0c63d844b0c02 0xe041478aeb0722 0xb4c2308ad308ee)) (q (w 0x21bc1138561040a 0x14003853b13a6 0x34da12bc587042a 0x1e4456183159692) (w 0x11dc1c0828f15d6 0x274c12b82d315a6 0x21bc113853b000e 0x31ec60042578b0e))) (q (q (w 0x95c29d8c9285a7 0xcde29d82d284af 0xf0c2b7838b15c1 0x16341568b2b090e) (w 0x14ec19b80551512 0x95c2c3886f044e 0xe2629d8be2870b 0xbcc165837f14c9)) (q (w 0x161c29d83891966 0xb4c1c2825710de 0x167c60042578a76 0xbce25188c485a7) (w 0xb4c5128abf0716 0x2f3a1bfc53b04ae 0x2b2c2fc43858742 0xe142a4837f0cc6)))) (q (q (q (w 0xb4c5128a8900aa 0xb4e19b82570a76 0xb4c12b82f3148d 0xe1455f838b05e7) (w 0x2b1454482570a76 0xab45d2437f8a76 0xaea1c2c53b03fe 0x2ecc1c2858d0422)) (q (w 0x2b4c17942118a76 0xd9c005824a85e7 0x88472b8ba51672 0xe945708ccb1522) (w 0x14ec1c58b850782 0x9742c082d304ae 0x886569833706fe 0x85c12ec1ff0c2d))) (q (q (w 0xebc1698ea906ce 0x2a441c883fb17aa 0x884179853b0756 0xcde569837f04ae) (w 0xcdc548825d1a41 0xe441798ba70756 0x95c1698ad30442 0x5540ce42218a76)) (q (w 0x3cc69e407d80fa 0x23f42eb40f38002 0x1c64740875484af 0x1c4c58a87de84bb) (w 0xbce761819c85a7 0x29ba19bc1b91959 0x29441c8437f8372 0x9fa1c2c59f0afe))))) (q (q (q (q (w 0x287c11a866f1bee 0x9fc1cf889a84ff 0xe3404d8a8913be 0x12ac1cf884684ff) (w 0x9fc54f438988e6 0x1ea41c4811f0eba 0x2fdc1b385830afe 0x26c61f871f15d6)) (q (w 0x1c7c19b87ea84ff 0x8c44283898eba 0x30fc1c680f10246 0x92413f81ef074e) (w 0xe24504819e8047 0x1c7c3ae80f70376 0x8c4f8881b187e 0x1ea41c5827f03de))) (q (q (w 0x8e1b383690492 0xe1414783330cc5 0x9fe011809b1d12 0x197c40d85ab1085) (w 0x19b46db866311e2 0x9fc1998385005a 0x8e04d8e890046 0x31b2072c46f01c9)) (q (w 0x297c40b427f8892 0x206c2da85b30fc6 0xe7e04d8c38870b 0x36b2066c0cd0939) (w 0x1e1400e43c3994e 0x6821e3c3930756 0x19bc043840f099e 0x11761b488e28897)))) (q (q (q (w 0x6dc4108e370e0d 0x6ee3b18f370376 0x117622e81b90ec5 0x2302269c1c1136d) (w 0x96c2f945498442 0x81405a853b1766 0x187c17482eb053e 0x14ac6818d2284b7)) (q (w 0x2fdc5b88a431dc2 0x30042cf838b08e6 0xc52295c2b50a76 0x2b0c2c38569140a) (w 0x14ac0f783b110de 0x31ec544805507e6 0x14ec600838b0b3e 0xa1c7664315856a))) (q (q (w 0x19bc13c82810176 0x166c544897107ee 0x3c6457583151586 0x7c10289d315a6) (w 0x300463d82350b0e 0x1f8a18ac3b10a76 0x19a2295c6ab0432 0x316449d84df1d7e)) (q (w 0x14ae2958ca30b86 0x6b45bf8bb50bad 0x166c54489710a56 0x88429d8c7b1586) (w 0x198c1998e068a57 0xc54561852b0b32 0x85400f821313d6 0x3c642c384ab18f6)))))) (q (q (q (q (q (w 0x274c5758ad31802 0x85629d80070762 0x348c1c58a051a05 0xf7c0f78bf716e2) (w 0x300463d859f1512 0x291a18ac2150a76 0x14ae29d8473158a 0x14e615d85390421)) (q (w 0x14e453281ff1d69 0x14ec600838b07ea 0xfd478882150a56 0x300429d859b0a1e) (w 0x2a8a1c5c2150a56 0x84479282310176 0x14ec4d78a65001a 0x387c15740bb9c56))) (q (q (w 0xb746d08b591272 0x34842f982051416 0x21a405d81ff055a 0x166c1c58e2b06d6) (w 0xfec5ea8047051e 0x15412382491512 0x85429581ef00a2 0x300463d8235071e)) (q (w 0x11e18a82210a76 0x2154028c8af0cd1 0x2ee07888f680ab 0x9d41be4211803a) (w 0x2f9c276881a8463 0x741d584b310e2 0x1ea407b81070e3e 0x19a44a68231033e)))) (q (q (q (w 0x3032123c1831b6e 0xda43ae42ad839e 0xc561e88b48855f 0x6e00d860b1485) (w 0x35521c5c6270a9d 0x370a1e8cc151692 0xf245bb4315862a 0x14ae1b382248a1f)) (q (w 0x319229cc8871ef5 0x153e38085391bee 0xcbc39e8e390d8e 0x203419d835d065f) (w 0xcba2bfc3690eba 0xda43ae857f0ee6 0x1b74744880d0046 0x153a197c47308da))) (q (q (w 0x1dcc39e83630cee 0x203443a857f1b6e 0xda4124875d1d12 0x8cc58f454f8a56) (w 0x35408889f10676 0xda46f183911472 0x8c43a88431b6e 0x153c36e852b1d12)) (q (w 0x1c7a06ac09b065e 0x47c088875d066e 0x3543f5884701e2 0x17e429d854f0dba) (w 0x78a06ac09b065e 0x34741fb8cfb0502 0x261c3808a830b16 0x1ea41bf871f000a))))) (q (q (q (q (w 0x3a242cf87eb0eba 0x19741b185e9169e 0xa3c2cf8c7b06ba 0x30fc25783911d12) (w 0xcf43ae837f0e3e 0x1ea4011833b06d2 0x78e3f580d50a56 0x1c7a197c3b10b0d)) (q (w 0xd745b3887106fe 0x14ac3d4875d02da 0x3a2406a8007000a 0xa3c0f187eb06d2) (w 0x1c7c2498ace82db 0x21ec6f189df10e2 0x14ac3d480d510ea 0x21c41c3871e81ab))) (q (q (w 0x1ea41038a1f1bc6 0x3a2433680d5053e 0x3a1c011852b0136 0x167c528844e81ab) (w 0x210a0f1c91b0a76 0xa7c29581e3149e 0x3540b682b903e2 0x3a24743809b0046)) (q (w 0xa7c2958a4e8047 0x26c06a884302da 0xa419740d59d0e 0x8c06a8029842a) (w 0x2792011ce870136 0x3b7433440d5988e 0xd9c41c85bd02db 0x856011802903c7)))) (q (q (q (w 0x33ec1bc821f17b5 0xae649d881a843f 0x1ff2157c1bf055d 0x37dc712432f9426) (w 0x206a1bfc75d066f 0xdd42e8438780ce 0x6b40d58071043a 0xf3440d444f8002)) (q (w 0xf3618c81cd03aa 0x2c02295c1c5123d 0x14ac0e981ab0122 0x225c11287a90c56) (w 0x2a0c04c452b8e7a 0x266005800711de 0x153e4a6822110a9 0x6ac04c8845123a))) (q (q (w 0x2034295881b03aa 0x1ea43158369021a 0x14ae4eb8c928133 0x1ccc4d888310a76) (w 0x2c003809113be 0x15fe03887c10f52 0x38ac33483690449 0x14c429581aa8b03)) (q (w 0xda43e08c63079a 0x2b94334883910aa 0x2c003809b08ca 0x1ea4315810d101a) (w 0x15fc0d543cd8ffa 0x4341b48099039a 0x2440d540998ffa 0xf3404c41d383a6)))))))) (q (q (q (q (q (q (q (w 0x1ea43fe862b0b02 0x36dc0e58cd68133 0x74c38084b31036 0x1ea404c802f0b02) (w 0x33b204cc36b021a 0x21344e28409098a 0x295a1e6c7eb1062 0x13441ca88f90216)) (q (w 0x12cc21087fd079a 0x7543f5852f122a 0x211440d88dd1506 0x1364273889509c6) (w 0x203441387870186 0xdac04c815f0e7a 0xf36491880c872b 0xf34204c4b30ff9))) (q (q (w 0x50c42688f914ae 0x2640038169044a 0x12cc19743cd872a 0x1c0b48225079a) (w 0xcbe1b587a90132 0xf3631582250cd1 0x21544a68e3b14ad 0xf363e0880d079a)) (q (w 0x3014017885510b1 0x23bc42283cd0ffa 0x5a43e081d5065e 0x2640af873d000e) (w 0x24ea0b4c36b0f52 0x5a4464881b072a 0x11a04cc09902be 0xe8c6494169823e)))) (q (q (q (w 0x206c3fe836b0f52 0x25345ae822102d2 0x26438f800710aa 0xdac3ba84fc83ab) (w 0x2663fe81d50132 0x106c47b83db1141 0x327c2308b5a865f 0x19cc337885514be)) (q (w 0x38ac1b487c1054e 0x26408f836b0f52 0x134a04cc00703aa 0xbc33441d585fe) (w 0x20343248099072b 0x20321d1c36b0f52 0x3a2433443cd832e 0x5ae1d1816a898b))) (q (q (w 0xe8e0dc833d1855 0x1d741d184e90989 0x1dcc3e043a382d6 0x14bc1fe8189079a) (w 0x38c003846709e6 0xe8e76d83a30e3e 0x111c0fb820f0179 0x213411088f8841f)) (q (w 0xe8e2a783a2879b 0x14bc21c89f114d9 0x1ea41b382b30372 0x13160b5875d0746) (w 0x6e42628d3314d9 0xe8c3d483670566 0x1ff2262c16b0eba 0x1c02268ce3714f6))))) (q (q (q (q (w 0x1f0415984d10cf2 0x203426287eb06ce 0x1ea40b5875d0372 0x1faa262c71f0746) (w 0x1c0445380771956 0x20341b38c490f82 0xe8c3d4816b0eba 0x12e401c44d1898a)) (q (w 0x1c0a082f51892 0xe608780e3056e 0x2d442fa80dd1219 0xadc26880e302d6) (w 0x12e626283a30f52 0x14941b08069019d 0x5f465a88ef09ea 0x3772034c16b0016))) (q (q (w 0xc4c03484b90622 0x13141d187a90072 0x5ac363875c80d3 0x5ac3ae82b30e02) (w 0x1a40ee81ad0623 0x2c3c380431386ce 0x1ea43e183a383ba 0x1d7403481db0626)) (q (w 0x9bc3ae406982d6 0xd9c3e0880d02d6 0x1d74566819c8627 0x442a8bfe8973) (w 0x38dc1b38310898b 0xd9c0b58ead0ffa 0x1dc65e88388623 0x108438087eb0216)))) (q (q (q (w 0x76c65a8a8311de 0x203418988450622 0x1de034816b0eba 0x6e438f8c4916a1) (w 0x1de0b5875d00ee 0x1ea40b58caf0eb9 0x2034034846500ee 0xc4e25987fd0623)) (q (w 0x34cc297843912d1 0x1ea43e181b713e2 0xc4c38f870100ee 0x1ff20dbc16b0eba) (w 0x1a440681b71826 0x5ac3ae83130e3e 0xc4471b87fc80d3 0x27243e0406980d2))) (q (q (w 0xe8c03441b78c4a 0x1dc3d483130f86 0x66a034c16b0eba 0x5ac3ae80691c72) (w 0x12cc60587fc80ef 0x1a440680771e72 0x10243e1407782d6 0x5ac3ae8077020e)) (q (w 0x203413787c080ef 0x5ac4228cdf0eba 0x1a403b87a906ce 0x38e466f86c68623) (w 0x1c7c541870100d2 0xc440b5875d01f2 0x337c3ae8e390336 0x14ba189c16b00d2)))))) (q (q (q (q (q (w 0x22821d1c9f109e2 0x150433488f91e16 0x26c4f88a971e1e 0xc4618987fd0622) (w 0x1d740348e390d8d 0x1ed438081b102d6 0x5ac3ae80690e7a 0xf3472887148363)) (q (w 0x3bc46628e890cd2 0x1cf4406846713da 0x5ac3ae8363092a 0xc4420481b100d2) (w 0x6be0d787a88363 0x80c1e9825514b1 0x80e36686c50da6 0x13941018a3d08d5))) (q (q (w 0x2bec52a84d709c6 0x1d7471c873d0186 0x5ac0348f390e3e 0xf4c743854b079a) (w 0x203418882211072 0x3c442342038fd6 0x2034589819b0ffa 0xc443ae8e390e7a)) (q (w 0x5ac0348f390e3e 0xca101c1b10406 0x20c41018255805a 0x1c7c40681af12ba) (w 0x1a43ae873d0362 0x23cc57a41af82d6 0x80c0d7895106ce 0x1d7403481b10e3e)))) (q (q (q (w 0x3002034c31102d6 0x2c5ae894d1d52 0x19c44887eb0cd2 0x6fc1b38225000e) (w 0x5ac3ae80691036 0x23cc30887ea835f 0x5ac3ae81bf101a 0x6ba0d8c0691036)) (q (w 0x19c3e081b11de2 0x1a440d800706ce 0x1ff472587a8835f 0x1a440d816b0eba) (w 0x1cc21b41b1835e 0x1afc6f686cb00fa 0x80e00084db0c5e 0xcbc4328e870cd1))) (q (q (w 0x14d421987eb0e02 0x1e1c35884210406 0xfac078880d104e 0x1c7c438819d00e2) (w 0x210c76e819b01ee 0x5ac3ae80691036 0x6be0d881af0f52 0xae2011c0230449)) (q (w 0x1d740df81af00d2 0x6be034881b02d6 0xa0d8c4731c01 0x434b40038002) (w 0xae600086988407 0x1a3a188c0010d85 0x461d43138002 0xfae00084ea865f))))) (q (q (q (q (w 0x37b2204c0010d3d 0x44bb44338002 0x11ae0008992886f 0x3120acc00102b1) (w 0x40f040c58002 0x876000821c83c3 0x322a01fc001007d 0x452444d18002)) (q (w 0x138e0008bfe89a7 0x18ba1d4c0010751 0x402044e58002 0x1ea450f82ea8003) (w 0x25740c1404187b2 0x78a1ecc023008e 0x206a0f1c3d90046 0xbfc02042af855e))) (q (q (w 0x3c408d82150e3e 0x8561b387a903c6 0x78c0788db70081 0x2d740b6404186ce) (w 0x8541b38023193e 0x231c5f140418082 0x3b742538669109a 0x8e02081e30046)) (q (w 0x8c08e81250711 0x8e0f180f10082 0x169a020c2d71385 0xb8420b41258326) (w 0x85628c8ca483c7 0x462080c62b0201 0x18745c041198326 0xe2630e8e8485af)))) (q (q (q (w 0x1f621ecc62b05d9 0x16ec2ba44178326 0x13ae30e880e894f 0xe1a24cc5bb0931) (w 0x51c48843878966 0x51e77789131be6 0x67467d831f04f5 0x1d6c36386fe863f)) (q (w 0x22dc74182c689e3 0x1c1c363876289e7 0x1496310866889fb 0x1e9c3df8deb1079) (w 0x251c0bc452b907e 0x16066ac8c208aff 0x19a22c1c2ab0eb5 0x6fc410458d9d5e))) (q (q (w 0x1c9425985938ec6 0x17bc59141bb8376 0x10844fd459d8a7a 0x166c14d88a28b4f) (w 0x27b45f3429b8876 0x101c49386f68b57 0x174679e86688b67 0x1c922f8cf410cd1)) (q (w 0x229433445f3984e 0x142618685088c2f 0x19a2313cdc50cd1 0x8343344629926e) (w 0x18be45289a4841b 0x10e19480430655 0x6e440d8c490e3d 0x1d7466f8b51037e))))))) (q (q (q (w 0x197e47b814a8c63 0x6dc377867981e2 0x386459241b78566 0x16dc380468f8a76) (w 0x259c0a246958396 0x260c09c89650316 0xe444a283be828b 0x3846f284851352)) (q (w 0x7fc0fe82bd0496 0x57c0718b45028a 0xda41b58011021a 0x14c4631853a8023) (w 0x17245aa83d8828b 0x51458c8585054e 0x279407884a51736 0x2f941f08b9f0356))) (q (w 0x6b4005809302c2 0x1bf42de86ff1aa6 0x1bcc1b581790b82 0x1a542e186f506d2) (w 0x15ec519116e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,166077901963578938770312478245778501140511),(1,1787947744971800582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,2687559700233503003976984515478437909501100048),(11,128654806835287),(13,1058472920119418994),(14,14362787926),(17,1080982120619196528),(20,1058472920454586482),(21,13826056343),(22,13893034107),(23,10671284279),(25,8188248167),(27,1139543208486166561),(28,557128635018352389886649196658),(31,145657469609199642671983077534381105168402),(32,16443187315),(33,549472143847866379),(34,1139532211961094177),(35,1058472920454709362),(37,6715303973296984735777),(40,126456052007022),(42,131956831862906),(45,1008908581581832225),(46,936862535705043083),(47,1085497268072366281),(48,507612241893141447603477659787),(51,1080990366688133217),(52,131956496031856),(53,8265105178569423978518),(54,138548666654744),(55,128650578870327),(59,8855450546118566215735),(60,123707273224246),(62,409870998947749899),(76,1080951331609247855),(77,1007731),(78,562999986703556637),(86,56826413324833400894414988),(87,549504033443430435),(88,1135011022429913265),(89,8634067120680888057979),(90,15704932475),(93,1040449725315268631),(98,33249149604408520173936654),(100,4501415422235299274771),(101,56628540211242),(102,160629894423109783881812174852775626227718),(103,544750443661998666759114162314),(104,69823399137573462617612402),(106,70730683811605593160007818),(107,139104395567159),(108,118208104464417),(109,1139543212648267891),(111,1013396787845799966),(114,64987621918987124745617555),(118,66496823753066854281781387),(121,15089589791725851959306),(122,12683968544),(125,9335047883686570516513),(128,391845606865551379),(133,1139539913441747059),(138,8892371075658583056529),(140,932345738648887327),(146,102265050619931),(147,968389382498607239),(149,8855274911780614070302),(150,100065826226209),(154,1053959972763656298),(156,103916265455784),(157,1008892084880891931),(162,71032915320488666857955383),(163,64684394249832593496137760),(165,14362820694),(172,14942272559708702466054),(173,1035928528602734689),(177,9335137998014611325072),(180,8671010164365583343730),(181,131952066846832),(182,1080963974315245678),(183,102265185861787),(184,123709286916303),(188,12214255649),(189,9335151500564605853842),(190,9335065914028267380889),(191,72544035643035237434572830),(193,131956831371382),(202,4243165518152532762655),(203,64878568759355),(205,17594266632214),(206,17594266632206),(207,17594266599438),(208,17044175241230),(209,4501537040870077300768),(210,1139537164663234671),(215,1080944732324888602),(216,64986330538815023928729714),(218,544988887332937757),(219,326709457901398558942289511672943749627935),(221,1135025314201567265),(233,7637668203529170501777),(234,32439284244505),(240,2515296122368783587787465577086982),(241,12483223607),(242,465513817596995778698006904906),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(250,14905419600110310195234),(251,1013423727491358865),(252,128101225775160),(253,99515601338502),(257,1823976541990764550),(259,8671010164368804855922),(262,8486430117692401696826),(263,68009715026031669142495374),(264,8523328107241766830103),(266,10201341985),(267,100066833784966),(268,8188248143),(270,272377033965237551274968367118),(271,2474736252199820223820883953008672),(272,129208120254578),(273,1135007169575239734),(274,131953878589552),(278,127006882013353),(280,61026653700111),(281,123155906756641),(284,8301967166263362986119),(287,9297978733160364204086),(288,1058469621920293062),(290,1134990677236408344),(291,594273787483311935874889154591),(293,102266125508746),(294,128654404575370),(295,7718420535),(296,6863008537417177366542),(297,32438814507037),(298,113811735363687),(299,1085497266796888209),(300,1040453024387555530),(301,69820004526785198222139414),(302,67705675754146449611554842),(304,9335137998013805494387),(308,914332989542064274),(309,9335137991967364071457),(310,36876480519631560019206193),(311,562999985160060959),(312,1080990919330291847),(319,1085485721588998279),(325,4243142982560129671193),(326,66523205206033),(327,121510464962674),(332,4685796232327918672635962653196402),(333,1085496716705767610),(334,5301944337),(336,1139543211708637341),(338,1135030262003638302),(340,11289920813158069854226),(341,8389574763),(342,5866771763054372855950),(343,1080987068421505057),(344,102816485367922),(345,1080966172666748955),(346,15705235579),(347,100617327632498),(348,1841990940500246534),(349,837769598330101906),(350,5313288354605960536080),(351,819754100241612915),(352,76473450484245341574242449),(354,2312442301262406305528384630046738),(355,86871888756769),(356,72845455256526777952116872),(357,76473450479741743289262194),(361,7896134288639044870170),(363,544983388365709337),(364,7919788145),(367,535958595448340503),(369,4390680904153226805279),(370,16107610289),(375,102266997989522),(376,78621994049578),(377,62266542610549451560050714),(381,1135020363647705166),(385,66524144877609),(391,67707963308071667656384545),(392,1837523629186318408),(393,1751918947952836614),(394,1139543212648317134),(395,12416557208),(397,4538444011226526048294),(399,4058549434984543019022),(400,4538407992325111545887),(407,14942272545964605792262),(410,67706339863979995392180257),(411,594273485252019158503968210975),(419,123709487775768),(420,128657961705595),(422,128653330440220),(424,1080992565912526906),(425,1080950780175761438),(429,837756400029253662),(433,86871888511009),(439,596734554919356978718689050764),(443,4026990640),(444,4026990624),(445,1085485721589457035),(446,3758489632),(447,72543150055178119934566432),(448,1040455223410811022),(449,623994324020018697369575448690),(450,72543814286612151034306656),(451,72544035647526192343466096),(452,544999333096513592),(453,4058752127208774098982),(458,87419362590775),(459,1035941176207663182),(461,9039454100151123853394),(462,807172573168957124943689662536),(463,12214755438),(465,1139534415212970144),(468,15052993577442152669216),(481,69519064483563447181910038),(483,8523328116590299766815),(485,1035951070067343393),(486,1080987619452403823),(488,626470506329994821431278796878),(490,76473450479738444485828722),(491,1360489751955675714276866335415876081542053894),(492,391843407506751510),(494,64080706283422559432220811),(497,128656887890123),(501,14942425704640249831496),(502,4501442453181932240922),(516,1823976542863245327),(517,102266796204089),(518,495439944778039310),(519,495439394686681102),(520,131956428628064),(521,9335137998015349202993),(522,1035913684188635195),(523,8301854571868054609943),(524,8633630234125181313046),(529,8154253602084701175944),(530,1085491219147202705),(531,4612235507614672707613),(534,67078128984143),(537,14351814606019314769930),(539,247605841542286926641138581510),(543,85772108693537),(545,123616354679162591376637986),(549,4538308913134047584278),(550,123709488242833),(551,1773118882146707497543859347463249541736964114),(552,67077927739447),(553,123709286916241),(557,8265082710607321956496),(558,1134975284072947737),(559,8855446075509857976462),(561,19608141404119258383118773942665428998),(563,15101165721),(565,34456525915544701768908806),(566,118211795902578),(568,117112149532786),(569,118211661160562),(570,117661972979827),(572,116562393710707),(573,76168082564871418391527452),(575,11327998198126752551818059643479550248442963230754),(576,85770161840156),(579,124259109585010),(583,1080947481640878104),(584,8154420248466060157078),(585,1080947483117223969),(587,1067469673812541582),(588,3948013107173992423450),(589,9335137998007966294048),(590,64877025181718),(591,64877025083414),(592,531472590289027094),(594,1728663),(595,4501492001575336009802),(603,66800900017501816283611250),(604,8855148803294062968858),(605,7986405406),(606,15034138776),(608,1013430876330262673),(610,72544035129530313458573329),(611,37783396492986988374745143),(616,37178158657775350155837471),(617,15053106169082507026464),(618,549489738181591066),(619,549489187821797402),(625,4058734074872683814929),(626,14315123814493904920648),(628,1139534413400637597),(629,36876702119272117585764384),(630,14026547232),(631,8188248177),(632,8633787874409145696282),(633,1085454381278830623),(637,128653062004760),(638,9297870661063897514010),(639,12214788211),(640,131953677172766),(641,67078330392679),(642,128658296463466),(643,436896997308817433),(644,8120377361),(645,436866758121570326),(646,549916578125628597215060713394414268252194),(647,127008023060646),(648,100065759068192),(649,463918595677175839),(650,131952066560054),(651,12483543095),(654,14363025523),(655,9298167898636351176720),(656,85214298890254),(657,1008919576698273825),(658,126452025417838),(659,927828394321231905),(660,1139543212312625357),(661,9298212957729214775328),(666,544988886527975456),(667,194621209395299),(668,1058462474557333643),(669,129208120270962),(670,15705358563),(671,15436898419),(672,15705333875),(673,549504033443586098),(675,66526292525078),(676,1135034114790875250),(678,544997684231815238),(679,131956495761519),(680,468430991934480439),(684,123155503128600),(686,123708950945945),(691,10670751777),(693,79170877251606),(694,15638249640),(699,1085491220019650705),(700,1134992876326101023),(703,819722210109145121),(704,128658296455283),(705,1053929182612865054),(707,1058472919313989746),(710,8633913982896099409950),(713,1135030262003892257),(714,563016481593237611),(715,436879402505281550),(718,70730536237639808068935794),(720,67077591752759),(722,7674750846158937112716),(723,114905475309600),(725,1058467422360150214),(726,9298244509318174744777),(727,1135033562417815654),(729,76170628602887900631105648),(739,1139543212648218776),(741,2474726347773955364283272279629850),(742,68723436617776),(743,8265109706363072757856),(744,9298212981914578403446),(749,67077927460919),(750,71032915262005098922950770),(751,563017030811738138),(754,36876296047677876239343642),(756,134705409843314),(757,851282596369686643),(758,134704335839346),(759,124808731189362),(760,9298194954321929388150),(761,9298244504365405536280),(762,134154512908402),(763,58827899101234),(764,124258908258418),(767,702627518674624539),(768,1085491220020125856),(769,86871888822305),(770,1135030265224740896),(771,517946946456272922),(772,139104664330354),(773,139104664068210),(774,954876934013198478),(775,9335137989766931775669),(776,409871000759697439),(777,1103511663695790195),(778,134704402956403),(779,126458199490670),(784,15436013683),(787,126457662619766),(788,8486430102299238907934),(790,4612231019409416093728),(791,1135033564297379950),(792,131951999451169),(793,66528373276728),(794,66528373178424),(796,1053968765031506022),(799,995409880751382726),(800,123157785567328),(803,4462655047742924050855373231497355),(807,1085491219281461263),(808,563017031416119356),(809,15436341367),(810,563017030879117372),(811,1139543211641249949),(813,130307833176253),(815,8523328109441327415382),(818,1135030263882932320),(819,716158662482206859),(820,8188248174),(821,128655075237994),(824,70730536206127803474788490),(826,8855477611149120323718),(827,67623723458577),(828,8523328109440790085655),(829,515045021133498247701884706958),(830,72846304045475188767637681),(831,118207097659507),(832,4612231017210057252889),(833,62569475050789542951002254),(834,36574212396444478840692774),(835,67078330433646),(836,62128917184544),(837,1139543211977072800),(838,594281042256097574220847038578),(839,596758131850689183617333395570),(840,8671005660219421343883),(841,14315123789751604543522),(842,1080943082855997473),(845,15089887040847405711394),(846,1085494517279621265),(849,544756488992145071750031548561),(850,517963990765592607),(851,963870386419859479),(852,3187015),(853,123157517099104),(854,114363102445583),(856,6510215200),(857,436899196600541213),(859,67078129066063),(860,9297717522731165474841),(861,8264852994036614610977),(862,114906951852064),(864,1135031365140103282),(868,8523413693780991590568),(871,34458149440711615975153682),(872,1035908187906162790),(874,8117283551094550700171),(875,1139527816330846322),(877,121509860958346),(878,1080944184179867760),(879,702641815480746012),(880,8523364152535823220878),(881,80273610948728),(882,1053922586415644778),(883,66524144877606),(884,86871620321313),(887,391843406298734618),(891,1013424279260496014),(897,7933054828629254725777),(900,4766866440854156306207297201913906),(902,66528037625912),(906,121509995208846),(912,563016481794580536),(916,8634112156677160960014),(927,7600770169992560984078),(931,8523364149783822516369),(943,37783396492986990186684471),(947,819735405792378934),(949,837749804301860922),(952,927821796849270862),(956,80273610948698),(958,1008886590141939808),(960,68725987041312),(964,544997684231807031),(965,8264798949741574537249),(966,68727597850680),(970,1134987379708313724),(974,819742001318256710),(981,138553498468445),(993,1013393482733314071),(1014,1085491219147391136),(1017,102266795671609),(1018,8188248171),(1019,117655663960165),(1020,126458199982199),(1021,8634040083687947452442),(1023,1085491219147604110),(1024,78621994049584),(1025,67078129066091),(1031,36876702141798912486727712),(1038,67707483562114764608946209),(1044,1085497818096607385),(1049,117659958984814),(1053,69823804943420137953099918),(1056,64878367432783),(1059,8486470661086043594866),(1060,76473192207307015183794383),(1063,63172277740117775260721295),(1064,837738256677683232),(1065,131956831281254),(1066,16108011631),(1067,1135030263882399776),(1069,4353927053985891008567),(1070,1035951067181686880),(1071,12483256440),(1072,837756400163364886),(1073,8892299034010014236811),(1074,1058459725644046478),(1075,1135020366264647741),(1076,1058472916629209118),(1077,8264979067335235330075),(1078,62871780463769990797197343),(1079,1058473471284658290),(1080,14430077081),(1081,8486434630639488647279),(1082,1139528917520367730),(1083,8855473062466563088465),(1084,8855148803293056737310),(1085,968390482009923719),(1086,127008425828466),(1087,1058445978594369566),(1088,1080990919330169030),(1089,14228791499),(1090,116562125701262),(1091,116562259992721),(1092,1053968771675185248),(1093,12214722614),(1094,67707963380129261694312481),(1095,139102986346675),(1096,43432857034778),(1097,9298086856932668473375),(1100,114363101986887),(1102,15704998011),(1103,126458199482487),(1107,409860003831472142),(1108,436899195593678862),(1109,12214788183),(1110,14362787959),(1111,15436529783),(1112,1013396788046209054),(1113,1035951071812124711),(1114,58827831902222),(1115,123155906691105),(1116,7637848342013284106256),(1117,842271545871089778),(1118,1013423729169129617),(1119,1013423728900579470),(1120,16913350779),(1124,1080987066341130273),(1125,76171219020334487509377181),(1126,8892366588004559020166),(1127,247715573772001294),(1128,1053921485091233807),(1130,1135033564967780384),(1131,1139543212648317114),(1132,1139543212648366288),(1133,1044962121573064870),(1134,1139534414675697817),(1135,6752269527285920596103),(1136,1053965468308422689),(1137,16912957563),(1138,68727396524142),(1139,66496713050082214595928203),(1140,6862904954082770862138),(1141,9298086856929581457434),(1142,1040449725382910154),(1143,1139534414675706009),(1144,139103322218696),(1145,8523364149785433104498),(1146,1134992876326314011),(1147,1040449725315334286),(1149,1058432781971808286),(1150,132505379938449),(1151,138552827412599),(1152,43435675926559),(1153,113261912449102),(1154,963870386419589150),(1155,927827290380279867),(1156,123157516910649),(1157,123159664582752),(1159,563016481593065532),(1160,117660227395642),(1161,117658348347422),(1163,100066162303006),(1164,1080977170870689822),(1166,68727396483163),(1168,968388282987126926),(1170,837755294745616406),(1172,15436013623),(1173,1139543210634641553),(1174,9298212942331757051934),(1175,7674777888648294695046),(1176,1135035759159369752),(1177,481928594797756430),(1178,1135035762783248462),(1179,1035941174596984862),(1180,138550948626493),(1181,6510313504),(1182,128655075270710),(1183,5387097863744826122273),(1184,76473450358130253859586080),(1185,409860003831472150),(1186,132505111175335),(1187,67077927714871),(1188,1035907085977788447),(1189,16174882992),(1190,16108044399),(1191,128657893744736),(1193,563013179299782682),(1195,68723235094557),(1196,549497982438301722),(1197,9335137998013873062076),(1198,131956831346800),(1199,517946946456313882),(1200,6494024117452704669832),(1201,14362271859),(1202,12416630957),(1203,101716705247376),(1205,69823841872944780985753714),(1206,118211661652110),(1207,97314161377294),(1208,1062978719844016334),(1209,495454786842574862),(1210,8486470663288824971407),(1212,67078330368087),(1213,463918594133516319),(1214,1134993975368638494),(1215,4353683833213707083801),(1216,72846488539933668825939982),(1218,128649974456375),(1220,1134993975435706398),(1221,129207851729015),(1222,9297807596374725582864),(1223,563012083009683516),(1224,114363102060679),(1226,73753072219680453824766066),(1227,544983387358937113),(1228,531454995149824022),(1229,806209208243904534),(1231,64878904459323),(1232,66524480462880),(1233,10201014327),(1234,138550948315246),(1235,531481384637095958),(1236,132505379938511),(1237,56628540162062),(1238,1139543211641364653),(1239,129207784038539),(1240,56628540211214),(1241,123155906494497),(1242,1139543212648317098),(1243,32439351377949),(1244,1139543212648169648),(1245,1139544862318485724),(1246,1053956125748215946),(1248,1040445877024710791),(1249,16443146355),(1251,4464643520833666670617),(1253,139104060407989),(1254,1085481323139809415),(1255,1085497268072218825),(1256,8892384612298606108870),(1257,127008760782983),(1258,927828394858102817),(1260,1053921485830144016),(1261,8634085135073625374734),(1262,968387729607024782),(1263,16107307057),(1264,8302003220902327795859),(1265,1135020364050161742),(1266,1040449725315760270),(1267,7600878280578444410958),(1268,968390482010407111),(1270,1810641),(1271,67078330368055),(1272,15101255884),(1273,128657290551497),(1274,1085497268005109960),(1276,851282596235452572),(1278,1013424278790725789),(1279,819723858168168480),(1280,8154429270511809306770),(1281,1058470170803519626),(1283,1085491219147604166),(1285,138554908508349),(1286,128658296488054),(1287,139098690879521),(1288,132506252378321),(1289,67077591982135),(1290,1053955573106524190),(1291,7896026148918587023386),(1292,70730462446173659377959064),(1293,414381199000559647),(1294,123709823721632),(1295,1080990366620844071),(1296,1085491220019667089),(1297,66524144730129),(1298,1139540463198052466),(1299,126457998794886),(1300,139103322218711),(1301,544999332425162777),(1303,1135030263613931552),(1304,7637672709877644050571),(1305,124259646742642),(1306,56825306493165181198278796),(1307,67623992098848),(1308,118211594494102),(1309,7711662360793385787407),(1310,391830761847865369),(1311,1085494517682217105),(1312,563014831520358491),(1313,1099007517198532722),(1314,1135035756072149024),(1317,9335137995264959815880),(1318,8892389069714046894194),(1320,1139534964968824946),(1321,7718396007),(1323,1058472916428152946),(1325,86871083008033),(1326,126457662595150),(1327,1040449725517127830),(1328,563003285842771994),(1329,7674777888648898789520),(1330,1135031362992357490),(1331,67078330368103),(1332,1139539913509298381),(1333,936862535235395729),(1336,436899193714614294),(1337,68727396507755),(1338,64382089016960390979043464),(1339,98968060395688),(1340,9335137995265295384776),(1342,1085494518957400233),(1343,66527433596983),(1344,72845344589573134576918664),(1345,139103321661585),(1346,128658297176175),(1347,1139531664151781490),(1348,1062978720179503218),(1349,1085491219013042333),(1350,55616491349509745386070151),(1351,1080977165501530144),(1352,1099002568255373426),(1354,562999985160208413),(1356,8265069172315212660769),(1357,123709823778849),(1358,66526963695648),(1359,30239791243289),(1360,9335137998015282348220),(1362,64878568890427),(1363,138553901146214),(1364,71032952232058840738758770),(1365,968360241816281229),(1366,1040455772629557383),(1367,481935191867539487),(1368,8671005660219488985293),(1369,67707778953249512037597367),(1370,66528239034471),(1371,8892389115898703241369),(1372,8892393619499001684168),(1373,544983387359035423),(1374,6510313501),(1376,139104060407923),(1379,86869069914142),(1380,1139544861982859464),(1382,1080950781652107279),(1384,1008908580777058337),(1385,129208120156274),(1386,4501442453732627988506),(1388,702593979610554382),(1389,837769589873172507),(1390,53332488708128),(1391,132505983885488),(1393,68723436552224),(1394,7718395991),(1398,1139543209493766259),(1399,8634116676221453066444),(1400,1053956675907190982),(1401,124255217016946),(1403,9335151511563212128460),(1404,15089999657227509891106),(1405,4612167953620597465117),(1406,932325396946477086),(1407,549497982370947098),(1408,131955220758646),(1410,1135033562149380135),(1411,50033080918045),(1412,78618772627481),(1413,563016481593065531),(1414,819738701105192983),(1415,2080555025),(1416,102265051635847),(1419,4353868500592926908441),(1420,8338874179505261527154),(1421,8633913982897844207648),(1422,76473450461721297466007696),(1424,1008919576832491553),(1427,927843787953405983),(1428,86871888371745),(1430,67078330409070),(1431,927827290380050463),(1432,544983389170819097),(1433,563016481593057309),(1434,1139544860908806301),(1435,9298240006267967611082),(1436,1017931175476478066),(1437,409845160357371926),(1438,70728875539728028401917966),(1439,66496823744058005826723980),(1440,11878760480),(1441,481935193277063238),(1442,1085496718316396658),(1443,63228026216518),(1444,1139543212648267957),(1445,1058472919582457970),(1446,517964540790104138),(1447,118211594018951),(1448,1080950781652107297),(1449,1139543211977056371),(1451,139103053611165),(1455,16980476117),(1456,113257684557902),(1458,76473450461718548955234418),(1463,138550948356211),(1465,9335137998015013798003),(1466,1044962120432017577),(1468,544750443661998666759114227858),(1469,968387729405567091),(1470,968389381894381703),(1471,7564079388915934544008),(1473,8707921659766699933834),(1475,62128917176352),(1476,1139535512979595432),(1477,8302003222002040750194),(1478,936862535235387531),(1479,139104396075209),(1480,1008919575892967457),(1481,1085491220020101280),(1482,123155906789409),(1483,837756400364838942),(1484,8855364996965891448886),(1485,14362001441),(1486,1085497266461343889),(1487,79171347496993),(1488,4538362945333453258784),(1490,1044962122311057576),(1491,1085496717980852429),(1492,63229301317719),(1494,963869287847886962),(1495,1139544860908806325),(1497,1058473471284396146),(1498,97318256050320),(1499,14161166451),(1501,116006396289046),(1503,53199119357155448965939336),(1505,7674777843014132523095),(1506,623988277582909994478114914452),(1507,1044962122311327951),(1508,6510305309),(1509,15704481907),(1510,8634044614227690414194),(1513,4612231019409416085536),(1515,1139543212648300758),(1518,114363101437967),(1519,100066833784975),(1520,14832722120),(1523,1058460275534569670),(1524,67623186677774),(1525,139104396075212),(1526,15034138829),(1527,3357699267022003896351),(1528,1053965467771551777),(1529,86867928891425),(1530,851282596369686674),(1531,1017931725836279922),(1532,1053965468711075873),(1533,4058747614811778531342),(1534,76472675576862014193336434),(1536,129208120082546),(1537,9335106467318923386994),(1538,1040449725315375251),(1539,100067437764751),(1540,102264782405689),(1541,63228026216470),(1543,968388832742547601),(1546,1139543212648169641),(1548,139104395845833),(1549,1053968770467315830),(1550,16108036273),(1551,1080990368231538806),(1552,128650780237934),(1553,113812809629815),(1555,132506251927705),(1556,12215058489),(1557,32989040082969),(1558,8892168412026620747834),(1559,70729872118832601561677962),(1560,968387729405624455),(1563,68727597342752),(1564,100063746351214),(1566,123709890822301),(1568,1819509228529131554),(1572,123705595469969),(1573,7919788142),(1574,139102986313901),(1575,113261912383542),(1576,128656685875318),(1577,62126098219033),(1579,123155504037921),(1581,7637771781922016583734),(1585,4243192539750297198647),(1586,409845160357371918),(1587,1040448076048335047),(1589,7933036814230610911367),(1590,968388282986668167),(1591,1040455773166624934),(1592,1085497268072161425),(1593,128651115634721),(1595,70730425138292763723784218),(1596,66800678634040638034854036),(1597,129207784546474),(1599,1053968769125081146),(1600,131957099716698),(1601,132505379897520),(1602,8486470663288824971398),(1604,752166012648308758),(1607,62129588101134),(1608,113260302041103),(1609,1040455772025569414),(1610,86871888314401),(1611,8892339564757392293904),(1612,1008921229388415025),(1613,67077927714903),(1615,8523413693780991590534),(1616,8375353294700218466342),(1619,56630687948822),(1620,1013424279126278301),(1622,43432857034774),(1624,1085496717980688557),(1627,837768498281513018),(1628,309521584070639497802768932919),(1629,810742502202261534),(1631,8855446074959296151584),(1632,8523328107792261324935),(1633,7600878275629433667616),(1635,1067421839351775292),(1636,1035914782559707169),(1638,1008908581582118970),(1639,1035927978041565294),(1640,62128917127200),(1641,8634116679520457720015),(1642,8634112154473641828406),(1643,3758358545),(1646,138549069307934),(1647,1080950782457413665),(1648,1085494518957547689),(1649,8892141388778314014750),(1650,837756400364691489),(1651,12214755382),(1652,53330072436767),(1653,15034065048),(1655,17594266599441),(1657,1139544862318485692),(1658,1139543212648005808),(1659,927841589400092687),(1660,7718420567),(1661,4026925088),(1662,463924643528040503),(1663,1134993974026280990),(1664,16980254908),(1666,76169041809058652980764698),(1667,62870046267196970477142156),(1668,7583760416),(1669,63227757641750),(1670,563017031415988284),(1671,53332421115933),(1672,4501419935184466886730),(1673,53332421107741),(1674,4390834039735166697503),(1675,8892393607397393236000),(1676,837769594168786998),(1677,8670938105125499658439),(1678,114912791191690),(1679,515045623493308057539496787994),(1681,1062978719843827884),(1683,1085481323139948679),(1684,4501523517975896342554),(1685,98967590600824),(1687,545000433682014264),(1689,123709890945181),(1690,124806650757288),(1692,9335137985368885264541),(1693,121509928083591),(1698,9664413745),(1699,8486430102296889712670),(1700,123154966970401),(1701,1040418382992457758),(1702,1040418383730794526),(1704,1053941280395296874),(1705,123155772473377),(1706,927840490828922958),(1707,1035941176207327271),(1708,15705358447),(1710,65427452067872),(1711,495422349840211985),(1712,59380809154619),(1713,1008919573410086987),(1715,544992185599582233),(1716,927843788423544859),(1718,517946396499173398),(1719,128653464657950),(1720,7674777888639838052374),(1721,8264843986837359870045),(1722,1008905284121591904),(1723,517946396499173414),(1725,100066161795102),(1726,554659401781048008485229969434),(1727,7896044219949998620695),(1729,1035926881885814886),(1730,70730425300448741004107824),(1731,126456051990567),(1733,914297800673083418),(1734,391843957598109727),(1735,5756041752418271895585),(1738,123155772538913),(1739,130299309342779),(1740,1008919576832638991),(1741,43433930833951),(1742,837756402512576655),(1743,123159127646304),(1744,67707963312575267686416417),(1745,9298212913740494864432),(1746,15705161839),(1748,14831853600),(1749,72543223797119520225738892),(1750,1035914785915191329),(1751,134704537338008),(1752,463918595744325646),(1753,114907086069792),(1754,545000979813539888),(1755,131953610063929),(1757,85768417263649),(1758,936862535235281035),(1759,644064778452729887),(1762,15436726383),(1764,64986551913254707258335368),(1766,1139514620849135674),(1767,1040445877024596103),(1768,8855364996965891227680),(1769,819742001183588382),(1770,8892393607397661696032),(1772,9335137998014946844841),(1773,68723436617760),(1775,1085497267669303441),(1776,481941788937347120),(1777,1139539912234213546),(1781,563016477834666016),(1784,7600878297070984347680),(1785,117657408823312),(1786,1135007168165494816),(1788,66524144861216),(1793,126457662603375),(1794,8892389107651829088409),(1795,9335137998015013822650),(1796,1008908581313929249),(1798,1085466478256726161),(1799,486447589735653435),(1800,4612194984015260409915),(1801,1080992561684209696),(1802,1085491219214500000),(1805,4243251068951186563121),(1806,66528037232672),(1808,4501487489178541875226),(1809,86871619608606),(1811,128656685883470),(1812,941311152100073542),(1813,16107815023),(1816,78617229123610),(1818,9334903784441547784225),(1819,123709487816849),(1825,409860003831472145),(1827,97313691721742),(1828,100066028085276),(1830,963870381855465495),(1831,386280816944244037240253308944),(1833,68727597850703),(1839,1135039059975954544),(1840,968360791504986145),(1841,66498483964537087903039633),(1843,1134973084378816544),(1844,55617266144289887205113992),(1845,58827831762961),(1847,1085494517749383337),(1848,544988884917157919),(1850,7600599040355358474271),(1851,7583793184),(1852,941311152100073486),(1855,8634098644228005576842),(1858,545000433883291704),(1860,138554572234864),(1861,7711459685072970612876),(1862,4243165518152532975647),(1863,113261912113209),(1864,126454441369630),(1866,5903674260600472608903),(1867,7674566190327541407759),(1869,1053968766843346968),(1870,86871620124705),(1871,76473450475237594376077519),(1872,1085496716705276043),(1873,3948040130970779901981),(1875,126456051982451),(1876,8670987641972487307402),(1877,12214788186),(1879,1053944577990287390),(1880,15704481912),(1884,4612194978517702271008),(1885,1053944579600900150),(1886,9297996769550045282318),(1887,138550679928951),(1888,1135035759562022942),(1889,927843788423381007),(1891,102265185591326),(1893,102266796171322),(1894,138548129783824),(1895,1134986279256317967),(1896,117661569572942),(1897,8486213911373840605216),(1898,55315034689386229911437448),(1900,102264782938136),(1902,131953610121328),(1904,102266796204086),(1905,98967590600794),(1906,684612570140893207),(1910,14362271834),(1912,131955757604976),(1916,1135009369000501275),(1917,72846414748457629229113520),(1918,126456320417850),(1920,1022435325195247754),(1922,79172824096784),(1925,1080990919330291919),(1927,131949382230128),(1928,1058470170803527819),(1929,1085481322938507406),(1930,113262180917326),(1931,8265109735504090431638),(1936,7600770189238376595486),(1941,43433930866702),(1943,4058693567217867997198),(1944,102264246067216),(1945,8301998717852187885720),(1953,1053968769125048378),(1954,1053968767111782428),(1955,128658296397914),(1958,8265069188807282606112),(1961,83018429759519),(1963,97313960189966),(1965,126456320450662),(1967,86871888060443),(1969,896282853884354658),(1970,131956831354991),(1973,66528037044249),(1975,8671010169866900078799),(1980,8707921659766498533514),(1981,1058460275534078091),(1984,837749804301860987),(1985,55616380669045303061651592),(1989,58829174169617),(1990,1040449725517127703),(1994,138553499295945),(1998,9335137995266167857359),(2000,123155906248737),(2002,1085466478122246234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17240a089651a45 0x5142af8557003e 0x21c40758b9f1736 0xebc089843b1352) (w 0x1bcc15e80111382 0x1bf41b5836902f2 0x170c2e086ff0dea 0x7242ac81ad0b7a)) (q (w 0x1a5428c8d53116e 0x33841d940118396 0x5a42ee8c9317be 0x29c6e4401f8a76) (w 0x166c51a85d70272 0x12bc47e839100ca 0x38215ec0e30a1e 0x19423a8a350bd6))) (q (q (w 0x31e21d9c0e3071e 0xefe51a81890272 0x504166851d01c1 0xefc03180a1001e) (w 0x38c10b82bd0766 0xa544278e6e857b 0xdac156801f057a 0xda4398815f01c6)) (q (w 0x1dc200fc10d0b86 0x3a3c6b642bd8b86 0x85c47e8944859b 0xb3429d85dd1466) (w 0xda407881170f66 0x164333836f0312 0x5e42e1873102c2 0xaf404481ad06d6)))) (q (q (q (w 0x7e2ac81ad003e 0x33cc3f883450c0d 0x3a40a0804105aa 0xa4c3478009054e) (w 0x1063d98031052a 0x256c5a589530fe1 0x2efc0c08d1d0496 0x10405b869d017e)) (q (w 0x50c2e187b30e62 0xdac74a804b06d2 0x1404681130062 0x7242ac81c5003e) (w 0x7e0d680110a32 0x38aa020c53b1631 0x13dc59b401f803e 0x3ac5cd86d5028a))) (q (q (w 0xf8429c8117101a 0x1f041b581790cce 0x34a4600404b86d2 0x50c5cd880d079e) (w 0xebc74a8871083e 0x16dc0b5804b0dba 0x6b404888650cde 0x12c2db88c88097)) (q (w 0x4428c81c90ab2 0x19bc694404b803e 0x4340e9814314ae 0x15647508dbb1b1e) (w 0xf3c4e085190392 0xeac5cd80910836 0x44025844914d6 0x4341564181803e))))) (q (q (q (q (w 0x1de45a38a4c842f 0xeac5cd8181042e 0x11244e08a6b0726 0x7c048804b1d42) (w 0x14640e485590022 0x12e0df875c803f 0x19a20c0c1bf0e95 0x16fc5fd42cd805a)) (q (w 0x1f842da880c8767 0x11d6747837c877f 0x19a2242c2a7138d 0x2d5c30744f796c2) (w 0x54415c451d86be 0x3cc0cf819b0106 0x1f43b287a30752 0x20e14a8e6e80fb))) (q (q (w 0x21c079c2890189 0xea625d866882a3 0xcb411b823b086d 0x22cc17545578656) (w 0x161629d8ba48abf 0x2a322dfc2b50cd1 0x16dc4cf45c98236 0x1a3e45982788c0f)) (q (w 0x5e234ac9dd11ed 0x7c4532469793de 0x2b4433441f183e6 0x5e425d8b910b86) (w 0x2541b583690966 0x12aa34cc193011a 0x39a415d469f976e 0x72c40b42ef85de)))) (q (q (q (w 0x2b441ca41cb8dfa 0xdac0bc8b910b86 0x48c34c8c3106d2 0x1afe49486688d5f) (w 0xdc417e882b0aad 0x1afc0bc46c38602 0xff405b46c59b8a 0x3de405940b7817e)) (q (w 0x1c00283fb07f2 0x2e40328b108167 0x2dfc05b86c50166 0x6ac1b4836b10e2) (w 0x30c425986af0062 0x2ce0d681230d32 0x26c05fc0470569 0xbc0238c508d5f))) (q (q (w 0x1abc618836b02f2 0x1a7c09186990166 0x48c00380b30762 0x1a661d8869e8167) (w 0x1c1a362c0070246 0x71c1bb86f3068a 0x9c41fd85e91592 0x18046548c2913be)) (q (w 0xd1c71b84b113e2 0x1c0b980b3035a 0xa3c1b5800506d2 0xec425581a71862) (w 0x2012138c1230d8a 0x156447081c91afa 0x50c0d38c3104e2 0x12ac02384610166)))))) (q (q (q (q (q (w 0x9c636281230762 0x180425d84ef02d9 0xa3c0bc8c571b4a 0x6ac1b5808d012a) (w 0x6b4362804704e2 0x5b605981230326 0xec40b6869f017d 0x30820b6c123000e)) (q (w 0x38dc0b942719d4e 0x9c2362c007000a 0x19fc6188dc506d6 0x27f2138c16d0246) (w 0x1434f8d1d074e 0x315c21f8123000e 0x9c45018c310166 0xda40b6853f000a))) (q (q (w 0xf921d3c1230cfe 0x365434f8d1d0cf6 0x9c450183a70d8a 0x19fc0d583691862) (w 0x1c00281ad0a7e 0x9c60b680b30246 0x1b146e28e090d7d 0xda40d581791862)) (q (w 0x48c0d6808d06d6 0x3cc21d3c16d0166 0x5b460f41c7838e 0x18041a38369038e) (w 0x9c40918b8b051e 0xe9c0d680b318ae 0x19ec49485668cf7 0x34ec147416d82da)))) (q (q (q (w 0x315c13889f10a5e 0x6b40b680b3074e 0x8a412f80088167 0x205a0b6c0c1031a) (w 0x4e40c842719992 0x240748ed50b92 0x30408d82c9052a 0x21c403281ad0062)) (q (w 0x2cc25988b7172a 0x276c2fb81808273 0xa7c2f78c7b17f2 0xcf412f82f50496) (w 0xd9c0ba80cf02da 0x940388007000a 0x2e406082e50502 0x22dc5ca8065035a))) (q (q (w 0x6060c087b882db 0x98c2d488b5166a 0x2fe41f485e9080a 0x200413880470ab6) (w 0x4e460e816d02f2 0x145a7867f1402 0x94038811b000e 0x23c0608281004e)) (q (w 0x1940d680310172 0x12cc45b8b9510e2 0x38dc37440278166 0x5b611981398c06) (w 0x22da013c0b3004e 0x98e374825f8966 0xc473042c98166 0x4e2164c0b30592))))) (q (q (q (q (w 0x238a172c4b30166 0x9c430d86b70cba 0xfec4d989ed0762 0x18c44438b2110e2) (w 0x22dc11984af11fa 0xe9e059802705ca 0x2cc1728b7d0465 0x26cc47185028b93)) (q (w 0x8cc25788fd0c62 0x2cc01382e5116e 0x358c1e98bf28bdf 0x15bc2ad8531094e) (w 0xd9405b81fd004a 0x2fe407485910162 0x11e40ba80470312 0xf145ca82c9035a))) (q (q (w 0x18c44438b2107fa 0x6ec45b84af11fa 0x17bc13886af000a 0x9c4f683fb0cba) (w 0x21c41d385c9000e 0x2cc17282330236 0x84c17a8696804b 0x16d44d9811b0d5e)) (q (w 0x221c59088fd0c62 0x9c45b8233095e 0x190205bc0b305ca 0x17b405b41fd99ca) (w 0x2ad413883b10956 0x240ba8189027e 0xb6c505861506c2 0x140d680250bf6)))) (q (q (q (w 0x27b408d8b95000e 0x18c443883fd1366 0x22dc11984af11fa 0x96059802705ca) (w 0x2fe40bc861f14e5 0x140c138838306ce 0x22dc47e86311366 0x6ec01384af1106)) (q (w 0x2e54012823306ba 0x9c205bc0b305ca 0x18ec28180b70d32 0x941ae81bb1f42) (w 0x26cc08d8b95000e 0x8cc25788fd0c62 0x2cc01382e5116e 0x2fe41e981e4804b))) (q (q (w 0x12ac23084790706 0x18ec28182710762 0x1c33181bb1f42 0xfec44189b30236) (w 0x221c59088fd0c62 0x27b401288b7095e 0x9c43883fd035a 0x2cc1728233172a)) (q (w 0x21c41fe8025019e 0xb941198b9513da 0x6b400280b3004e 0x63407480b0804b) (w 0x367a013c05911ce 0x2af439d40b18392 0x103c20683d30a36 0x24e44af40b39b76))))))) (q (q (q (q (q (q (w 0x1c541fa8af31582 0x221c20d88650a7a 0x12bc1c88a990e8e 0xdac0bc8a39005e) (w 0x45c6a9805b034e 0x5cc06e81431b2a 0x20640238846816f 0x4ec1a1895912be)) (q (w 0x45c012877d0e6e 0xe4c059413b9b2a 0x11cc42384ab02d2 0x170c09d8d8f128e) (w 0x6ac0bc852300e2 0x6b405b836b03a6 0x45c6a9805b004a 0x170c2d040b39b2a))) (q (q (w 0xdac0bc860d0a46 0x2cc04481ab00a6 0x6b46ca81171aa6 0x2ce6ca84af00b6) (w 0x206c3a38ea10b9d 0x17042db87e3102e 0xab43be40b78b86 0x22cc2f2413b8b9e)) (q (w 0xf8402b89e5046a 0x24409d816100b2 0x2dc3dc836b004a 0xa3c076413f8166) (w 0x5e43338117049e 0x5ce0d680b706d6 0x62c07085eb02d1 0x11bc073848912ea)))) (q (q (q (w 0x173c3be813b02be 0x6b41b5802502e6 0x326411a868e82e7 0xf847bd805713ca) (w 0x4fc09d814300b2 0x9405b81730122 0x5e205bc0b306d6 0x253c1b5813b872a)) (q (w 0x12bc10a40b7816e 0x45c10a40b7816e 0x8f443286e4827f 0x82c2e085e50e06) (w 0xab4368814311d2 0x6b433387470356 0x2441b58179004a 0xea0bac13f02e7))) (q (q (w 0xee05c80bd0456 0x2cfa05ec1610c8d 0x170c09d41a782be 0x69c1b580250ee2) (w 0x5d433381ad00ca 0xd142fb86e48277 0x1dac3ca8589054e 0x113a0ddc1f303de)) (q (w 0x17dc6d28783104a 0x21043df41e5854e 0x2e0c0f287b30f6e 0x57c0718a35067a) (w 0xffc31281bb0186 0x4ec36d828f09f2 0xdac0bc8025042a 0x2dc0ba813f0cce))))) (q (q (q (q (w 0x79209dc0b300ca 0xa9c0c5833d0e12 0x118423980d30c4a 0x30c0af83911472) (w 0xf941b58179035a 0x28e41c8413f8cce 0x4ec438821482eb 0x11cc25a80448277)) (q (w 0xe440ba813f1f2a 0x1df405b81730f72 0x2cc09d80250cce 0xa3c0d38cea827f) (w 0x170c09f8065089e 0x1df43f180c302be 0x5e4012866702e6 0x20543bd80b706d6))) (q (q (w 0x6b4059813b0f72 0x2c4127828e827f 0x2c434187028163 0x173c0d48559017a) (w 0x2dc09d813f022e 0x2cc0d6836b02f2 0x2de0b08a308163 0x11cc2a085ab10e1)) (q (w 0x72c52f8c9f0756 0x315c01282e11362 0x2f41b5812c817b 0x1df40af81ab00e2) (w 0x2dc01286fb050e 0x4b60d68c57022e 0xa044ef8adf1905 0x6ac2578071017a)))) (q (q (q (w 0xdac0bc893f02be 0x940d680b7025a 0x15fa05ecc57022e 0xa3c5c8836b0b86) (w 0x170c1ca40bd817a 0x2c41b581791722 0xa042eb89de825b 0x4ec400841a8277)) (q (w 0x100c1fe88ed0396 0x21c43c581a707ee 0x4b405b836b02f2 0x2c462b8117017a) (w 0x2c601281ad0166 0x32a454581711601 0xe3c25984bb087e 0x5e40588193035a))) (q (q (w 0x2ce05889f106d6 0x2de0d6828f0a5d 0x24e40e0847b0e81 0xe8c54d84d91a66) (w 0x12cc1a380b7035a 0x27c41fb803a816f 0x22f401281ad0962 0x113425980b70122)) (q (w 0x1d8a058c0b30162 0x2c406c40b38af2 0x1dc36e40b79c6e 0x2dc25986e880ef) (w 0x6f437f40b78162 0x2cfc23c40bd9a96 0x4b61c783f907fa 0x4ee1b0835f0019)))))) (q (q (q (q (q (w 0xe4c5908e291f41 0x18c209fc0b1016e 0x2fe402386190d6e 0x12bc47e89b3027e) (w 0x2c8445b8233023a 0x941da80b1016e 0x131c023413f877a 0xac4d98b4317f2)) (q (w 0xed41c98b210842 0x5c62c983bd004a 0x4b609680dd08f1 0x5e42c9834502e1) (w 0x2dc0c08fa1027e 0x12c40d41718162 0x11620d4c5b502e7 0xe120ddc3fb0b32))) (q (q (w 0x23f44a385b50096 0x14ec257802b0946 0x2d0c5fc81bb12e2 0xed409f817902e2) (w 0x10840128393077a 0x2c847d088b70466 0x2fe2015c0b1016e 0x164c7d080471c22)) (q (w 0x26cc318850304e2 0x9c428183868097 0x4fe11989b3004a 0x4fc32e85e91101) (w 0x4b402589ef02f2 0x12d45ca81ad0956 0x22dc47e89ed1366 0x8cc43883fb095e)))) (q (q (q (w 0xddc14083348097 0x624180833d1b3a 0x444099817916f2 0x6b40258137023a) (w 0xac5908181172a 0x21c41fe89ed1366 0x6a405880b70466 0x12bc59088b711fa)) (q (w 0xae05880b70466 0x2c41198c0f116d 0x1574163404b8056 0xac02584470dd2) (w 0x294c5e6402b8162 0xa6c1c3404b97f2 0xf6c50185310a9a 0x1aec55983930096))) (q (q (w 0xe44015826300ba 0x26cc01284b5095e 0x12e05884b304e2 0x154c11a853118f5) (w 0x2f9c03883931356 0x82c30d85c110ca 0x378474b8972816f 0x5e410580b717f2)) (q (w 0x6040d685c10096 0x12bc1c8806504e2 0x2e540158263096a 0x12e05884b31366) (w 0x13645ab8a1b12f9 0x37429981890bc2 0x1aec5fc80e308e6 0x118451383dd17ce))))) (q (q (q (q (w 0xe4430d80650096 0x6047d082711366 0x12cc25784b5172a 0xac1318025035a) (w 0x2c41318e610162 0x2de058816c8097 0x4762fe83450ca1 0x10b2096c111108d)) (q (w 0x2c8413889b30c36 0x2dc25980b10096 0xa3c72989b28097 0x164c1f982591642) (w 0x2c461e8b570722 0x1b3a05bc04b095e 0x135426b857508fa 0x16ec1e984050b1e))) (q (q (w 0x152c52b8bf907d2 0x3e840a180c30016 0x168c6d541339642 0x99c08e809f0b26) (w 0x27e01281ad0b1e 0x170c79785cb1b31 0x4cc04f8405079e 0x26cc2558b210726)) (q (w 0x37460281811f42 0x6240c884b30286 0x12d41c880b700ca 0xac05881ad092a) (w 0x12c25781110016 0x364058825f01c6 0x3674683409f8162 0x2e540d68da10322)))) (q (q (q (w 0x86459040b7916e 0x186425a8be104b2 0x96414784b31366 0x12c01580b717c2) (w 0x27c35d8059096a 0x12cc45b8b95004a 0x243c2c940b78162 0x3665ca84d916ae)) (q (w 0x163c2cf8e0f17f1 0x36420286a3004e 0x2e5402c8181035a 0x3d5c5fc4027916e) (w 0x9c1478b4b0d46 0x13c0268d9d1642 0x12c0158071103a 0x12d41c88fa10302))) (q (q (w 0x27c35d89b3095e 0x12cc45b8b95004a 0x36605b833d0162 0x10141e9858f1ac1) (w 0xa3c023888d17f2 0x22dc5ca80591f42 0x163c08e40dd9642 0x1644468404823b)) (q (w 0x9a099c8b7172a 0x4740998be1030a 0x4f409d859301ba 0x2e45908035026e) (w 0x2dc19e80d90dc2 0x1aec1c889b300b2 0x2e5445b81811f42 0x27c25984af096a)))))))) (q (q (q (q (q (q (q (w 0xac0588025035a 0x9e058816d0096 0x71c514844d0a5d 0x9c0d6834711c6) (w 0x1c0a015c0271c12 0x16a025c09110ca 0x4b47c086670902 0x19040e28ad10096)) (q (w 0x9425780bf056a 0x26c0158117004e 0x12e01584b3004e 0x12c0fe84b30055) (w 0xa3c0c64027804e 0x6b40b3853900b2 0x38c0d8402b804e 0x9435d88bb02ca))) (q (q (w 0x12e5ca8233004e 0x30202dc8710465 0xfec03882711c8e 0xf7c2c580571696) (w 0x92402c81ad00b6 0xd40b3836702f2 0xac1ac8355001a 0x8cc0138b950096)) (q (w 0xae11984af116e 0x2074147840510e1 0x59c005802500ae 0x9c5ca804b00b2) (w 0x16a473c88b70466 0x1c40158bf91f42 0x36841ae83591642 0x9402b881d051e)))) (q (q (q (w 0x12c02c81670016 0x16e5ca8027116e 0x16c47e82950181 0xd54075800d006a) (w 0xa3c6d0830f06b2 0x940d68057103a 0x9c0b3800b0466 0x22dc5ca804b00b2)) (q (w 0x3a41aa818680af 0xa944c7859280b7 0x3684043833d06ba 0x221c590828f1e56) (w 0xa541578e8b01d6 0xd44b080b90502 0x8d4121804d001a 0x16402d802b17f2))) (q (q (w 0x2e540258167116e 0x27e0d680270466 0xf8c44380eb1d15 0xf72058c0350172) (w 0x18414780eb13d2 0x341ac818d030e 0x27c02b804f0162 0x59c02c802b00b6)) (q (w 0x8cc01381ad0096 0xcea015c8b7172a 0x90c025c367057e 0xd6405686bb02ce) (w 0x940d6820100c6 0x22dc5ca8233004e 0x16c02540578056 0x2a02025c1ad004e))))) (q (q (q (q (w 0x394c5904061852a 0xabc2ca8bf90a72 0x12bc43889b300c2 0x3401a802b035a) (w 0x164c45b823300ae 0x12c5ca802706ba 0x59c02d800b0056 0x6b40138233172a)) (q (w 0xfe41998da08017 0x3a2c07583c50722 0xd4005804d0172 0x6b40b3805b001a) (w 0x22dc5ca8233004e 0x8a4211400b80ae 0x62400780351b92 0x1aec0b280e300b6))) (q (q (w 0x9c01281ad0016 0x15c45b8b950466 0x8cc5ca88b71556 0x2c09781388017) (w 0x942598346804b 0x2e01383690016 0x1d9a012c1fb03e1 0x3e0415e8669005e)) (q (w 0xcc368402786d6 0x3e040138c9f1252 0xda41b5876703e6 0xcc18e8378804f) (w 0xae105800b05ce 0xdac015840b0cd1 0xdac68c85c106d2 0x11a015c5c106d2)))) (q (q (q (w 0x37146d283b10d3e 0x30c433480358246 0x12e0138123011a 0x12c04d80bf1eb5) (w 0x9c09183690056 0x118471087a68057 0x12ac3cf879b0052 0x194c1d8802f19ce)) (q (w 0x30c41b5802b0cda 0x73c09181ab0286 0x1efa015c027011a 0xa405f84611c42) (w 0x48c1d8869f0956 0x252c53c404b8f6e 0x2a1c3e08c2d11fa 0x120c3c087c7170e))) (q (q (w 0x2c62026c00b0956 0x1341c984a31942 0x1ef410587b7051e 0xd43d98ecb0096) (w 0x48c0d581431862 0xdac3cb808d039e 0x280c5bf83e4806b 0x1a7c29f802118fe)) (q (w 0x1ee43d9804b006a 0x30c40d581430056 0x73c013808d0246 0x1b6c731402186d2) (w 0xffc0c4402787ca 0x17641e4839100ca 0x5aa015c8fd04ae 0x1ca4140802b0512)))))) (q (q (q (q (q (w 0x11bc06980271406 0xdac4238c850a7e 0x1c40af81cf000e 0xd608f82ad0122) (w 0x11cc04d84ef02d5 0x162c6d2839e8097 0x624125839107fe 0x301c05182930a1e)) (q (w 0x34c013804b0056 0x73c1b5847308de 0x47c156809102be 0x9e1b48021006a) (w 0x19470682cf030d 0x3c5a015c1750056 0x1762025c0e301ce 0x6242f580a3132a))) (q (q (w 0xac244848b0316 0x73c02580e1109e 0x57c156836906d6 0x2bdc5e2402b823e) (w 0x62c2f582cf008e 0x1361c784890916 0x6240c385eb051d 0x384026817500ca)) (q (w 0xd4013802b0096 0x57c0e7836906d6 0x8408f82ad0122 0xd6017879a804f) (w 0xd45c3802f0f41 0xab4048836b0016 0xd60138021023e 0x25d2025c4ff08e5)))) (q (q (q (w 0xd40b5804b0056 0x47c1568091004e 0xea010c36b0042 0x27b407640278b4a) (w 0x140e78027039e 0x199c08b80590112 0x16dc07940218042 0xae4b684aa804f)) (q (w 0xdac6d28a130f4d 0x14645fc8b9b18e6 0xebc61740358016 0x14f401a86710097) (w 0xbbc04680051672 0x6b4005836b06d2 0x2fc401881c50e76 0x14644708bf90226))) (q (q (w 0x140258dce809b 0x257c1b88d768097 0x93a02bc82f0416 0x13402b804b1b4a) (w 0x1e9c0468e950286 0x2fc41b487bf06d6 0x14645fc81ad11c2 0x13645a684b68097)) (q (w 0x106c4738a35079e 0x2e6c4a6844906de 0x13625280590016 0x2fd415d82d11469) (w 0x4c444380b880af 0x343441f405b81d6 0xcf426c85fb0cb2 0x18462585f480c3))))) (q (q (q (q (w 0x13402d88e7146a 0x4d44058035094a 0x16402b86670112 0xda402586e502c2) (w 0x6b40058c7306d6 0x2fc40e2873b17f2 0x320a01ac51911c2 0x28d40c584010912)) (q (w 0x3a025c15f01c6 0x3e0c2ec82d5045e 0x3e13280a1014a 0x108c32d80a90bad) (w 0x20e4025800f034e 0x369410e82810512 0x57c10b81d300e2 0x1efc01a80c3021a))) (q (q (w 0x1cec1b583690f4e 0x2fe44708bf1038a 0x6b428c88250f06 0xd66df8694801f) (w 0x1062025c5fd1d09 0x7e42ec404d860a 0x1ac4210837d0502 0x189400781a31072)) (q (w 0x136474640579796 0x16e42f866880b3 0x18600e88ab0d0d 0xc52031c89d0cd1) (w 0x351c28340898a76 0x27e711878c811b 0x18ca050c3c313a9 0x45a340a385ee)))) (q (q (q (w 0xf41f780cc8003 0x67c49d83bb0032 0x1ac4028d0b0336 0x666058777100e) (w 0x64c2e18d6911d5 0xbfc118819e80d7 0xe7435484e4814b 0x24ec3588b470776)) (q (w 0x2b63c087628153 0x2012058cafb0e55 0x294c40b40b790d6 0x16e441e40b99032) (w 0x80c62040bf906a 0x1ebc5f787c68183 0x2ea45cd40c39026 0x188c05487a0819b))) (q (q (w 0x7431187f70d4a 0x3663fa880a81a7 0x242c4088d0f0e81 0x33ca06ec14b0c3a) (w 0x19a2073c60b06be 0x10ac35840e99182 0x436141821e81db 0x1b6208bcae3047a)) (q (w 0x1f8208ec5370572 0x1524334412393c6 0x64c5ca8890825b 0x7fc14b412f824a) (w 0x33d467982c10c26 0x34aa098c59915da 0xd7c1b08cfb0826 0x1f12099c131067a))))))) (q (q (q (q (q (q (w 0x186440889b30c22 0x272c69a41358326 0x37ac41041378cae 0x26c09a86688273) (w 0x1aac26f862c826b 0x4ee3d68ebf068a 0x15a45ba83931201 0xf4c5438657196e)) (q (w 0x55c48887bf051e 0xdb42038089025e 0x21c0ce8193026a 0x55c4288ef8827b) (w 0x21c09e819d016e 0x4d40448063027b 0x4f44d2413f880e 0x376c410413d827e))) (q (q (w 0x2c4bc8b9a827f 0x64c09e81fd1366 0x365c4b785d2827b 0x15a453e80870a62) (w 0x195c4058ee3047a 0x101c1478089150e 0x8f4086827a82bf 0x21c59380471016)) (q (w 0x3aac0af8813068a 0x101c3368eed03c6 0x18a0afc7b7100e 0x3e840af84070112) (w 0x4bc09a813d0326 0x30dc1f58c40825f 0x204c571893b0a6a 0x3e843db8811025e)))) (q (q (q (w 0x4f43bb8807100a 0x2cb43e2412f8326 0x4f6308809b026b 0x57e3d689531095) (w 0x115c29784d90329 0x6b40058b9b09e6 0x4f60978193027a 0x38dc49589cb13f1)) (q (w 0x14b44f88b1d0b46 0x58630084ad16ca 0x38dc0b2c4e30de5 0x5843e38afb0e5a) (w 0x1da43df8911051e 0x4f411084070f76 0x22743348611025e 0x59e097813d0442))) (q (q (w 0x115c29784f51195 0x59c0d684f306c6 0x4bc0c9813d0442 0x59e04d8b2c827b) (w 0x32540dc8c270e2d 0x38dc37c416b8326 0x21c11e8ad9053a 0x202c0b587b71dda)) (q (w 0x4bc40881670442 0x88444e8669027a 0x4bc09e881102ce 0x12e02587c6825f) (w 0x2faa09ec30100ad 0x55c0af416796a6 0x41c023814a82bf 0x5c60cd816d81e2))))) (q (q (q (q (w 0x5ac7d0417582ae 0x170c097416b8326 0x2d5c4e189ba825f 0x1fbc0da87310a3a) (w 0x23c462683d0830b 0x6143f18ddf0c9e 0x1ecc4538c9118e2 0x37320c2c5990326)) (q (w 0x138c09886f3147e 0x1da43e281b50e5a 0x2ea0c3c7b90f76 0x2ea40a5418980e2) (w 0x229c078807111ee 0x59c0c3818b9286 0x13da0c2c12f030a 0x33a0c3c09b025e))) (q (q (w 0x20ec6de80650156 0xeac5778efb19a6 0x40a540658892 0x1cb43798dcd00ca) (w 0x1f143dc81b509c6 0x26c0c987bb0ed2 0x6142a0818714fa 0x3bec19e8b408003)) (q (w 0x39ac782844900ca 0x207c41e8d130e82 0x15040c9861912c6 0x2a464b841a80cb) (w 0x52c3fb8d29079e 0x3c4038807511ee 0x26c2a58943114e 0x4bc000806502ae)))) (q (q (q (w 0x6142a0818714fa 0x3bec0558a628003 0x11141c08c6f0756 0x34a41e787fe80cb) (w 0x52c067c8a700e2 0x1a2c09a815700ca 0x6142a081870002 0x1e6a000c09b0326)) (q (w 0x9620c3c7ef0936 0x36e06d8b8f17c2 0x9720c6c09b13cd 0x10ec35880b710e2) (w 0x19f46738efb0842 0x15042a5819301a6 0xf1c5a98af08323 0x6340c8844519ce))) (q (q (w 0x60978001030a 0x212a0c2c12f1125 0x19a430c881f0f02 0x3dba0c6c0010136) (w 0x10943884191888a 0x1f142718b310de6 0x1fdc057818b032b 0x6440a5896308ca)) (q (w 0x40c2809b031a 0x1946698b92834f 0x33a0d4c445095a 0x1fdc057819502ae) (w 0x6a40a5896308ca 0x6140d38541031a 0x6000809b0326 0x1fbc3cd8deb0fe1)))))) (q (q (q (q (q (w 0x62445340af8f66 0x64c39f40cf9286 0x1cc419e8130830b 0x61413a8bc919f6) (w 0x64c6b480010fc6 0x6160008da5025e 0x40c281671b49 0x13641cd89ba830b)) (q (w 0x26c3dc818995ba 0x6360a584650a62 0x6560c280db17ad 0x23420d3c5bd0f7d) (w 0x229c0d8c0711e26 0x1ec1eb41b58756 0x3fc08284dd114e 0x16f43c18c0b15aa))) (q (q (w 0x6d40a58465129e 0x4bc0ca81a702ae 0x6560c280010136 0x9842aa80ab117d) (w 0x11145b988d91372 0x1c742128b1a836b 0x1efc0a58157147a 0x6d42a085bd00ca)) (q (w 0x64c0c281950d16 0x126c3cb40658002 0x6563c087b8830b 0x35fc60541918322) (w 0x27439681950aba 0x64c0c8814b08ca 0x19403587c7034e 0x3b3c0ce409d8002)))) (q (q (q (w 0x1c475e41918892 0x64c1378191083a 0x347a0d3c3ab02ae 0x229c3c080710322) (w 0x13f20c8c46502ae 0x9bc4108725084a 0x28f40c881570326 0x55c04d81a70296)) (q (w 0x69e137883e8323 0x19403581910139 0x1c433c40018002 0x1ae702872480cb) (w 0x27632b8a871a69 0x4bc3f18d0f0e61 0x6ee27687e28323 0x2a1c0dd80831aa9))) (q (q (w 0xa3c0b081910cae 0x2243f48e6b0dea 0x64609780010f66 0x1fd20ddc4090d69) (w 0x1fa478a81911da2 0x64609780010112 0x2dd20e0c94113e1 0x2a1c65b41c58ad2)) (q (w 0x11847c641c78cae 0x33343968ad514e2 0x1ee40e281c7024a 0x227443e83ab02c2) (w 0x40c9836d168a 0x244433441c78322 0x381c4ad41cb805a 0xb2c29d805f039f))))) (q (q (q (q (w 0x72c2de87bf0b32 0x40c981c706da 0x2af436f405f8322 0x2c74047877d1ae6) (w 0xeac5778b8d083a 0x2ff41338b5e838f 0x72e21d89a91a02 0x2740e9c1ed18dd)) (q (w 0x10740e38b1d011e 0x5840e58aef171a 0x3064479887d168a 0x73a04ec3ab038a) (w 0x586165853b0882 0x1cda0e3c63f15e1 0x192449d881915fe 0x73e5ab81cb82ae))) (q (q (w 0x136442481c70742 0x272c1498bac838f 0x2bc42d18b1d0bae 0x1fd439d41c5838a) (w 0x13841a18c7683cb 0x55c32481cb03ca 0x109477240dd81ba 0x52c0c98943028e)) (q (w 0x2c6c21287fa828f 0x3740a381970b7a 0x17c04e816102ae 0x37600081910326) (w 0xa041c880f50dad 0x2eb451f8e6f163a 0xe8406e851d0cae 0x17c04e81c7038a)))) (q (q (q (w 0x40c881610326 0x3d626c81ce81bb 0x198419e895909e1 0x11244d4860901ea) (w 0x192406e84450882 0x5840c9805f02ae 0x64c1b680010322 0x1ecc13787f080bf)) (q (w 0x1daa06ec05f025e 0x594224827f1b7a 0x1eec1d588f30b7a 0x3745a287bf0ed2) (w 0x244415540f58002 0x2d143e387bf01ea 0x3d6000805f01ba 0x36120a3c3ab10d9))) (q (q (w 0x297c078850b1932 0x51c22489a908da 0xbd20b2c1570326 0x25c78083170b3a) (w 0x39fc11680ab052e 0x12cc3008efb171a 0x2d1422283810352 0x25e43e88f30756)) (q (w 0x3745a2819302ca 0x1fd20b2c0f50002 0x5940d3826f11fe 0x3745a288e301ea) (w 0x345a07ac00100be 0x27c4503816587ea 0x1fcc3c087b9088a 0x4fa0c8c7c50f8e))))))))) (q (q (q (q (q (q (q (q (w 0x30a452f80f10a16 0x10ec4d4887108da 0xe0209fc157028e 0x55c09f81a79c62) (w 0x17c00083ab0322 0x65209fc0f501ba 0x59457841918442 0x1c420b2c445140e)) (q (w 0xe4c4928c2705ae 0x41c0c8819502ca 0x1f143e387970fe6 0x52c06e805f0002) (w 0x5d43d740dd81ea 0x6465f787ac82cb 0x6446f587810f41 0x19520c8c1571a0a))) (q (q (w 0x139c21386690ae6 0xd143d380790e56 0x64447180c317de 0x30c13781648187) (w 0x4fc0a588ad01ba 0x607a805f0002 0x9e422482811df5 0x814271823d0df2)) (q (w 0x15044058c6f0b7a 0x17e403877701b6 0xe44055810f0921 0x2f9c20e8b490e2e) (w 0x373c3bc82f7061a 0x273c68b85551f4a 0x23644dc82611ef6 0x20146d985991022)))) (q (q (q (w 0x6d434540c39022 0x3d65b980c301bb 0x52c07a8ae51015 0x43f087b700be) (w 0x3bb406c405f825e 0x64c02f809d02c2 0x4bc00087e1005a 0x3662fe8cc680bf)) (q (w 0x3d61a2802d1baa 0x17f41a28cc71ba9 0x1edc07a8810827f 0x3d640888051b66) (w 0x204407a8445027d 0x3d640987b7005a 0x3d45a281171015 0xb402f8813068a))) (q (q (w 0x4bc3f0880705c2 0xdb2000c0010f6e 0x6000805f8326 0x27545908c27165d) (w 0x4dc5b940f58326 0x2f7445a41178b32 0x2fe44ac837309ae 0x60413580b7022e)) (q (w 0x11240d6868b147e 0x13cc09780f50232 0x5ac232809b0326 0x40df800b1736) (w 0x6046138710826f 0x29c06c85d682c3 0x38c08784490282 0x3a8435d8d1f0146))))) (q (q (q (q (w 0x258c2248dcf035a 0x8cc0058b9b08ca 0x28e4d985930bfa 0xd14051895917f1) (w 0x36463840a38b26 0x3a743928f33068a 0x5840ab80a3184e 0x2c0d681b9026e)) (q (w 0x64c279844902d6 0x409780f50232 0x195c6ba40a38136 0x1a2c51f826b150e) (w 0x177c5fc40a7835a 0x309c50c40d98b26 0x55c0538b4501b2 0x6b40df81b902c2))) (q (q (w 0x464224816b0016 0xb4051819309e6 0x28e097800101ea 0x35d41278b49129d) (w 0xdc3458a3f04d6 0x3d40c984f3035a 0x6fc0518179025e 0x1d7c2c940378002)) (q (w 0x2e6c0c981811366 0x16438840a78016 0xdc05384250a5e 0x2c5cd81ad0372) (w 0x64c279844902d6 0x28c0bc812f01ea 0x109450c40378002 0x68202cc4490442)))) (q (q (q (w 0x6040ab83c70d5a 0x5e4083803700b2 0x5ac07a84490146 0x6b40058b9b09e6) (w 0x60c9812f0002 0x18443f58b6109dd 0x20345c38804806f 0x32fc01b80598fc2)) (q (w 0x1f0201bc09b0002 0xefc33440a38d6e 0x1f1430c80a2814f 0x28e04d80010f66) (w 0x32445418e3705a5 0x64c4538e77120e 0x1fac13787f102ae 0xdc00080a30c22))) (q (q (w 0xefc5968810806f 0xde04d8001006e 0x1c447b80a90295 0x16dc09a40a381e2) (w 0x77427440a98f82 0x26c00080a881b3 0x38e718845e8153 0x23dc4f283e11e01)) (q (w 0x204478585411b7e 0xdc000861912c6 0x28c4a1410f8152 0x28e203854b114e) (w 0x4660ab81930971 0x28e40d88270145 0x405185b70315 0x28e08780a9006e)))))) (q (q (q (q (q (w 0x20342db810f1895 0x1b72051c0010146 0x111c6e7894d1ef6 0x3c3c03486690232) (w 0xdc0c580a8821f 0x2a404d810f0b6e 0x43e00080370146 0x36438b85090df1)) (q (w 0xd0c40987350aba 0x204473b833d068a 0x2a4051810f101a 0x6da051c0370002) (w 0x1ea43e08db71b7e 0x2a605180370002 0x43e3f981a30f71 0x26c2a580d3019e))) (q (q (w 0x28c27f8037080e 0xa9c23f40cf8152 0xba4032819c81a7 0xcfc06982fd0dde) (w 0x152c1488cfb0682 0x1e7a032c2a702ae 0x20444068805101e 0x13fc04d8001019e)) (q (w 0x16c461c40cf8146 0x1e3c41584ff00ca 0xba2032c7ad0f8a 0x2a0c61480d38f86) (w 0xa9c32580650e0a 0x13fc3e287ad02be 0x4661d5824080cb 0x2a40328e1d0f2d)))) (q (q (q (w 0x26c01b80a3019e 0x1941808ce6825f 0x12cc15380d280cb 0x1bbc67340d399ce) (w 0x13fc03280d30296 0x26c054812f02ae 0xde06780a3006e 0x20444068e1d0f3d)) (q (w 0xde00080a3006e 0xdc00081930c61 0xdc00580cc80cb 0x1c5a032c0650b6e) (w 0x1b72051ca5b1892 0x1c7c1078cc10116 0x1a60d68b5100d2 0x83c11c808b00ed))) (q (q (w 0x6b45a88cdf0e3e 0x1bcc624871080ef 0x20342db8cf88153 0xdc0058b9b00ca) (w 0x1c434a40378002 0x41c1c0814a80cb 0x336453894300e2 0x33e0058c0b1735)) (q (w 0x440686110f81 0x1ee2069c0010fd6 0x18447a6412f970e 0xaa410186b4826b) (w 0x1ec5578db5018e 0x3c402387e90512 0x1dbc4538943002a 0x39d430e814b026a))))) (q (q (q (q (w 0x240a09ac2e11e9a 0x16409a86ab170e 0x4be308812e80b3 0x1640978f1509dd) (w 0x1edc19080a6825f 0x16602c812f0fc2 0x34a053c16d04b5 0x166000803700b2)) (q (w 0x1eec3b48ec301e5 0x41e680d30326 0x3ce308803700b2 0x1fc406c8e6b0de9) (w 0x39dc19e8345120e 0x34c07987b30fd2 0x3ce01b80590442 0x1ddc40381510fc1))) (q (q (w 0x41e680d301e6 0xaa02cc03700b2 0x229c285807101e2 0xacc778881b0756) (w 0x23c3b5402b8f82 0x10d420e8b8d0de6 0xeac47986b10842 0x3002069c7b91222)) (q (w 0x390c038870510ca 0xac069881f1152 0x64c000803700b2 0x1874785814a81e7) (w 0xdc000853b01e6 0x334427240f380b2 0x24ec07f807b0626 0x1c400a88f70296)))) (q (q (q (w 0x207c43088a901e2 0xac069882b0f1e 0x64c000803700b2 0x1240c78736825f) (w 0x35419e834304d2 0x12340388cfb13ca 0x27b46c28887114e 0x51c21082891aba)) (q (w 0x18740a583ab11e6 0xac06980f3025e 0x16401b80010326 0x34e6df83808057) (w 0x342206ac7c11de2 0x3ce48884b31812 0x1d0406c8e6b0e09 0xcf41a283431096))) (q (q (w 0x52a06cc83d1cee 0x55c06c861d034e 0xac11080d501e6 0xae02c80370002) (w 0x107437c808f0ef1 0x1ac42108435171a 0xe0403880c481ab 0x23cc14480d5100a)) (q (w 0x201c4068eed0756 0x64c339802b0eee 0xae02c80370002 0x26bc5448ad3092d) (w 0x14ec55686dd07c2 0x1fd441c40d5835e 0x35601682b301aa 0x35206cc3510cd1))))))) (q (q (q (q (q (q (w 0xb401b800109de 0x51a015c02b00b2 0x3aac45686ab0d7a 0x3aac4568ecb01a6) (w 0x43a06ac02b00b2 0x1e5c3f987c1014e 0x35401580010f8a 0x1ea2053c0370442)) (q (w 0xdc015800102ea 0x5d43d640f3814e 0x43e05380370056 0x354180888b032d) (w 0x43e08780a70056 0x5c4097c1a30f41 0x3cc08781570c92 0xac01b8221014e))) (q (q (w 0x406c40a781aa 0x366053889d01aa 0xac02c8001048d 0x3ce053889d01aa) (w 0x1c407881070cbd 0x43e3d688a71286 0x206201ac0351851 0xd601a81a31006)) (q (w 0x3fc1888443007d 0x250c1f684db0862 0x1d943d3893b153a 0x2424184830b0f46) (w 0x4ba09ac1570602 0xd40a5813517de 0xac02c80f3021e 0x364053889d01aa)))) (q (q (q (w 0xd0c07f803e806b 0x1e43d3872b1286 0xc2418587a30eca 0x1caa01fc1570602) (w 0xfc0668079136e 0xd408780d30296 0xac02c80a701b2 0x52c12d84ea806b)) (q (w 0x14ec0b688051e16 0x2044180880d0442 0x22746408668807f 0x35401a879f007e) (w 0xdc00080590056 0xd8c05481808057 0x6e40de80370326 0x141f240358056))) (q (q (w 0x8d42ee8b4b18f6 0x21c13e827b040a 0x2c8440d85b50512 0x2c0c982210a76) (w 0x12645fc403f837e 0x2c5cd81931642 0x312438e405982ae 0x6e40c98363017a)) (q (w 0xd1454187f0814f 0x12644ac89d50a4e 0x55c01f8059014e 0x2e6c00080350c92) (w 0xac01b81930016 0xd40518fa0806b 0x6e401b819306c6 0x2c41940358056))))) (q (q (q (q (w 0x10f402e8ea8807f 0x88429d88b71802 0xd401580370326 0x1764018bf880b3) (w 0x2c000881b1216 0xb401581bf0326 0x323a051c059006a 0x3a7441e820f00e2)) (q (w 0x6b430e8df31222 0x1640de800b1736 0xdc1b180a300d2 0x401580350372) (w 0x157438840a78326 0x1bfc477898c8153 0x6f40c981ad0dd2 0x33627a84c0817b))) (q (q (w 0xbdc04580390dc9 0x33438e8da3041e 0xec02483e68073 0x83c341841b0742) (w 0xe445a8071117e 0x2f42238dcf0512 0x28c03480a70152 0xd8c0d6800100b2)) (q (w 0xac0dc80370326 0x17440d4035806a 0x2c45681bf0326 0x153c01f4039913a) (w 0xd402c889d0072 0x601b802b0002 0xae183869b09a5 0x210a01acb6f1871)))) (q (q (q (w 0x21c01340379cce 0x1c8c61387408073 0xfe39087c68077 0x210a02cc9b70e75) (w 0x20ac3c787ef0072 0x2b8c1a2810c8073 0x43108c1a80bb 0x14fc18a40699796)) (q (w 0x2faa034c0690002 0x429f808b974e 0x3d0c33440a380d2 0x431080a31796) (w 0x15d406481e0814f 0x250c45380150af6 0xf3c276841a8153 0x14cc1f680710152))) (q (q (w 0x20f405f8157114e 0x17140008811106a 0x36cc20d40bd9796 0x273452583e70193) (w 0x351418f40cd800a 0x334038808f114e 0x405e815b1ab2 0x29c05180690c96)) (q (w 0x2a41e780c8811f 0x9442dc807107da 0x1e7c56d87a719aa 0x2e405e808f0f4a) (w 0x171432580010326 0x29c0518bcb00d2 0x14c075818e811f 0x2d5c1f383910092)))))) (q (q (q (q (q (w 0xdec4de40499496 0xa3434940498092 0x112445c80730866 0x124038841b083e) (w 0x208c3bf88a700e2 0x1a9409e85b90e36 0xc0431082e9090a 0xd0419f833d054e)) (q (w 0x55c4af83431e8a 0x3d1c352814b1e8e 0x431080bd1842 0x23c05180690c96) (w 0x22244a34049814e 0x2f2c000808f0092 0x429240498146 0x1a6083849c80a7))) (q (q (w 0x2154039c09b00a5 0x14a024c0490002 0x20d2047c04916de 0x1ef2051c0010b82) (w 0x20da053c0010b82 0x23c00080a98b82 0x170440440498092 0x23c00080490f02)) (q (w 0x1242e088168093 0x1c6a024c001011e 0x122047c739184e 0xcc41b40b982ce) (w 0x431080b9017b 0x28f40ab8f468173 0x3e74233814b1d36 0x2a147a184450a52)))) (q (q (q (w 0x2e4024800100a6 0x431080b90ba2 0x2e442a80528173 0x14a05cc09b0002) (w 0x28c029c0b90c6e 0x32605380528147 0x3712066c637027d 0x14c06480cd088a)) (q (w 0x28c00080490172 0x12442a80528093 0x37641ea40498002 0x477e866880a7) (w 0x114c50e8f328147 0x13d45418e3703ba 0x204453388088173 0x32600080a302ae))) (q (q (w 0x24ea069c08f102d 0x3243db80d58996 0x1da43dd84e281b3 0x1eca079ce370de6) (w 0x1e5a086c02d0a26 0x3cc0a5810d00d2 0x133426780d90f72 0x3d6c092866d0f6e)) (q (w 0x2da034c0010192 0xa046ef89b909da 0xa740438be91e62 0xc9c0c9802d1ad2) (w 0x366471889d0b32 0x2032079c40b146d 0xb406c8d690642 0x1a4324832301e6))))) (q (q (q (q (w 0x381a034c0c90326 0x16644dd86630bd2 0xb40c982f28193 0x221c490839081b3) (w 0x61468487c081e7 0x3643f987c5113a 0x36605187c700d2 0x2faa086c8910fdd)) (q (w 0x294474f410f8536 0x4be08781258a7a 0x3ac46f410d821a 0x7641db83911a56) (w 0x1d041dc8a870cae 0x24ec68984d909ca 0x2a0c294841d103e 0x1c1439183130892))) (q (q (w 0x3fc038807b0fde 0x2244271801501f2 0x4340a5819b114e 0x56408878f1056) (w 0x11b41d6887b01c5 0x19e28c8067024e 0x3842fa860b01dd 0xadc239812110ea)) (q (w 0x31b47bd816f0dc6 0x1c1454184471c6e 0x1e3c4158193098a 0x5401c8067103e) (w 0xd0c0ee874081c3 0x39ac67d83a30e0a 0xa24070883d1806 0x210c01c8067103e)))) (q (q (q (w 0x212c0288617002a 0x36403480490002 0x2e0c00288cc802b 0xe4450883f11566) (w 0x198c5c7860913ea 0xa3c2cc80c91376 0x29743088808800b 0x1fd43f440398c36)) (q (w 0x19a201cc0391122 0xe418a80051316 0xe61e089f4800b 0x16002812f0c2d) (w 0xe62cc803911b1 0x124000800500a1 0x19a40438a5c800b 0x19e0348001033a))) (q (q (w 0x108443b8d8b18d5 0x56c09384611aba 0x2782064c61b113e 0x66c368886501e2) (w 0x6746368f7b00e2 0x227c26286fd088e 0x186c40b877f1046 0x33ec0ee841481c3)) (q (w 0x300c73583a30dfa 0x205c14480e10a0a 0x186c4ae88090192 0x1240008669113e) (w 0x1a406c8015000a 0x16000805100ce 0x540028a67106d 0x224478a40058002)))))))) (q (q (q (q (q (w 0x19b431a4015805a 0x3d6c42f85630816 0x3b8424d8225002a 0x2274471885f002a) (w 0x160348001000a 0x562cc8b8f13e9 0x1432588e30145 0x56c00980c080cf)) (q (w 0xc3438b84b3016e 0x201c57183790612 0x54c0a788110eee 0x672034c34502ae) (w 0x31c16182a90376 0xde40cd832b03d2 0x4033834500d2 0xb84002864b11c6))) (q (q (w 0x192c31740498092 0x14400280010092 0x14325800111c6 0x3a1432689a0800b) (w 0x19e05380048093 0x3d9405f810f1c05 0x11244fa40699096 0x390c03886fd139a)) (q (w 0x205c0ab815b033a 0x35642e085991012 0x27d2051c8551b8a 0x111460c8d590b32) (w 0x17c6e280a310aa 0x17e000800500ce 0x28e20d8d1b0839 0x4002805f00d1)))) (q (q (q (w 0x17e00080050152 0x19c02f85c11da5 0x160c98001000a 0x64c13885c100e5) (w 0x185a02fc0050002 0x1a600080678016 0x6e40d9808f10a5 0x17c039808f8b82)) (q (w 0x1a202fc0050002 0x1704002819303fa 0x14000819304e2 0x4033800480d3) (w 0x3cc46248ed880cf 0x1cc047806680e7 0x64c02f836300d2 0x140dc81bd0002))) (q (q (w 0x1f1431e884a800b 0x19e4f787c480bf 0x46c034c1f303a5 0x2fb460040738222) (w 0x1e8411087a6811f 0x2c3528b9a814f 0x3c4a740a982f2 0x1d44ec400f8b7a)) (q (w 0x2fe5348c00816f 0x11aa060c1eb0239 0x20417682eb0586 0x67c01ec03d0416) (w 0x24a460f40c78336 0x2b605687528193 0x36641e82d70e39 0x2faa070c9290305))))) (q (q (q (w 0x38e2cc8b8f1572 0x1802075c5c10d7d 0x7cc33a40ef9a66 0x4360058b9a81f3) (w 0x1d72049c0930d21 0x1d643b089291a5e 0x43e17080051af6 0x2dca088c15903e9)) (q (w 0x476087811b8a7e 0x22dc0738ce31739 0x126c2cc87551652 0x39c49b835a81cf) (w 0x1d84494810f023a 0x131c3a940e7800a 0x1d4a087c763068a 0x1d8c3ac87551482))) (q (w 0x39e49480e7000a 0x46e08d809b01c1 0x1ef43e087890f89 0x3874112411d8f72) (w 0xc043868f5a8243 0x24a40c18127844a 0x25f 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15503671327),(1,1787947744971800582),(2,1523743),(4,98967590600839),(5,1761313),(6,98967590600843),(7,128657893744673),(8,79172287078433),(10,1139543212648349904),(11,128654806835287),(12,554661819485149308999159767062),(13,1058472920119418994),(14,14362787926),(15,8671010133576036130849),(16,1008924524702572689),(17,1080982120619196528),(18,1134987379708313714),(19,4169414539314941124622),(20,1058472920454586482),(21,20771215915283921690592547077647237145),(22,13893034107),(23,10671284279),(25,8188248167),(26,1135009372893503598),(27,1135039055546245152),(28,9335137998015282413767),(29,1085491213307707416),(30,2393606614691834101832727956471823),(31,76169189369517491775553592),(32,71032915243979706371031154),(33,549472143847866379),(34,1139532211961094177),(35,1058472920454709362),(36,309522188754941762495716974624),(37,623977999315087292627952287800),(38,70726698891498369059069974),(40,126456052007022),(41,9335137998014946549874),(42,131956831862906),(43,70726625077493882205700151),(44,8633778846316016107552),(45,102262635413614),(46,309521886265151356122341654560),(47,138550948356216),(48,963870384003686510),(49,128655343665262),(50,1040449725315358735),(51,837736608282656823),(52,8523364149782950002822),(53,623994626251401542333050617880),(54,138548666654744),(55,128650578870327),(57,8523364149783419871370),(59,4868335440461820177030930413920280),(60,123707273224246),(62,450639494108667310295430193177),(65,1085494517749325969),(68,9335137998015349506162),(69,1139543212648317135),(70,569514683580593104144614801433),(71,1058472921059213426),(73,8671005660219421483147),(75,596756922703639258237135732850),(76,1080951331609247855),(77,1007731),(78,5132046386646207285595075629006962),(79,5829855743163176476702),(80,69520835398051855727861782),(81,8670938105125566800014),(82,4095424899937292460054),(83,8523215479865271386166),(84,819718360207204383),(86,1134993974025781278),(87,9298086856939648172064),(88,450657327019011344221692411935),(89,1134993977985957921),(90,15704932475),(91,8633724811920539901967),(92,1139534415011225745),(93,1040449725315268631),(94,1135033558257057910),(95,9335110974218226491506),(96,4206335084793312657414),(97,344405803084300999386704062044211264569376),(98,33249149604408520173936654),(99,292188307457499280008945066006),(100,1080990368231538743),(101,56628540211242),(102,72845455040332552542314528),(103,63228025774102),(104,69823399137573462617612402),(105,8892366527523834789912),(106,553996086587686939),(107,139104395567159),(108,8633760831919385788471),(109,76473450479741743759220851),(110,626470506330044370373095932019),(111,1013396787845799966),(112,131956831371319),(113,1139543212648349921),(114,64987621918987124745617555),(115,8671005665715570327607),(116,138554169540718),(117,126452025319479),(118,53331615809553),(119,1085491219684130973),(121,7933054828629254611086),(122,1085480765128712223),(124,1080990913960951942),(125,9335047883686570516513),(128,391845606865551379),(133,1139539913441747059),(134,704545),(135,76168156351847711015100446),(136,2028466283285891480484579008274438),(138,8892371075658583056529),(139,626470506329994809334100631667),(140,1058472921126330575),(141,9335110973665785569335),(142,8855473106452665024567),(144,8855274892539361419296),(145,138552290533454),(146,76473450475237594376036466),(147,8855473085557716754487),(149,8855274911780614070302),(150,9298199468366514503790),(151,1080990366889353271),(152,76473450479741741946871923),(153,626470506330044332983861534752),(156,76170591322054995315449888),(157,623989486360880899000614961184),(159,596749967690408777328561184800),(162,71032915320488666857955383),(165,14362820694),(177,9335137998014611325072),(179,1139543212648308851),(180,8671010164365583343730),(181,132497191215135),(185,1080987066475348001),(188,12214255649),(189,9335151500564605853842),(190,9335065914028267380889),(191,72544035643035237434572830),(192,1008908581716049953),(193,131956831371382),(195,76473450479727997648224288),(196,344405803084031095510889383497929568436256),(198,2821372338866512649906801744267179596502745120),(205,17594266632214),(206,17594266632206),(207,17594266599438),(210,1139537164663234671),(216,72846414640361885812383759),(224,626470505961037421953245708320),(234,32439284244505),(241,12483223607),(251,1013423727491358865),(257,1823976541990764550),(259,8671010164368804855922),(262,8486430117692401696826),(264,8523328107241766830103),(267,5866771764703640297614),(268,8188248143),(272,129208120254578),(273,1135007169575239734),(274,131953878589552),(278,127006882013353),(281,123155906756641),(287,9297978733160364204086),(290,1134990677236408344),(291,594273787483311935874889154591),(294,128654404575370),(295,7718420535),(297,32438814507037),(298,113811735363687),(304,9335137998013805494387),(309,9335137991967364071457),(310,36876480519631560019206193),(319,1085485721588998279),(325,4243142982560129671193),(327,121510464962674),(332,4685796232327918672635962653196402),(336,1139543211708637341),(338,1135030262003638302),(341,8389574763),(344,102816485367922),(346,15705235579),(349,837769598330101906),(354,2312442301262406305528384630046738),(358,113811735363694),(363,544983388365709337),(364,7919788145),(367,535958595448340503),(369,4390680904153226805279),(375,3772978850558844670281758849253512),(376,78621994049578),(381,1135020363647705166),(385,66524144877609),(391,67707963308071667656384545),(394,1139543212648317134),(397,4538444011226526048294),(407,14942272545964605792262),(411,594273485252019158503968210975),(419,123709487775768),(420,128657961705595),(422,128653330440220),(425,1080950780175761438),(429,837756400029253662),(433,86871888511009),(443,4026990640),(444,4026990624),(446,3758489632),(447,72543150055178119934566432),(448,1040455223410811022),(452,544999333096513592),(453,4058752127208774098982),(459,1035941176207663182),(465,1139534415212970144),(468,67077591719966),(473,463918595677175822),(485,1035951070067343393),(492,391843407506751510),(517,102266796204089),(520,131956428628064),(523,8301854571868054609943),(530,1085491219147202705),(537,14351814606019314769930),(539,247605841542286926641138581510),(549,4538308913134047584278),(552,67077927739447),(557,8265082710607321956496),(558,1134975284072947737),(561,19608141404119258383118773942665428998),(563,15101165721),(566,118211795902578),(568,117112149532786),(569,118211661160562),(570,927841584031334432),(579,124259109585010),(583,1080947481640878104),(585,1080947483117223969),(589,9335137998007966294048),(591,64877025083414),(592,531472590289027094),(605,7986405406),(606,15034138776),(608,1013430876330262673),(616,37178158657775350155837471),(617,15053106169082507026464),(625,4058734074872683814929),(631,8188248177),(633,1085454381278830623),(637,128653062004760),(640,131953677172766),(641,67078330392679),(646,549916578125628597215060713394414268252194),(648,100065759068192),(650,131952066560054),(651,12483543095),(655,9298167898636351176720),(656,85214298890254),(659,927828394321231905),(661,9298212957729214775328),(667,194621209395299),(669,129208120270962),(671,15436898419),(672,15705333875),(673,549504033443586098),(675,66526292525078),(680,468430991934480439),(683,302087594944998184267169349638),(684,123155503128600),(686,123708950945945),(687,569520124632319666054003875862),(691,10670751777),(693,79170877251606),(694,15638249640),(699,1085491220019650705),(704,128658296455283),(705,1053929182612865054),(706,8671014676762847412338),(707,1058472919313989746),(710,8633913982896099409950),(713,1135030262003892257),(715,436879402505281550),(723,114905475309600),(726,9298244509318174744777),(727,1135033562417815654),(729,76170628602887900631105648),(735,128657289822318),(739,1139543212648218776),(742,68723436617776),(749,67077927460919),(760,9298194954321929388150),(761,9298244504365405536280),(762,134154512908402),(764,124258908258418),(767,702627518674624539),(770,1135030265224740896),(771,64878904483899),(772,139104664330354),(775,9335137989766931775669),(787,126457662619766),(788,8486430102299238907934),(793,66528373276728),(796,1053968765031506022),(807,1085491219281461263),(811,1139543211641249949),(818,1135030263882932320),(820,8188248174),(821,128655075237994),(827,67623723458577),(832,4612231017210057252889),(834,36574212396444478840692774),(835,67078330433646),(836,62128917184544),(837,1139543211977072800),(838,594281042256097574220847038578),(841,14315123789751604543522),(842,1040449725315358862),(845,15089887040847405711394),(846,1085494517279621265),(851,963870386419859479),(853,123157517099104),(856,6510215200),(857,436899196600541213),(860,9297717522731165474841),(863,126452025376823),(864,1135031365140103282),(865,36874414470782305100316678),(868,8523413693780991590568),(872,1035908187906162790),(875,1139527816330846322),(881,80273610948728),(883,66524144877606),(884,86871620321313),(887,391843406298734618),(891,1013424279260496014),(960,68725987041312),(964,544997684231807031),(974,819742001318256710),(981,138553498468445),(1014,1085491219147391136),(1017,102266795671609),(1018,8188248171),(1020,126458199982199),(1044,1085497818096607385),(1049,117659958984814),(1060,76473192207307015183794383),(1066,16108011631),(1067,1135030263882399776),(1069,4353927053985891008567),(1070,1035951067181686880),(1071,12483256440),(1073,8892299034010014236811),(1074,1058459725644046478),(1075,1135020366264647741),(1076,1058472916629209118),(1079,1058473471284658290),(1080,14430077081),(1081,8486434630639488647279),(1082,1139528917520367730),(1084,8855148803293056737310),(1086,127008425828466),(1087,1058445978594369566),(1090,116562125701262),(1095,139102986346675),(1096,43432857034778),(1100,114363101986887),(1102,15704998011),(1110,14362787959),(1111,15436529783),(1112,1013396788046209054),(1115,123155906691105),(1117,842271545871089778),(1120,16913350779),(1127,247715573772001294),(1128,1053921485091233807),(1130,1135033564967780384),(1131,1139543212648317114),(1133,1044962121573064870),(1134,1139534414675697817),(1137,16912957563),(1138,68727396524142),(1142,1040449725382910154),(1146,1134992876326314011),(1149,1058432781971808286),(1150,132505379938449),(1153,113261912449102),(1154,963870386419589150),(1161,117658348347422),(1163,100066162303006),(1164,1080977170870689822),(1166,68727396483163),(1172,15436013623),(1174,9298212942331757051934),(1175,7674777888648294695046),(1176,1135035759159369752),(1177,481928594797756430),(1178,1135035762783248462),(1180,138550948626493),(1181,6510313504),(1182,128655075270710),(1186,132505111175335),(1187,67077927714871),(1188,1035907085977788447),(1189,16174882992),(1190,16108044399),(1191,128657893744736),(1195,68723235094557),(1196,549497982438301722),(1199,517946946456313882),(1203,101716705247376),(1205,69823841872944780985753714),(1213,463918594133516319),(1214,1134993975368638494),(1215,4353683833213707083801),(1216,72846488539933668825939982),(1218,128649974456375),(1220,1134993975435706398),(1224,114363102060679),(1227,544983387358937113),(1228,531454995149824022),(1229,806209208243904534),(1231,64878904459323),(1232,66524480462880),(1233,10201014327),(1235,531481384637095958),(1236,132505379938511),(1238,1139543211641364653),(1240,56628540211214),(1241,123155906494497),(1242,1139543212648317098),(1245,1139544862318485724),(1248,1040445877024710791),(1256,8892384612298606108870),(1257,127008760782983),(1271,67078330368055),(1272,15101255884),(1273,128657290551497),(1274,1085497268005109960),(1278,1013424278790725789),(1279,819723858168168480),(1286,128658296488054),(1287,139098690879521),(1288,132506252378321),(1290,1053955573106524190),(1291,7896026148918587023386),(1294,123709823721632),(1295,1080990366620844071),(1296,1085491220019667089),(1297,66524144730129),(1298,1139540463198052466),(1301,544999332425162777),(1303,1135030263613931552),(1309,7711662360793385787407),(1311,1085494517682217105),(1313,1099007517198532722),(1314,1135035756072149024),(1318,8892389069714046894194),(1320,1139534964968824946),(1327,1040449725517127830),(1328,563003285842771994),(1329,7674777888648898789520),(1338,64382089016960390979043464),(1339,98968060395688),(1343,66527433596983),(1345,139103321661585),(1347,1139531664151781490),(1351,1080977165501530144),(1352,1099002568255373426),(1354,562999985160208413),(1359,30239791243289),(1360,9335137998015282348220),(1362,64878568890427),(1363,138553901146214),(1364,71032952232058840738758770),(1368,8671005660219488985293),(1371,8892389115898703241369),(1373,544983387359035423),(1379,86869069914142),(1382,1080950781652107279),(1390,53332488708128),(1399,8634116676221453066444),(1404,15089999657227509891106),(1406,932325396946477086),(1408,131955220758646),(1410,1135033562149380135),(1411,50033080918045),(1412,78618772627481),(1413,563016481593065531),(1414,819738701105192983),(1415,2080555025),(1419,4353868500592926908441),(1422,76473450461721297466007696),(1433,563016481593057309),(1436,1017931175476478066),(1437,409845160357371926),(1438,70728875539728028401917966),(1444,1139543212648267957),(1458,76473450461718548955234418),(1469,968387729405567091),(1476,1139535512979595432),(1478,936862535235387531),(1479,139104396075209),(1482,123155906789409),(1483,837756400364838942),(1484,8855364996965891448886),(1486,1085497266461343889),(1488,4538362945333453258784),(1490,1044962122311057576),(1491,1085496717980852429),(1495,1139544860908806325),(1497,1058473471284396146),(1498,97318256050320),(1501,116006396289046),(1505,7674777843014132523095),(1507,1044962122311327951),(1508,6510305309),(1509,15704481907),(1510,8634044614227690414194),(1513,4612231019409416085536),(1515,1139543212648300758),(1523,1058460275534569670),(1531,1017931725836279922),(1532,1053965468711075873),(1537,9335106467318923386994),(1546,1139543212648169641),(1553,113812809629815),(1555,132506251927705),(1556,12215058489),(1557,32989040082969),(1564,100063746351214),(1568,1819509228529131554),(1572,123705595469969),(1573,7919788142),(1575,113261912383542),(1576,128656685875318),(1577,62126098219033),(1581,7637771781922016583734),(1585,4243192539750297198647),(1586,409845160357371918),(1587,1040448076048335047),(1591,1040455773166624934),(1597,129207784546474),(1604,752166012648308758),(1608,113260302041103),(1609,1040455772025569414),(1613,67077927714903),(1615,8523413693780991590534),(1619,56630687948822),(1622,43432857034774),(1624,1085496717980688557),(1628,309521584070639497802768932919),(1629,810742502202261534),(1633,7600878275629433667616),(1636,1035914782559707169),(1639,1035927978041565294),(1643,3758358545),(1646,138549069307934),(1651,12214755382),(1652,53330072436767),(1653,15034065048),(1655,17594266599441),(1657,1139544862318485692),(1658,1139543212648005808),(1659,927841589400092687),(1660,7718420567),(1662,463924643528040503),(1663,1134993974026280990),(1664,16980254908),(1668,7583760416),(1670,563017031415988284),(1672,4501419935184466886730),(1674,4390834039735166697503),(1675,8892393607397393236000),(1676,837769594168786998),(1683,1085481323139948679),(1684,4501523517975896342554),(1690,124806650757288),(1692,9335137985368885264541),(1700,123154966970401),(1701,1040418382992457758),(1702,1040418383730794526),(1704,1053941280395296874),(1707,1035941176207327271),(1708,15705358447),(1710,65427452067872),(1711,495422349840211985),(1715,544992185599582233),(1719,128653464657950),(1720,7674777888639838052374),(1723,517946396499173414),(1725,100066161795102),(1729,1035926881885814886),(1731,126456051990567),(1734,391843957598109727),(1741,43433930833951),(1746,15705161839),(1748,14831853600),(1750,1035914785915191329),(1751,134704537338008),(1752,463918595744325646),(1755,131953610063929),(1762,15436726383),(1767,1040445877024596103),(1768,8855364996965891227680),(1769,819742001183588382),(1773,68723436617760),(1777,1139539912234213546),(1781,563016477834666016),(1784,7600878297070984347680),(1786,1135007168165494816),(1788,66524144861216),(1801,1080992561684209696),(1802,1085491219214500000),(1805,4243251068951186563121),(1806,66528037232672),(1809,86871619608606),(1811,128656685883470),(1813,16107815023),(1818,9334903784441547784225),(1819,123709487816849),(1828,100066028085276),(1830,963870381855465495),(1831,386280816944244037240253308944),(1839,1135039059975954544),(1847,1085494517749383337),(1848,544988884917157919),(1858,545000433883291704),(1860,138554572234864),(1863,113261912113209),(1864,126454441369630),(1866,5903674260600472608903),(1870,86871620124705),(1872,1085496716705276043),(1873,3948040130970779901981),(1875,126456051982451),(1877,12214788186),(1879,1053944577990287390),(1880,15704481912),(1884,4612194978517702271008),(1885,1053944579600900150),(1887,138550679928951),(1888,1135035759562022942),(1891,102265185591326),(1894,138548129783824),(1902,131953610121328),(1904,102266796204086),(1917,72846414748457629229113520),(1928,1058470170803527819),(1936,7600770189238376595486),(1945,8301998717852187885720),(1961,83018429759519),(1965,126456320450662),(1967,86871888060443),(1969,896282853884354658),(1970,131956831354991),(1973,66528037044249),(1989,58829174169617),(2000,123155906248737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210c1448ba109dd 0x159421b82e6826b 0xe2c361823b046e 0x2ce442f853104f2) (w 0x3a5408982ef0286 0x85c37180130062 0x72404980910ab2 0x2c0868d49141e)) (q (w 0x361c1448135035a 0x20ac42188351eca 0xb8408e812f103e 0x4e08d80e71252) (w 0x152049cd090449 0x892089c2e10242 0x4c0648f5b0f12 0x1f8c42e85508193))) (q (q (w 0x43406488171036 0x152064c0130226 0x20d43e282e11742 0x33f202ac8430512) (w 0x21403f81010182 0x10a402a810d1b62 0x1fbc42188351b0e 0x4c06487c5103e)) (q (w 0x4e08d857105c2 0x217c01940558936 0x1564948055106a 0x2f5a01cc0390839) (w 0x4e00980550016 0x38202acd091cbd 0x216009807f91c6 0xe4c36c853710b5)))) (q (q (q (w 0xcfc20e869b1aee 0x11240488283050a 0x17043838df906f2 0x20b441b8cd70416) (w 0xc0449487c70f26 0x38601987bc8193 0x24a42b880c91bd6 0x326042801301ce)) (q (w 0x12618080490f8d 0x32600988e30191 0x17c2080c9290419 0x37ac00980c91252) (w 0x122064c0c90202 0x12600980c91252 0x124105831b1341 0x12600980c90b5e))) (q (q (w 0x4c02481390f71 0xc9417881aa8093 0x24a405e40c98286 0x38649480e0817b) (w 0x3c408480c90aad 0xa1410586e705d6 0x27d2064c30106ee 0xe4417784870afa)) (q (w 0x32e469389910062 0x106c10b880910e6 0xf2c224809110ca 0x19a400885c11b8a) (w 0x4c49480bd01c2 0x7242ac810d035a 0xb8407380850092 0x322008c01311c6))))) (q (q (q (q (w 0x205c3328821068a 0x43400887b9102a 0x39c4948049035a 0xcc41a40118026) (w 0x24a4009801100be 0x1d6476380328023 0x58a009c0051252 0x21546e28a21088a)) (q (w 0x4c00886bf034a 0x1ef46f588368027 0xc600986bf0b82 0x284468b40498242) (w 0x166404d840b144a 0xc400882e10092 0x4a018c03111c6 0x4e00880e3024e))) (q (q (w 0x115c37e404980fe 0xddc14082871c2a 0x3ac3de8837068a 0x4c01881ad0602) (w 0x4c47180110092 0x4407588348023 0xa2a008c01110be 0x23d44af401385fe)) (q (w 0x41d440319272 0x1d82024c6430022 0x25f4319405f821e 0x2162fd838880ff) (w 0x1c1a05ec6b90be5 0x4aa064c7430386 0x38743e040e18976 0x386c4a340e38f8a)))) (q (q (q (w 0x39e180864306fa 0x13bc42140eb81c6 0x4400084bb01d6 0x1f02071c0e30c86) (w 0x4400084bb05b2 0x267c00f841081d7 0x407084bb01d6 0x19a070c0e30022)) (q (w 0x1302075c7c10b6e 0x6b40858493008a 0xd1413685cc8203 0x38ac08088450217) (w 0x26c075899f0b6e 0x425d830101c2 0x210a070c0e30022 0x12ec07087c50c0e))) (q (q (w 0x267a070c0110002 0x126c01a40e38976 0x12ec4cf82e10f8a 0xd607080110002) (w 0x235c06d818d0f6d 0x1fcc3dc804b0f66 0x318c408404b8f8a 0x126c3f780db003a)) (q (w 0x170c02588d70a62 0x425d80e1006a 0x2ba075c2e10022 0x2042057c5c305c2) (w 0x39c40f884b0f02 0x12ec170804b01d6 0x170c07080110002 0x75c130404b806a)))))) (q (q (q (q (q (w 0x1c42073c4450d16 0x1f1c3408d171052 0x464222801d01ce 0x4170874b0f66) (w 0x12c01a85c30022 0xc2075c30101c2 0x111400e80cd017a 0x3ac24d80af0232)) (q (w 0xd4070801105c2 0x2a5401d40318096 0x74408884b0026 0x1fbc153811901ce) (w 0x12c01887c50ec2 0x417080350b86 0x312a009c0e10022 0xc60c087b9003e))) (q (q (w 0xd6084820905d9 0x5dc50783030a19 0xc10186a102ba 0x10c0f38237006a) (w 0x33cc19e832b0652 0x5142f184690bf6 0x152c2b885430bce 0x190c153810d0976)) (q (w 0x4c01888d70a62 0x4400084bb01c2 0x7c08588208007 0x38c321830100be) (w 0x4c25d80310006 0x207a001c0110002 0x38c0018761003e 0x4400084bb0062)))) (q (q (q (w 0x26c03340038026 0x1ecc073803e803f 0x1fcc3a5801f0b86 0x425d82e10f8a) (w 0x7e07080030022 0x24406440318092 0x17143f885b3017a 0xc04085810d035a)) (q (w 0x59c2e18643021e 0xfe26c8bc28077 0x1fbc222852f1022 0x7c01885c30076) (w 0x4c0d6810d0006 0xe008800101c2 0xa402381690531 0xe4c64940138a76))) (q (q (w 0x24c334401f893e 0x14ec46b84bb0602 0xc600880030002 0xe340ff856f0b09) (w 0x10459c84770576 0x4c29d85b70132 0x16a01dc00110d2 0xec00084bb0062)) (q (w 0x44001853b11ae 0x154334403185c2 0xc170803b0602 0xc400880010976) (w 0xec01b87c48077 0xe8464940378062 0xee4d483911382 0x290c0ff84710575))))) (q (q (q (q (w 0x18cc2b085fb174a 0x418084bb14fe 0x4429d848705c2 0x2e9c01d40418006) (w 0x1040428a908077 0xb84009801d0a76 0x44001800110d2 0xc442b81390602)) (q (w 0xcac11b81108083 0xbf417c80350652 0xec243829f1bb6 0xd1433485c30fde) (w 0x1f143c7882b1096 0xdc47180411022 0x4c00e853b0976 0xc00088690062))) (q (q (w 0x4411082e10022 0x2c04740018006 0x4400180010027 0x600180110442) (w 0x1cea001c5b7049d 0xea2008c71d03aa 0x3abc1a94031800a 0xd600080050976)) (q (w 0xbc000894d00c5 0x70c39d402f806a 0x444e40358dfe 0x29d2018c031006f) (w 0x127c1c881cd01e2 0xe4c1d0801d01b2 0x259c116822b11b6 0x15a47378945163a)))) (q (q (q (w 0x1ac46a88421147e 0xb8402b82a1150e 0x16441e898501ae 0x36944a787bf130a) (w 0x40188d590b7a 0xee28b802f03c6 0x3c01bc0370cd1 0xee0f180010076)) (q (w 0x1a2c46e81d10021 0xc42de8da50f7e 0xbc000803b0a2e 0xee0008d588023) (w 0xda020c27306f9 0x14aa01bc03b1252 0x4400082e10b7a 0x4007803b8062))) (q (q (w 0x7dc01a40438062 0x11143f689fd1e66 0x2c2de8da50eb6 0x10c2d6803b035a) (w 0xdc0088001000a 0x339c000c031005e 0xbe22286f68023 0x4018c2cd0e91)) (q (w 0x9543ac4035800a 0x1400087491d22 0x1e942e08050806f 0x4770403b8002) (w 0xdc01dc36b0076 0x10e0198758806f 0x36c3b18cff1615 0x11940c4404990d2))))))) (q (q (q (q (q (q (w 0x52c46b85310186 0x13bc3ae87550092 0x1d24016886911f6 0xdc3b0874b0002) (w 0x143aa80ad000a 0xdc06e88688093 0x4fc3b1404b800a 0x13bc3ae84450096)) (q (w 0x1d24016886911f6 0x401b87610e96 0x1a2024c049000a 0x108443c8dcf171a) (w 0x1a32025c3ab0d62 0x10e4531892f1322 0x1d541c089f115fa 0x244c1d58bcd0096))) (q (q (w 0x1d843ae84ef0c32 0xc2025c749005a 0x4024875b0b7a 0x33fc5e94031800a) (w 0x1864489809d0ec6 0x12c3b087490062 0x1401b874b0092 0x25c48940318002)) (q (w 0xc43aa80350c32 0x1243ad85bd0096 0x1d840008749006e 0xb42774031800a) (w 0x2c48980010e92 0x45a01ac0050062 0x2f0a024cb9504d6 0x4543a9804919fe)))) (q (q (q (w 0x8cc45b87550892 0xc408680010e92 0xd43ae803710d2 0xfc3a94049800a) (w 0x1d7402484450a5e 0x1401b8869006a 0xd6018810d035a 0xd401fc7f50eb5)) (q (w 0xb4018800b1226 0xb600280010e92 0x4018cee109dd 0x339c10388ac806b) (w 0xdc00087a9006a 0x37d201ac02d06d6 0xdc008853b11ae 0xd400087a10002))) (q (q (w 0xd41b5802c806b 0x297c08f817a806b 0x344236860910ea 0x22b43cf813b10fa) (w 0x3aec3d380110fea 0xb401b80010f2e 0xd6016836b006a 0x42b88011014d)) (q (w 0x4601a8519006e 0x443d385bd1549 0xb41b580010f2e 0x1261b587ac8023) (w 0x2544b5836b193d 0x18740a58381095a 0xd401680370c32 0xb400080490022))))) (q (q (q (q (w 0x46000802d0ace 0x94a016c0ab052d 0xd603c872b0512 0xde00087970f52) (w 0x126000836b19cd 0x143ae8f210ea9 0x1461b5804b8022 0xdac00880011ba1)) (q (w 0x1443d0404b8096 0x1d82025c0010096 0xdc02540518a06 0x1560028e90806f) (w 0x143ae8ec709dd 0xde01b836b00aa 0xc600080310f51 0x15e5cb88691d5d))) (q (q (w 0xc41b5800509de 0xc40028501006e 0x1c9c1a183768063 0x16606f8e371c46) (w 0x352c02c8c911265 0x1d2c3a786190512 0x443b089130eba 0x1401880370096)) (q (w 0x401a87968063 0x1454025803106d6 0x142018c0010062 0xd600287591d8e) (w 0x1d2c48c899f10d1 0x2c489858d0022 0x4400289190062 0x326c0864035806a)))) (q (q (q (w 0x5e41b58034806f 0x140201ac0010062 0x40188179000a 0x1543144031806a) (w 0x147638011000a 0x402e8762806b 0x12e00287570e96 0x195c65d85a70105)) (q (w 0x12e025828f150e 0x1d8430c8d4b047a 0x19a448980ef0eaa 0x15c008874f0b86) (w 0x14018874b006a 0x8f4025891280a3 0x170c33486191a96 0xc402b80110e9e))) (q (q (w 0x7743aa80350ec2 0x12e002874b00a2 0x1bb43a780ed0ea9 0x335a028c0050022) (w 0xc40288c271c46 0x12e002804b0dda 0x4400282190e9d 0x8f47af832c80a3)) (q (w 0x1d8402886191a96 0x15c3a587270686 0xd60258035000a 0xd4005891306b5) (w 0x44002874f0b86 0x346201ac049000b 0xec00240498002 0x40088c4e8077)))))) (q (q (q (q (q (w 0x3e2c37840498092 0xf4c359872b0042 0x1e7c09d80890f4e 0x1e6c3d08049115a) (w 0x1400880010f2e 0xdac018803b006a 0x5344ac4011800a 0x3b8405380790e56)) (q (w 0x1e439583430f3e 0xec01a80010f2e 0x141b580110a32 0x600280010ace) (w 0xac400040058632 0x861ab80008023 0x2018c2490001 0xcec00040359176))) (q (q (w 0x1261ae80008077 0x2025c3670001 0xce4000405186d2 0x15e198800080ab) (w 0x202cc3330001 0xc3c000405b9e22 0x17e5c4800080bb 0x2031ccb10001)) (q (w 0x2fdc00040679c6a 0x20e4d6800080d3 0x2042c17d0001 0x2ebc00040238046) (w 0xf6002803c8003 0x31a047c0050589 0x37e43a44005800a 0x35bc15a8a168123)))) (q (q (q (w 0x34a47264093927a 0x25600e809b0336 0x25e408863b1095 0x26600e829f1575) (w 0x282048c0910ec1 0x252204ec10d1892 0x41c04e8527194e 0x2761b18179021a)) (q (w 0x2864338c2b0e25 0x1e7a053c79d0039 0x1e9c3d7879b0162 0x3a9c0c140ad8e92) (w 0x3a9c04d8182815f 0x2f6268879a8163 0x38746c38d9b0fdd 0xa8c17c82e68187))) (q (q (w 0x3267538a0c818f 0x14fc064808b0c4d 0x1e92045c0b11d4e 0xc0402040c98066) (w 0x1a4c1a78d0c8083 0x3dc069843309be 0x67c63280c702aa 0x17f40208809033a)) (q (w 0x17043bf8823106e 0x39436840419d4e 0x1c6c750827f01e6 0x1bf414f801d01e2) (w 0x1b9c6c682eb153e 0x1c413b827500ea 0x360c180821b0082 0x37142e08ba7106a))))) (q (q (q (q (w 0x18c0458ea7199e 0x3a9c02180b10a7e 0x3a9c5068ea70192 0x193c224851e8117) (w 0x1c420e80c78842 0x3461ba89b0819b 0x112420e8393014d 0x344038808701ea)) (q (w 0x41c175800b09e6 0x5e41058ea7021a 0x3467538032814f 0x33240d981b901a5) (w 0x22c05880d101af 0x912045cea70086 0x11742c980b3184e 0x26c04540b38c6e))) (q (q (w 0x3466fc88348117 0xa1433482750081 0x1d640578ea701a2 0x115468b4041906a) (w 0x166467a8aa1176a 0xc040208021136a 0x22c0ff853f106a 0x3247538033015e)) (q (w 0x26c7538a0d1d4e 0x10405380d68083 0x10475380b30086 0x9ac27a80fa814f) (w 0x287402e824c815f 0x4307803b05ba 0x840578b49111e 0x6b40458201014e)))) (q (q (q (w 0x34a000c0b10082 0x66c53080f71666 0x112420d8809079e 0x1c403a86fd106a) (w 0x224441b87e70a42 0x3a9c01980010286 0x1e82010cea70086 0xf3c04a8a6113e2)) (q (w 0x674038841b0f3e 0x1e6c3788ba70892 0x1ebc2e0889109c6 0x1d943d187a50e92) (w 0x40a1853f0042 0x8604d8ea70306 0x60c29f80551369 0x26c01080011d4e))) (q (q (w 0x842000cea70b02 0x2062010c19b0dde 0x1c744c2842519d2 0x36944a688d1153e) (w 0xee03785bd04ea 0x7434a89d3193d 0x67c07b81070e3a 0xec03785bd1b4a)) (q (w 0x189401f85410002 0x1d8201dcce71796 0x10601d803f8936 0xe02080030eb9) (w 0xec04d85db030d 0x189404d8b008083 0x91a020c04100ab 0xec06d809b09de)))))))) (q (q (q (q (q (q (q (w 0x10400186250002 0x26c228824680bb 0x104001806f8c4a 0x30e413b82ea8083) (w 0x17fa045c6251346 0x66c24d88110266 0x17400e81070082 0x339c000803b0006)) (q (w 0xee6a686688007 0x34341a58c4106f9 0x1cc461387e309be 0x1f943f08c65065e) (w 0x67417d87f10ede 0x67c07b81030e26 0x93c33785c31d1e 0xea020c0550006))) (q (q (w 0x400187630c4a 0x106020874f0b86 0xc3f8863713dd 0x15602080870fde) (w 0x21c02a827508e9 0x353410c40418082 0x402087630e9e 0x22a020c6250006)) (q (w 0x1c400080410d2a 0x176037804080ab 0x1c8a00cc0190039 0x2f9c2f088710bfa) (w 0x120c64f89a90a62 0x297c5bd806b08c2 0x3dc083801d0756 0x26c312819f01e2)))) (q (q (q (w 0x4001804100ba 0x1194472881280d7 0x1541c9801d0942 0x18940108199019a) (w 0xc020805d0136 0x1ac03a80710002 0x405d80548043 0x204202ac0710082)) (q (w 0x3442037c8051ce2 0x1c4063841b079e 0x37e43d5409580ea 0x1be0378465012a) (w 0x77c2ae8e4f0df1 0x41c037802f0116 0x8413a8055003a 0x26c035807100ea))) (q (q (w 0x86001804100ba 0x31bc5e382270d91 0x1ae4c28ce880ab 0x7408386250031) (w 0x22c0ef80b68033 0x67c0388019005e 0x41c02e8bcb0c4a 0x842a08055003a)) (q (w 0x114200cc0010082 0x400187631a9a 0x8600c875d0032 0x25f43b08d7b1d09) (w 0xc00081190eaa 0x600c80410c4a 0xc3aa82a515b9 0x255a017c0190ea6))))) (q (q (q (q (w 0x1c2c61387271af6 0xbc4be87611456 0x1d8c01080010ea2 0x1d8c2c180190006) (w 0x600186250032 0x339a001c4e30de1 0xde2000c04b0002 0xa0c142802b15f2)) (q (w 0xf8402d401989a6 0xae67c810c8043 0x5aa017ce2b0002 0xbc0868107019e) (w 0xbe025800102f2 0x43431184ef02e5 0x1da020c09b0002 0x5e401585b70372))) (q (q (w 0x12c0208001005e 0xbe02481308057 0x401580a902d5 0xbc03f402b8096) (w 0x188c6bd8037001e 0x1045ca809b0ec2 0x12c0158001021a 0x408686230086)) (q (w 0x1d82017c09b0056 0x188c1a94037813e 0x26c0158001021a 0x11401b87628083) (w 0x22c461386e90aee 0xac000802f0082 0xae14485108003 0xbe6ab89990e25)))) (q (q (q (w 0x324a000c0510001 0xde000853b074a 0x14ec02380690251 0x468480228083) (w 0x7a021c2331852 0x22b400e80010a76 0x30a4684837e803f 0x10c00e8233008b)) (q (w 0x162c47e845a8087 0x182402c8c15171e 0x20c4dd86631a6a 0x166418a828f1692) (w 0xa402040598002 0x1f8458b87e28083 0x22202dccad0e26 0x2343a4405d8002))) (q (q (w 0x17402d870b0eaa 0x16400e86a7115a 0x882021c2330086 0x2c684405d8002) (w 0x17c331406f9852 0x8c2cc8053062a 0x10c000828f00de 0x1be684833680a7)) (q (w 0x1ba403386d70171 0x112033c00106c6 0x14c00e80670b8e 0x72021c04b0086) (w 0xbfc3cd404580de 0x8cc02240538e26 0x242b48aa8808b 0x18c360801b071a)))))) (q (q (q (q (q (w 0x7c0228bbb0a76 0x21a40218c29115a 0x402086a7003a 0x21a46568a8e8013) (w 0x884004401f8002 0x1b433440098002 0x1f4586404181ee 0x32b402087a10e1e)) (q (w 0x25fa022cdc5115e 0x1c4c3cd8d57072e 0x1d1400c4045808a 0x1d541be87630eae) (w 0x30a4022870b0e9e 0x6602180090466 0x1caa022c0050fcd 0x1be3d7807912ae))) (q (q (w 0x1e43958b070f3d 0x1ba03bccad082e 0x105c002406f882e 0x1dc3cd87e7072e) (w 0x6600480190002 0x10c00c887f1311 0x36b200cc0091b8a 0x1a9c3fc8c29134e)) (q (w 0x2400c800b02f2 0x36942df40098096 0x10e02686868033 0x6400e86a700b5) (w 0x3572026c2330012 0x8c68a86ab1732 0x40118df10002 0x12436b8b6480b7)))) (q (q (q (w 0x240c7558ea31c92 0x402d86ab0cd6 0x18ac67b819e80b7 0x16c00e86a700fb) (w 0x1361198009009a 0x1c8a02dc9350cd1 0x27fc043861f0b2e 0x240c00c86ab1d7e)) (q (w 0x13411980090032 0x3694656805a80ff 0x1fc00e86a700fa 0x1361198009009a) (w 0x22bc00cc0090031 0x24c4334405b809a 0x22e3538cac80ff 0x1fe4045802f0f35))) (q (q (w 0x8cc026805b0d4e 0x1361558762805f 0x245c00c405b8eb6 0x10c3b04019805e) (w 0x1d2400c86a7120a 0x246d2802f0e16 0xbe583872a8033 0x8c22b81c10fdd)) (q (w 0x105c5878c530dea 0x403b879b00a6 0x32b2021c019068e 0x1e40564053882e) (w 0x1bd471b80a080ef 0x1dc20b8053161e 0x10e02180190012 0x36946568e270cd1))))) (q (q (q (q (w 0x1f402186a70012 0x10e021801d0d4e 0x18ac03381b900fd 0x3694021810d02f2) (w 0x285200cc0190012 0x12c0048019122e 0xac011400980a2 0x265a00cc0010096)) (q (w 0x1ea438f8843143e 0x2fa015c01d1a12 0xaa021c0010a76 0x24021804b1852) (w 0x15c43a402b8032 0x11044d48aa100a7 0x560218001002a 0x171a01fc03f0e91))) (q (q (w 0x56004802b002a 0x44d480531a01 0x546758aee8057 0x14e00480190056) (w 0xf9c58e80ab1df5 0x107402988490746 0xeac01588ed171a 0x49400c8009002a)) (q (w 0x5400480010032 0x19a44cd801680a7 0x3dac3d64017929a 0x5c03bc70f0f52) (w 0x30a400a86a7003a 0x5e0258053115a 0xb203ec0530979 0xe844a58885045a)))) (q (q (q (w 0x15c2fa402d871a 0x12fc6d784830cc2 0x1a2c4248083005a 0x54000807d1806) (w 0xb600b800900a6 0x19a427d82d71d61 0x15c2a387ac80af 0x1f460189d10726)) (q (w 0x5c0168d590ff2 0x54029801d0d4e 0x5600080090096 0x5600a80670465) (w 0x5e3348c531d11 0x5e00b806d091d 0x13ba016cac70cd1 0x14e3cf87af0c76))) (q (q (w 0x3a202bcac71311 0x19e000804b040e 0x5e025801700ed 0xd4649848718cd) (w 0x29da01ac0010096 0x21bc2c38011044e 0xd400383af1672 0x460318ba7000f)) (q (w 0x2429d8021002e 0x5403380e90002 0x2c2420e40178012 0x187c39187050892) (w 0x1bc42248d70806b 0x308c5878019006a 0x66004804b115a 0x27cc236806f0985))))))) (q (q (q (q (q (q (w 0x81c00c80f114be 0x12c6148015115a 0x233a00cc0090002 0xeac38e87a70362) (w 0x16f4000804b040e 0x1c7405287a6806b 0x8400840678b7a 0xd435380670a76)) (q (w 0x5c33785b7048e 0x4004804b0032 0x352c48b804c8013 0x402580150012) (w 0x22bc0028aa68013 0x22bc33480010096 0x22bc00a82230096 0x8fa008c04b0012))) (q (q (w 0x540088b0d0082 0x460258009115e 0x1e9438d80f70149 0x12c00480110b82) (w 0x5e000802c8023 0x24457801119ba 0x20ca004c0150096 0x174498871d0b7a)) (q (w 0x12c119800b002a 0x36b2008c0090372 0x5e4086801112f6 0x4602580091852) (w 0x1d8c01d8d671b59 0x22b40088ac70e16 0x2c08681791d3a 0x402580150012)))) (q (q (q (w 0x32b4022400980a2 0x32b409140118002 0x6631c8836802b 0x3a3a002c0010009) (w 0x42016c01f195a 0x1bba01ac01d020e 0xee0838001007a 0x31ea01ec1070009)) (q (w 0xdc07c83910062 0x14ec014806914a2 0x41c01640318002 0x74021800110d2) (w 0x330c3d0402d8062 0x7a016c043005a 0xb43d48db7020e 0x21a40218031003a))) (q (q (w 0x54277402d8002 0x11c103802301e2 0x387404b40158002 0xb4517802d09de) (w 0x41c123801e806f 0xdc3d48e891b6e 0x21a40168015003a 0x3ae475f40158002)) (q (w 0x3aac10380311206 0x5445686ab1dba 0xa2406140158002 0x38740658834803f) (w 0x7c4388de3046a 0x7e14480150012 0x20d46c3803b04f9 0x7470e8289115e))))) (q (q (q (q (w 0x7e00a8855003e 0x1e8c3b282890179 0xc64388008805b 0xde3d080d50335) (w 0x3140388a3b0145 0x1d9400484af10e2 0x3047b1403b8f46 0x314038807b083a)) (q (w 0x3fc08286890842 0xb401b803b003a 0x1e7c3d287ad0cd2 0x7c3b287a30f42) (w 0x21542b880010512 0x7e6e98015115e 0x1ea4418803d0039 0x22bc000875d0046))) (q (q (w 0xb604b86688047 0x14c42a88af1c3a 0x54011801f115e 0x10c04440158096) (w 0xe64225401f8002 0x20443f781070066 0x7445787ad106a 0xeca011c01f00b2)) (q (w 0x33dc49d88910992 0x1e843cf87a50f36 0x16400e80230936 0x2e743824023803e) (w 0xe2019c281050e 0x9f438280710892 0x361c2e080331abe 0x198a019c599106a)))) (q (q (q (w 0x166439580491b52 0x126c3cf87a11792 0x5400f80230066 0x2eca00fc015007e) (w 0x3414f85691912 0x2934254801b0bf2 0xa403480f11926 0x429d8063008e)) (q (w 0x41c6568604801b 0x7c00a800d003a 0x1ebc2e1891c801b 0x3400dc79f0f36) (w 0x3d4c023400d803e 0x400688ad1206 0x2e9c0108006801b 0x14ec031800d00aa))) (q (q (w 0x1a12003c0150002 0xc42cd85d50ac2 0x23f455382950002 0x19dc7668009095e) (w 0x2602006cb050602 0x342b680310b36 0x21c76684af11fa 0x2458281230cee)) (q (w 0x22bc6e2802d0602 0x8610c87e6801b 0x1b9c2a281e9011d 0xa14010820b0d0a) (w 0x37e41bc80fd0506 0xb4180800d0022 0xd40008dc5115e 0x22bc00f80150036)))))) (q (q (q (q (q (w 0x2adc004400d800e 0x360068007002a 0x28bc083800511a9 0x1c457800d003a) (w 0x21fc00b4005803e 0x12c00f800519ba 0x1e2598008800b 0x411088af006a)) (q (w 0xbc3cd400d800a 0x14006879f00f2 0x1be459d86ea801b 0x3874382401199de) (w 0x5e0038004802b 0x242238ab108cd 0x2b3200dc0010442 0x6c0cf8075002a))) (q (q (w 0x740838005001a 0x10940084015802e 0x740838015184e 0x340028009002e) (w 0x245418002801b 0x1e942e087a30eca 0x1e7c3d285c1047e 0x411088af001a)) (q (w 0xa1c0484003800a 0x24541800d8dda 0x21fc4c48003000a 0x12c0008003158e) (w 0x166413586628007 0x40098002800b 0x41c0df83010abe 0x26cc08681790c56)))) (q (q (q (w 0x1e243ac40118006 0x5cc00888690eaa 0xd8c02489b3000a 0x1600181790002) (w 0x18ac002801100ad 0xc086800102f2 0x14110809c800b 0x4600180010096)) (q (w 0x14008855d0011 0x400183630096 0x82c2ae817e8023 0x309c00888690eb2) (w 0xd8c0258179000a 0x2400080030016 0x1616f819e8007 0x12005c93d0cd1))) (q (q (w 0x3454144890300ca 0x384c33488ad1dba 0x16001894d0012 0x316c039847314bd) (w 0x44768695009e 0x226423140118012 0x9c038808100f6 0x1bc4008801d115a)) (q (w 0x2e6421a8431085e 0x1ea43cf86b10842 0x143b287a30f42 0xad404c80b4800b) (w 0xc62880119d62 0x17c14a8b1c8027 0x12bc5b2802b1df6 0x21f4004805510e2))))) (q (q (q (q (w 0x1a7469c40158002 0x1d043828049095e 0xb8c7518281050e 0x19ac755861f1206) (w 0x2400a80130d56 0x1aa009c0050006 0x19a42de894f04ea 0x744568107033e)) (q (w 0xc0088013002f 0x1242578b648027 0x543cd8ea30e56 0xc3d380010012) (w 0x16f449e80610f3e 0x4c3d087a70f5a 0x3142009c0050006 0x5600180131182))) (q (q (w 0x230433485bd1489 0x253c27186fa8037 0x9fc00d88150ef6 0x1cc52f8473004a) (w 0x541d584af10c6 0x4c00280010012 0x1e0475f40058006 0x4c00286ab1d56)) (q (w 0xc00988c1002e 0x19a2002c013145e 0x22bc0018d590022 0xc6ac800b000a) (w 0x16a002c005115e 0x2e00187490976 0x12ec3b08d6f0d0d 0x40028ac70e92)))) (q (q (q (w 0x3e82002c04b0006 0x140018bf90c8a 0x18ac001800f0cd2 0x12c002810d02f2) (w 0x41c0a4856a800b 0x24c49e834d003a 0x2454180030692 0x76c042400f800a)) (q (w 0x2304002800f0012 0x288c3b0400f8006 0x1d247608a830dda 0x140018009001e) (w 0x1bc42de84e2801f 0x463b287a30f4e 0x67a003c0070009 0x744568107016e))) (q (q (w 0x2a0c0078003000e 0xc00880050012 0x3400280091506 0x3600280091506) (w 0x19a42de88d11679 0x22b400786688023 0x10944a64013800e 0xc00480131b4a)) (q (w 0x744568011000a 0x2c0078003000e 0x18ac0964007801a 0x309c4a681ad010a) (w 0xc002800906c6 0x4003810d02f2 0xa7c10583d88017 0x21400180b50032))))))))) (q (q (w 0x140d6800106c6 0x4340bc81070012 0x18ac334800b000e 0xd8c613894d02f2) (w 0xc00280090002 0x25344968007021a 0x5e43158c27010a 0x1c0d6810d06c6)) (w 0x1400180090002 0x510096 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h32 h95 h96 h97 h108 h109 h114 h124 h184
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4122 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z910 82),(R u98 Z1949 98),Z2977⟩,⟨(R u23 Z317 23),Z1182,(R u34 Z2134 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z528,(R u32 Z1401 32),(R Z2379 u109 109),Z3914⟩,⟨Z705,(R u34 (R u1 Z1666 1) 34),Z2736,Z4006⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z2011,(R u63 Z3029 63)⟩,⟨Z380,Z1236,(R Z2196 u171 171),Z3445⟩,⟨Z554,Z1456,(R (R Z2458 u44 44) u176 176),Z3937⟩,⟨(R (R Z750 u31 31) u143 143),Z1778,Z2788,Z4041⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,Z2043,(R u63 Z3136 63)⟩,⟨Z405,Z1288,(R (R u108 Z2274 108) u124 124),Z3639⟩,⟨Z612,(R u32 Z1502 32),(R (R Z2539 u97 97) u114 114),(R Z3959 u124 124)⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),(R u63 (R u23 Z2824 23) 63),Z4061⟩⟩,⟨⟨Z282,(R u82 Z1114 82),Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨Z455,Z1341,Z2333,Z3849⟩,⟨Z646,Z1546,Z2647,(R Z3979 u124 124)⟩,⟨(R Z824 u96 96),Z1894,(R Z2933 u185 185),(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4127 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z934 23),(R Z1979 u167 167),Z2997⟩,⟨Z328,(R u32 (R u23 Z1191 23) 32),(R u108 (R u98 Z2154 98) 108),(R u63 Z3272 63)⟩,⟨Z532,(R u32 Z1407 32),(R u63 Z2390 63),Z3918⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),Z2019,(R u63 Z3036 63)⟩,⟨Z386,Z1259,Z2211,Z3495⟩,⟨Z559,(R (R Z1469 u31 31) u157 157),(R u108 Z2474 108),Z3942⟩,⟨(R u95 Z767 95),Z1782,(R Z2801 u114 114),Z4046⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4166,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,Z2047,(R u63 Z3140 63)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2285,Z3670⟩,⟨Z622,(R u32 Z1512 32),(R u34 (R u18 Z2561 18) 34),Z3964⟩,⟨(R u32 Z796 32),(R u108 (R u98 Z1839 98) 108),Z2897,Z4079⟩⟩,⟨⟨Z293,(R u82 Z1121 82),Z2080,(R u63 Z3234 63)⟩,⟨Z497,(R (R Z1364 u31 31) u155 155),Z2341,Z3895⟩,⟨Z656,(R u127 (R u95 Z1595 95) 127),Z2680,Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1904 u97 97) u109 109),Z2946,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4131 u109 109) u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z952,Z1985,(R (R Z3012 u114 114) u124 124)⟩,⟨Z335,(R u32 Z1202 32),(R u98 Z2161 98),Z3318⟩,⟨Z542,Z1423,(R u63 Z2398 63),Z3924⟩,⟨Z723,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2755,(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z172,Z4154,Z172,Z172⟩,(R u82 Z1012 82),Z2028,(R Z3093 u188 188)⟩,⟨Z395,Z1268,(R u108 Z2254 108),Z3553⟩,⟨Z593,(R u95 Z1474 95),Z2488,Z3949⟩,⟨Z779,Z1792,(R u63 Z2808 63),Z4051⟩⟩,⟨⟨(R u65 Z237 65),Z1076,Z2054,(R Z3199 u190 190)⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),(R Z2297 u173 173),Z3756⟩,⟨Z631,(R u32 Z1516 32),(R Z2619 u179 179),Z3970⟩,⟨Z807,Z1854,(R (R Z2906 u119 119) u128 128),Z4087⟩⟩,⟨⟨Z300,(R u23 Z1135 23),Z2100,(R u63 Z3239 63)⟩,⟨Z512,Z1369,Z2369,Z3901⟩,⟨(R Z668 u109 109),(R u32 Z1618 32),Z2700,Z3994⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z966 u87 87),(R Z2006 u111 111),(R u63 Z3019 63)⟩,⟨(R Z349 u87 87),(R (R Z1230 u87 87) u96 96),Z2185,Z3327⟩,⟨Z546,Z1447,Z2435,Z3931⟩,⟨Z735,Z1763,Z2781,Z4036⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4158,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1032,Z2039,(R u63 Z3126 63)⟩,⟨Z401,Z1280,(R u108 Z2267 108),Z3602⟩,⟨(R u108 Z601 108),(R u95 Z1487 95),Z2513,Z3955⟩,⟨(R u32 Z783 32),Z1799,(R u63 Z2817 63),Z4056⟩⟩,⟨⟨Z275,(R u82 Z1107 82),Z2058,Z3222⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2329,Z3774⟩,⟨Z637,Z1534,(R (R Z2642 u119 119) u123 123),Z3975⟩,⟨Z814,Z1877,(R (R Z2910 u119 119) u128 128),Z4097⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R u23 Z1151 23) u31 31) u151 151),(R (R Z2115 u97 97) u109 109),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z519,(R u32 Z1395 32),Z2375,(R Z3908 u109 109)⟩,⟨Z701,(R (R u32 (R Z1629 u31 31) 32) u160 160),(R Z2724 u181 181),(R Z3998 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4123,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1950 98),Z2978⟩,⟨Z318,(R u32 (R u23 Z1184 23) 32),(R u108 (R u98 Z2145 98) 108),(R u63 Z3269 63)⟩,⟨Z529,Z1403,(R Z2380 u109 109),Z3915⟩,⟨Z706,(R u34 (R u1 Z1668 1) 34),Z2745,Z4007⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z2013,(R u63 Z3030 63)⟩,⟨Z382,Z1239,(R u108 Z2198 108),Z3488⟩,⟨Z556,Z1457,(R Z2459 u176 176),(R Z3938 u124 124)⟩,⟨(R u95 Z756 95),Z1779,Z2793,Z4042⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4163 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,Z2044,(R u63 Z3137 63)⟩,⟨Z406,(R u18 Z1290 18),(R (R u108 Z2275 108) u124 124),Z3641⟩,⟨Z618,(R u32 Z1503 32),(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨(R u32 Z791 32),(R u98 Z1829 98),(R u63 (R u23 Z2826 23) 63),Z4062⟩⟩,⟨⟨Z287,(R u82 Z1115 82),Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨Z486,Z1350,Z2336,Z3854⟩,⟨Z647,(R Z1547 u96 96),Z2652,Z3980⟩,⟨(R Z826 u96 96),(R (R Z1899 u97 97) u109 109),(R Z2934 u185 185),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4128 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z935 23),(R Z1982 u167 167),Z2998⟩,⟨Z330,(R u23 Z1192 23),(R u108 (R u98 Z2157 98) 108),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z534,(R u32 Z1412 32),(R u63 Z2392 63),Z3919⟩,⟨Z720,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4149 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),Z2020,(R u63 Z3037 63)⟩,⟨Z387,Z1260,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z562,(R (R Z1470 u31 31) u157 157),Z2476,Z3944⟩,⟨(R Z772 u111 111),Z1789,(R Z2802 u114 114),Z4047⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4167 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1070 u87 87),Z2051,Z3177⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2286,Z3691⟩,⟨Z624,(R u32 Z1513 32),Z2594,Z3965⟩,⟨(R u32 Z797 32),(R u108 (R u98 Z1840 98) 108),Z2898,Z4081⟩⟩,⟨⟨(R Z294 u66 66),Z1126,Z2088,(R u63 Z3235 63)⟩,⟨Z498,(R (R Z1366 u31 31) u155 155),Z2343,Z3896⟩,⟨Z658,(R u127 (R u95 Z1598 95) 127),Z2692,Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2947,Z4110⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4132 u109 109),Z88,Z88⟩,Z953,Z1988,(R (R Z3013 u114 114) u124 124)⟩,⟨Z341,Z1224,(R u98 Z2163 98),Z3321⟩,⟨Z543,Z1428,(R u63 Z2399 63),Z3928⟩,⟨Z724,Z1746,Z2767,Z4015⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,Z1021,Z2029,(R (R Z3094 u44 44) u188 188)⟩,⟨Z398,Z1271,(R u108 Z2256 108),Z3559⟩,⟨(R u108 Z595 108),(R u95 Z1475 95),Z2499,Z3950⟩,⟨(R u32 Z780 32),(R Z1794 u97 97),(R u63 Z2811 63),Z4053⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1081 18),Z2055,(R Z3200 u190 190)⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R Z2299 u173 173),Z3765⟩,⟨Z632,Z1525,(R Z2620 u179 179),(R Z3971 u109 109)⟩,⟨Z808,Z1866,(R (R Z2907 u119 119) u128 128),Z4091⟩⟩,⟨⟨Z302,(R u23 Z1136 23),Z2106,(R u63 Z3241 63)⟩,⟨Z513,(R u95 Z1378 95),Z2370,Z3902⟩,⟨(R Z669 u109 109),(R u32 Z1620 32),Z2703,Z3995⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),(R Z4114 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R (R Z2008 u111 111) u119 119),(R u63 Z3023 63)⟩,⟨(R Z350 u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z2191 u44 44) u171 171),Z3328⟩,⟨Z547,Z1452,Z2450,Z3934⟩,⟨(R (R Z747 u31 31) u143 143),Z1764,Z2782,Z4038⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4159,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1037 23),Z2040,(R u63 Z3127 63)⟩,⟨Z402,Z1282,(R (R u108 Z2270 108) u124 124),Z3613⟩,⟨(R u108 Z604 108),(R Z1498 u125 125),Z2525,Z3956⟩,⟨Z784,(R u34 Z1800 34),(R u63 Z2820 63),Z4057⟩⟩,⟨⟨Z276,(R u82 Z1108 82),Z2059,Z3223⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2330,Z3810⟩,⟨Z638,Z1535,(R Z2644 u123 123),Z3976⟩,⟨Z816,Z1881,(R Z2911 u128 128),(R Z4099 u124 124)⟩⟩,⟨⟨(R u23 Z314 23),(R (R (R u23 Z1153 23) u31 31) u151 151),Z2117,(R u63 Z3265 63)⟩,⟨Z522,Z1398,(R Z2376 u109 109),Z3909⟩,⟨Z702,(R (R u32 (R Z1630 u31 31) 32) u160 160),(R Z2726 u181 181),Z3999⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z2965,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4124 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,Z1955,Z2990⟩,⟨(R u23 Z319 23),(R u32 (R u23 Z1187 23) 32),(R u98 Z2148 98),(R u63 Z3270 63)⟩,⟨Z530,Z1404,(R u63 Z2385 63),(R Z3916 u124 124)⟩,⟨Z707,(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),Z2016,(R u63 Z3031 63)⟩,⟨Z383,Z1247,(R u108 Z2200 108),Z3489⟩,⟨Z557,Z1464,(R (R Z2460 u44 44) u176 176),Z3939⟩,⟨(R u95 Z758 95),Z1780,Z2794,Z4044⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4164,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2045,(R u63 Z3138 63)⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2281,Z3642⟩,⟨Z620,(R u32 Z1504 32),(R u34 (R u18 Z2557 18) 34),Z3961⟩,⟨(R u32 Z793 32),(R u108 (R u98 Z1836 98) 108),Z2859,(R Z4063 u124 124)⟩⟩,⟨⟨Z288,(R u82 Z1119 82),Z2076,(R u63 Z3232 63)⟩,⟨Z489,Z1351,Z2338,Z3866⟩,⟨Z650,(R Z1548 u96 96),Z2654,Z3983⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u97 97) u109 109),(R Z2935 u185 185),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4129 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R Z1983 u167 167),Z3001⟩,⟨Z331,(R u32 Z1199 32),(R u108 (R u98 Z2158 98) 108),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z539,(R u32 Z1413 32),(R u63 Z2394 63),Z3921⟩,⟨Z721,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z2021,Z3075⟩,⟨Z388,Z1265,(R u108 Z2250 108),Z3498⟩,⟨Z564,(R (R Z1471 u31 31) u157 157),(R u108 Z2479 108),Z3945⟩,⟨Z777,Z1790,(R Z2804 u114 114),(R Z4048 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1072 u87 87),Z2052,Z3184⟩,⟨(R u1 Z424 1),(R u82 Z1316 82),Z2295,Z3703⟩,⟨Z628,(R u32 Z1514 32),(R Z2615 u179 179),Z3967⟩,⟨Z804,(R u98 Z1841 98),Z2901,(R Z4083 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),(R u23 Z1130 23),Z2093,(R u63 Z3237 63)⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u155 155),Z2367,Z3897⟩,⟨(R Z666 u109 109),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2697 u114 114) u124 124),Z3989⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z2948,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4133,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,Z1997,(R (R Z3015 u114 114) u124 124)⟩,⟨Z344,Z1227,Z2170,Z3324⟩,⟨Z544,(R (R Z1442 u96 96) u124 124),(R u63 Z2401 63),Z3929⟩,⟨Z725,Z1751,Z2768,Z4016⟩⟩,⟨⟨⟨Z184,(R Z4156 u124 124),Z184,Z184⟩,Z1023,Z2031,(R (R Z3096 u44 44) u188 188)⟩,⟨Z399,Z1274,(R u108 Z2258 108),Z3560⟩,⟨Z599,Z1478,Z2511,(R Z3951 u109 109)⟩,⟨Z781,(R Z1795 u97 97),(R u63 Z2814 63),Z4054⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1083 18),Z2056,(R Z3201 u190 190)⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R Z2300 u173 173),Z3771⟩,⟨Z633,Z1532,Z2623,Z3972⟩,⟨Z810,Z1867,(R Z2908 u119 119),Z4093⟩⟩,⟨⟨(R u23 Z308 23),(R u23 Z1139 23),(R (R Z2111 u97 97) u109 109),(R u63 Z3242 63)⟩,⟨Z517,(R Z1391 u123 123),Z2371,Z3906⟩,⟨(R Z670 u109 109),(R u32 Z1623 32),(R Z2721 u181 181),Z3996⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),(R u63 Z3024 63)⟩,⟨(R Z351 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z2193 u44 44) u171 171),Z3422⟩,⟨Z548,Z1454,(R (R Z2456 u44 44) u176 176),Z3935⟩,⟨(R (R Z748 u31 31) u143 143),Z1769,Z2783,Z4039⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4160 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1038 23),Z2041,(R u63 Z3128 63)⟩,⟨Z403,Z1283,(R (R u108 Z2272 108) u124 124),Z3632⟩,⟨(R u108 Z606 108),Z1500,(R (R Z2537 u97 97) u114 114),Z3957⟩,⟨(R u32 Z785 32),(R u98 Z1826 98),(R u63 (R u23 Z2821 23) 63),Z4059⟩⟩,⟨⟨Z277,(R u82 Z1109 82),Z2060,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),Z2331,Z3814⟩,⟨Z640,Z1536,(R (R Z2645 u119 119) u123 123),Z3977⟩,⟨Z818,Z1882,Z2912,Z4101⟩⟩,⟨⟨Z315,(R (R (R u23 Z1154 23) u31 31) u151 151),(R u34 Z2122 34),(R u63 Z3266 63)⟩,⟨Z524,(R u32 Z1399 32),(R Z2377 u109 109),Z3912⟩,⟨Z703,(R (R u32 (R Z1631 u31 31) 32) u160 160),Z2732,Z4000⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z2966,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4125 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z922 23),Z1958,Z2991⟩,⟨(R u23 Z320 23),(R u32 (R u23 Z1190 23) 32),(R u98 Z2151 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z531,(R u32 Z1406 32),(R u63 Z2388 63),Z3917⟩,⟨Z718,(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z2017,(R u63 Z3035 63)⟩,⟨Z385,Z1248,(R u108 Z2205 108),Z3493⟩,⟨Z558,Z1467,(R u108 Z2472 108),Z3940⟩,⟨(R u95 Z764 95),Z1781,Z2799,Z4045⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4165 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,Z2046,(R u63 Z3139 63)⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2283,Z3668⟩,⟨Z621,Z1510,(R u34 (R u18 Z2560 18) 34),Z3962⟩,⟨(R u32 Z794 32),(R u98 Z1837 98),Z2869,Z4064⟩⟩,⟨⟨Z289,(R u82 Z1120 82),Z2077,(R u63 Z3233 63)⟩,⟨Z492,(R (R Z1363 u31 31) u155 155),Z2339,Z3868⟩,⟨Z652,(R u127 (R u95 Z1592 95) 127),Z2679,Z3984⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1903 u97 97) u109 109),(R Z2938 u185 185),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4130 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R Z1984 u167 167),Z3010⟩,⟨Z333,(R u32 Z1200 32),(R u98 Z2160 98),Z3317⟩,⟨Z541,Z1418,(R u63 Z2396 63),Z3923⟩,⟨Z722,(R u98 Z1739 98),Z2753,(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,(R u82 Z1011 82),Z2025,(R (R Z3092 u44 44) u188 188)⟩,⟨Z391,Z1267,(R u108 Z2253 108),Z3517⟩,⟨Z565,(R (R Z1473 u31 31) u157 157),(R (R Z2485 u111 111) u128 128),Z3947⟩,⟨Z778,Z1791,(R Z2805 u114 114),Z4049⟩⟩,⟨⟨(R u65 Z233 65),(R Z1075 u87 87),Z2053,(R Z3198 u190 190)⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),Z2296,Z3704⟩,⟨Z630,(R u32 Z1515 32),(R Z2616 u179 179),Z3969⟩,⟨Z805,Z1852,Z2904,Z4085⟩⟩,⟨⟨(R Z298 u66 66),(R u23 Z1132 23),Z2094,(R u63 Z3238 63)⟩,⟨(R Z511 u66 66),(R u95 Z1368 95),Z2368,Z3899⟩,⟨(R Z667 u109 109),(R u32 Z1617 32),(R (R Z2699 u114 114) u124 124),Z3993⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2958,(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4135,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z964 u87 87),(R (R Z2005 u111 111) u119 119),(R (R Z3017 u114 114) u124 124)⟩,⟨(R Z347 u87 87),(R (R Z1229 u87 87) u96 96),Z2183,Z3325⟩,⟨Z545,(R (R Z1446 u96 96) u124 124),(R u63 Z2402 63),(R Z3930 u109 109)⟩,⟨Z729,Z1752,Z2779,Z4034⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,(R u23 Z1025 23),Z2034,(R u63 Z3125 63)⟩,⟨Z400,Z1277,(R u108 Z2262 108),Z3582⟩,⟨(R u108 Z600 108),(R u95 Z1484 95),Z2512,Z3952⟩,⟨Z782,(R Z1796 u97 97),(R u63 (R u23 Z2815 23) 63),(R Z4055 u109 109)⟩⟩,⟨⟨Z244,(R u82 Z1103 82),Z2057,Z3220⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R Z2302 u173 173),Z3773⟩,⟨Z634,Z1533,(R (R Z2641 u119 119) u123 123),Z3973⟩,⟨Z812,Z1875,(R (R Z2909 u119 119) u128 128),Z4095⟩⟩,⟨⟨Z309,(R u23 Z1148 23),(R (R Z2112 u97 97) u109 109),(R u63 Z3244 63)⟩,⟨Z518,Z1394,Z2374,Z3907⟩,⟨Z671,(R (R u32 (R Z1628 u31 31) 32) u160 160),(R Z2722 u181 181),(R Z3997 u109 109)⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R Z2963 u125 125),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4139 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3025 63)⟩,⟨(R Z352 u87 87),Z1235,(R (R Z2195 u44 44) u171 171),Z3428⟩,⟨Z551,Z1455,(R (R Z2457 u44 44) u176 176),Z3936⟩,⟨(R (R Z749 u31 31) u143 143),Z1777,Z2787,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4161,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,Z2042,(R u63 Z3135 63)⟩,⟨Z404,Z1285,(R (R u108 Z2273 108) u124 124),Z3635⟩,⟨(R u108 Z607 108),(R u32 Z1501 32),(R (R Z2538 u97 97) u114 114),Z3958⟩,⟨(R u32 Z787 32),(R u108 (R u98 Z1827 98) 108),(R u63 Z2823 63),Z4060⟩⟩,⟨⟨Z281,(R u82 Z1113 82),Z2063,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1337,Z2332,Z3823⟩,⟨Z645,Z1545,(R (R Z2646 u119 119) u123 123),Z3978⟩,⟨Z821,Z1888,Z2919,Z4103⟩⟩,⟨⟨(R u23 Z316 23),(R (R (R u23 Z1155 23) u31 31) u151 151),(R u34 Z2125 34),(R u63 Z3267 63)⟩,⟨Z525,(R u32 Z1400 32),(R Z2378 u109 109),Z3913⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),Z2733,Z4005⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z2969,Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
