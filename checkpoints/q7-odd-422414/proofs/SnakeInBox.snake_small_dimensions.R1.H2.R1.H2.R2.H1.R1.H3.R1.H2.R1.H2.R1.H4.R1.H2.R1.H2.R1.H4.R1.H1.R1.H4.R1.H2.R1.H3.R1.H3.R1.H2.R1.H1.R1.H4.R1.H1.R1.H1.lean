import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 129204361715851) (lf 1794139) (lf 3375473)) (node (lf 96217938927759) (lf 12416622771) (lf 127558517047462) (lf 138550679928886)) (node (lf 88520954929301) (lf 12819325111) (lf 1085498367919390896) (lf 88520954929301)) (node (lf 855771900802154638) (lf 1071971074416656582) (lf 3383707) (lf 855771900802154638))) (node (node (lf 13355901063) (lf 15906349229) (lf 53332555767837) (lf 100065222246416)) (node (lf 82209907429036952849072136) (lf 105015777091735) (lf 1630362445917470762) (lf 2064508)) (node (lf 85231410240267290920763402) (lf 1646791) (lf 2007157) (lf 85231410240267290920763402)) (node (lf 88521357598865) (lf 123709085573321) (lf 3457327) (lf 88521357598865))) (node (node (lf 9597722763) (lf 8781505959233624260750) (lf 139103322218653) (lf 86871887822876)) (node (lf 12013723795) (lf 833265998702641304) (lf 139104396091627) (lf 138553498501216)) (node (lf 6862900449933387776138) (lf 129206509478091) (lf 991347) (lf 6862900449933387776138)) (node (lf 12081004712) (lf 8855446076609906966672) (lf 3408207) (lf 12081004712))) (node (node (lf 95118293082253) (lf 1466419) (lf 15101198496) (lf 131951999451166)) (node (lf 87421443301523) (lf 846779546229620890) (lf 1974511) (lf 87421443301523)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 139104664527069) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 14832804051) (lf 3514795) (lf 15637749927)))) (node (node (node (lf 1204363) (lf 1053937981860438154) (lf 1558295504352788506) (lf 3506545)) (node (lf 113811198697611) (lf 12416622741) (lf 1621361843598065704) (lf 123157785346106)) (node (lf 101715094462601) (lf 12819292319) (lf 7852679219) (lf 101715094462601)) (node (lf 18144022470673) (lf 1071970524325265550) (lf 3244315) (lf 18144022470673))) (node (node (lf 40133852274697) (lf 26941189349391) (lf 123709890977997) (lf 119856431841296)) (node (lf 6493974569610265067656) (lf 105015642742935) (lf 131407411962027) (lf 131955220676686)) (node (lf 102814874558611) (lf 1630343) (lf 13724918087124272185396) (lf 102814874558611)) (node (lf 123705863938201) (lf 123709085573265) (lf 3359035) (lf 123705863938201))) (node (node (lf 10403045515) (lf 62125695688721) (lf 8265136760400524181660) (lf 119857237147676)) (node (lf 14161436819) (lf 33539064422427) (lf 139104127639725) (lf 136355548954736)) (node (lf 8043618171440365453450) (lf 129206375243915) (lf 8121131097) (lf 8043618171440365453450)) (node (lf 12282306727) (lf 1522279351851835410) (lf 3277139) (lf 12282306727))) (node (node (lf 17043571204103) (lf 102816485367955) (lf 16309379299) (lf 1425454)) (node (lf 10671562903) (lf 68723570860077) (lf 16040943823) (lf 10671562903)) (node (lf 10551681742394114621454) (lf 14027432077) (lf 139104597278908) (lf 10551681742394114621454)) (node (lf 12416524425) (lf 14832803989) (lf 3342691) (lf 12416524425)))) (node (node (node (lf 9597689991) (lf 7315365933) (lf 120960977551514) (lf 3219847)) (node (lf 113811198828687) (lf 16443154581) (lf 16712016073) (lf 138550948364346)) (node (lf 828750302635262088) (lf 1679561) (lf 134706483716307) (lf 828750302635262088)) (node (lf 53328528793617) (lf 62128917192783) (lf 3490079) (lf 53328528793617))) (node (node (lf 92919001391241) (lf 105015240155303) (lf 121510733455517) (lf 136349106503696)) (node (lf 7674638256168252850312) (lf 855785096552431766) (lf 1071985919098699946) (lf 123159932829786)) (node (lf 120409073885339) (lf 14027399367) (lf 139104664576213) (lf 120409073885339)) (node (lf 1008894837821505688) (lf 132505178579089) (lf 3522875) (lf 1008894837821505688))) (node (node (lf 13624369291) (lf 97318524493969) (lf 1843297) (lf 138548935098396)) (node (lf 99516339658901) (lf 105016045559987) (lf 132507057627309) (lf 99516339658901)) (node (lf 121506840682651) (lf 129207314768011) (lf 16712106168) (lf 121506840682651)) (node (lf 12282290311) (lf 133605361361107) (lf 3473755) (lf 12282290311))) (node (node (lf 43433863553039) (lf 133603213631667) (lf 15638225063) (lf 1490998)) (node (lf 100615985488019) (lf 103916399599773) (lf 16040714415) (lf 100615985488019)) (node (lf 1288046537603203086) (lf 8707854109071898132620) (lf 3162371) (lf 1288046537603203086)) (node (lf 32438747504683) (lf 1720518) (lf 3359083) (lf 32438747504683)))) (node (node (node (lf 10134610055) (lf 12685025453) (lf 53332555816989) (lf 3383707)) (node (lf 7600842271574581174406) (lf 105015777091763) (lf 136905372803241) (lf 1917034)) (node (lf 50031738724379) (lf 1630279) (lf 134156727894226) (lf 50031738724379)) (node (lf 53328528744465) (lf 62128917192721) (lf 3326245) (lf 53328528744465))) (node (node (lf 1138699) (lf 105015105872015) (lf 139103322218709) (lf 1245208)) (node (lf 5570256915) (lf 136901614297257) (lf 68727060930605) (lf 138553095848026)) (node (lf 120407194820747) (lf 15638012041) (lf 139104933028021) (lf 120407194820747)) (node (lf 160532187676712) (lf 132506252353681) (lf 3342661) (lf 160532187676712))) (node (node (lf 86321394720907) (lf 1080961229026328744) (lf 1585320401054597152) (lf 113260301500446)) (node (lf 1237015) (lf 102816351084699) (lf 1080994218401956012) (lf 1237015)) (node (lf 121508719730829) (lf 1053962173263995018) (lf 1711436585663037532) (lf 121508719730829)) (node (lf 7046766631) (lf 133605361344659) (lf 3375457) (lf 7046766631))) (node (node (lf 96216999387275) (lf 1089971177462849682) (lf 16040878247) (lf 128655075131446)) (node (lf 10671546503) (lf 139100905906333) (lf 1657386792259289136) (lf 10671546503)) (node (lf 105014032031895) (lf 1504246261309030414) (lf 3350935) (lf 105014032031895)) (node (lf 129205167038635) (lf 14094483606) (lf 3539307) (lf 129205167038635))))) (node (node (node (node (lf 141838208024582) (lf 129205167022219) (lf 1558296054712647754) (lf 3408241)) (node (lf 113810124972175) (lf 12685058227) (lf 130857454583974) (lf 1523770)) (node (lf 84122774184073) (lf 12819325103) (lf 1085498367650955440) (lf 84122774184073)) (node (lf 855771350710796430) (lf 936862535504150670) (lf 3178765) (lf 855771350710796430))) (node (node (lf 13356032135) (lf 15906218125) (lf 68725987057741) (lf 102264245534736)) (node (lf 114908697043081) (lf 101717107859607) (lf 1630362445917274154) (lf 119860592590926)) (node (lf 87421711769747) (lf 13490512007) (lf 68727597867123) (lf 87421711769747)) (node (lf 123705863954585) (lf 132505178595529) (lf 3506479) (lf 123705863954585))) (node (node (lf 10403029131) (lf 1450033) (lf 139103053717661) (lf 100066027552796)) (node (lf 14161207443) (lf 1116994424628740264) (lf 132507057873101) (lf 131957099724906)) (node (lf 8043492070650799079562) (lf 113813212455051) (lf 991287) (lf 8043492070650799079562)) (node (lf 1368103) (lf 8855446076609906933904) (lf 3457359) (lf 1368103))) (node (node (lf 112710479126669) (lf 11289920813158069854226) (lf 123709823778976) (lf 136350046027806)) (node (lf 10268893331) (lf 855786745484361882) (lf 16175194319) (lf 10268893331)) (node (lf 8117414155484147122316) (lf 13758980237) (lf 139104664395965) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 16443416787) (lf 3539297) (lf 12416589993)))) (node (node (node (lf 9799024774) (lf 1417261) (lf 121510733439179) (lf 3309941)) (node (lf 96217938911367) (lf 16443187381) (lf 16712081641) (lf 128655343566906)) (node (lf 720660063086346376) (lf 12819226783) (lf 7718330451) (lf 720660063086346376)) (node (lf 53328528793629) (lf 1712209) (lf 3359007) (lf 53328528793629))) (node (node (lf 84122371432583) (lf 1360113478899417102) (lf 139103322218715) (lf 123154966773776)) (node (lf 7674566190327676371080) (lf 855785096552530086) (lf 1071986469458690250) (lf 133054732320846)) (node (lf 120407060603027) (lf 7047028807) (lf 139104933028083) (lf 120407060603027)) (node (lf 123705863938193) (lf 132505178595473) (lf 3391803) (lf 123705863938193))) (node (node (lf 11476787339) (lf 62125695672337) (lf 9298167940976811344028) (lf 123155772080156)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 130307900154029) (lf 138554572243056)) (node (lf 8043618172539877081226) (lf 129207314800843) (lf 8121032793) (lf 8043618172539877081226)) (node (lf 100617059360903) (lf 14698586323) (lf 3293523) (lf 100617059360903))) (node (node (lf 43431850270727) (lf 133603213615283) (lf 16242262243) (lf 123156980039726)) (node (lf 100615582834823) (lf 68723570860061) (lf 16040943791) (lf 100615582834823)) (node (lf 1288047087694594070) (lf 15906611405) (lf 139104060407996) (lf 1288047087694594070)) (node (lf 15637881001) (lf 16443416725) (lf 3178857) (lf 15637881001)))) (node (node (node (lf 10134560903) (lf 11879686315) (lf 120410617757850) (lf 3375485)) (node (lf 6420178585566483398790) (lf 1499191) (lf 16712016041) (lf 1687630)) (node (lf 1269787) (lf 1745097) (lf 134706483716275) (lf 1269787)) (node (lf 18143888220177) (lf 53331750412305) (lf 3522847) (lf 18143888220177))) (node (node (lf 110511187435657) (lf 97318524477583) (lf 139103053766861) (lf 138548129792016)) (node (lf 7674638256168252833928) (lf 855784546461073558) (lf 1941613) (lf 128657491050586)) (node (lf 102815008776339) (lf 15638012103) (lf 139104664576181) (lf 102815008776339)) (node (lf 1008894837821505680) (lf 132506252353737) (lf 3350935) (lf 1008894837821505680))) (node (node (lf 13624500363) (lf 132503030849681) (lf 1585320401323098192) (lf 100066161770526)) (node (lf 117108525703317) (lf 103916399648939) (lf 139104127393965) (lf 117108525703317)) (node (lf 121508719730843) (lf 1053962173398221003) (lf 136905574121656) (lf 121508719730843)) (node (lf 819750800968704134) (lf 16309248211) (lf 3490139) (lf 819750800968704134))) (node (node (lf 43432789794823) (lf 133602945163411) (lf 16040927431) (lf 113261912113206)) (node (lf 10671546515) (lf 139100906021037) (lf 1974385) (lf 10671546515)) (node (lf 88521357615255) (lf 1695823) (lf 3187075) (lf 88521357615255)) (node (lf 58827831894059) (lf 14094483606) (lf 3391851) (lf 58827831894059)))) (node (node (node (lf 11208351879) (lf 11879686285) (lf 51133398294557) (lf 83572547584016)) (node (lf 7600842271574514024582) (lf 101717107957927) (lf 1117024664621220008) (lf 1966192)) (node (lf 32437673615379) (lf 179225227747334) (lf 134156727894194) (lf 32437673615379)) (node (lf 88521357631641) (lf 123709085573325) (lf 3211559) (lf 88521357631641))) (node (node (lf 1812045835) (lf 8781505959783715651750) (lf 123709890928797) (lf 113259898847256)) (node (lf 10134659219) (lf 136901614297241) (lf 13429734148749316948012) (lf 128657893703776)) (node (lf 120409073901723) (lf 1044949476249747592) (lf 1117027414004367540) (lf 120409073901723)) (node (lf 1417385) (lf 8855446076609906966728) (lf 3162439) (lf 1417385))) (node (node (lf 112709673787531) (lf 1080961229026328720) (lf 123709890896033) (lf 119857371365406)) (node (lf 17044108140563) (lf 855787295844221098) (lf 1135037413930401964) (lf 17044108140563)) (node (lf 6936696433977169445004) (lf 7315628109) (lf 1711436585663037500) (lf 6936696433977169445004)) (node (lf 7046832169) (lf 1089990970819895442) (lf 3408225) (lf 7046832169))) (node (node (lf 113809185431691) (lf 1089973376486105234) (lf 15235342503) (lf 131953610063926)) (node (lf 12282224791) (lf 851282596235411612) (lf 132506789224625) (lf 12282224791)) (node (lf 720663361889681550) (lf 1504245711217672206) (lf 3482023) (lf 720663361889681550)) (node (lf 129204227498123) (lf 53332287332377) (lf 3244397) (lf 129204227498123))))) (node (node (node (node (lf 1138823) (lf 837765199746654346) (lf 1558296054712647706) (lf 3457393)) (node (lf 96217938911371) (lf 16443154611) (lf 130857051930790) (lf 113262180548666)) (node (lf 101715094462613) (lf 12819325087) (lf 1990771) (lf 101715094462613)) (node (lf 1318945) (lf 1071971074416656526) (lf 3375377) (lf 1318945))) (node (node (lf 13745036271623) (lf 8707709976289488486540) (lf 68725987057693) (lf 1179664)) (node (lf 114910844559497) (lf 105015642841239) (lf 1630361895557480490) (lf 123159127523406)) (node (lf 87421711769739) (lf 1695943) (lf 68727329415221) (lf 87421711769739)) (node (lf 123705863954577) (lf 114912858284177) (lf 3522863) (lf 123705863954577))) (node (node (lf 11476770955) (lf 62125695688749) (lf 139103053652125) (lf 102265050841116)) (node (lf 12013756563) (lf 1116994424494424216) (lf 132507057873069) (lf 136355146301546)) (node (lf 8043618172539944263826) (lf 129207314784459) (lf 942135) (lf 8043618172539944263826)) (node (lf 1324087979945549830) (lf 8855446076609772716176) (lf 3490127) (lf 1324087979945549830))) (node (node (lf 918828892453732493) (lf 102816619602099) (lf 1859683) (lf 138549069316126)) (node (lf 87421443301511) (lf 1548349) (lf 16175194287) (lf 87421443301511)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 139104597410012) (lf 8117414157133615890572)) (node (lf 11879653513) (lf 14295916693) (lf 3228003) (lf 11879653513)))) (node (node (node (lf 2617434119) (lf 7315234859) (lf 120960977617098) (lf 3252619)) (node (lf 113810124955783) (lf 12685058197) (lf 16175145161) (lf 131953878499386)) (node (lf 828750302635278484) (lf 860289795624386718) (lf 7718330419) (lf 828750302635278484)) (node (lf 18144022437905) (lf 53331750412365) (lf 3408159) (lf 18144022437905))) (node (node (lf 110510650499207) (lf 1360113478899384334) (lf 123709890977949) (lf 128652524994576)) (node (lf 7674638247921714299016) (lf 855785096552530070) (lf 1071986469458690218) (lf 136353267253326)) (node (lf 102814874558603) (lf 5973352521) (lf 136905641320661) (lf 102814874558603)) (node (lf 123705863905425) (lf 132506252353741) (lf 3473723) (lf 123705863905425))) (node (node (lf 13624270987) (lf 97318524526737) (lf 9298167940976811278492) (lf 131951865233436)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 139104396091597) (lf 136355683172466)) (node (lf 1286173) (lf 120410416439435) (lf 16712106216) (lf 1286173)) (node (lf 12282355879) (lf 16309199059) (lf 3359067) (lf 12282355879))) (node (node (lf 25840603766799) (lf 133602810945683) (lf 16040927459) (lf 136351119769646)) (node (lf 10268893319) (lf 103916399665309) (lf 1958095) (lf 10268893319)) (node (lf 1288047087694594062) (lf 14832738445) (lf 1958079) (lf 1288047087694594062)) (node (lf 15637749897) (lf 1098999269653364884) (lf 3260777) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 12684992683) (lf 1810525) (lf 3391869)) (node (lf 7600842263877932630150) (lf 3691405351) (lf 15638012073) (lf 1785946)) (node (lf 32437673631771) (lf 1745101) (lf 134706483585203) (lf 32437673631771)) (node (lf 53328528777241) (lf 62127843434513) (lf 3178789) (lf 53328528777241))) (node (node (lf 900812294115631238) (lf 105015105904807) (lf 121510733389981) (lf 85772107743256)) (node (lf 1812127763) (lf 136901614297269) (lf 68727060930667) (lf 131956025983066)) (node (lf 120407194820755) (lf 15638077641) (lf 134706483601589) (lf 120407194820755)) (node (lf 1008894837821472912) (lf 123709085524113) (lf 3227973) (lf 1008894837821472912))) (node (node (lf 7453250302387237781643) (lf 132503030833297) (lf 1585320401323098144) (lf 102265185058846)) (node (lf 954862087250813074) (lf 103916399648923) (lf 1135039063399416012) (lf 954862087250813074)) (node (lf 121508719763613) (lf 981897982156300426) (lf 16712007864) (lf 121508719763613)) (node (lf 1384489) (lf 14698569875) (lf 3539291) (lf 1384489))) (node (node (lf 43433863667727) (lf 133603213598867) (lf 15637995687) (lf 119858981978166)) (node (lf 12282159251) (lf 139100906021021) (lf 1657386792527921232) (lf 12282159251)) (node (lf 88521357582479) (lf 1504246261309063238) (lf 3227907) (lf 88521357582479)) (node (lf 102816082665643) (lf 1720470) (lf 3457387) (lf 102816082665643)))) (node (node (node (lf 13355835527) (lf 15906250925) (lf 68725718605853) (lf 85771570872336)) (node (lf 1187857) (lf 101717107957911) (lf 1925227) (lf 1982578)) (node (lf 32437673615371) (lf 13893181639) (lf 134156727763122) (lf 32437673615371)) (node (lf 88521357631633) (lf 132505178595533) (lf 3359023) (lf 88521357631633))) (node (node (lf 1812062219) (lf 8781505959783715651726) (lf 139103322218701) (lf 123155503644696)) (node (lf 10403094675) (lf 136901614280857) (lf 13429788191944845393964) (lf 131956428636256)) (node (lf 120409073868947) (lf 1663051) (lf 1135041812513849524) (lf 120409073868947)) (node (lf 1482921) (lf 8265082710607389065360) (lf 3342663) (lf 1482921))) (node (node (lf 95118293049483) (lf 1080961229026295952) (lf 15101296848) (lf 123155906297886)) (node (lf 17044108140551) (lf 855787295844221082) (lf 1135039063399170220) (lf 17044108140551)) (node (lf 8117288054694580748428) (lf 14027432139) (lf 1711436585662906428) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 5973385299) (lf 3473761) (lf 11879653543))) (node (node (lf 87420906365063) (lf 4094074931) (lf 130857454813382) (lf 133053121708086)) (node (lf 12282159239) (lf 1135011022429913260) (lf 1085498367919587536) (lf 12282159239)) (node (lf 855771900802187414) (lf 114912858300615) (lf 3514795) (lf 855771900802187414)) (node (lf 102816082649227) (lf 53332287234073) (lf 3309933) (lf 102816082649227))))) (node (node (node (node (lf 1204359) (lf 1053944579064430763) (lf 1558296054712582170) (lf 3482023)) (node (lf 113810124955787) (lf 12685090997) (lf 1908841) (lf 119859250413626)) (node (lf 101715631349911) (lf 12819292335) (lf 7852679251) (lf 101715631349911)) (node (lf 18144022470681) (lf 1071971074416623758) (lf 3457297) (lf 18144022470681))) (node (node (lf 22541666230281) (lf 1433647) (lf 123709890978005) (lf 113259361976336)) (node (lf 114910844690577) (lf 100617327796375) (lf 130307900334283) (lf 128656685744206)) (node (lf 102815008792731) (lf 13893165191) (lf 68727597867061) (lf 102815008792731)) (node (lf 88521223381137) (lf 132506252353743) (lf 3162419) (lf 88521223381137))) (node (node (lf 13624254603) (lf 62125695688745) (lf 9298167940976811344076) (lf 1277980)) (node (lf 14161240211) (lf 1531963) (lf 139104127639757) (lf 138554169589866)) (node (lf 8043618172539944263818) (lf 120410282221707) (lf 2039929) (lf 8043618172539944263818)) (node (lf 11745435815) (lf 1728595) (lf 3539279) (lf 11745435815))) (node (node (lf 1171471) (lf 133602945179827) (lf 23757471843) (lf 100067235512366)) (node (lf 100615985504407) (lf 68723570860085) (lf 1958123) (lf 100615985504407)) (node (lf 1302559) (lf 15906513101) (lf 139104597409980) (lf 1302559)) (node (lf 15637815465) (lf 16443482325) (lf 3309923) (lf 15637815465)))) (node (node (node (lf 4764917767) (lf 4094042157) (lf 120960977617050) (lf 3187075)) (node (lf 113811198697607) (lf 16443220149) (lf 16175145129) (lf 136351925076026)) (node (lf 828750302635278472) (lf 178126521466952) (lf 7718199347) (lf 828750302635278472)) (node (lf 53328528793625) (lf 53331750412361) (lf 3473695) (lf 53328528793625))) (node (node (lf 110511187370119) (lf 1360112928808026126) (lf 139103053766869) (lf 131951059927056)) (node (lf 7674638256168252850316) (lf 828762948696850582) (lf 1071986469458493610) (lf 138552290541646)) (node (lf 120407060603019) (lf 7047159881) (lf 136905641320629) (lf 120407060603019)) (node (lf 725166411895472272) (lf 123709085556881) (lf 3506491) (lf 725166411895472272))) (node (node (lf 11476885643) (lf 132503030849709) (lf 9298154428528259072156) (lf 136349911810076)) (node (lf 117108257235091) (lf 1414162721943142426) (lf 139104396091565) (lf 138555109113976)) (node (lf 51131384602653) (lf 129206509461643) (lf 136905574121656) (lf 51131384602653)) (node (lf 11745419399) (lf 14295916691) (lf 3391835) (lf 11745419399))) (node (node (lf 43432789811215) (lf 102816619585683) (lf 15638225095) (lf 102266795671606)) (node (lf 12282175639) (lf 139100906021045) (lf 1958063) (lf 12282175639)) (node (lf 1288047087694561294) (lf 15906480269) (lf 1949886) (lf 1288047087694561294)) (node (lf 1400875) (lf 14161600663) (lf 3342697) (lf 1400875)))) (node (node (node (lf 13355786375) (lf 15906218155) (lf 68725987057755) (lf 3416479)) (node (lf 7600842271574581174410) (lf 3691405335) (lf 136905372803273) (lf 1835104)) (node (lf 50029859676187) (lf 14228750536) (lf 133605898215603) (lf 50029859676187)) (node (lf 53328528777233) (lf 53331750395921) (lf 3195173) (lf 53328528777233))) (node (node (lf 900812294652502150) (lf 96218744414351) (lf 139103053766813) (lf 86871619387416)) (node (lf 5570224147) (lf 101717107875993) (lf 68727060930637) (lf 136354072559706)) (node (lf 102815008776331) (lf 14027399305) (lf 139104933028053) (lf 102815008776331)) (node (lf 1008894837687255184) (lf 132505178546321) (lf 3293509) (lf 1008894837687255184))) (node (node (lf 9887797121271134789642) (lf 132503030800529) (lf 1585320401323032608) (lf 1294366)) (node (lf 954862087519248530) (lf 105015911276715) (lf 1135039063399415980) (lf 954862087519248530)) (node (lf 121506572181645) (lf 1053955576194228362) (lf 2072701) (lf 121506572181645)) (node (lf 3288670247) (lf 16309182611) (lf 3318163) (lf 3288670247))) (node (node (lf 87420906365067) (lf 837769598330101906) (lf 16040878279) (lf 123157516910646)) (node (lf 100615985488007) (lf 139100905971869) (lf 1657386792527724592) (lf 100615985488007)) (node (lf 105014166282391) (lf 1504246261309063182) (lf 3326211) (lf 105014166282391)) (node (lf 102815948431499) (lf 1622166) (lf 3506539) (lf 102815948431499)))) (node (node (node (lf 11208417415) (lf 12684992653) (lf 68725987057749) (lf 86871082516496)) (node (lf 82209907429036952849072140) (lf 105015777091751) (lf 1630362445917470794) (lf 2031736)) (node (lf 50031738740763) (lf 13893181639) (lf 133605831098546) (lf 50031738740763)) (node (lf 123705863954589) (lf 114912858316945) (lf 3408175) (lf 123705863954589))) (node (node (lf 5033385995) (lf 8781505959783715618958) (lf 123709890863261) (lf 131951596797976)) (node (lf 10403111059) (lf 136901614182553) (lf 13429788193594314162220) (lf 136354475212896)) (node (lf 120409073868939) (lf 58829979639883) (lf 1135043461982617780) (lf 120409073868939)) (node (lf 1482925) (lf 8855378520966094717072) (lf 3359055) (lf 1482925))) (node (node (lf 112710479093899) (lf 1080961228892078224) (lf 15101296800) (lf 128653464518686)) (node (lf 30238650343447) (lf 855787295844155546) (lf 16175194347) (lf 30238650343447)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 1711436585126035516) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 7852466261) (lf 3490145) (lf 12416524455))) (node (node (lf 96216999387271) (lf 7852236853) (lf 130857454813350) (lf 136351656640566)) (node (lf 6715326495144419672198) (lf 1135011022027194524) (lf 1085498367919587504) (lf 6715326495144419672198)) (node (lf 855771900802187406) (lf 131405666967751) (lf 3547567) (lf 855771900802187406)) (node (lf 129205167055019) (lf 66526963769369) (lf 3285391) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19aa368c3d307e1 0x19a2335c62b0492 0xdd2369c6250492 0xc641f846d58722) (w 0x162e30c858a8daf 0x1b2435e83ff0c7d 0x1b6608f816a8c7f 0x11f236dc04b0125)) (q (w 0x18642ce46dd88d2 0x1b7e2c585d88b3b 0x18642d446e182de 0x19841cc861e8b53) (w 0x1b960f0849a8dc7 0x1802373c019070d 0xe9418b46e98c32 0xdc418b439f873e))) (q (q (w 0x1bae1a18316874b 0x17ea2c9c57f0b25 0xc3c25e85b50c1a 0x16d60f782de897b) (w 0x163a376c59d0c01 0xfda377c5a10c0e 0x47c0b646f181da 0x1bd60f9822a8de7)) (q (w 0x169a37bc2750015 0x6e413185950c1e 0x169e07d818284c7 0xfda37cc28b0a7d) (w 0x1bbc0b646fb8662 0x1bfe14082768dfb 0x1c0610a82170acd 0x1a5434b842b0d41)))) (q (q (q (w 0x1c1626084fc8e07 0x163c2bd85a10459 0x14ac28e470782de 0x1a8417a86828e13) (w 0x185430b85da8e17 0x1c3e074817c8e1b 0x170a388c5e10bbd 0x16fc1bc45c38c0e)) (q (w 0x1182389c5d90b02 0x17842e247158766 0x150c32945c58b46 0x1b7c22b47178cc6) (w 0x1c6e30c85cc8e33 0x15f42d7471d8bb2 0x16ae30b85aa8e3f 0x1c7c2e947218b1a))) (q (q (w 0x1c8e38d86128e3f 0xe02392c3a1062d 0x10a43924727864a 0x10f421c83168e4b) (w 0x16862bd85a08e53 0x5160a380090289 0x19ca0a3c39b062d 0x1692339c6ad0a86)) (q (w 0x73415945a58afe 0x1cb6277856e8e57 0x1852219c433062d 0x15f42c846158c2e) (w 0x4dc043817e8afb 0x1cbe048823c8b23 0x15e60dc85790b31 0x5fa2ccc0c3081d))))) (q (q (q (q (w 0x3840be4731810a 0x1542070c3050266 0x12c17147338a56 0x8b42ce85d88e6b) (w 0x1cde1ea83f48b3b 0x2a39cc0870015 0x1a4a39dc1370266 0x150c34f473d8e72)) (q (w 0x1afa3a0c6710e7f 0x146a3a1c6770a86 0x11a425647458a56 0x1d2630c85be8e8f) (w 0x185c2e7474b8bb2 0x1d3e295854c8e9b 0xde43a8c5c30b1d 0xe0402680928ea7))) (q (q (w 0xd342064755870e 0x1d660e682408eaf 0x1d6e04481fd0479 0x140a3aec3cf07e9) (w 0x1d7e2b681dd03c2 0x11aa2bdc57b0c09 0x1ac2302c051095e 0x1d8632586c1083a)) (q (w 0x1d8e10a8221095d 0xf123b2c36709b9 0x17c23b3c313062a 0x7cc16645f18c32) (w 0x12c054461985d6 0x66c0be4769808a 0xd7c1ab476b81d2 0x2443b6c40f0826)))) (q (q (q (w 0x1dc62f886128edf 0x2a3b9c1eb0675 0xb723bac0f901e6 0x2a3bbc281050e) (w 0x15c40014779826a 0x185430145718ae6 0x1dee01083868ae7 0xc5a2dac2e50b69)) (q (w 0x15fc2d8477d8746 0x16a62d486128aff 0x12c22d8c08d0301 0xe223bfc04f00a2) (w 0x13425847818696 0x130425647838096 0x16fe37485be8f0b 0x10ca374c4c10ac9))) (q (q (w 0x1e1e2068433885e 0x17d23c4c13d081d 0x1e2e2d685f58c0e 0x1e362b5828f0ac9) (w 0x1e3e10a82190479 0xb323c8c1f30945 0x17ca3c5c4a30f16 0x1bb411545f38c2e)) (q (w 0x1c9621387248ddb 0x157a3c9c3a708b9 0xf4c2094795896a 0x1e6625a84f68f2f) (w 0x1e6e27683250711 0xc5a393c4ed0e4d 0xbac323479d8852 0x1e8618e83808f3f)))))) (q (q (q (q (q (w 0x236349808d0e79 0xb1212fc1bf04bd 0x7cc34142c58376 0x1e8e1f083168e7b) (w 0x15342aa828b0a79 0x1e76213879c8f4b 0x96e12e81bb04b5 0x153212ec17708bd)) (q (w 0xb023d3c4870a42 0x80412047a98502 0xe840a342418616 0xe8637684f6828f) (w 0x1eae27183a70701 0x16062c086130abd 0x158c3d6c28f0a7d 0xfd41f0845e8f5f))) (q (q (w 0x1ece1d983168f63 0xaca3dac07702fd 0xd9422f47b784e2 0x9c417147b988c2) (w 0x1dc0d2817e8f77 0x112c18a844c8f7b 0x11361cc84588897 0x18223dfc0510711)) (q (w 0xf4c1fa46098bc2 0x1f0e1f385188f83 0xe023e2c1a301c1 0x15423e3c4e90696) (w 0x1d1a3e4c54d03d6 0xd7c207474789ce 0x9c428f47cb8826 0x185e30b858c8f9b)))) (q (q (q (w 0x1f3e19a83310905 0xb323e8c4690a31 0x8842b247d38e42 0x103402883568fab) (w 0x145429d47d7881e 0x6ac1df47d9850a 0xc54189845d08be 0x1f761b584da8fb7)) (q (w 0x160620185810b99 0x114a2e6c3ef07d9 0x1f7e1c883770e96 0x140a3f0c4b5093d) (w 0x185c2e747e38916 0x47c20386d90b9f 0xeb61d687b28c2f 0x1ece19f8117080d))) (q (q (w 0x140c27e821d0fb9 0x1b7e36f84588fcb 0xc042b747e782da 0x186c0c486348fd3) (w 0x2bc00880368fd7 0xc941fc40118166 0x1fbe20b84068fdb 0x1fc602880490709)) (q (w 0x6023f9c1e90069 0x18242ef47f58342 0x1826138851a8bbf 0x11fa3fbc39109e9) (w 0x199a3fcc1c9091e 0x16e418746678a86 0x9dc00482048b73 0xfc401083f48ff7))))) (q (q (q (q (w 0x1ffe17582ca8ffb 0xfd42b782a50ccd 0x14b4336851f09ce 0x1552333c4690a32) (w 0x1c7422b466d8572 0x200e1b3845c9003 0x201e18b880586d6 0x124c23f81df0aa9)) (q (w 0xa6614c851a9013 0x202e29782670a35 0x203627a85730ab1 0x74a2a5c54b0a92) (w 0x1b94242480f8652 0x122c2a646e588fa 0x204e29585649023 0xb3a3dbc3010f6d))) (q (q (w 0xac0554815823e 0x206608f8406902f 0x14fa187c5b7061d 0x16de28c851f050a) (w 0x206e1bb874b08ad 0xe4c0c8881d80de 0x1c4e3898458903f 0x104a2e9c5e10ba5)) (q (w 0x34c1f645e1827e 0x12ac029835487db 0xd7422e4821895a 0xfc2411c31706be) (w 0x16a42ae4825864a 0x20a624584fc904f 0x15b40be80490301 0x20b6037816c9057)))) (q (q (q (w 0x1d4e037875302d9 0x1d723d7c3e70f5d 0x13c43ad482f81c6 0x90604282408eb7) (w 0xa3edc43b0fb5 0x15d400145778aee 0x15d62ca81b88007 0x161a0dcc5970371)) (q (w 0x183c2dd45878c0e 0x6e630881b88b2b 0xa2cbc60d0bc9 0x17fc2f640038c1a) (w 0x172e2eb85ca8b77 0x15da187c5d7061d 0xf8c3ec45778b66 0x175e181875a8b67))) (q (q (w 0x1812120c4eb0481 0xd7c22e45e5809e 0x17fe3a685c08bdb 0x1bfa302c1190ffd) (w 0x13c1044607853a 0xb7410a82088c1b 0x24063860f85c6 0xb2616484a28c23)) (q (w 0x1f0a3adc5cf02d9 0xf8c28f47c387c2 0x1d440b647d98a36 0x15ba418c37b0fff) (w 0x1341ac483389c2 0x136a41ac3870702 0x20de27e8503043a 0x136241cc5cf0811))))))) (q (q (q (q (q (q (w 0x101a41dc5690442 0x107408c855f0e46 0x14b4408483d85d6 0x210620e87b2907f) (w 0x822421c57b09ed 0x1ffc1bb48458096 0x211e03783950fff 0x122c3f24849831a)) (q (w 0x21361e9840c9097 0x3f4005484f86ba 0x3bc1fa485181ea 0x10a4427845c90a7) (w 0x21561eb83f8909f 0x101242bc32907f1 0xcfc2c048598e46 0x21642ae4581896a))) (q (q (w 0xdea42cc2eb0232 0x85c26e485b8b86 0x217e06c83f690bb 0x2082430c01b0015) (w 0xc2441948638982 0x12ec18785fc90cb 0x17f6026800a8977 0x2a433c07d0301)) (q (w 0x107442c4869817e 0x1de609c877890b3 0x13d2435c6150ab5 0x13a42b7486d896a) (w 0x21c6273856e90df 0x143c28388270c09 0xa1c0e04507883a 0x209e41d85648a1f)))) (q (q (q (w 0x14242ad483b8a6e 0x21ce147856a8ab7 0xfe243ac28f0a75 0x21d42b5401d803a) (w 0xf1c1f848758aca 0x12aa43bc4030632 0xcfc201487986be 0x21f607483f490f7)) (q (w 0x21fe2218445062d 0xfb2440c3c70805 0x1b52441c531079a 0x30c1ed46d590ee) (w 0x11f243bc3f707e2 0x221619084e1091a 0xfda443c32108f9 0xc841fb488981de))) (q (q (w 0x223623488849117 0xfd2447c0e907ed 0x7442424891879a 0x139c36e48938652) (w 0x225623485b68dbb 0x12aa387c3090e1d 0x2266273889788d2 0x120a44dc3cd0a31)) (q (w 0x14c444d489d8392 0x99c299851a9137 0x2286061800a913f 0x228e26183450955) (w 0x10441ea812f0015 0x137c38248a5881a 0x215e07e88568e0b 0xfc22f7c5790bdd))))) (q (q (q (q (w 0x199c44a48a78642 0xfd415484828ccf 0x22a62708321091a 0x22ae138830105c5) (w 0x1042456c1d10565 0xccc23f48af86a2 0xbcc10448b1890a 0xd7c41048b385c6)) (q (w 0xfda44bc469112e 0x1c640b548b58652 0x22e609682de916f 0x32430848bb8406) (w 0xc4c19888768c23 0xc4c1908876917b 0x23061e988a6917f 0xc44270848d106d))) (q (q (w 0x231613882aa9187 0x2ec06b48c78602 0xdda05dc10f0222 0x10c418b48c98ea2) (w 0xdac42e48cb886a 0x22d242ec4ab0962 0xc242b748cd81f2 0x234619183f6919f)) (q (w 0x234e1bb85bf09ed 0xbac22b870d0abd 0x13342b2470d884a 0x11fc407847c899b) (w 0xac4140827a901f 0x3dc0e888d58566 0x236645a800a91af 0x203a425c4e11095)))) (q (q (q (w 0x11fc4048555053e 0x130c255429f8ada 0x125e24b831691b7 0x22d2443c491110d) (w 0x13c00548dd81fa 0x23861f387a491bf 0x15aa471c48b1022 0x103a3b1c4c90ec6)) (q (w 0xa8c0e948e58256 0xfdc240801f03be 0x122c14f88328903 0x14e415a854e91cf) (w 0xc84240855491d3 0x1324179856a91d7 0xc4c19a87a491db 0x23c613782b291df))) (q (q (w 0x15ec2ac87a709e9 0x1e9e2ed86150bba 0x15aa479c28f0a79 0x19b247ac4c905f2) (w 0xc408748f78926 0x23ee38f840491f3 0x23f617b82f90381 0x1b5247fc4d30ad5)) (q (w 0xf6428f46d58e36 0x240e248854c9203 0x1b562ec87490da9 0x24161b583610819) (w 0xb72483c365062d 0x21b2484c2710602 0x9ac28e490b8722 0x139c443490d8a5e)))))) (q (q (q (q (q (w 0xa7c438488788d2 0x14ac481490f88d2 0x13b4192847c9207 0xc9c37383f69223) (w 0x244e03d83888dcf 0xc5a48ac07b0015 0x17f41c3483b9076 0x245e19287270dce)) (q (w 0x104248cc5df09ed 0x30c1fb491b9196 0x245e4128325122e 0xe1248ec11f02e1) (w 0xd3c258891f8096 0xd0446d492189d2 0x13b448b48db89d2 0x33e06780ca922f))) (q (q (w 0xc3e187860b0a51 0xc3a294c38b122d 0xfd213fc27f07be 0x1462187c3d701ea) (w 0x1562305c3cd0a5a 0x1df213fc55f04fe 0xe8c3d0439d873a 0x1df61eb83f48747)) (q (w 0x140a3d0c48b121d 0x1440bf490f83c6 0x101c2e781709247 0xd7c3d14925823e) (w 0x13d42ef8458924f 0x24ae00c88b49253 0x20921ecc3d911c9 0x239619283f70186)))) (q (q (q (w 0x1fb606380bf0fd9 0x24b624982bf0aa9 0x74a497c92b0015 0x177c27c493183ba) (w 0x24d60a384609267 0x5f249bc6f705b9 0xb3249cc30901e2 0x102c1f8471f8e3e)) (q (w 0x24f629c85509277 0x24661cc89190899 0x228249fc48709f1 0x150433f48a1803e) (w 0xc9e19383f68cff 0x12c24a0c1ff05c5 0xbac2af494388d2 0x46c08e8576928b))) (q (q (w 0x10fc21d8316928f 0x252e18288329293 0x8ce00d82331261 0xe224a6c07f047d) (w 0xa0c2b4494f8112 0x254e0e3847e92a3 0x11544aac71d0805 0x1d2e3a5837692af)) (q (w 0x5924acc27505b9 0x424adc161017a 0x4605981ed0672 0x9ae135852f0a35) (w 0xb6a4aec1c70475 0x18624afc2df018a 0x45c0b649618232 0x25960cb864092c7))))) (q (q (q (q (w 0xbac30c85a90f29 0x259e219840e8b53 0x15324b4c1c30459 0x22841fb48e191c2) (w 0x64005496b87e2 0x1bb24b7c0c112db 0xef2376c79903e6 0x4d40c1497186ba)) (q (w 0xa0c17f497381e6 0x30400542ff8432 0x10441f0890692eb 0xa1413b49778826) (w 0x25ee28f851912f3 0x147a4bec3d30a3d 0x25fe1e98519050a 0xf4c4bf82770a3d))) (q (q (w 0x12140f081d292ff 0x260e190898188fa 0x5f24c2c36b09b9 0xc94242498781e6) (w 0x262e19083169313 0x11224c6c3251301 0x263e2b4856706d6 0x169a4c8c2490c45)) (q (w 0xc941fb45a78612 0x265619284829327 0x8b24cbc33307ed 0x158c479499980e2) (w 0x266e11084dc91e7 0x11fa459c8b305b9 0x10ec0a3499d8916 0xbcc2b3499f88c2)))) (q (q (q (w 0x1bfc14081c10992 0x146406485510f92 0x12c24d0c52b0a36 0x187a4d1c4ad06c2) (w 0x189a4d2c07100ea 0x26964d2865900da 0x24a24d3c39509f1 0x1d2c22c49298722)) (q (w 0x644312474b8722 0x11524d4c6970cae 0x131425649ab884a 0x182c18b49ad89be) (w 0x70437f81f91346 0x3243e485510502 0x1534248851b0a32 0x26be1c883768c17))) (q (q (w 0x13d44d8c3910d25 0x26d6273860a9367 0x268c256899b05bd 0x26de19a85529337) (w 0x26e634980750cad 0xdda4ddc4ef0479 0x12443049bd8bfe 0xb7a430c23d0476)) (q (w 0x257c43049bf826e 0x21860e081f505be 0x2a2dfc5bf06ed 0xd9c26d49c18116) (w 0x271627f85031387 0xb0a042c0851381 0xb0e0ef82810536 0x11fa4e0c4690909)))))))) (q (q (q (q (q (q (q (w 0xa1c16d49c788d2 0x78c0ef823a9393 0x27360d088669397 0xb7a017c02f0215) (w 0x27223c7c1f50f1e 0xe6435442818502 0x106432849c98726 0x1cec34449cf882e)) (q (w 0x274e0d1818093a3 0x140a4eac3d30291 0x1d241bb49d7875a 0x276e26084fe93b3) (w 0x17a62bc85e908cd 0xdda1bac33f06e9 0x48c4c349dd867e 0x261e099898693bf))) (q (q (w 0x22e07c808b0305 0x2c1ea876f12e5 0x7fc0fe813b0116 0xc6442d85d08117) (w 0x72c159476f8806 0x216e23a854c8397 0x1f603b807d0015 0x120a4b9c13b05bd)) (q (w 0x2540c149e189ce 0x1ae24f2c97513c7 0x273e4e78649084a 0x4dc0bf804b05bd) (w 0x117c3dc844e93cf 0x5fc4b782dc93d3 0x27ae295856692df 0x1e5a4b7c9e712dd)))) (q (q (q (w 0xdac26c49e7809a 0xc44189844e93db 0x1d864e7876093df 0x273e2b389ed0ad1) (w 0x27b61fa87fd01fd 0xebe1d783b5062d 0x6ec0df830310c1 0x2186110821d09d6)) (q (w 0x27c61a8812f0821 0xf061e083110785 0xb721e1c3150779 0xe4422b49f3809e) (w 0x27de3e1845c93eb 0x42a4fcc2570381 0xeb446149fb8066 0x21cc37448c38626))) (q (q (w 0x138427f48738982 0x46447d44ff8916 0x506028814091f7 0x140a4fec5450ca5) (w 0xeb422e49ff89c2 0x280e19f84069403 0x15a2502c3b7062d 0xa6430542f785ee)) (q (w 0x128214cc4690ada 0x105c32d44a183e6 0x281e1eb800a8c17 0x262a504c2730015) (w 0x147a505c4e71346 0x124418b4a0d87ae 0x2846028814a941f 0x15ba154c2a907ed))))) (q (q (q (q (w 0xcd424d4a1389da 0x1454064827a942b 0x12c11d427b850a 0x285e275856e8477) (w 0x8fa50cc3370069 0xee44d2423b8476 0xa944bc43a7874e 0xf341fa85190182)) (q (w 0x1cec2d342a58fb2 0x286e24c89c492f3 0x28761f883330aa9 0x44250fc42d08bd) (w 0xe4422c4a2181a2 0x23ce1f388f29447 0x19a2451c4df1145 0x13844144a25860e))) (q (q (w 0x25ce18289729053 0x25724c3c305130d 0xc2c045495d89de 0x273607289cc8117) (w 0x23c24edc4df13b5 0x13b44c448f18602 0x72e07e81ca9313 0x235a3c7c3030f1d)) (q (w 0x13b44c648d7800e 0x286e0dd8a1a931b 0x25e04b80050131 0x72a04cc4e30745) (w 0x110c44141cb860e 0x141e17585068747 0x1362441c4e7112d 0x14fc28d44d9842e)))) (q (q (q (w 0x6400e48978fb2 0x13bc1838758803b 0x20f619f883c8eb3 0x289e2ed86150f29) (w 0x191a514c1231271 0x22c424d4a2b832a 0xefc22e4a2d88fe 0x28be189831507c2)) (q (w 0x812518c0e702f9 0x81625684ab00a6 0x1222519c06b0141 0x11e428d45ef8bde) (w 0x18ac1ca86a4946b 0x23c044800a946f 0x12b44d184dc811f 0x102619f84089473))) (q (q (w 0xfd2252c33f0949 0xcfc4644a3b87c6 0xda0b4c1691193 0x2fc16e4a3d8672) (w 0x2906267856a947f 0x702521c1c91189 0xf8c29e4a4584ca 0xb7c0288142948f)) (q (w 0x13c42b74a4992be 0x29361e987fc9497 0x15da513ca2713e9 0x4c420840dd81ba) (w 0x214e1e38852949f 0x12ba2f0c3510bc1 0x15cc3cc4985930a 0xbc452245738f2a)))))) (q (q (q (q (q (w 0x12ba528c2e305be 0x9c416d4a5389ce 0x1e9e3d389f494ab 0x9c4462801f0559) (w 0x295e1ca8798918b 0x14f252cc3350aa9 0x15ca29ec27104ca 0x92430f4a5b872a)) (q (w 0x297e07a82ac94bb 0xab415881c91489 0xa044e581c094c3 0xae40e042818606) (w 0xbbc16e49cb856a 0x13c029879694c7 0x299e160855094cb 0x19223eac7d50ad1))) (q (q (w 0x5b43798649822a 0x29ae245880e94d3 0x19223c5c1f30f15 0xcfc30b4649823e) (w 0x1e1626f87848c2f 0x186a536c7a30ff9 0x19020cac197032a 0x18aa537c119023e)) (q (w 0xdda538c18d031e 0x11fa2e2c22b0b8a 0xccc3684a7389c2 0x29d619886d08667) (w 0xc5c3e1846f0da1 0xf4c20787cb0666 0x27d403a86e08667 0x29e603a837a94ef)))) (q (q (q (w 0x137253dc97507e9 0x7642444a7d86de 0x29fe076800a83b3 0x1415e82b501fd) (w 0x1d448e4a818012 0x2a16369869a9507 0x962543c1e304b1 0x2a2605780ab03ca)) (q (w 0x822545c2710a39 0xb12254c4ef0952 0x1c7c20342c5837e 0x88c10e80ae8e3f) (w 0x25be4b7817c951b 0x107e211841f0b71 0x148e29185270bd1 0xc5a293c05902b5))) (q (q (w 0x4b400545e99162 0x12f61ad84bc951f 0xc6a548c41708ad 0x1ed22bbc5770b7a) (w 0xd3445045bd824a 0x15c608e85709527 0xeba54ac3a908c1 0x2a5e230845f0876)) (q (w 0x5c254cc83f0759 0x2a4254dc2cd0e42 0xebc2304a918732 0x2a7e185872c953b) (w 0x2a8608f8417116d 0xb2a3d9c5cf0f65 0xebc23142cb822a 0x15a2552c5371547))))) (q (q (q (q (w 0xe2c4144aa78a56 0x2aae24885549553 0x268208dc11b0ae1 0x14c42f4457188d2) (w 0x8aa2f4c4e708d2 0xc1c39649a18dde 0x140c2688496955b 0xec450244978a02)) (q (w 0x17a224bc4970763 0xedc28144d1898e 0x14e44e745e9891a 0x2abe15d8aaa940b) (w 0x1bca006c00d0235 0x9cc4804ab180ea 0x1e4619f87909203 0x22e2559c1ad08bd))) (q (q (w 0x1b438348b983fa 0x2ade0228162956b 0x2ae6110821909fd 0x272431383910c5d) (w 0x18be1f3853c8c4f 0x8f24e4c4930a9d 0x5ba0fac1f5049a 0xaf42a8423d80ea)) (q (w 0x210c2c745398a72 0x1a4c03886249087 0x27d42ef87f69577 0x2f41f580d68fef) (w 0xe4449989f4817b 0x2af619f87ee9267 0x18ce31984170c51 0x19921dec3650779)))) (q (q (q (w 0x150c318460b8c16 0x1adc2a18674957f 0x1b3c2a186809583 0x2b0e3d989628d9f) (w 0x115a562c5430c9d 0x122c2aa4ac7882a 0x2b2e2c989629593 0x2902566c2bb1591)) (q (w 0x2afc3104a4185f2 0x190e5628642959f 0x582562c8f70381 0x29145314ad180c2) (w 0xa140e04a638382 0x2b56031815c95a7 0x284217cc2f915a1 0x5724adc37112b6))) (q (q (w 0x1aaa508c43101a6 0xadc47c46ab8a82 0x278619489e091f3 0x4b4568c1290015) (w 0x2b6602c80aa95af 0x58256dc49110fd 0x1624090495b92b6 0x1542001c0b90006)) (q (w 0x1aa2090c2bd0a5e 0x4422c4c6a7096a 0xafc4e446a781a6 0xbf410f815c857f) (w 0x2b760c586469393 0x191a40ac1f31029 0x84c0e04adf8832 0x1752570c1e70427))))))) (q (q (q (q (q (q (w 0x45c4234acb9596 0x1c644b14ae3867e 0x64430e4ae58832 0x74c5164ae78316) (w 0x297652e866095d3 0x2bae34681f30d85 0x187a420cacb1081 0x19824b2cae712ca)) (q (w 0x195632a86650dda 0x1a3a4c8c9910d19 0xe82347c66f0a86 0x192a1d0c1ef0966) (w 0x63c31c4acb8312 0x19ec2a186c895cf 0x1b7e1c886de8d93 0x18ee31d83ff0d59))) (q (q (w 0x187249ec2b51279 0x6560ca86350332 0x1944357807512c5 0x18ec1c8863e8c6b) (w 0x18ee228845508ae 0x6460c881990c6d 0x64430f818f0c35 0x1abc2c4855e831f)) (q (w 0x5b42e78a028323 0x5841f480d48abf 0x643db461b82b6 0x258e27387e88c7f) (w 0xfe2576c35f00a9 0x47c35c43f988f6 0x44c0b1447b8d22 0x2bc61b2844695df)))) (q (q (q (w 0x1b4314811f0c45 0x1d2a311c16f02d6 0xd3c489474b80ea 0x22fc54987269227) (w 0x24443728a15104a 0x1ab2372ca2d064a 0xe4c4ec46ab8d56 0x80c25849d98bb2)) (q (w 0x2bce190885e9527 0x271229dca3b0a75 0x45c3434a3b891e 0x79c23f4af58c8a) (w 0x1bf4115447f8392 0x18741cc864c8dfb 0x1dc09c817e95ef 0x13541b38a8c95f3))) (q (q (w 0x1dc49144d589ae 0x3de07b88669247 0x2bee03e80fb0301 0x12404a87ed0015) (w 0x4d609a89388fdb 0x2a40578337006d 0x5f43f6818095fb 0x1c435647ed81f6)) (q (w 0x137c3f446ad8c62 0x28f60f68a3c95ff 0x2f253ec22314f9 0xc0452a40bd8522) (w 0x2a161138a8494ab 0x250a3fcc4e10ff1 0xc2446b494389ce 0x231618088c491af))))) (q (q (q (q (w 0x7d22f4c4e10bd1 0x6742de41f58606 0x3de18480f68b7b 0x298251fc0c1147d) (w 0x13bc1404a618602 0x25be182896e8503 0x2b8a528c30114a1 0x13a43c04ae38312)) (q (w 0x2bee1848afa8f03 0x125a535c4e114d5 0x62c572449784aa 0x2c061c9837695cb) (w 0x7021e1c3130785 0x9243164b03842e 0x2a582c1f315d6 0x63430e4b078b7a))) (q (q (w 0x18de3f586368c3b 0x187631b81870c39 0x2a3f5c3950dd9 0x13bc5164b0984de) (w 0x2b2c32e4b0b839a 0x4424b2c9650c56 0x12b250cc4611432 0x45c0b444ad89d6)) (q (w 0x217e18c885e82d3 0x1b92565c1ef0599 0x24444c4899303c2 0x9243f546e589da) (w 0xb2e17582ca8fd7 0x723d8c7b1075d 0x2756024800713aa 0x1244ea830f0015)))) (q (q (q (w 0x60607d817d0302 0x28a40be812511b1 0x229c18b48d981f6 0x60646c8180914f) (w 0x98c2cd80010389 0x83c13e81d70372 0x1bd440a82cd045e 0x16ac2d0800183e6)) (q (w 0x6e608f858d0b1e 0x18dc32081930c3d 0x1c7450141c58c3a 0x75e08c841913ea) (w 0x83e03a81b91561 0x1cda131c26f14bd 0x2b9c32b427d81ea 0x18760cc86248b37))) (q (q (w 0x38231bc19d1271 0x2043fa40e18342 0xacc06488d48103 0x236620b87948feb) (w 0x24e616f82f314c5 0x24e649c81f714c5 0x195c0c58ad70c8d 0x13a41c2418b8e76)) (q (w 0x18e24eac07b069e 0x2b7432b4a298c3a 0x298e1e6851c94bf 0xb8a56ec0f511e1) (w 0x2b7c34a4b0d84de 0x2c3e21b840e95bf 0x1a6434a84090d25 0x2c4601980aa8813)))))) (q (q (q (q (q (w 0x285a2ffc5ff06e9 0xfac0b14b13860e 0x2c560cd8a3082c7 0xe2248fc053123d) (w 0x13942b74b1789c6 0xc2458a4b19860e 0xa161428950962b 0x191a4a8c39d0701)) (q (w 0x147a58dc6a1084a 0x275258ec0c5018e 0x1f0c2234b1f8756 0x191c0cb86249643) (w 0x25cc02585a6832f 0x2c961808a129647 0x298a593c3470821 0x1341c34a638a62))) (q (q (w 0x28361398a0c9653 0x1032459c26f1165 0xf940854b2b868e 0x23be47783be965b) (w 0x1042593c139164d 0x2a597c347027e 0x214442a48e591ca 0x1e2242ac46b0016)) (q (w 0x2cac3eb478987aa 0x9c409b87349657 0x120a39ac30912f2 0x25e624683210552) (w 0x2cc63eb83510819 0x1fb61848afb0fd9 0x1d7c118801503a5 0x123428184830676)))) (q (q (q (w 0x8c6181886e802b 0x1f0c2db892710b9 0x16de03887ea8a07 0x1f5a3f5c0f910cd) (w 0x5ea42ec31507a2 0x3cc3be4867810e 0x39607285b08efb 0x22ba1f9c32307e5)) (q (w 0x102c22e41398272 0x16c64c586d08817 0x15443e487a90a35 0x29cc0ee8a1a8f53) (w 0x1cc2457ca6b0916 0x68c22f47318616 0x29ce4a4845e9437 0x35a599c46912f5))) (q (q (w 0x2cd6085810f0512 0xd4a2ffc5ff1405 0x7cc2e2435f86be 0x12d441e4b37867e) (w 0x1a5434c86930d42 0x1b1241ec69b0c8e 0x47c2024b398a86 0x2cf636c85cf1677)) (q (w 0x1f963f2848d1291 0xeb43f2445b88b6 0x16fc3cc47e58876 0xf0c57845bf872a) (w 0x1ab42a18620967f 0x17542d286f500e2 0x19e2356c33f0806 0x29c432e46799672))))) (q (q (q (q (w 0x17fa0c7c18f0c7a 0x94c31245ff823e 0x195c4b0882d0cd2 0x20f231eca6f0c8e) (w 0x29bc38f482d9292 0x61c32b4961867e 0x1c7a0c3c6470c72 0xcfc538c11905d6)) (q (w 0x206438e84529673 0xcfc34d86570722 0x171238ec6950d32 0xb245014b4180e2) (w 0xb262f8871b067e 0x2d0e41983090ce5 0x2d1641f83ad1095 0x67c38a4b439686))) (q (q (w 0x1f0c2274b479292 0x2d26441846906d6 0x190a5a1cb471686 0x19e419f81f314e2) (w 0x20cc184830b0cd2 0xc245604643882a 0x190e32184e10ade 0x1394538c30b0add)) (q (w 0x2d0c5a286429697 0x2d22321cb470d42 0x2582321c643168e 0x18f4280496183e6) (w 0x27a42278185100a 0xc1c3a0883f075a 0x15fc33484e50ade 0xbac2ea89610b26)))) (q (q (q (w 0x29bc34c86471406 0x1a5420a86430d26 0x206231ecb490d42 0xcfc32b86f30b9e) (w 0x1a4c34a89a50d32 0x19a40c281ab0b9f 0x1f941d684e508c2 0x25223f2c43b082a)) (q (w 0x18f432187e5111a 0x190e03b800a8c7b 0xdac26d8a6d151a 0xc4c22344db8a02) (w 0xa0c29347e58622 0x1474005817904ee 0xf841f483e707ea 0x136c1b2844714da))) (q (q (w 0xc243be87e50896 0x276422b43e98ade 0x204226dc39300e2 0x20660e085278a5e) (w 0x6741f4825704aa 0x2bec3a084e10896 0x136c312819d04ab 0x19a43be844b082a)) (q (w 0xcfc34b82c71696 0x22021f4c6950d32 0x18e42e0887d0e9a 0x1c603881991602) (w 0x61403882550c49 0x1a6434b833f07d2 0x10545a586690d2a 0x1a4c31e877d058e))))))))) (q (q (q (q (q (q (q (q (w 0x66c0928a3080e3 0xffc46e86390016 0x3ec1fa83c712ae 0xcfc34f86970e82) (w 0x1df459941998d2a 0x111c1b588828337 0x15bc184819b07c2 0x1c426f863d058e)) (q (w 0x2cfc425874080e3 0x26a42e7419b8c7a 0x19a458c819a84ab 0x105431e807104aa) (w 0x15642a4827e8337 0x139412985010966 0x19a41c5838d071e 0x184c558845708aa))) (q (q (w 0x175438d85930bb2 0x195c34c811f1406 0x105434a86930d2e 0x66c31e80710a0a) (w 0xacc03f8a0884ab 0x3bc0e6823f0476 0x125c4e2407f944a 0x1d0211fc48b107e)) (q (w 0x89c129823f00fe 0x249414b800080ff 0x1fc33489b9102a 0x47c2cd86990a0a) (w 0x169419f86970cae 0x47c50185d50afe 0x1a6403886930cae 0x66c270863d082a)))) (q (q (q (w 0x2c82000c69504aa 0x1c6441846906d6 0x2bc2000c63d0002 0x19b203fc84b107e) (w 0x4350419b8932 0x60618481808003 0x60411fc19f1079 0x95600082c70e82)) (q (w 0xfc421d843f1315 0x95612a865684ff 0x2c2a14bcaad0cd1 0x1194291866903aa) (w 0x127c3c8855905d2 0xf1c2fa86130b02 0x280c45385d10e36 0x10ec21f833f096a))) (q (q (w 0x20f434d869f0d32 0x95408f86930e82 0x75634a8001082a 0xfc43a4831906e9) (w 0x16043ca83c70c26 0x6140cc42558722 0xb1c3be83090302 0x6042a5871c8303)) (q (w 0x1a643a08391096a 0x1a4c34b869b0d3e 0x40ea844b082a 0x6661da84608303) (w 0x225a0eacb490301 0x22c41fb81bf054e 0x220c234832109ba 0x1d044a483e989ce))))) (q (q (q (q (w 0x40c081d5087e 0x15320c0c18100e2 0x75621d843f141e 0x44f78b491059) (w 0x11f42778480893f 0x124419085110aaa 0x10fc0ea8949114e 0x60424f81d58876)) (q (w 0x76c19785ee8903 0x18043cc84531216 0x12d416483910bb2 0x1a4c34d86990d2e) (w 0x1a6a164c2e705d2 0x1a4c12ac69904aa 0x120403882c90d2e 0x6042a38001082a))) (q (q (w 0x60606086068003 0x280a04bc09700a9 0x42164c7950e46 0x1462008c36506da) (w 0xfc4174c54d08de 0x12061f083e708a7 0x205a000c0010d29 0x4350449f9256)) (q (w 0x139654f86688003 0x29c2291c87b0cbd 0xcfc3f0454989d6 0xfdc19087288a97) (w 0x4230883302ee 0x5de0008439075a 0x156656086ad0cf1 0x19a41fb8a8501f6)))) (q (q (q (w 0x229c54f8321078e 0x15622e7c1a50d26 0x1a4c2728559950a 0x1bec1f880fb078e) (w 0x173c23083af0662 0x10e421e841502ee 0x520bbc0010e52 0x123419084830552)) (q (w 0xeb400ac83309c2 0x123600087290872 0x173e3518b3d0cb1 0x2b0433c86170e2d) (w 0x1a5459e86568bdf 0xc841e383f701b2 0x6640e24607914e 0x173a0ccc607030a))) (q (q (w 0xfdc06c80ef0bde 0x7164538321078e 0x17be1da81ad08c1 0x194111821f0acd) (w 0x8d411c851100aa 0x1cb43e7847d1142 0x1bec198833509de 0xf1c34985590cd2)) (q (w 0xcc437d83f101de 0x17bc0e2818508c2 0x5dc0a2848d0332 0x10e421e835f082a) (w 0x416384410e52 0x5de19186f080cb 0x66641983090e81 0x1a6432381d70d35)))))) (q (q (q (q (q (w 0x1a540e2c6930d2e 0x1df454f87ec843f 0x88e0c28741119a 0x87e0cc8065043e) (w 0xc841fb80fb0ce5 0x1b544fa423990fe 0x1b2433c8743067e 0xfdc190887e8873)) (q (w 0x105421c80fb08fb 0x2b02111c2390446 0x21fc19083f701f6 0x87c0cc80650446) (w 0x83c34c41998002 0x2c643348657043f 0x1a4c28287410526 0x19434a869714be))) (q (q (w 0x297c34b42238332 0x88c34a81c50473 0x25e20e2c19900ca 0x19cc419822389c2) (w 0x5443f448d90fe 0x25ec060851e802b 0x83c334455987ea 0x1aec32e85431632)) (q (w 0x148a2b3c6bf0e86 0x17642c9871b1562 0xf1c1c584570bc6 0x111420a88a7002a) (w 0x1d0458c86690886 0x71424685050ace 0x123600080650332 0xede43f83b70029)))) (q (q (q (w 0x166c3a080ef08f9 0x12341db89a888fb 0x7140cc80650002 0xc8415487ce876f) (w 0x2b0441984e1002a 0x71400083b710fe 0x21fc5798616802b 0x105435286bb0cba)) (q (w 0x173c579887e876f 0x2cec291448d882a 0x159e44583168a47 0x1c6c2ec863b01de) (w 0xedc24684390a46 0x111422188a7078e 0x1a5a1dbc4150002 0x19400083b708fa))) (q (q (w 0x1a5400a81c50332 0x334071810a802b 0xc5c184898280cb 0xdac44d856f0a92) (w 0x220c2738469119a 0xfdc06c8b3c8333 0x195c4538321078e 0x540cc8000838b)) (q (w 0x226c0e28316876f 0x1054441846906d6 0x541db81c58002 0xdac44d84488873) (w 0x4221c88308d2 0x70444f874288fb 0x132445886dd03c2 0x444184690642))))) (q (q (q (q (w 0x22c41548ac0891b 0x11a443885238642 0x10e4358872909ce 0x5221cc0150002) (w 0x10e621c845108fa 0x71443f85230add 0x71600084e708d2 0x71223ec0fd11a1)) (q (w 0x71600a8439076e 0x1ca419a83310db9 0x54000844308c2 0x12321dbc1c5030a) (w 0xedc220887f09ce 0x288221cc0150002 0x78416181c10066 0x146c4d4859b0dba))) (q (q (w 0xc8424284c90ac2 0x220c27384690332 0x21fc0ccc451030a 0x540e28439076e) (w 0x124439440158002 0xfda0e2c52b0a9a 0xb0e07d88cf08e6 0xfdc14380e90581)) (q (w 0x1d14531846f131e 0x153439982c30dfe 0xb0e3be852b0f92 0x2ab400880970015) (w 0xdb40d882c111ba 0x197c0eb86608023 0x22da04bcb3d0c82 0x189c04b865b0c92)))) (q (q (q (w 0x42408385cf0166 0x1d1423783f701b2 0x1c0400882bb0dfe 0xdb414382fb0432) (w 0xf84224898f06ca 0x122c22983c707ae 0x1ccc34b835f0f92 0x51420a852b0a9a)) (q (w 0x400a81c50586 0xb1c1618239058e 0x2b6c0008015038a 0x400a852b0a9a) (w 0x14ac14c88708023 0x4265148696812f 0x5439980970021 0x7c4c040018002))) (q (q (w 0x11a419088b107ee 0x1fa43a0401189ce 0x434184e1002b 0xb0e181872c812f) (w 0x1b1c33287b30c69 0xb221dbc6af0ca2 0x1a643238657022e 0xb261db86930d36)) (q (w 0xb2417289f314a9 0x2374138800b0e6a 0x542b68741061e 0xb0c33489e9030a) (w 0x112c20a80010d06 0x1fb407d88ac802b 0x25c00a42c9930e 0x1a0c5458740802b))))))) (q (q (q (q (q (q (w 0x400a83e107ce 0x7bc37e40159692 0x5600a8694812f 0x1a0a21cc44b168a) (w 0xe545a0448d8586 0x1a6434d8625067e 0x7bc3498523950a 0x5cc28f89e500aa)) (q (w 0xfc41fa847702ea 0x16022e7c56f119a 0x1cec34d85230b6a 0x1a4c1e383050d32) (w 0x1a8418288cd0b9e 0x173e39a800a8b6b 0x12340d285b50d05 0x16fe19f85be8b6b))) (q (q (w 0x1a6432b89b91081 0x16d41db86930c8e 0x420a848d0cd2 0xdb40c2843906be) (w 0x112c00a8481089e 0x5424089e90d2a 0x116a00acb490896 0xcfc26d43b789c2)) (q (w 0x112e1c9881c8873 0x113e27081bb1475 0x22d222dc8b9126d 0x24243a0448181da) (w 0x5440aa80010d06 0xede00a83b700fe 0x10ec21f88c3062d 0xf403580028877)))) (q (q (q (w 0x1c6c1bb84031406 0xe4c22b85d90e92 0x43414003867e 0x197c001861e807b) (w 0x112c19f86788007 0x1d0c3398003159e 0x10ec5a5814d082a 0xa02035c001002a)) (q (w 0x3bc00582c503fa 0x72c15988c701ea 0x1ac1818271039a 0x10ec59f884b007a) (w 0x73c4a6406b802a 0x2c1eb851c839b 0x71c4ae823b05a6 0xbb43d781c10606))) (q (q (w 0xc0c56b845b05e2 0x116c17887dd09fe 0x73612981cd15ae 0xf418184e100d6) (w 0x7344d4406b802a 0xf41818b4b00d6 0x1a5400a843b09c2 0x1a6421c862480d7)) (q (w 0x73e34b81cd8d26 0x5420a843b0cd2 0xf1c3b7423b80d6 0x1eda140c3f507ee) (w 0x2b42169c1d101fa 0x10e652a8909009e 0x290c12b81e90151 0xbc417181c1108a))))) (q (q (q (q (w 0x10e40a982ed02b2 0x1d04180827105a6 0x8ec03583b7002a 0x5421d807f007a) (w 0x7a43b441598d2a 0x1cd452181e31352 0xbc430782e30382 0xb4c21c815305da)) (q (w 0x1a0c3a0830104e2 0x1ac21d8159076e 0x10ec03f8001002a 0xc143b5406b802a) (w 0x17d42a5407f824e 0xcfc20186c90ba2 0x119433986cf0cf2 0x6420acc3c7082a))) (q (q (w 0x8ac2cf86150a46 0x7a43b48a85134a 0x7040f78a43150e 0xbc40aa866905c6) (w 0x10e409682e505da 0xc0416980fb10aa 0xc8428b83f702b2 0xb0c20a894904fe)) (q (w 0x18243d7843882b3 0x5640c8c74105a6 0x19a44d481ce82b3 0xb2454381e90ed2) (w 0x215446388ab0382 0x54c17682f102aa 0x1fa421c847708f2 0x1d04180827105a6)))) (q (q (q (w 0x1a0c0ac848d082a 0x54e000801500d6 0x6420aac3910d85 0x54000868302a6) (w 0x152c3b8879482a7 0x56636086bb0d7a 0x64628f87fd0ded 0xc0c45c8ad108b5)) (q (w 0x8ae000848c839f 0x24094820905c1 0x8ee0e0892d13da 0x4140718a8f02b5) (w 0x8ec0dd82c1020e 0xf9c289844706da 0x15bc18284530aaa 0xfc421c847708de))) (q (q (w 0x1a0c48683f50ffa 0x400a81d50456 0xcfc0aa423b82a6 0xfda0aac37b06f2) (w 0x154423781c11502 0xc140fb854d0f92 0x2b5c00582dd05c2 0x5b4001865c84ff)) (q (w 0x17544d489a50b26 0x44c0a884050156 0xb02001c14d082a 0x8243e48551037e) (w 0x4c349800305c2 0x233445a892b01da 0x9fc1698669000a 0x1444223836506da)))))) (q (q (q (q (q (w 0xf1c1eb83e10a2e 0x75411586830476 0x536000801502a6 0x56411dc2550d41) (w 0x56620a869308ca 0x9c44e581c90555 0xb940ac42558602 0x1ac00a81d5029a)) (q (w 0xb4c21c414d82a6 0xb7c0f7852282b3 0x49c182896f033a 0x14543d441278cd2) (w 0x70449689ed04ff 0xb7416f86f703ee 0xaae1358ad712b2 0x1a6a0c8ca070321))) (q (q (w 0x180434c86a11216 0x15403381550e92 0x2b5c0c881c103ee 0x260440484870632) (w 0x1a5c155856d053e 0x1a4c135836d024e 0xb72093c1d50d06 0x1214001856d04fe)) (q (w 0x25ac1e380ed0026 0x23343fe88b51256 0x19a409380050652 0x1a0c349836d06ca) (w 0xe341815903aa 0xc172823b0d2d 0xe20a81d50d26 0x111a06fc0df0479)))) (q (q (q (w 0x8ac0a687c30006 0x54000815303aa 0xe34a806b06be 0xfa4001406b80e2) (w 0x10fc4a4868f111a 0x1ac0008003002a 0xc0c50b800280d7 0x444a4412780d6)) (q (w 0x1ac00184df0fd2 0x140a0a6c015024e 0xc27384690022 0xc4b1814d024e) (w 0x46001807100d6 0x1ae1f083e71515 0x1c400881d50029 0x1f2453340038006))) (q (q (w 0x461f083e7121a 0x1b7434684870fed 0xc8444684b30332 0x21fc34284151106) (w 0x1a6200ac0030002 0x1182038c6471586 0x1972093c3b5034a 0x1aec35e862b15c6)) (q (w 0x1a520a6c6b10c96 0x1f220a9c195039a 0xbbc0e041558a56 0x444c7815505e6) (w 0x1d040e2852b007a 0xbcc0e040118006 0xaf422983e1131e 0x71400887330f92))))) (q (q (q (q (w 0xc3a0852b007a 0x44481887e8023 0x237a008c0030e82 0x1ca44848a5508fa) (w 0x56650686090f5e 0x1a5419f89bd0805 0xebc4d286930d32 0x7040f4833b0716)) (q (w 0x3bc16289cf05de 0xf1c28888c70cd2 0x11b418785cf07ee 0xb4c19088a708f2) (w 0x56427784e10e52 0x1ac0018415087a 0x56601e80110fd2 0x29520c8c4e10fd1))) (q (q (w 0x5320cac909009e 0x6c434980b302a6 0x231c0f181e9056e 0xbbc1798a350382) (w 0x2c33481950ac6 0x105455682d30b9e 0xd943f482710006 0x644035844906da)) (q (w 0x536008803d02b2 0x24506847710a9 0x443f4814d000e 0x5dc162414d807a) (w 0x72c46283170412 0xbd421c8a55032a 0x9c4035814d088a 0x1ae0088003007a)))) (q (q (q (w 0x11a427382a90909 0xc39488710642 0xc221801100d6 0x54344414d80d6) (w 0x1ac001814d0882 0x258c03540018002 0x702000c0110002 0x65417782f304aa)) (q (w 0x2a2c1eb82d30016 0x44000803d0a56 0x151436640018006 0x19fc33e40038a86) (w 0x67c32340038006 0x560c686248023 0x239201ec06f02dd 0x2392035c79b00f6))) (q (q (w 0x217c1bc414d9256 0x206185808082a7 0x2044564828b148d 0x66602c815c82b3) (w 0x16e20e5c42b1179 0xb020e6c3fb07fa 0x13bc33441d58516 0x90c0218afc8457)) (q (w 0x95612e856e8477 0x7041d684cf1051 0x23a4408819b0a6e 0x9fe07d899284d7) (w 0x5ba145c07b070d 0x3d43ae42ab82a6 0x2b403081b08583 0xc3e07e83268593)))))))) (q (q (q (q (q (q (q (w 0x9ea193c07506f1 0x154415882af0602 0xd7e08a816c84f7 0x5ba1b6c13114a1) (w 0x1b7c11e437b9342 0xede18082de876b 0x2c21f4c4e10fc5 0x14dc40840b18592)) (q (w 0x20a410e83e88593 0xff6220845e87f7 0x2b6221cc36714a5 0x4940ae443b80f6) (w 0x6f424d443f80b2 0x11161c887128887 0x1042225c3011165 0x1e40fa44538276))) (q (q (w 0x9bc05f82e280f3 0x116e0c6863883eb 0x105c34b841d0021 0x29e05383c48023) (w 0xb321e2c319064d 0x2a8a106c211041a 0xc2c04a4211834a 0x44c418446d82f6)) (q (w 0x11de2068967067a 0x121608f88390de5 0x170c22e838b06ed 0x5b42af858f082a) (w 0x4dc49c448d867e 0x140e185872e89b7 0x208226dc30909b5 0x2ea289c4ab06ba)))) (q (q (q (w 0x23fa291c7290066 0x1c54539456385e6 0x16e620b84548b6b 0x27fa2e7c33f103d) (w 0x3340ae45d1891e 0x1826237854c8c0f 0x9660de81bf04b1 0x7562a681d50aa9)) (q (w 0x115a309c41713e9 0x17bc39446178732 0x148c552461f9566 0x6b429c85510a6e) (w 0x106620c84068a47 0x16d229cc1bf1409 0x8cc1c345b58352 0x18d604183868467))) (q (q (w 0xb7616e860d05b5 0x117a306c1151535 0x2c144c8463b8f3a 0x21d231ec22d045e) (w 0x10441e5835706c2 0x10621abc42b0eda 0xecc3ce44198232 0x11642c385dc8767)) (q (w 0x504207409f813e 0x1f043d24141881a 0xc1c3954587932e 0x192e27787e8860f) (w 0x196e35a811f0d19 0x5b2336cae70d2d 0x19e603683991086 0x1db22ccc0bf0b31))))) (q (q (q (q (w 0x1846004813d0c22 0x56a33ec1a713f5 0x80c4df467f8252 0x93c0e04685860a) (w 0x2ac0a881b08d1b 0x87410d83b70ad6 0x99417980b10426 0x54624985548163)) (q (w 0x84e2cd866d0cb9 0x158a10dc0fd1611 0xd7421c443d887a 0x158e270899c8873) (w 0x29422cdc29d1591 0x58c29e466d825a 0xf8c1ed41638c5e 0x192e32586688a7b))) (q (q (w 0x148c2a880bd1431 0x1449c812d030e 0xc040c280fb0436 0x7b405d40bd853a) (w 0x61c2a885370aaa 0xdbc26c40bb830a 0x4b42b58161076e 0x2f405d88bb0882)) (q (w 0x3ec2cd821b04ca 0x2ee14e8301030a 0x17c02c88ef08c5 0x2f6096894902c2) (w 0x124405e80ef030d 0x86c13880bb0aaa 0xa740c2859b01f6 0x2ec07782128177)))) (q (q (q (w 0x23dc49c40bb81f6 0xdbe180812d017b 0x283c13284d31589 0xa742aa85510a6e) (w 0x157c35a43b78ad6 0x1ac2269c6610d86 0x24cc32e86bb0abe 0x24cc32e44d389a6)) (q (w 0x134e26980750cc2 0x9940e08a3d0161 0x704112825b01de 0x10c224836511ee) (w 0x1416f8049027e 0x15442b085550a6e 0x192c113836f076e 0x3ec132829d0b36))) (q (q (w 0x2f2058c3010436 0x86c18080b105b2 0x2f60fb82248163 0x5420b1c1630aa1) (w 0x15ec4d94151853a 0x1a940b585890b1e 0x89632c86a90d5e 0x2f40d884d51509)) (q (w 0x1d8411284d30486 0x44c024813f0086 0x36418080ef05be 0x2f62aa81f7090e) (w 0x2f4096805d02c5 0x86c13281510382 0x192c14e80fb0b36 0xc0443880b10176)))))) (q (q (q (q (q (w 0x2f61c5845c8163 0x11741f8838b0789 0x36411e858f0b86 0x195c2a88a470d26) (w 0x154431780bb0c96 0x9c413280fb0162 0x200c26c40bb853a 0x2ec2b5859b0406)) (q (w 0x201a0a8c21b0162 0xb7c09f853d143a 0x15a42b5853702a2 0x86c137830104e2) (w 0x54605d80b1053a 0x2ec0a88aab0e51 0x1542058c29d0162 0x24e452340bb91e6))) (q (q (w 0xc0420788f70aa2 0x58e29e855082a3 0x15540b1847307e1 0x2ec0a883010ade) (w 0x99410d80b105aa 0x2c614e827104de 0x197205dc18508bd 0x1d4453c41518c16)) (q (w 0x4b40cc421b847a 0x8960c282391352 0x96e3138a370d79 0x26243cd834f08d5) (w 0x2c659280b084cb 0x1ffa16ac1ff0959 0x105c2e742d9867e 0x1a8425a869886df)))) (q (q (q (w 0x69457d43b789ea 0x1a4c1b78696878b 0x47c0dc816c86df 0x138441f849688e7) (w 0x134e54c83fa895b 0x7021bcc39506f1 0x1b8226cc1df0eee 0xaec2aa44f580ce)) (q (w 0xe241ae83868a47 0x19ac383865c8abf 0x843db45618d7a 0x6c31f40238046) (w 0x7d410a8a3e8b13 0x85426c459b8602 0x2a10ac3010f76 0x1f322e7c301147e))) (q (q (w 0x7d4061859b0952 0x24220fac0090602 0x9c415682b3042a 0x11e458e42158602) (w 0xc040fa82b3042a 0x13b434941f584e2 0x4f422542ad8fd2 0x209c2d982e2827b)) (q (w 0x103c2088b2f00a6 0x4f223cc13f0856 0xf2c4b3413d8012 0x138c4a844a98626) (w 0x25f41e983f88b37 0x189e587823887f3 0x191c32b81890c49 0x18be2a2869c8313))))) (q (q (q (q (w 0x2502131c30104c5 0x13c4281463f8606 0x192e27389c68a07 0x2c9a32cc4f1129d) (w 0x48c31b46a38852 0x10fe0ce843e8c6f 0x254a2e7c1950b9d 0xc0449c46a589de)) (q (w 0x1ab63ab8b2a8d53 0x1cd235ec7571661 0xb1c58246bf800a 0x1b3620e8b388d83) (w 0xb52225c0090895 0x4dc59142d590c2 0x19e612486788dab 0x22ba36fc4df10c5))) (q (q (w 0x12b44e146e189c2 0x25aa256c4ff07d2 0x26344c48325000a 0x1bfe025892e8de3) (w 0x120a380c51107e1 0x1f4a389c48f0ebe 0x266238ac35f022a 0x1c3238ec62b0cd6)) (q (w 0xd741a9470d896a 0x124026897686a7 0x6060c0851c8e47 0x1c2174c52d05d1) (w 0x1a5434b869315be 0x1cae3ad840480e3 0x144c2808ae109f9 0x59227ec9a30986)))) (q (q (q (w 0x5160a581450086 0x1a420b2c9c902bd 0x199436386b9041e 0x77422745018d5e) (w 0xbd40e7444f83a6 0x29a457a816c839f 0xf5c13a851e8d5f 0xcee19d83a484eb)) (q (w 0x8e20a5c0490295 0x1b7a1d2c18502c2 0x2a1437e46b989fa 0x88440946c7934a) (w 0xaf42a7472f954e 0x32e07180ca857b 0xbda2a7c3ff0c71 0x5140af42f78a66))) (q (q (w 0x1cd60ce80f6828b 0x1d162558b030961 0x105420b86e90d41 0x11f623e800a8ea3) (w 0x1a6a0cbc1970d2d 0x20243a247579362 0x202c4da475b88d2 0x21a4207475f8a5e)) (q (w 0xf4c3fe835107ea 0x1d7c3a2476b909a 0x11641c7841e8edf 0x2ca404c438f88aa) (w 0x266271831d073a 0x107e0ca820914a9 0x9ea22ac0cd0cfd 0xaec1fb83f508ea))))))) (q (q (q (q (q (q (w 0x151433a427b81de 0x1ca421588be88b3 0x43c144810a88eb 0x45c53786448513) (w 0xdc2322c6490d0e 0x14f41fa4649809a 0xb6c058895f0faa 0xc04179856b042e)) (q (w 0x4fc23e883a8163 0x133c476843d0162 0x15ac10b82df12be 0x1f5a058c30105e6) (w 0x16cc476843d164a 0xbcc2b5821705b6 0x10f63ea80b10602 0x1b14327807502d1))) (q (q (w 0x1aac2a086630d6e 0x19b427786690d3a 0x3640b9885106fe 0x10f429d856f07e2) (w 0x117422f838b030a 0x6ec0df80b10b66 0xb7c16d88ed0faa 0xc04179856b042e)) (q (w 0x3ac4e940b188ea 0x110421582c50286 0x15ac4f588c50b12 0x24240fa82170016) (w 0x2c43f48a55032a 0x2392058c30105e6 0x1b9c3938387009a 0x18945428a5681d7)))) (q (q (q (w 0x1e5c00041438d36 0x6562b6889c82e7 0x7d627f836707d1 0xe642ec89ab0d95) (w 0x4541af87e70b16 0x160a10bc65700da 0x15c116816f001a 0x1f9c2d285930076)) (q (w 0x178c25c84b7013e 0x1134124891900da 0x193457b86410ca2 0x2744b28697042e) (w 0xe5c19684ba801b 0x157422b81f107be 0x18641668617128a 0x16ac08a82eb084a))) (q (q (w 0x162c2ec858d0c2a 0x12f201dc06d06be 0x1bd41068421065e 0x92433c861709f2) (w 0x176401d86cb0732 0x162c2d5857b0b42 0x4541af858d0b1e 0x34323865700da)) (q (w 0x3604e89650d2e 0x2a9c39981550a1d 0xf3453d87d88077 0x27645184fc80af) (w 0x136204fc5450ce1 0x142c25241f183f2 0xcfc3a685f30806 0x8bc00886930b3e))))) (q (q (q (q (w 0x1a6422586a111ca 0x70c11b866903e2 0x12c005826315ba 0x24ac033817d03de) (w 0x60e1828183013e 0xb8a106c3051619 0x150434f42178536 0x460088280846f)) (q (w 0xb1634c8695067e 0x2b2434d8a8514b5 0x105417285410d3e 0x85c16284530daa) (w 0x5f40dd86a90d42 0x85434e8067060a 0x2c026869901f6 0x214334808d0036))) (q (q (w 0x169c106807d0c4a 0xb8c14d8a60810b 0x214106c30501f6 0x85e15c8236810b) (w 0xb1400586a109b6 0x1a7403380fb1256 0x280423c429b811a 0xadc0db842b06ae)) (q (w 0x12a41798a450572 0xade16386a10e16 0xaec0db85870f39 0x13422985410d3e) (w 0xfd449583cb0016 0xadc2ab821706da 0x1f41b9829b12e6 0x23c415982b1011a)))) (q (q (q (w 0xc140be85a7010a 0x21607d82150d3a 0x884529892b0bf9 0x6de52281f905be) (w 0xc1407d82170561 0xacc10a869d036e 0x169c07d88f1060a 0x1a141108a52836f)) (q (w 0x169c025804d041a 0x7c417141f9836e 0x7e4005826304de 0x169c18281b70036) (w 0x183c13786fe8037 0x12c0c186950116 0x85434e801b010a 0x6e18280fb0b4e))) (q (q (w 0x2702042c7750f81 0x279c042408b89ce 0x761e9801d0ef2 0xea042c5ef0f39) (w 0x21e436f403b8e5e 0x12c20c1c4df0982 0x116a0dbc4ab0742 0x19620f8c6250b6a)) (q (w 0x239419281f9869e 0x1a542398698841b 0x3541468160842f 0xc5a06ac00900b2) (w 0x98e52c855107d6 0xbea137c0190ef5 0x118214dc5690faa 0x6240c282b18f62)))))) (q (q (q (q (q (w 0x61c07782b38472 0x16c48f8054856f 0x16e03d87f10686 0x192a15cc5ef0c75) (w 0x6f412f42c5890e 0xce40f6849a84bf 0xb5616a8a3885bf 0xcb6092807702f5)) (q (w 0x25ea19cc77d0015 0x1a721abc98107de 0x1a7219cc5450672 0x117412d437f8efa) (w 0x105c14043978716 0x4422f86968503 0x151434e84010002 0x1a82008c28106e6))) (q (q (w 0x42a2869d0076 0xdcc2a2869d0802 0x4639f80110503 0x92427c81d90459) (w 0x8b601d869c83b3 0x1b4c3cc88710d31 0xb1435d43a184ba 0x1c743cc84f90386)) (q (w 0x19a42a2869d0cd6 0xdcc27983970742 0x2c1208698858b 0x121c2aa81d503be) (w 0x26ea120c79909f2 0xe8625a84a303de 0x90c1d085490d31 0x3e422f81750482)))) (q (q (q (w 0xa4c18580f301d2 0xb142e085f30d2e 0x171c2d287490c02 0xdcc279839706ee) (w 0x76419784f882eb 0x1cc433486250492 0xf242e485bb0eea 0x44c1ee81850172)) (q (w 0x1fbc3ef89f50806 0x441408175082e 0x16943a685d90c02 0xddc2e385c10e92) (w 0x1cfc2a184f3072e 0x1a7420083730002 0x113c3e740118a8a 0xc5c01d88cd0f42))) (q (q (w 0x2e627083c306ce 0x1f2c408852d0b61 0xf4c3e0856f02f2 0xca4498417589c2) (w 0x5e636e864b1696 0xfa41d88b4b0171 0x2e60ba800109fe 0xc5c19887011109)) (q (w 0x7520bac4e1106e 0x122c408851110fa 0x1b820eccac903c6 0x5e40f181d90d1a) (w 0x122c3a785271592 0xfa41ce80b882f3 0x122c41f817913ae 0x151434e82930e7e))))) (q (q (q (q (w 0x221c0ba40b989c2 0x20fc408874f062e 0x20ca0bac48b03ea 0x78c0e0824f061a) (w 0xa4c0ba8ac90a4e 0x2e416385450d3a 0x8ca05cc5430d3e 0xc94488898909f6)) (q (w 0x157c18b417589c2 0x76608a88b682f3 0x14b41fa81810aa1 0x243c2aa41f5879a) (w 0x67419642338932 0x5e619281788483 0x5e2008c33f0021 0xfc2127c825079a))) (q (q (w 0x6042a942818c12 0xc5c17483f08303 0xfc42378558858b 0xcb42378274865b) (w 0x94519432d87e2 0x5ac034811a804b 0x6ac54b406982de 0x117c1d9846082d7)) (q (w 0x7fc27582d48357 0x9242ce861683ff 0xcf420a881a85ab 0x1032197c413081e) (w 0x162c19e85d9158e 0xcbc089816d0ffe 0xb2c390835e865f 0x6e39d801a8597)))) (q (q (q (w 0x8f21bbcb130cd1 0x195c4dc86951192 0x3ec532879b055a 0x1da405681850716) (w 0x14c022829701b2 0xe864198a84872f 0x195c4dc818d06f6 0xa8406c80fb0f36)) (q (w 0x14c1cb8625052e 0x7bc1038209108a 0x7a40dd8639044e 0x7240f5864b0d32) (w 0xe544ee4207852e 0x1384276869b0d26 0xfbc1e984830d2a 0x1a6a104c64b0d32))) (q (q (w 0x44c19f88490322 0x6e434188ab055a 0xa5c03685050526 0x1a0c1d086f4872f) (w 0x1a5435687af0b9e 0x170c104851d072e 0x1b40b7858f0b42 0x1a6406c8625031a)) (q (w 0x195c14b81c90c96 0x762104c00501f6 0x61c2f48a130eae 0x10dc21987030c8e) (w 0x173c29f86830aae 0x147420a87af07ce 0x36420083d30d5a 0x24720ecc0050cae)))))))))) (q (q (q (q (q (q (w 0xe2c0b441b98372 0x10c0568647030e 0x22ac1568049025a 0xa5c14981b90d06) (w 0x26520b4c6570a0a 0x5a434a439789da 0x26e4005820903b2 0x3ec1cb80fd01ea)) (q (w 0x7a43258699040e 0xa5c150829d03d6 0x7240de863901b2 0x191c175860c82d3) (w 0x230421988cb0d42 0x6e434a83d30d5a 0xa4c325869903e6 0x231c341850501b2))) (q (q (w 0x2c14b86570392 0x1a820ecc0fd01ea 0x1e1c20a86990b52 0x14432381411286) (w 0x29941e98113025e 0x7ae00586830666 0xe2c2688a7d0159 0xde419387d10c4a)) (q (w 0xc641f785c30d26 0x163c10287831312 0x5c427384690116 0x1a540dc811f0d32) (w 0xb7c24a869b03d6 0x3d400581d9091e 0xa5c113829301fa 0x1a0c0dd850501b2)))) (q (q (q (w 0x195c0e48169118e 0xe5c24a824e81eb 0x3d403389b909da 0x23dc07d81c9052e) (w 0x5a655c82fc81eb 0x1bd208cc1190c8d 0x2620dccabb150a 0xb0c33440998626)) (q (w 0x1af42cc800a83b3 0x816466800a83d7 0x1e7201dc1c50075 0x31c1fa41c594ea) (w 0x8260e28000840f 0xf603781530079 0xd9447781cb077d 0x22e045869c80df))) (q (q (w 0x18ba06ac0d5087d 0x7d418b41538002 0xc5c18e86348397 0x10c42d841f5873e) (w 0x25f434e429d886a 0xb7e215840e8543 0x1a72175c51f0d39 0x1c2434e43799106)) (q (w 0xece00088128743 0xade2a282b70ce1 0x2a5415c80011565 0x61415b82b98d3a) (w 0xade11c81870312 0x1f421dfc3fb1031 0x1a721e1c8950a6a 0x11a43af43dd8e8e))))) (q (q (q (q (w 0xf4e1e9869c87bf 0x1a72133c2670d39 0x14bc34e426d84da 0x104e299869c881b) (w 0x1a72210c51b0d39 0x147434e44258a32 0x10d6234869c8863 0x11aa21ec6f70d39)) (q (w 0x145c34e443f8a0a 0x113e288869c889b 0xf6a13cc50504f1 0x14ac34e43db8a0a) (w 0x116e298869c88a7 0x1a721e6c3cd0d39 0xf5c34e43d187a2 0x11a628a869c87af))) (q (q (w 0x1a72138c2710d39 0x9cc34e446b8a5a 0x11ce28285e484e7 0x1e9223ac7970d39) (w 0x204c34e44798a0a 0x12563db869c88fb 0x1a7224cc84f0d39 0x141443b44a9912a)) (q (w 0x12de41f869c8963 0x1a7225cc89b0d39 0xe8c34e44bb8dba 0x12f6333869c8747) (w 0x1a72260c7c30d39 0x141447144cf8fb2 0x1366443869c89a3 0x1a7226dc7a10d39)))) (q (q (q (w 0x141445f44eb9132 0x13f6368869c89df 0x22f2285c50511ad 0xf6434e450f8a0a) (w 0x14464bf869c87b3 0x1a7228ac50511a9 0x14144704517936a 0xa6614c869c8a33)) (q (w 0x1a7228dc9f70d39 0x293434e451d912e 0x149e463869c8a3f 0x1a72295c9eb0d39) (w 0x25ec34e42a5854a 0xcce199869c8a5b 0x1a72297ca750d39 0x202c34e45318f82))) (q (q (w 0x14d62b8869c8a67 0x1b9229dc9430d39 0x1f4434e453f8a0a 0x1566506869c8a93) (w 0x1a722aec9010d39 0x14143fa455f94c6 0x160e35f869c8ae3 0x1a72001c5050005)) (q (w 0xb4c34e40018002 0x161e42e869c85a7 0x1a722c4c84d0d39 0x14140ac45998b62) (w 0x16763a7869c82b3 0x1a722cfc505148d 0x12b434e45a98c96 0x58e2828162895b)))))) (q (q (q (w 0x1a72269c4d30d39 0xfe434e4215842a 0x996282826487f3 0x1a7229ec5050a79) (w 0xba434e40238046 0x16c6397869c85d3 0x1a720e7c1cf0d39 0x5cc34e45b38ed6)) (q (w 0x16d63ad869c82e7 0x1a7217bc2f70d39 0x107c34e45bb8ebe 0x5560aa869c883f) (w 0x1a7213ac2750d39 0xb1434e45c98ede 0xd5e1ab869c858b 0x1a720c0c1810d39))) (q (q (w 0x15c34e424f849e 0x173e448869c80af 0x1a7200ec01d0d39 0x3d434e432d865a) (w 0x7160e2869c81eb 0x1a7201dc03b0d39 0x141403742098412 0x72e0e5869c80df)) (q (w 0x1a7214ec29d0d39 0xefc34e43b38766 0x486090869c877f 0x1a721e1c3c30d39) (w 0x21455943df87be 0x10b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,121510666289266),(1,16644489331),(6,623994323613861535828511416337),(8,393708457991703149919779348494),(10,79167052046361),(13,102816619421830),(14,120407194722418),(17,896319142465953906),(18,673463562802440916150704545799),(23,7416311777694326096007),(29,139104932864114),(30,100955857835763100998164497),(43,1017930623036211314),(45,8781587041621451612299),(50,720662262310920328),(52,117578587760862821385158673),(53,113813010653318),(55,616566683415326498249984049267),(56,579423646275164631311231213582),(60,8781492448434943303819),(62,87420973490319),(63,102815008792729),(64,788217356233130129),(66,123709756219537),(69,129205905178738),(70,87420973473870),(71,113811198722191),(75,51683349887643250088689678),(76,132505044328587),(78,72846562340430664594727092),(79,1491059),(83,72543814259587258091184289),(88,1139534413333717165),(92,16173719607),(93,15101296673),(94,15101296721),(101,7748434236364347834515),(103,64383048328715367900954771),(106,4462655047742924050855373231497355),(110,15089576277628300705802),(111,86441110935733452277014553),(112,842260551761551505),(114,7637807818416556548231),(117,130855844044998),(122,6752301057431047430258),(123,824246703410520199),(132,123155504037921),(140,85768014356507),(141,1751932692720738310),(144,136901345615986),(147,123708548309137),(154,986388934446801043),(156,1058466873409265803),(158,76473192153242926384005267),(160,66499000698567076326113426),(161,111230030490288337657126959),(162,4462669911486872350414054800654482),(163,123709286916303),(165,8043618172539877081231),(166,13892706442),(168,9298167939323516395550),(169,121510666289207),(170,139104932405362),(172,1135044011469987955),(177,9187460449436949430387),(178,623988277582909994478114914452),(180,9298280541960665514164),(181,15100780689),(185,995408780903792754),(186,1085491768903254193),(187,13490135175),(188,1071973273439895694),(192,75264635327069211141005426),(193,76473450479738995382894798),(195,86871888822305),(196,86871888756769),(197,842258351462817825),(199,1008893188151312417),(200,16174768311),(202,1044943978020397225),(203,123155772473377),(204,66496823744058005491163275),(205,136905372393641),(213,132506252435616),(219,4827795385799323491411717003796494),(220,91282754745880578531745839),(226,1013431426891784306),(229,1121508470824583282),(230,1837521980254421017),(231,9334894770645156020338),(234,1121523862779265176),(235,279806791223248854758038175773),(236,1531950),(245,8117553796213009211526),(248,8892344039765488967711),(250,8781605056019894100113),(252,1058459725174530187),(255,9298240006267967332527),(258,10671505546),(259,10403102867),(260,1013431426220671090),(262,129206509232262),(263,2312459641490674747247342876098591),(264,1013430876665798801),(265,123155906756641),(266,842273745968218226),(267,4746623623568182123041362574303246),(269,23879015370789649801011222),(271,4746366125089425193444861618159647),(273,132504641593527),(274,67707963308071667656384545),(277,1957934),(278,139104932823154),(280,129206509330607),(281,1121528814340014249),(283,2031731),(284,123155906789409),(285,3407841001077535926276414782881841),(286,10551893420373096783894),(287,5111761502069540393553614192500795),(288,716158662482206859),(295,1071970524190589042),(298,1071980421137555607),(300,131953543487662),(301,1080987069696835665),(302,1013430875256512663),(303,131953543487632),(305,1121511219872071829),(306,932336391861395571),(307,100617462112370),(309,9335174030110970618039),(310,99517816004722),(311,1071971074416238727),(312,102816619585650),(313,100617327632498),(314,124257364500594),(316,819754100241612915),(317,136904835522713),(318,14698340499),(319,13893034143),(320,136905574080722),(322,139102986346675),(324,815239503753166984),(325,8781587041620981850251),(331,1499182),(332,9187577556221870678130),(333,9335151500564874297500),(334,121510732996722),(335,1121523865732243630),(336,124259512238194),(338,1017930626593407090),(340,108864470442151),(341,100955857835763100998164494),(342,12550856782),(344,123705796771985),(345,86871888805921),(347,10604478497),(348,1013397887357427826),(350,1121530463204581529),(351,136905573605529),(352,14295687315),(353,1532079),(354,1121511769628016754),(356,139104932995285),(357,37781108803955435071840270),(361,102816619225202),(362,279803768724034196522601160718),(364,264946674421302465400494309390),(366,70729171056983362579579052),(367,1139534415481421978),(372,1121513419298103410),(373,124258908258418),(379,1139531664151781490),(380,76472675437228434505547921),(383,1135011021960126620),(387,100617260753046),(391,13893034119),(403,12322785372643577421855),(406,1049454174113259634),(407,542281209391555010140188172302),(409,128107802738802),(412,87420436529207),(413,4787223137138765071650748412035208),(425,1053962173599563979),(427,4827773090788620563416145200201842),(431,10551803340134145040398),(438,8080516178031825715357),(439,67707446519986385519370257),(442,12322906976431257542726),(443,15772082222),(444,8707921670214006718578),(445,14508844018487257410486286),(447,10671513714),(455,123323420671523352985853984),(459,15570952358),(462,132505379938511),(463,116562259992721),(464,1139547609016713330),(465,1139527814250438770),(466,67707963312575267686416417),(467,8892344068353730928655),(470,132506252378321),(471,123709286916241),(472,132505379938449),(473,9335174027361251868786),(474,279803768576604364068803043350),(475,13577938674006771957840),(478,8265136755452319170704),(479,1121528812326420594),(480,1080987069898670224),(481,9298276035063912505458),(482,1013410532143808657),(486,14295916658),(488,120410819158130),(489,14698569842),(491,14161174642),(492,990912325082046578),(493,981901281160478835),(494,129758144053362),(495,136904969724018),(500,136905372598448),(502,9003002017000365203609),(505,115462211027079),(508,986386186137419890),(509,136905372598445),(510,139103321718941),(516,12766200861180406939674),(517,1013430326843277515),(518,136905640812658),(521,139104664068210),(524,12765583798203610259485),(527,70729097265501268822294642),(528,134155586650226),(530,134155586912370),(536,134154512908402),(537,139103053766856),(538,15772442738),(540,129206643695786),(541,62871780292669494613074056),(542,842271545871089778),(543,15705333875),(545,1117024664621220021),(546,34155733468823776454246414),(549,76473192009125538680750227),(550,124808731189362),(551,134705409843314),(553,139104933027954),(554,56826413324833400894414988),(556,119858982183002),(557,139104664330354),(564,134704335839346),(565,136905641074802),(566,4178649319810150665435567507980422),(569,8781713153402778771571),(570,120410080493682),(571,42041298039091981039655947453574930446),(572,1135044010866016371),(573,9298140900131283918875),(574,1139547610761887858),(575,1071980968410489001),(576,1253511),(578,27506087995559712257204238),(582,557105359801759038414996586510),(586,842273746773524594),(587,9187564047073665196177),(588,123709756645490),(591,7674566194725924208775),(592,13355929156955920621615),(594,13355924648408021327914),(596,9298276035064046960754),(598,76171514199766510232281202),(600,119860996128883),(603,136905372639346),(604,139103389261938),(605,129208187142258),(606,76171477279243570774949934),(608,124259646742642),(614,1139544862318362829),(615,124259109585010),(616,1135044011470069875),(617,1121528813467312242),(618,76171182140358783877128334),(620,136904969887858),(621,1121528814138409074),(626,1302574),(629,129758144315506),(631,14631379059),(634,1589849285690908694),(638,14698463346),(639,136905372827824),(640,343043510197258061073494111458073199894560),(641,932341891634380959),(643,4612203982417885093917),(645,837770146676269171),(647,119860794826867),(648,8338914711901907861618),(649,71939794188743398680830158),(650,57430839444740307093176435),(651,9187577556224219463794),(652,1135044010866090099),(653,1017937225139748978),(654,9298276030114096889970),(655,14697947250),(657,136904768413849),(659,842274297670320242),(660,1695825),(661,1139547610761625714),(662,8338874179505261527154),(663,120410550640754),(664,14698070130),(665,1121520564311597170),(666,1139547610694467698),(668,9335174029561348718773),(669,129206173646962),(670,1103501769634365555),(671,1117024664151515251),(676,134156190892146),(677,109412398870107956041179215),(679,83571004678233),(684,124257096065138),(685,14020088509201847386163),(686,1017933924591100018),(687,139102516559986),(688,326708294157513406181957256344753058005006),(689,136905372745894),(691,14228750486),(696,63777847585189845741518963),(697,37783101309053563100954672),(698,213308745809960),(699,324298207041503238),(700,224853617901608),(701,3481969),(702,3514655),(703,3547451),(704,309519165923766794971811274812),(705,842273746303672434),(707,8634067138824910782578),(708,120960977551474),(709,3383583),(712,7637807833260030681227),(713,3547423),(714,3187015),(715,3252579),(716,120410751991922),(717,1085484072322023622),(718,139104932921458),(719,1135041810433212531),(720,3481903),(722,3547439),(723,100615985512590),(724,129208186880114),(725,3416379),(728,1139547609687761010),(729,129207382007922),(730,9187550534624844611698),(731,37783101309046414865981457),(732,12987070831177367224352),(733,1121525514999603314),(734,855771350912082059),(735,309519165923762284772831928334),(737,3481935),(738,24181431311148993462222862),(740,75264413979659922675400818),(741,3318099),(742,9003002016999626956948),(743,14295416946),(744,132505111232681),(745,3514715),(747,932347939015483531),(751,3023201),(752,1058466323049701515),(758,123709018448075),(760,3383659),(761,3416427),(762,3481963),(766,111610229284998),(767,264946977058590268120166260767),(770,11585118278274758623261),(771,66496823744058005826723980),(773,9298140884736309698590),(776,70730241049206080897663123),(777,106390084321065885076414496),(778,3416445),(780,94905289007684416478355482),(781,465519862336850895076083253388),(782,79171347030041),(783,139103321661585),(785,708167595791243854139286085654),(787,76472823218374094898806817),(793,9298140877039728304144),(795,824246153520504977),(798,747788327911460538984306098190),(799,1058448728716075162),(801,716152614832693382),(802,8043618172539943247899),(804,71334740861516985543000203),(810,41875550106091177529371455989481717774),(812,932356186829086859),(813,8855419042361449373723),(825,136353267761230),(830,7416298266895443984529),(839,136351925583930),(849,1013430326440222859),(850,127558516859049),(851,7859141725703172726920),(852,9334894775043940892811),(854,1053963273782313099),(855,86446239720617418101612558),(860,626470506440742849764356898996),(864,72544182901655031775617067),(867,4868288383930469227183953877917722),(868,136355549462640),(870,37782879876059936313393181),(871,138555109589116),(875,1720391),(876,10551947470165694996502),(877,6420237140058287759494),(881,8855148803293056737310),(883,130855844044935),(884,1139544862318485724),(885,954876934080757899),(886,309519165923712734181814820878),(887,2482463),(888,124258706964654),(889,10551947470165694996494),(892,1135043461982617785),(893,14027399318),(894,14508844018487257410519054),(897,121504357154906),(898,1139543212648366288),(899,14508844000472858901004302),(902,309519165923789306921090285597),(903,824246703410593945),(904,3514721),(905,8892402614601816465577),(906,18136064199188913963900942),(907,136351656951838),(908,1292586425543950368),(909,3383643),(911,27808651491857247890653210),(913,986403230782185611),(914,1013431426891784399),(915,13960339658),(916,139103322218696),(917,27808651527870649867649038),(918,1556655),(920,788217906391629963),(922,824246153520488583),(923,14698070163),(924,932332543839166598),(925,102815008776326),(926,102261762416683),(927,2031671),(928,2031798),(929,136354475720800),(930,8781708649256550039720),(932,3383631),(933,279803768576604378913216659487),(934,3416411),(936,9003096604679584063579),(937,24181431293125797785845777),(938,589322330480304826479157575814),(939,131955220553809),(940,100617059385486),(942,14295416979),(944,1135030266030686301),(945,9335124487215729164461),(946,1135039063399211180),(947,1080987070167130256),(948,6494024117452704669832),(950,8634062630277010899082),(953,7674750867052342616200),(954,10671546506),(956,120407194820742),(959,1071985919098314891),(960,1058466322848465038),(961,1071985919098216587),(962,1139543212648317098),(964,120960977428627),(965,32644945066126123295170586),(966,139104060407989),(967,8781492448434943377550),(968,109411771653779054783848495),(969,132506252443855),(970,14020088508102268911676),(972,13577366650333239574576),(973,13893189774),(974,123709890977992),(975,85770296074299),(977,121510196510920),(979,5050629510475226618364532559044640),(981,1085491219147604166),(982,1135043461982617789),(986,7010483411371519254667),(988,15101173920),(990,8301890604520008982667),(991,8781582533070666449035),(994,1013412731167121555),(995,1058466322915647686),(997,120410617782426),(999,130855911104678),(1003,8634067138824709456076),(1005,1080987619922919581),(1010,1135030266232520905),(1011,29319698112917294823981070),(1012,15973441719),(1013,855771900802113671),(1017,900821639964467334),(1020,132506319249577),(1021,56221766037669437796352171),(1022,1720455),(1024,1562802403186180128),(1026,15906644173),(1027,130307229122760),(1028,136905171419305),(1030,37783212016548400826384464),(1031,8781695138456325701800),(1032,16712106225),(1034,94904624852840169098043423),(1040,71939794188743398680805580),(1041,123709286867144),(1042,1720527),(1043,9335151511563212128460),(1044,136905372827856),(1045,1076448282543308939),(1047,14295441555),(1048,23879015370781403396653070),(1049,1974462),(1050,71939720325196013834436806),(1052,1292583126337929242),(1053,76473745650166570851860680),(1054,76171182126839191989092411),(1056,309517351944682983435171766286),(1059,34155069322960886986653713),(1064,12282159242),(1065,12282175571),(1067,14094360711),(1068,4612208486017445355549),(1069,136905573851303),(1074,16174735519),(1075,7637672709877644050571),(1077,1878069771875745852),(1078,13577366650333239771216),(1079,15772278974),(1080,1925310),(1081,1139543212648267957),(1086,14094164121),(1087,139103053611165),(1092,13289054361),(1093,1646742),(1095,13288857753),(1097,130857051807879),(1104,116009685147786),(1106,990912328102027398),(1108,1085482972407652535),(1112,130857051955366),(1114,1228935),(1115,29319845686869884500394006),(1125,121510733349021),(1126,1302663),(1127,15973408927),(1129,34156139261164601313984526),(1132,114852565058373787260248124),(1133,1085496717980852429),(1134,1499271),(1138,13892665478),(1139,136905372745902),(1140,1139547610493149365),(1141,1121523865732325550),(1146,1139539913106366621),(1147,16711606441),(1148,6752269527285920612497),(1149,11621863147636018077725),(1150,139100905865373),(1154,130306826453197),(1155,121510263660744),(1160,15571108047),(1161,8781708638810920853643),(1162,932325396946477190),(1163,1704143),(1165,986399382491603098),(1168,1058470171206344843),(1169,7490233865826880069771),(1171,121510196502728),(1172,34156139369260888915304480),(1173,1171591),(1174,16711491737),(1178,123709286899872),(1181,121510733373638),(1182,139104932520117),(1183,1657452763560935472),(1187,1842004685268148230),(1188,123709890822301),(1189,16174768287),(1194,1589821252104241226),(1197,321263112565330333312722423503567937839244),(1201,15772115127),(1202,1008893188419747873),(1203,1139531116342476954),(1204,1360178899908419598),(1205,13288923274),(1206,83022926962826),(1208,8265082710607321956496),(1209,986391685037899935),(1210,98416425255046),(1211,986403230916870298),(1216,8781668101465398689926),(1218,623994324130717182807411884202),(1219,102815075917971),(1220,15168299174),(1221,14228750535),(1222,1017927327454445702),(1225,1695894),(1229,5111761503278835184069720229101722),(1231,1013431426086076573),(1233,1071985919098724522),(1234,927828394320977935),(1235,13577312602188029493265),(1236,123155906691105),(1238,1085496717980573866),(1239,12322934001327489499150),(1243,1121530461661241528),(1244,113260301246479),(1254,855771350643646599),(1256,8264857502583775559738),(1258,1058460275534078091),(1261,1139543212648366256),(1262,12322906976431257542670),(1263,855771900802211987),(1264,129208186880135),(1265,4178646848161312463326219821203590),(1272,1058466873409249419),(1274,12987016787981905813536),(1276,1085466478122467473),(1278,100066162270238),(1280,132506252443860),(1281,12765628834750780792858),(1285,1058470171474714794),(1287,136904835760332),(1288,66196547657538609962229900),(1290,1117024664621293736),(1293,123709823377561),(1295,123709756276893),(1296,6789217058629136621704),(1297,12987016787981637378080),(1298,12819292206),(1299,309519165923789313519502458912),(1301,85768416796697),(1302,9150666055327558205606),(1303,8855450582408893153424),(1310,128103306305670),(1312,1139543211641249949),(1314,842273747646120104),(1316,539803217124380769841956765852),(1317,13893091503),(1319,990912328102273181),(1321,129758144315562),(1324,136903225057464),(1326,8855148803289835233310),(1333,9187564040474582171816),(1339,279803768724178316658479456278),(1340,12322780866295170981919),(1343,84122774159498),(1344,9187311814154826997899),(1345,86441553765684210439544854),(1346,131951059410991),(1347,1080965627274182828),(1348,594274089419844137426158207116),(1350,8744693534779314937998),(1352,106390084321065885076029457),(1353,8781708649256550097035),(1358,123709286514833),(1360,309514329630138465305336471574),(1364,136905372827729),(1366,1499311),(1367,136902688039065),(1368,86441553765684210439553055),(1370,14508844000472858901004305),(1371,66497856824778177679360139),(1373,113259361722383),(1374,104576695564622343550132250),(1375,136349105971216),(1376,136354073067610),(1378,136901480054956),(1380,16712081592),(1381,1414224295265525786),(1382,136905372393625),(1385,134702188298408),(1386,66498483964537087903039633),(1388,62870046285209169762017416),(1391,119857237205085),(1394,3579078221848289452046),(1396,614090803816393586769216733318),(1397,8855491099955487432747),(1398,66800715464475091397607563),(1399,8117414155483744403483),(1404,8080529676185585721483),(1405,824246703410528401),(1407,132506923262135),(1411,7010478906671843385478),(1416,62871558931738411075223692),(1418,824246153520562329),(1419,1085481323207377038),(1420,16174735535),(1421,138548934877277),(1423,1085496716705276043),(1430,7859263322892843270280),(1434,64078972100324597892792456),(1435,264946674421302480245042307086),(1437,12765561280206010277919),(1438,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaee15d827b0aa9 0x1022282ca2f07b5 0xf4c3b645e5878e 0x17be1eb83f48bd3) (w 0x936128824d0381 0x140a128c8fb0c09 0x2443cd800b00a6 0x140e0278ab68123)) (q (w 0x1a6434986cd0c8d 0x197437184f68c0b 0x1fac58344f78cc2 0x18362a286768c13) (w 0x1f5a0cfc19f143d 0x16241e9835d0b66 0x2ac1d88a868b13 0x31421845b38152))) (q (q (w 0x86417e40c5818e 0x185e1e681468c1f 0xc9427683f101d6 0x18be4cf845e864b) (w 0xf62c587490079 0x231ac1e303a9 0x203a31dc45f085a 0x2e434741ff83fe)) (q (w 0x46608c86948c83 0x192e002898b1301 0x15b4274892306b1 0x20c1cf81f50706) (w 0x1822041c317063a 0xc2404f41f593be 0x18e434b861d03ea 0x110622081850426)))) (q (q (q (w 0x182631c8a2b0d2d 0x1ca40c981270c49 0x18240c386470c72 0x4434a41278882) (w 0x151429d801d0d32 0x12c03b801b0ce2 0x234495800b009a 0xb7c313401180ce)) (q (w 0xa840608530803b 0x1e7c350408d8a22 0xb7e48a89a88183 0xa8e13282a30aa1) (w 0x166a220c95508ad 0xe0a04cc0990dd6 0x1aa288c07b073e 0x224428406b861e))) (q (q (w 0x189e49f83968c3b 0x163c0e18aeb0af6 0xe2c0b7870706f6 0xc9448b853b0426) (w 0x19c07780d9055a 0x19a4542830f0db6 0x195c03583730c3a 0x1f3c4bb43258b36)) (q (w 0x1c1c0e184ed122e 0x61449a89a886f7 0xc9402484b106f6 0x18743348093150a) (w 0x1ac18780d90b36 0x1a6a049c0670cae 0x163c2bd87ab0c4e 0x19a438381c302de))))) (q (q (q (q (w 0x36403386570cb2 0x1a5c5728646864b 0x18760ae837b8d2a 0x3bc1c58325036a) (w 0xf941f080490082 0x195c03580930796 0x622192c91700ce 0x1872313c18502ba)) (q (w 0x1eac1c081b50716 0x189c1928a8509c6 0x196402480410cd2 0x19c32b806b01de) (w 0x24c1f083e50796 0x1e6c18780c30016 0x24e08f883880d7 0x1a0a00ac0150c71))) (q (q (w 0x1a540368485055a 0xcf41e383730c4a 0x3bc00a88e5069a 0x56035830f0cae) (w 0x6d613287cf049d 0x1d62049c0930db1 0x30c187800b00a6 0x17f403580150cd2)) (q (w 0x56035830f0186 0x14fa132c4610425 0xf3421f83e30546 0x1ec1c3839f0756) (w 0x13b4035834f002a 0x57200ac30f11ca 0x662035c04700a2 0xfbc00a4199834e)))) (q (q (q (w 0x3060608682802b 0xa8e315863308ad 0xe241c5833d0881 0x8600c802104de) (w 0x13a410684351301 0x8361f7801501da 0x22a010c4170041 0x83407f83ef003e)) (q (w 0x1a5a106c0c3002a 0x1ba434a86a10042 0x3fc0c786e70ece 0x14f42748015078e) (w 0x83425883e10186 0x1d4422b418f87de 0xe2c2c585d90d2e 0x89c036875502de))) (q (q (w 0x13d458b426f89d2 0x18ac319834f08ae 0x1d54137838b0016 0x14f427482310cd2) (w 0x1d8432284048463 0x115c59e8688861f 0x176413782a2864b 0x188c3aa858b0716)) (q (w 0x9be29e84e9044e 0x9bc33481f90015 0x245a118c4590462 0x12c4118826f8ece) (w 0x1ba413742318cae 0x63c07689a90462 0x30c29e801501b2 0xfbc10684b107c2)))))) (q (q (q (q (q (w 0x8c60618a7e831f 0x13a401085450d01 0x8341e384590c1a 0x30c00a823101fe) (w 0x262425385648043 0x3fc00c83890042 0x14f427480150462 0x83425883e10186)) (q (w 0x84a010c8a107de 0x63c48980210462 0x13da010c4e907de 0x164c2bd816f14ba) (w 0x158422b85e30bba 0x6ec3b2843712ca 0x105425981c303a6 0x19a420884af0f9e))) (q (q (w 0x7e4024804b0e46 0x1e04033834b09d2 0xe7c00587c70716 0xd2c3e380190b36) (w 0x36401083cb0f02 0x861f780150186 0x10fc0c7c8a11311 0x1bc20fcc02107a6)) (q (w 0xfbc00a81f90cb2 0x7e601083d3087e 0x10fc0fc834d031d 0x5e20c7c02107a6) (w 0x3ac450814d0f9e 0x1cfa0fcc4ed07de 0xcd4488844f0a9a 0x5e61e684ed02f2)))) (q (q (q (w 0x11c40ef85530e7d 0xb94170420d83a6 0x182c33286550f2a 0x180c39f847d0c2a) (w 0xc5c27c836706ca 0x83424187cf090e 0x263452e844d089e 0x124047804b0cd2)) (q (w 0x7e4002817900ce 0xf341ce839f0cc2 0x54329818f0186 0xe2c32e80210cbe) (w 0x27f427683ef01d6 0x24c337408f802a 0x26a40bcc5450cea 0x5d432c85d7067a))) (q (q (w 0x25ac1d5843f131a 0x12c418a84ed106a 0x704540855082eb 0x13b40e380790a7e) (w 0x5e203cc01f131a 0x1440cc80790472 0x1d9c03d8389067a 0x3fc276883502ea)) (q (w 0xf1c06c896b003e 0x30c29e808f002a 0xf9418a8021087e 0x63c1f784b107c2) (w 0x614035823880f3 0x10fc03c898882eb 0x97c0e040798042 0x175c3c781b503ba))))) (q (q (q (q (w 0x13b4075812d0112 0x18842a98abe82f3 0x11c40e98ab503be 0xedc36441c78386) (w 0xbd4083857b0aa2 0x5bc170815d0b1e 0x121c033804b0082 0x2a140e38483036a)) (q (w 0x19a44c6844d089e 0x13b4075838b02f2 0x4b40cc83cd0132 0x1e4061800501fe) (w 0x541f78021011e 0x209c17f41c781b2 0x14417141dd88d2 0x292401980ad03ba))) (q (q (w 0x14c023856d062e 0x1ec288828b0686 0xc0c0e941dd873e 0x44422681df05c6) (w 0x14c19a83371222 0x141c4824f036a 0xdea106c4ed01d6 0xe2c0d9820d00ce)) (q (w 0x1efa0d9c4ed01d6 0x77427681b30092 0x23c010818f038e 0xfbc03c83cd0132) (w 0x30c00a800501fe 0x74c50a84828367 0x13b407582c30242 0x26400280d7037a)))) (q (q (q (w 0x15443a040d7879a 0x140bc898d089e 0x10ea0bcc3cd0132 0x40c06b8179073e) (w 0xfbc0d98101020a 0x1407f8079079a 0x249a06bc0c3002a 0x144402c81a71622)) (q (w 0xb82080c39f00f6 0x1e6c3258053089a 0x111c17a81cf09da 0xf34002891706ca) (w 0x1f3c4834105825a 0x1c1c0e184ed01d6 0x19c0448669150a 0xf3404c8101020a))) (q (q (w 0x11241b289168113 0x63c06c80d70112 0xfbc03c83cd011e 0x30c00a800501fe) (w 0x1a3c59e8ac08113 0xc5c22383350b3a 0x105427680eb06ca 0x196206bc3cd078e)) (q (w 0x188c2018669067a 0x178c2ec85930e36 0xb9c2ba4101864a 0x1e5403481db0496) (w 0x15ec30a886d0f32 0x17742ed847b0b26 0x115c45b822d0bc6 0x18a434386b51582))))))) (q (q (q (q (q (q (w 0xe7c08086b30d62 0xf1c27680eb0716 0x1a52034c3cd0132 0xa5431040eb831e) (w 0x13e43608249059e 0x1b0c14a88148203 0xe5c24381010cf6 0x1e6c033863d0386)) (q (w 0x168432c8669023e 0x163c19e85ab0af6 0x40636c80930b1a 0x1a3c20b822d0d21) (w 0xcf428841058d12 0x3ac08280930202 0x1a41e68099078e 0x23c03c808901ae))) (q (q (w 0x541f78021031e 0xc5a010c52901b2 0x14441a180471622 0x26a4023c39f00f6) (w 0x1407f8021030a 0xf341f780150186 0x1e41e681f900f2 0x51c20583828043)) (q (w 0x17b41ac40698796 0xd643cd40798706 0x53403480790736 0x25b2034c02107de) (w 0x27c1e640798186 0x13a403c8387028e 0x841f7801500d2 0x51c00183cc80d3)))) (q (q (q (w 0x1e60108015122e 0xf840b1810708bd 0x245c0a383cb079a 0x1407f802100f2) (w 0x56061801500d2 0x13c40a383e104a9 0x10fc4c64021802a 0xf8412e886e80d3)) (q (w 0x1a203cc015028e 0x8400a807901f2 0x5413f89170c2e 0x1a0c38686a08043) (w 0x1a634b86990d36 0x191a03cc8cf0029 0x13b403c406980d2 0x2642a283cc80f3))) (q (q (w 0x19c400a83ef0eea 0x3e4472407b80f2 0x29c3984089802a 0x24444c683350122) (w 0x77c4db8740811f 0xc2c525409183a6 0x10fc227824f0122 0x13b448b81b5011e)) (q (w 0x177c5484087810e 0xd0c043408f8f32 0x3e4044834f00a2 0x1e401080150186) (w 0x6439c402180f6 0xfbc06184ed0712 0x23a00ac0150042 0xf6c00040198732))))) (q (q (q (q (w 0x17c57681608043 0x137c46d809c80bf 0x209400a899280f3 0x1ee217883a802b) (w 0x1d02043c0fb0a61 0x208a044c08b03a2 0x145c24885c908d6 0x78421a84e70112)) (q (w 0x22604581d10976 0xc5c000833508b9 0x8d415289a3002a 0x12ec045872d0586) (w 0x22427384351302 0x139c154856e8113 0x282a044c0890116 0x15ba047c089086a))) (q (q (w 0x139c23585510532 0xf340474091811e 0x170c53c86728127 0x195c1d3816f0b1e) (w 0x252c22e80d9030a 0x14b425e83f508be 0x2b4c3fc848f0d4a 0xcf418c89ad0f26)) (q (w 0x133c26080890a76 0x24c21a8425011e 0x7fc29640998122 0xfd4516849b054e) (w 0xf7404c84dd0376 0x133c18984e71346 0x24c0488435011e 0xd541be851a8123)))) (q (q (q (w 0x268c29d80910012 0x10d4047808909ce 0xdf43ed82fa8123 0xa14438845d05a2) (w 0x1e14264845b0ad2 0x23c26784c10122 0x22421a83dd0a76 0x2460a38512811f)) (q (w 0xc5a049c37908b9 0x244049831f0682 0x13ac044843509ce 0x20841be845c8123) (w 0x13ac04883150982 0x246044843509ce 0x133c2b782d70549 0x23e047843509ce))) (q (q (w 0x139c0de8267101d 0x72413b4093886a 0x139c2d480930e8a 0x201c0484093886a) (w 0xc84044408f811e 0x36c06e4089811e 0xc2439a8b06811f 0x266000822c8123)) (q (w 0x1d02048c6370121 0x15ac350409d8766 0xdcc24e81f30c0a 0x6e41e28656814f) (w 0x12fc05b84f31506 0x172c2fd820b0792 0x15642f3859705f6 0x102423284670f1a)))))) (q (q (q (q (q (w 0x15f42e98697094a 0x2b7c20d85a10bea 0x1c7c2d685af06b6 0x29c17282cd0f16) (w 0x27408c8647058e 0x7cc30286a1067e 0x41b98401093a 0x6e2053c3730802)) (q (w 0x195c18482111066 0xe84558845b0e82 0xf1c20a814f0862 0x102420382610d2e) (w 0x15fc2e982cf0832 0x17e42fb85a50b26 0x29c25987910f16 0x100408c8647067e))) (q (q (w 0x12740f986050d42 0x24f456240a786e6 0x13640e540b78992 0x1074283872a8187) (w 0x195c08f8647056e 0x1d5c3d340d78d06 0x1a5c15d8213082e 0x13bc18b80d70fb6)) (q (w 0x2dc35084b30802 0x30c34984c50d36 0x541bb89b912c6 0x124428c40d78996) (w 0x156a06dc9f11196 0xb2c0b6858d0c2a 0x191c15b80c1022a 0x1a5413e800b01b6)))) (q (q (q (w 0x12cc32b89b901ae 0x237434180b70d42 0x258c26580c3002a 0x167c42d40d786ee) (w 0x3ec1fa83f70ae2 0x132c06180d70612 0x258c05b88f70382 0x27c413e800a8187)) (q (w 0x203420b8b1b0d2a 0xdac40286970eae 0x1a6c26e84870a42 0x237456485550aa2) (w 0x2dc35084b3002a 0x2de06182b5037e 0x3c195803f0aed 0xed422287e7016a))) (q (q (w 0x3e1c880750e96 0xeba01fc3cb062d 0x11740a080b58796 0x2a061c0090856) (w 0xf3c06740d787ae 0x18940c68656819f 0x18dc4f140db8c72 0xc240918009000e)) (q (w 0x10d428e40dd81e2 0xfd445a80d681d7 0x159c26384eb0692 0x12a206bc4350972) (w 0x10d400483d700ae 0x9dc221809280af 0x14740de8ae881e3 0x268c1b0820101e2))))) (q (q (q (q (w 0x14b41e685670622 0x22d402b800b086a 0x173c2b340f189ce 0xd8454980f081f3) (w 0x139c21a84c30016 0x3c645a805701f2 0x1b1c4d281b70cb5 0xe94056825b150a)) (q (w 0xbf4049847f03da 0x1e0c044851d0382 0x195c334843509ce 0x8bc37786ae8127) (w 0xe94281869300ea 0x10840e187ad0522 0x24c0de8267145a 0x130c07885a70cae))) (q (q (w 0x1e0c02281730cd2 0x80c27583671242 0x13c029820103f6 0xc5445a80570016) (w 0x10d407c89a303de 0x16d2049c08909ce 0x3e41a485bb09ce 0x24e06b8093086a)) (q (w 0x8d40e981bb0ff5 0xbac43885a904da 0xf5c13a8559065a 0x268c45a80930016) (w 0x14c4273843501f2 0x2b60c188728127 0x35e1e184130a91 0x16a056c0ad0d71)))) (q (q (q (w 0x3c6000844906ca 0x22a07cc39f13a9 0x7e45a801f0652 0x6a403281e90219) (w 0x1444cd4101819a 0x80c273853b086a 0x41e07183f4820b 0x24a08cc0c710f9)) (q (w 0x15142f7414d81e6 0xd419b8460829f 0x32a01ac0650202 0x59c322410187ae) (w 0x5e6149864082c7 0x14520c1c1670d8d 0x7c40c4418d8ada 0x1fcc086418f9352))) (q (q (w 0x103a0d3c3e5165a 0x1cf434c41b387a6 0x6de1c8832e836b 0x6e620b87190de5) (w 0x17420dec0f30e6d 0x47c34141c784ae 0xac144411f8d2a 0x1ed400541cf81da)) (q (w 0x1fac163898713a2 0x193c0c9863083a7 0x2cd459683f483b7 0xbe076802e83bb) (w 0x191a0efc3471235 0x36a0f0c6250326 0xc8c3b941ed82d6 0x18c03083170382)))))))) (q (q (q (q (q (q (q (w 0x7e649580aa83e3 0x25220ffc185093d 0x7fc4d4846302ee 0x7e20bbc8cd030a) (w 0x36c2318949005a 0x23340c281770426 0x23340c28264805b 0x25240ab802e81b7)) (q (w 0x34c0f8402f88c6 0xac0e7810f0216 0x36c076802f1352 0xb64668185005a) (w 0x624076802b03b9 0x1c0c2802d030e 0x7b40c3402b919a 0xfda017c213005b))) (q (q (w 0xb2009c0170026 0x841f94017919a 0x51c22f842d1292 0x42c015800701a6) (w 0x4c0c2801701da 0x61400b80ed03ba 0x84a003c013000e 0x1e46680070902)) (q (w 0x19c2009c239114a 0x15042a2869f155e 0x232c00a812f02e6 0x8e410980070016) (w 0x19f446540178026 0x4c00b80e3019a 0x4e4d482390426 0xf54095801d0d41)))) (q (q (q (w 0x3bc04f40178472 0x2a40f1810f003b 0xbe418b81c10066 0xd1c0d980d101a6) (w 0x1640ba812f009a 0x5c350800b086e 0x8e41098007030a 0x183a00bc0131352)) (q (w 0x1640cc816101a2 0x2a4198893b0043 0x284418b80330156 0x61402c804d068e) (w 0x155c4d482390426 0x232c01980648057 0x57c1418164805b 0x3341ea80cb005a))) (q (q (w 0x1c0c2802b0016 0x155c4d482390426 0x4bc095800a8057 0x8e400980170056) (w 0x10b405d4013800e 0x2140c440178026 0x4e0098017030e 0xebc037854103b5)) (q (w 0x109c0d58725038a 0x18e40c2845f08c2 0x5e1fa80e9033e 0x25da015c0070ef1) (w 0x1341fb84610662 0x1892016c0e902f6 0xb431c8193153a 0x6f400386470016))))) (q (q (q (q (w 0xf2c0158a1f030a 0x14c200bc185002e 0xae0748b15013e 0x19c42a2829d0365) (w 0x6f4015810915f6 0xae0098017030a 0x65c074864302f5 0x6f4003802b0c12)) (q (w 0x1de40098017030a 0x522009c0070026 0x5e30480130232 0xce2015c0a70d31) (w 0x5c3878671000e 0xe1200bc609030a 0x2e4544402d873e 0xcc18b8371151a))) (q (q (w 0x11f439f406f8156 0xc5c1b384af107a 0xb403786fb0762 0x4c2a285cf01e2) (w 0x19c441580810d06 0x10c028800915f6 0x5c03b817b009e 0x61430480e9032e)) (q (w 0x1cfc2a281ca802f 0x24433883150626 0x15b402d402d802e 0x1dd42de839f0106) (w 0x10e00981851326 0x2ac05781e5006d 0x14609280d4806f 0x111c3f28365006d)))) (q (q (q (w 0x1640288001024e 0x614074877500ee 0x48c303405b800e 0x206003800a80df) (w 0x202041c091013d 0x16c041837f0482 0x5c009802d0086 0x2440a78670805b)) (q (w 0x16e4c5888e8087 0x11b2041c12510cd 0x1c0c289df0246 0x42407480070016) (w 0x494387809e810b 0x61400a8001010a 0x55439f40bb8212 0x88417e81c10a8a))) (q (q (w 0x584146870f0ce2 0x3a40bd804102ba 0x49400980bb0212 0x5c0c2802d010a) (w 0x19c4116873e8197 0x4240c281250e1e 0x4c00b80bb010a 0x13fc39f40d5805a)) (q (w 0xa3438786710c1e 0xdc41e0815d02c2 0x5ec020804d0196 0x4240748185024a) (w 0x4c00b80bb010a 0x14f443e40db805a 0xf0406d84cd01aa 0x13400480cb06e2)))))) (q (q (q (q (q (w 0x424074817b0082 0x21409280130176 0x16c00b8185005a 0x5ec020815d01a6) (w 0x3a40c28085024a 0x5c01680bb0212 0x69c18b40418026 0x61444783f5063a)) (q (w 0x1c9a02dc0e9000e 0x2c037836306d2 0x2ec020808300b6 0x5c016810901d2) (w 0x5e0098007030a 0xb600b81850f71 0x117c000850f1291 0x1bec3d140418c5e))) (q (q (w 0x18e202dc0e910fa 0x10402d806f83c2 0xb4230818508be 0xb600b8013030a) (w 0x1d7202dc18508c1 0x16c1d7808101e6 0x117a040c02d002e 0x19c4009818502a6)) (q (w 0x2040c2800915f6 0x16c1d48017005a 0xada00bc017005a 0x102016c01702d6) (w 0xb40c48013030a 0x8b434f402d802e 0xfc2040c5430a8a 0x2a045104083879a)))) (q (q (q (w 0x572042c24d014a 0x28c18b8365040e 0x38c0c280650cfa 0x26a411c8213019a) (w 0xfd2051c017005a 0x7600983db003a 0x1a8420488530139 0x17fc2e084170e9a)) (q (w 0x74275869906ea 0xcc418b835d06ce 0x1a0c109838b0632 0x47c34b86930d2a) (w 0xb405186570026 0x160434c401d802e 0x5141b382e509d6 0xcc081831700d6))) (q (q (w 0x19a403380850152 0x17542c98a8302e2 0x20435084171676 0x1a5434181850e82) (w 0x195c08f86970d26 0x2c02c83b10d36 0x26a411c80070146 0xb410988890ce2)) (q (w 0x3640098001002e 0x741f883c707ee 0x76009801d0962 0x151411b8acd0ce1) (w 0x1d02035c0170426 0x173c1f680ef08d6 0xeec0358001079a 0x8e400e8313062a))))) (q (q (q (q (w 0x5c009802d0426 0x31c56a401d802a 0x33441783f5062e 0x52c057402d81c6) (w 0x1640a281990c1e 0x2ac0a5802080d7 0x27a010c0590166 0x183c057809b060e)) (q (w 0x31c064815b050e 0x1c0c283f5021a 0x3340718009003a 0x18c00a8001002e) (w 0x20bc009887f062e 0x38c0c2867d005a 0xd44d4402d819a 0x5c0038185005a))) (q (q (w 0x5c07182b301c6 0xd600e805a805b 0x8dc28c827b013d 0x5400084ef10fe) (w 0x5c01a82390026 0xa1c47e806a80b7 0xf6c069810d028a 0x61407788f907ea)) (q (w 0x26a411c801d0026 0x5c01680350016 0x1ae04f805b000e 0x19a2041c5cd0105) (w 0x12cc26a878b04a6 0x434041831706e2 0x70419f828f050e 0xcc10c869911fa)))) (q (q (q (w 0x2ac057853b0062 0x44c0a5804f05ca 0x6140ae8175028a 0x4c34a8683003a) (w 0x2c02c80150d26 0x26a411c8007005a 0x1ac02d8017006a 0x19c40408020809f)) (q (w 0x740c280ef0206 0x1c016800b0026 0x8e4027805b1352 0x43a010c017006a) (w 0x1ae01880b303c6 0x183c1108649015d 0xc5c03588fd0382 0x61401083f70642))) (q (q (w 0xb40058059003a 0x34402d89a9000e 0xd411c804f01a6 0x8744ad4021802e) (w 0xc401981c1062e 0xe940a580ab015e 0x13c06880d30042 0x26a4005805900b6)) (q (w 0x1c0c280350472 0xb400e80170026 0x2b62009c017005e 0x2c019852f009a) (w 0x6cc23a81071196 0x1c0c2813107a6 0x4c4d482390426 0x1640008160802f))))))) (q (q (q (q (q (q (w 0x4c0c2812d01f2 0x4a40668100803b 0x4c003800b087a 0x3aa010c2390426) (w 0x61405585b304c6 0x13429d402d9352 0x41128059005a 0x70401882f501f2)) (q (w 0x5c00e82f105da 0x4b431f89a90426 0x4c01082030472 0xb41a4853a805b) (w 0xb600980210406 0x13405583b10209 0xc401682d10a76 0xbd417882ed0382))) (q (q (w 0x5c1098185003a 0x8410189a900b2 0x261200ec0130472 0xbc4274834f163e) (w 0xe8c112815b0002 0x614101801d01a6 0x4c09680170426 0x26a411c802100b2)) (q (w 0xc5c190833a803b 0x614059837103ce 0x704018822501a6 0x41d282f105da) (w 0x24003805505be 0x8402c812d002e 0x26a410980130472 0x185446c8696805b)))) (q (q (q (w 0xb41c589dd0b82 0x1a6434a869b09ae 0xb943498067003a 0xe9417a86a105e2) (w 0x1c02a82df0002 0x16409680170012 0x8e400989a90042 0xec412b80b2805b)) (q (w 0x34c0e08031005a 0xe9411282f105da 0x61402a82df0002 0x2400b8213000e) (w 0x8402c8013025a 0x56a016c9a90472 0x1a82017c0d105da 0xb9417a81510ae6))) (q (q (w 0xcfc2e283a500ea 0x34c1cf86930002 0x78c1c5869b0222 0x1da4055824304ae) (w 0x12c33481c10062 0x1a540f781f703fa 0xbc00e8699002e 0x8409689a900b2)) (q (w 0x61400982130472 0x78c353839e8067 0xc405580a906a6 0x11c18e8316806b) (w 0x56c02f800101a6 0xd40e082f102c2 0xbc019802d009a 0x840968059003a))))) (q (q (q (q (w 0x84c0098185002e 0xb8200bc9a90472 0xf6c1fa401d84f2 0x34c00e836d01de) (w 0x2c09681f702b6 0x6ec03082f108aa 0x4c0038185037e 0x5c4d482390426)) (q (w 0x27c07788f8803b 0xbc0e080171352 0x4c1098239025a 0x42a00bc01d030a) (w 0x33401781c10062 0x5c005812901c6 0x84c0098007030a 0x5e00e89a90472))) (q (q (w 0xc5c0e08269019d 0x38c066867d0062 0x18c00580650252 0x26a400e801700b2) (w 0x1c0c282130472 0x287c02040178026 0x5c0c28461056e 0x1bc2a2863a802f)) (q (w 0x3ec33887bd01d2 0x4c182813702fa 0x2a00ec017030a 0x6140098017130e) (w 0x2a00ec01d000e 0xc14003801d0b22 0x6140098017130e 0x74c0c5817c803b)))) (q (q (q (w 0x614304819701d2 0x4c00b8305000e 0x7d40844007803a 0xc1400e800700fe) (w 0x1e0c28013002e 0x4e0ce830503e9 0x10a00bc19d03e9 0x157a00ec20501e6)) (q (w 0x79c02885550006 0x86447e887f150e 0x96413b861b0c1e 0x4940048091033a) (w 0xe12080e900b2 0x28f42aa81e903a9 0xcd431a8a588043 0x8405480ab0006))) (q (q (w 0x4c048819d0e82 0x1dc00280170616 0x7412080e900b2 0x95c27d81d48007) (w 0x1d0401080a90156 0x14048819d0006 0x904074805900ee 0x10543564003803a)) (q (w 0x4e1898598800b 0x12442194017858a 0x8609f86a8803b 0x76116801d0b39) (w 0x125a016c4350159 0x2ab43a0402f896e 0xb6270802c8063 0xce0b3823900e1)))))) (q (q (q (q (q (w 0x1fe419e80d70e89 0xc3c1ab8407078e 0x7c01680570ec2 0x138401984350126) (w 0x1abc2c6874d02c6 0x1d434a81670472 0x8dc1b980310cd2 0x70418c87128067)) (q (w 0xbdc52088310716 0x1a2c000833f13ba 0x13842b78373005a 0xd60b6858f0b86) (w 0xe4c2e882570c59 0x65418c83270716 0xbdc52081c1091e 0xd410786bb0002))) (q (q (w 0x47c0b6858f0b86 0x59c016856f061a 0x8dc019837309c2 0xc4334807502f2) (w 0x1a841ff85b8805b 0x1a7c04980ef0c72 0xce3a086970bb2 0x87c3448abd0d15)) (q (w 0x162c3a680330a02 0xb408f816d0b1a 0x5e4018866900ea 0x1c11b837302ce) (w 0x87c334402d8d2a 0x2240bc86830062 0x1182018c02d046e 0xc40c2818f0772)))) (q (q (q (w 0xb634a802d02ce 0x1a4a018c0d90125 0x153a016c015005a 0x24c34b8a2301de) (w 0x1a642c580890bb2 0xa4c14b820f1562 0x1a4c3a086830d2a 0xb434d869f046e)) (q (w 0x115a016c007002a 0xe3a019c38d0846 0x1dfc1994035839a 0xa8415389750b52) (w 0x10d42738093003e 0x1063a08237005a 0x4bc20781df007d 0x1d436b8476807f))) (q (q (w 0x2c6445486690866 0x10e1e984e10ade 0xf64023c6ad0015 0xf4c42b829d009b) (w 0x30438a8646809f 0xb411b8043009e 0x10434c868303e6 0xa5c0b389b90d26)) (q (w 0x1d5c1e9832e8087 0x1a5c01682370086 0xa5c0b389b90d26 0x10e3a08015000e) (w 0x10ac027c58908b9 0x14601682370086 0x15621384290b31 0x3141fc86f9055d))))) (q (q (q (q (w 0x1340a0885104e6 0x1542c381b30d5a 0x10402883d310ae 0x59c01682370086) (w 0x47a016c741002a 0x15aa020c1130822 0x1632021c6a10e06 0x14dc1d8404d90d6)) (q (w 0xc5a028c7050a9a 0x23a453540578592 0xfa40e381c104a6 0xec202cc48b07f6) (w 0x70202cc0590592 0x1e44108809098a 0x16e27083df086a 0xefa02fc48b0b39))) (q (q (w 0xaf2030c4e10466 0x1cc0b74063881a 0x19608e8947011e 0x1d242f185930555) (w 0x564207406b8bb2 0x7444f0406f89a2 0x7041a8876280e3 0x237413e893d0016)) (q (w 0x139c24884930866 0x1de14f856e80e7 0x1d44828aa9065d 0x2c6445486690396) (w 0x4a03fc3d31066 0xf4417440138622 0x74404588b1062e 0x1d141a283510016)))) (q (q (q (w 0x10d447b855d0a66 0x10fc02c408189ce 0x7aa028c48b00a2 0xa041fa87fd07ce) (w 0x283c23c40598796 0x14005405980b2 0x1f2c08980bf116e 0x11bc0c0846b0b32)) (q (w 0xf4c29884fd01b2 0x942002c51f086a 0x20e42c841d0a12 0x5e1e98499002d) (w 0xfd41fb83cb1315 0x661248018810b 0x252045c3d5020d 0x89c26d4095844e))) (q (q (w 0x27611388e68137 0x112a051c2271301 0x89c16e40a5844e 0x2ae11386108153) (w 0x4f2056c2270de1 0x89c20f40af844e 0x2ee11383568167 0x23aa05fc22701b9)) (q (w 0x89c03b40c5844e 0x3264008a0280ef 0x1892041c5070105 0x53405d40038006) (w 0x10d4273801f0126 0x2a8404686948177 0x1a0c34b86a10eae 0x14d432b8031002a))))))))) (q (q (q (q (q (q (q (w 0x151421a82930e7e 0xc405d84e50063 0x222018c2930a8a 0x151439f8031002e) (w 0xcc40304031800e 0x12ec03c846b062e 0xc424583df0a2e 0xa4c39f8545086a)) (q (w 0x1e6189807a8063 0x151400e80150131 0x74000407b8e7e 0x1404640bb845a) (w 0x105c06440058526 0x1d5c0028695023e 0x139432b80150d26 0xc434c873f0a8a))) (q (q (w 0x1c34b807b0d42 0x140dc8694811b 0x59c00a87571372 0x1cfc3508697011a) (w 0x162a2868300f6 0x1d5c2db800300d1 0x1432b80150d26 0xc434c869b0d06)) (q (w 0x23434b807b0d42 0xec3a04003800e 0x1600185450526 0x5ac19f88470c49) (w 0x1a5408f883d0d26 0x139432b8017002a 0x1a6c34c80050e7e 0xc34185450062)))) (q (q (q (w 0x1a4c4dc848c800b 0x1a6432b8695023e 0x1cfc00b801500f7 0xc400280030a8a) (w 0x411f845e800b 0x1cfc01d8017002a 0x1a0c2a28031000a 0x1a0a001c0070006)) (q (w 0x15ba001c0030172 0xc5403c4005944a 0x1e600186708063 0x7ec562408d86ee) (w 0x23a40058351095e 0x2dc1ea807300e2 0x54349832f09ce 0x21fc47a4073805a))) (q (q (w 0x23dc49e84ef0382 0xb434b807306f6 0x6c401b862480e7 0xc4448d8977001a) (w 0x164239804b008a 0xaec05b84ab14a6 0x2374005835109ce 0x6e434a832f07aa)) (q (w 0x26e401680730d42 0x195c34986970eae 0x54046868300f2 0x2dc0408378801b) (w 0x6da01bc015045a 0x6e434a804587a6 0x26e401680370d42 0x195c34986970eae))))) (q (q (q (q (w 0x5404686830d36 0x312006c00d00f2 0x12411d40378922 0x10420886fd0306) (w 0x2c01f83470362 0x1a6c0db83d5036a 0x5434986971372 0x3401883170866)) (q (w 0x632018c657005a 0xc40e8889301fa 0x26e434981b707aa 0x1a6c01b82bb11ee) (w 0x1e400a8697052e 0x3421f8657005a 0x47c16c86948063 0x13201fc0150d26))) (q (q (w 0x15e40b7852505ce 0x1ac0194049811e 0x3c494404b839a 0xe4024804a801f) (w 0xaec46e800b0c72 0x91c122800f04fa 0xc435084b50dda 0xb414b89b9007e)) (q (w 0x1a4c34b86990eae 0x1a0c03c869b0cae 0x1e2007c015001a 0x11401f4031852e) (w 0x1a5c34c87571372 0x54006869b0d26 0x3632b8031001e 0xf542fe400f89ca)))) (q (q (q (w 0x10cc2d389670822 0x2aec2e240398ef2 0xcfc3238091150a 0x6d401c869503ae) (w 0x1a0c18488710d32 0x222c00a87570d26 0x105416a403981f6 0x19c09c81c30c4a)) (q (w 0x169c005851500fa 0x3ec1848779037a 0x2aec4b4403f8a16 0x2442d28515150a) (w 0x27d432385e3017e 0x1a0c18484170106 0x1892022c0150d26 0x1a6403485b70122))) (q (q (w 0x1a840228695007e 0x1a4c3ab850b0072 0x3ec00a800f0d06 0x1a5c34d8079001a) (w 0x2a1455d8b368073 0x1a5401fc0a70122 0x3ec0498699010e 0x1a0c34986710eae)) (q (w 0x3c00680150006 0xfc341400d8072 0xc33880150d26 0x360068696801f) (w 0x195c4dc835f0c8d 0x2a01cc0150d06 0x69409a8af901ee 0x224015403f8612)))))) (q (q (q (q (q (w 0xae048803f0d2a 0xb400180050ca5 0x195a002c4e50456 0x3c34c402d805a) (w 0xe5404386950112 0x1a4c11b802b0c4a 0xb403c80150d06 0x1634d800d000a)) (q (w 0x3e1d785370535 0xd440608acb14a5 0x45413e800b0186 0xae34186570c8e) (w 0x24f4394800f08b9 0x1a5427780830d42 0x1a0c46e80b70056 0x10a007c16b0c8e))) (q (q (w 0x143417284a10966 0xb3c166848d0c32 0x17cc00781b50d32 0x191c2c681150b56) (w 0x195c34989b90072 0x5ac22880150d06 0x34002803100f2 0x46c18d8752801f)) (q (w 0x9c24485eb0b2a 0x28401289a70052 0xe5401e85850c02 0x1a0c32b86930c4a) (w 0x3c54289a5002a 0x151c00a82bb0c72 0x3e0188079000a 0x5400b808900f5)))) (q (q (q (w 0x3c0068031000a 0x195c4dc8216801f 0x9600a80030d06 0x1394007c00f0d35) (w 0x2c3518084804f 0x23340de807901f6 0x19c2014c00f001a 0xc0d282b101f6)) (q (w 0x169a015c00d001e 0x141400480c7012a 0xac03c80fb07ea 0x5446680270052) (w 0x1a82004c00f001a 0x1a4c31286990b6e 0x139401d80150d06 0x240148089000a))) (q (q (w 0x1a6c007800d0056 0x10404b4005800e 0x15c4b883bd0872 0x1c144ed82430446) (w 0xc338848b10e2 0x26002801500a2 0x14004843f0139 0xb401880151372)) (q (w 0x2c23980768013 0x6e434a827d00de 0x2dc03888290716 0xc33884e10916) (w 0xd2006c0050d42 0x1c440b680650066 0x70c11785a30afa 0x3421f81b50ac6))))) (q (q (q (q (w 0x2435085230c72 0x1a4c33886971372 0x1a0c002848b0006 0x2600a802d0062) (w 0x1400a805b0049 0x1a4c338869700fe 0x5400180090062 0x9aa001c02d000a)) (q (w 0x2bbc3a940098916 0x2c0b4831900ba 0x7041f88625035e 0xee416083eb056a) (w 0x20440cd81590716 0x117c22e8a011592 0x122c29184d111ba 0x1400180790012))) (q (q (w 0x2601680150d26 0x2425b83ad00c1 0x195c002802d0006 0x219403c4003800e) (w 0xbbc001c0050006 0x261018002800b 0xa006c43d0005 0x4ec001400f827e)) (q (w 0x9e09b8002804b 0xa014c1330005 0xc04001402b85b6 0xc61828002805b) (w 0xa019c2710005 0x1cec001403585e6 0xfe3e280028073 0xa020c7e90005)))) (q (q (q (w 0x252c0014043892a 0x1264b98002808b 0xa025ca450005 0x149c001404d8bc2) (w 0x15e57f800280a3 0xa02cc9630005 0x384001405b8d52 0x196169800280bb)) (q (w 0xa033ca4f0005 0x64400140699526 0x1c61b6800280df 0xa039c0a50005) (w 0x2ac00140778152 0x1ee3c4800280f3 0xa03ec2ad0005 0x854001407f83b2))) (q (q (w 0x20e05780028103 0xa011c0230005 0x2cc00140858162 0x23613a8002810f) (w 0xa047c5830005 0x1644001401b8036 0x4600880028123 0x1082001c0210005)) (q (w 0x86267802b0f5a 0x1a84312836f0d29 0x16404f402b8d32 0x25e46e800a812b) (w 0x277434a80830006 0x25a001c6990b8e 0x5b4089807300b6 0x8da001c0030b26))))))) (q (q (q (q (q (q (w 0x1a5c3ab800311ee 0x1fc04f86931372 0x14c0054003812a 0x1a5403d806700e2) (w 0x27d430984151636 0x1a5c3ab88dd00d6 0x1a4c47b80750d42 0x8dc001807f013e)) (q (w 0x140e040038d36 0xb4042804b00ee 0x117405a86ac8097 0x1a5403c879d0016) (w 0x1d40b586471082 0xf202dc69900fe 0x50c3128601072a 0xb401b88dd00b6))) (q (q (w 0x1fc47b804b0d42 0xc21f80378d32 0x8dc349809f012a 0x14e2001c6570d36) (w 0x1bc04f403d800a 0x13b402040038006 0xe003809f0006 0x1a6a020c03110e1)) (q (w 0x233400d40118022 0x28a001c09f0006 0x1fc27384350642 0x23407f404b8006) (w 0x7c00184350126 0x364089808080b7 0x1f403f823d02da 0x1f403f80750006)))) (q (q (q (w 0x164001805a80cf 0xc6427e869480b7 0xc03f832713ba 0xe2c030875680e3) (w 0x1a5c001874100e2 0x170c4dc805b0d32 0x19c432b80df0b1e 0x84c03f86390d26)) (q (w 0x76001801c80c3 0x434a80bd13b9 0x37c2c780170b86 0x1a4c34c89b90e82) (w 0x18e4001807f0ce2 0x195c003806100b6 0x1c4037875680c3 0x170c03e807f00ea))) (q (q (w 0x1a5c34c80670b1e 0x84c030805b00df 0x78c07a40718cae 0x7040e4804300a2) (w 0x1fc0428087000a 0x152c34a40058006 0x1a6c01b801708ca 0x19c2c685f300fa)) (q (w 0x20cc0018699000e 0x1e40234037805a 0xc03f805507a6 0x11940f78020808f) (w 0xcfc25a854b0946 0x84419869a8043 0xdc03280470d2a 0xb434c80050d42))))) (q (q (q (q (w 0x1c4001807d0066 0x1c033858d0be6 0x1632b805b00c2 0x289a010c0030175) (w 0x14c20a804905ca 0x9423a81b30bd2 0x8a43cc4025800e 0x17c42bd89af0946)) (q (w 0x184c2ec85dd0e92 0x12d40128695067e 0x1a6c3ab80210d42 0x1c03f86930006) (w 0x1d0402280410d32 0x12010c697000a 0x2aec46940258082 0x1ef425a838b150a))) (q (q (w 0x2c350845d067e 0xec00086950072 0x1fc34d8017119a 0xdfc34c80310d26) (w 0x1401280450006 0xe40bf40018042 0x43a040118022 0x10c011896a8003)) (q (w 0x1404780fb0036 0x5a000c0030002 0xc01d40058006 0x600a8000802f) (w 0x4c1e987cb0589 0x13400640138006 0x10d41e982a1003e 0xd242e4400d8006)))) (q (q (q (w 0x23449683170016 0x10d400084d9003e 0x145c23584e70006 0x268a00dc003086a) (w 0x12c00583170012 0x10d400f808d0972 0x86a004c4e70006 0x105c53b4021867a)) (q (w 0x2406c86730d9e 0x1b245608093002a 0xc03f86570e86 0x2602c801b001a) (w 0x24001809b00fd 0xc6401080688037 0x23406c80a30016 0x1fc3398093003e))) (q (q (w 0x10d400d800909be 0x1fc21a80ad0006 0x2200dc6570006 0x222004c01b00ae) (w 0x1c0048003001a 0x4c007800a8013 0xc000851f0116 0x12b401789f8801b)) (q (w 0xc245806309c2 0xf84140400f8002 0x167424883170982 0x16c401a852b06d6) (w 0xf422982bf0382 0x115a009c0030002 0x1d5c4dc869300d6 0x1a8420b807f002a)))))) (q (q (q (q (w 0x4c00686970d2a 0xc02f40138012 0x3c00a802a8037 0x2400680130036) (w 0x1ba006c7410cae 0x24006807d06e6 0x3bc1fc8042801b 0x3e00180330002)) (q (w 0x36003800d0cad 0x10ac0018015009d 0x40d483fc8027 0x4e009800c8037) (w 0x5408b848d0d25 0x1894323869500da 0x187c004807f0d32 0x4c006801b0002))) (q (q (w 0x4c00b87168027 0x140064013801a 0xc0d682b8800b 0x1a4a00bc00d0002) (w 0x2a1400a806d0b7e 0x134c34d80170c4a 0x1a6435086950382 0x484009800900fe)) (q (w 0x34000892d0006 0x1c32b8741000a 0xfd408985e4800b 0x1d34077800f0102) (w 0x2400080670b1a 0xc002807d06e6 0x14c2002c657000e 0x26000800301d2)))) (q (q (q (w 0x262006c0410009 0xc00e856f09da 0x260048004801f 0x6844e6805d0021) (w 0x1a8434a80190c4a 0x1fc34b86990d36 0x3c00280310002 0x3400480050062)) (q (w 0x11400240098e82 0x1182003c0070012 0x1c0d18a1b0412 0x260018001000a) (w 0x2407280910015 0x1c0d1803f0062 0x2a003c001000a 0x204013802903a2))) (w 0x1400380e70086 0x10006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h96 h97 h107 h108 h111 h115 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1065,Z2276,Z3826⟩,⟨Z334,(R u82 Z1316 82),(R (R u115 Z2644 115) u123 123),Z4049⟩,⟨Z592,(R u127 Z1592 127),(R Z2909 u128 128),Z592⟩,⟨(R Z775 u111 111),(R Z2005 u111 111),Z3341,(R Z775 u111 111)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1120 82),Z2342,Z3901⟩,⟨Z378,Z1373,(R (R Z2722 u55 55) u61 61),(R (R Z4078 u32 32) u96 96)⟩,⟨Z639,(R u115 (R u107 Z1780 107) 115),Z2965,Z639⟩,⟨Z808,Z2042,Z3540,Z808⟩⟩,⟨⟨(R u65 Z221 65),Z1181,Z2371,Z3940⟩,⟨(R u65 Z446 65),(R Z1441 u96 96),Z2781,Z4140⟩,⟨Z665,Z1881,(R u63 (R u59 Z3019 59) 63),Z665⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2061,Z3682,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z287,Z1235,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3977⟩,⟨Z539,(R Z1498 u125 125),(R u127 (R u115 Z2837 115) 127),Z539⟩,⟨Z721,(R u98 Z1937 98),Z3220,Z721⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3763,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1072 u81 81),(R (R Z2302 u47 47) u61 61),Z3831⟩,⟨Z342,(R u82 Z1328 82),(R (R Z2671 u50 50) u51 51),Z4056⟩,⟨Z599,(R u127 Z1598 127),(R u59 Z2916 59),Z599⟩,⟨Z779,(R Z2010 u111 111),Z3445,Z779⟩⟩,⟨⟨Z159,Z1132,Z2357,Z3908⟩,⟨Z400,Z1384,Z2739,Z4110⟩,⟨Z650,(R u115 (R u107 Z1792 107) 115),(R Z2989 u50 50),Z650⟩,⟨Z816,Z2046,Z3589,Z816⟩⟩,⟨⟨(R u65 Z231 65),Z1192,Z2377,Z3951⟩,⟨(R u65 Z452 65),Z1455,Z2788,Z4163⟩,⟨Z669,Z1888,(R u59 Z3074 59),Z669⟩,⟨(R u115 Z952 115),(R (R Z2088 u33 33) u43 43),Z3703,(R u115 Z952 115)⟩⟩,⟨⟨Z305,Z1267,(R u115 Z2525 115),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u107 Z545 107),Z1509,(R u127 Z2846 127),(R u107 Z545 107)⟩,⟨(R Z746 u47 47),(R u98 Z1944 98),(R (R Z3226 u125 125) u128 128),(R Z746 u47 47)⟩,⟨(R u82 Z1010 82),(R u98 Z2161 98),Z3774,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1094 18),(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨Z346,(R u82 Z1334 82),(R u115 Z2681 115),Z4064⟩,⟨(R Z617 u108 108),(R u98 Z1735 98),Z2946,(R Z617 u108 108)⟩,⟨Z786,Z2019,Z3465,Z786⟩⟩,⟨⟨Z184,Z1160,Z2362,Z3916⟩,⟨Z404,(R Z1392 u123 123),(R Z2752 u125 125),Z4124⟩,⟨Z654,(R u98 Z1826 98),Z2997,Z654⟩,⟨(R Z826 u96 96),Z2053,Z3596,(R Z826 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1214,Z2435,Z3960⟩,⟨Z497,Z1474,Z2795,Z497⟩,⟨Z701,Z1898,(R (R (R Z3120 u108 108) u123 123) u128 128),Z701⟩,⟨(R u115 Z963 115),Z2096,Z3738,(R u115 Z963 115)⟩⟩,⟨⟨Z310,Z1274,(R u115 Z2624 115),(R (R Z4035 u32 32) u96 96)⟩,⟨Z550,Z1534,(R u127 Z2852 127),Z550⟩,⟨(R (R Z750 u31 31) u47 47),Z1955,Z3317,(R (R Z750 u31 31) u47 47)⟩,⟨Z1025,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3801,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1113 82),Z2333,Z3881⟩,⟨Z351,Z1368,Z2691,(R (R Z4074 u32 32) u96 96)⟩,⟨Z628,Z1746,(R (R Z2959 u123 123) u125 125),Z628⟩,⟨Z795,Z2031,Z3496,Z795⟩⟩,⟨⟨Z194,Z1172,Z2367,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u1 Z424 1),Z1429,Z2768,Z4132⟩,⟨Z659,(R u98 Z1841 98),Z3004,Z659⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2057,Z3641,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z275,(R Z1230 u96 96),(R (R Z2460 u47 47) u64 64),Z3969⟩,⟨Z512,Z1490,(R Z2802 u114 114),Z512⟩,⟨Z717,(R Z1903 u97 97),(R (R Z3198 u61 61) u64 64),Z717⟩,⟨(R u18 Z974 18),Z2109,Z3758,(R u18 Z974 18)⟩⟩,⟨⟨Z329,(R Z1285 u81 81),(R u115 Z2633 115),Z4045⟩,⟨(R u107 Z556 107),Z1546,(R (R Z2884 u55 55) u64 64),(R u107 Z556 107)⟩,⟨Z762,(R (R Z1983 u47 47) u55 55),Z3328,Z762⟩,⟨Z1058,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3809,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1069,(R (R Z2297 u47 47) u61 61),Z3827⟩,⟨Z335,(R u82 Z1319 82),(R (R u115 Z2645 115) u123 123),(R (R Z4050 u32 32) u96 96)⟩,⟨Z593,(R u127 Z1594 127),(R Z2910 u128 128),Z593⟩,⟨(R Z776 u111 111),(R Z2006 u111 111),Z3372,(R Z776 u111 111)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),Z2343,Z3902⟩,⟨Z392,Z1375,(R (R Z2724 u55 55) u61 61),Z4104⟩,⟨Z645,(R u107 Z1781 107),Z2966,Z645⟩,⟨Z810,Z2043,Z3542,Z810⟩⟩,⟨⟨(R u65 Z225 65),Z1182,Z2374,Z3944⟩,⟨(R u65 Z447 65),(R Z1442 u96 96),Z2782,Z4158⟩,⟨Z666,Z1882,(R u63 (R u59 Z3025 59) 63),Z666⟩,⟨Z917,Z2062,Z3684,Z917⟩⟩,⟨⟨Z288,(R Z1259 u17 17),(R (R Z2487 u108 108) u128 128),Z3979⟩,⟨(R u107 Z542 107),(R Z1499 u125 125),(R u127 Z2840 127),(R u107 Z542 107)⟩,⟨Z722,(R u98 Z1938 98),Z3222,Z722⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3764,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1076,Z2307,Z3848⟩,⟨Z343,(R u82 Z1329 82),(R u115 Z2678 115),Z4060⟩,⟨(R Z613 u108 108),(R u127 Z1599 127),(R u59 Z2926 59),(R Z613 u108 108)⟩,⟨Z781,Z2011,Z3460,Z781⟩⟩,⟨⟨Z172,(R (R Z1153 u31 31) u55 55),Z2358,Z3909⟩,⟨Z401,(R Z1389 u123 123),(R Z2747 u125 125),Z4111⟩,⟨Z651,(R u34 Z1802 34),Z2992,Z651⟩,⟨Z818,Z2047,Z3591,Z818⟩⟩,⟨⟨(R u65 Z232 65),Z1198,Z2378,Z3952⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),Z2789,Z4164⟩,⟨Z670,Z1892,(R u59 Z3079 59),Z670⟩,⟨Z960,(R u107 Z2091 107),Z3704,Z960⟩⟩,⟨⟨Z307,Z1268,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4025⟩,⟨Z546,Z1510,(R u127 Z2847 127),Z546⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1948 98),(R (R Z3227 u125 125) u128 128),(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3793,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1103 82),(R (R Z2328 u111 111) u125 125),Z3873⟩,⟨Z347,Z1341,(R u115 Z2682 115),(R (R Z4067 u32 32) u96 96)⟩,⟨Z618,(R u98 Z1736 98),Z2947,Z618⟩,⟨Z788,Z2020,Z3467,Z788⟩⟩,⟨⟨Z185,Z1161,Z2363,Z3917⟩,⟨Z405,(R Z1393 u123 123),Z2753,Z4128⟩,⟨Z656,(R u98 Z1828 98),Z2998,Z656⟩,⟨(R Z827 u96 96),Z2054,Z3613,(R Z827 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R (R Z2456 u47 47) u64 64),Z3964⟩,⟨Z498,Z1478,Z2799,Z498⟩,⟨Z707,(R Z1899 u97 97),(R (R Z3121 u108 108) u123 123),Z707⟩,⟨(R Z964 u81 81),(R u107 Z2102 107),Z3739,(R Z964 u81 81)⟩⟩,⟨⟨Z318,Z1277,(R u115 Z2626 115),Z4038⟩,⟨(R u107 Z551 107),Z1535,Z2859,(R u107 Z551 107)⟩,⟨Z751,Z1958,Z3318,Z751⟩,⟨Z1038,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3803,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1114 82),Z2336,Z3895⟩,⟨Z352,Z1369,(R Z2699 u114 114),(R (R Z4075 u32 32) u96 96)⟩,⟨Z630,(R (R (R Z1770 u33 33) u43 43) u51 51),(R (R Z2960 u123 123) u125 125),Z630⟩,⟨Z804,Z2039,Z3500,Z804⟩⟩,⟨⟨(R u1 Z199 1),Z1177,Z2368,Z3928⟩,⟨(R u65 Z434 65),Z1430,(R Z2776 u50 50),Z4136⟩,⟨Z660,(R Z1850 u108 108),(R Z3015 u114 114),Z660⟩,⟨(R u82 Z906 82),Z2058,Z3642,(R u82 Z906 82)⟩⟩,⟨⟨Z277,(R Z1232 u96 96),Z2476,Z3971⟩,⟨Z513,(R Z1495 u125 125),(R Z2804 u114 114),Z513⟩,⟨Z718,(R u34 Z1922 34),(R (R Z3199 u61 61) u64 64),Z718⟩,⟨(R u18 Z983 18),(R Z2115 u97 97),Z3759,(R u18 Z983 18)⟩⟩,⟨⟨Z330,(R Z1286 u81 81),(R u115 Z2636 115),Z4046⟩,⟨(R u107 Z557 107),(R Z1547 u96 96),Z2904,(R u107 Z557 107)⟩,⟨(R Z772 u111 111),(R (R Z1984 u47 47) u55 55),Z3335,(R Z772 u111 111)⟩,⟨Z1059,Z2236,Z3813,Z1059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1070 u81 81),(R (R Z2299 u47 47) u61 61),Z3829⟩,⟨Z340,(R u82 Z1323 82),(R (R u115 Z2646 115) u123 123),Z4053⟩,⟨Z594,(R u127 Z1595 127),Z2912,Z594⟩,⟨Z777,(R Z2008 u111 111),Z3392,Z777⟩⟩,⟨⟨Z146,Z1126,Z2345,(R (R Z3903 u32 32) u96 96)⟩,⟨Z398,Z1379,(R (R Z2726 u55 55) u61 61),Z4105⟩,⟨Z646,(R u115 (R u107 Z1789 107) 115),Z2972,Z646⟩,⟨Z812,Z2044,Z3543,Z812⟩⟩,⟨⟨(R u65 Z226 65),Z1186,Z2375,Z3945⟩,⟨(R u65 Z449 65),(R Z1446 u96 96),Z2783,Z4160⟩,⟨Z667,Z1886,(R u63 (R u59 Z3031 59) 63),Z667⟩,⟨(R (R Z941 u17 17) u51 51),Z2063,Z3686,(R (R Z941 u17 17) u51 51)⟩⟩,⟨⟨(R Z299 u66 66),Z1262,Z2488,Z3980⟩,⟨Z543,Z1500,(R u127 Z2841 127),Z543⟩,⟨Z723,(R u98 Z1942 98),(R (R Z3224 u125 125) u128 128),Z723⟩,⟨(R u82 Z1008 82),(R u98 Z2152 98),Z3769,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1083 18),(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨Z344,(R u82 Z1331 82),(R u115 Z2679 115),Z4061⟩,⟨(R Z614 u108 108),(R Z1600 u96 96),(R u59 Z2927 59),(R Z614 u108 108)⟩,⟨Z782,Z2013,Z3462,Z782⟩⟩,⟨⟨Z174,(R (R Z1154 u31 31) u55 55),Z2359,Z3913⟩,⟨Z402,(R Z1390 u123 123),(R Z2748 u125 125),Z4112⟩,⟨Z652,(R u34 Z1810 34),Z2994,Z652⟩,⟨Z821,Z2051,Z3594,Z821⟩⟩,⟨⟨(R u65 Z233 65),Z1211,Z2379,Z3957⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),Z2793,Z4165⟩,⟨Z671,Z1893,(R (R (R Z3118 u108 108) u123 123) u128 128),Z671⟩,⟨(R u115 Z961 115),(R u107 Z2093 107),Z3733,(R u115 Z961 115)⟩⟩,⟨⟨Z308,Z1271,(R u115 Z2621 115),Z4032⟩,⟨(R u107 Z547 107),Z1532,(R u127 (R u115 Z2849 115) 127),(R u107 Z547 107)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1949 98),(R u127 Z3261 127),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),(R Z2166 u108 108),Z3797,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1107 82),Z2329,Z3874⟩,⟨Z349,(R u59 Z1356 59),(R u115 Z2683 115),(R (R Z4069 u32 32) u96 96)⟩,⟨Z621,(R u98 Z1739 98),Z2948,Z621⟩,⟨Z790,Z2021,Z3488,Z790⟩⟩,⟨⟨(R Z190 u66 66),Z1166,Z2364,Z3918⟩,⟨(R u1 Z417 1),Z1424,Z2755,Z4129⟩,⟨Z657,(R u98 Z1837 98),Z3001,Z657⟩,⟨(R Z828 u96 96),Z2055,Z3635,(R Z828 u96 96)⟩⟩,⟨⟨Z244,Z1224,(R (R Z2458 u47 47) u64 64),Z3965⟩,⟨(R Z509 u66 66),Z1479,(R Z2800 u114 114),(R Z509 u66 66)⟩,⟨Z713,(R Z1900 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128),Z713⟩,⟨Z970,(R u107 Z2103 107),Z3741,Z970⟩⟩,⟨⟨Z320,Z1280,(R u115 Z2630 115),Z4040⟩,⟨(R u107 Z554 107),Z1536,(R (R Z2880 u55 55) u64 64),(R u107 Z554 107)⟩,⟨Z755,(R (R Z1979 u47 47) u55 55),Z3321,Z755⟩,⟨Z1051,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3806,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1115 82),Z2339,Z3896⟩,⟨Z353,Z1370,Z2700,(R (R Z4076 u32 32) u96 96)⟩,⟨Z632,(R u107 Z1777 107),(R (R Z2961 u123 123) u125 125),Z632⟩,⟨Z805,Z2040,Z3536,Z805⟩⟩,⟨⟨(R u1 Z205 1),Z1179,Z2369,Z3931⟩,⟨(R u65 Z437 65),Z1436,(R Z2778 u50 50),Z4137⟩,⟨Z663,Z1852,(R Z3016 u114 114),Z663⟩,⟨(R u82 Z907 82),Z2059,Z3651,(R u82 Z907 82)⟩⟩,⟨⟨Z281,(R Z1233 u96 96),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3972⟩,⟨Z517,(R Z1496 u125 125),(R Z2805 u114 114),Z517⟩,⟨Z719,(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64),Z719⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),Z3761,(R u82 Z997 82)⟩⟩,⟨⟨Z331,(R u18 Z1293 18),(R (R u115 Z2641 115) u123 123),Z4047⟩,⟨(R u107 Z558 107),(R Z1548 u96 96),(R Z2906 u128 128),(R u107 Z558 107)⟩,⟨(R Z773 u111 111),Z1985,Z3337,(R Z773 u111 111)⟩,⟨Z1063,Z2241,Z3816,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1071 u81 81),(R (R Z2300 u47 47) u61 61),Z3830⟩,⟨Z341,(R u82 Z1325 82),Z2647,Z4055⟩,⟨Z597,(R u127 Z1597 127),(R u59 Z2915 59),Z597⟩,⟨Z778,(R Z2009 u111 111),Z3395,Z778⟩⟩,⟨⟨Z158,Z1129,Z2356,Z3906⟩,⟨Z399,Z1381,Z2732,Z4109⟩,⟨Z647,(R u107 Z1790 107),Z2978,Z647⟩,⟨Z814,Z2045,Z3553,Z814⟩⟩,⟨⟨(R u65 Z227 65),Z1189,Z2376,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u65 Z450 65),Z1447,Z2787,Z4161⟩,⟨Z668,Z1887,Z3071,Z668⟩,⟨(R u115 Z950 115),Z2064,Z3688,(R u115 Z950 115)⟩⟩,⟨⟨Z300,Z1265,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z4017⟩,⟨Z544,Z1507,(R u127 (R u115 Z2843 115) 127),Z544⟩,⟨Z724,(R u98 Z1943 98),(R (R Z3225 u125 125) u128 128),Z724⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3773,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1087 18),(R (R Z2325 u111 111) u125 125),Z3866⟩,⟨Z345,(R u82 Z1332 82),(R u115 Z2680 115),Z4063⟩,⟨(R Z616 u108 108),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u59 Z2928 59),(R Z616 u108 108)⟩,⟨Z784,Z2016,Z3464,Z784⟩⟩,⟨⟨Z176,(R (R Z1155 u31 31) u55 55),Z2361,Z3914⟩,⟨Z403,(R Z1391 u123 123),(R Z2750 u125 125),Z4113⟩,⟨Z653,(R u34 Z1813 34),Z2995,Z653⟩,⟨(R Z824 u96 96),Z2052,Z3595,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1212,Z2380,Z3959⟩,⟨Z489,(R (R Z1473 u31 31) u61 61),Z2794,Z4167⟩,⟨Z687,Z1894,(R (R Z3119 u123 123) u128 128),Z687⟩,⟨(R u115 Z962 115),(R u107 Z2094 107),Z3735,(R u115 Z962 115)⟩⟩,⟨⟨Z309,Z1273,(R u115 Z2623 115),Z4034⟩,⟨(R u107 Z548 107),Z1533,(R u127 (R u115 Z2850 115) 127),(R u107 Z548 107)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1950 98),(R (R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127) u128 128),(R (R Z749 u31 31) u47 47)⟩,⟨Z1023,(R u107 Z2211 107),Z3800,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1109 82),Z2332,Z3875⟩,⟨Z350,(R u59 Z1357 59),Z2690,(R (R Z4070 u32 32) u96 96)⟩,⟨Z622,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,Z622⟩,⟨Z792,Z2026,Z3489,Z792⟩⟩,⟨⟨(R Z191 u66 66),Z1167,Z2365,Z3919⟩,⟨(R u1 Z421 1),Z1428,Z2767,Z4131⟩,⟨Z658,(R u98 Z1838 98),Z3003,Z658⟩,⟨(R Z829 u96 96),Z2056,Z3639,(R Z829 u96 96)⟩⟩,⟨⟨(R Z272 u2 2),Z1227,(R (R Z2459 u47 47) u64 64),(R (R Z3966 u32 32) u96 96)⟩,⟨(R Z510 u66 66),Z1484,(R Z2801 u114 114),(R Z510 u66 66)⟩,⟨Z715,(R Z1901 u97 97),Z3177,Z715⟩,⟨(R u18 Z971 18),(R u107 Z2106 107),Z3756,(R u18 Z971 18)⟩⟩,⟨⟨Z328,(R Z1282 u81 81),(R u115 Z2632 115),Z4041⟩,⟨Z555,Z1545,(R (R Z2883 u55 55) u64 64),Z555⟩,⟨Z756,(R (R Z1982 u47 47) u55 55),Z3327,Z756⟩,⟨Z1057,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3808,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1119 82),Z2341,Z3897⟩,⟨Z377,Z1372,(R (R Z2721 u55 55) u61 61),(R (R Z4077 u32 32) u96 96)⟩,⟨Z634,(R u115 Z1778 115),(R (R Z2964 u123 123) u125 125),Z634⟩,⟨Z807,Z2041,Z3538,Z807⟩⟩,⟨⟨(R u1 Z212 1),Z1180,Z2370,Z3936⟩,⟨(R u65 Z443 65),Z1440,(R Z2779 u50 50),Z4139⟩,⟨Z664,Z1866,(R Z3017 u114 114),Z664⟩,⟨(R u82 Z910 82),Z2060,Z3680,(R u82 Z910 82)⟩⟩,⟨⟨Z282,(R Z1234 u96 96),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3976⟩,⟨Z518,(R Z1497 u125 125),(R u127 Z2834 127),Z518⟩,⟨Z720,(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),Z720⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3762,(R u82 Z998 82)⟩⟩,⟨⟨Z332,(R u18 Z1306 18),(R (R u115 Z2642 115) u123 123),Z4048⟩,⟨Z559,(R Z1552 u96 96),(R Z2907 u128 128),Z559⟩,⟨(R Z774 u111 111),Z1990,Z3339,(R Z774 u111 111)⟩,⟨Z1064,Z2242,Z3823,Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
