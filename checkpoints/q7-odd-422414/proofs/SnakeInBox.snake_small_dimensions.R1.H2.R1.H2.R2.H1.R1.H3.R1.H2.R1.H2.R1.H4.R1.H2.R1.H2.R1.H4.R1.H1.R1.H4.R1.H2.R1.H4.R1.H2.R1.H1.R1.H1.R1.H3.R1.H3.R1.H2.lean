import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2546947 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 101717107859607) (lf 53332287348809) (lf 3522871)) (node (lf 14698143899) (lf 864795044787683484) (lf 53332555800657) (lf 3539303)) (node (lf 127005875364007) (lf 14564335817) (lf 1062978719843958954) (lf 1572928)) (node (lf 35737416622125) (lf 114912858316945) (lf 1121530463204868280) (lf 117661569302606))) (node (node (lf 13892968607) (lf 11511308765289750364200) (lf 51133398212635) (lf 3506497)) (node (lf 18144022454295) (lf 35738222010401) (lf 1859683) (lf 3359091)) (node (lf 15637749897) (lf 129207314784459) (lf 202317387923504) (lf 123155772080156)) (node (lf 106114751783057) (lf 14430150867) (lf 3187075) (lf 126458870415456))) (node (node (lf 1466523) (lf 11584834534455803985946) (lf 6510321755) (lf 3440975)) (node (lf 35736342732817) (lf 1679561) (lf 128108608643239) (lf 3391869)) (node (lf 128654538801323) (lf 13758980237) (lf 133605831098546) (lf 100067235512366)) (node (lf 16308936883) (lf 14564368595) (lf 3490077) (lf 16308936883))) (node (node (lf 32437673631771) (lf 4094124085) (lf 1008927827197329612) (lf 3244381)) (node (lf 1482921) (lf 127008023060679) (lf 136904835915945) (lf 100065222246416)) (node (lf 12684992653) (lf 1712209) (lf 136355885252788) (lf 113262180548666)) (node (lf 12416622741) (lf 12617996333166656897094) (lf 3162411) (lf 12416622741)))) (node (node (node (lf 13423149193) (lf 101167352135830) (lf 66526963769417) (lf 3326265)) (node (lf 33537319477275) (lf 4362592311) (lf 12986944728738600517712) (lf 3391851)) (node (lf 1384489) (lf 50033081294923) (lf 7315742797) (lf 1835104)) (node (lf 35737416622097) (lf 123709085556881) (lf 7315628093) (lf 128656685744206))) (node (node (lf 13825851550) (lf 136902151184567) (lf 12765570287405265141786) (lf 3195205)) (node (lf 10551960982613777399830) (lf 11806208975238779568160) (lf 194621209395299) (lf 3309941)) (node (lf 58827831877675) (lf 128657491853515) (lf 64329148555315) (lf 136349911810076)) (node (lf 32439284441139) (lf 133605361377491) (lf 3285391) (lf 128658296356966))) (node (node (lf 12147990677) (lf 102816351084699) (lf 6241869853) (lf 3244369)) (node (lf 88521357631633) (lf 1630279) (lf 1044962122311188646) (lf 3539325)) (node (lf 4094009387) (lf 15906480269) (lf 66528306159669) (lf 133052584837166)) (node (lf 16308986035) (lf 16443449557) (lf 3473695) (lf 16308986035))) (node (node (lf 50029859659787) (lf 4362575917) (lf 1008927826794610844) (lf 3408225)) (node (lf 30239724216359) (lf 126458200129735) (lf 59930564976683) (lf 117657408552976)) (node (lf 1433647) (lf 5436465225) (lf 66528305946681) (lf 126456320278586)) (node (lf 16443154581) (lf 119311441748167) (lf 3359023) (lf 16443154581)))) (node (node (node (lf 112710479126669) (lf 35737953558581) (lf 123709622509769) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 4228341807) (lf 12986944727638820388896) (lf 3285391)) (node (lf 7046897705) (lf 50033081278475) (lf 130307900154029) (lf 2031736)) (node (lf 4362477609) (lf 50033618231379) (lf 208914457788476) (lf 123159664394326))) (node (node (lf 14027071633) (lf 1116998273120780456) (lf 120960977617098) (lf 3342661)) (node (lf 87971601793174) (lf 106115557171361) (lf 16242262243) (lf 3408249)) (node (lf 10994520702001000833034) (lf 6241755211) (lf 1666395641519816754) (lf 113260301500446)) (node (lf 1378133375436881971) (lf 1744981) (lf 3416479) (lf 136355146301546))) (node (node (lf 47830836371463) (lf 103366643761306) (lf 105180088500219139439820828) (lf 3473751)) (node (lf 123705863954577) (lf 56630687899719) (lf 8121032807) (lf 3441023)) (node (lf 7315267629) (lf 12322848423588720623686) (lf 8121131061) (lf 113261912113206)) (node (lf 4094107701) (lf 1761367) (lf 3195173) (lf 4094107701))) (node (node (lf 10404369013426366930954) (lf 95507501207548606221221916) (lf 6510338079) (lf 3514795)) (node (lf 56628540203047) (lf 7047028807) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 1360121175547961382) (lf 6510223437) (lf 1693419988130136120) (lf 113262583201856)) (node (lf 31339772796967) (lf 118761685926086) (lf 3211569) (lf 31339772796967)))) (node (node (node (lf 112161730035853) (lf 66524279136297) (lf 1794139) (lf 3375425)) (node (lf 6936696433977169445004) (lf 4228243487) (lf 15101272273) (lf 3457393)) (node (lf 15637749927) (lf 12175328513094859710474) (lf 7315529777) (lf 105563585773596)) (node (lf 106114751783085) (lf 1522266157846528083) (lf 2040001) (lf 126458467762266))) (node (node (lf 1728661) (lf 33539064422427) (lf 120410617757850) (lf 3244363)) (node (lf 53328528793629) (lf 12953526433) (lf 1612345848116297766) (lf 3539321)) (node (lf 129204361732267) (lf 7315628109) (lf 134156727894226) (lf 126454441230366)) (node (lf 12282405043) (lf 6241853525) (lf 3547567) (lf 12282405043))) (node (node (lf 14429708439) (lf 35738222026805) (lf 121510733455517) (lf 3359067)) (node (lf 1008911880453062800) (lf 12027664488512367419398) (lf 8121032777) (lf 1179664)) (node (lf 11611234445) (lf 14027448523) (lf 136905641074869) (lf 126456051843126)) (node (lf 12416622771) (lf 52232775720983) (lf 3326245) (lf 12416622771))) (node (node (lf 12550643867) (lf 103916399665309) (lf 6376054863) (lf 3342691)) (node (lf 10847144912192706764806) (lf 14027399367) (lf 129758144512202) (lf 1294366)) (node (lf 11879702695) (lf 53331750363153) (lf 16712016089) (lf 126456722931776)) (node (lf 11437260579666835947542) (lf 118211594469526) (lf 3359031) (lf 11437260579666835947542))))) (node (node (node (node (lf 2617434119) (lf 100617327796375) (lf 66526963769431) (lf 3211577)) (node (lf 120409073901723) (lf 864795044787617948) (lf 53332555800609) (lf 3309929)) (node (lf 100067236446375) (lf 15638143177) (lf 129207784521898) (lf 1687630)) (node (lf 3288719405) (lf 123709085573321) (lf 7852630109) (lf 119860592590926))) (node (node (lf 11678236816) (lf 106115288719541) (lf 12765570287955625001034) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 35738221944865) (lf 63229100089443) (lf 3391859)) (node (lf 8560118009301034123400) (lf 129207314800843) (lf 202317119488048) (lf 126454307012636)) (node (lf 106114751766673) (lf 133605361361107) (lf 3195139) (lf 128657893703776))) (node (node (lf 1728667) (lf 11584834533905444192282) (lf 53332555816989) (lf 3457359)) (node (lf 53328528777233) (lf 1745097) (lf 127008828350631) (lf 3416479)) (node (lf 128655344107691) (lf 14832771277) (lf 2007157) (lf 105564793733166)) (node (lf 12550856883) (lf 14832804051) (lf 3359007) (lf 12550856883))) (node (node (lf 50029859676187) (lf 4094124077) (lf 1008927827197329564) (lf 3342685)) (node (lf 1482925) (lf 127008023109831) (lf 128108541313192) (lf 102264245534736)) (node (lf 15906349229) (lf 53331750412365) (lf 2039929) (lf 117660227125306)) (node (lf 16443187381) (lf 12617996333166656897046) (lf 3244331) (lf 16443187381)))) (node (node (node (lf 2885902347) (lf 101167352037526) (lf 12691900403601495457864) (lf 3359035)) (node (lf 51129505521691) (lf 4362592303) (lf 12986944728738600517664) (lf 3457387)) (node (lf 3288670247) (lf 58829174317131) (lf 7315742765) (lf 1884262)) (node (lf 4362477615) (lf 123709085524113) (lf 208914994790492) (lf 133054732320846))) (node (node (lf 1187857) (lf 136901614297257) (lf 121510733439179) (lf 3227973)) (node (lf 88521357615255) (lf 11806208975238779502624) (lf 133606435250403) (lf 3342709)) (node (lf 32438747488267) (lf 128657491869899) (lf 64329148424243) (lf 100066161770526)) (node (lf 63225610018867) (lf 14698602707) (lf 3293443) (lf 133056342933606))) (node (node (lf 116560313417877) (lf 846779546229620890) (lf 6510321749) (lf 3342675)) (node (lf 106113677910173) (lf 47834058006599) (lf 127558852591782) (lf 3359103)) (node (lf 7315234859) (lf 8707854109071898132620) (lf 7852679253) (lf 136351119769646)) (node (lf 1482805) (lf 14564368533) (lf 3490079) (lf 1482805))) (node (node (lf 50031738740763) (lf 4362575901) (lf 6510338139) (lf 3440993)) (node (lf 56628003282983) (lf 1646665) (lf 58830516477995) (lf 119856431841296)) (node (lf 26941189349415) (lf 6510223439) (lf 66527500640313) (lf 128655343566906)) (node (lf 9002857885867424759956) (lf 119311441748119) (lf 3457327) (lf 9002857885867424759956)))) (node (node (node (lf 94568470151309) (lf 66524279136309) (lf 136904298930391) (lf 3244349)) (node (lf 121508719730843) (lf 4228341791) (lf 15101305049) (lf 3375473)) (node (lf 11879653543) (lf 58829174300683) (lf 15906472108) (lf 86871887822876)) (node (lf 3288670225) (lf 63227757764691) (lf 778303) (lf 128657222615126))) (node (node (lf 7674638256168252833928) (lf 1116998273120764072) (lf 990912328639266970) (lf 3211591)) (node (lf 1318945) (lf 12953559225) (lf 1892455) (lf 3424633)) (node (lf 10994736874783114616842) (lf 6241787981) (lf 1666395641519685682) (lf 117658348077086)) (node (lf 1378164161762459699) (lf 5973385299) (lf 3449251) (lf 136355683172466))) (node (node (lf 47832447049751) (lf 846779546229620890) (lf 123709890978005) (lf 3490135)) (node (lf 123708011454623) (lf 56630687948871) (lf 7047274569) (lf 3473791)) (node (lf 7315365933) (lf 1504253957957607498) (lf 13724918087124272185396) (lf 117659958689846)) (node (lf 3825639445) (lf 52232775721043) (lf 3227941) (lf 3825639445))) (node (node (lf 10671595675) (lf 106115557187765) (lf 6376087639) (lf 3539297)) (node (lf 56628003266567) (lf 5973352521) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 1360121175480811558) (lf 53331750395921) (lf 1693419987324829752) (lf 117660629778496)) (node (lf 31339772796951) (lf 972895731106496662) (lf 3162419) (lf 31339772796951)))) (node (node (node (lf 11745353873) (lf 66524816023605) (lf 52233044189267) (lf 3408193)) (node (lf 8117288054694580748428) (lf 1581121) (lf 15101272225) (lf 3482023)) (node (lf 12416589993) (lf 12175328519691929477130) (lf 7047094321) (lf 113260167282716)) (node (lf 97318524526737) (lf 1522279352254496851) (lf 1843393) (lf 128657491050586))) (node (node (lf 1269911) (lf 32439015923739) (lf 1810525) (lf 3342667)) (node (lf 35736342749201) (lf 869298094524989600) (lf 1612345848116068390) (lf 3187075)) (node (lf 129205167038635) (lf 14027432139) (lf 134156727894194) (lf 128653464518686)) (node (lf 133602945179827) (lf 7852466261) (lf 3383707) (lf 133602945179827))) (node (node (lf 14429905047) (lf 35738222026797) (lf 121510733389981) (lf 3391835)) (node (lf 434221) (lf 12027736550504451858438) (lf 8121032745) (lf 85771570872336)) (node (lf 15906218155) (lf 14027448519) (lf 136355885498580) (lf 128655075131446)) (node (lf 12685058227) (lf 48934106488855) (lf 3162407) (lf 12685058227))) (node (node (lf 14698127515) (lf 103916399599773) (lf 6376054815) (lf 3359079)) (node (lf 100617059377319) (lf 14564270279) (lf 129758144512170) (lf 1425454)) (node (lf 11745452199) (lf 6510223377) (lf 16712016057) (lf 128655746220096)) (node (lf 11437260579666835849238) (lf 1777753) (lf 3408183) (lf 11437260579666835849238))))) (node (node (node (node (lf 4764917767) (lf 828762948696850582) (lf 66526426882121) (lf 3277113)) (node (lf 14698373275) (lf 864795044384964764) (lf 53332555735073) (lf 3342697)) (node (lf 126455515512999) (lf 15638012041) (lf 1941613) (lf 1753174)) (node (lf 35737416622121) (lf 114912858284177) (lf 7852630077) (lf 123159127523406))) (node (node (lf 13825720464) (lf 136901614297269) (lf 12765570287955625000986) (lf 3547567)) (node (lf 10551960982613844549658) (lf 35737953509409) (lf 194620672491619) (lf 3424627)) (node (lf 1400875) (lf 119860593524939) (lf 1990771) (lf 128653330300956)) (node (lf 106114751733905) (lf 14698586323) (lf 3227907) (lf 133055940280416))) (node (node (lf 1728691) (lf 103916399648939) (lf 6241869909) (lf 3490127)) (node (lf 53330676293661) (lf 1745101) (lf 127558852821190) (lf 3441021)) (node (lf 1417261) (lf 15906611405) (lf 8121131123) (lf 119858445107246)) (node (lf 133603213631667) (lf 16443416787) (lf 3408159) (lf 133603213631667))) (node (node (lf 50031738724379) (lf 4094124061) (lf 1008927827197264028) (lf 3318163)) (node (lf 12081004712) (lf 117661570236615) (lf 136355079848104) (lf 105562780467216)) (node (lf 15906218125) (lf 5436465229) (lf 66528306077785) (lf 119859250413626)) (node (lf 12685058197) (lf 12617996333166656798742) (lf 3309867) (lf 12685058197)))) (node (node (node (lf 5033385995) (lf 100617260679318) (lf 123709622509781) (lf 3391803)) (node (lf 51131384602653) (lf 4362592287) (lf 12986944728738600452128) (lf 3506539)) (node (lf 3825541159) (lf 58829979623499) (lf 893005) (lf 1917034)) (node (lf 3288719377) (lf 1008921229322191048) (lf 208914994790460) (lf 136353267253326))) (node (node (lf 44533509529617) (lf 1116998273120780468) (lf 121510733439131) (lf 3260741)) (node (lf 10805829787) (lf 11806208975238511067168) (lf 15705358563) (lf 3252619)) (node (lf 58827831894059) (lf 1679437) (lf 63228563054643) (lf 102265185058846)) (node (lf 63225878454323) (lf 16309215443) (lf 3326211) (lf 136354877866086))) (node (node (lf 1237015) (lf 103366643826858) (lf 6510321741) (lf 3359063)) (node (lf 123705863954589) (lf 56630151028807) (lf 127008761233574) (lf 3383707)) (node (lf 4094042157) (lf 1695823) (lf 7852679221) (lf 102266795671606)) (node (lf 3825639475) (lf 16443482325) (lf 3522847) (lf 3825639475))) (node (node (lf 50031738707979) (lf 4094074909) (lf 6510338135) (lf 3473761)) (node (lf 56628540153895) (lf 5436416071) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 11142112670088899674150) (lf 53331750412305) (lf 1693419988130267224) (lf 133053390143546)) (node (lf 1499191) (lf 119311441649815) (lf 3506479) (lf 1499191)))) (node (node (node (lf 112160656195725) (lf 35737953558569) (lf 136903762043081) (lf 3277117)) (node (lf 103914654638229) (lf 4228309039) (lf 15101305041) (lf 3408241)) (node (lf 12416524455) (lf 58829979607051) (lf 7315726417) (lf 100066027552796)) (node (lf 4362477585) (lf 63228026200147) (lf 25636356158) (lf 136353804124246))) (node (node (lf 1237141) (lf 1531963) (lf 120960977617050) (lf 3342663)) (node (lf 18144022470673) (lf 12953559201) (lf 57731273482279) (lf 3449251)) (node (lf 10994736881380184383498) (lf 7315529805) (lf 1666395090623021106) (lf 119857371365406)) (node (lf 1378164162030895155) (lf 6241820755) (lf 3482023) (lf 1378164162030895155))) (node (node (lf 47832446984199) (lf 102816283967642) (lf 123709890977997) (lf 3539287)) (node (lf 106113677893777) (lf 47834057990151) (lf 7047274537) (lf 3506559)) (node (lf 11879686315) (lf 1504253957957607494) (lf 136905641320661) (lf 119858981978166)) (node (lf 7852204085) (lf 48934106587207) (lf 3260709) (lf 7852204085))) (node (node (lf 102815008792731) (lf 106115557187757) (lf 6376087631) (lf 3162467)) (node (lf 56628540137479) (lf 7047094345) (lf 130307900137643) (lf 136349106503696)) (node (lf 97318524510375) (lf 5436448785) (lf 16712114393) (lf 119859653066816)) (node (lf 30239992635415) (lf 118761685926038) (lf 3277107) (lf 30239992635415)))) (node (node (node (lf 13892837521) (lf 66524816023593) (lf 51133398278219) (lf 3440961)) (node (lf 8117414157133615939732) (lf 35738356260913) (lf 15101206689) (lf 3506545)) (node (lf 15637815465) (lf 120410416455883) (lf 202317388120144) (lf 117658213859356)) (node (lf 106114751783081) (lf 120410953392339) (lf 16644833472) (lf 133055537627226))) (node (node (lf 1466519) (lf 11584834534455804051498) (lf 53332555817045) (lf 3359055)) (node (lf 53328528793617) (lf 630857) (lf 1612345298024710182) (lf 3219847)) (node (lf 129205167055019) (lf 14832738507) (lf 134156727763122) (lf 133051511095326)) (node (lf 12550840499) (lf 5973385237) (lf 3244315) (lf 12550840499))) (node (node (lf 118209782210711) (lf 35738222026781) (lf 123709890928797) (lf 3473755)) (node (lf 160532187676712) (lf 118211393167559) (lf 13282196222757367775272) (lf 86871082516496)) (node (lf 12685025453) (lf 13893198023) (lf 136355885498548) (lf 136351656640566)) (node (lf 16443154611) (lf 52232641470487) (lf 3211559) (lf 16443154611))) (node (node (lf 120409073885339) (lf 106115557138589) (lf 6375989279) (lf 3424615)) (node (lf 127005338443943) (lf 15638012103) (lf 1062978719843958954) (lf 1490998)) (node (lf 96768768688294) (lf 101553310987325458780586000) (lf 16711884985) (lf 133053792796736)) (node (lf 11437260579116744491030) (lf 53332287348821) (lf 3424567) (lf 11437260579116744491030))))) (node (node (node (node (lf 4765048839) (lf 101167352135846) (lf 66526963769429) (lf 3309881)) (node (lf 1286173) (lf 4362592315) (lf 53332287299617) (lf 3359083)) (node (lf 126456052383911) (lf 1663051) (lf 893035) (lf 1785946)) (node (lf 3288719401) (lf 123709085573265) (lf 7852499005) (lf 126457662455886))) (node (node (lf 13825851536) (lf 106115288719529) (lf 12765570287955624935450) (lf 3178821)) (node (lf 10551960982613844549654) (lf 11806208975238779568176) (lf 194621209362531) (lf 3506547)) (node (lf 32438747504683) (lf 128656686547147) (lf 64329148555347) (lf 133051376877596)) (node (lf 1466419) (lf 16309199059) (lf 3260675) (lf 136354475212896))) (node (node (lf 945853788618670228) (lf 103916399583387) (lf 6241869901) (lf 3539279)) (node (lf 53330676293649) (lf 14228750536) (lf 127558852821158) (lf 3473789)) (node (lf 3288703019) (lf 14832738445) (lf 66528306159701) (lf 123156980039726)) (node (lf 16308953267) (lf 14832836821) (lf 3440927) (lf 16308953267))) (node (node (lf 32437673615371) (lf 4362575925) (lf 995415378645057692) (lf 3375457)) (node (lf 1368103) (lf 126457663258823) (lf 1925227) (lf 113259361976336)) (node (lf 8707709976289488486540) (lf 53331750412361) (lf 66528306077753) (lf 123157785346106)) (node (lf 16443220149) (lf 12617996332616565440534) (lf 3326251) (lf 16443220149)))) (node (node (node (lf 5033517067) (lf 1515577) (lf 136903762043093) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 12986944728738332016672) (lf 3539307)) (node (lf 3825606697) (lf 58829979639883) (lf 892973) (lf 1982578)) (node (lf 4362477613) (lf 1728595) (lf 208914994659388) (lf 119861129461846))) (node (node (lf 14026940557) (lf 1116994424628740264) (lf 120410684874907) (lf 3293509)) (node (lf 10805829783) (lf 11806208974138999439392) (lf 16242229475) (lf 3375481)) (node (lf 58827831861259) (lf 5436448843) (lf 1666395641519816786) (lf 105563719991326)) (node (lf 63225878470707) (lf 16309248211) (lf 3350935) (lf 133056611369066))) (node (node (lf 30238650327047) (lf 103366643826842) (lf 6510321693) (lf 3424599)) (node (lf 106113677910161) (lf 43435608825863) (lf 1908841) (lf 3408255)) (node (lf 3288702989) (lf 12322848423588720623686) (lf 8121131093) (lf 105565330604086)) (node (lf 7852171315) (lf 9003002018649834406036) (lf 3178789) (lf 7852171315))) (node (node (lf 10404368998033204142090) (lf 4094009373) (lf 6510338127) (lf 3490145)) (node (lf 30239724199943) (lf 5973286983) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 1360121175547961386) (lf 5436465169) (lf 1693419988130267192) (lf 136351925076026)) (node (lf 34638441930803) (lf 118211661586583) (lf 3522863) (lf 34638441930803)))) (node (node (node (lf 112161729937549) (lf 66524816023607) (lf 1117015867454554312) (lf 3350935)) (node (lf 121508719763613) (lf 4228309023) (lf 15101304993) (lf 3441009)) (node (lf 11342766217) (lf 12175256455500821782538) (lf 7315726385) (lf 102265050841116)) (node (lf 91880723694654925561987088) (lf 63228026216531) (lf 2040033) (lf 123159932829786))) (node (node (lf 1466517) (lf 33539064487979) (lf 120960977551514) (lf 3162443)) (node (lf 35736342749213) (lf 12953526449) (lf 1612345848116297798) (lf 3473785)) (node (lf 102816082665643) (lf 5436448781) (lf 133605898215603) (lf 123155906297886)) (node (lf 102816619602099) (lf 7852433491) (lf 3514795) (lf 102816619602099))) (node (node (lf 12282224791) (lf 1548349) (lf 123709890977949) (lf 3211609)) (node (lf 123705863938193) (lf 56630151012359) (lf 66527500755017) (lf 3539327)) (node (lf 12684992683) (lf 1504253957890457670) (lf 136905641320629) (lf 123157516910646)) (node (lf 7852236853) (lf 48934106587159) (lf 3309861) (lf 7852236853))) (node (node (lf 120407194837147) (lf 106115557187741) (lf 6376087583) (lf 3309923)) (node (lf 10847144907794660253702) (lf 7047159881) (lf 129207851638955) (lf 1277980)) (node (lf 11879702699) (lf 6510223433) (lf 16712114361) (lf 123158187999296)) (node (lf 11437260579666835947558) (lf 118761685827734) (lf 3326259) (lf 11437260579666835947558)))) (node (node (node (lf 13892968593) (lf 11511056563710617616424) (lf 51133398278171) (lf 3473729)) (node (lf 1302559) (lf 35738222010417) (lf 1013430876934635680) (lf 3539313)) (node (lf 15637881001) (lf 129206509478091) (lf 202317388120112) (lf 119857237147676)) (node (lf 97318524493969) (lf 133605092925651) (lf 3162371) (lf 136354072559706))) (node (node (lf 1728663) (lf 11584834534455804051482) (lf 53332555817037) (lf 3408207)) (node (lf 53330676293663) (lf 178126521466952) (lf 128108608643271) (lf 3375485)) (node (lf 102266259734699) (lf 15906480331) (lf 1099011914909499570) (lf 136350046027806)) (node (lf 133603213615283) (lf 7852499029) (lf 3293467) (lf 133603213615283))) (node (node (lf 1269787) (lf 4362575931) (lf 123709890863261) (lf 3490139)) (node (lf 1417385) (lf 127007486189767) (lf 136904835915977) (lf 95667175669776)) (node (lf 15906250925) (lf 114363102478534) (lf 134706416484532) (lf 105565599039546)) (node (lf 12685090997) (lf 47834326425623) (lf 3309863) (lf 12685090997))) (node (node (lf 12550660251) (lf 106115557073053) (lf 1843297) (lf 3457383)) (node (lf 127005875314855) (lf 13490512009) (lf 129758144315562) (lf 1523770)) (node (lf 1450033) (lf 123709085573325) (lf 136904835801273) (lf 136352327729216)) (node (lf 101717107957927) (lf 66526426882133) (lf 3473719) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed6376818d0e8d 0x1ede0c681950e85 0x1edc36f818b0dc9 0xdac237834e8dbf) (w 0x1ee618082c68f6f 0x18643ddc6cd0cf5 0x170e36685c28f7b 0x13443d347bf8c32)) (q (w 0x134438547c18f42 0x1f1636686188f87 0x1ada3e3c03b049d 0x1ade33f856f0b6a) (w 0x1882311c5b90c45 0x1f262e582ad0b6e 0x18743e5c6b50d65 0x1acc35a86968c3b))) (q (q (w 0x1f360ca82ac8d2f 0x13123e7c06b0ecd 0x1b342f447d18956 0xa2c14487408fa7) (w 0x1acc35a866a8fab 0x1f5e268856c8d67 0x1f663cc806b0ed1 0x29c3edc5c30ccd)) (q (w 0x1f7e36a85948fbb 0x1f8605385cb0b6e 0x1f8e2dd86cb0b29 0x199a3f2c6cd0d5d) (w 0x1b3436547e78d9a 0x16543f5c6670fd3 0x1aba3f7c48f0fdb 0x1b3430547f18f76)))) (q (q (q (w 0x1fce1bd86ee8c17 0x19fa3fac37b0db9 0x1fa435747f78b6a 0x1fe63eb87e98b2a) (w 0x17e22f4c7c50bd1 0xc8c21847e58fca 0x1ade35b84b88ff7 0x1a4a3fec11909c9)) (q (w 0x200636587ff8d9a 0xe061c08385058d 0x2942e6c5b90b99 0x200e2ca86d700d6) (w 0x822402c0f102d9 0x7141264807838a 0x202e0c582ac9013 0x1722406c7e90ae1))) (q (q (w 0x1b8a407c5eb0d36 0x840824811803a 0x82410681151027 0x205e0268208902b) (w 0x20663a782970e5d 0x29240dc0810869 0x47c103481d80d6 0x5ba40fc0ff0996)) (q (w 0x2ec3764821825a 0x15ac2914823817e 0x17ce35d85f2904b 0x209e06e81b30b9e) (w 0xa9a414c21703ed 0x78c2b0482b84be 0x1544130858c905b 0x61c26d851e905f))))) (q (q (q (q (w 0x14743ff867a9063 0x20ce28384d10976 0x13442b986970a3d 0x175406e46978a0e) (w 0x1ab431548358b52 0x114415f86610c57 0x20de08084c68cc3 0xa3415587bf014d)) (q (w 0x16a431682be9073 0x20ee0e1824e8c5b 0x20f636086c30cd1 0x1d063a080210ea1) (w 0x19ba41fc2870555 0x188631088418ce2 0x1a6c3214843891a 0x191633886448c87))) (q (q (w 0x16cc2fe48458bda 0x1b04361861a8bfb 0x1962423c2ab0c37 0x212e33388498d9a) (w 0x1d92306c6c30c19 0x1afa426c07900f6 0x16bc318484f9092 0xb1a428c5d9057e)) (q (w 0xb8c1af48538706 0x214e22a885290ab 0xfc2368c6d10b29 0x843c148578752) (w 0x11e43c747458e8a 0x16d42f5485988ea 0x217630f817110b7 0x217e3c280210e8d)))) (q (q (q (w 0x1e02430c37f058d 0x1cca431c73108f6 0x218e431847d08f2 0x15c22fcc6cd0bf1) (w 0x17e430c461d8c3a 0x21960d3823e8bf3 0x171c327c6b50c9d 0x1936366864c90cf)) (q (w 0x1b4a434c5fd0b8d 0x17ae2ca85eb0d36 0x16e42f7486b82e2 0x21b632786408bdf) (w 0x1d72437c1010419 0x1d4e3ab87530806 0x1b02438c64d0ccd 0x16dc2e548738d86))) (q (q (w 0x1ddc10b87a68b97 0x1af42e848758eae 0x1232301c0dd0c06 0x3922dbc5b70cde) (w 0x16a42fa48778332 0xafa0dac5d5036a 0x16bc2ec45a98c4e 0x74c31885af81ba)) (q (w 0xa2439541d3857e 0x17660ce88768bab 0x199a2e8c5d101b9 0x21e60b888778fa6) (w 0x1d0a43dc3ab07e9 0x1d3c0108743852a 0xa243a0487d8ee2 0x13fa3a0c87d0516)))))) (q (q (q (q (q (w 0xa243ab487d827a 0x714387487f8eee 0x220e41e84909103 0x13ea442c46f0e05) (w 0x217415548878956 0x222604080b090bb 0x199c445c6cd0c79 0x196a447c355111b)) (q (w 0x12ac2a048918d86 0x225633e84ba9127 0x225244bc6430b91 0x1fdc32845b38b66) (w 0x1902328c3e50976 0x1f1436548958d6a 0x1c8a3e2c5950556 0x1dfa44cc76904ba))) (q (q (w 0x1c9244dc59709a2 0x134425d489d84d6 0x1cfc23d8794913f 0xa343e480a68f2b) (w 0x180e30182208f93 0x1e8a450c4a30e75 0x18c3cb48a38946 0x144427e48a58e42)) (q (w 0xfd2453c31f0272 0x19c436a48a98742 0x9cc0db824c8dab 0x22b62da86989157) (w 0x22be39084490f2d 0x22c60ab816309fd 0x902459c6cd0d0d 0x8b245ac265025a)))) (q (q (q (w 0x8ba116c23101c2 0x942118c0df01c6 0x1a9245bc24d0082 0x1b3435046a58d6a) (w 0xc9a45dc6191173 0x22f621a8439067a 0x186c15448bf8042 0x1e62461c58f1183)) (q (w 0x1be2462c75501e2 0x22cc35f48c788e2 0x232e45c86929193 0x15ca463c8c70e11) (w 0x77c12748cd8d5e 0x21cc35848cf83b2 0x23462b7858b0d63 0x93c12a81570281))) (q (q (w 0x235635d859e91a7 0x235e06e80010b9e 0x20463b088110e59 0x1cfa46cc46d0e09) (w 0x1b0c35148db8a8a 0x237e01086fa91bb 0x17ec2b883d903f1 0x1a8c2dd85b10d5e)) (q (w 0x15c21ecc5930d42 0xf741e981f90fca 0xf4e2c983d90a66 0x1c221ecc12d02e5) (w 0x85c3bd43dd91b2 0x17a415545b18f62 0x167c00045e982de 0x1a1c277459f8b42))))) (q (q (q (q (w 0x151429945a18b76 0x1a1e10b87108bf7 0x1c1a350c8850e11 0xfca351c70908d6) (w 0x16e430847e58592 0x18462a2858e8b73 0x1dc2442c0f10979 0x182c35f48d984be)) (q (w 0x2386227858a8c17 0xf4a2ffc5b50bfd 0x1acc2b943d38a8a 0x13442b944918922) (w 0x1ffe3ff863c91c7 0x16d634c85b50c3d 0x1cba34cc37b0a45 0xeac21c48e5842e))) (q (q (w 0xfc05848e7810a 0xaa42fc81f891d3 0x23b6042843491d7 0x19fa345c69b0d15) (w 0x6bc11f45ff8bfe 0x1a2636186888cff 0x132234dc5b90479 0x13442484117822e)) (q (w 0x1aec31b449186f6 0x18de06980b08993 0x214a477c47b0df1 0x164c3e6485388a6) (w 0xbfc17e81228f9b 0xbfe28385908247 0x206a478c5610a75 0xf2c02548f3807e)))) (q (q (q (w 0xb1a47ac04703c2 0xfe41fa82dd081a 0xfd417d82e691ef 0xb741fb48f987f2) (w 0xea421c48fb8822 0x23fe283852091fb 0xb1a35ac6b50cf9 0x99438c490188aa)) (q (w 0x24161e382c69207 0x10d2483c31d058d 0x104416349098076 0x126c058490b881a) (w 0x243e48583f6921b 0x2402488c3c3058d 0x128c3bd491388a6 0x17fc0fd49158ef2))) (q (q (w 0x1a2c27845ff8976 0x21861c18860922f 0x82448cc1150209 0x11d4383491b841a) (w 0x1afc2c8491d8e06 0x235431345bb8b76 0x235a46ac2bf0002 0x79c2b0491f8352)) (q (w 0x1e3423a879e9243 0x249602183f49247 0x1e02493c1c50419 0x216642c878308e6) (w 0xb1a494c4730e0d 0x11e4382492b8716 0x71412a492d8e06 0x24c613a8250925f))))))) (q (q (q (q (q (q (w 0x1c12428c85101b9 0x3c438549339252 0x24de17d82e4926b 0x118e23182c508c9) (w 0x1a72232c37b091d 0x454072469d8ce2 0x24ee1d483f49273 0x10d449ec3cd0a71)) (q (w 0xc8c1af493f8746 0x6d60da80dc9283 0x10d24a1c3c90ac1 0x15024a2c439067a) (w 0x130c2574947838a 0x252e36185c49293 0x122a4a6c5451019 0x224436747ed8fda))) (q (q (w 0x25462ca8423129f 0x23524a9c46b0882 0x10c24aac3090622 0x21a40534957864e) (w 0x9ac154495983f2 0x187630e82a892b7 0x19624aec083049d 0x9522ddc4230b76)) (q (w 0x1966041843909ee 0x196a4afc50709d9 0x18ac324465b9296 0x23521bec37d057e) (w 0x18c213462b8722 0x1840514649861e 0xe74192494b8526 0x240194961858e)))) (q (q (q (w 0x258e17183f88013 0x122a4b2c59b0509 0x18ea4b3c4251096 0x418c85ad0c2e) (w 0x19be34e866e92d3 0x102a34ec1c50a75 0xafc31486bd0cae 0x134c1bb851c8817)) (q (w 0x25ae0d3853c8caf 0x25b60f181d90a79 0x123a4b7c36b0a39 0x1b54329497186ce) (w 0x25ce1f286d58b2a 0x4fa4bac6cf0b29 0x113c3f6497782b6 0x25ee22087ec92f3))) (q (q (w 0x1b0636086c30d9d 0x1b3e2c586c38b2a 0x1632318c631057d 0x56c281497d8d7e) (w 0x1f9c244497f8a26 0x19c432946cb8d96 0x165436085908ca7 0x14c14b89728d83)) (q (w 0x26062dc86d692e7 0x1802121c5950486 0x7e436b86018c4a 0x99411f46258b2a) (w 0x261607185129307 0xfc24c3c2e707e1 0xba41af498987f6 0x262e082820685d3))))) (q (q (q (q (w 0x28a425c84b0919 0x20042ca498d80a6 0x19d435d86269003 0x263e2548627857e) (w 0x12da4c8c22b01c9 0x89c103499389a2 0x265e01f8208932b 0x13124ccc0ff098d)) (q (w 0x1ff4266499b85ca 0xc7c17447fd898a 0xc8422a8430933b 0x1b3431e8354933f) (w 0x1b3644784888c7b 0x1652317c62f057d 0x128429c49a188ee 0x15040ee85609347))) (q (q (w 0x1acc2b649a58a72 0x1aa63548552934f 0x1232365c6cb0b29 0x25524d4c353111a) (w 0x223c24749ab8722 0x197e338865e911f 0x7e24c0c9810b29 0xc9427c49ad80a6)) (q (w 0x26064c0823e935f 0x19ea33ec8950cf9 0x1fac246467b8fce 0x10923f3c4411342) (w 0x93a3f5c595129e 0xf4058489584ee 0x2686169834e929f 0xfd24d8c2e307e1)))) (q (q (q (w 0x39c25c49b3807a 0x26de1648354936b 0x1b7a44dc59b1135 0xf3449049b98536) (w 0x20ae143882a9377 0x2632414c2891051 0xa5c4ac498d852e 0x25ee235897a92b3)) (q (w 0x1f9a4b3c46b12cd 0x16ac00047e788e2 0x16b62d680008b57 0x22d1c5a30001) (w 0x169c00045a58b4a 0x169e2e780dc8003 0x3722e7c5d301b9 0x18a415f40dd8bae))) (q (q (w 0x174e36b8594857f 0x17022cac6d30b29 0x1aec33a45c18ce2 0x176e35d85da8baf) (w 0x168a2f0c6bb0bc1 0x1af42e845a38d7a 0xafe35e82be8ba3 0x173a2d2c6ad0b49)) (q (w 0x1a4400045cf8d5a 0x16fe33285be8003 0x18ba2d5c6650b55 0x185c2f346298cca) (w 0x17de30b85f68bcf 0x16b2304c6170c11 0x11ec4c645ad8c2e 0x18be14888b48c2f)))))) (q (q (q (q (q (w 0x18a2332c47b12e5 0xd7a338c40507fe 0x190c1ab46758592 0x155c07246918b2a) (w 0x1aee18789a08d5b 0x260a35ec8910c7d 0xa7c2b746d380ca 0x21cc357851f0b1a)) (q (w 0x16544ba87e3115a 0x22d612e82a88daf 0x246a4b9c2f310a1 0x10c4694983807e) (w 0x26863f18618931b 0xd5a4dec8010a41 0x18c30b486d90da 0x24f61e1893c937f))) (q (q (w 0x270629d83c50a81 0x16b24e1c32906bd 0x16ba4e2c0a700a2 0x213c21349c784d2) (w 0x99422480650b22 0xb5416588d49393 0x273644889749397 0x14824d1c38f1345)) (q (w 0x16b433c49cf915a 0x274e4d082ac93a3 0x21424eac38f0a79 0x141c36049d78252) (w 0x71c02b82088d83 0x26f628389bc93b3 0x276e02f838f0869 0xfe24eec33b0861)))) (q (q (q (w 0x172c05149df875a 0x213c21249e18fbe 0x278e35f858e909f 0x16ee283830f0b75) (w 0x163a4f2c9a10551 0x213e1328065109e 0xabe3648623055d 0x163c369852b0849)) (q (w 0x279e0d180e48da7 0x112413588470b1d 0x27a606088478a8a 0x13e24f5c15b0a25) (w 0x1341fb49ed92fe 0x27c60d3881693df 0x27ce16a82cb12a9 0x213a4e8c9d10949))) (q (q (w 0x1434428484f8892 0x200428e49f58a1e 0x27de283851c9003 0xfd24fcc32313d9) (w 0x19436949fb871e 0x112421246d38892 0x1144c149fd80c6 0x27fe16483f89307)) (q (w 0x1b2a4a8c30f12a1 0x16b431a46cb86d6 0x280e25085349403 0x105a502c38f0845) (w 0x43c2b74a07858a 0x162a504c4db0a46 0xe3c1f84a0b8a0e 0x28363db84230592))))) (q (q (q (q (w 0x283e1fb803f07e1 0x14c2508c4a10a61 0xb842624a13894a 0x285e25589a4942b) (w 0x162a50cc2d506ad 0x12ac27c4a1b8a9e 0xccc198834e943b 0x288633b84a4943f)) (q (w 0xf24511c2fb082d 0x289602d853d07f2 0x289e19c833109d9 0x122a342c5af0d09) (w 0x282a41ec58f107a 0x177c07b4a298a8a 0x28ae2a1853a8bbf 0x28b626682fd098d))) (q (q (w 0x15822efc5ab0bbd 0xcf44d74a2f8586 0x281a518c4ab143a 0x18641564a078582) (w 0x28d602184369467 0x219251bc0410411 0x28e621a853d00be 0x28ee0c8821d1055)) (q (w 0x268612f89a1107d 0x2552502c3071409 0xb4c1f04a3d80a2 0x15a62b4858e947f) (w 0xa9a4c6c0451319 0x153c4fa821d0322 0x29062c8858f0aa2 0x290e13a813b04a1)))) (q (q (q (w 0xd94522c50d0a39 0x29261708a0e948f 0x10da4fdc04d13f5 0x12942974a4b860e) (w 0x293e0ef8938949b 0x28aa528c1c5040d 0x11641634a2b8942 0xd144f54a5388b6)) (q (w 0x4ca4f5c4f90a06 0x4ce0a385cf0bc6 0x131a2dbc5b70fbd 0x26dc1fb45e38206) (w 0x105420782c6936f 0x140c288813e881f 0x137c262441589f2 0x285626f8a1494ab))) (q (q (w 0x295e22583fd0911 0x266e26282fb1335 0xd0e1e383430f71 0xaa23dcca350861) (w 0x1ec21a4a5984be 0x20fa52ec3ab14b7 0x16b431d4a5f84be 0x298e169835494c3)) (q (w 0x29962d385e10261 0x299e36886a50a5d 0x832534c4cf0989 0x79c2af4a6b8386) (w 0x29be459895e94db 0x392538c39512a9 0x29ce07f81b7836e 0x1b5451fc397147d)))))))) (q (q (q (q (q (q (q (w 0x29d61d785408dab 0x283253bc3eb0411 0x93a506c88b1092 0xdac4fb4a79838a) (w 0x155c0df853c93ef 0x29f63fb84b694f7 0x14ea530ca610635 0x262a53fc539008a)) (q (w 0x12ac50a4a81838a 0x1b4e13286d29507 0xba2542c9eb0f71 0x1ee2543c35f05f6) (w 0xc7c1634a89863a 0x150c10785809517 0x2a3e1918a84951b 0x283a548ca53086d))) (q (q (w 0x28d43fd4a9385ba 0x1acc2454a358646 0x1c31982d88d67 0x16ba15fc4b9057e) (w 0x29a319c18f0322 0x7344134a9580a6 0x1aa631486a8952f 0xfd254cc1d70776)) (q (w 0x14e254dc3ad00b6 0x2a642c545558aaa 0x21421c4a998b22 0xc7c1af4a9d875e) (w 0x2a861d683f4953f 0x21524cec2c11339 0x72412a43298652 0x244619e89109547)))) (q (q (q (w 0x2a9628e866f091d 0x2a9e1fc835d0865 0x23aa554c3a50869 0xebc52d48eb835e) (w 0xfdc01f89b09557 0xec4b14aad85c6 0xc0c3fe4aaf8086 0x269c2474ab1898a)) (q (w 0x2ace16f8a54934f 0x123c2b9851b0559 0x1f8c42087cb0c32 0x148a55ac7df0da2) (w 0x2ade1bd84650cde 0xf8255cc39707c5 0xeb41f84abb872e 0x7241274abd85ba))) (q (q (w 0x2b0602b80b0957f 0x81a561c2dd07e1 0x17dc3184ac5834e 0x2b1e2dc82408bef) (w 0x20f2564c27301c9 0x30c41e4acb889e 0x7bc0d8483d889e 0x19e42f984a50a62)) (q (w 0x27d20f7c5af0b4e 0x153c4fa45f385d6 0xd0400b4acd8aa2 0x99426d81ee8683) (w 0x15b43eb826f04da 0x15142c78a290ae2 0x19a443986671172 0x1ff20f7c66b0f96))))) (q (q (q (q (w 0x26142b0426f8956 0xcdc1de81d2930b 0x244047810f029e 0x2461d78438811f) (w 0x10dc21c849711d1 0xfe41ae8438829f 0x4f412a41d38756 0x11044218a5e866f)) (q (w 0x210e2558502877b 0x27d2567c2650b21 0x23fa568c4d909b6 0x9e407245b58b6a) (w 0x16b256ac27b15a7 0x99c1544ad780ce 0x7542c74ad98436 0x169a56dc2670552))) (q (q (w 0x16aa0c0c181030a 0x11741634add80d2 0x20c21c4adf88be 0x9440ed825495c3) (w 0x2b9603e825095c7 0x259a573c3ad12c5 0x128453449678886 0xf241e0853894d3)) (q (w 0x2ba613f80e48783 0x4f41284aeb84fa 0x2bbe07e80e495db 0x2402578c5251291) (w 0x3f42634901878e 0xb4c4368a3e95e7 0x28fe0df824c90db 0x2bd627d833f0649)))) (q (q (q (w 0x22341a94af78a06 0x2bee14687de95f3 0x15cc3f8c7f10975 0x48418280088ae7) (w 0x12ac4bf40098066 0x155c29d4121943a 0x15942c54305837e 0x268e4d1895e92ff)) (q (w 0x2b2257ec0fd02f9 0x58400b4ac984ea 0x2920b0c09b013a 0x1c4a57fc06308ee) (w 0x182c17f4b018186 0xbfa581c2650c5e 0x14c2441c37b1106 0x232c28e4b05835e))) (q (q (w 0x18e62e78638960f 0x5ba584c5050a41 0xf1c21a4b0b8bde 0x76c1424b0d858e) (w 0x1632587c15d03b7 0x1644444b118a16 0x2c4e1d588f89113 0x235a58ac3a90a81)) (q (w 0x25145864b178292 0x6542da8a5e961b 0x2c66080820a94bf 0x131426681190205) (w 0x2c76268879e9637 0x13e258fc3a5058d 0x2c24bbc50312ee 0xc0c2654b2180b2)))))) (q (q (q (q (q (w 0x2c9602c87049647 0xb1a593c2c90979 0xb8c58d4b2985c2 0x1a8c44483dc9657) (w 0x128c29743dd918e 0xc1c28284fe965b 0x14062828500965f 0x5b2598c8dd0a65)) (q (w 0x6bc0fb4b338bde 0x2cde0658700966b 0xfda59cc2e30995 0x1c0217ec30305fa) (w 0x58c28943038552 0xfd41708b0c9677 0x2b40e94b0d87f2 0x231c35083dd015e))) (q (q (w 0xf1c1fa43dd8d46 0xf7438246a18742 0xf4a1eec70908da 0x4ac46b43d3835e) (w 0x10544fc46a3824e 0x8f40738ac4882b 0x231e2f785b902da 0x82c4fcc03d040d)) (q (w 0x1ac6358858c958b 0x14f259ec0f10f41 0x98411e4b3f807e 0x2c8a5a0c28f0352) (w 0x15143ce4b2385be 0x168c2ee80f89687 0x2d16251853081f3 0x140e27d833f0a05)))) (q (q (q (w 0x5ca5a3c36f0a45 0x1d0c3a745eb8bd6 0xdac55247438faa 0x21ae078886a8fab) (w 0x1bf2552cb3d0ead 0x2be42474b3d852a 0x14c1f14af986d6 0x2d2e13587209693)) (q (w 0x1ddc39780bd0dc9 0xc8422a8436969b 0x2d4603a80b0969f 0x122a5a9c4410e0d) (w 0xdec36c4b55889e 0x2566029895896af 0x1dc25acc36b06a5 0x2cec1284b5b8316))) (q (q (w 0x174a59dc50309f6 0x2d7612f869b8d36 0x109a31ec2d30c79 0x212e2c984431096) (w 0x4c45afc5ab0bc9 0x2d8e041825496c3 0x164c21386bd06a5 0x1a9e42086a68d7b)) (q (w 0x2d960728137116d 0x175640c828d0ba9 0x30422482af05fd 0x1ac42b742af84d6) (w 0x206609b80e48d63 0x2d9e29d89c11059 0x212e187836d1095 0x15c25b4c545109d))))) (q (q (q (q (w 0x11421c46b38d66 0xdb418789a896d7 0x28b417249a98b26 0x2dbe25584cc96db) (w 0x9325b8c4ab098d 0x4540be41df83be 0x104106411b8236 0x77e0ec81de96e7)) (q (w 0x1b8c38b884b0ec9 0x1fc040876b0ec2 0x1fc3b3484b80be 0xe4426b898e96eb) (w 0x109425d84bd072e 0x18fc32088910d6a 0x164c35e83550612 0xa4437f463f85a6))) (q (q (w 0x88c07246bd8df6 0x23e40808026931f 0x2de64b1881296ef 0x2de447c81010d79) (w 0x10c020820d022a 0x13443ea4b7980ba 0x1ca4391871b16f7 0x1e0c5bd879896fb)) (q (w 0x164c5be89670f3e 0x13441b5878c92cf 0x1fdc33384bb091a 0x164c212865d1092) (w 0xdb44474b7b8886 0x2c7425d488f8b26 0x8a437b870b0886 0x199c2468b3701b2)))) (q (q (q (w 0x26dc320888b0d6a 0x2c4059859306da 0x39c1fb82c90756 0x1741fa8045041a) (w 0x12ec33e89b6963b 0x8a43d384d106de 0x164c58e87a10eee 0x83407383f70592)) (q (w 0x1c0c02e83f5008a 0x1b6c0328b7a8cfb 0x1bac37780cb0452 0x40433e86e50dda) (w 0x114164820d01ce 0xfd41fb838f0756 0x8400d80b10166 0x1b9233ec28700ba))) (q (q (w 0x17400d80b10572 0x26de5bc86ff050e 0xb2444782b90ee1 0x404106804507f2) (w 0x1c1a58ec3fb0166 0x14144b38b7d00ca 0xac400a80e502ce 0x2cc2c980cb0446)) (q (w 0x2c420b82c10e02 0xeac1c783fb050e 0x11410681150742 0x5e42be805d11f2) (w 0x23e4022820d02f6 0x6c02e80b1163a 0x1dda00ac2870042 0x19f44db80150572))))))) (q (q (q (q (q (q (w 0xa1c02e8b790162 0x17448640158dfe 0x19f62c98b6882cf 0x1dd433e85970efd) (w 0x2a6c1c783ab0efa 0x34c38c816707ea 0x1bfc1438015019a 0x1af402e8b790162)) (q (w 0xfec164888e802b 0x1bf20b3c3f507f2 0x1bfc00a828f851e 0x16bc33c84a6802b) (w 0xd3e187834e8cfb 0x23e235ec0731641 0x1fc590477d875a 0xfd24dbc01512cf))) (q (q (w 0x6c36c48f591ea 0x20c1d588be963b 0x15f411648bf827a 0x23d40e183f50572) (w 0x1d6a47ac01500b2 0x362590c77b0512 0x93c1588b3792ca 0x4dc58e802b119e)) (q (w 0x1fc00a88f5008a 0x11044d448f5802a 0x1d0437e82890eea 0x5ec5358b2110fe) (w 0x23d406680cb015e 0x22fc09e8b1d0166 0x2be00a8967002a 0x22da47ac0ad04a1)))) (q (q (q (w 0x544db80af0562 0x1d040b3887e8563 0x1d065bb8a6a82cf 0x1d04116841302cd) (w 0x2cc58e802b07ea 0x16400a8021136e 0x11412a41678562 0x54057807f02ce)) (q (w 0x59e1d082c6815f 0x1bec116c28b0e01 0x9423a0c0af0563 0x22e4299487f8106) (w 0x263e113898e9353 0x1d024dbcb3d0df5 0x113c38f47418572 0x15143c54b1d8882))) (q (q (w 0x1bce2a286f29643 0x5600a874112cd 0x1d623a0c2d30ea1 0xa5c37c4b698946) (w 0x1c325bcc6fd16ef 0x113c06183371106 0x1c44384803d0806 0x16642cd82570162)) (q (w 0x259c382807f0576 0x9cc0de824a9107 0x5dc0cc819d01ca 0x220c159824e96f7) (w 0x6c36c807f16f6 0x1c044db807f129e 0x2de437e82890dee 0x24e646789389107))))) (q (q (q (q (w 0x9dc4a7c94f049d 0xa2437c870100ea 0x220e44186fd052e 0x26404e8347002d) (w 0xd1e09e8af6802f 0x3924eac54313a9 0x23a445e4af78236 0xb04161846696f7)) (q (w 0x22be58e88ae96fb 0x2dfe55f80430a79 0x24aa5c0c5070e75 0xccc4b9492b8712) (w 0x14740a6810f03a2 0x25ce28f858d0b16 0x46a5c1c36b0919 0x147a08dc0df0286))) (q (q (w 0xc3c213414389a2 0x2e1e03e8434970b 0x13ba400c5071001 0x110439a4b89825a) (w 0x2e3627084c69717 0xa0a5c7c84502e1 0x1c22140c28101c6 0x2b02141c7110806)) (q (w 0x1c025b9c05716e6 0xa0c3824b91850e 0x2be05782291727 0x1be25cac6930a39) (w 0x1141044b978526 0xc625ccc05d07ea 0x2e645c946398c72 0xfec2cc80af1733)))) (q (q (q (w 0x166c38040af8e02 0xa1c37c80af1737 0xa4437d828f0526 0x15c0e18208815f) (w 0x2bbe57784ac973b 0x2e7e21d8435115d 0x208c36e80c70e6d 0x2e861b587509047)) (q (w 0x29b2480c4111201 0xa2437e4ba3879a 0x208e4118b4c974b 0x2d220a7c081029d) (w 0x11cc55c4b4988f6 0x192623a86489573 0x27f235dc4750d75 0x11f405249fd88ee))) (q (q (w 0x11b62368a56969b 0x2a5240ec4771039 0x11c457d4a5788f6 0x1f5623787d4952b) (w 0x2dea36ac4750da9 0x11e450c4afb8102 0xef623583bc9433 0x26822f4c28b0bd1)) (q (w 0xa1c5ae49a1850e 0x271623d89c4850f 0x231a5aec47d0d21 0x11f453148c78522) (w 0x2076149881c96f7 0x295a55dc4731575 0x11bc5ac4a57852e 0x2e0e2378b8296b3)))))) (q (q (q (q (q (w 0x2be25bfc1c916fd 0x11bc3654af988de 0x254623a89508d97 0xaba436c47910d9) (w 0x11e431e42af832a 0x23c64e088f08c7b 0x5a5d3c26b1185 0x5e13e804900e6)) (q (w 0x1f425d4c43b0869 0x128c25c4bab85ca 0x14262848850975b 0x12a25d7c2d30975) (w 0x11447c4bb18cf2 0x2ed600a8bb38412 0x2642565c5931595 0x1cc5604991844a))) (q (q (w 0x2ee62cc8b90976f 0x2eee02b81c70419 0x19425dec50709dd 0x28b427246518b26) (w 0xae40584bbf898e 0xa3c02b820d0082 0xa3c5628b971722 0x2f0e1b583549783)) (q (w 0x28de02b8a371581 0x18fa5e2cb97051e 0x1e5c45782d31066 0x1e843d387910f0a) (w 0x17c04080730b36 0x5440980e70162 0x4045cb8bc50402 0x2e445e0828f01f6)))) (q (q (q (w 0x30c248463f9772 0x1ca2248c6d90e22 0x1f2c385849111c6 0x6c45784890cd6) (w 0x11fc058808100e6 0x2f1410782010c7e 0x4045dc80af0b26 0x12465cb828f1782)) (q (w 0x1e341b7801b0de9 0x20ce2cd87848c7f 0x20cc169859b0f21 0xdec00d86e69067) (w 0x13442b9883306d6 0x5410780e7015e 0x40407d88130c7e 0x12441478bc1146e))) (q (q (w 0x15ce5dc8b91172e 0x1e1c2cd836b0f41 0x2e5c24888130ae6 0x2f0408080fb1722) (w 0xdbc42f4491851e 0x33c06982910dda 0x1b9a2b9c4911722 0xdac1bd863f8042)) (q (w 0x12445c880cf0ae6 0x204e02b8bb48ae7 0x227c377888f0f0d 0x164c24786670f76) (w 0x9942a2883c9067 0x1eac41ec0af0b26 0x20f43c547ab8dde 0x20cc3d582d30dce))))) (q (q (q (q (w 0xb4c44747ab815e 0x1eac3d6878d0dea 0x34c0108709019e 0x39c14781011722) (w 0x2cc0578bb91782 0x2762057c5730922 0xa3c5c880af0572 0x40440987050922)) (q (w 0x1bdc010828f1782 0x1be42488b910196 0xb4456640af8526 0x2bc37d428f8a3a) (w 0x4fc27d40af8522 0xa4e34284dc8523 0x1246376836f0f09 0x15ce27d85030a25))) (q (q (w 0x1a163d484d10f61 0x2c223d5cb6d0999 0x2ae43c84813915a 0xc3c27948338f2e) (w 0x217e00a8208907b 0x22aa447c0af0dfd 0x1be2455c0e30282 0x7145b348e38532)) (q (w 0x23c407f84ac9613 0x2e4622f890a96db 0x1e7a1e2c3c50abd 0x1c1a5cbc7290892) (w 0x232c28f4bb58892 0x232e25184d10a62 0x9c25dcc14914c9 0x257a2e7c5cf0c26)))) (q (q (q (w 0x13442b746138a4e 0x2145b5824e9783 0x2f1609e88b696d7 0x6da5e3c07d086d) (w 0x2f2612a825104f6 0x6de0d181a5036d 0x92a0f7c1ef0915 0x18cc3184bcb80f2)) (q (w 0xfe417d8904979b 0x3fc072490587ea 0x15cc0af84fa979f 0x2f46183843882bf) (w 0x81a5e9c05b0411 0xe3c5d44bd58202 0x824539820a9753 0x2f5e361861094e7))) (q (q (w 0x275621289d50b1d 0x1f7c3f1865f0d7e 0x2f6e0ce8afc97b3 0x278a5eec2d30e61) (w 0x4f45ed49e38fc6 0x2b44202856c97bf 0x17458c4be193ea 0x2f960d781f897c7)) (q (w 0x1bfa0efc1df15ed 0x2e6a57bc0af1106 0x141c1ee859104d6 0x30400e86d897cf) (w 0x166c380826b0556 0x2e6a5f4c3dd0b26 0x1b243118be90316 0x2f9e1ee843b17ce))))))))) (q (q (q (q (q (q (q (q (w 0xd7c485842b1361 0x1c1c171845510a6 0xf7423d84770e0a 0x1be45f388de97d3) (w 0x21841944be797d2 0x115c22f845d1266 0xf743868be70dee 0xf0c4d8893297cf)) (q (w 0xf7443088530686 0x2fa64858aac9363 0x26c41ee8855067a 0x2fb62cb871097d7) (w 0xb1c16f894117cd 0x2fac499845308aa 0xf724d8c3dd1362 0x95c43f4be78b2e))) (q (q (w 0x5bc2c886ff024a 0x1a542f788731042 0x141c0c6851f0d3e 0x2f9c388859309a2) (w 0x8400e86fb0db2 0x1c1423d86f90e16 0x26c421d83230e1a 0x21fe283870c8d2b)) (q (w 0x1be41ee8695029d 0xd7a0a7c70508f6 0xb7448583f10856 0xf7422a8453058e) (w 0x2c94482414f829e 0x27a234ac33d1222 0x117c38086f70312 0xeb4163870f0b36)))) (q (q (q (w 0x1b6459283f50d42 0xd7c37d82dd003a 0x1be449485930042 0x124c499870708ee) (w 0xf740a78be70e22 0x1a5459288fa8d43 0x1be449989290d42 0xf740a7870708ee)) (q (w 0x2c20a7c3dd092a 0x11f437c83ef092e 0x1c1448e842d07ba 0x10b60a7870308f2) (w 0x242c2168b2507ed 0x1c141ee891d08aa 0x1c0c23c847d0df2 0x2c941fa442d829e))) (q (q (w 0x1c1437c890b085a 0x247423c847d08aa 0x53e1ee814f0e06 0x10b63c380f10ea1) (w 0x1bf20dcc1b9040d 0x128c3cc449580a6 0x1e1418787968d2b 0x26c602987048d43)) (q (w 0xfd22ffc0f10bfd 0x30c36c49e9809a 0x2cd60578b34964b 0x13c24d8c9b10df9) (w 0x22443244beb8d12 0x21de43b816e8c93 0x21160b7884506a5 0x1eb2599cb330ba5))))) (q (q (q (q (w 0x10d25f7c75d01e2 0x2fc61d48945120a 0xbe617c830110ad 0x16523eec7dd1705) (w 0x14c0fd4bf3815e 0x2606057898097eb 0xebc12a84f7128d 0x1a725fbc085153a)) (q (w 0x20225fccb090aee 0xf244164bfb8276 0x2ffe0c582aa97fb 0x30060e38b3f0411) (w 0x144a59fc03d167d 0x75406e43498692 0x442304c03821a 0x1be2008c09d0132))) (q (q (w 0xc3c3d44c05851a 0x301e1aa835305a6 0x274a604c5071711 0x71429e49d3842e) (w 0x303602289b29817 0x15ba607c36f1379 0x112c31447e98fd2 0x271e13389c69823)) (q (w 0x1aaa522c3711489 0x72453a4c138c66 0x11342258630982b 0x7546098552982f) (w 0x25c620489709827 0x19f2608c44d1821 0xa4a60cc5450aa2 0x6f41274c1b8222)))) (q (q (q (w 0x27e458c4c1d80f2 0x4045df811f13f3 0xc07b4c1f906e 0x25fe4bf84889843) (w 0x84c2d74c239822 0x30442c54c258432 0x30a603c824e984f 0x159e28f85670b19)) (q (w 0x30ae03a80cd129d 0x147a616c1c91851 0x30c62b78c2f8b0a 0x30ce26880f10971) (w 0xaea61ac3af11d9 0x1a2c2774c3784ae 0x30ee220848c9873 0xb6e2d6863505b5))) (q (q (w 0x18d6203840913e9 0xddc3148c111435 0x1afc349851d148a 0x146c26c8c229437) (w 0x37250dc6bf1436 0x210435f8a1b105e 0x141c604868d1166 0xebc29e4a1b8306)) (q (w 0x30f6033859e9847 0x12ac5c6c0fd1719 0x141c61c8bf2987f 0x2b1e56385d29883) (w 0x310e23880bf13c9 0x2d1a622c2ef096d 0x13a42134c47832a 0x22444ea44e98b22)))))) (q (q (q (q (q (w 0x304406e49d590e6 0x2a2622a8a889893 0x16da61dc37b1875 0xf743c8837b089e) (w 0x3136027859e9897 0x8fc30785cb0149 0x11c4057826500c2 0x183e1b88bcc88e3)) (q (w 0x169a5e6c0af0fc5 0xdec29045db8bb6 0x19fe057867e989f 0x5cc07780e911ad) (w 0x90c11e806704c6 0x174c2dc85ef1682 0x28ac2c64c51815e 0x30f42d34a2b9712))) (q (q (w 0x284e6018a1298a7 0x163a62ac4090911 0x4b434d4c578882 0x1524298469b815e) (w 0x316633b80dd094a 0x5ba0b6c12702d9 0x1ac4ea480f901e 0x12ac3d54c5b8882)) (q (w 0x1ac4328c5a98bb 0x4b411e4865815e 0x3940dd898a98b7 0x2bc54b823c98bf) (w 0x27e608089f898c3 0x14d2631c4a31881 0x47c4cc4c658946 0x25d434484f29333)))) (q (q (q (w 0xb3425b4c678946 0x31ae0c589a098d3 0x82a636c0fb1589 0x5cc05380e7009a) (w 0x31c62a2872698df 0x1e7a639c3970bf5 0x55c1424c758882 0x1c263bc24f04aa)) (q (w 0x13fa038c5a50b7a 0x9ac38d45118a22 0x16f616988848b4b 0x1442442c215138d) (w 0xdac37345118276 0x13842654c7986f6 0x278e22089e298f7 0x1c0263ec6870df9))) (q (q (w 0x26c437c4c7f8d0e 0x320e0c587c49903 0x321632f83d70849 0x321e2e985cd15fd) (w 0x1fb43ef8c8513c1 0x1bd410b86e0990b 0x322e22086ea9913 0x3212646c4070b51)) (q (w 0x1ac4f04c8580d6 0x3c45c78a62991f 0x32465af8134971f 0x2b12649c1a71301) (w 0x83c1054c9581fe 0x325e0b882ad01ce 0x32663c780530ea9 0x29264dc5cb15fd))))) (q (q (q (q (w 0x271c60b4c9d95ba 0xc660068318993f 0x274a650c2f50d51 0x2b442914ca38316) (w 0x200e1468802994b 0x3152653c1af1301 0x29c42124c5586ce 0x3c45d74a71884e)) (q (w 0x32a60df824e975f 0x1e32655c5070f11 0x2172656c751042e 0xe5c29a485d8516) (w 0x11043cd4caf835e 0x32ce03685aa9963 0x1c6265ac39311a9 0xc542144cb78172))) (q (q (w 0x3c45d64cb980d2 0x2e405e86da9977 0x32f458086dc997b 0x252e05c894a9603) (w 0x1c0265ec0b50e41 0x2fc37c4cbf817e 0x2f44f386d89983 0x330e05c86f693cf)) (q (w 0x136c07c4cc58df2 0x3e60c6852302e2 0x331e3cf806b0edd 0x1bda664c36d0db1) (w 0x113c38d4b25964a 0x1f405287348e37 0xdac3814ccb80be 0x1be2667c48d199b)))) (q (q (q (w 0x2efa668c6d9017a 0x1b2c3814cd383fe 0x335e655859099ab 0x68e06a81a30575) (w 0x1f2c36785150ad9 0x9d45fd4cd98da2 0x262e0db898a99b7 0x1fba66ec1c717a5)) (q (w 0xf41054cdf86d6 0x68e13f81a28417 0x322a1e4c3c90a7d 0x252c37b453f86f6) (w 0x2db44ca4ce18dfe 0x2f4c382499581c2 0x2db60e28cdb131e 0x16c49384c313bd))) (q (q (w 0x1c142cc88f1095a 0x22ae0e28b6d1156 0x2c0e22780611605 0x336e3b784710e51) (w 0x122c247836b0e35 0x33964a6878a99c7 0x339e63887d70e45 0xb8c5588a490ff9)) (q (w 0x1056191841499d3 0x1f5a672cce50f19 0x33ae37a87f30de6 0xaea676c36b19c9) (w 0xfda677c27701aa 0x1f8c4664cf185c6 0xfd451183f8919b 0x33ce26888cc9447))))))) (q (q (q (q (q (q (w 0x262a67ac0d50139 0x160c5ca498b834a 0x13443fc86cb0fc6 0x334c5b34b9586d6) (w 0x162c1318c1896cf 0x21cc604883105fe 0x19b433488b3115a 0x334e283848b0cce)) (q (w 0x1f7c4208cd90911 0x2fec2568b0899b3 0x18f631e86669613 0x2fee072827d1989) (w 0x21e6232818d10f1 0x33de255813f0ae5 0x23c437b81a708e1 0x1b6467b80e30346))) (q (q (w 0x12ac5df80e710f2 0x21e637f88e302d2 0x10ec2208aab0e0d 0x1c345818cd30dee) (w 0x1c4437f84b310f2 0x2cca43ccc950b32 0x5fc103812d01ce 0x33dc15d81bb0e1a)) (q (w 0x238c0b48bfb01ca 0x33140d180b30dfe 0x21e405e86d9192a 0x1a240d38a2a90f3) (w 0x1f8c4ba869b0d7e 0x6b42838c589457 0x181c10f80db105e 0x15b426c84db1822)))) (q (q (q (w 0x336435786bf11ba 0x15144a687e312ea 0x36e37f870f0e22 0x3162303cca50a41) (w 0x166406d4b03835a 0x238c14d81ed10f2 0x2f463740db8966 0x1714306862e90f3)) (q (w 0x329654d8b9298df 0x5c4095800301f1 0xdec0c688790fc2 0x1a4c25981ed017a) (w 0x17bc3ef85cb0fc6 0x121c66740f98ba6 0x5fc3038481155a 0x3940e5827d0576))) (q (q (w 0x3e436c81a301aa 0x101c3f186670d26 0x32542cc87111726 0x36c1fd88e308fe) (w 0x1344f040db8dfe 0x18423881a70412 0x1bfc06d8cc30dee 0x63429140db91c6)) (q (w 0x1a4c07cc4d106f6 0x1c4436c870b0fc6 0x12062cc80db11c6 0x20d4316850f0cad) (w 0x153c2a8821f0c0a 0x291435787d7119a 0x87e3f1869309a2 0x42410f83fb1949))))) (q (q (q (q (w 0x11fc0f681a318be 0x87e388870b0536 0x1bdc23889f11295 0x141414846059986) (w 0x1fe42b7840712e6 0x12bc38784d10a8a 0x172c30281a3043e 0x1f7c34986af0d7e)) (q (w 0x1bfc388870b0fc6 0x166406d88e302d2 0x2e466d421f8902 0x30dc515462d8e52) (w 0x35462f8507034a 0x238c0b484810346 0x36c10f870d0dfe 0x18140308c6e8903))) (q (q (w 0x318c38746058dee 0x1c2c09686050902 0x36c10f86ff0e1a 0x1bc4283814281b7) (w 0x1da42388722843f 0x12061bd88fe88e3 0x5ba06dc0db0df1 0x17bc34988311436)) (q (w 0x141c604868f1166 0x1284255870d025a 0x8a438888e316ce 0x181606d86ff044e) (w 0x3ac347c18702e1 0x15bc314855101ba 0x17bc2038409148a 0x174c46686930d5e)))) (q (q (q (w 0x181438584d10fc6 0x8a4388820f11c6 0x89c11180e5028a 0x2c0c4fa460581b6) (w 0x15145eb858d1822 0x25d446e87e30d7e 0x3744fa8c269297 0x20bc283894a9437)) (q (w 0x134426d8a1b04c2 0x102435786bf0ade 0x15144a687e3080e 0x83c47186050e1e) (w 0x3940a282290e22 0x36c37f82270446 0x18162cc871081b7 0x252e3f1866719c5))) (q (q (w 0x30a2515c5070d9d 0x4945e44b03838a 0x238c61d88791996 0x6dc3e38a7290f3) (w 0x1b6467781b78346 0x1f8243cc27710f2 0x21e406f8a73009a 0x1f7c2e587e30cce)) (q (w 0x238c06d85d30bde 0x22ac14187ec90f3 0x36c471847f02d2 0x2152455c6050ac6) (w 0x2e4c3868ccf0646 0x28ac383866706c2 0x321c3f185b70fda 0x113c455870f0a8a)))))) (q (q (q (q (q (w 0x238c23f88790dee 0x33ba43cc6050ac6 0x1a4c07c86d91316 0x36c47181690fc6) (w 0x19ec245498b8e16 0x2db425082830972 0x39c070899511e2 0x11fc0e28a511502)) (q (w 0x333c19184f88507 0x1c1c33385050e1a 0x321c3f186cf1456 0xa0c38784af0a8a) (w 0x13444c586f7089e 0x238c0b488790e16 0xa0e302856301b6 0x113c383807d0ded))) (q (q (w 0x714455824f0882 0x88c11380e504ea 0x22da33dc0db0506 0x213412748798276) (w 0x28ac5df844103fe 0x8d443c870d0962 0x113c1368bd69157 0x136c50d88ab0dee)) (q (w 0x102435786bf0ade 0x15144a687e3080e 0x158c471867b0e1e 0x9d40a2820f0c0a) (w 0xa0c111822701ca 0x15143f4426d81b6 0x1fa6584867b8e1e 0x9d4136870b09a2)))) (q (q (q (w 0x83c111822701ca 0x158c06d88e30506 0x9dc581426d8c0a 0x6dc15d42839986) (w 0x22ac07241b784ee 0x15140db8223044e 0x1b642b182830e1e 0x330c13b80b3017a)) (q (w 0x89c3f480e4836f 0x13444c5820f0446 0x330c13b81b70e16 0x158c06d88e304da) (w 0xdec67540db8c0a 0x6de3f186af0fde 0x100c3748c4b0e39 0x9b62b1847f036e))) (q (q (w 0x23fa141c3211509 0x313c37a46058fe6 0x36e06d86f88dd3 0x1fbc4bc837b0db5) (w 0x36c0658bb68e3b 0x1c741fd8b988fd3 0x2c9406d859908fe 0x1b2a455c88f0fd2)) (q (w 0x2e4c381847f115e 0x2eda4c5c88f08fe 0x33c51b4995819e 0x1c72455c8ab01b6) (w 0xf2250dc6ff015e 0xf261fc8a230986 0x286a539c2b91155 0x2c94114847f1726))))) (q (q (q (q (w 0x9a3f4c8ab0fd2 0x1fa402e80b1155e 0x1fa653980db02d2 0x1fa4082c10516e5) (w 0x89c06d816914e6 0x20456047e99156 0x262a539c0cf1437 0x1fa44ca8a73003a)) (q (w 0x262e455822901b6 0xeb454d83c916e5 0x11fc4c5805d038e 0x1fa406788ab0452) (w 0x1fa4067810501b6 0x22ac11380db02d2 0x339467686cc8793 0xfe41fa82c907f6))) (q (q (w 0x22bc0828043155e 0x262c02e80b11112 0x1fa40678995111e 0x83c11482270792) (w 0x36c23f81691156 0x5960b28348820b 0x1b7a114c05d10bd 0x9e460e434982d2)) (q (w 0x8fe057823e8793 0x8f2120c0af0481 0x2bc410423d815e 0x11e623c8a628d9b) (w 0x32e21a7c475069d 0xf43e346df88ee 0x5e07180168fd3 0x2fda410c46f12e1)))) (q (q (q (w 0x11ac61d485f8392 0x25c64f38cbe9157 0x21aa4acc47b12b1 0xa54651486b852a) (w 0x90e05782429317 0x301a2ffc2950bfd 0xa244e9447388e6 0x274e23e87e0932b)) (q (w 0x1b4a4f3c0af158d 0x2bc42546d3815e 0x1a4623a86909097 0x5ca51cc0af1471) (w 0x11ac4324a638532 0x29ce2358c8690cb 0x5a542c4ab0a71 0xa5c5fa40178196))) (q (q (w 0x2c0e0578be4958f 0x3152405c28b1015 0xa5c4d6446f88de 0x26b623a8b84852f) (w 0x310a584c0af18b5 0x11ac4f14b67851a 0x274e14c89d288d7 0x29c24f1c295171d)) (q (w 0x2e45394a7188ea 0x2db61b6847894e7 0x1fc08282b51075 0x2b025c2c0db020a) (w 0x2e1408280db00fe 0x4160aa814081b7 0x1e7a0aac4d1156d 0x3e63cc86eb01f2)))))))) (q (q (q (q (q (q (q (w 0x21b255bc5070f45 0x21b63c287970d42 0x225206dc0db0e11 0x2f7439c4b8580fa) (w 0x2e6613b8ae4971f 0x1e6206dc59b01b5 0x2f761f28ab905a6 0x19f25f2c59b0e11)) (q (w 0x141c6048831105e 0x20c61b784788cfb 0x1bea0b1c1630ae5 0x4045df4bf5833a) (w 0x1b8c0aa876697ef 0x1d9a0aac0af0ed2 0x554603c7630806 0x134433d4155815e))) (q (q (w 0x1514565467b8e16 0x1db43b387170806 0x95c0578ac90ec6 0x339c4bc87088ec7) (w 0x1bea60ec7e30d5e 0x32f439b4c2793f2 0x1b8a614cb010dda 0x1b6261bc76708ca)) (q (w 0x30ee3f1866708ca 0x69c3dd89b5040d 0x63437749b58d26 0x8a60e182289887) (w 0x50a4f7c2c913dd 0x134428388cb136a 0x1dac3b485450946 0x12ea465c0af0eda)))) (q (q (q (w 0x261a4dac04513fe 0x27fe1d4899f1216 0x10c24b9c9f512e5 0x18411f4c4b8752) (w 0x89c6364c4f84ca 0x2bc0aa876e98ab 0x95c092823c82ab 0x1cfc03080a498b7)) (q (w 0x1c2a62fc76f0e52 0x318e5c9871119e6 0x1dba16cca0105b1 0x70c5e94a01980e) (w 0x36e06d86fa980f 0x7be05c844f03dd 0x2d9200ac015146d 0x2d9615982270446))) (q (q (w 0x70c3e3c7c70411 0x31bc6368ac898df 0x1dba5b2c0db16ca 0x1ba2465c0af1196) (w 0x87a374c7b10a0e 0x1ea210fc4d10d32 0x1ba434cc21f0c0a 0x1ba64658595115a)) (q (w 0x1ba40af81750415 0x1ba20afc4af02fe 0x57c10381750ae6 0x6640bf8b65095e) (w 0x81a0afc0db0342 0x36c2ec81bb02f2 0x100c0db415f82be 0x2e4c23241758166))))) (q (q (q (q (w 0x1f7c42081750dea 0x166c382888f0166 0x30341fd81b682eb 0x2cc0ba86ff015e) (w 0x5e65b2815f0576 0x2bc3b681ef0e2d 0x26d20dbcb93183a 0x80c44786d10d6a)) (q (w 0x13440db8ac501ce 0x33c37c862d08e2 0x166c0d3817901aa 0x2d940af82bb0166) (w 0x1bfc05787e082f3 0x2cc0ba805d0df2 0x1345b2815f0576 0x33820bac1790412))) (q (q (w 0x1be444787df0b96 0x1340ba80d5019e 0xaec5b281790412 0x2e4c3f7417582be) (w 0x1dbc37a80af06f6 0x6de0e3817482f3 0x19444d388ad051d 0x64c268837b0cda)) (q (w 0x5543b486e3186e 0x1b720aac403015e 0x1f8442080cb08ca 0x100c05987df0e3a) (w 0x2cc5b2859b02aa 0x824026815f0576 0x1c140db820701ce 0x2cc5b2859b02f2)))) (q (q (q (w 0x6dc5e9815f0576 0x1c2c3eb871082ab 0x2e7c245866b0f96 0x300401f803b0a86) (w 0x71c104859b1726 0x2cc0ba815501aa 0x71c5e9815f0576 0x2bac3b1415582ea)) (q (w 0x57c575826c82bf 0x317a0bacc550b36 0x2bc3ef85cb15d6 0xad40ba876f146e) (w 0x2bac614417598aa 0x166c62a8175146e 0x36c0aa82b516ca 0x269c2a18c0082eb))) (q (q (w 0x1da437184d106f6 0x100c5b28c3b015e 0x166c0bc81750e0a 0xad451b8cd116ca) (w 0x297437b417582aa 0x1f9c21d844f0e0e 0x28dc37c8b570b6e 0x5d437f80af056a)) (q (w 0x28dc6688b6502aa 0x252a0bac155056a 0x100c0af801f15d6 0x5542cd8c550e22) (w 0x57e382817501b6 0x2b2c072827f0e2d 0x2bc600854303ce 0x5e656280fb04ae)))))) (q (q (q (q (q (w 0x7c0f38ae91295 0x100c56280fb1802 0x1c1420181790e0a 0x2d940aa817502be) (w 0x2eca0afc71101b6 0x57c0bcc05b003e 0x1c8a0afc0db02ea 0x2fec13f8c710ff2)) (q (w 0x1be405c86ff015e 0x57c0aa82b5146e 0x100c06d8b6518aa 0x33120c9c7110e0a) (w 0x3ec60081e715d2 0xad40c98a37158a 0x5e40af80db02aa 0x5565f280db02ea))) (q (q (w 0x5560aa89f901b5 0x2d942cd888f18c5 0x19ea0afc155041e 0x5541078b65111e) (w 0x2a6c0e38a2482eb 0x57c0ba8179875a 0x16c43d415f8b36 0x57e0af871082eb)) (q (w 0x1aca0c9c36b08f1 0x2642a18cc5173e 0xfc01d8035167e 0x5e45b9820d1726) (w 0xae4107859b038e 0x4e425881590566 0xadc080817d131e 0x89c06d815f17ee)))) (q (q (q (w 0x1e8a0bcc71102aa 0x128409281391882 0x57c0808bf702fa 0x89c0bc876701ca) (w 0x2d940aa8223056e 0x1cba06dc59b01b6 0x1c020aaccbf1982 0x2b020afc6f9051a)) (q (w 0x24645b941798192 0x11fc2ce41b7946e 0x16c48d41bb81b6 0x7444fa41ef8386) (w 0x82e022820c8407 0x88e09282570bd1 0x253a113c255049e 0x32dc397426d80ea))) (q (q (w 0xa3e1cf853c84ff 0x1ada159c1c304a9 0x150c073820f0942 0x14f410682090a82) (w 0x31405f8712856f 0x2fc398427f84fe 0x2fc39c42b98ee2 0x134415b44718ef2)) (q (w 0x17660e38a74856f 0x31922f4c3fb13d1 0x260c21a462d872e 0x19b602289968ca3) (w 0x19ee02080430a81 0x1182359c0c70db1 0x16c5f846b7927a 0x1c762cd83dc8dd3))))) (q (q (q (q (w 0xf723b1c8ef0e09 0x11f4381476d9216 0x11dc383447d8df2 0x11d43c344778df2) (w 0x11d45a1487b8f32 0x22ec2fd44759642 0x23be25685d89197 0x23bc191803b0121)) (q (w 0x23be0e3891a8123 0x1ce40e383af056d 0x165c382879508f6 0x2441ee88ef0042) (w 0x2b0424b84348123 0x218c1ee83af0102 0x165c4d240918122 0x267c4858a9a856f))) (q (q (w 0xea41ee85d9095a 0x21841af40918122 0xfb61ee840d07da 0x1a4c3578c31054d) (w 0x11ee34087bb0c46 0x23da340c09108ed 0x1e561bf8861073e 0x1502416c40d1059)) (q (w 0x14f2431c1c7075a 0xeb454d89d9105a 0xf742cb83dd038e 0x24634080911266) (w 0x59e47d816711ed 0x15b4164838f1311 0x22e43e58993165a 0x128c35f86c50f76)))) (q (q (q (w 0xc740b3468189a2 0x1ee422a876c8d8b 0xeac0ba88f90d8a 0x11dc3b183dd00b6) (w 0x15143408a288d8b 0x141c5838b2c8d03 0x1eee0408aa88edb 0x2c4a19fc33f0f71)) (q (w 0x84328482d80ba 0x19460a786c50102 0x1b14328882d125a 0x246a477c9330ca3) (w 0x174010890d181a 0x23dc020881491ef 0x23bc362805d07ba 0xb243f8856e902b))) (q (q (w 0x248c1fb847509a2 0x21641ee85970936 0x8341078ac101ce 0x23e4022866d0086) (w 0x205442c887b00ba 0x24604886c50ca2 0x2c4a23ac3e90861 0x62c0b8465180b6)) (q (w 0x1f4c0b886fa8d8b 0x83c07382ad0c32 0x26e4022866d041a 0x8440d80b301a2) (w 0x166c38080571436 0x1f4e3b183dd0b26 0x1f4c1ee84971435 0x1f4e49689330ec6))))))) (q (q (q (q (q (q (w 0x12c43f8c05b13bd 0x10444858a9f0ffa 0xf741718aad0826 0x23b240ac7d30122) (w 0x205423e48598756 0xfa425887fc90f7 0xf7448681748ffb 0x1f4c477c08100ba)) (q (w 0x205640a891d10f6 0xf7440a837f17d1 0x21ee3b1809108fa 0x243a477c91d11de) (w 0x174477837f05c6 0x21ec40a809107ba 0x20564cc8c948123 0x23aa048c0910fa5))) (q (q (w 0x23042c647d38b26 0xe3c4d4487b8b26 0x242c2b8899f0d5e 0x17ea460c3dd07f6) (w 0x18641fa88b9071e 0x2cc3e982a9009a 0x6bc12f88c1093e 0x85c2a283dd0b26)) (q (w 0x22e609e86fa8fa7 0x20aa460c9dd12ad 0x232e10b81af1196 0xfd2475c31d1215) (w 0x59a477c4350076 0xc741ee83ab1212 0x1d8c23e88f78f72 0xc7c485447788ee)))) (q (q (q (w 0x11de0a7847688fb 0x1d2c1358bef10b9 0xf723a5c0910e52 0x24444f5476390a6) (w 0x253a429c93d134a 0x6544e7485d8106 0x2c84379861f06de 0x18762c9861d0552)) (q (w 0x4a47dc0c10db1 0x4e27f834b02b2 0xf7424d888908ed 0x24463e434b923a) (w 0x21ea484c71d0e02 0x141c135890f8a8a 0x2cc386870f1223 0x16d61b785b49233))) (q (q (w 0x24ec055c0ab0869 0x33437b89190752 0x1c0423b83dd093e 0x244c1a589090e3a) (w 0x6542da491987ba 0x34439486f512b6 0x164c24f80b3019a 0x1c74380847707ba)) (q (w 0x1e343d889091226 0x16d61a583dd1232 0x15945908c470de5 0x344059861d10f6) (w 0x4a30ec3dd08ee 0x2ac1fa40138642 0x4c16340ab88ee 0x187c456861d0a0a))))) (q (q (q (q (w 0x24242c9826b12b6 0xe7406880cd0166 0xf7423b849f0156 0xd2c38e87010b6a) (w 0x2d3c04187168c3b 0x187439382c70fa6 0x24437e871d0e02 0x2ac1ce8477019a)) (q (w 0xd2c2da83dd093e 0xf7424f80ab0752 0x18761ee89130696 0xb1c30f88130025) (w 0xe744ad819506de 0x34405587290dea 0x164c24f80b3019a 0x1c74380847707ba))) (q (q (w 0x18743c689131212 0x24741a583dd0b6a 0xabc3774013925a 0x16d61d689a48697) (w 0x164c0598c7d12b5 0x15c4388461d8122 0x1ebc157879c8c3f 0x1c9e63885450de6)) (q (w 0x1c8c28384d111a1 0x1c9c461826b0e4a 0x8423b479d8b26 0x1e641a587228f5f) (w 0x1f4e02c8aa08697 0xf7424d881388ee 0x1e76224879c90f7 0x9ac31187cd0db5)))) (q (q (q (w 0x1c9c2b786b10d72 0x1c041a584d10a0e 0x1e6a1a5c3dd0b36 0x1c041a587250f3a) (w 0x1bd21a5c3dd0b36 0x1e7c3d88729055e 0x31fc556887b0696 0x2cc06680d10936)) (q (w 0x24423b86fd0026 0xabe1ee859b0e02 0x11dc02c8aaf1219 0xeb415b434b87ba) (w 0x204c206834b095a 0x127a15bc3dd0026 0xf7415786b1829e 0x1c9e47d86f6855f))) (q (q (w 0x26e438686970e15 0x33a41ee859b0e02 0x24437e8c7f0962 0x7438883dd0b36) (w 0xadc15783fb0f5e 0x59a157c4770026 0x243c3a4416780b2 0x2cc127822704ae)) (q (w 0x127c606807f1372 0x25dc4f5801d0a0a 0x1c0423b831f09f2 0x2ab425783dd0b36) (w 0x11dc0b383dc844f 0x31fc113874a82cf 0x1ebc0b3801d1372 0x166c38080910dfa)))))) (q (q (q (q (q (w 0x10c05880cd0166 0x2ab4409805907ea 0x22620b3c3dd08ee 0x17bc153817101e2) (w 0x187a113c5930c46 0x14f42a182270d72 0x1bec4b380730082 0x25da020c9b908ee)) (q (w 0xfa402084af12ce 0xfb41af801d121a 0xfec380847d0042 0x59c63f834b0936) (w 0x11dc37e8013055e 0x1061ee859b0122 0x2ac1ce89070f71 0xf740208913093e))) (q (q (w 0x11d41af42278026 0x104489822711d6 0x10da020c01307ba 0xb1a113c477015a) (w 0xebc40d42af8f76 0x244c54482ae856f 0x24a400983dd08ee 0x270a009c0410e0a)) (q (w 0x1c1420882dd02ce 0x24a400982c107ba 0xeac0554041923a 0x4c2088041092e) (w 0xf7420886b107ba 0xbfa055c92d0026 0x125c15b416784d6 0xabe23b83dd0082)))) (q (q (q (w 0x24416f80211635 0x4e055801308ee 0x1c3438789110ded 0x34c38080cd0166) (w 0x18621a5c3dd08ee 0x1ec430e84a314de 0xd2c3d987290f5a 0xc8c15784b10026)) (q (w 0x10424b8227060e 0x1c0463e80cd0156 0x2441ee847701a6 0x2ae474881a8027) (w 0x10423b814f0102 0x2ca442b40138026 0x89e28384f08083 0xabe38b81670ed5))) (q (q (w 0x4a1a5c25f0dfd 0x1643ca401397ce 0x247400983dd08ee 0x1a0420d876c87db) (w 0x1c3438784d10a8a 0xd84388870b0e0e 0xfb400984b119d2 0x1c7438043ed923a)) (q (w 0x24a41f687048837 0x9ac37b43ed97ce 0x23fc34f86230556 0x65400983610b26) (w 0xea448988c088eb 0xfb400983dd05f2 0x65446586fe85f3 0x11f604886fd0db2))))) (q (q (q (q (w 0x4c21b833b064d 0x30452f432787da 0x1ec437a876f0e52 0xc9c041807708fa) (w 0xe3c1ce892b0e1e 0x11dc1ee814f1182 0xbe41f6801306c2 0x1d8c00942f98836)) (q (w 0x165c1f682f911ee 0xc9e49682f987ba 0x1b6437b80c108e9 0xe1c1d1843500ee) (w 0xb1c23b801307ba 0x4c1ee838306fe 0x53c1f683270e1a 0x1c3a19dc71d0e02))) (q (q (w 0x1c1463e86ff07a6 0x1c0437e809105f2 0x1c4419d80910e3a 0x20c1ac84368123) (w 0x53c1f684770122 0xf742cb8013064e 0x4ac093891e8123 0xf7424e8888829f)) (q (w 0x2474496801308ee 0x1641ad83f685f3 0x4c1ee84770932 0xc9e17c89290e0a) (w 0xc9c19189130f71 0xf7417c83830122 0x31fc3a740138026 0xbe6096870c8123)))) (q (q (q (w 0x1b6a193c2ff0f35 0x1cea19dc0bb016e 0xd6639a873112a2 0xdfe009806b0849) (w 0xe0e02e82e707ed 0x1e121e9ccd10e11 0x2fc3bd42b98572 0x2fc3ba43dd8f46)) (q (w 0x106e0aa870887db 0x11d637580c70ee9 0x1cd223bc0af14b1 0xf7439d43ed87da) (w 0x126642489ac88fb 0x273224ec05f1359 0x2dc38f45938026 0x8e417f461d8e6a))) (q (q (w 0x197c35f84f1135a 0x2fcc3ef87e30d16 0x187e0098507015e 0x4c0578c9317b1) (w 0xd1449e84668d03 0x2682233ca310956 0xb0c23046978026 0x1acc384469f8582)) (q (w 0x1ac12f86808d63 0x2d9c43985688d67 0x15a600989750fda 0x17ae00980f10bd5) (w 0x1ada1f6c3ed0f2d 0x1ade51884ab068a 0x1ae63b8825f19ad 0x1a044d6825f0ef5)))))))))) (q (q (q (q (q (w 0x4c05789751122 0x187e187861e8e3b 0x187c39d47498ef6 0x25d443986b90fa6) (w 0x1d2e00980af0876 0x23622ddc0130b75 0x1b6238ec6810e3a 0x1ac38e47638176)) (q (w 0x1c76383843b0e96 0x1d2e13280650d01 0xdfc1c78c0d0a79 0x1b3c2a187d30e62) (w 0x2bc4ba88911956 0x187c386476d8026 0x200230fc43b0eda 0xdac3658a2b0aca))) (q (q (w 0x166c3cb85658026 0x187c3c1879f0f36 0x187e057843b0e3a 0x119c38ec3ad130d) (w 0x1e5630f876d96fa 0x17ce51d85f315bd 0x4c50b8a050241 0x153c2f9872e8f3b)) (q (w 0x16442c7806b0aa2 0x174c311843b0d02 0x4c057897510e6 0xb2425089928be7) (w 0x1de41c783f1134a 0x97c397879d06fe 0x117422f87d30be6 0x224430f843b0f2a)))) (q (q (q (w 0x2bc36886b512ea 0x1f4c39f445d8026 0x1dfc12f868100d6 0x2b3222ec43b08ba) (w 0x1e563d085f388de 0x1d5c3cec0f5113d 0x37423782cd1966 0x108c31c8795159a)) (q (w 0x1b41c18987071e 0x4c286850f0aa2 0x1cc42f987368707 0x1c021c1c06b0706) (w 0x16442c783831476 0x22442e986230d02 0x1f7c420897510e6 0x4c05786d10d6a))) (q (q (w 0x27d42c28a088707 0x1b2c237896f080e 0x1de43bb84d106d6 0xe0c12f82610ee2) (w 0x1f8c42086930d5e 0x1c4400980af0fbe 0x10ec22e869f0d6e 0xe0e2cd861f09ce)) (q (w 0xe0c35b869f0e39 0x25b407243838c3e 0xe0e1c1870688bb 0x97c237c87f0b21) (w 0x2bc4ba88730e92 0x25d443986b90026 0x17ce00980af0876 0x2a0c2338adf0d6d))))) (q (q (q (q (w 0x1cc2233c3830be6 0x31a230fc7710d66 0x8f40e786a905ee 0x13e427f84a1024a) (w 0x97c365846b0776 0x1cdc1838309068a 0x108c23087390e5e 0x10ec1c783c306fe)) (q (w 0x261c0098563015e 0x165c34f87d30c3e 0x16e444886b50be6 0x119c2e989750da2) (w 0xe0c05785250876 0xb24534437f8026 0x22b41a784ed13ee 0x1afc363888b1166))) (q (q (w 0xc3c17f850706d6 0x11ae0098bcc88cf 0xdfa2f9c60d10c9 0xdfe38383830b32) (w 0x1bda1c1c0131419 0x124c1bf461f816e 0x2bc21d86ca8c73 0x18e4381870907f6)) (q (w 0xdac3c1437f86fe 0x1a06187895e8c73 0x199a354c4d1188d 0x333a1c1cb830706) (w 0x2dc39b46b38026 0x9fe13f87770e42 0x1c0235cc36b0e61 0x62c15346c78d62)))) (q (q (q (w 0x12ac1708b1a8e93 0x1e564c9873885c3 0x1c64397864912e9 0x192600987710ef6) (w 0x1c0430fc61f0df1 0x269425086808f5f 0x16ec35f838f1166 0x1c5c3af826b055e)) (q (w 0x2792157c7610ed6 0x1dea3d9c01318fa 0x1b0600987b30d82 0xc3c2838beb12e9) (w 0x4942d2826b0e4a 0x19243608257116e 0x2a6c009843b1106 0x10ec1bf82af0fa6))) (q (q (w 0x19262318493092e 0x125c32489670f5d 0x10ec1bf82af08c6 0x4c3618cd6855f) (w 0x1a242a189a28c93 0xc3c4ba8a2b12a2 0xb9e26182e68d83 0x1b0e482803d0a79)) (w 0xabc16283c3079a 0x1ece1bf86fe855f 0x118c249876d055d 0x2af8e0e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910736390),(4,8597119583838905966732),(8,4543799557155107736773363735101585),(9,95),(10,968374535937318975),(11,869294244556415120),(32,73450766923757856256327884),(56,3320675157441081589766),(71,386576056749472643801173466243810168381466),(72,1116998272918487097),(85,990912325283471514),(87,516155),(109,136352395354206),(110,222104838832168),(124,911198830801340127131095220271),(130,128654740144299),(139,8560329705973257412745),(141,1053944579802652841),(144,1094503917571113162),(145,7416487435123968778406),(153,32038452901873012317683722),(161,1657391190574424112),(167,17833685210873310782750726),(170,105563720261665),(175,12886196287),(176,66498447071048940483936400),(177,1067482319471222954),(178,1941645),(179,1711426688447422493),(182,91276187042908412123127846),(186,120411020517559),(188,824246153520562321),(192,1747432393037717551),(201,1504258906900848719),(209,869295894763380881),(218,4206118886174890491944),(219,1035928531287408799),(220,101167352160422),(221,136351723561054),(233,986406529786921110),(237,864795044317855900),(239,842274846889312426),(247,1035946124346056878),(257,4021768550023894081576),(261,116010759012502),(271,111229809129357253850964016),(273,6973639411135840378912),(275,199018785882154),(276,968376736504078399),(278,12885418031),(280,136351858475181),(286,1414163272303001642),(287,1414163272303001626),(288,1414163272302936090),(289,423370803921633306),(310,846779545021571229),(311,9150679564477508681926),(319,1008911880251736097),(320,105565801365660),(321,129207784661197),(323,423374103060561962),(327,1099011914171326642),(328,8707921672960638042284),(329,36271648864101102147436584),(331,11437373169657520209951),(343,614091709883532988582043582620),(344,12886327359),(345,102816619511962),(347,133605428519071),(348,8265069192108837552161),(351,59485062437019035034756677438475403335),(364,3173191301036161187846),(365,3763523140191885803526),(368,73450914551753090765602990),(371,1022430378534166695),(372,8486466158589753508040),(380,128646820257835),(382,128107534688406),(383,208914390679612),(385,11806780932391455621152),(386,1121529913046163637),(396,12175328513094859710491),(403,14020579458185006104636),(404,70730683825120790760251596),(411,1058448728716075162),(413,702640711069343775),(415,130306893635789),(416,111611974123661),(417,14832836817),(419,8670987648019868377263),(420,105562780344367),(421,12482781245),(423,12322906976431257542726),(428,579421832443497143635309740062),(446,29017319088589939268976656),(447,8966113035201688485947),(448,116562259992721),(449,534855080313171296573014491168),(478,29319808793399880902377504),(480,133605831155925),(482,134706416476340),(484,12550840477),(489,123155906691105),(492,11142315339769518088230),(494,8634085138372831223839),(502,8265123235304366096417),(517,4427619445341766123592),(519,136903762043084),(522,8670987648569691291822),(525,123158188507169),(534,8486430115490425069607),(558,1094490170588496040),(561,123160135155868),(562,12986944728738331623441),(563,69819414122876356180697148),(565,3383355),(566,1585320400987529296),(567,208922913505340),(568,8486367051903113371681),(569,100953940049925980071526479),(570,8043645186437167136801),(571,1441187618846343200),(572,1504258906229702735),(573,108505556890888905677013040),(574,8634085138376321482785),(576,1657383493254381585),(584,1008919575893114961),(586,100061396852759),(588,15237492540627860709402),(590,12765845015779298992207),(612,3187019),(628,7708172336237054321208571025776666),(640,1058470170803388525),(641,129207784546474),(644,32947176566072373462532136),(648,1058458625931436205),(671,981863890114289745),(682,1121529913046376658),(690,4464594004330328743998),(691,114861530212022954393804848),(692,299610809352681358910298521631),(697,129207784276138),(713,2842686),(714,28454928446),(719,26105430022),(720,1860046026913366058),(721,26373865478),(722,927827290380312637),(723,213308745809960),(724,213310893555784),(725,27179171846),(726,27447607302),(727,224853617901608),(728,9150639008432972570679),(729,1896072624640409638),(730,1117026313419022548),(731,3579091739247529934880),(732,3547451),(733,3948017612972844769340),(734,108202661326189092844003375),(735,3318043),(736,3514653),(737,3383583),(741,3514655),(742,3547423),(743,19345063877848428003524636),(744,216057524879400),(745,28991799358),(746,105565331374143),(747,3187043),(748,133605831172279),(749,162181455118376),(751,3763342978612457455622),(752,3186987),(753,8560329705972183711912),(755,3350827),(756,118211593576471),(757,463904850170994730),(759,3547439),(761,126039482249344109966221343),(763,168780672630856),(764,2629943),(765,1666398390298755122),(766,3449143),(767,31435871654542306642878486),(768,3547447),(769,4427475312559356477480),(770,111229661555396967526047792),(771,13577348619989999321136),(772,3350841),(773,3121467),(774,3416379),(775,29319550543490297289408561),(776,1711434386572542012),(777,13355969693751217643594),(779,10551929453568162258970),(781,3121473),(782,8043492070646436339745),(783,86871888109601),(784,2892097),(785,3547457),(786,3468267139824309649430),(787,195168951697480),(788,222656742391880),(789,27506272503542194532073478),(790,111829881547431942942285874),(791,11585037195888474431514),(792,224306009833544),(793,224854490382385),(794,4464603011529381937192),(795,1013416029702013078),(796,981897974974726225),(798,1589827299149742159),(799,788217355628560400),(801,3481935),(802,3514703),(804,8634004018602078355516),(806,3383639),(807,3449175),(808,1035948325248549047),(809,3514711),(811,1657384043413250121),(812,71032767710572707816292511),(813,2842911),(815,3514715),(816,29017651170518961222123548),(818,396364600662482975),(822,14161477815),(823,3023201),(824,1824024375511933004),(826,114363102478407),(829,16309305499),(830,63145794622822810432645099556249657388),(831,11585073225236054728730),(832,1630361895557619791),(834,1117021365884239977),(835,136343804387383),(836,3416427),(837,3481963),(839,1360121175480803366),(840,409871001766641726),(842,8486484121854260568154),(843,35738087718944),(844,111229809516679467396505648),(845,3948026603128125538351),(846,1099011914909311159),(847,123160135155913),(848,8265123242997524987979),(849,2176950013719759618054),(850,3449203),(851,3039585),(852,13577348630435292782609),(854,1121531013698519208),(856,123154966519841),(857,1585380325042389024),(858,3449191),(859,73450914551758039910400206),(860,927828391167139870),(861,100949254004974105169363023),(862,118208238706845),(864,73446191568209444822704190),(865,9003105604190177214668),(866,1360122825754927142),(867,123158188392481),(869,436899747296043070),(870,1360145915297792047),(871,522476936711864382),(872,28186492990),(873,940939013525358918276846411805),(874,34760417753075723381891134),(875,36574286174413573820260414),(879,12765628834200420605963),(884,1094495120404177050),(889,1089950282781990928),(909,927827291655610446),(910,8966153566498823192776),(915,85771571175457),(928,7600878270131204579382),(929,105565331505215),(930,981872135981613102),(932,11806208975238779568175),(933,1094425293093298205),(937,9150593984536427307062),(945,79169199546399),(958,1094501167718318230),(970,108207347069418485685207070),(974,13208413748960497688583),(981,1040455773099507878),(983,105563720744993),(985,8966113035201688486074),(986,1008901983707070513),(987,1504255607157899334),(988,14765744330),(990,2941249),(991,2629919),(992,1117019166458323040),(993,15436030057),(994,3468280653922062172192),(995,846779546632380594),(996,28412155089901337406857238),(997,3449209),(999,8264979067335235330075),(1000,1094503917638443206),(1001,133605160050847),(1002,3984965147614729855008),(1003,1693419988130259032),(1004,8486484160886587252763),(1005,2892063),(1006,240188780772681445136163659798),(1007,28723363902),(1008,423372451981025302),(1009,27716730942),(1010,972895731106103367),(1011,3579078221850369851423),(1012,12617998487),(1013,3468402267056396288026),(1014,3579091739248066805792),(1015,3579091737048506679328),(1016,133605092802743),(1017,1035907085978312785),(1018,711647912471961630),(1019,3481959),(1020,4464634540025644253246),(1021,1058466873409683663),(1022,614091408131751978736469827784),(1023,3023183),(1024,481942341042176062),(1025,3468397749161574006815),(1026,91277699689437103546294314),(1027,1094477526137757846),(1028,1094478076094898346),(1029,1441187618644942880),(1030,4464634535077439062072),(1031,1292567181137403946),(1032,837712415536955408),(1034,127008761110697),(1035,101167352135703),(1036,842272098110234792),(1037,120960977617055),(1038,1288079525166710815),(1039,1040440377856114857),(1040,12987052816778052313120),(1041,1008911880251637793),(1042,13577348622738778431536),(1043,4206100871776381009960),(1044,11437526296992653131814),(1045,1441187618846343216),(1046,8486488680436113793183),(1047,1711434386102509621),(1048,1504258906229694481),(1049,846818694760842776950768074774),(1050,220455571390504),(1051,1044962122311065775),(1052,28412155107915735916339222),(1053,103366643867802),(1054,13355924648408021327914),(1055,11806208974139200765984),(1056,3514721),(1057,1094503917571096746),(1058,232756908816962648371146121258),(1059,299616249481976136593360289821),(1060,3383643),(1061,4746593926611233867846535904485408),(1062,86322065391674),(1063,4280068013498871275549),(1064,3099395317540793450536),(1065,9150679564477173309640),(1066,1040449725382910154),(1067,1094495120471548102),(1068,120960977658043),(1069,3481903),(1070,986391685037818015),(1071,1094503916765667511),(1072,123709286916303),(1073,133605831139511),(1075,2810143),(1076,2547999),(1077,463922442357047343),(1078,4543799555339025543996187421114455),(1079,1040432131183337622),(1080,2892119),(1081,3416445),(1082,9150593972441799458873),(1083,1589804756543856682),(1084,129205234262189),(1086,1062978718233223343),(1088,102816619585650),(1089,102816552321087),(1090,1842007985816543287),(1091,1094504467595583658),(1092,120410952958111),(1093,3383631),(1094,2892111),(1095,1523775),(1096,3416411),(1097,1094503917571162290),(1098,869297544366366874),(1099,2744607),(1101,123702105399360),(1102,1053928081825734717),(1103,1612355193964904486),(1104,8633787858466026315806),(1105,8634085096041432768608),(1106,8265123215508995563547),(1107,8670987641972487217325),(1108,118761685950614),(1109,1585320401255530513),(1110,3481969),(1111,123159933321309),(1112,129206173802669),(1113,3383659),(1114,96716463925155532466552861),(1115,12617998506),(1116,129205167022126),(1117,3039553),(1118,1053962723422486682),(1119,8080642281020750913695),(1121,35062243262501873290510368),(1122,8486484158686758821927),(1123,1072111691360620170398830813226),(1124,3121515),(1126,4464580491881910616120),(1127,102816753819802),(1129,1053945129088696474),(1130,378344154972897286),(1131,234211372563513350),(1133,1116979576859156510),(1134,3416435),(1135,13892837422),(1136,1711431637323751453),(1137,10603716655),(1138,7084261359569871495198),(1139,120410953302203),(1140,116009215451290),(1141,8302021240799134081227),(1142,120960977617083),(1143,990912329042026706),(1144,1117026313418735794),(1145,120960977199255),(1146,846779545692676255),(1148,1035946125889749142),(1150,1094495120404332698),(1151,202317320814640),(1152,1013431426891849943),(1153,864776894657568827),(1154,995413729243398294),(1157,123709622509772),(1158,1013429223841546390),(1161,123709890977992),(1162,8634112159971199967296),(1163,1914089222441615402),(1167,17833685210871661313736710),(1168,136355885252797),(1170,118761685475478),(1171,1094477526070509718),(1173,123709286916241),(1175,1094477526070542490),(1176,869297544030929050),(1178,126447528566823),(1179,119311374598343),(1180,842274846687944858),(1181,1094495120471548054),(1182,133605831188693),(1183,1094498968963555482),(1184,1058466322915647686),(1185,136355885293748),(1186,120410617782426),(1187,1094498968359362743),(1188,133056142303399),(1190,4464630031477811691576),(1191,846779545021571226),(1192,3948017612972844769342),(1193,436899197137535038),(1194,3357685767219580567558),(1195,8634067138824709456076),(1196,3209985700644520198175),(1198,986391685037965471),(1199,199018786078794),(1200,7933050324479871901896),(1201,1040449725517127830),(1202,1013413832088191132),(1203,118210050654367),(1204,3911061066183834943494),(1205,134156727762995),(1208,6641625096034969722911),(1209,63145794013751172247063839162172342312),(1210,27918057534),(1211,1058470170803519662),(1212,3579091737047298474013),(1213,436899197540089888),(1214,226507180834876),(1215,7708187195749282681807231766986832),(1216,423371354281492506),(1217,126457998663854),(1218,1117027413668823244),(1219,8486475169637500305608),(1221,4464535439940503592992),(1222,128657021952174),(1224,136901614297260),(1225,1612355193965133894),(1226,4464535439940503601184),(1229,8560329705974532849870),(1230,8671005660219488985293),(1231,1058469622188753101),(1234,1117026313418997970),(1235,299616552193190518950048956448),(1237,27506272503543844001349638),(1238,12765628834750780792858),(1239,8707921672962785788108),(1240,117659958239255),(1241,118761685926067),(1243,12215238719),(1244,95667175825457),(1245,136355885326525),(1246,481936842544365616),(1247,86441553801710807428620317),(1248,133605831123122),(1249,8634058125577939419334),(1250,123623216985053249566662666),(1251,224854490456104),(1252,3984920108318981578781),(1253,3210111814629971255306),(1256,477437642238148614),(1257,355810211233259542),(1258,1032515441575013017177448480794),(1259,264944558653512676857186967592),(1260,133603012305055),(1261,120960976576539),(1264,3468267126628559306774),(1265,255044061059643080644877484079),(1267,423371354281426970),(1268,118761685925911),(1269,129207784677578),(1270,129207784538314),(1271,118761684787223),(1272,101167351095319),(1273,3357699280767510208583),(1274,490938543704014888),(1275,1657383493724545103),(1277,118761684885527),(1278,1558295504352436253),(1279,601709891971112877298493800648),(1280,9150593984536695742522),(1281,1666456664415027250),(1283,136354476007629),(1285,208914994782300),(1287,14497276102),(1288,1666456664482406450),(1289,67133519155187911042231414372339908647),(1290,1121523315976626377),(1291,9150679564477508780242),(1292,1504250109599760391),(1293,120408805474463),(1294,1094504467595583690),(1295,12322848430735546228806),(1296,222108463186019),(1297,9150593985088197378198),(1299,1630361895557636173),(1300,1711434386572664924),(1301,522476386956050494),(1302,127008761258150),(1303,136355885162676),(1305,15200409884801068564512),(1306,129207382008015),(1307,101167351988383),(1308,777500098112323837167787278395),(1309,1441218405574598697),(1310,225331384385924658206475542551),(1311,1094478076094881962),(1312,940931148386984615847521665084),(1313,1058452027854921882),(1314,202317119627341),(1315,202317119479885),(1316,127008090284233),(1317,120960977158219),(1318,111838699131638170830815314),(1319,103916265373863),(1320,1094477526137757862),(1321,121510733349021),(1322,1121523315976511686),(1323,1288077325875019807),(1325,120960977617053),(1328,3911115109379363389446),(1329,1360112928808026143),(1330,17531343052985563827470346),(1331,4280162592940142247998),(1333,102816619479190),(1334,134706416484541),(1336,856689267197407851383156326406),(1337,436899195795005469),(1339,8006855317920656318642),(1340,1094478076094898330),(1341,1121529911972421813),(1342,1914087023150121030),(1343,16376553698),(1344,73450729886136926427529384),(1346,1099011915513651410),(1347,8486479672687237652682),(1348,123709756661965),(1349,1058462474557808840),(1350,1121523865060548665),(1351,129207784661199),(1352,986399382491603098),(1353,118761685901513),(1354,235301998436383),(1355,4206114383674774749224),(1356,940870701837821535947617566792),(1357,133605160050871),(1358,133605361270971),(1359,1058460275534569670),(1360,133605160050838),(1361,133603213525146),(1362,8486511180284925698087),(1363,66499000721098271890817174),(1365,133605428519069),(1366,127008090284239),(1367,127008023109787),(1368,1117019716349272262),(1369,1121523315976560841),(1370,299610809426571919645968105504),(1371,128657893728352),(1372,12618090910408166268950),(1373,12618090910408166268998),(1374,1094493471136932041),(1375,133603280773274),(1376,100616052662426),(1377,972895731106570441),(1378,12349530278),(1379,11437373169657520111647),(1380,106115557187752),(1382,544999883657510952),(1383,1711427238203187229),(1384,544995485342662708),(1385,851283145454321821),(1386,103916399558813),(1387,1842004685268148230),(1388,11806461178467313950752),(1389,114859759193963849717293088),(1390,1824007878944710662),(1391,123709890822301),(1392,986403780672577695),(1393,102816485294234),(1394,986391685037899933),(1395,1094501717474140310),(1398,1058449279075868826),(1399,8634098642579275219111),(1400,124807925784691),(1401,1044962122311000233),(1402,8670987648019868508330),(1403,12215124031),(1404,436897547668766752),(1405,1053962723153674399),(1406,1040428282691272873),(1407,10551947471814962438173),(1408,711654512695975969),(1409,11437499272096421175318),(1410,13651113095330338922551),(1412,11585037196439035723823),(1413,1950092726733496362),(1414,8523382168583801094294),(1415,864795044317896860),(1416,1711431637256339501),(1418,1094498968963571890),(1419,2250736987815372996614),(1420,1040432681274695830),(1421,1040455772025569454),(1422,119857237205085),(1423,120410684883144),(1424,1089984367642452046),(1425,1040450824827379878),(1426,85771571437601),(1427,1612398074918617126),(1428,1040449725651321031),(1429,8523413693780991590574),(1431,129204025663563),(1432,1878064824006098994),(1433,3468267135425726201894),(1434,11437499272096421175334),(1435,58035413021504564328890512),(1436,1044962121573064870),(1437,1058470169796755610),(1438,12214329391),(1439,16376553623),(1440,1414162722278776874),(1442,13651113095330943262770),(1443,1657381842778980369),(1444,12617969311018801094687),(1445,1008892084880941117),(1446,10551893428619433992218),(1447,1058469622188712090),(1448,842261101920100502),(1449,14630527069),(1450,12986944728738331623453),(1451,9664471121),(1452,183624952045642),(1453,927847081589481519),(1454,355825057190625311),(1455,20065632262),(1456,2140029502325308604422),(1457,986391134678106271),(1459,436884902009831455),(1460,8486321992267675230262),(1461,120410080772283),(1462,12322888965331752706065),(1463,1094503917571063974),(1464,1094503917638443174),(1466,1008893738108059706),(1467,10603716663),(1468,12215107647),(1469,12322888959833724805151),(1471,134156727582907),(1472,128653464543262),(1473,1585320401323024416),(1474,986394433817034909),(1475,990912328639144093),(1476,13355929156955920621615),(1477,981871586695684126),(1478,1121523315976298665),(1479,8486430102296889712670),(1480,1013431426757615773),(1481,136354475982937),(1482,36573806509522563510165566),(1483,1117012564825276509),(1484,986394433816969373),(1485,1843264),(1486,102816686727327),(1487,1008921775722152029),(1488,927841585306673206),(1489,134706416558269),(1490,12214345791),(1491,35062243262501873021878301),(1492,120406858768467),(1493,73450914556265487358607560),(1494,13208386729564038815782),(1495,108202698242195238399959087),(1496,224308023345251),(1498,14630494237),(1499,100616052662429),(1500,18438258805648117498970122),(1501,133602945056927),(1502,199018786078762),(1503,1117019716348870822),(1504,1693419988130259000),(1505,1504255608164573254),(1506,129205234262191),(1507,990912328102273181),(1508,6899906535768945041562),(1509,846779546229620893),(1511,1040432131317530791),(1512,120410617364555),(1513,118209849516210),(1514,1040432681274720431),(1515,4464630031478080127036),(1516,601692659760069931654302892058),(1517,1040437628540108969),(1518,6937153602757642903437406078885910),(1519,8671010152272834715817),(1520,930967483828784874551069016104),(1521,8523364137141049614495),(1522,1581152),(1526,1843320),(1527,9150620988537844391975),(1528,1094495120403939478),(1529,28454928443),(1530,106114751733806),(1532,1094498966815842487),(1534,136355885293753),(1535,11806208975238779494432),(1536,134156727550135),(1537,1819518574713471015),(1538,10603733055),(1539,118210050850999),(1540,1630361895557357615),(1541,1099011913835569335),(1542,14497276083),(1543,3948026613573687312401),(1544,222657614946376),(1545,36272091640008664647409713),(1546,133605831172283),(1547,224306882388040),(1548,4464639043075850993704),(1549,36271648864101102483046444),(1551,1117019716348993711),(1552,10847144907794660253719),(1553,134156727836850),(1554,1842038771873669164),(1555,127005942538286),(1556,1008893188419747873),(1557,1013413282802032797),(1558,133603280773277),(1559,1657388991282389040),(1560,113652604392406126262943792),(1561,13208413748962376736815),(1562,133605428519099),(1564,1914089222441812010),(1566,1751932692720738310),(1567,9187573052624927580329),(1569,1035907085977919535),(1570,13208337187768711716937),(1571,1657381842779119633),(1572,3579087224650907090984),(1573,1094495670428688586),(1574,1751930493697449994),(1575,1414162721943052317),(1576,28411933724469953783218207),(1577,17833574498879822037737478),(1579,1711431636585504828),(1580,8195009592078595304595239553302568),(1581,1414234198319259698),(1582,8966176092743230144678),(1584,6368958884011645846577117779017768),(1587,34760565381074806249078826),(1589,423374103060537376),(1590,101167352111273),(1593,13651135613328006242354),(1594,1117012562409168989),(1595,7084391996402779259034),(1596,113259362132049),(1597,1121523314097201318),(1598,136351656190009),(1599,136352327213111),(1600,117659959279639),(1601,3468280653922062164000),(1602,1967626492090249233019706968113183),(1604,9150404794861318774800),(1605,981863890114289680),(1606,14315218390085811142728),(1607,28413114347620815381717014),(1608,3910970976596954005510),(1610,127005942538409),(1611,6491118844266153468708620952002592),(1612,8043744286519219970071),(1613,15827716276895894200349),(1614,1002817873485658216164776730630),(1615,3579087224651779645480),(1616,297140974715045566830726447156),(1619,4243174508307478405146),(1620,1094478076094881946),(1621,128656685768782),(1622,9150512902143969075257),(1623,111829881506892948957519927),(1624,1053962166686457949),(1625,1824007880823758854),(1626,34759827421229969580310534),(1629,108203104088588605979025455),(1631,105559626096671),(1632,86867928686625),(1634,86871888371745),(1635,9150566947541339070491),(1636,79171347423311),(1638,13825220689),(1640,86871083065377),(1642,927794855727005758),(1643,14020579451587936239676),(1646,133605092688055),(1647,3579091737048439570464),(1652,1117019716349255887),(1655,7121285486749087408273),(1656,1040450275608486038),(1657,4464575988282283245624),(1658,66498041368780108440174737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546947,get4 s2546947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b023b6c28b17fd 0x166c15746c18026 0x30cc38542af88c6 0x1bbc07886e08f77) (w 0x1de42f5874e8f9b 0x165c157481391c6 0x6fc40c42af88c6 0x8320dfc251049e)) (q (w 0x724469446380b6 0x1f961c787e49033 0x9b2432c9510f45 0x27da43dc2770196) (w 0x210434986bf12fe 0xdac283868d1166 0x292456f487f8026 0xabc2ce88998926))) (q (q (w 0x2e0c15188fe9183 0x1a3445988410d26 0x1264349468d86d6 0x18cc09888ff0016) (w 0x13c425386790bce 0x9a4133868d12be 0xc3c233850706d6 0x1d843b5875f0ece)) (q (w 0x2992233c1690966 0x13bc108818f00d2 0x22cc15482ab0146 0x1afc08486230b9a) (w 0x9ec66b80e50d92 0xfd40268c2d04ae 0x1e24250816914f6 0x126600982891956)))) (q (q (q (w 0x95435f81250b41 0x30b412b809319ae 0xae439884990a6e 0x1dc43c48cab0ea2) (w 0x165c23387d30942 0xbfa24cc43b0a4a 0x16863d186811192 0xe0c18787dd0e75)) (q (w 0x95c2d081550026 0x10ec1fa804d185a 0x17543e984a10b2e 0x119c1d687d30932) (w 0x55621d85250b2e 0x5542ba81c90a79 0x14942cb8467075a 0x15dc52841558876))) (q (q (w 0xeb40aa8c0b0202 0x10ec292859708ce 0x1e2465584ee82ab 0x126607e8c7a8707) (w 0x30b413d8b8d01c9 0x10ec2338155060a 0x23042cb837f0a4a 0x4c5e14155855e)) (q (w 0x168661686fe88cf 0x1bfc2d080931031 0x1c1c157837f02aa 0x128449e85b482ab) (w 0x1d9c187887f12be 0x10ec3b0876b0ede 0x16d613b8c2c8b43 0x5541bf859b0b42))))) (q (q (q (q (w 0x16d43b245a1855e 0x554157837f0b42 0x1d7a0aac1550b32 0x27dc14e87670b36) (w 0x108c32e88ad0286 0x141c2dd84d112a2 0x1dac3b78769061e 0xa76009843b0ec2)) (q (w 0x24f44d2838f185a 0xdfc1578155095a 0x163c56687b08b43 0x254417581090b22) (w 0x192456f80e510e6 0x26ec34e888312ea 0x95c13c827b012e 0x24f44d2838f0876))) (q (q (w 0xa742d08013095a 0x12b449e89a5071e 0x1674157837f02aa 0xabc1bf829d0b6a) (w 0x12b449e89a5071e 0x165c14ec70702aa 0x30b404b89668b43 0x16d62ea86c0812f)) (q (w 0xfec2da86cb0f45 0x17544a845b58baa 0xf741b587e68b77 0xe3c43283590b76) (w 0x25c2ea85b5130e 0x1bfc2d087030d3e 0x10ec157815506fe 0x25c2568862812f)))) (q (q (q (w 0x1c1c14e859902aa 0x55603a8aa2812f 0xabc61680931545 0x21f2049c097027a) (w 0x261a14ec345067a 0x1eca1acc3c3078e 0xb8442940938126 0x2fbc36242e18956)) (q (w 0x27ac25087ba86ff 0x1b4435a8097064a 0x327406e43dd8026 0x5c410e82a101e6) (w 0x9a413384d11862 0xf743ac872b1482 0xbac22f843b0316 0x25d443986fb15be))) (q (q (w 0x1a4c30c87df0b96 0x165442d87e30d5e 0xabc04b809305c2 0x216c37d837f0026) (w 0x25c04982e10b2a 0xc944f5437f8026 0x226c07884b90942 0x1f4c1bf87790e9e)) (q (w 0xb8422f86d10d6a 0x1bec1578b91012e 0x166c00980930e86 0x24c5c88a9a8127) (w 0x105c38e4093855e 0x24c35b869f06b2 0xf346054093812e 0x165c04942e18786)))))) (q (q (q (q (q (w 0x4940c5816e86ff 0x174c2f786fb02aa 0x1b2c3bb41558026 0xfec3a1843b02aa) (w 0x330443b8b8282ab 0x55440987090316 0x1bec21d871d0e06 0xa7427f81250e86)) (q (w 0xcf41a282af0f66 0x25c35b835908c2 0x24c2cc837f0d3e 0x264402d880682ab) (w 0x118419e87b30a22 0x1adc34f809306b2 0x1c1c0aa809706fe 0x25e00986d08127))) (q (q (w 0x262a0aac2890e01 0x30436e429d8026 0x2fc39f42af8e26 0x4c3f143598f4e) (w 0xf0e00987ea86ff 0x1e32157c33b055d 0x182c308433b9642 0x4c05143cd847e)) (q (w 0x29e00980a68147 0x123a1eec01307c1 0x4c24543e18026 0x29600980a4882f) (w 0x109a054c0130151 0x4c21244278026 0x108e0098422884b 0x122222fc0130919)))) (q (q (q (w 0x4c1f244618026 0xf9e00983e687cb 0x10a21f1c01307c5 0x4c1a944298026) (w 0xd56009835486a7 0xd5a1a8c01306a1 0x4c41c43578026 0x122e00987e08913)) (q (w 0x1fb2246c0130f91 0x4c232448f8026 0x1446009894c88cb 0x213a2d0c0130c49) (w 0x4c40645b58026 0x175600986d68b77 0x25d22e9c0130ba5 0x4c3ef45e78026))) (q (q (w 0x165600985948c17 0x2782121c0130485 0x4c36946258026 0x197600989c88c93) (w 0x1fba346c013143d 0x4c143469d8026 0x1ade0098800850f 0x269a360c01314cd)) (q (w 0x4c2db46c58026 0x1b2600987f88b6f 0x1b3a368c0131089 0x4c5eb46cf8026) (w 0x1b5e00989808da7 0x265238ec01317b1 0x4c60747438026 0x1eee0098bf28f67))))) (q (q (q (q (w 0x1a6a274c01309d1 0x4c4de469b8026 0x1f760098c6a8f93 0x27523e2c0130f89) (w 0x4c62847df8026 0x1f8e009897e8fc3 0x2cca3f3c01318cd 0x4c64247eb8026)) (q (w 0x1fbe009886a8fdb 0x279a3fcc01313c5 0x4c40148018026 0x20360098c829007) (w 0x33ca409c013194d 0x4c51548398026 0x213e0098b94908b 0x2d52429c01317b9))) (q (q (w 0x4c46648638026 0x21ae009897890cb 0x6ea06dc01301b5 0x4c66f41bb8026) (w 0x21fe0098ab490ef 0x182a009c013191d 0x194c1f2489b9936 0x2306169870a9167)) (q (w 0xf9a356c6ad14fd 0xb4c1f3486790ce 0xf9c1cb87069193 0xc3c23987929197) (w 0x1e6423c878e88e7 0x2152466c35308e6 0x27bc1aa48d1863a 0x1f6e3ed845e91b3)))) (q (q (q (w 0x309a47bc2c906a9 0x1db415488fb841e 0x1eac09c84b0920f 0x22a2484c19b02fa) (w 0xce429048a980b6 0xdc4333869308be 0xd8c21f845e921f 0xfd40ee83c49223)) (q (w 0x10ec17f41dd8412 0xbf617e84e2878b 0x2f22271c1c31795 0x203c053491980fa) (w 0x170c33383e0901f 0x2476053836b1237 0x2c5a491c3b511a9 0x5bc0058003021a))) (q (q (w 0x17bc05380a502e2 0x258a494c1d10b9a 0x223422f492d8756 0x1d406480b09267) (w 0xab449482aa927b 0x17bc64b49298c46 0x7742c0494b8c46 0x84412c82a683bb)) (q (w 0x49c09585ab01ba 0x5c40b780e901de 0x253614486230bde 0x100c305884108c1) (w 0x25b62e685d292b7 0x1afc520496f8152 0x97c2e9837f0c46 0x21cc2f34975815e))))))) (q (q (q (q (q (q (w 0x2036145880c92f3 0x90a4bfc66308a1 0x23dc1f94981825a 0xf84446835487e7) (w 0x9ac3b6488d86d6 0xc0417d894091ef 0x238c0c6816e85f7 0x3345a84301813e)) (q (w 0x262655c877491c7 0x262e0e1803b04a9 0x22f24c7c8910851 0xf124c8c085007e) (w 0x9ec27143c584ae 0x26562bb853c89c7 0x293a4cbc22b0411 0x24bc53c820902ae))) (q (q (w 0x220a493c1c5124e 0xe5c1e14015802a 0x26861cb84289333 0x9024d1c17d0df5) (w 0x2424d3c1530296 0x20dc37d409198fa 0xd4c44b8b4c906f 0x26d61bf8a329353)) (q (w 0xf9a4dec3970849 0x22d439049c9872e 0x18624e6c7770ece 0x275615489cf86fe) (w 0x277659286b10eed 0xa5a4efc43b08bd 0x22b42ca49e1834e 0x27961338ad093c7)))) (q (q (q (w 0x14824f3ccad0ee1 0x22b441249ef832a 0x1d2a412c595136a 0x6543a1474b8892) (w 0x1f7e22487de93f3 0xd5a502c65307cd 0xf7e32280a907be 0xd4a504c18b1369)) (q (w 0x2cc42f3447388e6 0x111436f88d4941b 0xb541658891088e 0xc3c5ae85e712a2) (w 0x27f437b46df872e 0x287e191843893fb 0x105a48bc9170b29 0x9dc1284a258882))) (q (q (w 0x4dc13a88b69457 0x28ce34585949463 0x25f6283837f12f9 0x2e0a083c10702f9) (w 0xdec22f4a418882 0x293e1b583e09493 0x182a240c1950901 0xc3c48b4a598c8a)) (q (w 0x29760a0824c922f 0x297e1cb830f0851 0x299e3aa87510eb6 0x1cd439d8a5f0e79) (w 0x25e42c8473d8e62 0xcf619e835e94bf 0x29a630585cb0149 0x18c2537c32f062d))))) (q (q (q (q (w 0x1aea53ac3fd0802 0xd9431846bb94b2 0x113c2db4a7b86d2 0x30412e87c49507) (w 0x16d62a285b48183 0x22ce16988b30c15 0x297a554c1950d2d 0x15143674a5f84be)) (q (w 0x2b2e31583dc956b 0x2ba61b983790b51 0x12f625480f30979 0x27c60280b71169) (w 0xfc2568946916b 0x2bae09e8a510202 0x1dd2583c15f0bcd 0x28cc279461d8c3a))) (q (q (w 0xf9464c87349467 0x26d43974b139576 0x2dc3944b1782be 0x166406d4b218efe) (w 0x36c15a888281b7 0x2cc62a28530965b 0xe6a121c1af0485 0xe6e1f283e70766)) (q (w 0x297c2c683bf0aa5 0xece1bf86bf04be 0x85412d8c530149 0x1f142e6804f0422) (w 0x154e2e9848b136a 0x2cce042898d1179 0x7c57e84af068d 0x40a5a1c13d033e)))) (q (q (q (w 0x17fa5a6c11503fe 0x219c52b45ff89a2 0xdac3e4486780a6 0x1e1c316878096a3) (w 0x1e2e3c1878b0f12 0x315a451c8a30f41 0x1cc230dc2ab0c36 0xf8a5aac73b13ee)) (q (w 0x25c327848f1752 0x272616989c896cb 0x148a3b9c9890ee5 0x8b4305498993c6) (w 0x2df6429878296e7 0xd5a5c5cb8b0e6d 0x186a44bc0a7112e 0x1cdc39787350316))) (q (q (w 0x2d2c3bb461b82be 0x124663c84909697 0x2e2c2db4b9186a6 0x25e64bc82fe972b) (w 0x4a40ec96d1039 0x22b434c4013815e 0x11043f646998b2a 0x66e0cd86fa8fdb)) (q (w 0x306a4b6c36f06a9 0xc1c4af4bb385ea 0x27c5bb896e9787 0x2f2e01086f892df) (w 0x2f3614a86fb0e06 0x1bec37e80db0459 0x2f2e3818bcb179a 0x57a5e6c1010df5)))))) (q (q (q (q (q (w 0x2de45e5809f01b6 0x1b5a5e5cbcb013e 0x1fc24f8c62513e2 0x24e410647f185c6) (w 0x55c0e28b3f1802 0x302c0218a79125e 0x273e4e782a697af 0x2f664c581570fd1)) (q (w 0x2f5c0f185770465 0x7141068209022a 0x2f7601f89468467 0xe0401782e10135) (w 0x330439b402f8062 0x1c22018c72f0c36 0xc4053809b997e 0xba416185610b2e))) (q (q (w 0x5cc2f685cb005e 0x50442f84f70046 0x2bac07380ff0df6 0x16c12b804d14a2) (w 0x4942a1803500ae 0x31dc5ec80e51316 0x2f5c0f3803b038a 0xbe11987e917ba)) (q (w 0x13dc17483870045 0xc0a011c1410956 0x1be2018c5c30c32 0x5840598031014e) (w 0xb0c1628023003e 0x15dc4dd85610b3a 0x79c63b802f041e 0xec02b803517b2)))) (q (q (q (w 0x2f7402d8bd71316 0x8cc02687e904ae 0x71406d8bcb0e06 0xbe20184168047) (w 0x255a018c1c3040d 0x7164958387073a 0x1c6439780b50dc9 0xa6405340b5855e)) (q (w 0x5e603981788467 0xcfa157c2951009 0xa6440742e1868a 0x30605780c085d3) (w 0x2c4a181c0af14bd 0xa64539433f87a2 0xe061468928868b 0x6ea145c28b1295))) (q (q (w 0xa542f545778ac6 0xa6614c891c8bd7 0x1caa146c28d0ad1 0x14c464456991ca) (w 0x186e2e68a568bdb 0x21522fcc5f91051 0x98c58843438686 0x201646083dc8e57)) (q (w 0x203e39a8c730e7d 0x1bea42fc39713f9 0x2a0c37b40fb81f6 0x20c652c88309193) (w 0x1c5a466ca591199 0x10ec2278437109a 0x36c38048e58832 0x24a65a9845e923b))))) (q (q (q (q (w 0x2de24a5ccc50e11 0x2924abc15f01b6 0x26ba212c4250cb6 0x47457e465b8a26) (w 0xef4397498b95e6 0x1d824fec7350e5a 0x297e398878300d6 0x1502083c139020d)) (q (w 0x2e52539c3ad0392 0x2adc48b4aeb96f2 0x2c463cb87850f46 0x15ba589c30f06a5) (w 0x1f0e04b87cb0f86 0x1cfa5bcc3590efd 0x2f0439f4b958ad2 0x65436e4bd78e72))) (q (q (w 0x27f45eec72f17b3 0x246e48d80a493fb 0x1f12575caeb0e6d 0x11043c14be7832a) (w 0x2fae0e48c2297d3 0x32aa5f7c2d307b9 0x2fce291851f06d6 0x101c204820318ad)) (q (w 0x14d40d3886e8407 0x2fde29284a1095e 0x2fee3ac80530e71 0x23ba5ffc36b0ee1) (w 0x1d045fd48ef8752 0x2e3c1f183dd1692 0x26e43e2474187ba 0xf841b38c169373)))) (q (q (q (w 0x2c0994c01882e 0x1be2099c23f047a 0x3016107820900ba 0x1982047c2f3011d) (w 0x12b42a04c0f8672 0x1fc60e383ad0fe2 0x1bf260ecbd90f89 0x6343fc4c2381b6)) (q (w 0x134c28487b09863 0x148c29084d109aa 0x164e2c989ac8a13 0x26b616984a31325) (w 0x1bea1efc5cb07bd 0x2ec3754afd95fa 0x30743974c338eea 0x47c2654c1d82be))) (q (q (w 0x13b207fc0ff14a2 0x1e5261bc5950d16 0x263a3cac73f171e 0xc3c5838b7307be) (w 0x26b43cc43df82be 0x1e3e3cf879b0f1e 0x36c5bb80d31105 0xafe15f84b6931f)) (q (w 0x169a5bbc0b30161 0x84410a818102da 0xcbc19a84ec82db 0x44408684b88303) (w 0x71c01d886e971f 0x3106255867a9877 0xe7c4e083c11365 0x1c2406287008783)))))))) (q (q (q (q (q (q (q (w 0x2da43ad40c58dee 0x314609682ae96d3 0xd5a0bbc1770df5 0x1ad42de4c558c8a) (w 0xd5c2f5809709d6 0xcda62bc2d314b2 0xcbc5304c5f8392 0xf6c0fd432f801a)) (q (w 0x12a433c8c2510ca 0x18042ca87f70972 0xe1c1a44a618ba6 0x31961398ca898c7) (w 0x1c0251fc273147d 0x15e455847638ec6 0x11044ad4c67898a 0xe945298a5a98d3))) (q (q (w 0x31ae03988e8874b 0x174a637c0db0835 0x6241c04b0b9616 0x1e8c451895e8313) (w 0x31ee227816698e3 0x1bd2018c57b0061 0x1cd22bdc6eb18e6 0x236c5eb4c339866)) (q (w 0x1bbc31686f098e7 0x1cd4316873a9907 0x1d8c37c4c858e72 0xd040b284f8990f) (w 0xd0618f897682cb 0x1d9a0c4c1890ba5 0x11943724c8f8fba 0xfc4934c938eee)))) (q (q (q (w 0xaca4a3c9470086 0xec50f42b3810a 0x36c3d74c97807e 0x33742be8a9a9937) (w 0x16dc28c83028afb 0x76c5764c9d8d2e 0x221453a41db866e 0x10ec21b8b1c910b)) (q (w 0x2a8659f8aa09947 0xa6c11688250d39 0xb2443348258316 0xebc49f89a490cf) (w 0x2c413f4ca58cf6 0x47c5df4ca78166 0x1ee44574ca9898e 0xee42c54cad8876))) (q (q (w 0x271c318854f0b76 0xdfc35f8619054e 0xdfc349851f09b2 0x32de3148c588b17) (w 0x163265cc38f1419 0x25ca65ec2a70a2e 0x15ae10d821d0ad6 0x25ce4058621149d)) (q (w 0x199c23085151569 0x73462c451586fe 0x316610b8296839b 0x129a0b1c16309f5) (w 0x61c2d385d70bd6 0x4b460486cd0306 0x2b9e02c8ae69813 0x1dea65fc5751509))))) (q (q (q (q (w 0x1b62661c6f1032a 0xf41fc4ccb832a 0x14e629c853d097e 0x19dc2a584a50d81) (w 0xc4418785ab12aa 0x334e5d28700999f 0x223a66cc1010f55 0xac4080805714d6)) (q (w 0x1c0414486fd12ae 0x31c31e845e99b7 0xdb65e5844106da 0x39231ec0cd176d) (w 0x265c112817b09c6 0x70c5ce8a6b1726 0x1e8c3c887a510da 0x1c141b686d889c7))) (q (q (w 0x223c49e87010452 0x3341a384e312ae 0xd3449380b1095e 0x106466d82291796) (w 0x15c4ab888f00ea 0x336c669870b12ae 0x138e02b895686db 0x31dc467817b0409)) (q (w 0xdb403f81c304aa 0x223c66984e312ae 0x36c59e436d8562 0x1e4637d836d09c7) (w 0x4f45ef8ac911e9 0x36c4ab888f1106 0x1e96385879106da 0x317a436c0cb0d79)))) (q (q (q (w 0x220c1a384af015a 0x10643d284b3111e 0x36c5e5834d12ae 0x2d1a056c79106da) (w 0x222c58947918ffe 0xd3406784910cce 0x36c447888301a6 0x117c5e5836d12ae)) (q (w 0x2cc05687090e1a 0x124420c80cb115e 0x34c5e5834d019e 0x255c06d888f1106) (w 0x11042db40ad86da 0xece35583b286db 0x13bc14386330a52 0x1eec34585071682))) (q (q (w 0x97c4be85d30b72 0x18cc1d946ab815e 0x2840fc43b3815e 0x8440d484770dae) (w 0x2bc2e986010c46 0x1ac22847a584be 0x6bc33f8377189e 0x18cc1d986630c62)) (q (w 0x97c05785d30b72 0x19fe3d283030666 0x1aac2948ca10a3d 0x22b45a084ef050e) (w 0x174c2dc87bb0d16 0x2bc12f897d077e 0x14a628383030666 0xccc29482f513ad)))))) (q (q (q (q (q (w 0x20ac3e4851f042a 0x174c31187bb115a 0x2bc12f897d077e 0x1c12294c5070606) (w 0xd441ee878d19d2 0x194c32284eb0a4e 0x10741aa831687bb 0x1eb41ee853512be)) (q (w 0x18c417882f709a6 0x1eec345860b0c8a 0x25f41df85e711ba 0x141c18180af04be) (w 0x4be31d876f025e 0xaf451384a30525 0x1eec345851b025e 0x141c1d986330606))) (q (q (w 0x4be0c8818f0ede 0x29ec39f80210f19 0x12c409786b70cfe 0xecc37d8525035e) (w 0x14a40c586ab0c66 0x2bc12f897d077e 0x1dbc3d885070606 0x13402f8b76825f)) (q (w 0x11dc0fc86d70e7e 0x4bc10881a90f4a 0x2bc2e986010c46 0x1b12097c76f04be) (w 0xa4e28b85190c6a 0x123c34e8377182d 0xf764f18606857b 0x2b4222839112a1)))) (q (q (q (w 0x4f40b18bc48a4f 0x181e20188628a53 0x18d6169840307c9 0xc1c21d893306a5) (w 0x10c233fc439086a 0x170c183866713be 0x19fc02f80a51352 0x23e2e0808e8cff)) (q (w 0x182c4358a8313aa 0xdac54145c1889e 0x1b1620e83508d57 0xdac3d2c3db06a9) (w 0x76443747ff90ee 0x25f40ea89d490c7 0x2752435c633138e 0x40453548f5842e))) (q (q (w 0x47408984ca9267 0x4f44a4817c8227 0x2d3c3fe493d8a52 0x104c208807d170e) (w 0x9340ae81de8ffb 0x265e080817d17aa 0x1c623c8c79112d9 0xd24366496d80ca)) (q (w 0x10dc1e282509353 0x257c2778307024a 0x22430843c58a0e 0x151436440898116) (w 0x128453e49d78e22 0x275c38789a50b2a 0xb241f4870b09a2 0xfec18f8a9f10aa))))) (q (q (q (q (w 0x104c388840d1216 0x24218fc7031796 0xfec41c859b0fe2 0x1c0c20987111796) (w 0x19d44c947f18e16 0x21845e585950fee 0x104c388840d0e06 0x5fc0b589a28ceb)) (q (w 0x52c07382ed0a12 0x12e44c984ed024a 0x1fdc34582bf1466 0x15242a383070d26) (w 0x1b2433a837f0b2a 0x1fc438784a309a2 0x1c441fd83d10e16 0x2f2c485832d0826))) (q (q (w 0x12844af45098e1a 0x104c2ca868b1562 0xc1c171870d1796 0x1034430850910aa) (w 0x1c0c430831f0e06 0x20c5a7431f881a 0x2b44ab86ff0e0e 0x1c3c2a286c9015e)) (q (w 0xfac60545098e22 0x29dc29e43eb900e 0x1ac12f823f034e 0x28dc37c83eb0dfe) (w 0x16e42a1820f18fa 0x2b42e986c91072 0x1c1c2cd849b0e02 0x10441fd850913fe)))) (q (q (q (w 0x1c2c18f834d1216 0x29321f5c4130e22 0x2b442d383950bae 0x2e6a1cac54502a6) (w 0x2ad42228631138e 0x25c35281d1072a 0x7321cac4d90222 0x11142878ad10c52)) (q (w 0x15141ca858f0b1a 0x25c352837f0d7e 0x2ac20e6c4d90222 0xe3c1f4852f0942) (w 0x15b40e68707133e 0xdfc04b86af0d4a 0xfec38785450a22 0x12cc273890b065a))) (q (q (w 0xe56209871107d6 0xe5413783e9142d 0xfac20684110826 0x126c00a815e84df) (w 0x5605786ff0b36 0x2b4383426f84de 0x1bec27182b0872b 0xfae1d48a3887d3)) (q (w 0x128463382c906ad 0xc3c321868b0d02 0x1c3400a831f0b2a 0xea43fe441184de) (w 0x15144be44e3970e 0x97c555870f0a13 0x1c4448584e30dfe 0x1c0424980150826))))))) (q (q (q (q (q (q (w 0x1c1c137870d0b36 0x128461b44e38822 0x312c1d48307134a 0x1bdc13585090e1e) (w 0x141c208870709c6 0x542cd84930e02 0x1c342098711081a 0x18cc5cd441184de)) (q (w 0x7542a786310286 0x219436483690d26 0xfec28386b706fe 0xc7c386890b065a) (w 0x104c38884d104de 0x1c02137c4110e16 0x2bc37f8289131e 0x5600a826e8513))) (q (q (w 0x57a137ca59069d 0x1bfc37e80db0452 0x1c0a057c0af0512 0x1c4426880210f22) (w 0x654499870b0b2e 0xfdc00d82c90db2 0x1c0400a86fd00ba 0x1f241ba858a8513)) (q (w 0x1284294870d0a0e 0x1b6425d899301da 0x541fb801b0592 0x31fc38080af08f6) (w 0x165c38884d10512 0x1ecc19b870c8513 0x33c4381804500fe 0x1b640ca82890e16)))) (q (q (q (w 0x5402c83f50036 0x1fba144c701015e 0x2ab40f7431f8316 0x1fbc38541ef804e) (w 0x1bec0c58027155a 0xac0f786fd0e02 0x259a0f7c0150512 0x7be0f786d901a2)) (q (w 0x174a144c8870e1d 0x9a196c701129a 0x260c0588aad01a2 0x5419686fd07ea) (w 0x1640f786ff015e 0x30437b432d82d2 0x6c05886d9019a 0x1bfc380832d0df6))) (q (q (w 0x6540f7c05903de 0x62c0f7432d8e02 0xcb436c801b0df6 0x5402c89250e02) (w 0x65405d869683df 0x2440d38bd2865b 0x1f144ea8133041e 0x28ec12f8ad9101a)) (q (w 0x148a1a7c7110e02 0x19821bac56f054a 0x134426c8cbd039a 0xd8449583b106ea) (w 0xd3c05980b7093e 0x183421d858d0a1a 0x1b6430c86af0d7e 0x11ac58386d3115a))))) (q (q (q (q (w 0x14242a287bb065a 0x1c3c2cb871104be 0x1c04057801508fe 0x73637f81ef0df2) (w 0xfc40738537040d 0x264c26882c90972 0x221c27d84a90e16 0x31842d781250cf2)) (q (w 0x143c107870d0a4a 0x31fc10d85670a0a 0x97c38882a50122 0x1eec3fb88ad0e02) (w 0x15bc2a18aa0840f 0xa3c495434f8a2e 0x150c099849f034e 0xc0c2c6882f0876))) (q (q (w 0x81c415818b069e 0x21cc306825f039a 0x28ec1bf86af160e 0x1bfc05785d30c46) (w 0x1b6405985970e22 0x5438086f90176 0x25ac36b420783de 0x1c1c495806b073e)) (q (w 0x150c21d83eb093e 0x21cc103897d05fe 0x7340578b070c1a 0x2ec36c825f0166) (w 0x1bfc0f780150df2 0x2444ea42078e02 0x97c54d828f8e02 0x73410380af0e02)))) (q (q (q (w 0x7362cb80150dfe 0x1c3437d808518bd 0x21cc30c82ff0eda 0x1ebc05185c50b86) (w 0x5449d8457009a 0x7bc37c8701015e 0x26ca051c43b039a 0x1c1c1e1871d071e)) (q (w 0x10ec05780150146 0x2bc3698bec8147 0x28c103c70f0876 0x2b7c55e80928147) (w 0x1c0a1a7c01508ae 0xb740268307112e 0x24ec48988fd0592 0x1ebc031870710ae))) (q (q (w 0x17c0f786f90dee 0x81c1a78015015e 0xd3c37b40a38146 0x81e38080a304d6) (w 0x29c216ec4a30d01 0x3ac07980dd15ba 0x14a437d818b02e2 0x17bc34482dd0e1a)) (q (w 0x182c2e98b070cbe 0x2a4c38584af0e06 0xbac103870f1132 0x1bdc22b8adf0e0e) (w 0x28c135826904ce 0x1be438080af002a 0x28e21d81cd03de 0x1c1c13782c9141d)))))) (q (q (q (q (q (w 0xe1c1c48703038a 0x139c00a80a3015e 0x142454d870e81d7 0x1bdc135828f01e7) (w 0x3ac24f80b301ae 0x5405180af0e02 0x2522075c5970e22 0x16c0be83f71536)) (q (w 0x62c37d8529027a 0xa3c0e2c7c502fe 0x2cc06b86f704d6 0x5405781cd0e02) (w 0x81e075870d0b2e 0xa9c29089e50a45 0x174c1bf86230d26 0x1c4438088a90122))) (q (q (w 0xb9c507434f8762 0x1bec294813d02fa 0xe2c1a7817f0316 0x81c24f83871256) (w 0x2bc00a80eb0e1a 0x165c05181cd0e02 0x71613581c481d7 0xa3c0e280f30e19)) (q (w 0x2cc06b86f704d6 0x1c040758361093e 0x5405180af039a 0x301a00ac5970e22) (w 0x1d0c37e89b5041e 0x1b6405d8711032a 0x1be40e68597002a 0x56057870103de)))) (q (q (q (w 0x52051c8d9014d 0x107c50640af8b36 0x15140d786d31026 0x3ae5b7870e81af) (w 0x3ce40082a30fd5 0x108c4aa82d506a9 0x100424383fd0906 0x10f421f85a8838b)) (q (w 0x19142438478839b 0x1b1423041ef8c16 0xc3c25e89aa840f 0xd8c2d485d706ae) (w 0x21043fb820706ce 0xe5c1168b730b2a 0x3302103c2d30722 0x8b635887090036))) (q (q (w 0x1bec5b98645040d 0x81e384829b045a 0x81c147c6bd0e09 0x2cc660829b018a) (w 0x7bc14742078e12 0x314103822d0562 0x2cc3848cc10536 0xa6c35e80c483df)) (q (w 0x81e05987091982 0x1b44a682a31001 0xd8c230406d8256 0x724449422d887e) (w 0x1b437f80751032 0x1bea036ccc102d2 0x18ac036828f8036 0xb2c16a83d5045a))))) (q (q (q (q (w 0xe5c387838f1982 0x8b6188835680db 0xd8c2438a191595 0x1b3a158c35106ce) (w 0x287454285050a86 0xc1c187841d0e1a 0x194c036822d0562 0xdfc30586670c8a)) (q (w 0x31437e8af70ba6 0x2cc35887090536 0x1c3c0f7870b071e 0x1b61038705072e) (w 0x194c32f81c507c5 0x1c14026860b0c8a 0x2edc57b86bd0162 0x33040398cc10166))) (q (q (w 0xa6c0628bb700da 0x1b605987091982 0x3304036801d0e05 0x3302036c6b10e12) (w 0x7163588709003a 0x6bc59a816b0479 0x253412a86fe83df 0x2d643688647024a)) (q (w 0x10e41838ccd0316 0x1bf4058803d007e 0x1dc00d86fb15ee 0x2cc5db806d0e0e) (w 0x1c24660829b018a 0x1b60e287030d62 0x1c0a062c12d0fc1 0x287c0e2c30716b2)))) (q (q (q (w 0x182c322807b11fa 0x6a460442078752 0x3142f7868b035e 0x1c3a062c5d30b2a) (w 0x276c50641a9962a 0x712116c1af0486 0x14c42508977082a 0x182c04b86450d4a)) (q (w 0x25c411782ba838b 0x33d2158c0db0166 0x15720f4c1e900f6 0x16640f482e79556) (w 0xb9a0f4c06d0e02 0x1c040f4827d0b32 0x81c38641e980da 0x11642cc855b108a))) (q (q (w 0x2bdc2a181e90876 0x1b438080b301b6 0xea436141e98e12 0xf41d58a22840f) (w 0x13410785a085cf 0xeac024890503d6 0xbec66a404988b6 0xb9c02442fb87f6)) (q (w 0x1c3c22c86ff035e 0x32e44d940498dfa 0x12403e824f034e 0x1514422870d05f6) (w 0x1c2457b82070e1e 0x294c21d80db0e22 0x2b443f1404988b6 0x15bc2438483080e))))))))) (q (q (q (q (q (q (q (q (w 0x1abc33385450a22 0x712103c37f0d7e 0x18541388235035e 0x1b3c3868153106a) (w 0x1bf404388450da6 0x7162a2870101b6 0x714242844b07b9 0x86415d817f0342)) (q (w 0x2cc57b8207041e 0x1c0438780db0dfa 0x124555870900da 0x1c0405981e90e22) (w 0x1c042cc81cb00da 0x116c361404980da 0x9c61d48aab038b 0x1a940d58a11098d))) (q (q (w 0x151404b82070f86 0x45408f82710e1e 0xac40d282bb041e 0x1bf402485990e22) (w 0x1af437c80db15ee 0x1c2403687010166 0x7141f5404983d2 0x2ea20e2c2570752)) (q (w 0x204c369853300be 0x7143878545035e 0x174c04b85b90d4a 0x9dc37f85990e22) (w 0x1bf40f4804904ae 0x1c0405980db15ee 0x22241e9404980da 0x3312024c0b30092)))) (q (q (q (w 0x1c2405980491112 0x19141fd83f28093 0x1c0c1b5860b19aa 0x164058801d0086) (w 0x2bdc37b8cc50886 0x1b438080b301b6 0x71602487070e12 0x19141fd804d07e5)) (q (w 0x182c365896f071e 0x36c37e836b0786 0x7442d341e98df2 0x313436b81f704e3) (w 0x61c0a3812b123e 0x1c2c49a87ef0bd6 0x25bc026804f12c6 0xf0c1c785d30c02))) (q (q (w 0x2cc06d8af70dfa 0x1c1c035806d0e02 0x1c240f487030092 0x1b438080db15ee) (w 0x124383806b0166 0x2cc0e286bd0df2 0x7a62f9870e830f 0x30ba158c06b1026)) (q (w 0x1c2c3e1819709a2 0x46c2e88b710be2 0x1a4c084811f022a 0x117410786fb06fe) (w 0x83c11882070e1e 0x95c13182610576 0x11041e1838f0562 0x8d401586fb0342))))) (q (q (q (q (w 0x179c35e86f900d6 0x166438880490e0e 0x2bdc38486fd038a 0x2cc036870101b6) (w 0xac22081868057 0xae02487070e12 0x46e42489bd0e0d 0x1e9a0c3cccd0b6d)) (q (w 0x65e39f86f5017a 0x1e12158c48f0e11 0x1e843ab86ed1862 0x1c12173c4910e8e) (w 0x2bc38242fb872e 0xe262a0870e869f 0xe221c5c91f0479 0xe461c784a10a5a))) (q (q (w 0x30c21d8c053069d 0x160c36043dd86de 0x165434584ed12a2 0x2d8a1f5c30f015a) (w 0x1c3a1f9c8bd008a 0x1df438744119546 0x27044908abe883f 0x10fe0e4867b0a76)) (q (w 0x2c5a22dc5090ef5 0x11765ca872f17b2 0xda429182a510c9 0x11ee1bf869309b2) (w 0x86c10e89f50acd 0x8763188633054e 0x1c02153c3370df5 0x2ec3bc406d80da)))) (q (q (q (w 0x20ac39644838dde 0x151436044938e5e 0x97c11f44bb872e 0x143436744bd80d6) (w 0x27cc1a944e3888e 0x6bc10881328a5b 0xea43874541821e 0x7060e0870e8753)) (q (w 0x1c3a2a3c5570e1d 0x14f4387453b8a76 0x12ae255870e8a7b 0x1c3a2abc5250abd) (w 0x149425841c98392 0x14de29b870e8963 0x1c3a1cfc39f0e1d 0xe9c38743a38746))) (q (q (w 0xebe1d7870e874f 0x1c3a1d6c3ad0e1d 0x23f438741c7838e 0x12be29284ae8ab7) (w 0x1c3a2aec93f0e1d 0x285c387455f934a 0x175e3e8870e8b5f 0x1c3a2f8c9d90e1d)) (q (w 0x287438745f39382 0x18ae53f870e8c2b 0x1c3a323ca810e1d 0x2aac3874661953a) (w 0x486090870e8ceb 0x29b2182c3050e1d 0x14945d146b18a4a 0x1b1655f870e8d87)))))) (q (q (q (q (q (w 0x1bca368cb7f0e1d 0x23c438746f38a4a 0x1d1e5d5870e8e3b 0x1c3a3b6c8090e1d) (w 0x2fc4387477d94a2 0x1ece5fc870e8f23 0x1c3a3e1cc150e1d 0x210c38747d1967e)) (q (w 0x1f8e61a870e8fc3 0x1c3a3f8cc3f0e1d 0x1ba438745d98bb2 0x19ee33d870e8dd3) (w 0x1c3a049c0930e1d 0x312c38747fd985a 0x6fe0df870e900f 0x1c3a020c0410e1d))) (q (q (w 0x1d2c38747d38fa6 0x202640c870e8e97 0x1c3a19dc5250675 0x24bc38742b7856e) (w 0x77629281dc9033 0x1c3a417c9950e1d 0x149448446ad8d5a 0x210e2928b42906b)) (q (w 0x1c3a424c8930e1d 0x29e4387485796e2 0x1cf6292873c90c3 0x1e2a011c0230e1d) (w 0x1f7c387478b8a4a 0x221e493870e8fbf 0x1c3a2aac5550e1d 0x23bc38740ff81fe)))) (q (q (q (w 0x225e539870e9127 0x1c3a44ccbeb0e1d 0x28fc38748a998ca 0x23be620870e91b3) (w 0x1c3a29cc5390e1d 0x317c38748f195ce 0xf061e0870e91fb 0x1c3a484c93b0e1d)) (q (w 0x15f4387490b9876 0x244e4a3870e8afb 0x1c3a493cca50e1d 0x2eec387492f997e) (w 0x1496292893c926b 0x1c3a49dcc5d0e1d 0x3224372443f887e 0x24f664787768e1f))) (q (q (w 0x49434586130821 0x245c2ca876716ea 0x1a8432e884512a2 0x2b43c287a3156e) (w 0x2b43cb46138f2e 0x24fe251883c8cbb 0x251e3bc87750ee2 0x3945ef84af11f9)) (q (w 0x4f403f8ae31462 0x1d524b5c5291293 0xad43624971815a 0x1a863508c70931f) (w 0x165434581870f46 0x25ac45f83f2932b 0x22bc1ca899487e7 0x2cc4b5802107e6))))) (q (q (q (q (w 0xe5245fc98f0196 0x12c445f8ce907e6 0x1c824cac98f12d6 0x22bc4ca85b70c26) (w 0x22fc674849107e6 0x32c067898f0962 0xfce4b3896b0166 0x16641f980590c6d)) (q (w 0x2b4224859287e7 0xfce03f83f2815b 0xfe22c9c3a91179 0x1864155817f0a4a) (w 0x1c041f9815506fe 0x1644b380b307e6 0x95402288b704ae 0x1e8a292c70d00fe))) (q (q (w 0xfd424d82c908ce 0x182c322878907f2 0x1644b3802102aa 0x126e292813d07e6) (w 0x11c0f28095166d 0x55466187c48c27 0x11412782570ef6 0xfcc292813d0936)) (q (w 0x1fc00d89670166 0xeb409b86128937 0x126c20881c90d8a 0x16400d896707e6) (w 0x794025449b80fe 0xfd402383cb012a 0x12e2a2856e808f 0x160204ac4910d6d)))) (q (q (q (w 0x2c44358869d07f6 0x85c38885970922 0x1a2c4a389d5041e 0x5ec12b84c70b2a) (w 0x12c412a824f024a 0xeac1d683a1008a 0x93a0f2c4e702aa 0x2b5406c43a1808e)) (q (w 0x131c579817b116e 0x24341d081c90962 0xfcc0f288f907ea 0x6c4b380b30042) (w 0x1fc02c849b09ce 0x7960aa88f481b3 0x79438885970129 0x114380824f04ae))) (q (q (w 0x2cc01083f302aa 0x133c03f801b12ce 0x1c4410b8864812b 0x5541fa83fb0af2) (w 0x2541f98701099e 0x25602c849b01b2 0x72436283ad008d 0x2752023c05912ce)) (q (w 0x83c0bd824b04ae 0x247411481c314d6 0x259c05986fd180e 0x25603f809500b2) (w 0x2443808ba513a9 0x994274824081b3 0x2c320aac0650892 0x26d20f2c0810756))))))) (q (q (q (q (q (q (w 0x128c61c422998fa 0x1e1c3c482418b2a 0x1a54277424b9796 0xe862ca868b122e) (w 0xf2e3cb84030f3d 0xfce026886f1931 0x17bc24dc6cd0e19 0x14962688bac89d3)) (q (w 0x184e2908bb30a3d 0x1d3a307c3770c1d 0x119436c46379976 0x1de431b877a8d2b) (w 0x1d9c43b87608c6f 0x23d60d785a0917f 0x163247cc1af1301 0x24362a28611181e))) (q (q (w 0x251e55c864f012d 0x15b24c0c0690149 0x33c464045158a2a 0x115c525498f809a) (w 0x267e2558528932b 0x1cb24d2c1f10a61 0x1dd24e0cac7166a 0x1943cf496d92da)) (q (w 0x73c0da40658e52 0x30840fb49c783ee 0x166c4a549d783f2 0x2e43cb49d98f5e) (w 0x3a4347471f8e3e 0x1e42347cc4d0b4e 0x6a60d4867b007a 0xe4e1c983bf0d81)))) (q (q (q (w 0xbd617a82d1096d 0x276e12780370139 0x25c232ec65d1621 0x7cc5064295852a) (w 0xe5c4a385450a22 0x25c637e87070e22 0x1e9a4efc63314e9 0x843d549e398ea)) (q (w 0x27ce10b82a893cb 0x2f7c07e84b113c9 0x12c24f2c27301ca 0x5ec45b49499292) (w 0x844f289490f56 0x27fe1cb8a0c9293 0x4f4507c4b10f55 0xb0c2ab8580827b))) (q (q (w 0x33449b82e50b3a 0x394058811d0226 0xcdc57181db007a 0x1eac258807f03be) (w 0x4f44a4817d0042 0x1124369411d8042 0x2b8a09ec7750e32 0x3f40bd80e500fe)) (q (w 0x116c3bf411d823a 0xcde187879e83b7 0x240a2abc11d0df5 0x11244de49038696) (w 0x26642c38a0c926f 0x25260d783971026 0x902508c30706a1 0x52c09a4a178a0e))))) (q (q (q (q (w 0x287622b8b869433 0x27ba51bc361093d 0x6343f749ef86f6 0x2816502860a9473) (w 0xd2e481834b0ebd 0x1b7435b837b0e6d 0x322c22f49038e76 0x2f43754a3f8dda)) (q (w 0x29361e9848a9497 0x13b6276814b16c1 0x19be47f866f1155 0x1d5438a84431491) (w 0x19ba528c7570dc2 0x248429e466f86f6 0xa5614a897094b3 0x29323dcc3210f71))) (q (q (w 0x1e124b8c17d0342 0x27841274a4d9722 0x304a4f0c2570542 0x25e44ea87c5077e) (w 0x14b41aa4a6d92fa 0x29c62078aac8a5b 0x10524ddc9bb0a79 0x104c5564a738956)) (q (w 0x29e62558b2a94ef 0x258619089610869 0x29a1a1c3431559 0x5ec27d4a7d8b9a) (w 0xb04161862b130a 0x175c08c859709ca 0x29fe2558b1b01d6 0x1c72540c2c10241)))) (q (q (q (w 0x244c09f81c701c6 0x3ac53f81010956 0x71c2f940eb8b2e 0x140c4c2862a950b) (w 0x2a142cb80eb0512 0xc92075c4ab14fe 0x3ac28187e106ba 0xb7c54549858956)) (q (w 0x16bc1d682e494ff 0x26bc1608a858b2e 0x185407584ab14fe 0xb141ae89ae94ff) (w 0x3ac255861514fe 0x13d41628120935f 0x3aa090c985135e 0x2a02075c121150a))) (q (q (w 0x13d64c289af09ea 0x40c07085970ac1 0xb1c0bd83411226 0x13d407584ab0c56) (w 0x1582075c121130a 0x2efa081c0e109c2 0x18ac26381030d5a 0x26bc0ad812101d6)) (q (w 0x6fa075c4ab130a 0x32435e410395a6 0xbc400682da8193 0xa64446891b000a) (w 0x26d2002c36b15f2 0x14d2090c1950176 0x127a0adc4b70fca 0xc8c2ad42db88ae)))))) (q (q (q (q (q (w 0x864101851485e3 0x36c13086fd040e 0x1b42a286d3156a 0x1abc35f86ff0e0e) (w 0x80e388847f06fe 0x13d61fa83c71445 0x41a28ac06b0e0d 0x1fc437d410781be)) (q (w 0xf8429f848e8ac3 0x1d9a315c37f0cce 0x1ddc39b86ed065a 0x1fc63fa89fc8fcb) (w 0x24a20cfc19f0df5 0x1fd61bf866716ae 0x1c1248dc97b0ead 0x261616482e30cca))) (q (q (w 0xfd24d7c4ab0e39 0x110c31c49fd875a 0x16ba511c48f0d3a 0xf0625583ad0782) (w 0xf044fe83ad125d 0x16be4f38a088783 0x28221c0c3810ba5 0x15b2497c29b0122)) (q (w 0x12de26b84b705de 0x255a26bc0db136d 0x135e44784d7012a 0x22f402282b512b9) (w 0x20c4418bcb069a 0x27f64ab80db111e 0x2bb452189e5095d 0x255c04189fd0a52)))) (q (q (q (w 0x36c4db888f09ae 0x212c0df44d7872a 0x133408c884b9592 0x2cc5e5834d098a) (w 0x267c38480cb019e 0x36c44180d309ae 0xd3407e884a8233 0x32c06780b31796)) (q (w 0x34c26b899f0e12 0x2572262c0db1106 0x20c45e8b2d0a6e 0xd3426383951097) (w 0x131426b899f1796 0xd3425f87aa93cb 0x212c08c49fd9796 0x267c26289e513fa))) (q (q (w 0x135c04a8bcb069a 0x21c44024119872a 0x2e4a262cbcb07c2 0x22f41c784c50b32) (w 0x124405983950106 0x33c5e5834d01a6 0x36c04a87051106 0x34c4b587090232)) (q (w 0x26dc4ab80db1106 0x57a069c88f01b6 0x46644780d3173a 0x223a1cac0950df5) (w 0x1316069815f00fe 0x34c0af805714d5 0x5ec12a415f911e 0x223c08c815f03fe))))) (q (q (q (q (w 0x334a08cc3e9098a 0x1a42069c11901a6 0x34c20283ff12aa 0x57e4398a988233) (w 0x7fe0698cc91191 0x174a1f4c0d30c15 0x31340e644c581a6 0x123c2e583671302)) (q (w 0x736069860b0d3a 0x135e6578cb31441 0x174e1aa864516e5 0x92348c27b10f1) (w 0x3d42d548059086 0x14c14b81fd1806 0x219c4a040f581a6 0x122e069848a9087))) (q (q (w 0xaea425c2570479 0x2c7a0bec17d18b6 0x1ee652984350f72 0x34c30586450a59) (w 0x182e08089348a5b 0x280a433c0590781 0x15f45fe4871871e 0x1f4c2f881c70a7a)) (q (w 0xd84296457d875a 0x27cc3df8a5690f3 0x34c0b847bf81a6 0x5be069816e82e3) (w 0xab20b9c0d302e5 0x34c15542ad81a6 0x29e06980a68557 0x2a2052c0d30149)))) (q (q (q (w 0x34c0fc40a981a6 0x7ee06981fa83f3 0x7da154c0d30551 0x34c0fe41f781a6) (w 0x123e069848e83fb 0x1442441c0d312a5 0x34c4bd451181a6 0x168606985a0911f)) (q (w 0xdfa464c0d316b9 0x34c2dd437f81a6 0x175606985d48b77 0x1b2a423c0d3108d) (w 0x34c04b46cb81a6 0x179e06985e6812f 0x25422cac0d30b29 0x34c4e2493581a6))) (q (q (w 0x1896069862492a3 0x1b52461c0d31185 0x34c56d46d581a6 0x25560698ad892a7) (w 0x1a724abc0d315fd 0x34c35b469d81a6 0x1b0606986c08d6f 0x1b222dbc0d30b6d)) (q (w 0x34c36746c981a6 0x1b4e06986d28d9f 0x1f123e4c0d30f91 0x34c3f347c581a6) (w 0x1fae06987ea8fcf 0x211241cc0d31071 0x34c427484581a6 0x21960698864909f)))))))) (q (q (q (q (q (q (q (w 0x21da4b5c0d319a9 0x34c43f487781a6 0x25ee0698ba690ff 0x15921e1c0d30785) (w 0x34c4cc456581a6 0x241e06989069333 0x26d24adc0d312b5 0x34c4e649b581a6)) (q (w 0x27160698ab4936f 0x154a459c0d31165 0x34c36f455381a6 0x226e069889a8dbf) (w 0x28ca4bec0d312f9 0x34c48b49cd81a6 0x27960698a82922f 0x2d9235dc0d30d75))) (q (q (w 0x34c3f649fd81a6 0x27c606989f08fdb 0x20c2501c0d31419 0x34c34c483181a6) (w 0x233606988cc8d33 0x26e20c3c0d3030d 0x34c5f349b981a6 0x275606989d4941b)) (q (w 0x2072212c0d30849 0x34c0b6481d81a6 0x626069818882db 0x3272504c0d31411) (w 0x34c62b4a2181a6 0x29fe0698c689467 0x32f24c4c0d31311 0x34c2c54a8181a6)))) (q (q (q (w 0x2a0e0698cce8b17 0xaf22e0c0d30b81 0x34c33f42bd81a6 0x29860698a608cff) (w 0xac2355c0d30d55 0x34c06242b181a6 0x2a160698b50818b 0x138a06bc0d301ad)) (q (w 0x34c07944e381a6 0x29a60698a6881e7 0x872435c0d310d5 0x34c116421d81a6) (w 0x9be069826e845b 0x1ffa25dc0d30975 0x34c05147ff81a6 0x81e06982068147))) (q (q (w 0x142222dc0d308b5 0x34c3a4450981a6 0x11ee069847a8e93 0x8a209ec0d30279) (w 0x34c481422981a6 0x2a2e0698b0a9207 0x285a4f9c0d313e5 0x34c5024a1781a6)) (q (w 0x23d606988f4940b 0x22fa4a3c0d3128d 0x34c1b648bf81a6 0x25e6069897886db) (w 0xe82120c0d30481 0x34c1ec43a181a6 0x271e06989c687b3 0x76a347c0d30d1d))))) (q (q (q (q (w 0x34c4e741db81a6 0x275e06989d6939f 0xe4a4a4c0d31291 0x34c4b8439381a6) (w 0x29b60698a6c92e3 0x260253ec0d314f9 0x34c002498181a6 0x4860698120800b)) (q (w 0x18aa101c0d30405 0x34c3fa462b81a6 0x246e069891a8feb 0x16ba511c0d31445) (w 0x34c1c045af81a6 0x24be069892e8703 0x2062069c0d313fd 0x27c4a549ff80f2))) (q (q (w 0x2a6e04f8c9a9527 0x131204ac0950239 0x8e40b7411d8b9a 0x2a7e1b087c8953b) (w 0x1f1415481951911 0x7f2550c4c50c46 0x2b3c3b3486990d2 0x122a551cab70e42)) (q (w 0xd843ed4aab80a6 0x1c4a3edc84314ae 0x1892421c73713ca 0x14c3124ab19902) (w 0x2af61d48434956b 0x13b618784ed1079 0x7e23e3c8810f8d 0x7e610b85710a56)))) (q (q (q (w 0x8fa295c147152d 0x18922b8c23d0016 0x164241ec6d703e6 0x1b2a440c263134e) (w 0x3924d3c7070882 0x6646688b25002e 0x1b438481a1033a 0x6e00d863e952f)) (q (w 0x18fe3af80bf0e59 0x19fa55fc43b1331 0x141c48b467f86d6 0x9ac2e087c49597) (w 0xb4c62a83e88b83 0x79602c81e495a7 0x74456cc2f71835 0x199c15582ad149e))) (q (q (w 0x12d42984adb8c32 0x218e4318b18896b 0x16dc5b3808f0f89 0xf0a047ca95091e) (w 0xcc42db4a9580be 0xfa4322836306a6 0x14840a98ada95cf 0xb5c1ab41538a46)) (q (w 0x1dd4035875e85af 0x1086210835295ef 0x73257cc4411389 0x172c4c08c4d191a) (w 0x1ec50f41cd87d2 0x17f404b4aff8756 0x7042a3853c9617 0x984095868e8a8f)))))) (q (q (q (q (q (w 0x131440982430bde 0x4ae06d86fd12de 0x1bf409582631025 0x68a095c06b01b6) (w 0x179a0d1c0db0462 0xaec37f825703d2 0x7a638381a519de 0x1c345038a9f0651)) (q (w 0x8c606d8a79155a 0xc1c28286150e19 0xdac5ac85211626 0x1fbc38582310e06) (w 0xdfc1f486930c8a 0x68437d817f0e0e 0x7a4072827d0576 0x12437c80db0dfa))) (q (q (w 0xf4c2cc81a30166 0x14f20f4c47f198a 0x1bfa0ecc1e303b2 0x11fc1e9802b8056) (w 0x2f040c189c683c7 0x2ce438580f10fde 0x83c084811f022a 0x9861c78a948463)) (q (w 0x8c411781d9119e 0x1abc30081e3046a 0x1c4437d837f098a 0x7a406d86fd0b32) (w 0x11fc02487070882 0x78e23f83d3003e 0x7840ec82610139 0xf0c02f8010813b)))) (q (q (q (w 0x7661c7839f0072 0x26cc4c38a2f0a79 0x47c08a885703b2 0x2c4c386809d01ca) (w 0xfa41fd84870c8a 0x78c3818093134e 0x33142cc81a30166 0x1c1c22081e907a6)) (q (w 0xaa049c47f0092 0xf4c662809304ee 0x11041e6402b88fe 0x9dc37f806b035e) (w 0x2f0465b409384ae 0x143c0d58409080e 0x138c28886af0d4a 0xdfc04b8af9040e))) (q (q (w 0x83c2208545108a 0x12438387110056 0x39408480db0dfa 0xf4c66285990346) (w 0x3940d282bb08fe 0x24c1e981a30166 0x1be42cc87110056 0x11fc0248707198a)) (q (w 0x173a04ec0db0dfa 0x1b4c57c82190a1e 0x21c14d8441040e 0x4ac06d86fd198a) (w 0x2cc15d81a10df6 0x1be4049847f07a6 0x24e06d86fd198a 0x72c049820f040d))))) (q (q (q (q (w 0x1c1c2cc87110056 0xae23f809d0092 0x1af423f81c51649 0x1c22015c0b30056) (w 0x53c4004049815e 0x24e26285b9047e 0x12204ec4ab0bc5 0x17a4581402b8056)) (q (w 0x113c4e241158a22 0x22bc1ce83ce823f 0x1ec614412b8876 0xac057806c80f7) (w 0x53e23887a08057 0x204a0e2c63f0ecd 0xa8447a41d98696 0x2ec37841e19026))) (q (q (w 0xe1c64341e38df2 0x81e00f86fa83d3 0x15ba117c05f0485 0x62c1c042319502) (w 0x29842d98096847f 0x12140a6859084c3 0x18a428e851f01ba 0x5362a78a45159a)) (q (w 0xddc4ad85830a39 0x864109856d029a 0x219443986930d5e 0x53620185e706fe) (w 0xf0a109c2a51299 0xf8210cc62513f6 0x305c53a83e505da 0x1641fa427d889a)))) (q (q (q (w 0x344e642ed8756 0x14c0fe43298016 0xe7e0d781fc8703 0x1bea1e6ca310df5) (w 0x83c4ea4137826e 0xf9624c86fa879f 0x16f40fe81a70721 0x2ae43cf439181e2)) (q (w 0x121612d883e88e3 0x40e081827b037d 0x1ec439f86df0f19 0x2ec417a44878f3e) (w 0xf8a17ac9ab0b5a 0x1f2c2fe864f03f2 0x12664cf86fa83f3 0x1682287c3290149))) (q (q (w 0x97c483454f8122 0x1cc436a87348adb 0x123a2d9c7330e72 0x251c5be45bd8876) (w 0x36c0cc81068b9f 0x6661b0869c820f 0x32d4052800d15a5 0x190c346836717de)) (q (w 0x1a7402885cd0c9e 0x131404b8595091e 0x1e5a2f1c2d31166 0xa7c2a045e98f9e) (w 0x193c0fc8470853f 0x11c6327877303f3 0x2dea1cfc053073d 0x2e5443f454186d6))))))) (q (q (q (q (q (q (w 0x122a30ac72f0e7e 0x1e1a31fc73917f6 0xcb43b2468d90ee 0x127a196c7350dd6) (w 0xe5c1f5468f87f6 0x1ccc45087350e76 0x1a5c14f847687d7 0x179c306837f0c32)) (q (w 0x1d6c36f87548e67 0x1f3e3ee87328f97 0xfec0508abf093d 0x194c0598abb140a) (w 0x16d242bc39707d2 0x185c53345b5872e 0xf2c23286ea90ff 0x267e12f8a6c88cb))) (q (q (w 0x28824d5c4d10299 0xb0417249b39716 0x1ec41b586ba938f 0x1aee3c6879f0f5a) (w 0x1c3a421c6b91085 0x1c3e15582a9032a 0xbe5c1802f0f19 0x5c22edc5db13ad)) (q (w 0x3143cd49d78316 0x27ee03586fe818b 0x1d340e6c8210399 0xfa442089110ede) (w 0x49440049118ece 0x28be1d886fc940f 0x1c12518c10b0bb5 0xf0602680530782)))) (q (q (q (w 0x1c1a19ec33d1385 0x23ec09049c3903a 0x1bfa0c4c6e30312 0x8fc37d48fb903a) (w 0x1c1c40186fe94c3 0x299e00f86e29007 0x16b433c84a50975 0x2fdc02680a894f3)) (q (w 0xe5c26285cd183e 0x17340544a8180d6 0x3c53c4a95898a 0x2a54028816f0d9a) (w 0x1c4454086fb0316 0x17bc32f88dd0852 0x27c26283e9160e 0x1c1437f806b072e))) (q (q (w 0x1c1c25988030056 0x1bfc03581e094f3 0x2a06015870500a6 0x1e7c54fc21711e9) (w 0x1bf40298a810eca 0x200c015870514f2 0x2b6c29148038e02 0x12ac60f452386d6)) (q (w 0x23ee47d870694f3 0x24ea533ca670df5 0x13142f7817101ce 0xac53c86fb0316) (w 0x2a060e3820c94f3 0x173408080a9009a 0x200c37f806b098a 0x1c341ef87029573))))) (q (q (q (q (w 0x1ac53c8ab90df6 0x27c01587050dfe 0x29e638388fb1006 0x14c37f806b12dd) (w 0x29e401587050dfa 0x106a53cc70711f6 0x23ec401809f01d6 0x13a627484c49007)) (q (w 0x1d8c00f86fb0316 0x29e447d88030dfe 0x113422f47638e02 0xb3c1a8436386c6) (w 0x19dc2d58c1106ce 0xe3c1838535094a 0x139c21d8435086e 0x117e4b08a90859f))) (q (q (w 0x1d72291c6930a45 0x18642b648038f9e 0x6442ed496188d6 0x29a22edc25b04b2) (w 0x100c43b4a7980be 0x186424285229573 0x125624a848a890b 0x2aee0d485238e0a)) (q (w 0x10ec22b834b0da5 0x2b6e00a859c957f 0x10d24b0c9610edd 0x13402f81010416) (w 0x8fc2458a690df6 0x1d8c2ce8961157e 0x200e401876e8203 0x1bfc37e8053153d)))) (q (q (q (w 0x4044018adb0e0a 0x17643b1480389ce 0x15724b0c8030956 0x27522aec4ab11de) (w 0x12ac55d48ef842e 0x200e3b1880312c2 0x1c024b0c05312dd 0xe141af48039006)) (q (w 0x106c401438585be 0x6b45f04a9f813e 0x1abc2a285310726 0x6b604b86a508d6) (w 0x1bec092818b02dd 0x6b42508c1f09f6 0x17bc51d858d0a0a 0x11ac26286190d7e))) (q (q (w 0x1c4412f85450da6 0x1bfc401802b0e0a 0x1bfc04888f4835b 0x1c140d686fd00a6) (w 0x25820d6c8030056 0x115c33a439380be 0x2a7c55dc7af09f7 0x6b43b1809f1006)) (q (w 0x13424541ad8e02 0xfbe1f7820a9007 0x30022edc5db13e5 0xd8c4108631080e) (w 0x97441e88b49043 0x9761bf861900c2 0x189421d805f1579 0x13c053483d891e)))))) (q (q (q (q (q (w 0x22d63c88704814f 0x150c27784a10a75 0x2a7e094872b0a16 0x2afe312805f13f9) (w 0x2b6e245804f0b59 0x20f2588caab0e09 0xea41fd83f9009a 0x2afa41ecaad05c6)) (q (w 0x2c56382840300a6 0x247258bc05f12dd 0x240402041018202 0x241a020c45308aa) (w 0xdfc30c84570696 0x14dc401886e88ab 0x29a460f805f086a 0x4042ce845514c2))) (q (q (w 0x275a080c91d0ec6 0x2efa22ac4c50bde 0x115429bc0e7102a 0x11562588c1f0df6) (w 0x1d7c3bd853707b1 0x131437d85ef08aa 0x11560d684b1183e 0x1d8c22a809f1575)) (q (w 0x241a080c1010b3a 0x11561a5837f0c32 0x14de37e83b10915 0x1c12401c1010b3a) (w 0x23ac4034815957a 0x21be10b812e900f 0x1065568041100d 0x14c43788f50dfd)))) (q (q (q (w 0x40437e802b0e0a 0x25ba403c1ad1006 0x114419884f10472 0x1a2c61283b50cc6) (w 0x98c2d088451406 0x21c2a287bb0a0e 0x1dec3d781db035e 0x27c403875f0efe)) (q (w 0x11fc0d687630832 0xac38280530b3a 0x40608088030dfa 0x139429e80e11285) (w 0x26145a484cb071e 0x69c56380e71646 0x25c2d086530bfa 0x11461fd805307d2))) (q (q (w 0x167440181011575 0x92a080c09f0ec6 0x314c052447f8742 0x2fbc16981188cc7) (w 0x9643314763872e 0x63c0c8804f13aa 0x1d742a9848b053e 0x172c3b7823f0376)) (q (w 0x154e26285b907d2 0x1d0c10b829d0bb5 0xdfc30c8759035e 0x15ba2edc0970bfa) (w 0x1afc20384090ad6 0xdfc36486930d5e 0x1dbc3b484d10a8a 0x139c2bb85528cc7))))) (q (q (w 0x1b24204856a8aef 0x176c34986bf0896 0x97c1bf828d13aa 0x198c2a985770a8a) (w 0xa3638484e70202 0x142e094850b09dd 0x141c2a9c657182d 0x1ec417f856b90d6)) (q (w 0xdfc35f86930f5a 0x2554149858c8aef 0x11dc08785770a8a 0x186435f825f0d2e) (w 0xa34080866306fe 0x527 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910736390),(2,2129905577471137752055272991621151),(4,8597119583838905966732),(8,4543799557155107736773363735101585),(9,409860003831472150),(10,15101255872),(11,869294244556415120),(13,96217938378768),(17,102816619053134),(21,1761313),(23,106394622638942783038742560),(24,1121524412870746278),(32,8523409192380924551282),(35,968376734893424754),(36,1761376),(37,1693419988063158328),(50,9150566931048664883227),(54,15033958433),(56,3320675157441081589766),(61,8265127720212094910497),(68,14020070494798304485403),(71,240188175313561872955598938138),(72,136352328237113),(73,18136064257743956060880902),(74,8523238031402942586995),(75,420),(77,123158187483167),(78,71032952232041246404968562),(81,827030392408698227366784401439),(82,157232310509594),(83,1288059732145463303),(84,157232243359766),(85,990912325283471514),(86,481935193209544730),(87,1843415),(90,864778000343892001),(96,292766414593564689),(98,70730203633228349832552479),(100,118208171581585),(105,522480784801194034),(107,4464630029826665177143),(108,1116998272918454304),(109,1581239),(110,222104838832168),(117,1058472921126355058),(121,19647221496230696597069850),(122,6287836686234260446678971253514250),(124,911198830801340127131095220271),(125,100616656707630),(127,8523287577596651708530),(128,1117019714067316767),(129,6899870505871676227698),(130,128654740144299),(131,1058472369222705325),(137,127006882013353),(138,767587811867917566494399463479),(139,8560329705973257412745),(140,36573363751632148567212038),(141,15237992452830949728282),(142,287),(143,544998784078979101),(144,35737886253073),(145,7416487435123968778406),(149,604182446987125824255425675357),(151,9150639005135377276983),(153,6368939076971017257972522568499240),(155,102815948431406),(158,65893541421349664530628668),(161,1657391190574424112),(166,4464580493531110891553),(167,8486511185786645037089),(169,560846487607654415443412557148736283082784),(170,114860719424477891580616733),(173,61484056442545548688442607980019204146),(175,1032478264744939676290152759368),(176,66498447071048940483936400),(177,129207784415402),(178,1058470168789909645),(179,1711426688447422493),(182,960732746783178471124440047654),(183,166029477404714),(184,166029477404710),(185,166029410254886),(186,120411020517559),(187,11879669806),(188,100615985537169),(190,6369154516018870414313640757256242),(192,1630361895557537869),(195,113256207974432),(196,571984519952614652322076950559),(201,1504258906900848719),(203,9150593953747551846433),(204,114905475383328),(205,97318390079534),(207,97318121644078),(209,1116998822071083153),(212,124259512541298),(214,9150643533478849101855),(218,4206118886174890491944),(219,1035928531287408799),(220,101167352160422),(221,16644497505),(223,6936818041063652671602),(224,12148170866),(226,8265006138415519318049),(227,12282388594),(228,12550824050),(230,58488486226286213858576681870402248727),(233,986406529786921110),(236,58035302232922388087365658),(237,9150639008433576607804),(238,616564265231618840321659682931),(239,842274846889312426),(240,34759015656392787813941270),(241,8633787874409145966625),(242,127008291610783),(244,8301976199303758331937),(247,6369444173129812637842476311650351),(251,1396146674501828646),(252,8539508527287539113596986302324758),(253,1396146674501730326),(254,1396146124410372118),(255,702640713217204256),(257,74961444434255905316110369),(259,13892722734),(261,116010759012502),(265,130868618315756908191277089),(268,65289926773522866186215450),(270,63145794518835846025728883961429983284),(271,111229809129357253850964016),(273,6973639411135840378912),(275,199018785882154),(276,1116992767508480032),(278,66499000275189672045895722),(279,698121168120897578),(280,940948080690393990570818633784),(281,1288055334098952214),(286,1414163272303001642),(287,35737282281503),(288,517973337956999210),(289,517946396431958042),(293,70730646877534465519370282),(302,2398342472198974070813),(304,2454453844411180794473893188698150),(310,846779545021571229),(311,481935193277063238),(312,1747430194349965352),(318,1010265470147006238399377178646),(319,1008911880251736097),(320,105565801365660),(321,129207784661197),(323,35738087735338),(324,1062978720179241074),(325,130872972157190267312922656),(326,5030619481231008679744416130531359),(327,10671497262),(328,8707921672960638042284),(329,5030592236878516163766981289574431),(330,74961444416241506202607663),(331,11437373169657520209951),(332,29319698108421941600968726),(334,544971292731105312),(335,6368961373794592712843636861444142),(339,1058448728715903022),(340,1441187618913452064),(341,1441187618913386528),(342,1441187618644951072),(343,11142297321521979711530),(344,123151477047328),(345,120409074098346),(347,120960977199218),(348,8265069192108837552161),(350,224306882347040),(351,7261360160768925175141195976376392),(359,4126092518020886260176690912071389155602874378),(363,1504258905692782599),(364,3173191301036161187846),(365,8302021240248908120221),(366,13355960682153648021583),(368,15906595021),(371,569520125518051654855073464407),(372,1771099123350495289366),(374,120411020517535),(376,8670956121173276180594),(378,3991988576910657747944928656694335169007534086),(380,128646820257835),(381,117655462436947),(382,1049465171444301974),(383,208914390679612),(384,1360112928807968785),(385,59379802447931),(386,1121520564580032626),(396,12175328513094859710491),(399,56629211357231),(403,14020579458185006104636),(404,58830448975883),(406,8043618172539138424897),(407,3911115112128142598150),(411,9150566911256583331915),(413,1117005965138223182),(414,8634071641874446803142),(415,846816880043695580120248672326),(416,8670987641972487307438),(417,1040453024387555530),(418,436899194788372509),(419,8670987648019868377263),(420,105562780344367),(421,105565599793213),(423,1843286),(424,1504246261309063238),(425,183623811194954),(426,183623811194950),(427,183623744045126),(428,9150593953745940783137),(433,1585320400450592800),(438,53332421509152),(442,931042135182645053182674739233),(446,29017319088589939268976656),(447,413),(448,11437373169107428753439),(449,13356496664934795034666),(450,1040445326933696657),(452,124258908258418),(453,6368825186185023938097789209231366),(456,7261870192064704909931283600498710),(457,85217990074399),(458,118210050646062),(461,103375628089504463476801558),(463,93695994163116321102151711),(464,69521277926230652866912298),(465,120410819158130),(466,120410819068061),(467,14295916658),(468,120410953375858),(470,14430134386),(471,14698569842),(472,123698749366295),(473,36271980932512178862719025),(478,29319808793399880902377504),(480,8671010108833265868823),(481,50583642456090),(482,114861309292490270379434082),(484,12550840477),(485,9150593986729276547159),(486,106115422855214),(487,101709188136992),(489,123155906691105),(492,1360145915297783846),(494,3800421135786149535761),(495,3894613865295658275534087376855066),(496,1585320401054597152),(497,1540279456911474710),(498,1121523314097201198),(499,1540278906820018198),(500,428),(501,579421832738645061460455710750),(502,8265123235304366096417),(503,968389931717550246),(505,571994192503022884788084400151),(517,4427619445341766123592),(519,136903762043084),(520,102815746965618),(522,8670987648569691291822),(523,1585320401323098144),(525,123158188507169),(527,1035946125620854898),(528,12322843926036474355739),(529,1558296054712647754),(530,3394610782210772688922),(531,1558296054712582170),(532,1558295504352788506),(534,8486430115490425069607),(543,136354609979506),(552,5030609575595627290424260231094303),(554,69822550470239285781471264),(557,8633940984152696815676),(558,74960485185573316563566622),(559,581898317464849825274986209434),(560,1585320401323098192),(561,118209782366374),(562,7140022266452762865252832262152224),(563,183624952045638),(565,3383355),(566,1585320400987529296),(567,208922913505340),(568,69955653855569445169670854628402978838),(569,100953940049993600305070159),(570,8043645186437167136801),(571,1441187618846343200),(572,1504258906229702735),(573,4464508426040528871457),(574,8634085138376321482785),(575,579425459663894030720105799722),(576,1657383493254520849),(577,8486367044206531452959),(578,8356649893145104130275695577661472),(579,614088989689704316686761353303),(580,2398346971950310744086),(581,2147737622),(582,2398328957551801262102),(583,53332488683552),(584,123159127916625),(585,96721149956651034312310814),(586,100061396860959),(588,1058472918575366190),(589,1360215734286155823),(590,12765845015779298992207),(597,129208120270962),(599,15436898419),(600,15705333875),(602,111829918476949987696984103),(603,113652235457531251960594505),(605,544998783407841367),(606,11584965141593776865311),(610,432),(612,3187019),(619,61479127544630898358499888816437026822),(625,7785373773),(628,128646820266031),(630,7342497225312352008643822783381510),(634,9150593988386933588118),(637,123709756252274),(640,1058470170803388525),(641,129207784546474),(644,66528171876412),(645,1630361895557357613),(647,10552019549200209666059),(648,66528171720760),(650,119850727104539),(657,117659958247455),(658,13208413755560050876454),(659,481935193746874447),(660,129207784399023),(661,34456489031063755081211944),(662,409875400484323407),(667,123707272200223),(668,9003060573691461648498),(669,134155586650226),(670,134154512908402),(671,981863890114289745),(672,12322888965331752706079),(675,136903292002418),(679,9150449851747642261526),(681,15054200548190407368797),(682,1121520566325100658),(683,69823362131476081516896302),(685,986406529451376754),(686,1058472920723660914),(687,1117016966630621298),(688,9187537021624724111406),(690,544994385294229583),(691,114861530212022954393804848),(692,7084369466306188484638),(693,7464191684445640729688920549556256),(694,11806956639297712119840),(696,1414163272303001611),(697,129207784276138),(701,916150590515426508145647042576),(702,118209782210674),(709,36573990882371763364560936),(713,8634062633025789968498),(714,424),(719,26105430022),(720,30790016974870),(721,26373865478),(722,927827290380312637),(723,213308745809960),(724,213310893555784),(725,27179171846),(726,27447607302),(727,614080526249628192074428178464),(728,9150639008432972570679),(729,569518312424578215683681878046),(730,4464630029828477116445),(731,53332488618016),(732,3547451),(733,66528238829624),(734,121502545149984),(735,3318043),(736,436884900130562074),(737,3383583),(741,3514655),(742,3547423),(743,846820508149536170096974290966),(744,216057524879400),(745,864735114222420015),(746,544999333834850369),(747,1058473471284658290),(748,124259512279154),(749,569507428660697427955360948256),(751,3763342978612457455622),(752,3186987),(753,284757342454557254828966543391),(755,416),(756,8265123232001669980187),(757,56628540203050),(758,103366957998188231465033759),(759,3547439),(760,101167351980146),(761,124259109585010),(763,168780672630856),(764,11843354666614263267366),(765,1666398390298755122),(766,3449143),(767,36573806387904480635379734),(768,3547447),(769,4427475312559356477480),(770,111229661555396967526047792),(771,12987052816778588848157),(772,3350841),(773,1040432130981879922),(774,3416379),(775,3579046697202935562289),(776,1711434386572542012),(777,911160140673584439623822999596),(778,614076294640216583453972627486),(779,10551929453568162258970),(781,1950106471098482719),(782,8043645194137707954209),(783,86871888109601),(784,2892097),(785,3547457),(786,17594266632214),(787,195168951697480),(788,222656742391880),(789,981863890114248736),(790,111829881547431942942285874),(791,11585037195888474431514),(792,224306009833544),(793,224854490382385),(794,103367622153040725921095702),(795,7261682063566002567025611843829807),(796,981897974974726225),(798,123707340349597),(799,8486322015906839584800),(801,3481935),(802,3514703),(803,69520134538887693346340978),(804,114860719424482289627127837),(806,3383639),(807,3449175),(808,1035948325248549047),(809,3514711),(811,1657384043413250121),(812,71032767710572707816292511),(813,8670987648019868516524),(814,8634085152673193787434),(815,3514715),(816,120410080764018),(818,396364600662482975),(822,14161477815),(823,3948040130968699535377),(824,1824024375511933004),(826,120960977182834),(829,15167873138),(830,63145794622822810432645099556249657388),(831,8080619713538147221535),(832,1630361895557619791),(834,1117021365884239977),(835,136343804387383),(836,3416427),(837,3481963),(838,8486430071511235362848),(839,1013430876397371481),(840,129205167038621),(842,1585346240181895200),(843,35738087718944),(844,8634112133583323537456),(845,481918149437308975),(846,53332220182560),(847,123160135155913),(848,7342811701981790002521733363228768),(849,2176950013719759618054),(850,3449203),(851,3039585),(852,13577348630435292782609),(853,53331615809565),(854,1121520563573293170),(856,134704403030131),(857,1585380325042389024),(858,3449191),(859,7181500496),(860,927828391167139870),(861,614088990132480244039597957207),(862,118208238706845),(864,63779392733266),(865,134705007009907),(866,103366643630194),(867,123158188392481),(869,53332488683599),(870,1360145915297792047),(871,7785513052),(872,134153036587122),(873,66528171753532),(874,4243215057748501389391),(875,32989308665882),(879,4243233072146943696927),(884,986406528176308338),(889,648584874647511056),(903,792356585627828941550120304672),(909,927827291655610446),(910,1117016964482875506),(911,8265123215508592926751),(915,85771571175457),(917,1711431637256331309),(921,34760528316430630261211168),(926,7018293144695921463842028973703194),(928,846820507706706249576388157522),(929,544971292731113504),(930,981872135981613102),(931,71032952232058840738758770),(932,1441187618913452079),(933,62678270173213),(937,9150593984536427307062),(945,846787561120458508311970045958),(950,846779546565165170),(953,846816881224440323224990384150),(958,842274297670320242),(965,7505070978810781986970028349177906),(967,7261716727097430492021553269260367),(968,986406526230118514),(970,886440030015578486134232768542),(974,13208413748960497688583),(978,12322825909438941618199),(981,1040455773099507878),(983,105563720744993),(985,1017916332539568242),(986,1008901983707070513),(987,1504255607157899334),(988,1058466322378367130),(989,3473467),(990,2941249),(991,36573216069578322816008223),(992,1117019166458323040),(993,124259512311922),(994,35738154827808),(995,846779546632380530),(996,7181303856),(997,579421831557859770564293869599),(998,8486322008206566809616),(999,4243228554251785920544),(1000,16375799922),(1001,118761685508210),(1002,3984965147614729855008),(1003,1693419988130259032),(1004,8486484160886587252763),(1005,39050514736421599592238033223297531935),(1006,35738087710752),(1007,126037084249175721389563930),(1008,1058472919582457970),(1009,120960977428594),(1010,8265006138415520022624),(1011,517972787932512298),(1012,12617998487),(1013,26391433527334),(1014,3579078225698459222047),(1015,56628540211247),(1016,539799892430667745388828819486),(1017,1035907085978312785),(1018,119856431898656),(1019,3481959),(1020,31133049948876931300982831),(1021,1058466873409683663),(1022,103366643654770),(1023,12322861938235893088279),(1024,32989308600346),(1026,581897712522198554209873543283),(1028,1053945128820097138),(1029,1441187618644942880),(1030,35738154819616),(1031,916150590515489558540430229534),(1032,837712415536955408),(1033,517946946456313882),(1034,990912324880449622),(1035,101167352135703),(1036,842273747041992818),(1037,120960977617055),(1038,50031738748959),(1039,1040440377856114857),(1040,15054128497742792220704),(1041,1008911880251637793),(1042,4464548958986394001440),(1043,4206100871776381009960),(1044,11437526296992653131814),(1045,1441187618846343216),(1046,8486488680436113793183),(1047,1121511768352768114),(1048,56630687948817),(1049,846818694760842776950768074774),(1050,571992983282041853086264336499),(1051,1044962122311065646),(1052,66527366414392),(1053,103366643867802),(1054,571994494771501847447356047391),(1055,11806208974139200765984),(1056,3514721),(1057,67707446668632111660138526),(1059,36574249204342789171839005),(1060,1058472920119394418),(1061,1414234190802993194),(1062,86322065391674),(1063,544992186270941263),(1064,3099395317540793450536),(1065,846820508149126327687409426454),(1066,1040449725382910154),(1067,557135886064202096774431907871),(1068,120960977658043),(1069,3481903),(1070,986391685037818015),(1071,12765849523776905732127),(1072,846779546565034098),(1073,1040432131384664214),(1074,66527433523256),(1075,1058472920454783090),(1076,1292563332980850710),(1077,15089918573191958429728),(1078,118210453299357),(1079,9150639005131686223927),(1080,1666456670857748530),(1081,3416445),(1082,9150593972441799458873),(1083,53332220174368),(1084,941302355738656847),(1085,106115422740637),(1086,1062978718233223343),(1087,470998320466051795553780915749505871372314),(1088,14020939676883748233242),(1089,53332421525578),(1090,240187269430925976964931461175),(1091,842273745968218226),(1092,120410952958111),(1093,3383631),(1094,436897547668733984),(1095,53332421574688),(1096,3416411),(1097,990912329042026610),(1098,869297544366366874),(1099,124259243876466),(1100,134155116961906),(1101,50029926801437),(1102,1053928081825734717),(1103,1612355193964904486),(1104,8633787858466026315806),(1105,8634112177563386011744),(1106,8265123215508995563547),(1107,8670987641972487217325),(1108,869297544567668850),(1109,1585320401255530513),(1110,3481969),(1111,123159933321309),(1112,129206173802669),(1113,463919145969901590),(1114,986372990856740950),(1115,12617998506),(1116,129205167022126),(1117,3039553),(1118,1053962723422486682),(1119,8265069188805604884512),(1120,126449676312647),(1121,4280058992004488953888),(1122,8486484158686758821927),(1123,1072111691360620170398830813226),(1124,43435675926559),(1125,12618554794363857715222),(1126,8634112174271494750287),(1127,102816753819802),(1128,8523382168583667310797),(1129,1053945129088696474),(1130,378344154972897286),(1131,234211372563513350),(1132,869297544567799922),(1133,1116979576859156510),(1134,3416435),(1135,13892837422),(1136,1711431637323751453),(1137,1013412731167154326),(1138,8080583733670604152890),(1139,120410953302203),(1140,116009215451290),(1142,120960977617083),(1143,544971293066715168),(1144,1040449725315407986),(1145,120960977199255),(1147,1441187618040840221),(1148,4243233054552609906714),(1149,119859249938463),(1150,1058448728514576498),(1151,202317320814640),(1153,8634085119683684270110),(1154,995413729243398294),(1156,986407080079573106),(1157,1040432130981847154),(1158,7707615265637301317279372867502108),(1159,1855536377958367264),(1160,41210611589652314130810148616587698199),(1161,124257364795506),(1162,8634112159971199967296),(1163,486447589735653418),(1164,8080516178031825715357),(1165,8264961050187745640480),(1166,1499200),(1167,17833685210871661313736710),(1168,136355885252797),(1169,3431468238265322127366),(1170,118761685475478),(1171,136354610241650),(1172,1585386922112057376),(1173,123709286916241),(1174,1040451924875927702),(1175,1116992767508471840),(1176,869297544030929050),(1177,1040434330542137494),(1178,481935743771099215),(1179,12765664862997775097882),(1180,842274846687944858),(1181,8671010163818981802098),(1182,8265006138411358478368),(1183,109412029908202684592807978),(1184,1058466322915647686),(1185,136355885293748),(1186,120410617782426),(1187,517963990832963606),(1188,4243161012352003268634),(1189,123155906789409),(1190,15975173134247535181871),(1191,846779545021571226),(1192,15090724729618744729610),(1193,14020966698481915174944),(1194,1441218405574549536),(1195,1288079523354763293),(1196,3209985700644520198175),(1197,544988887400505424),(1198,986391685037965471),(1199,199018786078794),(1200,47832447049754),(1201,1040449725517127830),(1202,1013413832088191132),(1203,118210050654367),(1204,3911061066183834943494),(1205,113256207974488),(1206,8043645193032022056987),(1207,30238650351638),(1208,554655474727772898017551835158),(1209,29319698108431838816362528),(1210,544986137279078459),(1211,1058470170803519662),(1212,7181402172),(1213,4280058992004220321821),(1214,7785504828),(1215,123313975794438577060413468),(1216,1288079523354763275),(1217,126457998663854),(1218,8523328116583991533599),(1219,8486475169637500305608),(1220,6979977264),(1221,1040455770481967273),(1222,128657021952174),(1223,8523368653384993456151),(1224,1053962723153895575),(1225,1612355193965133894),(1226,1013430323218956363),(1227,8523238035801391882410),(1228,517964540790104090),(1229,8560329705974532849870),(1230,8671005660219488985293),(1231,4427732046876047269920),(1232,12765664862997775466522),(1233,96768433111086),(1234,111829918476946136319320103),(1235,119853277708367),(1236,11142698190821042642991),(1237,4464575989931483521057),(1238,108203325485547936780312655),(1239,9150643533478043730034),(1240,117659958239255),(1241,554663029886627372638989975582),(1242,35737886392352),(1243,792349332072929274772731658272),(1244,783705504362233888),(1245,9150580471538992431218),(1246,12765664863547799822362),(1247,86441553801710807428620317),(1248,767579045237236939775961128998),(1249,119850727112735),(1250,66528171884636),(1251,117661570277575),(1252,103367400792108542871592982),(1253,3210111814629971255306),(1254,58830449360938),(1255,35738154893360),(1256,477437642238148614),(1257,355810211233259542),(1258,35738154893344),(1259,166030618255398),(1260,10604478497),(1261,8117414171977224265882),(1262,1008911880117420065),(1263,29319735037954831172403249),(1264,6288010013253564645046023434280991),(1265,1117015867520909405),(1266,53331682918429),(1267,9150512907648506642489),(1268,118761685925911),(1269,129207784677578),(1270,129207784538314),(1271,1657384043010334737),(1272,55617339480852335115362330),(1273,11806461178467179749408),(1274,490938543704014888),(1275,1657383493724545103),(1276,544971292730982417),(1277,102260688543771),(1278,66194370657973198062354454),(1279,842273747042017394),(1280,9150593984536695742522),(1281,63779392602162),(1282,47834259308566),(1283,94012271190042),(1284,35737886384160),(1285,208914994782300),(1286,35738154696721),(1287,8634116675671562698867),(1288,1504313881341321286),(1289,67133519155187911042231414372339908647),(1290,1121523315976626377),(1291,63229100089386),(1292,10994750418568285085706),(1293,120408805474463),(1294,1013430326775996573),(1295,1058466323049865370),(1296,436899745752375328),(1297,8043708210992822616093),(1298,1585320401255989280),(1299,1630361895557636173),(1300,1711434386572664924),(1301,869297543829495962),(1302,127008761258150),(1303,123707272192023),(1304,51509653781110971594074648733632790567),(1305,3948067150369521066031),(1306,129207382008015),(1307,1013430876934242385),(1308,56628540203025),(1309,1441218405574598697),(1310,225331384385924658206475542551),(1311,106393737249296278226206736),(1312,1585320401255915552),(1313,1058452027854921882),(1314,202317119627341),(1315,202317119479885),(1316,1585320401322639377),(1317,8043428987816059871263),(1318,12323433960813873594442),(1319,1585320401054588960),(1320,871577495546406289803884019744),(1321,121510733349021),(1322,1121523315976511686),(1323,1288077325875019807),(1324,9150539939142346096754),(1325,120960977617053),(1326,8633923006042299809964),(1327,8043708259925788049435),(1329,1360112928808026143),(1330,17531343052985563827470346),(1331,932347381339766800),(1332,2147737626),(1333,102816619479190),(1334,4427732046876047278112),(1335,12175256457150223441930),(1336,1121523315238363340),(1337,71032915284523648158122098),(1338,1837521980254511180),(1339,1121523315909517519),(1340,10402136095),(1341,224306009874511),(1342,238046415151126),(1343,544988887333396560),(1344,100616455241842),(1345,284757040001714396291079405574),(1346,58830382293040),(1347,8486479672687237652682),(1348,123709756661965),(1349,3221610538),(1350,1121523865060548665),(1351,129207784661199),(1352,986399382491603098),(1353,123155771564063),(1354,2080587798),(1355,123157182013473),(1356,940870701837821535947617566792),(1357,100615783194655),(1358,11142108172536653406235),(1359,114861309107802550328320045),(1360,9150404794861318799392),(1361,114856586948524849249386588),(1362,8486511180284925698087),(1363,66499000721098271890817174),(1364,35738087587857),(1365,47832447057951),(1366,127008090284239),(1367,127008023109787),(1368,7896026205543435853850),(1369,1121523315976560841),(1370,391843406298734618),(1371,128657893728352),(1372,544988887064895520),(1373,8302021227051412766753),(1374,990912328974418034),(1375,66192267688615845080326166),(1376,100616052662426),(1377,972895731106570441),(1378,12349530278),(1379,11437373169657520111647),(1380,106115557187752),(1381,58829979639850),(1382,544999883657510952),(1383,1711427238203187229),(1384,544995485342662708),(1385,56630687948874),(1386,103916399558813),(1387,1842004685268148230),(1388,36271648864110448331882540),(1389,1842002486312034314),(1390,1824007878944710662),(1391,123709890822301),(1392,986403780672577695),(1393,102816485294234),(1394,986391685037899933),(1395,53331616178208),(1396,1747449987371507729),(1397,67707889498577370117046302),(1398,1058449279075868826),(1399,8634098642579275219111),(1400,124807925784691),(1401,1044962122311000233),(1402,8670987648019868508330),(1403,8043645209524696244251),(1404,544998784078979163),(1405,1053962723153674399),(1406,1040428282355720238),(1407,1058466323385409693),(1408,711654512695975969),(1409,11437499272096421175318),(1410,13651113095330338922551),(1411,27918860446),(1412,11585037196439035723823),(1413,311),(1414,8523382168583801094294),(1415,864795044317896860),(1416,117651435421727),(1417,1504261105521393743),(1418,66196584375353379920281631),(1419,85215842394134),(1421,1040455772025569454),(1422,119857237205085),(1424,9150449837458353037343),(1426,85771571437601),(1427,1612398074918617126),(1428,1040449725651321031),(1429,8523413693780991590574),(1431,129204025663563),(1432,1666398390298886194),(1433,1053962723153895598),(1434,11437499272096421175334),(1436,1044962121573064870),(1437,1058470169796755610),(1440,1414162722278776874),(1442,13651113095330943262770),(1444,12617969311018801094687),(1445,1008911880117026877),(1446,101716839481511),(1449,14630527069),(1450,111229809408600771780157470),(1451,9664471121),(1452,183624952045642),(1453,927847081589481519),(1455,20065632262),(1456,2140029502325308604422),(1457,986391134678106271),(1460,8634112154473641828406),(1461,120410080772283),(1462,12322888965331752706065),(1467,87421510402081),(1468,9150593972440189042721),(1472,128653464543262),(1473,1585320401323024416),(1474,986394433817034909),(1476,13355929156955920621615),(1477,1008926173902381086),(1478,1121523315976298665),(1479,1612345298024603689),(1481,136354475982937),(1482,9150449851754554531870),(1483,1117012564825276509),(1484,986394433816969373),(1487,1008921775722152029),(1488,927841585306673206),(1495,108202698242195238399959087),(1498,14630494237),(1499,100616052662429),(1500,18438258805648117498970122),(1502,199018786078762),(1503,1117019716348870822),(1504,1693419988130259000),(1505,199025228603490),(1507,990912328102273181),(1508,6899906535768945041562),(1510,127005875298350),(1511,1040432131317530791),(1512,120410617364555),(1513,118209849516210),(1515,113648177664750485858877470),(1517,1040437628540108969),(1518,864777999537807390),(1520,930967483828784874551069016104),(1521,8523364137141049614495),(1522,1581152),(1524,981897974974750798),(1527,12618036865563303231567),(1529,13577857593819712462896),(1530,106114751733806),(1535,927847082864812096),(1538,968374537144442910),(1542,14497276083),(1547,224306882388040),(1548,4464639043075850993704),(1550,7084261372214456352798),(1553,1581110),(1554,1842038771873669164),(1555,127005942538286),(1556,1008893188419747873),(1557,1013413282802032797),(1561,8043645194136902647841),(1566,1751932692720738310),(1569,1035907085977919535),(1570,13208337187768711716937),(1571,1657381842779119633),(1572,3579087224650907090984),(1576,91277847448039477437923375),(1580,93696215524048504151752735),(1585,8301976199303757439023),(1587,127008761389254),(1589,116009215451293),(1590,101167352111273),(1591,123157584527393),(1592,109416420787301503696896074),(1593,113648177664750485791768606),(1595,7084391996402779259034),(1596,113259362132049),(1597,1711426688782966813),(1600,117659959279639),(1601,7505070978808051422927532427984912),(1602,7505070978810781734718419558088734),(1603,105563720646689),(1605,981863890114289680),(1608,3910970976596954005510),(1609,106393737132202688451706912),(1610,127005942538409),(1611,129207314800791),(1612,8043744286519219970071),(1613,100615918420001),(1615,3579087224651779645480),(1617,909812896971366493),(1619,8265006121922577219617),(1620,1117019716349010086),(1621,128656685768782),(1622,123158859579485),(1623,111829881506892948957519927),(1624,1053962166686457949),(1625,1824007880823758854),(1629,108203104088588605979025455),(1633,1053947875585507377),(1635,9150566947541339070491),(1637,9664208945),(1643,14020579451587936239676),(1644,8523413693231168676015),(1652,1117019716349255887),(1655,7121285486749087408273),(1658,66498041368780108440174737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c51383b510a1 0x1b4c4aa84b70e56 0x1afc35a868913aa 0x1a5c36086190d5e) (w 0x11ac04b8b0704be 0x1d9c3d387a10a8a 0xa3414988a30f46 0x1c12146c101013e)) (q (w 0x543eb80dd0ce2 0x163419c81510e16 0x1abc35f810f0436 0xdfc34b89d50da6) (w 0x1c4437f825f0a8a 0x5463808101051a 0xa361b584211705 0x22d2149c5150dfd))) (q (q (w 0x27c219cc04d00a6 0x10ec4494421841e 0x12de5278b8307f6 0x1b5c4ea810f0a55) (w 0x2752295c6971002 0x1bfc210c25f0842 0xfec10c45778526 0x11da2c6c441111e)) (q (w 0xdfc30c86ff0122 0xd5a2bbc5770cc7 0x1ba2197c479065e 0x14419746c180be) (w 0x19143c6848b05a6 0x29d2364c7ad07d2 0xc0c24785b7066a 0xc8c21b843b12a2)))) (q (q (q (w 0x17c20c84e70d92 0x1e9c1f485cb00ce 0x176625685d8866b 0x13ec3608705066a) (w 0x37219ac0610e52 0x17d40d98287028e 0x122c02880010b56 0x275410d8697021e)) (q (w 0x1c1403381ed04be 0x54408086c1066a 0x97c29586ff0aee 0x60a881ed0dfe) (w 0x198a0a8c09113a9 0xebc50f40018002 0x600087008367 0xb4c4e480510231))) (q (q (w 0xcd61f486530daa 0x1e7a04dc09b0001 0x2432295c7ad1392 0x1f644e4876504be) (w 0x214c295840507fe 0x1c1404f80a114be 0xdfc35f80bf016e 0x14ae01583e90ca6)) (q (w 0x1b5442b83b910f1 0x1e7c3c682d31332 0x15de01587050f5a 0x1c1a2fac1010e15) (w 0xac38285f5066a 0x404d852b0aee 0x127a295c7030202 0x27c6438387150e))))) (q (q (q (q (w 0x10ec183802b0166 0xac38289991342 0xa4c38383e90cbe 0x26c00081010a56) (w 0x109c59785908527 0xac56987048a57 0x28142028a3c8cc7 0x1114331841d17de)) (q (w 0x1c1416983e90ca6 0xc3c331441d8056 0x1b06199851c8cc7 0x50a364c3d70151) (w 0x1f5c41c8583054a 0x1c14202847a854b 0x1544118447b8056 0xbd423c421b8436))) (q (q (w 0x198c459831100a2 0x25c35a83e90c8a 0x1c14364802b0e0a 0x109c1e185cb0056) (w 0x27ec38183e90cbe 0x8c600082930bea 0x101412f821b0439 0x111420e82a50ec2)) (q (w 0x18643828231088e 0xdfc35f86af0d26 0x401585f50e22 0x101433288268463) (w 0x25d4440821b05a2 0x1bfc12f8a3b097a 0xdfc35f86af0c32 0xdd2168c4c50b72)))) (q (q (q (w 0x10141be851d0b06 0xb442238445054a 0x1a4c05f80bb0e0a 0xd34015837f0d5e) (w 0x1c444fd823109a2 0x1c1c00085f50526 0x24ac1fd82da8177 0x10d41c783a307c6)) (q (w 0x1c14059805f0142 0x2fba118c4570056 0xb6c21883fb071e 0x11e45698361060e) (w 0x191401587050166 0x1c0c22b83e90ca6 0x26c04f87af0bea 0xbfa149c0bb0002))) (q (q (w 0x1bfc386825f054a 0xe1c16d8a3507f6 0xa4c3858711190e 0x1afc04d87af08ae) (w 0x27c1bf86930d5e 0x2ec00081010166 0x1904327839a8003 0x28456b832f0c96)) (q (w 0x26e015870505a6 0x102a000c0010e01 0x64415640bb8772 0xa961b687648527) (w 0xd52156c36b0ec1 0x85414942d185de 0x16e02d841e8527 0xb6e40e82ad06d9)))))) (q (q (q (q (q (w 0x25f423b84cf1519 0x28a17ac25f0d6e 0x199c44586730b9a 0x1c2416d87068147) (w 0xa9615682a485b7 0x1332188c9eb086d 0x15b437f432f87de 0xdf61bf861906eb)) (q (w 0x178a1cdc3a90cfd 0x8ac63643e394ea 0xb6c1be865087df 0x19143ff848a883b) (w 0x2b5c1f1442787d2 0x2b9c24580a500a2 0x1c1438583e90b96 0x1c0c1be86ff083a))) (q (q (w 0xf8c1be805a87c7 0x122c3d2887680b7 0xdf61f48645055a 0x16e02d84270e09) (w 0x288421d86750e35 0xb6c1f1805b0ec2 0x2b5c052405b8e12 0x1a4c0a987c487c7)) (q (w 0x29c1f1415386fe 0x19fa20ec3e90b96 0x148c38182db0756 0x195c205442780b6) (w 0x117c21784f90a0a 0xf441bf8693130e 0x134c35b876b07f6 0x10ec1dc80bb05d6)))) (q (q (q (w 0x1aac1b18b830e2e 0x158c3b488bf055a 0x12bc1e8837f0cce 0x186417a87ce85d7) (w 0xbd643b83fb06fe 0xbae37e82eb06d6 0x15aa205c86b0aa5 0x1f3c51086970526)) (q (w 0x1bf417587870ec2 0xbae1bf86930c32 0x18e2086c10d0bbd 0x175a217c3e1144a) (w 0xf8c4104431899e 0xdfc333881d0f3e 0x1c241f1c3e90b96 0x297c2c64447809e))) (q (q (w 0x27c22387830f0a 0x111e24585990b36 0x111c3b289110ec1 0x16642cd80db0916) (w 0x16a2223cc231622 0xd5461e83670a96 0xfdc1c782c90a66 0x1a941f4864507ea)) (q (w 0x2b5c60b445f812e 0xfec34e848f06ce 0x1345348ae708be 0x2ca21b3c1af009e) (w 0xe761fa83f7073a 0x14c38283670dfd 0xd9e381848b17ca 0x24241fd88770e11))))) (q (q (q (q (w 0xd9c223859b009a 0x122c38180530e0a 0x111e2018abe86cf 0x6bc581810d03f9) (w 0xd9e1b38c22821b 0x1a421e837911a9 0x7c4e187650dc6 0x1a742478333009e)) (q (w 0x172c052859b0bd2 0x1c1455683fb07d2 0x14ba199c36700a6 0xccc59584a10a8a) (w 0x172c35280a5198e 0xe3c06d83e9012e 0x134029870512c6 0x14c382892d06ce))) (q (q (w 0xcce2458367009a 0x103c384819911a1 0x1c1455683fb0826 0x23ec199836700a6) (w 0x308a0cccc230916 0x47608e870514ae 0x664020883d0e11 0x1c1a020c11d06ce)) (q (w 0x1c1402980410026 0x258a009c6ff1846 0x664245804d075a 0x287a009c3670026) (w 0x189c2524041871e 0x287c351822e823b 0x3bc074838f03aa 0x1a941cf85350a62)))) (q (q (q (w 0x6bc04b85a10bfa 0xe141e9419980a6 0x5ba117c32314a6 0xcce26285ef0d46) (w 0x5fc0b5884b0575 0x12940ea853082d7 0x19e40b586cd0666 0xe7c07780e915ae)) (q (w 0x1a942f785b9041e 0x25c26285a10bfa 0x2cc25981af12de 0x1c1406d86fd00a6) (w 0x248a0eac0130056 0xb2c16a8b490662 0xfa432986650d96 0x75437f42cb801a))) (q (q (w 0x65c2508b3083ab 0x5f40ce81a1177e 0x16e4107839f01ce 0x13142d085fd0d4a) (w 0x2cc04f81af012e 0x1c1406d86fd00a6 0x1bec00986ff0056 0x65e2cd859903aa)) (q (w 0x49c2d586791425 0x2c242b8823d15ae 0x25c35281af1026 0x67607784c50b72) (w 0x5ac0ce8a9d12dd 0x13142dc85ef0166 0x6bc02985a1041e 0x1c1404b85fd073e))))))) (q (q (q (q (q (q (w 0x67606d86fd0056 0xe2c61e8271052d 0x42c0c180ef123e 0x17f4033816f07b2) (w 0x13142dc85ef012e 0x42e096802b0e0a 0x157c250895f0e19 0x11641c283070856)) (q (w 0x1a242cc867514a6 0x7c0cb8a730bce 0x60e549801282df 0x10e42508bc30de1) (w 0xebc4938675045e 0x5bc384807b017a 0x27c2f386890306 0x1ee2cc81970026))) (q (q (w 0x17a2062c06b0189 0x25820b7c06b1496 0x1bf40158705018a 0x5344c28430818b) (w 0x1ac2f48cc70796 0x31401587050dfa 0x14c37d859912de 0xac38280db0dfa)) (q (w 0x31603d81970026 0x14c00f816f12dd 0xac38280db0dfa 0x7e03d80c50026) (w 0x1bec029810b0151 0x1c141f485cb0e1a 0x36c00986fd0056 0x7f411d817280f7)))) (q (q (q (w 0xc841638a2d01ce 0x17f4029805f0622 0x1c1426285ef012e 0x1bec02980a90056) (w 0x1c141f485cb0956 0x2e4c5a440c58056 0x31437e410b871e 0x65c03d80130aba)) (q (w 0xc1c4bb40c581b6 0x27c52f85e916b2 0xfa42e586450152 0x1c1406d86fd00a6) (w 0x12ac00f80130056 0x1ee062819700f6 0x7f410780e702f9 0x16e404b85fd0b42))) (q (q (w 0xff44e540c5898a 0x10e41c78a051692 0x8ec27983070616 0x1a241f4865300a6) (w 0x536033805f0bce 0x5fc0d0849111fd 0x12840a6838282df 0x1a2438689270476)) (q (w 0x1bf401587050bce 0xac4b08704829b 0x5320bec0db0dfa 0x2cc02980c50b32) (w 0xdfc349816f02fa 0x36c37e802b0e0a 0x1c3400f81970e12 0xb2a03dc01300f6))))) (q (q (q (q (w 0x297c2cc8b590796 0x19140be806b00f6 0x1bf404f870907d2 0x4c015870501b6) (w 0x42c424407b803e 0x194c2fe81fd034e 0x24ec07383e9012e 0x1bf4029807b0b32)) (q (w 0x4c015870501b6 0x1682009c01f032e 0x4c37f401f841e 0x3c41cf40138b36) (w 0xac38286fd033a 0x172c52b407b81b6 0x536009870a8217 0x14d429883b70731))) (q (q (w 0x2b5c325814d0946 0x25c3528053009e 0x5be24581af00d6 0x10ec2db83711531) (w 0x1afc2788307086e 0x141c2f3868906fe 0x4a407a897c8307 0x17f40c1823b0472)) (q (w 0x10042238067012e 0x1c3402f805313fa 0x6a4382814d0e12 0x308c38684ad02de) (w 0x29bc278416f8026 0xc9c2db8b830472 0x1afc333863b182e 0x141c2f3868906fe)))) (q (q (q (w 0x65e027848a8307 0x141c32b818315ae 0x1ac033816f0fb2 0xdfc34987090e1a) (w 0x1e620b7c0131846 0x5bc53441838b1a 0x4a418387e682df 0x14c41c780f50872)) (q (w 0x1c140d784a30a6a 0x17c06d86fd0056 0x166449340f580ce 0x25c2fe86a501ea) (w 0x4c0b7870d095a 0x5f40358707029a 0xb3c5c140f582de 0x6bc18883230f0e))) (q (q (w 0x199c033805f095e 0x1a941f4864506fe 0x12dc3c34129812e 0x16643d68b1505e2) (w 0x36c3ac837f0cce 0x1d6402f81290026 0x1e8400987d901b6 0x8b2094c0f50026)) (q (w 0x8f40c3843b0b0e 0x13142dc81af024a 0xc4419181070ae6 0x3d400984af00be) (w 0x36c37e806b0e0e 0x2af421d8186829b 0xafa0b7cb1105e2 0xaf42548409080e)))))) (q (q (q (q (q (w 0x1ad41f18ad70cf2 0x1a4c2688a45012e 0x29d415e419d86fe 0x29140cb8ad7033a) (w 0x139c0b78cc709a2 0xdfc349812900be 0x1bf407a814d0b32 0x3b459a414d81b6)) (q (w 0xaec61e85a7041e 0x354053825704c6 0x29345a0823d0342 0x15cc1838323024a) (w 0x184390805f0622 0x12bc06d8757035e 0xfa432285cb020e 0x13142dc80970bfa))) (q (q (w 0x13427b897080c3 0x27c0d487910ab6 0x41e52b870481db 0x12a425c80e701da) (w 0x1f040cb8ad70cf2 0x172c35a80610b32 0x1d5c2f483e9012e 0x139c00980db029a)) (q (w 0x29a4094805f01ea 0x18ec18d8b5880c3 0x13c3818ae715ae 0x3b603383e90c8a) (w 0x4a64e9842d03f9 0x4a420c84e701d9 0x6bc07a84af082a 0x18437d80970bfa)))) (q (q (q (w 0x18653480db0026 0x184076c5150149 0x122a030c3e90b96 0x3b4534805f0672) (w 0x1c241f485cb00c2 0x2a5c06240619846 0x14c06d86fd0166 0x1bf40d7802b0e0a)) (q (w 0x2c2c03d40ed81b6 0x2d62076c0ed0df6 0x1eb43c384030596 0x1c140c987028253) (w 0x4a41f486450056 0xfa432286fd0e0a 0x17c0d980db0056 0x1c14029896f0b32))) (q (q (w 0x3b406d86fd0056 0x3b607a801300c2 0x2a3c18883071499 0x2584062805f0342) (w 0x12bc0d7807b0df6 0x1bf438280530166 0x25c2fe83e90c8a 0x1e7203dc0db0056)) (q (w 0xac382809b05a6 0x26c0d987848137 0x25bc20c84e700be 0x1c1402985990f4e) (w 0x25c35a87a10dfa 0x3b403d80db0056 0x1454030801301ea 0xac4d587048027))))) (q (q (q (q (w 0x14c009896e80f7 0x36c37e802b0e0a 0x10ec3ed401380c2 0xc8c50f8437071e) (w 0x4e00986fe80c3 0x10ec3b2837d1029 0x199c3b08b83051a 0x17c1f4864506fe)) (q (w 0x14c02782d88137 0x2c0a38c90818b 0x3b602785eb0fde 0x2d62062c0c5113d) (w 0x4a07ac0a5001a 0xec431240138b36 0x1544e88cae8253 0x4c00e86f8829b))) (q (q (w 0x65e00986f882df 0x16e42d0820f02d5 0xfec2de416b898a 0x28d421d85b6833b) (w 0x2c20d9c94106c2 0x1c2a0eac081192e 0xe5c441422d8bd6 0x9c645587cc8473)) (q (w 0x98215ec4d71291 0x1f040a182af0296 0x1a4c26285ef0f6a 0x1e9c3d086fb06fe) (w 0x100c45586f48297 0xfa442084650c56 0x1d9445586e284c3 0x7f40b586cc855f)))) (q (q (q (w 0x23e402f80b1009a 0x18042f786ff035e 0xb2e01086fb098a 0x2e4c247843b056d) (w 0x75438682cb1112 0xade2cc80130df2 0x8437d87b50d99 0x1cdc3b381d50e1a)) (q (w 0x13142f78013056e 0x22ac36e42b782de 0x249405842cb8e6a 0x9c41fd81fd009a) (w 0x8437d80f90c56 0x1a4c262860101b6 0x2104165859906fe 0x1c12010c01307d2))) (q (q (w 0x6bc01040f984c2 0x861f48841055e 0x8455683fb0c55 0x9861fd87d28043) (w 0x210416580210c56 0x5bc07c801307d2 0x308c38482b70b32 0x860c9870a8027)) (q (w 0x22243818b9310ed 0xade35c8aea81f3 0x1af458e42cf8e6e 0x2e2c2db42d9830e) (w 0x110435943118d72 0x278a18dc8410e0e 0xbe0178be91572 0x129433c8c250229)))))))) (q (q (q (q (q (q (q (w 0x14c4131838f0e0a 0x151406b85fb01a6 0x131430081af0966 0x2d1206bc0970d4a) (w 0x4563c3878d0a8a 0x1c12198c0e70f55 0x3e2199c4b70326 0x1c1207cc1970026)) (q (w 0x65c07c802f05b2 0x4e00983e91082 0x1c22017c36d0f31 0x1c2a009c5990026) (w 0x2b3a07cc3fb155a 0x279216cc507089e 0x33c06586f716ae 0x4e3848013032e))) (q (q (w 0x2732065c1ff0e05 0x1a9429a838f17a2 0x55437541ff812e 0x3e45c941558db6) (w 0x2cd425a856e81f3 0x56a19cc1af0a8a 0x22840d78b03009a 0x1a9435a84c50c02)) (q (w 0x227c388415b812e 0x1dbc324879e86cf 0x228446d8b0486f3 0x1bea1bec72d0e72) (w 0xe3c21941a18342 0x4e609c86fa870b 0x4fa013c169004d 0x5a40a0413f82d2)))) (q (q (q (w 0x5ee0bd86fa8283 0x1bea014c1690051 0x229c37d40fd81fa 0xe660b4898c8717) (w 0x191a1dbc1691305 0x21f437d43e382d2 0x104e0b48976880f 0x2caa215c1691635)) (q (w 0xd1c37d442d82d2 0x10c657786fa868f 0x1bea219cbe30df5 0x5a414841df83be) (w 0x6de0b481b68523 0x1bea20ac1690829 0x2e3437d41bf837e 0x111e0b488d2887b))) (q (q (w 0x1bea22cc1691011 0x20d437d445f95da 0x12d60b48a5c88cb 0x41225ec1691665) (w 0x5a45a6410582d2 0x13ce57986fa89af 0x1bea28ac1691371 0x336437d451d9316)) (q (w 0x14ce47e86fa8a47 0x1bea2adc90b0df5 0x5a41a045298a52 0x157e49986fa8683) (w 0x1bea173c16905cd 0xfcc37d456b932e 0x25604a86fa87e7 0x1bea081c1030df5))))) (q (q (q (q (w 0x182c37d456d900a 0x161e0b487b48b07 0x1bea2d3cbdb0df5 0x5a404e45bd90c6) (w 0x6e00d86fa813b 0x1bea0a5c1690295 0xac382416987de 0x175e016817087df)) (q (w 0x1dba2efc8df032d 0x15ea2f1c76700f6 0x178c0d7801d1472 0x4c1f780970d4a) (w 0x175c03d86f48beb 0x52c5c98b5308c2 0x139c07885f502de 0x17bc1bf86670056))) (q (q (w 0x2cc0cb81d5098a 0x52e00983ef0bbe 0x1e6453f801d0fe5 0x7540a587a10f5a) (w 0x65c00983ef0166 0x1c0c23c83ee8297 0x5be24883e90c8a 0x1c8c055c0770155)) (q (w 0x100c365843b089e 0x11e63d087ad0f0e 0x175e3c2807b0f19 0x1e643c3836b14fd) (w 0xd9a2efc7a10f5a 0x25c2eb86b505a6 0x4c14780f107de 0x4c0b7814b032e)))) (q (q (q (w 0x2cc23c816f8296 0x52c0cb801307de 0xd9c0b785de86cf 0x166400983ef0296) (w 0x52c46f8afa8297 0x5be00980b3032e 0x124453f807b0f31 0x5bc2cc86bb051e)) (q (w 0x4c1f7870911be 0x18120b7c14b032e 0x178c3b443679886 0x175e09685ea88f3) (w 0x1e6421d8077086d 0x159628389170aca 0x15943c3801d06cd 0xb6427886f7060e))) (q (q (w 0x175c3d087ad0a0e 0x1afc3448479025a 0x16641bf85e70d26 0x65c0a5870d02de) (w 0x269c381414b8026 0x21c43fd416f9726 0x69c34d4367882a 0xbfa23cc263153e)) (q (w 0x1b32131c67d04c6 0x10ec365402d805a 0x113c05586f68acb 0x6bc131444f8876) (w 0x6340b5843b0dea 0x126c1ec804d11e6 0x12cc03b801d0162 0x1a4c46f870d0dfe)))))) (q (q (q (q (q (w 0x13142f7837f0d7e 0x16640ea85e70d12 0x4c05981970296 0x2a8c045862e82d7) (w 0x16e40b586f705b2 0x237c1bf84c50d7e 0x4c05981d50e1a 0x25aa045c6ff032e)) (q (w 0x2cc227816b9726 0x4c38485990056 0x26ba045c08b032e 0x2d4c00b803d0406) (w 0x2cc039801d0162 0x22c0cb814b0b32 0x1bcc3a540178026 0x163c00e86eb0dea))) (q (q (w 0x1bdc45780c304ca 0x4c1bf86bf002e 0x22c37f81970b32 0x104c1ae842a802f) (w 0x1e9c3cb80d70956 0x36c38688df002e 0x1bfc0cb814b0b32 0x19f437a40178116)) (q (w 0x1184101802d08f2 0x237c5c9801d16a6 0x52c2cc84b30056 0x199c00b86ff032e) (w 0x17bc1bf86bf0d26 0x22c2f38689098a 0x12aa00bc7090026 0xc92016c4a1195e)))) (q (q (q (w 0x30e209842b138e 0x5c015859902dd 0x1bf438480130116 0x8f2009c59b01b6) (w 0x437c40178d46 0x4c380408b8026 0x1b20a5c29d01af 0x97c4ea416f8026)) (q (w 0x65e2a8821c831b 0x24c101c23b0bd5 0x3c441481fb00aa 0x273c0c284c50c02) (w 0x1b0410e4093842e 0x25d45eb821b159a 0x21cc30c86af0322 0x273c1ff8405115a))) (q (q (w 0x20e43dd8b0706fe 0x1cbc12f873909a2 0x1124503852a8323 0xdfc35f877512da) (w 0x87638c83e90cbe 0x11dc11dc28f0dc5 0x35c10b8743032a 0x52c045837f0c32)) (q (w 0x97c52381968297 0x134441c8bc107fe 0x1abc3498619042e 0x11ec385837f0d7e) (w 0xfbc37f88df0e06 0x65e06b808b0296 0x24a131c8df0115 0x1bfc10180f3046e))))) (q (q (q (q (w 0x3c4262860103ee 0x85c0cb814b07de 0x24e388870b01ae 0x3ce0ca828f0de9) (w 0x1d7c0c587ef0ed1 0x1ccc06b414b8026 0x80e37f819789ce 0x1dd40c982ed0e09)) (q (w 0x2ffc43b836d07f6 0x19143bc87770ee2 0x1f74380423787d2 0x52c16cc01304cb) (w 0x1402202c20307b3 0x220c1818125060e 0x1cbc39b8b8b050e 0xfb41cb894900d6))) (q (q (w 0x1012035c1af07de 0x1345bb440582de 0x11ee009801488f3 0x101604985970809) (w 0x7f402a85710b3d 0x2394047416d82da 0xbc41a5871700be 0xc8c009875f15fe)) (q (w 0xfa42e58405020e 0x23c10382ae811f 0x1c12047c3e91082 0x26c1528617096e) (w 0x172c420808f0ec2 0x10143b3872d07d2 0x1cdc59381b2811f 0x7c40f9848b0e72)))) (q (q (q (w 0x11dc08782110266 0x2a3c250825f0d2e 0x16e41bf861909ce 0x26e04b86b5098a) (w 0x122c0d9c9b30e6d 0x43c108813303e6 0x26c12f869708ee 0x186404780d709ce)) (q (w 0x26e26285b906fe 0x84409981f30915 0x1a5c08784c50b72 0x97c1bf861908ee) (w 0x12dc13e8704855f 0x1cdc39886331442 0x84409981f3055e 0x97c34b8477021e))) (q (q (w 0xdfc333861909ce 0xfa432984c50b72 0x7ce1888736821f 0x101404d810f05b6) (w 0x165c1ec808f01ae 0xccc3b0408f8126 0xdfc33387670ed2 0x1c2a04dc3e90c8a)) (q (w 0x145c33c84a90972 0x1ad427383b30c66 0x84409981f1012e 0x97c34b8477042a) (w 0x4c46f82370136 0x23c202856309ce 0x13142dc837f0c32 0x237c047409b8126))))))) (q (q (q (q (q (q (w 0x9f61528766821f 0x12a425c802f0f41 0x18cc28c85170cf2 0x1a5c04b86b50766) (w 0x854108813303e2 0x9f412f869708ee 0x16e404d810f046e 0x4c1bf84c50c32)) (q (w 0x1014049856309ce 0x1dd2017c3d9011e 0xba047cbff06da 0x106a017c0930b2e) (w 0x5bc017409b8026 0x182017c0930b2e 0x1cba030c61700be 0x1ccc3b840939556))) (q (q (w 0x1cdc2018614821f 0x185439b41338e7e 0xbc0d686f883e3 0x2ae43b842378026) (w 0x2aa152c77f0eee 0x28c2055c0cd08ae 0x26d459a825b04b2 0x6bc262860113aa)) (q (w 0x174412d8570819b 0x270407b85dd0b46 0x180402a84db0a92 0x168443285bb0c1a) (w 0x6bc0098b07098a 0x8be1178a3481ef 0x3dc46e83d70bf5 0x15a41f78b070b42)))) (q (q (q (w 0x6bc009872f03da 0x5bc10140f78e5a 0xabe039847884b3 0xb6e0d782170b42) (w 0x7f450280071965 0x129433b82af03c2 0xb6c3cf8397195e 0xfbc25984e70156)) (q (w 0x25c35284c50c02 0xa3c39342af835e 0x4c0178701055e 0x1bfc12c82370406) (w 0x13403980b0846f 0x62c4a684c480e7 0x4c396872f04b3 0x1dbc14e875e855f))) (q (q (w 0x8da16dc013046e 0x253216dc2db05b2 0x2ddc02f86d70546 0x6bc26285a1009a) (w 0x16e40f7882a8547 0x7be12f86230c02 0xabc10b82a30dfd 0x4c01781ad046e)) (q (w 0x16aa178c0d705b6 0x11e406e81fd01de 0x8f42b8805f024e 0x84430085b90dae) (w 0xa8c26282a1042a 0x35c178876f035e 0xbc0d682af05b6 0x2a42093c2370026))))) (q (q (q (q (w 0x3bc0fe41ad80ee 0x2bd43f0405580aa 0x167449380ea846f 0xbc00981270956) (w 0xabe0168706824f 0x4c3af802d0ee9 0x2e0c4db42db805e 0xdfc10786190cce)) (q (w 0x1c0c095828103d6 0x156401e8035074a 0x285420782c7073a 0xd654780130056) (w 0x24a095caab0e59 0x4c09581eb8e66 0xd8c4ef428189ce 0x22fc3b082ad02a6))) (q (q (w 0x199c009875f0ece 0x29543dc42f186fe 0xa3c24883510592 0x43c11e805f0696) (w 0xa0417881af0486 0x158c25984e70026 0x3940e58125151e 0x1c140178573087a)) (q (w 0xfa432284c50b72 0xc1c009806d024e 0x10f4072803509f2 0xbc09385130522) (w 0xe3c21c40358506 0x6bc121853500be 0x1cb20e5c0970d4a 0x4c3af8767084e)))) (q (q (q (w 0x160425f83f0847b 0x14d41078543071e 0x12840d78b030a62 0x25c35284c50c02) (w 0xa040f2823c8503 0x134538802b006a 0xbc093840f073a 0xab40c581528507)) (q (w 0x182178c75f0ec2 0x1d9c009872d038a 0x13fc09281cb11be 0x18626285cd0646) (w 0x4ae00981c50255 0x4ac273801303d5 0x49427b81ca83d7 0x1c1ab41cb8942))) (q (q (w 0xe7c0298571021a 0x2d643bb873704be 0xae40e584ff060e 0x4c09581af03d6) (w 0x16e4300802f0966 0x1841f48645098a 0x1ccc3bb410d8942 0xe3c40d843b1706)) (q (w 0x1bfc0d7810f0a6a 0x4c030810d00da 0xdfc33384a109ce 0x13fa030c0970d4a) (w 0x24a086c323027e 0x7ba049c0130fba 0xae45ac87770426 0x72c27f83070126)))))) (q (q (q (q (q (w 0x191426280130256 0xf54527409387d2 0x24f43ee87710f6e 0x19141bf86670026) (w 0x1a940d7853507d2 0xf54365410f812e 0x4ae3b8844f0f6e 0xa841088215002d)) (q (w 0x6bc26285b90546 0x5c0958776802f 0x15429a810f0166 0x13fc18386ff035e) (w 0x1840868093027e 0x25c30086450d4a 0x128400984c507d2 0xa0c00bc705006a))) (q (q (w 0x71411e40618a26 0xd0c00b40938026 0xbc0308321146a 0x1aac0d68716821b) (w 0x72c3b38761047a 0x13fc08680170056 0x18419082c1006a 0x1d9200bc06105c2)) (q (w 0x1aa01ac7670472 0x237c1f6406191be 0x4c0cb8061005a 0x1bfc04b86a5005e) (w 0xbc5388705002e 0x27a41404061824e 0x128429a838f081e 0x43604b86a5035e)))) (q (q (q (w 0x434382873305b5 0x25c352802f09ce 0x5c13e865b024e 0xb41f6410d80c2) (w 0x1eaa035c3ef00d6 0xabc19284fd02f6 0x5c01780970d4a 0x1bfc1f7802b0a26)) (q (w 0x1cda030c061021a 0x80a086c0130fe2 0x43e00982070d8e 0x1ccc047c08f0eed) (w 0x4ae273801304fa 0x1ae04b86a500d5 0x11d209fc02f0026 0x140a0cbc797051e))) (q (q (w 0x65c0168287024a 0xfbc04b86a50e02 0x4ac37f813f035e 0xbc0098061021e) (w 0x99437f402d802e 0x1ac0e240618026 0x2042035c02f0026 0x4c3af8767018e)) (q (w 0x1dd2063c09f069a 0x1a9402a8259057a 0xfbc26280970c02 0x1ac0638055835e) (w 0x12cc273801300c2 0x1f740474061805e 0x1ae030801304fa 0x1a0c0b880e909b9))))) (q (q (q (q (w 0x262418484010c52 0x62c220846d08c2 0x1d943b082ad006a 0xfbc02a875f0ece) (w 0x131433385ef00d6 0x4c016806106fe 0x158c01784b309ce 0x1cca00bc017024e)) (q (w 0x16144d2402d89ce 0x17bc352861302e2 0xdfc26280970d26 0x28240c5880d0422) (w 0xbc25980130ebe 0xf8201ac1270ac6 0xfec1b083670d4e 0xc8c55688550686))) (q (q (w 0x14d4040804080ab 0x25c0cc86a50e5e 0x6bc20a84a10026 0x6bc02a87050fba) (w 0x24f420a84a1006a 0xbc009820300c2 0x8ea00bc017028a 0x8f40a9818b032a)) (q (w 0x1d7c3b38761055a 0xb4431840358026 0x173407a8ada8083 0x1561f48645098a) (w 0x1c1429a84010239 0x1dc21a82ed071e 0x113402080550e5e 0xee432286a50876)))) (q (q (q (w 0x25c2db871907f6 0x2ffc355887707d2 0x12cc27387770ee2 0x1f740168041835e) (w 0x12cc2b180350082 0x4c0178127002e 0xb4035812a805b 0x5e009806d002e)) (q (w 0x5a016c5050c25 0x155200bc1270b2e 0xe2c1634035874e 0x2acc2b080350d5a) (w 0xf0424540418956 0x18601780170df2 0x1a4c1fe89f50c25 0x99c134821506ee))) (q (q (w 0x28241b6837f111e 0x1d7c3b2818b101a 0x49c2b184b30026 0x1c1449e8265005e) (w 0x4c547804110ce 0x5c01781270956 0x4e4144406180c2 0x8441d986ad0a0a)) (q (w 0xdfc30c869708ee 0x1c0425585610ac6 0xbc09380130dfe 0x4c178406b802e) (w 0x184035893d05b2 0x49c2b184b30026 0x1860938597005e 0xd601a8341058d))))))))) (q (q (q (q (q (q (q (q (w 0x102035c5130521 0xd62558ab3006a 0x1b1a020c09b00c1 0x4c0208081851e) (w 0x106093859700c2 0x137c04e80df00d5 0x15742098321058e 0x12ac061406b8956)) (q (w 0xac01a804100d6 0x7b4017812700c2 0x13440ad4017802e 0x4cc0f8870507f6) (w 0x1cfc39c872d172a 0x5c0f680130002 0x1d9c2408a66805f 0x1a4c009876b0ebe))) (q (q (w 0x10600b803586fe 0xc0c385840b0e11 0x1ccc14985070d2e 0x1c041bf86930c32) (w 0x3122020c0130082 0x154c5c140618cae 0x1cbc3bd850700aa 0x199c3bc87770ee2)) (q (w 0x25fa02ac37f0d26 0x107429a830b076a 0x1e144518c710606 0x7b4175825d156e) (w 0x6bc20c85e70d12 0x1ae00b80970d4a 0x21dc1b184d30175 0x1cdc3988b551442)))) (q (q (q (w 0x199c1e8806b0e72 0xbc2b1837f0d26 0x4c00b809300aa 0x1cc435c82f480d7) (w 0x1ac3828aab0e6e 0x10404980550e66 0xbe01780170026 0x1bfc01789c30df1)) (q (w 0x1eb2017c0130836 0x1dc0ec40418bb6 0xe1202ac01300be 0x1ae29a83070876) (w 0x1dec48a895f1706 0xdfc33387770ee2 0x179c34480970d4a 0x10419c812e80ef))) (q (q (w 0xdfc35781ed10de 0x25c35284c50c02 0x15340304041802e 0x14c428585071442) (w 0x179c34486930946 0xa4c04b86a5035e 0x2b62030c37f0c32 0x121410889f7031e)) (q (w 0x184066868d0f0e 0x158c399837f0d26 0x15446f80770082 0x5c00981af005e) (w 0x1ac18140418dfe 0x10455b88a318e2 0x4c02a88df00ee 0x179c34480970d4a))))) (q (q (q (q (w 0x1bfc0d7802f002e 0x18646f802e8083 0x1204510828f1915 0x1ccc017837f0d26) (w 0x4c0208061011e 0x23c39986a10dfe 0x4c37f804100c2 0x1b400b85e70d12)) (q (w 0x99c5dc402f8026 0x1be400a81068083 0x4c26285cd00c3 0x2aa4377406b805e) (w 0x1c04665869680ef 0x1bfc009806b051e 0x1dd416e877a80d7 0x320a049c7790ee2))) (q (q (w 0x3214147847306de 0x191400980010f1e 0xac1f786b507d2 0x6bc00b80970d4a) (w 0x165c000837c813b 0x30e46f80170026 0x156581805508f1 0x1804000886f06fa)) (q (w 0x25c3528701098a 0x4c00b806b0dfe 0x272063c02f0b2e 0x30c0d7878b0b2e) (w 0x1bfc04b86a5005e 0x5c03580c70056 0x2e22035c14b005f 0x245431b8c510a2e)))) (q (q (q (w 0x1d7c0f687790ef6 0x1ad426285ef0026 0x5c2f38689012e 0x1f74017409d805e) (w 0xa1a061c06b013a 0xfba063c1af025a 0x7bc12f80f102da 0x6bc06387a90186)) (q (w 0x16e4017809d00d6 0x5c26285ef0c02 0x1ae164826e805f 0x27625986870199) (w 0xfec38482070d29 0x109c38440c3955a 0xdfc33380c30df2 0x1be2061c02f01ae))) (q (q (w 0x1734061870514ae 0x1ac1fb40c3898a 0x293c24283fb053e 0x1ae10b866706d6) (w 0x1cfa063cc470db1 0x53207bc10101ee 0x7844d0800f09d6 0x32bc1f4865f0486)) (q (w 0x40604b86a507de 0x40402f84790a9d 0x4060d781ed0e0e 0x173400980610185) (w 0x1ac0374061898a 0xa3c00d86ed0d56 0x63c0ca80dd0b7e 0x97c34b88130ae2)))))) (q (q (q (q (q (w 0x27c26285b906fe 0x33410a8211035e 0x1bb2035c4b300b2 0xa3c00d81fd0ffe) (w 0x65409289a301ce 0x180434b828702fe 0x6bc1f48645098a 0x4c380806b0e0a)) (q (w 0x6e37f8061005e 0x6c06b85970139 0x26c00dc02f0dfe 0x12cc00980f680c3) (w 0x1842cb801b005e 0x1ae009808080c3 0x4c43780550201 0x1314300802f0966))) (q (q (w 0x5c00d806101ae 0x18403585970dfe 0x9a4309401b8036 0x5c274402f8a0e) (w 0x35c02ac6ff0316 0x1a4c309401b8036 0x20341bf821104d2 0x18614e818b1412)) (q (w 0x1afc64f8a99091d 0xdfc1bb8371042a 0x62c3e48a09101a 0x106a035c507053a) (w 0x21bc23b406f8102 0x1bfc1bf86190e02 0x1b4040c013002e 0x267c386409b8026)))) (q (q (q (w 0x5c00d809d8ac6 0x5bc06b86ff0136 0x35c04e80808137 0x20600b801b0dfe) (w 0x19c431884d910c9 0x3741df8c19144e 0x12cc0c7897d0c66 0x28ec12f821b05fe)) (q (w 0x1cbc39d81910926 0x7b40008b950e7e 0x2c1c43986890dfe 0xdfc35786190026) (w 0x165c00b808107de 0x27e147809d8136 0x25f42a18c6b0a79 0x1cc2d081a704be))) (q (q (w 0x6c386809f0e4e 0x1bfc437809d0166 0x165c00b808101ae 0x5e06b80550136) (w 0x6e26285cd0a1d 0x7dc13381850369 0xdfc30c82a9136a 0xe2202ac4c50c02)) (q (w 0x22a039c0b311d2 0x6cc39640818b2e 0x288204dc0130e5e 0x1d343ab87550882) (w 0x27600b80130e9e 0x1c2204fc0170df9 0x2a3c04e40c38376 0x1fb4382409d895e))))) (q (q (q (q (w 0x1d7c3ba8af70b1a 0x207419640cd8026 0x33437f80dd840e 0x26e2578a8f0136) (w 0x1ddc39b85e90841 0x274547809b0ece 0x26e46f84af0026 0x1a5c5108b8f0815)) (q (w 0x674553409d8a0e 0x1dd207bc3ab02ea 0x13402f80f701ba 0x122c40e80a50fca) (w 0x13142e68013040e 0x3de04d809f006a 0x4063bd891512bd 0x1b9418b844d1491))) (q (q (w 0x330c34b410f8202 0x141c2a98a20823b 0x18ec0878077023a 0xdfc349866712a2) (w 0x19c40e85e70d12 0x1f9426285cd014a 0x4c07b8705040e 0x19e04d8035069a)) (q (w 0x1cec450809d0319 0x19c39c872f0e6e 0x25c34986b5006a 0x237c04d801306fe) (w 0x4c0668776806b 0x1e6c24086ea80cf 0xebc417820880ef 0x26e2ec81c7192e)))) (q (q (q (w 0x43437f80dd00cd 0x98c01a809f0136 0x1cb201ac8df040e 0x83c0c640678312) (w 0x24741038067184e 0xd646f8035013e 0xd601a801300dd 0xd2033c2071045)) (q (w 0xd646f808b0b2e 0x439687dd0e5d 0x15c14540018026 0x131406b801d0692) (w 0xd404f80010026 0x1be05981b68003 0x4045809f006a 0x26e00e89a88003))) (q (q (w 0xd204ec18b1515 0x33606b86ff0fba 0x1bda06ec0130b39 0x3de37f87070b6a) (w 0x1bf404580b31435 0xfba086c017019a 0x2edc08680eb01ee 0x1bf4045806d0166)) (q (w 0x4c0008017019a 0x1945cb8998821f 0x2edc087876f0f3e 0x43407583ef0166) (w 0x33400b86fd00da 0x600080130116 0x62c3a485070acd 0x196009876b0ebe))))))) (q (q (q (q (q (q (w 0xd2c032809b0e19 0x186434986bf0bde 0xd4009837f098a 0x5c37e8bb70002) (w 0x1c4404580cd0166 0xbe0e8802e8003 0x131201ac3ad0a8d 0x62c02b80658516)) (q (w 0x4362cb806c8137 0x60098001019a 0x27c000805b0df1 0x143ea405b81ae) (w 0x3360008702800b 0x28fa087c1bb013d 0xd2c0ca80c9105a 0x77410789d5136a))) (q (q (w 0xdfc34e866707f6 0x32602e80010026 0x43c0b480d705fa 0x49e04f805b00ba) (w 0x5fc3b083bd0e89 0xfec16489a3111a 0x7941fa83f90272 0x2f342de820b01ca)) (q (w 0x5a406b8001024e 0x27c02d805d021e 0x49c1478490824f 0x1c0a093c05b0002) (w 0x861f486450042 0x41bf861906ea 0x27c06b81270e0a 0xa3c24880c8824f)))) (q (q (q (w 0x43c0b480d705fa 0x27c02d805d0002 0xcbc2bf83f48193 0x3245e68433106e) (w 0x43c04f805b00ba 0x82064c1270962 0x12c406487050a46 0x1c2404f8001024e)) (q (w 0x27c02e80648193 0x17606b818b00b6 0x96c30140658192 0x262408881d11402) (w 0x28244068877104a 0x43e00b80cd06d6 0x32406b818b00ca 0x135430482208223))) (q (q (w 0x21dc4c4815314ea 0x20340e8890f06d6 0x49e0c5837f1412 0x35c0888563019a) (w 0x32400b80650e0a 0x15f404f40658e12 0x1c12064c05b00ca 0x160c06480010042)) (q (w 0x86032805b013e 0x8202dc9730e05 0x5c093405d80ba 0x62c02e810e80cb) (w 0x192064c02101ae 0x35c06480cd0ac6 0x1c24010805d0e0a 0x17600086508043))))) (q (q (q (q (w 0x1dc43bc88310dc9 0x19638280010026 0x1ca2063c4d1018d 0x30607986f50182) (w 0x30438580c70e05 0x11ac34980210156 0x27c02e80650dfe 0x175202ec0010116)) (q (w 0x13444d6833b1956 0x172055c5950fee 0x8202ec08b051e 0xa3c03240c188f6) (w 0x1da435486e280cb 0x31e000876f0ec2 0x1b5444f80030231 0x1b9c37582d31392))) (q (q (w 0xfa43298697032a 0xe00085950fee 0xc3c688310de9 0x31c385828f0002) (w 0x62ca88ad051e 0xe46588c10e05 0x304382800100c9 0x842cb808b00ba)) (q (w 0x19604080208003 0x176010859700b9 0x4c1a5821d0ebd 0x275410785f08103) (w 0x4c31e834b0102 0x6540aa40818042 0x4c1a5811d107e 0x1afc26285b90c46)))) (q (q (q (w 0xa3c1f4865f06fe 0x17404080d70dfe 0x19404f80010c7a 0x34450d40018042) (w 0x43ee86fe80bb 0x4c22a400181ae 0x27c000863d123a 0x842cb80210116)) (q (w 0x86147808a8003 0x5c000806f0df9 0x35a010c08b0042 0x5c37e863d0e4e) (w 0x19606e80010116 0xbe446340218042 0x2060b7800080df 0x21cc37b80f706f1))) (q (q (w 0xfa42f3865f0c1a 0x1740bc83ef01d6 0x1bf404580210102 0x1ba010c0170002) (w 0xd2c26289cf041e 0x8406b818b0dfe 0x22c0098179051e 0x4e03280170dfa)) (q (w 0x4009859702dd 0x4e39387008003 0x1c0c36c8b6d0e15 0xfa432985ce802f) (w 0x1761db84388043 0x2032c403091d 0x12bc294406f846a 0x21429940818002)))))) (q (q (q (q (q (w 0x1982045c0810002 0x204fc0010646 0x95c0a840c18a66 0x32610386e0818f) (w 0x13c421d8307178d 0x128c3d68507138a 0x1f45c281a703fe 0x33600085950d16)) (q (w 0x1eb206bc507023d 0x49406b80dd942e 0x1c3438480cd0dee 0x16c402540d7824a) (w 0x1abc3ad87b10d0a 0x35c2ce404b86fe 0x3ce05c86f881af 0x285c07bc6ab0f0d))) (q (q (w 0x1e8455b8240821f 0x81c0bf821e8223 0x46629280e71346 0x238412b8ae50ded) (w 0x1c4428385450a12 0x4761bf86bf0002 0x2d8208fcb990001 0x1c0a380a50652)) (q (w 0x14944c98b5517e6 0xdfc34984a309a2 0x16543fb84c50b9a 0x1e08780f700de) (w 0x35c386811d0e11 0x3de2cc80d78116 0x285c3c386ab0e45 0x95402288bc823b)))) (q (q (q (w 0x103c56141278002 0x21641d5831d14a6 0x27ba095c00111ce 0x1bc43e28a490b12) (w 0xdfc34986671986 0x295c3ac412d8ef6 0x1c1426285cd142e 0x4ce50b8738825f)) (q (w 0x4ae092812b025e 0xc1c21d81670201 0x1afc37b88e710b2 0x42ca868b06fe) (w 0x4cc0958125025e 0x3dc06b808b0e1a 0x4443d14101824a 0x1c3450b814e8223))) (q (q (w 0x3dc04581010257 0x6f40004101824a 0x4ce1398000825f 0x209cc2790001) (w 0x22e4000413b8276 0x5160e48000827f 0x2042c0850001 0x20c000407d80fa)) (q (w 0x52e12480008107 0x203ac0750001 0x9dc000407f80fe 0x1e603c8000829b) (w 0x20a8c24d0001 0x94c000415584a2 0x59e127800082b7 0x4d20b6c2550001))))) (q (q (q (q (w 0x1bc0d8413580de 0x4c6037813082df 0x209bc1370001 0x70c000417584ea) (w 0x616122800082f3 0x20c4c27b0001 0x1bc426418d848e 0x65e32c80008323)) (q (w 0x20ccc3990001 0x290c000419d87c6 0x6be2038000835b 0x20d8c8ed0001) (w 0x22dc00041b38822 0x6f659d80008377 0x20e1cac90001 0x1bc5b041c5860a))) (q (q (w 0x72e53580008393 0x20ecc94f0001 0xd1c00041dd9262 0x796368800083c3) (w 0x20f5c9670001 0x2f2400041ed919e 0x7c60378a6483df 0x20fbc76d0001)) (q (w 0x2dac00041ff8efa 0x8263d980008407 0x20efc1df0001 0x1f0c000420b8792) (w 0x8563f180008427 0x2038c06f00e1 0x33bc000421d95aa 0x88641d8000843f)))) (q (q (q (w 0x211ac7fd0001 0x6fc00042399856 0x8ee63b8000837f 0x211ec26d0001) (w 0x111c000424190f6 0x91622c80008487 0x2123cbc70001 0x117c00042499032)) (q (w 0x93e1538000849b 0x2128c9910001 0x217400042539232 0x966515800084ab) (w 0x212dc8950001 0x2184000425d896a 0x98e25e800084bf 0x2132c7e90001))) (q (q (w 0x2b840004267879a 0x8e011800084db 0x2137c9390001 0x1bc0da4273910e) (w 0x9d64ae8000836b 0x207fc0ff0001 0x22640004277912e 0x9ee454800084f3)) (q (w 0x213ec8d90001 0x14a400042818566 0xa1e5c280008507 0x2018c0310001) (w 0x157c000428b9226 0xa761e280008523 0x214fc43f0001 0x2b8c00042a18ad6)))))))) (q (q (q (q (q (q (w 0xa9e5b180008547 0x2862156c9db0001 0x1b1400042af80de 0xaf650e80008567) (w 0x2023c0470001 0x25400042c7872a 0xb462ab8000812b 0x216cc8e30001)) (q (w 0x126400042db93c2 0x40e081800085bb 0x2170c9ff0001 0x1a4400042eb91ce) (w 0xbc62b6800085db 0x217ac06f09d9 0x1bc07640018f8e 0x106037804081db))) (q (q (w 0x284202ac06f00a9 0x1c9405d8247059a 0xdac21d89e506c6 0x1ea42a088771706) (w 0x199c3d1873b0f12 0x22c2ca864306fe 0x1be08080d70ac6 0x2e0c183843b048d)) (q (w 0x474283824b09e2 0x1654345837f0cce 0x494045806f0222 0x22c092812b0202) (w 0x2834370406f81ee 0x320424540d78e9e 0x296c4a289050203 0x1f40b68045007a)))) (q (q (q (w 0x17c02681d2823b 0x13142e680a50916 0x1d6c63d87148257 0x1c1452b874f0eae) (w 0xdfc35f811d0256 0x3dc03784c50b9a 0x81c36e411d8116 0x1cbc39b873b0902)) (q (w 0x3dc1bf8693023a 0x29e4093411d8116 0x4ac42187368257 0x1bc08e812700fa) (w 0x128c14e406f8116 0x1c3413f814f00fa 0x1afc34580f700de 0x1be045837f0b2a))) (q (q (w 0x3de3ae86070e29 0x84a08ec2270f61 0x1be037808b095a 0x1c1437e8aab0df1) (w 0x1cec536872e8257 0x1d3c2e087148427 0x2de44d5814e844f 0xbe61038b00859b)) (q (w 0x1ba17ec5990835 0x3ec56242ff8186 0x8940bd81b88607 0x6e60b4813701ca) (w 0x1bc140806f05fe 0x1eb42f6878c80df 0x1d043a984030e7e 0x170439742258e0a))))) (q (q (q (q (w 0x1ec2140c6170dee 0xa0411342ff8fce 0x208a113c4c50b9a 0x2c7430842818b32) (w 0xdfc35f8257029a 0xc2650b80f8860b 0x123c107821f0a7d 0x37418485110d3a)) (q (w 0x2c74184848e8617 0x49438681110616 0x1a62184c4af0506 0x374184817f0342) (w 0x494088806f0e1a 0xc262ce84af0506 0xc2e3cc850715f1 0x81c411814d0575))) (q (q (w 0x100c288820f02ee 0x1c3407980dd0dee 0x44418480b307de 0x5de2578283024a) (w 0x454184c5070741 0x59a08ac0970d4a 0x1bdc0a68115034e 0x3264010410f821e)) (q (w 0x89420183970b66 0x43c010c02b07de 0xfa4329870d01ba 0x43e25782830222) (w 0x43c025850708fd 0x12bc141812502ee 0x464185410f80de 0x12bc141870d0e12)))) (q (q (q (w 0x1a4c2ca87f70e22 0x96437b411586fe 0x1c442578283000e 0x194c38687090042) (w 0x1c44257828307d2 0x95c0aa4007822a 0xa0c02587110a12 0x1bc0878007095e)) (q (w 0x1c1452b80f6800f 0xacc0a686f904ee 0x1c2ce813f095a 0xdfc33384c50b9a) (w 0xacc0a682f88043 0x841f786fd059a 0x1c0d98709000e 0x2e841b68754800f))) (q (q (w 0x1e3419b87b081ef 0x18d4381410f823a 0xfbc015870b1902 0x194c01083ef0d76) (w 0x1c037813f07d2 0x96458e81868043 0x456010800700de 0x3dc08a88ef011d)) (q (w 0x95c388800700de 0x252a08ac02102aa 0x213c15c411984b2 0xfbc2018119029e) (w 0x1c0108711022a 0x49409f865c800f 0x1e00387088043 0x45602f8a690df1)))))) (q (q (q (q (w 0x14c0544177800e 0x89403d8738844b 0x1c441f784c50b9a 0x1c0bb86fd00be) (w 0x1ee1fd83f4800f 0x35a003c0070e11 0xa3206bc48b00a6 0xfa4322837f0cce)) (q (w 0xdec4f2807082ef 0x29424586eb009e 0x285c4af800f040e 0x1d543cc879b0946) (w 0x165434584c50b9a 0x722007c4af0506 0x25a450b89790292 0xfec1fa838f1106))) (q (q (w 0xdb4447844106e2 0xd34245804d009e 0x59a0e4c00f00d2 0x16441fd8257181a) (w 0x1ea4283888f0882 0x322112c37f0d7e 0x199c11281c91156 0x3c257828306fe)) (q (w 0x17da064c00f0b1a 0xff40e7816f061a 0x18b44af852f0802 0x2aac3ad8b691236) (w 0x324382863f072e 0x1a942ca868b001e 0x3e2578283012e 0xdfc33382070595)))) (q (q (q (w 0x32453c800e8193 0x4540d9400f80de 0x1d52064c00f027e 0x13142e6870514ae) (w 0xdc42838a98822b 0x11042008aab0eb6 0x21cc08a836d111e 0x158c13b8705160e)) (q (w 0x57a08ac4ad0b32 0x2c1c247837106ee 0x4545c58aeb1702 0x1bc00785990192) (w 0x4c2007c0070ac6 0x195c0a385a90bc2 0x285c2838a850896 0x1e6c1b18b8301ea))) (q (q (w 0x13142e687830f32 0x19141bf86930cce 0x32ac12540c987d2 0xafa098c36b022b) (w 0x152c0f8815f89aa 0x1b3c251814903ae 0x1e1c655878919ae 0x12bc141817706e2)) (q (w 0x16543fb837f0d7e 0x5be034844106da 0x4c408383d10b1a 0x10bc064836d05e6) (w 0xdfc07b85cd0cce 0x12bc1888283098a 0x20f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103366442541170),(1,103371644061222677013782550),(2,2190752806282092763327114745479199),(3,9150621011631750234158),(4,8597119583838905966732),(7,569520125554945134203245019168),(8,4543799557155107736773363735101585),(9,105563586428961),(10,15101255872),(11,12323460982411637825623),(13,481939038346141707),(15,101708516966422),(16,8265123243001819955246),(17,12281856078),(19,13825605679),(20,13825720367),(21,1761313),(22,911195502196530025296212394028),(23,911160140636690955875054460976),(24,136904835522726),(26,136903627546738),(32,2398351474451164758026),(35,118208171556978),(36,1761376),(37,74962034928266984528175210),(42,282269976067918500477540810784),(45,62263258774856207245369376),(46,8486488673287744471087),(48,3984956122821074214944),(50,544988887400505376),(51,8265073695708464660513),(53,34458333899133606997385248),(54,15033958433),(55,1035951074295660590),(56,405339361438154758),(57,8338730049471899385889),(58,10671595675),(59,111229809462636270257389633),(60,1286299),(61,118211594076249),(62,14698127515),(63,1302683),(64,129208052244526),(65,14698143899),(66,1794203),(68,14020070494798304485403),(69,129208053096494),(71,8265123243003228979232),(72,136352328237113),(73,896339319089546946721430265920),(74,1040426082593824814),(75,420),(77,824246147345670176),(78,4362461226),(79,129207314800754),(81,106695673542748772845748255),(82,157232310509594),(83,1288059732145463303),(84,157232243359766),(85,5030616999908144163299599250546753),(86,481935193209544730),(87,1843415),(90,864778000343892001),(93,4427637461389677264968),(96,129202951962670),(97,16644833463),(98,59485407237976251967416350949559689226),(99,9150449855604455907360),(100,38884584370721750217957853237673721887),(101,927827294809759776),(102,614087780800719642859758510122),(105,522480784801194034),(107,58035154604911209786638367),(108,1116998272918454304),(109,1581239),(110,9150620954452648878122),(117,1058472921126355058),(118,32040334496790677406572567),(121,86867928424477),(122,100955857912324294663462923),(123,8043708257722670956576),(124,1117015866782564441),(125,100616656707630),(126,127004935774254),(127,1040440377856041074),(128,963870386418876447),(129,756691059396722734),(130,128654740119599),(131,38219848678371672843621845225693364256),(133,1932092072589000735),(134,16711680033),(135,109416937314146673646043178),(136,8634112177563385987114),(137,127006882013353),(138,8634112167667781189674),(139,8560329705973257412745),(140,8265010633219054452769),(141,15237992452830949728282),(142,13356559730724217372714),(143,120409476645021),(144,35737886253073),(145,7416487435123968778406),(147,1053962723153756314),(148,1013340154875863066),(149,117659959279648),(150,8633940996796476825632),(151,1482931),(153,12953559221),(154,1342130966025822218),(155,11611234350),(156,12685058205),(157,15772000427),(158,65893541421349664530628668),(159,15771983918),(160,128654404575279),(161,1657391190574424112),(162,1466482),(165,12013887643),(166,12953559197),(167,8486511185786645037089),(168,12617924778),(169,297136440615920120724659240992),(170,12617859226),(173,103366039781530),(175,7261357683377246598994092756631593),(176,66498447071048940483936400),(177,129207784415402),(178,1058470168789909645),(179,12617924762),(180,136901479964718),(181,9150593984538037985372),(182,11946770586),(183,2564866109610984573041303018653695122677686299),(184,166029477404710),(185,166029410254886),(186,12953559213),(187,436899196935864347),(188,1499315),(189,11476983854),(190,106105086926874),(192,1630361895557537869),(193,569518312461003295929179299866),(194,12685041835),(195,113256207974432),(196,12684992669),(198,12684976283),(200,10537361498),(201,1504258906900848719),(203,8670992152169519923359),(204,15705202735),(205,97318390079534),(206,8486331036854419079215),(207,97318121644078),(208,106114751537198),(209,1116998822071083153),(212,124259512541298),(214,129205569691802),(215,129758144315438),(216,14765744338),(217,11409768562),(218,513438948245471272),(219,1035928530347876399),(220,136901479981102),(221,1540266),(222,129207784259738),(223,846769099258085422),(224,12148170866),(225,12953559208),(226,136904365744242),(227,12282388594),(229,12282282134),(230,58488486226286213858576681870402248727),(233,986406529786921110),(234,1058466322848153759),(236,103364831731866),(237,9150639008433576607804),(238,106114483306650),(239,101716369686574),(240,1058470171877425198),(241,8633787874409145966625),(242,16376103026),(244,8301976199303758331937),(245,14429716639),(246,12416622746),(247,824252201572737178),(249,8265123243000947015710),(251,103366375325810),(252,8539508527287539113596986302324758),(253,1396146674501730326),(254,1396146124410372118),(255,101167352037490),(257,14698496188),(259,13892722734),(260,124257230577778),(261,1482909),(265,579413972654611092776868380702),(266,14765744242),(268,65289926773522866186215450),(269,114861826256151606754508853),(270,12684951709),(271,869295894964707473),(272,12617965722),(273,6973639411135840378912),(275,475423987040252233354953621530),(276,1116992767508480032),(278,126447528566826),(279,581901642195339221187758891041),(280,6937141223661031260738377006440475),(281,1288055334098952214),(282,12617752690),(283,71032915316054894205812850),(284,123707675893917),(285,864790096448290970),(286,103364831731869),(287,35737282281503),(288,12953313437),(289,128654807089199),(290,128653196148783),(291,120960977551517),(292,100616723710066),(294,129205233991726),(295,129204562903086),(296,128657558978711),(297,986388935117963421),(298,120409141018783),(300,106114281873562),(301,106114818744474),(302,1053945678844493871),(303,103366375194738),(304,118208171229273),(305,128657558978607),(306,1540247),(307,12953428014),(310,120410617757855),(311,101716369662106),(312,7139977687914897155813936638255136),(313,100615649935474),(314,120409141166239),(315,15168364658),(316,16376356978),(317,106115020046450),(318,106115020177522),(319,1008911880251736097),(320,1121519463121944609),(321,15772434478),(323,120409476710557),(324,1062978720179241074),(325,15168102514),(327,10671497262),(328,127005875159086),(329,1441187618577784864),(330,74961444416241506202607663),(331,11437373169657520209951),(332,29319698108421941600968726),(334,14021155919491226230882),(335,16644849778),(336,1040432131183296558),(337,12148097178),(338,74961665885299112904491040),(339,120408470012063),(340,1441187618913452064),(341,1441187618913386528),(342,990895282853224602),(343,1342132619454013450),(344,123151477047328),(345,12617728114),(347,554663031657897660813274251294),(348,8265069192108837552161),(350,123709756686493),(355,14429708334),(357,106393515618151417210208286),(359,67707889606676960547962910),(360,8523359626942741372974),(363,1504258905692782599),(364,123705729720470),(365,767569371211017170000720175135),(366,129208119345198),(368,100616723734642),(371,569520125518051638359177748527),(372,1771099123350495289366),(373,14698602698),(374,15772000413),(376,71032435610610043953504302),(378,896300930824261719804348547078),(381,117655462436947),(382,136904231338017),(383,74962034432828689017815082),(384,1360112928807968785),(385,101167352061998),(386,8043649714777416949857),(388,8486484121854260404266),(392,67707889606663762314788894),(396,12175328513094859710491),(397,1932164100734591008),(399,56629211357231),(403,14020579458185006104636),(408,1040455773099507751),(410,36574249258400280969076767),(413,1117005965138223182),(414,8634071641874446803142),(415,846816880043695580120248672326),(418,436899194788372509),(420,105562780344367),(423,1843286),(425,183623811194954),(426,183623811194950),(427,183623744045126),(428,9150593953745940783137),(433,1585320400450592800),(438,53332421509152),(447,413),(448,11437373169107428753439),(449,13356496664934795034666),(456,7261870192064704909931283600498710),(457,85217990074399),(461,66196621237316331558404127),(465,120410819158130),(468,120410953375858),(470,14430134386),(471,14698569842),(472,123698749366295),(475,126457998663727),(481,50583642456090),(485,9150593986729276547159),(487,101709188136992),(489,123155906691105),(494,3800421135786149535761),(495,3894613865295658275534087376855066),(498,1121523314097201198),(499,1540278906820018198),(500,428),(501,579421832738645061460455710750),(502,8265123235304366096417),(503,704545),(505,571994192503022838055887429655),(523,1585320401323098144),(525,123158188507169),(527,1035946125620854898),(529,1558296054712647754),(530,3394610782210772688922),(532,1558295504352788506),(533,1040455772025569327),(534,8523413693780991590447),(535,12987489725866499047456),(536,8634098642579073851438),(542,1121523315976249390),(552,5030609575595627290424260231094303),(557,8633940984152696815676),(558,74960485185573316563566622),(561,118209782366374),(562,571992983282032842037309366318),(563,183624952045638),(567,208922913505340),(568,69955653855569445169670854628402978838),(574,8634085138376321482785),(576,1657383493254520849),(577,8486367044206531452959),(579,614088989689704316686761353303),(580,2398346971950310744086),(581,2147737622),(582,2398328957551801262102),(583,53332488683552),(584,123159127916625),(586,100061396860959),(590,12765845015779298992207),(597,129208120270962),(599,15436898419),(600,15705333875),(605,544998783407841367),(610,432),(612,3187019),(619,101716839424047),(625,7785373773),(633,1044962122310950958),(634,9150593988386933588118),(637,123709756252274),(644,66528171876412),(648,66528171720760),(650,648554084496171040),(654,1040455770146414638),(658,13208413755560050876454),(659,481935193746874447),(662,409875400484323407),(667,123707272200223),(668,9003060573691461648498),(669,134155586650226),(675,136903292002418),(685,1040432129639333934),(690,121502545150031),(699,41210733380680143680404701278867021850),(701,916150590515426508145647042576),(705,1040432129907769390),(707,1008885487811043375),(709,36573990882371763364560936),(710,7932536850888888934426),(713,8634062633025789968498),(714,424),(720,30790016974870),(722,927827290380312637),(723,1040437628204556334),(725,27179171846),(726,27447607302),(727,614080526249628192074428178464),(728,9150639008432972570679),(731,53332488618016),(737,3383583),(741,3514655),(742,3547423),(745,864735114222420015),(755,416),(757,56628540203050),(759,3547439),(761,124259109585010),(764,11843354666614263267366),(765,1666398390298755122),(766,3449143),(767,36573806387904480635379734),(768,3547447),(775,3579046697202935562289),(776,1711434386572542012),(777,911160140673584439623822999596),(781,1950106471098482719),(782,8043645194137707954209),(783,86871888109601),(784,2892097),(785,3547457),(786,17594266632214),(790,111829881547431942942285874),(796,981897974974726225),(802,3514703),(806,3383639),(807,3449175),(809,3514711),(811,1657384043413250121),(813,8670987648019868516524),(814,8634085152673193787434),(815,3514715),(822,14161477815),(823,3948040130968699535377),(829,15167873138),(831,8080619713538147221535),(832,1630361895557619791),(836,3416427),(837,3481963),(839,1013430876397371481),(847,123160135155913),(850,3449203),(853,53331615809565),(856,134704403030131),(858,3449191),(865,134705007009907),(873,66528171753532),(879,4243233072146943696927),(889,648584874647511056),(903,792356585627828941550120304672),(910,1117016964482875506),(911,8265123215508592926751),(915,85771571175457),(926,7018293144695921463842028973703194),(931,71032952232058840738758770),(932,1441187618913452079),(937,9150593984536427307062),(945,846787561120458508311970045958),(953,846816881224440323224990384150),(965,7505070978810781986970028349177906),(970,886440030015578486134232768542),(981,1040455773099507878),(983,105563720744993),(990,2941249),(991,36573216069578322816008223),(994,35738154827808),(997,579421831557859770564293869599),(1000,16375799922),(1007,126037084249175721389563930),(1013,26391433527334),(1018,119856431898656),(1019,3481959),(1020,31133049948876931300982831),(1029,1441187618644942880),(1030,35738154819616),(1031,916150590515489558540430229534),(1035,101167352135703),(1037,120960977617055),(1039,1040440377856114857),(1041,1008911880251637793),(1047,1121511768352768114),(1049,846818694760842776950768074774),(1051,1044962122311065646),(1054,571994494771501847447356047391),(1056,3514721),(1059,36574249204342789171839005),(1060,1058472920119394418),(1067,557135886064202096774431907871),(1069,3481903),(1071,12765849523776905732127),(1075,1058472920454783090),(1076,1292563332980850710),(1078,118210453299357),(1082,9150593972441799458873),(1083,53332220174368),(1087,470998320466051795553780915749505871372314),(1089,53332421525578),(1090,240187269430925976964931461175),(1095,53332421574688),(1096,3416411),(1101,50029926801437),(1102,1053928081825734717),(1105,8634112177563386011744),(1106,8265123215508995563547),(1109,1585320401255530513),(1110,3481969),(1111,123159933321309),(1112,129206173802669),(1117,3039553),(1118,1053962723422486682),(1121,4280058992004488953888),(1122,8486484158686758821927),(1124,43435675926559),(1126,8634112174271494750287),(1131,234211372563513350),(1133,1116979576859156510),(1135,13892837422),(1144,1040449725315407986),(1147,1441187618040840221),(1153,8634085119683684270110),(1162,8634112159971199967296),(1163,486447589735653418),(1166,1499200),(1168,136355885252797),(1172,1585386922112057376),(1175,1116992767508471840),(1178,481935743771099215),(1179,12765664862997775097882),(1183,109412029908202684592807978),(1185,136355885293748),(1186,120410617782426),(1187,517963990832963606),(1189,123155906789409),(1193,14020966698481915174944),(1195,1288079523354763293),(1196,3209985700644520198175),(1197,544988887400505424),(1199,199018786078794),(1201,1040449725517127830),(1202,1013413832088191132),(1207,30238650351638),(1212,7181402172),(1213,4280058992004220321821),(1214,7785504828),(1216,1288079523354763275),(1223,8523368653384993456151),(1226,1013430323218956363),(1228,517964540790104090),(1229,8560329705974532849870),(1230,8671005660219488985293),(1232,12765664862997775466522),(1233,96768433111086),(1237,4464575989931483521057),(1240,117659958239255),(1242,35737886392352),(1245,9150580471538992431218),(1246,12765664863547799822362),(1247,86441553801710807428620317),(1252,103367400792108542871592982),(1253,3210111814629971255306),(1254,58830449360938),(1255,35738154893360),(1257,355810211233259542),(1258,35738154893344),(1259,166030618255398),(1260,10604478497),(1262,1008911880117420065),(1267,9150512907648506642489),(1269,129207784677578),(1270,129207784538314),(1273,11806461178467179749408),(1276,544971292730982417),(1278,66194370657973198062354454),(1281,63779392602162),(1282,47834259308566),(1284,35737886384160),(1285,208914994782300),(1287,8634116675671562698867),(1291,63229100089386),(1295,1058466323049865370),(1297,8043708210992822616093),(1298,1585320401255989280),(1300,1711434386572664924),(1302,127008761258150),(1303,123707272192023),(1305,3948067150369521066031),(1307,1013430876934242385),(1311,106393737249296278226206736),(1312,1585320401255915552),(1316,1585320401322639377),(1320,871577495546406289803884019744),(1321,121510733349021),(1323,1288077325875019807),(1324,9150539939142346096754),(1329,1360112928808026143),(1332,2147737626),(1339,1121523315909517519),(1340,10402136095),(1341,224306009874511),(1342,238046415151126),(1344,100616455241842),(1345,284757040001714396291079405574),(1348,123709756661965),(1349,3221610538),(1351,129207784661199),(1354,2080587798),(1356,940870701837821535947617566792),(1357,100615783194655),(1360,9150404794861318799392),(1362,8486511180284925698087),(1366,127008090284239),(1367,127008023109787),(1368,7896026205543435853850),(1370,391843406298734618),(1371,128657893728352),(1373,8302021227051412766753),(1376,100616052662426),(1379,11437373169657520111647),(1381,58829979639850),(1384,544995485342662708),(1385,56630687948874),(1390,1824007878944710662),(1391,123709890822301),(1395,53331616178208),(1396,1747449987371507729),(1400,124807925784691),(1406,1040428282355720238),(1411,27918860446),(1413,311),(1414,8523382168583801094294),(1415,864795044317896860),(1416,117651435421727),(1417,1504261105521393743),(1419,85215842394134),(1424,9150449837458353037343),(1426,85771571437601),(1436,1044962121573064870),(1445,1008911880117026877),(1450,111229809408600771780157470),(1452,183624952045642),(1453,927847081589481519),(1455,20065632262),(1472,128653464543262),(1473,1585320401323024416),(1479,1612345298024603689),(1481,136354475982937),(1482,9150449851754554531870),(1487,1008921775722152029),(1495,108202698242195238399959087),(1498,14630494237),(1502,199018786078762),(1510,127005875298350),(1511,1040432131317530791),(1513,118209849516210),(1518,864777999537807390),(1520,930967483828784874551069016104),(1522,1581152),(1524,981897974974750798),(1530,106114751733806),(1535,927847082864812096),(1538,968374537144442910),(1542,14497276083),(1550,7084261372214456352798),(1555,127005942538286),(1556,1008893188419747873),(1561,8043645194136902647841),(1569,1035907085977919535),(1570,13208337187768711716937),(1580,93696215524048504151752735),(1585,8301976199303757439023),(1587,127008761389254),(1591,123157584527393),(1592,109416420787301503696896074),(1593,113648177664750485791768606),(1596,113259362132049),(1600,117659959279639),(1602,7505070978810781734718419558088734),(1603,105563720646689),(1609,106393737132202688451706912),(1610,127005942538409),(1613,100615918420001),(1617,909812896971366493),(1619,8265006121922577219617),(1620,1117019716349010086),(1621,128656685768782),(1622,123158859579485),(1624,1053962166686457949),(1629,108203104088588605979025455),(1633,1053947875585507377),(1643,14020579451587936239676),(1652,1117019716349255887),(1658,66498041368780108440174737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546947 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e0c05d82f71889 0x199c3c1879906c6 0x4c61bf85950fee 0x4c42c6805f0181) (w 0x12841bf8667085e 0x41c2b183d10506 0x2c44003806f001e 0x4c6007806f01ee)) (q (w 0xd8c28386570175 0x1e643cd88771706 0xf4433385630f06 0x2a6205dc37f0d26) (w 0xbcc1b583711956 0x2ec512836d0882 0xdfc35f86670ac6 0xadc09880f71622))) (q (q (w 0x1c037800f020e 0x1e384800705fa 0xc3c5ac400f8186 0x1e246588b828177) (w 0x1dd410380768187 0xa0c103812c80ef 0x57a083c0db095e 0xddc37280410a96)) (q (w 0x25e45058315061a 0x257c1b688ab142e 0xdfc35f86670882 0x128c2ca868b0fee) (w 0x95c02f815a825b 0x69c1e18131824a 0xe5c2208a1712f2 0xd34103812d0c5a)))) (q (q (q (w 0x1a4c03b80970d4a 0x36c257828306fe 0x184c4da412d820e 0x254c134854b0c1e) (w 0xdb428389791416 0x41c09687790882 0x188c34986bf00ee 0x158c06d84c506fe)) (q (w 0x19a03bc4af0506 0x3c03b810781b6 0x102007c06f000e 0x65409087c5171e) (w 0x1ddc08885950fee 0x1e8c451801b01b6 0x1cdc10386ed0f42 0x12bc1418107001e))) (q (q (w 0x64c3c9400f800e 0xfa432287a90f12 0x163432b816e8037 0x1a4c1e88cab022a) (w 0x1a2c251868106fe 0x199c06180c90b2a 0x5dc0c1404186fe 0xc4406480410f0e)) (q (w 0x335c09889bc8083 0x1e2c5f48115034e 0x197c35280bb0f02 0x6c06486bf0c8a) (w 0xdfc1f480970082 0xa0c007806f0622 0xb5c17a401b895e 0x2322020c30f0946))))) (q (q (q (q (w 0xae437c82d3061e 0xfbc386814f07da 0x1a2c4c0804080ef 0xfa42ca85cb0c8a) (w 0x1e843cb87a30f0a 0x3c03b801b0e6e 0x36c03784af0506 0x29439a400f800e)) (q (w 0x19cc33485cd0fbe 0x17c12b88af1706 0x93c0fb82e10dee 0x6e0e38023027e) (w 0x6c020c4ad0515 0x6e003800f00de 0x95c3ef85c512ad 0x7dc17086f700be))) (q (q (w 0x1040e3813f049e 0x1bc00d87370f2e 0x36c20d8007001e 0xbfc3d64007800e) (w 0x6e46f8006801f 0x93a020c4431331 0xa3c00b406f82f2 0xb1c1f486450e0a)) (q (w 0x1e384801b000e 0x5e09f83ab1179 0x6e22983a30869 0x1bf40488c810b41) (w 0x2ee06b845c80ef 0x1cea061c89b0e0d 0x1e6a064c739142e 0x1a083c799142e)))) (q (q (q (w 0x24fc39a41218b36 0x4b639c873b0e62 0x1682098c9f30df9 0x81c05d415f8762) (w 0x60e490853a82df 0x1cc439a8b81122d 0x14dc00341938e76 0xc4c46b41c98df2)) (q (w 0x1d74284875a839f 0x7c6029886883af 0x3020c1c18302a1 0x1e43d740c18102) (w 0x724003859b03ef 0x67c64342258182 0x1bf41c983ee8497 0x142416d8914851b))) (q (q (w 0xfbc06480dd053a 0xafe62c8c84856f 0x484166c207190d 0xadc02542d78392) (w 0x72437e8127024a 0xdfc35f84c50c02 0x89416b85950d16 0x1b7c08342b78242)) (q (w 0xfbc096804b022a 0xb5c2ca868b0392 0x4b615b8121044a 0x31cc3cc86df0f0d) (w 0x12c04982170156 0xdfc35786fd07de 0xafa025c5950d16 0x1c440b68093034e)))))) (q (q (q (q (q (w 0x48415b812d024a 0x18040e486fd07de 0x1a942ca868b098a 0x2ae11282d7012e) (w 0x15da096c07d0f5d 0x484096873d0096 0xfa432f80ab00be 0xb5c0e483ef000e)) (q (w 0x12b414f404b844a 0x1cc2025c04b044a 0x1ea2055c73907d6 0x41c08a89c90dbe) (w 0x95c09281548243 0x1c2cb804a8393 0x1c444fc86d88097 0x166c14786fd0e02))) (q (q (w 0x1ca112c04b000e 0xfa432982510006 0x13401e824f095a 0xb1c38288df0162) (w 0x1fc11280b30096 0x12e00385970096 0x1c62039c597000d 0x1dec3b88775015a)) (q (w 0xd340408022815b 0x29a43ca40818096 0x2bc38285950fee 0x128403c85970f5e) (w 0x1c06d808b03c2 0x30402f80810096 0x76c1e782048103 0xaf407d8169007e)))) (q (q (q (w 0x95c06d8007043a 0xd3401181790442 0x1b4c007408b8096 0x10e421a83070876) (w 0x36c11d81ed0cda 0x5b4092822104ae 0x12c1a6802302f2 0x72a007c0810116)) (q (w 0x87415e80fb007e 0x165c00780c91536 0x8840bc816d024a 0xd340118081000e) (w 0xc0c072400f8096 0x6240ed89d5041e 0x8c06d82570272 0x12c0408221069a))) (q (q (w 0x41c44d80c88117 0x1bdc0bc816d024a 0xd34011800f0102 0x1c2cb808b0096) (w 0x3c06d82cc801f 0x9bc106400f8096 0x12c0bc82510cda 0x3c04088bd026e)) (q (w 0x2be0bc816c8117 0x2a0a045c04b0116 0x10a42bb8369066a 0xe5c0508051119a) (w 0x197c32983ef0242 0x306083811507d2 0x12c14583090e19 0xa2c08a8081095a))))) (q (q (q (q (w 0x20400784ad024a 0x12c057808b0096 0x1ec2045c085001f 0x1ec28840dd81ba) (w 0x2f4c10782010086 0x3c0a5804b08c6 0x1e405a80a480f7 0x17c02580db040e)) (q (w 0x30453440fb801e 0x22c06e807b01f6 0x1c06483e90b96 0x204007812500be) (w 0x3c04084ad0cf6 0x81c0528c1c800f 0x54203dc3e90b96 0x36c03d80c184ae))) (q (q (w 0x1c025800f00be 0x1be403c8a9a80f7 0x1ee025800f00f6 0x1892055cc050155) (w 0xaa410780ab102e 0x17c06084c50c46 0x1ec0498007001e 0x2042ca868b0116)) (q (w 0x3a055c04b01b6 0x1be405b86f700f2 0x22c03d80930156 0x12c2ca868b01b6) (w 0x3e02581790102 0x3c0e385f30305 0x1c04084ad0096 0x5ec0e5400780e6)))) (q (q (q (w 0x5b4003804b00ae 0x1c03f804b02f2 0x1be452b81d6800f 0xfa42e5800f84ae) (w 0x12c40038ce90e0a 0x59a025c167049e 0x33a438285cb001e 0x15e1f4824f0962)) (q (w 0x2812039c25702dd 0xf2c3a9839700a6 0xfa43298705067e 0x3cc12d86f680f7) (w 0x15c03380818e12 0x142439d4057800e 0x1d3c4df877480cf 0xe410381608117))) (q (q (w 0x76c30f8457057a 0x93c0b38a8904ae 0x215c03340398166 0x1c44164835b1866) (w 0x39407e84cd040e 0x12c409b80070416 0x59c12b81db0c3e 0x12c127859b0072)) (q (w 0x1c674870500ae 0x26ea01cc24f0962 0x14e2025c215075e 0x2ab459c83ad1286) (w 0x15c032870480af 0x10c4388804b115e 0x93c384827b04b6 0x12e2ce829f02ce))))))) (q (q (q (q (q (q (w 0x1c02580810b39 0xeb42068a588097 0x166c0394057955a 0x15e0b380570e0a) (w 0x78a039cbbd0ef5 0x1a2c0398207177a 0x12c2cd80570b2a 0x1c01c829f0942)) (q (w 0xe609b8125049e 0x1c1400b83050e21 0x172c0b38709001e 0x166c127803907d2) (w 0x3c2cd8080801f 0x47405381ce801f 0x279c2d88211031e 0xa4c4ea87c513e6))) (q (q (w 0x95c37c81db03ae 0x188c1f485cb024a 0xe42ca868b098a 0x1dd2025c00f049e) (w 0x15e3bd87711596 0x330c3738acb0dd5 0x12e02581668103 0x24e10b8331158d)) (q (w 0xac258800700ce 0x2654590406787de 0x93c033873f023a 0x64c049810e80cf) (w 0x1c12b81db00ce 0x131430084b1024a 0xac12785950d16 0x1bf420d816707de)))) (q (q (q (w 0x3e01c800f0096 0xc1c1c18ca31705 0x16544e688410d16 0x1c3425080f307d2) (w 0x166c38e86f70e12 0x12e127827b04b6 0x43a033c3af1179 0x128403980670262)) (q (w 0x1654311868b053e 0x95c1278125098a 0xe4007804b02ce 0xa740404093824a) (w 0x86c0da40818de2 0x273c0c786f9052e 0x4940398711042e 0x188c37e83ef04ae))) (q (q (w 0x1afc35784c50c02 0x93c2ca868b06fe 0x394084871d0942 0x4dc0b387af0272) (w 0xe4007804b0126 0x240a007c16d024a 0x13cc267820714ae 0x4dc007812f01ca)) (q (w 0x12c40038ce90e0a 0x166c09f83e90b96 0xe5c21a87548073 0x28a42fd843b071e) (w 0x1afc352875d0eb6 0x69c1bf80970072 0x1c6748705001e 0x1bda01cc13f0962))))) (q (q (q (q (w 0x30c2cd84f519ea 0x64c012848b1902 0x11401b803d117a 0x61409f81250072) (w 0xe60078145001e 0x3f45fa8ca90575 0x4dc003812f01ca 0x12c40a2404b830a)) (q (w 0x4fc01c80b30096 0x33a403b4039801e 0x69c01c813f0962 0x57a025c007001e) (w 0x43c0c986fd042e 0x167402288bd00ae 0x69c02585950d16 0x4fc01c800f024a))) (q (q (w 0x39201cc00f028a 0x169c151804b84ce 0x1de01c8057800e 0x211a049c0d70df1) (w 0x1d3c3aa86e1032a 0x2ae224897a814f 0x203a060c09112b1 0x30439789f31176)) (q (w 0x287c4b187050dfa 0x93412b8711034e 0x4aa060c03d008a 0x5744d184c307f2) (w 0xa8c022824d01ca 0x3c01c8283007a 0x67c57e40c3800e 0x30401280c301f7)))) (q (q (q (w 0x1dc01c800f000e 0x116c4f981d6801f 0x3060aa82570e22 0x1314311803900ee) (w 0x62405a400f801e 0x55415180e5040e 0x39417687ae816b 0x62430f40c38546)) (q (w 0x95c072871108b6 0xe406181550546 0x2bf2061c00f00ee 0x1dc00780c30496) (w 0x1c12007c039000e 0x3c0d940778176 0x169c0e1400f8072 0x2ee3e587508073))) (q (q (w 0x1dec3ba86df0ee1 0x112446140c38e5e 0x2e5439a88db0e26 0x17e44f9410f8e5e) (w 0x1cfc55a875c822b 0x4862248998823b 0x1bdc55881318e6a 0x33a43828079010a)) (q (w 0x17c09f84b1000e 0x4843aa415f801e 0x58637b8131156a 0x820c1c085001d) (w 0x1bf451181930252 0x10c37b83f507f6 0x49402f803b00f2 0x60c09f815f001e)))))) (q (q (q (q (q (w 0x1c1443f873c8253 0x172c32f81830252 0x3c02f815f07d2 0x48430e4129827e) (w 0x1e437b80f317ca 0x4a41f7805f010a 0x1043ab40f3801e 0x189402983f30e2a)) (q (w 0x22bc03240418e0a 0x22a032c59b0e12 0xfa40b785cb04d6 0x2e5405587348117) (w 0x474032808b0e5e 0x79437b87050a86 0x17c11a8085155e 0x1c079800f031a))) (q (q (w 0x494534819280cb 0x3c02f8085027e 0x8d44ec406580ca 0x3cc032800f031a) (w 0x22e557800680cb 0x1dd2055c13301c9 0x17143df8891126e 0x43c10380a5014e)) (q (w 0x1bdc04587050072 0x21403c81bb04ae 0x3c02f80070e22 0x44c272403980ca) (w 0x2bf40cf80248117 0x2ae13380aa814f 0x3ce01d804307f1 0x29c0558a79021d)))) (q (q (q (w 0x19403c8039000e 0x6ec0c18257001e 0x1f14056403980ca 0x29e12b821d0386) (w 0xaec0d0859b07a5 0x169c13381df0156 0x3c0fb80b3000e 0x12a01cc03900ca)) (q (w 0x12e00385a704fa 0x6ec557825700ed 0xe40258207001e 0x2ac2025c00700ca) (w 0x19ec26186f901e6 0x1c01c80651346 0x54203bc00f00be 0x66c07281c1014e))) (q (q (w 0x19403b817f033e 0x3c02f80850096 0x94003803905ba 0x1e44ec40398096) (w 0x309a007c00f0072 0xa8201ccbcd1952 0xe4258813f02f2 0x1f4201cc007001e)) (q (w 0x3fc17282c31242 0x2a0412f81ed01ca 0x4dc011834d03fe 0x156c5e681c708c6) (w 0x3c01c81c70542 0x119c381400f800e 0xe61f480210c8a 0x30742bc898f0915))))) (q (q (q (q (w 0x16640bd8207098e 0x394097816704ae 0x1c0078137087a 0x1cda025c13f0962) (w 0x1a4c267849516aa 0x266c2c0406586fe 0x165c00b870500ca 0x4bc0b381e703da)) (q (w 0x3c258843d01ca 0x4fc0258137000e 0xfec0318218802f 0x842db8a230c72) (w 0x19609f81250326 0x1de2db80630c71 0x64c01080650082 0x1bdc0258017115e))) (q (q (w 0x4bc09285970416 0x4fc258843d01ca 0x5e09b8007001e 0x3942cb820b04fd) (w 0x1c09f84b1087a 0x5c0078599026e 0x4c2025c085002f 0x192020c7050082)) (q (w 0x1bdc4578041155e 0x52c02f804b00f2 0x3c00380170b2e 0x3c2cc85970836) (w 0x1061038092802f 0x172c3978a570e9d 0x160410783e913aa 0x119423484c1078e)))) (q (q (q (w 0xa0c07d80e5043a 0x1c1402088bd004a 0x10d44a28b0d0d86 0x165c01e804504ae) (w 0x15c151816d02aa 0x9600b8007001e 0x394020c18902a9 0x324a025c2e307ca)) (q (w 0x193431186670556 0x16041fd833f0caa 0x6bc28982c50d62 0x2bf4164835d02fe) (w 0x8740ef83e509c2 0xbb42cb820704ae 0x1b82032c599049a 0x1d6c3ab874f0902))) (q (q (w 0x13141bf861b0d26 0x1cd433786dc8127 0x29e5ee87370e76 0x12c428e821d02a9) (w 0x12c38280650157 0x9400b8007001e 0x1960f88a568097 0x1d541cb80630849)) (q (w 0x1884165406580ca 0x2f7439787370556 0x268c38280e700ca 0x95c58788af12c6) (w 0x69c022803d040e 0x93c12685970dee 0x5c003800f0b32 0xac2056c04b004a)))))))) (q (q (q (q (q (q (q (w 0x29dc55688af07f6 0x29a079c007001e 0x1c1410385990126 0x2b42cb800f01e6) (w 0xa8c012800f0096 0xbc4072404b802e 0xe0405d409385da 0x1c04980aa815b)) (q (w 0x24e0258025002e 0xfe4382806503e5 0x22bc4d180e715e2 0xf42cb86f7161e) (w 0x93c12681a7008a 0x5c00785990506 0x196049804b004a 0x29419381771149))) (q (q (w 0xfa42e5825719ae 0x7cc457837f0d7e 0x5c04981550157 0x96012804b00ca) (w 0xa8c0128597001d 0x12e03c8025802e 0x12c55781610e09 0x9402f8007010a)) (q (w 0x165c53c81f28097 0x3c012804b010a 0xbb407d80e4804b 0xf42cb8ca71046) (w 0x2d2025c599049e 0x12c428e812700ae 0x165c1404065800e 0x1be2049c00f040e)))) (q (q (q (w 0x8740ad81a7015a 0xfbc262860101ce 0x165c2cc827e815b 0x19404987ab015a) (w 0xac02584b10a3a 0x1c0078017004a 0x1e42cb827e8097 0x3c01280658b32)) (q (w 0x94032804a8127 0x24c1514025801e 0x35a00bc025002e 0x158c10982570b32) (w 0x81c38282570b32 0xb7400783e505c6 0xe2012c007002e 0xacc01280670b2e))) (q (q (w 0xf94164801705ba 0x1c007813701ca 0xfa408580f6804b 0x6ca01cc0a70cba) (w 0x29a012c017004a 0xb8c10380851562 0xb7402f85990b2e 0x1c00783e5002e)) (q (w 0xe40cf81228097 0x15d41fa870505ca 0x10c0f28085105e 0xb742cc85970076) (w 0xf940a5818d024a 0x12c00380fd001e 0x9409b80e5002e 0x12e0c482348073))))) (q (q (q (q (w 0x165c0428101014d 0x2abc00b82dd0b32 0x941038007001e 0x21405581ba80cb) (w 0xb74007859700f2 0x19401c8025000e 0x128421e4025802e 0x12c09280e509de)) (q (w 0x1a2c03c80070366 0x276438685070b2a 0x5c16e800f004a 0x1fd43844025800e) (w 0x8403b82268073 0x22bc01c8213040e 0x158c01a83af0e0a 0x151c16e85990b2e))) (q (q (w 0x1bdc0df82570546 0x3c01280e10206 0x1ca010c007002e 0xd62ca87c50d16) (w 0x942a380430041 0x166420d8017001e 0x2c3a00bc00f0b2e 0x36c127824d03de)) (q (w 0x12c401888368043 0x9240b489a30042 0x1c0078bcd0372 0xec148400f802e) (w 0x3e0038017001e 0x32b44ad40178482 0x1c4463c80670656 0xa3c2cd870911be)))) (q (q (q (w 0x1c09f8137012a 0x5c00782c70e0a 0x150c4be401780ae 0x167416c87d10e1a) (w 0xacc12b813f002e 0x1c0078137012a 0x237c55082a48043 0x95c010896513ba)) (q (w 0x4dc04a828f0566 0x3c1638705000e 0x206c09e4021802e 0x2c40738497022a) (w 0x69c022803d1346 0x93c37e825702ba 0xb4402087110376 0x5c010859d058e))) (q (q (w 0x302012c007001e 0x5c012837f0c32 0x1c9c22d40258042 0xf43888257049e) (w 0x2cc14780b102aa 0xb1c1688041004a 0x3c0038021002e 0x1ca010c0210366)) (q (w 0x1f4405840258e1e 0x186434580250166 0x14ec250837f0b2a 0x95c0f38125051e) (w 0xb740e081bf0546 0x8407080e3012a 0x5e0078007002e 0x5a010c07f001d)))))) (q (q (q (q (q (w 0x166400bc00f00fe 0x19141a98784804b 0x12445cf83e90b6e 0x165c0228307051e) (w 0x6ec12782ed1162 0xb1c168813711be 0x14844948ab68063 0xa3c2488a3f032a)) (q (w 0xdfc34983e91082 0xc42cb8127011e 0x84012801711be 0x3c16382d1026e) (w 0x6240094031800e 0x94147803102aa 0x1c16881370042 0x3a009c00f058e))) (q (q (w 0xd541c1402591be 0xfa42ca86450d16 0xb240128491024a 0x10f41f2828f0942) (w 0xb7400b859701ca 0x4dc00780070026 0xc6147800e804b 0x1afc03981950101)) (q (w 0xc42ca868b06fe 0xd414789dc8063 0x40c46f82570062 0x3840e281bf0942) (w 0x16642cb8125004a 0x1c00982dd002e 0x1fc00981b3001e 0x237c5074013801e)))) (q (q (q (w 0x3c163802100de 0x160c0038013179a 0x1e003800f0026 0x3e3888bb50c21) (w 0x4e0b381750281 0x2104088827102e5 0x41c2ca885b07d2 0x22bc3088710802f)) (q (w 0x53412b837f0d7e 0x2a3c09d814d12ca 0xbec2114021895e 0xf1c3838307181a) (w 0x33d4008843b13d6 0xfa432f84af01aa 0x1c1a008c167006e 0x4437b86f9068a))) (q (q (w 0x2a3c010859b0e12 0x3c37b4011895e 0x95c1bf86bf029a 0x1c1c1388a62801f) (w 0x26405986f90e12 0x165442d83e91082 0x23141388aa48043 0x846148173004b)) (q (w 0x165442d83e91082 0x3c0b380370b36 0x4ec547801102ca 0x28a2007c125095e) (w 0xdfc35f80cd173e 0x262008c70d01ba 0xd14083402181aa 0x166c37b81110022))))) (q (q (q (q (w 0x4c02280370042 0x5040ab8159024a 0x3341e980168027 0x66400840218e1a) (w 0x166c0108c29002e 0x1c00780c90026 0x16640038029024a 0x3c25781bc801f)) (q (w 0xdfc35f846e8023 0x6c421d846e8027 0x95c0cc837f0d7e 0x22bc0094017800e) (w 0x6ec00b825712ca 0x3c0ee801104b2 0x100c0298470801f 0x46382877f0e9e))) (q (q (w 0x292009c09d0e01 0x24bc380401781da 0x5c2454021800e 0x1c18f870a802f) (w 0x3e00787010dfa 0xa60d3812502d9 0x5a018c59708f9 0x8b200bc3e90b96)) (q (w 0x1c00782a3024a 0x2d7c09a400f8dfa 0x29e400740358016 0xe441f340378df2) (w 0x10621680068077 0x5c40b981470069 0x5dc07a8070806b 0xfa432285cb0d56)))) (q (q (q (w 0x294245804f0092 0x295c38283e90b96 0x1be438183e90b96 0x14d40fa80348087) (w 0x1044b184a1071e 0x14c02780a50e0a 0x172c2f786a5009a 0xfa426280970916)) (q (w 0x2c4201ac4e7000e 0x10c01a84b10082 0xd637e86f9006e 0xba01bc22b1929) (w 0xdfc504880d0d26 0x2472020c789005f 0x1be40038035047e 0x10e11f8006806b))) (q (q (w 0x12e00381790485 0x174c00682d500e1 0x1ddc043836b16b2 0x3620c83ef04fe) (w 0x25bc1f486450b2e 0xd41f78053000e 0xeec53d852c809f 0x16b433b84a50a5e)) (q (w 0x1a9450282d50b56 0x25c1cb894700d2 0x1dc4027877512de 0x139c01a83ef00a6) (w 0x2c0778070809f 0x14c0548a8b02e2 0x13142f783e90b96 0x62c05b841907de))))))) (q (q (q (q (q (q (w 0xd42cc84b3009e 0xabc28f400b800e 0x16ac26585e5099e 0x281407380ef0592) (w 0xe5c545817100d2 0x172c02983ed0152 0x1a4c26285ef07d2 0x2c2cb83ef06fe)) (q (w 0x1bf42cc804f0316 0x139c00384b3006a 0x1dc400680a88017 0x361f486450b96) (w 0x39c51684f70405 0x69c15681fd14a6 0x1f4143811f029a 0x2a2027c6fd0166))) (q (q (w 0x13c37b87110112 0x172c30086bf0e02 0x14c1f484c506fe 0x2c01a83ef0dfa) (w 0xac0088776809f 0xfbc42f871e8023 0x5fc107821e80af 0x69c54585a10af6)) (q (w 0x17c08c825b024a 0xfa42e580530152 0x2f41f780970d4a 0xffc27189ca80cb) (w 0x19e2a28a9500d2 0x1e9c3c287971066 0x1ec008805700ca 0x197c32986fd00a6)))) (q (q (q (w 0xac1f7809707d2 0x28141b289ca8023 0xffc1cb80690a5a 0x1dfc23887750152) (w 0xfa42e580530ee2 0x46008859b012e 0xfbc37e802b009e 0x13e0058007006a)) (q (w 0x62c02bc2db139d 0x2fc14d86fd10ea 0x1961f784c50c02 0x1140b684f70855) (w 0xe3c1238a050592 0x1f403282bd08ae 0xfbc37e80530dee 0x13c05b800b000e))) (q (q (w 0x19c1f64065806a 0xac1ac807b0572 0x14c04b81f90536 0x15a033c3ef0dfa) (w 0x1c3cf818b042e 0x15e262860107de 0x108c1a9843b146d 0x281417782d51506)) (q (w 0x2a402f8057072e 0x197c32285cb0166 0x25c0fc83fb07d2 0x162a037c3ef00a6) (w 0xffc0d580e915a2 0x168456384e30ade 0x2d6c19d87830f1a 0x7e4033806f13ce))))) (q (q (q (q (w 0xdfc04b86010d5e 0x13c14d8065098a 0xfbc37e80530016 0x2e00384b3006a) (w 0xfba027c00704c6 0xd400585990186 0xac0278011009e 0x1c01a83ef0dfa)) (q (w 0xae436f83ec8023 0xa6c1f780310b2e 0x138c2c54031806a 0x1bc5ad87831956) (w 0x85c2a28ac701d2 0x13c0188067090e 0x131430080110536 0xfbc37e80070016))) (q (q (w 0x3a005c4b3006a 0x2e01a800b051a 0xc1c1ed8565086d 0x1f45ff8b590ba6) (w 0x1dc4006827f0eee 0x361f783e90c8a 0x872008cc9b0069 0xd5c0b382c9103e)) (q (w 0x91c2fd8307034e 0xaf422b877f071e 0x34008859700fa 0xfa404b86450d4a) (w 0x36c00380350ee2 0xdc2ce400d8016 0x62c545812504a6 0x2ba008c0db04fe)))) (q (q (q (w 0x127c63384b109ee 0xd5c1a982c906c2 0x280a018c3070166 0x2d6c19d8a8b0052) (w 0x91c1f486450062 0x165c15e8457071e 0x3409680110f5e 0x1c00580db006a)) (q (w 0x4648e800a801b 0xd4005859718dd 0xc63d780348053 0xfbc38386df0e19) (w 0x4940b18150806f 0x34c54584a1034e 0x15140c584bb006e 0xa41f787110e0e))) (q (q (w 0xd4003800d0022 0xc1c02e400d8e06 0x9fc15c807d15a6 0x4606d83ef029e) (w 0xa601a8c9b0015 0x4401483b70579 0x1c006800b006a 0x1c2c3b187068023)) (q (w 0x194c388800300a2 0x31bc2cb83ef07d2 0xd4005800d0022 0x106c01a40038e06) (w 0x91c19181988017 0x1c01882bd08ae 0x25ba006c00b0006 0xdfc3d386bf0112)))))) (q (q (q (q (q (w 0x1bf402986f70172 0x166401a83ef01b6 0x8bc01a4011801a 0x28b426b82ba8053) (w 0x294c01484b1020a 0xa1c08f814d055a 0x2cc003801100fa 0x166c0068003006a)) (q (w 0x14943d04011801a 0x1bdc05c8aa50f4e 0x1ad406d870d0b32 0x2a3c03e859b012e) (w 0x36c00884af001e 0xc01a8007001a 0x4ec0c4815a801b 0x1bdc03189988023))) (q (q (w 0xa61f7871f115e 0x39c15d808b0995 0x1a7c2d081fd041e 0x2cc12d82ad034e) (w 0x18040a680db0dfa 0x1bf40298b17098a 0x1ec16483ef01b6 0xac2cc802901b6)) (q (w 0xa60058035001a 0xde3ba819100ad 0x13dc5458c6306bd 0x14d40d3816d024a) (w 0x12c404b86a50942 0xb244b7805f0856 0x1c01b8397140a 0x341f786fd00a6)))) (q (q (q (w 0xc401a80030b2e 0x7a442b40378052 0xd41f780030592 0x14d40d3881e809f) (w 0x1332028c4a101ca 0x4e40278051179e 0x25c35282210312 0xc401b8707072e)) (q (w 0xd41f7800d0052 0xa201bc03100f2 0x3a014c0370b36 0xfbc01486fd0726) (w 0x1a3c3b94037806a 0x2a2c050843b0316 0x27b418389a10846 0xac0598387133a))) (q (q (w 0xfa432f8653095e 0x2f82027c3ef072e 0x50c2c784450436 0x120c37286f50de6) (w 0xc04084804f0692 0x88409280e504ae 0x1e4105816d0022 0x1abc349862302f2)) (q (w 0x13142f7837f0d7e 0x46003870707de 0xd7a027c33d093d 0x251c05089a1060e) (w 0x215c164804f07f6 0xfa432f80b3070e 0x1c1c0088c8707de 0x2c2cb8031006e))))) (q (q (q (q (w 0x3401a80290006 0x3c02f817c8007 0xd4014800301b6 0x49454540038df2) (w 0x3601380068017 0x59a007c20f1015 0x552008c2a70446 0x62c40682570016)) (q (w 0x2d2a005c0070e02 0x210440685a51706 0x1d4457808f07d2 0xc601787a28053) (w 0x2a01ac8f70ded 0x1a005c00300fe 0xc38080378136 0x2e036800a80a3))) (q (q (w 0xa52008c18b0021 0x992029c7051726 0xf41214057818e 0xb4c01d405d800e) (w 0x18e03f80028077 0xc00680cf03d5 0x2408b8032801b 0x69416182e5071a)) (q (w 0x65c072801908d2 0xf409989451036 0x33c05881d9007e 0x14c0138241035a) (w 0x1c00180db001a 0x1c22004c00b0b32 0x2c401f8b9f030e 0xb9a00cc241019e)))) (q (q (q (w 0xc12080190196 0x1c00580db0e0a 0x26005800d0012 0x2e7a006c00d0015) (w 0xe5c49a82410332 0x1c1438687850f2e 0x1c00182630016 0x341f482630636)) (q (w 0xc03f80070012 0x362cc80528013 0x258c15a804502cd 0xce19182ea8033) (w 0x2a2c52885eb1885 0x6f41f481251082 0x7400c84af0066 0x1c120805903d6))) (q (q (w 0xc004800b01b6 0x11602e81d28033 0x310c2db851b1975 0x294401281710b0e) (w 0x13142f783e91082 0x21b445780970d6a 0x1c342168045003a 0xc00380190962)) (q (w 0x18c004800b01b6 0x75415a82028033 0x22bc15840458646 0x132418c888280a7) (w 0x1c1c5748397137a 0x197c2db83fd06e6 0x14c36c870907d2 0x22bc2738705069a))))))))) (q (q (q (q (q (q (q (w 0x2400e8019008a 0x116001800b0482 0x12cc2cc80f90561 0x199c52486d880a7) (w 0xc1c0298c7106fe 0x9040cc826d173e 0x1c2f38689003a 0xc0058009008a)) (q (w 0x2400e8038808b 0x199a004c0450006 0x1c145c984170236 0x1d445787090b32) (w 0x64004805f0106 0x1c42004c00b0006 0x95c5cf85990da6 0x2c412081d9007e))) (q (q (w 0x24059800b0006 0x20c06d800c8033 0x2c00480190056 0x1c02004c0070006) (w 0x344058803d0022 0x9c00180070012 0x4f43bf400b800e 0x76412b859700ae)) (q (w 0x2c00480d10162 0x2e00380270006 0x2400180d11581 0x1c0058027001b) (w 0x95c2cb80d88017 0x2c00480030472 0x3428a87008023 0x2c11c82570022)))) (q (q (q (w 0x2e0048003000e 0x8a2006c5970011 0x1c00687010692 0x144001800b003a) (w 0x262cd80088017 0x1c0b681250025 0x2c05980b1007a 0xc03f80030012)) (q (w 0x2625582768007 0x9ca005c18b0919 0x8cc052804d00be 0x2a006c003000e) (w 0xb4144400b9902 0x4940a481d1115a 0x8cc17484890b92 0x1c0c584b30006))) (q (q (w 0x1be400387010016 0x106c00180091902 0x2c38040118ac6 0x1c00880910836) (w 0x2e00180090df2 0x16bc008c9d3000d 0x4e37c80070e02 0x660018abb01d5)) (q (w 0x320400585970026 0x1c2a005c0030012 0x1bf40038013802e 0x2c20d86f909ce) (w 0x1c01d870a802f 0x9e35a864f0bfa 0x8cc2e386fd069e 0x2c3818a2f000e))))) (q (q (q (q (w 0x17fa016c6f9002e 0x244388870b05a6 0x1bf43818c810b2e 0x5c016802b07de) (w 0x19b2005c0070016 0x71c25588490412 0x49417040178006 0x37c073828502e6)) (q (w 0x6740ff800101c2 0x186400780070006 0x342e485c310b6 0x5c38086f9000e) (w 0x27400340018016 0x1c0400182e1024a 0x600580010f5e 0x2e64080110e05))) (q (q (w 0x1be4380841b0085 0x2e0058015001b 0x19dc4e584a70301 0x2b74589806906ae) (w 0x1c1c0778527061e 0x18043448231158e 0x28cc4b786450ca6 0x1c341f484c5160e)) (q (w 0x1c0c64085970122 0xfbc3d786fd190e 0x4001800b0056 0x2e37c800d000e) (w 0x4b438683df0e0d 0x8c0038a6907de 0x2c025805f0006 0x219a000c6f90002)))) (q (q (q (w 0x20c023400b8006 0x4005841e801b 0x2e00080590006 0x1c04036880d000d) (w 0x514000827504ae 0x13843a3400f8006 0x4ec32d80e50582 0x12ac11b84ab038a)) (q (w 0x24a4013866a805b 0x1c24036836b01ee 0x3dc3fc870a804f 0x2c4059870906d6) (w 0x1c0c58027009a 0xa2013c7010002 0xb4381802700da 0xc0058705001e))) (q (q (w 0x24ba005c0070002 0x2c38080070056 0x1c24036805a805b 0x24401680399726) (w 0x2e00387010016 0x1c1a016c0830b25 0x1c0c015836b06da 0x2c000802d0e12)) (q (w 0xdac0a9402d8006 0x62c018403b8316 0xc401d80408063 0xa401340318316) (w 0x1b401884b3001e 0x1c0400585630002 0x3e0168705000e 0x3c3c2806b0f11)))))) (q (q (q (q (q (w 0x1c04001806d0dfa 0xe2005c00b000e 0x1c0058091005a 0x3c402a400b8e02) (w 0x3e4ea870b04d2 0x1c0c38583dd0db1 0x540054027800e 0xa62cb800a802b)) (q (w 0xc016c4ab053d 0xe649082788063 0x6c01380d104aa 0xc00687050106) (w 0x400580290062 0x202c3de8bae804f 0x1c0c388870b09a2 0x3ac00a8705000e))) (q (q (w 0x2c3808003004e 0xe200ac0290122 0xc04182550036 0x1fc058401b8166) (w 0x3c430081fb009a 0x6c075870b098a 0xc00380150166 0xa4048800b0002)) (q (w 0x1c13180158dfa 0x227424e81d88037 0x82013c2570b4a 0x23401340318052) (w 0x95c11c87070dee 0xfa430c865f0e92 0x401880b306fe 0x1c00a800b0e02)))) (q (q (q (w 0x2e01480910036 0x71c003807f0485 0xdc00040158006 0x6da00dc00b0e02) (w 0x2cc00a8007002e 0x6000800b0036 0xba005c4ab151d 0x163200ac70d0316)) (q (w 0x5e024870b01da 0x6e38080430df1 0x13ea00bc0170e0d 0xb7c56f40278006) (w 0x9c228849f009e 0x1ebc1f780b30032 0x24464383870dfa 0xd34011841b0b2e))) (q (q (w 0x6600d80030002 0x1c2c0788b0b158d 0x1bf41f780070032 0x6c20d85970122) (w 0xc000834d0046 0x143444240198df2 0x184504880d111e 0x1c00587090e0e)) (q (w 0x5400187050966 0x165c2b184b30e02 0x6437e800711e2 0xc000834d0046) (w 0xd3401180208017 0x2e000800b0006 0x275a00ac003013d 0x199c2f7801d004a))))) (q (q (q (q (w 0xd34011837f098a 0x5400580070006 0x165c38080010032 0x8604182448037) (w 0x6c013c003000e 0x7243f5401b8032 0x165c01283490a2a 0x8c01a8075003a)) (q (w 0x199c30c8003069a 0x64380801b06fe 0x6e00580070002 0x6c048800f000d) (w 0x41a680230016 0x8c37e87010006 0x2e0018001069a 0x74393400f821a))) (q (q (w 0x62c4e78257047a 0x2c38080b3000e 0x8c00780910032 0x60008003069a) (w 0x2e4c38182990e11 0x242cd800b9902 0xc00385990df2 0x1c0a004c00101b6)) (q (w 0xea437c80490cfe 0x4c167400f8006 0x2427380db001e 0x36c37e8001000e) (w 0x406d812b0002 0x1c1a004c0010b36 0xfec0518a410736 0x1c00183d1000a)))) (q (q (q (w 0x1664000400586d6 0x1c242838004801f 0x1c005870d0966 0x4007800901b6) (w 0x28bc00840058e06 0x14381800101b6 0x2b9c0e640058df2 0x6a438887090e0e)) (q (w 0xdfc24586671362 0x406d84ad0006 0x1bf400080db0a6e 0x36c00780050012) (w 0x1637c87030002 0x2600185990059 0x122c383883d1361 0xdfc3338709144a))) (q (q (w 0x166c25980f901b6 0xc00280010b32 0x223c3cc400b8df2 0x29f2008c0f90f42) (w 0x1c01984c5002e 0x4e273800b000a 0x4c00080db0201 0x6a46408a7c8027)) (q (w 0x4c26284ad0006 0x4e00080db0016 0x223c03484090189 0x1c1c38887090b1a) (w 0x440788a7d1362 0x25c26286b50026 0x3c002834d000e 0x14dc00080db0016))))))) (q (q (q (q (w 0x1bf437c800101b6 0x2c2002c00101b6 0x123a005c04d019e 0x1c24001800504c2) (w 0xc120800d115e 0x27f2006c0050002 0x1c1412080cb0016 0x5400280830002)) (q (w 0x2c457848e8017 0x3c0068b930e12 0x2e00080050482 0x1c242478021115d) (w 0x2c007800d1726 0xc0028241000e 0x166c00040058002 0x42cd80048017))) (q (q (w 0x69400f821e800b 0x9740d381c101ca 0x1c2c4d58708801b 0x36c37e83ef0012) (w 0x1400085990e22 0x16640d1800d0013 0x1c1e9894b029a 0xac64086fd0006)) (q (w 0x166c00080db000a 0x2c00440038002 0x1c0138002800f 0x5ac00e8b24800f) (w 0x90445785990e12 0x14003802b0006 0xb0002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h12 h55 h56 h59 h61 h71 h73 h76 h95 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := (R u71 Z300 71)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2546947 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1375,Z2228,Z3579⟩,⟨(R u73 Z657 73),(R Z1549 u126 126),Z2446,Z3792⟩,⟨Z961,(R u98 Z1836 98),(R Z2751 u125 125),(R (R Z3925 u12 12) u76 76)⟩,⟨Z1184,Z2041,(R Z3121 u123 123),Z4103⟩⟩,⟨⟨(R u71 Z346 71),(R Z1418 u12 12),Z2285,Z3618⟩,⟨Z725,Z1618,Z2488,Z3833⟩,⟨(R u82 Z1012 82),Z1886,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3952⟩,⟨Z1216,(R u73 Z2094 73),Z3318,Z4135⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1471 u61 61),(R u62 Z2332 62),Z3683⟩,⟨Z791,(R u98 Z1735 98),Z2624,Z3874⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R u73 Z1271 73),(R u98 Z2145 98),Z3456,(R u73 Z1271 73)⟩⟩,⟨⟨Z621,(R u62 Z1507 62),(R Z2376 u126 126),Z3745⟩,⟨(R u82 Z907 82),Z1780,Z2682,Z3901⟩,⟨(R u82 Z1119 82),Z2011,(R (R Z3017 u114 114) u126 126),Z4053⟩,⟨(R u82 Z1328 82),(R Z2191 u59 59),Z3517,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z1390 u95 95) u123 123),Z2240,Z3587⟩,⟨Z674,(R u63 Z1560 63),(R Z2456 u64 64),Z3803⟩,⟨Z970,Z1854,(R u56 Z2756 56),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1190,Z2052,(R u62 Z3197 62),Z4109⟩⟩,⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z1427,(R Z2302 u61 61),Z3633⟩,⟨(R Z750 u7 7),(R Z1629 u64 64),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3848⟩,⟨Z1032,(R (R Z1903 u69 69) u97 97),Z2921,Z3959⟩,⟨Z1236,Z2102,Z3324,Z4153⟩⟩,⟨⟨(R u73 Z491 73),Z1490,(R u62 Z2339 62),Z3691⟩,⟨Z805,Z1746,(R Z2643 u119 119),Z3879⟩,⟨(R u18 Z1081 18),(R u98 Z1950 98),Z2969,Z4031⟩,⟨(R u73 Z1280 73),(R u98 Z2157 98),Z3464,(R u73 Z1280 73)⟩⟩,⟨⟨Z633,(R u62 Z1515 62),(R Z2381 u126 126),Z3759⟩,⟨Z922,(R (R Z1796 u67 67) u97 97),Z2710,Z3907⟩,⟨Z1129,(R u56 Z2017 56),Z3087,Z4059⟩,⟨(R u82 Z1334 82),Z2198,Z3536,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨Z288,Z1395,Z2254,Z3596⟩,⟨Z695,(R u63 Z1568 63),(R Z2461 u64 64),Z3823⟩,⟨(R u18 Z985 18),Z1867,Z2789,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u56 Z1200 56),Z2065,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4115⟩⟩,⟨⟨(R u71 Z388 71),(R Z1445 u76 76),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨(R (R Z773 u95 95) u111 111),Z1644,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3859⟩,⟨(R Z1044 u17 17),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3969⟩,⟨(R (R Z1256 u9 9) u17 17),Z2117,Z3331,Z4160⟩⟩,⟨⟨Z530,(R (R Z1497 u95 95) u125 125),Z2351,Z3721⟩,⟨Z812,Z1754,(R u56 Z2652 56),Z3883⟩,⟨(R u18 Z1089 18),(R Z1980 u7 7),(R u62 Z2978 62),Z4038⟩,⟨(R u18 Z1299 18),Z2170,Z3489,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z643 u9 9),Z1521,(R u63 Z2392 63),Z3763⟩,⟨Z935,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R (R Z1154 u7 7) u55 55),(R u56 Z2025 56),(R (R Z3094 u59 59) u64 64),Z4067⟩,⟨Z1343,(R (R Z2217 u111 111) u123 123),Z3546,Z1343⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1403,Z2276,Z3614⟩,⟨Z718,(R u63 Z1573 63),(R u128 Z2478 128),Z3829⟩,⟨(R u82 Z1000 82),(R Z1875 u33 33),(R u56 Z2875 56),Z3946⟩,⟨Z1210,(R (R Z2086 u9 9) u33 33),(R u128 (R u127 Z3297 127) 128),Z4127⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1455,(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨Z781,(R u128 Z1651 128),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨Z1053,(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3975⟩,⟨(R u73 Z1264 73),(R u34 Z2128 34),Z3339,(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 Z551 73),Z1501,Z2362,Z3733⟩,⟨(R Z829 u76 76),(R Z1768 u33 33),(R u56 Z2664 56),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u82 Z1108 82),(R u71 Z1988 71),Z3007,Z4044⟩,⟨(R u82 Z1316 82),Z2177,Z3496,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 Z650 73),Z1532,(R u63 Z2399 63),Z3774⟩,⟨(R Z941 u17 17),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),(R (R Z3919 u12 12) u76 76)⟩,⟨(R u71 Z1161 71),Z2029,(R u128 Z3114 128),Z4073⟩,⟨(R Z1364 u59 59),(R (R Z2222 u111 111) u123 123),Z3572,(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1381,Z2229,Z3582⟩,⟨Z660,(R Z1550 u126 126),Z2448,Z3799⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),(R (R Z3928 u12 12) u76 76)⟩,⟨(R u56 Z1186 56),Z2042,(R u62 Z3194 62),Z4104⟩⟩,⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z1421,(R Z2297 u61 61),Z3619⟩,⟨Z747,Z1620,Z2499,Z3835⟩,⟨Z1021,Z1892,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3955⟩,⟨Z1222,Z2096,Z3319,Z4136⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1473 u61 61),Z2333,Z3684⟩,⟨Z792,(R u98 Z1736 98),Z2636,Z3875⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z1942 98),Z2965,Z4019⟩,⟨(R u73 Z1273 73),(R u98 Z2148 98),Z3460,(R u73 Z1273 73)⟩⟩,⟨⟨Z622,(R u62 Z1509 62),(R Z2378 u126 126),Z3749⟩,⟨(R u82 Z910 82),Z1789,(R (R Z2696 u114 114) u120 120),Z3902⟩,⟨(R u82 Z1120 82),Z2013,Z3071,Z4054⟩,⟨(R u82 Z1329 82),(R Z2193 u59 59),Z3521,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1392 u95 95) u123 123),(R Z2247 u12 12),Z3589⟩,⟨Z675,(R u63 Z1562 63),(R Z2458 u64 64),Z3806⟩,⟨(R u18 Z971 18),Z1855,(R u62 Z2762 62),(R (R Z3934 u12 12) u76 76)⟩,⟨(R u56 Z1191 56),Z2055,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4111⟩⟩,⟨⟨Z353,Z1429,Z2307,Z3635⟩,⟨Z751,(R Z1630 u64 64),Z2525,Z3849⟩,⟨Z1037,(R (R Z1904 u69 69) u97 97),Z2922,Z3964⟩,⟨Z1239,(R u73 Z2103 73),Z3325,Z4155⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z1494 u95 95),(R u62 Z2341 62),Z3706⟩,⟨Z806,Z1751,(R (R Z2645 u119 119) u123 123),Z3880⟩,⟨(R u18 Z1083 18),Z1955,(R u62 Z2971 62),Z4032⟩,⟨Z1288,(R u98 Z2158 98),Z3465,Z1288⟩⟩,⟨⟨Z634,(R u62 Z1516 62),(R u63 Z2385 63),Z3760⟩,⟨Z924,Z1799,Z2719,Z3908⟩,⟨Z1130,(R u56 Z2019 56),Z3091,Z4060⟩,⟨Z1337,Z2200,Z3540,Z1337⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z1398,Z2255,Z3601⟩,⟨Z707,(R u63 Z1569 63),(R u128 Z2473 128),Z3826⟩,⟨(R u82 Z997 82),Z1868,(R (R (R Z2805 u114 114) u120 120) u126 126),Z3940⟩,⟨(R u56 Z1201 56),Z2067,(R u63 Z3246 63),Z4119⟩⟩,⟨⟨Z405,(R Z1446 u76 76),(R Z2324 u111 111),Z3644⟩,⟨Z777,(R u128 Z1645 128),Z2594,Z3860⟩,⟨(R Z1046 u17 17),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z3970⟩,⟨(R (R Z1259 u9 9) u17 17),(R u34 Z2119 34),Z3333,Z4165⟩⟩,⟨⟨Z531,(R Z1498 u125 125),Z2356,Z3722⟩,⟨Z813,Z1763,(R u56 Z2653 56),Z3884⟩,⟨(R u18 Z1094 18),(R (R Z1982 u7 7) u55 55),(R Z2989 u50 50),Z4039⟩,⟨(R u18 Z1302 18),Z2171,Z3491,(R u18 Z1302 18)⟩⟩,⟨⟨(R u73 Z645 73),Z1527,(R u63 Z2394 63),Z3764⟩,⟨Z936,(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨(R (R Z1155 u7 7) u55 55),Z2026,(R (R Z3096 u59 59) u64 64),Z4068⟩,⟨Z1344,(R Z2218 u111 111),Z3553,Z1344⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),Z1407,Z2277,Z3615⟩,⟨Z719,Z1606,(R u128 Z2480 128),Z3830⟩,⟨(R u82 Z1007 82),(R Z1877 u33 33),(R u56 Z2878 56),Z3949⟩,⟨Z1211,(R (R Z2089 u9 9) u33 33),(R u128 (R u127 Z3300 127) 128),Z4128⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1464,Z2329,Z3670⟩,⟨Z785,(R Z1653 u95 95),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z1058,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3976⟩,⟨Z1265,(R u34 Z2131 34),Z3341,Z1265⟩⟩,⟨⟨(R u73 Z554 73),Z1502,Z2364,Z3735⟩,⟨(R u18 Z894 18),(R Z1770 u33 33),(R u56 Z2665 56),Z3896⟩,⟨(R u82 Z1109 82),(R u71 Z1991 71),(R (R Z3012 u114 114) u126 126),Z4045⟩,⟨(R u82 Z1319 82),Z2179,Z3498,(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 Z651 73),Z1534,(R u63 Z2401 63),Z3784⟩,⟨Z948,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u71 Z1167 71),(R u56 Z2031 56),(R u128 Z3115 128),Z4074⟩,⟨(R Z1366 u59 59),Z2223,Z3574,(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z1388 u95 95),Z2231,Z3585⟩,⟨(R u73 Z663 73),(R Z1552 u126 126),Z2450,Z3800⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1841 98),Z2753,(R (R Z3929 u12 12) u76 76)⟩,⟨Z1187,Z2044,(R u62 Z3195 62),Z4105⟩⟩,⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z1424,(R Z2299 u61 61),Z3620⟩,⟨(R Z748 u7 7),Z1623,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3837⟩,⟨Z1023,(R (R Z1900 u69 69) u97 97),Z2912,Z3956⟩,⟨Z1225,(R u73 Z2097 73),Z3321,Z4138⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1478,(R u62 Z2335 62),Z3686⟩,⟨Z793,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨Z1076,(R u98 Z1948 98),(R u62 Z2966 62),Z4024⟩,⟨Z1274,(R u98 Z2151 98),Z3462,Z1274⟩⟩,⟨⟨Z628,(R u62 Z1510 62),(R Z2379 u126 126),Z3756⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1794 u67 67) u97 97),(R (R Z2699 u114 114) u120 120),Z3903⟩,⟨(R u82 Z1121 82),(R u56 Z2014 56),Z3085,Z4055⟩,⟨(R u82 Z1331 82),(R Z2195 u59 59),Z3524,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1393 u95 95) u123 123),Z2250,Z3591⟩,⟨Z687,(R u63 Z1563 63),(R Z2459 u64 64),Z3808⟩,⟨(R u18 Z972 18),Z1860,(R u62 (R u56 Z2767 56) 62),(R (R Z3935 u12 12) u76 76)⟩,⟨(R u56 Z1192 56),(R Z2058 u120 120),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4112⟩⟩,⟨⟨Z373,(R Z1443 u76 76),Z2309,Z3637⟩,⟨(R u71 Z752 71),(R Z1631 u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3854⟩,⟨Z1038,Z1905,Z2932,Z3965⟩,⟨Z1242,(R u73 Z2106 73),Z3327,Z4156⟩⟩,⟨⟨Z512,(R (R Z1495 u95 95) u125 125),(R u62 Z2343 62),Z3716⟩,⟨Z807,Z1752,(R (R Z2646 u119 119) u123 123),Z3881⟩,⟨(R u18 Z1087 18),Z1958,(R u62 Z2972 62),Z4034⟩,⟨(R u18 Z1290 18),(R u98 Z2160 98),Z3467,(R u18 Z1290 18)⟩⟩,⟨⟨Z638,(R u62 Z1519 62),(R u63 Z2388 63),Z3761⟩,⟨Z926,(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨(R Z1151 u55 55),Z2020,(R (R Z3092 u59 59) u64 64),Z4062⟩,⟨Z1341,Z2205,Z3542,Z1341⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z1399,Z2257,Z3602⟩,⟨Z709,(R u63 Z1571 63),(R u128 Z2475 128),Z3827⟩,⟨(R u82 Z998 82),Z1872,(R u56 Z2871 56),Z3944⟩,⟨(R u56 Z1202 56),Z2070,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4122⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1447,(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨Z779,(R u128 Z1648 128),Z2598,Z3861⟩,⟨(R Z1048 u17 17),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3971⟩,⟨(R (R Z1260 u9 9) u17 17),(R u34 Z2122 34),Z3335,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z532,(R (R Z1499 u95 95) u125 125),Z2357,Z3724⟩,⟨Z817,Z1764,(R u56 Z2654 56),Z3885⟩,⟨(R u82 Z1103 82),(R (R Z1983 u7 7) u55 55),Z2994,Z4040⟩,⟨(R u18 Z1303 18),Z2172,Z3493,(R u18 Z1303 18)⟩⟩,⟨⟨Z647,Z1528,(R u63 Z2396 63),Z3765⟩,⟨Z937,(R u34 Z1811 34),Z2736,Z3916⟩,⟨Z1156,(R u56 Z2027 56),(R u128 Z3109 128),Z4069⟩,⟨Z1355,(R (R Z2219 u111 111) u123 123),Z3559,Z1355⟩⟩⟩,⟨⟨⟨(R u71 Z335 71),Z1412,Z2281,Z3616⟩,⟨Z720,Z1608,(R u128 Z2481 128),Z3831⟩,⟨(R u82 Z1009 82),Z1880,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3950⟩,⟨Z1213,Z2091,(R u128 (R (R Z3316 u120 120) u126 126) 128),Z4130⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1469 u61 61),Z2330,Z3680⟩,⟨Z786,(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨Z1064,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3978⟩,⟨(R u73 Z1267 73),(R u34 Z2132 34),Z3445,(R u73 Z1267 73)⟩⟩,⟨⟨Z557,Z1503,Z2368,Z3738⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1777,(R Z2671 u50 50),Z3897⟩,⟨(R u82 Z1113 82),(R u71 Z1997 71),(R (R Z3013 u114 114) u126 126),Z4048⟩,⟨(R u82 Z1323 82),Z2183,Z3500,(R u82 Z1323 82)⟩⟩,⟨⟨Z654,Z1538,(R u63 Z2402 63),Z3787⟩,⟨Z950,(R u98 Z1828 98),(R Z2749 u119 119),(R (R Z3923 u12 12) u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2033,(R u128 Z3116 128),Z4076⟩,⟨(R Z1367 u59 59),Z2224,Z3575,(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z1389 u95 95) u123 123),Z2235,Z3586⟩,⟨Z671,(R u63 Z1557 63),Z2453,Z3801⟩,⟨(R (R Z967 u67 67) u81 81),Z1852,(R u62 (R u56 Z2755 56) 62),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u56 Z1189 56),Z2046,(R u62 Z3196 62),Z4108⟩⟩,⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),Z1425,(R Z2300 u61 61),Z3632⟩,⟨(R Z749 u7 7),(R Z1628 u64 64),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3840⟩,⟨Z1025,(R (R Z1901 u69 69) u97 97),Z2920,Z3958⟩,⟨Z1235,(R u73 Z2100 73),Z3323,Z4139⟩⟩,⟨⟨(R u73 Z455 73),Z1481,(R u62 Z2337 62),Z3688⟩,⟨Z797,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2642 u119 119) u123 123),Z3877⟩,⟨(R u18 Z1077 18),(R u98 Z1949 98),Z2968,Z4025⟩,⟨(R u73 Z1277 73),(R u98 Z2154 98),Z3463,(R u73 Z1277 73)⟩⟩,⟨⟨Z632,(R u62 Z1513 62),(R Z2380 u126 126),Z3758⟩,⟨Z917,(R (R Z1795 u67 67) u97 97),Z2700,Z3906⟩,⟨Z1126,Z2016,Z3086,Z4056⟩,⟨(R u82 Z1332 82),(R Z2196 u59 59),Z3525,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1394,Z2252,Z3595⟩,⟨Z694,(R u63 Z1566 63),(R Z2460 u64 64),Z3809⟩,⟨(R u18 Z981 18),Z1866,(R u62 (R u56 Z2768 56) 62),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u56 Z1197 56),Z2064,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4114⟩⟩,⟨⟨(R u71 Z383 71),(R Z1444 u76 76),Z2320,Z3639⟩,⟨(R u71 Z755 71),(R Z1632 u64 64),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3858⟩,⟨Z1043,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3966⟩,⟨Z1248,(R u73 Z2109 73),Z3328,Z4159⟩⟩,⟨⟨Z529,(R (R Z1496 u95 95) u125 125),(R u62 Z2345 62),Z3719⟩,⟨Z811,Z1753,Z2647,Z3882⟩,⟨(R u18 Z1088 18),(R Z1979 u55 55),(R u62 Z2977 62),Z4035⟩,⟨(R u18 Z1297 18),Z2166,Z3488,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z640 u9 9),(R u62 Z1520 62),(R u63 Z2390 63),Z3762⟩,⟨Z934,(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨(R (R Z1153 u7 7) u55 55),(R u56 Z2021 56),(R (R Z3093 u59 59) u64 64),Z4063⟩,⟨Z1342,Z2211,Z3543,Z1342⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1401,(R Z2275 u76 76),Z3613⟩,⟨Z713,(R u63 Z1572 63),(R u128 Z2477 128),Z3828⟩,⟨(R u82 Z999 82),(R Z1874 u33 33),(R u56 Z2872 56),Z3945⟩,⟨Z1203,Z2076,(R u128 (R u127 Z3296 127) 128),Z4124⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1452,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨Z780,(R u128 Z1650 128),(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨Z1051,(R u34 Z1918 34),Z2958,Z3972⟩,⟨Z1262,(R u34 Z2125 34),Z3337,Z1262⟩⟩,⟨⟨(R u73 Z550 73),Z1500,Z2359,Z3726⟩,⟨Z818,Z1765,Z2655,Z3886⟩,⟨(R u82 Z1107 82),(R (R Z1984 u7 7) u55 55),Z2995,Z4041⟩,⟨(R u18 Z1306 18),Z2174,Z3495,(R u18 Z1306 18)⟩⟩,⟨⟨Z648,Z1529,(R u63 Z2398 63),Z3773⟩,⟨(R Z940 u17 17),(R u34 Z1813 34),Z2745,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u71 Z1158 71),(R u56 Z2028 56),(R u128 Z3110 128),Z4070⟩,⟨(R Z1363 u59 59),(R (R Z2221 u111 111) u123 123),Z3561,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u71 Z336 71),(R Z1415 u12 12),Z2283,Z3617⟩,⟨Z724,Z1617,(R Z2483 u111 111),Z3832⟩,⟨(R u82 Z1011 82),Z1881,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3951⟩,⟨Z1214,Z2093,Z3317,Z4131⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1470 u61 61),Z2331,Z3682⟩,⟨Z787,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3873⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1937 98),(R Z2962 u123 123),Z3979⟩,⟨Z1268,(R u34 Z2134 34),Z3447,Z1268⟩⟩,⟨⟨Z618,(R u62 Z1504 62),Z2370,Z3739⟩,⟨(R u82 Z906 82),Z1778,Z2681,Z3900⟩,⟨(R u82 Z1115 82),(R (R Z2005 u111 111) u119 119),(R (R Z3016 u114 114) u126 126),Z4050⟩,⟨(R u82 Z1325 82),Z2185,Z3505,(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 Z656 73),Z1540,Z2435,Z3789⟩,⟨Z952,(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),(R (R Z3924 u12 12) u76 76)⟩,⟨Z1182,Z2039,Z3117,Z4077⟩,⟨Z1369,Z2226,Z3577,Z1369⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
