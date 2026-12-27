import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2574500 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 827459) (lf 155659) (lf 155659)) (lf 7315234859) (lf 113813011087502) (lf 1974497)) (node (lf 7674566190327676371080) (lf 133053390684339) (lf 14564270233) (lf 3260741)) (node (lf 1286173) (lf 9150418326558640242840) (lf 1908965) (lf 119856431841296)) (node (lf 106113677893777) (lf 13893181639) (lf 16174948529) (lf 13825064995))) (node (node (node (lf 10268844169) (lf 13825441870) (lf 10268844169) (lf 10268844169)) (lf 26941189316623) (lf 114912858284177) (lf 3326217)) (node (lf 1237015) (lf 12685058197) (lf 120960977551514) (lf 3440993)) (node (lf 8117414155484147122316) (lf 1548349) (lf 66528037642343) (lf 119856968712216)) (node (lf 1876149) (lf 14564270279) (lf 66528306159669) (lf 126455514972206))) (node (node (node (lf 112711552966797) (lf 136354475212896) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688745) (lf 6241853525) (lf 3227941)) (node (lf 48930482233367) (lf 100617260679318) (lf 123709890977949) (lf 3375473)) (node (lf 18144022470681) (lf 103916399599773) (lf 9150666052578913616040) (lf 113260167282716)) (node (lf 15503646887) (lf 129207314800843) (lf 16712114393) (lf 131953610063926))) (node (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 118761350283414) (lf 3359031)) (node (lf 1269787) (lf 101717107974297) (lf 15101305041) (lf 3162491)) (node (lf 35736342700049) (lf 12953460897) (lf 110016824868412175078228012) (lf 113260301500446)) (node (lf 15637881001) (lf 15906513101) (lf 876603) (lf 12483264570)))) (node (node (node (node (lf 1237129) (lf 16241279043) (lf 1237129) (lf 1237129)) (lf 11879686315) (lf 53331750412361) (lf 3162371)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 136903761928345) (lf 3162443)) (node (lf 103914654638235) (lf 4094124083) (lf 1612345848116297798) (lf 133050571571216)) (node (lf 8265006124671624773784) (lf 15503794375) (lf 7852679219) (lf 16107044899))) (node (node (node (lf 13490135177) (lf 126458467762266) (lf 13490135177) (lf 13490135177)) (lf 1360112928808026126) (lf 132505178579089) (lf 3490073)) (node (lf 30238650327059) (lf 31339772698647) (lf 53332555817037) (lf 3539297)) (node (lf 1288047087694594070) (lf 68723839311931) (lf 108807456308923179341512744) (lf 126454038577176)) (node (lf 56628003282983) (lf 15638077641) (lf 136905641320661) (lf 136351119769646))) (node (node (node (lf 1171471) (lf 15704342629) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 16443416787) (lf 3162411)) (node (lf 119309428007063) (lf 66524279136309) (lf 123709890863261) (lf 3506545)) (node (lf 18144022437905) (lf 851282596235411612) (lf 130307900334283) (lf 126454307012636)) (node (lf 3825541159) (lf 128657491869899) (lf 16712016057) (lf 105565599039546))) (node (node (node (lf 113811198828687) (lf 136355146301546) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607889) (lf 66526963769429) (lf 3522871)) (node (lf 50029859676187) (lf 136902151184567) (lf 1013430876934635680) (lf 3391869)) (node (lf 88521357631641) (lf 811075) (lf 1080994218402152652) (lf 15369224222)) (node (lf 90068884532266470469812234) (lf 15906480269) (lf 8389566557) (lf 123158187999296)))) (node (node (node (node (lf 1368207) (lf 123159127523406) (lf 1368207) (lf 1368207)) (lf 12685025453) (lf 62128917192781) (lf 3293443)) (node (lf 1812127763) (lf 7852236853) (lf 6241869851) (lf 3440975)) (node (lf 121508719730843) (lf 3959775259) (lf 128108608643271) (lf 86871619387416)) (node (lf 417827) (lf 1892551) (lf 134706483716275) (lf 102266258800686))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 8265082710607389065360) (lf 3359007)) (node (lf 12282175639) (lf 1396146124410372118) (lf 68725987057749) (lf 3457383)) (node (lf 88521357615255) (lf 35738221912093) (lf 132506789404841) (lf 136349643374616)) (node (lf 11745435815) (lf 8560262142083443769480) (lf 1117027413064843444) (lf 12214362166))) (node (node (node (lf 43432789794827) (lf 16241279077) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526737) (lf 14564368533) (lf 3359023)) (node (lf 119309428072601) (lf 31339772715033) (lf 995415378645057692) (lf 3309941)) (node (lf 53328528793617) (lf 1441187618913452064) (lf 129758144512202) (lf 136349911810076)) (node (lf 7046832169) (lf 5167996941) (lf 1024115) (lf 123157785346106))) (node (node (node (lf 82209907429036952849072136) (lf 16107143280) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466419) (lf 66526963769369) (lf 3440961)) (node (lf 102815008792731) (lf 106115288703129) (lf 128658297356515) (lf 85771570872336)) (node (lf 88521357598865) (lf 1876169) (lf 1657386792527921232) (lf 133051511095326)) (node (lf 129205167055019) (lf 1504246261309063238) (lf 8389369917) (lf 128655746220096)))) (node (node (node (node (lf 1630375) (lf 128656685744206) (lf 1630375) (lf 1630375)) (lf 15906349229) (lf 132505178595533) (lf 3482023)) (node (lf 99516339658901) (lf 16443154611) (lf 121510733373595) (lf 3359067)) (node (lf 6936696433977169445004) (lf 103366643826858) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 1482921) (lf 4899528713) (lf 134156727763122) (lf 119858445107246))) (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 133605361361107) (lf 3490079)) (node (lf 1302679) (lf 828762948696850582) (lf 68725987057693) (lf 3342697)) (node (lf 87971601793166) (lf 106115557187765) (lf 9150666052579048063176) (lf 100066027552796)) (node (lf 15503532199) (lf 99740291233316286277107722) (lf 1693419988130267192) (lf 12214640694))) (node (node (node (lf 11745239183) (lf 1876092) (lf 11745239183) (lf 11745239183)) (lf 132503030849705) (lf 14161600663) (lf 3506479)) (node (lf 7969822190145161576596) (lf 66524816023605) (lf 1585320401323098144) (lf 3449251)) (node (lf 53328528777241) (lf 12953559217) (lf 129207784521898) (lf 100066161770526)) (node (lf 12416589993) (lf 14832738507) (lf 942187) (lf 128655343566906))) (node (node (lf 114908697043081) (lf 133603213615283) (lf 15101272265) (lf 3547567)) (node (lf 102265185861787) (lf 136901614182553) (lf 860261) (lf 102264245534736)) (node (lf 123705863954577) (lf 125358554317000) (lf 16175177961) (lf 12214255651)) (node (lf 1417261) (lf 114363102478534) (lf 14020088509751603462204) (lf 12885917760))))) (node (node (node (node (node (lf 548875) (lf 15435874371) (lf 548875) (lf 548875)) (lf 4094042157) (lf 1712209) (lf 1974465)) (node (lf 7674638247921714299016) (lf 1482805) (lf 16711884953) (lf 3293509)) (node (lf 51129237069837) (lf 9150449853405433495704) (lf 1941733) (lf 123154966773776)) (node (lf 123705863938193) (lf 127007486189767) (lf 1085497268139327664) (lf 14630469667))) (node (node (node (lf 11342585993) (lf 123159932829786) (lf 11342585993) (lf 11342585993)) (lf 1360113478899417126) (lf 123709085573265) (lf 3457297)) (node (lf 17044108140563) (lf 16443220149) (lf 120410617757850) (lf 3473761)) (node (lf 8117414157133615890572) (lf 35738222026805) (lf 62129454243881) (lf 123155503644696)) (node (lf 125356406571176) (lf 15638012103) (lf 68727597867093) (lf 128654538260526))) (node (node (node (lf 94568470151309) (lf 15033401440) (lf 94568470151309) (lf 94568470151309)) (lf 35737416622097) (lf 7852499029) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 121510733455517) (lf 3441009)) (node (lf 18144022470673) (lf 106115557138589) (lf 1925227) (lf 119857237147676)) (node (lf 1035927981531660455) (lf 119860593524939) (lf 16712114361) (lf 133053121708086))) (node (node (node (lf 11745353871) (lf 15436054630) (lf 11745353871) (lf 11745353871)) (lf 132503030833297) (lf 14497136790) (lf 3424567)) (node (lf 17044376608787) (lf 136901614297269) (lf 15101304993) (lf 3187075)) (node (lf 53328528744465) (lf 869298094524989600) (lf 132507057873101) (lf 119857371365406)) (node (lf 15637749897) (lf 14027432077) (lf 745531) (lf 12885450816)))) (node (node (node (node (lf 1368201) (lf 16643981379) (lf 1368201) (lf 1368201)) (lf 12684992683) (lf 62128917192783) (lf 3187075)) (node (lf 1543675923) (lf 4094107701) (lf 9150593986187708924056) (lf 3244363)) (node (lf 86322065875085) (lf 4094124075) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 8265006124671490523280) (lf 15503843527) (lf 7718330419) (lf 16241279011))) (node (node (node (lf 92919001391241) (lf 128657491050586) (lf 92919001391241) (lf 92919001391241)) (lf 97318524510375) (lf 123709085524113) (lf 3522841)) (node (lf 10671562903) (lf 1396146674501828646) (lf 68725987057755) (lf 3342691)) (node (lf 1288047087694594062) (lf 68723570860061) (lf 108807751488355205353373736) (lf 128653061865496)) (node (lf 56628540153895) (lf 15638143177) (lf 136905641320629) (lf 11677958190))) (node (node (node (lf 25840603766799) (lf 15705350250) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 14295916693) (lf 3244331)) (node (lf 101715094446217) (lf 35737953558569) (lf 1008927827197329612) (lf 3539313)) (node (lf 35736342749209) (lf 864795044384964764) (lf 130307900334251) (lf 128653330300956)) (node (lf 2751782921) (lf 1679437) (lf 16711884985) (lf 12482797626))) (node (node (node (lf 1187857) (lf 15704490090) (lf 1187857) (lf 1187857)) (lf 8855301943827497320616) (lf 53332287332377) (lf 3277117)) (node (lf 50029859659787) (lf 101717107875993) (lf 1859683) (lf 3416479)) (node (lf 88521357631633) (lf 11953940565911115726914) (lf 1080994218402152620) (lf 126454441230366)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 8389566525) (lf 12885729344)))) (node (node (node (node (lf 1630351) (lf 13825253454) (lf 1630351) (lf 1630351)) (lf 11879686285) (lf 62128917192777) (lf 3326211)) (node (lf 3422773267) (lf 12416622771) (lf 6107521051) (lf 3457359)) (node (lf 103914386137229) (lf 103916399648939) (lf 127008828350631) (lf 10200834072)) (node (lf 811043) (lf 1646665) (lf 133605898215603) (lf 105564793733166))) (node (node (node (lf 2885804043) (lf 14630748250) (lf 2885804043) (lf 2885804043)) (lf 96768768688270) (lf 1728595) (lf 3408159)) (node (lf 1253527) (lf 101717107957927) (lf 53332555767837) (lf 3506535)) (node (lf 88521357615247) (lf 68723839311917) (lf 136904835915977) (lf 10201563160)) (node (lf 127005338443943) (lf 1663051) (lf 66528306077753) (lf 113261912113206))) (node (node (node (lf 43433863536651) (lf 16242221170) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849709) (lf 16443482325) (lf 3408175)) (node (lf 119309428007049) (lf 66524279136297) (lf 1008927826794610844) (lf 3252619)) (node (lf 53330676293663) (lf 1441187618913386528) (lf 129758144512170) (lf 10469998620)) (node (lf 11879653543) (lf 6241787981) (lf 1024107) (lf 12483076154))) (node (node (node (lf 114908697059469) (lf 136355683172466) (lf 114908697059469) (lf 114908697059469)) (lf 92487031319405306755432466) (lf 15101272277) (lf 3473729)) (node (lf 120407194837147) (lf 136901614280857) (lf 133056343867619) (lf 86871082516496)) (node (lf 106113677910169) (lf 1745101) (lf 1657386792527921200) (lf 136350046027806)) (node (lf 102266259734699) (lf 1504246261309063182) (lf 68727329366077) (lf 131954281152576)))) (node (node (node (node (lf 891803995751956616) (lf 131955220676686) (lf 891803995751956616) (lf 891803995751956616)) (lf 15906218125) (lf 114912858316945) (lf 3514795)) (node (lf 117108525703317) (lf 12685090997) (lf 120410684874907) (lf 3244381)) (node (lf 8117288054694580748428) (lf 103366643826842) (lf 127558852591782) (lf 105563317338136)) (node (lf 1876137) (lf 5973286921) (lf 133605831098546) (lf 123156980039726))) (node (node (node (lf 95118293082253) (lf 128657893703776) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 16309248211) (lf 3522847)) (node (lf 12282224791) (lf 101167352135846) (lf 105181121517887267174711324) (lf 3244397)) (node (lf 87971601760398) (lf 106115557187757) (lf 9150666052579048063144) (lf 102265050841116)) (node (lf 12282355879) (lf 120410416455883) (lf 1693419988130136120) (lf 15369420854))) (node (node (node (lf 13892722831) (lf 128658296356966) (lf 13892722831) (lf 13892722831)) (lf 106114751783057) (lf 14497235142) (lf 3522863)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 1585320401323032608) (lf 3473785)) (node (lf 35736342732817) (lf 12953559201) (lf 1941613) (lf 102265185058846)) (node (lf 11879653513) (lf 15906480331) (lf 942171) (lf 131953878499386))) (node (node (lf 114910844559501) (lf 133603213631667) (lf 16711950553) (lf 3178821)) (node (lf 119857371906203) (lf 7084382990303170461848) (lf 893029) (lf 105562780467216)) (node (lf 123708011454623) (lf 1630279) (lf 16175177905) (lf 12482723875)) (node (lf 3288703019) (lf 936862535504150670) (lf 2040049) (lf 13825065027))))) (node (node (node (node (node (lf 1161964990027153418) (lf 15704342595) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 7315267629) (lf 53331750412365) (lf 1843393)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 123709622493337) (lf 3342661)) (node (lf 51131384569877) (lf 9150449853405299277976) (lf 2007269) (lf 128652524994576)) (node (lf 106113677861009) (lf 15503794375) (lf 1990771) (lf 15033172003))) (node (node (node (lf 13490069641) (lf 14630559834) (lf 13490069641) (lf 13490069641)) (lf 1360113478899417102) (lf 132505178595473) (lf 3490065)) (node (lf 30238247673875) (lf 16443154581) (lf 1810525) (lf 3490145)) (node (lf 1302559) (lf 35738222026797) (lf 66527500755017) (lf 10201374744)) (node (lf 1368103) (lf 13490512009) (lf 68727597867061) (lf 131953073193006))) (node (node (node (lf 112161729937549) (lf 15435874405) (lf 112161729937549) (lf 112161729937549)) (lf 62126769446959) (lf 14564368595) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 35737953558581) (lf 121510733389981) (lf 3457393)) (node (lf 35736342749213) (lf 106115557073053) (lf 7315742795) (lf 123155772080156)) (node (lf 1384489) (lf 128656686547147) (lf 136905641238745) (lf 136351656640566))) (node (node (node (lf 13892837519) (lf 131957099724906) (lf 13892837519) (lf 13892837519)) (lf 106114751733905) (lf 14094483606) (lf 3473719)) (node (lf 17044376608779) (lf 106115288719529) (lf 15101272273) (lf 3219847)) (node (lf 53330676293657) (lf 581699) (lf 132507057873069) (lf 123155906297886)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 13946297028757492023354) (lf 113262583201856)))) (node (node (node (node (lf 1630345) (lf 1015875) (lf 1630345) (lf 1630345)) (lf 11611234445) (lf 53331750412305) (lf 3227907)) (node (lf 1812111379) (lf 3825639445) (lf 1794139) (lf 3342667)) (node (lf 103914386186389) (lf 4094124059) (lf 1612345848116068390) (lf 9664692240)) (node (lf 319523) (lf 1695943) (lf 13651113095330339110962) (lf 1015843))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510351) (lf 132505178546321) (lf 3244315)) (node (lf 100615985504407) (lf 1396146674501828630) (lf 53332555816989) (lf 3359079)) (node (lf 1288047087694561294) (lf 35738221977629) (lf 136905372803303) (lf 131951596797976)) (node (lf 56628540203047) (lf 14564270217) (lf 134706483601589) (lf 102266795671606))) (node (node (node (lf 43432789811215) (lf 16107044965) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 14832836821) (lf 3309867)) (node (lf 119307280490633) (lf 35737953558553) (lf 1008927827197329564) (lf 3391859)) (node (lf 53328528793625) (lf 1581121) (lf 130307900137643) (lf 131951865233436)) (node (lf 3825606697) (lf 6241755211) (lf 136904835801273) (lf 113262180548666))) (node (node (node (lf 44532435656719) (lf 133057014022256) (lf 44532435656719) (lf 44532435656719)) (lf 8855234388183685070992) (lf 66526963769417) (lf 3350935)) (node (lf 50031738740763) (lf 136901614297257) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 106113677910173) (lf 1679561) (lf 1080994217999302828) (lf 128653464518686)) (node (lf 129204361732267) (lf 1695823) (lf 8389501021) (lf 15369502784)))) (node (node (node (node (lf 1368215) (lf 15369617486) (lf 1368215) (lf 1368215)) (lf 15906250925) (lf 62128917192721) (lf 3350935)) (node (lf 29139004497941) (lf 12685058227) (lf 12765561280206010400794) (lf 3490127)) (node (lf 121506572181645) (lf 103916399583387) (lf 127558852821190) (lf 95667712540696)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 134156727894226) (lf 11677491246))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 96768768655502) (lf 14698586323) (lf 3440927)) (node (lf 12282175639) (lf 101717107957911) (lf 68725987057741) (lf 3539303)) (node (lf 720663361889681550) (lf 68723839311901) (lf 136904835915945) (lf 86871887822876)) (node (lf 12282306727) (lf 50033081294923) (lf 66528305946681) (lf 119858981978166))) (node (node (node (lf 43433863667727) (lf 16644874360) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783081) (lf 14832803989) (lf 3440943)) (node (lf 6789122479188201341064) (lf 66524279136281) (lf 1843297) (lf 3375481)) (node (lf 18143888220177) (lf 1441187618644951072) (lf 129758144315562) (lf 10603487262)) (node (lf 12416524455) (lf 7315628109) (lf 1024091) (lf 15369453626))) (node (node (node (lf 114910844559503) (lf 16241361010) (lf 114910844559503) (lf 114910844559503)) (lf 102816619602099) (lf 16711885013) (lf 3506497)) (node (lf 120409073885339) (lf 106115288604825) (lf 133056612303075) (lf 95667175669776)) (node (lf 123705863954585) (lf 1876173) (lf 1657386792527724592) (lf 10604216350)) (node (lf 128654538801323) (lf 1504246261309030414) (lf 68727329235005) (lf 133053792796736)))) (node (node (node (node (lf 1122313) (lf 133054732320846) (lf 1122313) (lf 1122313)) (lf 8707709976289488486540) (lf 123709085573321) (lf 3547567)) (node (lf 116560313385109) (lf 12416622741) (lf 120960977617098) (lf 3318163)) (node (lf 8117414157133615939732) (lf 103366643761306) (lf 127008761233574) (lf 10201096216)) (node (lf 1482925) (lf 7047028745) (lf 2007157) (lf 11677769774))) (node (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 133055538430163) (lf 3178789)) (node (lf 1499287) (lf 101167352135830) (lf 123709890978005) (lf 3342701)) (node (lf 87421510402190) (lf 106115557187741) (lf 8855486620552901755048) (lf 105563585773596)) (node (lf 127005875364007) (lf 129206509478091) (lf 1693419987324829752) (lf 126456051843126))) (node (node (node (lf 96217938927759) (lf 131956831289446) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607919) (lf 118761350283414) (lf 3277107)) (node (lf 7969822190145161576584) (lf 66524816023577) (lf 1585320401054597152) (lf 3506553)) (node (lf 53328528777233) (lf 12953526449) (lf 68727060930667) (lf 105563719991326)) (node (lf 15637815465) (lf 13758980237) (lf 942139) (lf 133053390143546))) (node (node (lf 114910844690577) (lf 102266796671155) (lf 15101272217) (lf 3195205)) (node (lf 119859250954395) (lf 9150449853405433594024) (lf 958565) (lf 9664225296)) (node (lf 88521223381137) (lf 56630151028807) (lf 16175145169) (lf 12885426211)) (node (lf 4094009387) (lf 114363102478478) (lf 2040033) (lf 14630469699))))) (node (node (node (node (node (lf 1171593) (lf 16107044931) (lf 1171593) (lf 1171593)) (lf 7315365933) (lf 62127843434573) (lf 136355549806784)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 123709622395033) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 1531963) (lf 1892455) (lf 131951059927056)) (node (lf 123705863905425) (lf 1646791) (lf 7852679267) (lf 15704342563))) (node (node (node (lf 11342651529) (lf 15369715802) (lf 11342651529) (lf 11342651529)) (lf 1360113478899384334) (lf 123709085556881) (lf 3424537)) (node (lf 30238650343447) (lf 1499191) (lf 53332555817045) (lf 3514795)) (node (lf 10551681742394114621454) (lf 35738222026781) (lf 66527500754985) (lf 15369175064)) (node (lf 30239724216359) (lf 14564335817) (lf 112434676543674628493180980) (lf 133052584837166))) (node (node (node (lf 112161730035853) (lf 15436914790) (lf 112161730035853) (lf 112161730035853)) (lf 62125695688721) (lf 14832804051) (lf 3326245)) (node (lf 101715094462613) (lf 31339772813337) (lf 123709890928797) (lf 3482023)) (node (lf 53328528793629) (lf 864795044787683500) (lf 7181262891) (lf 15369207836)) (node (lf 3288670247) (lf 128657491853515) (lf 16712016089) (lf 12214829110))) (node (node (node (lf 13892968591) (lf 133056611369066) (lf 13892968591) (lf 13892968591)) (lf 132503030800529) (lf 1777753) (lf 3506487)) (node (lf 32437673631771) (lf 106115288719513) (lf 15101272225) (lf 3342715)) (node (lf 53330676293649) (lf 614467) (lf 130307900154029) (lf 10604027934)) (node (lf 1400875) (lf 14832738445) (lf 8389566573) (lf 119859653066816)))) (node (node (node (node (lf 1237135) (lf 119860592590926) (lf 1237135) (lf 1237135)) (lf 15906218155) (lf 62127843434513) (lf 3285391)) (node (lf 3422724115) (lf 4094074901) (lf 6241869899) (lf 3359055)) (node (lf 103914386186381) (lf 3959840795) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 352291) (lf 15503843527) (lf 134706483716307) (lf 100067235512366))) (node (node (node (lf 110512261177481) (lf 133055537627226) (lf 110512261177481) (lf 110512261177481)) (lf 97318524477583) (lf 8855446076609906966728) (lf 3522845)) (node (lf 10671562903) (lf 1396146674501730326) (lf 68725718605853) (lf 3424615)) (node (lf 1288046537603203086) (lf 68723839311925) (lf 132506789404873) (lf 133051108442136)) (node (lf 100617059377319) (lf 15638012041) (lf 1117027414004498612) (lf 105565330604086))) (node (node (node (lf 43433863553039) (lf 16108003440) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 16443449557) (lf 3326251)) (node (lf 119309428007061) (lf 66524816023607) (lf 1008927827197264028) (lf 3277173)) (node (lf 35736342749201) (lf 1441187618913452080) (lf 129207851638955) (lf 133051376877596)) (node (lf 3288670217) (lf 7315497035) (lf 1121530463204868280) (lf 119859250413626))) (node (node (node (lf 82209907429036952849072140) (lf 136355548954736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8855301943827363070096) (lf 53332287234073) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 136901614297241) (lf 133606435250403) (lf 83572547584016)) (node (lf 123705863954589) (lf 1745097) (lf 1974385) (lf 131951999451166)) (node (lf 129205167038635) (lf 43435743043599) (lf 8389500989) (lf 126456722931776)))) (node (node (node (node (lf 1630359) (lf 126457662455886) (lf 1630359) (lf 1630359)) (lf 12684992653) (lf 123709085573325) (lf 3449251)) (node (lf 46731190542357) (lf 12148170901) (lf 121510733439131) (lf 3539279)) (node (lf 121508719730837) (lf 102816351084699) (lf 127558852821158) (lf 100065759117336)) (node (lf 1417385) (lf 7047028807) (lf 134156727894194) (lf 113261375242286))) (node (node (node (lf 2885902347) (lf 15369764960) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 16309199059) (lf 3473695)) (node (lf 12282224791) (lf 100617327796375) (lf 53332555702301) (lf 3211625)) (node (lf 87971601793174) (lf 95509714816837451367415836) (lf 132506789159081) (lf 95667980976156)) (node (lf 127005875314855) (lf 50033081278475) (lf 1693419988130267224) (lf 123157516910646))) (node (node (node (lf 10671497359) (lf 1015909) (lf 10671497359) (lf 10671497359)) (lf 97318524493969) (lf 14564352151) (lf 3457327)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 1585320401323098192) (lf 3424633)) (node (lf 35736342732825) (lf 12953559225) (lf 1062978719843958954) (lf 95668115193886)) (node (lf 15637749927) (lf 14027432139) (lf 1024059) (lf 126456320278586))) (node (node (node (lf 97316510998665) (lf 16644014200) (lf 97316510998665) (lf 97316510998665)) (lf 133602945179827) (lf 14564368537) (lf 3522881)) (node (lf 120409073901723) (lf 136902151184537) (lf 827491) (lf 100065222246416)) (node (lf 106113677910161) (lf 1876181) (lf 1657386792259289136) (lf 11677319203)) (node (lf 128655344107691) (lf 1504245711217672206) (lf 68726792364093) (lf 136352327729216)))) (node (node (node (node (lf 1188989886728962057) (lf 136353267253326) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1433647) (lf 132505178595529) (lf 3383707)) (node (lf 116560313417877) (lf 16443187381) (lf 120960977617050) (lf 3375457)) (node (lf 8117414157133615939724) (lf 102816283967642) (lf 1908841) (lf 113259898847256)) (node (lf 1876141) (lf 14027399367) (lf 66528306159701) (lf 15369355310))) (node (node (node (lf 112711552868493) (lf 133055940280416) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 1744981) (lf 3195173)) (node (lf 1253401) (lf 101167352037526) (lf 123709890977997) (lf 3285391)) (node (lf 1318945) (lf 103916399665309) (lf 9150634525732254580904) (lf 10469531676)) (node (lf 15503581351) (lf 129207314784459) (lf 16712114409) (lf 128655075131446))) (node (node (node (lf 113810124972175) (lf 133056342933606) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 14497235094) (lf 3309875)) (node (lf 7969822190145161560200) (lf 106115288719541) (lf 15101305049) (lf 3539321)) (node (lf 53330676293661) (lf 12953526433) (lf 68727060930605) (lf 10603749406)) (node (lf 12416524425) (lf 14832771277) (lf 876635) (lf 136351925076026))) (node (node (lf 6493974569610265067656) (lf 133053122248883) (lf 16711885001) (lf 3227973)) (node (lf 119859250970779) (lf 9150449853405433594008) (lf 1876195) (lf 113259361976336)) (node (lf 106113677893785) (lf 1468229558448218178) (lf 16175145137) (lf 548899)) (node (lf 3020251149) (lf 114363102445710) (lf 2040001) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e6a43cc43b08b5 0x158243dc703048e 0x9343c944fb89f6 0x91437d487d848e) (w 0xfc237ac87d0dea 0xe9c1bc487d8816 0x10041cf83fc90ff 0x220e37a85769103)) (q (w 0x1ab2442c04b0449 0x222633788878dda 0x19bc318c6ed0c61 0x1952446c1291117) (w 0x2246357888f8db2 0x224e41c85211081 0x19ba44ac4710e51 0x106c1fe48978dda))) (q (q (w 0x19de30e86769133 0x225441c489b86aa 0x186c33a486190c2 0xc6a44ac63906aa) (w 0x1b6436b489d81c2 0x1b0a450c671113f 0x122a451c6d70db2 0x13bc28a48a5874e)) (q (w 0x22a62408378914f 0x1a82455c6ed0ca1 0x1374456c6d70db2 0x16da458c5bb115f) (w 0x18c434f48b38a42 0x16ea45bc12d116b 0x22ca36bc6170dae 0x1bb434f48b9913e)))) (q (q (q (w 0x22f644386d49177 0x1ac245fc6d90ce1 0x225c32846b18c32 0x23061e0849c912f) (w 0x1272461c1d70a81 0x3c1ff48c58876 0x23261eb887e918f 0x1bb436048cb87fe)) (q (w 0x106c2108378919b 0x18ee30e863a8837 0x158432086d30d75 0x189635386248ac3) (w 0x88a35dc1f1046d 0x9ec18c48cf835a 0x234e122835491a3 0x235632b86c70c6d))) (q (q (w 0x235e3ab81f10eb5 0x1f3a46cc0b308c5 0x4aa46dc5df0bc2 0x232c20040ed81da) (w 0x220e29088829197 0x23760a9814f0e05 0x4f246fc1bf0a35 0xb3c15548e18176)) (q (w 0x117c227859491c7 0xa7c2d848e5886e 0xe7c1d3846291cf 0x15c446686ac91d3) (w 0x233620c83788d5b 0x2272475c8d50255 0x18dc1a8812b0642 0x195c30f86190cde))))) (q (q (q (q (w 0x29c09646518ca2 0xa4c13e489d829a 0x1d041e0874a91db 0x195c11348ef8e86) (w 0x4b431b88f18c32 0x23d60de851691e7 0x23de1a9888b0259 0x23e63fc833d0fc1)) (q (w 0x4ea47dc0af026d 0x1a9c35248fd815e 0x136c480c67511ff 0x1a4e36386929207) (w 0x196434ac6a70d29 0x185e30b8662920b 0x1a62483c8b509b5 0x17543f046998dda))) (q (q (w 0x5a447d49098f9e 0x243648183529217 0x22a2487c38b07f1 0x18143fc48a988ee) (w 0x195e30c86569223 0x23ea478c8f10ce5 0x105c1bc491382e6 0x245e3768660922b)) (q (w 0x19ba48cc8a10b75 0x2476157891b922e 0xabc48fc61b0ccd 0x185c31a49218c72) (w 0x15dc30e86ca9247 0x18e448f82b0924b 0x187630e865a923f 0x1ba2493c1bd0581)))) (q (q (q (w 0x186c31c46e98dd6 0x1fa416788408c37 0x93c0d146398f6e 0x24ae42c87ab1253) (w 0x190c139860f0cb9 0x24ac12a87aa8c1f 0x24b633d836a9257 0x191a497c8590345)) (q (w 0x165a30ac1950c2a 0x24c627f86478a0a 0x89c499c8ab0d3d 0x24de4808352926b) (w 0xfd249cc1f10461 0x155230fc61f0d1e 0x187c34f493b83e2 0x15862b081948c3f))) (q (q (w 0xd4a49ec4ef0aa5 0x1bb4347493f91e2 0x49a376c69f0d1f 0x14b443841279246) (w 0x1a4c31b452d90c6 0x146a4a1c3f51283 0x36a4a2c1b30a62 0x223c33140db8906)) (q (w 0x115408b809e911f 0x178c41549478542 0x1a4246dc8db0fb2 0x6f428d49498db2) (w 0x25360de82369297 0x175c3b8827b0eb5 0x1d4a4a7c7750ba2 0x1eaa4a8c329064e)))))) (q (q (q (q (q (w 0x4b24a9c737066a 0xa5c04f4955912a 0x13fc282859492af 0xce413a831892b3) (w 0x257630c86c492b7 0x1d1442184af1045 0x82c10c8554895f 0x25861c783fe92bf)) (q (w 0xbfe181819905fd 0xc0e0cb819d0601 0x4da4b1c24306a9 0x10d422e416982d2) (w 0x65c0ce82fc92cb 0x1ed40d6882892cf 0x25ae138831892d3 0xe34200496d83ce))) (q (q (w 0x25c60f083b092df 0x25ce149829b0635 0x18224bac88f0451 0x1431e89778dc6) (w 0x15c3804979832a 0x11c42dd497b81ee 0x1b3637586cc92fb 0xd4a375c451013d)) (q (w 0x124bfc225112e 0xffa304c60b0c12 0x8240fb460b802e 0x260622384d283ef) (w 0x1cc24c1c32106a1 0x1e4a398c2cd059e 0x127a4c2c78f059e 0xdec22e498781ee)))) (q (q (q (w 0x262620f837888bb 0x25f24c5c2d50b75 0x6b4287497d85aa 0x13ce27f84f2931b) (w 0x1c8a4c7c0650275 0xa9c31c82d502e6 0xf0420049919082 0x265616783549327)) (q (w 0x8ca30cc6190ce5 0x1864362499783e2 0x1b16167875c8c33 0xd444ccc91b0559) (w 0x29c09382ac9337 0x844119412785aa 0x74c119499d8416 0x198c45f8350933f))) (q (q (w 0x22fe0d682aa8cc7 0x1a224d0c59d0b75 0x90c38346898dc6 0x268e10f82450f4a) (w 0x118a4d2c2d50fed 0x441ff49a78702 0x26ae21d84a29353 0x1aba2aec55d0ae9)) (q (w 0x139c09b49ad8db2 0x26c61c58400935f 0xde24d9c4bf0941 0x12fc24e49b5897e) (w 0xcae195873c936f 0x544dcc01908c9 0x26f622683789377 0x26fe1ef88e908be))))) (q (q (q (q (w 0xfe24e0c06907f9 0x6423149c38702 0x271e1d0845e938b 0x9ba4e4c3d9093d) (w 0x11cc23149cb833a 0x11cc23c8378939b 0x27461c68464939f 0x88a4e9c49b08bd)) (q (w 0x65c18249d5911e 0x2766223837893af 0xc7a4dac4bd1369 0x16742dc49db84e2) (w 0x107620e891493bb 0x196a48ac0690801 0x25dc33d465b924a 0x16c233dc36b000a))) (q (q (w 0x13ac2cb49258546 0x277e13d82c092ef 0x13c24f0c27b063d 0xbc1bc44f189fe) (w 0x24dc26c402f8336 0x13341b984ce926f 0x133e20a84dc899b 0x117a4f1c6a70d91)) (q (w 0x22a446c49e58876 0x279e229859491b3 0xfe24f4c439093e 0x271c23249eb8782) (w 0x246e48d8354938f 0x1e4c3d48985055a 0x183c0ca49ed8f1e 0x27be14485890c1f)))) (q (q (q (w 0x129409488b509b1 0x10ec4d5849d01c2 0x27264e484a293e3 0xed61da83b70cf5) (w 0xede1d4839f0a35 0x4b233dc3c50939 0xd424f9c2ad1246 0x24641a849f5866a)) (q (w 0x27de07b831a9233 0x1216243848506f1 0x4ac243c8b509b9 0x27ee026840d13f3) (w 0x148423888af0b79 0xde421a83c2915f 0x224003808493fb 0x28061c5846493ff))) (q (q (w 0x4ea4cfc99f046d 0x278c3524a0382e2 0x281613d859693c7 0x1e62503c0f30271) (w 0x17543d38a098876 0x1bb41f84a0b8ba2 0xc72507c4dd141b 0x248c1564a118642)) (q (w 0x285624381289427 0x1eaa50bc40b0ae1 0x14c428b4a198baa 0x102426e4a1b836e) (w 0x287e0a68714943b 0x28860da82eb057d 0x352342c68506d5 0x22ec3304a238042))))))) (q (q (q (q (q (q (w 0x54c15684d90cc3 0x22ee3c78793130a 0x1422512ca190f31 0x175c3c846ad8d5a) (w 0x1aa433b89f4944f 0x19a633c86689453 0x28ae22d801708bd 0x28b61fe801307f1)) (q (w 0x1002517c5d50f31 0x28c64e8838d001e 0x1654519c44f1455 0x28aa51bc549146b) (w 0x289424e8a39889a 0x254c0a989189477 0x9f407b80f50eae 0x28ea4a9c793130a))) (q (q (w 0x278c26b4a37946e 0x5c15f4a3b8ae2 0x102c2ba4a3d8032 0x2906233845e947f) (w 0xaec521c0150579 0x286424e8798948b 0x28dc1bc83e507b6 0x28645044a378f3e)) (q (w 0x1b4251bca371413 0xdac2d386830d3a 0x29262908508948f 0x1e6a525c1d9057d) (w 0x19fc1b54a4d8bfa 0x293e1c7851c8cff 0x230e28a88c30a39 0x136a528c2e9057d)))) (q (q (q (w 0x287c3ab4a538d3e 0x29c4ef878e943f 0x3dc3ab89f10142 0x119c2eb89bb0f22) (w 0x120c38a81591456 0x131439b87ab1456 0x1e644e483bf093a 0x29343cf83791432)) (q (w 0x2936010808093e3 0x1e644dbc3bf136d 0x295e0eb853c94ab 0x29662d582770b31) (w 0x1e7c1bc83bd1461 0x1a0e341836a94b7 0x1914284869d06fa 0x7342ca819509d6))) (q (q (w 0x15dc2ce85a30b4a 0x1acc36488b30b7a 0x157c35286a70dba 0x102c2908a3b09ae) (w 0x168e1df849c839b 0x73425284ab0f32 0x296c3cb8a2b08ce 0x1e743bb87950f36)) (q (w 0x1e7c1bc83cb0f42 0x7364f887a90f4a 0x16542cd82990b61 0x7342ea8a548b4b) (w 0x7363d5879f06f2 0x9ec05a82e70579 0x1dde45685b68d93 0x19d44ef898506a1))))) (q (q (q (q (w 0x26160a384d88f3b 0x27c61f986ed09b5 0x1e7252ac48f07e5 0x175c35287910d4e) (w 0x119c24584d90166 0x17ec3d48a2b1376 0x57c3d58335094a 0x12fc3cd84c50e6e)) (q (w 0xefc3018793093a 0x1e7c1bc8a190f32 0x187c26e41cd839a 0x73423a8a2a8c3f) (w 0x128c18b8a268d4b 0x11cc515479d8aaa 0x28a651484d8944f 0xaea52dc3c30aa1))) (q (q (w 0x29243d24a5d834a 0x22841a84a5f8f42 0x25243574a618b7a 0x1abe3d28a5f10fa) (w 0x2e43ab814d1429 0x1abc1bd84650142 0x127c38a83b301c2 0x119c22688a9093a)) (q (w 0x1e7c3cb8a2b0816 0x1e6c35287a906e6 0x73450c8799144e 0x25263d2859509d6) (w 0x25241e0879d0f55 0x166450c8799146e 0x29c2f488ba8f3b 0x3dc3c789530eae)))) (q (q (q (w 0x175c3c8827904f6 0x1134454849f0e2a 0xdcc3cf8a2b08ce 0x1e7430187ab04e2) (w 0x1e6c35287a90b32 0x73450c8799144e 0xc6a0e6c1cd1466 0x1e7607886a5867a)) (q (w 0x22ee189820b03e5 0x28d24a4c38b08b5 0x230a4a9c1cd09de 0x145a50cc79f0722) (w 0x165450c85bf1376 0x16fc2fd85a48b7f 0x734277879f12a6 0x16fe026812a839b))) (q (q (w 0xd524a9c37b07e9 0x250c0954a19859a 0x14142d74943809a 0x239e28288e68b5f) (w 0x14ea2d8c5050b61 0x140429c453b8a02 0x14f6280853c8a73 0x15b22a0c5010a81)) (q (w 0x140c2b4456d8a06 0x15ae281856a8ad3 0x249229fc5010a7d 0x13e4294492588a6) (w 0x169e27e85a68a53 0xee21bfc36506fd 0x63c0f443b986ce 0x14ae27c852a83d3)))))) (q (q (q (q (q (w 0x13b2139c19104e5 0x2c451044ed8326 0x13f627e89ee9443 0x121dac3670769) (w 0x184c00246118c22 0x1630680048c27 0x652306c63d0329 0x19040ca463d8c7e)) (q (w 0x190632181948c7f 0xdaa0cac6450329 0x1a041b546438cfa 0x191637385e486d7) (w 0x189a2f2c6e10bc9 0x1b1c31146278db2 0x18a635386288c47 0x18ba315c6790c55))) (q (q (w 0x1b8c324462f8cf2 0x179637185e48c93 0x190a31ec6e50c79 0x1b4c00246438dca) (w 0x18fe369863e800b 0x190233cc6d30cfd 0x1afc1b546418d7e 0x184634e861086d7)) (q (w 0x188233ec69d0d05 0x19b432746218cda 0x184e33686128c9f 0x13b627b836909d9) (w 0x249227ac4ff09e9 0x64427e44f78a0a 0x19b60a889fa89fb 0x9f233fca090399)))) (q (q (q (w 0xad447646818382 0x1a7619383508d07 0xc7c18d820b03e9 0xd4c30c85748d4f) (w 0x1b1e308865e8d7f 0x166a369c44713cd 0x4aa224c5970892 0x1b861fb86d99282)) (q (w 0x1eaa371c3c707f1 0x19fc372c7a30ba6 0x1b9e19986148cff 0x22861aa88a10b79) (w 0x25da36cc6d907e5 0xe44232492584e2 0x279e107856c92ef 0x27ee2a889ef8ab2))) (q (q (w 0x14a2504c0a108c5 0x1282294c63d0d6e 0x15c09d463d8782 0x28d60ba88fc8d6f) (w 0x15da4fdc3c113f5 0x117a51bc3550c32 0x2740914a5f886a 0x2996009846494c7)) (q (w 0x118a533c0af08bd 0x13bc2d24a69815e 0x4d6057813494d7 0x1652536c4ef0aa1) (w 0x29c62278a6f886e 0xf12539c0b508c5 0x1a6c25d4a7587b6 0xefc2a844bb8cf2))))) (q (q (q (q (w 0x2cc232469b8ac6 0xd41dc4a778722 0x20201ac3f507e2 0x2cc50f43f187ba) (w 0x2f44bb4a1f8172 0x29ee21d8a2a94f3 0xd4453ec90109b1 0x229c1d5845a94ff)) (q (w 0x792540c1cd070a 0xe2428e4a838056 0x2912543c1c1150b 0x3d418d4a8991ce) (w 0xdbc2cc84d309ee 0x1e440e6827b06da 0x1eac2e985d70f46 0x1d5c25c898489ef))) (q (q (w 0x261607a80f70e6e 0x13bc53683d914b5 0x2a3605084649517 0x17443d54a8f86f6) (w 0xe442314a918f4e 0x2a5614a827e9527 0x118a54bc31f063a 0x175c3d54a99870e)) (q (w 0x18c434f89849537 0x119405081290f56 0x29ec23381cd0742 0x3d439b814701c2) (w 0x10ec24f80f70eae 0x2a4454d87910dca 0x261648381288dcb 0xab254ec5890559)))) (q (q (q (w 0x27b254fc66904e2 0x160c11c860313b6 0xe9c1d580a1143e 0x15241c3845b08ca) (w 0x134c07a89ab0a9e 0x7341b6836f0b4a 0x1eac27b85d30f46 0x276e21d84d50f3e)) (q (w 0x1c544f6c2d5115d 0x116c2328481143e 0x26ac1d986af06f6 0x169426984eb01ea) (w 0x2a041b6836f0f42 0x174c3c787a3039a 0x1ea43cf87ab09ee 0x1e94205843b09aa))) (q (q (w 0x2a6c3c88a9113b6 0x15b227bca250dca 0x1abe2ac855103de 0x1b9619d81ef0639) (w 0x1c563d58a7b145d 0x1e6c548867f08f2 0xecc25044f789ee 0x1e7e13d82ba8f23)) (q (w 0x1e8626284c306f1 0x15442ac83e513cd 0x1ea605c8a928f4b 0xd601a86891259) (w 0x1a2628b80190a29 0xb0415f82930501 0x118c02489528503 0x11144644953827a)))))))) (q (q (q (q (q (q (q (w 0x279e2b1855093b7 0x287e23f847506f1 0x21fa512c0bd1525 0xd4243fc44d07be) (w 0xca41a94a2f8652 0x2a6e13f83189503 0xc62550c2750579 0x2a9613d8aa383de)) (q (w 0x1272553c0a70251 0xde2554c3e507b6 0x9ec18d4aab87be 0x1e8e2e987a2955b) (w 0x13dc21d847f039a 0x1eac54885d50f32 0x13de01d807e839b 0x73654881cd0e29))) (q (q (w 0x145238ac27b1489 0x83c0f94a918716 0xe344638462955f 0x2ac64f18574918f) (w 0x279a559c7a10941 0x22b426c49e7877a 0x149c0d5850a915b 0xf045058a308357)) (q (w 0x1e5c3d585d50f32 0x7363d587a3039a 0x1652293c3d91379 0x22622d4c4370b52) (w 0xef41fc4797877a 0x226620c89888f47 0x1aa220fc41f1385 0xa5413e489b9136)))) (q (q (q (w 0x270e1ec89d89313 0x15c44ecc9e309b9 0x282e222843c8ae3 0x2ad628a83ab1185) (w 0x28523bbc77709b9 0x278c2bb4ab78806 0x2aee20a84cf1573 0x13ca534c8a914d1)) (q (w 0xe0443c43838706 0x2afe05389f2957b 0x133e20a8ab1099d 0x48a558c0ad0275) (w 0x7742a04ac1819e 0xf740224ac38756 0x2b1e27788c2958b 0x118a564c0b90279))) (q (q (w 0x19240f44acb871a 0x146c3de4acd8c1a 0x1f1a568c521159f 0x17443e34ad38ba6) (w 0xc8418e87ac95ab 0x2b662ea87c695af 0x226c26e4adb8f6a 0x1c5c02b88fc9137)) (q (w 0x54c0b286f70eb2 0x2b5a56ec13f02ce 0x1ed256bc3531502 0x175c2ea87ad01ee) (w 0x2b860f3822495bf 0x4c571c47d08c5 0x2b5a572c0ab0276 0x2b5e33b861d15c2))))) (q (q (q (q (w 0x90c3e086030f5d 0x12843da4ae7848e 0x28a2574c4a50956 0x12e449b4a298972) (w 0xb743e24aeb866a 0x220c28f8ace95db 0xd54339895d0aee 0x1bdc16e840f02c2)) (q (w 0x4400987170f66 0x4cc572806500ae 0x9142fe87c5043e 0x18143d786010f82) (w 0x4c4d784628267 0x136a099c133001e 0x2b7456b86a915d2 0xeac56848838f8e))) (q (q (w 0x1f143e0848b0aee 0x26be2ff860302e6 0xecc4d788830f5d 0x1a8c347895d07e6) (w 0x4dc09f84dd0d3e 0x111423380110092 0x4c007846508c6 0x1edc03287b3081a)) (q (w 0x15c37b8ae70266 0x220e56f87c68267 0xdec30f41338266 0x26be22f846508ce) (w 0x1e3a567c1f1063d 0x2a02099c13300c6 0x232a568c4ab1206 0x27441c68463088a)))) (q (q (q (w 0x2b7605c813a95af 0x2b2256fc5d70f59 0x1ed2099c1331106 0x29fa441c7bf0bbe) (w 0x89253fc47105ba 0xcbc1a84ae5912e 0x8fc30642d985b2 0x131c1bc4ae78476)) (q (w 0xa5418f4ae98992 0x16411a4aef863a 0x2bce12f823295e3 0x156257ac1f10639) (w 0x13bc5384af789e6 0x8d40fb823695f3 0x2bee099875883ef 0x2bf6078816f0271))) (q (q (w 0x136257fc06907fd 0xf5c1e34b01894a 0x2c0e13c8318878f 0x15642a983db0785) (w 0x2226444850a960b 0x68a376c6ed07e5 0x5343db4b078f76 0xd0c5834b098eb2)) (q (w 0x14844504b0b868a 0x22f428648a1848a 0x179c45c450d8b7a 0x148426b8a3b0d42) (w 0x29b427789ee9173 0x9e42d58596917b 0x4ec00984628b57 0x28ee0d9823093df)))))) (q (q (q (q (q (w 0x2c3611980110461 0x2c3e17882f5160d 0x169a588c0e90255 0x197c36882730bae) (w 0x9ec41f465f8512 0x1b462eb85d10fa2 0xb3431c84830e45 0x2c4e0ae87348c73)) (q (w 0x2c561c6805b07fd 0x118a58bc55b0ae9 0x196c1134b19802a 0xfe420f88cc8cb7) (w 0x107e14a834a87f3 0x118a466c91d06a9 0x111c555491d9416 0xe7c555c4a30942))) (q (q (w 0x165414c827c9637 0xf1c1ff4b1d8b36 0xffc4ed8462878f 0xe344e8891513b7) (w 0x2c7e44f85b8922b 0x166a590c43b0b35 0x2c8e21d85950532 0x166a592c1fd12f1)) (q (w 0x166e21d8b2304fa 0x2452593c1bd057d 0x2332034c0690172 0x59439048cd859a) (w 0x18e631c87b6922b 0xe344e8844508c5 0xc7c19c827e9653 0x2abc2a84b2b863a)))) (q (q (q (w 0xeac28d4aaf8ab2 0xc061808362965b 0x2c6e2008b1b07f9 0x1832597c38506f1) (w 0x2a444234b318c92 0x2862423c4ff0a02 0x276c5004a19848a 0x88a4d8c38b1362)) (q (w 0xe8c2314897912e 0xf942ab49db8756 0x15b2548c3bf0942 0x441404b338432) (w 0x44009851c966b 0x2ce62338462966f 0xafa59dc0170a39 0x6b441c4b3d816e))) (q (q (w 0x154c1ed8558967f 0x1d6c207894287b7 0x1bca5a0c7cd0df2 0x1bfa5a1c04f00aa) (w 0x2d0e5a187610096 0x15c25a2c40f0aed 0x2cfc3db45718816 0x1bb637684dc967f)) (q (w 0xf40444b478816 0x1d740a886fa9693 0xefc4d94b4b8fd2 0x2d3645f81cc9367) (w 0x1d325a7c43b0b29 0x2d463ed876f01ce 0x25525a9c4b909b1 0x15942a94b55814e))))) (q (q (q (q (w 0x2d662d4837896af 0x1f925adc40b07e5 0x2ccc18e4b5d848a 0x1d72599c3db0aa6) (w 0x19325afc7e500aa 0x96c3fa4b618c22 0x214c0d14b638e12 0x24a612a892896cb)) (q (w 0xc7a5b3c7d50345 0x7ac5864b6981ee 0x2db63b481a316d7 0x2dbe24b84470879) (w 0x68a5b8c7690345 0x11244734b738fda 0x34409d4b758b2e 0x22b42dd4a6794ce))) (q (q (w 0x2de6277851c96ef 0xc625bdc4ef0a2d 0x7541184b7d8536 0x5c435b4b7f83b2) (w 0x2e0601480d682e3 0x2e0e11b81ed03ed 0x2e160f5899d0639 0x206a5bec29316f9)) (q (w 0x1d4a5c3c40d082a 0x8da5c4c4ab095a 0x5d409d4b8b8376 0x299e0568a66971b) (w 0x2e3e3a884710e1d 0x2e4641884710e41 0x22ba5c9c9db0a7d 0x24725cac163082a)))) (q (q (q (w 0x8d25cbc9bb0032 0xc5c11b4b9983aa 0x27241e24b9b8582 0x18c09e4b9d8946) (w 0x2e8607b8b9f8172 0x29925d1c1bb0581 0x3dc48ec013123a 0x2e9e07b831c974b)) (q (w 0x4f25d4c9b3139d 0x2eb62318bab8026 0x20ca5d5c0b91755 0x2e265c487430972) (w 0x1fc04383e3008d 0x37437580d4975f 0x2ec605580270dd7 0x2c125d9c06315b9))) (q (q (w 0x7c42ac4b0583e2 0xdb41b784d0976b 0x12be5c484ae976f 0x2cdc5dcc1bf0469) (w 0x2ef60d88af09777 0x8ca5dfc1eb16e2 0xde25dfcbbf00b2 0x8d25e0c4270856)) (q (w 0x2db25e1c00f002a 0x2f1610a8197033a 0x136a00fc39b003d 0x26d43b1439b8816) (w 0x2f1e3b487750baa 0x9145e4c5210ae5 0x98c1338b709797 0x2f3e2168378979b))))))) (q (q (q (q (q (q (w 0x15025e8c0f5093d 0x17362e681e10756 0x1e8a5e9c4ab0ec5 0xe8445344198832) (w 0x17543ba4bd58756 0x17543b14bd78ec6 0x158c297837897b3 0x15041b688bc97b7)) (q (w 0x6fc0f948bd97b6 0x2f725efc5ab17bb 0x22f25eec59704f2 0x2dc45ef8bdd0b5a) (w 0x75c3b4820f0a9a 0xe4445384ef0a3a 0xc6c24d8bd8841f 0xa8c1078a6d03e6))) (q (q (w 0x1da42d685a50eea 0x6745ef8bdd0532 0x6fc27783910a3a 0x83e1c884ef0a3a) (w 0x11242d885c51631 0x2dc40f786810b2e 0x13bc28e81d7041e 0x1472107c391114e)) (q (w 0x2f1413e45c58d02 0x1712340c19d037a 0x2cc22e2c4ef0722 0xcc0f482c905a6) (w 0x19a411182270556 0x91c2b986cb0c3a 0x1d6459b80830de6 0x1d5c2e2830704f6)))) (q (q (q (w 0x16c42cb82710d02 0x15041b783a9075e 0x150c3b387550ee6 0x14740eb81a50a3e) (w 0x1dbc2ad8391114e 0x86c10a81f9033a 0x83c2a983db0ada 0x14cc5ac45c589de)) (q (w 0xe4445387690b8a 0x1716277820f07b6 0x2f6c5b885ad14dd 0x75c3b485c516ae) (w 0x154c1c888a70a3a 0xff2107c4ef041e 0x175c3ba45ad8782 0xea42a045c58eb6))) (q (q (w 0x1ab620186ac8d03 0x18143b984710ec9 0x1d5e3ae87110bfe 0x37245ec0b5057d) (w 0x1dc2537c0270166 0x75c11a4b59841e 0x50455341d783ba 0x129424f84ae954f)) (q (w 0x1bcc0b38764978b 0x22a406f48dd91ba 0x9841328b0697b3 0x2f761f0855497b7) (w 0x1eca5efc4bf139d 0x57c4864be180aa 0x140452b4327864e 0x295e1738b0e921b))))) (q (q (q (q (w 0x7a46ec8dd1695 0x162432f401f8396 0x5c605581708397 0x18e232fc0bd1745) (w 0x25642d24639869a 0x2bae0af8aea8b4b 0x2ec2587c00f14c9 0x59453f4b4b8332)) (q (w 0x210c0a3875294ff 0x11242d885969747 0x2ec65e084e88893 0x1c3258dc3c11635) (w 0x1d025f1c821081a 0x68a5f2c6f1081a 0x296a5f3c2e505be 0x3c15f4be98a06))) (q (q (w 0x145c542854097d7 0x2fbe302876497db 0x2fc6431852110ed 0x2cf20f9c1f30aa5) (w 0x103c4084bf38376 0xf6c2b64bf58e06 0x14844344bf78aa6 0x21540d14bf990b6)) (q (w 0x2c5e4ae8b1697f7 0x256a456c8ad0b79 0xaf24adc19d03ea 0x9ec5ba4bfd816a) (w 0x300626489ce97ff 0x68a5f3c4ff17cd 0x9d40d14c0389fe 0x1c24207881c980b)))) (q (q (q (w 0x19ae320866a980f 0x16e2604c3bb139d 0x7c45864c0b8a42 0x303e1b08b0c981b) (w 0x3012608c0f50941 0x304e18f831d0682 0xaf260ac059046d 0x305e00a81b5180a)) (q (w 0x117c23283a11379 0x9c419083189833 0x2fae0088bea9837 0x30765fb82150aa5) (w 0xaea60fc2470de5 0x14842854c21837a 0x30962e887709847 0x21e2613c2551475))) (q (q (w 0xf045164c2986f6 0x1d8c616c4031857 0x174c2ea88b90eda 0x119c5378756985f) (w 0x2dc41a68c2f0eaf 0x1dac3b7833b0672 0x17fc3b9835b06ae 0x1dd419e87350972)) (q (w 0x102c3ab88b894df 0xd6c3b98a6f0ec2 0xd343b583570bfe 0x12e419d833916e2) (w 0xcf439a87750eca 0x1db23abc6030ede 0x17442e98771041e 0x1d5e3ba875714df)))))) (q (q (q (q (q (w 0x300a613c1f1184d 0x300a617cb7d16fe 0xd3a618c2e305da 0x1c9c0d14c3391e2) (w 0x212e42581a2986b 0xba41728c030891 0x205640a81a2986f 0x30e640b81ad0f65)) (q (w 0x207261dc8910a15 0x17643ec4c3d809e 0x5643774c3f8bba 0x1140914c4182ba) (w 0x6b40538728808b 0x5240a687029887 0x311e41b81a2988b 0xfca624c1ad11e5))) (q (q (w 0x127a482c225120a 0x312e21d89c91832 0xe8e1d183ab10f1 0xe7e1cf83a710f1) (w 0x26ac1d1852714f5 0x22da626c43b093e 0xd4a627c39b00aa 0x175c4214c518486)) (q (w 0x27564ea82aa98a7 0x315641d85d31085 0x315e41185d51085 0x142a444c889069d) (w 0x167449245878b0e 0x26b42dc88e30a16 0x29ea492c89f0c2e 0x170c5024c5988ce)))) (q (q (q (w 0x2a9461b4c5b97fe 0x166262ec35705be 0x236262fc29f0876 0x15940f78555077e) (w 0x181c62f8305188e 0xb0400c81b5106e 0x208c38a8c5d017a 0x174c41d86d10baa)) (q (w 0x1f4442185d1107e 0x126c4af4c5d98a6 0x16640f78319063e 0x316c62e85c31862) (w 0x314c3e886d10e2a 0x174441f85d51046 0x1b4642185d31076 0x208c4afc5cb14f5))) (q (q (w 0x210c2e8883f0baa 0x166422788e698bb 0x208c62e843b14f6 0x210c2e8883f0baa) (w 0x15458d8810889f 0x34c1bd801a98bb 0x13ac17f850f0166 0x167441e85950c06)) (q (w 0x1b542de85bb0a42 0x6b433289170d62 0x119c35d879b169a 0x10ec53d8b0f1376) (w 0x208c62987d11082 0x20ec2e8883f0baa 0x1b443db88430ba6 0x257c22782710586))))) (q (q (q (q (w 0x174441f85d51046 0x26ec35d42ff9086 0x2042227c43b161e 0x4a402a80a113a2) (w 0xd4433786310256 0x1d143b28335028a 0x257e07080f501ee 0x25542a482390b05)) (q (w 0x169430380550296 0x287c40887230eca 0x2cc05c887f089a 0x127c4e483c10142) (w 0x257c4d58c4b189a 0x20dc21d8a7b0c72 0x210c3f4844f0f36 0x2d36007813692bf))) (q (q (w 0x9141a94c5f8272 0x20dc0248c5c98c3 0x314c4af87d098bb 0x174441f85d51046) (w 0x1b4442185d31076 0x21ec0d689d492bf 0x9c40f381f10f36 0x26440bb831b063a)) (q (w 0x1f4407b8c5f06b6 0x20ec2ea882318a6 0x1b443db88430ba6 0x257c301883d0bfe) (w 0x27a421d85a49323 0x19544d6850b09d6 0x17544118c5d044e 0x174c41d85d1107e)))) (q (q (q (w 0x180c41e85211086 0x1d944af85ff1082 0x1b443db81ad1322 0x154c18b8b2093ab) (w 0x142c2b984eb0ab6 0x195445589ad0d82 0x17544118c530fa2 0x174c41d85d1107e)) (q (w 0x180c41e85211086 0x1ab24f4c5ff1082 0xff41bd84eb0ab6 0xf044c985590aaa) (w 0x79c02480551022 0x27544f48223044e 0x174c41d85d51046 0x180c41e85211086))) (q (q (w 0x1d944af85ff1082 0x1b443db81ad1322 0x27561df85548d5b 0x14e24f4c04707d2) (w 0x22400881e50752 0xcec62389e900fe 0x841b18339062a 0x2a9a4f4c0f5030a)) (q (w 0x1c8c05382d51242 0x38407a874513d2 0x13ac59949e99082 0x1ac4114850b03ce) (w 0x2a427e4c638cae 0x31962dc82af0556 0x127c4e480a11831 0x2ccc01b8593025e))))))))) (q (q (q (q (q (q (q (q (w 0x8a40f381e9063e 0x13b428586b50c3a 0x185430686ab0c92 0x18dc3328c650592) (w 0x27a462e8c630db6 0x8e411e887b0482 0x20dc10f81ad0d5a 0x1f442838785106a)) (q (w 0x20fc2ea882318a6 0x210c2e9883b0ba2 0x148417f86d10f6e 0x17fc4208603107a) (w 0xbfe4c8876512be 0x7c418c83591619 0x9e44948b0c8d5b 0xbfc3cd81f10d5a))) (q (q (w 0x314c3e8883712be 0x174c41d85d1107e 0x52c1a842ff9086 0x15ec60e46ad859a) (w 0x305c15f457b8aa6 0x1b6e1f4856c8da3 0x23ca3c2c0551021 0xf4265479b80aa)) (q (w 0x255241ac11d0232 0x1fca41bc2430096 0x9aa37ac9a30dea 0x76c135495f83b2) (w 0x8c20edc0850102 0x16624c8c3190566 0x266450c49a384f6 0x6744eb4999859a)))) (q (q (q (w 0x86c10a808493af 0x27a60d88234810b 0x1b9a629c04b0255 0x1a3c5ad432f865e) (w 0x317601981e88dcf 0x12c625a84b10d09 0x31761118c5d044d 0x2872631cbff0e29)) (q (w 0x70445e4a1d88da 0xb4c1648614917b 0x2fb400981d68593 0x75e47a81bd0a3a) (w 0x5be078816f18bd 0x15ca169c0f50c79 0x4e22f9c5b90be6 0xecc5ad463d80ba))) (q (q (w 0x31962018a2c91eb 0x319e5f581bb0469 0x31a62b183bd0aa9 0x27024eac56313a9) (w 0x9345a249c18806 0x143c1cb852a968b 0x2a4304452b8a16 0x31b632b822898d7)) (q (w 0x135a295c4ed0a55 0x1b3c2d3446d88da 0x1b3e46a82248b4f 0x31be10482150aa9) (w 0x2c9a5e7c429179d 0x17544154b279786 0x17543f34c718ba6 0xb3c39c4c738ff2))))) (q (q (q (q (w 0x31de2e8882e98eb 0x20c2363c6c704e5 0x16ea63cc8770956 0x19bc36a83510bea) (w 0x265612189948beb 0x146a45bc8b709b9 0x82c1a54c7b86f6 0x3ba1a5c31b063e)) (q (w 0x8a2002c0050c5a 0x732077c12d11aa 0x694110862d846a 0x1b1a110c2390092) (w 0x2ee2049c1910126 0x19ac19b46c780ce 0x19ae2b38554866f 0x219a46ac5d518ed))) (q (q (w 0x30525dcc5d30ba2 0x7bc3354c1583e2 0x31f6033823698ef 0x2e1c37f840b0e0d) (w 0x20cc2ed8874970f 0x174c41d48d591aa 0x14d629a851a98ff 0x107a330c6610559)) (q (w 0x203a640c31d0432 0x136426e84ab081a 0x321612882329907 0x2f843ac4c8783d6) (w 0x1cc4576871697c3 0x1cc44d2871a95db 0x322602a812c934b 0x322e12b81af0469)))) (q (q (q (w 0x323613182670345 0x29d2647c6510451 0x91451f454d8a9a 0x28fc4f1839a947f) (w 0x1c34255870093c7 0x2f4e5e9877494eb 0x32463a6833510e1 0x324e1cd890111a5)) (q (w 0x1a1252ac69714a9 0x238a64ac4b70966 0x7a264bc229111e 0x20ca5b0c03716c2) (w 0xb0c15f4c998bae 0x89c1aa8c9b834a 0x17c42f48918993b 0x327e01d811e8bd3))) (q (q (w 0x32461a888d31921 0x872650c4b90e9d 0x175c3ed4ca38642 0xf408d4ca590e2) (w 0x130c04d811a994f 0x32ae04c80d49953 0x8a264cc5e31931 0x295426d48919122)) (q (w 0xb8413b8bfc94ab 0x2c0647f8b00995b 0x2024bac9750561 0x59c3784caf87ce) (w 0x10242364cb182be 0x25b64b688e288db 0x32ce43885d310c9 0x31c441985df10d5)))))) (q (q (q (q (q (w 0x21c42ea882c98e3 0x32de480839a996b 0x37a63acc750ea1 0x51c39e4cb98136) (w 0x32f610481a29977 0x2c4265fc5d910d5 0x21a2256c4ad120e 0x1d6a588c7df0bc2)) (q (w 0x1bc2660c76d0bc2 0x35a661c14702a2 0x307c3b74cc5802a 0x187431d82270256) (w 0x331e2eb87d8983f 0x33262f085d30fc1 0x1dd2665cba30ee9 0x9b2666c76d0ba6))) (q (q (w 0x1bca667c199033a 0x1d6a589ccc31626 0x2422661c7cd00aa 0x140c0d149099932) (w 0x18dc0d68c6c99a3 0x2d9c2eb892e98db 0x33562eb887499a7 0x17443ee4cd78bba)) (q (w 0x1c0266cccd70fc2 0x17544144cdb8baa 0x336e66d870c99bb 0x1bc266fc1430e89) (w 0x2d4412386f901ce 0x33862eb882096a3 0x338e2ed85e30fb9 0x33960a9814d0e35)))) (q (q (q (w 0x338c3e785dd105d 0x54c0b2871099c7 0x1bbc1308c3499cf 0x1c3a61ac151029a) (w 0x1cd2674c14d028e 0x33a6674871102b2 0x207a675c84f0345 0x1f7a676c71f08e2)) (q (w 0x11c43774cef88e2 0x136c676840d0e16 0x58c378470b89b2 0x21da620cc410e1e) (w 0x1c62676c73308e2 0x12ac5f14cef99de 0x33b2678c4dd09b2 0x33c6678870b0956))) (q (q (w 0x33ce0a881630e21 0x33cc379814d0ddd 0x203c027870099e7 0x33de2e88b6499eb) (w 0x1bfc40d8b95102d 0xd8a37fc71f103e 0x2d925cac18104c2 0x33246634cf98686)) (q (w 0x2d0c5c388b6998f 0x33ee19d8aa4916f 0x21d267ec00f13bd 0x1e925dccbb9197e) (w 0x32fe25084a30b26 0x331e6648cc710d5 0x29ac47282b71641 0x10ec4ac84ef17da))))) (q (q (q (q (w 0x26e64dc82be91cb 0x332621d8a6b817a 0x169267fc43b14f1 0x28cc2d24d0194e2) (w 0x33fe67f84f1169e 0x1bfa681ca3311cd 0xec5a18b87135e 0x122c3d084510246)) (q (w 0x312c23280f9070e 0x166460182b513ca 0xb0c26a8d030b2a 0x19ea15ac43b12b2) (w 0x1146473837308a6 0xd7c1ab88e50569 0x13c215ac2e905be 0xad4228859514f2))) (q (q (w 0x332417486030876 0x29aa15ac14d017e 0xad615a843b05ca 0x114621d83c11461) (w 0x10ec22885ff19fd 0x2e4464142b5856a 0x1c2c6788a751066 0xad615a89088dff)) (q (w 0x1192385c3451729 0x2ad423145138a26 0x239e0088ad691cb 0x122a4d7c05b15ad) (w 0xb7c61b4a6b86e6 0x9ec67d871514eb 0x2f40e089de972b 0x17fc22484f1186f)))) (q (q (q (w 0x320e13d8b9512b6 0x24ba15ac21f056a 0x10343844cc999ee 0x17444364cf1903a) (w 0x33846614cf790e2 0x33fe1138cfb80aa 0x2082681c055168d 0x2392682c81d0ba2)) (q (w 0x2396283838b108e 0x21ca683c2b519b1 0x173428c4d098ba2 0xc6c15983911526) (w 0x342e2e8892e8a33 0x1452686c1c1057d 0x13d428c4d0f8a02 0x18ec09580e10dca))) (q (q (w 0x33dc20584dd0d52 0xd5c6648d0500aa 0x180c05e8d0d05be 0x14660a682b51a0e) (w 0x111445289eb0879 0x2394500846309ea 0x17fc28c80bd0716 0x180c15a80bf09aa)) (q (w 0x1b9424d86ae8a33 0x10f41b68bb90dcb 0x6423184450916 0xafc4dc82751992) (w 0x13cc05f84d5148a 0x2ee463b86ae91cb 0x332467b8d030766 0x17fc47282df1a0a))))))) (q (q (q (q (q (q (w 0x13cc683814d017a 0x23963018519056a 0xafa67bc2751991 0x33dc0cf80bd11ce) (w 0x239c1604cf7948a 0x15641e0843c91cf 0x2ee40f78b2913a2 0x33dc16f8cc9017a)) (q (w 0xad428c84f311ca 0x6041b145199a0e 0x2f436848e5867a 0x14640cb819b05ca) (w 0xe2c23145199a0e 0x17fc6848cec99ef 0x146423882b5017e 0x11941d0848a856b))) (q (q (w 0xe2c465451988be 0x341e15a85c49a0b 0x1dd468387151849 0x29bc3ba4d09856a) (w 0x13c45ff4a6f856a 0x17443b88d11954a 0xb945b8833b14de 0x1dd468482df05d2)) (q (w 0x1cca15acd07056a 0xad416fc7190bae 0x1c342eb86f885cb 0x341e1a4836294df) (w 0x7ce6018cd103e5 0x255a668c343068a 0x2ff422f80d90896 0x2d4467f4d09816a)))) (q (q (q (w 0x18ec15f812b034a 0x22dc35480a10c3a 0x2d44dc48b789ba 0x15ec67fc59316a3) (w 0x33441b1826d0412 0x28840bf821f148a 0x22da2bdc2e50c06 0x22de5898b43170e)) (q (w 0x15ec45b84511211 0x6415f44518c06 0x114423380b508c6 0x2aba228ccd905ca) (w 0x9dc0f9457b8782 0x1c2c51081f3948a 0x99468348b7843e 0x154a557c199032e))) (q (q (w 0xd8c105821919fe 0x2abc52281f304c2 0xb940c2821f116e 0x7ce6638cd908a2) (w 0x1712172c4150ab9 0x180c3b741f383e6 0x7cc17382de88a3 0x91c55d41f3856a)) (q (w 0x22de2e8872e8abb 0x2abe0f9821f1905 0x22da641c3c1121d 0xad615a8733155e) (w 0x2abe0db81dd0a2d 0x22f615a82e71179 0x68a475c8eb0449 0x5fc1b14cd18e8e))))) (q (q (q (q (w 0x1b945a84cff867a 0x9d466481ef07b6 0x13cc30182e7148a 0x22f43648bb911aa) (w 0xad451081f3056a 0xdc048800483e7 0x1bc420a874c856b 0x1b262f18b9085cf)) (q (w 0x1576386855d10e1 0x2ec372cbeb0275 0x29160f9816d117b 0x2d460f980bb1a19) (w 0x1f5c20a84b91171 0x1be439d87db0fbe 0x2fc42ae4cc98bae 0x31042ff8cc910e2))) (q (q (w 0x15763018b51148a 0x33bc05d89e50d91 0x17fc0f9855d08ce 0xf84042455d99b2) (w 0x1ada042c56b0ad2 0x7cc0bb8569816e 0x2b4372455d8aba 0x15760f9855d02e6)) (q (w 0x2dc09b80f31211 0x15722b5c1f302da 0x10ec587455d86be 0x4dc09d80fd0d93) (w 0x7cc2b5855d0176 0x2ec59a813a81fb 0x3f607e81f30aba 0x1b6a2aecc3d0e11)))) (q (q (q (w 0x87c37a421b8436 0x1b6e2808c4c8ad7 0x20da372cc3519c9 0x13bc2ca46f5829e) (w 0x20de0b988fc8b2b 0x28a2522c16d140d 0x51c2564a2982be 0x2cd620683f2895b)) (q (w 0x2d4609b8ba50275 0x2e5a5d2cbeb11c1 0xafc5d280bb01ee 0x3f40f9835f0176) (w 0x7cc05d80fd16a2 0xcec0e08d10972f 0x277c15e8a7505d2 0x3f405d8b9704f6))) (q (q (w 0x2f2441640fd83e6 0xba62908aba83e7 0x2e5e37c81630e31 0x1a925d2c37b0761) (w 0x174c3824c3581ea 0x177437c4c3d8e1a 0x1be42f18700989b 0x20fc2e888429993)) (q (w 0x1dd40a087529a0f 0xcec19c8b649a1b 0x34561a183629a27 0x2fb249cc1af1271) (w 0x7c45fb4d17837a 0x337c3b24bf78676 0x21c2589cb130e06 0x174443b4cdf8ba2)))))) (q (q (q (q (q (w 0x346e0a087449a33 0x9ec278895b0891 0x34762ea882292b7 0x24aa68fc37b1411) (w 0x28aa495cb670bae 0x348621d89b7139e 0x348e05080e11895 0x210c692c5d70fa1)) (q (w 0x1eac07e88429a4f 0x7ce0f988308f57 0x1f7c3ed82e90fad 0x1f442f0883a85d3) (w 0x181407e8d069a53 0xbfc41c4d07839a 0x341c5ca895a85ff 0x34924adcd07186e))) (q (q (w 0x1eac4ad81cd01fa 0x9941b147ab8c0a 0xd841af8c6692b7 0x7c460e836286bf) (w 0x7ac0d14b9597ee 0x341e6068bb897ef 0x344453a4d2586ba 0x29d613d871506ae)) (q (w 0x180c1af8b951771 0xd7e3d58a7509e6 0x1eac1af8a751a49 0x2c9c13a892886bf) (w 0x264253ac1bd0576 0xd741ab8be703d6 0xd7c0eb84ff14ea 0x33641afc7ab0c06)))) (q (q (q (w 0x33bc5cb82e89323 0x9dc49542e98df2 0x24ae12a824f043e 0x1c346768bf11575) (w 0x33cc17485d710e2 0x264445e892b17fa 0x180c11c836104b6 0x1eaa174c35f0f56)) (q (w 0x1cca174c2e918ce 0x1f7a45ec7210baa 0x349a495c8770bae 0xba61af860505d2) (w 0x13fc494827719b1 0x6f415d81d7164e 0xd7c3d5860305d2 0x2c3c21d890883af))) (q (q (w 0x6ec11a8bc30502 0x75c1af87ab06ba 0xba616e88a083af 0xd766728ce70eb9) (w 0x1c621afc1630df5 0x1f3a3d5c7c902ca 0x280a4c8c5d50bae 0x75c3034a0380ba)) (q (w 0x3c462f4a7589aa 0x79c190897e9577 0x2e5e18f831b172b 0x219258bcb170aa9) (w 0x225c1a94be78bb2 0x34962f187e6912f 0x27642bb4d2b8f92 0x34b62ee87f493b3))))) (q (q (q (q (w 0x1fc21afc35f0e35 0x32ec3ae4d2f8bc2 0x34c62ee87cc9977 0x32ec0af81530e69) (w 0x1fbc0a9876a9977 0x20c42ea88769a67 0x9640d782309a6b 0x14dc01783b09a6f)) (q (w 0x1fe425c873c805f 0x33ee67d85c48a6f 0x34e60b381650ddd 0x132a69dc5d50ff1) (w 0x57437d4d3d8da6 0x2bca658ccb10e7a 0x2aac4f5406180c2 0xa6c15c4d3f8782))) (q (q (w 0xe3e1c784f28573 0x8d411b81d917ed 0x2ca421e89d09a83 0x1b542f9834e9a87) (w 0x1ad444386770d82 0x351e22580d69a8b 0x3526469824511e1 0x107255acd0f1569)) (q (w 0x270c3d24d0f886a 0x317a4e1c6d30b4a 0x56c3774d4b81ee 0x353e05c86b69a9b) (w 0x35460ab81610de1 0x263a6a6cd4d0e1d 0x25745a24d538156 0x2cbe59788789aab)))) (q (q (q (w 0x1be24f7c0b913dd 0x19409e4d57849a 0x15426adc0b91ab3 0x27a281c4ff0a06) (w 0x357606b80dd053a 0x35321f0c3e10aa1 0x26943d74d4d9aa2 0x1fbc62487ae9aa3)) (q (w 0x118a6afc75d16be 0x1fe26b0c013001e 0x5143784d638bae 0x1343864d65829e) (w 0x1c8c62287649acf 0x54c3f84c4599e6 0x54c3f34cf39076 0x33cc3b64d698ec6))) (q (q (w 0x1d8c0a287429ad7 0x1c6c0a0875c9adb 0x52c38741418e7a 0x245648a87e69adf) (w 0x13426abc16b1aad 0x2a2c27783e50da6 0x1ab4053888c9ae3 0x2fa627f8be89ae7)) (q (w 0x35d61b6836f0995 0x34e439181610e05 0x13bc1f28d3c9a73 0x241c2df4a8b9516) (w 0x13fc2244d3d881a 0xbbc5fe4d778342 0x5340538c4e9af3 0x35f66b08a4c9af7)))))))) (q (q (q (q (q (q (q (w 0x35ba6bfc5ff10ed 0x102c4164d6f828a 0xe1c46c4d81901e 0x13fc28086889b07) (w 0x1d140a287649b0b 0x8d265dccbb0fd2 0x24840944d8784be 0x2a6605e8a989b13)) (q (w 0x1fa26c5c245069d 0x2a121afcd3906be 0x13bc1c28a859632 0x363e57683549b1b) (w 0x2a26502827b1511 0x364638881570e69 0x2e409d80571a99 0x5046b78d909a9b))) (q (q (w 0x35be27184cc8283 0x277a513c447144d 0xba439949c5938a 0x23aa174c46708fa) (w 0x3a402a8d9183ce 0xba44f78bc70aaa 0x21dc3fc8863048a 0x175465a88210ea6)) (q (w 0x242449d867f0c02 0x289c26883e507b2 0x2edc2668c711ae2 0x353469d42e99ade) (w 0x1fe24f7c9ef08fa 0x2f1c69dc753028a 0x35bc17489ef0baa 0x4da174c4cd176e)))) (q (q (q (w 0x1c8451a80af12f6 0x5140ab815b0ec6 0x61c16e872092f7 0x2d142f387010b72) (w 0x19cc44f895d1792 0x148409f8c610ce2 0x342439049ef848a 0xb0c16782dd0f6a)) (q (w 0x179c2db85b908ce 0x19cc44f895d1792 0x27bc4bd8c610ce2 0xf6449d867f048a) (w 0x20b4268852107ca 0x35c43008a271052 0x1d0c3f3833518e2 0x203c41987cf1062))) (q (q (w 0x13345db8c9905d2 0x13342fe84cd0c0a 0xc6c13c8bf685d3 0x6fc57844cd863a) (w 0x19fe05e89de89a3 0x2aea4bdc0f11215 0xe4446f49ef82da 0x14d60d98534944f)) (q (w 0x2bc61c881bf0a39 0x59453eca7d1431 0x1f9440d87b30e3e 0x2cc2454bb79022) (w 0x2f1e5158465089a 0x2b22526c0591499 0x3c45cf4bc981e2 0x342617a8cfe97ef))))) (q (q (q (q (w 0x2c3251cc4471471 0x164c5824d6f8472 0x35c60f883191456 0x2ccc18f85931455) (w 0x2fa44e78d710222 0x7c417484c90c02 0xf6449d411198e2 0x28e42654be987ca)) (q (w 0x31c40888be91ae3 0x30046c64d939212 0x36162778d851386 0x1dd2492c2cf1249) (w 0x1954113805502de 0x2fc412281ad124a 0x1fe443187c710ee 0x7342ea8cb51042))) (q (q (w 0x364c3008d851212 0x5be30282e918e2 0x36166008a9915d1 0xba40b7827b1aee) (w 0x54c647416f9212 0x35845e4877500aa 0x36564108a2b0b26 0x8a464b82710ca1)) (q (w 0x1dd402a81531b2f 0xb3c6ca848b12f6 0x210c3e38877035a 0x175441087f910c6) (w 0xf642aa855103ce 0xba451c84cb07ca 0x364c0e68d751212 0x3656638816f1516)))) (q (q (q (w 0x2d0c1124d998c06 0x5fc68480810472 0x2c3c5e3848b001a 0x79c2c981a31456) (w 0x27bc4e18c770aaa 0xf9c1f283df1472 0xed25e3c27907b2 0x11b426b80a908d2)) (q (w 0x1a5447f812f07e6 0x79c11486590c36 0x15418d831901c2 0xed62758c3a8153) (w 0x6b405489c3178e 0x21dc3ba8bf10816 0x208443188430f8e 0x175465a878d10ae))) (q (q (w 0x35d42528a390996 0x31c40b78a8b1b32 0x36544f781cd067a 0x2a66c982e91212) (w 0xdd61ba83770995 0x122c0da8cad1805 0x31dc05e89c513be 0x28e42658a8907b2)) (q (w 0x268a1bbcc711aea 0x2a2236c44708a6 0x24240b7837506ee 0x5be0a785be8153) (w 0x1f021bac5fd0151 0x1dd242ec85d035a 0x324a4e2c39b02a6 0x2712544c165059a)))))) (q (q (q (q (q (w 0x1ccc32c897b11fe 0x9140d68a890446 0x1fe443188430f8e 0x79c2ea8cb51042) (w 0x2fa40e685fb0aaa 0x2a417484a51212 0x28e426583d907ca 0x17fc1ba8c711516)) (q (w 0x24cc1cd49c58152 0x31dc61887149267 0xf941ec85511212 0xdd40548a390996) (w 0x7ca054c9c518e2 0x19c4361834f0bde 0x6b41228521124a 0x36343cc882d1052))) (q (q (w 0x300457481110c02 0x1f3c4138c7105d2 0x1f9c16788331932 0x44605488310f6a) (w 0x25ec5e4848b1ac1 0x1546cb41f39472 0x6b40f987631ad2 0x2fa42aa879903ce)) (q (w 0x28e426583e507b2 0x35d454588231052 0xba43f382cf0222 0x32643e7880f18e2) (w 0x44605488310f6a 0x6b402a88910a15 0x2fa42aa879903ce 0x13ac26583e507b2)))) (q (q (q (w 0x1d8c4148a390a42 0x35d4545882d1386 0x444302860313de 0x209c63882e91062) (w 0x1ed464c87cf101e 0x7ce2fe81118152 0x1544f185ef127d 0x1c844bd87631ad2)) (q (w 0xdd63f382451512 0xdd4245c5fb1059 0x12945f48799035a 0x208c4148d710f9e) (w 0x31c417481f31516 0x1ed464c8833101e 0x4420f9c1110152 0x3612088c1f30bfe))) (q (q (w 0x192c62e41f3904e 0x1e7c31f861d034a 0xb6c16b86a90abe 0x324c1cd89e30586) (w 0x1c8448a848b048a 0x12943f383771af2 0x20cc3c188250a86 0x1e64407882304f6)) (q (w 0xba40f984cb17d2 0x32643e7811108da 0x1e6407e80a918e2 0x7cc41184cb17d2) (w 0x2a43e7811108da 0x2a664c82e918e2 0x255207ec9211911 0x4ea088c04d049a))))) (q (q (q (q (w 0x1bca0f9c0af14ca 0xd52174c73502b6 0x54c3b943759ade 0x54c3ac43779082) (w 0x222c630446d8f6e 0xba66b282e88917 0xade15b800f046d 0x2d92265c00f1715)) (q (w 0x8cc0e6478383b2 0x1f3e027870c8f33 0x243a412c1490df5 0x3c48e48918776) (w 0x245668f83f4921f 0x20fa48ec5fb10d9 0x11bc34249218bfa 0x5b456e49c388d6))) (q (q (w 0x27160b58a0682db 0xfd2480c90109b9 0x18044364a8b98f6 0x2e2e3d3824515bb) (w 0x2b2a5e3c88b0255 0x1541fa4bc9817a 0x101425484da97d3 0x30ee301886c9863)) (q (w 0x2d6a217c3d7085d 0x39c0954c7b9282 0x304e07a8c129933 0x4b23c1c2090f05) (w 0x32b602586cf8d9e 0x137268fc0b50f85 0x102c2434d658d3e 0x17ec43944879912)))) (q (q (q (w 0xdc0e48b249ad3 0x4ac11382250122 0xa2c31d861d025a 0x2c96250882e8393) (w 0x89404880370c25 0x18c44558c890256 0xbac541403780aa 0x258a0dbc1b70a62)) (q (w 0x17dc43a49019202 0xd540e483528bef 0x23409441c98cee 0x89a046c0a30186) (w 0x187464e4a839936 0x5c43844c9b8cee 0x1dc40b2872f02ce 0x2bc3974c9d82a6))) (q (q (w 0x1fd402b816c9ae3 0x1cbc0b18709193a 0x5646b8416d8156 0x2d920b6c16d0e9e) (w 0x1f726b8c2f505e2 0x2cc3974cd599aa 0x5b60b68771029a 0x2241ef88e906f1)) (q (w 0x47c08c84550196 0x98401d83450e16 0x342466c4d7590a6 0x35d404c8b6504ca) (w 0x4640158cf89b0b 0x35d46b88d8501aa 0x256e4ad8b6499f3 0x36166b880990226))))))) (q (q (q (q (q (q (w 0xac03b8d1516c9 0x35c467c8d8501aa 0x51c384874f1aea 0x4fc09b877102a2) (w 0x33e60b68c9d0fea 0x42c1b1807701a9 0x1e8446a4077821e 0xb45b283430246)) (q (w 0x35c442980d50056 0x43404c895a9a2b 0x1de6b880771a2a 0x33c4adcd6100fd) (w 0x21fc0444d158196 0x34c22f4d7181ae 0x34540918b6f1ae2 0x98401d83450e16))) (q (q (w 0x1c243a7885300ee 0x1fd409f8151028e 0x1de67c816d193a 0x2dbe07880f319c5) (w 0x1d3c0ae80570e11 0x1dc3b8813b16de 0x1de0b6813f19f2 0x58c3b886b70e11)) (q (w 0x5b403b872f029a 0x1ec0914077827e 0x5b6302883e82c7 0x130446a46b780ee) (w 0x20fc0ad8c9d8e9e 0x1c2435b87f500ee 0x51464e4ce382e2 0x1dc41f8ce30ee2)))) (q (q (q (w 0x13a264ec6b70fea 0x327409f8ce388fa 0x219a67cc077107e 0x3d466c4d158ba6) (w 0x7843404d7594b6 0x5c6ba84f30a36 0x8406f80d7002a 0x15457046818136)) (q (w 0x22ac54a87a7063e 0x19bc17581d50d76 0xa6c1a78b65068e 0x1cc03c80df0586) (w 0x47408d8321042e 0x48a570c09b0fea 0x35d62b6821b0432 0x219c04d8ae10d02))) (q (q (w 0x1dc40a285d30e9e 0x2f04211881d02e2 0x4fc67c84e5084e 0x18042fe86b70fea) (w 0x20fc4298c9d10ea 0x1a045dc4ae180ee 0x5143a7809b1aea 0x2f0421181710ee2)) (q (w 0x17f409f84e5084e 0x20fc35b87f50c02 0x338c4298c9d00ee 0x1dc41f8c9d027e) (w 0x46c06680888d03 0x13a4242803d019b 0x2d940398b9899c7 0x1e401d80df0536))))) (q (q (q (q (w 0x2f0404d811b023a 0x5143a78ce309ca 0x734340863d0ee2 0x21b45708239048a) (w 0x20fc09f88530c02 0x327435b87f500ee 0x53c485877080e7 0x1cc384815b0e9e)) (q (w 0x1d3c5b786b70fea 0x1c240a7815b0ee2 0x1ce35b87f500e6 0x1dc466c805715f9) (w 0x1d3c0b087090296 0x1fd4039872f02ae 0x1ce03b883f0d6e 0x2c9203bc1f1133d))) (q (q (w 0x79c47580e10926 0x1cc2a288670aaa 0x191208dc55b0766 0x4ac2a384930622) (w 0x187431d8037044a 0x46c2ba86cb0d82 0xfcc039878b1012 0x1516205861e8237)) (q (w 0x24b22a3c33518c1 0x11c426c461f8bca 0xe9c1d089ea8d03 0x1ade1238884874f) (w 0x1002442c0f70941 0x6ec15f43c7878e 0x2b8664085549217 0x354257ec00d0105)))) (q (q (q (w 0x25042df4b2595da 0xf5c52d4b6f87e6 0x129426d4a5b8aa2 0x29c0a588cc9733) (w 0x32760a58d729903 0xdd266eccdd10c5 0x77429d4ce383e2 0x32160f68c848a77)) (q (w 0x128a67cc0e9154d 0x13246534d518782 0x329e25584d88993 0x22244ac8950255) (w 0x9aa214c03d0852 0x2b926b9c199033a 0x2b9612288d300aa 0x2a2a6bac6310255))) (q (q (w 0x28ec11b81dd0092 0x9146404a8b8366 0x2bde2c28af69b0b 0x183a6c6c41509b5) (w 0x102c26e4d93850e 0x365e0df8c7c9b2b 0xb926ccc8ff1b19 0x74429442e5849a)) (q (w 0xb4e3d082d283a3 0xc62294c6211929 0x3dc58d462183ea 0x175c2ea87c90fce) (w 0x2dba6cdc7f90fda 0xa3c4bc4b6f809a 0x23406181cf0406 0x149a0e7c0c506aa)))))) (q (q (q (q (q (w 0xa3e1fe83ff0742 0x8c45bf821119d5 0x17fc0eb49798536 0x6ec52881d699d7) (w 0x16fc070831c83af 0x8e41aa866f0c62 0x206c161823112f2 0x18c3b7814f00ce)) (q (w 0x6ec6a080590e0e 0x1fcc427890b04ea 0x7c45f341d783ae 0x6ec4ef886d03ae) (w 0x213e44585be83af 0x75e0dd81d70581 0xd420e7c1cf06a1 0x2f40eb488d911a))) (q (q (w 0x25e66b687e683af 0x29463a581450fe1 0x2f9e3ef82cf0f91 0x88a672cce50fd1) (w 0x186451f4d6d848a 0x23ac186897e8c33 0x2f1e5e383529b3b 0x1546ce830b0622)) (q (w 0xc460288c6a8617 0xfc2185c2450615 0x12946bd43f187ae 0x186630c8c609b3b) (w 0x28aa6cfc49b1455 0xf044404da188ce 0x360e1b68d829b47 0x1aa26d2c1e71209)))) (q (q (q (w 0x154122839b0392 0x2d561668b549b4f 0x1540e486970235 0x1cc42888090f16) (w 0xb3c48d88e28237 0x36a647f84da9237 0x36ae166814b157d 0x35406c83ad1379)) (q (w 0xc640708d9081b3 0x122c09549bd972e 0x2e5c4de80e10642 0x14a400f448b848a) (w 0x1c426d84dd0732 0x188c47f822707ea 0x19cc33a88ab0d1e 0x118a00fc40d0cde))) (q (q (w 0x102c4574399801a 0x26f645a81288a53 0x208a0b1c07d02c5 0x1541fb4d9189b6) (w 0x1a3401c83b89b5b 0xdc6d6840715ca 0x36be02588f2880f 0x29c6d8c2cd055d)) (q (w 0x12c47889629b67 0x101c5f44db58486 0x9141aa866f0d1e 0x36de0f881cc880f) (w 0x18b2550c2e11541 0x128a6dcc239048a 0x1c324c0c4a11302 0x36ee11c82430112))))) (q (q (q (q (w 0x8c46dec2530345 0x33926dfc2751a6e 0xd7439187650296 0x22de45b873286bb) (w 0x1fe25eec3d717b9 0x206a672c871048a 0x2f4c3b24b5d96ba 0x32244a08dac97a7)) (q (w 0x203e2ea880e9283 0x2fd441e4dc19042 0xea42174b87970e 0x370e0f88552885f) (w 0x1f843a98c990ee9 0x1f5c2eb88629933 0x21ec6228dae9b8b 0x208a43dc1250e06))) (q (q (w 0x15a2411c7d10bc6 0x103c1fa4dc782f2 0x7544b981a29b93 0x303e0f88c0e9b97) (w 0x373620083d707fd 0xafa4d4c0191351 0x10ec4074dcf817a 0x9ec05e82c11376)) (q (w 0x19dc628480f9042 0x6400b89de98a3 0x35dc05e88e69ba3 0x203e40785fb04f6) (w 0x239e38a84f118b5 0x1a6447f84951b21 0x3244219866f0cea 0x263c6cd89a3027e)))) (q (q (q (w 0x181c07d84af0b86 0x2df40708c030682 0xb0c2a788d1063e 0x6ec0e681b50e2a) (w 0xb0400889930766 0x100c62d8dd104f6 0x7044d4840111ce 0x9ec05e82c10022)) (q (w 0x2f222e1cdd10e2a 0x170c6e883ff09ca 0x239e0088cfc8b87 0x79c50283b51ad9) (w 0x22221dacb7d053e 0x344462d832109d6 0x207c29083b5102a 0x1f9412288170586))) (q (q (w 0x172c58c43b599d6 0x206c38a8dd1076a 0x6ec0e681b5034a 0x239c2e1867f0382) (w 0x20621dac80f19d6 0x191a2e1c8210ba6 0x27841058dcb1806 0x2ab414d81d504f6)) (q (w 0x82e13d82bd0582 0x274218ac3151619 0x122a323c0bd086a 0x1540e4448b80aa) (w 0xde450f8a988cff 0x6d41768dce901f 0x22cc2908586902b 0x222633f86ca8b0f)))))))))) (q (q (q (q (q (w 0x2c82459c0f718e1 0x277c63881c109e2 0x323a4d1cbb9017a 0x34bc3e449a980aa) (w 0x10ec28984f0955b 0x268c66345139642 0x99417a83629347 0x1d740a186fa991f)) (q (w 0x20ea174c2e90e7a 0x332c2e9874b028e 0xc6c6a580f5199a 0x18146638c71027e) (w 0x1cac5a58ccc99fb 0x1d2c41d8159028e 0x352c6654b4b827e 0x300c5a585d31a23))) (q (q (w 0xcec19e83570892 0x18142ff8cfd0672 0x31c4663813f1772 0x1ccc0b8870c9697) (w 0x5140ab815b0eea 0x2d365a68a0699fb 0x1a9c278825709a1 0x1c34697c5fd0892)) (q (w 0x33340a9814f1086 0xcfc1a0892f169a 0x1fe467e875301ea 0x31c4663813f1772) (w 0x34bc3824cfd9696 0x2d346668cf3029e 0x3d419f83411096 0x31c4663813f1772)))) (q (q (q (w 0x2d2c67e85d30fe2 0x1cac0b887049097 0x5140ab815b199a 0x174c3f8884b0e96) (w 0x2d5a425cb4b19fa 0x6146474b5783de 0x6de13381b6991f 0x2d52264c1830991)) (q (w 0x53c6da4b558296 0x33f60a88d3c99e7 0x742697c13f1a99 0xc5c15b41d189f2) (w 0xbe1b7802e856f 0x7a69ec1531b4d 0x17c1fe401f809e 0xdc46c143fd8846))) (q (q (w 0x4460a781109a9b 0x7a017c42d005d 0x212c18d401f82ba 0x174c528415d998e) (w 0x33340ae80f51a76 0x2d2c4258c7113ee 0x11f453d415d998e 0x12c1218bc6885b)) (q (w 0x11941c884f09097 0x4a4050843b1642 0x29ea528c15d1772 0xb3c4348b4b8906) (w 0x2944318866f06a2 0x1efc19a8c9d0e56 0x2ee43f8886b0e96 0x3d4070815d1346))))) (q (q (q (q (w 0x31c25e3cc71198e 0x30a6bbcbb91696 0x29ec1398467011e 0xcb40e386410cba) (w 0x29c15683550406 0x1ccc16686ad1b66 0x5745dc85851aee 0x3d43a987f9060e)) (q (w 0x185c31388570f1a 0x2944318866f0c6a 0x268c5e385d30f8e 0x71e63880e1198e) (w 0x29ec2cc84671341 0x71c43b82cf0876 0x1f1c5288635113e 0x268c5e385d30ff2))) (q (q (w 0x71e63880e11772 0x80e17a82f10345 0x32b2139cad30f7d 0x19c4f446418486) (w 0x289c56182348cbb 0x17fc0df8b0f14f6 0x2c84278843b0c06 0x331a4d0cbb918e2)) (q (w 0x20ea4d0c9a10d4e 0x18c434f8b530c0a 0x1d2c53d8a5108ce 0x5744d080e101ea) (w 0x21ac5dc8c71198e 0x26945bb883a93d3 0x22a450f89cf10d2 0x12942298b2f08ce)))) (q (q (q (w 0x27a40e389c9093e 0x13c4498827302ba 0x10ec2cc859d1642 0x27a65dc89a318e2) (w 0x21dc4d28b771085 0x119c4548a1f139e 0x127c2528453165e 0x9cc0ae81c71392)) (q (w 0x167459084f11262 0x268c638843b0b32 0x5764f485d31772 0x227c399898b1afd) (w 0x119c23286350166 0x38453d839114a2 0x27a42e9815d1342 0x2c842cc84f10b3a))) (w 0x9cc6388bb90876 0x15d9346 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222849156487367541195838472202),(15,53337301812014360908795231627752177681),(23,72845750544066088493457553),(26,454634856505781752285016908601761049657410),(27,8377647825138995449960361045000223),(34,544755279439118145865691332752),(48,1085481321395208337),(52,125358218535071),(57,16241279009),(59,1058448728514699406),(66,8855504637145870639246),(70,708186330525489717430808944659),(73,34456821090472030252523530),(84,133605495619790),(102,36558171682005433899783182154179158156),(108,564567458592767445992035500180),(109,9187307295161499943048),(118,10551947470165694996494),(119,14206428078128464511811598),(126,195611453197918226425913270294),(136,34155069282441684479819793),(141,329429887464653593155921912945421123444767),(147,299598114081900267279946555406),(153,12215115830),(154,720663361889706126),(160,864778000343957537),(174,15704932383),(177,66498631664601462463430801),(180,716158662750707862),(182,133053859905632),(183,10551893430268634284049),(184,10671562897),(202,14905419600110310195234),(213,13208413748962376736809),(219,8892371075658583056529),(228,71946493676246668789299004826024402958),(229,1819518576525467666),(230,1425454),(231,239478555724302879372056982676053456799775627191435274),(232,277330306866150144393750085666),(235,1080966727188471920),(237,4868293345967603203088656224075916),(244,10994736881380184383498),(249,115459459637401),(251,1053944579131490446),(257,1026926830329102489),(261,1094477526070411414),(263,1094503917570736158),(269,16108069005),(272,3288653839),(313,15704965174),(320,1089973376687325334),(327,8412710712440176369806),(346,222849156487408076891086872599),(347,6899906540717217112215),(348,6973693518111768363158),(356,123617129618052973334986786),(361,71032804604059206840443037),(364,11806479223652350337056),(367,12483493912),(370,111225787599529899735916561),(371,8855139796093801996316),(372,864778000343892001),(383,15436873824),(384,5030515483387007369400132094394520),(385,1116994424628682904),(389,34155069282443334821085215),(392,963141229284181177200663519247),(394,851283145722814619),(403,29319845686888028321480733),(405,7084252354570109820987),(407,123617277192009961460531234),(411,2515266397298923014271456770277404),(421,7084391996402779259034),(430,1008911880251703329),(431,1008911879848984609),(437,14794739153262386675778),(442,11806704430571753766944),(443,9150593953745940783137),(447,179227241021511),(449,1089995918286594247),(455,133056142368967),(460,14496743561),(461,12987016787981905813536),(463,133605361328329),(465,133606300934345),(467,1058466323519627465),(474,133603213631566),(475,127007620407462),(476,12175328519691929477130),(483,1053962173465280654),(493,129207784546474),(496,1058470171273437386),(504,7564079388915934544008),(508,8892357580805170086086),(510,1013423729169129617),(515,1260136398395972121675823779675341625254739999),(524,1085496716705767622),(525,1026937277300465809),(526,1026944424327389391),(527,864795044317855900),(532,72845344589573134576918664),(534,133605764063385),(535,8855486617253091852491),(548,1117026313418735794),(551,1094503916765667503),(552,106113476198430),(558,118761349890119),(566,8264961087019841667105),(578,1026944424662892697),(579,279803768576604364068803043350),(581,463043376061025054576750100511),(598,3579078221848289452046),(599,123159933321309),(600,123315045737123898500644930),(605,2515266406971510306941989988876316),(612,8301958157414907936913),(613,100617059385495),(614,73450656103665879947215002),(615,34156139337730741036646417),(616,127005405601937),(630,194621209395299),(632,15705358563),(633,16242229475),(634,16242262243),(635,53199119357155448965939336),(637,13429788191944845393964),(638,4316799350066922192914),(641,15772459210),(646,36573843430029008950460454),(649,8966171582544116768918),(652,9150593983438795243670),(659,1026942225639629000),(660,299615645461932311582263738393),(661,59822521789457141373682874577469112358),(662,1121524408642306150),(666,1121523314097250473),(667,864776896872423488),(668,1117024664621465800),(669,1117024664621465777),(670,1080992019110232232),(671,1117020816129196200),(672,1117024664621220008),(674,34155733468823776454246414),(675,96718677764131256539545629),(678,130305953980587),(686,8929151952371149299727),(688,2515288693821595256373964144181282),(692,100616052662417),(693,1080969473349263407),(694,131957301805228),(696,34156139369260888915304480),(701,8670987648569691291822),(707,931039112868091517959456620582),(714,1099011915513651410),(717,1094498968963334326),(721,1058466873409683661),(722,1117026313418997970),(723,14757953769650516557876),(724,136905506963669),(725,1121529913046163637),(726,1058466322915647630),(727,136355885498548),(728,136355885252788),(735,10551893412126692425745),(737,15705161806),(738,12483543070),(742,131957033476281),(754,14352125398379102158906),(756,37783396393906147640672288),(761,7627097172625338603273428251639856),(762,1020100375767547252664519032864),(763,1089933789302071357),(772,1751936541212688394),(773,114363102060686),(774,14315123789751604543522),(775,2312442300355490579888528234397714),(776,1823994135250616330),(777,1842008533760098314),(778,15089887040847405711394),(779,3449143),(780,279807093454649707523289243680),(781,3514655),(782,3547439),(783,20605346391834527115220600851666583610),(784,8633923006042299809964),(785,3481873),(786,3514641),(787,3449113),(788,3514649),(789,3547417),(790,96768164479022),(791,3547421),(792,3383583),(796,8265118726203019632697),(797,3547423),(798,788217906391629969),(799,14647165183078376472610),(800,19646778751849431402987537),(801,14499591248083033849922),(802,15053101673180065120314),(803,120410819125431),(804,3186987),(807,3350827),(808,750248187656341085507639566350),(811,3481903),(813,34155991687194967395319822),(814,113811266068649),(815,12282380463),(816,1589801458478759958),(817,1400655222267117600),(820,3547447),(821,1058458625931321514),(822,3579064710499651502097),(827,3547457),(828,14647165200672710262850),(829,8634067138824709456076),(830,14942313105852063088706),(831,71946493708433412669367604883407241247),(832,12987052816778924392473),(833,102266997989527),(834,15052993570294320398402),(836,15571149026),(839,3383631),(841,3481935),(842,3514703),(844,3383643),(845,1085496717980950733),(846,11806208973589243494429),(850,869297544366366874),(851,1053945129088696474),(854,11806208974138932191257),(855,8855495625551522644155),(856,3481959),(859,11142342353119804121105),(861,1058448728514674830),(863,34156139261156903793066016),(866,7084261359569871495198),(867,127007485984943),(868,16309248143),(870,3416435),(871,14508844018487257410486286),(872,8412557571909225906326),(873,133605831188693),(875,1896081971361808440),(876,24181431311140196295327758),(877,133606300934298),(880,23879015370781403396653070),(881,8634058125577939419334),(882,54408192786748712834834463),(883,15237519564973598654478),(884,3416445),(885,55617229250801190030196872),(886,29319698112943136232964110),(890,2398328957001978265617),(895,871584749101432061770966245408),(901,869295894763380881),(906,133603213639863),(920,1116976274834137143),(939,8265010643666361106462),(955,36574286156395326617550880),(961,8929057396574412693618),(962,8265069139324829949967),(968,120960977158219),(971,1058459725644046478),(972,96768432914478),(973,23878056036510077672480790),(974,869297544366383261),(975,1094477526137757862),(976,1026942225773822109),(977,1058460275534569670),(978,1080993118353596618),(980,15503917215),(981,7084387477404552478753),(999,648586521364258831),(1031,1121521665769570487),(1034,16711606441),(1041,123159933567072),(1042,7084198277837396107289),(1050,4543799557155107736773363735101585),(1051,106113543643278),(1059,15369625702),(1061,19647258389713345988214801),(1063,11843165497286361038865),(1070,8855473083357954695207),(1072,9150621011629736509529),(1084,133605361385670),(1085,37221913397625977273618626792856477718),(1086,12322934001327489499206),(1087,125359158403281),(1088,113813011112078),(1089,128657491673142),(1090,990912328102273183),(1091,3383655),(1092,61312669742154085686137148401164484639),(1093,2629919),(1094,19647258430245742634549270),(1095,2548015),(1096,1040451924406165709),(1097,9150621011627119288416),(1098,19647110820264355939172366),(1099,19647258394225192691089440),(1100,1085492868750647503),(1101,29319698112935438443741216),(1102,10551974489564368805902),(1103,3449209),(1104,299615645461891771489036132384),(1105,3088753),(1106,9150593986187708997784),(1107,1094503917638443206),(1108,125358889861273),(1109,3383599),(1110,36573843403009611417452576),(1111,299615645461932312132019552281),(1112,36574286124865180886564896),(1113,128655411110043),(1114,2892063),(1115,16241590296),(1116,309521583996816496009782427728),(1117,103915862737067),(1118,14630977560),(1119,11437445227251558137903),(1120,1058466873409683663),(1121,74962256293719262832951494),(1122,133605428519114),(1123,14497218767),(1124,1026940026280878283),(1125,8412692695292820635790),(1126,19647073926779507122053142),(1127,11142297321521979711530),(1128,1094478076094898346),(1129,11806425149669892284448),(1130,1982682),(1131,8670739917045080899614),(1132,125358017396889),(1133,15705260218),(1134,1008911880251637793),(1135,127558852591791),(1136,100615985512590),(1137,11437526296992653131814),(1138,7121285486749087408273),(1139,133603213631631),(1140,14027399318),(1141,14508844018487257410519054),(1142,102266998014131),(1143,7490080713748104462364),(1144,1445681871819423758),(1145,14508844000472858901004302),(1146,12323339334091253866510),(1147,19647258394216945615552526),(1148,851266649557827642),(1149,87971601793177),(1150,87971601784974),(1151,3514721),(1152,240186966941167111731060932625),(1153,1445708812874547232),(1154,24181431311148993462222862),(1155,1292586425543950368),(1156,1786042),(1157,101167352111254),(1158,1080992019110232231),(1159,16242131087),(1160,15100510272),(1161,106113543651481),(1162,12323397862743259406350),(1163,3383607),(1164,36574286084320138514333728),(1165,36572404367797585294180384),(1166,136905438937200),(1167,1292563332980850710),(1168,136905438937184),(1169,2547999),(1170,1042418959786412277015595376678),(1171,1040432131183337622),(1172,1026926829993599151),(1173,16644522104),(1174,14315123807345938333762),(1175,98967590600828),(1177,11179235868758369755168),(1178,1589797059895279630),(1179,29319845722916825407553568),(1180,8670811988390934077609),(1181,1062978718233223343),(1182,1094504467595583658),(1183,19647258394225192422604814),(1184,23879015370789649801011222),(1185,24181431293125797785845777),(1186,1085494517078286505),(1187,14832607381),(1188,127008090243279),(1189,1044962120432017583),(1190,1040432130981970062),(1191,100617327722526),(1192,85766269542459),(1193,100953275647418391828496463),(1194,19647110820264355939139598),(1195,116560246309013),(1196,16309330130),(1197,7969786161347605659784),(1198,3481969),(1199,8855301948225745174700),(1200,127007553347726),(1201,11806208971939372072977),(1202,986407079945748630),(1203,1116998273120780461),(1204,8486484158686758821927),(1205,103366643761203),(1206,767579650770084912868771586086),(1207,13893189774),(1208,65289669010057027776749704),(1209,102816753819802),(1210,16624574905800796888285198),(1211,15503868054),(1212,8043645194137707954209),(1213,102815008792729),(1214,13872496542762679066649),(1215,19647258394225192691040270),(1216,8265127745504016564378),(1217,1441255788969918496),(1218,29319845686869884500394006),(1219,990912328639144095),(1220,103916332564659),(1221,13872496542762075086873),(1222,13208332681418425950255),(1223,113810192195734),(1224,14631256189),(1225,1058466322848465038),(1226,96718529974000387191210001),(1227,1058448728581857422),(1228,279794095952431733781381193750),(1229,19647258430258388293386262),(1230,103915594293390),(1231,96218677321870),(1233,15704973490),(1235,118761148981398),(1236,31074314865996031844367802333183344671),(1237,133605361270938),(1238,3449191),(1239,125358218330257),(1240,1040456872140914830),(1241,1058469622188712090),(1242,1026944424931451080),(1243,1058469622188753101),(1244,115461070446742),(1245,1720487),(1246,1589788262728417302),(1247,1026942225169916054),(1248,932356185285451857),(1249,123314123386405014953541657),(1250,986375740105826446),(1251,14094508182),(1252,120410617782426),(1253,8855301946026721869968),(1254,123709353934998),(1255,125359426838732),(1256,14094557334),(1257,986407079274307734),(1258,1085496717511073962),(1259,1116998273120706712),(1260,34155991763778153507848224),(1261,15638012054),(1262,1693488158186733624),(1263,1094477526070509718),(1264,1094477526070542490),(1265,279807093454708262015361998880),(1266,133605361385622),(1267,1085496717980852429),(1269,1058466322915647686),(1270,299615645461932312131952443417),(1271,106115422740637),(1272,29319845686895725909377038),(1273,16926990841650492131688462),(1274,11806479192865420607517),(1275,986391685037965471),(1276,29319698112917294823981070),(1277,8855495625552529318092),(1278,8412665670396320243912),(1279,936845490254913676),(1280,127007687565462),(1281,788217356233130129),(1282,1099011914909311159),(1283,986376289995956366),(1284,14497136663),(1285,133055538471123),(1286,1589814654229102662),(1287,29319698112943136233275424),(1288,102815746965565),(1289,1292563883072307222),(1290,29319698112917294823981078),(1291,13577312604388730871887),(1292,96718234826095207838384153),(1293,1085494518957400233),(1294,12987052816778052313120),(1295,136904500256972),(1296,12282306713),(1297,6789122479188201341073),(1298,15503917239),(1299,15571148975),(1300,4612122915974116999197),(1301,1769682),(1302,13960339658),(1303,11806479192865622130720),(1304,14094557386),(1305,16443416786),(1306,123705729687694),(1307,34155991687204313848217632),(1308,1810645),(1309,1040428282691272873),(1310,13356171447),(1311,111225344855148633803726895),(1312,14094090329),(1313,101167352135847),(1314,986394431937814670),(1315,2515308503280075497729613917339700),(1316,13208413754460270772294),(1317,824256049930616982),(1318,7674633752569162375308),(1319,127008761307302),(1321,1855536378965262368),(1322,1069686582993772866731728175118),(1323,869296444452053046),(1324,1121529911972389045),(1325,8707921672962785812686),(1326,101167352135719),(1327,120411020501142),(1328,36573843362462369485094944),(1329,544757697290793403921059741836),(1330,14094090383),(1331,7748465777505060724878),(1332,1026932878515363993),(1333,9150593986187239162008),(1334,1094504467595583690),(1335,12483428368),(1336,133605831155925),(1337,118760544854169),(1338,136355549470817),(1339,15503868057),(1340,15503868087),(1341,16309248216),(1342,2292152473388800892537029227970585),(1343,4464548965583463874585),(1344,11806479192865622065184),(1345,91280651564806763794784270),(1346,1040455773233684678),(1347,127008761258167),(1348,279803768724178326555627741209),(1349,100953829121806994521063503),(1350,14094483479),(1351,14093443095),(1352,8670987648569556943002),(1353,15503917206),(1354,133053592027315),(1355,1089973926376063130),(1356,14497161399),(1357,8929070911221921120426),(1358,11437508310082001494038),(1359,1950157048700657686),(1360,842273747780182166),(1361,1058449279075893421),(1362,8966176069101918019757),(1363,10551785325185745502233),(1364,130306826453197),(1365,8412701700842472407194),(1366,128655746875456),(1367,1040455771018895529),(1368,824246703410585742),(1369,8412701696994047139994),(1370,9150666051479267909830),(1371,63169953139549035506647062),(1372,1589832797848731696),(1373,102815075917981),(1374,1094495120471482569),(1375,16926990841650492131713038),(1376,544759208448090440205664985228),(1377,1117024664621359281),(1378,111611974123661),(1379,614091710584585833374241325254),(1380,10671571086),(1381,14497210518),(1382,2150183023526277184971203076702218),(1383,1058448728716075162),(1384,309514329630138468605683433504),(1386,12214755382),(1387,125358218330254),(1388,12214558774),(1389,14631223350),(1390,133056007389296),(1391,102266796220470),(1392,581892876302411263828397621402),(1393,123708346933398),(1394,279798327561762288056119066655),(1395,117269494144196338226946082),(1396,1026944424931295389),(1397,4612122915974116933661),(1398,1116992773347090489),(1399,102816485294234),(1400,15503999151),(1401,1085463728873414798),(1402,1058449279075868826),(1403,1058472369826644083),(1404,1094503917571219669),(1405,12214255646),(1406,7674741847755775393932),(1407,936862535235526815),(1408,1932165742687092768),(1409,1094478076094881962),(1410,8670987648019868377263),(1411,819754099772031030),(1412,8264961087019103297561),(1413,7121294492848293650486),(1414,11812593834),(1415,1720463),(1416,136355146842232),(1417,1008893188419747873),(1418,13960339601),(1419,128457039213589584102948912),(1420,14497136807),(1421,8670996655768945770638),(1422,1094498968359354550),(1423,1896081971361939512),(1424,133605831172274),(1425,133605831172277),(1426,1116998272919207993),(1427,1040432681274704047),(1428,14295883926),(1429,8929093429220057890970),(1430,1040450824424702118),(1431,73450766964291902237212876),(1432,11031603344631304355874),(1433,8855495625550381531290),(1434,12322861933837510909966),(1435,15503999119),(1436,13288783961),(1437,127008760971415),(1438,101167352037535),(1439,8486511180284925698087),(1440,4178636939804741314811721683304474),(1441,927828394320977935),(1442,13577312602188029632529),(1443,34155733468823776722681870),(1444,62871706577752443885592712),(1445,136905506906265),(1446,986376289995956378),(1447,134156727894235),(1448,1089973924899578006),(1449,12987070831177165439005),(1450,2398324453952106733582),(1451,1085496717980688557),(1452,1058472916629209118),(1453,12322934001327489499150),(1454,8855365002462174257199),(1455,7600923336362504347663),(1456,262463237744544754235691196434),(1457,8929021365024385925136),(1458,1089970077414260850),(1459,837768498281513018),(1460,986391134678106271),(1461,102816149790893),(1462,56523923687580202316316702),(1463,24181431311140196295327761),(1464,810742502202261534),(1465,864790096045736000),(1466,1117026313418776754),(1467,36574286124867380446691360),(1468,1094503917571063974),(1469,1094503917638443174),(1470,102816753819818),(1471,101716571013289),(1472,7969898751338826875028),(1473,837765749569536142),(1474,842269349196808334),(1475,1080987069696835665),(1476,119857237205085),(1477,8929237537256743903281),(1478,1013397337601654926),(1479,9150287705671201398812),(1480,9150566928848098377817),(1481,1117020816128934038),(1482,57128054056024804384047118),(1483,463043377573595008880301309966),(1484,1585388571379499040),(1485,56524034363536096271450254),(1486,1053962723422486682),(1487,11745353882),(1488,120409074032799),(1489,1008892086759727135),(1490,8560262142083443261511),(1491,986391685037899935),(1492,8670996659068286476442),(1493,13355966618),(1494,118757927370902),(1495,53199082463666751791022216),(1496,68917073743777711762178193),(1497,11745362079),(1498,1058470170803527855),(1499,39881383643388025501506792008601681967),(1500,1982698),(1501,127008761053359),(1502,96768768680081),(1503,56523923687580201645121566),(1504,1026944424327389329),(1505,11812593815),(1506,1008921775722152029),(1508,14497210551),(1509,111225640025577860217970735),(1510,8892141388778314014750),(1511,1085492868750647441),(1512,990912328639144093),(1513,1008926173902381086),(1514,1094503917571219657),(1515,14631026718),(1516,68916298818366239090573448),(1517,7121262966551994310710),(1518,129206643695786),(1519,1026944424931451097),(1520,7600878300365559554063),(1521,927820696397815889),(1522,7600761199081552486428),(1523,9150449853946866901047),(1524,12322785372643577421855),(1525,12349530255),(1526,9150666051479267508390),(1527,106113476067358),(1528,1117019159747502185),(1529,101167352111263),(1530,8265069165717538734161),(1531,102816082550941),(1532,9150639029324163661929),(1533,1116991675178483832),(1534,101167352135833),(1535,9150679559526753444023),(1536,1026944424931434653),(1537,124806650757288),(1538,8412557571359201657000),(1539,8929151952371149840465),(1540,8412728727938801459403),(1541,13872496542763753201720),(1542,129205167063215),(1543,1058452027854938273),(1544,990912328102273181),(1545,68916852234211894783967389),(1546,1058448728514674833),(1547,8412557571909225906343),(1548,1026942225169875094),(1549,102815746203699),(1550,1080993118353236138),(1551,8782877617357913024862267493269518),(1552,1040432681274720431),(1553,13208413754460270772262),(1554,133051511185438),(1555,8671010152272834715817),(1556,133605361385543),(1557,129207314809039),(1558,129207314800721),(1559,8375664084311025746090),(1560,12986944727088460570656),(1561,19647258430254539801411598),(1562,986394433817034909),(1563,133606166454455),(1564,8486430115490425069607),(1565,133053859905648),(1566,15704653840),(1567,15704998003),(1568,702645114417979425),(1569,69518842685763405895426071),(1570,1008893188151312417),(1571,1008905284121591904),(1572,255032272593907155633241767950),(1573,1094500068474699926),(1574,102264246001680),(1575,279803768724178316658479456278),(1576,15975173134796753993745),(1577,10551749296938616569873),(1578,15705309280),(1579,15034171488),(1580,16309248089),(1581,1094498966815842487),(1582,747805852612901954708832616486),(1583,10738720922),(1584,11806425149670160719904),(1585,1117026313418793143),(1586,13893189713),(1587,101167352119471),(1588,1085496716705767594),(1589,117570471175457090184601610),(1590,10588894999310626013198),(1591,129206173704365),(1592,1917146),(1593,14631305280),(1594,9150404801458388541468),(1595,1058458625931436205),(1596,1117012562409168989),(1597,10588940058398791647246),(1598,113811198918822),(1599,128657893859424),(1600,2398324453952576544793),(1601,1058472920723620047),(1602,1058442131310518414),(1603,842269349196734606),(1604,10551893420373096783894),(1605,824254950418817166),(1606,1085492866602901649),(1607,869298093518168209),(1608,96722920708922994317451296),(1609,279803768724178326555694850080),(1610,123314123386407213708361757),(1611,299601136580997818180438376462),(1612,86445059002895917297958926),(1613,1072111387911702669827462397966),(1614,2398346975798534291481),(1615,66497856833787026402918545),(1616,8928926761944420720733),(1617,8707655931444491026493),(1618,16107651184),(1619,12987070831177367224352),(1620,66196547657538609962229900),(1621,55617266144289887205113992),(1623,66800826302568819349110920),(1624,864776900026572833),(1625,16108044400),(1626,16107913328),(1627,11843318655411913613344),(1628,65289853400915678606860424),(1629,1008911880251736097),(1630,1026919682966642856),(1631,73451099037210425460940954),(1632,128655343992862),(1633,7600896314764337471503),(1634,7969745628951496261768),(1635,1917114),(1636,119859250855952),(1637,1008893188419584033),(1638,15704768542),(1639,1080963428250927248),(1640,810742502202245148),(1641,102266662387880),(1642,16241868914),(1643,1982523),(1644,1982650),(1645,14630912016),(1646,15436824678),(1647,16107069552),(1648,13825065019),(1649,96722736381154319414001696),(1650,1080969472007086127),(1651,711652310518341665),(1652,711654513232846881),(1653,1581239),(1654,1116976278793887833),(1655,9150422813660022513722),(1656,8929151952371149709393),(1657,2398328957002448101393),(1658,8043708236831480209423),(1659,127008090218646),(1660,10551947467966604615705),(1661,927843788423290895),(1662,3579082724898160984081),(1663,7121285486749087408281),(1664,1117026313419038930),(1665,279803768576604378913216659487),(1666,8523422702080093708430),(1667,133053457760431),(1668,7121285482350571135129),(1669,98967590600819),(1670,711654511353274393),(1671,8412728727938398822607),(1672,67707926414584620285657121),(1673,8929093430319905046642),(1674,133056611459186),(1675,74962256293718160435437736),(1676,16643981427),(1677,8264843959342521901081),(1678,123159933067360),(1679,1089955232597557302),(1680,1094503917369958619),(1681,1094500068473659415),(1682,119859652853819),(1683,15033909344),(1684,128657894359136),(1685,119859653853248),(1686,133053792387131),(1687,716158112859955233),(1688,113262180851790),(1689,8486367051903113371681),(1690,16644784248),(1691,1085468127255675049),(1692,1008889889078911009),(1693,864776898683871263),(1694,18777373921610477701906416211834716191),(1695,71032804604059206840533146),(1696,68915671633582329186009230),(1697,133055538389142),(1698,888878731603387024313852297264),(1699,65289853522512868277403784),(1700,34154552733070276633559054),(1701,120409073909919),(1702,1646745),(1703,10738720913),(1704,1058466323049865370),(1705,113810192195737),(1706,15680241426590918516753),(1707,460562359745172693794660237361),(1708,113810125045910),(1709,13892837530),(1710,65289816399338940839149704),(1711,38219483530618670629929661365341126678),(1712,1769615),(1713,12885426235),(1714,1855536378696826912),(1715,648586521364127759),(1716,133057081180274),(1717,8634085138376321482785),(1718,11142342363015744405542),(1719,11745443889),(1720,37887480728195765903539943364824760456),(1721,1080969475833340078),(1722,1860004240370647054),(1724,136901480038553),(1725,279803768724178321057532600345),(1726,7969930276536218427532),(1728,8855419053355559501905),(1730,34154552728566677006180377),(1731,1085463728604979342),(1732,16926990787607296603275286),(1733,11806425149670160793647),(1734,12987016787981905428497),(1735,96723215973969593341706272),(1737,2312442301262406305528384630046738),(1738,12987016787981637378080),(1739,127007485976746),(1740,15827815375333176377361),(1742,547203653097566359689537773593),(1743,120411020419227),(1744,1720409),(1745,1058466322848489614),(1746,51684530623402246461054990),(1748,1932097572630560800),(1749,2398324455051618361358),(1750,12322780866295170981919),(1751,14508844000472858901004305),(1752,11437274089914821189654),(1755,129205167022126),(1756,747675611052908593),(1757,515031418541203677887104163887),(1758,8892357563210970554536),(1759,596756014607177867081553363110),(1760,14631419982),(1761,1062978719843836079),(1762,15436562534),(1763,123707340349585),(1764,12322933991431280402446),(1765,8412557572458243481754),(1766,113813212414094),(1767,12349530278),(1768,133604018970807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574500,get4 s2574500 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574500 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333407b8ba10d4d 0x5766638c7102ba 0x71e43485d310ed 0x72a0b4c0f302d1) (w 0x4b20e5c08f0cfa 0x1b143ac467d98f6 0x24c621d89768d8b 0x2dda4bbc41b1629)) (q (w 0x341458c49a185aa 0x26965278b370716 0x236e4d1827b11b5 0x1c324d1cd670ee9) (w 0x154027877502ee 0x1eae3d587d093d3 0x293e6748d1b0e45 0x1a063b286810ee5))) (q (q (w 0x1ed2119cc1d0465 0x1f1a528c721014e 0x210c43b873312fa 0x2e8664381cc95a7) (w 0x292a0f6c1ed1619 0x7ac11b4a4b83a6 0x2f1e0248b43039a 0x1245e380551741)) (q (w 0xdde1bb87f69743 0x1eb2362c6c50ee5 0xb3c43747f797ce 0x1dca5e3c7c10fe6) (w 0x23aa5f3c76b1816 0x2fd263dcb430ad6 0x36625fac3f316b6 0xd4c35f86750bda)))) (q (q (q (w 0x7643cf4cad849a 0x3f20d7c1af1272 0x260c18c4939814e 0x1e143b249838cde) (w 0x14a616a85288f0b 0x254439d83350fc1 0x6b456c896892a3 0x3fc08e4d1b99ba)) (q (w 0x35de12c8dbc9acf 0x35dc0dd8b0f0469 0x25642cc82770c0e 0x256667585910c02) (w 0x1f1a696cd2d0f91 0x178c3ea4adf95be 0x56c3814d7f904e 0x56e65887450fd2))) (q (q (w 0x32c642b85d70fa5 0x360e48483a319b1 0xb7c3d581651ac5 0x1fcc20587e49b23) (w 0xdec23f88789b33 0x1f326cdc90919b2 0x2ac0b44ce199c2 0x36446d3c1530b8a)) (q (w 0xfd4347869f09b6 0x242443887f90816 0x369c3d54db39a4e 0xfd4347869f09b6) (w 0x175c3ed87c90816 0x1eae69389091b66 0x4fc0a98a070b89 0x17bc2ba4da79212))))) (q (q (q (q (w 0x13ac287822106a6 0x257443e83b30f4a 0x1a8c33b868f110e 0x369c1cd86a90d3e) (w 0x1f843ed87c90816 0x36ce0248cc7094a 0xd542e282a90251 0x128c11080e101e6)) (q (w 0x1e94275858f0a1e 0x1a3c443887d0766 0x1aa434f86770c76 0x21c43fc8da70736) (w 0x24242528db30bae 0x37122c7c049198e 0x134c3d5858f165e 0x173c2ff85fd1a4e))) (q (q (w 0x24242fd84a519b2 0x366c1b8836f06da 0xdc623f8ce11b06 0x13ac2c88a5d0a1d) (w 0x221c43e83b30f4a 0x369c26d869f0d1e 0x175c43887f90816 0x17ec2528cd91b66)) (q (w 0x163e0248ceb198e 0x163c6e284ef150d 0x134c23f85cf0f56 0x17ec2528cd91a4e) (w 0x366c1b7836d198e 0x2b7c6758ce11b06 0xe9c55e437186e2 0x33642fe8371074f)))) (q (q (q (w 0x3e21b8ccc71212 0x24340cc827d167a 0x114c2e785990a7a 0x13bc1bc89810872) (w 0xf043d284ff0f42 0x14f41ef8a2c8a7b 0x21fc516453d8782 0xf043d284ff0a7a)) (q (w 0x331c48485fb19b2 0x3394193453d86e2 0xa34306458f8ff2 0x144083808b0c12) (w 0x171464c80e70252 0x1d4c3c6880d1962 0x2fcc56f408b8bae 0x39e0b882df059a))) (q (q (w 0x18ec31783510116 0x924354870d0cee 0x7341cd824d0496 0x163c0af8951064e) (w 0x1e843a985ff0ff2 0x242425285d710b2 0x17ec652840b06e2 0x22e29e8ce11a4e)) (q (w 0x32b40e680e70df1 0x32942ff87c90a8e 0x8f42ba40e78fc2 0x102c07341078abe) (w 0xe6c35486770e76 0x17fc3e440e7994a 0x39c193c9f5051b 0x1aa433b873b0fc2)))))) (q (q (q (q (q (w 0xa32073cca50736 0x1842073c0e712a2 0x4aa071c0e501c6 0x183407189850622) (w 0x2b7a071c2c5032a 0x9240e680e318ce 0x34f41a882390496 0x17fc3e4895106a6)) (q (w 0x19dc31d80e70b8a 0x102c658839b0d52 0x1dec6708d27194a 0xa32071c73b0f96) (w 0x1e8439d80e302be 0x349c29e808b0faa 0xdc448485fb094a 0x16643418c188117))) (q (q (w 0x3364269843908a6 0x24244da808b0f42 0x17fc3fc40e390b2 0x1aa433b869d01cf) (w 0x92616185d70736 0x1fe4146c2f705bd 0x3384124815f02b2 0x38c1df83df145a)) (q (w 0x26d43a98d270116 0x331c48484a50f42 0x175c42c85fb194a 0x926063816881c7) (w 0x844619804909ed 0x6b412481190642 0xec31e81cd048a 0x24bc56f80f3005a)))) (q (q (q (w 0xbbc17985c50e1a 0x36440a9816705f2 0x242409f85ff0ff2 0x46669382c3194a) (w 0x12402e812b0b89 0x28c17782de80bb 0x144635861115be 0x1712051c12b130a)) (q (w 0x1c3402e80a3138a 0x93412581950c1a 0x7341868323064a 0x2424649835106aa) (w 0x175c3c6880d1962 0x18ec33b840b0586 0x464073839b0d52 0x17669385d7194a))) (q (q (w 0x37142998389114d 0x129466c84d300ba 0xdbc1b685fb198e 0x17667080e306e2) (w 0x172051cc291211 0x336407183a70bfa 0x28a02eccc71212 0x1a7c34783f508fe)) (q (w 0x194670840b0736 0x28e6528cd90092 0x19dc1aa8d57140d 0x29143e4839b0d52) (w 0x38c6d187cc81c7 0x242425287a10146 0x1f542fd8ca5198e 0x22c1618d2700ba))))) (q (q (q (q (w 0x1aa433b83268147 0x1f84670839b01c7 0x466652806501cf 0x16b420180e309b5) (w 0x1f846638909094a 0x22c1618d2700ba 0x28c39d811901ce 0x1742fd8ca5094a)) (q (w 0x28e04582c31a4e 0x564073c28d0f91 0x2ac06b411982be 0x122437c802d0492) (w 0x17fc3e48d9102ce 0x4fc08c873b0f42 0x1743ea89090146 0x39a051c08b1a4e))) (q (q (w 0x2422073c153029a 0x1e8423f8cd914f6 0x466484805d0faa 0x136c3e684030b59) (w 0x30b43e641958736 0x129434f839b09b6 0x17ec6528cc71212 0x22c05185c501ce)) (q (w 0x4b2124c05d1a4e 0x242466c812b1a46 0x28c2e280e70faa 0x18c402e8d270116) (w 0x38c0ca42498492 0x46439d82490092 0xb0c05185c501ce 0x24242528d270116)))) (q (q (q (w 0x1f842fd8ca5198e 0x1f6a02ec5fd00ba 0x67c669408b8816 0x287a051c1a10336) (w 0x17466c88c5077e 0x29ec0518cc71212 0x1d4a02eccd91212 0x38e39d80a38bae)) (q (w 0x136426e84090961 0xd4c01b866e81cf 0x1c4416e8772806f 0xb0c15e8bfd0176) (w 0x94412b8b708233 0x323a124cbbf032b 0x33a2146c6050eae 0xbce3b2835d067a))) (q (q (w 0x18140a0833f0491 0x9e446a424985e6 0x2bd40ca80f50632 0x87c66688d7181a) (w 0x2fba124c249060e 0x926124814119d2 0xbce1b182f116d9 0xbcc19c833b16e1)) (q (w 0x3332146c25b051a 0x18043b742f3981a 0xc6413c8c248623 0x87c3ba8ccd11ae) (w 0x2932191c195060e 0x10e449d8bc10436 0x17542cc87630936 0x1dd43b485d10ee2))))))) (q (q (q (q (q (q (w 0xa541518ccd159e 0xbcc12f81950646 0x4fc124828d1976 0x147c00e8ba4832b) (w 0x1a4c5a280711b92 0x934207895d0c46 0x37414e80d6803b 0x926138815c80e3)) (q (w 0xa363d7814f0ded 0xa563f3814f0e01 0xbce3b781450e99 0xc8e63a81450d89) (w 0x1cf2192c2450ae9 0xb5416e873919d6 0x85c10688d0864f 0x15d42f684da86df))) (q (q (w 0x19cc33a895d11fe 0x26ac054437186aa 0xc9e193870e8713 0xe9e5dc827902b9) (w 0x23fc6c6810300dd 0x117a081c4150c4a 0x2a12204c43708ee 0xe16277838517aa)) (q (w 0x1c3c391815f0e35 0x114e2e887f88873 0x358c3e444898fea 0x14f63648c728963) (w 0x1d622afc3391605 0x171c55a428d851a 0x2f541bc45158a2a 0x174c3f8458f95f2)))) (q (q (q (w 0x173e0108cc48b23 0x47a304c0570269 0x3cc5a646258542 0x18f602581c88c5f) (w 0x1a0e40487710e12 0x1d2231ec2430c79 0x373a37cc863066a 0xa543b145c98b92)) (q (w 0x1eae46d88d4852b 0xafc16081e11809 0x86c2a845018a02 0x3c305421b958a) (w 0x350c4c98bb88c17 0xfb402e83b517d6 0x2f242e5838d017a 0xd4411c8ca28fab))) (q (q (w 0xb8465547f186aa 0x24363648ad691b7 0xfb45dc83b5198d 0x140c3238898938b) (w 0x2422323c3c1145a 0xfb432388d5076a 0x267c0e64647938a 0x57413d8cc6938b)) (q (w 0x2f44e84a079772 0x181c20e89ea945b 0x274459483b5087a 0x33ac1f680bd071a) (w 0x2f44864a458faa 0x191c5228cd91212 0x28146bf4647940e 0x141428183c111aa))))) (q (q (q (q (w 0x140e503864709fe 0x160a323c6b50a1d 0x8c2486c3df07ca 0x28160dd81eb04a6) (w 0x1fb43b481450e8d 0x25e42ed80728ed3 0x109c1bc84350812 0x2d422f82e90856)) (q (w 0x1da40a08cbb08fa 0x17544bc442799d6 0x34ec3b484e9136a 0x4fc0a0847d084e) (w 0x35723b4cceb1976 0x117c2238769074a 0x2d4571847d09d2 0x50465d813f084e))) (q (q (w 0x1c5419143a599d6 0xc8e65d85fd0586 0x25440e6823916d5 0x109e1a88c9106aa) (w 0x9ec3b4c5d10e9d 0x38c6e78a430ea6 0x2b3c20f8af49487 0x1d0c2ea8752948b)) (q (w 0x1d0c21d8768949b 0x1d023b4c7530baa 0x100c20582e7162a 0x2f0c0e642e78e9a) (w 0x5940b8843894bb 0x73221cc15b1976 0x113c050870f1332 0x166413884650906)))) (q (q (q (w 0x174c3a1874f0e96 0x1d342e085d50ba2 0x1cec39c87530bf6 0x1cf421c8a430146) (w 0x1da42fe85ff0e8a 0x28aa051c7691456 0xb3438784830ed2 0x4c00c8db906e2)) (q (w 0x17ec3a684390146 0x1ce43a985fd0e8a 0x28e2ff873d1486 0x1da62ea85d311dd) (w 0x17f43a282e70145 0x10ec5e240a38bf6 0x9143cc4a439712 0x174c3a547998472))) (q (q (w 0x136c4e08740950b 0x109c33a88ff0736 0x17ec3a685fd0e8a 0x28c16185ff0e7a) (w 0x56c0318c869383 0x27062ff85fd1382 0x33440ea80631a81 0x572543c0a30e8e)) (q (w 0x2af65be829303e2 0x270605189c1150e 0x1bc255ecabd0145 0x19745de87410222) (w 0x1ce417d80a703b2 0x17fc39e85fb0e9a 0x44638780a30586 0x33443a08cb7084d)))))) (q (q (q (q (q (w 0x17f43a282ed0faa 0x17fc39e85fb0e9a 0x1d0217dc0a30586 0x23fc1cd84db18ca) (w 0xbe466884270cea 0x1d343a282fb0222 0x28c161873d0bf6 0x17fc2fe8cbb157a)) (q (w 0xdc2088c9c10e6a 0x10e4649874118ca 0xb0c3a985fd0e8a 0x17fc39e82450146) (w 0x17ec3a68111039a 0x23143a7411181c6 0x1d145c487530ba2 0x44608884a50bfa))) (q (q (w 0x28c2e58d9f01f5 0x17543a142f98222 0x19bc0248d7485f7 0x2a122e5c427170a) (w 0x1d4c2fd85cb148a 0xbe416185ff0e7a 0x1da217cc7350146 0x19bc318812b00aa)) (q (w 0x1cd417c81cd11a6 0x1cf43a985fb0e9a 0x44405182c30bfe 0x17c17286f085f3) (w 0x1245ad874111de 0xab439c405f8766 0x17c09e80a1017a 0x1d0c07b834b04e2)))) (q (q (q (w 0x245c347895d0baa 0x17f43a2866f0ce6 0x1cf43a985fb0e9a 0x44405182c30bfe) (w 0x109c54381cc80bf 0x1cf42fd805f1922 0xbe405182c30bfe 0x25cc07b82fa80bf)) (q (w 0x28c3a982f900be 0xb9621c874480bf 0xbe62ff873d0bfa 0x25cc54380631709) (w 0x28c17c805f01c2 0xdc420587688b97 0x1d142e581cd048a 0x1d4c2fd874d0bfa))) (q (q (w 0x28c16185ff0e7a 0x2d6a2e5c2f90222 0x19bc3a0868f1742 0xacc66884270faa) (w 0x1d342fe874505da 0xecc161873d0bf6 0x3844b9834b0222 0x17fc05182f900be)) (q (w 0x136a088c5cb0e6a 0x23fc13f82e71486 0x17f43a285fb0cea 0x17c07089730696) (w 0x4442ff80a305f2 0x7346068a8480bf 0x17c1aa8c910472 0x1cf43a985fb05f2))))) (q (q (q (q (w 0x38c05182c30bfe 0x28e0cc89ca80bf 0x2542088c5d10ea5 0x145a17cc321063a) (w 0x340451544278afe 0xbee21d82fa8b97 0x23be3a9805f0b96 0x2cea4e0c6bb18e1)) (q (w 0x8345d749cb802a 0x9343cc86f100fe 0xd441a7813f0472 0x145c0f08bec841b) (w 0x1c3c67488ae8a2f 0x1d4417380b3064e 0x6c05c874d00be 0x2417d84648037))) (q (q (w 0xebc0f1854085cf 0x1d4c00682e683c7 0x1d0c21d8a3085cf 0xebe3a085d50ed2) (w 0x29ec3b4c4671171 0x17c3a888c5094a 0x14323ccc5d50e86 0x6c0d6832706f6)) (q (w 0x26ec39b84671152 0x1d1c2278a7b0d92 0x33ac39c82e70ea2 0x1d2402f84d50c0e) (w 0xefc21d88ef09de 0x38c2ea87430f32 0x17c3a887490a42 0xebc20588ef09de)))) (q (q (q (w 0x273a00dca850ade 0xdec21d8879136e 0x9146a243278e8e 0x239c02c8c750e6e) (w 0x292429086050e7a 0x13bc3a484eb064e 0x1d2c2ea87430ea2 0x6c3a280e30ba6)) (q (w 0x8321d7c05f11de 0x17c3a88c0b0bd6 0xb0c38a8c74841b 0x9341d786f08a1b) (w 0x1b542868d45041a 0x292435a88870cee 0x13bc3a48521064e 0x174c2ea874b0e86))) (q (q (w 0x1d14302873d01c6 0x13ac02f87510036 0x6e3a982e711de 0x38a106c9df01c5) (w 0x18c44c1424d84f6 0x1544d4812b03ce 0x17543a180f70e6a 0x38c1da820b01c2)) (q (w 0x1cdc12682bd0586 0x1d4c10681a50376 0x1cf430087450872 0x2f400d874d0c06) (w 0x1cf430082e4841b 0x93600d874d0c06 0x1d445bb85f11231 0x31d43a986010e8a)))))))) (q (q (q (q (q (q (q (w 0x180c39e805f041a 0x16642ce801b0e9a 0x2932193cda105cb 0xbec19343af8876) (w 0xd4217dc24d0ea6 0x2ddc35486770bd6 0x3234043432789b2 0x3dc2018be50312)) (q (w 0x38c50788a904f2 0xe443a084f1077e 0x12741d98b0f13a2 0x1d1c25284af178a) (w 0x2904126860305ce 0x6c3a686010e8a 0x164c232837b08be 0x290419388ef05f6))) (q (q (w 0x1d4412682fb0b26 0x1d4c300874511de 0x1cf402f820d18ea 0xb9e00d874d0c06) (w 0x10e448b85f5064d 0x1d143a88271055a 0x31d439c87530c02 0x180c39e805f041a)) (q (w 0xb9c050801b0e9a 0x8341d782e4841b 0x8340598b8e841b 0x18043a282e7049a) (w 0x6e02f801b0e9a 0x6e00d81110e9d 0x18c0dd8b9b0279 0x44600a8ad680bf)))) (q (q (q (w 0x28aa106cdcd06f1 0x3412126c475086e 0x832172c4ff00ca 0x13ca106c38b108e) (w 0x97449482330abe 0x136a119c1f1132e 0xb5449c42e79572 0x7c460e8c0c85f7)) (q (w 0x1c244278352875f 0x30540a28335103a 0x1dc43a78d97037e 0x21d446a8ba701ea) (w 0x7c418e80e109e6 0x18dc1d98b168873 0x207460385bf16de 0x1dc43a78d970286))) (q (q (w 0x38446a8ba701ea 0x96c5b181f1063a 0x309c6898c0d0472 0xebc279886d069a) (w 0x5ee0bd8c5e8a1b 0x5ec2528d8d107d 0x19641d988ff0942 0x15741238225120a)) (q (w 0x180c4368709180e 0x235403980f70f4e 0x352c46a417b903a 0x5ec0f38b2a8b7f) (w 0x5dc67588d501ee 0x19458d417b8b7e 0x2ee446a80f702f6 0x17fc439417b90a6))))) (q (q (q (q (w 0x2c6c40e45bf85aa 0x1245dc88d50beb 0x79c23886cf090e 0x2a5c41f886d10e6) (w 0x181430185ff00e6 0x29c42983630472 0x2ee2378cceb0f86 0x1d3c67c882f1636)) (q (w 0x186c40e87090302 0x199c02480550096 0x29c42982ad157e 0x1cde09f8ceb0f86) (w 0x1b3c02480550be9 0x2ee446a8a9703ce 0x1cda2facceb10a6 0x1f0c3d386f10b7e))) (q (q (w 0x2a540bd877104e2 0x16fe675827f0526 0x1adc47581030cb1 0x30ec081c04b048e) (w 0x1c243a78a9703ce 0x1dc4675818502fe 0x284511417f80e6 0x8e4301826d0bea)) (q (w 0x20fc039817f06c6 0x1e9c2df872f0c0a 0x66454a817b0ee2 0x9fc14b8293033a) (w 0x2b0c28d417f99d6 0x37c00b80150b7f 0x284a2fac02101aa 0x1b3e0538aa705aa)))) (q (q (q (w 0x21cc27985f50e5e 0x17fc1b0826d183a 0x1dc413887c30c06 0xa4c0ce819902f6) (w 0x384675827f052e 0x3d43a78bb9062e 0x36321b0c17f11aa 0x6143848c53116a)) (q (w 0x21cc25c86cf0e5e 0x17fc43a883f10da 0xd841b186050c06 0x235407a874f00e6) (w 0x9fc149817f01c2 0x9c40bd8771152a 0x5ee67587c30f4e 0x136c46a8c2d1039))) (q (q (w 0x174c25c88670736 0x1cc41f886d10ea 0x18c434f86050c06 0xc6c07a88d482ff) (w 0x1d3a1b0c17b067a 0x314a0bfc36102fe 0x26bc40e41438286 0x4ac09480550142)) (q (w 0x214c0a1870900e6 0x20721b0c17f0f4e 0x3d402a80a11a86 0x1cc352812b0252) (w 0x1e9c0bf83610e9e 0x284375417f82f6 0x217a1b0c073025a 0x6b440e84031906)))))) (q (q (q (q (q (w 0x1a7c114839b09b6 0xd8431b86310cae 0xac5d786a70092 0x40c0748709105e) (w 0xd5c1ac81e70972 0xcec689833906b6 0xc7c41f886d0e9e 0x180c03986a50636)) (q (w 0x5fc07088750c0a 0x5ec67587c30f4e 0x235407b891281d3 0x3632074c0e90ee2) (w 0x72a0bfc247126a 0x30c22184130822 0x11c44be84d909ba 0xb5455f816d05aa))) (q (q (w 0x189c34f85ff10e6 0x4b431a8631113e 0x1f0c4288809014e 0x13f20b6c72f19d6) (w 0x30c156823d011e 0x18743158669044a 0x2d4c25c86a916ee 0x344c43a81e7038a)) (q (w 0x3dc4fb874f063e 0x20fc23888d50f3a 0x1f0c43982d50c0a 0x1cbc0bd830719d6) (w 0x1e9c074816d0ee2 0x21d2047c86d0bfe 0x105426788b10bce 0x2d440bb8709048e)))) (q (q (q (w 0x17fc43982d508e2 0x23c0508605107e 0x33ac3e1816d0ee2 0x1e9c43680e90e5e) (w 0x5dc2ae408f80e6 0x235407b81391636 0x1e9c02488531772 0xe3c4fd40e9811e)) (q (w 0x23545dc87971326 0x207402587090092 0x23c074877100aa 0x23e66c86030f4e) (w 0x21d2074c5e910e9 0x2ddc53f81398bd6 0x59416e847101d2 0x3a604787f50e5e))) (q (q (w 0x19120b6c0a71911 0x17bc103817b8c2a 0x1f0c281881d13c6 0x286463082db05ae) (w 0x1e9c428878b11a6 0x150c04787f502ca 0xc1c33b891d1772 0x30ac40e41c580ba)) (q (w 0x100c2fd886d0736 0x2ee40e286a909b6 0x23c3fa872f02ca 0x7160748873091a) (w 0x21d20e5c0e91ad1 0x8040bd42078be2 0x81c44b86190bda 0xb6c16b8dcf034a))))) (q (q (q (q (w 0x594428878b0586 0xc1c5dc8543091a 0x23c3fa824500ba 0x5ee281881d0f4e) (w 0x1fd4122837110e9 0x5ec20587a7011e 0x207404787f502ca 0x2a9a0bdc91d0a06)) (q (w 0x12843b8874f01c2 0x187a100c8851822 0xdc41ea846b08de 0x20242058a3f1b2a) (w 0x2ee42a1816510a2 0x1e9c04787f5048a 0x20741e08200840f 0x18c44ae88ff040e))) (q (q (w 0x286433786730cea 0x1f0c16681cb10da 0x2ee402e830702f6 0x3a443981c5094a) (w 0x1cbc0b287a7091a 0x3a646a808f0fea 0x59416e84711201 0x716300883e82f7)) (q (w 0x17f443941cb81d2 0x81e3fa820185ba 0x12458d80f719b1 0x79c35b82250ee2) (w 0xf04192855b0aaa 0x19cc46a88ab12ba 0x21b410389630cde 0x3a441f88530396)))) (q (q (q (w 0x1c240b087a70486 0x81e04787f50e5e 0x1a343278cd703d1 0xe41e881ff0772) (w 0x123411283f300de 0x2354455868f0c46 0x150c4b1866f0ce6 0x1e9c04787f50486)) (q (w 0x81c40e855d0402 0x5843d380e9107e 0x23c3fa872f0e12 0x7fe61588d480df) (w 0x2b72100c06f0806 0x20fc0378201180e 0x2ea4504406f81d2 0x101c095837b01c2))) (q (q (w 0x20243c580551912 0x2354246854310a6 0x21b4469866f0c62 0x20fc03987a70396) (w 0x80604787f501d2 0x8043b881791a9d 0x806074883f00de 0xff40248b550ee1)) (q (w 0x140c1e085ad0f86 0x2354100881d0846 0x1e9c0e5886d048a 0x1fd439780e9107e) (w 0x2482037c06f011e 0x1bc16e887301d2 0x2ee404787f50e5e 0x23c5c587f480df))))))) (q (q (q (q (q (q (w 0x25fc0488b6081d3 0xc942f788f71096 0x301a083c04b020e 0x1b2c08384031856) (w 0x20243c587090d06 0x23c3fa87a710a2 0x335c43a80730a86 0x2ee4074860110da)) (q (w 0x1a12083c12511aa 0xe5c1e785ef006e 0x2fa41f983250aee 0x15433f86970d96) (w 0x108c5e0881d087e 0x41c0c384e90806 0x1e9c42888090f16 0x11f4039808f0fea))) (q (q (w 0x21b443a885300de 0x23ea01bc0e90c02 0xdc3b8817501ee 0xde66c88d500de) (w 0x1c2440e855d0039 0x1bc23e81711aa6 0x214c4da84e309c2 0x13043a785470ce6)) (q (w 0x21b43d38875006e 0x1cc04787f50c02 0x41c3b8401d91aa 0x28406b40e9803a) (w 0x41e2458c8912ae 0x20744f5838313f5 0x1dc4074802d020e 0x151c3378631003a)))) (q (q (q (w 0x12f426084bf0e9e 0xdc27084e3136a 0x180443a8cd910da 0x2ee446a807308fa) (w 0x23c3fa87a710a6 0x12e408d401d80de 0x1e2c2058d3d094a 0x7441f88511012)) (q (w 0x1e9c04787f5048a 0x3a600b8992806f 0x2ee446a838d1325 0x207402d8037103a) (w 0xe0c3574037806e 0xb4c1b6842113d6 0x23545dc88530782 0x1e445ad410799b2))) (q (q (w 0x19fc69e8697094a 0x3d4083881d00aa 0x235401b874f19b2 0x20fc42888090f16) (w 0x9142b7801d00e6 0xde3d3808f0fea 0x332083c11501bd 0xbc5b240cd82fa)) (q (w 0x2241bc80130076 0x214c0108429010e 0x7fc5dc402f82fa 0x1c43c1802e8237) (w 0x111c0be88a901ba 0x214c25189810942 0xbe0378021003a 0x17e41a885b509b1))))) (q (q (q (q (w 0xcd4374866f0d3e 0x1d3c31986310972 0xbc07080f50256 0x20fc2ac85510ab6) (w 0x23c3fa801d00e6 0x1e9c08d881d00aa 0x23545dc84f30d36 0x336443a803710da)) (q (w 0x1bc42988d8805f 0xe1c4fe8a2a82fb 0x1bc42988a902fa 0x13cc34d811b005e) (w 0xdc43688d51772 0x16e2017c06f0166 0x4e4143823b03a2 0xb3c4f9835106aa))) (q (q (w 0x141c02a80370f16 0x19bc31a889f005e 0x3224318869f143a 0x46c40e883f0f4e) (w 0x23c3fa801d00e6 0x46e03780a11a3e 0x160c4ea851111b1 0x15941318b5703de)) (q (w 0x6dc66c8aa116ca 0x2ee446a806f10a6 0xb3c2f483268273 0x5f42338a9282fb) (w 0x74039883f10ea 0x4e43e1808f0fea 0xbc01b886d0236 0x2f3c21a88d4805f)))) (q (q (q (w 0xdc436802f10a6 0xecc25289f08237 0x294a09cc4a3093e 0x4ac3a786310972) (w 0x46c09c80e101ea 0x207402a887519b2 0x1e9c0178403084a 0x21b400e8073107e)) (q (w 0x1272017c8d5006e 0x18c41d9869f1732 0x4e4070812b0db2 0x12e4259861e8237) (w 0x2ee42a188511012 0x35a209cc8d5091a 0xbe01b886d005e 0x23dc42582b512fd))) (q (q (w 0x1aa426d84b90be2 0xde02582430c7a 0x20243c5830710ea 0x1cc41f87a710a2) (w 0x1c2400e808f0fea 0x3364201848d005e 0x21d466b803682fb 0xbc384848d0f16)) (q (w 0x1fd400e883f00e6 0x202442887a7011e 0x61e6158cf0806f 0xbc00e883f006e) (w 0xbe46a817d1772 0xbc3b8817100dd 0x1f744bd874e806f 0x23c3fa8329066a)))))) (q (q (q (q (q (w 0x5f6017877100de 0x1bc2eb897b0fb9 0x21d4017c02f0ee2 0x1aa4628870880df) (w 0x1d3c25c84db006e 0x1cc41f87a700de 0x100c04787f5003a 0x1be43a817d10ea)) (q (w 0x23fc5dc818709b5 0x1c2412183530cea 0x1fd403987a7006e 0x12e40be806f011e) (w 0x7441f802f0e9e 0x15d200ec87511aa 0x1fd2017c6c10bee 0x97c436403786a6))) (q (q (w 0x5400786ba80df 0x5f600e8bb9011f 0x61e35486770d39 0x7411c825d006d) (w 0xd4c01784da806f 0x2d92017c66f0d3e 0x6de00e825104ae 0x745dc8c0d19b1)) (q (w 0x238c16786628397 0x7fe683801c83a3 0x74678840b00dd 0x17b46d4406f87da) (w 0xd4c35f88750cea 0x1ac12f8b6310da 0x72c11c8073003a 0xce413742018642)))) (q (q (q (w 0x24ea103c2110332 0xbc2ad868f11ea 0x1dc3fa80490d7e 0x15bc1038b6504aa) (w 0x8e45dc8073003a 0x1bc10082110642 0x328426d402f8396 0x2d9447f833f10ea)) (q (w 0x21b401b82590cea 0x1cc00e806f005e 0xbe0e582110642 0xf045da8d9709e5) (w 0x7c446a802f103a 0x4e2017c01d1772 0x250c33684b7072a 0x384183807319fa))) (q (q (w 0x1d3c0f88ba70ee2 0x2ee40178af501ea 0x72c03788d5003a 0x1cbc06d8872806f) (w 0x6940058c811236 0x743848b63182a 0x5f411c8bb900e6 0xe34033840080df)) (q (w 0x1bc3e140db8782 0x6dc13a8b7d052e 0x36c40e80370e12 0xc645d382710ee2) (w 0x2ee400e81f1005e 0xbe66c81cb11aa 0x71201bc5c71585 0x74c28d406f805e))))) (q (q (q (q (w 0x143468a413983ba 0x30520dbc875003a 0x9ba0e2c01d037e 0x1a3c0e28c071516) (w 0xc8410883530cde 0x2ee41d781f10872 0x8e4039801d103a 0x33540db87f510da)) (q (w 0x11ec2df407380de 0xe2c4d88cf7045e 0x214c66a817d00e6 0x1bc00e802f107e) (w 0x30ba037ccd903fe 0xebc66c40738422 0x336430083ae82fb 0xbc41f801d1772))) (q (q (w 0xc6200ec06f09e6 0x6f41188c2100e6 0x33ac13d8488805f 0x1bc265892680df) (w 0x85449e406f83e2 0x2eec0ee8cbd16e6 0x1fb45bd84ef04ee 0x1ce32f81bd19d6)) (q (w 0x6de28885cd08c1 0x1e4c03780731a59 0x1ce5dc806f99d6 0x35dc5dd859312b1) (w 0x1fb400789270526 0x716675879300e6 0x308459382771aed 0x72c2fd81c48397)))) (q (q (q (w 0x33ac03987930fda 0x252c2c981b6838b 0x2f0c5dd8013124e 0x6de67580730f26) (w 0x9bc10888d11559 0x1cc037822d03b2 0x6dc67581c50f26 0x1e7c258406f838a)) (q (w 0x1cc3c981bd00de 0x28f44a5406f99d6 0x82413781dd03b2 0x6f40378235129a) (w 0x197a0dbcceb0f26 0x6dc12c8b7304ee 0x1bc4a682350412 0x33ac0398793037a))) (q (q (w 0x9dc05e892680df 0x94412b8b7300e6 0x13440378ceb0f26 0x1be675879300de) (w 0x1ce39985d30e55 0x1c9c45b8d211179 0x2ec02f41b780e6 0x7162e8873280bf)) (q (w 0x254c09f8c9b0d2d 0x28aa0e5c0bb026e 0x2de400e41d3887a 0x129c254892c83ff) (w 0x81e50684d68403 0x34e43918d4f19cd 0x2c8400e4209827e 0x8be2c78a7a845b))))))))) (q (q (q (q (q (q (q (q (w 0x33ac09f86e50601 0xa6461a82de84bb 0x16c421d8a3284eb 0x1c6c2ff82750b5e) (w 0x9e416f42758412 0x9d445b843b0b32 0xa5e5e888ec850f 0xa5c43f86c9010d)) (q (w 0x1c9c21d85991456 0x9941b181df116e 0x33ac14385ff04ba 0x1c6c09f8d4f0e22) (w 0x97613a87230412 0x1c6c12e833d05bd 0x18bc62242098412 0x3102104c13f0412))) (q (q (w 0x824674825d9a9e 0x1c8a104c723027e 0x1343d94275836e 0x29c0db42878dee) (w 0x218c1238c48852f 0x4f214cc04b10e2 0xe7c00e42b594ca 0x2a41d189b485b7)) (q (w 0x154c1d98da48603 0x112400e43258aa2 0xca62cb801c864f 0x5721abc8e90861) (w 0x31f21acc1f1062e 0x19c42a83590222 0x264c03480fe8223 0x2c441c6806710aa)))) (q (q (q (w 0x19c4cf40698222 0x2fec033899c8223 0x1a40888aef063a 0x4462c887f880d3) (w 0x37a1acc5fd1975 0xd6e0f1854103c2 0x34ec2ea842d12f1 0x2f2a1b0ccbb0282)) (q (w 0x227c4ae8be70bce 0x9141a786710ce6 0x17140ca8323039a 0xba4666820f0ed6) (w 0xcd41ac87730ede 0x6c1b087750eba 0x216a0caccbb0c02 0x844531420f8ba6))) (q (q (w 0x52c37742138426 0x53c38843238de6 0x25d20b0c32302c2 0x6460c78191031a) (w 0x1f5a191cbf910c9 0x7219ac7db1492 0x10ec00e4359927a 0x9de13b801c86c3)) (q (w 0x7213cc2790039 0x13bc00e43718b32 0xe3e2c284f48707 0x9fa1cac5930039) (w 0x161421e427f8b0a 0xe7e21b801c872f 0x7213dc27b0039 0x161427943a39356))))) (q (q (q (q (w 0xf462d2801c879f 0x721eac9df0039 0x229c00e43fd94b2 0x1046369801c880f) (w 0x72209c5a90039 0x21e400e442194da 0x10de38a801c8863 0x7221ccac70039)) (q (w 0x2be400e443b94e2 0x10fe2cd801c887b 0xa02221cb230039 0x16ac00e42818b0a) (w 0x12262c28b2a8893 0x7224ecb750039 0x29ec00e44b397fe 0x132e5a7801c896f))) (q (q (w 0x72267c8d10039 0x113c00e44d1963a 0x135e552801c889f 0x72270c9e50039) (w 0x312c00e44e38db6 0x13ce62d801c89df 0x336227ac5950039 0x348400e44fd8b0a)) (q (w 0x144665f801c8a1b 0x722a9c585121d 0x2a400e455d98c6 0x164661b801c8153) (w 0x722c9c8c50039 0x2cbc00e44cd899a 0x165e492801c8b2b 0x2a6a2ccc9e10039)))) (q (q (q (w 0x2dec00e459b8b0a 0xed61da801c8b4b 0x2a5a105c20b0039 0x161450545a98b0a) (w 0x144e289801c8b57 0x2ee22d6c58511a9 0x2d2c00e45af8b0a 0x16fe473801c8b6b)) (q (w 0x722e6cdd10039 0x316400e43898712 0xdbe1b7801c8bdb 0x720d7c1af0039) (w 0x157c00e4385870a 0x17be498801c8abf 0x722c7c58f0039 0x10b400e453d8a7a))) (q (q (w 0x1026204801c885b 0x722e5c5cb0039 0x1b2400e424d849a 0x5f62c2817c8beb) (w 0x720e9c58503a5 0xc0400e422f845e 0x760ca801c8603 0x2e7c07b80631381)) (q (w 0x2c141ca8318832b 0x31cc49b8c710642 0x8ac03e8aff05fe 0xca203ec13f0472) (w 0x265c58684f1062e 0x17042d5818b00fa 0x2c644dd84670906 0x12bc0ca81bf0032)))))) (q (q (q (q (q (w 0x2e7c07b8bf70bfa 0x1f603180b90276 0xc6403483951609 0x24dc1ba8321059e) (w 0x1364354867703e2 0x31c44cb823918e6 0x4cc03e813f05fe 0x139c23381bf00be)) (q (w 0x16ac03180b90276 0x2c645cf80f71376 0x2c6427384af0032 0x2e7c07b8bf70032) (w 0x17e03180b90276 0x270203ec57f1585 0x18c5cf80f700be 0x303c4598b9e80bf))) (q (q (w 0x18c05c813b00be 0x656676884280bf 0x4ba115c3611739 0x102c5074375923e) (w 0x16ae1b68a6a8b0b 0x17de3db815115f5 0x4cc3db81470eb1 0x2bea2fcc7390c0a)) (q (w 0x1ce42fc87af028a 0xdcc22a80d88bf3 0x121408384e881b3 0x4fc3dd8bd8820f) (w 0x4d423687ae88ab 0x115404c810b17b6 0x204043803d020e 0x4d62fc813f0f76)))) (q (q (q (w 0xd8c3d7860908d9 0x17e409f81130216 0x4fc3dd8bd908ab 0x2f0203dc07b07c6) (w 0xf8c03d84851972 0x1ee2fc813f0f76 0x18665e084e51971 0x11b230fc34317b5)) (q (w 0x187c3d786238156 0x37c06a887f02c6 0x37e2fc813f0f76 0x2f6c3d7817108d9) (w 0x1fc30c80df0132 0x4fc3dd813500f6 0x10e4441407b8bf2 0x10bc56a85390b26))) (q (q (w 0x4400981e50752 0xd8c2fc8b0b0f76 0x37e09f846d0f5e 0x37a09ac5d50f69) (w 0x1ebc1b185ff022e 0x106c5e7805708da 0x186403d80750136 0x1d63dd813f0bf2)) (q (w 0x1d406fc00f01a9 0x37a03ac07b027e 0x1ea06fc07b027e 0x11f42364117801e) (w 0x11520b1cbdb0f5e 0x1eec044803d020e 0x37c03a85f9027e 0x15c08b80dd02c6))))) (q (q (q (q (w 0x4fc03d80df0132 0x35c409140758bf2 0xbc417a8bdb1616 0x3242fc813f0f76) (w 0x2f3c4af407b819e 0x280c02b807f0102 0x1ec3d7896708da 0x11dc24188a9007a)) (q (w 0x17e409f87bb08fa 0x182203dc0750192 0x4fc05580d70216 0x2ec2055c5f900f6) (w 0x35a064c09b022a 0x1eec2fc80c90166 0x1ebc055846d027e 0x1d42fc803b14ae))) (q (q (w 0x3c03f40ab80f6 0xa6c58381d901bf 0x17f426389670246 0xd3431185f9027e) (w 0x31e03a80c70156 0x4fc1788bdb01bd 0x2045e0862281bf 0x37c3d780c7001e)) (q (w 0x2ac03a813f0f76 0x2f0409d846c818f 0x26c05587bb0102 0x1ec09f80c701ae) (w 0x76404440df8bf2 0x11b42fe8bc105fa 0x1eec1a680df00ae 0x26c03880ab00ea)))) (q (q (q (w 0x1ec09f80c701ae 0x2f6c4ad40758bf2 0x2ac03880750f5e 0x8403d813f018e) (w 0x1ee14d82fc80eb 0xf403c848509d1 0x17da016c02d15d2 0x1e603a86f70c0a)) (q (w 0x1d403c81330519 0x121406480d680eb 0x52c3ac4079807a 0x1c5c30281330f5e) (w 0x1c5c0998b0900ea 0x2c940e7407580ea 0xefc2c940ab8f5e 0x3262608ada818f))) (q (q (w 0x304206fc36117a1 0xe0c1d74107877e 0x175406f87b48217 0x2b5456f87c70192) (w 0x148c0d4865a8193 0x98c2c140df8482 0x208c0b38cc8822f 0xec04441639a56)) (q (w 0x12041ae41a984c6 0x98e1d08b2c8483 0x17d2146cce90ec9 0xca214dcc7308a6) (w 0x132a17ec3170a96 0x20a1a6c4eb0b3a 0x10343e086f7191a 0xf421d0c7bb0816))))))) (q (q (q (q (q (q (w 0xea621d836108f6 0x1d643e389bd16a5 0x127c4c3873901c2 0x1194050807517a2) (w 0xea43db846706c2 0x12da217c43f0862 0x1eec1b089c9143e 0x20c5ed818888a7)) (q (w 0x274400682870102 0x4ac050804908ca 0x18c43ac80750252 0x119c26c869f01ee) (w 0xf7c1f384b70b6a 0x114c07080f509a6 0x110c1b0807507a2 0x104425284d5087e))) (q (q (w 0xf9e25b83a90f6e 0x1edc1ee83a1141d 0xea446483790f66 0xe3400684670876) (w 0xdec2fa84b7070e 0xf9c2c9842f0766 0xe863dd80750886 0xf9e2c983bf04e5)) (q (w 0xe0c33d8ab712c1 0x1f1a208c49f01c2 0x3224318869f16a6 0xf0404787b30f1e) (w 0x1d4050841109e2 0x119c2fa85930742 0x261c3ac8bd10e72 0xf9c4e787b706c2)))) (q (q (q (w 0x1b82208c4b70f76 0x19ec35d878f17c2 0x11944e8837b0f66 0x261c3ac83e70822) (w 0x3842c983b300ea 0xd844dd85f5093e 0x305427843e795be 0x2f841c882870f1e)) (q (w 0x1ecc03a837b0a8a 0x26ec4c28a8d0eb2 0x38456f80f70eb2 0xe841b085270712) (w 0x2f7c3db840b094a 0x119c3d987bb07ce 0x22e43de428780ea 0x1f1c2e987bf0b1e))) (q (q (w 0x2f7c3db840b094a 0xf9c1b684670f66 0xa1c23f87c50f76 0x180c05542878f82) (w 0x1c5c094812d0062 0x13bc50f88a90142 0x1de43dc849907b2 0x18ac31d86770f62)) (q (w 0x2f7c3db84d90d52 0x129423380750f76 0xa1c099875907ce 0x2f846c3878e8157) (w 0x4ac2fa89bb0dee 0x2ac1c480e119fa 0x1ecc14381330eb2 0x1364354863b06c2))))) (q (q (q (q (w 0x1d43dd8bdf0f6e 0x2ae1f384a508ce 0x1eec43f85f5051d 0x2ae25b80ab07ce) (w 0x2102013c02701a9 0xb3c1a8428798f2 0x254419587f8851f 0xe2602f81cc8657)) (q (w 0xe8641385d510b1 0x132a1ecc4c117a1 0x141427f83a11a16 0x66e0cf81a10336) (w 0x6da0cfc37b15c5 0x68646e8161104a 0x1f2214cc2990e19 0x36ba195c32b12a2))) (q (q (w 0xa643e343a1848e 0x66c1cf89768533 0x25a40a883a087cf 0xe863b18701105a) (w 0x21ea208c5210cb5 0xa62217c83d167e 0x2f5c21783a10baa 0xf9c0e68c450142)) (q (w 0x116444c801503fe 0x140c05988c7073e 0x242214cc19b08ae 0xa662d68299011e) (w 0x116414c800f1325 0xa642d783608533 0xffa14cc29918e2 0x116400783c71a1e)))) (q (q (q (w 0xe7a1d0c19b0532 0xffc20e83e78b5a 0x11641d0800f1326 0xa6605c819b0532) (w 0xcf448443a188b6 0x10be1cb80a8883b 0x114e0cd8a1f1455 0x6060c082690851)) (q (w 0x10a61b984c5085d 0x11562d7869b0b59 0xde21d3c3a7198d 0x66c45443798336) (w 0x11b60cd89be88af 0x273a242c19b11b1 0x66c4fe44998336 0x13fe0cd88c289a7))) (q (q (w 0x68a282c19b1195 0x66c50f41a38336 0x15160cd887e8a47 0x10e22a5c19b0f41) (w 0x66c56b44398336 0x17e60cd8a688bef 0x2f02304c19b1555 0x66c29346198336)) (q (w 0x187e0cd8c048a4f 0x3062311c19b182d 0x66c36846338336 0x13be0cd84ee8c8b) (w 0x1432327c19b1a09 0x66c559450d8336 0xfe60cd83f88cc7 0x302233dc19b1a7d)))))) (q (q (q (q (q (w 0x66c26646838336 0x1a360cd8c8c899b 0x30022cac19b0b29 0x66c574469d8336) (w 0x1ade0cd8bce8d4f 0xb4a35fc19b1825 0x66c65e42d38336 0x106e0cd841a8d93)) (q (w 0x26ba365c19b12ed 0x66c6df46d18336 0x1b660cd8dca8da7 0x80a36dc19b1349) (w 0x66c40742038336 0x1ba60cd8d768dcb 0x163a375c19b1635 0x66c119458f8336))) (q (q (w 0xc060cd83008467 0x362117c19b045d 0x66c01640d98336 0x1e60cd8078805b) (w 0x8b20cdc19b17bd 0x17442af46ef89e2 0x1dd42e9876d11ae 0x93c5b8875b043e)) (q (w 0x188c6e746f184aa 0x33da379c19d05c6 0x203237bc9490532 0x148c37b47018ba6) (w 0x20342ea87fc8e13 0x1b1c2c089608e2b 0x1a6c117458180ce 0x2032117c7150706)))) (q (q (q (w 0x201411786c78ba2 0x178c3fe422f8e02 0x175c3e54727887e 0x175425b87fc8e5f) (w 0x1bf239bc80d08ce 0x160c103868d081a 0x153c2a487fb15de 0xe8c6a882db07a2)) (q (w 0x12942a584c309c6 0xd9c1b28bd101ea 0x17543fe872f06c2 0x1cdc4068a290e7e) (w 0x1ffc30187e30bf6 0xd842e542078c02 0x13c42ea87fd05b7 0x174440685fb040e))) (q (q (w 0x1f8c405880d059e 0x8be11786030bf6 0x103623680a11309 0x2632236c51f13b9) (w 0x238a261c36906ca 0x17f43ff44e392d6 0x15263f1875f02a6 0xd946d686f70ff5)) (q (w 0x130c401868f06ce 0x3dc375472f910e 0x20343fd85d50ffa 0x1242fe87ff10fa) (w 0x1acc30e8695044e 0xd940d684c30d6a 0x8bc403879506ce 0x2cdc4e5813c8e6f))))) (q (q (q (q (w 0x20342ea87fd01ee 0x1cde39b88030706 0x1fec02a840b1209 0xd9c59986eb03ce) (w 0x1cbc337473d900e 0x1cfc575854708ce 0x17f43ff873d01ea 0x20341178807048a)) (q (w 0x1cbe05084ee8a8f 0x152459b83830a8d 0x20141c1875f0fc6 0x1ff436387950e02) (w 0x1b1c39b880d0baa 0x1f8c1228701100a 0x151e11788070f2a 0xb1416581fd1599))) (q (q (w 0x233c2a4835506a6 0x130c35a86770c3a 0x200439b85471006 0x91418380030efe) (w 0x201411788070fc6 0xb1636387950e02 0x362c467832112d9 0x1ad433b861d0cd2)) (q (w 0xda41b281ad1492 0xb3c1178807048a 0x15cc45185b88a8f 0x1694306851f0522) (w 0x1dfc40081a5034e 0x1a22306c22f100e 0x25742b986898a3e 0x201c12284e30cca)))) (q (q (q (w 0xd642ad8383045e 0x18343ca85471006 0xd640f4855b0c92 0xc1c00181e703fa) (w 0xb3c1178807048a 0x1e5440285471006 0x1a242dc40038642 0xaac13883290b3a)) (q (w 0xd6630b889f0706 0x169428f85f31019 0x227c3608359034a 0x8bc40386551156) (w 0xab4060871c89c7 0xca422c827101ba 0x16f42ce846709ea 0xe0c44f86170b72))) (q (q (w 0x21c37e40c1827e 0x1b0c2bb840300da 0x147c0f181dd0182 0x7fc2d28bed0a2e) (w 0x88c11281a50092 0x201c122800309c6 0x200c1c182cf045e 0x20143ca880b0a8e)) (q (w 0x78c0604003827e 0x7fc2d285170a3e 0xd3c3388359034a 0x8bc40382450006) (w 0x151c4018383059e 0xe40287951016 0x16e42b985e71019 0x1a24405822f100e)))))))) (q (q (q (q (q (q (w 0x19c4339889f12ba 0x200c1c1800306aa 0xb1440582cf0a8e 0x8bc40387e3048a) (w 0x1b1c3ca8701100a 0xf041b08a308007 0x175440287fd00db 0x30640685d30ba2)) (q (w 0x201440183830b95 0x1a444d685d30986 0xd8430287ff10fa 0x1c542ff880d0ba2) (w 0x8bc403836706ca 0x1e5400180c10ff6 0x1f2c2eb880c8007 0x1f2a001c0030183))) (q (q (w 0x11ec37b41dd8bba 0x1bdc21d86da83c7 0x23c56542c58706 0xf1a1a7c0030182) (w 0xd3c6b0838d096e 0x19c1c68504869f 0xc278843b06b3 0x19c2fb434f869e)) (q (w 0x10ee001808f078f 0x1f2c2f180db0ff9 0xd3e001834f0876 0x16bc2d683c11769) (w 0xd3c1e781dd0006 0x19dc00e8ce283bb 0x1ff435a836107b2 0x202c2ea82cf1492)))) (q (q (q (w 0x18142fe880d0fc6 0x8bc403836906ca 0x20121a7c00300be 0x200c1a7843b8e02) (w 0xf3c1d785ae869f 0xc117834f08b3 0x19f41548ce2869f 0x17fc02487e30a92)) (q (w 0x19dc3af80030d76 0x201c1b3887d0d2e 0x10ec0d28365045e 0x26b4524850f1016) (w 0xd3c3ff887d0d22 0xda41b3836500be 0x8bc40388030006 0x17e06081dd0ff6))) (q (q (w 0xe0c08587270f95 0x10ec001822f054e 0x29e2001c05f0d8e 0xc3d8805f86c2) (w 0x7762fe880a8183 0xc8411c801d06a5 0x133c58686bf16d2 0x1f2c0f8827b035e)) (q (w 0x292435a86770bae 0x10ec2fe880b101a 0xda41b28601100e 0xc3d88ceb0fc6) (w 0x1d7a0d7c0c11006 0x103c6d686fd1b8e 0x1b0428185770ff6 0x148435988870d2a))))) (q (q (q (q (w 0xda41b383651492 0x33ac3f182451006 0x7743ca80030f62 0x3040d78601100e) (w 0x1c740b285848183 0xd9425b85b508ce 0x1ec467587e306ce 0x201c06087ff0006)) (q (w 0x292453c8802835f 0x1a444d681af1016 0xda41b3836510fa 0x3043ff80030f62) (w 0x10320d7c361100e 0x1fea0eec4a50806 0x1ec41b081af145a 0xb7410341af8006))) (q (q (w 0x148c22b880b0e3a 0x1f8c0d784b7077e 0x164c00187b119d6 0x1bf43468082840f) (w 0x19b400683d707ba 0x11943fd83c50886 0x2f451684f108ce 0x1ec42fa8a79096e)) (q (w 0x1d7c06087ff0006 0x127c0708593035e 0x3e20d7c20706c2 0x13bc1ea8633098a) (w 0xc3d889bb017a 0x20320d7c1af06c2 0x28f439f82c31452 0x138423280f308ce)))) (q (q (q (w 0xd840d780bb09de 0xc3d88ceb0fc6 0x82a001c0c10ffe 0x96411a40c181ee) (w 0x81e61784b2835f 0xe36380030e29 0x1bcc117c8150345 0x173c00b851a869f)) (q (w 0x112c016807906b6 0x13a430c842b1952 0x17f4386873308fa 0xf6407a84c10c02) (w 0x4fc00d85ad0ba2 0xb60a58145029e 0x7fc1c18ab51631 0x1e61c885fd0c02))) (q (q (w 0x14602880eb0255 0x329a075c1b3035d 0x84413541af916a 0x2d545eb41b393fe) (w 0x22406482390a7a 0x1242a980070b7e 0xd1c0ed80f101ea 0x87c0d98199032e)) (q (w 0x18040c181b7007a 0x298c6b989fe8367 0x87c0c186010366 0x23aa0c1c03d06e6) (w 0x2f5c2c180550472 0x229414f82fd0c0e 0x6d422281a31726 0x1644160846308ca)))))) (q (q (q (w 0x3841ae83b5017a 0x173421b81e704f6 0x7340f785ad069e 0x6ce67587ab03e2) (w 0x2f5c04381a118f5 0x257c00584e709ca 0x2f430082c108c6 0x16fc0f3827b0a06)) (q (w 0x7bc2d685cd086e 0x33ac3d581f1039a 0x68a0d0c0e10366 0x10dc0d08a2105c2) (w 0x6862d687ab03de 0x336c05086f518e5 0x1fc16183d5039a 0x6d403b81d903be))) (q (w 0x2f5c0d185bf086e 0x424087833f0682 0x16b43d581a1099e 0x42667580f101ea) (w 0x6d4087c0bd07a9 0x133c19f83410346 0x343 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,222849156487367541195838472202),(13,1277980),(14,864778000343646241),(15,53337301812014360908795231627752177681),(19,6789163015433339715732),(22,69823767959814360736735263),(23,69823841746828046554751146),(26,454634856505781752285016908601761049657410),(27,131957033476273),(34,544755279439118145865691332752),(40,10551947481160811274251),(46,2039994),(47,127008291348594),(48,1085481321395208337),(52,9150517408498885935224),(54,129207314800754),(55,127005874454574),(56,7969808679346279465096),(57,15704719384),(58,12214255649),(59,1058448728514699406),(60,129208120254578),(61,9150449855604658192552),(62,136355079987377),(66,8855504637145870639246),(69,8855274878243026100282),(70,708186330525489717430808944659),(71,129205167054999),(73,34456821090472030252523530),(81,1080969475833340048),(84,121510666289266),(85,120408737988662),(96,8080516178031087370354),(99,1058466873409642610),(100,123707273224246),(102,4462667441651053929332178511077516),(108,8154420248466060157078),(109,129207314800815),(111,4169428075403597389838),(113,12483526684),(115,8276094665860160089353458796740640),(116,1058466322848080014),(117,1085494515534733454),(118,10551947470165694996494),(119,14206428078128464511811598),(126,195611453197918226425913270294),(129,279803767063804708592002768913),(131,8670960626971792859293),(132,102816619405467),(133,8855495628299160641650),(135,102816619479154),(136,15705047104),(139,8892393620597372199057),(140,9150409317152643817502),(141,542281209391555010140188172302),(147,299598114081900267279946555406),(153,12215115830),(154,119858982264886),(156,127006882013353),(160,864778000343957537),(161,10551749296388726538257),(173,1008911880117420065),(174,1917106),(176,711652313672458273),(177,8265123235306245586977),(180,986375740105891990),(182,86441110935733452277014553),(183,10551893430268634284049),(184,10671562897),(189,36573585072016539659739153),(190,1080993118353219699),(191,279803768724034196522601160718),(192,8892253987565024190600),(193,37389000026608583168143160737224859695),(195,13023694082454073901085),(200,247723820377620494),(202,1117015863091757145),(205,123709890978009),(207,123705327009863),(208,842273747042017394),(209,12081004712),(212,72845455256526777952116872),(213,13208413748962376736809),(215,10588994101595125514272),(219,15100739608),(226,10201489432),(227,16644915320),(228,71946493676246668789299004826024402958),(229,35892867960861675912731335517142376462),(230,1425454),(231,239478555724302879372056982676053456799775627191435274),(232,36572404390318332344320032),(233,119861264679027),(235,1080966727188471920),(238,66800900107524870496313370),(241,136904701649103),(244,10994736881380184383498),(246,129204428857517),(249,115459459637401),(251,1053944579131490446),(255,1058472919313989746),(256,117269494288334069109948482),(257,106115288629401),(259,614074783593735162487037575282),(260,1008926723255050264),(261,842273745968218226),(262,8523350638987691802726),(263,128658296512614),(265,544757696995631995089851752600),(269,8855495625549374685325),(272,3288653839),(277,1053962723153625202),(278,124259512238194),(279,136901480054956),(281,8671005648673207345294),(288,8265118736654823309345),(292,1916979),(294,16711852146),(302,5903674261699916734497),(305,127008157278374),(313,15704965174),(314,10201333784),(315,100617462112370),(316,102816485367922),(317,102816619585650),(319,100067639189619),(320,837770147146154099),(323,1117015867520909405),(326,8264852999535111446558),(327,11806461178467179749408),(330,8043645194136902647841),(331,1013393482733314071),(332,14161666199),(333,12886073408),(346,115459392487574),(347,6899906540717217112215),(348,6973693518111768363158),(354,129208120107122),(356,123617129618052973334986786),(361,8670956116774760177821),(364,11806479223652350337056),(365,136354610241650),(367,12483493912),(370,8523418198480466337951),(371,34155991763780352531103776),(372,864778000343892001),(377,8855148809891133005857),(380,765697708895248445),(381,299605367821352953635194265625),(383,15436873824),(384,1049462423068196978),(385,1116994424628682904),(389,34155069282443334821085215),(392,123705662242846),(394,851283145722814619),(401,9150666053128802877545),(402,584378731272890501937238499342),(403,1117016964482875506),(404,134155586650226),(405,105565599793213),(407,123617277192009961460531234),(410,886437612163849164542370693178),(411,2515266397298923014271456770277404),(421,7084391996402779259034),(422,120404375912547),(427,8265082710607388655760),(428,119311240388783),(430,1008911880251703329),(431,1008911879848984609),(432,14698569842),(437,14794739153262386675778),(439,842273747243212914),(440,134154512908402),(442,16624574865262352122691598),(443,9150593972440189042721),(444,14228750536),(447,179227241021511),(449,129208120270962),(450,129208120057970),(452,12550660142),(455,15705333875),(458,124808731189362),(459,119860996235379),(460,14496743561),(461,12987016787981905813536),(463,14295916658),(464,118761148956823),(465,120410080493682),(466,824245603696648223),(467,1917109),(468,1017937225542475890),(471,1080993118353318063),(474,102816619053134),(475,127007620407462),(476,12175328519691929477130),(483,13892968598),(487,15436898419),(488,1117016966630621298),(490,842273746773524594),(492,1013430326775996573),(493,129207784546474),(496,1058470171273437386),(499,14631477459),(504,7564079388915934544008),(508,1085484072322023622),(510,1121511768218574962),(515,1058473471284658290),(516,117108257243250),(520,299615645461855733345564278798),(521,136904366006386),(524,1085496716705767622),(525,116562259992721),(526,119859720986781),(527,864795044317855900),(528,1062978720179503218),(531,1085494518957351078),(532,995411529951715485),(534,123709756219506),(535,995415378645115086),(536,120411020378226),(539,102816686727282),(540,74962256311735308865028210),(542,1058472920589443186),(543,1017933924792713330),(548,1121520564580032626),(551,1058466321506099314),(552,106113476198430),(553,16711827660),(554,132506319429747),(555,14564294809),(556,1080990366956904563),(558,118761349890119),(566,1693488165703065656),(578,13691830425),(579,279803768576604364068803043350),(580,7121285485649173102707),(581,463043376061025054576750100511),(588,15101272268),(590,1117016964818419826),(598,3579078221848289452046),(599,123159933321309),(600,12886425664),(601,9150602976892477169778),(603,14698610802),(605,2515266406971510306941989988876316),(612,8301958157414907936913),(613,134155586986098),(614,6936818041063652671602),(615,846779546565165170),(616,1017928976990388338),(617,950372784764707016),(619,8670816494190054449266),(624,120411019985010),(630,194621209395299),(631,120406859235442),(632,15705358563),(633,1017916332539568242),(635,53199119357155448965939336),(637,13429788191944845393964),(638,1523827),(639,9150666051479267770566),(640,8597025012095827361942),(641,1695927),(642,977397681265098894),(646,129207717552242),(648,72544220132991775053922418),(649,8634062612682207576178),(650,1080990919330308294),(651,9150666051479267647654),(652,9150593983438795243670),(657,16711885004),(659,121510599155912),(660,299615645461932311582196629529),(661,59822521789457141373682874577469112358),(662,1121524408642306150),(666,1121523314097250473),(667,864776896872423488),(668,1117024664621465800),(669,1117024664621465777),(670,105562713768000),(671,1117020816129196200),(672,1117024664621220008),(674,14832836817),(677,121510733349021),(678,130305953980587),(681,14630903923),(686,1117016964952678514),(687,869297544567799922),(688,2515288693821595256373964144181282),(692,100616052662417),(693,1080969473349263407),(694,131957301805228),(696,34156139369260888915304480),(701,8670987648569691291822),(704,132506654990511),(707,931039112868091517959456620582),(711,1058472920589369458),(712,127006143864946),(713,120960977551474),(714,8523382169133691535474),(715,1042382087290659613793833115686),(716,842273747041992818),(717,6936818044912748806259),(721,1058466873409683661),(722,1058473471284396146),(723,14757953769650516557876),(724,842273197286178931),(725,1117015867454496920),(726,1785971),(727,1917043),(728,136355885252788),(730,136903895752818),(735,102816619290738),(737,15705161806),(738,12483543070),(740,136904835522726),(741,136354610167922),(742,109413957820530),(754,14352125398379102158906),(756,37783396393906147640672288),(758,14697775193),(759,127008291078258),(762,14698012786),(763,13892763790),(764,112163474890905),(772,986403230916870298),(773,13960339607),(775,2312442300355490579888528234397714),(776,1823994135250616330),(777,1842008533760098314),(778,15089887040847405711394),(779,3449143),(780,123709286916241),(781,3514655),(782,3547439),(783,842273747646120104),(784,8633923006042299809964),(785,842274297670369447),(786,66497598520821549844570252),(787,3449113),(788,3514649),(789,3547417),(790,96768164479022),(791,120407261962397),(792,3383583),(796,8265118726203019632697),(797,3547423),(798,8782530966338704681682979587874833),(799,14647165183078376472610),(800,19646778751849431402987537),(801,14499591248083033849922),(802,842274297670369430),(803,1945611670450126886),(807,1040450825162973326),(808,750248187656341085507639566350),(811,3481903),(813,34155991687194967395319822),(814,113811266068649),(815,12282380463),(816,1589801458478759958),(817,986399382491603098),(820,3547447),(821,1058458625931321514),(822,3579064710499651502097),(827,3547457),(828,14647165200672710262850),(829,8670956116774760267930),(830,279803768244540444497489870862),(831,71946493708433412669367604883407241247),(832,871584749322576784880501506073),(833,1013430327245922507),(834,15052993570294320398402),(839,3383631),(841,3481935),(844,3383643),(845,1085496717980950733),(846,123709890961565),(850,869297544366366874),(851,123709890822301),(854,11806208974138932191257),(855,8855495625551522644155),(856,3481959),(859,132505379938449),(861,1058448728514674830),(863,8080516178031825715357),(866,9150449851754554531870),(868,98967926169768),(869,14228775057),(870,3416435),(871,36572035410387666330664985),(872,13892763793),(873,72844680538322124993282214),(875,1896081971361808440),(876,842274846687944858),(877,127008761348303),(880,23879015370781403396653070),(881,8634058125577939419334),(882,136903426408631),(883,15237519564973598654478),(884,132503232192687),(885,1058466322848104590),(886,29319698112943136232964110),(887,1053968771340189810),(888,7121240445803802607646),(890,2398328957001978265617),(891,15503917263),(892,1035913683047817277),(895,871584749101432061770966245408),(900,136904701501644),(901,869295894763380881),(919,120406858940439),(920,1116976274834137143),(939,8265010643666361106462),(948,537303760446339025694892982352),(955,36574286156395326617550880),(962,8265069173412978876431),(971,1058459725644046478),(973,23878056036510077672480790),(977,1058460275534569670),(978,1080993118353596618),(980,15503917215),(981,15705260215),(999,648586521364258831),(1002,16711803063),(1016,792352958149339777467081490464),(1019,9150449853955188408377),(1041,123159933567072),(1050,4543799557155107736773363735101585),(1051,106113543643278),(1070,8855473083357954695207),(1072,9150621011629736509529),(1088,113813011112078),(1090,990912328102273183),(1091,3383655),(1092,61312669742154085686137148401164484639),(1093,2629919),(1094,19647258430245742634549270),(1095,2548015),(1096,1040451924406165709),(1097,9150621011627119288416),(1098,19647110820264355939172366),(1101,29319698112935438443741216),(1102,10551974489564368805902),(1103,3449209),(1104,299615645461891771489036132384),(1109,3383599),(1110,36573843403009611417452576),(1111,299615645461932312132019552281),(1117,103915862737067),(1118,14630977560),(1119,11437445227251558137903),(1120,1058466873409683663),(1123,14497218767),(1126,19647073926779507122053142),(1127,11142297321521979711530),(1129,11806425149669892284448),(1133,55315034689386229911437448),(1134,1008911880251637793),(1135,127558852591791),(1136,100615985512590),(1138,7121285486749087408273),(1140,14027399318),(1141,14508844018487257410519054),(1142,102266998014131),(1144,1445681871819423758),(1145,14508844000472858901004302),(1148,851266649557827642),(1150,87971601784974),(1151,3514721),(1153,1445708812874547232),(1155,1292586425543950368),(1156,1786042),(1157,101167352111254),(1158,1085495068377850032),(1160,15100510272),(1161,106113543651481),(1162,12323397862743259406350),(1163,3383607),(1164,36574286084320138514333728),(1165,36572404367797585294180384),(1169,2547999),(1173,16644522104),(1174,14315123807345938333762),(1175,98967590600828),(1177,11179235868758369755168),(1180,195611453197918226425913270297),(1181,1062978718233223343),(1183,19647258394225192422604814),(1184,23879015370789649801011222),(1186,1085494517078286505),(1187,14832607381),(1189,1044962120432017583),(1191,100617327722526),(1194,19647110820264355939139598),(1198,3481969),(1199,8855301948225745174700),(1201,11806208971939372072977),(1202,986407079945748630),(1207,13893189774),(1208,65289669010057027776749704),(1209,102816753819802),(1213,102815008792729),(1214,13872496542762679066649),(1215,19647258394225192691040270),(1216,8265127745504016564378),(1220,103916332564659),(1221,13872496542762075086873),(1222,13208332681418425950255),(1223,113810192195734),(1224,14631256189),(1225,1058466322848465038),(1226,96718529974000387191210001),(1227,1058448728581857422),(1228,279794095952431733781381193750),(1229,19647258430258388293386262),(1232,299616551934913580619228512281),(1233,711647914283884559),(1235,118761148981398),(1238,3449191),(1241,1058469622188712090),(1244,115461070446742),(1245,1720487),(1249,123314123386405014953541657),(1250,93469830922286),(1251,14094508182),(1252,120410617782426),(1253,15503999127),(1254,123709353934998),(1256,14094557334),(1257,986407079274307734),(1258,1085496717511073962),(1259,1116998273120706712),(1260,34155991763778153507848224),(1261,15638012054),(1267,1085496717980852429),(1268,7121168360166916481039),(1269,1058466322915647686),(1270,299615645461932312131952443417),(1271,106115422740637),(1273,16926990841650492131688462),(1274,11806479192865420607517),(1276,29319698112917294823981070),(1277,8855495625552529318092),(1279,936845490254913676),(1280,127007687565462),(1282,1085470326815842477),(1283,1917111),(1287,29319698112943136233275424),(1288,102815746965565),(1290,29319698112917294823981078),(1291,13577312604388730871887),(1292,96718234826095207838384153),(1293,1085494518957400233),(1294,12987052816778052313120),(1296,12282306713),(1297,6789122479188201341073),(1298,15503917239),(1299,15571148975),(1300,4612122915974116999197),(1301,1769682),(1302,14094557367),(1303,11806479192865622130720),(1306,123705729687694),(1307,34155991687204313848217632),(1308,1810645),(1309,1040428282691272873),(1310,13356171447),(1311,111225344855148633803726895),(1312,14094090329),(1315,2515308503280075497729613917339700),(1316,13208413754460270772294),(1317,100617193595030),(1319,8264852999535111446559),(1320,8043600154838469697559),(1322,1069686582993772866731728175118),(1325,8707921672962785812686),(1326,11812397102),(1327,120411020501142),(1328,36573843362462369485094944),(1330,14094090383),(1331,7748465777505060724878),(1335,12483428368),(1337,118760544854169),(1338,136355549470817),(1339,15503868057),(1340,15503868087),(1342,2292152473388800892537029227970585),(1343,4464548965583463874585),(1344,11806479192865622065184),(1345,91280651564806763794784270),(1348,279803768724178326555627741209),(1351,14093443095),(1352,8670987648569556943002),(1353,15503917206),(1356,14497161399),(1358,11437508310082001494038),(1359,1950157048700657686),(1361,1058449279075893421),(1363,10551785325185745502233),(1364,130306826453197),(1367,1040455771018895529),(1368,824246703410585742),(1373,102815075917981),(1375,16926990841650492131713038),(1376,544759208448090440205664985228),(1378,111611974123661),(1380,10671571086),(1381,14497210518),(1383,1058448728716075162),(1384,309514329630138468605683433504),(1385,113648177637742084650664052),(1388,12214558774),(1389,14631223350),(1391,12483739702),(1392,581892876302411263828397621402),(1393,123708346933398),(1394,279798327561762288056119066655),(1395,117269494144196338226946082),(1397,4612122915974116933661),(1398,1116992773347090489),(1399,102816485294234),(1400,15503999151),(1401,1085463728873414798),(1402,1058449279075868826),(1403,1058472369826644083),(1405,12214255646),(1406,7674741847755775393932),(1408,1932165742687092768),(1410,8670987648019868377263),(1414,11812593834),(1415,1720463),(1417,1008893188419747873),(1418,13960339601),(1420,14497136807),(1423,1896081971361939512),(1426,1116998272919207993),(1427,1040432681274704047),(1432,11031603344631304355874),(1433,8855495625550381531290),(1434,12322861933837510909966),(1435,15503999119),(1436,13288783961),(1439,8486511180284925698087),(1440,4178636939804741314811721683304474),(1441,927828394320977935),(1443,34155733468823776722681870),(1444,62871706577752443885592712),(1449,12987070831177165439005),(1450,2398324453952106733582),(1452,1058472916629209118),(1453,12322934001327489499150),(1454,8855365002462174257199),(1455,7600923336362504347663),(1459,837768498281513018),(1460,986391134678106271),(1461,102816149790893),(1462,56523923687580202316316702),(1464,810742502202261534),(1467,36574286124867380446691360),(1470,102816753819818),(1471,101716571013289),(1472,7969898751338826875028),(1473,837765749569536142),(1474,842269349196808334),(1475,1080987069696835665),(1476,119857237205085),(1478,1013397337601654926),(1480,9150566928848098377817),(1481,1117020816128934038),(1482,57128054056024804384047118),(1483,463043377573595008880301309966),(1487,11745353882),(1489,1008892086759727135),(1491,986391685037899935),(1493,13355966618),(1494,118757927370902),(1495,53199082463666751791022216),(1497,11745362079),(1498,1058470170803527855),(1499,39881383643388025501506792008601681967),(1502,96768768680081),(1507,9150666030035837517881),(1510,8892141388778314014750),(1512,990912328639144093),(1513,1008926173902381086),(1515,14631026718),(1518,129206643695786),(1520,7600878300365559554063),(1521,927820696397815889),(1523,931005871429635980159749652510),(1525,12349530255),(1528,1117019159747502185),(1530,827011653689239581708784320526),(1537,124806650757288),(1542,129205167063215),(1544,990912328102273181),(1546,1058448728514674833),(1549,102815746203699),(1551,8782877617357913024862267493269518),(1552,1040432681274720431),(1553,13208413754460270772262),(1557,129207314809039),(1559,8375664084311025746090),(1560,12986944727088460570656),(1562,986394433817034909),(1564,8486430115490425069607),(1566,15704653840),(1567,15704998003),(1569,69518842685763405895426071),(1570,1008893188151312417),(1571,1008905284121591904),(1574,102264246001680),(1575,279803768724178316658479456278),(1578,15705309280),(1579,15034171488),(1582,747805852612901954708832616486),(1583,10738720922),(1584,11806425149670160719904),(1587,101167352119471),(1588,1085496716705767594),(1589,117570471175457090184601610),(1590,10588894999310626013198),(1591,129206173704365),(1592,1917146),(1593,14631305280),(1595,1058458625931436205),(1598,113811198918822),(1599,128657893859424),(1600,2398324453952576544793),(1602,1058442131310518414),(1604,10551893420373096783894),(1605,824254950418817166),(1607,869298093518168209),(1608,96722920708922994317451296),(1609,279803768724178326555694850080),(1610,123314123386407213708361757),(1611,299601136580997818180438376462),(1613,1072111387911702669827462397966),(1614,2398346975798534291481),(1615,66497856833787026402918545),(1618,16107651184),(1619,12987070831177367224352),(1621,55617266144289887205113992),(1623,66800826302568819349110920),(1624,1523813),(1625,16108044400),(1626,16107913328),(1629,1008911880251736097),(1632,128655343992862),(1633,7600896314764337471503),(1635,1917114),(1637,1008893188419584033),(1638,15704768542),(1639,1080963428250927248),(1640,810742502202245148),(1645,14630912016),(1646,15436824678),(1647,16107069552),(1648,13825949774),(1649,96722736381154319414001696),(1650,1080969472007086127),(1652,711654513232846881),(1653,1581239),(1654,1116976278793887833),(1655,9150422813660022513722),(1657,2398328957002448101393),(1658,8043708236831480209423),(1661,927843788423290895),(1663,7121285486749087408281),(1665,279803768576604378913216659487),(1668,7121285482350571135129),(1670,711654511353274393),(1672,67707926414584620285657121),(1675,74962256293718160435437736),(1676,16643981427),(1677,1035947773276839975),(1678,123159933067360),(1682,119859652853819),(1683,15033909344),(1684,128657894359136),(1687,716158112859955233),(1688,113262180851790),(1689,8486367051903113371681),(1690,16644784248),(1691,1085468127255675049),(1693,864776898683871263),(1694,18777373921610477701906416211834716191),(1699,65289853522512868277403784),(1700,34154552733070276633559054),(1702,1646745),(1703,10738720913),(1705,113810192195737),(1706,15680241426590918516753),(1708,113810125045910),(1709,13892837530),(1710,65289816399338940839149704),(1711,38219483530618670629929661365341126678),(1712,1769615),(1714,1855536378696826912),(1715,544759510679549847462653173908),(1717,8634085138376321482785),(1718,11142342363015744405542),(1719,11745443889),(1721,1080969475833340078),(1724,136901480038553),(1725,279803768724178321057532600345),(1726,7969930276536218427532),(1728,8855419053355559501905),(1730,34154552728566677006180377),(1731,1085463728604979342),(1732,16926990787607296603275286),(1735,96723215973969593341706272),(1737,2312442301262406305528384630046738),(1738,12987016787981637378080),(1740,8855365002463449587776),(1742,547203653097566359689537773593),(1744,1720409),(1745,1058466322848489614),(1749,2398324455051618361358),(1750,12322780866295170981919),(1752,11437274089914821189654),(1755,129205167022126),(1757,515031418541203677887104163887),(1760,14631419982),(1761,1062978719843836079),(1762,15436562534),(1763,123707340349585),(1766,113813212414094),(1767,12349530278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574500 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28420d9c1d70fb5 0xaec15f8353056e 0x225431882c30cde 0x8c402482390256) (w 0x87c03781f10d76 0x147c6aa41db837a 0xdec0b7851b0c6e 0x76c5a08d31189a)) (q (w 0x1774092806f037a 0x5be2d7821f0a06 0x6cc0b7845909f9 0xae418c416f8bba) (w 0x34dc047892f0367 0x8542e8816f0da6 0x6ec0f882311b86 0x97c0be416f8b5e))) (q (q (w 0x6ec0f8823102de 0x5be1e784fd0b5e 0x16bc0b781db09f9 0x19141df8c7682df) (w 0x1ccc05e8a3d090a 0xb0c16782dd0f8e 0x134c297851a82fb 0x28ac1c88a93002a)) (q (w 0x18d42c48b1e83bf 0x384686812b024e 0xb5425f89b3020e 0x16bc2d68d19032a) (w 0x7142e8877509fa 0x1a4c1bf8034842b 0x227432186370d0e 0x210c205846f08d6)))) (q (q (q (w 0xf2c10a852d0bfa 0x141c42b85d90bb6 0x1dd423386f71042 0xc28f81c50ba2) (w 0x185c54e85b8806b 0x13042744215913e 0x18d4096813f1a1a 0x34640ca82d5042a)) (q (w 0xd41bc8533076e 0x7340e2851f00aa 0x28404780b30a36 0x10d400a87750f8e) (w 0xe443d48a251526 0x16bc27e85ad1456 0x174423386f71042 0x1dd46ce81c4806b))) (q (q (w 0x2e405984a11086 0x10d41bc83bf1366 0x8562e885af0b5a 0x5c33d882108b6) (w 0x337c23385d10b5a 0xd41e783af039a 0x210a12fc4fd0b5e 0x79c0778605029a)) (q (w 0x1546c287f90912 0x2e40598775038a 0x337c2e887c709fa 0xdb44fd88210142) (w 0x7340d685ad04be 0x13f42d783cf075e 0x17443e3803510c6 0xae62338bac84bf))))) (q (q (q (q (w 0x129466589330451 0x128433181e71086 0xde41df8a911366 0x1dd402a8463070e) (w 0x10d466f84670572 0xebc0e681ad1482 0x218c27e85af079e 0x16b42e887c7006a)) (q (w 0xae456588208573 0x97e2e8846704be 0x27ec1e083e11855 0x1c340108d5c8573) (w 0x4ac0a18733027e 0x2bf20a1c753154e 0x1c341f484631ac2 0x8e4123855717ba))) (q (q (w 0x195c114822703ce 0x16bc1b981430c6e 0x218c0d683cf08ce 0xde215dc5d1006a) (w 0x117c2318435070e 0x15466f84670576 0x17442d682b91042 0xd41e783af039a)) (q (w 0x119c4e984fd0b5e 0x3dc3ba80f501c2 0xaee2e885ad09fa 0x142c3fc85ff17e1) (w 0x18d42c58d85135a 0x2cc0978375038a 0x208402a82bb0142 0x38407b87750572)))) (q (q (q (w 0xebc0e681ad04be 0x13f42d785ad19be 0x1f1c01a8863079e 0x17ec68c412f8ba2) (w 0x6b44108d0d05f6 0x2cc0e68993038a 0x16bc0478017001e 0x1dd407a803510c6)) (q (w 0x17442d684fd01ee 0x126c22e86e0802f 0x8a40f385590766 0x15409586370cae) (w 0x2ed212fc0e1035a 0x18045d142bb93a6 0x118421a83f885bb 0x97c410838d0782))) (q (q (w 0x5c15d81cd05ba 0x13f407a80f70eea 0x17443e3886308ce 0xd41e785ad0b5e) (w 0xe1c52f8378802f 0xd41e7869b1672 0x97e2d685af08ce 0xaee2d781f10b51)) (q (w 0xb760a582cd01f9 0xb7417dc6030ff1 0x1bac0e287751042 0x28400780b30172) (w 0xaec0e681ad04be 0x1f1c43184fd002e 0x16b42d7812f0ba2 0xbac0ca4017806a)))))) (q (q (q (q (q (w 0x26cc63b81a3045e 0x28f41bc8973077e 0x2a645158463086a 0x13f42e885af017a) (w 0x4be2d68467002e 0xb0c22a8ce51129 0x73451e837900aa 0x28ac0b78463086a)) (q (w 0x1dd40a280bd1532 0x38408480f70ea6 0x140c3fc8821025e 0xd41e7801719d6) (w 0x174427e85ad08ce 0x33945418c90802f 0x185201acceb0ff2 0x168411d812f847e))) (q (q (w 0x18d444f85bb112a 0x136464a817d0256 0x17ec4218d19143a 0x19bc34f80350c02) (w 0x4ac31b86310cae 0x2f40b781cd00aa 0x3dc3a98775028a 0x16bc2d680e10212)) (q (w 0x13f400b88570f1a 0x140c4108ceb0ff2 0x188a01ac0030ba2 0x5f468c416f83de) (w 0xbe449f8ce50bf6 0x69467587f90b5a 0xb0c05e82bf02de 0x13f401a85af0ba2)))) (q (q (q (w 0x6d60da86be82fb 0x2f415f816f02fa 0x13f42d785ad0586 0x198c1df837882fb) (w 0x29e40e08263086a 0x10141f941c1944a 0x19bc2cf868f0976 0xc841a8891914fe)) (q (w 0x292c2c1854d063a 0x7141828cdf1086 0x23a44ed88a108f2 0x34641c98a991a9a) (w 0xecc1df86e506f2 0x33ac3fc88570bb6 0x218c05e81011042 0x5c0be85030382))) (q (q (w 0x25cc2e885ad0b5e 0x706001803509fa 0xcdc68c829116ed 0x8ec3728351047e) (w 0x136435486771936 0x129421484c11086 0x1fe442b878d0bba 0x140c05e810119d6)) (q (w 0x10d42e8801702fa 0x5bc0da41018b5a 0x28e424f41b5857e 0x404250422f886a) (w 0x6d411781c10946 0x13f42d785ad017a 0x2b842d74101806a 0x18044c041b589fa))))) (q (q (q (q (w 0x14045258cdf121a 0x79c0f781a315ca 0x25cc1a582b3036a 0x33ac3fc84fd0b5e) (w 0x12842e885031042 0x5bc0da41c18b5a 0x16bc0e082bd057e 0xd5a0b7c4fd19d6)) (q (w 0x292c2c1822f0d6e 0x25cc36c81a30a02 0x2b9466f86450c02 0x13f40f381ef0a9a) (w 0x5bc1df8ceb0ff2 0x1540be8101017a 0xd42e885031042 0x25fa0dac5af0b5a))) (q (q (w 0x6240f483ad1b76 0x1214326849909a6 0x100c308846308ca 0xfcc04880e506f6) (w 0x1a3c0958c891b5a 0x7e410b866f0c62 0xc7417c841f06a2 0xecc1df81b5063e)) (q (w 0x16bc2d680bd02de 0x13f43c685dd0bb2 0x49401a8ceb0ff2 0x154080875302fa) (w 0xc2e885031042 0x10d430c84e88123 0x210c23e83d90982 0x53c0a987330e1a)))) (q (q (q (w 0x24409f83a50296 0x1fe427e85ad024a 0x72a048c5d119d6 0x339424c870d081e) (w 0x18044d9817919be 0x33ac3fc85af0b5a 0x2ec09b85031042 0x2443ba88e10092)) (q (w 0x7a072c0350ba2 0x62c1218963017e 0x33ac3fc88570e1a 0x1d4c09f85031042) (w 0x15c00fc0031086 0x4fc0be810101ca 0x2ec47081370092 0xd42e880910eea))) (q (q (w 0x2dfc108826e8123 0x305448586d30462 0x2b3c57a80bd0376 0xd404881cd03e2) (w 0xd627e85af19d6 0xd4048c5a909f9 0x5b444586ac817f 0xb442140e58296)) (q (w 0xb627e85d102a6 0x2d1c64e82fb19bd 0x210c66581c500aa 0x1aec24c8457039a) (w 0x13f44dd8b0f1456 0xecc01a87c7002e 0x16b41e08821077e 0x126c2e887750b5e))))))) (q (q (q (q (q (q (w 0x2fc07080f501ee 0x2fe2d684fd0642 0x18d42c4889f1315 0x1540b681270203) (w 0x73466581c51a32 0x1aec24c84570a46 0x126c4dd8b0f1456 0x1f1c00b80e101ea)) (q (w 0xf0441083bf006a 0x2fc5d387750b5e 0x49e2e885ad09fa 0x5be5158d4d09a5) (w 0x13f405f81270639 0x39460d8daa817f 0xcec2cd40e580aa 0x1fe4301856d033a))) (q (q (w 0x2e40e6877501ca 0x118c0e28821011e 0xde41c38d4d1b46 0x1f1c5158d61086a) (w 0x16bc2aa85d1006a 0x3962d684fd017e 0x1dd455381010d9d 0x38407a80f70ea6)) (q (w 0x49e27e85d10b5a 0x148c0e28d190b52 0x1f1c00b80e508ae 0x39627e85d1006a) (w 0x1542ba8d6f0399 0x102c35189f912ba 0x3844218ccb1b2a 0x2a4c57b417d8eea)))) (q (q (q (w 0x49c399847d0166 0x20840be85fd1a32 0x41c25088851856 0x27545ee83e519be) (w 0x174401a87c7002e 0x2fc2d785550ab6 0x2fe07285ad09fa 0x2f8c4f7817b0ff1)) (q (w 0x210c4c08d190e1a 0x137c0e2852300ae 0x17e4231813d1ab2 0x3dc4428bab0172) (w 0x17442d681f1039a 0x39605f85af09fa 0x2ddc26c85890cc1 0x5ee16a80a7029a))) (q (q (w 0x1540b6810113e5 0x358468684011042 0x5ec42184990982 0x7c40e6801705aa) (w 0x29c1c384a1094a 0x10d41bc8d4d038a 0x16bc27e85ad0946 0x1dd401a87c7017e)) (q (w 0x210a080c5d101ca 0x1fe45db8cdf1a7a 0x35842fd88810bfa 0x40468c847f0bfe) (w 0x10d425283791a9a 0x215c3c684a30942 0x7c40e68035002e 0x2fc2d784fd0b5a))))) (q (q (q (q (w 0xc2e880e50eea 0xf3c37b88208203 0x34ec66f86af0916 0x148c2ff85fb0ff2) (w 0x1dd42d781f1039a 0x16b407a85d101ca 0x2fc27e8101062e 0x28ac21a837881cb)) (q (w 0x49c39984571a9a 0x5c08080e51a32 0x17442d680350f8e 0x1fe4302884281cb) (w 0x343424584870203 0x5c05080b3038a 0x16bc27e81f1039a 0x337c2e88775017e))) (q (q (w 0x50c6368862824f 0x1f1c02a81271526 0x7c40e681e7006a 0xdcc05f85af09fa) (w 0x17ec2e8877501ca 0x208407080f5062e 0x13f42d68d6112de 0x128444285d1017e)) (q (w 0x1542093c4fd0b5a 0x337c10a8a93079e 0x7c40e680350f8e 0x35844b7882106da) (w 0x17442d68a2b092e 0xf9405f85af09fa 0x49e2fd80e5024e 0x365402485051041)))) (q (q (q (w 0x19d445588ff044a 0x33940b28a190cde 0xf3c1c885ff0ff2 0x79c01a87c7002e) (w 0x16bc27e81f1039a 0x174423d884306e6 0x337c0938483038a 0x50e05f80e50bf6)) (q (w 0x28fc0a088890ee9 0x41c44287f919ca 0x15443d285ff0ab6 0x208400188570f1a) (w 0x17ec66f81430572 0x49c23d84831086 0x17442d681f1039a 0x39405f85af09fa))) (q (q (w 0x11542c38cde820f 0x26b444f8507079e 0x13ec16486bc824f 0x102c50b8577040a) (w 0x38409587748287 0x19ec02480651626 0x208428286cb05a6 0x16cc05084630286)) (q (w 0x17642c482ab0562 0xd43e388570f1a 0x185c1e5837306da 0x22ac36086590c36) (w 0x195409388630722 0x5c07281071a32 0x210c2d784fd0b5a 0x30d45d141658ba2)))))) (q (q (q (q (q (w 0x20843ba82711b2a 0x10cc28288370b1a 0x146c23184650022 0x16dc569851f0166) (w 0x13fc42184eb02ca 0xe44301860519be 0xd400b812710c6 0xdcc1b685d10b5a)) (q (w 0x13f40838d1901ca 0x195444f86530d9a 0x1dd2093c65911fe 0x1240328b13025a) (w 0x1bdc28286cb05a6 0x16f40a182a91042 0x181428f8cdf1086 0x218c1c8851b0c06))) (q (q (w 0x1b0409381a5035a 0x1964455889f0c36 0x215c3c685d90caa 0x73401a87c7002e) (w 0x16bc2e885ad03e2 0xf2c1b9836d017e 0x13f40838d1901ca 0x40e0818774824f)) (q (w 0x1b2c032870d1626 0x210c1c886f70a0a 0x8142b041438ea6 0x1ddc2b889d90b42) (w 0x59620585d90ba2 0x20840b2813f1a21 0x66413f8c350286 0x147c2a08cdf1086)))) (q (q (q (w 0xe4428d86030c0a 0x6940d381ad10c6 0x1f1c00b88570f1a 0x7c40e681e7006a) (w 0x2fc2d785d10b5a 0x3941e5837306da 0x50e27e81071a32 0x27a43868d4f0ee9)) (q (w 0x25bc410804f00aa 0x49c0a182290092 0x17440f881cd03ce 0x49e05f85af09fa) (w 0x1245bb8589192d 0x4f42528843027e 0x221405c89b3026e 0x7340f3801701ee))) (q (q (w 0x16bc27e85ad03e2 0x1fe416780e5017e 0x174401a87c7024e 0x1b5a0a1c1071a32) (w 0x8a464b86550b12 0x50c3ba4165859e 0x1f1c00b816500aa 0x7c40e681e7006a)) (q (w 0x34642d784fd017e 0x174409387f9020e 0x59607b8ac88287 0x5ee02480550eea) (w 0x2e40bec0570279 0x325419b418981ee 0xb426c8a1d051e 0x180442181890eea))))) (q (q (q (q (w 0x1c3460182830c2a 0x3394121823b0a62 0x187447f817b044a 0x16f436f86dd0cee) (w 0xe4428d851d0a3e 0x6940d381ad10c6 0x215c3c685dd0286 0x7340f781e7002e)) (q (w 0x16bc27e85ad03e2 0x49c3fc82cf017e 0x34642e880350f8e 0x210a016c003020e) (w 0x23743a98cdf0206 0xfe420b80650e1a 0x30ac20086cb05a6 0x49c0168821071a))) (q (q (w 0x16b4072836d06e6 0x7c40e681e70ba2 0xb62d784fd017e 0x2f8c1fb819f1085) (w 0x29c19286970e66 0x1904121863d0142 0x215c3c687f9029e 0xecc0f380350f8e)) (q (w 0x73402a854d0a9e 0x208427e80bf03e2 0x16bc2d6802d0782 0x181400185d10e1a) (w 0x5443478d6481cb 0x3944218b3517c6 0x1541d980170e1a 0x13f405f81f1039a)))) (q (q (q (w 0x16b401683c11042 0x77a072c5d10b5e 0x6b4399886308ae 0x187431d822902da) (w 0x218a081c82100aa 0x41e0d281ad0a3a 0x3bc05384850e65 0x1a5c1fb837b020e)) (q (w 0x5c6818cdf0206 0xecc0f380350f8e 0x73402a854f077e 0x208427e80bf03e2) (w 0x16bc2d6802d0782 0x1c413f41038ba2 0x1a9422b80b30042 0x2e8c39987f901ea))) (q (q (w 0x40c09f814d02a6 0xd42e884fd09aa 0x16bc2d6802d077e 0x12640b740e581ca) (w 0x49e0a589108207 0x3bc4a0837b020d 0x40c0e28297024e 0xd43e380e51086)) (q (w 0x153c1df83b303ce 0x2fc0f881cd00aa 0xb41e0882109fa 0xd62e885af0b5a) (w 0x2fe0a681271085 0x5c376805717c5 0xb41e088210766 0x4dc09f813d0b5e)))))))) (q (q (q (q (q (q (q (w 0x1dd42d684fd01ee 0x358200bc5d1006a 0x4f400b88430932 0xd43ba80f7077e) (w 0x16bc2e884fd005a 0x2e409e80490b5a 0x13f401a877501ee 0x68a00bc5d10b5a)) (q (w 0x7c403b8b8515de 0xd61e083a2805b 0x146203bc4251629 0x1d72072c45f089a) (w 0x58438d86fb0292 0x12a42538a468207 0x55c08041078006 0x2aea080c75302b2))) (q (q (w 0x1dd2093c909027e 0x40409380bf817e 0x49e03c8c708203 0xe0c2d2846d0651) (w 0xabc13881a502ba 0x50e30b889f055a 0x13620a4c5ef18e1 0x227c47f85b7050e)) (q (w 0x336a0b0c6550cb2 0x88c11c80830486 0xf7462b8c7302c2 0x3542108a5b027e) (w 0x158c301859d054a 0x16ac21c8329093a 0x7bc0d1844904f2 0xe1457881cd1212)))) (q (q (q (w 0x2cdc21e864f08ce 0x2c0d284070a3e 0xf6c0f381ff0372 0x1e41c18a930b1e) (w 0x5861c8846506c2 0xe4428a839508c9 0x2ac3da416f9526 0x626278843e82f7)) (q (w 0x67e138859d0651 0x69e15689230251 0x58400a839103fd 0x20f430287f2802b) (w 0xd040f7859a836b 0xbcc0a381b48373 0x2dda0dac74d0ede 0x21bc41e82d5029a))) (q (q (w 0x1294233847f0336 0x534260883c8383 0x28ba0e2c76f036a 0x184a0e5c4ab1206) (w 0xc33c41df8006 0x7fe001836a83f3 0x1a12102c0031259 0xc63542158006)) (q (w 0x160018004842f 0x722049c0030125 0xc4e141c98006 0x73e00181ce845f) (w 0x39a12fc0030cfd 0xc10040e78006 0x8061ef8cae8007 0x1c1c0c283f10b26))))) (q (q (q (q (w 0x10b422b883d0cda 0x206c25b84670bea 0xd84232800d13a2 0x9fe5a9887084c7) (w 0xea2141c4b708ce 0x20f4143c50d09e2 0x2a9c318869f0506 0x11941c882630e5a)) (q (w 0x12dc1b08ceb0f82 0x181413f883c84c7 0x28409486310d3e 0x12dc0da846704c6) (w 0x494070874d01f6 0x6d407a8cb4836b 0x1dbc07b8cb4836b 0x2a7c1b841b5836a))) (q (q (w 0x70426c859d0d52 0x20f443781c505aa 0x66c229872d0ede 0x2cc05c84a50a4e) (w 0x127c4e484670142 0xd8425b84a309de 0x33ac3e081b5196a 0x22740188128836b)) (q (w 0x19dc31d862b039e 0x1cb426c87310d52 0x2cc25284530f82 0x127c4e480a1017a) (w 0xd843c4884d09de 0x7060a984b708ce 0x1a7c061810509b1 0x2a9c31a86310c4e)))) (q (q (q (w 0x54c16680a7193a 0x2f1c5148870820b 0x1d34082872d0b6a 0x1fcc0e080e101ea) (w 0x12dc233883d036a 0xd844dd810f0f82 0x4140b2876e820b 0x66c25b41058bea)) (q (w 0xd84082810f893e 0x1cc40a184f082cb 0x11ec3e0850d10de 0x10b405e86350752) (w 0x5940708129096e 0x1d340da87f3028a 0x2841b0810507b2 0x51405c876e828b))) (q (q (w 0xe4428684f0828b 0x51427084650752 0x732082c361020a 0x41465a414586b2) (w 0xa340928a4e820b 0x6d60ce821282cb 0x2fd20dcc19d0371 0x30fc21f41c187da)) (q (w 0x73e1b0849e838b 0x164c109c02107e1 0x332c0a8854b0e1a 0x271c22b847d1086) (w 0x4fc1b085f509c2 0x98e05f87330eea 0x98449782031955 0x8401e807f04ca)))))) (q (q (q (q (q (w 0x5440a9870d0ff2 0x1dd409f88431996 0x53c30c870c84ff 0x181421787f909d2) (w 0x11f45718a2b071a 0x4fc6a6837904fe 0x2fc39984090eea 0x1874114414f84c6)) (q (w 0x143c2aa86b503ce 0x239213fc4eb09e2 0x178c48488f91582 0x2fc40d6865b0472) (w 0x102c638801510c6 0x208405487c710e2 0x16c6758181039a 0x1c343fc8059007a))) (q (q (w 0x210c665815102a6 0x1c22b847d0906 0x20cc0a780491ac2 0x4fc05f873304c6) (w 0x22520a7c0170eea 0x2b9a0c0cb9701c2 0xd44246832d0bca 0x424337875301f6)) (q (w 0x215c070812b0c62 0x1fe409287e10f1a 0x82a084c05519d6 0x13c42a18109017a) (w 0x4263f083b50a0e 0xf542ef85131065 0x218c1c1886b017a 0xb0c27981810212)))) (q (q (q (w 0x15467587f904f6 0x1f8421b87e1076a 0x6062c884f08213 0xbac193892f03de) (w 0x68421b82ef05c2 0x4940a5801d0e66 0x52e67587f904f6 0x2df40f881090399)) (q (w 0x1541da42638fc2 0x4ac0248997039a 0xd4433786310507 0x24bc26b83210422) (w 0xb0c67587f904c6 0x82c07083d503aa 0x7c09d42638fc2 0xb0c67589d702e2))) (q (q (w 0x6ec0e685bf01e2 0x143a00fc3d50416 0x221c114849507de 0x1a7c410861d0d32) (w 0x136421985030d52 0xa7c0f38ced06e2 0x7c4978b7d05c2 0x20cc25781bb039a)) (q (w 0x98c3ba80c101e2 0x13ac13d838310c6 0xf540ea81a50966 0x13543f0820b01c2) (w 0x1f840c084b2803f 0x81c10883148183 0x7340f88319159e 0x3043f0827b0212))))) (q (q (q (q (w 0x5e43e78d488213 0x18040e6813b10e2 0x210c0dd85bf076a 0x2dc1ea801f034a) (w 0x1f8406081090eea 0x7e1618ceb0ff2 0x5e442184af09b5 0x306041807f0806)) (q (w 0x1c34121804f127d 0x73400581a50182 0x2dc410899707aa 0x9ec5b487d50b7e) (w 0x3060d08ceb0ff2 0x23fc06082830ee9 0xd4433786750c62 0x1664190821101c2))) (q (q (w 0x33ac3fc81ef09ae 0xbb4497815d06de 0x10dc161801f05c6 0x82a00fc27b060e) (w 0x7c0a58775016e 0x1ccc5c688428183 0x55c0af85bf016e 0x1dd406080f10ea6)) (q (w 0x33ac3fc801f0296 0x2f8c0b3889a803f 0x8e4113406b80d6 0x42602c8d868183) (w 0x31bc2a0836d0785 0x180452585010bfa 0x16fc11883cf0a36 0x4c0dd8b0503e2)))) (q (q (q (w 0x52e4848067001e 0x3c0dd82810bea 0x1b4c0d981a282af 0x57e0dd8a051a6e) (w 0xf3c07081db129d 0xba41d782c1063a 0x2dfc0d186bf0422 0x57c05185bf00c6)) (q (w 0x164675800f0296 0x6ec0ab81f10462 0x7640d1414b97d6 0x197a0abc235057e) (w 0x6ec5c181570526 0x6ec0a586bb057e 0x2f42fb414b817a 0x16046800482af))) (q (q (w 0x102c08d408d8062 0x3b20afc0550237 0x69a076c4ab120e 0x18ec0944167814e) (w 0x59e16a816682f3 0x14450e82170005 0x1e3442b861b11fe 0x268438c40038956)) (q (w 0x7320c0c7df19de 0x72435441b3964e 0x76e4a581cc8393 0x1c20f8c4690409) (w 0x2fa038c0b30042 0x153c2e540bf8ba2 0x3d418e83610a22 0x17145eb8ccd186a))))))) (q (q (q (q (q (q (w 0x53405f8ce90c06 0x2fc19e85c4817f 0x97205fc14d19d2 0x1d0a0a6c13f0c5e) (w 0x40448485d513de 0x17fc05f8159029a 0x40618384fc817f 0x53667583030e15)) (q (w 0x135405f82091179 0xa7c1498370817f 0x3c4079882282b3 0x81609f8c5f017e) (w 0x1c0c103c13f1a9d 0x9d4102874502aa 0x2ef20aac605017e 0x3fc41a420584b6))) (q (q (w 0x5641cf83610413 0x311c1a18363053a 0x96c60685ff029a 0x1f44102810118aa) (w 0x59462a825b181a 0x2fc09f8605188a 0x30d468e420582aa 0x311c14988431a4e)) (q (w 0xd0c1b180bf029a 0x4fc2ff814d188e 0x2fc62a414d817e 0x2fc4728d2684bb) (w 0xa062d282fe84c7 0x174414042838202 0x98c0f081d51086 0x181405f814d04ba)))) (q (q (q (w 0x233c44782ae829b 0x7d400a8839167e 0xb5400b855f03ce 0x8e467585ff1082) (w 0x18146238765014e 0x9841328275039a 0x70c1418d2883ab 0x70e3e88ceb0a76)) (q (w 0x4040e180151a51 0x99413485ff0fa2 0x8140a6860503aa 0x33ac03a80bf02aa) (w 0x2fc3028164817f 0x14345eb40bf82aa 0x53600b8ccd0203 0x55405f86051889))) (q (q (w 0xf5c3048908817f 0x44c066848108ae 0x35408680dd128e 0xac17a8d090166) (w 0x4fc05f8265191e 0xd0c1a2892e819b 0x48c0678d60821b 0x13f421f41138076)) (q (w 0x10fa0aacceb1806 0xd140868c030ba2 0x4360668ceb0686 0xd8c17880cd02a9) (w 0x55605f813f021a 0x353427b854b0225 0x2fc0aa81658042 0x43609f810d06c6))))) (q (q (q (q (w 0x359c22f84470411 0x34c2a28b4882ab 0x34e6b3815508ae 0x454217841b0111) (w 0x3fc64f8c0282ab 0x117c1cb8155064e 0x34c04d80cf0196 0xd8c17888ed05ee)) (q (w 0x2fc30280b319d6 0x32e08680cd027e 0x300c2ee85ff064d 0xd0c1a2898916ce) (w 0x32e0668ceb0196 0x33e67581b90b5d 0x1b4427b80a90225 0x33fc06780b30042))) (q (q (w 0xbc40d18165067a 0x2fc0658cff067a 0x68a065c0cd027e 0x2cc51140cf84c2) (w 0x33c178809901a7 0x2fc06580cd027e 0x2dc40a38c468197 0x351c22f40cd99a2)) (q (w 0x17d462b40cf9aba 0x115c2e8803f00fe 0x4fc0598021019e 0x332c0a38261017e) (w 0x2fc0658c8f019a 0x32c00d403f8c0a 0x2db42e2403f807e 0x2f9c1a68bd6821b)))) (q (q (q (w 0x245c35886d50a16 0xc6413882ab0cca 0x14842eb875b03de 0x1dcc5ac876b035a) (w 0x4340e68017199a 0xb0c301876f1996 0xd8c17b8ceb00ea 0x33409f803f04c2)) (q (w 0x181406580bf191e 0xfc19d85c4807f 0x18143ab8348821b 0x436086803f0196) (w 0x181406585d11995 0x5560a3801a8227 0x32c0aa86051a4d 0x27c06a410d821a))) (q (q (w 0xbd401580b30812 0xcec066813f017e 0xfc30280cb021a 0xa94069402b8226) (w 0x349c0a385c4807f 0x33630280cb01c6 0x9e41b0803f06e1 0x4fc178801717ae)) (q (w 0xfe05f802b019a 0x2cc086c16105fd 0x51c00b82790c42 0xd8c12d801b007e) (w 0x67417880cd0672 0x2fc09f80cb0056 0x180c136402b8c0a 0xd0c1b1819d0332)))))) (q (q (q (q (q (w 0xac589813f05e2 0x119201fc0bf0c0a 0x3642a5842f001a 0x2cc6a683c701aa) (w 0x31540a887048197 0xc1c49d86f10ba6 0x2b14059814f06c6 0x32c022812307d2)) (q (w 0x2fc04c82f1007e 0x2c4c1a1813f033a 0x86a022c6050056 0x3fc0fb8593079e) (w 0x1c5138ac5008a 0x150408e81230016 0x2cc6a680cb01aa 0xd0c01f86030bfe))) (q (q (w 0x6640ce82f10132 0xac58980bf027e 0x9c0d1403f8c0a 0x35a013c0b30406) (w 0x9c02084570732 0x2fc09f81230166 0xfc302802b1626 0x18140158b13083a)) (q (w 0x4fc1a28026808b 0x18140158b13017e 0x25941bc40cb807e 0x115c06b8029001a) (w 0x48c05980270082 0x2fc09f80450196 0xfc302802b1626 0x12040598b808053)))) (q (q (q (w 0x2fc09f854b007f 0xa4302802b1626 0x1162e880a88083 0x15141c687a318e1) (w 0x2cc1c6846308ae 0xa40a78041008a 0x1dd2014c0bf0166 0x106421870d02a2)) (q (w 0x31a022c0b3017d 0x33345eb80c78a96 0x31c38240cb802e 0x174c065815119b6) (w 0x26c6a68379002e 0xa401586051626 0x5c0864029817e 0x31fc3028029008a))) (q (q (w 0xac02086050052 0x115c27040298c0a 0xd8455484568057 0x25ec484404189c2) (w 0x10242fa8027013e 0x2a8a013c8fd015e 0xc9c27889090676 0xc5c1ed8c70808b)) (q (w 0x146c022827d072a 0x2c3c01381970a82 0x4c2fa8d4d090a 0x33ac30185ff0022) (w 0xa409f891311fa 0xa841b14027817e 0x18c0038ccf01aa 0x9c17886031a9e))))) (q (q (q (q (w 0xa4057813f11fa 0x58a013c017017e 0x2b8c0ad816912f6 0x4c02b80b9004e) (w 0x21c1f1807e8053 0x15e0b08148808b 0x2e409f80290275 0x3c4697829a8053)) (q (w 0x9c09f813b026e 0x15a031c0290172 0x242203fc0b9002e 0x13c41e8406380c6) (w 0xa1c270408788e6 0x5c103835f00c6 0x9c05c802900fe 0x60c0fb81cc8053))) (q (q (w 0x11f424c850d0206 0x73c4dd85f5096e 0xa4013801d17a2 0x84c22b406386c2) (w 0x164c031835d11ba 0x12dc0148027027e 0x9042a540638bea 0x7425b80630d3a)) (q (w 0x132200ec029004e 0x72031c03d0c4a 0x174c0a7401d802e 0x8440d1409f9ad6) (w 0x2fe044811f03b2 0xde40d1838712e1 0x20201dc03d0076 0x4fc6be40c79ac2)))) (q (q (q (w 0x13a46a686a68197 0x9c09f80cb11ba 0x9406340cb8052 0xd7408184e90d4e) (w 0xa4013813f0196 0x231c0e98300818f 0x1a9c1c380250762 0xd7408184e9098e)) (q (w 0x740148027027e 0x1a9c08a803e804b 0x26c01d403f89d2 0x8403880dd01ae) (w 0x94059803f11ba 0xa4013813f018e 0x2cc01080ce804b 0x4fc012814105d2))) (q (q (w 0x20e2012c029004e 0x148465a403b9a66 0x54c32a8bcd0b2e 0x6b417f8c73044e) (w 0x73411c80490076 0xa401388dd00b2 0x1ec091403b8aa6 0x68c04c88db01a6)) (q (w 0x120c05981a904ce 0xf409f80210112 0x11f446e8cbb08ae 0xfe0138029004a) (w 0x16fc15f80ff017d 0x1f428d803b00ea 0x4424183770166 0x35cc00e85530026))))))))) (q (q (q (q (q (q (q (q (w 0x16c5878429007e 0x8404080590112 0x32ec22b803d027e 0xa4012847d11ba) (w 0x274264403b804e 0x1640e68d730306 0x1a7423980810112 0x12643008103007a)) (q (w 0x50409f835d004a 0xfe01480270076 0x1aec1e4808507d5 0x9ac0d1806301fe) (w 0x2c00389ff036a 0x180458a803f0046 0x11cc24c869d007a 0xec1ae81410206))) (q (q (w 0x9c09f801d004a 0x2b8c46e40078052 0x3401480270206 0x273430c400b8012) (w 0x24005802106ba 0x1c0148027001a 0x28ac21a83e68013 0x9c081861908e6)) (q (w 0x1b22005c0070052 0x7611a823703b2 0x5c25b85d50529 0x35c04d8619029e) (w 0x2409f847d0166 0x9c014800b000e 0x2c059847d019e 0x27a005c009027e)))) (q (q (q (w 0x7644af86c90cd6 0xfc400c8045003a 0x35346b0846306f2 0x37406b809b0d6e) (w 0x24003813f00e2 0xd7405988dd1976 0x2601380290016 0x11dc35b84830c0d)) (q (w 0x2c1ae800911ba 0x1e00380270052 0x732004c39f08b5 0x5ac6a7400b80c2) (w 0x961838cc68047 0x9e1b080b313a1 0x20642058da10eed 0xd8426580270b3a))) (q (q (w 0x16bc434800718e2 0x180c191886509e2 0x2cc02b40298bfe 0xa62d780290077) (w 0xb6a01fc0a100ad 0x1754435404589e2 0x18a430d800480b7 0xab455f86670062)) (q (w 0x1f6461a827102ce 0x1e1c3b680a7004a 0x33ac3df82d5000e 0x1cac2ff886908e2) (w 0x16c415874b0052 0x144f78cc6800b 0x3dc26840058e96 0x15c277836109e2))))) (q (q (q (q (w 0x29c3b685af18e2 0x1cac67587bf0142 0x7fc2d340258052 0x25c04a839d07a6) (w 0x13645a9898b0b7a 0x1b5406180c509ba 0x199c48b862911fe 0x5742d78271055a)) (q (w 0x9402dc47105aa 0x1cac2ff8869000a 0x1c67587bf0052 0x94c0e640059092) (w 0xa60f581cc804b 0x732030cb850399 0xb40e640638a6a 0x1c608581cc805b))) (q (q (w 0x7b203acce30399 0x94c5b5407b849e 0x63c0c6822880fb 0x21631d812c8103) (w 0x22627681df0d55 0x25620284b509b5 0x185404bc22f01cd 0x5204dc09505ae)) (q (w 0x11a4073409f89fa 0x2fe04a8a1d042a 0x30e0c68d6d0f11 0x38450a84030c15) (w 0x31605086f708ce 0x12f425f819b0b29 0x27e04f8cc6818f 0x1bdc06386830b25)))) (q (q (q (w 0x32e05e84ee818f 0x242427e80cd81c2 0xb3c397899a819f 0xc34067887715be) (w 0x38448487e1061e 0x165c33840cf89fa 0xafc13b801c81a7 0x35605e81bb0cbe)) (q (w 0xf1c0e640d7839a 0x223418481a681b3 0x3fe1b08a2c81cf 0x1b8206ac5f501a9) (w 0x152c1bd85930766 0x2f407c89c708ca 0x32e1b081250196 0x361a07cc50319c2))) (q (q (w 0x268c67d81cd0376 0x338409280f90092 0x52c66340f98a06 0x21c418581cd0c0e) (w 0x140c3f08ce101f2 0x3e648480cf09fa 0x38a081c5ed1b29 0x129426284d9030e)) (q (w 0x115c42183bf0b26 0x1ccc270846708fa 0xb3c07380a1014e 0x6243f088770f8e) (w 0x27c067890901f2 0x39e4c880cf89fa 0x35a02cc0590399 0x32c02480ff1986)))))) (q (q (q (q (q (w 0x33428187cd024a 0x33c2eb84fd01ce 0x6042f58a7e8197 0x1f7c3e880b305be) (w 0xcd2066c4a50f5a 0xdec33788870c02 0x66c1958431051e 0x73c27580cd0982)) (q (w 0x33c04f843f09de 0x1eb43ef84fd01ce 0x16ea066c0e10196 0x18d42f5889f0bda) (w 0x1f7c0678129111a 0x32c27e80cd0fee 0x131439d40cd81ce 0x1f441df8a290b26))) (q (q (w 0x1c64233847d08ae 0x33405080a709c2 0x13f404f843f09e2 0x1fdc3d680e7019e) (w 0x27e06785d70196 0x32e22b89a706f1 0x27e003809f0961 0x27a066c24b06a9)) (q (w 0x22c3e640cf80ba 0x33616580cc8117 0x1aa431d89150259 0x7e206bc69f0d1e) (w 0x1a4c34583f506fa 0x4b433e86370772 0x321464581a281cf 0x331a07cc04914de)))) (q (q (q (w 0x13f4675843f0706 0x11d410640ff9212 0x12085c5070dee 0x212086cd290bc2) (w 0x136432786a90092 0x3140e784a5089a 0x280405086f708ce 0x1441d408586c2)) (q (w 0x14a405982de800b 0x20846e28ca51256 0x17407f803509de 0x1774086890901c2) (w 0x3fc17f40c58bae 0x44c0628ade8227 0x2c0435940c599d6 0xdec22b85090b46))) (q (q (w 0x13842328a4105be 0x44e1b080a1014e 0x33844f581dd1181 0x1a7c524810306f6) (w 0x4a431a8631135a 0x32945f8892b0226 0x10fc1b084eb1b8a 0x242402e80ff19d6)) (q (w 0x3140bd80ff05fe 0x33ac2ee85e30bae 0x64c04440c5821a 0x180c00380c48113) (w 0xabc1428092818b 0xc601881ad0562 0x242421f84eb0225 0x36c484409389fa))))) (q (q (q (q (w 0x33ac04987ac81b7 0x1f5c3ed85210fa2 0x31402e87df01fe 0x142c11085768127) (w 0x13ac08d888712ba 0x10fc1b0869f0d46 0x1f4467589090206 0x1f5c29080db0f9a)) (q (w 0x31402e87df01fe 0x1f4406d808b002e 0x31c206dc0c50fb6 0x36c086c4f1038a) (w 0x16b206dcceb01fe 0x5e2089c3cf0af6 0x142c01a86b501c2 0x32a01ac57b09d6))) (q (q (w 0xde41c084570742 0x4a4018812c8197 0x2422018c63b0cd2 0x7340d68113006a) (w 0x123c07340358fae 0x19f422083cd0072 0x330c627848701de 0x24c01a87cd0116)) (q (w 0x1f443e981250a86 0x1743ef87db0a42 0x1eb406d81cd035a 0x3fc06287d719d6) (w 0x1c67580ff021a 0x275401540358c06 0xd630280348057 0x20a44188c231059)))) (q (q (q (w 0x263c03280e88073 0xd42e28909198e 0xeec1ef85928117 0x33ac56f40939122) (w 0x36e01a85c4818b 0x14a416f836103e5 0x24244958ca51b8a 0x36c27e808b19c2)) (q (w 0x4ea045c5ff1a4e 0x39e1c189cb166e 0x180c06d84fd0116 0x23fc081408b998e) (w 0x33ac0458afa81d3 0x1bdc4304035806a 0xb1c30a408b88ce 0x24ac4f682de81ff))) (q (q (w 0x1054537410d9b8a 0x5cc0bb8ca5021a 0x242201ac03501b6 0x33ac01a8383087e) (w 0x331c69385ff09fa 0x19c0e640358c06 0x36e0df81cc80cf 0x732086c1b10399)) (q (w 0x8c40e6411391be 0x47612c81cc822b 0x73208fc2370399 0x9540e64141837a) (w 0x52612b81cc828f 0x22ea0a7c2510399 0x25140e64151843e 0x55651d81cc82a7))))))) (q (q (q (q (q (q (w 0x7320adcb0d0399 0x1aec0e64163960a 0x59e57981cc82cb 0x7320b4c44f0399) (w 0x319c0e6416b985e 0x5e663e81cc82ef 0x7320bdcd170399 0x289c0e64181899a)) (q (w 0x61e32f81cc8307 0x7320c4cacf0399 0x30340e6418d83ae 0x65e15b81cc8327) (w 0x7320cdcc210399 0x19740e6419d8da6 0x6c637481cc8353 0x7320dac3af0399))) (q (q (w 0x23c0e641b98466 0x6ee5cf81cc811f 0x732017c02f0399 0x1f40e6406980d2) (w 0x6f62c081cc80fb 0x732075c0eb0399 0x4240e6401d803a 0x52e0a581cc8213)) (q (w 0x73203dc07b0399 0x3e40e641bf9766 0x35606a81cc81f3 0x181406280070069) (w 0x27e04f85c4806b 0xd430340c5806a 0x71620480ca8387 0x1b20e6c0350961)))) (q (q (q (w 0x38a0e9c90909fa 0x4c40798a411452 0x13f40df83610376 0x2632071c7e11212) (w 0x245c44382af151e 0xccc0974131835a 0xa3c1aa82d9017e 0x38c098866f0d3e)) (q (w 0x1f8421f836109d6 0xb3c06282a70ef6 0x338465884fd039a 0x2fe4848dc503a6) (w 0x42411c806b14dd 0x290453280190c5a 0x13f405c836108ca 0x29ba035c5d71212))) (q (q (w 0xa3c4b1832b0046 0xd8427581310cde 0xb3c1538035087e 0x2fc035890909fa) (w 0x70c06281d31b8a 0x1c69381cd059e 0x13f4286406b9256 0x1ae02e806b1212)) (q (w 0x1aa05fc1c50e65 0x16ea035c4fd002a 0x19a444f82ab033e 0x33a062c6a90d42) (w 0x33c3ad40e3806a 0x1ac663412f806a 0xdcc17286da80d7 0x1bda0cfc7090dee))))) (q (q (q (q (w 0x1245aa41bb8906 0xe2c39987751b9a 0x67e0dd819f0e12 0x42e384836d0215) (w 0x140c0ddc06b15bd 0x19405c85f6837f 0xd4067875880cb 0x1a7c08141c380d6)) (q (w 0x46c02680f8839b 0x1fcc303836107fa 0x1fa40df87e50eba 0x349401a84fd0386) (w 0x5da026c0350f92 0x2b440e582390586 0x1dd420580d50ec6 0x1d6c3b0876f0eca))) (q (q (w 0x13f40e181bf019e 0x4ba026c04d006a 0xd8408d40d58bba 0x1fe407687e701f3) (w 0x1f943f48d9916be 0xd43e487f30eba 0x3b606a81bf009a 0x2b4433a80e90ec5)) (q (w 0x102c12287751502 0x1d6c3b0876f0eca 0x13406a80ed019e 0x3302026c1bf006a) (w 0x1ac099804d01c6 0x13402e8a74809b 0x17404f404d9a4e 0x1434043405d806a)))) (q (q (q (w 0x13f41b080bb09c2 0x17f40dd805d009a 0x132035c909009a 0x1eaa026c06b00f2) (w 0x6ec27e804d00be 0x25a026c00700d6 0x15a41af405f812a 0x2ec277406b827e)) (q (w 0x1740dd80f309fa 0x33845078d26810f 0x11c1d980830806 0x16ac4eb8a4b0b26) (w 0x299c182818b01ca 0x5641bd800d0276 0x119c4dc846514ca 0xd405d84e106c2))) (q (q (w 0x13f40df805d0376 0x1343008909010e 0x3602685fb000e 0xf3c0da4035860e) (w 0x4140064047801a 0x340238168809b 0x3202ec5af008f 0xcfc006408384f2)) (q (w 0x2560f7800c810f 0x3204bcdb70019 0x3dc006409f81ea 0x35618b800c819f) (w 0x32071c0f10019 0xc7400640e9867a 0x3c618d800c81db 0x7a2079c31f0019)))))) (q (q (q (q (q (w 0x9ec00640f5806a 0xa6014800c81ef 0x32082c3130019 0xf54006412f8ca2) (w 0x4fe21b800c8277 0x320accb330019 0x58c0064177974e 0x5960b2800c82c7)) (q (w 0x32030c0610019 0x187c00641bb8966 0x70e267800c837f 0x320e5c03518b9) (w 0x135c006416982d2 0x756279800c83a7 0x320b5c16b0019 0x157400641d791ca))) (q (q (w 0x6060c0800c83b3 0x320eec97b0019 0x304400641e193de 0x7ae2cc800c83d3) (w 0x320f6c59b0019 0x221400641898312 0x6360c6800c83df 0x320c9c1930019)) (q (w 0xed40064197832e 0x6760ce800c83e7 0x183a0fac20b0019 0x16fc00641f7806a) (w 0x7fe2e6800c83f3 0x3203ac0750019 0x157c006420586de 0x6d60da800c840f)))) (q (q (q (w 0x320dcc1b90019 0xbc006408f811e 0x826577800c805f 0x32034c0690019) (w 0xe24006407d80fa 0x1c6038800c8417 0x320d0c1a10019 0x7c006402d805a)) (q (w 0x7e01a808c801b 0xc2046c0351b25 0x27140d14031806a 0x354115403580c2) (w 0x170425b4061845a 0x83627884cb05b6 0x55a023c05d008e 0x4740d4405d80ce))) (q (q (w 0x55e04b815c823b 0x1820d4c0970b5d 0x4140d48181023a 0x25c278815701aa) (w 0x5c0b44061808e 0x4520abc5af023b 0x20c0d881a3021a 0x18408e81570dde)) (q (w 0x16b4023c04700fa 0x1f606a815c80c3 0x181c63880670371 0x51c0ad4067808e) (w 0x25c103807b1806 0x19c023860702c6 0x19e0238c7100c2 0x36200cc01902c9))))) (q (q (q (q (w 0x514515407b811e 0x13c420980d90532 0x1ee033806100f6 0x136c02486e70d3d) (w 0x3842498491005a 0x6423140d98816 0x29c45e40199ac2 0x119c2418a15021b)) (q (w 0x4740478018823b 0x208420580d9023b 0x2c3a06cc04d1066 0xb40c48145872a) (w 0x38408e4147836a 0x3642ea8d81028e 0x11c03d85ad15b6 0x124016406780ce))) (q (q (w 0x1ee094812d01c2 0x11c5eb806718e1 0x19e0238c57000e 0x1ec05081c514a1) (w 0xb3c03a866f0c62 0x31a43da86030fce 0x29c05f40d9812e 0x19bc318807b0142)) (q (w 0x180c3fc82cf00ea 0x16b406c85d50f8e 0x1a4023806718d2 0x17ec0238bd7012e) (w 0x2c46e406980ce 0x25c03380690c06 0x85c0f884d88017 0x14450e8c310006)))) (q (q (q (w 0x19d431888ff00f6 0x1fe416780750cde 0x20cc42b882110ee 0x1362001c7c70f1a) (w 0x28400c84670bd2 0x19d431888ff00f6 0x1f9c16780750cde 0xc2ea87b51062)) (q (w 0x19c005860317ae 0x11c2fd8c57008e 0x1640b3400380ce 0x25c301800311ba) (w 0xe0238c7100ce 0x11c1e7805d02c5 0x68407d400b8006 0x25c005805183d6))) (q (q (w 0x11c3d58003008e 0x242001c20b0006 0xd84087400b8352 0x82401a40478006) (w 0x11e0058046806b 0x11c638405d8b5a 0x5140da4067812e 0x17403380f3005a)) (q (w 0xc300804718e2 0x11e0308168805b 0x19bc0b28d8f0a79 0x1ec6c48631034a) (w 0x11f45eb8b25052e 0x3ec04780190192 0xc30281930472 0x11c030802d01c2)))))))) (q (q (q (q (q (w 0x31c403080450033 0x3b200cc0070032 0x62016c32103ce 0x6610580030bfa) (w 0xe00c814b0005 0xe0018a070031 0x660a4814f037d 0x2972022c18902b9)) (q (w 0x6040b783910272 0x11400181050352 0x56a02ec091008f 0x18602380ed0422) (w 0xd40aa80130271 0x11404180610346 0xd6023800300ba 0xa022c0a113e5))) (q (q (w 0x54a023c035037a 0x8aa02ec0eb0026 0x1860058097008e 0x15f402183eb06f1) (w 0x60c084852f0af2 0xa8c1b8839f01b6 0x10e0148003010e 0x2a4021805d0345)) (q (w 0x3c401480350006 0x18404b83c90016 0x1740c04043808e 0x2c0218003020a) (w 0x36c08a400b806a 0xd400582090362 0x2e04b807d0006 0x47c009857f0225)))) (q (q (q (w 0x146c01b8d60806b 0x36c0ad811f0026 0x56a01bc0030016 0xdc00180db006a) (w 0x2abc0d9400b8016 0xd60a0817b0a2e 0x3b4108816b17d5 0xe3c0b28097022a)) (q (w 0xc0058141006a 0x146c28f8a36806f 0x4c16188dd170e 0xdc0cb82bf0296) (w 0xbc11c801902f2 0xe3c04b8165022a 0x6340a0806f19d6 0x66001800b006a))) (q (q (w 0x64017c0f7030d 0x6fc0c340198016 0x25c014838f1436 0xd6001800b0032) (w 0x940cd816b084d 0x50401a8115033a 0xbc001800b0032 0x8440f6400b8016)) (q (w 0x18c2ff826f0146 0x47c08a80590026 0xc00581a901b6 0x68c1c880628033) (w 0x96001800b0052 0x4c08985c71ac1 0x2c01280db023e 0x1c41d340258006))))) (q (q (q (q (w 0x17ec00c8003004a 0x17240ed40198016 0x373c171801d0026 0xc00c81410016) (w 0x108c58a40038416 0x1f1c45f88628017 0x7f459881ca8027 0x9140668d6d18c2)) (q (w 0x63c061877c8033 0x19f41e6822e803b 0x1ce2012cd7b090e 0x12e41d984a503d2) (w 0x1aa434b8b5b0736 0x26c19783508053 0xbe02f823b047e 0x5da01ac66f0d3e))) (q (q (w 0x3184112832103ce 0x1c7a01bc6770c3a 0x354a021cc391b62 0x6b407e404782e6) (w 0x1ebc3f287ef014e 0x30e46c240598eba 0x16438d405d82da 0x2f8402a804280b3)) (q (w 0x9143378955122e 0x3840fa404391a6 0xc644812b0142 0xc02a801703e6) (w 0x1eca030c01703e6 0x52031c71f059a 0xa43e34015802e 0x35246218d1b167e)))) (w 0xa6469867700aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,46),(2,128657894416490),(3,33),(4,118761551609970),(5,15101190289),(6,12281938034),(9,93700237342130973094330415),(10,1925351),(11,115),(12,3568530311641635819797157393001582385713922080),(13,1277980),(14,1360219041746509859),(15,3189387694596430503603673059874738899540713487),(17,10671595665),(18,4549505844747412921712925267519395789426311182),(19,120410416029810),(20,2564890621074802932304789509231159096526495767),(21,72846451587877838416691314),(22,10335264811),(23,3925366737142264389427441521246598391790829593),(24,1072090532207275337998464704534),(26,560806111901621871709627116021657440092185),(27,8782825624177350876732100889018382),(28,886440030384621486984829550630),(29,15503401074),(31,15503081495),(32,1067473518478934130),(33,2564866120744506415762640990008353482839678998),(34,45639015973513976258748430),(35,113812406788249),(38,16107061360),(40,981885335490510962),(43,15503376498),(44,38219483530618670630325986929246855200),(45,4746383458970722347661785047441430),(46,389321247241059441214543249674799543476249),(47,1010265462141132823406800273433),(48,157242443956255),(49,7600878297068635430969),(50,1695903),(53,8265006136766319755297),(54,129207314800754),(57,15704719384),(59,16174932113),(60,129208120254578),(63,1892511),(64,166029410197518),(65,12148170866),(66,69823546688956921161187359),(68,513468638280433674),(69,9150593980686123450457),(70,282280554353289553171869614098),(73,1040451924339040370),(74,15772000427),(79,14698127515),(84,121510666289266),(85,120408737988662),(96,1360184397399375886),(98,874053976508912225204654497830),(99,1040455223679246450),(100,123707273224246),(101,116562125750425),(103,14698143899),(105,794794079433583558814008270886),(106,12013887643),(107,106695672934762270240792590),(111,4169428075403597389838),(113,10671595675),(114,9150593988386597568662),(115,1058472916763795570),(116,12953559197),(119,14206428078128464511811598),(120,12617924762),(121,11946770586),(122,1342130966025822218),(123,12282388594),(124,542252195762256630592366174222),(126,195611453197918226425913270294),(127,1012665177384107977171185975321),(128,1058469618094325790),(129,106393552313464138595164192),(131,2515308503280075556285756197109812),(133,136904701501582),(134,981868285341720599),(136,15705047104),(139,8892393620597372199057),(140,9150409317152643817502),(141,542281209981927381692559122446),(147,127008694288498),(151,91582698169463164836765710),(152,124829338971646061747560495),(153,12215115830),(154,119858982264886),(157,100616455241842),(159,12349530226),(161,127247965455200005283831830),(166,15100788766),(168,103915862712367),(172,1080993118353178778),(174,1917106),(175,542281209981927381693565763615),(176,129208119640178),(182,86441110935733452277014553),(184,10671562897),(190,87421510402193),(191,279803768724034196522601160718),(200,247723820377620494),(202,1117015863091757145),(207,75264155599086016887447600),(209,12081004712),(211,16926990841650492131721238),(213,13208413748962376736809),(215,10588994101595125514272),(219,15100739608),(221,1117016964818460786),(224,100953570727747032017616910),(225,103366375325810),(226,932357283320610930),(227,16644915320),(228,7159938197743712403565036066562062),(230,124527439607683576215756832),(231,120960977158258),(232,36572404390318332344320032),(233,1058449278807416946),(234,124257230577778),(235,869295894964707473),(236,136354609946738),(238,10671595673),(239,224852409729034),(240,12953313437),(241,136904701649103),(247,120960977551519),(249,12281856078),(250,100615649935474),(251,282280554021248159845097685010),(252,12282093682),(255,13356163186),(256,8154384206473894936712),(257,106115288629401),(258,100616924930162),(262,128658297282674),(263,128658296512614),(269,8855495625549374685325),(277,1053962723153625202),(278,124259512238194),(292,1916979),(294,16711852146),(303,8782530970267713599941270992846879),(313,15704965174),(314,10201333784),(319,4787218187493858706623236904632334),(327,11806461178467179749408),(331,1013393482733314071),(333,12886073408),(346,115459392487574),(354,129208120107122),(365,136354610241650),(371,34155991763780352531103776),(383,15436873824),(392,123705662242846),(407,123617277192009961460531234),(430,1008911880251703329),(432,14698569842),(440,134154512908402),(444,14228750536),(458,124808731189362),(461,12987016787981905813536),(516,117108257243250),(520,299615645461855733345564278798),(521,136904366006386),(524,1085496716705767622),(534,123709756219506),(552,106113476198430),(555,14564294809),(598,3579078221848289452046),(599,123159933321309),(603,14698610802),(624,120411019985010),(631,120406859235442),(632,15705358563),(657,16711885004),(660,299615645461932311582196629529),(661,59822521789457141373682874577469112358),(667,864776896872423488),(668,1117024664621465800),(670,105562713768000),(671,1117020816129196200),(674,14832836817),(693,1080969473349263407),(713,120960977551474),(715,1042382087290659613793833115686),(721,1058466873409683661),(725,1117015867454496920),(728,136355885252788),(730,136903895752818),(737,15705161806),(756,37783396393906147640672288),(759,127008291078258),(762,14698012786),(778,15089887040847405711394),(779,3449143),(782,3547439),(788,3514649),(792,3383583),(796,8265118726203019632697),(799,14647165183078376472610),(803,1945611670450126886),(811,3481903),(820,3547447),(827,3547457),(832,871584749322576784880501506073),(859,132505379938449),(866,9150449851754554531870),(872,13892763793),(881,8634058125577939419334),(885,1058466322848104590),(890,2398328957001978265617),(891,15503917263),(892,1035913683047817277),(895,871584749101432061770966245408),(900,136904701501644),(948,537303760446339025694892982352),(962,8265069173412978876431),(971,1058459725644046478),(973,23878056036510077672480790),(1016,792352958149339777467081490464),(1051,106113543643278),(1070,8855473083357954695207),(1091,3383655),(1097,9150621011627119288416),(1102,10551974489564368805902),(1109,3383599),(1110,36573843403009611417452576),(1111,299615645461932312132019552281),(1118,14630977560),(1120,1058466873409683663),(1126,19647073926779507122053142),(1129,11806425149669892284448),(1141,14508844018487257410519054),(1144,1445681871819423758),(1145,14508844000472858901004302),(1151,3514721),(1163,3383607),(1164,36574286084320138514333728),(1165,36572404367797585294180384),(1180,195611453197918226425913270297),(1183,19647258394225192422604814),(1194,19647110820264355939139598),(1214,13872496542762679066649),(1222,13208332681418425950255),(1226,96718529974000387191210001),(1228,279794095952431733781381193750),(1252,120410617782426),(1256,14094557334),(1267,1085496717980852429),(1274,11806479192865420607517),(1280,127007687565462),(1283,1917111),(1296,12282306713),(1300,4612122915974116999197),(1301,1769682),(1306,123705729687694),(1320,8043600154838469697559),(1322,1069686582993772866731728175118),(1328,36573843362462369485094944),(1337,118760544854169),(1339,15503868057),(1342,2292152473388800892537029227970585),(1343,4464548965583463874585),(1348,279803768724178326555627741209),(1368,824246703410585742),(1375,16926990841650492131713038),(1381,14497210518),(1388,12214558774),(1389,14631223350),(1397,4612122915974116933661),(1398,1116992773347090489),(1420,14497136807),(1426,1116998272919207993),(1439,8486511180284925698087),(1441,927828394320977935),(1450,2398324453952106733582),(1452,1058472916629209118),(1454,8855365002462174257199),(1455,7600923336362504347663),(1467,36574286124867380446691360),(1475,1080987069696835665),(1476,119857237205085),(1480,9150566928848098377817),(1481,1117020816128934038),(1482,57128054056024804384047118),(1495,53199082463666751791022216),(1513,1008926173902381086),(1515,14631026718),(1528,1117019159747502185),(1537,124806650757288),(1551,8782877617357913024862267493269518),(1557,129207314809039),(1564,8486430115490425069607),(1566,15704653840),(1578,15705309280),(1579,15034171488),(1583,10738720922),(1592,1917146),(1593,14631305280),(1600,2398324453952576544793),(1604,10551893420373096783894),(1608,96722920708922994317451296),(1609,279803768724178326555694850080),(1619,12987070831177367224352),(1625,16108044400),(1626,16107913328),(1638,15704768542),(1645,14630912016),(1646,15436824678),(1653,1581239),(1657,2398328957002448101393),(1658,8043708236831480209423),(1677,1035947773276839975),(1678,123159933067360),(1690,16644784248),(1700,34154552733070276633559054),(1702,1646745),(1705,113810192195737),(1709,13892837530),(1711,38219483530618670629929661365341126678),(1724,136901480038553),(1725,279803768724178321057532600345),(1732,16926990787607296603275286),(1744,1720409),(1760,14631419982),(1763,123707340349585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574500 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa438f805d0f65 0x10c469866f0c62 0x1d940818bd68053 0x19d447f80290ec2) (w 0xc00a805911a6 0xa600b804d06ba 0x14dc639809f039d 0x1f9438d8d7b094a)) (q (w 0xc3ae87e90f5e 0x2cfa02ec017009a 0x1e6c3188d1b039a 0x19e00b80031912) (w 0xd84270811b0c71 0x29441668ad880d3 0x19c0508069117a 0xc02a8245002e))) (q (q (w 0x18e0318017009a 0x18c38882cd0eb1 0xd7400a802900ba 0x7ec30a805e8053) (w 0x18c46af80ef0d3e 0xb4416380a7035a 0x2d7c3f78059113a 0x1ebc3f2871b0ff2)) (q (w 0x1d743be87eb0fd2 0xbc431405d86ba 0x2cfc0d68729108a 0x19bc02a895501fa) (w 0x18e64486310d3e 0x1edc38b802f0f8d 0x1a7c04080630f72 0x18dc31886570cde)))) (q (q (q (w 0xbe02a89551912 0x119c04f8a290e1d 0x1ccc45e84e109de 0x28400b80a70e46) (w 0x2ac2ea8a5080c7 0xbc00b80630f8e 0x25f429540638006 0xcbc2f586ab0d72)) (q (w 0x1ad436f866f06a2 0x32040188917047e 0x205c41080a7055e 0x204438f87b31872) (w 0x5c03188130f02 0x18e2b780030a86 0x233415789170069 0x4c4275822c80d3))) (q (q (w 0x2f5c155836104e2 0x1d5400b8035122e 0xc0d687750ece 0x17c02981de806b) (w 0x19d445588ff044e 0x29401a83550cde 0x1dac3ba81ad00d2 0x1c443b087650eb2)) (q (w 0xc03187550ece 0xd42fd8aec806b 0x5402e835d0052 0x407a40298006) (w 0x18fc158864b03ee 0x18d407781fb0c2e 0xb1c0b681ad1abe 0x1fbc02c82d1052e))))) (q (q (q (q (w 0x1ebc3f2871b16be 0x5c3ae877d0fd6 0x27d439c40018006 0x217201ac7c70192) (w 0x19bc01a80fd0c02 0xd664480430c62 0x10e3e380ab0269 0x5c0018035052e)) (q (w 0x32043008b5c806b 0xd438f87b31872 0x5401480010006 0x91418840358a86) (w 0x402029c003119a 0xd60148017006a 0x401a85fd15d9 0x1c0148543002a))) (q (q (w 0x2f40ff84648003 0x17543f3802986c2 0x400b800d002e 0x16600b813e806b) (w 0x8a40d280bd0275 0xd4419081c303ce 0x195c33780590586 0x15403086370c62)) (q (w 0x176001801703e6 0x17400b802917ad 0x60038001006a 0x11405540298222) (w 0x574638805704e2 0x1161248998806b 0x9cc03982cd0069 0x170c00b800300aa)))) (q (q (q (w 0xd6014835d0002 0xbe01782cd00e5 0xc01780a700e5 0xd7400085c304e6) (w 0x3332014c0350052 0x132014c0290002 0x9cc14b80450c02 0xc00080170222)) (q (w 0x33340038029036e 0x60008a070002 0xa606780b909dd 0xd600b802f98e6) (w 0xbe00b802f0001 0x5c06780b703e9 0x17625281ee80af 0x346c45e88cd15b5))) (q (q (w 0x17e12280070142 0x3c407980491729 0x2b6a031c003027a 0x12bc45e8c571512) (w 0x86c090406981c6 0x5f404a81510316 0xe54041809d02b2 0x1c09b82b500c6)) (q (w 0xbc0268245049a 0x401480a90006 0xc02f8069002e 0xa400a804d005e) (w 0xa46e080170002 0x17e30380170002 0x18e63880cf0455 0x17e00b805f0002)))))) (q (q (q (q (q (w 0x1c8c3db803f0089 0xfe0018007002e 0x12ba02fc5fb00bd 0x336c26c80238046) (w 0x2334333824311fe 0x41a034c007055e 0x29fc53082890a4a 0x3c2037c91903a2)) (q (w 0x232038c2b5072a 0x19a444380130356 0x136419886a90d3e 0x1c40718b890036) (w 0x1c00b800309d6 0xc843c688570266 0x136401186fe8027 0x2940378013018a))) (q (q (w 0x20cc0ca80690142 0x5c003887710ae 0xc68d8cdd0266 0x17ac5bb4013917a) (w 0x20c45c885e914fe 0x1c45e80130baa 0x315c00b8029002a 0x5c03180170052)) (q (w 0x17c592802f0002 0x8e00b80288027 0x17f4009405f8002 0x142c2ea8bf080d3) (w 0x29401980890072 0x337446682231a92 0x19bc45588871a36 0x150c026824511a6)))) (q (q (q (w 0x180400b800300f2 0x2c94009802f036e 0x4cc003805f00d2 0x28402240338002) (w 0x6dc055804d09de 0x1c009802f002e 0x406780030066 0x31c2009c0130c02)) (q (w 0x3472009c0130066 0x38c16184af1926 0x2ec02681f5057a 0x340f980f70006) (w 0x4c0178001002e 0x4c000806b00be 0x119c5148d1c8067 0x38c0ff801b1632))) (q (q (w 0x2ec08c813b03ea 0x5c00680f7024a 0xbc00085fb00ae 0x33d2019c0130066) (w 0x6941618d490baa 0x13409d82bd1b8e 0x5c07b80030176 0x400b800d00ae)) (q (w 0x60198013005e 0x2006c6010065 0x31c2000c00d000e 0x363ae87e9010a) (w 0x100c37185f507fd 0xfc33a88ff09ba 0x1342d5800d11a6 0x1bdc233838b0006))))) (q (q (q (q (w 0x41f681f3164a 0x340004013802e 0x1dc381400d802e 0x28400186f5010a) (w 0xbe00b83611402 0x1fe405381af0259 0x1c6c3d787e90fce 0x72465340338eba)) (q (w 0x1c9438987210073 0xc0cf8b550e46 0x5c384809303c6 0x1bdc233810b0092) (w 0x1edc01c87c6807f 0xfc3bc87b90f6a 0x78c1f681f30006 0x12400b87090126))) (q (q (w 0xe637b84670216 0x1d645e98a7d0ec9 0xcc12280390e22 0x134049804908ce) (w 0x78c384810b0dee 0x41f681f30006 0x1b2019c5fb002e 0xfe0008039802e)) (q (w 0xeec1fd85450b25 0x28ac291838d0bea 0x116000801706c2 0x346c640405798e6) (w 0x2b6c00188bd048a 0x5c1f681f300bf 0x29440868ad880d3 0x4022806880d7)))) (q (q (q (w 0xcc02b8017009a 0xce2fd804517ae 0xb1400680c7024d 0x1baa006c001002e) (w 0x175407087e70a7a 0x1fbc0d681111b12 0x1ebc3fc80a7001a 0x2c94001875d0e36)) (q (w 0x41f681f30066 0xbc009400d802e 0xcc59282c5018e 0x5c00083ed03e6) (w 0xb146384013801a 0x4009802f802e 0x4c5ac8ccc8027 0x1dc66d4013802e))) (q (q (w 0x134022c0030dea 0x34592803f00be 0xfb40f980330026 0x230201fc0170002) (w 0x2ac1b0829701ca 0x1ac05083ed03e6 0xfb40f98033007e 0x31c201fc0170002)) (q (w 0xfc02bc4f105b6 0xfe00b80330026 0x11c447f85e90d01 0x14c15787650cce) (w 0x2742029c7750ee6 0x14c0508bd706c2 0x1c443ac876b035a 0x2c940068013007e))))))) (q (q (q (q (q (q (w 0xfb40f980030066 0x19400380170002 0x33c6ad40018002 0x20e2009cc71001b) (w 0xc3b5881702be 0x9d40af871e8067 0x37c11e80fe807f 0x19c49c80250322)) (q (w 0x29c001840b00aa 0x14e2ff8000804b 0x14844498025103d 0xc435a850b09f2) (w 0xc0d68017014e 0xcc16d84eb007e 0xc00a8ceb06c2 0x5c0008603009a))) (q (q (w 0xb5407e402580a6 0x29c68d8dc11a6a 0x14c01288bd0006 0x960008ceb002a) (w 0x1dac3b985290ec9 0x5401287110ec2 0x5c0008603009a 0x33ac00b804300a6)) (q (w 0x9600086050002 0x315201fc6050001 0x218a02fcc7101f2 0x17c0264067841e) (w 0x15400080170c06 0x942e180250006 0x960128ccd007e 0x7a01fc0170589)))) (q (q (q (w 0x16c31a86670c52 0x50c55f82ad034e 0x9c405388570f1a 0x31542ef85d305aa) (w 0x140e3815d00e6 0x1814283808b007e 0x5c01280010bfe 0x10c012803f199a)) (q (w 0x160008ceb002e 0x29c2de80310dbd 0x22f429082d508e2 0xbfc01c8cdd1a6a) (w 0x13400280530006 0x5c00080250c06 0x14c002801700ae 0x114200fc0010c0a))) (q (q (w 0x1d946158403115e 0x33345eb82d50c0a 0x7c388876b0ee6 0x14c00280250002) (w 0x467580170086 0xb5423888ac800b 0x22f42578c570a42 0x180c65a8cdd1a6a)) (q (w 0x400b81e10052 0x7e0028053002a 0x1400f801300c5 0x4e0008605002e) (w 0x1200fc0e10059 0x4c0008ceb0266 0x2bac4104001800e 0x5c2da8000800b))))) (q (q (q (q (w 0x9600b84b68027 0x12016c0130c0d 0x23ac5af878500aa 0x66429f85830472) (w 0x6c1b885450b62 0x27c0f380d50b46 0xac233845701c2 0x353427784090082)) (q (w 0x5c1b080b31456 0x5400185fb0002 0x27c39a4005805a 0x2cc6d084ef1452) (w 0x1b143b2877506c2 0x400b80050eba 0x5c036802d0bf6 0x3dc6bc8000800b))) (q (q (w 0xe6303802d802e 0xb8460180950055 0x4fc0588a2103b2 0x5c00280390bf6) (w 0x35c52a40058002 0x208402a840b04be 0x91442b878d1066 0xe6c2f8893e8057)) (q (w 0x15420580d71a36 0xc0158dc1048a 0x13463980010906 0xae5eb8c57002e) (w 0x2b2a01fc00518e5 0xc12288f30142 0xdec01886468083 0x104c00480a109d6)))) (q (q (q (w 0x336c3cb80cb038a 0x337402080490096 0x120c00b80031a36 0x2b6c00b804d0002) (w 0xfc00a80050056 0x34a004c00517ae 0x5c026402b8a42 0x346c0158cdc8063)) (q (w 0xc69a82cf11a6 0xc456d8c73002e 0xe40028009002a 0x45a015c5fb0013) (w 0xc65c981a30aca 0x42048d4d06f1 0x7c0954039802e 0x195431a828f0452))) (q (q (w 0x160c28f85970ce2 0x337413380390ac6 0x28420486b700aa 0x336c00b800101fa) (w 0xc68d82cf19e6 0x160c09780c0803f 0x20c01c80030ac6 0x1adc00f8b930062)) (q (w 0x3f466d80a10812 0x346c6e08cf300aa 0x34d41678001002e 0x146398adb0006) (w 0x7e01580150012 0xef4024837b04fd 0x158c4f387970832 0x33cc0508cdb038a)))))) (q (q (q (q (q (w 0x400182cf008a 0x2b6c66e8d35002e 0x1463980031a36 0x7c01580150012) (w 0x142004c00517ae 0xb840ea8c03012a 0x14000805905d6 0x17f4002c009002e)) (q (w 0x400b842c8013 0xae639801f800a 0x370416780551a91 0x18040268d1b1a6a) (w 0x7c03c80170006 0xac0048005002e 0x3522018c01f15b6 0x12c69a8d1b059e))) (q (q (w 0xc026800b19b6 0xc4300801700f2 0x14004801f0056 0x2f5a004c01f15b6) (w 0x1382004c009003e 0x1fc4639847d016a 0x81404a81d30432 0xbac17081bb1806)) (q (w 0x18c433780590586 0xb400b800100c2 0x1c0028009029a 0x4c004cc71000b) (w 0x5c01d80008017 0x13c400b82da803f 0x24005801f000a 0x2600b80e6800b)))) (q (q (q (w 0x70426d83b300b9 0x91401b86970d52 0x315461e8415009e 0x2bc0b0400b98e2) (w 0x7e0028001002e 0x400b80af0bdd 0x7e00f800518e2 0x14015c1710001)) (q (w 0xc601a8004805b 0xa2c09981ad0031 0x32441a9801d0df2 0x1aa427c86770c3a) (w 0x77400184db05ce 0x12bc62b8001000a 0x1400081dd0052 0xb42b580170a86))) (q (q (w 0x2e1c0188003003e 0x6600b804d005a 0x6400ec0650009 0x32ca018cc710033) (w 0x3408885c30016 0xc00c802d0062 0x23c2005c007000a 0x370468d8995009e)) (q (w 0x3666d82431a6a 0xc014813318e6 0xb400280170bf6 0x1c00e801f0016) (w 0x6614d8a348017 0x2600081750011 0x317a00ec5fd0015 0x2c0008175019e))))) (q (q (q (q (w 0x3456d4029800a 0x400c802d0052 0x2c004801d0006 0x91448d4009800a) (w 0x9cc0e381ad04e2 0x17f4033815d1966 0x1400080030032 0x180400f80090016)) (q (w 0x2c0ba8d530016 0x260038001000a 0x7fc55880d114e5 0x3dc05682bd03f2) (w 0x400b80050012 0x29da004c5ff000b 0x2e000801706c2 0x8422b82010b45))) (q (q (w 0x5c1b080250bea 0x360008005030a 0x79406e83ab0a71 0x3e0008011001e) (w 0x99400781d7175d 0x61401082030346 0x832007c001000a 0x3600680170016)) (q (w 0xdec60f86b51319 0x2cc4e4846501c2 0xb6c0d6845709d6 0xd840268033004a) (w 0x400b80070156 0x4c001800d1686 0x180c0028ceb0016 0x1da4419400b800a)))) (q (q (q (w 0x102c1cd84ad01ae 0x34d462b8cdd1b82 0x12bc00d8dc100aa 0x3600580090006) (w 0x98404a85670439 0xf40918099001e 0x2cc6a6840906f2 0x134054800d01d2)) (q (w 0x2f5c0008185002e 0x1400580150012 0x360028603000e 0x336c68d817f1969) (w 0x1467584af18ae 0x91c208400f8006 0xc66d8cdd1a36 0x34d4008c00519d6))) (q (q (w 0x2e1c5a18017009a 0xc00a800d0012 0x180c00240098016 0x260058c710012) (w 0xac004400b8046 0x3c03f8008801b 0x78400088370092 0x3400580050012)) (q (w 0x1e0028603000e 0x1c0008017004d 0x1c05986d08013 0x24017400b8002) (w 0x12c008400d800e 0x336c69a8cb5082a 0x2c0018bd718ae 0x3400480050bfe)))))))) (w 0x1c02380050c06 0x1430280050002 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h67 h69 h95 h107 h123 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574500 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4087,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z401,(R (R Z1286 u73 73) u81 81),(R u107 Z2258 107),Z3637⟩,⟨Z671,Z1444,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z817,(R u107 Z1777 107),(R u128 Z2905 128),Z3993⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z4113 u126 126),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1135,Z2044,Z3359⟩,⟨Z512,(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3760⟩,⟨Z722,Z1500,Z2652,Z3930⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2969,Z4028⟩⟩,⟨⟨⟨Z293,Z4139,Z293,Z293⟩,Z1189,(R u34 Z2128 34),Z3491⟩,⟨Z572,(R (R Z1393 u95 95) u123 123),Z2359,Z3826⟩,⟨Z778,Z1534,Z2699,Z3949⟩,⟨(R u67 Z963 67),Z1892,(R u128 Z3109 128),Z4046⟩⟩,⟨⟨⟨Z336,Z4156,Z336,Z336⟩,Z1222,(R (R u107 Z2220 107) u123 123),Z3572⟩,⟨Z618,Z1423,(R u128 Z2475 128),Z3865⟩,⟨Z794,(R u128 Z1652 128),Z2778,Z3969⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R u63 (R u61 Z3139 61) 63),(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4097,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1103 82),Z2016,Z3317⟩,⟨Z405,(R u18 Z1297 18),Z2269,Z3661⟩,⟨Z700,(R u61 Z1454 61),(R (R Z2615 u55 55) u59 59),Z3915⟩,⟨Z826,(R u67 Z1782 67),(R u61 Z2919 61),Z4009⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4127,(R u67 Z176 67),(R u67 Z176 67)⟩,(R (R Z1155 u31 31) u55 55),Z2053,Z3437⟩,⟨Z524,Z1349,Z2331,Z3764⟩,⟨(R (R Z747 u31 31) u47 47),Z1504,Z2670,Z3934⟩,⟨Z924,(R u98 Z1837 98),Z2994,Z4032⟩⟩,⟨⟨⟨Z300,Z4143,Z300,Z300⟩,Z1197,(R u98 Z2151 98),Z3517⟩,⟨Z601,Z1398,Z2370,Z3831⟩,⟨Z782,(R Z1551 u126 126),Z2732,Z3955⟩,⟨(R u18 Z972 18),(R (R Z1904 u69 69) u97 97),(R u128 Z3115 128),Z4050⟩⟩,⟨⟨⟨Z346,Z4160,Z346,Z346⟩,Z1228,Z2235,Z3579⟩,⟨Z622,Z1427,(R Z2483 u111 111),Z3874⟩,⟨Z804,(R u34 (R u1 Z1669 1) 34),(R Z2800 u126 126),Z3974⟩,⟨Z1048,(R u98 Z1950 98),(R u61 Z3183 61),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4105,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1113 82),Z2025,Z3325⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),(R u61 Z2286 61),Z3683⟩,⟨Z707,(R u61 Z1467 61),Z2623,Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 (R u67 Z1792 67) 107),Z2947,Z4018⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1177 u95 95) u119 119),Z2059,Z3460⟩,⟨(R u67 Z546 67),(R (R Z1367 u31 31) u59 59),Z2341,Z3789⟩,⟨Z751,Z1514,Z2680,Z3938⟩,⟨(R u67 Z949 67),Z1850,(R Z3017 u126 126),Z4036⟩⟩,⟨⟨⟨Z315,Z4147,Z315,Z315⟩,Z1211,(R u98 Z2158 98),Z3536⟩,⟨Z610,Z1402,(R Z2380 u126 126),Z3848⟩,⟨Z786,(R (R Z1629 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨(R u18 Z983 18),(R u34 Z1912 34),(R u63 (R u61 Z3125 61) 63),Z4056⟩⟩,⟨⟨⟨Z378,(R Z4164 u126 126),Z378,Z378⟩,Z1235,Z2242,Z3616⟩,⟨Z647,Z1432,(R (R Z2537 u81 81) u97 97),Z3896⟩,⟨Z808,(R u98 Z1737 98),(R (R Z2880 u55 55) u64 64),Z3978⟩,⟨Z1064,(R (R Z1979 u47 47) u55 55),(R u61 Z3187 61),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4109,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u82 Z1120 82),Z2040,Z3335⟩,⟨Z497,(R u82 Z1323 82),Z2311,Z3733⟩,⟨Z718,(R (R Z1495 u95 95) u125 125),(R Z2644 u123 123),Z3924⟩,⟨(R u82 Z907 82),(R u34 Z1803 34),(R (R Z2961 u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,Z2096,Z3465⟩,⟨(R u107 (R u67 Z556 67) 107),(R Z1388 u95 95),Z2345,Z3800⟩,⟨(R (R Z774 u95 95) u111 111),Z1527,Z2694,Z3944⟩,⟨(R u67 Z953 67),Z1877,(R (R Z3093 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4152 u126 126),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1215,(R u107 Z2211 107),Z3542⟩,⟨Z614,Z1407,(R (R Z2458 u47 47) u64 64),Z3861⟩,⟨Z790,(R u128 Z1647 128),(R (R Z2752 u119 119) u125 125),Z3964⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R u63 (R u61 Z3135 61) 63),Z4060⟩⟩,⟨⟨Z392,Z1268,(R u107 Z2254 107),Z3620⟩,⟨(R (R Z665 u69 69) u73 73),Z1440,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z812,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2896 128),Z3983⟩,⟨Z1076,(R (R Z2005 u111 111) u119 119),(R Z3203 u64 64),(R Z4078 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1087 18),Z2011,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z402,Z1288,(R u107 Z2259 107),Z3639⟩,⟨Z680,Z1445,(R u98 (R u82 Z2586 82) 98),Z3909⟩,⟨Z818,Z1778,(R Z2908 u119 119),Z3997⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4124,(R u67 Z173 67),(R u67 Z173 67)⟩,(R (R Z1151 u31 31) u55 55),Z2046,Z3395⟩,⟨Z513,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3761⟩,⟨Z723,Z1501,Z2654,Z3931⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1828 98),Z2977,Z4029⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4140 u126 126),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1190,(R u34 Z2134 34),Z3493⟩,⟨Z588,Z1394,Z2362,Z3828⟩,⟨Z779,Z1538,Z2700,Z3951⟩,⟨(R Z965 u81 81),(R (R Z1900 u69 69) u97 97),(R u128 Z3110 128),Z4047⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z4157 u126 126),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1224,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3575⟩,⟨Z619,Z1424,(R u128 Z2477 128),Z3866⟩,⟨Z795,(R Z1653 u95 95),Z2782,Z3971⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),(R u63 (R u61 Z3140 61) 63),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4099,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1107 82),Z2019,Z3318⟩,⟨(R u1 Z408 1),(R u18 Z1299 18),Z2275,Z3665⟩,⟨Z702,(R u61 Z1456 61),(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨Z829,(R u107 Z1789 107),(R u61 Z2930 61),Z4011⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,Z1156,Z2055,Z3439⟩,⟨(R u67 Z543 67),(R (R Z1363 u31 31) u59 59),Z2332,Z3774⟩,⟨(R (R Z748 u31 31) u47 47),Z1510,Z2673,Z3935⟩,⟨Z926,(R u98 Z1839 98),Z2995,(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z308,Z4144,Z308,Z308⟩,Z1200,(R u98 Z2152 98),Z3521⟩,⟨Z605,Z1399,(R Z2376 u126 126),Z3832⟩,⟨Z783,(R Z1552 u126 126),Z2733,Z3956⟩,⟨(R u18 Z973 18),Z1905,(R u128 Z3116 128),Z4051⟩⟩,⟨⟨⟨Z353,(R Z4161 u126 126),Z353,Z353⟩,Z1230,Z2236,Z3602⟩,⟨Z633,Z1428,Z2488,Z3875⟩,⟨Z805,(R u34 (R Z1729 u2 2) 34),(R Z2801 u126 126),Z3975⟩,⟨Z1051,Z1955,(R u61 Z3184 61),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4106,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1114 82),Z2028,Z3327⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),(R u61 Z2296 61),Z3684⟩,⟨Z714,Z1478,Z2636,Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2958,Z4019⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4132 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1179 u95 95) u119 119),Z2064,Z3462⟩,⟨(R u107 (R u67 Z547 67) 107),Z1369,Z2342,Z3791⟩,⟨Z752,Z1515,Z2681,(R Z3939 u126 126)⟩,⟨Z950,Z1852,Z3086,Z4038⟩⟩,⟨⟨⟨Z316,Z4148,Z316,Z316⟩,Z1212,(R u98 Z2160 98),Z3538⟩,⟨Z611,Z1403,(R Z2381 u126 126),Z3854⟩,⟨Z787,(R (R Z1630 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R u63 (R u61 Z3126 61) 63),Z4057⟩⟩,⟨⟨⟨Z383,Z4165,Z383,Z383⟩,Z1260,(R u107 Z2250 107),Z3617⟩,⟨Z648,Z1436,(R (R Z2538 u81 81) u97 97),Z3897⟩,⟨Z809,(R u98 Z1739 98),(R (R Z2881 u55 55) u64 64),Z3979⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z1982 u47 47) u55 55),Z3195,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4110,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u82 Z1121 82),Z2041,Z3337⟩,⟨Z498,(R u82 Z1325 82),Z2320,Z3745⟩,⟨Z719,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨(R u82 Z909 82),(R u34 Z1814 34),(R (R Z2964 u123 123) u125 125),Z4025⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,Z1184,(R u107 Z2102 107),Z3467⟩,⟨(R u107 Z557 107),(R (R Z1389 u95 95) u123 123),Z2354,Z3813⟩,⟨(R (R Z775 u95 95) u111 111),Z1528,Z2695,Z3945⟩,⟨(R u67 Z960 67),Z1880,(R (R Z3094 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4153,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1216,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3543⟩,⟨Z615,Z1411,(R (R Z2459 u47 47) u64 64),Z3862⟩,⟨Z791,(R u128 Z1648 128),Z2753,Z3965⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R u63 (R u61 Z3136 61) 63),Z4061⟩⟩,⟨⟨Z395,Z1274,(R u107 Z2255 107),Z3632⟩,⟨(R (R Z666 u69 69) u73 73),Z1441,(R u34 (R u18 Z2560 18) 34),Z3903⟩,⟨Z813,Z1746,(R u128 Z2900 128),Z3985⟩,⟨(R u18 Z1077 18),(R Z2006 u111 111),(R u128 (R u127 Z3295 127) 128),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4093,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u18 Z1089 18),Z2013,(R u128 (R u127 Z3300 127) 128)⟩,⟨Z403,(R u18 Z1290 18),Z2262,Z3641⟩,⟨Z690,Z1446,(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨Z820,(R u107 Z1780 107),Z2912,Z3999⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4125,(R u67 Z174 67),(R u67 Z174 67)⟩,(R (R Z1153 u31 31) u55 55),Z2047,Z3397⟩,⟨Z515,(R u82 Z1334 82),Z2329,Z3762⟩,⟨Z724,Z1502,Z2655,Z3932⟩,⟨Z917,(R u98 Z1829 98),Z2978,Z4030⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4141,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1191,(R u98 Z2145 98),Z3495⟩,⟨Z590,Z1395,Z2364,Z3829⟩,⟨Z780,Z1540,(R u61 Z2708 61),Z3952⟩,⟨Z970,(R (R Z1901 u69 69) u97 97),Z3111,Z4048⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4158,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1225,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3577⟩,⟨Z620,Z1425,(R u128 Z2478 128),Z3868⟩,⟨Z796,(R u34 (R u1 Z1663 1) 34),Z2783,Z3972⟩,⟨Z1021,(R u98 Z1948 98),(R u61 Z3149 61),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4101 u126 126),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1108 82),Z2020,Z3321⟩,⟨(R u1 Z411 1),(R u18 Z1302 18),Z2276,Z3670⟩,⟨Z703,(R u61 Z1457 61),(R (R Z2619 u55 55) u59 59),(R Z3917 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 (R u67 Z1790 67) 107),(R Z2936 u59 59),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,Z1158,Z2056,Z3445⟩,⟨Z544,(R (R Z1364 u31 31) u59 59),Z2333,Z3784⟩,⟨(R (R Z749 u31 31) u47 47),Z1512,Z2678,Z3936⟩,⟨Z935,(R u98 Z1840 98),Z3001,Z4034⟩⟩,⟨⟨⟨Z309,Z4145,Z309,Z309⟩,Z1202,(R u98 Z2154 98),Z3524⟩,⟨Z606,Z1400,(R Z2378 u126 126),Z3835⟩,⟨Z784,Z1606,Z2736,Z3957⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z3117,Z4053⟩⟩,⟨⟨⟨Z362,Z4162,Z362,Z362⟩,Z1231,Z2240,Z3613⟩,⟨Z634,Z1429,Z2513,Z3881⟩,⟨Z806,(R u98 Z1735 98),(R Z2805 u126 126),Z3976⟩,⟨Z1053,Z1958,(R u61 Z3185 61),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4107,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1115 82),Z2031,Z3328⟩,⟨Z471,(R u82 Z1319 82),(R Z2298 u47 47),Z3686⟩,⟨Z715,Z1481,(R (R Z2641 u119 119) u123 123),Z3922⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1180 u95 95) u119 119),(R u107 Z2091 107),Z3463⟩,⟨(R u107 Z548 107),Z1370,Z2343,Z3792⟩,⟨(R Z772 u111 111),Z1516,Z2682,Z3940⟩,⟨(R u67 Z951 67),Z1854,Z3087,Z4040⟩⟩,⟨⟨⟨Z320,Z4150,Z320,Z320⟩,Z1213,(R u98 Z2161 98),Z3539⟩,⟨Z612,Z1404,Z2435,Z3858⟩,⟨Z788,(R (R Z1631 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3961⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R u63 (R u61 Z3127 61) 63),Z4058⟩⟩,⟨⟨⟨Z389,(R Z4166 u126 126),Z389,Z389⟩,Z1262,(R u107 Z2252 107),Z3618⟩,⟨Z654,Z1437,(R (R Z2539 u81 81) u97 97),Z3900⟩,⟨Z810,(R u98 Z1740 98),(R (R Z2883 u55 55) u64 64),(R Z3980 u126 126)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z1983 u47 47) u55 55),Z3196,Z4076⟩⟩⟩,⟨⟨⟨⟨Z141,Z4111,Z141,Z141⟩,Z1126,Z2042,Z3339⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z720,(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3926⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),Z2965,Z4026⟩⟩,⟨⟨⟨Z288,Z4137,Z288,Z288⟩,Z1186,(R (R Z2115 u73 73) u97 97),Z3488⟩,⟨(R u107 (R u67 Z558 67) 107),(R (R Z1390 u95 95) u123 123),Z2356,Z3817⟩,⟨(R (R Z776 u95 95) u111 111),Z1529,Z2696,Z3946⟩,⟨Z961,Z1881,(R (R Z3096 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨Z334,Z4154,Z334,Z334⟩,Z1217,(R (R u107 Z2218 107) u111 111),Z3559⟩,⟨Z616,Z1413,(R (R Z2460 u47 47) u64 64),Z3863⟩,⟨Z792,(R u128 Z1650 128),Z2755,Z3966⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u63 (R u61 Z3137 61) 63),Z4062⟩⟩,⟨⟨Z399,(R (R Z1282 u73 73) u81 81),(R u107 Z2256 107),Z3633⟩,⟨(R (R Z669 u69 69) u73 73),Z1442,(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z814,Z1752,(R u128 Z2902 128),Z3987⟩,⟨(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4095,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u18 Z1094 18),Z2014,(R u128 (R Z3316 u126 126) 128)⟩,⟨Z404,(R u18 Z1293 18),Z2267,Z3644⟩,⟨Z694,Z1447,Z2594,Z3914⟩,⟨Z821,(R u107 (R u67 Z1781 67) 107),(R u61 Z2917 61),Z4007⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4126,(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R Z1154 u31 31) u55 55),Z2052,Z3434⟩,⟨Z518,Z1341,Z2330,Z3763⟩,⟨(R Z745 u31 31),Z1503,Z2656,Z3933⟩,⟨Z922,(R u98 Z1836 98),Z2990,Z4031⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4142,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1192,(R u98 Z2148 98),Z3496⟩,⟨Z594,Z1397,Z2368,Z3830⟩,⟨Z781,(R Z1548 u126 126),(R u61 Z2720 61),Z3954⟩,⟨(R u18 Z971 18),(R (R Z1903 u69 69) u97 97),(R u128 Z3114 128),(R Z4049 u126 126)⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4159,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1227,Z2223,Z3578⟩,⟨Z621,Z1426,(R u128 Z2480 128),Z3872⟩,⟨Z797,(R u34 (R u1 Z1666 1) 34),Z2789,Z3973⟩,⟨Z1023,(R u98 Z1949 98),(R u61 Z3182 61),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4104,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1109 82),Z2021,Z3324⟩,⟨(R u1 Z414 1),(R u18 Z1305 18),(R u61 Z2284 61),Z3680⟩,⟨Z705,(R u61 Z1466 61),(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1791 67),Z2946,Z4017⟩⟩,⟨⟨⟨Z186,Z4130,Z186,Z186⟩,Z1161,Z2058,Z3458⟩,⟨(R u107 Z545 107),(R (R Z1366 u31 31) u59 59),Z2339,Z3787⟩,⟨(R (R Z750 u31 31) u47 47),Z1513,Z2679,Z3937⟩,⟨Z948,(R u98 Z1841 98),(R Z3013 u126 126),Z4035⟩⟩,⟨⟨⟨Z310,Z4146,Z310,Z310⟩,Z1210,(R u98 Z2157 98),Z3525⟩,⟨Z607,Z1401,(R Z2379 u126 126),Z3847⟩,⟨Z785,(R (R Z1628 u31 31) u64 64),Z2745,Z3958⟩,⟨(R u18 Z982 18),(R u34 Z1911 34),(R Z3121 u123 123),Z4055⟩⟩,⟨⟨⟨Z377,Z4163,Z377,Z377⟩,Z1234,Z2241,Z3614⟩,⟨Z643,Z1430,Z2525,Z3895⟩,⟨Z807,(R u98 Z1736 98),Z2859,Z3977⟩,⟨Z1058,Z1971,(R u61 Z3186 61),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4108,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u82 Z1119 82),Z2039,Z3333⟩,⟨Z472,(R u82 Z1322 82),Z2309,Z3688⟩,⟨Z716,Z1490,(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z4022⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4134,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1181 u95 95) u119 119),(R u107 Z2093 107),Z3464⟩,⟨(R u67 Z555 67),Z1381,Z2344,Z3794⟩,⟨(R (R Z773 u95 95) u111 111),Z1525,Z2692,Z3943⟩,⟨Z952,Z1867,(R (R Z3092 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4151 u126 126),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1214,(R u107 Z2200 107),Z3540⟩,⟨Z613,Z1406,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z789,(R u128 Z1645 128),(R Z2751 u125 125),Z3963⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R u63 (R u61 Z3128 61) 63),Z4059⟩⟩,⟨⟨⟨Z391,(R Z4167 u126 126),Z391,Z391⟩,Z1265,(R u107 Z2253 107),Z3619⟩,⟨Z660,Z1439,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z811,(R u98 Z1742 98),(R (R Z2884 u55 55) u64 64),Z3981⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z1984 u47 47) u55 55),Z3197,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4112,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1129,Z2043,Z3341⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z721,(R (R Z1499 u95 95) u125 125),Z2647,Z3928⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2968,Z4027⟩⟩,⟨⟨⟨Z289,Z4138,Z289,Z289⟩,Z1187,Z2117,Z3489⟩,⟨Z565,(R (R Z1392 u95 95) u123 123),Z2357,Z3823⟩,⟨Z777,Z1532,Z2697,Z3947⟩,⟨(R u67 Z962 67),Z1886,(R u128 Z3108 128),Z4045⟩⟩,⟨⟨⟨Z335,Z4155,Z335,Z335⟩,Z1218,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3560⟩,⟨Z617,Z1421,(R u128 Z2473 128),Z3864⟩,⟨Z793,(R u128 Z1651 128),Z2768,Z3967⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R u63 (R u61 Z3138 61) 63),Z4063⟩⟩,⟨⟨Z400,(R (R Z1285 u73 73) u81 81),(R u107 Z2257 107),Z3635⟩,⟨(R (R Z670 u69 69) u73 73),Z1443,(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z815,(R (R Z1770 u3 3) u43 43),(R u128 Z2903 128),Z3989⟩,⟨(R u18 Z1082 18),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3297 127) 128),Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
