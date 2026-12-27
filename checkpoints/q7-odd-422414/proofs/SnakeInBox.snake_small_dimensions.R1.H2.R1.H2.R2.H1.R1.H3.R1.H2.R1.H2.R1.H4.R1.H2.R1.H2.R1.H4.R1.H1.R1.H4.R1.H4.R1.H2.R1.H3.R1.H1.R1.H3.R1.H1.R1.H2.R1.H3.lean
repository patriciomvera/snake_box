import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783085) (lf 120410617757850) (lf 105565599039546)) (node (lf 96217938911367) (lf 11584834533905444192282) (lf 139104396091597) (lf 96217938911367)) (node (lf 12550660251) (lf 1646665) (lf 3482023) (lf 12550660251)) (node (lf 11342766217) (lf 132505178595473) (lf 3391851) (lf 11342766217))) (node (node (lf 13355835527) (lf 1466419) (lf 16980353243) (lf 123159127523406)) (node (lf 10134659219) (lf 68723839311917) (lf 132506722107568) (lf 10134659219)) (node (lf 12684796045) (lf 1663051) (lf 3195173) (lf 12684796045)) (node (lf 10994736874783114616842) (lf 14295916691) (lf 3375485) (lf 10994736874783114616842))) (node (node (lf 10403045515) (lf 12685090997) (lf 106390194929471083827036192) (lf 138554169589866)) (node (lf 17044108140551) (lf 4362592315) (lf 1693423835615526968) (lf 17044108140551)) (node (lf 10671571094) (lf 6241787981) (lf 3506491) (lf 10671571094)) (node (lf 11879686315) (lf 14832803989) (lf 113259361976336) (lf 11879686315))) (node (node (lf 43432789811215) (lf 532537) (lf 1630362445917274154) (lf 43432789811215)) (node (lf 101715094462613) (lf 106115490054320) (lf 1056893) (lf 101715094462613)) (node (lf 1482921) (lf 114363102445710) (lf 3342675) (lf 1482921)) (node (lf 97318524477583) (lf 15101272217) (lf 131951596797976) (lf 97318524477583)))) (node (node (node (lf 9799024774) (lf 132503030849705) (lf 68725987057755) (lf 1523770)) (node (lf 7600770206283894702214) (lf 846779546229620890) (lf 1135039063399170220) (lf 7600770206283894702214)) (node (lf 12550627467) (lf 7047028745) (lf 3178773) (lf 12550627467)) (node (lf 15637815465) (lf 132506252353737) (lf 3457393) (lf 15637815465))) (node (node (lf 7305658333200028598407) (lf 483379) (lf 15101305037) (lf 138552290541646)) (node (lf 14161207443) (lf 12953559227) (lf 203416228479026) (lf 14161207443)) (node (lf 103364428988556) (lf 129206509478091) (lf 3162407) (lf 103364428988556)) (node (lf 129205167038635) (lf 7852433491) (lf 3359103) (lf 129205167038635))) (node (node (lf 13624369291) (lf 16443220149) (lf 15101296856) (lf 13624369291)) (node (lf 87421443301523) (lf 516155) (lf 14020102025498824769596) (lf 87421443301523)) (node (lf 18144022437905) (lf 14832771277) (lf 3375425) (lf 18144022437905)) (node (lf 15906250925) (lf 1777815) (lf 128652524994576) (lf 15906250925))) (node (node (lf 25840603750407) (lf 4362543157) (lf 129758144315562) (lf 25840603750407)) (node (lf 972878684850667668) (lf 178126521466952) (lf 1056881) (lf 972878684850667668)) (node (lf 3154452519) (lf 53331750412361) (lf 3318163) (lf 3154452519)) (node (lf 96768768655502) (lf 1794139) (lf 105563719991326) (lf 96768768655502)))) (node (node (node (lf 1543626759) (lf 106114751766673) (lf 123709890978005) (lf 113262583201856)) (node (lf 97316511015049) (lf 102816283967642) (lf 13577380161132188991568) (lf 97316511015049)) (node (lf 120407194820755) (lf 13490512009) (lf 3522841) (lf 120407194820755)) (node (lf 1400875) (lf 8265082710607389065360) (lf 3424627) (lf 1400875))) (node (node (lf 92919001391241) (lf 1482805) (lf 6510338139) (lf 138553095848026)) (node (lf 1243039680132456466) (lf 139100906021037) (lf 958517) (lf 1243039680132456466)) (node (lf 120958896734348) (lf 120410416439435) (lf 3457327) (lf 120958896734348)) (node (lf 129205167022219) (lf 14564368595) (lf 3473791) (lf 129205167022219))) (node (node (lf 13758472331) (lf 1396149973103820822) (lf 1908841) (lf 13758472331)) (node (lf 10268893319) (lf 4228243487) (lf 139104597409980) (lf 10268893319)) (node (lf 53328528793617) (lf 100948774286038799349235726) (lf 3547567) (lf 53328528793617)) (node (lf 26941189316623) (lf 118761350283414) (lf 95667712540696) (lf 26941189316623))) (node (node (lf 113809185431691) (lf 106115288604825) (lf 68727060930667) (lf 113809185431691)) (node (lf 1269787) (lf 14228750536) (lf 8657969217) (lf 1269787)) (node (lf 11678318759) (lf 62128917192721) (lf 3490145) (lf 11678318759)) (node (lf 35737416622121) (lf 12765570287955624935450) (lf 1294366) (lf 35737416622121)))) (node (node (node (lf 10134560903) (lf 132504104607889) (lf 139103053766869) (lf 128655746220096)) (node (lf 936828446616682632) (lf 68723839311931) (lf 132507057660081) (lf 936828446616682632)) (node (lf 120409073868947) (lf 15638143177) (lf 3473695) (lf 120409073868947)) (node (lf 58827831894059) (lf 8855446076609772716176) (lf 3506553) (lf 58827831894059))) (node (node (lf 2885804043) (lf 12416622771) (lf 6376087583) (lf 1917034)) (node (lf 14295441557) (lf 12953559213) (lf 16443408564) (lf 14295441557)) (node (lf 86441664369572614550798350) (lf 981897982156300426) (lf 3506487) (lf 86441664369572614550798350)) (node (lf 1053944578930204810) (lf 14832836821) (lf 86871082516496) (lf 1053944578930204810))) (node (node (lf 1171471) (lf 4362543157) (lf 132506789159081) (lf 1171471)) (node (lf 1253401) (lf 96718788228421268288241696) (lf 1139544861982818492) (lf 1253401)) (node (lf 53330676293657) (lf 114912858300559) (lf 3342661) (lf 53330676293657)) (node (lf 11142112670088899641358) (lf 6510288921) (lf 119856968712216) (lf 11142112670088899641358))) (node (node (lf 113811198713999) (lf 33539064487963) (lf 132507057873101) (lf 113811198713999)) (node (lf 50029859659787) (lf 113812943986823) (lf 3293443) (lf 50029859659787)) (node (lf 3288670247) (lf 123709085573321) (lf 3342691) (lf 3288670247)) (node (lf 35737416572945) (lf 120960977617098) (lf 105564793733166) (lf 35737416572945))))) (node (node (node (node (lf 1138823) (lf 132503030849709) (lf 1810525) (lf 113262180548666)) (node (lf 113810124955783) (lf 103916399648939) (lf 139104396091565) (lf 113810124955783)) (node (lf 14698143899) (lf 7047094345) (lf 3514795) (lf 14698143899)) (node (lf 15637749927) (lf 132506252353741) (lf 3457387) (lf 15637749927))) (node (node (lf 11208417415) (lf 3959857203) (lf 139103322218709) (lf 1687630)) (node (lf 12013707411) (lf 11658900734477227950124) (lf 7852417075) (lf 12013707411)) (node (lf 14832279693) (lf 58829979623499) (lf 3260709) (lf 14832279693)) (node (lf 102816082665643) (lf 14698569875) (lf 3391869) (lf 102816082665643))) (node (node (lf 11476787339) (lf 12416622741) (lf 123709890961617) (lf 138554572243056)) (node (lf 2080579607) (lf 532543) (lf 2072701) (lf 2080579607)) (node (lf 10671571086) (lf 14027432139) (lf 3522875) (lf 10671571086)) (node (lf 12684992683) (lf 14564352199) (lf 119856431841296) (lf 12684992683))) (node (node (lf 43433863553039) (lf 466985) (lf 130307900137643) (lf 43433863553039)) (node (lf 101715094462601) (lf 12953551032) (lf 8658067569) (lf 101715094462601)) (node (lf 1482925) (lf 113813011087502) (lf 3359067) (lf 1482925)) (node (lf 792729753094504590) (lf 14564270233) (lf 138548666662936) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 106114751783057) (lf 68725987057749) (lf 128655343566906)) (node (lf 7600842263877932630150) (lf 103366643826858) (lf 1974385) (lf 7600842263877932630150)) (node (lf 14698111115) (lf 14027399367) (lf 3277077) (lf 14698111115)) (node (lf 12416524425) (lf 123709085524113) (lf 3482023) (lf 12416524425))) (node (node (lf 84122371432583) (lf 417811) (lf 16980386013) (lf 123159932829786)) (node (lf 12013756563) (lf 139101174472891) (lf 2007157) (lf 12013756563)) (node (lf 120956615032972) (lf 129207314784459) (lf 3326247) (lf 120956615032972)) (node (lf 102816082649227) (lf 6241853525) (lf 3383707) (lf 102816082649227))) (node (node (lf 13624500363) (lf 3825524759) (lf 15101296848) (lf 13624500363)) (node (lf 10268893331) (lf 4228341791) (lf 14020102025498287898684) (lf 10268893331)) (node (lf 35736342749209) (lf 15906513101) (lf 3408193) (lf 35736342749209)) (node (lf 15906349229) (lf 1728711) (lf 131951059927056) (lf 15906349229))) (node (node (lf 43432789794823) (lf 4362543145) (lf 129758144315562) (lf 43432789794823)) (node (lf 7969822186296669536392) (lf 1679561) (lf 1056865) (lf 7969822186296669536392)) (node (lf 3154436103) (lf 62128917192783) (lf 3375457) (lf 3154436103)) (node (lf 96218677297294) (lf 51133398278171) (lf 113260301500446) (lf 96218677297294)))) (node (node (node (lf 2617368583) (lf 132504104607917) (lf 123709890977997) (lf 119859653066816)) (node (lf 114908697059465) (lf 1548349) (lf 13577380161132188794928) (lf 114908697059465)) (node (lf 102815008776331) (lf 14564335817) (lf 3359007) (lf 102815008776331)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 3375481) (lf 32438747504683))) (node (node (lf 110511187435657) (lf 7852171315) (lf 6510338127) (lf 1835104)) (node (lf 10268876947) (lf 16980091067) (lf 8389566549) (lf 10268876947)) (node (lf 1302559) (lf 129206509461643) (lf 3522863) (lf 1302559)) (node (lf 837765199746654346) (lf 14832804051) (lf 3506559) (lf 837765199746654346))) (node (node (lf 11611021453) (lf 1396149973103722518) (lf 7584161865) (lf 11611021453)) (node (lf 10671546515) (lf 1581121) (lf 139104597278908) (lf 10671546515)) (node (lf 53330676293663) (lf 12322848423588720623630) (lf 3178821) (lf 53330676293663)) (node (lf 25841409253391) (lf 1777753) (lf 102264782405656) (lf 25841409253391))) (node (node (lf 87420906365063) (lf 105565532881064) (lf 68727060930637) (lf 87420906365063)) (node (lf 32437673615379) (lf 1630279) (lf 8657838145) (lf 32437673615379)) (node (lf 11275657350) (lf 123709085573325) (lf 3514795) (lf 11275657350)) (node (lf 35737416622097) (lf 12765570287405265141786) (lf 128653464518686) (lf 35737416622097)))) (node (node (node (lf 13355786375) (lf 7084346957107568115856) (lf 14832853205) (lf 131954281152576)) (node (lf 936845489248239752) (lf 68723570860085) (lf 132506990739664) (lf 936845489248239752)) (node (lf 12684845205) (lf 14564270217) (lf 3490079) (lf 12684845205)) (node (lf 58827026554891) (lf 1728595) (lf 3539321) (lf 58827026554891))) (node (node (lf 5033385995) (lf 12685058227) (lf 6375989279) (lf 1966192)) (node (lf 954862087250813074) (lf 139101174472877) (lf 7047159865) (lf 954862087250813074)) (node (lf 86441664369572614550765582) (lf 1053955576194228362) (lf 3522871) (lf 86441664369572614550765582)) (node (lf 3288703019) (lf 16443449557) (lf 95667175669776) (lf 3288703019))) (node (node (lf 17043571204107) (lf 466997) (lf 16108036264) (lf 17043571204107)) (node (lf 84628054252200188107210772) (lf 96718788228421268288176160) (lf 1056863) (lf 84628054252200188107210772)) (node (lf 53330676293649) (lf 113813078204559) (lf 3457359) (lf 53330676293649)) (node (lf 11142112669538808283150) (lf 15101272277) (lf 123155503644696) (lf 11142112669538808283150))) (node (node (lf 96217938911371) (lf 11584834534455804051498) (lf 132507057873069) (lf 96217938911371)) (node (lf 50031738740763) (lf 13490512007) (lf 3326211) (lf 50031738740763)) (node (lf 7046832169) (lf 132505178595529) (lf 3178857) (lf 7046832169)) (node (lf 62126769446953) (lf 990912328639266970) (lf 1425454) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 106114751783081) (lf 53332555817045) (lf 119859250413626)) (node (lf 113811198697607) (lf 103916399583387) (lf 1080994218401956012) (lf 113811198697607)) (node (lf 12550627475) (lf 5436416009) (lf 3547567) (lf 12550627475)) (node (lf 12416589993) (lf 123709085556881) (lf 3285391) (lf 12416589993))) (node (node (lf 13355901063) (lf 434227) (lf 15101305045) (lf 128656685744206)) (node (lf 10403111059) (lf 106115557187765) (lf 203417436569650) (lf 10403111059)) (node (lf 14832607381) (lf 58829979639883) (lf 3309861) (lf 14832607381)) (node (lf 96218878664843) (lf 119860996235410) (lf 3416479) (lf 96218878664843))) (node (node (lf 13624270987) (lf 16443187381) (lf 123709823844560) (lf 13624270987)) (node (lf 2080563219) (lf 4362592303) (lf 14020102025498824900700) (lf 2080563219)) (node (lf 10671538318) (lf 14832738507) (lf 3277117) (lf 10671538318)) (node (lf 15906218155) (lf 1777875) (lf 123154966773776) (lf 15906218155))) (node (node (lf 25840603750411) (lf 466969) (lf 15839617226) (lf 25840603750411)) (node (lf 828746454143238280) (lf 12953551024) (lf 8658067553) (lf 828746454143238280)) (node (lf 12081004712) (lf 1712209) (lf 3490139) (lf 12081004712)) (node (lf 96768768688294) (lf 123709622493337) (lf 95668115193886) (lf 96768768688294)))) (node (node (node (lf 1006706695) (lf 132504104607919) (lf 68725987057741) (lf 131953878499386)) (node (lf 7600842271574581174410) (lf 103366643826842) (lf 62129722695729) (lf 7600842271574581174410)) (node (lf 14698373275) (lf 14564270279) (lf 3375385) (lf 14698373275)) (node (lf 15637881001) (lf 132505178546321) (lf 3506545) (lf 15637881001))) (node (node (lf 110510650499207) (lf 102816485367955) (lf 16980353237) (lf 1785946)) (node (lf 14161240211) (lf 12685107381) (lf 1024117) (lf 14161240211)) (node (lf 120958896783508) (lf 120410282221707) (lf 3309867) (lf 120958896783508)) (node (lf 129205167055019) (lf 6241820693) (lf 3408255) (lf 129205167055019))) (node (node (lf 7453250302387237781643) (lf 3422871575) (lf 15101264080) (lf 7453250302387237781643)) (node (lf 87421443301511) (lf 516143) (lf 139104127525053) (lf 87421443301511)) (node (lf 53328528793625) (lf 14027432077) (lf 3440961) (lf 53328528793625)) (node (lf 1433647) (lf 14161600663) (lf 138548129792016) (lf 1433647))) (node (node (lf 43433863667727) (lf 4362543129) (lf 15772237994) (lf 43433863667727)) (node (lf 972878684850667656) (lf 1745097) (lf 1056833) (lf 972878684850667656)) (node (lf 1324083581899038726) (lf 53331750412305) (lf 3408225) (lf 1324083581899038726)) (node (lf 1450033) (lf 12765570287955625001034) (lf 119857371365406) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 106114751733905) (lf 139103322218715) (lf 123158187999296)) (node (lf 114910844559501) (lf 35738222026805) (lf 13577380161131920359472) (lf 114910844559501)) (node (lf 120407194820747) (lf 15638077641) (lf 3408159) (lf 120407194820747)) (node (lf 58827026571307) (lf 8855446076609906966672) (lf 3424633) (lf 58827026571307))) (node (node (lf 900812294115631238) (lf 4094107701) (lf 6510338079) (lf 131956428636256)) (node (lf 99516071190675) (lf 12953559221) (lf 8389566517) (lf 99516071190675)) (node (lf 17044242358287) (lf 129207314768011) (lf 3211569) (lf 17044242358287)) (node (lf 1053944579064430763) (lf 16443416787) (lf 3539327) (lf 1053944579064430763))) (node (node (lf 13758505101) (lf 1396149972701069334) (lf 7584161833) (lf 13758505101)) (node (lf 10671546503) (lf 35738222010401) (lf 139104060407996) (lf 10671546503)) (node (lf 35736342700049) (lf 12322848423588720590862) (lf 3260741) (lf 35736342700049)) (node (lf 11142112670088899674150) (lf 6510288981) (lf 105563317338136) (lf 11142112670088899674150))) (node (node (lf 113809185431687) (lf 101716906541208) (lf 68727060930605) (lf 113809185431687)) (node (lf 50029859659795) (lf 43435608825863) (lf 3162371) (lf 50029859659795)) (node (lf 11678310534) (lf 132505178595533) (lf 3539297) (lf 11678310534)) (node (lf 62126769446959) (lf 121510733439131) (lf 131951999451166) (lf 62126769446959)))) (node (node (node (lf 10134610055) (lf 8855234388183685070992) (lf 139103053766861) (lf 138551351017536)) (node (lf 1812111379) (lf 68723570860077) (lf 132506990739632) (lf 1812111379)) (node (lf 14832328853) (lf 15638012041) (lf 3522847) (lf 14832328853)) (node (lf 58827831861259) (lf 1522266157712302098) (lf 3187075) (lf 58827831861259))) (node (node (lf 9597722763) (lf 12148170901) (lf 106390194929471084095537184) (lf 2064508)) (node (lf 1237015) (lf 16980123837) (lf 1693423836420964408) (lf 1237015)) (node (lf 86441664369572064459407374) (lf 1053962173263995018) (lf 3359035) (lf 86441664369572064459407374)) (node (lf 4094009387) (lf 14564368533) (lf 102264245534736) (lf 4094009387))) (node (node (lf 17043571204103) (lf 4362543145) (lf 15638003880) (lf 17043571204103)) (node (lf 84628054252200188107210760) (lf 96718788228421268019740704) (lf 778303) (lf 84628054252200188107210760)) (node (lf 160532187676712) (lf 114363102478534) (lf 3490127) (lf 160532187676712)) (node (lf 97318524510375) (lf 14564368537) (lf 1245208) (lf 97318524510375))) (node (node (lf 113810124955787) (lf 11584834534455804051482) (lf 139104127639757) (lf 113810124955787)) (node (lf 10671579283) (lf 13893165191) (lf 3350935) (lf 10671579283)) (node (lf 11879653543) (lf 132506252353743) (lf 3309929) (lf 11879653543)) (node (lf 62126769446929) (lf 120960977617050) (lf 131953073193006) (lf 62126769446929))))) (node (node (node (node (lf 1204363) (lf 97318524493969) (lf 53332555817037) (lf 123157785346106)) (node (lf 113811198828687) (lf 102816351084699) (lf 1135037413930401964) (lf 113811198828687)) (node (lf 14698111123) (lf 7047159881) (lf 3383707) (lf 14698111123)) (node (lf 11879653513) (lf 132505178579089) (lf 3375473) (lf 11879653513))) (node (node (lf 13356032135) (lf 3959840787) (lf 139103322218701) (lf 131955220676686)) (node (lf 12013723795) (lf 106115557187757) (lf 203417436438578) (lf 12013723795)) (node (lf 14832607373) (lf 120410416455883) (lf 3326245) (lf 14832607373)) (node (lf 129204361732267) (lf 5973385299) (lf 3539325) (lf 129204361732267))) (node (node (lf 11476885643) (lf 12685058197) (lf 123709823844560) (lf 11476885643)) (node (lf 2080563207) (lf 4362592287) (lf 14020102025498824900668) (lf 2080563207)) (node (lf 87421510402190) (lf 15906480331) (lf 3350935) (lf 87421510402190)) (node (lf 12685025453) (lf 1777863) (lf 1179664) (lf 12685025453))) (node (node (lf 43432789794827) (lf 35737953542169) (lf 15839617194) (lf 43432789794827)) (node (lf 972861642219094152) (lf 12953518256) (lf 8658067521) (lf 972861642219094152)) (node (lf 1368103) (lf 53331750412365) (lf 3342685) (lf 1368103)) (node (lf 96768768688270) (lf 123709622395033) (lf 102265185058846) (lf 96768768688270)))) (node (node (node (lf 2617319431) (lf 132503030849681) (lf 12839492372788973043788) (lf 138550948364346)) (node (lf 7600842271574581174406) (lf 103366643761306) (lf 62129722499121) (lf 7600842271574581174406)) (node (lf 102815008776339) (lf 15638012103) (lf 3490073) (lf 102815008776339)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 3391859) (lf 8560118009301034123400))) (node (node (lf 110511187370119) (lf 12081062034) (lf 16980353229) (lf 131956025983066)) (node (lf 14161436819) (lf 139100906021045) (lf 958549) (lf 14161436819)) (node (lf 120958896783500) (lf 129207314800843) (lf 3359023) (lf 120958896783500)) (node (lf 129204361715851) (lf 7852433429) (lf 3441023) (lf 129204361715851))) (node (node (lf 11610988683) (lf 1396149973103820838) (lf 23757406307) (lf 11610988683)) (node (lf 10671562903) (lf 516127) (lf 139104597410012) (lf 10671562903)) (node (lf 35736342749201) (lf 15906611405) (lf 3522881) (lf 35736342749201)) (node (lf 26941189349415) (lf 1728663) (lf 86871619387416) (lf 26941189349415))) (node (node (lf 87420906365067) (lf 106115288703129) (lf 1941613) (lf 87420906365067)) (node (lf 972878684850651272) (lf 1745101) (lf 8657969249) (lf 972878684850651272)) (node (lf 96218610196615) (lf 62127843434513) (lf 3440993) (lf 96218610196615)) (node (lf 35737416622125) (lf 12765570287955625000986) (lf 123155906297886) (lf 35737416622125)))) (node (node (node (lf 9597689991) (lf 132504104607913) (lf 15101305051) (lf 1572928)) (node (lf 792713258540826760) (lf 35738222026797) (lf 132507057856689) (lf 792713258540826760)) (node (lf 120409073901723) (lf 14027399305) (lf 3440927) (lf 120409073901723)) (node (lf 32438747488267) (lf 8855446076609906933904) (lf 3449251) (lf 32438747488267))) (node (node (lf 1812062219) (lf 7852236853) (lf 6376087631) (lf 138553498501216)) (node (lf 12147957909) (lf 139101174472885) (lf 16913440948) (lf 12147957909)) (node (lf 86441664369572614550798358) (lf 1053962173398221003) (lf 3424567) (lf 86441664369572614550798358)) (node (lf 1053937981860438154) (lf 14295916693) (lf 83572547584016) (lf 1053937981860438154))) (node (node (lf 918828891648401546) (lf 1515577) (lf 1621357445551554600) (lf 918828891648401546)) (node (lf 711652314142883974) (lf 96718788228421268288241712) (lf 1139544861982818492) (lf 711652314142883974)) (node (lf 53328528744465) (lf 114912858300615) (lf 3293509) (lf 53328528744465)) (node (lf 11142112670088899674126) (lf 6510288969) (lf 113259898847256) (lf 11142112670088899674126))) (node (node (lf 96217938927759) (lf 1531963) (lf 139104396091627) (lf 96217938927759)) (node (lf 32437673615371) (lf 13893181639) (lf 3187075) (lf 32437673615371)) (node (lf 1384489) (lf 114912858316945) (lf 3309923) (lf 1384489)) (node (lf 62125695688721) (lf 121510733373595) (lf 138549069316126) (lf 62125695688721)))) (node (node (node (lf 11208351879) (lf 8855301943827363070096) (lf 14832853197) (lf 119860592590926)) (node (lf 3422724115) (lf 68723839311925) (lf 132506990543024) (lf 3422724115)) (node (lf 14832328845) (lf 8560262142083443769480) (lf 3178789) (lf 14832328845)) (node (lf 10994520702001000833034) (lf 14698586323) (lf 3219847) (lf 10994520702001000833034))) (node (node (lf 11476770955) (lf 16443154611) (lf 106390194929471084095471648) (lf 131957099724906)) (node (lf 17044108140563) (lf 16980091053) (lf 1693423836420833336) (lf 17044108140563)) (node (lf 87421510402190) (lf 6241755211) (lf 3391803) (lf 87421510402190)) (node (lf 4094042157) (lf 16443482325) (lf 105562780467216) (lf 4094042157))) (node (node (lf 25840603766799) (lf 4362543129) (lf 1925227) (lf 25840603766799)) (node (lf 84122774184073) (lf 106115490054320) (lf 210015311609918) (lf 84122774184073)) (node (lf 1417385) (lf 114363102478478) (lf 3162451) (lf 1417385)) (node (lf 97318524510351) (lf 15101272265) (lf 128653061865496) (lf 97318524510351))) (node (node (lf 113811198697611) (lf 11584834534455803985946) (lf 139104127639725) (lf 113811198697611)) (node (lf 10671579275) (lf 113263121064070) (lf 3449251) (lf 10671579275)) (node (lf 12416524455) (lf 123709085573265) (lf 3342697) (lf 12416524455)) (node (lf 91882494582086001678942224) (lf 120960977551514) (lf 138550143057966) (lf 91882494582086001678942224))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19160fb81fd0bf1 0x19142dd81f50b7d 0x191618982f08b77 0x191e1b1830b06bd) (w 0x144a324c05f03ad 0xf642ee45138b56 0x19362d585488c97 0x153a1bbc37706bd)) (q (w 0x192c319454f8a0a 0x193e2cb85948c97 0xb7425e854d8a9a 0x194e07d86068ca3) (w 0x14ba32ac3e305e1 0x165c2b7452f8b56 0x3ec304456f8b2a 0x144c2b545958c5a))) (q (q (w 0x141c2d484de8caf 0x19662d585a88a0f 0x110432dc4df0ad6 0x14f62d5853c8cbb) (w 0x197e31d83710b8d 0x19862fa83710b71 0x5742ab85690a49 0x19642c9466385d2)) (q (w 0x19961a186448cb3 0x199e2d485ab0b0d 0x161a334c5050a39 0x7d416e452f8a5e) (w 0x16ce2d984de8cd7 0x147426f85050b69 0x19b616785e88a3b 0x75a337c0fb0271)))) (q (q (q (w 0x53c2e246718332 0x12ec24a467382a6 0x15ac2c382dd0882 0x98412744bb8a92) (w 0x19de187845c8ceb 0xb3c0a680c30275 0x14f629e85488cf3 0x4ba33dc4770935)) (q (w 0xec4332467d857a 0xffc1fe84490896 0x1a0623b84648cff 0x1a0e30e82a90c1d) (w 0x1802342c26f02c9 0x1a0e34182bd0566 0x15b62d185a50ad9 0xa32343c37d0899))) (q (q (w 0x33c0a046898566 0x1a3606781448d17 0x39a347c0870285 0x22348c3e1019e) (w 0x17da2ffc5ff00f6 0x15c2349c5e9057a 0x162c2ad46958ae6 0x1a5e1c4844c8ab7)) (q (w 0x14da2aec5730ab9 0x195c21f44ff89fe 0x168c2d2854a8a6f 0x195e16485e68a97) (w 0x15ac2b1c5ab0ac5 0x14fe2d2853e8b57 0x1a6607e80ff0011 0x108c34dc37905e1))))) (q (q (q (q (w 0x1a76224844d084e 0x112234dc4130d35 0x16bc26f469f87c2 0x109c1b9844a8b5f) (w 0x1a741f383e505e2 0x109c21182f08d3b 0x1a8e0e482e48d43 0x1a12352c2bb09aa)) (q (w 0xc9c1ff468584e2 0xf7432a46a7883a 0x14c6280853087bb 0x145a32ac37305e1) (w 0x141429946a989fe 0x1aae10082e48a67 0x146a356c41d05e1 0x15c421f451b8a06))) (q (q (w 0x1f40a145038a06 0x592358c1130d5f 0x154c17446b38402 0x57427e85268d6b) (w 0x149e19883fe89fb 0x50235bc07b0285 0x81435946b98192 0x1aee155828c8d67)) (q (w 0x17e235ec07d0011 0x83417045f9859a 0x1b0608881408d7f 0x185228cc55b0a31) (w 0xb922adc4ed09d6 0x1b1615d86c38426 0x137c16d864d0b51 0x18cc21a85f08b53)))) (q (q (q (w 0x1b1e27586328c9b 0x127c24e831508b9 0x147628e813a8d93 0x1b2e27484eb0c69) (w 0x1b3618983190941 0x1222280c5010b11 0x58c13a45898696 0x7cc16e46cf82be)) (q (w 0xa3c055822e8da3 0x165c2c846d38516 0xd8c1a1833c8b23 0xd2c243459786c2) (w 0x63436ac4a1093a 0x1b6622e84a08daf 0x1b2424382eb0696 0xd8236bc6d70db7))) (q (q (w 0xd1419d46dd85fa 0xd8a36fc3fd0802 0xa2370c4010796 0x34c0a046e385fa) (w 0x13242a582d88dcb 0x1b9e20d82f08a97 0x1af2374c1030d15 0x50235ec64d0106)) (q (w 0x1af4375c0d301fa 0x63418f46bd8c9a 0x10cc35e86228ddb 0x34c00446bd8c66) (w 0x22378c0d50ddf 0x29408a86f381aa 0xa3237ac1450286 0x1bd237bc2390482)))))) (q (q (q (q (q (w 0x10c4316864d0d7a 0x34c360464d8c66 0xa440e181b68d7b 0x167427a46c1851a) (w 0x574000851f0deb 0x1bee0ca819b0df3 0x12fa257c4af097d 0x16942c746fd87b2)) (q (w 0x1bfe1d186de8b1f 0x17da380c2610c31 0x13d40004703895a 0x12b425344f589ee) (w 0x7a40e081b889ef 0xbf42cb470583d6 0x1c261bd82f08e0f 0xe7c1a7835d0912))) (q (q (w 0x1c2e20083ff0796 0x1c3626e82290501 0x1322282c5050a85 0x3540a24543895a) (w 0x1bf2388c0090e1f 0x20c0a246fd84ca 0x11b2389c0090107 0x2238ac0470092)) (q (w 0x11bc233471781fa 0x11940e2870a8e33 0xe42385c32f08da 0xe4624e849f062a) (w 0x1c6e021804508d9 0x119a38ec26105b9 0x6b40f3471f88ee 0x12ac14984d28e43)))) (q (q (q (w 0x1c9623b84ce8e47 0x22393c2610bd1 0x10c0a147298102 0x1064356472b808e) (w 0x1002356c3f90833 0x502396c1190746 0xeec25c40a98152 0xf7406583d08e5f)) (q (w 0x1cc625584d287bb 0x4641fe47338806 0x160e2c585828e6b 0x162e0e181c703cd) (w 0x12e20bec17d03cd 0x92425c4737847e 0x9f239cc4d5099e 0x16942c0473b8452))) (q (q (w 0x1cf61bd83608b03 0x9ea39fc4990909 0xefc26a47418a0a 0x1d161e781408e87) (w 0x18a22afc59d0abd 0x104434d4747895a 0x1d261be84448d37 0x124a3a5c2ab09a5)) (q (w 0x7cc2e5474d83da 0x17f60e681f50bfa 0xbc23a7c4710925 0xee417847518826) (w 0x1d5620983f88ea7 0x87a3abc2f706b9 0x62422e475982c6 0xbc23adc49b093e))))) (q (q (q (q (w 0xf7c178475d8776 0xc34178475f87b6 0x1d8e3af844c8ec3 0x1d423b2c75f07a1) (w 0x105c32647518822 0x1da62c184608ecf 0x1a8a32ac3790ca9 0xb922c4c5890396)) (q (w 0x154a351c2e70482 0x154e17480010dea 0x89e11182270df1 0x1bd602782b90251) (w 0xb94171818504e9 0x1db61c482f08ed7 0x17623b7c06f0285 0x11223b8c5d7086e))) (q (q (w 0x5123b9c44d0692 0xc4c2244775814a 0xeec26747778896 0x133e2b9858c8777) (w 0x1636200834507f9 0x12fa3bcc3850895 0x12b432cc4df0cb2 0x196e32d843c8ef7)) (q (w 0xff41fc80490675 0x944354813a8efb 0x1e061a784868eff 0x1e0e1f383e505e1) (w 0x1e021c1c3830ed9 0x1db6250849b0392 0x1994178834b08d1 0x10241f844698626)))) (q (q (q (w 0x5f60be81ea8ccb 0xfbe1f785ab0879 0x4fa267c4cf0ae1 0xda4220413f80de) (w 0x16ae15e82e28ae3 0xb8a3c2c5ad09bd 0x16942d647878552 0x13142d1c4df0b46)) (q (w 0x15662ac82e88b4b 0x16d22d6c5a1098d 0x137c14087898a0a 0x14ee2a8853a8f17) (w 0x1e3626f82510b6a 0xd723c7c0450285 0xb9a010c35f0042 0x14ec12a479184ae))) (q (q (w 0x199e33384de8f27 0x1d523cac0fb0501 0x3ec1f847558656 0x155e2ab82e88f2f) (w 0x137a2b2c5730ac9 0x12c19c47898f12 0x9f23ccc46708ca 0xb3c2f247898f12)) (q (w 0x1e6e14982e08bcb 0x5123cec2a90519 0x4e23cfc1410082 0x10d433c47a180c2) (w 0x1bf627586fc8cf3 0x19d2332c4310cc9 0xb3c3bf46758586 0xfbe21883ee8eff))))))) (q (q (q (q (q (q (w 0x225dc4ed0975 0x13ec00044f989f2 0x13ee28f815c8003 0x57228fc52102b9) (w 0x14940ae45218a46 0xba62aa82e882bb 0x137a291c5b509bd 0x15cc28744df8b62)) (q (w 0x14462a885108a1f 0x147a292c59d0a51 0x1614290451f8b3e 0xba62c282e88a43) (w 0x155a27cc56909f1 0x151c29545298ad2 0x62a380008a57 0x1cda2a3c1830ced))) (q (q (w 0xd2c39f4551876a 0x7240af86d88aab 0x15a63ad8557890e 0x15222b9c34f093d) (w 0x199c24945858a0e 0xd74022833c8b3b 0x724243459f86c2 0x13f2243c49b0942)) (q (w 0xae417245b18542 0x28412380ba8b6b 0x2860a0812b025e 0xb7233bc4290ef1) (w 0x84c0b246d98b0a 0x1cfe15584d48e6f 0x16723cdc2570f35 0xe6c1fe459d88e2)))) (q (q (q (w 0x1e961a183f88f47 0x1e9e2d9851b026d 0xb623d4c42505e1 0x95c17147ab8a9e) (w 0x1ebe2c282d88f5b 0x12223a6c46f0e99 0x119423687b1838a 0x1ed63d484488f67)) (q (w 0x1ed23dbc01f0011 0x5123dac2f107b6 0x34400447b980e6 0x1ef61ed84488f77) (w 0x11ce23a84730cc5 0x11d610982a705c9 0x1eca248c6670921 0x92426a4663865e))) (q (q (w 0x199e1a7875a8493 0x11923dfc7730f69 0x10bc17847c1868a 0x1f0e26a842d885a) (w 0x1ce41ddc3b90775 0x1f1e23884c48f8b 0x1f2623b82eb0f31 0x126a3e5c21905c9)) (q (w 0x12723e6c30f0616 0xcea18ac49f062a 0x40c1fe47cf868e 0x11e419584648fa3) (w 0x1f4e15a81648657 0x1f1a3eac21905cd 0xcd41ff47c7895a 0x1f66155828e8faf))))) (q (q (q (q (w 0x8ba3edc10d0519 0xa4414787dd8476 0x14de29b81368fbf 0x19ee18983190cf5) (w 0x1f860d88109051d 0x112a3f1c54905b9 0x7ec16b47e58706 0x12d4259847304d6)) (q (w 0x3ba16bc4cb0992 0xa3a264c2e3024a 0x1f92265c2a70352 0x120439c47bd8f7a) (w 0x196439182d88903 0x107e20f86e68e47 0x1194236834f0f61 0x140e28185b28dcf))) (q (q (w 0x19123d8c47908c9 0x126a322c3b90692 0xa6416c47e788f2 0x1fae15e84d48fd3) (w 0x1ed210dc1c10435 0x1f9a3f6c2ed05de 0x120c26847e78706 0x1fc60e281b28fdf)) (q (w 0x7fe0ff851f0a69 0x1ce228fc41f07fd 0x135a23ec2f108fa 0xca43d845358aa2) (w 0x15be2b7843c8f63 0x1a123f9c2ab0515 0xaac17182e50422 0xdde19483768feb)))) (q (q (q (w 0x1d5a1bac3750e11 0xeec178470986f6 0x50a1ddc4770cf6 0x155a3fbc3630092) (w 0xd22abc75b068e 0xbbc24040918122 0x1fe617784848903 0x112a3fdc0cb01cd)) (q (w 0x11f23f6c7ed0caa 0x19ec2cf447d8d42 0x1dfa33dc2eb061a 0x141413f477f8186) (w 0xbc41a7849a84ff 0x1ffe0e484d08ffb 0xa42400c1af08d5 0x11542394803835a))) (q (q (w 0x3dc000445388a6 0xa7c16c447381e6 0x3e427c426984d2 0x10a43d440f581ea) (w 0xa5413382d88f53 0x7bc0f8815c84cf 0xa3c11d8290900b 0x202624c8360900f)) (q (w 0xa3a405c42309a9 0x83c0f3480d821a 0x20460d6828e901f 0x204e0be817303d5) (w 0xfe240ac23b09a5 0x50a40bc3ff015a 0xd1c19c48198202 0x112a40dc46d08ce)))))) (q (q (q (q (q (w 0x9c4173481d86fe 0xb8a410c215103f 0x209615a882384de 0x1d822dac2110b69) (w 0x1d861af8361068a 0x7a2413c2b505c5 0x72426a482980f2 0x60c0b9482b838e)) (q (w 0xa3c055828a905b 0xbf403a83608157 0x20be20c83fc80eb 0x22418c23f045d) (w 0x1c32419c0a7003a 0x29c004470d8322 0x5cc0af81b8906b 0x204c02387051026))) (q (q (w 0x20e60de86f8906f 0x5ca41dc1ab0fbd 0x1f43fb483d82fe 0xa44152822e8fef) (w 0xd3c244483f851e 0x11b43f884649083 0x210e08a81428fe3 0xe62422c1f70b79)) (q (w 0xd8c1af82f70692 0x163e2c784a68733 0x1222423c229049d 0xbe439e48498396) (w 0x121c187836085f3 0xa6c13d430f86f6 0x1952111c2c90446 0x1cf62268487884a)))) (q (q (q (w 0x11b2425c4ad0c61 0x16e2426c467068e 0x1702031c06300da 0x18e03185eb00be) (w 0x14722fcc2c30bf1 0x5442df484f80da 0x119a428c6150bd2 0x2124147485388f6)) (q (w 0x148a424c84d08ce 0x14b23a0c2990e82 0x67e0cf852d89f2 0x215623784030e7d) (w 0x215e06680810289 0x79c0f2801f02e5 0x1eda42dc1a310b3 0x1ede0f381e50082))) (q (q (w 0x195a2f2c2cd0bc9 0x2ac3db4657859e 0xb0c336485d851e 0xfd41d983a48cdb) (w 0x1ca603d872890bf 0x10022b7c56f097d 0x9041454861815e 0x6140bf81e490c7)) (q (w 0x219e15886d290cb 0x39a3a1c7430971 0x11fc233402f805e 0xa3a434c1a708ff) (w 0x218a2c5c1a30b16 0x1d0c25b48638472 0xdb41b88626896f 0x21ae23d86c88e87))))) (q (q (q (q (w 0x1272436c3830941 0x2040f3486f88ee 0x21c441e81e490e3 0x21c61648608907b) (w 0x2062087c10f0dc9 0x1732372c10f0e52 0x10c1474729895a 0xa3240cc1130286)) (q (w 0x20fa419c1431066 0x17e62fc80090086 0x17e240cc8191065 0x5040a1801d021e) (w 0x4042f245f98bca 0x20438745e58bf2 0x20ce1a784848bf3 0x218c26984d1035a))) (q (q (w 0x8b41444873848a 0x8041028165054a 0x43c004487583be 0x179637285e4821f) (w 0x11b2372c1ad1035 0x17e40044877835a 0xa9443281648bf3 0x2a436f4879854e)) (q (w 0x20cc26940a9800e 0x21ee122883389a2 0x21ce152887305c5 0x179443ec2cf0be1) (w 0xe141c582f08bcb 0x21fe0d38852870b 0x220619a810b07fd 0xe561ca82eb072d)))) (q (q (q (w 0x6e21cbc36b087d 0x2194441c1e90086 0x5fe0c2817f02be 0xb82442c2b31019) (w 0x92439248878556 0xe0c222424988ee 0x222e23b84d09113 0x1242446c38d05e1)) (q (w 0x17b2248c4e308e2 0x13ac31b488f8812 0xf642e7489189c2 0xbb417783929127) (w 0x225e02181e4912b 0x22660c8805903c5 0xbbc211848509b1 0x226e18b803489b3))) (q (q (w 0x7a244ec2b90fa5 0x1e0c34b4897912e 0x85c39b489f85d6 0xc3e175830e8e6f) (w 0x2286175833d0c8d 0x19cc2dc815b0bdd 0x19fe20b867e8ce7 0x228e1c183850439)) (q (w 0x217a2aac1c90aa9 0x19cc42840ad815a 0x1e5e21c87968ce7 0x150a3a7c4e30e9d) (w 0x10ec3d0454389c2 0x19be21c866e8f43 0x9a2189c3130cf5 0xb04133426989c2)))))))) (q (q (q (q (q (q (q (w 0xe5e277839684cf 0x21ca33dc3b90ec1 0x57c435476182c6 0x2a608880a890a3) (w 0x152a088c4e10ef5 0xb043a0454b89ce 0x234001808e8583 0x23e165866e811b)) (q (w 0x1f1a165c433072d 0x191433d439789d2 0x19ee003883a8cdf 0x1212160c4e70581) (w 0xfdc19e4741838a 0x11c40940498092 0x12c0e281b8867b 0x59c0f441b988c6))) (q (q (w 0x3fc0a141c580b2 0x11123e3c07b0ef7 0xbb417783b30726 0x119402581b29077) (w 0xdbc310485f88ce 0x1dc0a246218b8a 0x21ae03f800880ef 0x21342444873810a)) (q (w 0xbb417f448988ce 0x229e24c8464914b 0x22a616485e50bcd 0x151e0f4854706c1) (w 0x1fba052c0a50519 0x1d7a3f7c483096e 0x14842a248ab8852 0x1516193875e8a43)))) (q (q (q (w 0x218608c88610519 0xffa456c1ad10b9 0x58c43d48af821a 0x12de25b84d090f7) (w 0x15462a880ad09a5 0x12e21b7c36f0e9d 0x1fe641984b70ff2 0x22c624481c908cd)) (q (w 0x150a459c1f70b71 0x13222d1c4e10b46 0x13261738449030e 0xa3245ac22904a1) (w 0x113432648b7855e 0x121c32688ab1173 0x1e3c20044878c9a 0x1d9406a86ef022a))) (q (q (w 0x1d941fa87448ecb 0xbc4185843b0b9e 0x1dc432684130822 0x1d7c45c84870bae) (w 0x193424387710826 0x104e0d180aa87eb 0x121e0b3819103c9 0x1972281c4eb0a05)) (q (w 0xb24423474589d6 0x10dc21c85ea8ecb 0x211e06185dc8f1f 0x22ee0a4814d0b89) (w 0x22f6237832108c1 0x7640ea80391071 0x1e26164878883ab 0x50223fc1a908fd))))) (q (q (q (q (w 0xb6a41cc143003a 0x32c3dd48bf83ea 0xc5c04980348f77 0x17f42dd861a8127) (w 0x19c633886388b77 0xb9236cc2610db1 0x84417248c18416 0x5be0b781e89187)) (q (w 0x16c2205c40b0a51 0x20640a0429f853e 0x16c60e5885c8a53 0x15c240cc33508d9) (w 0x1034205457187ae 0x5b600a816c8817 0x10fa07ec0fd0d71 0xcbc40b440d8812))) (q (q (w 0x205e07f876e8d73 0x13d2010c32f0041 0x118c1af48c581ee 0x23261c7849e918f) (w 0x1eba13fc27f0a45 0x11aa3d7c43502a6 0x1132235c4790652 0x10941c248cb86fe)) (q (w 0x233e2268449119b 0xb92468c6770f06 0x1640f448d3841a 0x138c1b8840c91ab) (w 0x235e06384f4881b 0x14da46cc3730f05 0x10d416480fb0812 0x8e435f443589ca)))) (q (q (q (w 0xc5420c42398476 0x106600f882c8477 0x13ea29bc2c90a0d 0x12ac39245258a4a) (w 0xef61de8130905b 0xe1239dc2c90e75 0x236e224844b07ca 0x5fe0c6886f02fd)) (q (w 0x127c366834f05e1 0x98c0b4824e869f 0x76c09a82548d9b 0x231607988c490df) (w 0x5ac0b488dd89f6 0x9ec111886f053a 0x141429d85330f16 0x235a111c2c90a46))) (q (q (w 0x5a4113429d818a 0x21be0c9819702d6 0x1a6034806509f1 0x12821a7c3b9069d) (w 0x1a8422448d786fa 0x1c6c02386e091bf 0xe1c44648e188da 0x22360cc827a870f)) (q (w 0x5fa471c24109a1 0x914471417f8412 0x2396036808e91c7 0x1b52473c45905e1) (w 0x7cc38e48e98346 0x1c7604281e883e7 0x13ea151c5210545 0x2140f5452184b2)))))) (q (q (q (q (q (w 0x17041b585ca91d7 0x18428e47438e86 0x98413285d491db 0x12c23187ce91df) (w 0x173420485c288c7 0x223e44785f68f9f 0x262478c0fb0f4d 0x14c097409986ca)) (q (w 0x2e409542bf857e 0x7d436c412b8836 0x114c24a48f389da 0x1256114878888a7) (w 0x23d61dc83c101cd 0x1e5209fc0ff027d 0x72c24e47958332 0x23e60e0816491ef))) (q (q (w 0x22cc2fa48fb8312 0x18340cc863e9167 0x23fe15b882291fb 0x8760b081630439) (w 0x1832480c74f0bed 0xb342fd4845908a 0x241619a80089207 0x10d2461c2a71185)) (q (w 0x5342ea443582a2 0x5642e7490782a6 0x8440b2490982a6 0x242e0a8814d0b6e) (w 0x16da486c3d90bad 0x10fc486836d07b2 0xf642e9436d887a 0x5440ab85ce921b)))) (q (q (q (w 0x16e40a685b6921f 0xf0405d490f921e 0xb7a05dc129025e 0x11dc42f42118422) (w 0x19761b5865c90bf 0xfea108c2b90421 0x1ffc41949118216 0x244e41281648fff)) (q (w 0x124a48ac89d05bd 0x11c42d2445388a6 0x197e32f874e922f 0x6ca357c0ff0d5d) (w 0x1bc42141b38e56 0x84c47b82e480df 0x1b0e15c86c28e57 0x24a024c3450091))) (q (q (w 0x7342dd4093802e 0x9f6164827c8b77 0x9ea140c2c90501 0x90443d427b8592) (w 0x29605380a49087 0x19aa264c2710991 0x10cc2b8466b89e2 0x1036218840c8867)) (q (w 0x241a218c2c50da1 0x58c3f745719216 0x1fbe1d8883a8da3 0x23ca0f9c2c503e5) (w 0xb243c5483b859a 0x19c616486708f17 0x1eba161c2c30db1 0x10ec42744f389e6))))) (q (q (q (q (w 0x9fe164827e8db3 0xb5a229c4e108a5 0xb2445a42d789e2 0x19ae162866a8f5f) (w 0x1b32219c4eb0865 0xb2444646cd859a 0x7ce27681f2909f 0xb0a3cac2c90f29)) (q (w 0x138c2ce42c389da 0xb1e16384f28b3b 0x174a168c2d10db1 0x1e72279c5bd02ae) (w 0x7dc2e446d9821a 0x223cec19911fa 0x104045487b902e 0x22d6088863c911b))) (q (q (w 0xef621283bd0891 0x1132479c2a91019 0xf943f248f78f06 0x22340a048fd8892) (w 0x1cbc269488d828a 0x72c244472f8892 0x113444d80ee8397 0x1aae15c86aa8913)) (q (w 0x242e31d81f70b8d 0xb9a441c88303c9 0x59c3824919840a 0x10ac15e872e8e0b) (w 0x18f432f86388e5f 0x241c48485e88cbf 0x24760ab85be9237 0x247e30081590ba5)))) (q (q (q (w 0x248630188f10c3d 0x1fc2491c91d0ba9 0x6bc40c47f1865e 0x249621083fc9033) (w 0x54e30b81530be1 0x10c616285850861 0x217c38f81c30da1 0xbac1a3875a8b0b)) (q (w 0x1c8a42fc59f06ba 0x8ea391c5070a92 0x8fc40a423b899a 0xc3418880ea902b) (w 0xc461ac8338861b 0x249e0ad81590b6d 0x187a407c079101d 0x1e3e3c785ed0876))) (q (q (w 0x10ee2f8843b0c45 0x10e631684390be1 0x24a631684370c45 0x212a495c4370b85) (w 0xd823a3c747086e 0xf34200484b808a 0x24b60b38896879b 0x24be30184370c09)) (q (w 0x10de31884370c51 0x1702314c3a30e69 0xd2c3e246319256 0x1df239ac4490ebe) (w 0x95c3d747a58f4a 0x151432647c5817a 0xfe41e1835c9257 0x1934222843b1256))))))) (q (q (q (q (q (q (w 0x11243af864c8787 0x10ec1e183f986e6 0xca43af43c38c9a 0x10ee225864c8653) (w 0x1e3c1fcc64d07f2 0xf0e21c87670786 0x1ee221cc1170a51 0x22ac21d478f81aa)) (q (w 0x89433a443b8c9a 0x10ee21d88b88f73 0x217a45cc0ad0281 0x3541e843c7878e) (w 0xf42495c3c305fa 0x4543eb493185f6 0x10e621c83c28faf 0x1a44074818b0125))) (q (q (w 0x110c1e180cf0d1a 0xf42049c43b0c9a 0x193422183c31172 0x1a7c32644438876) (w 0x22e637883c28d23 0x1ed2499c4490c99 0x10ec326837906e6 0x10ac22447b59252)) (q (w 0x24de0d58812926b 0x1d9c22483c50f49 0x1d9e3da843b0c9a 0xfe421d869b0c99) (w 0x18c21fcc7b50ece 0x1d1c2a58155119a 0x10ec32684dd0532 0x99449784370806)))) (q (q (q (w 0xe242c48798886f 0xfe421b86170f52 0x105c21d83490c9a 0x1c321fac3f50c9a) (w 0x2f40a0846901e2 0x166c29d85050f5e 0x24cc1e983db097e 0x193426d82650e8e)) (q (w 0xfd41fc843b0786 0x1f4221bc92f0ee2 0x10dc1e18933078a 0x1e8c27b43f587ea) (w 0x11a638d8142886f 0x6c400444bf8e2a 0x34c1fc87dd0522 0x10e40a08143003a))) (q (q (w 0xfd449483c3022e 0xccc3778144822f 0xecc373892b06b2 0xfe41e184490caa) (w 0x1d7c21d864d06fa 0x45c326843b06e6 0x24a1d9c691022f 0xf0c0678141023a)) (q (w 0x1e62049c1170766 0xd2c232411788ee 0x193439a843a8767 0x12fc45c43f58126) (w 0xfd4350830b0886 0x24c21d83c30c9a 0xf0e283809387f2 0xfd627484e10c85))))) (q (q (q (q (w 0x170a19bc345066d 0x24c478851d00c2 0x17ba1fcc0931242 0x10e648785db1176) (w 0x1ea221dc2c90fd1 0x5542e244438d2e 0x15ca26dc9270bb6 0xd2433344dd8692)) (q (w 0x141e0e181b28693 0x24620adc15b0b8d 0x23942f7454b84e2 0xe2c22645738c56) (w 0x17ac0a785c08717 0x13b430d459b8c22 0x2cc3fd44e989d2 0x171623b83148b83))) (q (q (w 0x18c62f5836b0be9 0x190e26d89230c29 0x1872326c8c10871 0x22fa333c4e109da) (w 0x41400442c5858a 0x40434546918212 0x1c361f0844c8ddf 0x217238dc1ab0011)) (q (w 0x1cd616c81ed0526 0xb723a3c06303ad 0x11dc3e147358e6a 0x15be049856e8ecf) (w 0x4ea09bc093026d 0x24c220413b8126 0x10f6049843c8883 0x4f209cc0930271)))) (q (q (q (w 0x24c1f8413d8126 0xfb604983ec87e3 0xfca21fc093087d 0x24c25d43f38126) (w 0xd4e04983528977 0xd421aac09306a9 0x24c28e43518126 0x196e049865a8a3b)) (q (w 0x1e32088c0930221 0x24c32c47718126 0x148e04985228cb3 0x1e122d7c0930b5d) (w 0x24c2d947858126 0x137e04984de8b67 0x1e9a3c5c0930f15 0x24c29b478d8126))) (q (q (w 0xb0604982c08a6f 0x1692248c0930921 0x24c2d145a58126 0x1e2604987888b47) (w 0x1d12161c0930585 0x24c28147458126 0x1676049859c8a07 0x88a2d4c0930b51)) (q (w 0x24c13f42238126 0x1e8e04988ec84ff 0x20ea1b6c09306d9 0x24c3bf47a58126) (w 0x125604984948eff 0x245a3d3c0931169 0x24c21847b58126 0x1976049865c8863)))))) (q (q (q (q (q (w 0x1c8a3e8c09311e1 0x10640f340938126 0x18409d441983ca 0x1fa61a7844c8e47) (w 0x1fee1b38407087d 0x2761d6809d0aa5 0x4c2093c1270135 0x19a42914095812a)) (q (w 0x233a09ec13d0263 0x112a1d6c6770ebe 0x474073483b8f52 0xb5a08ec3e10892) (w 0x148c1e1854f0b42 0xb5e27382c90532 0x1e2a45ac1ad02f9 0xd0c18848b98332))) (q (q (w 0xb340fb86488623 0x1926475886a83ef 0xf42435c1490ba9 0x11ec42440ad815a) (w 0x3ec341447b88ce 0x90612084d28d07 0x1b4a19cc3450671 0x1d7c2ad484990c6)) (q (w 0x22fe21384809177 0x13a42ad86671176 0x1a5e34b88de9177 0x199c45d84e90ab6) (w 0xd4c28c87a089d3 0x156e1e187e28a33 0x1822333c05f0271 0xd0c3cc46718ce2)))) (q (q (q (w 0x6b439a446588ca 0x7e00f80888fc7 0x1e1245dc2610c21 0xe0424f458f8b1e) (w 0x217443c82e6919b 0x148a43cc1ad041a 0x1da426f47ab8f56 0x233e44a80a08ed3)) (q (w 0x237e44f87a911f9 0x262472c4090879 0xaa4147409980b2 0xa9c100885c91d7) (w 0xf0c2d648ed8346 0x8ba2d6c47109c6 0xdc421f48f1815e 0x243e1f3838a887f))) (q (q (w 0x124a48bc8db0d42 0x10fe1b8843f10aa 0x1fe242ac27105c1 0x24660d18833047e) (w 0x16c624e85b10da9 0x126c0f684510ca1 0xc943b44651893e 0x16c647485b08ed3)) (q (w 0x1d22189c3130899 0x1e7442248e98ebe 0x14623cec1d903b6 0x61447c451980c2) (w 0x4e247cc2e505c6 0x22fc3af49218262 0x11dc39c46978d2e 0x169625685a49247))))) (q (q (q (q (w 0x1462493c3890ea1 0x18fc3138743064a 0x210c3fc45198b96 0x13a433687848c7f) (w 0x24ae13086009253 0x148a483c9070c29 0x120c36447938f26 0x8a43c5448382be)) (q (w 0x1e2e13285b68d93 0xa7413e829509f5 0x23142904135826a 0x89c09a878d0ee2) (w 0xb4c27485230a0a 0x148619788e0826b 0x22ba433c16310cd 0x1bdc47c48e18842))) (q (q (w 0x404159828f0b56 0x24ce215844a925f 0x1d4a49cc5c50ecd 0xc6e07280e90636) (w 0x11f2188c0450621 0xd3a1f2c3e507ce 0x80c0b2434f8c8a 0x19b42dd874688fb)) (q (w 0x17bc0a589068cdb 0x17ba3a3c91b0bb6 0x188431a4753911e 0x6b423346218e86) (w 0x23e098808e8c6b 0x137c280865f0c75 0x4cc43e813c8263 0x9419e8008827b)))) (q (q (q (w 0x21c3ba868e867b 0x17962f288708cbf 0x191c1af85550f85 0x1cfc1a387408aab) (w 0x8fc14685550092 0x6b441981e90d66 0xd82024c2ab11da 0x2054117423f80f2)) (q (w 0x1a3e473886c8aab 0x215220ec41d0901 0xacc3ed4481842a 0x1d0617787e68e7f) (w 0x10ea0d4c1a910a5 0x13c4162443b89ce 0x139627288e4858b 0x15ba273c2c90fa1))) (q (q (w 0xbac1a444f189d6 0x138e27187b48693 0x24622b7c4ed0ca1 0x13b40494651835a) (w 0x4c627581308127 0xb6e16984e905b5 0x1972276c4e10b49 0x6b423d44ef89de)) (q (w 0x1696081814088f7 0x23e232ec1ed11a9 0xf405d4743904a 0xb9425c87fe8177) (w 0x1a9635282bb0846 0x5923bac91f0c0d 0x22c40f347b5902a 0x127c47d849a8fa3))))))))) (q (q (q (q (q (q (q (q (w 0x1196426847908ca 0x196223cc0c30bb1 0x3ec301449b84ca 0x216224fc5eb0c3e) (w 0x1c04441a7834e 0x1d3417045eb800a 0x119408b465989aa 0x10ee130843a88cb)) (q (w 0x7aa23ec20908f9 0x209421c46498c92 0x1f6e19886e08e9b 0x51432f87f70de5) (w 0x50c32f833d010e 0x1ff2043c087028a 0x183219ec3b90c8a 0x5c0a2436b86d6))) (q (q (w 0x212c38440cd819a 0x24d21dcc2f706ea 0x1ddc3ae464587a6 0x134232fc42b126a) (w 0x71c0e481630972 0xd4a0e4c82b0846 0x90c0734325864a 0x1e6c39d44b981da)) (q (w 0x13fc28a853f0f5e 0xaf43b545158a2e 0x184c0a785c28a7f 0x16fc2dd836e8b87) (w 0x914120436f8c36 0x16ee182809c8483 0x45a379c90f0ea1 0x50208bc4770f82)))) (q (q (q (w 0x16434647178e2e 0x1e24437827e8ebb 0x172c0a785f48f13 0x237c435479b8c36) (w 0x237c2db47c18b7e 0x1f063e0814b029e 0x18f23f3c0ff0d15 0xec407347f788e2)) (q (w 0x117418c86868763 0x170c2f6431988b6 0x54e0a9863288b7 0x20021d8c3b70761) (w 0x1fc49b43338666 0x5843ac43b78006 0x72e0e584668b87 0x17b622588d90891))) (q (q (w 0x12462fb84910be9 0x6b4390820d0fa1 0x1f4641381648eb3 0x5923fec15f10b5) (w 0xb9c3518475031a 0x174462418d8b62 0x176164813b026e 0x11d63de89270ec5)) (q (w 0x197c1de805309b1 0x10ac2258677070a 0x99e13388dc877b 0x6b40e588b11159) (w 0x61e0c382e68397 0x1f2a26cc2430251 0xa4c3d6465f8552 0x1eb629087f08cef))))) (q (q (q (q (w 0x204a3f4c7e90895 0x1ee03d81af0006 0x1d8a392c23b0e49 0xc543e1437986f2) (w 0x1fc60d188668f87 0xd8e1b1804b0b2d 0x11b20f1c19103c5 0x151c25048018322)) (q (w 0x110e1a784428a8f 0x1e343d582790ee1 0x1062415c2d309d2 0x5243914497892e) (w 0x2ee05d81429097 0x163a2d6c4ad0b59 0x8a42d1849507d6 0x121c13d43eb895a))) (q (q (w 0x8a429d85050eca 0x101420386b4890f 0x214e3758008880b 0x205e40b885b8f1e) (w 0x14a608082b30a51 0x136c2ed88171211 0x19f6210867c90d7 0x8a4111c1990445)) (q (w 0x91410a857090db 0x26210ac2e305ca 0x75c0048493005a 0x414237842d023e) (w 0x238c3a587e10322 0x178443181ed0dee 0x14fc10a85d11066 0x230c3e582e305ca)))) (q (q (q (w 0x176c27584390c9a 0x10fa016c2cf0266 0x1daa04cc5870ad6 0x110208fc2e5043a) (w 0x6c01a421589d6 0x6e1e880eb061a 0xd7a075c2e509d1 0x10541fe430d8aae)) (q (w 0x1106270863c887f 0x11021afc37d06bd 0x145409b44418d2e 0x110622086c68927) (w 0x13a415d82b702c9 0x59412282e28577 0x1cba275c4e909c3 0x110436584e902c2))) (q (q (w 0x13ac12286a48a2b 0x1ffc36584e905c6 0x145415d84e905ca 0x91622083f50882) (w 0x1d8c1be84990f31 0xfd43de834908ea 0x110627486a3048a 0x11d627482b701d5)) (q (w 0x1a841c183130f91 0x11dc124880b082a 0x110427482b7048a 0x108c4518762856f) (w 0x11d40e68163084e 0x1de43af43138882 0x87418984278892 0x110423a81cd056e)))))) (q (q (q (q (q (w 0x13a410c88c8843b 0x5940e482e0856f 0x13a410e82750576 0x59410988508393) (w 0x13a410e81c907ea 0x110c3de41c9848a 0x7241fa82170427 0x14fc274421d89d2)) (q (w 0x7260e48161043a 0xfd410ec42b0d3d 0x1a8c0b242bb8392 0x13a447b84c90932) (w 0x85c40f43138f06 0x3bc00c84888883 0x13a40b2826f01d2 0x1e0c17882b70782))) (q (q (w 0x227c220831311fa 0x11743a0872b09d2 0xaec2208245113e 0x6636384e90392) (w 0x642fd88d30d95 0x81427041c989d2 0x642fd80eb0402 0x10ac26940eb89d2)) (q (w 0x13a415e81c901d6 0x834109889081d7 0x642fd80eb07ea 0x45435b401989d2) (w 0x18642d6861a81d7 0x1b449041c98c3a 0x21ac2ea42138032 0x16e40a585b6848b)))) (q (q (q (w 0x5540a785ce8297 0x107c488414b8296 0x74c3c942b78662 0x6416686c90452) (w 0x126c399865a8577 0xb72166c01907b2 0x6421e42dd8032 0xfd600c84c08627)) (q (w 0x131221ec0190979 0x6426344438032 0xb6600c82d888bb 0x12ba23ac0190a39) (w 0x6432d44898032 0x12be00c87708933 0xf0a1f7c01907dd 0x6429143c38032))) (q (q (w 0x130600c85ae897b 0x16ca262c0190f09 0x6426f44c78032 0x138600c878c89bf) (w 0x16a2274c0190a6d 0x6416844eb8032 0x9fe00c827e85a3 0xdb228ac0190f45)) (q (w 0x6424a436d8032 0x10c600c8430892b 0x1cd2273c01909cd 0x641fc451d8032) (w 0x148e00c87fa87f3 0x1b2229bc0190ab5 0x643b4455b8032 0x16a600c87e28ae3))))) (q (q (q (q (w 0x163a09ec0190279 0x643d5458f8032 0x16be00c88b88b5b 0x23a24dc0190935) (w 0x6432c408f8032 0x174600c87888b67 0xfaa133c01904cd 0x6411143eb8032)) (q (w 0x176e00c886c8447 0x16fa00cc0190131 0x1bcc46d409984c2 0x1966031879c8c37) (w 0xe920acc1591239 0x8340c6465b8fde 0x15c62b8862c831b 0x180a34bc78f10f5))) (q (q (w 0x1a96306860709de 0x16ba363c229095d 0xd3405045af8452 0xf0418d434d85e2) (w 0x61404d431b85de 0x10a41bc409b84e6 0x11220c2c7ed0f52 0xd2c26a43798e7a)) (q (w 0x120a1a5c2b31266 0x3c424a41c7838e 0x71e0e386d08783 0x98421e854d05b1) (w 0x140420185b28907 0x93a280c4df0a06 0x19ca0b6c25102da 0x1a14171454d8e9a)))) (q (q (q (w 0x1b262a581648b67 0x18ca15dc2bb0279 0x177a365c42b029a 0x1e542ad83211002) (w 0x174c11480fb0f2e 0x14142c38565005a 0x12f41e184c70a66 0x108420186cb0bb2)) (q (w 0xb3c15e864d0bf6 0xb6099842b0e8e 0x562167c4f30c0d 0x1d1c1228615102e) (w 0x161431c41598856 0x13ce2fd811f0b5e 0x21cc0ef881b1085 0x13ce3b584f3041a))) (q (q (w 0x90c02b80f10251 0xaf43b586cf09e6 0x10ac49782cf0e22 0x1bac15e82e5085e) (w 0x15e40b85ab0842 0x1dec01e84d90175 0x1bac2d5805701fe 0xb601685f1057a)) (q (w 0x216c09f80bd095d 0x1dd4164825f0452 0x9140ac84db0a52 0xb6215802d0e8e) (w 0x4b411e80a3045d 0x100c1b64057851a 0x2ee13082d88147 0x4b633980710011))))))) (q (q (q (q (q (q (w 0x17d424883710bdd 0x11d209fc5f30b72 0x171c319815100be 0x17242ed85cc82b3) (w 0x742cb42438b7a 0xe7c32a8360848b 0x1d3c267840c84bf 0xdb62818632859f)) (q (w 0x244a167c371059d 0x5642f8440d8b6a 0xaa43a1828e82b3 0x10be001810901ae) (w 0x12462f280bd02b1 0x124406a86af0011 0x3543e380088923 0x240128244899f))) (q (q (w 0x1824114827a804b 0x12c1cc812f0526 0x204c41b8191007e 0x94001807f085e) (w 0x141424885fb099e 0x2452012c5e5097a 0x82c44b80970302 0x940d28685007e)) (q (w 0x6140018813035e 0x1a1448a402580fe 0xfe361820d0a96 0xfc32382b70049) (w 0xc03f88130096 0x10d431e4025879e 0x18cc31686090b8e 0x3ec15d403f8be2)))) (q (q (q (w 0x12e2f8862d0c12 0x56404bc8210819 0x942fd8185017a 0x9600185e501ae) (w 0x61a0acc18701dd 0x61e00180d701c6 0x2274094804f0fa1 0xc06b80e3030e)) (q (w 0x3bc37a868481c7 0xf2400180d701c6 0xcdc265804a81c7 0x19c429984bc81df) (w 0xcd447581298bf6 0x4bc031804d01de 0x84448185fb011a 0x7b4100804f0382))) (q (q (w 0x2414094404f85be 0xffa077c9030006 0xf3418f41878246 0x4bc20b841f072a) (w 0x8bc36c80ef030e 0x62424081ed01be 0xb7c05b8165040a 0xa3c02540ef81c2)) (q (w 0x12f429981d70322 0xd54311404b817a 0x12a097c4c70aba 0x240c2fd806301de) (w 0x13c0b28481040a 0x9405e82df03da 0x38c05b80e10792 0x4ba025c00301ae))))) (q (q (q (q (w 0x13e0c4831f05e6 0x171c31d81cf03ed 0x220432c8671027e 0x195c25e853300c6) (w 0x13c0c78451007e 0xaf400180bd02ea 0x195c2fd8063113a 0x112431083950552)) (q (w 0xcb40da804c809f 0x13c178803f1102 0x2f404684490c42 0x152c15482b9057a) (w 0x37c07083c9004a 0x227400180d70172 0x38c0258121024a 0x35c025889d1042))) (q (q (w 0x1a140ac403f8006 0x12e15c889d0236 0x17ec031813d0be1 0x9c424082df040a) (w 0x8a42f3404d81e2 0x2f412b813d095e 0x12c07882e30cae 0x35c1e4803f0212)) (q (w 0x8042d9404f8006 0x18c027408d83ce 0x94025808d0bf6 0xf2401f8041008e) (w 0x134206800301ae 0x941e4803f0096 0x9605e800301ae 0x1a1201fc89d05c5)))) (q (q (q (w 0xfe220803f0d86 0x9600180d7004a 0xbbc17587a90fc9 0xb94155818c808f) (w 0x16ec06e404b841a 0x1b22026c34101b6 0x17ca027c6ab104a 0x22a42fb859d0396)) (q (w 0x62031c5e70bea 0x16e4031854d0786 0x8042fa866102ca 0x7b410682050416) (w 0x662f785e71152 0x2ec0f682931271 0x120a031c26105ba 0x1144149842d105a))) (q (q (w 0x11dc24e89390b8a 0xb7432e813a811b 0xe4a06bc54f0cd2 0x1a741a5844b11be) (w 0x37e2158777122e 0x19e03380f90271 0x3860fe814f0a6d 0x198c19783b30041)) (q (w 0xbc41cf86ac81c7 0x162c403816481df 0x52a08dc1ad116a 0x1d2090c747075a) (w 0xb2424940758702 0x4be0af81a6824b 0x17542df81490bd1 0x15b4221413f8296)))))) (q (q (q (q (q (w 0x17320a5c40909ca 0x5340a48637075a 0x1e9431d41598bee 0x40e081867e82bf) (w 0x9220bac39b0035 0x6c438f4117822e 0x6262318738830f 0xda4033829d0809)) (q (w 0x131c3a284990a36 0x45c232418d8bca 0x63e10484a0822f 0x179412886a9026d) (w 0x17040c580e8834b 0x115a059c0b307c2 0xf9c3d4418b8afe 0x6be2f283c2834f))) (q (q (w 0x17b20dac5e50931 0x1d8a0d3c379034e 0x2cc01a82eb062e 0x23441f080cb0b82) (w 0x14543134035800a 0x22ac22583730383 0x8462f281490ebe 0x211c10883790381)) (q (w 0xd42f085cb0292 0xeb42f286eb0bea 0x7062f281d8806b 0x76a0ebc5e503ad) (w 0x179416e41d98bca 0x8462f282da83b7 0x4ea09bc5e5026d 0x179409c413b8bca)))) (q (q (q (w 0x9162f282508273 0xb62128c5e504a5 0x179425d42538bca 0x93e2f2824e856f) (w 0x11d212ac5e504a9 0x179408842b98bca 0xaee2f284ae8223 0x1302164c5e50979)) (q (w 0x179426242d98bca 0xb762f284c685b7 0x138216fc5e509bd 0x17943d042eb8bca) (w 0x9a62f2826885df 0x752179c5e50a05 0x17942d141d58bca 0xcb62f284ea863f))) (q (q (w 0x138a19ac5e50f4d 0x179427743378bca 0x24e2f280928683 0xfe21a5c5e50a39) (w 0x179439143558bca 0xe562f2853686e7 0x14621ccc5e50add 0x179409a43b38bca)) (q (w 0xf0e2f284ec826b 0x163a1e4c5e50b51 0x179409843cd8bca 0xf9e2f285ac8263) (w 0x23a1fcc5e50935 0x1794333408f8bca 0xfae2f283ea880b 0x20aa109c5e50425))))) (q (q (q (q (w 0x1794425440d8bca 0x7262f281c8885f 0x2ea166c5e50599 0x179409440bb8bca) (w 0x10d62f286c68253 0x14021b6c5e506d9 0x179435244658bca 0x12062f2857088eb)) (q (w 0x18a0b6c5e502d9 0x179404640638bca 0x35e2f280d6811b 0x382033c5e500cd) (w 0x1c01240e18bca 0x11ee434847a804b 0xd52241c2ab0ca1 0x148441b435584ee))) (q (q (w 0xcc400183b70dc2 0x10ec305407f80fe 0x16e2248c6410c32 0x198448042438486) (w 0x5442fa85f31166 0x107c1dc82430c66 0x1eb40d7858707fe 0x10e433e883f0256)) (q (w 0x17ec0038003025a 0xf4021807100fe 0x1c619887db00fa 0xfec225839f0ca9) (w 0x1c61988071082e 0x149c3a8869b0ead 0xd941b6407d8662 0xcc41ff840306ba)))) (q (q (q (w 0x10041e5807100fa 0x22038c10b0662 0x154a038c0710d72 0x1f612284890456) (w 0x1fe2fd80810bfd 0xe54150826b09f5 0x6bc2a48269065a 0x34203809c8257)) (q (w 0x36c1898215060a 0x14e4287869501ba 0x1dfc12281a5006e 0x13201bc0c3029a) (w 0xc4c10a800d01f2 0x1a5406e81370cf2 0x30c0a6850f0a36 0x101c25183ee801b))) (q (q (w 0x142c27a82e901f2 0x27c1d780b10a12 0x37406d8309001e 0x1f2007c233029a) (w 0x3e400984070606 0x4dc33c8313042a 0x143428885130aea 0x1bf41fa8251001e)) (q (w 0xdc00685990a72 0x361ec814d0186 0x1c5a007c1510b8d 0x14f405d401390ae) (w 0x59c12740378e76 0x64417081e504ae 0x150439d82810526 0x183a026c2290a72)))))))) (q (q (q (q (q (q (q (w 0x1f620184090492 0xbca04ec4030125 0x15741b38353067e 0x3ec300409f85ba) (w 0xf5435a40b18c26 0x146c033829d031a 0x5e40ff406785ba 0xb0c33a8295052e)) (q (w 0xac25c40db8176 0x1cc41fc40dd81a2 0x4440ac8693005a 0x224c132814d05a6) (w 0x90429f40f9829a 0xb601685ab025b 0x1a5c39483d907f1 0x3e40ab86eb005a))) (q (q (w 0x125433b82ba805b 0x2f409e40f98452 0xb601685dc827b 0x1bac35786f10e25) (w 0x5460168632829b 0x55e0c981970df1 0x2820acc78b0575 0x4a2050c3db1156)) (q (w 0x10941c1846d1216 0x7340508449089a 0x10c02c8151102e 0x3fc0a18045007a) (w 0xcf410b8318808b 0x1a1c3de87e907be 0x12cc229412986fa 0x183c0c6c60d096a)))) (q (q (q (w 0x1c3c02c81c10ba2 0x161c17381ed0012 0x6961648533035e 0x9fc0c98197044d) (w 0x856164850504fa 0x85430788450319 0x9d40bb80090016 0x47c14983f9034a)) (q (w 0xad40d78587039a 0xd3408f80f1057a 0x22ac41d804706ca 0xf4c1ed83df0ebe) (w 0xf42005c6eb039a 0x105c1d2830b0de2 0x112422684250f52 0x177402286eb0016))) (q (q (w 0x47a005c81702a2 0x205c00581cd0552 0x8841548288808b 0x50c05e80430576) (w 0xc3588113111a 0x50a001c265039a 0x73408088390116 0x177402280030252)) (q (w 0xe0a8800b102e 0x1f1c005c6eb0bf1 0xc023c5fb008b 0x17740a485c68007) (w 0xc045c5f1075a 0x22001c02d0c66 0x196c1e880d1004a 0x1ea418583170b82))))) (q (q (q (q (w 0x105c226818511be 0xc012c3e10892 0xa016c00311a2 0x9c444e4097812e) (w 0x42c08380088293 0xf8c068802e82a3 0x18cc00785f0805f 0x242007c02d012e)) (q (w 0x3a407283e3019a 0x1a3435182e3048e 0x9bc0b0800f019e 0x3f4004402d8006) (w 0x3c345868d0082 0x141c47c40918006 0xb9c0a482e4812f 0x25c40d867103da))) (q (q (w 0x1a2c02080590dde 0x2042fd80cf0106 0x14c416f40418d1a 0xb404886e90082) (w 0xe92001c003001e 0x56c30b400f8762 0x1cc08e86330006 0x51406a8141002e)) (q (w 0x5542e3401781aa 0x1cc016c5dd0c2e 0x3540a280170006 0x59417d86ec802f) (w 0x10602a805305e2 0xac06e809b01d9 0x19ca029c0d10006 0x5c0018053089a)))) (q (q (q (w 0x156226874680a7 0x14e00b800300a6 0x15600b800300a9 0x111c3d48123005d) (w 0x39c05c8040805f 0x19cc01580dd01da 0x14c02a80d1005e 0x54a017c0170006)) (q (w 0x5c001804187c2 0xeb409f402f805e 0xc017874700a7 0xf843df402f802e) (w 0x5c001813f0ce6 0x1d1a017c02f062e 0xbc0158055875a 0x22a017c0170006))) (q (q (w 0xe944984073802e 0x2e422484170f52 0xf8406880e7000a 0x5c0a9802f00e6) (w 0xc0a940178006 0x1ce00b8008805f 0xbc039810b0cfd 0x22e08383fc8107)) (q (w 0xbc04183a3082e 0x24637885a48107 0x1ce04186bd00e5 0x1cc374806f0c85) (w 0x1be04181030006 0x1bc400b86990281 0xc32187e700e7 0x5543004083902e)))))) (q (q (q (q (q (w 0xa6418f409b8b7a 0x26c20181550b9a 0x144050409b8006 0x111c00483e101fe) (w 0x1d8c00b84290dd6 0x1a2c3de88ce80a3 0x2e404d86168173 0xf42ee80a1126a)) (q (w 0x3fc357877b0d16 0x20c028800300e6 0xf41d68082807b 0x14601a8008807b) (w 0x32c2e080b31135 0xe4a039c3e1002e 0xf42041c3e10ee6 0x20c1858317001e))) (q (q (w 0xb5421a400f87c2 0x3ec00780bd092a 0x1bc22d814f0b7a 0xeb409f807311be) (w 0xb22007c003007a 0xb5c2fb40838a9e 0xe4c201842b0602 0x3c2f387730892)) (q (w 0x4fc46f879b07c2 0x3e001803d075a 0xe94185813d07a1 0x18444a87730726) (w 0x3c2f480b10b7e 0x1cc46f83e100de 0xf41d6859b027e 0x3e01e802f0006)))) (q (q (q (w 0x4fa030c03d005d 0x3c030837f034e 0x19ca007c03d0006 0x186001813f0e1a) (w 0x17ea037c00f0899 0x1e42fd409b901e 0xf403781528143 0xf400180410006)) (q (w 0xf4001806100aa 0x83c2fd400f801e 0x112417f80ac807b 0x3c00b86f71196) (w 0x2d425c80e90066 0xf8400b80090196 0xc6c1c24033805e 0x113413980090196))) (q (q (w 0xf8400b80030892 0xe12019c033005e 0x113400480cb11ea 0xcc01880170892) (w 0x1132018c02f07c2 0xf84018800900e6 0xc029802f002e 0x3640294031805e)) (q (w 0xba019c003005e 0x14bc1b74041875a 0x6c42fd86190cda 0x166c3ef81910356) (w 0x4242f487c1000e 0x177402080df0c3a 0x3c018802f0066 0x17741f083790006))))) (q (q (q (q (w 0x482019c02f0066 0xcc0178003034e 0x64433685fa8083 0xb243ef867b0a66) (w 0x48408488df075a 0x1c017800f0006 0xbe02080330062 0x1dbc0a080cf0059)) (q (w 0x3c01780030226 0x3c087802e8007 0x10f2001c003002e 0x148c033400f84c6) (w 0x5e0d7856b09ce 0x952016c06b08e5 0xae429d80590e0a 0x68c2fd402f8592))) (q (q (w 0xce04e81b48063 0x17ea020c34b0bf5 0xf242f340538236 0x1861e485fa80ab) (w 0x17ea033c201025d 0x194c315406f90ee 0x27614983c080e7 0x1ff2056c3730b79)) (q (w 0xd0431d40b18406 0x10ec02a40b38c46 0x94c0fe809880ab 0x14940b640998422) (w 0x2e60f385fa816b 0xb7434a8433002d 0x5e40ce8134802f 0x156c3b280c7052e)))) (q (q (q (w 0x139c04780370586 0x180c24f86251176 0xb2429d81330c22 0x24ac088860e806f) (w 0x33614e84fa8197 0x3460fe8371056d 0x20ba06ac42b1039 0x17141788725076a)) (q (w 0x68206cc41d1272 0xbd41a840dd8a5a 0x13e4205806b06d2 0xc84254844f0aee) (w 0x100c1fe83ff0736 0x7ec05a406b88be 0x2d605d8297052a 0xb615c802d05d5))) (q (q (w 0xb406380c50001 0xb624086228003 0x18b206fc08300c5 0xdc30f4017802e) (w 0x15cc17780da806f 0x8a401b801700e6 0x146c0d785490c12 0x4cc16c84ff05ba)) (q (w 0xde14980ba802f 0xe6c25384ab09a6 0x16440d785490efa 0x1824114842105b2) (w 0x122c06f8017083a 0x2dc0ba83ec802f 0x5943dd807d11c6 0x34104820f0ba6))))))) (q (q (q (q (q (q (w 0x18c2a48563011a 0x21fc30286071256 0xeec19085850666 0x1a0419787b108ee) (w 0xd5c3ad400d802e 0xe6c49183d105da 0x1e5c1f980bd0806 0x150428d8565026e)) (q (w 0x1c7c0c880fb0502 0x1ec423b83bb0642 0x3431682290d02 0x3600b8681065e) (w 0x17ea031c70901dd 0x1e542ad805903c6 0x141411480fb011e 0x59c31c862d0592))) (q (q (w 0xb0c27f81ed0cea 0x1824006822905b2 0x11840ce86f880e7 0x31423780630642) (w 0x540bc87c30c72 0xa4c14a8297081a 0x2ec130867503da 0x13fc2c082290586)) (q (w 0x6bc16c89290a92 0x18240398133083a 0x156a006c017001a 0x5e446e81391132) (w 0xa5414b8167002a 0x2ec33a81ed081a 0x57c2fd82c304c2 0x6bc2a4800d0452)))) (q (q (q (w 0xb6427f82dd0a36 0x1e9405a400d8c12 0x18ec11482c304c2 0xb6427f81af0a92) (w 0x10ec31e40158c12 0x5e0d785490c12 0x9841f3400d801a 0x1ce46f85dc80c7)) (q (w 0x99c27c805b0271 0x7fc02e80c1017e 0x1eba02dc15d09f6 0x9b4039405d908e) (w 0x13fc02e4073801a 0x3403988df05b2 0x9b42ee405d8c12 0x1cc1f2893480e7))) (q (q (w 0x2361d685c680fb 0x1914049408f81c2 0x1ca03ec07d0856 0x1f40064073843a) (w 0x172c0fc805a80fb 0x16e2f083bd0bfa 0x16c07083bd0b8d 0xb7428d81af0a92)) (q (w 0xe5414b82950526 0x1f405d821d00e6 0x152402e800d0c12 0x177202dc63d035e) (w 0xc7c13684030d3e 0x34304829907ce 0x7a42fd400d80b6 0x1760f585fa80b7))))) (q (q (q (q (w 0x10da006c00d0c2d 0xf0c22e840304f2 0x171a039c0f1095a 0x1f631985dd122e) (w 0xd7a049c91711dd 0x2d61be830f0aae 0x1a427a88050255 0x6bc2a4826900ca)) (q (w 0x2de02c813880cb 0x18ba006c0030019 0x27c20740bf8766 0x7ec0ed409f8ace) (w 0x36e1b586028183 0xffa060c25d0181 0xb0431e40e18dce 0x27e1d5809e81cb))) (q (q (w 0x39e224838b0ea1 0x3a617580f10cfd 0xf32076c1c31105 0x88c31e40ef8956) (w 0x10843f540fd8452 0x171c15f848481ff 0x1a9c0fb842101fe 0x6642d780f10c76)) (q (w 0x18e407e82c90a66 0xb2c036809e8207 0x18ec31180010166 0x40c2d780f70c66) (w 0x3f426184e90ad6 0x18b2000c3e90c72 0xc00082290f2a 0x631c82c90a0a)))) (q (q (q (w 0x108407f88bd07fd 0x600085fa813f 0x168431e847100e5 0x1ce16c8591035e) (w 0x12a425283a90739 0x18e4039863a8167 0x115400740738b2a 0x18f414d84fb095a)) (q (w 0x6f40ce84f50c76 0x6bc2c984950ab6 0x10242568336801f 0x3f6316863d0c76) (w 0xbac06280c7001d 0x1212007c63900e6 0x3fc1ff83470d56 0x1ce2ca80f10842))) (q (q (w 0x3fe061804f0bb9 0x4007807305d6 0x1ac16540018006 0x8a4070832f0c46) (w 0x18ec07980f701e2 0xb742ae81af0ad6 0x3e31e82d90b22 0x2494269839b01dd)) (q (w 0x8a400782bd0842 0x4319859501e2 0xe40de80dc801f 0x4424a855b018a) (w 0xbac035c51b0272 0x40e6845f05ba 0xb44311400f801e 0x158422780b280e7)))))) (q (q (q (q (q (w 0x3cc059c4730af2 0x31c1f4859108be 0x8a400087ad00e6 0x37600785fb05b2) (w 0x1d9411a86cd09f5 0x374109862281c3 0x3c2fd80010f5a 0x8d436681568003)) (q (w 0x31406381d30eca 0xbac09c84950ab6 0x17ec11480010b2a 0xb6427f82dd0a36) (w 0x952000c003001e 0x13fc07f802f125a 0x4114820d05b2 0xbe0278478801f))) (q (q (w 0x13e1c080790a8d 0x18b4111809f0c79 0x16bc11480f101f6 0x17ec16d85810332) (w 0xffa007c639001e 0x7940dc86850146 0x1e612b876502ce 0x6440f3801f03c9)) (q (w 0x1e435f829304f6 0x206406c870b0722 0xbc114820d0656 0x3c03380010266) (w 0x6bc2b580fb01e2 0xb2428282d909fe 0xae40e28254803f 0x1f52017c2d909fe)))) (q (q (q (w 0x2304149848704ae 0x8a4017801f041a 0x7e1648001041a 0x117c092806b0099) (w 0x410681cd001e 0x31c0594001803e 0x164407980fb0452 0x1eb4316401f85b2)) (q (w 0x3ec00f85fb00e6 0x74c070401f88be 0x65c0c98139053a 0x156c24a851b09fe) (w 0x17ec11482dd05b2 0xbac0078001003e 0x18cc000800f003e 0x614000c6090006))) (q (q (w 0x211c30d8024801f 0x17ea00fc0010266 0x237c423402f8d7e 0x400f80e8809b) (w 0xeb4000401f8006 0x4cc012884680cf 0x2b424f40018002 0x19c000813706aa)) (q (w 0x146c007801f0266 0x17c4000c00305ba 0x7e20182f2801f 0xa4c0a087c505c5) (w 0x8a42d7884f01e2 0xb8c04e8140804b 0x1d9412a8257017a 0x53400740678452))))) (q (q (q (q (w 0x1a8c0bf816480d7 0x1ce2c2820d05ce 0x1e640c86bd0bf1 0xb2c20187d70121) (w 0xb7434a86230c76 0x276319806b001e 0x173a039c1c700e5 0x164c38186fd007e)) (q (w 0x42f385ef09d2 0x454234403f80e6 0xfe04e803f0122 0x6ca039c07b0015) (w 0x11d2048c09702c6 0x12fc40d4097921a 0x1ce00780730122 0x1ca04ec0911035))) (q (q (w 0xbca01fc06b007e 0x17e2039c6310ea6 0x182401285fb01d6 0x17c416485050a76) (w 0x2a4000803f0c72 0x4035803f0be2 0x25c3ae8324813f 0x25e302860301b6)) (q (w 0x2e000800b0be1 0x1adc05e80f101f1 0x942fd800b0f3e 0x14ec16e855d012e) (w 0x18e42f882c90a0a 0xfc035809f0002 0x20f4173400b8c66 0x3b4172406b841a)))) (q (q (q (w 0x17ec0b3820d00d6 0x3c304802500ce 0xb24282853b0c72 0x1cba005c00b007e) (w 0x10ac096403f91fe 0xfe005803f0b56 0x141429d80250c71 0x119a012c6090592)) (q (w 0xe6c3aa87630b12 0x1e4048863d09ee 0xb642c886090452 0x19e005803f001e) (w 0x3a035c1850015 0x1c543b74045808a 0x18241f5863c80f3 0x33c03c811f0526))) (q (q (w 0x11404e862d0f3e 0xfc033806b001e 0xfe10585fa801f 0x42f88025008d) (w 0xe243d44001801e 0x3e3de83490ec6 0x5c2000c0010016 0x6b42fd400b839a)) (q (w 0x11604285fa804b 0x17ea033c0810bf5 0x8242fd406b83ca 0x20610685fa80f3) (w 0x17ea042c1cd036d 0x8142fd40918356 0x2760f085fa812f 0x17ea04fc1df0bf5)))))))))) (q (q (q (q (q (q (w 0x7742fd40a3840e 0x2b60be85fa8153 0x17ea059c8130bf5 0x19ec2fd40cf9052) (w 0x37635985fa81b7 0x17ea070c8570bf5 0x21742fd40e98ec2 0x3b63db85fa81d7)) (q (w 0x17ea077c8650bf5 0x21d42fd40f38dca 0x1de03b85fa81ef 0x17ea07cc16f0bf5) (w 0x8e42fd40fb8826 0x40e0e6858481ff 0x86a083c1cd0d81 0x10642fd4109839a))) (q (q (w 0x43e40885fa8217 0x17ea089c8030bf5 0x21e42fd411588f6 0x47631a85fa8237) (w 0x17ea08fc8ad0bf5 0x16c42fd412190b2 0x49624185fa8247 0x17ea095c7210bf5)) (q (w 0x19242fd40498092 0x21e04385fa825b 0x17ea097c47d0bf5 0x72c2fd4133876e) (w 0x4f63ac85fa826b 0x17ea09fc71d0bf5 0x125c2fd41458fe2 0x5362a385fa8293)))) (q (q (q (w 0x17ea0a7c71b0bf5 0x1ec2fd40b18162 0x12e02585fa80f7 0x17ea0a9c8830bf5) (w 0x35c2fd40198032 0x5560c785fa81af 0x17ea02ac0550bf5 0x13c2fd40138026)) (q (w 0x55e11f85fa809f 0x17c2000c0030001 0x185a0adc001001a 0xc00a415d8002) (w 0x7b402d401582ba 0x14ec3b2839502ce 0x19c429416f8592 0x9840af807b02de))) (q (q (w 0x56c0ae86090006 0x19c081808680cf 0x27c0a3408782b6 0x1bc42ad80f101b2) (w 0x64403d80010c02 0x1ee08b81030e3e 0x21c03d800301bd 0x572033c15b00ce)) (q (w 0x5e0018067002e 0x1fa033c8170b79 0x1ee130816f0dd6 0x38400980c90011) (w 0x38c37380708027 0xf40274071865e 0x4e3f38012809f 0x1fe114819901c9))))) (q (q (q (q (w 0xa8a009c0131219 0x2f403b85bd03f2 0x59c1278251044a 0x14ec0f681bf02a6) (w 0xb2400182c307ce 0x540ae81c70986 0x342f3892b002e 0x7b40a940778002)) (q (w 0x5c33a82c302ce 0xb2429d815d038e 0xc00a80770452 0x56c40b85c680ef) (w 0x57403b82610862 0x4c30340778006 0x4e03b80010196 0x185c031829900f5))) (q (q (w 0x400685f10026 0x7cc033401380ee 0x185a033c0010c02 0x17c4009806700fe) (w 0x1524000800d0922 0xc00b8077035e 0x400780148003 0xe3c01e87e88003)) (q (w 0x3e14f818a801b 0x4d2009c2770001 0x560008025110a 0x5e000832f00dd) (w 0x119431382ef0b95 0x2a402480190c42 0x221c078809f007e 0xc4092863f0d76)))) (q (q (q (w 0x4c00182ab0c66 0x20c441940198002 0x219c3f980ab007b 0x12600082ab0032) (w 0x1cfc21088150ff1 0x5401880010566 0x118c29a40678002 0x238439f8421124a)) (q (w 0x1be000810d0566 0x19e00080671109 0x11842018321115d 0x18ec31e84710786) (w 0x18e400082df0b06 0xa4c40640778322 0x1dc479800080f7 0x72203fc01500ce))) (q (q (w 0x152403d80878176 0xc00a8077035e 0x56000806700fe 0xa4406d88f10dbd) (w 0x2033c001100e 0xa940004077845a 0x1fe157800080f7 0x2064c2ad0001)) (q (w 0x4640004025804a 0x36608680008197 0x206fc2870001 0xaa400040e18202) (w 0x396082800081c7 0x2080c28b0001 0xa340004103851e 0x4361598000820b)))))) (q (q (q (q (q (w 0x208bc2910001 0x24400040318062 0x46615580008123 0x2092c2a70001) (w 0xac400041478506 0x56e142800082a7 0x20aec6f70001 0x36c00040ab8156)) (q (w 0x5be3ec800081b7 0x20b8c013033d 0x3ac00040e981d2 0x3ce079800081d7) (w 0x207bc0f70001 0x218400040a5814a 0x5e645b800082eb 0xa8a07dc0fb0001))) (q (q (w 0x1e1c00040138026 0x5fe348800082fb 0x2020c0410001 0x21240004107820e) (w 0x63636980008317 0x2087c10f0001 0x45400041138226 0x63e4758000822b)) (q (w 0x208dc11b0001 0x47c000411d823a 0x48e0918000823f 0x20c9c6290001) (w 0x4ac000419788fe 0x6663ef80008257 0x20cec1a90001 0x184000419f90ce)))) (q (q (q (w 0x68632f800080c3 0x20d1c6bb0001 0x4d400041338266 0x4f609e8000826b) (w 0x20a2c1450001 0x53c00041a5900e 0x15e02b8000829f 0x2058c0b10001)) (q (w 0x12c00041a78fea 0x6a639680008097 0x2029c0530001 0x1a240004187830e) (w 0x6ae05681648003 0x107c1bd845902a9 0x2c406481650326 0x6b600a8105029e))) (q (q (w 0xd841fe8365003d 0xc9c17882fd073e 0x7e02282f90dc2 0xffa0d6c015035a) (w 0x59419d80790476 0x244012807f083a 0xbc41a185568363 0x1e409184590a3e)) (q (w 0x1b7c1cf80c902ca 0x4140d88091004a 0x5431981ad0162 0x48e0f682c28193) (w 0x532064c0d90191 0xd3c1e8835b06ae 0x5d404586df025e 0x53c41a80af00ee))))) (q (q (q (q (w 0x51c06f8091002a 0x37c00f80250192 0x18f200fc0150192 0xe6c1e6806f095a) (w 0x94319801f0dbe 0x32406f82210122 0x1be06c8116803f 0x604093841b070d)) (q (w 0x4bc0b2808b00d6 0x6640d285eb015e 0x1bc06c8053021e 0x5c00f80150162) (w 0x42c1ac8154802f 0x4bc0b281ab0802 0x19c0d28117015e 0x5406c80b10332))) (q (q (w 0x560018017003e 0x1fe200bc10d021d 0x1ae0a3801f80ee 0x5c018806f8002) (w 0x9c2cb408b829e 0x37e022813f0193 0x5400b80db0116 0xc400f814e8117)) (q (w 0x4342168056803f 0x36c045809f1142 0x40a00bc015002e 0x5e00b8057821a) (w 0x3cc086801f0209 0x7e00a801701b6 0xc400f80050079 0x36c079810d020a)))) (q (w 0x5e02b8015002e 0x207c32587910669 0x37c0a7807702ca 0x4d408280910062) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16980000922),(1,33),(5,11275657263),(6,132506251829294),(7,37783064406547220304207912),(9,558479892388610088),(10,123160000446510),(11,9335133488363508809774),(12,5801395616848439405684690257166382),(13,534853572365972554773314044048),(15,343044507239979074291403774310081197457454),(16,1058466322915647623),(18,15771983918),(22,981897975713062954),(23,1085473625686343726),(24,11611234350),(25,9334489398843762212896),(26,131956496031856),(27,175934544551968),(30,76473413581726354796544146),(31,106114751537198),(32,11806681854848652394528),(34,113809051148334),(35,1302574),(36,708178175884819263389244309550),(37,132506856202286),(38,132506250895383),(39,132505043869742),(40,1080987614889164912),(41,129202952192046),(42,6490952952744180517953367980638238),(45,96768164479022),(46,93469629595694),(48,11806974588824431476768),(49,4362567712),(50,309504656600051881609282052102),(51,8634062628075571724334),(52,1823983689688825871),(53,76473413581721406524448915),(55,76473413581717558166503571),(56,1135039063265075407),(57,5111761499046967536030421218492446),(58,132505043869831),(59,12148170899),(60,132503030800430),(61,12953559221),(62,139094663561232),(63,16980091061),(64,132504104607790),(65,321),(66,1053936882281431087),(67,96723363809176049905270816),(70,1843216),(71,1013372042927865887),(72,11476754478),(73,1139534413668950073),(74,8117508748120295637137),(75,106114751733806),(76,96721149767475111555203104),(77,1085481321059459118),(78,97317987409966),(79,97318255845422),(80,113809185431598),(81,97318121644078),(82,12617703571),(84,97318256042030),(85,12617859219),(86,93469830922286),(88,16174653486),(89,93468018917422),(90,9298244509317771944078),(91,1288108110657085466),(92,96768432914478),(93,175926223011872),(95,39881586497198852799296118438804840474),(96,1441214007527940128),(100,70730204160208885702017159),(101,14698111123),(102,1918659564041710788618),(103,932341891030196270),(104,15200626076825239683089),(106,139103322103953),(107,1072106246840982281625681518614),(108,1794203),(109,10335903790),(110,106114953125934),(111,70730204160213833235882030),(112,1302683),(113,1581245),(114,1269907),(115,123709756735633),(116,1139542660073562158),(117,103365905563694),(118,792727003308638254),(119,101716235460654),(121,1058465773025050670),(122,1824007878944710662),(123,7121240434258193014830),(124,792726452680319022),(125,103365704048686),(126,1135039062123307105),(127,1085473625216540718),(128,12617924778),(129,12617859226),(130,12617924762),(131,1053940179675463727),(132,7084346955458032042031),(133,128104917188654),(134,2072765),(135,129205233991726),(136,8389328952),(137,129204562903086),(138,129204227358766),(139,11946770586),(140,16980123837),(141,132506923311150),(142,15839617070),(143,129205234171950),(144,96768433127470),(145,11878801440),(146,12953559213),(148,132506252337345),(149,129204428587054),(150,932338592495321134),(151,132503232192558),(152,9298240005712707854384),(153,13892673582),(154,138554573152302),(155,1288047087694594070),(156,1288047087694594062),(157,1288047087694561294),(158,1135036311666802734),(162,16979959854),(164,1085497817961938990),(165,37783211994024354503131168),(167,94018043166766),(168,14698111110),(169,16980091053),(171,936862535235280942),(172,684626311553138704),(173,12684976283),(174,12416622746),(175,131945757794336),(182,11438305414780050325544),(183,139101174317210),(184,1697298636805591089158),(188,139100369076378),(190,1581240),(191,1269894),(194,1843407),(195,139104396075147),(196,9335043409777113260203),(197,12617982122),(198,12617941162),(199,12953403546),(201,14765744275),(203,16980467885),(204,11409768594),(206,16175161517),(207,16979959978),(208,16174817425),(209,139101174382746),(210,12148097178),(211,139101174177937),(212,14698496147),(213,810742502336348206),(215,413),(224,1360113478899384334),(227,16980517037),(228,9298240005715928809532),(234,6125438744705404038538038238920710),(235,1360113478899417102),(236,1360112928808026126),(237,1441187618644951072),(249,1441187618040840209),(264,1441187618913386528),(265,355810211233259546),(295,170428060811302),(296,170428060712982),(297,1441187618913452064),(303,8302021237500062253198),(334,213857092165642),(348,17594266599438),(353,4362469408),(354,11806425149670160719904),(355,436884902009831455),(356,432),(358,1139514066327568409),(359,309519165923789312967666040849),(364,420),(366,428),(367,424),(373,17594266632214),(375,10551893412126692425745),(377,53332488618016),(390,76171219020321841917526158),(391,9298244509316563935374),(392,119860794843279),(394,132506990485680),(399,8389361724),(404,1058469622054510795),(412,995415378242396298),(433,8634058125027579355278),(442,132505379938511),(443,1058459725644046478),(449,132506252378321),(459,1711436585461702748),(460,72846488431796697214418976),(483,8892384605702140330191),(486,7785300018),(494,945868085222645907),(502,1558296054712647754),(504,1558296054712582170),(514,10551749296938616569873),(531,15101296785),(535,10551893411576533925905),(542,206715971502136),(543,1139534415481421978),(544,132504104542361),(545,1711436585663037532),(558,1711436585663037500),(564,129203287834763),(565,1085496716705767594),(576,981844099575963690),(603,139104060145844),(612,1013428676367556761),(622,132505983885488),(632,4280081524847911829536),(635,203418040418354),(638,224853617901608),(639,3449143),(649,3383583),(653,3514655),(661,3350823),(664,3481903),(665,3547439),(669,3547447),(673,208915598639164),(674,1013430327245922507),(679,3547457),(680,1139526716819398811),(682,139102986330258),(684,224306009833544),(687,3187027),(689,3383643),(690,3514715),(692,9298244509316631068872),(705,3481963),(710,120410617782426),(712,3449203),(715,8634058125027579117706),(719,8634058125577939419334),(737,1080969475833340048),(757,927828394523099279),(805,15033630809),(807,3449209),(818,12765709902292852490266),(820,3547423),(821,11806425149669892284448),(823,121510599188622),(825,1008911880251637793),(826,170428664791078),(832,139104396075210),(833,6973427756248078737435),(834,106115288629401),(839,8892344070006086434985),(845,1013431426891784399),(848,139103322218696),(849,12953493680),(865,16174817453),(866,139104395731117),(874,9298244509318241452204),(875,9298244509315087335596),(877,9298244509314483323048),(878,114363101986951),(879,8634062630277010899082),(881,7637699726526800527495),(885,1302675),(892,1918659564040838266886),(893,32340684347767820887670790),(895,8634062628074497925258),(896,128655746220089),(897,138549069258782),(899,8634058125023820988551),(906,15771852939),(908,15771975789),(911,139104396075178),(915,105563719933982),(923,132504104632497),(929,106115489947801),(932,1085491220020134095),(936,123709890977992),(943,15101272268),(945,15101198540),(947,1139543212648104124),(950,9298244509318241820880),(960,1135037413930541228),(985,1135039063264952522),(986,1139531664017686696),(988,170428664815654),(989,10268893322),(993,1139543212715114672),(998,132506990485703),(999,9298140877039728304144),(1001,106115557064872),(1006,12685041810),(1019,138546049294443),(1026,1819489987075645487),(1028,8892398110452433166478),(1040,106114214731921),(1041,106115490029721),(1043,12953518261),(1048,16443138194),(1050,98416425255046),(1056,1135039063399309484),(1059,10200801303),(1062,15772262570),(1066,869298093988061337),(1071,8892384605701536342214),(1092,1085491220020134100),(1093,1139544862318485692),(1095,9298140884736309698590),(1106,117111814414470),(1107,1085496716839960753),(1119,139104395993293),(1123,8744815151213861757070),(1126,1085497266461343889),(1131,1085495068646301872),(1140,1085491220020060364),(1143,12886147129),(1144,14161445043),(1147,123709018439833),(1148,106115490021547),(1180,1139543212648005808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7c0f6803f0261 0x4d4319801501c6 0x1f3c1cb85cc803f 0x59403b814e80af) (w 0x33c2cb80a305fa 0x19d40b380570142 0x414110863b01a2 0x18e430b80bb0526)) (q (w 0xb2429d854f003e 0xc400a81af0b42 0x5c09a86330122 0x18b4167863c803f) (w 0xc00f405780ae 0x188c3fb8480803f 0x28631c863b0117 0x5c09a8191003e))) (q (q (w 0xa4c0814017802a 0xb242a780bb003f 0x5c0c780030c2e 0x7b406f817e802f) (w 0x185c01281330586 0xb2433480150092 0x18e2067c025002e 0x5406780d181fa)) (q (w 0x632067c003004a 0x25206fc11901d2 0x9c1f881570806 0x242e1823d0c5a) (w 0x404055818d025a 0xb740868565023e 0x11b406f83210266 0x322013c0f1026a)))) (q (q (q (w 0x3ac0968009013a 0x344099810d0156 0x33c00b8015004e 0x19a400c80a0804f) (w 0x64401380150592 0x100c26b4019804a 0x123c21e82f30956 0x11bc0d78593091a)) (q (w 0x185c31d82c304c2 0x640508639005a 0x5c0c8802502b6 0x3ca00cc027002a) (w 0x15c05f40958e2a 0x38c17281ed007e 0x12403981af0b42 0xb2433480f10c72))) (q (q (w 0x5400b8027012a 0x2ac01e8100807f 0x640cf810d0093 0x5400b8027012a) (w 0x6ec0de82108033 0x31c01c80c502e2 0x28430b82eb0272 0x25401f801900e6)) (q (w 0x54164854f0cd2 0xc013801701e2 0x36c07940178c66 0x1640294019812a) (w 0x9e09b813b01e2 0x128201cc0250e3d 0xfe040813d0622 0x3c41e8835b00a5))))) (q (q (q (q (w 0xc841f683f10736 0xd6c47883dc80af 0x14c08981a50332 0xbf44044073804a) (w 0x4e400480ed00b2 0x178c03980f101ca 0x152428980270186 0x11ac30e826100c2)) (q (w 0x2f402b4061804a 0x16843348563004e 0x52c22183d30b4e 0x18b403084ad0812) (w 0x11b42378149007e 0x9401c813308ce 0x152013c015002e 0x169c39385e90a9e))) (q (q (w 0x11bc0a48443007e 0x94233870308da 0x9c44780390bee 0x18cc00a80170072) (w 0x46c04d8672804f 0x640128017004e 0x5c0258027802a 0x13f4112816c8073)) (q (w 0xc8c0fc85590a56 0x1f0c23784610b8e 0x6fc1eb863907aa 0x14ec2c181ed0526) (w 0xb7c16182c70066 0x13c30b82610592 0x6aa01fc1910c5a 0x130c03f8683016e)))) (q (q (q (w 0x19bc3dd801a80ab 0x1ed411e85d5013a 0x62c03c8551025a 0x4040c682cd0156) (w 0x19a402a80eb0206 0x2c402781330592 0x98404180408037 0x17c4316803f0036)) (q (w 0x5c0138039002a 0x38c017401b8c66 0x4a017c0810dae 0x5dc21e84ad046e) (w 0x6fc36a86db08a2 0x98416180bb03da 0x164c164854f0c2e 0x10201cc0b1035e))) (q (q (w 0xe201fc61704c2 0x1b52017c0b1005e 0x5a01cc0b10216 0x9c00d802f805e) (w 0x6c02586728037 0x6e0138017009e 0x3ac23781910059 0x13e08c86390f86)) (q (w 0x1f0c237802d0c71 0xb1c02082930322 0x185c13082c90a9e 0x6c00a8017009e) (w 0xb0c30b4015804e 0x540f680810037 0x9c01785f1002e 0x3ea00ac0030c66)))))) (q (q (q (q (q (w 0x5200bc16502a6 0xae42fb4015808e 0x2f40528293063e 0xbdc1b083d100b2) (w 0x1514201869b0ea2 0xe8c0d48193087e 0xae2013c14f002a 0x23dc2fb802f908e)) (q (w 0x16841ac84030a86 0x10041fe858d087e 0xa4c02c88f1035e 0x6940c680b3022e) (w 0xff2013c015004e 0xbf41b0825f0d36 0x9e00a8027008a 0x10601286ff029d))) (q (q (w 0x104442080a30d1d 0x64c0b28089087e 0x213408e81150746 0x19c0cc81a500a6) (w 0x9c00a80db0082 0x10540c483fe8083 0x59406e80f8809f 0x884217815880ab)) (q (w 0x208c08285dd108e 0x15e16e851b00f6 0x1542648059005d 0x17c4073805702ca) (w 0x13dc31e402f802a 0x21c14981050442 0x15240188623005e 0x541cf804f035e)))) (q (q (q (w 0xf1416c85910736 0x36c0cc80250dbe 0xbe0208005004e 0xc7404f80a90051) (w 0x1d443c0876d062a 0xf2c01783831112 0x13c01883cf078a 0x36c01286df073e)) (q (w 0x9c02080050332 0xca42224027802a 0x42c46b4029899a 0xc440148135025e) (w 0x43c236811d034a 0xa6012801900a6 0x54018802700de 0x167c17b86a0805f))) (q (q (w 0x1061be88bf11d2 0x53c02282fd06c5 0x9c0148041005e 0x24c129402f802a) (w 0xa4c30b804f8132 0x6bc2a481050346 0xf72029c03500d6 0xbb41d088ef05fe)) (q (w 0x185c03c868f04a6 0x5e40d1829302ca 0x22fc0d78549020a 0xa4018814f00a6) (w 0x22943474055802a 0x594097805787a2 0x15403b80af106a 0x53c02988bf0ebe))))) (q (q (q (q (w 0x24401880150052 0x43ee803c80a7 0x8c38080d6807b 0xb41e885f3017a) (w 0x185c23782fb074a 0x3fc26886a10846 0x1f7411788310aaa 0xf445f875f0002)) (q (w 0xbc1648053000a 0x64400a80270052 0x98404740018062 0x52011c0150c2e) (w 0x22c31c402d830a 0xb40008191006a 0x53c01380150052 0x1b6c0c1805a805f))) (q (q (w 0x342f5403d8daa 0x185c0918015007a 0xc40a7802f0096 0x54014802d0002) (w 0x574170400d804e 0x644050402f80f6 0xdc082403d8052 0x7b436d8161045e)) (q (w 0xf402586170036 0x6bc2a4800d000a 0xa40188001005a 0xb9a000c015004e) (w 0x172006c12101de 0xb605c809702e6 0xb400680f70331 0x340028198801b)))) (q (q (q (w 0x7c043400d8002 0x6bc2a4804e803f 0x40c01a82930c2e 0x3400a80010332) (w 0x6bc2a4800d003e 0x400a80270052 0x5bc0408038801b 0x4bc0208056803f)) (q (w 0x1405780a7002e 0x6640d281170ebe 0x1600a8029117e 0x1401c81ed0035) (w 0xa4000800d003e 0xf42000c027002a 0x211c1f082fd04be 0x1142f882eb017a))) (q (q (w 0x3c400a80cb029e 0x1d0c01140058002 0x211c2cb82fd00a2 0x5409c82eb00b2) (w 0x146c0ad809101e2 0x142f8802505ba 0x11436e40058002 0x27c26e8568801b)) (q (w 0xf1c05a82f70e92 0x53c065804110be 0x54002837d001a 0x232002c001004a) (w 0xb7428d862305de 0x5400285f101e2 0x36400040058002 0x72426487d2801b))))))) (q (q (q (q (q (q (w 0x87a00bc2930176 0x7e056812b01aa 0x7c188842b0889 0x4d406f81450652) (w 0xdf43b1401f88da 0x7e00a884d003e 0x8e09987070165 0xb7428d81390be1)) (q (w 0x3c400f802300b2 0x7e00680050002 0xa4c08c80bb0c2d 0x51402481af0a92) (w 0x3400f8019000a 0x2ec09281c88047 0x63200bc293002e 0x5c01f88471046))) (q (q (w 0x54175884707c2 0x1524002800101e2 0x3400f8019035e 0xbaa002c5f10046) (w 0x17c40788015009a 0x11c0018001000a 0x4e400882ea8003 0x23e2002c2dd0a36)) (q (w 0x185a006c18f01c6 0x56000801182be 0x212006c003001a 0x1cdc1178939000e) (w 0x5bc0d181190d8a 0xa4c0318616800f 0x340038477096e 0x115c21e40178002)))) (q (q (q (w 0x1be41eb857b0962 0x1f401d8033053a 0x11bc06280c308c2 0x73c25b82b90272) (w 0x18e414981ef03a2 0x9840f980bb0586 0xb7428d816b02d2 0x160c0d785930a92)) (q (w 0x76200cc00105be 0x201406386fb00d2 0xb0c0bb82510456 0x18e40b282610cea) (w 0x122c0e380190f72 0xb6427f82df0a62 0x5c30b85f10002 0x1e000800d000e))) (q (q (w 0x5e15c8441108d 0x402f81a10b8d 0x340ce8165002e 0xc1c00740178be2) (w 0x5dc007c111087a 0x59425682610176 0x15242c9863d0c2e 0x674003848b035e)) (q (w 0x2ea00bc017001a 0x9842a48593001e 0x89412d824e801f 0x157c07a839c8033) (w 0xc1c22b857b0afa 0x44421e83cd074e 0x164c0b4824b049a 0x7e06384ad035e))))) (q (q (q (q (w 0x1bec131817b0879 0x7c00c81c103b2 0xae409c80c5018e 0x6bc2c982dd0a36) (w 0xb6427f82df0a62 0xc3200cc4ad0c72 0x188c2e3830f0702 0x6402c806d00be)) (q (w 0x17c424580010c7a 0xc003800d002e 0x1c0ae8826800f 0x75a00ac015001b) (w 0x6a00bc2df0a62 0x6bc0074019801a 0x18f4256801903e2 0x185c00a848b0002))) (q (q (w 0xe341cc4019801a 0x222c3b381090956 0x1fc38f84771272 0x430b82610032) (w 0x3400a800702c2 0x23341c088c6801b 0x66c0b480cc8037 0x5c0e082b9032a)) (q (w 0xba00fc2df0a62 0x171c16186170432 0x7e118801f00be 0x7c40f780130175) (w 0x7c0f6802f0c2e 0x17c431c80190986 0x152400a80070462 0xc000800d035e)))) (q (q (q (w 0xcbc4538020800f 0x13c2006c6a302a2 0x95c13784090c96 0x18b409482e30c66) (w 0x84c31184ad001a 0x3c400085f10c7a 0x16da006c07b000e 0x17c06185d70036)) (q (w 0x59442a80590426 0x674071818d0e6e 0x146c09c82eb001a 0x1c078800105ba) (w 0x56c38c845c8027 0x17dc38182e50526 0x6bc2d080130e6e 0x18ca006c00d000e))) (q (q (w 0xfc43328403084e 0xddc31687b30642 0x18f431185c700e2 0x16420285650426) (w 0x3416e851b0272 0x17c4000800701e2 0x3c0bd81da801b 0x15242568261087a)) (q (w 0x4e428b85130c9e 0x3430b863d0916 0x5fa007c00701e2 0x17c2e3801380ea) (w 0x41098623001e 0x3e2f8800701e2 0x4007800d0021 0xd8402c8016801b)))))) (q (q (q (q (w 0x7b417883750f9a 0xfdc1a28339077e 0x56c26a84d11272 0x11dc0c386810322) (w 0x5f2007c0010e3e 0x30c0cb85dd0d0a 0x3400380f105d6 0x96412581d4802b)) (q (w 0x19ac16281f50182 0x4200bc63b0c2e 0x4006800f002a 0x1b6a006c5f1000e) (w 0x3e10c84410d86 0xac410800b0dc5 0x3f40c286328017 0x1774007800b02a2))) (q (q (w 0x84c31c86230b8e 0xbac06180bd080a 0xb7428d813900b2 0x1c00680f10002) (w 0x18f403286168017 0x146c09c8001000a 0x31400580f105ba 0x17c400380f105d6)) (q (w 0x69c00980168017 0x431185c70bba 0x84c00280c50186 0x152407882eb080a) (w 0xb243348533035e 0x1c00585f10002 0x58c04240038006 0x160838199045e)))) (q (w 0x1e00184690011 0x1600280430331 0x50c00e86eb000d 0x12003c0030282) (w 0x5040a1800101a6 0xc07080070006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h51 h55 h60 h61 h78 h80 h95 h97 h107 h123
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u17 := (R (R Z4005 u51 51) u115 115)
  have u81 := (R (R Z4006 u51 51) u115 115)
  have u27 := (R (R (R Z4044 u51 51) u91 91) u115 115)
  have u33 := (R (R Z4091 u51 51) u115 115)
  have u50 := (R (R Z4141 u51 51) u115 115)
  have u114 := (R (R Z4142 u51 51) u115 115)
  have u57 := (R (R (R Z4155 u51 51) u115 115) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1210,(R (R Z2328 u111 111) u125 125),Z4050⟩,⟨Z343,(R Z1473 u61 61),Z2793,Z343⟩,⟨(R u78 Z647 78),Z1799,Z3335,(R u78 Z647 78)⟩,⟨(R u82 Z999 82),Z2047,Z3803,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R u78 Z2365 78),Z4105⟩,⟨(R u65 Z434 65),Z1515,(R (R Z2910 u119 119) u128 128),(R u65 Z434 65)⟩,⟨(R u78 Z714 78),Z1852,Z3489,(R u78 Z714 78)⟩,⟨(R Z1046 u17 17),(R u107 Z2094 107),Z3873,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),Z2460,Z4161⟩,⟨Z517,(R u63 Z1557 63),(R u60 (R Z3096 u59 59) 60),Z517⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 Z1916 34),Z3595,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3906,(R u82 Z1103 82)⟩⟩,⟨⟨Z309,(R u60 (R u27 Z1401 27) 60),(R (R Z2724 u55 55) u61 61),Z309⟩,⟨Z594,(R (R Z1654 u95 95) u128 128),(R u63 (R u60 Z3265 60) 63),Z594⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),Z3706,(R u82 Z907 82)⟩,⟨Z1161,(R u107 Z2256 107),Z3936,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1215,Z2332,(R (R Z4059 u51 51) u115 115)⟩,⟨Z348,(R Z1494 u95 95),(R Z2805 u114 114),Z348⟩,⟨(R u78 Z652 78),(R u34 Z1815 34),Z3412,(R u78 Z652 78)⟩,⟨(R u82 Z1009 82),Z2054,Z3829,(R u82 Z1009 82)⟩⟩,⟨⟨Z139,(R u57 (R u27 Z1248 27) 57),(R u78 Z2370 78),Z4113⟩,⟨(R u65 Z447 65),(R u78 Z1529 78),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z447 65)⟩,⟨(R (R u78 Z718 78) u80 80),Z1881,Z3498,(R (R u78 Z718 78) u80 80)⟩,⟨Z1058,(R u34 Z2125 34),Z3880,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u65 Z238 65)⟩,⟨Z539,(R u63 (R u27 Z1566 27) 63),(R Z3200 u61 61),Z539⟩,⟨Z782,(R u98 Z1942 98),Z3614,Z782⟩,⟨(R u82 Z1115 82),(R u123 (R u107 Z2206 107) 123),Z3913,(R u82 Z1115 82)⟩⟩,⟨⟨Z317,(R u60 Z1407 60),(R (R Z2749 u113 113) u119 119),Z317⟩,⟨(R Z614 u80 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u60 Z3269 60) 63),(R Z614 u80 80)⟩,⟨(R u27 Z922 27),Z2016,Z3756,(R u27 Z922 27)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2276,Z3966,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1222,Z2356,Z4067⟩,⟨Z385,(R (R Z1499 u95 95) u125 125),(R Z2880 u55 55),Z385⟩,⟨Z657,(R u98 Z1829 98),Z3439,Z657⟩,⟨Z1023,Z2059,Z3837,Z1023⟩⟩,⟨⟨Z184,Z1288,(R u63 Z2385 63),Z4132⟩,⟨(R (R Z484 u2 2) u14 14),Z1535,(R u60 (R u57 Z2969 57) 60),(R (R Z484 u2 2) u14 14)⟩,⟨(R (R u78 Z723 78) u80 80),Z1893,Z3540,(R (R u78 Z723 78) u80 80)⟩,⟨Z1069,(R u98 Z2145 98),Z3884,Z1069⟩⟩,⟨⟨(R u78 Z282 78),(R (R u27 Z1364 27) u59 59),Z2647,(R u78 Z282 78)⟩,⟨(R u107 Z547 107),(R u63 Z1573 63),(R (R Z3225 u125 125) u128 128),(R u107 Z547 107)⟩,⟨Z786,Z1980,Z3620,Z786⟩,⟨Z1135,(R (R u107 Z2218 107) u111 111),Z3922,Z1135⟩⟩,⟨⟨Z330,Z1437,Z2755,Z330⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3273 63),Z618⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2031,Z3762,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨Z1187,(R Z2300 u61 61),(R (R Z3975 u51 51) u115 115),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1228,Z2361,Z4074⟩,⟨(R Z401 u80 80),Z1504,Z2901,(R Z401 u80 80)⟩,⟨Z663,(R u98 Z1839 98),Z3464,Z663⟩,⟨Z1038,Z2063,Z3863,Z1038⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),(R u63 Z2398 63),(R (R Z4153 u51 51) u115 115)⟩,⟨(R u78 Z498 78),(R u78 Z1540 78),(R (R (R Z3015 u114 114) u121 121) u124 124),(R u78 Z498 78)⟩,⟨Z748,(R Z1900 u97 97),Z3578,Z748⟩,⟨(R Z1074 u81 81),(R u98 Z2154 98),Z3897,(R Z1074 u81 81)⟩⟩,⟨⟨Z300,(R u27 Z1395 27),Z2692,Z300⟩,⟨Z565,Z1629,(R Z3229 u128 128),Z565⟩,⟨Z796,Z1988,Z3641,Z796⟩,⟨(R Z1154 u55 55),(R u60 Z2242 60),Z3930,(R Z1154 u55 55)⟩⟩,⟨⟨Z336,Z1453,Z2782,Z336⟩,⟨Z633,Z1779,Z3325,Z633⟩,⟨(R u18 Z971 18),Z2042,Z3774,(R u18 Z971 18)⟩,⟨Z1199,(R (R Z2323 u111 111) u125 125),Z4019,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1212,Z2329,Z4053⟩,⟨Z344,Z1478,Z2794,Z344⟩,⟨(R u78 Z648 78),(R u34 Z1811 34),Z3337,(R u78 Z648 78)⟩,⟨(R u82 Z1000 82),Z2051,Z3806,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1236 27),Z2367,(R (R Z4108 u51 51) u115 115)⟩,⟨(R u65 Z440 65),(R Z1525 u14 14),(R u57 Z2922 57),(R u65 Z440 65)⟩,⟨(R u78 Z715 78),Z1860,Z3493,(R u78 Z715 78)⟩,⟨Z1051,(R u107 Z2103 107),Z3874,Z1051⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),Z2472,Z4164⟩,⟨(R u27 Z518 27),(R u63 (R u27 Z1560 27) 63),Z3177,(R u27 Z518 27)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1932 98),Z3596,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R u107 Z2198 107),Z3908,(R u82 Z1107 82)⟩⟩,⟨⟨Z310,(R u60 (R u27 Z1403 27) 60),Z2736,Z310⟩,⟨Z599,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3266 63),Z599⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),Z3733,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R u107 Z2258 107),Z3939,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1216,Z2341,Z4060⟩,⟨Z349,(R (R Z1495 u95 95) u125 125),Z2859,Z349⟩,⟨(R u78 Z653 78),(R u98 Z1826 98),Z3417,(R u78 Z653 78)⟩,⟨(R u82 Z1010 82),Z2055,Z3830,(R u82 Z1010 82)⟩⟩,⟨⟨Z172,(R u57 (R u27 Z1251 27) 57),(R u78 Z2371 78),Z4124⟩,⟨(R u65 Z449 65),Z1530,Z2965,(R u65 Z449 65)⟩,⟨(R (R u78 Z719 78) u80 80),Z1886,Z3506,(R (R u78 Z719 78) u80 80)⟩,⟨Z1063,(R u34 Z2128 34),Z3881,Z1063⟩⟩,⟨⟨(R u65 Z239 65),(R u27 Z1349 27),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u65 Z239 65)⟩,⟨(R u107 Z542 107),(R u63 Z1569 63),(R Z3201 u61 61),(R u107 Z542 107)⟩,⟨Z783,(R u98 Z1943 98),Z3615,Z783⟩,⟨(R u82 Z1120 82),(R u123 (R u107 Z2210 107) 123),Z3914,(R u82 Z1120 82)⟩⟩,⟨⟨Z318,(R u60 Z1412 60),(R (R Z2750 u119 119) u125 125),Z318⟩,⟨Z615,(R u98 Z1735 98),(R u63 (R u60 Z3270 60) 63),Z615⟩,⟨(R u27 Z934 27),Z2019,Z3758,(R u27 Z934 27)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2283,Z3969,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1223,Z2357,Z4069⟩,⟨Z386,Z1500,(R Z2883 u55 55),Z386⟩,⟨Z658,(R u98 Z1836 98),Z3460,Z658⟩,⟨Z1025,Z2060,Z3858,Z1025⟩⟩,⟨⟨Z185,(R u18 Z1297 18),(R u63 Z2390 63),(R (R Z4135 u51 51) u115 115)⟩,⟨(R u78 Z486 78),(R u78 Z1536 78),(R u60 Z2977 60),(R u78 Z486 78)⟩,⟨Z724,Z1894,Z3543,Z724⟩,⟨(R Z1070 u81 81),(R u98 Z2148 98),Z3885,(R Z1070 u81 81)⟩⟩,⟨⟨(R u78 Z287 78),(R (R u27 Z1366 27) u59 59),(R u60 Z2664 60),(R u78 Z287 78)⟩,⟨(R u107 Z551 107),Z1606,(R (R Z3226 u125 125) u128 128),(R u107 Z551 107)⟩,⟨Z787,(R Z1982 u55 55),Z3632,Z787⟩,⟨Z1141,Z2223,Z3924,Z1141⟩⟩,⟨⟨Z331,(R (R Z1442 u91 91) u124 124),Z2767,Z331⟩,⟨Z630,Z1746,(R u63 Z3274 63),Z630⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2039,Z3763,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1190,(R Z2302 u61 61),Z3976,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1229,(R u78 Z2362 78),Z4075⟩,⟨(R Z405 u80 80),Z1507,(R (R Z2906 u119 119) u128 128),(R Z405 u80 80)⟩,⟨(R u78 Z703 78),(R u98 Z1840 98),Z3465,(R u78 Z703 78)⟩,⟨Z1039,Z2064,Z3864,Z1039⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),(R u63 Z2402 63),(R (R Z4154 u51 51) u115 115)⟩,⟨(R Z509 u66 66),Z1541,(R u60 Z3091 60),(R Z509 u66 66)⟩,⟨Z749,(R Z1901 u97 97),Z3579,Z749⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3900,(R u18 Z1077 18)⟩⟩,⟨⟨Z302,(R u60 (R u27 Z1398 27) 60),(R (R (R Z2695 u114 114) u115 115) u124 124),Z302⟩,⟨Z588,Z1630,(R u63 Z3235 63),Z588⟩,⟨Z797,Z1997,Z3684,Z797⟩,⟨(R Z1155 u55 55),(R u107 Z2250 107),Z3931,(R Z1155 u55 55)⟩⟩,⟨⟨Z340,(R Z1469 u61 61),Z2783,Z340⟩,⟨Z634,(R u107 Z1781 107),Z3327,Z634⟩,⟨(R u18 Z983 18),Z2043,Z3793,(R u18 Z983 18)⟩,⟨Z1200,(R Z2324 u111 111),(R (R Z4028 u51 51) u115 115),Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1213,Z2330,Z4055⟩,⟨Z345,Z1481,(R Z2802 u114 114),Z345⟩,⟨(R u78 Z650 78),(R u34 Z1812 34),Z3339,(R u78 Z650 78)⟩,⟨(R u82 Z1007 82),Z2052,Z3823,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1239 27) 57),(R u78 Z2368 78),Z4109⟩,⟨(R u65 Z443 65),Z1527,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z443 65)⟩,⟨(R u78 Z716 78),Z1866,Z3495,(R u78 Z716 78)⟩,⟨Z1052,(R (R Z2115 u97 97) u121 121),Z3875,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),(R (R Z2482 u111 111) u128 128),(R u65 Z233 65)⟩,⟨(R u27 Z524 27),(R u63 Z1562 63),(R Z3198 u61 61),(R u27 Z524 27)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1936 98),Z3602,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u123 (R u107 Z2199 107) 123),Z3909,(R u82 Z1109 82)⟩⟩,⟨⟨Z314,(R u60 (R u27 Z1404 27) 60),(R (R (R Z2747 u113 113) u119 119) u125 125),Z314⟩,⟨(R Z612 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3267 63),(R Z612 u80 80)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2011,Z3739,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2262,Z3963,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1217,Z2343,Z4061⟩,⟨Z350,(R (R Z1496 u95 95) u125 125),Z2872,Z350⟩,⟨(R u78 Z654 78),(R u98 Z1827 98),Z3432,(R u78 Z654 78)⟩,⟨(R u82 Z1011 82),Z2056,Z3831,(R u82 Z1011 82)⟩⟩,⟨⟨Z174,Z1267,(R u78 Z2374 78),(R (R Z4127 u51 51) u115 115)⟩,⟨(R u65 Z450 65),(R u78 Z1532 78),(R u60 (R u57 Z2966 57) 60),(R u65 Z450 65)⟩,⟨(R (R u78 Z720 78) u80 80),Z1887,Z3524,(R (R u78 Z720 78) u80 80)⟩,⟨Z1064,(R u34 Z2135 34),Z3882,Z1064⟩⟩,⟨⟨Z244,(R u27 Z1355 27),(R (R (R Z2486 u80 80) u111 111) u128 128),Z244⟩,⟨Z543,(R u63 (R u27 Z1571 27) 63),Z3223,Z543⟩,⟨Z784,(R u98 Z1944 98),Z3616,Z784⟩,⟨Z1129,(R u107 Z2211 107),Z3917,Z1129⟩⟩,⟨⟨Z320,(R u60 Z1413 60),(R (R (R Z2752 u113 113) u119 119) u125 125),Z320⟩,⟨(R Z616 u80 80),(R u98 Z1736 98),(R u63 (R u60 Z3271 60) 63),(R Z616 u80 80)⟩,⟨(R (R Z940 u17 17) u51 51),Z2020,Z3759,(R (R Z940 u17 17) u51 51)⟩,⟨Z1182,(R Z2297 u61 61),Z3971,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1225,Z2358,Z4070⟩,⟨Z395,Z1501,(R Z2884 u55 55),Z395⟩,⟨Z659,(R u98 Z1837 98),Z3462,Z659⟩,⟨Z1027,Z2061,Z3860,Z1027⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1299 18),(R u63 Z2392 63),Z4137⟩,⟨Z488,(R u78 Z1538 78),(R u60 Z2978 60),Z488⟩,⟨Z735,Z1898,Z3546,Z735⟩,⟨(R Z1071 u81 81),(R u98 Z2151 98),Z3886,(R Z1071 u81 81)⟩⟩,⟨⟨(R u78 Z288 78),(R (R u27 Z1367 27) u59 59),(R u60 Z2665 60),(R u78 Z288 78)⟩,⟨(R u107 Z556 107),Z1618,(R (R Z3227 u125 125) u128 128),(R u107 Z556 107)⟩,⟨Z794,(R Z1983 u55 55),Z3637,Z794⟩,⟨(R Z1151 u55 55),(R u60 Z2235 60),Z3925,(R Z1151 u55 55)⟩⟩,⟨⟨Z333,(R (R Z1444 u91 91) u124 124),Z2768,Z333⟩,⟨Z631,Z1753,Z3317,Z631⟩,⟨(R (R (R Z969 u81 81) u91 91) u115 115),Z2040,Z3764,(R (R (R Z969 u81 81) u91 91) u115 115)⟩,⟨Z1191,Z2309,Z3977,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1231,Z2363,Z4078⟩,⟨(R u1 Z411 1),Z1509,(R (R Z2907 u119 119) u128 128),(R u1 Z411 1)⟩,⟨(R u78 Z704 78),(R u98 Z1841 98),Z3467,(R u78 Z704 78)⟩,⟨Z1043,(R (R Z2086 u33 33) u43 43),Z3866,Z1043⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),Z2458,(R (R Z4157 u51 51) u115 115)⟩,⟨Z512,(R u78 Z1542 78),(R u60 (R Z3093 u59 59) 60),Z512⟩,⟨Z750,(R Z1903 u97 97),Z3589,Z750⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3902,(R u18 Z1081 18)⟩⟩,⟨⟨Z305,(R u27 Z1399 27),(R (R (R Z2697 u114 114) u115 115) u124 124),Z305⟩,⟨Z590,Z1631,(R u63 Z3246 63),Z590⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2005 u111 111) u119 119),Z3686,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1156,(R u107 Z2253 107),(R (R Z3934 u51 51) u115 115),Z1156⟩⟩,⟨⟨Z341,(R Z1470 u61 61),Z2787,Z341⟩,⟨(R u78 Z645 78),(R u107 Z1790 107),Z3328,(R u78 Z645 78)⟩,⟨(R u82 Z997 82),Z2045,Z3799,(R u82 Z997 82)⟩,⟨Z1202,(R (R Z2325 u111 111) u125 125),Z4030,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1214,Z2331,Z4056⟩,⟨Z346,Z1490,(R Z2804 u114 114),Z346⟩,⟨(R u78 Z651 78),(R u34 Z1813 34),Z3341,(R u78 Z651 78)⟩,⟨(R u82 Z1008 82),Z2053,Z3826,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1247 27),Z2369,Z4110⟩,⟨(R u65 Z446 65),Z1528,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z446 65)⟩,⟨(R u78 Z717 78),Z1880,Z3496,(R u78 Z717 78)⟩,⟨Z1053,(R u34 Z2119 34),Z3879,Z1053⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),(R (R Z2483 u80 80) u111 111),(R u65 Z237 65)⟩,⟨(R u27 Z529 27),(R u63 Z1563 63),(R Z3199 u61 61),(R u27 Z529 27)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1937 98),Z3613,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u123 (R u107 Z2204 107) 123),(R (R Z3912 u51 51) u115 115),(R u82 Z1113 82)⟩⟩,⟨⟨Z315,Z1406,(R (R (R Z2748 u113 113) u119 119) u125 125),Z315⟩,⟨(R Z613 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3268 63),(R Z613 u80 80)⟩,⟨Z917,Z2013,Z3749,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2267,Z3965,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1218,(R Z2354 u14 14),Z4064⟩,⟨Z351,(R (R Z1497 u95 95) u125 125),Z2875,Z351⟩,⟨Z656,(R u98 Z1828 98),Z3437,Z656⟩,⟨Z1021,Z2057,Z3835,Z1021⟩⟩,⟨⟨Z176,(R (R (R Z1285 u81 81) u91 91) u121 121),(R u78 Z2375 78),Z4129⟩,⟨(R u65 Z452 65),Z1533,(R u60 (R u57 Z2968 57) 60),(R u65 Z452 65)⟩,⟨(R (R u78 Z721 78) u80 80),Z1892,Z3536,(R (R u78 Z721 78) u80 80)⟩,⟨Z1065,(R u34 Z2137 34),Z3883,Z1065⟩⟩,⟨⟨(R u78 Z281 78),(R (R u27 Z1363 27) u59 59),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),(R u78 Z281 78)⟩,⟨(R u107 Z545 107),(R u63 (R u27 Z1572 27) 63),(R (R Z3224 u125 125) u128 128),(R u107 Z545 107)⟩,⟨Z785,(R u98 Z1948 98),Z3619,Z785⟩,⟨Z1130,(R u123 (R u107 Z2212 107) 123),Z3919,Z1130⟩⟩,⟨⟨Z328,Z1432,Z2753,Z328⟩,⟨(R Z617 u80 80),(R u98 Z1739 98),(R u63 Z3272 63),(R Z617 u80 80)⟩,⟨Z949,Z2021,Z3760,Z949⟩,⟨Z1184,(R Z2299 u61 61),Z3972,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1226,(R u78 Z2359 78),(R (R Z4073 u51 51) u115 115)⟩,⟨(R Z400 u80 80),Z1502,Z2898,(R Z400 u80 80)⟩,⟨Z660,(R u98 Z1838 98),Z3463,Z660⟩,⟨Z1037,Z2062,Z3861,Z1037⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1306 18),(R u63 Z2396 63),Z4140⟩,⟨(R u78 Z497 78),Z1539,(R (R (R Z3013 u114 114) u121 121) u124 124),(R u78 Z497 78)⟩,⟨Z747,(R Z1899 u97 97),Z3575,Z747⟩,⟨(R Z1072 u81 81),(R u98 Z2152 98),Z3895,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1394,(R (R Z2670 u50 50) u51 51),(R Z296 u66 66)⟩,⟨(R Z559 u91 91),Z1628,(R Z3228 u125 125),(R Z559 u91 91)⟩,⟨Z795,Z1985,Z3639,Z795⟩,⟨(R Z1153 u55 55),(R u60 Z2240 60),Z3928,(R Z1153 u55 55)⟩⟩,⟨⟨Z334,Z1447,Z2781,Z334⟩,⟨Z632,(R u107 Z1777 107),Z3318,Z632⟩,⟨Z970,Z2041,Z3773,Z970⟩,⟨Z1192,Z2311,Z3980,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1234,(R u78 Z2364 78),Z4104⟩,⟨(R u1 Z414 1),Z1513,(R (R Z2909 u119 119) u128 128),(R u1 Z414 1)⟩,⟨(R u78 Z706 78),Z1850,Z3488,(R u78 Z706 78)⟩,⟨(R Z1044 u17 17),(R u107 Z2091 107),Z3868,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),Z2459,Z4158⟩,⟨Z513,(R u78 Z1546 78),(R u60 (R Z3094 u59 59) 60),Z513⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 Z1910 34),Z3591,(R (R Z771 u80 80) u95 95)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3903,(R u18 Z1087 18)⟩⟩,⟨⟨Z308,(R u27 Z1400 27),Z2700,Z308⟩,⟨Z593,(R (R Z1653 u80 80) u95 95),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z593⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),Z3697,(R u82 Z906 82)⟩,⟨Z1158,(R u107 Z2254 107),Z3935,Z1158⟩⟩,⟨⟨Z342,(R Z1471 u61 61),Z2788,Z342⟩,⟨(R u78 Z646 78),(R (R Z1795 u97 97) u115 115),Z3333,(R u78 Z646 78)⟩,⟨(R u82 Z998 82),Z2046,Z3800,(R u82 Z998 82)⟩,⟨Z1205,(R (R Z2326 u111 111) u125 125),Z4033,Z1205⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
