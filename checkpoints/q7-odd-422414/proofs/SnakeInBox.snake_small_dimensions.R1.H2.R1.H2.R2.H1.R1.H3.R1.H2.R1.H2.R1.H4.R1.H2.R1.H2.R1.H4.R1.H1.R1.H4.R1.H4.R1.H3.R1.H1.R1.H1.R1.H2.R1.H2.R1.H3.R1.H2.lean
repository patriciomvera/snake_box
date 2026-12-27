import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2082678 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14027399367) (lf 3342701) (lf 9518817198302440800262)) (node (lf 83573018345606) (lf 136903762026649) (lf 11677646894) (lf 83573018345606)) (node (lf 129205167055019) (lf 129758144315562) (lf 16912449622) (lf 129205167055019)) (node (lf 31339772813337) (lf 7986896983) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 13356032135) (lf 15906480331) (lf 85772107743256) (lf 13356032135)) (node (lf 846763051944411276) (lf 14832803997) (lf 131953610063926) (lf 846763051944411276)) (node (lf 495422350444249102) (lf 7584211051) (lf 133057014022256) (lf 495422350444249102)) (node (lf 549472143847866394) (lf 8389615675) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 1171471) (lf 53331750412305) (lf 105563585773596) (lf 1171471)) (node (lf 6509813777) (lf 133056343859394) (lf 12885540928) (lf 6509813777)) (node (lf 132504104607919) (lf 132507057856721) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472891) (lf 1056891) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 5570224147) (lf 16443416787) (lf 704542) (lf 5570224147)) (node (lf 127005875364007) (lf 66528037642343) (lf 16913031292) (lf 127005875364007)) (node (lf 133053122240658) (lf 2007157) (lf 133053122240658) (lf 133053122240658)) (node (lf 1630403) (lf 8657838145) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1204363) (lf 15638077641) (lf 3219847) (lf 1204363)) (node (lf 1269787) (lf 1810635) (lf 128654538260526) (lf 1269787)) (node (lf 1548459) (lf 68727060930637) (lf 16241279072) (lf 1548459)) (node (lf 66524279136297) (lf 7986667575) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 5033287691) (lf 8707854109071898132620) (lf 102264782405656) (lf 5033287691)) (node (lf 8117414155484147122316) (lf 139103053717661) (lf 105565599039546) (lf 8117414155484147122316)) (node (lf 96768768688270) (lf 7449960551) (lf 138554706460786) (lf 96768768688270)) (node (lf 103916399648923) (lf 2072701) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 25840603750411) (lf 131955422757064) (lf 126454307012636) (lf 25840603750411)) (node (lf 6509797393) (lf 893029) (lf 128655746220096) (lf 6509797393)) (node (lf 16174686353) (lf 132506990543024) (lf 16174686353) (lf 16174686353)) (node (lf 12953559197) (lf 1007727) (lf 12953559197) (lf 12953559197))) (node (node (lf 14161436819) (lf 16443482325) (lf 16107044894) (lf 14161436819)) (node (lf 126455515504774) (lf 136904835915977) (lf 15704342606) (lf 126455515504774)) (node (lf 531455546046693414) (lf 136905641320661) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 11953940565911115726914) (lf 3178789) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1543626759) (lf 1663051) (lf 95667175669776) (lf 1543626759)) (node (lf 102814874558611) (lf 1728667) (lf 138550143057966) (lf 102814874558611)) (node (lf 1450125) (lf 16175177963) (lf 131956831289446) (lf 1450125)) (node (lf 136902151184537) (lf 136905641238713) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13624270987) (lf 495439944778072078) (lf 131951596797976) (lf 13624270987)) (node (lf 2080612377) (lf 6510321745) (lf 12483035194) (lf 2080612377)) (node (lf 62125695688745) (lf 7449927727) (lf 62125695688745) (lf 62125695688745)) (node (lf 102816283967642) (lf 4722929499901061201980) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 96216999387271) (lf 12470512450370236071954) (lf 136349911810076) (lf 96216999387271)) (node (lf 6510092305) (lf 4353927053985891008550) (lf 138551351017536) (lf 6510092305)) (node (lf 32439284424723) (lf 134706483716307) (lf 32439284424723) (lf 32439284424723)) (node (lf 106115557171377) (lf 8658067569) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 116558702747794) (lf 531473140380385302) (lf 12885426211) (lf 116558702747794)) (node (lf 58827831894059) (lf 136355549880520) (lf 16912449614) (lf 58827831894059)) (node (lf 101717107957927) (lf 136355885498580) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745101) (lf 3227973) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208351879) (lf 1053954476615417994) (lf 9664380944) (lf 11208351879)) (node (lf 12550643867) (lf 68725987057749) (lf 12214517814) (lf 12550643867)) (node (lf 1941645) (lf 139104396091597) (lf 131957099724906) (lf 1941645)) (node (lf 1531963) (lf 136905573990584) (lf 1531963) (lf 1531963))) (node (node (lf 7453250302387237781643) (lf 53331750412365) (lf 10469228572) (lf 7453250302387237781643)) (node (lf 2080579601) (lf 63229100089443) (lf 133053390143546) (lf 2080579601)) (node (lf 12953460911) (lf 4722875450107926216784) (lf 12953460911) (lf 12953460911)) (node (lf 68723570860061) (lf 139104597410012) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 792713258540826760) (lf 1089987672217763986) (lf 12482723870) (lf 792713258540826760)) (node (lf 30239724216359) (lf 127558852821158) (lf 15436636262) (lf 30239724216359)) (node (lf 133602945163411) (lf 134156727894226) (lf 133602945163411) (lf 133602945163411)) (node (lf 12953518256) (lf 8658034785) (lf 12953518256) (lf 12953518256))) (node (node (lf 47832447000599) (lf 53332287348809) (lf 105564793733166) (lf 47832447000599)) (node (lf 12550758539) (lf 130307900137643) (lf 15704342614) (lf 12550758539)) (node (lf 101167352135830) (lf 8121147495) (lf 101167352135830) (lf 101167352135830)) (node (lf 56630687948871) (lf 3162451) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1138823) (lf 14564270279) (lf 3285391) (lf 1138823)) (node (lf 119307280507029) (lf 136903761928345) (lf 11677728814) (lf 119307280507029)) (node (lf 129204361715851) (lf 129207784521898) (lf 15435874400) (lf 129204361715851)) (node (lf 66524279136309) (lf 7986896951) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 84122371432583) (lf 14832771277) (lf 10200793112) (lf 84122371432583)) (node (lf 990878240020267148) (lf 16980353229) (lf 133053121708086) (lf 990878240020267148)) (node (lf 495421800352890894) (lf 7584211047) (lf 136355548954736) (lf 495421800352890894)) (node (lf 549472143847800858) (lf 8255332459) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 25840603766799) (lf 62127843434513) (lf 10469621788) (lf 25840603766799)) (node (lf 6510092319) (lf 133056612294850) (lf 12885606464) (lf 6510092319)) (node (lf 132503030849681) (lf 132506789224625) (lf 132503030849681) (lf 132503030849681)) (node (lf 12685107357) (lf 1056887) (lf 12685107357) (lf 12685107357))) (node (node (lf 12013707411) (lf 14832836821) (lf 786462) (lf 12013707411)) (node (lf 127005338427527) (lf 108807456308923179341512744) (lf 704590) (lf 127005338427527)) (node (lf 133053390676114) (lf 68727597867123) (lf 133053390676114) (lf 133053390676114)) (node (lf 1663171) (lf 3162371) (lf 1663171) (lf 1663171)))) (node (node (node (lf 1597579) (lf 14027399305) (lf 83572547584016) (lf 1597579)) (node (lf 32437673631771) (lf 1810587) (lf 131953073193006) (lf 32437673631771)) (node (lf 1400973) (lf 13429788193594314358860) (lf 16643981408) (lf 1400973)) (node (lf 106115288719513) (lf 4722911483303528562776) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11476770955) (lf 61028331806791) (lf 105563317338136) (lf 11476770955)) (node (lf 990895282651824268) (lf 139103053652125) (lf 13087752250) (lf 990895282651824268)) (node (lf 96768768655502) (lf 7449960527) (lf 138555109113976) (lf 96768768655502)) (node (lf 103366643826858) (lf 68727732019293) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 25840603750407) (lf 114912656949392) (lf 128653330300956) (lf 25840603750407)) (node (lf 6510092317) (lf 1892455) (lf 131954281152576) (lf 6510092317)) (node (lf 132504104607889) (lf 132506722107568) (lf 132504104607889) (lf 132504104607889)) (node (lf 16980123837) (lf 974959) (lf 16980123837) (lf 16980123837))) (node (node (lf 7748434236364146507923) (lf 16443416725) (lf 16241279006) (lf 7748434236364146507923)) (node (lf 126456052375686) (lf 136905372803273) (lf 16107044942) (lf 126456052375686)) (node (lf 531455546046693398) (lf 139104664576213) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 1745091) (lf 3326245) (lf 1745091) (lf 1745091)))) (node (node (node (lf 9597689991) (lf 12175328511995280900106) (lf 102264245534736) (lf 9597689991)) (node (lf 10537361555) (lf 1663131) (lf 102266795671606) (lf 10537361555)) (node (lf 1941681) (lf 139104127639757) (lf 133056342933606) (lf 1941681)) (node (lf 105565532897432) (lf 136905641107641) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 11476885643) (lf 495439944778039310) (lf 133051108442136) (lf 11476885643)) (node (lf 2080612369) (lf 70925010280529) (lf 126456320278586) (lf 2080612369)) (node (lf 35737416622097) (lf 7449731119) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548349) (lf 4722929499900524331068) (lf 1548349) (lf 1548349))) (node (node (lf 783705509597364358) (lf 16309199059) (lf 138548935098396) (lf 783705509597364358)) (node (lf 811043) (lf 128108608643239) (lf 704579) (lf 811043)) (node (lf 63225878470707) (lf 134706483716275) (lf 63225878470707) (lf 63225878470707)) (node (lf 106115490054320) (lf 8658067553) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1237015) (lf 531472590289027094) (lf 704547) (lf 1237015)) (node (lf 12550791339) (lf 1925227) (lf 786518) (lf 12550791339)) (node (lf 101717107957911) (lf 138554908754132) (lf 101717107957911) (lf 101717107957911)) (node (lf 116561924391106) (lf 3260741) (lf 116561924391106) (lf 116561924391106)))) (node (node (node (lf 13355835527) (lf 1679437) (lf 9664462864) (lf 13355835527)) (node (lf 12550627475) (lf 68725987057741) (lf 12214599734) (lf 12550627475)) (node (lf 1433647) (lf 16980517101) (lf 133056611369066) (lf 1433647)) (node (lf 67624059232307) (lf 136904768684216) (lf 67624059232307) (lf 67624059232307))) (node (node (lf 86321394720907) (lf 62127843434573) (lf 95667980976156) (lf 86321394720907)) (node (lf 4362330137) (lf 106994141370980030466244642) (lf 136351925076026) (lf 4362330137)) (node (lf 11879702673) (lf 4722875450107926216752) (lf 11879702673) (lf 11879702673)) (node (lf 68723839311901) (lf 139104597409980) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 7674638247921714299016) (lf 1744981) (lf 12885426206) (lf 7674638247921714299016)) (node (lf 30239724199943) (lf 127558852591782) (lf 15705071722) (lf 30239724199943)) (node (lf 133603213598867) (lf 134156727894194) (lf 133603213598867) (lf 133603213598867)) (node (lf 614467) (lf 8658034753) (lf 614467) (lf 614467))) (node (node (lf 47832447049751) (lf 66526963769431) (lf 11677491246) (lf 47832447049751)) (node (lf 15772115115) (lf 129207851638955) (lf 16107044950) (lf 15772115115)) (node (lf 101167352037526) (lf 8121147479) (lf 101167352037526) (lf 101167352037526)) (node (lf 127007083520135) (lf 3277139) (lf 127007083520135) (lf 127007083520135))))) (node (node (node (node (lf 1204359) (lf 15638012103) (lf 3252619) (lf 1204359)) (node (lf 828746454143238280) (lf 119311240331416) (lf 11677769774) (lf 828746454143238280)) (node (lf 129205167022219) (lf 1941613) (lf 15704342624) (lf 129205167022219)) (node (lf 66524816023607) (lf 7986798679) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 110511187435657) (lf 15906513101) (lf 95667712540696) (lf 110511187435657)) (node (lf 990895282651873428) (lf 14832738461) (lf 136351656640566) (lf 990895282651873428)) (node (lf 97318524477583) (lf 7584211023) (lf 138554572243056) (lf 97318524477583)) (node (lf 549471593488007194) (lf 8255332411) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 43432789811215) (lf 132505178579089) (lf 10469687324) (lf 43432789811215)) (node (lf 4362313753) (lf 827491) (lf 12885688384) (lf 4362313753)) (node (lf 12953460881) (lf 132506990739664) (lf 12953460881) (lf 12953460881)) (node (lf 16980091067) (lf 1056879) (lf 16980091067) (lf 16980091067))) (node (node (lf 12013723795) (lf 16443449557) (lf 15435874334) (lf 12013723795)) (node (lf 127005875298439) (lf 136905372803303) (lf 786510) (lf 127005875298439)) (node (lf 1499191) (lf 68727597867093) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 3187075) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597587) (lf 15638143177) (lf 85771570872336) (lf 1597587)) (node (lf 32437673615379) (lf 14832787659) (lf 133052584837166) (lf 32437673615379)) (node (lf 1941675) (lf 139104396091627) (lf 16912449632) (lf 1941675)) (node (lf 136902151184567) (lf 4722911483303528431672) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10403045515) (lf 495439944778072134) (lf 10201333784) (lf 10403045515)) (node (lf 2080563215) (lf 1135028616360984732) (lf 12482887738) (lf 2080563215)) (node (lf 96218677297294) (lf 7449960495) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826842) (lf 68727329366109) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 43433863667727) (lf 1728595) (lf 131951865233436) (lf 43433863667727)) (node (lf 6509764625) (lf 4353927054535982596166) (lf 133053792796736) (lf 6509764625)) (node (lf 1466419) (lf 1990771) (lf 1466419) (lf 1466419)) (node (lf 139101174472861) (lf 70376932425838) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 86321931657363) (lf 531473140380483654) (lf 16643981342) (lf 86321931657363)) (node (lf 7046897705) (lf 131957033582792) (lf 16241279054) (lf 7046897705)) (node (lf 531455546046595094) (lf 139104933028053) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 1679561) (lf 3178821) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208302727) (lf 15772262603) (lf 105562780467216) (lf 11208302727)) (node (lf 102814874558603) (lf 120960373571738) (lf 105565330604086) (lf 102814874558603)) (node (lf 1548429) (lf 16980484331) (lf 136354877866086) (lf 1548429)) (node (lf 136351858475160) (lf 136905574121688) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 13624369291) (lf 495439394686681102) (lf 136349643374616) (lf 13624369291)) (node (lf 4362330141) (lf 576514084792107088) (lf 128655343566906) (lf 4362330141)) (node (lf 62126769446959) (lf 1974385) (lf 62126769446959) (lf 62126769446959)) (node (lf 68723839311931) (lf 139104664527069) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 79174434898054) (lf 14295916691) (lf 11677319198) (lf 79174434898054)) (node (lf 1315106070263562274) (lf 128108608413863) (lf 1597526) (lf 1315106070263562274)) (node (lf 102816619585683) (lf 134706483585203) (lf 102816619585683) (lf 102816619585683)) (node (lf 12953551032) (lf 8658067521) (lf 12953551032) (lf 12953551032))) (node (node (lf 30238650343447) (lf 1777753) (lf 100067235512366) (lf 30238650343447)) (node (lf 11745452171) (lf 4501501009324950700074) (lf 827478) (lf 11745452171)) (node (lf 100617327796375) (lf 138555110105300) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630279) (lf 3162443) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208417415) (lf 14027432139) (lf 128652524994576) (lf 11208417415)) (node (lf 12550627467) (lf 68725987057693) (lf 126456051843126) (lf 12550627467)) (node (lf 495422350444281894) (lf 16175177933) (lf 136355146301546) (lf 495422350444281894)) (node (lf 67623924949035) (lf 8389615731) (lf 67623924949035) (lf 67623924949035))) (node (node (lf 10537279629) (lf 53331750412361) (lf 100066027552796) (lf 10537279629)) (node (lf 6509813785) (lf 133606435250403) (lf 138550948364346) (lf 6509813785)) (node (lf 16174686383) (lf 4722875450107926020144) (lf 16174686383) (lf 16174686383)) (node (lf 12953559227) (lf 139104597278908) (lf 12953559227) (lf 12953559227))) (node (node (lf 936845489248256140) (lf 14564368595) (lf 1597470) (lf 936845489248256140)) (node (lf 56628540203047) (lf 127008761233574) (lf 16241942642) (lf 56628540203047)) (node (lf 102266796662930) (lf 134156727763122) (lf 102266796662930) (lf 102266796662930)) (node (lf 680003) (lf 8657969249) (lf 680003) (lf 680003))) (node (node (lf 100615582834835) (lf 53332287348761) (lf 13087653934) (lf 100615582834835)) (node (lf 15771984011) (lf 129758144512202) (lf 16241279062) (lf 15771984011)) (node (lf 100617260679318) (lf 8121147447) (lf 100617260679318) (lf 100617260679318)) (node (lf 109964519030918) (lf 3342691) (lf 109964519030918) (lf 109964519030918))))) (node (node (node (node (lf 1597575) (lf 14564335817) (lf 3187075) (lf 1597575)) (node (lf 972878684850667656) (lf 1810643) (lf 126455514972206) (lf 972878684850667656)) (node (lf 1450155) (lf 68727060930667) (lf 16107044960) (lf 1450155)) (node (lf 31339772715033) (lf 7986798647) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 109960827576454) (lf 15906611405) (lf 100065759117336) (lf 109960827576454)) (node (lf 990895282651873420) (lf 16980353181) (lf 138550679928886) (lf 990895282651873420)) (node (lf 96768768688294) (lf 7584210991) (lf 136355683172466) (lf 96768768688294)) (node (lf 103916399648939) (lf 8255266875) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 43433863553039) (lf 132505178546321) (lf 10469769244) (lf 43433863553039)) (node (lf 6509797401) (lf 860261) (lf 126456722931776) (lf 6509797401)) (node (lf 16174817457) (lf 132506990739632) (lf 16174817457) (lf 16174817457)) (node (lf 139100906021021) (lf 1007735) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013756563) (lf 14564368533) (lf 15704342558) (lf 12013756563)) (node (lf 100067236438150) (lf 132506789404873) (lf 15435874382) (lf 100067236438150)) (node (lf 65424633258023) (lf 139104933028083) (lf 65424633258023) (lf 65424633258023)) (node (lf 1859779) (lf 3350935) (lf 1859779) (lf 1859779)))) (node (node (node (lf 106662426919046) (lf 15638012041) (lf 9663922192) (lf 106662426919046)) (node (lf 32437673615371) (lf 1728715) (lf 136351119769646) (lf 32437673615371)) (node (lf 1548465) (lf 132507057873101) (lf 128658296356966) (lf 1548465)) (node (lf 136901614297241) (lf 4722911483302723125304) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476787339) (lf 360331405865566222) (lf 128653061865496) (lf 11476787339)) (node (lf 17044175241230) (lf 53332555800657) (lf 12482953274) (lf 17044175241230)) (node (lf 1450033) (lf 7449927759) (lf 1450033) (lf 1450033)) (node (lf 103366643761306) (lf 4722929499901061333052) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 96216999387275) (lf 63227757764691) (lf 133051376877596) (lf 96216999387275)) (node (lf 6510092313) (lf 4353927054535982596134) (lf 136352327729216) (lf 6510092313)) (node (lf 32439284441139) (lf 4501537042520553046066) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980091037) (lf 8658067577) (lf 16980091037) (lf 16980091037))) (node (node (lf 117108525703317) (lf 531473140380483606) (lf 16912449566) (lf 117108525703317)) (node (lf 1400875) (lf 136355080093896) (lf 16643981390) (lf 1400875)) (node (lf 531454995955236886) (lf 138555110105330) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1745097) (lf 3195205) (lf 1745097) (lf 1745097)))) (node (node (node (lf 10134610055) (lf 15772246155) (lf 9664315408) (lf 10134610055)) (node (lf 10537361547) (lf 1810525) (lf 12214452278) (lf 10537361547)) (node (lf 1941693) (lf 15906726093) (lf 138553901154406) (lf 1941693)) (node (lf 136352328261784) (lf 136905574121656) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 13624500363) (lf 1712209) (lf 138548666662936) (lf 13624500363)) (node (lf 6509813789) (lf 1859683) (lf 131953878499386) (lf 6509813789)) (node (lf 62125695688721) (lf 70926084186161) (lf 62125695688721) (lf 62125695688721)) (node (lf 68723570860085) (lf 139104127525053) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 95667109314694) (lf 16309182611) (lf 12214255646) (lf 95667109314694)) (node (lf 1368103) (lf 127558852821190) (lf 1597536) (lf 1368103)) (node (lf 133603213631667) (lf 133605898215603) (lf 133603213631667) (lf 133603213631667)) (node (lf 12953551024) (lf 8658034801) (lf 12953551024) (lf 12953551024))) (node (node (lf 47830836387863) (lf 53332287348821) (lf 102266258800686) (lf 47830836387863)) (node (lf 15772016811) (lf 130307900334283) (lf 15435874390) (lf 15772016811)) (node (lf 101167352135846) (lf 8121147507) (lf 101167352135846) (lf 101167352135846)) (node (lf 47834058006599) (lf 3244363) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 13355901063) (lf 14832738507) (lf 133050571571216) (lf 13355901063)) (node (lf 837755303000948874) (lf 16980353237) (lf 128655075131446) (lf 837755303000948874)) (node (lf 495422350444281870) (lf 16980484301) (lf 138554169589866) (lf 495422350444281870)) (node (lf 549472143847866410) (lf 8389615723) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 13758603405) (lf 62128917192783) (lf 102265050841116) (lf 13758603405)) (node (lf 4362330129) (lf 128658297348290) (lf 13087801408) (lf 4362330129)) (node (lf 106114751783057) (lf 4722875450107657584688) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187741) (lf 139104060407996) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 936845489248239752) (lf 14832804051) (lf 639006) (lf 936845489248239752)) (node (lf 100617059360903) (lf 1908841) (lf 16644595832) (lf 100617059360903)) (node (lf 133053390700723) (lf 133605831098546) (lf 133053390700723) (lf 133053390700723)) (node (lf 811075) (lf 8657969217) (lf 811075) (lf 811075))) (node (node (lf 100615582834823) (lf 66526963769369) (lf 11677581358) (lf 100615582834823)) (node (lf 102816082649227) (lf 129758144512170) (lf 16643981398) (lf 102816082649227)) (node (lf 1515577) (lf 7986896999) (lf 1515577) (lf 1515577)) (node (lf 1646665) (lf 3211625) (lf 1646665) (lf 1646665))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b611f83250459 0x14be191832509cd 0xb32298c20703e5 0xc9c243453386f2) (w 0xcc424545358a22 0xb4229ac5350646 0xaf416b453781ba 0xb841bc838a8a73)) (q (w 0x14f619183cc8a77 0x14fe0f181e705f9 0x4b2114c22903e5 0x37408e45418202) (w 0x1fc06f817a8a87 0x151603e817881bf 0x13da2a3c2df0715 0x13fa2a4c37906f6))) (q (q (w 0x15262a48515070a 0x152e247837b0901 0x15361bd83890949 0x153427f837d0931) (w 0x1546078811e8a9f 0x2fe06180bf0835 0xeea2a9c15b001d 0xd122aac109021a)) (q (w 0xd9c1ae4557861a 0x24c04b800e8ab3 0x15761ea850c8ab7 0x3a2afc4e1001d) (w 0x135c0074561897e 0x159608781d88ac7 0x44c0eb456783aa 0x12522b4c1cb077e)))) (q (q (q (w 0x11822b5c4c30712 0x75a2b6c4570712 0x15c60e5856f8272 0x7ca2b9c0e102f9) (w 0x61428545758546 0x142a2bbc49b098a 0xec22bcc4f306f6 0xfb40f443b1873a)) (q (w 0x15f60e581d68af7 0x15fe230837b08d9 0x1606234832508bd 0xf9e06a83e707d5) (w 0xe621f5c02d0259 0x2740d7458386ce 0x74c08381aa8b0b 0xcc0d54587837a))) (q (q (w 0xddc2664589835a 0xdf4267458b899e 0xdf4285458d892a 0xe04266458f8936) (w 0x5040e945918986 0x16561b3835a8b27 0xe522cbc2bd05fd 0xf3c285459986ce)) (q (w 0xf64236459b87a6 0xf74285459d88c6 0xf64267459f87ae 0xf6c28545a1898a) (w 0x12922d0c5a107c2 0x120a2d1c49b07b2 0x122a2d2c50d0ae2 0x75a2d3c48705ca))))) (q (q (q (q (w 0x119a2d4c1cb028e 0xb6a2d5c4690642 0x38409645ad81c2 0x1194197845e8b5f) (w 0x117c19584668b63 0x11ac0ab84588b67 0x16d6237839d0742 0x13022dbc39d0799)) (q (w 0xb722dcc4790666 0x6ba2ddc1e103ce 0x3a1f5c0ff07d6 0x9c426145bd88fa) (w 0xd1c10482ee8b7f 0xdfc27e45c18692 0xf6429145c3870a 0x5e2291c59f0a0e))) (q (q (w 0xd2a2cfc07d02aa 0x122a2e2c207041a 0x12222e3c519065a 0x171e2e383270642) (w 0x1726240827b091d 0x172e241832d0a09 0x173608481170601 0x1622e7c1530341)) (q (w 0xbd2015c02b005e 0x6ec1d845d1860e 0x54c1a741bb853a 0x47e097811e8ba7) (w 0x6c22eac0f10245 0xf8a2ebc1ad0212 0x35400083e9080e 0x176e1b1846c8bb3)))) (q (q (q (w 0x11ba168c0d705a1 0xf8c00045db8bb6 0x5340b7400187ca 0xece18383b287c7) (w 0x5b21f2c14d02d5 0x3c424745dd81ae 0x6c425845df8976 0xc0a2f0c14d02a6)) (q (w 0xc0a01ac033006a 0xbfa2f1c02f0062 0x54c0b445e5861a 0x17a60d983bc8bcf) (w 0x5aa2bac29f0ae9 0x54c0b545eb80ea 0x42408781288bdb 0x96613082588bdf))) (q (q (w 0xfe22f8c269077d 0xfd21f6c3ed080e 0x3c408e43f5880e 0x101e183833c87f3) (w 0xe52177c2ef0689 0xbb41ca45f386e6 0x17de18383388beb 0x53e0a781510bb1)) (q (w 0x4820a8c15702f9 0x55c0d8417d826e 0x17e60de81ae8bb3 0x13422fdc3670771) (w 0xd622fec3d307c2 0x45c1dc45ff84d2 0x55c1af4601877a 0x18161bb83cc8c07)))))) (q (q (q (q (q (w 0x181e104820105b5 0x8c2304c3df0799 0xd2a305c325047e 0xc740f9460d85ca) (w 0xe3a2e2c5c5068e 0xf3213fc2e104fe 0xde41e6460f8666 0x184e18982fc8c23)) (q (w 0xbc230ac15706b5 0xce230bc3690622 0x85c1814619847e 0x18762e681d48c37) (w 0x12421f2c3e506b9 0xc442fa461f861a 0x11d41c382708c43 0xa0403c84248c47))) (q (q (w 0x9d424081f90c46 0x121c23a83690c42 0x187e30f848a8c47 0x9c2312c3d7079e) (w 0xf4c30f462780f6 0x156c21d461f87ba 0x1762314c47d016e 0xb7c16645d9820a)) (q (w 0x18b605b843a8c57 0x120c14a84550542 0x120c31484548c5f 0x187c24146298c5e) (w 0x18be10b86288c3f 0x1152318c1f904e1 0xf32319c43b016e 0xdf42438635865e)))) (q (q (q (w 0xe84007815908ea 0xda4247862508fe 0x12441af855308ee 0x11f417b835906d6) (w 0xb5a312c62f0c52 0xd6431281fd0c2e 0x189623e862905ee 0x33c23c818d0c39)) (q (w 0x109423f86230906 0x18861b486210502 0x109423c818b0c39 0xf3230ec0bd0186) (w 0xdac24886238742 0x187422a462986f2 0x264316461d88ea 0x18de0e681d48c5f))) (q (q (w 0x172430e862708a9 0x12040fc848f06f2 0x121c310848308fe 0x180c31484768c3b) (w 0x18861ac8369091e 0x1884313c62708e9 0x11540fc85c9065e 0xde4240848308fe)) (q (w 0xbdc1ac8369091e 0xb6230ec4870c3a 0xd6430b82d70042 0x187c30e4617857a) (w 0x14ca30bc6250c2e 0x121c245853505c2 0xcbc17086188c3b 0x187615b861c8c3f))))) (q (q (q (q (w 0x120a310c2370569 0xf4c241462587ba 0xcf611f833c8c53 0xce231cc2750569) (w 0x74074463b85be 0x9c231ec17702f2 0x18fe212807780ee 0x11f430b831703e5)) (q (w 0x18661ee86188c2f 0x1202320c1f904d9 0x10ea321c487070a 0x11e2322c0b70146) (w 0x7ca323c0c303ae 0x11f418b864984a6 0x8fc15a46178c2e 0x11e406784248c97))) (q (q (w 0x7a2326c18d031e 0x840fe43f187e2 0xb5a327c2d705b2 0xb941ca465185e2) (w 0x18e611f86388ca7 0x161a32ac5750bf5 0xbb41cd4587831a 0xe5c0c782848caf)) (q (w 0xe8407d84768cb3 0x7cc10a8301079a 0x12041c2853508fa 0x121c30b848b0c4a) (w 0x120c325847e8cb7 0x17ec2fa829704ea 0x189432d849106ce 0xad22fac48b0c2e)))) (q (q (q (w 0xd6232dc23f07ae 0x7e4299465d86ea 0xde41eb838a8a67 0xadc29943d785c2) (w 0x120410a82fd08fe 0x14d42fa848f05c2 0x7cc24386170916 0x9141a4453388fa)) (q (w 0x17d602282308a6b 0x8ca32fc62b0689 0x8dc1228411008a 0xe140fc832f0cbe) (w 0xadc240847f08aa 0x7a232fc21505fa 0x197c29943ed87da 0x121c30b847d03e6))) (q (q (w 0x11e40a584108a67 0xe5232fc0c30182 0xa0431f46618c56 0x7e4330838504ea) (w 0x11fc22a8385065e 0xda41ac82b70902 0xce231fc533090e 0xa7c1dc43098612)) (q (w 0x187c1d6853a853f 0xf6424143ad8cb6 0x7e430e83588a77 0x18ac1a3461d890e) (w 0x524243848f06f2 0x1874177824b0c3f 0x7c423f832f03f2 0xadc240848f090e))))))) (q (q (q (q (q (q (w 0x185c299863f06b2 0xa4c08586448c3b 0x191622a82ff05fa 0x92c32282b70c3d) (w 0x7e41d6848b05de 0x1724243847f065e 0x9a41b584910906 0x14ec240861d04d6)) (q (w 0x185c29981f1091e 0x8540f942ef8c7e 0x193c2e48546875b 0xda4247847d0a96) (w 0xaf41ac83610906 0xbf423e83ad05de 0x14ce1778617057a 0x124230ec2e50689))) (q (q (w 0xf641e9848f06ce 0xaf41ac85330906 0xf441e642ef85de 0x5e400e81768a67) (w 0xb060f382c08c3f 0x7f2038c06300e1 0x78c10c41fd83c2 0x9660f282588433)) (q (w 0x84a163c2c705c5 0xb2418541db83b6 0x7760ee82508427 0xce2069c0d30575) (w 0xe241e6425187ba 0x3561f480d48577 0x7a2171c3ef03d1 0x102417141e987e6)))) (q (q (q (w 0xc2e20283f085c7 0x34a0f4c40303d1 0xafa069c2c503be 0x79c00741df83ce) (w 0xfa622e800e858b 0x3a1f7c4d9001d 0x136c00743f189ba 0xbbc23e864887e7)) (q (w 0x1016072815c8807 0x9ba113c2270691 0x97c2ff440980f6 0xd6c130835e84bf) (w 0x136e03d816a89b3 0xf322ffc32b0799 0xdec1e6463f8a96 0xd14089834a8c8b))) (q (q (w 0x196e08b83bc8c93 0x75a329c3690ca5 0x90c2fa46618392 0x198e1ba835c8beb) (w 0xf32332c0e502f5 0x7041df466786fa 0x19ae1d383cc8cd3 0xf32336c39f0799)) (q (w 0xc1419c466f8706 0x19ce08683028ce3 0x3a33ac3250799 0x190424346778032) (w 0x19e6126826c8c83 0xf3233dc3a30799 0x19d4245467d874a 0x1a060de81d68cff))))) (q (q (q (q (w 0xe041e64683828e 0xc441a346858902 0x151e2a383448d0f 0x752344c3710771) (w 0x11e421281cd0316 0xb1a345c0c3017a 0xaac0f940ed81da 0xf9c20042a98552)) (q (w 0x10060e681d6858f 0x10ea346c14b03ad 0xd12345c0b70d16 0xd1a100c2050402) (w 0x1972347c3490412 0xaf417e4691857a 0xd1c0a4824a8d27 0x7bc0f88695868a))) (q (q (w 0xd841c582df0d12 0x18d234bc48f0772 0x1840ee46998a96 0x1152030c26d04e2) (w 0xb9c29c40ad815a 0x88410c41dd8c2e 0xefc08485968d37 0x19e432e469d861a)) (q (w 0x185c0ee81ef03ea 0xaf42e4854b0902 0x1a7e19584890d3a 0x8ac11e83ed00c1) (w 0xbbc0ff81e887db 0x9b4030824d07f6 0x186246847b090a 0x14e412b81fb0b79)))) (q (q (q (w 0x100c0f782e70cba 0x165c3498037042a 0xa5c15e869d0d3e 0x1a5a0f4c32b0912) (w 0xa5c0ffc491061a 0xe321fdc5c90a96 0xb8c1ff838b01da 0xcd423d848501db)) (q (w 0xcac188848885c7 0x8dc2a343358c7e 0x191c22a43ff86c6 0x8ba2a3c301020e) (w 0xb8a056c271015a 0x4242a3422f86c6 0x84405642e38602 0xffc11781f705c6))) (q (q (w 0xa6c2e4854b0902 0x7a41fd848f091a 0x121c31f832b0912 0x1a22056c3350d32) (w 0xa64248830d0d3a 0xcac24480ad04b6 0xa5c34c84870c7e 0x3b2056c54b0cfe)) (q (w 0xa40ed41e986c6 0x9b2014c233045a 0x8f411c81e9049e 0x76e15a832f0456) (w 0x1214195848903fe 0xd34245848f08f6 0x152c33a8481079a 0x18842ab41e9815a)))))) (q (q (q (q (q (w 0x1224248857505ce 0xcbc19581db090e 0x123c23d848508fa 0x152c33a848b0902) (w 0x152c1e681e9015a 0x8f419780ec83b7 0x19e434840ed8472 0x3b611580ed04b6)) (q (w 0x8e4076836507d9 0x1204247847b090a 0xcac244869d0922 0x12342a586750916) (w 0x3b6197848703b6 0x1a4c0f4c2150805 0x77629c81dd05ce 0x2b605680ed0569))) (q (q (w 0x802076c1f50cf1 0x3b434882ef061a 0xaf40ee80ad04be 0xcbc19584870912) (w 0x152c33a848b0902 0x152c1e681db091a 0x1a440f782ee815b 0x2b62e480ac83b7)) (q (w 0x9041a481490821 0xfea0fbc30d046e 0x12341d18489073a 0x17240fb82b5015a) (w 0xe8c244839d0922 0x11e20fbc0ad091a 0xa5c0ffc0c30ad2 0x172415a839d0922)))) (q (q (q (w 0x8fc22a80ad091a 0x1a4a0fbc1f70916 0x8ae15e82018ce6 0x8b60fb81db051e) (w 0x7fe11681ff08a9 0x76e0ed828d0455 0x8b616e820505b1 0xd641da82890d25)) (q (w 0x1864245422f857a 0x14e40ee830505be 0x8bc14680ed0d26 0xf1c1e481ff03b6) (w 0x7dc2e48481015a 0x76e0e283be81db 0xa520eec2190442 0xe7c24881dd0c5e))) (q (q (w 0x115424483a708ee 0x6ba0eec0ad01da 0x27414a8037038a 0x11dc1cf849103ba) (w 0x2b40768489074e 0x55c0e281ac83bb 0xef41aa81ac83ff 0x7fc2048474845f)) (q (w 0x774126829108aa 0x7dc2e48481078e 0xe9c23b839f0922 0x77605680ed0912) (w 0x12440ee82a70c65 0x2b40768489073e 0x776087868e81db 0x124422a868b0c4d))))) (q (q (q (q (w 0x7e41e384770742 0x1a2c1ba41ff890e 0xd7415f82ef03de 0x7fc23e81570c06) (w 0x12042e481f701da 0x11543138455015a 0x7e42e480ad078e 0x7de24080ed090e)) (q (w 0x7da0ffc2a70c59 0x3b424381f90cf2 0x172424080ad078e 0x6b41a983ba815b) (w 0x81c106855681db 0x8e6108852c83ef 0x1aa11ec095035d 0x14e4243406b80da))) (q (q (w 0x93e07d83028483 0x6f412dc0fb035d 0x8ee11d830884bf 0x5da146c2e70c91) (w 0x2b4241430982ae 0xa9415081f2815b 0xd5633982fc866b 0xd7601483f50af5)) (q (w 0xd96243837f0c69 0x8fc24582eb0aad 0x8407343b5846e 0x7ca1f6c2d905ae) (w 0xc4434a43f585d6 0xb942f981ef03e2 0x12041c080ad0cfe 0x80c32743fb891a)))) (q (q (q (w 0x197c1a343ff85ae 0x7ca204c48305ee 0xb8a208c2830502 0xb941ff84090622) (w 0x19fc056848308fa 0x1234240838107f6 0x6440ec42e388aa 0x1234171836487f7)) (q (w 0x98c111853085c7 0x10261c0848084c7 0xd1a298c3730731 0xc3417283bf021e) (w 0x123420480ad0cfe 0x151e0c8839a8813 0xb8c246840906c9 0x115424182e303fe))) (q (q (w 0xcac342848c85c7 0x184a171c2e30912 0xc540ed4365842a 0x124423b848903b7) (w 0x6bc03381608813 0x10222a5c1ab02c3 0x12341ce83a50746 0x124422a848303fe)) (q (w 0x7fe24682e3073a 0xb8e18a81cf077d 0x102619783250b4d 0xb94245823f0bed) (w 0xe143498486891b 0x9740f982150902 0x11f410682ef0c2e 0x11f415e83fe8af7)))))))) (q (q (q (q (q (q (q (w 0x7fc2bd86430b4f 0xba40f4822a8af7 0x12041c2848703d3 0x16f407e83028b93) (w 0x5c41af8257051e 0x95c1af45f38736 0xb6407285f28bef 0xe1423a8487057a)) (q (w 0x15ec2e484810712 0x19522bdc1ff015a 0x9422e4c47d0c2e 0xe5a309c23f060e) (w 0x81c14646218c9a 0x72c0658478851b 0xeea313c1cf0876 0x184c245462d8ce2))) (q (q (w 0x2b2317c2df05ca 0x197c2e246338c9a 0x18cc1cb836908aa 0x7fc23e86390916) (w 0x1244317838908ea 0x12242408385090e 0x2b424183cb0af6 0x8fc18282508c5f)) (q (w 0xb942ba848b0bf6 0x94623e82df041a 0x121c31783670c42 0x12041c4838508ea) (w 0x7fc1e58483015a 0x8fc1e5863a8c5f 0x15ec24483070906 0x188631080ac8c6b)))) (q (q (q (w 0xa5231cc07f0cc9 0x7b400480930432 0x28a31dc2850102 0x7cc2de803f012e) (w 0x18ec141807d0106 0xd4c0bc817701ca 0x18841b4839307fe 0x121c1c4847508fa)) (q (w 0xa7421d8481070a 0x7fc2bd862f052e 0xfe31a8483015a 0x12041c4864d08e9) (w 0xffa2dec483015a 0xfc2de839706a2 0x12041c2848708fa 0xfe31a80ad03fe))) (q (q (w 0x20c08781110155 0x5dc072863b0b8a 0xda41c9835302f2 0xffc1c484750c42) (w 0x121c01f848b05ca 0xa7421d8481070a 0x120c2bd862f052e 0x124423e80ad03fe)) (q (w 0x9741a886588107 0xb941ff828d0106 0x11d4243803f0916 0x12442408389070a) (w 0xfe05681ff08fa 0xd9c041c65b0bf5 0x18bc14b803f051b 0x123201fc1ff015a))))) (q (q (q (q (w 0x10ee24380ad05be 0x11d421d86330735 0x2b424083850712 0x10ee1e584890922) (w 0x121c17485750105 0xd9c1ca8481070a 0x11f42bd803f0876 0xfe24180ad03fe)) (q (w 0x10ee244839f0bfd 0x93410a86930c81 0x11d617786170806 0x102423a866d0911) (w 0x9d401f80ad041a 0x115223ac48103fe 0xbbc141842500ee 0x9d401f867904ea))) (q (q (w 0x11d42d3848703f2 0x10ec24081ff015a 0xf32177c03f0922 0xc542fd443b807e) (w 0x17241da82b5052e 0xbbc05682750906 0xc6c1a243b583fe 0xad411b823f0916)) (q (w 0xbbc13a848304a2 0x122419580ad03fe 0xa5c0414251876a 0x7fc177836704a2) (w 0x19e41ac4083815a 0x20c24382bf03f2 0xbbc1b383b50902 0x2b40ff847d04ea)))) (q (q (q (w 0x7e41204083807e 0x7ec2f9424183ea 0xaf432782d907da 0x102424384890a72) (w 0x94623e832f0656 0x1841fb82790615 0x121417982410052 0x182014c34d08f6)) (q (w 0xd341208029055e 0x20c128843a8053 0xd72030c0ad03fe 0x192c13c82770476) (w 0x8fc0f4848703f2 0x944248847b090a 0x7a6244848105be 0x185c10a80fb0601))) (q (q (w 0xce211dc2eb0806 0x122c11f81e90756 0x122412882df0476 0x12441d08477073e) (w 0x8ee01e805883d3 0x151c23c80c308a9 0x1204325827d084a 0x20c241806103d2)) (q (w 0x6aa120c0ad03fe 0xbfc1a38353021e 0x122c1ca831101f6 0x11dc1cf84890482) (w 0x1840f484910742 0x2b40ff84830106 0xa6412880288483 0x122412084810536)))))) (q (q (q (q (q (w 0x1840f48491073e 0x2b4241803f0106 0x189c316402983fe 0x102416f8483047e) (w 0x7fc0418367072a 0xeea01fc0ad0052 0x122c31380618636 0xa41b38483007e)) (q (w 0x74a014c0ad03fe 0xe1c1e6403f837a 0x2b617280e88107 0xd220f4c36d03e5) (w 0xfb20ffc3110292 0xec2120c39b031e 0x6340ea425186c6 0x9e604e85d884ef))) (q (q (w 0xd6214bc36906b1 0xb94120429984a6 0x7c418c86888537 0xa6014847e855f) (w 0xefc1de831903d1 0x7a623e82eb0396 0xad618d81470691 0x7ca15fc1cb03a5)) (q (w 0x72c11183bb04d2 0x11f4104834103d2 0xbbe0a3834683d3 0xc2e1dc82630729) (w 0xeea177c31b05dd 0x189401443198226 0x124431480288673 0xad40f482ee8683)))) (q (q (q (w 0x11e41f0848283d3 0xce4245834103d2 0x14ec24741e98052 0xdca014c02903d2) (w 0xad61cb81e984ca 0x1942177c2b7059d 0x3fc0d74339857a 0xd7615e83028683)) (q (w 0x124a1b1c321080d 0xe7c1d943ab8742 0xece04c81ae8763 0x976132825d06b1) (w 0x1a1a1dac0510255 0x50c09443f785ca 0x97615e825c8807 0x4b2204c13d0251))) (q (q (w 0x198221dc12b020e 0xf841e64475828a 0xffc10681f288ef 0x6aa23dc2bd04ba) (w 0xd2223fc1af00ce 0x55c2844485821e 0x12261d0839d0962 0xbd2064c0c90871)) (q (w 0x177416e448d81e2 0x14ee10e824a8923 0xd7a2bdc065001d 0x35c0b745a782ba) (w 0x172607382dc8b7b 0x176625880f10a09 0xcea2eec1370239 0xae416745f385be))))) (q (q (q (q (w 0x6400d82dc8bf7 0x185e0a6819e8bff 0xd3a18fc31f077d 0xd9c30a434f8572) (w 0x188617583448c2b 0xc0c0d382870779 0xd64034815d051e 0xc0a0d3c36706b6)) (q (w 0x188a110c2ff0442 0x134207462587a2 0x10c20b4627808e 0xcfa021c62708be) (w 0x83417644178486 0x116c06084148c4f 0xa3c1274629898a 0xd64034815d049f))) (q (q (w 0x22c221462d86b6 0x1862317c4ad08be 0x22c2264619864a 0xbfa319c4b708d2) (w 0x45c0d746358622 0x13422d463b85fe 0x8e4181463f8982 0x107c09f84cc8473)) (q (w 0xb404d83e8883f 0x6bc09481270032 0xb433b464181e6 0x11fc321c129024e) (w 0x9a41b84647835e 0x19261df82698776 0xdd2325c13d0c85 0x190a326c35b09b2)))) (q (q (q (w 0x8b40fe409b8136 0x131c0fc84c28ca3 0xc5413481da8cb3 0x7142a541db838a) (w 0xdc62f8837084d3 0x3dc2f8c31505fd 0x3cc2f781ae8cb7 0xdbe1b8836e8cbf)) (q (w 0xd1a1b8c2430465 0xd9c1dd4665861a 0xc0e08083028ce3 0x4aa17ac2b705e9) (w 0x4aa339c5ff01c6 0x15ec33ac017003a 0xefa33bc17b02ee 0x3ec22c46798aea))) (q (q (w 0x19fe1cf83a108ce 0x190608b81130c81 0xe62342c0f70c69 0x195a313c3970c4e) (w 0x189c1b9826503de 0xcfe193833e84cb 0x115a313c1f10495 0x11842bf8389031e)) (q (w 0xece0e383b28caf 0xd1a344c1c103a5 0x15d41dc468b85ca 0x121618d84848d23) (w 0xc6c1df82a70191 0x774123840f08c6 0x32c23141dd8636 0x73c0e5843908b6))))))) (q (q (q (q (q (q (w 0xc6c22e81dd0cf2 0x1a5612381f283bb 0x15fc1c282e508c9 0x80c29c469788c2) (w 0x8140fe4203841a 0x140ac80f707da 0x183c22a4205857a 0x11bc2da83cf01ee)) (q (w 0x94c1ac836b02ba 0x7ec2bf821503e6 0xaf422e820507d2 0x3ec01b846d08be) (w 0x7ec12b83e8840b 0x8141af84d9075a 0x81615e845d006e 0x85e12b821707d1))) (q (q (w 0xc34234823908c5 0x7bc0fd82170cba 0x81417f845f03ea 0x18d41784239857a) (w 0x117410282390c9e 0x4343494205857a 0xaf410282008473 0x7ec10b8200840b)) (q (w 0x8e41104201857a 0x117410081f3075a 0x8061028369057a 0xfb4010815907d1) (w 0x5ec0ae402185b2 0xe440fe8005003e 0x3ec07b802105aa 0xda422e81f30442)))) (q (q (q (w 0x7e15e835f040a 0x1a1423485810a65 0xe241d082bd0042 0x154c0ac845908ae) (w 0xba40fd846107d2 0x1174100835f003e 0x7e2378205057a 0xaf41ac828f06a9)) (q (w 0x15542cb401f803e 0x186a010c367062a 0x814010801f01fa 0x5c41cd401f857a) (w 0xfa2010c2e9045a 0x80603481fb880a 0x13641ba82e90759 0x3f422e820106b6))) (q (q (w 0xea407d810d0d26 0x7c29c82bd05ba 0x140ac85c88403 0x17dc0fdc2dd03f6) (w 0xaf407d80fd01ee 0x7741a44205803e 0x16c2ee840e842f 0x82410783e90bfe)) (q (w 0x11a41788205064e 0x8042378367042e 0x11540fd835b06be 0x41c08580f701f6) (w 0x35c07780fd021a 0x7c29c82bd05ba 0x42e15e85f101fb 0x806070864102b9))))) (q (q (q (q (w 0x16c207804302f9 0xb7406b81fb0bc6 0x115419382bd003e 0x103c09b833a82fb) (w 0x55c2e485ff00b6 0x80422a832702fa 0x824107837506b6 0xb7416f82f103de)) (q (w 0xf44182801f0a72 0x464089846f08d2 0xaf407e82ff0216 0x7cc1b4829880b7) (w 0x14e422e805b05d2 0xaf407e8221003e 0x16e15e80fd0c6a 0x42e15e80fd0c69))) (q (q (w 0x4de0f783690671 0x4dc32e82e903e5 0x11740348359062a 0x88417f801f0a72) (w 0x42c02d82bd01fa 0xba418a837480b7 0x16c1ad84d903e6 0x14e407e82ff0442)) (q (w 0x7e22e82bd003e 0x16e22c83a108dd 0x14aa07ec18d007d 0x42e2cd850d07b2) (w 0x4de2fe855d0989 0xe6a0bec20905e1 0x4e415f41fb831a 0xbe01781268403)))) (q (q (q (w 0x5ec0bb806502c5 0x81609c81d880cb 0x4aa11cc1c903a9 0x3fc2bd402f805e) (w 0x118a129c1ad035e 0x2fe05f840f01a2 0x3461d0854f0799 0xafe0dc808b0341)) (q (w 0x154216ac32d0799 0x79c1614339865a 0x101605f86288587 0xd8a14fc36b053d) (w 0xf3c128436387a2 0xec61e883b084a3 0x123220bc325082d 0x9f403b448d874e))) (q (q (w 0x9f61e7860480ef 0x12321e7c37d0921 0xcac309448d865a 0x9f61ce827c8923) (w 0x188a26cc3250be9 0xf741e643d587aa 0x15461c0867a8a57 0x157628680b708a5)) (q (w 0x27e0018005013d 0x49a112c2250495 0x342b0424b821a 0xb7c167457b8016) (w 0x58c00280e88b37 0x13c40fc851682c7 0x177600b817a8b93 0x15ec0ac80f5001d)))))) (q (q (q (q (q (w 0xce01986428af7 0xb6616c822d05e1 0x11fa16ec65105b9 0xa9c1de447f81e6) (w 0x85a2f1c38d06c2 0x3dc09342178636 0x17de01681ae8beb 0xefa07ec14701f9)) (q (w 0xa7423145fd8636 0xc6c1b78060853b 0x181608681aa86df 0xcea2f9c5f3072d) (w 0x4e401f433b860e 0x18a60de81d48c27 0x254320c1c3035d 0x19460ab81aa8c9f))) (q (q (w 0x55c184801d02f1 0xc261498300803b 0x1772342c28b035d 0x81c1cd45dd8032) (w 0x55c1b942078412 0x6c401685ee8413 0x17be09e812686e7 0xba1b9c3730355)) (q (w 0x44c3244693821e 0x5de07081768d33 0x117a0fdc2b503f5 0x1a7e22a869d8666) (w 0x119a191c32308c9 0xe741cf846b003e 0xe5c0f4839a8d43 0xcc4196850e8d47)))) (q (q (q (w 0x1a9e15c848c8d4b 0x74a354c2e507d9 0xe5a355c1cb028e 0xe942e746ad86ce) (w 0x1abe12281f28b9f 0x1ac61c380dd0bcd 0x1aac1a3839100c1 0x1aae18d81cb028e)) (q (w 0x1ace1d283a30969 0x5aa35ac3870a25 0xf3235bc1530706 0xe0c2f346b987b2) (w 0x2e405e841a8bcf 0x129406e85148173 0x7e402682348d77 0x1ec0b646bd8662))) (q (q (w 0x17c607d85f08d7f 0x1942360c0ef0239 0x34c167465181f6 0x1392167c3fd01a7) (w 0x13409046c38666 0xcc41e646c58666 0x1b2630784e48d8f 0x1b2e231807b09e5)) (q (w 0x1b361c1838909f9 0x1b3e199832d09d1 0x75a183c3070919 0x5c409346d1827e) (w 0x7ac32e46d38356 0x75a0f5c1e703ca 0xcbc119465d828a 0x90c20346d583f2))))) (q (q (q (q (w 0x4041d9424387a2 0x1b5e19083cc880f 0x60e0c4818307cd 0xdca1f3c39f0dad) (w 0x4142c2437381fe 0x1b3415e84f68b0b 0x40c09446d7870e 0x189619086248db3)) (q (w 0x236dc5ff05b9 0xb941cb4001811e 0x13cc06184c2811f 0xf2c2e846dd88c2) (w 0x1b861d084768dbf 0x1114371c1390cc1 0x1b7423084f3016e 0x104432981f28dcb))) (q (q (w 0x1b9e3068245048e 0xd2a15fc3a1057d 0x15d2374c20f0416 0x6407546eb8d1e) (w 0x1bb636683cc81d7 0x292054c1190151 0xd9c1de40a580da 0x1bc618a86708ddf)) (q (w 0xe9c1d284f909fa 0x1bd61c386c68de7 0x67a37bc33309c5 0x1bdc24046f982ce) (w 0xf4c06846f78dca 0x1bdc257850109e6 0xf4c31184ae81a3 0x1be409146fb8a02)))) (q (q (q (w 0x138a37cc5010742 0x120437c86fd809a 0x126437d84af0dca 0x69404680008df3) (w 0x36c0b380d901aa 0x11cc27a84d30246 0x6dc24c83a10902 0x120437d86f90dfa)) (q (w 0x625785010dca 0x13cc28083d30c45 0xba41f6408d895e 0x18b41b4822103e6) (w 0x2341c386d709ee 0x407780f109f2 0x120424c84af09aa 0x34437684f30dca))) (q (q (w 0x126427983d30dee 0x118425785010742 0x23604585ce8003 0xc4c32a40d18372) (w 0xf3206ac2830822 0xdac14c40d98dee 0x36e06b822d03e6 0x3620b3c2bd034d)) (q (w 0x13cc27f83d90a9e 0x1a3c14f86ae836f 0x11820dcc30d0692 0xc342e040498092) (w 0x1240a7813109f6 0x48c08e8011025e 0xb2c23984f509a6 0x51c332401181ba))))))))) (q (q (q (q (q (q (q (q (w 0x47616f82e109f6 0x13e406e801102d9 0x53c02584608023 0x13d426981230092) (w 0x37427f818908e6 0xf241d3819d0022 0x1b9424080010a9e 0x5a2008c499095e)) (q (w 0x120424c80dd0a9e 0x460db80110dca 0x11cc27a8183059d 0x126408e801101ba) (w 0x1b7400086e50902 0x13e41e4854f09fe 0x12bc0db83a5074e 0x12637e84808023))) (q (q (w 0x84427d860b09c5 0x48c077835d0bca 0x13e415e83c909e6 0x12e1d284fd074e) (w 0x118402480010902 0x6dc257801109ee 0xaf41b280db0dca 0x13e427e801109ee)) (q (w 0x13540db83a7074a 0x1262008c001095e 0x13ec1ee83270106 0xc1424640838d56) (w 0x36e15b81cb0ce2 0x185a098c4f90b2a 0x40b384f901e2 0x4c43728481095e)))) (q (q (q (w 0x1b7404184f702ce 0x1b94240800109e6 0x12643768011095e 0xf743728481064e) (w 0x400886ab09f6 0x1bca041c4f30dba 0x4404181318396 0x4636e8001095e)) (q (w 0xd34179811d01a5 0x13cc35c84fe8107 0x572069c331070e 0x53e1ac811d80d2) (w 0x14ac27d416d8b2a 0x13cc00080d30d56 0x126419883870dba 0xef2069c6e50902))) (q (q (w 0x6262ba81f306d6 0xd9c27c80db02d9 0x1b9424084af02ce 0x13dc0db86dd0002) (w 0xf7406c40d381a6 0x40db86ab09f6 0x1b3206cc4f30dba 0x34e24c80d901a6)) (q (w 0x5a40c183fd0105 0x126423984f501ba 0x622041c4fd09f2 0x12402580d7045a) (w 0x13dc15e836508c2 0x1b9424084d50106 0xf240d986dd0002 0x13e4008819b078e))))) (q (q (q (q (w 0x34c1d284fd074e 0x4c427f4011895e 0x12bc36e80d30022 0xc341a440018002) (w 0x41c08983008023 0xd2c18e83f48093 0x91434a404b8692 0x19da069c04b0107)) (q (w 0x36e07080d9805e 0x13f2098c68f0cf1 0x3842fa416986ee 0x1bbc10682a882db) (w 0x4a20c1c5830d5a 0xb1c109418981ee 0xb9c123834a8337 0x6de170833e833b))) (q (q (w 0x63c17482830735 0x88623a86dc8427 0xa661bd83810a4d 0x4a211ec0ff0479) (w 0x3fc027829f8276 0xb2e08681ae858f 0xcb42a842cf822e 0xb9e196866c85c3)) (q (w 0xc8a179c1c30359 0xc4e2d58469003e 0x128a18bc3170601 0x146a18ec3890702) (w 0x14da191c39f073a 0x7c2d8433f83f2 0xe2426d434b8b66 0x45c087868a86bb)))) (q (q (q (w 0xff610a841087eb 0xc5a0a4c14901a5 0x13aa239c21501f6 0x1412240c32b0642) (w 0xe7c253448d873e 0x134e1e88506895f 0x13561c483850939 0xa7a26dc33308ed)) (q (w 0xc9c275429f81e6 0x13c09444e38666 0x13f607d863489eb 0xa4295c6cf0799) (w 0x16ae08683be8a6f 0x119a2d8c0f9035d 0xc9c1968469061a 0x18160e286048bcb))) (q (q (w 0xecc15381c70b55 0xd9c18285f28b57 0x43434286008be7 0x4d42f94601838a) (w 0x58608681608be7 0x182e1df828b0359 0x4d419e4617838a 0x185e3028616867b)) (q (w 0x4c2165c1c50595 0x71416581af020e 0xa2c0e285fc8c47 0xbe434d45fd8c46) (w 0xefc12c8295006e 0x71c04c83bd0dde 0x132a01bc3b3054e 0x19ec28242f98c32)))))) (q (q (q (q (q (w 0x130402384148767 0x55c16586488c33 0x1872165c1c5035a 0x1794234846503ba) (w 0xaea0eec3270662 0x85c23443278666 0x1a2a332c12f026a 0xa9c1714225844a)) (q (w 0x35606a858285c7 0xc04008868f0a75 0xb941cd4677861a 0x1a561c484768d0b) (w 0xb5a0b0c1610c09 0x152a0f0c1e703c2 0x58216bc16701f6 0xda34dc3bf0dde))) (q (q (w 0x16c2052c2a7014a 0xf405345b1838a 0xb3c07d82fe8daf 0x21413380708dcb) (w 0x41c02c4267810e 0x8c2ee8641007a 0x190607c86408bbb 0x187c0bd801504cd)) (q (w 0x14ec1a4401580fe 0xe8425b42678d1e 0xc4114453b8a4a 0x8a602f805d004a) (w 0x28a033c0670a89 0x21a150c2a100de 0x84c107863d02ea 0xe6c1cc836d03e6)))) (q (q (q (w 0xc7a107c18f0822 0x192155c1cf0556 0x73c155820f0306 0xda40324183831e) (w 0xa041cd8399015a 0x1472056c18f01a6 0x1b2401440d38bbe 0xc7e2798389041f)) (q (w 0x4dc0e382a70d35 0x111c285849b063e 0x158a18fc0c3016a 0x167c04c85dd0c82) (w 0x2fc223831f031e 0xc7e061850b016a 0x15162c4861f001d 0xc7c1bd83db041d))) (q (q (w 0x1432107c0c309e6 0x16c218fc4890b56 0x181430543db813a 0xe7c07d85048913) (w 0x1624052850c8b13 0x5aa052c099035e 0x6b40a680a50aee 0x70c24d8099078e)) (q (w 0x111c279849b00f6 0x296061820f016a 0x264052831f05e5 0x30c10780b5088e) (w 0x5ae3048506814b 0xf32107c1370799 0xe2410742f38b42 0xefc18d816a841f))))) (q (q (q (q (w 0x111c10782a7039e 0xccc24d8389016a 0x83e09b860e82d7 0x4cc28386e70835) (w 0xc7e26b812f026a 0x16260c786390159 0xf42e682a10759 0xa410784e4875b)) (q (w 0x60c179420f8186 0x5ac19984d7041e 0xa427980a509ca 0x83e06180b5088e) (w 0x158c1b182370451 0xeb403685070a0a 0x28c0878117015a 0x156c01e80a70542))) (q (q (w 0x84c31c831f066a 0x60c28185090a1a 0x15e41c28381031e 0x2d405f8447041e) (w 0x135c01484e502d6 0x2b606180a509e6 0x143405a82e3088d 0x2b41d383a10a0a)) (q (w 0x29606180a50962 0x142a056c2090731 0xffc14d40bf8cce 0x117c1f0832682d7) (w 0x6ba107c46108ae 0x32c21c80990d82 0x119406e845f0666 0x115c237820f0d42)))) (q (q (q (w 0x83e052845508b2 0x16ac114c0cb0871 0xc7e1d1846a8537 0x83c22c80a50535) (w 0xb9c233420f814a 0x15140ab846a8537 0x167c230845d0702 0x136c22f42e7831e)) (q (w 0x11742a285b5064f 0xb9e173818f0b3e 0xb9c2bf83e10535 0x26412d429b88de) (w 0x96e06584390536 0x5a614c816909fd 0x11aa14cc1570911 0xf84233829905c2))) (q (q (w 0x16141f4429988c2 0x63c2cf8037002a 0x11a419e845e802b 0x192418285e5061a) (w 0xf8414c80150ca2 0x1164052845504b6 0x11ba00ac0a5041e 0x11841c483e10cda)) (q (w 0x85c233832d08ae 0xde09a8469025e 0x115a107c0a50d3d 0xc240d7425b8d2a) (w 0x14d214cc67f0622 0xa6412d42e1861e 0x2942378461041e 0x115409a8469006e))))))) (q (q (q (q (q (q (w 0x91c33c420f814a 0xdc1078011061a 0x116422e8469081e 0x540998135025e) (w 0xe3a008c0a508aa 0xe2419f403784f6 0xe041ce8326841f 0x11bc14d865108d6)) (q (w 0x29422a846108b2 0x29422a86650022 0x70c21c4011802a 0x29422c80a50196) (w 0xe1c24c40118022 0x144a00ac4d509ee 0x91e2e184f70702 0x96e34e86e108dd))) (q (q (w 0x119c1d286f108d5 0xf840ee866b079a 0x6141f085e283bb 0x4c20c2c45704f6) (w 0x61436e4299861a 0x96c0ee822908da 0x61600880a508aa 0x44052825b08a9)) (q (w 0x8a422e818283bb 0x8fc0db425b8332 0xefc1538228836f 0xf840db8469061a) (w 0x11ac00f846508be 0xa64234422988ce 0x119c114812f026a 0x11b423b83a7074a)))) (q (q (q (w 0x115422e869d04b6 0x7740c28011014a 0x83e15b820e830b 0x11ac00f81a708ca) (w 0xe9c1d2846708be 0x1b7434e845708ee 0x29422a81dd0022 0x119c06a846a8453)) (q (w 0x63c23b83a7074a 0x77434e845d0452 0x8a605284550022 0x6dc234810f042d) (w 0x7c232845f07c2 0x103a0dbc46708d6 0x4d409984690372 0x119c23581b7025e))) (q (q (w 0x11b423b83a7074a 0x115422e869d0452 0x7740c28011014a 0x6de08482fe830b) (w 0x4761ac811d06b5 0x6e60f381e306a9 0x11942348589081d 0x4cc22e856d0afe)) (q (w 0x29422a812f026a 0x440cc86dd070a 0x17cc32a4133830a 0xf841b3808f08d2) (w 0x84c32b845d0796 0x10120eec56d0afe 0xebc182861d048a 0x23c1cd83610822))))) (q (q (q (q (w 0x15fc22e83c70d2e 0x85e1c284650cae 0x11a41d882b106c5 0x77423781b5042e) (w 0x1194235801f08ce 0x1b741c283810266 0x44052845507c2 0xccc1fc4011830a)) (q (w 0xb940b5401f89ca 0x5ae08b82fe8267 0x46052801108c5 0x1861b383f500c1) (w 0xb94186830b0aad 0x6162b583cc814b 0x11e20dac1c505ad 0xf8c2ca41dd8dea))) (q (q (w 0x133c13d8270842f 0x130403d8659042e 0xe8c26884cd0986 0x13240ef81dd073e) (w 0x131c06e838708b6 0x1bd426341dd88f2 0x17c42544217892a 0x83c0d384cd074a)) (q (w 0x1964138827b099e 0xe1c19884c50982 0x125422d807b098e 0x71c07641a7842e) (w 0x2bc05b80890882 0x69e0d384c281db 0x1ec06e838702dd 0x534107835e838f)))) (q (q (q (w 0x1964139824d038e 0x133426184c100f6 0x85c0d384d1073a 0xcc422d84c503ba) (w 0x1254263838708f2 0xacc36a41a78022 0x130c32c807b04e2 0xe1c22d84c10c7e)) (q (w 0x69c2628495098e 0x6120d3c01108f2 0x71411741c78022 0xd9c1ac8291050e) (w 0xe9c1d184a9099a 0x4423c832d038e 0x77616a8478838f 0x130c03d860101d9))) (q (q (w 0xe9c25482c306ce 0x13142b581c703ba 0x18fc264845b092a 0x1102076c01108f2) (w 0x12a42d581c7816e 0x11e419683cd074e 0x3b4262845b0b1a 0x612076c0110992)) (q (w 0xe7c0088479065a 0x4426480ed09a2 0x6162dc83cc81db 0x13420eec3ff0481) (w 0xe941ce84a90be2 0x7cc23984a8841f 0x18b426883690742 0x61410784cd02ce)))))) (q (q (q (q (q (w 0x12fc2b581dd05d2 0x59e00880ed034e 0xaf426683830309 0x125407681a702ce) (w 0x6d4268420f8022 0x83c1d2839d0952 0x69c0b382bd099a 0x6120b3c01101da)) (q (w 0xb8c22041858b1a 0x83e22d84c5016e 0x18fc05780890dc9 0x130c03d82bd08f2) (w 0x1334254849508b6 0x83c268839d0742 0x69c0088167030a 0xadc2e9408981da))) (q (q (w 0x29605283610d52 0xb0c05281b50951 0x132c03084cd0d52 0xf0c09b85a107ba) (w 0x12540d380890782 0x22600884bf098a 0x11e4198837f0cf5 0x18fc23c40a58022)) (q (w 0x11e436384c6815f 0x12a430a84d081db 0xe1407683a7073e 0x22405284cd0986) (w 0x440ef84c9098e 0x11e4198867a814b 0xcc4308416786f2 0x180c14882ca830b)))) (q (q (q (w 0xe9c1cf84a909a2 0x77c0b384cd030a 0x132405284cf0112 0x29600884c708f2) (w 0x8fc17e83110995 0xcc435e82330422 0x130422d84c503f2 0x2bc261801108f2)) (q (w 0xb0400880a5098e 0x12a40ed84d0815f 0x15820b3c3a5073a 0x12a400e859f04f2) (w 0x35400ec4d10742 0xcc425f8385079a 0x4423c84c3031e 0x1cc2df40d58112))) (q (q (w 0x155c1058086830b 0x7cc26582df03ee 0xd841b583d70716 0x614136824d06b2) (w 0x7e41bc84bf06ca 0x21e13d84c1098e 0x6162608631098d 0x61403982d102f5)) (q (w 0xde41988087056e 0x9ec26084c703f2 0xa241df401d803a 0x61617e81b7010f) (w 0x15541dc82890601 0x134418a838d06c2 0x9ec26383790742 0x173414981b0834f))))) (q (q (q (q (w 0x12a40ab865101f6 0x3b400e817f034e 0x3542678379098a 0x22426380a5015e) (w 0x44261801108f2 0x6640c181c6803b 0x17f425440a5897e 0x4dc25f845b014a)) (q (w 0xf7426580890b42 0x7600884c5003a 0x16e4052c5510999 0xbe2057c4c30992) (w 0x195403082df060a 0x35625f84c50d5a 0x35c2e2812f0d89 0x23c1cd82db06d2))) (q (q (w 0x7425f847905ca 0x116c2608089031e 0xb7c24840ed8022 0x60e26084bf03ba) (w 0x158404e80f90361 0xc1c25481570b3e 0x3b42658183056e 0x7f405780d509a2)) (q (w 0x18e41098479098a 0x1304044801d031e 0x4ca057c0110992 0xf7426580610586) (w 0x12fc26280af026e 0x180a030c01d0022 0xeb436b40af849e 0x101422083350ab6)))) (q (q (q (w 0x184262845b016e 0x18e41098011097e 0x186044801d031e 0x296264832d0149) (w 0xe9c25481570c2d 0x130c1bd80a5079a 0x18426785a10112 0x4423c84c9065a)) (q (w 0x35632284c2814b 0xcb403084cf0b42 0x294268839f08f2 0xbca052c0110992) (w 0x1842c580ed8b72 0x133405281670022 0x3b20b3c01100c2 0x18426784c306f6))) (q (q (w 0xc540c240618022 0x2bc25440ed857a 0x18407684d10742 0x59c15e80890022) (w 0x1582008c0a5003a 0xdfc24e401d812a 0x1ad425140618706 0x22629b806180c2)) (q (w 0x1acc25c83a70a35 0x2be083854a814b 0x2940e080ed8d12 0x5ba0b3c0110112) (w 0x4234818380f6 0x128406e84b702a6 0x7040ea418587ba 0x14842888185034f)))))))) (q (q (q (q (q (q (q (w 0x6161ee80610d56 0x54c000818308d9 0x60e1ec85a30976 0x4bc0a580430241) (w 0x149c0c180438d12 0xf640c285230d76 0x18401486cf0022 0xcdc353412182ce)) (q (w 0x141c24d80dd003e 0x1b2c0b7401f8d56 0x7c0d384b08307 0x3740a98182803f) (w 0x10c25841838936 0x37400f85230306 0x141424d85090a06 0x1b3c00881670242))) (q (q (w 0xf3200fc0610052 0x10e03086cf014a 0x4860e081610c91 0x148c0b0c1cb06dd) (w 0x644090804302cf 0x7e0148011003e 0x147a021c2b50a8d 0x60e1ce81218746)) (q (w 0x61628d866d0a51 0x61400f81830111 0x7c03080290d9e 0xae42cd80428113) (w 0x14a428f804381ba 0x1b3c1e984a70a2e 0x60e085819100c2 0x126c28480430a05)))) (q (q (q (w 0x42c0c881830a0a 0x44030801f0112 0x14da00fc0290d9e 0xc740004043814a) (w 0x64434c40618086 0x2260e081d703aa 0x60e18e83830931 0x18603080890021)) (q (w 0x127c28f83830b6d 0x2bc0eb41858d9e 0x18433d8184834f 0x69a030c0290d9e) (w 0x60c0304185837e 0x128c366804280c3 0x2dc235404380c2 0x1840218185089e))) (q (q (w 0xe8c33740438022 0x10c282849b0a12 0x1472021c0290d9e 0x18628f85190d56) (w 0x54c31b86330349 0x1aac25084b701e2 0x7341b741838322 0x9642f481a2830b)) (q (w 0x27c22882950116 0x141578219030a 0x8b416e85750006 0x403d816f01ae) (w 0x137c29185df02a6 0x60c2ce84a50976 0x1841e183c10052 0x10c1ee83d907a6))))) (q (q (q (q (w 0x27e00882c3003e 0x138408581330a49 0x149a0b7c3d307ba 0x5bc04f85210d56) (w 0xb0c00883dd07b2 0x69204fc043003e 0x111c23181838116 0x3c41e081910c6e)) (q (w 0x60c22341a382a6 0x68c2918463030a 0x14240a980f10782 0xf4409985068307) (w 0x60c099c50d0216 0x135c282849b0962 0xb0c0148011013e 0x5ba04fc043003e))) (q (q (w 0x7c04f80430112 0x3b2044c0110586 0x148a076c1c10322 0x4cc0e080ed06de) (w 0x10c04f808909ae 0x7e00882c3003e 0x15a2021c1cb03a9 0x153c2954089854e)) (q (w 0x10e0c88042813f 0x27e0148011013e 0x3b625d83a70a39 0x4ce23383a708b1) (w 0x5be05b80c10819 0x72c32e41838266 0x27c0448183030b 0x10c29140898022)))) (q (q (q (w 0x10e00880890b52 0x15a4083828b0bf1 0x10c044c1c103ae 0x51c1fd40438022) (w 0x68e2b38010813f 0x153c295803701d9 0x45c1a382df0002 0x68c0bf814703ae)) (q (w 0xde0148011013e 0x42a0d2c3a10969 0x10c0088037013e 0xe9c1cf84bc806f) (w 0x75408783fa813f 0x6c600881a78322 0x6d61ee83d30a49 0x2aa0eec2390021))) (q (q (w 0x29a050c0a10516 0x5743318291050e 0x444050806f00da 0x4433081dd03a2) (w 0x2862ae846e80df 0x127a0eec1b50a6d 0xf920fbc493074e 0x7dc03d826f049a)) (q (w 0x774076813304f6 0x77c2d340ed82fe 0x7f402b82db0012 0x17402f801301ce) (w 0x7bc0f882f10492 0x4076837504c2 0x60c29b40018a9e 0x76408a800081cf)))))) (q (q (q (q (q (w 0x6d42a780e703ae 0x153c03780e7028a 0x6d40d8801f0022 0x1462000c043006e) (w 0x4201bc4b701e2 0x18a2037c0010d06 0x6d41e640e78322 0x119c1cf846e81db)) (q (w 0x3b20d8c16f0307 0x6bc04c81b10a9e 0x39c0de8145020e 0xa436780110d02) (w 0x6021806f0002 0x126c1fd810b017d 0x106c02383388087 0x16a4021812f0296))) (q (q (w 0x14aa021c4b1074e 0x19c4285852306fa 0xe9c2be81cb0226 0x13ca023c5050962) (w 0x11c28686250712 0x4425880430a0e 0x139400f80290d9e 0x7e000849b0a0a)) (q (w 0x4bc0a282430835 0x1a0c28381bd03ae 0x1b3c00880890a1a 0x428284e50052) (w 0x3242074001803e 0x62c2b3401f82de 0x11aa000c0110002 0x99c2e64043874a)))) (q (q (q (w 0xa7412840478622 0x11bc21c846d08d6 0x18bc2e784ec80df 0x1341184099892e) (w 0x2fc04c84ac817f 0x8dc10882bd00de 0x4242e686350b82 0x644330831103fe)) (q (w 0x1be0a581d70366 0x2661d283a10a51 0x26425e839d0971 0x1bc02381d68133) (w 0x401481a30b52 0x11e00881470022 0x165c22180d109d9 0xc440eb81090392))) (q (q (w 0x117c27884e7028e 0xccc19884ad092e 0x42d48029008e 0x9412440478022) (w 0x16602e8059043a 0xb0414781ef0cc5 0x5f410e82db0492 0x4c00d815d00be)) (q (w 0xc402b80050032 0x4542e681b700b2 0x40eb81cb022e 0x440d18191008e) (w 0x111c059841a8027 0x72400dc01f08c6 0x4e008801303ae 0x16601484e30799))))) (q (q (q (q (w 0x7441448293014d 0x440d180490222 0x15a202fc0010026 0xe8402c406f8512) (w 0x12c4285850d06fa 0x17c037801f0936 0x148c00981450092 0x40d18191008e)) (q (w 0x1240eb40138022 0x40de825f0526 0x3a000c0130022 0x4e0bc861f00fa) (w 0x44000818b0ac9 0x44000818b03aa 0x460de865c8003 0x11e06180bd0855))) (q (q (w 0x16606180cf0845 0x30405e81450815 0x2f405b842080bf 0x108c063843880df) (w 0xc7c233406f80de 0x2fe02f81d68167 0x3340eb8145081d 0x11c22d40c78846)) (q (w 0x75c02f80c68193 0x1ba02fc11b0002 0x17c08d80010392 0x304066842280bf) (w 0x103c05e840a818f 0x406440c7818e 0x692064c05f0236 0x5c0a840cd813e)))) (q (q (q (w 0xc8c0908528819f 0x27c066851e81a3 0xddc1bc8512813f 0x39e1bf8526819b) (w 0x3b625e80f10a3d 0x33606680e70a29 0xbb40f7820d0a61 0x192073c18d03f6)) (q (w 0x1902088c63d02c6 0x1aac0b04115812a 0x52e1c486be8243 0xe320b0c2c90335) (w 0xcb42ea416387b2 0x5f61ce853282df 0x12b20cdc1ef0c4d 0x10a20d1c4b303f2))) (q (q (w 0x10a20d2c433074a 0xd620d7c42f074e 0x55400741b183ca 0x144419784ea8393) (w 0x16ec06d41d18a5e 0xcbc27241dd81c2 0x1ba401341f78a06 0x7e60588446804f)) (q (w 0x11620fdc32b09cd 0xe9428440438086 0xe9c28241ff8962 0x4e406d420b8962) (w 0x85e02786d8841f 0x166023805908b5 0x2dc22080910039 0x7240d6401d88b6))))))) (q (q (q (q (q (q (w 0x71e0e3845a835b 0x1332081c1030c35 0x10e20e4c4c90746 0x32e0e380cb0186) (w 0x71e26080c308bd 0x86626380c308c9 0x244114c0c307d1 0x158200ec0cb003a)) (q (w 0xca426440918452 0x13c2014229898e 0xfbc19483f2845f 0x6b61a081ac8463) (w 0x143a119c3b70dd5 0xe8c21941fb83f6 0xe840d14237885e 0xcbc27442398b92))) (q (q (w 0x119a0fdc1fb0652 0x133211fc4650652 0x132426384a90d4e 0x90e1d084f08483) (w 0x7606580950039 0xa8402e80250d5d 0x8bc01d804f0056 0x169a012c1430016)) (q (w 0xae0f381e5001a 0xee24083250a31 0x31c21680b908c5 0x2560e384e480bb) (w 0x2e628280c30991 0x2c422d40c788ce 0x10820e3c4410856 0xcac26441e58176)))) (q (q (q (w 0x88c11342458982 0x13a210fc21f0092 0x79201dc4810076 0x2d423141e5816a) (w 0x2d606584c5088e 0x88e272832b0a09 0x1a3a0cec1430339 0xf842654227861a)) (q (w 0xf64277424987ba 0xf64282424d89ca 0x66401480f101a6 0x108c06284388333) (w 0xed2062c1c703ca 0xf4c27841c781c6 0x134c28641e589ca 0x30c23641b5836a))) (q (q (w 0x30c22b424f8a16 0x1a4c1f542518936 0x6c60f381b084b3 0x4a2025c1470095) (w 0xb0a094c12701d6 0x71c09382dd01ee 0x1374107425b8276 0x634284805f0052)) (q (w 0x91c36684a3099a 0x30c235416982d2 0x91e0008432841f 0x97e30e81130c19) (w 0x5a6284820f02d1 0x1332019c0090065 0x2dc061844f0802 0x1240878086841f))))) (q (q (q (q (w 0x5c41b94087862a 0x324262426184b2 0xe4409e81108193 0x4461a4861d068a) (w 0x4f401486190671 0x20c33c868f025e 0x131412484bf0222 0x168409b83bb06da)) (q (w 0x4f400041118952 0x19e434782070326 0x61c0b04207897e 0x1ac4120842b0302) (w 0x87c09e80290002 0x188426381f30436 0x125410383490c3a 0x133423884bf0752))) (q (q (w 0xefc262824907ba 0x168409b83bb06da 0x44426441618952 0x19e4347808702c2) (w 0x4dc2628249097e 0x4462d081370ce2 0x12fc088828b0c45 0x4dc1df84c50492)) (q (w 0x54c1a784c88223 0xd9c04184cd0cee 0xf0c1e0836106da 0x92425f81370b42) (w 0x3ac0934161898a 0xe640c980010812 0x5940b083b904c6 0x12a40878109097e)))) (q (q (q (w 0x9241fa84c7038a 0x4dc08885a1098a 0x1a3c25f869081d7 0x4442628249021e) (w 0x17ec2644161826e 0x1334032867701ae 0xdb41b383910106 0xb7c075849502c2)) (q (w 0x7141fa8347098e 0xf141e18109021e 0x12fc08884c50492 0xa12032c5a1026e) (w 0x19424240eb8002 0x4dc26282490222 0x1884087867880cb 0x135c09b85a10692))) (q (q (w 0x1941f083df0a0e 0xdb404184048223 0x4441ef850709ae 0x1941f085a1026e) (w 0xee408782328107 0x135c28380830776 0x4dc03283e107be 0xf7c18d850680cb)) (q (w 0x20e09b8065098a 0x194041831b0491 0xb940f04065826e 0x44603283cc8107) (w 0x4de186853f0cf1 0x4aa0b0c6010ca9 0x3dc0b541658272 0xd0c169812682d7)))))) (q (q (q (q (w 0x111405b84f28303 0x11820c3c22108c2 0x61c20c84f30182 0x28e03680a2830f) (w 0x3cc0de81390c8d 0x81e208858283c3 0x86e08986710a95 0x7a604781e90d09)) (q (w 0x75a10fc3310a85 0x11c2624221820e 0x1940b3810a808f 0x8ce18d813082cf) (w 0x9da120c3c70dbd 0x1b4a124c18d0aca 0x184c09c80f3037a 0x5142fb805284c7))) (q (q (w 0xfc30981bd020e 0x94a01fc173002e 0x2c00b80db021e 0x834056402d805a) (w 0x55c35182ed03de 0xb42f7817300a7 0xb607f817502e6 0x11f2056c0650cf5)) (q (w 0x2b41f940db8606 0xb1402b8303015b 0x15e1f785c307e2 0x15c118833101b5) (w 0x55c01f85bb07de 0x3c0f182c502ea 0x150423e403f82aa 0x15e1f782310662)))) (q (w 0x36e0aa80010101 0x36c18181650159 0x16ec1f785c300ae 0x55c1f882c502ea) (w 0xfc0aa800f03c6 0x7f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(8,12953542801),(9,7158165463548002771082),(10,15436529783),(13,1278096),(14,864793943195304033),(15,10470162529),(16,75264155684704996470218931),(18,72844237699357020280463499),(19,1085464276884332678),(20,1425454),(21,133603750527158),(22,5111783770783819447767049402704011),(23,96768768655499),(25,873795096478441611),(26,129207784136843),(27,8855491099955487432747),(29,16108044399),(31,6899906540715606360198),(33,133053390217246),(35,105563317338143),(36,15772238001),(37,9187564032779745771713),(41,623997044287575755326850785459),(44,12886147169),(45,138550948356126),(46,1245328),(47,12952805423),(48,8633945489401927565418),(50,1572993),(51,828762947153240211),(53,63475173277808086433841299),(55,10470228065),(56,116560246309013),(59,4353868498392762802201),(65,136905372786883),(67,16980467889),(68,16980123835),(70,4243021385370123362333),(71,1121530463808970936),(72,864771402066083937),(74,1572942),(76,138554706968699),(77,7158178970498392998043),(79,138554170097787),(80,16912711804),(81,8117274542246364078220),(82,133056611958907),(84,8744747586220979339412),(87,1089974476467519665),(89,133056611442718),(90,1573020),(92,128655746220063),(95,869298092376858655),(98,12886179992),(99,15705047146),(100,12885426223),(101,12886179937),(102,136355684073591),(103,8965959893569615552647),(104,138554707361915),(105,9150639005139001606187),(106,7084126252135101612096),(108,7158165463547868733606),(109,6899906540717149970566),(111,828762948495417479),(115,76171514204273412018806967),(117,119311240331438),(118,9298212957725321977899),(126,1121528811319943351),(129,129207784300683),(133,16913465473),(136,105561304514670),(138,12550643851),(142,1099011914909302966),(143,797197610338566158),(144,139104463233217),(148,1035927981665935530),(152,9335137998562622144688),(153,128655343706142),(155,1139543212648104124),(164,1121528812595069073),(165,391843957598109727),(167,9003105606937009897651),(168,1094477526070509718),(176,76473745668185915821408443),(177,4464643554371925901368),(179,16644980865),(180,16241320050),(181,129207784415407),(182,1058472918307438767),(183,481917598876090382),(187,1040432681274720431),(190,563014832325795950),(192,72846377854976078946623658),(193,138554169581598),(194,16980123793),(195,86),(196,129204428857486),(204,9150638998538911440939),(205,14295900304),(206,1085494517279613073),(209,1035930174715650106),(210,1089973374606598168),(211,16711688345),(214,58639839069354977142194310),(215,1053944577587634200),(216,16376553667),(218,16913399937),(219,129758144512189),(220,1925315),(221,38690238436167346182168605),(227,1040428282691068039),(228,1089999765570019392),(232,16108011631),(237,1139547061408850107),(238,1040432681274704047),(239,15705358563),(240,106665581437103),(242,16912490574),(244,9298280542513911357624),(245,138555110088899),(251,15435948128),(252,85768349671449),(253,15705358447),(254,13423403142),(255,133053390217312),(256,139101174431919),(257,1094503917571219657),(258,12953518255),(259,76473745663660875314561177),(260,9298262511619103187123),(261,128655343706208),(263,9335142469171531227167),(265,1121523314298642585),(267,1058442681200550027),(268,126456722931809),(269,76473745415953549154984106),(271,463901001410535466),(272,12953551019),(273,15704383584),(274,75264524642100620440240272),(275,1139543212648112304),(276,1053968769527701568),(277,133606435250378),(278,127008761258150),(279,1085463728873414795),(281,1139543209896542384),(283,1089999762885664792),(284,9298194943326745714759),(285,792719855811936392),(286,846779546028187787),(287,128658296397854),(288,4612222008912633413674),(289,138546720129083),(290,128655746261056),(291,133052584837144),(292,16711688375),(293,130303940485286),(294,16644055118),(295,16643981377),(296,12214345782),(300,102816082608267),(301,1089998115162079377),(302,1094503917571219669),(303,136905372786896),(304,842274847426207883),(305,106115422937263),(306,9298280542513844240568),(308,1139543759182545066),(318,68727597850734),(319,316949224417041257691416559641),(326,139104933011676),(331,1121529913046376658),(335,102816082436238),(336,959353042628714636),(340,1139532215182966941),(341,16980222109),(349,576527829895405623),(351,562982392370028573),(352,16242229475),(353,16242262243),(355,102816082436235),(359,15906332826),(362,576527830432440367),(364,1117024664487215270),(366,127008760971398),(368,1085496716571312273),(369,16980467869),(375,8375353294700285845542),(378,8375371309099063795754),(393,133606769811486),(395,129206375235754),(396,139104597016753),(410,121509458231453),(413,38690238422653799192395824),(421,16308363294),(426,15772434634),(430,391843957598208031),(440,4169459600052776476686),(469,837769594638655542),(473,8633652752127278039136),(487,69823804902845401987997718),(490,563014831989858363),(493,16980074635),(499,576529479699931243),(500,80273610948638),(502,1044962122311057582),(505,1053922586415644778),(506,136905372786877),(507,1121528814138876080),(509,136902151110809),(510,9187537013930425073817),(514,1573008),(515,1139539910891790493),(520,1121515617918664857),(523,4722875446807444717585),(527,8929021365024385925136),(541,11745411214),(570,12953297041),(573,8966176092743431454914),(575,103366643802259),(580,139100838912178),(582,128651250065504),(599,1135007169910759478),(620,508950193568473105),(634,792729753094332555),(638,132506923581627),(657,16644964481),(662,508960089509019718),(668,1094503917638443206),(669,1135039059975954544),(670,576527830432489575),(675,1121523865061171353),(676,16644882551),(677,1089974476467519658),(678,136351656632407),(681,8965991420966902775942),(684,1139547611231568050),(685,106663165255814),(687,1134987379708313724),(688,864771402066083904),(689,80273610948704),(691,1581240),(693,105565331054656),(694,12214788126),(695,12953551023),(696,16980123823),(697,1040432131183337622),(698,139103053611202),(699,1116998272918749241),(700,16643973216),(701,601696894284350887331099623488),(704,16107036702),(707,1121502422638190770),(711,136351656632416),(712,133053792837696),(713,1085473625686343855),(715,1094504467595583658),(716,1139547611231748312),(718,16644055070),(721,136351656714294),(722,106111194365998),(726,1044962120432017583),(727,1040432130981970062),(728,139100771532939),(729,15704383518),(733,15503745190),(734,752166012648308758),(736,1117025214578606256),(737,16241320039),(739,131957100232815),(741,128654538301536),(742,15772238013),(744,37783433377478385054007338),(747,12550815898),(748,1053944573828915243),(749,1135043453391888414),(752,6272586602632224104499),(755,517946396499173414),(757,4353683833214512390169),(758,4353949547791953354774),(759,132502896591014),(762,129204428857510),(767,127008760782983),(768,139104597418171),(771,127007620407462),(779,16980074674),(786,563014832191529019),(789,8596714223584733315142),(790,1099011915513610422),(794,132506923581610),(795,139101174431901),(796,1040432681274515591),(797,1058470169796755610),(801,7158129430352400441490),(805,8892204438074390962322),(806,1135043461848514738),(807,102815746990219),(809,9187573055923462799573),(813,139103993348271),(815,102816082509966),(820,1139540462862344379),(824,1139547611231781052),(825,1040455770549117063),(826,96768768532615),(830,576525631207882811),(832,12953542832),(833,16174817467),(835,132506923630768),(837,1121528814205984944),(838,132504104698001),(849,1135044011537268920),(850,128658296397871),(852,9187564043226314096814),(853,139104932995265),(859,517946396499173398),(860,549505682912428129),(865,7449870383),(872,106115489980561),(877,127008760971407),(881,12953444509),(887,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082678,get4 s2082678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e23483dd08c5 0x11a056c14503b1 0x16421684630176 0x5cc02e80ad0177) (w 0x5a201fc03f00fe 0x2b61e6807f8702 0xfa087c3b30a11 0x3fc2f7414587b6)) (q (w 0x206208808082cb 0x55404081f101d5 0x5d40b2800b0006 0x55c0a286a305d6) (w 0x442040c03f02e6 0x6ec22441118d4a 0x5a426385170a06 0xa403281110b86))) (q (q (w 0xb0431a80d101fa 0x204327839906c2 0x55c0a281e901f2 0x5d401f817302ca) (w 0xc04e81ac8103 0x3e6014803f0016 0x5cc01685af00a5 0xb601f80ff0102)) (q (w 0xfc07c81a90b61 0x36a016c029005a 0xb408d803f0006 0x13e409a833a805b) (w 0x18ea01fc50109f6 0x3a201ac105006a 0x312029c17b03d2 0x14c0c6818f022a)))) (q (q (q (w 0x14e0ab802d0006 0x1c41cc80850509 0xd24016819b0412 0x1a8c167802705d6) (w 0x4540b8864b027a 0x14c07f822f02ca 0x2c001815502ae 0x9840708264804f)) (q (w 0xfa029c15704b2 0x1fc261807f05be 0xec1e680650076 0x1a8c014806501a2) (w 0xb4c01a824902ae 0x55c0b880e90d46 0xe01380530006 0x5ec0c7818d0189))) (q (q (w 0xe01681150006 0xa4072805f0ac5 0x3f4073800302f6 0x5540ab818d005a) (w 0x1b0c13e400384c6 0x17c28585090a1a 0x98c0ab80030052 0x122c13f84868007)) (q (w 0x42478483084a 0x17c0874027819a 0x171c16c80cd004e 0x6340ed81670586) (w 0x484131817f02e2 0xe001856702ae 0x6f424440278b0e 0x15e41e6402d8006))))) (q (q (q (q (w 0x1414016850d073e 0x6ac07d805f0b96 0xc0138263037a 0xc016810a8007) (w 0xe1318029004e 0x7a013c28706b1 0x1bc0c581d9027e 0x6340ec402d8dc6)) (q (w 0xde429e40358272 0x49c1d080e10a06 0x4e40e581090a1a 0x148c28580030962) (w 0x75c0168507006a 0x5b4111403f8272 0x72c119405383ee 0x14c1e6810b00e3))) (q (q (w 0xb426b81390af2 0x143201ac035007e 0xfc01a83a100e2 0x4e401684d70962) (w 0xe8428b402d8006 0x402e40358966 0x14e02f8462807f 0x172038c1f90859)) (q (w 0x17c000807108ea 0xb6016802900a6 0x34c0cc83d90961 0x93435581e480a7) (w 0x17e1e9846e80bb 0x194c04782810325 0x10ea03fc14906d2 0x20607082dd0bfe)))) (q (q (q (w 0x33a042c3670631 0x7141de40198032 0x3160868268811f 0x782066c0e30459) (w 0x8da067c0a509ba 0x2cc0678001017a 0x30c0e440cf8a12 0x33e0598509019e)) (q (w 0x19a415380b70895 0x141405980a501a2 0x342069c0cf0746 0x2e406980a5018a) (w 0x31606783a30166 0x29406280030171 0xe05980cf0746 0x1322052c27b02c5))) (q (q (w 0x2059c4a9074e 0xe9c25840c582ee 0x33e05980b90186 0x34620983a70839) (w 0x34e21f83a70895 0x34400081cd0da1 0x2dc06081af01a6 0x82c09980cf017a)) (q (w 0x34630b80cf813e 0x33a069c2210355 0x36e06780d3037a 0x60c072c0c30a19) (w 0x39e06d80d109a2 0xe7c06880b90305 0x157a068c0db01ce 0x134206dc3f3073e)))))) (q (q (q (q (q (w 0x39605c839f01ca 0x192073c36706b1 0x2c019405d80ba 0x3a619283708067) (w 0x1fa07cc37b0d71 0x25c012407f8106 0x20e257849e804b 0xa204bc48d0a19)) (q (w 0x106020804d0312 0x12c207ec2df082d 0x118207fc50d0742 0x1c2082c465070a) (w 0x3dc094407180de 0x140048054821f 0x17e02f8462800b 0x34a088c24f099d))) (q (q (w 0x14414f40d3837a 0x7402c84050002 0xfa00ec5d701a6 0x85a01fc4750dc6) (w 0x8a41e640598276 0x405e81a481a7 0x83a08ac1ff0086 0x48606080c3083e)) (q (w 0x12a421f81910c6d 0x2dc0d28121074a 0x10c04c80c3017a 0x129a021c11503fe) (w 0x10442a340998756 0xd9c0d88574822b 0x3440ef814e8243 0xe8421441338086)))) (q (q (q (w 0xb3401a4135886e 0xf1c1e482b7057a 0x8e40c34145813e 0x10c0fa85390293) (w 0x90c256414f813e 0x13841d084aa82ab 0x11d406184a882c7 0x7bc15680c10826)) (q (w 0x30602d80ff03da 0xd520b2c35306a9 0x5161cd82df028a 0x63c07b80490251) (w 0x10fa0b3c09f0002 0x12ac0608335016e 0x8e2060c05b01fe 0xaf406741698456))) (q (q (w 0x10c0608367004e 0xc542e6867082db 0x61c0b681a282e3 0xba40b8813282db) (w 0xa0c1038599031e 0x12c422c80770852 0xf1c0b682a30242 0x3041b384ab030e)) (q (w 0x5c2060c2890086 0x48606780430512 0x4ce1e380770269 0x5b611c80ff00b6) (w 0x16c0b8c0bd0269 0x5120b9c12101fe 0x61c115823902ce 0x10c0908289013e))))) (q (q (q (q (w 0xa94050414582e6 0x58c0b981450822 0x30606083a10242 0x1ec04c816502f1) (w 0x16c0c3809f00e6 0x104410a82710086 0x9d40b1809f0726 0x3fc0c38077026a)) (q (w 0x59a039c05b078e 0x4d4039839707fa 0x8e402d80ff00ee 0x58c04f83c7030e) (w 0x3ac07b831680e7 0x104410a82810506 0x5b203bc09f02c6 0x27c03b828504ba))) (q (q (w 0x80c03940778086 0x1dc021809f041a 0xba40a74073830e 0x5c203bc1870472) (w 0x26607f805b0002 0x3fc02d8133030d 0x1012090c07701d7 0x10411a41338276)) (q (w 0x26409081150266 0x85410881630792 0x27c03b805b02aa 0xbac296853a8083) (w 0x55410880770082 0x524315404181fe 0xadc15e8395006a 0x1040f9829706d2)))) (q (q (q (w 0xf1c1e48215051e 0x10c04f816300e6 0x61c0b480ea806b 0x10601a8043013e) (w 0x12432180670251 0xe641a8829501ee 0x41aa82bd02ce 0x58c03980350082)) (q (w 0xa340608043013e 0x1ba01ac0c10086 0x10623180bb037e 0x10602081d70175) (w 0x106020813f0175 0x10e05a813f0d01 0x8e02880230475 0x8f409d847f07d2))) (q (q (w 0x10602080430386 0xbfa021c18f0c71 0x16e1a383490302 0xf32033c1290001) (w 0xf4c0304073848a 0x5f2030c06507b2 0xc94221407786ee 0x91a03bc45100ee)) (q (w 0x266284846b017a 0x113a060c227026d 0x30c05b84cd0dc6 0x26623585090132) (w 0x17ba075c26b0151 0x136420a40ff81c2 0x116c024813b0422 0x132c07081270982))))))) (q (q (q (q (q (q (w 0x3fe016810101fe 0xc40708049024d 0x12601685610b5e 0x124004813b00a9) (w 0x3dc07085af024e 0x2400b843a8013 0x19f2004c0e10ae6 0x132c2608099064a)) (q (w 0x3fc2548065027a 0xb42c8802d08f2 0xb423c80e10bea 0x49c339857a8093) (w 0x165a07fc0e1005a 0xaf407f81070226 0xb423c80490012 0xc03280728013))) (q (q (w 0xb42c8802d0012 0x3c03e81968093 0x4f40174073805a 0x35200bc01700aa) (w 0x19400b81510166 0x3840248009048a 0x5e01684cf08f2 0x97c09e86070449)) (q (w 0xb423c80e1002e 0x1561208624802f 0x42402a83bb09a1 0xadc254824b06a6) (w 0x19d433980190ae6 0x49c01780ef0ac2 0x24264847901c2 0x6601684cb0092)))) (q (q (q (w 0x1054265806501f9 0x16b40fa80e880ab 0x132c23c812f00aa 0xb420a84c1002e) (w 0x1600b80050032 0x142d781070255 0x16016847901c2 0xb422d80450981)) (q (w 0x160168005082a 0x14016813b08f1 0x132c2e884d0802f 0x434084868b0ce2) (w 0x3bc0ee84c900e6 0x15cc00480d1048a 0x15840ac82dd056e 0x12fc093802f0092))) (q (q (w 0x1400b81c701c2 0x10c2002c02d08f2 0xf641ee84350d56 0x126a004c3d3086e) (w 0x10b200bc4a107ba 0xf742ec40098012 0xa402986ab006e 0x14141ee80608033)) (q (w 0x12c41e980ec806f 0x3c408d80650032 0x1a0c0324019806e 0x70410d81d6808b) (w 0x6402281b50a46 0x660778065005a 0x11603280890369 0x12628183d30a2d))))) (q (q (q (q (w 0x192029c1bd00c9 0xf4c25340098012 0x156032802d0936 0x6d4030c14700c9) (w 0x19401680ae8167 0x148c042815f010a 0x2cc0308065005a 0x2be18282f480c3)) (q (w 0x168c0c3835d0b39 0x5fc0a6802d0d56 0x2ce030806503a6 0x57403482f501cd) (w 0xf043388305008a 0x148c0168037078a 0x2240af406980ca 0x6401680b300d2))) (q (q (w 0xf0c2f5406980ca 0x644004805f00aa 0x1940e9817f0216 0x1860348061029a) (w 0x1aac2ce804d00b9 0x1340f2406980ca 0x1a603480b380be 0x35625883d90975)) (q (w 0x1840d98019033d 0x1aac06a83c1029a 0x35603080650382 0x5bc06e83f50091) (w 0x12f2073c0550216 0x182074c4b107a6 0x39c074405380a6 0x18403480d500a6)))) (q (q (q (w 0x72c0da4053806e 0x14e030805300ca 0x1aa40a380af068d 0xb41e283c105ca) (w 0x2cc091406180ca 0x154030804901ba 0x46c1e280370216 0xd7c04c40378032)) (q (w 0x135c1ec84de80c3 0x2be0e5806480d3 0x1672044c08900c9 0xc6c01b404d809a) (w 0x2cc08f81308167 0x640578069078a 0x13401b80650d56 0x17403280370d56))) (q (q (w 0x12dc1ee84b0806f 0x11341ee8446809b 0x140c1ee851080bb 0x1941c881d48167) (w 0x87c05983ed0632 0xb0c0978019005a 0x19408d8037010a 0x156414386ee8033)) (q (w 0x2142f68098810b 0x224026818700f2 0x74c0bf81910012 0x14c03283c30032) (w 0x1940168017006e 0x148c03281cb006e 0x6601b81b5006e 0xde26b83d309c1)))))) (q (q (q (q (q (w 0xc4416081b703a5 0xe440f98369028e 0xdc00c82eb05ca 0x1a1a029c0650d56) (w 0x14c03cc065028e 0x17340e940538032 0x1e40258391043a 0x14c0f88065028e)) (q (w 0x19435580370032 0x74c0848634806f 0xbbc03281470032 0x1e416f83c50786) (w 0x51c345804901ba 0x1aac02a80190622 0xf0c177404b80ca 0x179c04c4053878a))) (q (q (w 0x14c27e862d01d2 0x12406e804b02fe 0xc4403c868b05be 0x1aac02a8037028e) (w 0xde00c8065005a 0x640e5808703ad 0xde01b81b500ca 0x19405781470181)) (q (w 0xdc29180190216 0x50403481308033 0x19400c80290a46 0x2201bc5230636) (w 0xa410081910162 0x12603280370032 0xa9c14686b70131 0x114026804900ba)))) (q (q (q (w 0x5fc0c8800900ea 0xa401680170402 0x19401b86ab0032 0x19401b86ab00ae) (w 0x26200bc0650396 0x5c0854037823a 0x12600b81b4808b 0xb40eb83f50251)) (q (w 0xa40328141008a 0x12e00b81b50032 0xe44079802d0239 0x77c0848593068e) (w 0x1940a0810d0d16 0xa407b80450092 0x3a2026c04b0032 0x1d40bf80f30d6e))) (q (q (w 0x4242c981910012 0x19400c80290096 0x2600b804500aa 0x124004804d0131) (w 0xf34004c01700be 0x32400284c6802f 0x66261856b070a 0x11601a81610305)) (q (w 0x9e1b380270519 0x126217839f086d 0x25c025c001017a 0x27406d404d8306) (w 0x3cc096865f01c6 0x49434080e480a7 0x56c02680530db6 0x34401a80270306))))) (q (q (q (q (w 0x60c0f080e4809b 0x60c1ae808280a7 0x5fc0c380d1029a 0x71430083ba80ab) (w 0xd40ab839700aa 0x156068804d06a6 0x15e0f38575011d 0x15c04b80530095)) (q (w 0xd402a82e9008a 0x344026835303ce 0x12e09c83fa808b 0x39405e81a70091) (w 0x77c0138183012e 0x1b8c0384027808a 0x4e43404045808e 0x4ec01185528093))) (q (q (w 0x101406584bf058e 0x11606180450092 0x11c03881bf017d 0x11606180450002) (w 0x9c233856d05a9 0x240ab8029008a 0x12402084048053 0x7600e80450052)) (q (w 0x1ba014c0010175 0x40148041807e 0x10602080ba8053 0x12c00c80c30ad9) (w 0x772022c0290082 0x1140c781050266 0xa402580190186 0x4ec0ee40198082)))) (q (q (q (w 0xb41ea845a808b 0xcc1478038808f 0xd7c00980f5009e 0x11411f80468067) (w 0xa400e846f08b2 0xe6020818f0032 0x5642bd84f50121 0x37c01e8033005a)) (q (w 0xb425f80cb031e 0x4ec08d800503be 0x10401480390186 0x7a002c02d080a) (w 0xfea00fc405007e 0xc4c1e64033827e 0xe60048019004e 0xe403f823f07a9))) (q (q (w 0x6422d846f08b2 0x7c019801d000a 0x34a00ec0290082 0x9e004802700fe) (w 0x134401383e70995 0x6400e80c30172 0x10400f8033000a 0xaea002c0090052)) (q (w 0x165c04c40198012 0x7e15e8098803b 0x262013c5530131 0x95c04c402986ae) (w 0x1061b480988073 0x262022c1590131 0x193404c40478c5a 0x12e0f580988093)))))))) (q (q (q (q (q (q (w 0x152a026c34b0131 0x8ac04c404f869a 0xae015809880a7 0x96a02ac5990131) (w 0x240564057869a 0xd340014009869a 0x17614b80988007 0x26202fc28d0131)) (q (w 0x1404c406588f6 0x1a61958016800b 0x1d622580b708cd 0x10f422b80b70935) (w 0x115c05e849a80f3 0x1b8c03c407f884e 0x1e4128849480f3 0x5a03cc07f0002))) (q (q (w 0xd400b407f865e 0x2c04884d68107 0xba402a4007800e 0x15603784628017) (w 0x7e2037c0c30995 0x2160c8842d0dc6 0x812044c08d0961 0x5a042c463010a)) (q (w 0x2142c78571012e 0x14142838321005a 0x5340a98048810b 0x604223808b0342) (w 0xb424d85c10dc6 0xea425881b308c6 0xd1c1a4811b0b4a 0x1a0c084820b022e)))) (q (q (q (w 0x126042814103ae 0x424024868b0251 0x2140a081d7022e 0x45c0eb4049805a) (w 0x4e407b8129003a 0x7601681950002 0x20a003c00d000d 0x2a405a400d83a2)) (q (w 0x3dc0b5806305fe 0x7cc03080cd001e 0xa2414782930082 0x11c08181e3042a) (w 0xfda020c01f00a6 0x3ec0274047827a 0x4fc265404f8386 0x9e01385d680a7))) (q (q (w 0x5a031c5bd05b9 0x1c402a403b8076 0x1c61c2801680ab 0x63c2d7810703b9) (w 0xfc26840838002 0x143423780c30142 0x14e0a18052810b 0x1162037c06f08d1)) (q (w 0x2aa045c4a90186 0x1132046c03d039e 0x23203bc45300ee 0x1d4282406d80da) (w 0x2dc034844280eb 0x1a601680790706 0x1d40348089088d 0x140a034c02d00f2))))) (q (q (q (q (w 0x22c25840758432 0x2ec01f80548113 0x1562bc8016807f 0x184020802103e5) (w 0x854147806500ba 0x8600f835503c6 0x15a020c13d021d 0x15e01f800101c2)) (q (w 0x222004c009030d 0xe741d28085080e 0x405a80090006 0x11c2834009807e) (w 0x2d402b804e808f 0xbec02d404f880a 0xa54031805d85ee 0x15840f9809304aa))) (q (q (w 0x940e382e1066a 0x30c0378053033a 0xc941e5803f0002 0x61c03d8009012a) (w 0x2d402b807902a6 0x13c0448007080a 0xa5402e83ce809f 0x158c0f9809304aa)) (q (w 0x71c17081fd066a 0x141c0a1819d004a 0x1e403d804f0aee 0x404a8057064a) (w 0x2d40c38009007e 0x13e0888007080a 0x15e063832b0129 0xfda027c009009e)))) (q (q (q (w 0x11c061806f00a6 0xfc0008095064a 0x15c0278009080a 0xf415040478012) (w 0xb841f481f30126 0x50c0ce8025038e 0x101405a80090b02 0xfc0008047000e)) (q (w 0x11e00480470b66 0x2410c832f0129 0x7dc004404f808e 0x16a004c047009e) (w 0x504346811701ee 0x6a023c6e30036 0x178415f404f8dc6 0x1dc14980b70962))) (q (q (w 0x61407b85cd010a 0xcc36886810dc6 0x1e4023804f027e 0x11e004802d007e) (w 0x6cc34086e300d1 0x24027856f027e 0xfc00080470006 0x1b4408480668007)) (q (w 0x4016804f027e 0xe0048003007e 0x11b42ed817f0149 0x4fc01981d90ae2) (w 0xe0423186e30036 0x40018009030e 0x10440054003807e 0xfc02f82ab0552)))))) (q (q (q (q (w 0x88c00c40098006 0x1142b9400b8936 0x3640e3800f00e6 0x3842dd813b005e) (w 0x3ac1ba40198006 0x196c17f82930512 0x3dc040803702d6 0x4001801f06aa)) (q (w 0x64202401b807e 0x29a00cc03f0002 0x43401f806d0c86 0x44c08c8405077e) (w 0x415381cf077e 0x7e001802b007e 0x24419a80930145 0x8c01e8025033a))) (q (q (w 0xfc000813d080a 0xec001802b016a 0x642a6801f013e 0x6605a801b030e) (w 0x64105822300a9 0xa5200cc0b50036 0x3c014855b0062 0x3142dd8335008a)) (q (w 0x38410980810106 0x4001818f0086 0x84002401b807e 0xac004803f0002) (w 0x6405a80030036 0xd4010801b0016 0xfc00080030032 0x2d2002c0b5030e)))) (q (q (q (w 0x24c035400985c6 0x3c01c804500fa 0x101409d80590046 0x12c01f8001016a) (w 0x43a004c0030012 0x2401f8001010e 0xe8403f4009800a 0x1524044809500ea)) (q (w 0x260048085000a 0x16400780450025 0x401f80df0006 0x24202803f031e) (w 0x104000400b8372 0x2c00a800d007e 0x5a004c0050012 0x152400481fb019e))) (q (q (w 0x1c403a400b800a 0x240fd800b006a 0x9a002c187000a 0xa7c09d80510136) (w 0x400180f3058e 0x142028007007e 0x11b2003c011000b 0x35c0a5804d01f2)) (q (w 0x7404f81270092 0x7640bf85710212 0x4fc01980070da2 0xb40c3804f00f2) (w 0xc01f8001000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h31 h86 h95 h109 h111 h125 h128 h136
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2082678 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1826 98),Z3817,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z560 u79 79) u107 107),Z2265,(R Z4023 u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1064,(R (R Z2750 u119 119) u125 125),(R Z4123 u107 107),Z1064⟩,⟨Z1397,(R u63 Z3030 63),Z1397,Z1397⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1937 98),Z3918,(R u65 Z130 65)⟩,⟨(R Z718 u80 80),(R u109 Z2362 109),Z4046,(R Z718 u80 80)⟩,⟨(R (R Z1154 u31 31) u151 151),(R u63 Z2808 63),Z4162,(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1470 u31 31) u157 157),(R u63 Z3128 63),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z300,Z2020,Z3946,Z300⟩,⟨(R u16 Z786 16),(R (R Z2538 u81 81) u114 114),(R Z4067 u103 103),(R u16 Z786 16)⟩,⟨Z1217,Z2897,Z1217,Z1217⟩,⟨Z1530,(R u63 Z3232 63),Z1530,Z1530⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2151 98),(R (R Z3970 u79 79) u107 107),(R u1 Z421 1)⟩,⟨Z961,Z2652,Z4102,Z961⟩,⟨(R (R Z1285 u81 81) u90 90),Z2965,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3274 63),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1837 98),Z3868,(R u65 Z28 65)⟩,⟨Z618,(R u111 (R u109 Z2304 109) 111),Z4029,Z618⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2767,(R Z4138 u112 112),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1403,(R u63 Z3037 63),Z1403,Z1403⟩⟩,⟨⟨(R u1 Z207 1),Z1955,Z3924,(R u1 Z207 1)⟩,⟨Z722,Z2374,Z4050,Z722⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2817 63),Z4166,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1479,Z3177,Z1479,Z1479⟩⟩,⟨⟨Z314,(R (R Z2058 u103 103) u112 112),Z3955,Z314⟩,⟨(R u16 Z792 16),(R u34 (R u18 Z2560 18) 34),Z4074,(R u16 Z792 16)⟩,⟨(R u86 Z1224 86),(R (R Z2909 u119 119) u128 128),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u86 Z1540 86),(R u63 Z3238 63),(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2160 98),(R Z3977 u79 79),(R u65 Z452 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z2681,(R Z4109 u103 103),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u155 155),Z2994,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3488,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1852,Z3900,(R u1 Z99 1)⟩,⟨Z650,(R u111 (R u109 Z2315 109) 111),Z4033,Z650⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u86 Z2783 86),Z4154,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1439,Z3112,Z1439,Z1439⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1982 u47 47) u167 167),Z3936,(R u65 Z233 65)⟩,⟨(R u16 Z778 16),(R u16 Z2450 16),(R Z4056 u112 112),(R u16 Z778 16)⟩,⟨Z1189,(R u63 Z2824 63),Z1189,Z1189⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3200 u190 190),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z332,(R Z2089 u45 45),Z3959,Z332⟩,⟨(R u16 Z797 16),(R Z2620 u179 179),Z4078,(R u16 Z797 16)⟩,⟨Z1247,Z2946,Z1247,Z1247⟩,⟨Z1643,(R u63 Z3266 63),Z1643,Z1643⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z2195 u47 47) u171 171),Z3987,(R (R Z510 u66 66) u90 90)⟩,⟨Z1038,(R (R Z2699 u84 84) u114 114),(R Z4113 u103 103),Z1038⟩,⟨Z1369,(R (R Z3015 u90 90) u114 114),Z1369,Z1369⟩,⟨(R u98 Z1739 98),Z3635,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1901 u103 103),(R Z3907 u107 107),(R u65 Z126 65)⟩,⟨(R u109 Z654 109),Z2341,(R Z4039 u107 107),(R u109 Z654 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2793,Z4158,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1447,(R (R Z3120 u123 123) u128 128),Z1447,Z1447⟩⟩,⟨⟨Z244,Z2013,(R Z3940 u79 79),Z244⟩,⟨(R u16 Z782 16),Z2499,Z4062,(R u16 Z782 16)⟩,⟨(R u86 Z1210 86),(R Z2880 u184 184),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1510,(R (R Z3224 u125 125) u128 128),Z1510,Z1510⟩⟩,⟨⟨(R Z400 u80 80),(R Z2114 u107 107),(R Z3965 u79 79),(R Z400 u80 80)⟩,⟨Z922,(R (R Z2642 u119 119) u123 123),Z4092,Z922⟩,⟨Z1277,(R (R Z2959 u123 123) u125 125),Z1277,Z1277⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3270 63),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z522,Z2228,Z4019,Z522⟩,⟨(R u86 Z1057 86),Z2736,(R Z4119 u107 107),(R u86 Z1057 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3023 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1763,Z3697,Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1827 98),Z3823,(R u65 Z24 65)⟩,⟨Z595,Z2269,(R Z4025 u112 112),Z595⟩,⟨Z1065,(R (R Z2752 u119 119) u125 125),(R Z4135 u112 112),Z1065⟩,⟨Z1398,(R u63 Z3031 63),Z1398,Z1398⟩⟩,⟨⟨Z172,(R u98 Z1942 98),(R Z3919 u79 79),Z172⟩,⟨(R Z719 u80 80),(R u109 Z2363 109),Z4047,(R Z719 u80 80)⟩,⟨(R (R Z1155 u31 31) u151 151),(R u63 Z2811 63),Z4163,(R (R Z1155 u31 31) u151 151)⟩,⟨(R (R Z1471 u31 31) u157 157),(R u63 Z3135 63),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨Z308,Z2021,(R Z3949 u103 103),Z308⟩,⟨(R u16 Z787 16),(R (R Z2539 u81 81) u114 114),(R Z4068 u107 107),(R u16 Z787 16)⟩,⟨Z1218,Z2904,Z1218,Z1218⟩,⟨(R u86 Z1534 86),(R u63 Z3233 63),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2154 98),(R (R Z3972 u79 79) u112 112),(R u65 Z440 65)⟩,⟨Z962,Z2670,(R (R Z4103 u103 103) u107 107),Z962⟩,⟨(R (R Z1286 u81 81) u90 90),Z2966,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3317,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1838 98),Z3895,(R u65 Z30 65)⟩,⟨Z621,(R u111 (R u109 Z2306 109) 111),Z4030,Z621⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2779 u22 22),(R Z4139 u112 112),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1426,(R Z3092 u188 188),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z226 65),Z1964,Z3925,(R u65 Z226 65)⟩,⟨(R Z723 u80 80),Z2375,Z4052,(R Z723 u80 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2820 63),Z4167,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3185,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z317,(R (R Z2059 u103 103) u112 112),Z3956,Z317⟩,⟨(R u16 Z793 16),Z2594,Z4075,(R u16 Z793 16)⟩,⟨Z1228,(R (R Z2910 u119 119) u128 128),Z1228,Z1228⟩,⟨(R u86 Z1541 86),(R u63 Z3241 63),(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨Z455,(R u98 Z2163 98),(R Z3978 u79 79),Z455⟩,⟨(R (R Z967 u81 81) u84 84),Z2690,(R Z4110 u103 103),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1364 u31 31) u155 155),Z2997,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R u98 Z1732 98),Z3496,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1877 u45 45),Z3902,(R u65 Z115 65)⟩,⟨(R u109 Z651 109),(R u111 (R u109 Z2317 109) 111),Z4034,(R u109 Z651 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2787,Z4155,(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3113,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1983 u47 47) u167 167),Z3937,(R u65 Z237 65)⟩,⟨(R u16 Z779 16),Z2452,Z4059,(R u16 Z779 16)⟩,⟨Z1190,(R u63 Z2826 63),Z1190,Z1190⟩,⟨Z1500,(R Z3201 u190 190),Z1500,Z1500⟩⟩,⟨⟨(R Z347 u79 79),(R u109 Z2096 109),Z3960,(R Z347 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2624,(R Z4081 u107 107),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1248,Z2947,Z1248,Z1248⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 Z3267 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z512,(R (R Z2196 u47 47) u171 171),(R Z3995 u107 107),Z512⟩,⟨(R u86 Z1051 86),Z2700,(R (R Z4115 u107 107) u112 112),(R u86 Z1051 86)⟩,⟨Z1370,(R (R Z3016 u90 90) u114 114),Z1370,Z1370⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3637,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1905,(R Z3909 u112 112),(R u65 Z127 65)⟩,⟨(R u109 Z663 109),Z2343,(R Z4041 u112 112),(R u109 Z663 109)⟩,⟨Z1129,(R u86 Z2794 86),Z4159,Z1129⟩,⟨Z1454,(R (R Z3122 u123 123) u128 128),Z1454,Z1454⟩⟩,⟨⟨Z275,Z2014,Z3943,Z275⟩,⟨(R u16 Z783 16),Z2513,Z4063,(R u16 Z783 16)⟩,⟨(R u86 Z1211 86),(R Z2881 u184 184),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1516,(R (R Z3225 u125 125) u128 128),Z1516,Z1516⟩⟩,⟨⟨Z402,Z2117,(R Z3966 u79 79),Z402⟩,⟨Z934,(R (R Z2645 u119 119) u123 123),Z4094,Z934⟩,⟨Z1280,(R (R Z2960 u123 123) u125 125),Z1280,Z1280⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z3271 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z531,Z2229,Z4020,Z531⟩,⟨(R u86 Z1058 86),Z2745,(R Z4120 u107 107),(R u86 Z1058 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3024 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1782,Z3703,Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1828 98),Z3854,(R u65 Z25 65)⟩,⟨(R Z612 u80 80),(R (R Z2271 u107 107) u112 112),Z4026,(R Z612 u80 80)⟩,⟨Z1069,Z2753,(R Z4136 u112 112),Z1069⟩,⟨Z1401,(R u63 Z3035 63),Z1401,Z1401⟩⟩,⟨⟨Z185,(R u98 Z1943 98),Z3922,Z185⟩,⟨(R Z720 u80 80),(R u109 Z2364 109),Z4048,(R Z720 u80 80)⟩,⟨Z1161,(R u63 Z2814 63),Z4164,Z1161⟩,⟨(R (R Z1473 u31 31) u157 157),(R u63 Z3137 63),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨Z309,Z2053,(R Z3950 u107 107),Z309⟩,⟨(R u16 Z789 16),(R u34 (R u18 Z2551 18) 34),(R Z4070 u112 112),(R u16 Z789 16)⟩,⟨(R u86 Z1222 86),(R (R Z2906 u119 119) u128 128),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u86 Z1535 86),(R u63 Z3234 63),(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2157 98),(R Z3975 u79 79),(R u65 Z446 65)⟩,⟨Z963,Z2678,(R (R Z4105 u103 103) u112 112),Z963⟩,⟨Z1341,Z2977,Z1341,Z1341⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3318,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1839 98),Z3896,(R u65 Z32 65)⟩,⟨Z630,(R u109 Z2307 109),Z4031,Z630⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2781,(R Z4140 u112 112),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1427,(R Z3094 u188 188),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1979 u47 47) u167 167),(R Z3931 u112 112),(R u65 Z231 65)⟩,⟨(R u16 Z729 16),(R Z2381 u112 112),(R Z4053 u103 103),(R u16 Z729 16)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2821 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3194,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z320,Z2064,Z3957,Z320⟩,⟨(R u16 Z795 16),(R Z2615 u179 179),Z4076,(R u16 Z795 16)⟩,⟨Z1235,Z2912,Z1235,Z1235⟩,⟨Z1542,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1542,Z1542⟩⟩,⟨⟨Z486,(R (R Z2191 u47 47) u171 171),(R Z3979 u79 79),Z486⟩,⟨(R u18 Z985 18),(R (R Z2696 u84 84) u114 114),(R Z4111 u103 103),(R u18 Z985 18)⟩,⟨(R (R Z1366 u31 31) u155 155),Z3003,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨(R u98 Z1735 98),Z3632,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z1886 109),Z3903,(R u65 Z117 65)⟩,⟨Z652,(R (R u109 Z2327 109) u125 125),Z4035,Z652⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u86 Z2788 86),Z4156,(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z3118 u123 123) u128 128),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1984 u47 47) u167 167),Z3938,(R u65 Z238 65)⟩,⟨(R u16 Z780 16),(R (R Z2456 u47 47) u176 176),Z4060,(R u16 Z780 16)⟩,⟨Z1191,Z2859,Z1191,Z1191⟩,⟨Z1504,Z3220,Z1504,Z1504⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u109 Z2097 109),(R Z3963 u79 79),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2630,(R Z4082 u107 107),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1273,Z2948,Z1273,Z1273⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3268 63),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z518,Z2223,Z4017,Z518⟩,⟨(R u86 Z1052 86),(R Z2722 u181 181),(R Z4116 u107 107),(R u86 Z1052 86)⟩,⟨Z1381,(R (R Z3017 u90 90) u114 114),Z1381,Z1381⟩,⟨Z1746,Z3661,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1932 98),Z3913,(R u65 Z128 65)⟩,⟨(R u109 Z664 109),Z2345,Z4044,(R u109 Z664 109)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u86 Z2795 86),Z4160,(R (R Z1151 u31 31) u151 151)⟩,⟨Z1465,(R u63 Z3125 63),Z1465,Z1465⟩⟩,⟨⟨(R u86 Z287 86),Z2016,Z3944,(R u86 Z287 86)⟩,⟨(R u16 Z784 16),Z2525,Z4064,(R u16 Z784 16)⟩,⟨(R u86 Z1212 86),(R Z2883 u184 184),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u86 Z1528 86),(R (R Z3226 u125 125) u128 128),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z2145 98),(R Z3968 u79 79),(R Z403 u80 80)⟩,⟨Z935,(R (R Z2646 u119 119) u123 123),Z4098,Z935⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2961 u123 123) u125 125),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 Z3272 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z541,Z2230,Z4021,Z541⟩,⟨(R u86 Z1059 86),(R (R Z2747 u119 119) u125 125),(R Z4121 u107 107),(R u86 Z1059 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3025 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1794 u103 103) u107 107),Z3774,(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1836 98),Z3866,(R u65 Z27 65)⟩,⟨(R Z616 u80 80),(R u111 (R u109 Z2303 109) 111),Z4028,(R Z616 u80 80)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2755,(R Z4137 u112 112),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1402,(R u63 Z3036 63),Z1402,Z1402⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1948 98),Z3923,(R (R Z190 u66 66) u84 84)⟩,⟨(R Z721 u80 80),(R u109 Z2365 109),Z4049,(R Z721 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2815 63),Z4165,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1478,(R u63 Z3139 63),Z1478,Z1478⟩⟩,⟨⟨Z310,Z2056,(R Z3952 u112 112),Z310⟩,⟨(R u16 Z790 16),(R u34 (R u18 Z2557 18) 34),Z4073,(R u16 Z790 16)⟩,⟨(R u86 Z1223 86),(R (R Z2907 u119 119) u128 128),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z1536,(R u63 Z3237 63),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2158 98),(R Z3976 u79 79),(R u65 Z449 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z2679,(R Z4108 u103 103),(R (R Z964 u81 81) u84 84)⟩,⟨Z1356,Z2992,Z1356,Z1356⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3328,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z1841 98),(R Z3897 u79 79),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z632,(R u111 (R u109 Z2313 109) 111),Z4032,Z632⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2782,Z4153,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1430,(R Z3096 u188 188),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1980 u47 47) u167 167),Z3935,(R u65 Z232 65)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z2446,(R Z4054 u107 107),(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1182,(R u63 Z2823 63),Z1182,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3199 u190 190),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z329,Z2067,Z3958,Z329⟩,⟨(R u16 Z796 16),(R Z2616 u179 179),Z4077,(R u16 Z796 16)⟩,⟨Z1236,(R Z2934 u185 185),Z1236,Z1236⟩,⟨(R u86 Z1546 86),(R u63 Z3265 63),(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨Z498,(R (R Z2193 u47 47) u171 171),(R Z3980 u79 79),Z498⟩,⟨Z1023,(R (R Z2697 u84 84) u114 114),(R Z4112 u103 103),Z1023⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z3013 u90 90) u114 114),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩,⟨(R u98 Z1736 98),Z3633,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z1898 109),(R Z3906 u103 103),(R u65 Z125 65)⟩,⟨(R u109 Z653 109),Z2329,(R Z4038 u103 103),(R u109 Z653 109)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u86 Z2789 86),Z4157,(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z3119 u123 123) u128 128),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z239 65),Z2011,Z3939,(R u65 Z239 65)⟩,⟨(R u16 Z781 16),Z2488,Z4061,(R u16 Z781 16)⟩,⟨Z1192,Z2874,Z1192,Z1192⟩,⟨Z1507,Z3223,Z1507,Z1507⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u109 Z2109 109),(R Z3964 u79 79),(R (R Z352 u79 79) u103 103)⟩,⟨Z917,(R (R Z2641 u119 119) u123 123),(R Z4086 u112 112),Z917⟩,⟨Z1274,Z2958,Z1274,Z1274⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3269 63),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z519,Z2224,Z4018,Z519⟩,⟨(R u86 Z1053 86),Z2732,(R Z4118 u107 107),(R u86 Z1053 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3019 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1751,Z3665,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1936 98),Z3915,(R u65 Z129 65)⟩,⟨(R Z665 u79 79),(R u109 Z2361 109),Z4045,(R Z665 u79 79)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u86 Z2799 86),Z4161,(R (R Z1153 u31 31) u151 151)⟩,⟨(R (R Z1469 u31 31) u157 157),(R u63 Z3126 63),(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨(R u86 Z293 86),Z2019,Z3945,(R u86 Z293 86)⟩,⟨(R u16 Z785 16),(R (R Z2537 u81 81) u114 114),Z4066,(R u16 Z785 16)⟩,⟨Z1216,(R Z2884 u184 184),Z1216,Z1216⟩,⟨Z1529,(R (R Z3227 u125 125) u128 128),Z1529,Z1529⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z2148 98),(R (R Z3969 u79 79) u103 103),(R Z405 u80 80)⟩,⟨Z960,Z2647,Z4100,Z960⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2964 u123 123) u125 125),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u63 Z3273 63),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z546,Z2242,(R Z4022 u103 103),Z546⟩,⟨Z1063,(R (R Z2748 u119 119) u125 125),(R Z4122 u107 107),Z1063⟩,⟨Z1394,(R u63 Z3029 63),Z1394,Z1394⟩,⟨Z1799,Z3794,Z1799,Z1799⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
