import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577931 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96768768688294) (lf 119311240331416) (lf 131951596797976)) (node (lf 114908697043081) (lf 35737953558581) (lf 15638225095) (lf 11677646894)) (node (lf 120409073885339) (lf 106115490054320) (lf 549502933931933746) (lf 1015894)) (node (lf 30239724216359) (lf 14027415751) (lf 3309863) (lf 30239724216359))) (node (node (lf 11208351879) (lf 132503030849709) (lf 53332555817037) (lf 10469810204)) (node (lf 12013756563) (lf 4501284810151336165402) (lf 1080992018976014504) (lf 15033172022)) (node (lf 121508719730837) (lf 1679561) (lf 8389615707) (lf 15704342629)) (node (lf 15637749927) (lf 16174948553) (lf 3162443) (lf 15637749927))) (node (node (lf 11476787339) (lf 1466419) (lf 995415378645057692) (lf 15033171998)) (node (lf 10201784466) (lf 68723839311925) (lf 68726792233005) (lf 12483231802)) (node (lf 53328528793617) (lf 14564270279) (lf 1056879) (lf 983154)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 3252619) (lf 129205167055019))) (node (node (lf 96216999387275) (lf 4094107701) (lf 15101296856) (lf 14631067738)) (node (lf 972878684850667668) (lf 4362592311) (lf 62129454063665) (lf 15033983072)) (node (lf 1368227) (lf 129207314768011) (lf 8658034753) (lf 1368227)) (node (lf 12685025453) (lf 423386749323591750) (lf 128652524994576) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 1450033) (lf 4501428942933745877018) (lf 10469228572)) (node (lf 936845489248256140) (lf 66524816023607) (lf 15637995687) (lf 15369355310)) (node (lf 981870491076804746) (lf 581699) (lf 66528306159669) (lf 128657491050586)) (node (lf 11745435815) (lf 13960298694) (lf 3277107) (lf 11745435815))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 68725987057749) (lf 10469916700)) (node (lf 10182981059645553156114) (lf 103366643826858) (lf 130307900334251) (lf 933942)) (node (lf 990895282651873428) (lf 1876173) (lf 8255332411) (lf 933989)) (node (lf 15637881001) (lf 16174948497) (lf 3318163) (lf 15637881001))) (node (node (lf 13624500363) (lf 63225878470707) (lf 6510338079) (lf 933918)) (node (lf 3246879176145877778452) (lf 95509714816837451367415836) (lf 1080994218402152652) (lf 119859653066816)) (node (lf 53328528777241) (lf 14027399305) (lf 1007711) (lf 53328528777241)) (node (lf 8633859947400709554314) (lf 6241820755) (lf 85771570872336) (lf 8633859947400709554314))) (node (node (lf 11745239183) (lf 12685058227) (lf 1859683) (lf 15704809578)) (node (lf 1269787) (lf 4228341807) (lf 132507057856721) (lf 933955)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 3162371) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 1777753) (lf 9664692240) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 120410684874907) (lf 10469425180)) (node (lf 5570453523) (lf 94300641436780481642561560) (lf 1630375) (lf 11677925422)) (node (lf 51129505521691) (lf 1630403) (lf 66528305946681) (lf 14630748250)) (node (lf 3288670247) (lf 13557612686) (lf 3277117) (lf 3288670247))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 68725987057693) (lf 11677319198)) (node (lf 117108525703317) (lf 102816283967642) (lf 1062978719843958954) (lf 13087752250)) (node (lf 18144022470681) (lf 1646791) (lf 68727732084829) (lf 1876092)) (node (lf 32438747488267) (lf 132506252353737) (lf 3211625) (lf 32438747488267))) (node (node (lf 42333143965709) (lf 102266662445218) (lf 1843297) (lf 1335350)) (node (lf 119307280507029) (lf 103916399665309) (lf 7584211051) (lf 128655746220096)) (node (lf 35736342700049) (lf 1663051) (lf 778303) (lf 35736342700049)) (node (lf 3020251149) (lf 14564368595) (lf 9664118800) (lf 3020251149))) (node (node (lf 1187857) (lf 12685058197) (lf 860261) (lf 983075)) (node (lf 32437673615379) (lf 4228243487) (lf 132506990739664) (lf 14630469718)) (node (lf 1417385) (lf 15906480331) (lf 3178773) (lf 1417385)) (node (lf 61026184060967) (lf 53332287348761) (lf 10200989720) (lf 61026184060967)))) (node (node (node (lf 4764803079) (lf 62126769446929) (lf 120960977551514) (lf 13087506460)) (node (lf 14161191059) (lf 101716906541208) (lf 66528037642281) (lf 548918)) (node (lf 121506572230805) (lf 11953940565911115726914) (lf 576527280542253112) (lf 131956428636256)) (node (lf 7046897705) (lf 15101206733) (lf 3260741) (lf 7046897705))) (node (node (lf 2885787659) (lf 132503030800529) (lf 121510733455517) (lf 548894)) (node (lf 47830836387863) (lf 68723570860085) (lf 68727060930667) (lf 15369453626)) (node (lf 18144022437905) (lf 5973286983) (lf 4722929499901061201980) (lf 15704490090)) (node (lf 129204361732267) (lf 8855446076609772716176) (lf 3285391) (lf 129204361732267))) (node (node (lf 918828891648401546) (lf 3825639475) (lf 4722803383716721328160) (lf 1597603)) (node (lf 119309428007061) (lf 864795044787683500) (lf 1974385) (lf 12885917760)) (node (lf 319523) (lf 129207314784459) (lf 8658067553) (lf 319523)) (node (lf 11879686315) (lf 16443449557) (lf 9664380944) (lf 11879686315))) (node (node (lf 97316511015053) (lf 279253966913945622) (lf 1908965) (lf 102266258800686)) (node (lf 102814874558611) (lf 4722659250934311682080) (lf 1085497268139327664) (lf 15704342614)) (node (lf 1876141) (lf 14027432077) (lf 3260709) (lf 1876141)) (node (lf 97318524510375) (lf 66526963769369) (lf 10201251864) (lf 97318524510375))))) (node (node (node (node (lf 1138823) (lf 96768768688270) (lf 1794139) (lf 10201481240)) (node (lf 114910844559501) (lf 66524279136309) (lf 15638225063) (lf 119858445107246)) (node (lf 120409073868947) (lf 12953551032) (lf 549502933931802674) (lf 123159932829786)) (node (lf 30239724199943) (lf 14027415695) (lf 3326251) (lf 30239724199943))) (node (node (lf 13355835527) (lf 106114751783081) (lf 68725987057755) (lf 15369207836)) (node (lf 14161240211) (lf 4501284809600976371738) (lf 1925227) (lf 1876022)) (node (lf 121508719730829) (lf 1745097) (lf 8389615675) (lf 15705350250)) (node (lf 12416589993) (lf 14027399313) (lf 3342667) (lf 12416589993))) (node (node (lf 13624270987) (lf 32439284441139) (lf 1008927826794610844) (lf 1875998)) (node (lf 10201784454) (lf 35738221912093) (lf 110016382146554406048989228) (lf 12483264570)) (node (lf 53330676293663) (lf 15638012103) (lf 1056863) (lf 1015922)) (node (lf 129204361715851) (lf 120410819158163) (lf 3187075) (lf 129204361715851))) (node (node (lf 9731956875) (lf 7852204085) (lf 15101296848) (lf 15033172003)) (node (lf 7969822186296669536392) (lf 4362592303) (lf 4722875450107926216784) (lf 1876163)) (node (lf 1400995) (lf 8634058123378647646346) (lf 8657969249) (lf 1400995)) (node (lf 11879686285) (lf 423386749323591702) (lf 131951059927056) (lf 11879686285)))) (node (node (node (lf 1204363) (lf 35737416622125) (lf 4501428942933745811482) (lf 10469269532)) (node (lf 936845489248256136) (lf 66524279136297) (lf 1859783) (lf 128654538260526)) (node (lf 981886983751221386) (lf 614467) (lf 112434528969722038816768052) (lf 131956025983066)) (node (lf 11745419399) (lf 114362766901390) (lf 3309875) (lf 11745419399))) (node (node (lf 40133852274697) (lf 132504104607919) (lf 53332555767837) (lf 10469965852)) (node (lf 86321931657363) (lf 103366643826842) (lf 130307900137643) (lf 983094)) (node (lf 990895282651873420) (lf 1026937276964864194) (lf 8255266907) (lf 1876082)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 3162467) (lf 8560118009301034123400))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 6376087639) (lf 983070)) (node (lf 3246879176145877778440) (lf 106115557187765) (lf 1080994218402152620) (lf 123158187999296)) (node (lf 35736342732817) (lf 15638143177) (lf 1007679) (lf 35736342732817)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 9663922192) (lf 8633913990596238000266))) (node (node (lf 11745222795) (lf 12148170901) (lf 13060772240729089523746) (lf 16107462768)) (node (lf 32437673631771) (lf 4228341791) (lf 132507057856689) (lf 1597554)) (node (lf 1384611) (lf 7315529805) (lf 3285391) (lf 1384611)) (node (lf 15906218125) (lf 53332287348821) (lf 85772107743256) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 62125695688721) (lf 120960977617098) (lf 102265050841116)) (node (lf 10134659219) (lf 106115288703129) (lf 127558517047462) (lf 11677958190)) (node (lf 3394471143134332141580) (lf 1663171) (lf 66527500640313) (lf 15033213024)) (node (lf 3825541159) (lf 1712209) (lf 3350935) (lf 3825541159))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 123709890978005) (lf 442398)) (node (lf 954862087519248530) (lf 1548349) (lf 129758144315562) (lf 12482953274)) (node (lf 18144022470673) (lf 13490512007) (lf 68727329235005) (lf 131957099724906)) (node (lf 58827831894059) (lf 123709085524113) (lf 3309929) (lf 58827831894059))) (node (node (lf 86321394720907) (lf 98968060313746) (lf 53332555800657) (lf 12483584058)) (node (lf 101715094462601) (lf 103916399599773) (lf 7584210991) (lf 131954281152576)) (node (lf 53328528744465) (lf 12175328511995280900106) (lf 576527829895462974) (lf 53328528744465)) (node (lf 7315234859) (lf 14832804051) (lf 102264245534736) (lf 7315234859))) (node (node (lf 2951695242168969052172) (lf 9002857885867424759956) (lf 893029) (lf 1335416)) (node (lf 32437673615371) (lf 1581121) (lf 132506990739632) (lf 15033172054)) (node (lf 1482921) (lf 13758980237) (lf 3178789) (lf 1482921)) (node (lf 61026049810471) (lf 66526426882073) (lf 102264782405656) (lf 61026049810471)))) (node (node (node (lf 4765048839) (lf 91882494582086001678942224) (lf 120410617757850) (lf 10469687324)) (node (lf 10403111059) (lf 1531963) (lf 13282160193960214593576) (lf 1597494)) (node (lf 103914386186381) (lf 1646787) (lf 576527279736946744) (lf 15033319520)) (node (lf 11879653543) (lf 16174948557) (lf 3293509) (lf 11879653543))) (node (node (lf 10403029131) (lf 132504104607889) (lf 121510733389981) (lf 1597470)) (node (lf 47832447000599) (lf 33539064438813) (lf 68726792478765) (lf 128655343566906)) (node (lf 35736342749209) (lf 5973352521) (lf 4722929499900524331068) (lf 16107061360)) (node (lf 102815948431499) (lf 1728595) (lf 3342703) (lf 102815948431499))) (node (node (lf 918828892453707914) (lf 4094074931) (lf 4722803383716452892704) (lf 704547)) (node (lf 119309428007049) (lf 851282596235411612) (lf 62129856946257) (lf 704579)) (node (lf 352291) (lf 15772377291) (lf 8658067521) (lf 352291)) (node (lf 12684992683) (lf 14564368533) (lf 119856431841296) (lf 12684992683))) (node (node (lf 114908697059469) (lf 279253966913847318) (lf 1941733) (lf 105564793733166)) (node (lf 120407060603027) (lf 4722659250934043246624) (lf 67627817787443) (lf 16107044950)) (node (lf 1876149) (lf 15906611405) (lf 3309861) (lf 1876149)) (node (lf 97318524510351) (lf 123709622493337) (lf 119856968712216) (lf 97318524510351))))) (node (node (node (node (lf 1204359) (lf 96768768655502) (lf 51133398278171) (lf 10201530392)) (node (lf 792713258540826760) (lf 35737953558569) (lf 1908935) (lf 123156980039726)) (node (lf 120409073868939) (lf 12953551024) (lf 549502383035138098) (lf 14630559834)) (node (lf 10846892702916925472774) (lf 14027382927) (lf 3244337) (lf 10846892702916925472774))) (node (node (lf 11208417415) (lf 97318524493969) (lf 53332555816989) (lf 128653330300956)) (node (lf 14161436819) (lf 103916399648939) (lf 61030211084331) (lf 15704342582)) (node (lf 846763051944411276) (lf 1876169) (lf 8255332459) (lf 16107044965)) (node (lf 11879653513) (lf 16175079633) (lf 3162451) (lf 11879653513))) (node (node (lf 11476885643) (lf 63225610018867) (lf 6510338139) (lf 15704342558)) (node (lf 10134634630) (lf 68723839311917) (lf 132507057873101) (lf 13087801408)) (node (lf 18143888220177) (lf 14564335817) (lf 1056831) (lf 1015928)) (node (lf 129205167022219) (lf 116562394103954) (lf 3219847) (lf 129205167022219))) (node (node (lf 96216999387271) (lf 7852236853) (lf 15101264080) (lf 15033720928)) (node (lf 972878684850667656) (lf 4362592287) (lf 4722875450107926020144) (lf 15705071722)) (node (lf 1466531) (lf 5436448843) (lf 8657969217) (lf 1466531)) (node (lf 15906250925) (lf 423386749323493398) (lf 9664610320) (lf 15906250925)))) (node (node (node (lf 1335435) (lf 35737416622121) (lf 4501428942383386017818) (lf 10940022812)) (node (lf 936845489248239752) (lf 66524279136281) (lf 1859751) (lf 131953073193006)) (node (lf 1286173) (lf 680003) (lf 112434676543674628493180980) (lf 14630666330)) (node (lf 783718705347707014) (lf 13960298638) (lf 3211577) (lf 783718705347707014))) (node (node (lf 84122371432583) (lf 132503030849681) (lf 68725987057741) (lf 10469998620)) (node (lf 99516339626131) (lf 103366643761306) (lf 129758144512202) (lf 1015862)) (node (lf 8117414155484147122316) (lf 1630279) (lf 8255266875) (lf 983141)) (node (lf 1400875) (lf 123709085556881) (lf 3309923) (lf 1400875))) (node (node (lf 15944059559947) (lf 92487031319405306755432466) (lf 6376087583) (lf 1015838)) (node (lf 84122774184073) (lf 106115557187757) (lf 1067481769849749676) (lf 12885729344)) (node (lf 53328528777233) (lf 14564270217) (lf 909407) (lf 53328528777233)) (node (lf 8633913991695749628042) (lf 5704933397) (lf 10939924496) (lf 8633913991695749628042))) (node (node (lf 11745222791) (lf 12685090997) (lf 1053967672365564066) (lf 933923)) (node (lf 50029859676187) (lf 4228309039) (lf 132507057660081) (lf 1597560)) (node (lf 1417379) (lf 14027432139) (lf 3326211) (lf 1417379)) (node (lf 8707709976289488486540) (lf 53332287348809) (lf 10200793112) (lf 8707709976289488486540)))) (node (node (node (lf 873787397950750854) (lf 35737416605713) (lf 990912328639266970) (lf 105563585773596)) (node (lf 10403094675) (lf 106115288604825) (lf 1908841) (lf 12482723894)) (node (lf 86322065875085) (lf 1728707) (lf 576527280542384216) (lf 15369764960)) (node (lf 3825606697) (lf 62128917192781) (lf 3178821) (lf 3825606697))) (node (node (lf 900812294115631238) (lf 106114751733905) (lf 123709890977997) (lf 12482723870)) (node (lf 1237015) (lf 35738222026781) (lf 129207784521898) (lf 119859250413626)) (node (lf 35736342749213) (lf 1630343) (lf 4722929499901061333084) (lf 15704408170)) (node (lf 90068884478223274941366282) (lf 132505178546321) (lf 3309933) (lf 90068884478223274941366282))) (node (node (lf 95118293082253) (lf 102266595197074) (lf 4722803383716721393744) (lf 12885426211)) (node (lf 119309428007063) (lf 106115557138589) (lf 7449960495) (lf 12885835840)) (node (lf 53330676293657) (lf 14698520779) (lf 8658067577) (lf 53330676293657)) (node (lf 4094042157) (lf 14295916693) (lf 105562780467216) (lf 4094042157))) (node (node (lf 2951695242168969052168) (lf 31339772698647) (lf 958565) (lf 1335420)) (node (lf 50029859659787) (lf 35738222010417) (lf 132506990543024) (lf 827478)) (node (lf 1876137) (lf 14832771277) (lf 3195173) (lf 1876137)) (node (lf 4058562945784431853582) (lf 66526963769429) (lf 105563317338136) (lf 4058562945784431853582)))) (node (node (node (lf 10134560903) (lf 106114751783085) (lf 1810525) (lf 119857237147676)) (node (lf 12013723795) (lf 4501284810151336230954) (lf 16175145161) (lf 704566)) (node (lf 103914386137229) (lf 1679555) (lf 8389615731) (lf 15033368672)) (node (lf 12416524455) (lf 14027432081) (lf 3342661) (lf 12416524455))) (node (node (lf 13624254603) (lf 7084346957107568115856) (lf 123709890928797) (lf 704542)) (node (lf 30238650327059) (lf 68723570860077) (lf 68727060930637) (lf 131953878499386)) (node (lf 53328528793625) (lf 7047094345) (lf 4722929496601989447740) (lf 16107110512)) (node (lf 129205167038635) (lf 63227757764691) (lf 3309941) (lf 129205167038635))) (node (node (lf 1171471) (lf 3557187605) (lf 123709890961617) (lf 1335382)) (node (lf 828746454143238280) (lf 864795044384964764) (lf 62129856716849) (lf 1597526)) (node (lf 417827) (lf 14698504331) (lf 8658034801) (lf 417827)) (node (lf 11611234445) (lf 14832803989) (lf 123154966773776) (lf 11611234445))) (node (node (lf 114910844559503) (lf 279253416822489110) (lf 2007269) (lf 11677491246)) (node (lf 102814874558603) (lf 106115557171377) (lf 64329148424243) (lf 933974)) (node (lf 1026919682631073954) (lf 14832738445) (lf 3326245) (lf 1026919682631073954)) (node (lf 97318524477583) (lf 123709622395033) (lf 123155503644696) (lf 97318524477583))))) (node (node (node (node (lf 1335431) (lf 96218677297294) (lf 4501428942933745877066) (lf 10201563160)) (node (lf 936828446616682632) (lf 35737953558553) (lf 1908903) (lf 11677769774)) (node (lf 837755303000948874) (lf 12953518256) (lf 68727597867123) (lf 15369715802)) (node (lf 96218610196615) (lf 13624729743) (lf 3162419) (lf 96218610196615))) (node (node (lf 13355901063) (lf 132503030849705) (lf 68725718605853) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 130307900334283) (lf 16107044918)) (node (lf 990878240020267148) (lf 1745101) (lf 8255332443) (lf 16108003440)) (node (lf 15637815465) (lf 15101206673) (lf 3293523) (lf 15637815465))) (node (node (lf 13624369291) (lf 32439284424723) (lf 6510338135) (lf 16107044894)) (node (lf 1253401) (lf 68723839311901) (lf 132507057873069) (lf 12885606464)) (node (lf 35736342732825) (lf 15638077641) (lf 1007727) (lf 35736342732825)) (node (lf 6862972516324592599178) (lf 119860928987282) (lf 83572547584016) (lf 6862972516324592599178))) (node (node (lf 9731956871) (lf 12416622771) (lf 123709823844560) (lf 15704342563)) (node (lf 972878684850651272) (lf 4228341815) (lf 4722875450107657584688) (lf 16107724912)) (node (lf 1859747) (lf 6241755211) (lf 8657838145) (lf 1859747)) (node (lf 12684992653) (lf 423386199232135190) (lf 9664659472) (lf 12684992653)))) (node (node (node (lf 1597579) (lf 35737416622097) (lf 121510733439179) (lf 95667980976156)) (node (lf 1204243) (lf 66524816023577) (lf 15235342503) (lf 11677876270)) (node (lf 33537319477275) (lf 811075) (lf 16443539668) (lf 14630715482)) (node (lf 1384489) (lf 13960265870) (lf 3277113) (lf 1384489))) (node (node (lf 92919001325703) (lf 106114751766673) (lf 53332555702301) (lf 1335326)) (node (lf 99516339658901) (lf 846779546229620890) (lf 129758144512170) (lf 105565599039546)) (node (lf 990895282651824268) (lf 1468213065706651654) (lf 8255135803) (lf 1876088)) (node (lf 32438747504683) (lf 132505178579089) (lf 3342691) (lf 32438747504683))) (node (node (lf 24740957921293) (lf 102816485367955) (lf 6376054815) (lf 11678277678)) (node (lf 101715094462613) (lf 106115557187741) (lf 1080994217999302828) (lf 15369502784)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 909375) (lf 53330676293661)) (node (lf 1417261) (lf 6241853525) (lf 95667175669776) (lf 1417261))) (node (node (lf 783705509597364358) (lf 12416622741) (lf 827491) (lf 1335410)) (node (lf 50031738724379) (lf 4228309023) (lf 132506789224625) (lf 1597564)) (node (lf 1482915) (lf 14832738507) (lf 3350935) (lf 1482915)) (node (lf 1433647) (lf 66526963769431) (lf 95667712540696) (lf 1433647)))) (node (node (node (lf 1105927) (lf 35737416572945) (lf 120960977617050) (lf 10469531676)) (node (lf 12013707411) (lf 105565532881064) (lf 66528037642313) (lf 12885426230)) (node (lf 103914386186389) (lf 1859779) (lf 576527280542384184) (lf 128657893703776)) (node (lf 3825541129) (lf 62128917192721) (lf 3195205) (lf 3825541129))) (node (node (lf 900812294652502150) (lf 132504104607913) (lf 123709890977949) (lf 12885426206)) (node (lf 30238650343447) (lf 68723839311931) (lf 1941613) (lf 123157785346106)) (node (lf 53328528793629) (lf 5436416071) (lf 4722929499901061333052) (lf 15704457322)) (node (lf 102816082665643) (lf 132506252353681) (lf 3211631) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 1482805) (lf 4722803383716721393696) (lf 12886237248)) (node (lf 101715094446217) (lf 106115557073053) (lf 1648379043718709294) (lf 12885884992)) (node (lf 53330676293649) (lf 15772262603) (lf 8658067569) (lf 53330676293649)) (node (lf 7315365933) (lf 14832836821) (lf 13087408144) (lf 7315365933))) (node (node (lf 79724190736521) (lf 279253966913945638) (lf 1876195) (lf 11677384750)) (node (lf 50031738740763) (lf 4722659250934311747616) (lf 132506722107568) (lf 1876054)) (node (lf 1482925) (lf 15906513101) (lf 3227941) (lf 1482925)) (node (lf 4058562945784431820814) (lf 66526963769417) (lf 13087473688) (lf 4058562945784431820814)))) (node (node (node (lf 10134610055) (lf 97318524526737) (lf 53332555817045) (lf 123155772080156)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 16175145129) (lf 14630469686)) (node (lf 121506572181645) (lf 1745091) (lf 8389615723) (lf 15033401440)) (node (lf 11342766217) (lf 15101206729) (lf 3162439) (lf 11342766217))) (node (node (lf 10403045515) (lf 8855301943827363070096) (lf 123709890863261) (lf 14630469662)) (node (lf 47832447049751) (lf 68723570860061) (lf 68727060930605) (lf 12483182650)) (node (lf 35736342749201) (lf 14027399367) (lf 1056891) (lf 16107143280)) (node (lf 102816082649227) (lf 63228026216531) (lf 3342709) (lf 102816082649227))) (node (node (lf 25840603766799) (lf 7852171315) (lf 123709823844560) (lf 14630469667)) (node (lf 972861642219094152) (lf 4362592315) (lf 62129722695761) (lf 14631329882)) (node (lf 811043) (lf 15772246155) (lf 8658034785) (lf 811043)) (node (lf 15906218155) (lf 52232641470487) (lf 15369109520) (lf 15906218155))) (node (node (lf 97316510998665) (lf 1515577) (lf 1908963) (lf 13087653934)) (node (lf 120407060603019) (lf 106115490054320) (lf 549502933931933778) (lf 983126)) (node (lf 1368103) (lf 8707854109071898132620) (lf 3211559) (lf 1368103)) (node (lf 96218744414351) (lf 123159866671304) (lf 128653061865496) (lf 96218744414351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbea3a3c3450655 0x1040374749841e 0x1a41ce838c8e97 0x1d3e10c82fa8e9b) (w 0x116a3a8c0f70d6d 0x1d560a187538892 0x104a3abc52f0aa5 0xc5c256475986b6)) (q (w 0xdb43a3475b8626 0xcaa3afc38f0ebb 0x81a3b0c39d0746 0x84417d47638382) (w 0x18c40e086348ecb 0x1a5c17786368ecf 0x1d7e3af83908ed3 0x17723b5c1b303e9))) (q (q (w 0x139a3b6c143027e 0x170c2c345138a26 0x18741ad86248b0f 0x1dc61d284f08edf) (w 0x118423183d10eb9 0x5f23aec419082e 0xff423247738526 0x1dde11583068eeb)) (q (w 0x523bcc3a508c9 0xbe23bdc6dd0cba 0xec423242df85be 0x1dfe22484588efb) (w 0x18d23c0c44b0c7d 0x3fc00a478385ce 0x1484361478581f6 0x1e1435a47878d6a)))) (q (q (q (w 0x523c2c6b10ca6 0x3f4330c6df0cc2 0x1e163c2810101f2 0x1e2633a86ef0029) (w 0x195e36286570029 0x199633286e10029 0x194e35886530029 0x15f418c856f0b39)) (q (w 0x10d41cf832a8f17 0x1e3e0f283048f1b 0xcaa3b9c2950ee5 0x113c38047918732) (w 0x4c08347938c9a 0xc542094795801e 0x194400a47978626 0x87418247998d36))) (q (q (w 0x1a7414486fe8f37 0xfbc355479d8d8e 0x1c723cfc6a10d3a 0x1e8635086cb0512) (w 0x5a42c685c50ae9 0xb2c111817c8b1b 0x1a5435186510cee 0xb343b947a383c2)) (q (w 0x194634a86a30ca2 0x16223b9c51d0a71 0x15ae2bc824d0ad6 0x162637b865d02f9) (w 0x5f232ec5950631 0x126a33ac7310cea 0x15bc2be473189a6 0xb84319456f82d2))))) (q (q (q (q (w 0x113c22386408afb 0x1e9e0e082008f4b 0x1ea636582e10d41 0x19323d5c22b0601) (w 0x155436b47ad8aaa 0xefc20447af8ab6 0x15642aa871c8f63 0x1ed611883048f67)) (q (w 0x9c41ee81210165 0x18c4227868084e3 0xe24021806e8f6f 0x113c37b47b9871e) (w 0xdbc19547bb8c86 0x1ef623183890626 0x24c13847bf8732 0x9c63c0863c8127))) (q (q (w 0x9c4227844d0de1 0x1e061ae841284e3 0x1f0632384d10c89 0x1f0e31d844f0db9) (w 0x1f1631482b50d7d 0x1f1e325844f0dfd 0x523e4c2e505f5 0x2ca327c64f0cfe)) (q (w 0x2ce04a83dd0232 0x1e9437984490c79 0x1e960df82028893 0xd2c27b47cb80d6) (w 0x135434647cd868a 0x134434547cf8e66 0x11b2345c7cf09a6 0x1f3e00780470966)))) (q (q (q (w 0x1f4634083ef0d21 0x1f4e34284d50e2d 0x187c38f84270e05 0x11ec1bb84ce8fab) (w 0xc8c19383b88faf 0x1f6e28385188fb3 0xbda3eec335071d 0x5dc14c47df858e)) (q (w 0xfcc28c47e182e2 0x1f961c084f08fc7 0x1c623f3c249053d 0xddc26647e989e6) (w 0x5d40d484f709e6 0x5c40bb82968fd7 0x1fbe1fc85188fdb 0x14023f8c4b90a69))) (q (q (w 0x9b416d47f38492 0x1fde1c9838e8feb 0xe6c3fcc47b0999 0xaaa3fdc4f709e6) (w 0x15a23fec26704da 0x5a400085730b86 0x1ffe24a85168ad3 0x9e2400c5070c95)) (q (w 0x15442a4850307be 0x1c0428386fe87bf 0xa2436845518dfa 0x200432648038e6e) (w 0x2016120827c9003 0x14e23f7c28d0fdd 0x12e429d48078a0e 0x202e013838e9013)))))) (q (q (q (q (q (w 0x924283828d07bd 0x2036283850287bf 0x72a407c2490539 0x2046103820503b2) (w 0xbe2409c3d30885 0x82417d48158412 0x5840b18206902f 0xa2430248119022)) (q (w 0xa3428c4819850e 0x20761d0832a9037 0xe4240fc35b0969 0x10c25a482186b6) (w 0xa2417d48238082 0x209e15a82f6904b 0x9da414c1c10405 0xa2431b482b8492))) (q (q (w 0x1b1414486ec905b 0x7d610981f4905f 0xa34418c0b704f1 0x20d612482789067) (w 0x80a41bc103082d 0x80a41cc1db03c2 0x114103483b8336 0x20fe11a8084907b)) (q (w 0x106a420c49d09e1 0x1692421c313062a 0x16822cac5950b86 0x10cc3c645a18b86) (w 0x1e3623084650b4b 0x106a422c3a508bd 0x125428d484786b6 0x8fc0b982dc9093)))) (q (q (q (w 0x21361a084649097 0x1392427c28d0dad 0x10d419548518972 0x215621a841290a7) (w 0x118242bc3d70655 0xe9427a485987a6 0x21761b7841690b7 0x140a42fc43310a5)) (q (w 0x70c10348618492 0x1e461cf879090c7 0x1e3e3eb81e90f1d 0xc12432c3a50711) (w 0x15a2433c30704da 0x1102121c243048e 0x5ac00a4247859e 0xec61d8832a82d7))) (q (q (w 0x1182434c3470655 0x1004435c46506ea 0x5a2436c321064e 0x784181478b8f16) (w 0xd14230486f860e 0x112c341487188c6 0xe5c22d48738d02 0x21de15a82de90eb)) (q (w 0x5a243cc35b0711 0x217420d456b8ad6 0x21ee1d6846290bb 0x1f7a43ec5590aa5) (w 0x158417b47df8ab6 0x13361bd84cc90ff 0x13ca440c5650aa5 0x3dc2054883846e))))) (q (q (q (q (w 0xff41fd832a910b 0xeae1d583b0910f 0x13dc27881e50999 0x171c09985ea8763) (w 0x1484211840a899b 0x20ee41d82069113 0x1ee61c780210f71 0x222e023803f0719)) (q (w 0xf92446c0bb07c9 0xfe422b488f817e 0x224e21184569123 0x14d244ac235060d) (w 0x10c422b48978846 0x226e16783029133 0x154a2cec59d0631 0xbbc418489d8a46))) (q (q (w 0x227e29085529063 0x18c2450c14108b5 0xe22451c67705de 0xe22452c32d0726) (w 0x145a453c38d0046 0xfcc40d48a984fe 0x13dc0d483069157 0x50c31848ad846e)) (q (w 0x229a458c67b115f 0xfa423048b3874a 0x22de1f48456916b 0x102245cc0b907c9) (w 0x50431848bb81ee 0x21561ac8854917b 0x154a2cdc59b0631 0x22fe1778521089a)))) (q (q (q (w 0x16561e085950631 0x19e2442c52f1109 0xacc180467985ce 0x118c1eb84649183) (w 0x231621987589187 0xc02463c2cf0555 0x3b420448c98352 0x6360b0818c9197)) (q (w 0x11b223ec47d0a1d 0x594129446d82ce 0x71e0b181c684a7 0x7220e5c1630395) (w 0xc541e241c982c6 0xc5618a83c6878b 0x94212ac16504a9 0x58c0e6425182ca))) (q (q (w 0xd8e1898362839b 0x133a1e3c4790941 0x11ec26444a188f6 0x132e23d84ca8993) (w 0x126a0adc15b0369 0x11d428641b588e2 0x133e2b387548937 0x142a1a9c30b06a5)) (q (w 0x574126450b88ea 0x11ce23984c2849b 0x6121e0c30d0781 0xc24197418582b2) (w 0x57e0af846a865f 0x1fba235c4710e61 0x111444444c38abe 0x143e2b188748a1b))))))) (q (q (q (q (q (q (w 0x1f3a398c43d08c1 0xb9c13e475582ce 0x1f3e177883285cf 0xf923f7c2ef04f1) (w 0x159c22b4833888e 0x2226222889290eb 0x22323dfc3210f7d 0x15b4000488d87e2)) (q (w 0x15b62b981688003 0x5a22b9c57502d1 0x15e40b445758aee 0x5a62bd81688aef) (w 0xc622bcc5970631 0x16dc26b43198b32 0x135e2dd84d68af7 0x167a2cbc5c30b55))) (q (q (w 0x17142b945998b86 0x15e62e285788ae7 0x15da2bac5c10ae9 0x16e418c45778b72) (w 0x167e2d485a68633 0x160a2cdc5a90b35 0x164c00045838b26 0x5860b080148003)) (q (w 0x520b7c16f0029 0x58c00a416782ce 0x5960b2801482c7 0x520b6c16d0029) (w 0x19bc00a45938c5e 0x16a633580148b4f 0x522d5c60d0029 0x19a400a45b78ce6)))) (q (q (q (w 0x562e680148b73 0x5f2003c00702f9 0x440be400d801a 0x5f632c817c8023) (w 0x57e237830f02bd 0x59a187c47708d9 0x1b8c0be4167862e 0x11b631d859282fb)) (q (w 0x16a22c9c6eb0b4d 0x18642d545a78dce 0x16ae37685b68b53 0x522dbc6e50b71) (w 0x113444240158bae 0x16ee02287548b73 0x223a2e0c5591111 0xca43df45c3889e))) (q (q (w 0x3400381648b8b 0x18361bd84f48b9b 0xb7a317c0450391 0x2ec1f142df856e) (w 0x19a61cc84628cb3 0x154a335c0bf0fdd 0x10c1b1466f8d16 0x1fe2339c38f0712)) (q (w 0x1b8e27884f703ca 0xc12162c2c50add 0x10fc43d475585ae 0x72602081c88f7f) (w 0x193a43dc2b705f1 0x22160068011000e 0xc1414a82930462 0x2302447c6890606))))) (q (q (q (q (w 0x149c3d8489384fe 0x107446586309183 0x1a041df85270c1e 0xcac21e84330d06) (w 0x232e347867f0d12 0x232a466c27f0605 0x1a24195843310e6 0x3bc20448738cfe)) (q (w 0xfcc05c83e29197 0x109c1638538919f 0x1282468c5070a4e 0x12b425a88d383be) (w 0x21ce439846091ab 0x154a46bc02102c1 0x206c33b48d98a4e 0xfa434886930a0e))) (q (q (w 0xcac43983fb0bde 0x206e347867f0d12 0x75c239859b0b69 0x11ce1ad841883af) (w 0x193a2dac27f05f5 0x1046208888b114e 0x14da01ac03501c5 0x12f43c548738972)) (q (w 0x129429b44bd897e 0x8c41668304894b 0x236e28e86928f17 0x13ca46ac35b11a9) (w 0x109c20448dd898e 0x1a2444248df81da 0x6d60cc81b4910b 0x145a470c5070a69)))) (q (q (q (w 0x65624c84e7032a 0x139e457888f0cf5 0x140233dc23b0609 0x98c24d48af82be) (w 0x1462471c5150a36 0x15e42d88515036a 0x16c616a800c836b 0x1fc2472c14305ed)) (q (w 0xd8420c48e78a0e 0x16040c248e9820a 0x23ae13482528b03 0xab2476c2b1055a) (w 0x7160e288ef81fa 0x23c620c80a30789 0xc9c21a835910aa 0x21561d5846286b3))) (q (q (w 0x12d425681bd0941 0x39404980e691e7 0x127437140938606 0x10e419548f58642) (w 0xdec46948f78876 0x12b2469c4ad096a 0xdd43a348f9898a 0x1314278474787ae)) (q (w 0x23c6478841291f7 0xaa415680a104a5 0x23fe0ec823c91fb 0x240619183271035) (w 0x23d247dc3ab11f5 0xdd41954903868a 0x234c19388f0920b 0x4f431848d391aa)))))) (q (q (q (q (q (w 0xf861df83e08c63 0x23c2483c3d10eb1 0xd5c195490986aa 0x24360ef81c69217) (w 0x243e03380630c9d 0x168632e85a106a5 0x234a32cc3f10cb1 0x23dc20c48d386b6)) (q (w 0x244e020838c9223 0x241a48ac35f096a 0xcc41c4490787ae 0x23c41ff8747122f) (w 0x238248cc35b120e 0xd5c47c48e18a3a 0x1064051841091f3 0x1dca208c35b0eb2))) (q (q (w 0x201c34947738a0e 0x18c42f784e70566 0x136c29a44e788ae 0x1a4c26dc50708aa) (w 0x1a3c348868d0aa6 0x1a4427386850fa2 0x236c34287d10d1e 0xdbc42b44e78d1e)) (q (w 0x201e1af838c8d1b 0xe2246dc37109e1 0xe6c40e491b86ae 0x236e46d86e2903b) (w 0x1fda441c49f1105 0xcd41c847f7865a 0x1f64327890f123b 0x106447880a301fe)))) (q (q (q (w 0x19bc208875906b6 0x183c2118683083a 0x147434284e70862 0x1452327c6930d1e) (w 0xcf40da491f8a0e 0x1364283845b0a2a 0x1a142738429085a 0x1a4c34886870cfa)) (q (w 0x1a143e8868f0c9e 0x6360cd818c836b 0x19f62cd85bd11c5 0x99617b82650a2d) (w 0x1074208851d0cdd 0x1a1427384230d06 0x22b416b88848823 0x1044458888f05aa))) (q (q (w 0x18c42f784310c1e 0x1a142738693036a 0xea432744118d1e 0x6d445e85cf0822) (w 0xefc1f141b58d0a 0x139e1f086808823 0x148420383bf0d1d 0x10422e7c6810d26)) (q (w 0x1e4423145ef8172 0x19fc34481b51202 0x193e16a81248c63 0x10dc341841d0b9d) (w 0x11941a0838906a2 0x1e44318843f1036 0x19fc34481b51202 0x171419684e68b9f))))) (q (q (q (q (w 0x119423183e90882 0x1a240da89010f22 0x139e2e786830cfe 0xd041c4835b0cdd) (w 0x24043c884351036 0x147433f8689036a 0x1e44231869309ce 0x19fc34481b51202)) (q (w 0xd0443c86e28b8b 0x24043c8881b0696 0x24222e7c67f0d12 0x17142e78631886a) (w 0x119427381b51202 0x1a240da89010f22 0x23c20dac68f0cfe 0xd0433944e7886a))) (q (q (w 0x173e12488308b8b 0x13c2337c3bf080d 0x1a4233fc32b06f6 0x6d634981b50aaa) (w 0x4ba173c24905cd 0x108c356468381b2 0x1a2614786aa8d0f 0x12f2348c1c10561)) (q (w 0x214224cc4970932 0x148c34a44bd89a2 0x1f4628f88088d27 0xbe2404c8150405) (w 0x3cc00048158422 0x10f4195400181e2 0x8340b440f1887e 0xd5c3a640f38416)))) (q (q (q (w 0xab413482b0841b 0x4400687988e9b 0x404156481b8d46 0x134437186a690a3) (w 0x1a7c1c4835b0d4a 0xd041a583210846 0x50428746e3868a 0x1b8e37186ac8a1f)) (q (w 0x8601081fd0319 0x134424986a709ee 0x63634d86a5061e 0x63448c866f0d3d) (w 0xe24354869d06a2 0x151c351869b0ebe 0xd041a583230a9a 0x7f63718451068a))) (q (q (w 0x1aa21a5c4a70925 0x1a7c319866f8bde 0x1b8e1c4854d06b6 0x1a9426889030d4d) (w 0xff42f8869d0dc6 0xd041a281fd0d42 0x6341c741fd87d2 0x145428386ac831b)) (q (w 0x1aac24a854107d2 0x206a0c6c6a9031a 0x4f431946e3800e 0x151c2a088969037) (w 0x118c350488f8a0e 0xcac35683d7111e 0x1a8c34d84b7098a 0x223e354818d03fa)))))))) (q (q (q (q (q (q (q (w 0x1aa42a083e9123d 0x1aac44784f1092a 0x121c100488f8d5a 0x223c43c869e912f) (w 0x143c350488f831a 0xefc46785f1110e 0x18cc2e886ab0d3a 0x241c34f838f00d2)) (q (w 0x15341f4891b0656 0x1a9c35484d30cee 0x1a8c0fe818d111e 0x194102418d8d36) (w 0x223e0e082ac8a1f 0xfec34e866f0be1 0x6342a683e90f22 0x19be319869b0d46))) (q (q (w 0x1a1c2a6854108a9 0x63433786a10726 0x134c33b466f87d2 0xe6c3cc86a700da) (w 0x1d7c195803f0146 0x241c1ad87590832 0x1a8c0c6874703fa 0x19bc34f46878d36)) (q (w 0x13bc102466f8d0e 0x174445086328d0f 0x1a841f4854d0752 0x1a9c1c98541074a) (w 0x63433786a509a2 0x19be2438686831b 0x1e02343c06b0721 0x7f41cd832b07a2)))) (q (q (q (w 0x1a8c035838d0e8e 0xf143ac475f8d36 0x1a9c26886a5120e 0x1a6c1c687470ebe) (w 0x1d7e035800b0d46 0x15341f483e10d51 0x63434e88a1865a 0x1d7e3af88ad8d3e)) (q (w 0x1240c68491040d 0x1a7a3afc06b0ebe 0x1aa4195890707c2 0x1a8c34d84b3098a) (w 0xd7c19681fd0a9a 0x1a9c0c6869d0d4a 0x1d7c33b84d509a6 0x1a941af891307d2))) (q (q (w 0x22c63af867709aa 0x241c34f88a10319 0x1a74458839b0656 0x135426986a50d4e) (w 0x1a8c34d875f0cee 0x22e42f8439b83fa 0x1a8c34d88870d3a 0x634196854d07d2)) (q (w 0x139e273832a8ebf 0x139a3afc75f0c65 0x1a6c3af832706aa 0x214a273c1fd0d46) (w 0x2264356475f87ae 0x3ec3198611026e 0x15342a083e9082e 0x1a841cd83350f32))))) (q (q (q (q (w 0xcac1e8818d09ce 0x1a6c35181fd06aa 0x1064051841290a7 0xcd43cc88530147) (w 0xffa0c6c39b031a 0x7f4273818d07ae 0xf4420b418d915a 0xdb41b141fd87ae)) (q (w 0x139e21386ac8737 0x118a371c6a30dc5 0xa541834853874e 0xc0a456c2351143) (w 0x22f616a88b18526 0x221a3aac22f0ea9 0x3e409447bf8f7e 0x240616a830291c7))) (q (q (w 0x1b8a481c0690409 0x238a484c2d705aa 0x62410040ad815a 0xab405082a891c7) (w 0x4a40f380589227 0xa543714919824e 0xcc4195491f8526 0x934291849a9243)) (q (w 0x97e12f858b0b7a 0xe220a6c14d0c11 0x9a416e449b8742 0x162e04e816485bb) (w 0x106c20c83d31209 0xe3a482c33f0b7b 0x584103439b8736 0x52c43b492382c6)))) (q (q (q (w 0x12d448684ac90ef 0x24963ce82fa921b 0x24161c889050719 0xf1243dc20f10f5) (w 0x10f43c843c587a6 0x1184493c46507a7 0x1e4421f84629253 0xbe2495c3fb110e)) (q (w 0x13c2b4492d841e 0xdc425a404d809a 0xbb43194569895e 0x2fc1f1492f85e2) (w 0x18dc0a085d49263 0x131c25749338d96 0x179411486d4926b 0x340038592926f))) (q (q (w 0x87400349398e56 0x76c0e5493b8446 0x1e6c48f493d8402 0x24fe17782eb0ca2) (w 0x18ca4a0c6430021 0x24fe49f87838f06 0x19da33cc2ed0cf1 0x24fc33c865105d2)) (q (w 0x802174c305059a 0x34003816302c2 0x2504321816182fa 0x1b8c17682ef110a) (w 0xba614a829305d2 0x80c100803f11ad 0xbbc17586948ca3 0x34008846c85d7)))))) (q (q (q (q (q (w 0x1b8c17786431276 0xba414a8293043a 0x19de49788a285d3 0xbac3c142e985d2) (w 0x1e0e48986508cf3 0xab20b0c01102c1 0x22160db87838f06 0x15f63b482e50af9)) (q (w 0x11b23b4c3bf0a05 0x443218007001a 0x4432b48a38c86 0x235e3678007001a) (w 0x13fa174c2e90af9 0x29420d492f877e 0x24fe13682a89277 0x25060d1819d0401))) (q (q (w 0x250e0db88390559 0x18b249fc267127d 0x4ba4a2c423084a 0x251e21f846306f2) (w 0x1c724a4c2530555 0x1ff44a4494b8a36 0x1a1417686a09293 0x187421887108d0b)) (q (w 0x141c2f2494d928a 0x104156494f8bd2 0x1184435844092a3 0x1a74176868092a7) (w 0x255e165830292ab 0x1e8e18187a3060d 0x15f24acc5f105d2 0x228a4adc2e9060e)))) (q (q (q (w 0x256c111821d12ae 0x15f433b85ed05d2 0x255c177895892af 0x19dc0f7829b0afa) (w 0xb2c12782a692af 0x7ec10e82230022 0x228c17786e2854f 0x4a41be805892b3)) (q (w 0x24fc181437d824a 0x70425a495b8596 0xb2c4a0816092bb 0xc8c220495f859a) (w 0x25343ea44418642 0x21c622088708fab 0x253635382ef0c8d 0x1a724b0c3050af9))) (q (q (w 0x151435485070fc6 0x255c17786ab0d5a 0x258e2be830704fe 0x19143fd88731299) (w 0x192440089410382 0x6a4326854b0a8a 0xb34165895912c6 0x19dc4b082b30afa)) (q (w 0xdf24b0c57d060e 0x18f21bec00b01f2 0x1924400851907e6 0x1514181827f0c96) (w 0x88c4ac82cb12ae 0x15f44abc961043a 0x139c29a49658cee 0x40c352869f0972))))) (q (q (q (q (w 0x151448982ab0382 0xbbc35685070a96 0x1aac1be86a90c22 0x93c165894d04de) (w 0x88c4ac896505de 0x2584114821d0456 0xbbc3d186770afa 0x19dc0f7829b12ca)) (q (w 0xa6c3d1437d8afa 0xbbc2be867703de 0x13941c987dc89cf 0x1a9425c854f0a8a) (w 0x7040df81fb02c6 0x82434d837d127e 0x19dc2be822b129a 0x146420e88b486fb))) (q (q (w 0xbbc1be86ac8a97 0x15f4165830509ce 0x8040e087fa86fb 0x874111895889cf) (w 0x15f433b837d12c6 0x1e8e0c5820486fb 0x19dc2be837d12ad 0xeb41d9832a916b)) (q (w 0x7c0128204875b 0x24d60dc8934929b 0xd861b080ff0831 0x1934290885f0c7d) (w 0x72a4abc6430c76 0x25044acc2050082 0x25860d1819d02e2 0xc8c18d83ab11e9)))) (q (q (q (w 0x232e29788ca8647 0xcaa4b1c3bf0a09 0x40420b4965876a 0x25a6211863e92cf) (w 0xe324b5c35b0719 0x19324b6c3a700d2 0x21ca4b7c6350a46 0x157c3a248738aae)) (q (w 0xf1a3d9c7b30e3e 0xfcc2fe4971868e 0xfc438e497387de 0x17e24bac9730c0a) (w 0x1bfc4bbc6f307f2 0x1094465497592ea 0x1c5c1f885fe884b 0x180c1f8871a9197))) (q (q (w 0x106020820092f3 0x25ee16b82d51145 0x1df2020c0410409 0x228a190c321110e) (w 0x8124bec2370462 0xaaa4bfc1a70342 0xb843634981849e 0x160c2d149838d3a)) (q (w 0x172c0ab86408b07 0x251c44341578eda 0xf601e805a8b47 0x16e11782350dc5) (w 0xa7a3aec4370eb9 0x261615f876d81d6 0x154a4c3c0af01cd 0x13543b5498989aa))))))) (q (q (q (q (q (q (w 0xc3e18b830e8ed7 0x243a175c37d05d5 0x55c499437d80d2 0x243e4b9897682af) (w 0xb7a346c3130d19 0x155c25e42df8ab6 0x2b616880ac897b 0x97a2e6c0110b99)) (q (w 0x15543b9425f89f6 0x1dce2ab87d089f7 0x10423e8c44f1261 0x11dc2dd49318896) (w 0x237e22688de8b77 0x2302446c4471119 0x15543ed48c18896 0x239e29288e68fb7))) (q (q (w 0x16f2185c30b0b41 0x15542a945a19086 0x23462aa88d08b7b 0x233a0cac55d0329) (w 0x156c29c48cf889e 0x25ce225840c9267 0x12624bbc44508b1 0x11342f7449988e2)) (q (w 0x17be22788b8889b 0x1d9245cc55f08b5 0x153426d498b85c6 0x30400280c289b7) (w 0x30e0be85cc8183 0x19622e6c52111bd 0x112c1f04447888e 0x112e2ae88e687c3)))) (q (q (q (w 0x22fa2dec51d0b79 0x15944c546598aaa 0x136e2a084da917f 0x237e38f81370c59) (w 0x13ea473c2c71265 0x107420b498b884e 0x263e1ad8904931b 0x72a4c8c29b0cf1)) (q (w 0x264e100804103be 0x13ca4cac2bf09f5 0x25ca4cbc47908f6 0x19424ccc38d06a2) (w 0xefc4b9499b808a 0x12bc2b484a092e7 0x267600889228ad3 0x1c00680110b55))) (q (q (w 0x24c4379499f8e5e 0x141c38049a18e06 0x26c08449a38dfa 0x269e0dc8200934b) (w 0x13da317c62f0555 0x109c46049a99092 0x440b349ab81da 0x26b623b8007001a)) (q (w 0x26be39f85070e75 0x26c631484270e19 0x19e22bbc5770b21 0x11c0844591916a) (w 0xaaa33cc913055a 0x247249dc1031276 0x7043c1491d80da 0xc4c18e88f29367))))) (q (q (q (q (w 0x19410348f3862e 0x26de032846c936b 0x24c24a6c94d08d9 0xccc1c549b987e6) (w 0x15a40f284ae8667 0x26f610985ca9377 0x26324dfc3f30fb5 0x13ec325498d8776)) (q (w 0x270e11188e29383 0x19224e2c1030ca1 0x10c4159864b09f6 0xb3c304864d0c82) (w 0x272628e8648938f 0xc1c23081a50125 0x272e0e089c28127 0x12e42ab85070a6d))) (q (q (w 0x273e28e8500939b 0x26b649f89411359 0x239a496c2c71259 0x3a415149d18a0e) (w 0x16da4e9c9910832 0x1c8c008800d000e 0x275e0db891293ab 0x2766008800702c5)) (q (w 0x1872150c9910541 0x26443b549db81d6 0x1f9e29487e68ed7 0x8024edc0f713b5) (w 0x1aea4eec17f035a 0x17e24efc5290a4a 0x154a4f0c0bf016e 0x157c44849e38abe)))) (q (q (q (w 0x2246224871b0c06 0x3400880070cc9 0x4a401d805893cb 0x2644415403b825e) (w 0x3bc07b860880b3 0x17c405c869c9057 0x4f42ee49e193c2 0x3400a49e78272)) (q (w 0x279638a89e493d3 0x113249cc0111271 0x11242a9444d87e6 0x27b61d484f693d7) (w 0x27be1d884a709e1 0xa7a4f8c0bf04f5 0xf6423e49f39322 0x21861df886087b3))) (q (q (w 0x221a4fac0eb13e5 0x1bdc30d843f0dba 0x27e6114830493ef 0x32a4fdc22f0609) (w 0x278441a40198032 0x2224fec9910d3a 0x124a0f5c1eb03ca 0x61c10249ff8316)) (q (w 0x2194426832a830f 0xeae37b86dd0756 0x166a426c9a30a2d 0xb041624a018852) (w 0xb160f487828583 0x1672501c1dd0395 0x2802502c42d0852 0xa0c2b74a01885a)))))) (q (q (q (q (q (w 0x3e43bd4a078516 0x16e61a885b89413 0x1fca239c10108e5 0x1c0429186fd1346) (w 0x282e03387dc8fe7 0x1e92506c0f70de1 0x1ac10147a580c2 0x28461ad80a2941f)) (q (w 0x229a509c06d1021 0xd741c64a1586b6 0x82416f4a1780c6 0x22ce1ad88b29433) (w 0x13ea50dc9911139 0x1bfc3ce89a30a96 0x152e37e86c70ab6 0xbda407c80f0df9))) (q (q (w 0x287615b855b1322 0x162250fc88708c9 0x154a510c2270442 0xd942ce4a239322) (w 0x13141ab84b2944b 0x28a61ad8270944f 0x152e36382b70a95 0x1bca515c3a708c9)) (q (w 0x156c4c888e50a96 0x152e31e86c7056e 0x2396291899113d5 0x28aa2a5c79d0a95) (w 0x10f41d647bf8f7e 0x186a4f5c46508c2 0x27ca516c5d90f7e 0x10744224a0d941a)))) (q (q (q (w 0x152c3594a2f87d2 0x4d451686f28a97 0x1b7437b8143027e 0x18f2516c13b0bf2) (w 0xa542c44a0d941a 0x28c6182830705ae 0x3a4075875d0c35 0x28c2519c6dd0dee)) (q (w 0x9bc01d4a31917a 0x22f416a890110da 0x221c3c64901886e 0x92429189f2946b) (w 0x28de35980f70d3a 0x9fc2c488bd13f9 0x28e61818223043a 0xacc15f861b060a))) (q (q (w 0x273a51bc6b3146e 0x1be446984690aa2 0x1bf411586fb09a2 0x28c43b6861a9477) (w 0x9f23b6c5231322 0x1db44f0829d13ba 0x1a7412485231322 0xa7e519829e8edb)) (q (w 0x1a741248a3b0ed9 0x1bf451b86f10d66 0x28c413f89fc8edb 0x28e435986fd0602) (w 0x1db415982bf0c36 0x28323b6c6fd0d66 0x8742c449dd8a46 0x283651888bd0446))))) (q (q (q (q (w 0x9fc2ab87ab0df5 0x186c50689fd0aa6 0x9c44ee82b3057e 0x92431e85231322) (w 0x155c47249dd8d3a 0x18c6193863091cb 0x2644224887d0de5 0x148c4c8829f0a46)) (q (w 0x18f43b689dd0492 0xa7e35986fd0d3a 0x1bec2c4890111c9 0x8ac1118229043a) (w 0xacc18282bf0c36 0x18f43b689dd053e 0xa7e2a586b30dfa 0x1db607b8a330de1))) (q (q (w 0x1bc243ec1ad0541 0xe6444348e5884e 0x148c4c889849203 0x27763c8845e930b) (w 0x1f9a4fec79d0ffd 0xfec1d647e79322 0x1c02506c46108c6 0x152c380429f853e)) (q (w 0x1f341bd832a8a97 0x264440747cd89ea 0x1c0435985230d3a 0x7cc02c86fc901f) (w 0x1a04359869d101e 0x57c3f94a31853e 0x6bc50387f38b5e 0x196c37a8a31101e)))) (q (q (q (w 0x1a0426a86b30d3a 0x1fca407c6ff053e 0x135432d86f50ade 0x1fce38082b9057a) (w 0x1fcc518c18104ed 0x1acc4c886fd0492 0x1bfc14f86810d3a 0x203c15988cd101e)) (q (w 0x7c402c47f38a96 0xa764c8829c80b3 0x28c2407c23b13d9 0x156444e428b8516) (w 0x264422487010de6 0x124a3f9c7f30d66 0x127419889ef0f72 0x1f3420083ab0476))) (q (q (w 0x119423189f7087e 0x1b7437b861b1186 0x1a0426986fb074a 0xafc07587e68757) (w 0x18f438083ab0f73 0xa821d5c69d0dfa 0x155450d489d8a46 0x60c0c08242919b)) (q (w 0xa8a0d7c1af0362 0x1c0429189910eda 0x1bf434e82490c7a 0x90e46687008363) (w 0x28a425a8469139d 0x92438089a30486 0x1a740d686ff0dfa 0xeac0d881b30df2))))))))) (q (q (q (q (q (q (q (q (w 0xa7c35987f30d02 0x26444c441b18a96 0xa7e2cb815e8487 0x142428043ab8ada) (w 0x14262d6816902be 0x18f22a5c3b708c5 0xf5c3e6459793c2 0x1f361d284f68edb)) (q (w 0x24120fac05f03e9 0x11625a8823008a 0x7960ec81e50965 0x16221d7c3af12c9) (w 0x2223f9c2390466 0xed427b482380aa 0x10dc23143b5893a 0x2596443845e919b))) (q (q (w 0x37a4c4ca2d0c79 0xa2417b49cf8692 0x147c290870893df 0x28b614486109453) (w 0x1c3a518c51d0e19 0x2012519c7450846 0x170434f4a3782fe 0x83e10788249473)) (q (w 0x27b2477c1bf11dd 0x14742854a3b893e 0x16fc1b5853b0a7a 0xa04079856f0b36) (w 0xf9a079c20b050a 0x1e8a105c309061a 0xdac29a430980da 0xb262bb82c8861b)))) (q (q (q (w 0xefc285c3e90fa1 0x15de035883a8a7b 0x1cd22dfc5211461 0xac23d1c51f0a3a) (w 0xb760e082ad05ba 0x81a4dac1c11369 0x28dc1004a3180da 0x13443854a378562)) (q (w 0x1c442938742947b 0x147c38b45bf8b7e 0x290610f8202947f 0x17c2521c0570655) (w 0x17d2344c8190d12 0x17b240cc819109e 0x2762427c9e10176 0x4224ecc17d001a))) (q (q (w 0x242a522c011001a 0x24c2485c4ad0626 0xe4c1bf4a47817e 0x292e144866a9493) (w 0x1d921f0c32d07c1 0x18bc15447658512 0x24e639589388c5f 0x174245bc41d116d)) (q (w 0x133a526c5e70512 0x108c4bb44cf8726 0x25a64b4864c92ef 0x1c2a527c03f0211) (w 0x1bf2528c62701da 0x29141584a538a3a 0x10ac2ce4a4593b2 0x27bc325442b885e))))) (q (q (q (q (w 0x151c3b4442f8c66 0x27be29187108ed3 0x11c623a84710a29 0x295637880bf0d3d) (w 0x14d429c836b03ad 0x295e0de88fc83af 0x9ea411c2331045 0x3f45044a5983e2)) (q (w 0x296e1c980869413 0x21252ec3ef0b81 0x30c5224a5f8062 0x1c00889e8948b) (w 0x2986218862893d3 0xe00180050215 0x49a531c0f70d29 0x2c40934a6580ae))) (q (q (w 0x14bc4f744398872 0x299e1f4893093df 0x28ea3b2c5610ec9 0x14c04342398472) (w 0x6f426381ec9477 0x14ac39c4a6980aa 0x228a295ca290e22 0x49a514c2d305a2)) (q (w 0xb442c44a6b8e8e 0x28b6516862a94db 0x16a2537c0b101cd 0x29c600680070022) (w 0x3400380110b4d 0x29d6124896294e7 0x29de27981e90ff5 0xc5c00783131219)))) (q (q (q (w 0x16362c6829094f3 0x1b22402c8050551 0x4dc30a4a7b9262 0x29fe0f484f294fb) (w 0x2762540c5290d5d 0x4dc3094a8383b2 0x1bf429286f8950b 0x2a262928738950f)) (q (w 0x2a2e360852d0e6d 0x2a3609b81410b91 0x1aea4dec9bd0c8d 0x147c3614a8f8a46) (w 0xb2c4584a918a5a 0x191428f864c9527 0x2a340a685ca952b 0x1e1e4f78786829b))) (q (q (w 0x27be29485230e85 0x27bc361851d0d7d 0x2a5e099861e93df 0x17d254cc2cd13f5) (w 0x17b254dc143027a 0x198254ec14302aa 0x2a7e008800d000e 0x2a8609e81370bd5)) (q (w 0x2a842f681490c11 0x29ce3938a729543 0x2a8e38780f70d81 0x27a254fc707153d) (w 0x10c43154aa58bbe 0x54c2f64aa78e8a 0x4f42e341538282 0xbfa0a9c1530b96)))))) (q (q (q (q (q (w 0xb5449c4aa9845e 0x2a3e5488a8e9557 0x2a7a556c35b1219 0x1d0a557c2d705aa) (w 0x1ce23d1c7a31512 0x2aa2544ca91151e 0xb5c2d84a8f85ae 0x298653087428b63)) (q (w 0x8dc548c49f0ff5 0x22f44f44aa982e2 0x27a60a08a8d0bbe 0x189a2d8c5b105fd) (w 0x8d45384a8d930a 0x2ace0b184b49563 0x106a538c62314e1 0x2ac2409c4191026))) (q (q (w 0xc0c18382cb059a 0x189a558c89b0c46 0x1be255ac5c9072e 0xddc0f548cb9196) (w 0x13ea0f5c4cb0992 0x29fc18244c98862 0xd2401b44cb8462 0x1ed201bc0850112)) (q (w 0x2644151434985ae 0xc8e19283228547 0x23ea212c4450849 0xc6c19047b58652) (w 0x24e14a80928643 0x29a23a4c2e30e91 0x149c43042338466 0x90e296824290c3)))) (q (q (q (w 0x83a0aec15d035d 0xbb43b241af85c6 0x149e2938a74841f 0x14623b2c8431221) (w 0x155428b48fb8abe 0xb8617088249223 0x274a208c4450821 0x164421744458a52)) (q (w 0x19f6238867c885f 0x1ed2079c28901e5 0xc9419047b5863a 0xc9617789f08643) (w 0xa2a41ac9911069 0xb4c119428b85da 0x6be2b081ae8467 0xb8226dc54709b5))) (q (q (w 0x265c3b642e18ac2 0x273628f89cc8edb 0x2762079c55b01e5 0x74c14e455b83be) (w 0x274e08088c683a7 0x100623288c30801 0x26e630389b90e21 0x1d124c5c2bf1315)) (q (w 0x3bc31649b99372 0x176c09c85fa93e3 0x4e42e44a698c7e 0x133626685ec94eb) (w 0x29fe32681310c59 0x2ade32381310c4d 0x2ae616682cb133d 0x2aee16682cb1271))))) (q (q (q (q (w 0xbfa428c2cf10a1 0x4c453a4abd85aa 0xfec42a4a75899a 0x171420043fb88c2) (w 0x1b6a2e2c86d08ca 0x7a42b4420b8416 0x1acc1f786b6957f 0x70447987829583)) (q (w 0x2b0e1f7893091e7 0x1902562c0a30b25 0x2a5e0a685dd152e 0x1c02225c41d0895) (w 0x1e6a563c71f07de 0x10449e479b85ae 0x2ade55b8600927b 0x187a564c51d0e89))) (q (q (w 0x108c26d4acb8262 0x180c0988628959b 0x2b4615982a0959f 0x3c189806f0721) (w 0x172a569c0090622 0x29d42668609028a 0x13364ac8200828b 0x16244cf83ef13c9)) (q (w 0xeec20e875892b3 0x1bec1f7871894eb 0x14a43604ad58e7a 0x2b0656086c095af) (w 0x18fa56cc223060d 0xbfa56dc82b13b6 0x58c2b44add846a 0x80c0ee803695bf)))) (q (q (q (w 0x2a6c54e8636806f 0x14c62988874953b 0x18da403c063100d 0xa3c3a44a7d94fa) (w 0x116c26e82fa95c3 0x50c30444dd8aa6 0x11b20a7ca7d029e 0x192a53ec6570286)) (q (w 0x294c3804ae38286 0x207640e838894a7 0x2b9636c84310c29 0x201a559c7971565) (w 0x50c36748078752 0xea450b4ae78c86 0x191422786f8942f 0xd6c2d0887895d3))) (q (q (w 0x2bb6276886695d7 0x11b2577c3351041 0x191a578c77b089e 0xe22579c6fb089e) (w 0x112257ac3110626 0x11ec2784af788c6 0x113c2ec4af988f2 0x26f65798213137a)) (q (w 0x1ace359844f0c69 0x1a7257dc27f1069 0x192257ec633089e 0x2c0637e8aff889e) (w 0x113c32483df0bd9 0xf7e57e81b10d66 0x26f424a89ff0f6d 0x15342a184bd09c6))))))) (q (q (q (q (q (q (w 0x2bfa227caf30972 0x138e3c989a30a0e 0xf7c41b844f15e1 0xf443c084130702) (w 0xe641d38393110e 0x2bdc3dd8791074a 0x1f1c3c987970892 0x11242308ae9061e)) (q (w 0x152427f8b008703 0x234c23487590776 0xe943e384e30702 0xe06138844915ee) (w 0x9ec1ccc84f0b2d 0xc8c3f88af287bf 0x138c198887915d2 0x10742a485430f8e))) (q (q (w 0x1eec19585a50f26 0x11241c08433086a 0x7ec03743818f86 0x12d2219c915096a) (w 0xe0413844498cf2 0xe0642f846284e3 0x2b7a227c05d0ed5 0x205c27b44e382da)) (q (w 0x138e0b384e28a87 0xc1c18287e10fe9 0x153613885528a93 0x1cfa2a9c8190d2d) (w 0x1c422cbc55d0aaa 0xa342ff46b393e2 0x1e064c984f48ed7 0x1e4e2aa85570e79)))) (q (q (q (w 0x172609f81350b91 0x19023dbc2711175 0x1eee0a985fd13ce 0x1f0e38b81430da1) (w 0x11623e3c1430d91 0x1f1c31f445984e2 0x1fc63e186448f8f 0x1fd631f81350c39)) (q (w 0x18542fa81310c6d 0x206609d85ea902f 0x22da22bc27108ad 0x1df4078484f84e2) (w 0x22de50c84f48efb 0x288a45dc7c70e05 0xdd4306499384e2 0xece1d984648c1b))) (q (q (w 0x20622cbc5970e89 0xa5456c4819826a 0x10261388408937b 0x1b2c30f81350c81) (w 0x8b41da414f829e 0x1ede29787b6876b 0x1b624f3c9f90f75 0x1ebe3d787450ac2)) (q (w 0x20642f681470c11 0x173431a4147902e 0x18b409a86d8902f 0x2056171881493e3) (w 0x184a2cbc7930b2d 0x1e4e35a86c3102e 0x205e25c85570a69 0x143a4ffc1711521))))) (q (q (q (q (w 0x58c328450f8316 0x1f2250cc0fd01f2 0x9c42034a238412 0x2a464bf83c6880f) (w 0x1e0a56cc1bf02c5 0x2b7e17b82090566 0x1f22574c0cf0249 0x9c44f14af18432)) (q (w 0x18240a585ca93c7 0x2b7e56f82fa95e7 0x18ca571cae30e39 0x2bca57bc6a10286) (w 0x9c422d45c98b92 0x102e138840a88b7 0xf9222ac27108a9 0x9c41f343e584e2))) (q (q (w 0xf8e13883e287cf 0x21d2206c2710819 0x9c42de487584e2 0x236613888d88b7b) (w 0x22e20dac2710369 0x9c444f48b984e2 0x90e1388242913f 0x1d5a50dc2711435)) (q (w 0x9c4440475784e2 0x1ec613887b09103 0x82a44cc2711131 0x9c4298420b84e2) (w 0x9c613884dc8a63 0x18ca26ec5590e85 0xf8c1ccc9e10732 0x2bce1d28af893c3)))) (q (q (q (w 0x2bf61df80ed0811 0x1d0a57fc3bf07cd 0x7042244b018aae 0x2c0e3df86288893) (w 0x18a4582c43108b1 0x2c2620e8458960f 0x1192585c8bf0d1d 0xe4c22d4b0d8eda)) (q (w 0x239a588c4f7161f 0x134c2a64b138862 0x2c5e0a18648962b 0xb5408d883f1271) (w 0x158c58a411b85ae 0x34c183483f9322 0x179436a8937010a 0x2a3c11a89389633))) (q (q (w 0x33406780af010a 0x8ec41f873a819b 0x34c2d8483f8daa 0x1a3c41f80850062) (w 0x3fc35f87871632 0x1cac029803f01fa 0x16c62f286030daa 0x39c41fc2931271)) (q (w 0x4bc3a3822f046a 0x1cac0668087010a 0x2ac40854b198dd6 0xf64139410b8806) (w 0x42c386810104aa 0x8d449c829301ce 0x18a408a80550236 0xf6614a883e8217)))))) (q (q (q (q (q (w 0x2c6402a810b05fe 0x164c00f801d0236 0x180c36a809b0b62 0xc1a00ec6290bca) (w 0x46e02a810b87b2 0x9cc04e8ab104a9 0x261c09483d708fa 0x1fc49c80af05aa)) (q (w 0x1541ec811b046a 0x8d452f411b8c52 0x49416b82d51272 0x336314811b019a) (w 0x8d449c80af0c9d 0x2a3a08dc10b00f2 0x46c02a82d715d2 0x1794314801d019a))) (q (q (w 0x4f40a081370c06 0x7658b86d50c92 0x2341a2839d0655 0x24e411a803101ca) (w 0x1bac39580b1015e 0x2aaa066c75507b2 0x33406e81250062 0x24e2066c75507b2)) (q (w 0x2bc08e811b95ba 0x2af449c425587b2 0x95406e803100fe 0x18a43aa83d9019a) (w 0x19240a081370bca 0x33600e8b170daa 0x37401888bd1271 0x2bc08d425587b2)))) (q (q (q (w 0x45e1ec8255022e 0x46e06f87470119 0x45a12acb150d1d 0x4dc2f286290eaa) (w 0x7458b86d50282 0x192200ec649019a 0x7430180cd827a 0x45e2ab854c803b)) (q (w 0x1532139c083025d 0x8a412a439d93de 0x16c63b6846288fb 0x952327c23b076e) (w 0x11f4046812313f2 0x118c1a684370b7e 0xe9c38d41238802 0x15741758123003a))) (q (q (w 0x27ac3a0864f0e76 0x1c6c375872b0c92 0x264412a4123803a 0xbae11b876c84ab) (w 0x48c2f281390c91 0x16fc2a641238c06 0x1922327c43708fb 0x1922091c123159e)) (q (w 0x13d411d85e50266 0x221c078837b0c52 0x1bac395846508c6 0x48c00e871b0642) (w 0x20fe00e871b074a 0x2ce23080b301bd 0x4cc31481210cd1 0x6942f2888701ba))))) (q (q (q (q (w 0x1bac39582350126 0xc0c18386490246 0x952090c01d0e36 0x27bc0998557126e) (w 0xb5435f86290e86 0x78409089391576 0x1cec17983070606 0x18a2090c649107e)) (q (w 0x8bc4a385e50266 0x1cac44383d905fa 0x36400e871b0dd6 0x46c50642558246) (w 0xb5c31481330bca 0x36c12a830503ce 0x1c6c375872b01b2 0x4841ec8649003a))) (q (q (w 0x28ac2f240db8246 0x79e16b86290266 0x193c31442558c92 0x1a3c2f284d30266) (w 0xc1417ec21d045e 0x157406d846104aa 0x48417483d90e82 0x1cec091801d0e36)) (q (w 0x192206dc649107e 0x11841ec82e905fa 0x7438d80db01aa 0x1cec09187410aba) (w 0x79c1824121907e 0x1c6c1ec80d50242 0x36c3248123003a 0xbc4269839c81b7)))) (q (q (q (w 0x2c0411a868f1576 0x18a409985e5126e 0x192441f873b05e6 0x48606d83070606) (w 0x22f449c892b0125 0xc1c18181e10242 0x1c6c375872b01b6 0x1dd206dc123003a)) (q (w 0x52c31480f1073e 0x7438d86eb0e56 0x4862f280db0daa 0x2c0a091c0631475) (w 0x36c36a8649026a 0x1c6c39581210dd6 0xd642df4121803a 0x2c4cd41e78f46))) (q (q (w 0x118c480846084ab 0x1c6c375872b05d3 0x192200ec121003a 0x1b5400e86030276) (w 0xb8c440401d81b6 0x486163881481b7 0x1d02171c3f90e81 0xbf637e82f187de)) (q (w 0x21e206dc4d301b5 0x7d21a2c3450682 0x15ba0fac59109a6 0x1ac0b2464f83aa) (w 0x4e42fa41659462 0xe6e1cd83908cd3 0xf9a3bac5070db1 0xefc2034815865a)))))))) (q (q (q (q (q (q (q (w 0x22061c988b8907f 0x1ec2480c2490cd5 0xd4441f492b884e 0x34003899c907f) (w 0x267605f8afe9337 0x1af24f5c9010d41 0x1a242a94a3b8492 0x297e15a87e68aa7)) (q (w 0x1532206c0f70819 0x88444245258a4a 0x2a3e0e08ade910b 0x2122289c51305f5) (w 0x160c0ad4849851a 0x6e4520415b86a6 0x1ebc2be854c86a7 0x29060c589b48b07))) (q (q (w 0x1c02555c3a909e9 0xc1a55ec6fd0b7a 0x704115878312be 0x120c46e858892bf) (w 0x704510820111c6 0x194016808a91bb 0x1dec50489809443 0x152c1758464959f)) (q (w 0x17e40a486f3076e 0xb3c2c4861b052a 0x2a6433d8867060e 0x5260d886dd0476) (w 0xbae1db8b0d0a95 0x5244c4c9890d8d 0x134c32c87008293 0x1bfc37d82290d02)))) (q (q (q (w 0x186c3fe81010de2 0x219c34e863d0262 0xc0c14985f90292 0x18f20a4c1b10596) (w 0xa5430d85f90262 0x8d41828307059e 0x6c454c81490b12 0x196621f8a648293)) (q (w 0x18f20a4c1491311 0x5242ec86f30282 0xb3c341889a9313 0x27dc23183790362) (w 0x262437b86dd110e 0x4fc3638929021a 0x176437b86dd0c7a 0x18f2341c9890292))) (q (q (w 0x1764341861b0266 0x4e431e46838292 0x5242ec86830bf2 0xc8407883fa8293) (w 0x262621187008d07 0x1b1c2be879d05ed 0x52415982cf0f5e 0x1bcc444870093ef)) (q (w 0x1b7407383e90b46 0x27dc08086f10dee 0x1ebc0a48a09005e 0xcca2d1c1b11136) (w 0x143422c83510726 0x40437887010846 0x5240748a09003e 0x2922199c89b0f5e))))) (q (q (q (q (w 0x108c286845906a2 0xe2a4fbc1490e02 0x27dc1bb8a4986e2 0x118437983330656) (w 0x2c408a811901a2 0x1b7444d87af0b46 0x7c08086f10dee 0x3a40d88a09004e)) (q (w 0x7c40c381b481a3 0x96c16485210a9a 0xbec13d827903aa 0xa543d786c705ee) (w 0x7c068827f0346 0x52432d86f5016a 0x1bc4504829b021a 0x6c445a869d0202))) (q (q (w 0x1e743a740d1831e 0x1efc34185d90df6 0x1b741f488890de6 0x6c445a81490dee) (w 0x289208cc6c70f5e 0xfd41fb84590582 0x108c28682f70dfe 0x394379827f1112)) (q (w 0x196c37a81190166 0x1bc407481490db6 0x63c0b988b50202 0x3440d88a09005e) (w 0x226a017c6c70f5e 0xbc38040b3852a 0x115a017c1b10166 0x46438040d1883a)))) (q (q (q (w 0x6c408086f10233 0x45400f80de830f 0xcce016808d0116 0xdde00f8a5b0efd) (w 0x108c1bb85b501c9 0x1bc40a481150e02 0x456504802d0202 0x52408a85b501cd)) (q (w 0x18f408c8a09005a 0x6c445a81010de2 0x1bdc36e87bf0de6 0x1dfa08ac6c70f5e) (w 0x61c19983931312 0x5243d781150412 0x282408086f10c7a 0x1b743df86f30362))) (q (q (w 0x22f42c441158dee 0xbe01781150eaa 0x1b1a08ac20f0df5 0xb4c5364119924a) (w 0x1bdc36e87be830f 0x1ee03d8a6a8667 0x1474283830d0b39 0x116412683f707ea)) (q (w 0x15bc20e858708ae 0x75409482c90ada 0x23c17b82b304b6 0x1bfc3f787c9018a) (w 0x37c13f80b5003e 0x1b6c32d86f501ce 0x43414d869d0292 0x1b1c3d7818f116a)))))) (q (q (q (q (q (w 0x93631e81b10166 0x1bfc08ac3af0229 0x1840d1808d0d02 0x3140b580e500a6) (w 0x1a740a486f70dba 0x2c40d880b30d8e 0xc4017824d0156 0x290a030c3330de6)) (q (w 0x1bfc08a808d069e 0x1a0407281a30352 0x184032801f0046 0x1bdc36e824d0162) (w 0xccc379869d0292 0x6c405986c70062 0x2c41d74023805e 0x1bfc3ce89a900f6))) (q (q (w 0x2cc3d786f70dba 0x8c1f4802f0362 0xbec270845a80c3 0x14c438040658a36) (w 0x1e740a482710a32 0xccc37988b50dfe 0x6c405986c70f5e 0x1bec01183e900f7)) (q (w 0x2ac093406180c2 0x115c091841d02d6 0x19c030807900fa 0x52436e802307d2) (w 0x1ebc01883330de6 0x8e01781b10166 0x22fa030c1491249 0x1a0436381490f3a)))) (q (q (q (w 0x133c0454115844a 0x1bcc03d86fb0fe6 0x1b1c01881730666 0x8c31e81b10166) (w 0xacc584812880f7 0x68c045839305ee 0x22d40a480e704fe 0x1ebc01883330de6)) (q (w 0xbc0d880b30d8e 0x48e03d83e90046 0x5ac195833f0051 0x674042805300ae) (w 0x2c401880cf0346 0x15c43440298156 0x9408a80850356 0x1bec01480e5018a))) (q (q (w 0x2cc37b86dd075e 0xfa401180310362 0x48c05580b100f6 0xcac013834e8053) (w 0x14c02b80e502d6 0x22c04381a3034e 0x48c05880ab0052 0x1b74011807b07d2)) (q (w 0x261a011c0310dee 0x1d840434029909e 0xdbc195803300f7 0x2ac3bd81bb0096) (w 0x154092812b0162 0x8c0c386f70dba 0x2b3a025c02f0362 0x1624057812500a6))))) (q (q (q (q (w 0x6c40118187005e 0x288c045404b8096 0xa4c36384590726 0x107431e814904fe) (w 0x1542c486ff0abe 0x494094804b005a 0x6c40118187005e 0x157c01483330de6)) (q (w 0x49402a85890dfe 0x61c37981490252 0xccc01781b10046 0x1ea014c04b005a) (w 0x2c4057858900aa 0x8c37b86dd0052 0x2af2014c04b005a 0x16141ca821b03e2))) (q (q (w 0x6440b485750b36 0xbec17b827b03aa 0x115c22c83f707ea 0x1ebc36386ff0f3a) (w 0x1e42c4830504ae 0x4a4092841d00aa 0x7c50480c50156 0x1b6c32d86f5016a)) (q (w 0x22d434e80710292 0x8c0c383330de6 0x115a025c0290362 0x37414983e90f5e) (w 0x15403b858901be 0x5240948125083a 0x8c0c383330de6 0x12e02580290362)))) (q (q (q (w 0x2ac03389510ef5 0x61c014802f0096 0x1162011c1b10046 0x8743c14029872e) (w 0x1622017c1b7059a 0x1532025c2cb059a 0x1de26880538a3e 0x153203dc51f022d)) (q (w 0x155c380411594a6 0x4ae28e854c8247 0x1bf434084d312aa 0x2482091c7010246) (w 0x1d841c6838f06aa 0x5ae198887882d3 0x29412941918656 0x6ee1fe83b28357))) (q (q (w 0x153208ac9550229 0x1be454381d589a2 0x1e740a486dd151e 0x48c3d789830d8e) (w 0x62c518421b8362 0x95e45a81b0849b 0x1be4268807b0e01 0x272c025407b84ae)) (q (w 0xb262a8850084b7 0x15a4154824108d2 0x1b7401781c109b2 0x1ec12d86fd14a6) (w 0x1ee10d81b10246 0x124a091c2570a99 0x86e10284f7070a 0x46212bc4910721))))))) (q (q (q (q (q (q (w 0x466104822b1306 0x1e0c025879d1221 0x1b740d8849509d6 0x20a212dc07b0df6) (w 0x12bc25a84ed0706 0x52408c430d8382 0x46603d86fb0aaa 0x238c12d830d09ed)) (q (w 0x6c40e084af0232 0x1fea08cc07b0df6 0x1b1a12dc4f3058a 0x524104822b05c2) (w 0xb1603d86fb0d3a 0x27f2186c79d0a2d 0x1e0c471825b0096 0x1bec0d886dd058a))) (q (q (w 0x96e380855500f6 0xcce02588a90f55 0x96e380811904b5 0x1fec24a83330619) (w 0x96c0db82c513fe 0x1bfc2aa89a30232 0x1c0403d86fb0362 0x96e16286fe8233)) (q (w 0x1a4449989c511c9 0x61c13486c70c36 0x96c3c182b30096 0x1b743808a531346) (w 0x1bec46e86ff02e6 0x46418781c100f6 0x11fc27841198362 0xb220c3c07b0df6)))) (q (q (q (w 0x1bf425482a90482 0x6c4529830f08d2 0x25d414688fa84b7 0x10c430d88bd0bf2) (w 0xe9437984590de6 0x1c040a489a30aaa 0x96c0c386ff0726 0x61e03d86fb0d3a)) (q (w 0x6f425488830b11 0x1ec37d818711fa 0x14da0c3c1b1061e 0x12dc37f89a30aaa) (w 0x61c159804b1106 0x1c0403d86fb0362 0xa2443f418794a6 0x8c0d785d8837b))) (q (q (w 0x52437988fb121e 0x1a7414481190d02 0x186c4d181870d8e 0xedc3a485d88047) (w 0x2c4c01141af8292 0x1ec37d81af0de6 0x294c38081190d02 0x1b1c34e82890f5e)) (q (w 0x27f2011c9a3030e 0x268c01185430f5e 0x25540a486ff0f3a 0x1ebc03d86fb0232) (w 0x11ca011c1870d8e 0x25dc378418791ee 0x1b741c98149030e 0x1bdc38083a50de6))))) (q (q (q (q (w 0x135437c81b10742 0x1bec08c86810246 0x2c1430d412380f6 0xe4c0a487010246) (w 0x1ec37d83a50de6 0x268c186412394a6 0x124c010838e835f 0x45608c811484b7)) (q (w 0x244c25584330719 0x245412d83350ef6 0x8c40782370096 0x1ec37d84f709e2) (w 0x2554030425b8362 0x1be412d86c70232 0x13dc104811509aa 0x464340807b0df6))) (q (q (w 0x12540d740618246 0x213208ac0610dfe 0xc0413f86ff092a 0x1bec030849f0096) (w 0xc0a091c1b100f6 0x1bca0d7c1b10ffa 0x14342058515145e 0xd6c37881af01d2)) (q (w 0x12c24a84ad06a2 0x294c37f89a30e02 0x13ac24f82310b12 0x8c03081150246) (w 0x8e0d8807b0df6 0x1be4025c4d50a99 0x1a044aa8a530046 0x155437f40238232)))) (q (q (q (w 0x192a011c0230e02 0xb440b040618f5a 0x1554356407b85a6 0x121433941158d56) (w 0x48e24288648233 0x6be4c888b50d29 0x46412dc36f0711 0x167208cc3b1090a)) (q (w 0x2a0a162c3eb07da 0xb2618283030346 0xa82180c5591131 0xc3c249430d856e) (w 0xcfe1a0868c8667 0x11921a7c38d071e 0xe341c78463067e 0xdde43787ae867f))) (q (q (w 0xe162c88135104d 0x28aa1cac7f50d91 0x118c1d38069069e 0xa2435743af874e) (w 0x170c35444338d82 0x214a267c64908e7 0x138651583fd0d1a 0x28ac50681bb0ebd)) (q (w 0x1cf4468873a8a1b 0x1cfc36986270e16 0x12042c187b509a6 0x143448d85bf1216) (w 0xe9c46181bb0f7e 0x2834515888706f6 0xdee1d7857d036a 0x1a2a28bc52b0b05)))))) (q (q (q (q (q (w 0xe9c1bd85170232 0x4661d78a0d0a1a 0x15321bdca931489 0xdec3c345178cee) (w 0x6342e186468a37 0xcb428d851709a6 0x19dc01181b50712 0x8ec51583e90b2e)) (q (w 0x1efc08c8235045e 0xe9c1d784e10a1a 0x8be54d86ca8233 0x1fa211ac51f0e3d) (w 0x1c5c3e984d1112e 0x1e840a782f6875f 0xb4c36587af0f52 0x1492270c2b3059a))) (q (q (w 0x1c5c1d787b31322 0xadc18286ca875f 0x134411087188a2f 0x23f228dc7170fa6) (w 0x146c2a6452582ee 0x149228dc7b30d0a 0x21ca0ecc1e103b2 0x1c7438f8507056e)) (q (w 0x1b2c0ec86b70e36 0x146c110821d0e32 0x264a0ecc717046a 0x19ac320451b8f66) (w 0x1296252829c8a4b 0x1c7c12485070a2e 0x1c743d9851b0d42 0xeba28bc1d90e2e)))) (q (q (q (w 0x145c0ed81e903b2 0x5dc27088fc83b3 0x15321d7c1d90d6e 0xebc0db87d30d0a) (w 0x1c6c0ec86b70f66 0x238a0ecc717046a 0xfbc22b4235844e 0x13861448740875f)) (q (w 0xbda28bc0bf0df9 0x138417d451b89c2 0x14c605f83e68a57 0x1122a1c5550e81) (w 0x1f1417c404586b6 0x8c411b89388aa3 0x157e4bc845a8ab3 0x704101819b0ec5))) (q (q (w 0x15b614382768337 0xb222bac0a1149d 0x215a2c2c30304ce 0xd3606e80e1069a) (w 0x30a2c3c7470ed9 0x4ec11745898442 0x8be54e85fd0c82 0x168e22b898d07c5)) (q (w 0x1b1a01ec3730079 0x25a4320437394f6 0x176657387148b6b 0x1c2a2fcc1c1095d) (w 0x8a4183465b8822 0x124c25483328cef 0x220c0c4849f11c6 0x1a162c8854c8d03))))) (q (q (q (q (w 0x23e41ab848b1039 0xc4c1c8469d864e 0xdb41c746c78622 0x155433a436d8722) (w 0x1d0a379c99f0de3 0x1a41c745438a86 0xb2c3788ab88def 0x40c08285928de3)) (q (w 0x156e23d855a8e9f 0x14b6357852d0da1 0x185431b81330ba9 0x147c3c4475f8b92) (w 0xc9c3da47638b6e 0x95600782548edb 0x482014c5630051 0x14bc20641218aca))) (q (q (w 0x158e421875c8a5f 0xec22c3c9970b0d 0x14a44f943b195f2 0xbbe177827a8eff) (w 0x266a2b2c56515e1 0xca434e417d82fa 0x12962a084a48d3b 0xda138c56704e1)) (q (w 0x1584032403782e2 0x3ce17a80f280cb 0xbd617987af05f1 0x147440642e585ca) (w 0x159e37887ae8ac3 0x23822b2c13f0ac9 0x3c02246f18aaa 0x129628f84a4808b)))) (q (q (q (w 0x1fe201bc21f006d 0xfbc39b41e983d2 0x1e7651f871e8f0f 0x14c23d4c82d0c65) (w 0x22f416447ad8776 0x7660ec89e48f6b 0x1c423e2c3bf0f6d 0xc123f4c70f0aaa)) (q (w 0x1b0a3f9c21d1072 0x18aa3fac6c10aaa 0x1fa407786b30aaa 0x192c1df85608d67) (w 0x10c2d0480d8c7e 0x2b2c2fe4043807e 0x2b8c36b45a19542 0x209e3d4864a8bfb))) (q (q (w 0x1cf2219c4330d29 0x20a635386d30512 0x81a2c4c2270b11 0xf1420d416582ca) (w 0x22f454b43c58832 0xd94185482d8f76 0x12b42ad84b48617 0x156e57c868286cb)) (q (w 0x1ab2426c9b10e85 0x148c36c46938d26 0xf5c3a3867e909f 0x215e4de81568cff) (w 0x21a62f6828f0c95 0x228a42bc8570f75 0x1d7210fc21f044a 0x624102475d8202)))))))))) (q (q (q (q (q (q (w 0x2702437c21f00d2 0xd8c4b64873883a 0x1d7415580970cb2 0x51c07c800b0c86) (w 0x2a821b1c63b13f2 0x2226320822f059e 0x19143b9841d10a5 0x25023b9c6470c9a)) (q (w 0x6a427387730ece 0x8a433b88a3033a 0xa6c0f782cb059a 0xa1c1ef419d8566) (w 0x18dc2c8817f0c66 0x87c48185ed033a 0x22240ce814705a2 0xd8c182822e833b))) (q (q (w 0x67428787a508da 0x16443d1854c86c7 0x8a43d7822d0f82 0x5fc2b6436386c6) (w 0x18dc12089b50c66 0x8a407c82a908da 0x1d9c4d9888f038a 0x18ec2c881ef06c6)) (q (w 0xd8e0ce85ed0536 0x6741b189f9028d 0xb2c16688a2833b 0xd8e11489bd060a) (w 0x1a321efc8730c91 0x25b45158a0d0376 0x53c31d864309cf 0x21ba2b6c19d06c6)))) (q (q (q (w 0x6ec1c0467782e6 0x244c520846c8703 0xa6c0f78767038a 0x6741b18582838b) (w 0x28a40e287c1152a 0x28821b1c56d0cee 0x8b431d8a190752 0x93c4a6834c8ee7)) (q (w 0xaac3fe812900ae 0xd8c1168773024a 0x67431d8643015e 0x19dc2b68a2911de) (w 0x22144db81ea833b 0x6dc02a81ed13ae 0x23bc0ce821f1146 0x19dc51481c50c76))) (q (q (w 0x1f042a6419d8ada 0x191c2ab89570b22 0x134c46c41c58c9a 0x13ec15982a90ece) (w 0x7ae31a85570b22 0x18f40f582411019 0x18fc20e864b1316 0x1924078860910be)) (q (w 0x714321863b0c9a 0xf7c32641c58c8e 0xa4c1d2840083d7 0x7b6181830512fa) (w 0x18da10fc7ff09ed 0x7ac15982c703da 0x3c4304864d038a 0x228a0e2c6430c76))))) (q (q (q (q (w 0xbfa0f5c97d1142 0x134435d41ed8526 0x9bc06f43638d7a 0x15d415440e581ca) (w 0x20ac30943df855a 0x1edc30940ed81da 0x276c07686b48aaf 0x1784099862481db)) (q (w 0x15d623485268adb 0x19de41a88930fcd 0x1d9e364813f0bb5 0x189a3b9ca630d3d) (w 0x17b23d2c647026a 0x15c23fec64b07e6 0xac054832f0b32 0x32406583cd04ba))) (q (q (w 0x641f988cf0122 0xa341f980b71062 0x158412486108033 0x17ac14686108057) (w 0x32629286a08153 0x32e48383450655 0x1b5c2fa87750985 0x3c4231425d8d2e)) (q (w 0xf361f783e2865f 0x15f43d7884f0a99 0x178c09f86468a4b 0x1a0c33445618da6) (w 0x15c636786c50baa 0x171c2eb85df0d05 0x15c62b8813b027e 0x1da22ccc35f0d0d)))) (q (q (q (w 0x22022ebc5070492 0xe9c461466987de 0x1ffe1f788b88eeb 0x1bd2415c3d101bd) (w 0x11bc3828729125e 0x18fa23ac5bf08ea 0xdbc45346f58ece 0x7c405436f86ea)) (q (w 0xf561ea882a86eb 0x1d9e04f809b108d 0x1b3c32181350c45 0xb408c808a8d9f) (w 0x202e1d3800900ce 0x20ae1c4832d0b85 0x6d429084d30b05 0x16441c084e70c3a))) (q (q (w 0x188c2e489f1074e 0xbcc0a786191032 0x144c45c48198c12 0x84610882f30afa) (w 0x1bc2289c32d0a61 0x184a22ac45509be 0x18542b78ab1057a 0x137c29b82c104c2)) (q (w 0x13643058621156a 0x193a26fc19904fe 0x139629b84e504c2 0x12fc24c82590a11) (w 0x280426f84e50972 0x14540cc8497140a 0x141c30b860b0c42 0x96628e855d0852)))))) (w 0x139425f8a070c21 0xfdc2298a05032a 0x185c305862104b2 0x656283851d0aba)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123615100291544634567647238),(1,119859250946183),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,2454386985069150361605458140274705),(14,933921),(16,11879637135),(17,86),(20,508960090381090833),(21,47152719195987747535282204),(23,873804443132747949),(26,4381495706021261461097490666356870),(27,6457139632106493821062),(29,66498447197157976588845200),(30,111611974221965),(32,96768768655499),(33,8412701700842337722507),(34,1058471271926030475),(37,576527829693874223),(38,16616688715103144019930474951534026758),(41,576529479163011134),(44,34760712756848120325087279),(45,869293696008462390),(48,1056798),(50,299615645240530842604924239904),(59,576529479364337726),(61,68915745429563624255717533),(73,1013428676367556761),(81,120960977551507),(84,702645112874147868),(86,990894734506696851),(89,869297543762387097),(96,1245335),(97,1026919683100868776),(100,1008859098928054322),(101,8670996655769617268930),(102,62678672613401),(104,995365892903338016),(109,67077793128495),(114,972877035583225992),(118,981886983817388059),(120,8412728729037172129949),(121,11419096704145475143537921923813695223855988465698),(133,869291496649728114),(138,1056822),(139,563017031214809150),(140,8412728714192221315217),(141,37887480772766443021092091777892057224),(144,4612194960922563051549),(145,132506789355722),(149,576529479498580030),(162,85772108693537),(163,105563586494497),(164,704545),(166,85771571437601),(167,123158188490785),(169,83572548182049),(171,123158188392481),(173,32039338462682140754927626),(174,247607957310063223079140941863),(175,23757406307),(176,8412526042313250930856),(177,873792345753075846),(178,7158142941151282643090),(179,124804368777350),(180,8412701702491202527374),(181,129207314809033),(182,873793445264703622),(183,873797843311214726),(190,8412526041763293757582),(194,1324083581899038726),(195,71032804604055358147092637),(198,14563532854),(200,71032804604061956156522690),(202,25922481518622566274262788146163294236),(205,1058448728514699406),(206,842269347316768798),(213,14161445043),(215,516150),(216,1523798),(218,11677450286),(221,123708548259985),(222,4464404833902378016800),(226,123709890822174),(227,837765199746654346),(228,1053937981860438159),(229,1053944578930204810),(230,1053944579064422538),(233,4501496479333822644269),(234,576527830096896062),(235,1427417854162500322854617336213607913999630402),(236,1053965470187978848),(242,129206173704365),(243,15101173883),(244,130307833036989),(245,8892199937223676862494),(246,869298094323663001),(250,508932599234945041),(254,120411087610010),(261,548886),(262,129206375014545),(263,4464621008333423632416),(264,2596448044913134000994412721987616),(269,8892375602898180366502),(271,72845455270019982232027192),(279,123158188458017),(281,8892389092256384262289),(282,132502896591017),(284,16174620817),(289,70375925309487),(291,66801195268999683409158331),(294,11745443975),(296,12483723443),(297,12081062034),(298,96768768565387),(299,13557358734),(301,121509995192518),(302,864774699057160256),(303,14905523218638552064018),(306,316949223900316228302695473184),(312,302091525319101603154722488352),(313,66498631664601462463430801),(325,544965794837422121),(334,549472143847866410),(335,26106216547),(336,549472143847800858),(337,549471593488007194),(339,564558995484809328130700501135),(352,123617277192009961460531234),(354,123314123386405015691821122),(356,1026926830530494635),(366,71031476294353117611524250),(367,562985691509030944),(368,544971292731113504),(369,62678673072153),(370,292766964349403167),(371,517946396431925270),(372,1026944424864137369),(373,1085491218274975889),(375,252231818252902422),(376,62678673072215),(378,292768064666468384),(382,7651205209),(384,563003285641101341),(388,11812593799),(389,32040223946949318993838090),(390,4612235493320014774298),(391,1917155),(394,14631461010),(396,14794739153262386675778),(400,132506252288153),(401,132506856464585),(402,391843957598109727),(407,8412728721890346549405),(409,128658431328422),(415,125359426764942),(418,129207314882761),(420,132504104575133),(421,8744815164407733076134),(422,564567458592812495182448738452),(423,1026942225639669902),(425,1058442131310518414),(428,129207717552333),(432,1058466873409249419),(433,1080992565912526906),(434,1058470170803470504),(438,13758939278),(439,14832738439),(441,8043645170493644341270),(442,13959880839),(443,12349448321),(445,564566551492587882795502895257),(446,80274080784430),(448,68917073739269712880279697),(450,4722659249284775665693),(458,981890282352754721),(460,1245207),(461,1053962172860842122),(462,102263172218942),(469,32040224014487368405155874),(470,8412728724089973784721),(471,4722911471757045719072),(472,1085496168627806416),(473,123709555286161),(474,132504641462417),(480,12470512453668838203410),(482,120410080493714),(483,131957033337000),(486,544988887064920086),(489,8412728729037776109725),(490,959382729375531144),(492,869296444452053106),(495,8043627195683057139855),(496,896279553872953431),(497,48384350765078),(498,48384350666774),(499,47834259308566),(509,8892357587952868016281),(512,123709018407064),(515,549489738181656650),(516,549489738181656602),(517,549489738181591066),(518,4501415426636164587551),(520,4243188036150737166358),(530,436899197137412125),(533,123314123386407213708361757),(535,576496490458120222),(537,105565598990393),(540,8080633257327412322444),(544,121510666248348),(546,66499000662499239999717418),(547,436896998114123801),(548,71032730812568866141888668),(549,8154023897061215051883),(550,4464630029828476887065),(551,644073574545883183),(554,2596457950851484462777947441037400),(555,576514084792107040),(556,576514084792041504),(557,576514084523606048),(565,13282155690358707970088),(566,80273610948638),(568,70376865177688),(569,513458741870903327),(570,1785957),(574,119855358263358),(588,2535600816102142132265419658395682),(589,132504708784326),(592,131957301805228),(594,37783212007540648862769202),(606,563012083009585200),(609,544999333096251417),(612,4612231017210728382493),(613,132506721984685),(614,8633913992795529773222),(615,62678069076038),(619,1837530228068270126),(621,309521584070648515997811310680),(622,8657977441),(624,62676525326391),(625,8855495607955443761286),(627,8412728714192087097489),(637,563016481593065532),(645,977328953398583327),(646,8412728727937257513105),(647,96768768483463),(649,896264160105914399),(651,62675854024727),(653,38689832378085004034891808),(658,105560498765883),(659,4243192539750297198647),(661,38689832378085003699290144),(662,1053947878404218944),(663,409872651033993247),(664,391858252256043039),(670,8006404891980710993951),(673,1056882),(676,869296994476327064),(677,132506252443793),(678,70376932360254),(680,460560847444006361765742247968),(681,12886147129),(683,56220806410612453004271644),(684,1085473625149415538),(685,8892344067806391935129),(687,554643081503875665622765010976),(688,1080969473349779489),(689,1026944424796725402),(690,508942495779119121),(691,851283145454321793),(692,1080993118353195178),(693,2312442300355490579888528234397714),(694,8633778867209890963487),(695,15089887040847405711394),(696,72846082531392026856136735),(697,14499591230488700059682),(698,8375339773454902059063),(699,96218677321867),(700,14499591248083033849922),(701,1765472634030342190),(702,1572927),(704,1819479540909793286),(705,12885901422),(706,1026926830530486443),(707,1085489020795371696),(708,8892357563211104788655),(709,873796744135131270),(710,2434136759790973803798492227059736),(712,63),(713,80273610948722),(714,2312442310028077872559061452996626),(715,1966209),(716,129205905252491),(717,14942313105852063088706),(718,15052993570294320398402),(719,3318099),(720,1008892088638775327),(721,542264285573855104046893105174),(722,8412728729038447321282),(723,1080944184179867760),(724,702641815480746012),(725,80273610948728),(728,8892344072755134087344),(730,123159932805150),(731,1053922586415644778),(732,914281307998478367),(733,129757607059595),(734,563016481593212990),(735,1785979),(736,563003285842886688),(737,396364600662482975),(738,1053966022494257304),(740,85771571175457),(742,562999986703556637),(743,4243016880121228550169),(747,309521584070639497802768932919),(748,125909115338785),(759,396364600662286361),(764,1062978719843836079),(766,123158188195873),(774,132505983885488),(791,8633923006042299809964),(792,15101288653),(808,7158129430352400441490),(809,837749804301860922),(811,864771402066083904),(812,8301958157414907936913),(813,594277109557407122685283721238),(814,14315123807345938333762),(816,981864992377716826),(818,1008886590141939808),(820,941318849084186656),(821,391843957598208031),(823,1085495617328111758),(825,1053962173532438726),(826,98967590600828),(827,58337164568266199873568790),(828,8043694750228364476572),(829,132504104698001),(830,21270163250965454503833656164096737346),(831,72846340947973834647601346),(832,8892222462368907911337),(833,8892357587951122882713),(834,8590934126),(835,111063963394187),(836,10201079865),(837,131957100232815),(838,1026942225639629000),(840,1058448728716075162),(841,12483256374),(846,132506923409602),(857,981870489331261467),(867,1597582),(871,125906967560225),(881,98967590600758),(888,563016481593196636),(889,98967590600833),(890,981890281547448353),(891,114362498277521),(920,123709555384477),(931,1026942225639678146),(932,4722659247634904252433),(933,783720353071489158),(934,102816485294234),(935,986391133134307442),(936,8264979067335235330075),(937,4722803380417380745247),(938,106114483200145),(939,576521231550365755),(940,129207382008018),(941,15839617219),(942,8412728727937257791645),(943,105563586428961),(944,1026937277300359313),(945,1053922586415644795),(946,8412701696994047139994),(947,129207314342035),(948,4280162600086766542898),(949,8633760840166997958711),(950,1085496718383653069),(951,914316493377454108),(952,132506990739681),(953,981886976972283931),(954,15101239441),(955,132504104665263),(956,16175079640),(957,80273610948694),(958,72846193360510446021918877),(959,517946946456272922),(960,72846414644858892733243558),(961,7158183480145401471146),(962,707150362641645626),(963,1053900593431257175),(964,80273610948732),(965,132504104689837),(966,1026944424797208770),(967,131957301846209),(968,1026944424327389378),(969,981886983817805882),(970,107214867234971),(971,14765744323),(972,80273610948662),(973,106114617548957),(974,128657893843040),(975,15033114678),(976,123158187999289),(977,1917051),(978,1080949679992610849),(979,1058448728581857446),(980,105561236906014),(981,1085473625686343855),(982,950307354829053983),(983,1572993),(984,4501523518525920698394),(985,1835137),(986,8412584595705207955609),(987,414381199000559647),(988,4612203964823819771933),(989,123155504037921),(990,8412728724089906725062),(991,8412728714190879137937),(992,131957099716638),(993,8634085138372831223839),(994,4243165518152532975647),(995,981890278393331745),(996,4722659247634971361311),(997,102816149790859),(998,132506722246832),(999,544965794837291033),(1000,396364601467789343),(1001,1053965469784858720),(1002,123159933321309),(1003,131957301846188),(1004,1080987070167130256),(1005,563016481593032760),(1006,13959807111),(1007,4611978786491785805853),(1008,12416557208),(1009,4722911482202070384665),(1010,1085497268139286727),(1011,517946946456313882),(1012,14630789210),(1013,8892384587557446713513),(1014,12886417581),(1015,252231819058208790),(1016,1053965470992777249),(1017,106114617548942),(1018,12483305530),(1019,9530122311),(1020,130307833036972),(1021,1085496168627437740),(1022,83568857112606),(1023,544988887064903712),(1024,7852679198),(1025,1053947873034969143),(1026,56826413369817163788238870),(1027,132506922918027),(1028,433330398336668531378723717152),(1029,1026944420367442055),(1030,8043343429318543294494),(1031,132506721984657),(1032,8633913992245169733770),(1033,8265127745504016564378),(1034,109407246106646),(1035,4612235521361185693788),(1036,702623668639113244),(1037,53329938096153),(1038,8892357580804834508994),(1039,129207784661162),(1040,129207314727054),(1041,8892267487368790024334),(1042,38690090632502035633012768),(1043,12885368862),(1044,131954281152569),(1045,7674755310172252856351),(1046,1008912431550955553),(1047,107215269077047),(1048,252231819058208793),(1049,436897548205604886),(1050,517946396499173398),(1051,990912328639144083),(1052,103915594293390),(1053,96218677321870),(1054,788221204657979531),(1055,7489927596308710514775),(1056,132506990543049),(1057,14698438810),(1058,132506252443864),(1059,129207314825370),(1060,8596759265627313987609),(1061,72542633577879702846275728),(1062,119857237344349),(1064,986394433816969373),(1065,15101296785),(1066,8892357587952868163778),(1067,1008902535140999201),(1068,123709555384531),(1069,132506990682288),(1070,120410617782426),(1071,8412728729038447247554),(1072,4280162589091381600311),(1073,1058442130840731787),(1074,132506252296390),(1075,12953493680),(1076,83567246254110),(1077,15101264077),(1078,15101173912),(1080,123709689503900),(1082,436899747295928352),(1083,4722659249284238778385),(1084,129207314809030),(1085,316950431387276292733771448337),(1086,770182610516664346),(1087,4464404833902378024992),(1089,132506990420137),(1091,8412728726838417309849),(1093,13959913611),(1094,436896997308817433),(1095,1058449279075868826),(1096,8264825958693344084000),(1098,106115221495953),(1099,128104917229738),(1102,562982942729912346),(1103,576529479162880062),(1104,106114684625049),(1105,98967590600734),(1106,13556654151),(1109,4722911482202070376473),(1110,106114214731921),(1111,13060844307120294543410),(1112,106115490029721),(1113,1085496717913841799),(1115,72846488431801645016768544),(1116,544988887132012576),(1117,1008926176184057889),(1118,106115020071065),(1119,508942495779250208),(1120,517964540790104090),(1121,15101239504),(1122,1058469622188777682),(1123,869297544366366874),(1124,1049444828667314345),(1125,1053965468308422745),(1126,123709756670109),(1127,544983389170819097),(1128,4612231017210325770269),(1129,131957167767771),(1130,1080993118353580236),(1131,864790096045736000),(1132,576523981604741182),(1133,1085496168627699915),(1135,1008892086759727135),(1137,96768768688297),(1139,4612235521359776063517),(1140,1058466873409495179),(1141,12685041810),(1142,102815746965650),(1144,120960977633482),(1145,8855495604659660652719),(1146,132506856325321),(1147,8412710713539151020189),(1149,544999333096521784),(1151,7084346957107501006992),(1152,4243142982560129671199),(1153,96768768655505),(1154,8412701696993644462222),(1156,869298643206905910),(1158,8670987639222433071242),(1159,123155503849561),(1160,563016481660272696),(1161,103366643761299),(1163,13960298697),(1164,66498447057536491931697290),(1165,129206576586950),(1166,13557424263),(1167,869296444452053046),(1169,7158124910807975280774),(1171,8412728729038245871773),(1172,1026944424595701917),(1173,37783433386475137605541914),(1174,316950431387276286135695024145),(1175,4501528034770401583191),(1176,517963990832963606),(1177,4612235521359776063548),(1178,1085496717980590253),(1179,797233348962942992),(1180,98967590600818),(1181,986399381686542483),(1182,8633927509092037157030),(1183,102816753819818),(1184,101716571013289),(1185,842269349196808334),(1186,85768417288283),(1187,1013422628717961364),(1188,846779546699251858),(1189,8264717862955230363704),(1191,79172958330896),(1193,1013429777423040668),(1196,1008905284121591897),(1197,106115422920874),(1198,1058470170803527855),(1199,72846451628423431887216815),(1200,1053944579802652841),(1201,4501523521824455581746),(1202,68917073743773313179074713),(1203,990912328639144093),(1205,129207314808974),(1206,123708615549073),(1207,12483256350),(1208,131957033410728),(1209,4501523517975896342554),(1210,15033630809),(1212,1008889887065841751),(1213,869298643206905886),(1215,128104850071694),(1216,846779546430816403),(1218,562982392370028573),(1221,4612231017210325721117),(1223,8670996655768073355406),(1224,516155),(1225,70376932360251),(1226,4612231017210392829981),(1227,16175112368),(1228,62869382044766838754787354),(1230,4243161012352741466143),(1231,98967590600824),(1232,8265123192969007661078),(1234,981870491076845706),(1235,1058442681200779430),(1237,4612203982418153299997),(1238,8375664084311025746090),(1239,131949516464240),(1241,8670843516337842946223),(1244,8043465031458163974166),(1245,1080993118353236138),(1246,106114617516185),(1247,4612231017210057261081),(1249,106114617524393),(1250,66195846802871445708161179),(1251,1008912432088178718),(1252,8389615646),(1253,1058452027854938281),(1254,4612231017211802509372),(1255,7969934802675834208404),(1256,37783433413509929845137437),(1257,986394433817034909),(1258,1053941280395296874),(1260,1026919682631098536),(1262,8412728728488490205378),(1263,128655343706227),(1264,83568790003794),(1265,549505682375450686),(1266,1008905284121591904),(1267,8265010643115799937057),(1268,477896845173195353846318374943),(1269,67704089081949583923675167),(1270,132506721845393),(1271,1523835),(1274,4501275802401721540637),(1276,106115489980561),(1277,106115489964177),(1280,122408351372412926619615298),(1281,1053944578862850186),(1282,123315045737123898500644930),(1283,123617129618052973334986786),(1285,13959831687),(1286,8412728728487013326993),(1287,96768768688267),(1288,129207382007955),(1289,8633913992245169700999),(1290,129207314808967),(1291,132505849176203),(1292,58639802126322834567553158),(1293,70377133686843),(1294,562985691509096480),(1295,8412728721890614984857),(1299,132506923409578),(1301,15101264017),(1302,85766269509660),(1304,96218677297287),(1305,119854821285981),(1306,8412728727937928937625),(1307,463042773885921388897512120342),(1308,8043343419423005786144),(1309,8855274888140710928435),(1310,1080983764786307162),(1312,1058448728514502791),(1314,68916815340722098231640220),(1315,4243161012903638130719),(1316,1067467474655035534),(1317,4464503914743112024095),(1318,79169199742992),(1320,8855419025868774957083),(1322,119852807479319),(1323,1058449279075909805),(1324,33549979142802918573727766),(1326,4612231007314721300512),(1327,4243043903368260198426),(1328,85769558171741),(1331,977344347165614102),(1332,981868291314892833),(1335,7969952807728763314312),(1336,810742502202245148),(1337,1080962878159519856),(1338,129207313866835),(1339,1085496168627544240),(1340,129205704016046),(1342,7084207325725359611937),(1343,85770228736025),(1344,864793391291850816),(1346,6862891410292029530143),(1348,15704998011),(1349,128655343706232),(1350,72541305124040277894774815),(1351,4766846634117124281080467765526560),(1352,1080992017096761486),(1355,123155772473377),(1356,106115422855313),(1359,981883686357368922),(1360,85772108308513),(1361,981886981401468955),(1362,810742502202146832),(1363,85769960824925),(1364,132506856202409),(1365,132506990280849),(1366,8670987648568281907338),(1367,8043649714780571410522),(1368,869297544768921628),(1369,581900130890490747562029564038),(1371,1080949682677350433),(1372,869298644482064504),(1373,869298644482064498),(1375,8855504637700055998634),(1376,123157785288762),(1377,4464630033127280664598),(1378,8117553791810533376114),(1379,123153624801369),(1380,8255373427),(1382,309521584070648515997811302488),(1384,851247403742085146),(1385,13087654032),(1386,131956428636249),(1387,102262836756595),(1388,7158178969948368552070),(1389,119857236893723),(1392,38690090632493787752112145),(1394,864776896872423488),(1397,8670996655768476369050),(1398,1085497816351514805),(1399,129207314268295),(1401,16175112417),(1402,1704131),(1403,123149664829473),(1405,833229156942012438),(1406,36876480663764342361284637),(1407,517963990765715478),(1408,8657977457),(1411,47152829894466039553064992),(1413,6419980410135213703200),(1415,941322697374892064),(1416,72846340713735518679662624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577931,get4 s2577931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a40e0824d0b51 0x964015861284b3 0x18943ac83bb0146 0x134c268860f0ede) (w 0xae4a2841d032a 0x18ac283855d0a31 0xfde1f7861a832b 0x18ac3ea802b032a)) (q (w 0xfdc315402b8c3e 0x115428a41958c3e 0x157430f802b032a 0x186a015c62b0a0e) (w 0x16bc0af84ff077a 0x98425f84990ade 0x182c31084fb0de2 0x147428388170c2e))) (q (q (w 0x1e440c841958332 0x11a427f83bb118a 0x14520c8c63111a6 0x141c2ae8519032a) (w 0x64430e41958c56 0x186442c87908323 0x28b454743f78c46 0x134c30786191032)) (q (w 0x205c312855d0aae 0x10a628e862b0a0e 0x1854049802f06f5 0x186431185570852) (w 0xfcc2f584d30c1e 0x18ac01583e90c36 0x2314304861d032a 0x1864311879107ee)))) (q (q (q (w 0x141c40b83e90c4a 0x654315851d0056 0x65401583e908ca 0x217c2d2816a832b) (w 0xeec1df861d0eb2 0x1864311861b032a 0x141c40b86250056 0x15742a6851d0c56)) (q (w 0x18aa0b5c62b0a3a 0x26fc2f541958b7a 0x175c0c840a98152 0x141c28e86190c46) (w 0x136430986110c36 0x5920c8c4d10c4a 0x23cc48989bb091a 0x12ba1bdc1c10552))) (q (q (w 0x147449743f7957e 0x28c12c44298a0e 0x11a4214861d0ede 0x6440e0837b07ee) (w 0x134430786250c36 0x5ac20e819509a6 0x18ac26c86190056 0x135417680528057)) (q (w 0x5ae115878080a7 0x420c8c1ad0545 0x1fea0cac2d505ae 0x6a40b042598f16) (w 0x265c18388670f16 0x264408b41a984b2 0x1b0439b84d11516 0x12cc02181c6822f))))) (q (q (q (q (w 0x208427683a103ca 0x16aa021c87906b6 0x167c1e041c780d6 0xb3452b41e584be) (w 0xe2212cc3d90526 0x127419888410696 0x1ef212fca270656 0x97c19183b1090a)) (q (w 0x841d288c308c6 0xe943bc8463069e 0x23ca010c6eb0e56 0xbb60e083f71376) (w 0x218c3eb848f0715 0x59c01f80470b76 0x2aec48982ad049a 0x704375802f1396))) (q (q (w 0x22443a0434b85da 0xe2e133830286f7 0xf063d188470b7d 0xe2e475838b04a5) (w 0xf04214cb010d09 0x20c430143c189a6 0x1e2c183827f07b2 0x1aa41e0873b0ab2)) (q (w 0x28432482410d1e 0xc02050c0a5049e 0x2841c5430187de 0xe2e14687408143) (w 0x11641e0c3931429 0x79c44344538862 0xc0c55d809303cf 0x1cac00e84530e36)))) (q (q (q (w 0x1e8c12c85bf0dd6 0x15342df874f0e86 0x1d042c884d30aba 0x1ed415442598d1e) (w 0x114e16780a10e56 0x115639d8559060d 0xb2c34781ad03ea 0x115224bc2cd07b2)) (q (w 0x179424b82b104b2 0x2aec16583d9112a 0x114c31480a1059a 0xaa445882c884b3) (w 0x1924050872b04b2 0x2441e581e484b3 0x20c437e88cf0fc6 0x16fc2018741051a))) (q (q (w 0x180c35485910a9a 0x964347864909a6 0x79639d8b010e76 0xc12164c2cf0cf5) (w 0xf2e11d82391576 0x1c6c37e897908ad 0x108c3a1445384b2 0x1c3438d845308ab)) (q (w 0xcc4255886488a7 0x840e484011082 0x118c2328587069e 0x964375872b074a) (w 0x114a0e4c1e50f16 0xf2c0e4871b02a6 0xdea0a9c1e504b2 0x180c38d80cd0862)))))) (q (q (q (q (q (w 0x1d0c4e9862904b2 0x1f32066c1530142 0x8dc06681c9893e 0x79405082ab1576) (w 0xdee0258734819b 0x7921e5c5910f46 0x54c1e5874f1166 0x157a0f2c68f019a)) (q (w 0x1c6c50a86fd0726 0x192409883cb03ca 0x274c31480cd0e9e 0x180c050868f02a6) (w 0x1922050c54304b2 0x21f401040cd81ee 0x118c3a18587057e 0x134c39d83a50ef2))) (q (q (w 0x164437586290eae 0x192438680f70b7e 0x6600c84ce8043 0x1d0400e86030dfa) (w 0xe943bc855b07d2 0x1aa437584d30e76 0x843ab810d0c92 0x150c2f2870d0b22)) (q (w 0x8634780a10d7e 0x134c39d823b0b0d 0x8451588530eae 0x1afc34785910dd6) (w 0x862a1870d0142 0x1d0c21183af0e81 0x8438d85430e1a 0xe72010c6fd003a)))) (q (q (q (w 0xfea0a9c59109ba 0xf2a0f2c32110be 0x122c40f42598a86 0x22cc432896b0e96) (w 0x1fba1cec35b074a 0x7d40fb815d0716 0x1ca437484d30426 0x57605b859100be)) (q (w 0x1d044878b0f10f1 0x1c6c26e801d0916 0x84e0228aac83eb 0x57439d839d03ea) (w 0x1aa4347872b04b2 0x31c01080a10d7e 0x1374342415d80e2 0x5760ae864884b3))) (q (q (w 0x7d41d3848b10f1 0x17942a183cb0426 0x1a3c39580c702ba 0x42a0aec0210142) (w 0x134c39d84cb0086 0x84c23f848b0a9a 0x164439580530e6a 0x8405086a90d1e)) (q (w 0x27bc3a1815d0c06 0x2c2a010c5430142 0x8436a828f02aa 0x164c06880a28087) (w 0x14e3d1835b142a 0x2861ad8a151589 0x14c22b841d06f6 0x1a3c2c883a9142e))))) (q (q (q (q (w 0x8436a81550f5e 0x180c021873b07f2 0x843d783ca8087 0x10c3a040538d1e) (w 0x34601085828087 0x115422b82e30c05 0x1b5430181550f5e 0x10e021870d0042)) (q (w 0x17943a0815515c1 0x1a3c01087af0daa 0x1aa2021c6030086 0x1d2436a8155850e) (w 0x17940a8868f0f5e 0x57601086d50c06 0x743d7859105f5 0x1de20fac0210daa))) (q (q (w 0x1c6c375828f8b62 0xedc0fa82090086 0x10e0ae80430e36 0x1a3c02188bf0e75) (w 0x55401086d5003a 0x10e01086d50c06 0x283451581190b0d 0x120447f84b082ab)) (q (w 0x1ef433f84c5034e 0x230c44385870d1a 0x5541d284650642 0x1cec26a87350042) (w 0x1bac021868f09a6 0x78c11e415d8e56 0xd5c27a837f093e 0x211444384c50eda)))) (q (q (q (w 0x1cec1d2815502ba 0x1cac26a84d30e6a 0x10c010868f0dd6 0x1cac37581e482bb) (w 0x57406885bf0086 0x10dc0908628834f 0x69c39d85bf003a 0x1d0c34780210daa)) (q (w 0x79c230815d01a2 0x1bac021815d01a2 0xbf403240438e56 0x1c6c2c887410512) (w 0x8436a8043003a 0x47c07340658d52 0x48605f86a8823f 0x170420e80a10e19))) (q (q (w 0x8400e87af075e 0x1bf4021871b07de 0x2863a188070752 0x1a3c26a87350e82) (w 0x1cea0aec0650e76 0x3443d180650142 0x18a2032c74102ba 0x1d0c1d08187125a)) (q (w 0x1a3c2c886eb0e56 0x8436a801d0f5e 0x1d0a050c0650bca 0x164405086bf10f6) (w 0x8436a801d0f5e 0x8634780650bca 0xd6c014841d11e1 0x1c6c010873b0fb2))))))) (q (q (q (q (q (q (w 0x1942f28043003a 0x222c1e2402180a6 0xd6c50a806f0016 0x14c032802112d6) (w 0xfbc2e087428043 0x1d04386871b0dfa 0x86021801d0042 0x86a014c2f90da9)) (q (w 0x10e24f8189044e 0x1b52029c22b0351 0x10c39d406585be 0xc3c39a893909a2) (w 0x28601081c1036e 0x1cec02182211271 0x84187873509a2 0x576246893481a3))) (q (q (w 0x69e104822b0051 0x74401c805102b5 0xe608982a10816 0xe0368aef0005) (w 0xacc15b83050da9 0x1192028c5230542 0x643244113869e 0xe7c23283e90dfa)) (q (w 0x1d044a3803b01e2 0xf6449c860304de 0x18a410e8223126e 0xafc182830313f2) (w 0xbcc354889d0566 0x6601086eb0e56 0x1b520adc3a5067d 0x148c00c81a9861a)))) (q (q (q (w 0x106400185928033 0x1c341ad83610146 0x1164010841d0846 0x12f439a8b070a86) (w 0x8ac49b873b072e 0x150c14d80210412 0x14417980190e36 0x69a001c5230352)) (q (w 0x1aa2028c0210b22 0xc3a141a78a56 0x5c40d084cc8007 0x18a43cd810a8343) (w 0x50430186d5126e 0x8409e8143026e 0xc2412785928217 0x1f2c15682ab0142))) (q (q (w 0xcdc33e41a98042 0x1d4c2e0841f0842 0x12541f783af07ca 0x42c37484f70e82) (w 0x70400c86be8217 0xe6a00cc021035a 0x1afa0e8c3910092 0x16443758a8f143a)) (q (w 0x78e144801d0042 0xe3a0f3c2850d51 0x179403489030922 0x7d61c98021072e) (w 0x841cb86f70bc9 0x12241c7421b8726 0x6ac423423d840a 0x9a416fc5bf0f46))))) (q (q (q (q (w 0x26cc0e089c50562 0x1e8c2df86eb02a6 0x24da0a9c02104b2 0x842c8807105f2) (w 0x54c10484dd003a 0xb2c11f40718566 0xa2171c1e102e6 0x136417189390446)) (q (w 0x137400e80210b22 0x1c40f082b30412 0x14439d402982a6 0xacc26e801d0052) (w 0x5fc0b2402982a6 0x1aa405f807184fa 0x90448985910dd6 0xa40e086490552))) (q (q (w 0x1bf412c80210f46 0x13da014c25913de 0x219c49c4153847a 0x5760ae820084b3) (w 0x23dc24e83a109f1 0x77407b812d0e1a 0x72c00181db03be 0x74375872b0d7e)) (q (w 0x1ec0d44003835a 0x192439580ab0006 0x1cd4268873b0086 0xa41848593061e) (w 0xc0437e40038042 0x18a400e87430e82 0xbc441940038006 0x1aa437e832d0a2e)))) (q (q (q (w 0xc03580490722 0x2c3a001c6490042 0x1aa2024c4dd003a 0x180c1c7832d111a) (w 0x124c42486a8825b 0x4b40ff85ef065a 0x11444bc80490e82 0x180c187864909ba)) (q (w 0xe00186fd0042 0x80417e84871621 0x1cd4268873b0006 0xa426e801d0042) (w 0xf242bc857a8007 0xebc19b81f506d2 0x1ba41f283e308b6 0x7401081ef0e52))) (q (q (w 0x2fc37e802909ba 0xbf437e87410d52 0xc024c4a30c92 0xcdc08585948007) (w 0xf941e4839306d2 0xbf43e8845b08ae 0x12439a84d10e76 0x23c37e86a9017e)) (q (w 0x1ca437483090b26 0x95432484dd003a 0xe01080290006 0x8ac36a81e705f5) (w 0x8242c8801d0042 0x135a024c4dd0006 0x19b402887430582 0x137400e81ef0e52)))))) (q (q (q (q (q (w 0x1b5426c84a30052 0x12400180210456 0x137400e845a8093 0xcb423986fc80a3) (w 0x1cec32480510436 0x126a024c2fd0092 0x298443a40518662 0x1b54068801d05a2)) (q (w 0x1cd4268873b0456 0xc01080290092 0x1b4489859281a3 0xbf406881fb00d6) (w 0x116a068c0030042 0x48406883e50fee 0x137400e82fd0dfa 0xadc3a140d18c92))) (q (q (w 0x824324801d05ca 0x134439d822b0daa 0x8401480490e6a 0xe06886bf0006) (w 0x1e4448d832d099d 0x1c6c19386eb0e56 0xa61f486fd0006 0xa4001886b0e35)) (q (w 0x15a424682068053 0x7406687f30032 0xc38d87430042 0x12cc06680188093) (w 0x1afc00e80490706 0x1c6c232878f0e86 0x3bc01c40498006 0x24e416a8629109a)))) (q (q (q (w 0x24dc10e82230566 0x840f783070606 0x34620182f3003a 0x18a442682bf0071) (w 0x1d0c00e802103de 0x16e432440398806 0x1d1c07883410712 0x1cac01c803b083a)) (q (w 0x8a4001871b0dd6 0x219c136826f126e 0x7400c89411272 0x1f8417987430042) (w 0x128c35f89ef01a2 0xa43958049110e 0x334001871b0dd6 0x1cac06540198d7e))) (q (q (w 0x1c343c6870d0dd6 0x1c6c375872b0032 0x1aa200cc0290006 0x1d0c00c86d503c6) (w 0x6639d87410aba 0x150c3a181e30e81 0x64010834b0daa 0x209436a40198d52)) (q (w 0x26cc104822b0f5e 0x8400e85910dd6 0x150c0f186d48053 0x1aa40148abb0e86) (w 0x840e082350e82 0x8840ae40298032 0x742c8851a8073 0x1aa436a87af0566))))) (q (q (q (q (w 0xb540e489388093 0x8ac001871b0692 0x33600c80210092 0x336066802905b5) (w 0x33401cc1b90071 0x84024822b10ce 0x120c25740498032 0x146c35440cd89e6)) (q (w 0xafc2a1801d0b22 0x1b5431486bf0e86 0x3460248029060a 0x8ac3d785510da9) (w 0x842c880d10412 0x3460148019003a 0x196104822b00c9 0x572077c5870ef9))) (q (q (w 0xf6c1db803b0372 0x21542318461064e 0x84375872b01de 0x124001871b0032) (w 0x843a1806501a2 0x6401486bf003a 0x1aa42708a1c8033 0x15aa014c743003a)) (q (w 0x179410b821504ca 0xa2403487ef0f92 0x23c354823d017e 0x1f2c1d284950b26) (w 0x1ca433687cd0612 0xbcc3d7801d0b22 0x1bf43a080290d7e 0xe001871b0042)))) (q (q (q (w 0x164400181d50e75 0x1ebc00c87350f46 0xc92001c64905e6 0x5fc014c30704fe) (w 0x1b5435486fd0c92 0x96436a403b8006 0x76c18240498006 0x80400186d50092)) (q (w 0x1cea024c0210076 0xf942ae832d0d02 0x180c05083f30a9a 0x5c445081cb0e82) (w 0x643d1859102e6 0x8043548649017e 0x1b54010803b0082 0xe02486fd0006))) (q (q (w 0x1cec26887a30851 0x6439a80210456 0x16440d340198006 0x1ebc0018209003a) (w 0x13ea001c0190daa 0x145200cc111021e 0x140a00ec5070aaa 0x92427d87e7080a)) (q (w 0x1972010c5230a0e 0x160a01dc41f0842 0x135450d404185e6 0x1963f380028093) (w 0x192c2f381410e39 0x28613f866a811f 0x252a068c9310e1d 0x5fc249849508ae)))))))) (q (q (q (q (q (q (q (w 0x16842e182ef065a 0x1ce42aa87368217 0x1bbc2aa86ec821f 0x5ec0ba86f28223) (w 0x4b64ad87ae8243 0x1e2c37982370fd5 0x6b409687af0b2e 0x69e11b86f282bb)) (q (w 0x57418383770b2e 0x1fd40d687af025a 0x1812096c10f0366 0x1bca0aec6070aaa) (w 0x1ebc118823704ce 0xc142cb87af0606 0x261439f41a98f5e 0xb3414e87f4835b))) (q (q (w 0x4b43d7853f0de6 0x6a413482b30482 0x6e61cc87ee8367 0x228408a830704fe) (w 0x6cc12080610f5e 0x1840f081a680c3 0x165c0d482690f5e 0xb34554856680c3)) (q (w 0xe9414741a78f5e 0x79435982a08353 0x4443d7853f0a92 0xb5c37941b38fea) (w 0x2aa44cb81b305aa 0x1ecc09687af034e 0xc143d7412d8566 0x159c317412d825a)))) (q (q (q (w 0x1ebc0968231046e 0xd3a030c06103de 0xe943bc8463089e 0x48408780610fea) (w 0x1ecc09682090462 0xc4c43240618f5e 0x1842cb410f8622 0x4b620e87b680c3)) (q (w 0x69e379829906ed 0x8240fb805d02b5 0x1ebc2a2854110ce 0xbaa0adc59702f6) (w 0x13ac14741b38476 0xd0420041c989d2 0x124c43384ed08ca 0xb2c15441cb8f5e))) (q (q (w 0x1ebc12082490fea 0x8c05d8279022a 0x1fa20eac1150a8a 0xfa41e889310826) (w 0x76e42a84610046 0x4441eb845d04bd 0x11920efc06102f6 0x9d40ed81df15da)) (q (w 0x1ebc0e584a703aa 0x5740bf817b0222 0x724030815b022a 0x7240e5415d8222) (w 0x5fc088815d0952 0x56e001815b00c2 0x127443384ef0801 0x165c0ad87710f5e))))) (q (q (q (q (w 0x8dc0d4415b834e 0x4442cb815b0f5e 0x57608881a882b7 0x1e2c2b388b10de5) (w 0x1acc03241a78f5e 0x45445888bd0566 0x79444181a70fea 0x56c3d781110b2e)) (q (w 0x165c3d788830de6 0x194118885a80cb 0x482032c5970f5e 0x219c379411582f2) (w 0x1ebc50f809309da 0x2282049c115110e 0x131c0494121846e 0x44408a8065098a))) (q (q (w 0x1ecc2cb815b00c2 0x8ac0ae87b280c3 0x151403081b50b2e 0xdc443240618f5e) (w 0x24e030854c80cb 0x8041118ab90551 0x19ac13d824102fe 0x90403841118d56)) (q (w 0x272c55c82a91226 0x1eaa038c6ab0dda 0x1cf208ac2351572 0x1c439b811500ee) (w 0x1843a2811104fe 0x1dc029873c80e3 0x1c43a281c10e6e 0x164432580610046)))) (q (q (q (w 0x1c7427385e680e3 0x4c409b81330c0a 0x1de31586ed0e5e 0xc1df85cd0e89) (w 0x192c315870f0dfe 0x15aa088c0f90206 0xa041df80910586 0x9f41f382f9050a)) (q (w 0x2fc17780710dae 0xe44355817f065a 0x1dc387862b040e 0x3f403580470dfe) (w 0x9342d5864b020a 0x164414d86710e5a 0x18437686510412 0xacc2c88808808f))) (q (q (w 0x1c60308ab90dae 0x4441728209146d 0x1ac03685ab0c96 0xacc2c886ab00e2) (w 0xab4038cab90dae 0x1c42c888048123 0x81a038c17f0d56 0x4440388a31038e)) (q (w 0xacc48940718122 0x1b5c09f820905ca 0x1cbc0888201054e 0x192c2bb806d0b56) (w 0x62441d80690bce 0x1c405f86fe8123 0x1aac169864b00ee 0x444489874d133e)))))) (q (q (q (q (q (w 0x1b40b640718122 0x267c0f08839141e 0x244376874d055a 0x1c4023409180e2) (w 0x1c60e080478122 0x192c37f80bf0d55 0x1344021873c8123 0x1fe2088c0610a9a)) (q (w 0x13d4091811586e2 0x13d2091c3a50f9a 0x110a08ac383022a 0x28c03d83c30c1a) (w 0x56e081893b0836 0xe241c98a3308b1 0x1c3c1df83e7065a 0x1c740ad80610dfe))) (q (q (w 0x1cf408a80030246 0x16443d1811109a2 0x16ac187872f0e6e 0x6dc0fd806b00da) (w 0x2460488071008e 0x1dc04780ef0159 0x192c268873d0122 0x1e8c187811113b2)) (q (w 0x1bb4035806d0b56 0x1cdc2c8806903f6 0x1cbc02381b700e2 0x1c42c887a30a9a) (w 0x2734369407780c2 0xf2047c6d90da2 0x464044820303ba 0x1a44b683a70d8e)))) (q (q (q (w 0x134c0da86cf0ebe 0xf60a781470afa 0x149401e81550da5 0x53c0a3875f0d9e) (w 0x28ac3af403d8d8a 0x7145064091829e 0x1d7c367863b015b 0x2b2048c09107fa)) (q (w 0x1d7c367863b0642 0x3be030889e815b 0x1aba088c9e91145 0x4ec2e3403d807a) (w 0x4fc2f641158b96 0x1f9a08ac11502a2 0x1843424123856e 0x56e11089a682a3))) (q (q (w 0x4aa0aec0611325 0x18417d412b80c2 0x71e030845a834f 0x14620e4c06108ad) (w 0x18428a41cb80c2 0x76e030853483ab 0x14da0eec0610a75 0x18422c41df80c2)) (q (w 0x79e030853883c7 0x1f220fac06105ed 0x1843a941f780c2 0x86e03088aa842f) (w 0x21da11ec06111b1 0x1843f1425580c2 0x90e030824284b3 0x11c212fc061085d))))) (q (q (q (q (w 0x1840eb426580c2 0x9a6030838483af 0x168a137c061075d 0x18410f427580c2) (w 0xa66030847c843f 0x12a108c0610421 0x184024404b80c2 0x186030810a8093)) (q (w 0x78a085ca4d0ba9 0xfbc387429d8726 0x13540da42a18e06 0x16440da42a78a9e) (w 0xb0e51e8708857f 0xb3635284d10d4d 0x191216bc41d0391 0x24a16dc625026e))) (q (q (w 0xbae0d782e3831a 0x77a177c68b0125 0x10c44ca42f1896e 0xbe609b863285ef) (w 0x6340d7812b0d59 0xbee0d780928257 0x1ab217ec755123d 0x1a82077c1af01de)) (q (w 0x174217cc61105f2 0x1194184c133074e 0xb8c319861105f2 0xc241c0869f0a42) (w 0x17c409985d10d46 0x1a6c30886330262 0x6be0d786ad05f2 0xb8e19383dd0699)))) (q (q (q (w 0x47e443811f08cd 0x2bdc34b88bd00b5 0x2bdc34b42f9835e 0xc36057805b0613) (w 0x22c02b811f05f1 0x6bc34d86a3010e 0x47417f830885f3 0xc1c34b411d835e)) (q (w 0xeb2041c08315ee 0xde4041888714de 0x20e0d7869b0d46 0xc2416ac2d500b5) (w 0x1a8c073874704e6 0x1efc18681af0d36 0x1a8c17c8083010a 0x2422041c1af0d36))) (q (q (w 0x2bdc34b82ff115a 0x6bc3df808300fa 0x1e6203ec6a30d36 0xfc04d8273803e) (w 0xc3632c888685f3 0x6bc04682d50249 0xbfc456819485ab 0x2bdc34b82d500f2)) (q (w 0x1a8c3cc809b061a 0x39c03e81af0d36 0x39e04180dd003e 0x39c16ac00b0189) (w 0x20e04180dd003e 0x39e34b87bf15ed 0x6bc34d86a300b6 0x15c08f811c861b))))))) (q (q (q (q (q (q (w 0x6bc34d86a3011a 0xc3203ec08300fa 0x20c03e81af015e 0x242408d812e80fb) (w 0x1a8c149829500b6 0x36406a81af0d36 0x68c13686e28107 0x1fb4046812f01ab)) (q (w 0x1a6c35183ad087e 0x36457b8327035e 0x2bda06cc69700fa 0x1a8c06c811b910e) (w 0x46a06cc6970d36 0x1a8c34b80d900ae 0x20a06cc1af0d36 0x6bc06c891f00aa))) (q (q (w 0x247c073408380fa 0x6bc34d86a300aa 0x9cc04240d980fa 0x1b8c16c81a301fa) (w 0x49c097809b04da 0x2bdc0d7843d0fda 0x1f406780d905e6 0x21417c812481cf)) (q (w 0xa4c14a805b1212 0x232042c0cf035e 0xeb409287ed01aa 0x1a8c3cc8af70136) (w 0x39c06781af0d36 0x1f406c80850d2e 0x2bda04dc01f05aa 0x39c04d8087075a)))) (q (q (q (w 0x1a6c35180850d2e 0x232042c0d900fa 0x2bdc1d682970346 0x1f434d86a305e6) (w 0x37c05880e501b2 0x20e0d78083010a 0x20c34b82fd00f9 0x2424184407d835e)) (q (w 0x6bc34d87be8107 0x2044b240858d46 0x15e01980f100ae 0x1f40188083035d) (w 0x34c1814031810a 0xc40428af70d2e 0x27ec48f408180fa 0x38417183fe8107))) (q (q (w 0xc434d86a30106 0xcc0428af70d2e 0xbfa019c08100fa 0x6bc05780d700b6) (w 0x1fc48f82fe80b7 0x16c019812f00aa 0x2140188af70d2e 0x1a82018c1af00fa)) (q (w 0x1a8c319814105d2 0xce01885d10d36 0x15635081410c65 0x1a6c35183d30ba2) (w 0x16e0198031035e 0x16c02a843f143d 0x1744351869b0066 0x1a7a018c1af0062))))) (q (q (q (q (w 0xbac34985210eba 0x6bc356869b0d46 0x1a6c35189288067 0x24a019c033035e) (w 0x206c350405589a6 0xc601885f10066 0x1a7c3ae869305f5 0xce34d86a301de)) (q (w 0x63434d86a3124d 0x16c0c6846080b7 0x4ac49440338066 0x1fe202dc69b0d46) (w 0x27b455584891492 0x1f603482050752 0x55a03fc4c103b9 0xa540084081905a))) (q (q (w 0x20e009834d0526 0x21633281410029 0x542043c9bd1145 0xa9c049408d89a6) (w 0x33e55086408137 0x34e30e81370e05 0x71a02ac52900a9 0x32c2df40d58726)) (q (w 0x25c12940d78f46 0x366155812904d6 0x218206fc5070435 0x134404940e58a0e) (w 0x23e04786d681cf 0x1ae44b980f70c85 0xd942fc870706a2 0x6d4391802311aa)))) (q (q (q (w 0x151c26984d10006 0x5d423d832908ee 0x1c8a077c4d902f6 0x148428f870711aa) (w 0x19d419484770126 0x13640bd817902ea 0x2bcc39340ef81de 0x19d2077c59101de)) (q (w 0x5e40bd872f0b7a 0x1c1a08dc00302ea 0x256446984db0846 0x1c9c26880030e46) (w 0x19d4077871508ee 0x1cbc0bd817902ea 0x5ec4ac88b8823b 0x13c41c9817502f2))) (q (q (w 0x1cbc23d8479023a 0x47e08d80ef0e2a 0x8ec2ef81410c85 0x17644cb80ef0e2a) (w 0x46c08f80ef023a 0x10dc4b340ef8b22 0xa241f782708237 0x47e1678304823b)) (q (w 0x49e3ca84370f2d 0x4be0778a1f0289 0xbba0baca7d0cc9 0xf1c3d1817992fe) (w 0x1f74199839f074a 0x9c41080250b22 0x5ee04f80c5003e 0x1d120d1c7a302a1)))))) (q (q (q (q (q (w 0xf3438b41af958e 0x1e74049426d8e6e 0xea40bc897084e7 0x26a0bcc7a30b22) (w 0x9b40bc83b90cde 0x1e8c1a380230b22 0x2d41ba836d0666 0x9c41080250776)) (q (w 0x5ec04f80c5003e 0x9607782e8803f 0x7e04f801f0629 0x17ca013c08508d9) (w 0x17ea04dc635027a 0x18da04fc63f027a 0x27bc049417984be 0x3bc3cd81608127))) (q (q (w 0x9b641a86b482f7 0xcaa14bca390d59 0x3bc3c842d581de 0xb8e077888685b3) (w 0x32008c0ef0021 0x3bc003400d81de 0xba607788f6800f 0x30a175c0ef1209)) (q (w 0x3bc1d640c381de 0xbee07785a485f3 0x28d20b0c0ef02c1 0x3bc3df42fd81de) (w 0xc360778a448613 0x1d9218ac0ef13b1 0x3bc40e432981de 0xcfe0778aea8657)))) (q (q (q (w 0x3c21a5c0ef10bd 0x3bc0be40f181de 0x1ee077807a82fb 0x61a1a7c0ef0d05) (w 0x3bc08c418781de 0xd5e07785628233 0xd321b0c0ef12bd 0x3bc3b0434d81de)) (q (w 0x116077804486cb 0x1d721b6c0ef0f69 0x3bc2c4437181de 0x5a6077816886eb) (w 0x263a1bbc0ef09cd 0x3bc089437981de 0xdee07789dc8227 0xcba0cac0ef0329))) (q (q (w 0x3bc0aa432f81de 0xdfe077880a82ab 0x84a0f2c0ef03c9 0x3bc2c2421381de) (w 0x32e07780ca8703 0x14321c1c0ef07f5 0x3bc50f438581de 0x15e07780568717)) (q (w 0x20a1ccc0ef1251 0x3bc06b408381de 0x13442c8827281af 0x9ce38b80ef8e32) (w 0xc1c029896103b1 0x766139822b10ce 0x21e3cd88bd010d 0x82a139c19d0b91))))) (q (q (q (q (w 0x82e31c86db017e 0x8ac4de88bd02f5 0xe6e21187b682f7 0x64625a80e90321) (w 0x211215ac2b513e9 0x82c34c439d8696 0xe7e16889808417 0x41e20c80a3020d)) (q (w 0x66c4a1874d02f9 0x4e431b419b8382 0xe8608a85f50baa 0x8a1d6c5c10d41) (w 0x8a1d7c32d0b86 0x7da1dcc6a7017e 0x1a9c02083b914b2 0xa62020c2f31052))) (q (q (w 0x164413c42998b22 0xee61698a5684f3 0x92431381ad0c8d 0x1a9c08180fb0d7a) (w 0x1c641c285e28793 0x191c55b81370266 0xf2400143cb8c4e 0x4f421b87188793)) (q (w 0x2fc13a86470796 0x107413742758c8e 0x9d41a68600879b 0x1bec21b871915aa) (w 0x9d4546864684eb 0x1a9c20b885d0d7a 0x90412882670e7e 0x2c009858b012e)))) (q (q (q (w 0x1605283c9000a 0xbba128cad50395 0x99e1e488470b22 0x8141c388c90925) (w 0x238a13ac2230312 0x29cc1118275054a 0x106c0098267005e 0xc3c002824f05be)) (q (w 0x99e05283c9108e 0x2744313811b04a1 0xa2441b841d0006 0x1a9c39e873f135e) (w 0x1b4c1e4824f05be 0x296052800504ce 0x1f441f4837b15a9 0x4c1dd83c3081e))) (q (q (w 0x90c39942678df6 0x5a603481688487 0x99c1c482d915a9 0x2fc29883e3065a) (w 0xeec00986470d4e 0x21e2133c6fb0786 0x211c12142758a26 0x1af40da83c904ce)) (q (w 0x20a441a41b58b22 0x90e00180b50d7a 0x2ac30082870b9d 0xc3698243014e) (w 0x99c00286470d7a 0x20d400142438792 0x2ac30080b70d7a 0xf241338005014e))))))))) (q (q (q (q (q (q (q (q (w 0xa3439e40b78c8e 0x29c0558601016e 0x1600282670792 0x26f40ca40a78182) (w 0x6d413f80a70606 0x1405a88350486 0x6b2002c6bd0006 0x1431386bd0492)) (q (w 0x1635380030c8e 0x107400184fb0e79 0x1cfc1598267106e 0x141e480a50556) (w 0xa541498a72800b 0x29e1468834814b 0x6f205bc3fd01e1 0x15c04440c18b22))) (q (q (w 0x15e1d381190116 0x2261cc80b70049 0xefc353850b0c8d 0x1bec002870b0006) (w 0x22c00983988117 0x2de1df812c8117 0x189c385892b0e7d 0x140458a510b7e)) (q (w 0xc045c6fb0c8e 0x4b62c881a681e3 0x9ea0cac59105e9 0x16440fa41a78b22) (w 0x6d62c88276835b 0x21fa0dec59104f9 0x16443ef41f58b22 0x99e2c885bc8487)))) (q (q (q (w 0x166a13bc20b0631 0x82c2ce427b8416 0x8f62c8823c84fb 0x132000c20b0001) (w 0x82c500404d8416 0xa961058a04850f 0x10aa16cc59113c5 0x82c07942ef8416)) (q (w 0x75e10581d681e7 0xb12138c59104e1 0x164401542c58416 0x12e2c8804a8057) (w 0x47201dc20b0075 0x1644049411d8b22 0x1562c880548127 0x102073c59101cd))) (q (q (w 0xacc0d640418b22 0x1b4c0a186468417 0x6c218cc71905eb 0x1684067434d8536) (w 0x5de0bb83b8819f 0xdee0ab85710ebd 0x53c3af8377028d 0x124441e82ea86ef)) (q (w 0xd740358687001e 0xb9e05f82e680d7 0xe1e3e080bf0599 0x18921dcc4d10c49) (w 0x1a9435d86450f72 0xf260a882a70e72 0x10dc17d8435025d 0xd7400583c487a3))))) (q (q (q (q (w 0x9d614e82748017 0x6f214ec9df02a1 0x277c1e443d38496 0xc08280ff00d6) (w 0x122c022406b8016 0x2c01f839100d6 0x2844559400b86ba 0x28c00581670016)) (q (w 0x1bbc1718a2a807f 0x4cc398862c808b 0xb8c32680450bd2 0xe6431640458dde) (w 0xb8c32685e90266 0x1bbc16a81bb0dde 0x24c40014045808a 0x1dd417c88cd0e22))) (q (q (w 0x17a405c874507e6 0x181c09c8a7f0e02 0x11632686ef008a 0x1ae23082fb08c9) (w 0xa240e584fd04f1 0x3fe046873e8173 0x5420ddc11308c5 0xc2430042799502)) (q (w 0x15840a1813b0e32 0x1b4c32386e70f4a 0xc2633581b085f3 0x219c0b0435d8492) (w 0xf261ad803e82c3 0x13542ff83d7942a 0xf6e114890287b3 0x62c0c4803702c1)))) (q (q (q (w 0xf6c1148069018e 0x31c228822f0f76 0x192c146821e806f 0xea411d80311002) (w 0x8bc32487bb0c8e 0xdc15f84d3018e 0x44201bc451027a 0x1eec1a488bd0242)) (q (w 0x504323411188a2 0x26f455241218bc6 0x1eec0a088bd0f36 0x48426982bf08a2) (w 0x134c15f80870222 0x11443dd81110242 0x149c0014121829a 0x4840ab416188d2))) (q (q (w 0x282c53e421f88a2 0x124a1edc8070752 0x5242ba83e79522 0xc41d188210f8e) (w 0x192450583350316 0x134c15f819d0c6a 0x12d21fdc21f05ea 0x1f1c0a4803102c2)) (q (w 0x11b40e1800b06be 0xafc0ce863507f6 0x87c1ed82f509a6 0x1f1c57f800282c3) (w 0x29f40a4800b017e 0x5220e1c32d066a 0x1abc234824912c6 0x62c520800307ce)))))) (q (q (q (q (q (w 0x208453e83a30f8e 0xc40e18599071e 0xafc2a381610286 0x87c1ed82f509a6) (w 0xf6c17a84d306fa 0x50c31a4161843e 0x50c36c41c38d5e 0x2fc31d42f58c9a)) (q (w 0x58c124817f037a 0x81427584ac86bf 0xc6c1f384931022 0x6f21bec3130622) (w 0xd7c1be43db817e 0x1e64001816302ce 0x1ddc417435f8ca6 0x1e24283891104fe))) (q (q (w 0x68425084ac86fb 0xc6c0b383c702e2 0x1bb41be831d0626 0x7fc0fd8493092a) (w 0x58c188816706be 0x73648681cc8343 0x59c0e681a10361 0x58c34d81630626)) (q (w 0x43c37341a18006 0x1d6c2db81cd89a2 0x141c0a881db096e 0x110c00186ed0a3a) (w 0x210c3cb8101083a 0x6843c4831d063e 0x2fc56141db82c6 0xc3bd86ed03ff)))) (q (q (q (w 0x19843cc81630cca 0x91c1b6431b83b6 0x24c41f4846112a6 0x2fc0d0831d063e) (w 0x1bb433080df0bee 0x58c3cc87890ef6 0xefc2908408848f 0x94c13580e0863b)) (q (w 0x24cc15982ab1292 0x141c290831d01d2 0x17dc123865714ce 0x31437680bf01be) (w 0x1e240d081630ef6 0x1e6418d81db0cc2 0x2fc5338460818b 0xc6c062841d0ef6))) (q (q (w 0x1e6400181db0cc2 0x1bb2062c1630c76 0x49c42141638ffe 0x68651d86a6824f) (w 0x7d20edc2490f9d 0x3dc35741f5856e 0x89442b42478d92 0xc6e542863484d7)) (q (w 0xafa14dc29b0125 0x99c361431d811a 0x262c015431f8d82 0x18b4015862686bf) (w 0x228c09b89e48057 0x25bc0a8437d94e2 0xb6e16d871687cf 0x1c6432381370c4d))))) (q (q (q (q (w 0xa2c1d5850087f7 0x4c042863a8517 0x2792042c009001e 0x8dc54b82310222) (w 0x1c00680268223 0x9e0e186b6800f 0x1d7a0e1c2f50e3d 0x1d12118c147070a)) (q (w 0x22c2d34117822e 0xbd603482be8117 0x4921d5c22d057d 0x209a057c0af05a2) (w 0x2752092c10b027e 0x17fc3aa88bd115a 0xb6c0a0813d0bc2 0x11443f884510c8a))) (q (q (w 0xb6e3c386f8827b 0x1ce2029c053057d 0xffe384813d0b82 0x9da202c6f90f0e) (w 0x16342c782bd00fe 0x98c0f3407f8522 0xfac1f6807f04c2 0x6f413781c90326)) (q (w 0x199c03fc249106a 0x31c179813d0e42 0x2fc3d186bb0e72 0x31e37c86450d4a) (w 0x191435289010d75 0xcdc0e341e78df2 0x10b415282c507ca 0x6c16d83e484c3)))) (q (q (q (w 0x191435286f9017e 0xaf415c856e84ef 0x98413b80010fce 0x31c0f381bd0326) (w 0x199c35d82490e72 0x1be405f813d0e42 0x362063c6450d4a 0xb3c0808737079a)) (q (w 0x101406386f9027a 0x18941808736818f 0x1ce437c813d018e 0x62c50940c78006) (w 0x9de544815083cf 0x31c2ff83f90e6d 0x1aec0ed86448523 0x31c22385fe854b))) (q (q (w 0x10c431242b98d4a 0x40439c864500c2 0xae41dd8417054a 0x1be405d828d08a2) (w 0xa4439b8003061e 0xb5c35280c70bfe 0x1861ff8291027a 0x114403080c71195)) (q (w 0x2ee28388fa80c3 0xafa063c221057d 0x6dc15f402f805e 0x8864a182be836f) (w 0x1b2a148c27b0b59 0x9b434f425d84ba 0x66c15f426d8822 0xa9643489be8337))))))) (q (q (q (q (q (q (w 0x1ad205cc0b907c5 0xefc1cd42b98822 0xb6e15c86b685af 0xafa1cdc9310585) (w 0x1d4438143cd92ba 0xffe56082da87f3 0xb6a202c0bf0171 0x2e406842db817e)) (q (w 0xdce05f80d186e6 0x2b541f784d10e6d 0x1cb401d84088817 0xfbc1f683bf01ee) (w 0xd3201dc34d0542 0xe1c1cd434d86e6 0x3e41cf439b8816 0x6bc16b864a873f))) (q (q (w 0x31425a42d787de 0x191a062c0130626 0x103e31b882704e2 0x262c3f380330c21) (w 0x440034411856e 0x1c3c1448268800f 0x189a134c69f0c3a 0x134439c43b98772)) (q (w 0xadc12f44138e7e 0x1a9407386a684bf 0x97e12f864c882f 0x1d12132c2650e59) (w 0x48e36b86ab0246 0x4ec20cc34f0bf5 0x107e36486df072a 0x22ea210c0f70245)))) (q (q (q (w 0xf841c4441f883e 0x14bc0e383510726 0xa2406443e1877e 0x3263cf83ef0492) (w 0x32452383e10d41 0x184c1a783fe8853 0x86c05f85cd0be6 0x1b0c28381b1077e)) (q (w 0xffe35886c10d2a 0x10ae35682491495 0x104607b84290822 0x104434b85d70db1) (w 0xa641ff84210362 0x96e12d867287ff 0x104657a83a915a5 0xeb21ffc3ff0005))) (q (q (w 0xbc445b43ad8f3e 0x9a2178c507056e 0x6c415083f30832 0x1b2435a86df069a) (w 0xc1ff869f0e1e 0xd3620e88c084d3 0x9c2fe80e50385 0x2dc2f940e58292)) (q (w 0x4ec072815508c6 0xea457a841f0292 0x396134803106f6 0x25cc1a888150711) (w 0x16fc1df80e5048e 0x2fc1bd83a9083e 0x39613481490062 0x1a4116882300f9))))) (q (q (q (q (w 0x3960728002848f 0xc22123c3a9048d 0x68635388290342 0x6c2134c2190259) (w 0x3940d04309823a 0x10cc13886b68343 0xa7c01d43519582 0x6c41df8a470a0a)) (q (w 0x1aac124871d0b7e 0xd4414c84d10077 0x6c214fc5bf0342 0x1e8408583970ffe) (w 0x174418485dc872f 0x382134c39704d2 0x2d41b286110162 0xefc4988999084a))) (q (q (w 0x1e8409581b10f3e 0x3dc13f82890d12 0x9c435040b18d8e 0x2c40d880c9148e) (w 0xd4414f826900d2 0x68414c84d3057e 0xc2434f40b18b7e 0x2c4387870b0e06)) (q (w 0x6e2058c5bf01ca 0x108436040b58aa6 0xcb44ce81b08193 0x174c1d38069071e) (w 0x10cc10782bf0aca 0x2c40d080c90d2a 0x86412a861081c3 0xa24085805b0373)))) (q (q (q (w 0x6e42e840c98192 0x3240d8890100b6 0x6c41df899880b7 0x54426982bf00d2) (w 0x38407b805b074e 0x16e05885bf0342 0x1a7c1448a551069 0x16e02d86b50e1e)) (q (w 0x9c01887a11201 0x16c058c1430292 0xdfc031808a8193 0x15843d2860100ae) (w 0x1a418e40638dce 0x174c2f9805780ae 0x49441a40e18d62 0x1a44cc410b8062))) (q (q (w 0x23415f810b074e 0x18c40c80e101ee 0x3941df8031017e 0x4d409f81490b7e) (w 0x386064805b0276 0xe5437a80570bf5 0x32407086df0e16 0x16fc072805b0276)) (q (w 0x19ac288886080af 0x16e12481b1148e 0x1b5c35786c90d2e 0xb1202bc00300ae) (w 0x3541eb40c98ade 0xca4074812281ab 0x1aac12482b50c56 0xd6c0288ad70d82)))))) (q (q (q (q (q (w 0x10140d840e180ae 0x10aa072cac10d2a 0x304356410b856e 0x352085c10b09f6) (w 0x42c06ac3ef083a 0x38402b80e50362 0x1a843d0835c81c3 0x386070810b8d6e)) (q (w 0x3ec20d83bb04e9 0x10740d882b50c56 0xc7448e85ab007e 0x1aac38e873d0492) (w 0x2c1ad8ad70d82 0x107413781b08247 0x1042698210824b 0xe4c48e89ef057e))) (q (q (w 0xd6c09283d7007e 0x15c07081230216 0x22942e140e18006 0x1a5c0d883ef042e) (w 0xd6c07086cb0dae 0x1441ce40e180ae 0xd2c17d89168217 0x27bc04680408247)) (q (w 0xfc1d2891d057e 0x49c1ad812307ae 0x1852020c05701c2 0x49621b86d9130a) (w 0xafc00184d304f1 0x195c459891d0da6 0xd6c00581230146 0x15c07081270082)))) (q (q (q (w 0xf5a051c0b10083 0xd6c1d4805105d2 0xcc41d183888163 0xb601683d481c3) (w 0x1d6401f88f1003e 0x4fe1ad80e105d2 0xdea051c0a30005 0xc7403141a18a96)) (q (w 0x27bc1ad803f123a 0x8c421b81a10276 0x15c02080a3024e 0x4fc02b40638006) (w 0x8bc031803d0d8a 0xc72051c04102ae 0x27bc1ad803f123a 0xf421b81a10da6))) (q (q (w 0x18c02b80410146 0x1b0a020c1a3007b 0x16cc235401d803a 0x1ffc0ea833d050e) (w 0x12ec064406387de 0x28e0f181dd06d6 0x73c10a807d0bcd 0x28c0e4407d8412)) (q (w 0x1cb403e856f04c2 0xadc05f87370ce2 0x1aac14082850e8a 0x1d1415b87a3032a) (w 0xa9c0d880bf106a 0x1b0438e87370d56 0x1b0a03ec03d0082 0x39403e40a38fb6))))) (q (q (q (q (w 0x39648086a48193 0x1ab43d1866905e1 0x3240d887a10512 0x1ab209dc03d00fa) (w 0x27ac1f781f5080a 0x1f406481b10276 0x1cdc268873c80fb 0x134400285a68193)) (q (w 0x79c064828901ca 0xb341b1868b0362 0x2c01e804100fa 0x8b40a9407d80ae) (w 0xea404982a700d2 0x1f401e87f102ae 0x4ee26881a281cb 0x1fc40a180e501dd))) (q (q (w 0xbba03ec03d00fa 0x1f9c13782bb140e 0x24042e18217066e 0x4a2072c3ef01d6) (w 0xfbc15981c9083a 0x39430a80ab01f6 0x1292055c6550d9a 0x1eb2072c5070492)) (q (w 0x10ec1958415065a 0x154a075c32706aa 0x19ac34b86d70156 0x195c0d886d901ca) (w 0x92402082a703ce 0x1abc02b800b0d2e 0x1b2c01e86d10dae 0x12415f404180fa)))) (q (q (q (w 0x53c0ab86d9048e 0xf436886af0082 0x4ec369404180fa 0xf403e86d10082) (w 0x10cc05140418006 0xd2c42283e90d82 0x43c02b803d0646 0x20ac0d8407d8082)) (q (w 0xe9405a82e306aa 0x4ac03e824907d2 0xf4191834b108a 0x1f6020810f00ae) (w 0x1f401e8a89082d 0x1f41b1831e8147 0xa2408b40ab807a 0x2fc05588351052))) (q (q (w 0xf403e81b10146 0x39c369407d8006 0x3ac0fe82d48147 0x3ec0518323108a) (w 0x6c409289850c2a 0x12415f81e70cae 0x2c02082490db2 0x14b435786c500ae)) (q (w 0x1f434b803d0da2 0x214c1d040418006 0x10dc1e440498112 0xe9428e82f080af) (w 0x72419d81d680fb 0x35413740a383c6 0xdea05ac1b10157 0xb40ba40d582aa)))))))) (q (q (q (q (q (q (w 0x6000827c805b 0xd2a072c1d9057d 0x121c3c040eb87fa 0x8ac0e3839309ee) (w 0x24c35282cd054e 0x6c405584510f3e 0x9ec2c040ef8d56 0xef419b801b06d2)) (q (w 0x9941f281c70392 0x24f43d5411787c6 0xa9c08b840b0456 0x11440d8806109aa) (w 0x29d40e4412582fe 0xeec423412987c6 0x11a4151850501d2 0x151c15f821303e6))) (q (q (w 0x107403f87448277 0xfc409d891d007e 0xd6c055872d0252 0xb9c0ac8193024a) (w 0x151c179866b04fe 0x9240d880bf0126 0x1ac350407f81de 0x1f4a077c18d0d36)) (q (w 0x1dac39b412583b2 0x22c1d2816a827f 0x4fc15384d103ce 0x2c318812705fa) (w 0x92433582e702fe 0x1fc09281b101de 0xaec2b941258126 0x3ec2bf87e70c3e)))) (q (q (q (w 0x6c20d818501d2 0x2fc1f183e50776 0x19ac173819302b2 0x106a00dc7130492) (w 0x14041dd84690322 0x5ae1ad85470a06 0x1c7433285110035 0x92433582630016)) (q (w 0x6c09381228037 0x7bc48e803f02d6 0xd6c12482e70276 0x24c03f80ef024a) (w 0x75200dc0030362 0x5fc24a81bd09fa 0x1ffc1c9878109ee 0x1a541f780bf07c6))) (q (q (w 0x1aec15383630456 0x6a435b407f8126 0xa9c115807f01df 0x1ac404986bb06c6) (w 0x48c065846080ff 0xd6c05586b706b2 0xc0d886b100fe 0x1b0200dc01b0d82)) (q (w 0x4151401d803a 0x7cc0c1833706d2 0xb9c1f288b904de 0x2fc2a383e3077a) (w 0x45a000c3ef0492 0x2fc3f782e70326 0x13f412c407f8492 0xa3405f83e30fde))))) (q (q (q (q (w 0xaf40e981de822f 0x22ba092c7ef140e 0x924092813b8b5e 0x11443cf8296824b) (w 0x1c2c0ff873c82d7 0xa841f7803a830b 0x61426884d300fe 0x24c22881b102d6)) (q (w 0xb6c0d8403b8036 0x1b0a03fc69508a2 0x2b0403f416b959a 0xc228801b0076) (w 0x1e7c1f0869e8077 0x1fe0d884510d2a 0x5ec2fd828d04d9 0x2a8c07680f707de))) (q (q (w 0x5ee05f822b0cee 0x197c38280010e1d 0xb5c1504001948e 0x11440bd82bf0002) (w 0x24c00d803b00fe 0x2b0415c40018362 0x6c403f80bf0002 0x600184510036)) (q (w 0x9201dc1f30379 0x76c30081b1016e 0x1c2c35e873d0dce 0x400d87190d4e) (w 0x1fe04982bf09a6 0x1dcc422834d0361 0x5ee0c686a10d3e 0x1c3c38885070249)))) (q (q (q (w 0x1c7a092c65f0e0a 0x21143f388610a66 0x291c3db83e9083a 0x2fc09280f7077e) (w 0x1fc0bd82a70a8e 0x6c4049801b0002 0x17cc1a78792824b 0x1ad41df86c301be)) (q (w 0x49436086b70362 0x24c03f841102f6 0x171203fc0010036 0xa092c3a5069e) (w 0x262c356407f80fe 0x1a8434f80330c22 0x3220bdc6950d56 0x16e161836300b6))) (q (q (w 0x187404480a70bf5 0x2fc1248711130a 0x1c3c38180a78dbe 0xd9c1e78290830b) (w 0x1edc19c846f02be 0x291c2988505081a 0x6c41248185077e 0x5ec02d84a30a8e)) (q (w 0x16e049801b0002 0x22420e80ed0811 0x11342f9415f804a 0x1adc0d883bf02be) (w 0x16c35886c10d6a 0x24c00d80010a8e 0xfe407b80a680b7 0x6c405f86771546)))))) (q (q (q (q (q (w 0x8ac00d800102f6 0x3ba00dc07f00b6 0x16c115801b0d62 0x6001807f0002) (w 0x1e1200dc68b0345 0x384410833f00ce 0xc6c0a085d3075e 0x100c0188ac10d6e)) (q (w 0x32c035405b86b6 0xa6c02d407f86b2 0x4840338aee8127 0x134c00287190b4e) (w 0x84c18b807f0126 0x6c15f80010016 0x19e56a89308037 0x942f181390c01))) (q (q (w 0x1f1420e806710a6 0x134c35e86e70e16 0xc405f801b0532 0x6e15f80010292) (w 0x8a410e8081000d 0x80a003c3070446 0x8a403484391406 0x79c2e9878502d2)) (q (w 0x16c04d831b0282 0x414d86b10d6e 0x16e00584030036 0x134436380051245) (w 0x79c090813d00d2 0x24e469800b03b2 0x21e43dd8099139d 0xcc41a280e1108e)))) (q (q (q (w 0x1d9c1ad82e901f6 0x5a41ee80828137 0x2a5c034820d06a6 0x59c3b3809b019e) (w 0xc3c1ad891d007e 0x16a01fc00b062e 0x6c000803f0126 0x16e14d831e807f)) (q (w 0x17fa041c0fb06ad 0xee42b68131070a 0x134437285b70106 0x2c00d81e70116) (w 0x16e02d8001007e 0x16c041c12700fd 0x284003403f807e 0x16e01882490292))) (q (q (w 0x2b0435e816b0d6d 0xa6402d86c10d6a 0x16e01f801b0002 0x1a442983a70225) (w 0x224099802a8117 0x24e36f8a690bb6 0x286018853d0291 0x52405080b708c1)) (q (w 0x17cc04486128143 0x1ac42e981390266 0xfc0508092814f 0x16c00d808b014e) (w 0x4f43e9401b8002 0x120443c403f854e 0x111202dc3a9101e 0x16c54b82e90076))))) (q (q (q (w 0x2fc1ad821300a2 0xafc01882490292 0x414d803f14f2 0x2b4417f403b8036) (w 0x20d4173827f03e6 0x2abc0f6809e80b7 0x24e07b83f9153e 0x14a40a480bf00b5)) (q (w 0x24c076405b8062 0x8ec55584c700b6 0xa6c01f82bf0472 0x24e01d80010036) (w 0xfe402d88bd0221 0xa6c3dd8a97043e 0xec15f80010036 0x2bec003403b8126))) (q (q (w 0x52401880bf0076 0x125400e40078002 0x5042e98ac1101e 0x6c00080070d6e) (w 0x23d41a58462800f 0x7604183a5021e 0x29a44c280890c39 0xfa411d89310e22)) (q (w 0x52405f87790352 0x43c00e80310492 0x76003801b0002 0x7435881b3014d) (w 0x6000801b000e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,106115355271199),(1,114),(2,131956093378672),(5,1794187),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,4612231017206433161243),(15,1728663),(16,37783396492986988374745143),(17,86),(18,123709823664281),(19,1008911882129981473),(20,7121235893818751238175),(21,131951865258012),(22,37222704557691952910258183433499000865),(23,873804443132731438),(24,442401),(25,15100780598),(26,4381495706021261461097490666356870),(27,61029405171737),(28,132506923163821),(30,129205502689311),(31,1053965469784858657),(32,12886425631),(33,132506319184041),(34,123708749348897),(35,102816082641016),(36,8302025731752833818657),(37,8188157999),(38,2028369718219765427300904573444102),(40,16174891209),(41,1085496166010282030),(42,63229502382127),(43,1058469622188318854),(44,34760712756848120325087279),(48,128655813328993),(49,170161290386939845523304674995205877071904),(50,1085497817425354950),(51,72543813836198308267876374),(53,123709756735682),(56,129205167054968),(59,102816082419832),(61,6973711529761297465501),(62,596755105625137632601035989024),(63,129207717552322),(64,123157450194977),(66,123158389719073),(67,869290945887281182),(68,123708078530713),(69,15100928145),(70,8188207151),(71,8855491103254223781948),(72,8301899610069928255518),(77,581899526464474423997553074209),(81,20771662175346898966231297196676513824),(82,8855306451825036828784),(84,47153715338185427110256668),(85,8670956069488847151136),(86,72846082531391477704302622),(87,6899897521421925163148),(88,8892389109849979592849),(89,869297543762387097),(90,8670956105224585748512),(92,36574249190844086058672150),(93,4612231017210728611896),(96,544971293066715168),(97,98968060395688),(98,1058470170333364358),(99,132503030833198),(100,131957099790447),(101,1058466323519602882),(102,8892393622244492132519),(104,65893541236683935987458070),(105,8265123215508592926751),(106,72846082540418468168343583),(107,119310703411323),(108,990895284665163930),(109,67077793128495),(111,4612231017210057252889),(112,13557637265),(114,1053965471059804206),(115,8188207211),(117,8302030249098034561177),(120,131956496031856),(121,1393932703142758196232656447911020923403493410),(127,131949717831727),(131,8117553791813754781834),(133,8892344073855182651586),(136,72846045642420125663625249),(138,83572547919905),(139,36574249190844085387386905),(140,1013416580665778321),(141,1013430326775996573),(142,302093943761077187263253110816),(143,106115422879901),(145,1013431426891727042),(146,8892384609550498021533),(148,71032472013161297002889238),(149,14563565622),(150,35737886392352),(151,68009752117698541332332577),(157,15053092667080926117938),(158,128649974784033),(159,1053925882802413623),(162,85772108693537),(163,105563586494497),(164,704545),(166,85771571437601),(167,123158188490785),(168,999534),(169,1085481871218172046),(170,1085491218274787473),(171,123158188392481),(173,1085496714558021798),(174,8188182587),(176,8670834486043743100961),(177,878255259490320416),(178,7158142941151282643090),(179,124804368777350),(180,986404879647236241),(182,873793445264703622),(183,873797843311214726),(186,8265006116423945207841),(187,129205167038621),(188,105557143060510),(190,810744151738220686),(195,8670956112926066827421),(202,35738154827808),(205,1058448727105191982),(206,842269347316768798),(209,1917038),(211,30790016876566),(212,132506252230832),(213,14161445043),(214,35738154893344),(215,15033401433),(216,1523798),(217,1085491218275115153),(218,30790016974886),(219,102815948431406),(221,15101198478),(225,123158188228641),(226,123709890822174),(228,53332488683552),(229,66528238829624),(230,123708145262699),(232,1053962172861079694),(234,66528238960728),(241,53332488618016),(242,1085491219952844953),(244,130307833036989),(245,8892199937223676862494),(251,292764765326147615),(261,103908211359776),(263,4464621008333423632416),(265,1058470171944370350),(269,544999332425162777),(271,79172287078433),(272,842268248410013742),(279,123158188458017),(280,8302021228153206439969),(281,8892389092256384262289),(282,132502896591017),(284,16174620817),(286,7718420571),(289,562985691307573277),(291,1085496164802076817),(294,11745443975),(296,8855446028225354793016),(297,12081062034),(299,13557358734),(301,1053963823471001798),(302,1008911879848747072),(303,35738087587870),(307,68727597850734),(309,1008903635055484961),(311,544988887400505376),(313,6899870499268431454238),(315,15704997998),(325,1360510173052096424309208690512550123243143202),(327,1085491219214647472),(332,1785966),(333,901179),(334,128655343640686),(336,1008926169338945623),(338,376371555339248588359020560409),(339,11677851755),(351,1425454),(352,123617277192009961460531234),(353,1080992568060010586),(356,1085473625619013777),(358,131957099716662),(362,116561924391106),(364,67078330368097),(366,71031476294353117611524250),(367,98968060248187),(368,544971292731113504),(369,1013429226861772953),(370,292766964349403167),(372,995415927595483293),(373,986399382088925326),(374,1080993118353318063),(378,9731956782),(379,4612231017210728374301),(380,131954281152545),(384,4612231007314452414493),(389,32040223946949318993838090),(390,8043622688235273388188),(391,1917155),(394,98967590625448),(396,1080987068757049377),(400,132506252288153),(401,132506856464585),(402,391843957598109727),(404,986399382491603098),(407,1013424278791012509),(409,128658431328422),(420,132504104575133),(421,1013431426891710658),(423,1085491218274820249),(427,123709756252314),(428,129207717552333),(431,47152719195987749615919163),(432,8892389096106017382575),(438,869298093652418713),(439,14832738439),(440,1013430325702254749),(441,65893541236683935987458079),(442,1085466478256726191),(443,873803892571471905),(444,1058466321975689358),(445,1085473072976502815),(446,8264952087524081369121),(448,106115490013355),(449,1085491220019953817),(451,1080992560879165463),(453,1013424279059447961),(460,123709555228829),(461,594281949282553180728314306647),(463,102816485187731),(464,105563317993505),(469,132503030603822),(470,1008875042115076128),(472,1085496168627806416),(473,123709555286161),(474,132504641462417),(480,129207314210897),(482,120410080493714),(483,131957033337000),(485,8855423550362076708897),(486,1058470170803527726),(488,8302030249096490647585),(489,517944196267687955),(491,129207382008016),(492,66499000689541182218690584),(493,391843407506751519),(495,8043627195683057139855),(499,12483149854),(507,1080993118353334442),(509,1080987066341130273),(512,123709018407064),(515,549489738181656650),(516,549489738181656602),(517,72544183261971592489148503),(519,72542633276094541709180958),(520,16174833838),(521,131957099823215),(527,8892312533805926981663),(537,105565598990393),(544,121510666248348),(548,71032730812568866141888668),(549,8154023897061215051883),(570,1785957),(609,544999333096251417),(612,4612231017210728382493),(625,8855495607955443761286),(637,563016481593065532),(647,96768768483463),(664,391858252256043039),(681,12886147129),(716,129205905252491),(720,1008892088638775327),(723,1080944184179867760),(725,80273610948728),(730,123159932805150),(731,1053922586415644778),(735,1785979),(736,563003285842886688),(738,1053966022494257304),(742,562999986703556637),(766,123158188195873),(792,15101288653),(808,7158129430352400441490),(813,594277109557407122685283721238),(818,1008886590141939808),(821,391843957598208031),(823,1085495617328111758),(828,8043694750228364476572),(829,132504104698001),(837,131957100232815),(840,1058448728716075162),(846,132506923409602),(881,98967590600758),(934,102816485294234),(943,105563586428961),(945,1053922586415644795),(948,4280162600086766542898),(956,16175079640),(959,517946946456272922),(961,7158183480145401471146),(965,132504104689837),(976,123158187999289),(977,1917051),(979,1058448728581857446),(980,105561236906014),(984,4501523518525920698394),(992,131957099716638),(993,8634085138372831223839),(998,132506722246832),(1002,123159933321309),(1005,563016481593032760),(1006,13959807111),(1010,1085497268139286727),(1015,252231819058208790),(1022,83568857112606),(1024,7852679198),(1025,1053947873034969143),(1027,132506922918027),(1030,8043343429318543294494),(1031,132506721984657),(1033,8265127745504016564378),(1034,109407246106646),(1036,702623668639113244),(1040,129207314727054),(1043,12885368862),(1053,96218677321870),(1055,7489927596308710514775),(1058,132506252443864),(1059,129207314825370),(1061,72542633577879702846275728),(1064,986394433816969373),(1065,15101296785),(1072,4280162589091381600311),(1074,132506252296390),(1075,12953493680),(1078,15101173912),(1080,123709689503900),(1084,129207314809030),(1093,13959913611),(1095,1058449279075868826),(1099,128104917229738),(1104,106114684625049),(1110,106114214731921),(1112,106115490029721),(1113,1085496717913841799),(1118,106115020071065),(1123,869297544366366874),(1128,4612231017210325770269),(1131,864790096045736000),(1133,1085496168627699915),(1135,1008892086759727135),(1137,96768768688297),(1139,4612235521359776063517),(1142,102815746965650),(1146,132506856325321),(1153,96768768655505),(1161,103366643761299),(1164,66498447057536491931697290),(1166,13557424263),(1173,37783433386475137605541914),(1176,517963990832963606),(1177,4612235521359776063548),(1183,102816753819818),(1184,101716571013289),(1191,79172958330896),(1196,1008905284121591897),(1203,990912328639144093),(1205,129207314808974),(1207,12483256350),(1208,131957033410728),(1210,15033630809),(1213,869298643206905886),(1215,128104850071694),(1230,4243161012352741466143),(1232,8265123192969007661078),(1234,981870491076845706),(1237,4612203982418153299997),(1238,8375664084311025746090),(1239,131949516464240),(1244,8043465031458163974166),(1246,106114617516185),(1249,106114617524393),(1250,66195846802871445708161179),(1251,1008912432088178718),(1252,8389615646),(1254,4612231017211802509372),(1257,986394433817034909),(1264,83568790003794),(1266,1008905284121591904),(1267,8265010643115799937057),(1271,1523835),(1276,106115489980561),(1285,13959831687),(1288,129207382007955),(1290,129207314808967),(1292,58639802126322834567553158),(1294,562985691509096480),(1299,132506923409578),(1301,15101264017),(1302,85766269509660),(1326,4612231007314721300512),(1327,4243043903368260198426),(1332,981868291314892833),(1339,1085496168627544240),(1355,123155772473377),(1356,106115422855313),(1363,85769960824925),(1364,132506856202409),(1368,869297544768921628),(1376,123157785288762),(1380,8255373427),(1388,7158178969948368552070),(1389,119857236893723),(1394,864776896872423488),(1406,36876480663764342361284637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa003c13d0e2d 0x18438b40018002 0xea403481528037 0xee05586aa803b) (w 0xd0c037822b0f99 0x10d41a580cb0766 0x22cc4b5887907ae 0x31202dc3a50016)) (q (w 0x18618b8009001e 0x192a034c00112dd 0x2ac3254083816a 0x20e00080828127) (w 0x192c30483010361 0x2aa4115830512f6 0x20c00d87c1054e 0x1934320806902a2))) (q (q (w 0x9bc32540698002 0x190403485b50362 0x431940698002 0xd2445e81ea8107) (w 0xbdc26186090bda 0x27e326864b1002 0x192a050c3f50145 0x41f340a384ce)) (q (w 0x2a6054862a814f 0x2d61ad800b020d 0x6c2012c0eb0049 0xd7c04485ed0436) (w 0x1934400807f0c7e 0x192432586470c6a 0x48c05a40b78002 0x70415f40b586b6)))) (q (q (q (w 0x1b603682be818b 0x1ba067c18b057d 0x80415f406f83de 0x3b610282be81d7) (w 0xafa077c227057d 0x81c15f40f78456 0x41e0df82be81f7 0xafa087c223057d)) (q (w 0x62415f411383f6 0x48e11282be8243 0x1a2a093c1f9057d 0x20ec15f413983de) (w 0x50644b82be827b 0xafa0a9c66f057d 0x238c15f415f8f4e 0x5ee3c182be82d7))) (q (q (w 0xafa0c2c651057d 0x25fc15f41899282 0x6364d682be8317 0x84a0c8c9c5057d) (w 0x279c15f419383de 0x6c650c82be8343 0xafa0dcc9f9057d 0xed415f41bd8a1e)) (q (w 0x5f60be82be837f 0xafa0e0c449057d 0x1a4415f41c7911e 0x1ee03d82be839f) (w 0xafa0e9c9bd057d 0x240c15f41d786c2 0x76e11a82be83b3 0xafa0eec24d057d))))) (q (q (q (q (w 0x59415f419d833a 0x77e1ba82be82cb 0xafa021c043057d 0xbb415f40398072) (w 0x7ae16e82be83cf 0xafa038c071057d 0x1dc15f4047808e 0x56e0ad82be80ef)) (q (w 0xafa0f6cad9057d 0x21c15f41f38b32 0x7d613982be810f 0xafa0fcc377057d) (w 0x9ac15f41fb9386 0xfe0f7803e83fb 0xafa0f7c1ef0821 0x247415f401d803a))) (q (q (w 0x22e04582be83ff 0xafa100c247057d 0x2004430416982d2 0x193400c877e8407) (w 0x17b415980870c12 0x54410f80370372 0x18d4320864b0492 0x27bc00180690002)) (q (w 0x21e04686468033 0x191a0dcc4d305b1 0x6432581b9013e 0x19244b786410c6a) (w 0xc403440198002 0x99c39b40198032 0x2dc00c40698e72 0x27e05380010f82)))) (q (q (q (w 0x86c0e283210bd9 0x41d2802308c6 0x192c400809f0032 0x600086490002) (w 0x1b9204fc4c70199 0x29c00081cd00c2 0x18fa000c0830032 0x6632682b70042)) (q (w 0x18d4010c25f0c6d 0x29e07a830a8107 0x760ab83ab0039 0x2de000803d0c69) (w 0x192c32083ef081d 0x2dc2948023019b 0x15a05bc001007a 0x278202bc35b03fe))) (q (q (w 0xefc01180890ffa 0x3d601180570c7e 0x2d456d8a5f0c11 0xf431a863701ea) (w 0xf431d80b70002 0x26c50840b58002 0x6600c864a8137 0x19040a881610136)) (q (w 0x18dc31a80b5029e 0x2de000803d12de 0x52402b82030c7d 0xf431a80b703f2) (w 0x15e03080b50002 0x20e000803d0105 0xfbc05ac8010395 0x1ea432080210292)))))) (q (q (q (q (q (w 0x6fc20040218c96 0x2b205bc115076e 0x8412f80b7069e 0x401e86350c6e) (w 0x1af2010c06100ae 0x8436086af041e 0x23436940578002 0x15c01085290002)) (q (w 0x4b402c815c815b 0x15c01082890a52 0x36c39e4059815a 0x14a401080ad00b2) (w 0x23435e405780ae 0xd6c1e240598042 0x1c2c2348192815b 0x134c4d787690a02))) (q (q (w 0x27bc02c82490536 0x15e02b81490042 0x15c36080550e79 0x32c08540218042) (w 0x1b0a02ac35906b6 0x10cc35b8ac10176 0x3cc0f140578d82 0x9e000802680b3)) (q (w 0x55c0a780b10031 0x20c01080270c6e 0x1f6a00cc001007a 0x10cc3bc86c307d2) (w 0x8400c80010d82 0x193402a880c804f 0x6401381490492 0x401e80210106)))) (q (q (q (w 0x1640ca401980c2 0x6600c80028043 0xa72013c4d30479 0x47438b403d8032) (w 0x1344368405989a2 0x134418c40838da6 0x1043e040b1800e 0xf600c803d0002)) (q (w 0x54205dc13902a1 0xf400140b18162 0x32e0e686e4807b 0x36e2f0814b0c49) (w 0xa3a079c01904ed 0x1d7a07ac3b70756 0x10431b410b869e 0x402b41158002))) (q (q (w 0x19344138a1c80af 0x15c08a80010082 0x55c100814e80af 0xf400c8057007e) (w 0x15e001800101e6 0x45600080410c69 0x47600080410c99 0x474325807d0c6d)) (q (w 0x15c0008041022a 0x7e203ec003007a 0x32c31b80b7069e 0x15c0008041007a) (w 0x2de03e801901e6 0xcbc200811901b5 0x135436883a50352 0x32c191807d016e))))) (q (q (q (q (w 0xf400c800100ae 0x6ea00cc63301e6 0x10400c403d874a 0x236c1c640018002) (w 0x10621388e68033 0x15e3658ae504dd 0x4dc0ce407d8dae 0x214400040b7829a)) (q (w 0x2de05b800081b7 0x2079c24f0001 0xb4400041158596 0x31606280008233) (w 0x2082c1050001 0x40400041038206 0x3f607e80008203 0x208ec2cf0001))) (q (q (w 0xaa400040f981f2 0x4de1568000825b 0x20a5c2af0001 0xac4000414d8556) (w 0x5860db800082bb 0x2083c1070001 0x1e2c000419385a6 0x57e0af8000832b)) (q (w 0x20cec9130001 0x884000417b82f6 0x6e64b38000836f 0x20ddc93f0001) (w 0x271c00041bf8cf2 0x6360c68000839b 0x20c8c1910001 0x2a6400041ff8466)))) (q (q (q (w 0x80e55880008403 0x20d8c1b10001 0x7040004205861a 0x71e0e380008383) (w 0x20e7c1cf0001 0x2cc000407b80f6 0x81e46380008167 0x20c3c1870001)) (q (w 0xbc00041d783ae 0x8364768000805f 0x2107c3cd0001 0xf7c000421186e2) (w 0x85616480008427 0x2029c0530001 0x274c00041e783ce 0x7ae0f58000842f))) (q (q (w 0x2038c0710001 0x1d340004047808e 0x1de03b80008433 0x20f6c1ed0001) (w 0x46c00040d981b2 0x47e08f80008237 0x20fac1f50001 0x66c000421d873e)) (q (w 0x5de0bb80008337 0x5f2000c0af0001 0x2da057c1b7027a 0x3140d140b7821a) (w 0x235c17086e2827b 0x3be07780f70412 0x5f614982950629 0x6de07e80f902dd))))))) (q (q (q (q (q (q (w 0x22c2057c219015d 0x67c0754221822a 0x90c304419f834a 0x192c3d486370c9a) (w 0xc540e98144834b 0x22422e85c48447 0xe82024c0490732 0xd207ac0f50216)) (q (w 0x117c04a81bb0882 0x5544d28109040a 0xd61d2808905c6 0x1ee03d8193047d) (w 0x20a04ac1cf0345 0x32402c84d10036 0x8c3d18095059a 0x2dc015410b839e))) (q (q (w 0x70a0aac0e5042e 0x1c0aa85fd139a 0x140a682b30216 0xe6c0a8410b839e) (w 0x73c01187a301ca 0x20c02c806682ab 0xb3406483870586 0x8c3d18155012a)) (q (w 0xdb40d04067839e 0x39405b802b023a 0x42c03380b1039e 0xc52033c1cf0f46) (w 0x5f40e98303022a 0x134420980df0bfe 0x58404a82cd0192 0x19c07881cf0046)))) (q (q (q (w 0xa24105814c8163 0x25416680c90106 0x88a04ac1cf0162 0x5840a68207022a) (w 0x8440fc408b8116 0x2640b489188163 0x26621b811b0786 0x2640fa81351031)) (q (w 0x53431882b3011e 0x7e2047c0f1039e 0x22c04780498092 0x73c0838067012a) (w 0xd1c0c583c680cf 0xcd4036838f0926 0x19c0f6808b819e 0x20a033c1cf061e))) (q (q (w 0x19c001408f8182 0x25c4199406782ba 0xcd403687dd02e6 0x3140f68253019e) (w 0x1344002865a812b 0x16072801b0816 0x2284268813f0fdd 0xc54087800501e2)) (q (w 0x1f041c3809501e6 0x904011813d059a 0xc062816100ce 0xa242838250800b) (w 0x324041841300b2 0x8c3d1813d059a 0xb0409d4059818a 0x141c3338721035a))))) (q (q (q (q (w 0x20c20984d10512 0x3c409e82cd0192 0x3cc18a818f00b2 0x19c0b08241012a) (w 0x16606287a3000a 0x20e0ab81fd03b1 0xe82024c0b10091 0x124041409981ba)) (q (w 0x25407983150242 0x362024c0c502c2 0x17f40e182f90896 0x162003c007029e) (w 0xc00280670092 0x8340178010800b 0xbe00281fb0432 0x4aa024c2e504b9))) (q (q (w 0x38c02cc3e906e6 0x8fc0c6819f0092 0x12340af820903c2 0x8c0f382b3019a) (w 0x1ab4468869e8093 0x200402040838d2e 0xf6c31b863f0c9a 0xac075817f0106)) (q (w 0x106008807b03c2 0x1ee33580dd0aa5 0xcc03d80c10c6d 0x5c40c4819f03d6) (w 0x211c01180490082 0x1c412082df05ea 0x6ac0e382b30336 0x83404e80970432)))) (q (q (q (w 0x106017800500ce 0xacc0a8808f0599 0xbc0028047026e 0x1d7a020c0410f46) (w 0x83400882f50326 0xbc09b8219015e 0x262024c0050082 0x94c0918097013a)) (q (w 0x5cc0b58189033e 0x19c01780410092 0x14c002c003000a 0x54c1c7402f818a) (w 0x33c19a806d0926 0x1dc06080568083 0xacc53b848701da 0x1b2c57284fa8093))) (q (q (w 0x12202bc0c10db2 0xc3c0218315043a 0x1a82024c161018a 0x1aac35686110992) (w 0x1b63f2849280cf 0x13bc038c485071d 0xbac1aa81e900da 0x1b60628113024e)) (q (w 0xc5410e804900cd 0x584062830f0086 0x13d2024c0230566 0x1241d2863103d2) (w 0x1040f6802f00da 0x1b600280c5061e 0xcb402b899d0e1d 0x1240bc811303a2)))))) (q (q (q (q (q (w 0x10c18a821d00ce 0xc3c01182b302c2 0x1940f44049818a 0xe943e684f5090a) (w 0x744242801880cb 0x1241d280650226 0x7b4017814d00da 0x14062830f0082)) (q (w 0xc5402081ed01e6 0xc3c0b080050086 0x3d400e4019818a 0x14062801900a6) (w 0x7602b80668033 0x30c0ef809f02b5 0x140ed81cf0432 0x109c499402f8032))) (q (q (w 0x18fc32688010c12 0x640ae40438c6e 0x77c0a08a768093 0x1a7a02bc1370432) (w 0x122033c6ad075a 0xbc00c800500ae 0x24ac16140058006 0x6601581510826)) (q (w 0x22c0f680f90206 0x3143d1830f0046 0x7b2017c00501d2 0xc3c00281030082) (w 0xa82024c02f018a 0x19c05f80d10f62 0xec202bc0230faa 0x118c033c25b090a)))) (q (q (q (w 0x15c0d2406d874a 0x7b407c805300da 0x143d180e90082 0x12401780c5061e) (w 0xeac0de81ec8083 0x3d40a7815701f2 0x14017804100a6 0x83a017c003018a)) (q (w 0xd6c081810502ce 0x3e407e84e28083 0x59424783908093 0x4b40ce8213037e) (w 0x45400840578382 0x784084884b03f6 0x3ec07581f305ea 0x774020848d0916))) (q (q (w 0x104024805707ee 0x46017800503ba 0x1934024c9c902a1 0x16dc07385a680db) (w 0x41403bc7a303ba 0x4401780050206 0x3e407e807680f7 0x1407480230032)) (q (w 0x1ec00887a3005e 0x6c40b780ee8023 0x7740bb80f901fa 0xd443884008033) (w 0x76c1d280391116 0xbc0ee8041144e 0xacc0eb801d000a 0x11c020801900ae))))) (q (q (q (q (w 0xbc008800503ba 0x5bc0b680ee8033 0x77408181050322 0x14c032801c806b) (w 0x11c00c817b0566 0xbc0ee81b10022 0x16422f4039800a 0x10c00e83a500ce)) (q (w 0x7601187a30566 0x84c0df825701f5 0x31c07781b7003a 0x11c01a803901ee) (w 0xbc008800503ba 0x3d40ab40198032 0xd60eb8052803b 0x53c1d580f90309))) (q (q (w 0x4401a80f5003a 0xc01780050032 0x1a5c1f78372800b 0x6d2008c0230dae) (w 0xf4a00cc2450506 0x2842e0401d817a 0x7c40d3402f8846 0x234002403583ee)) (q (w 0x1061f981168073 0x10e1c183210389 0x2b24055807f0e3d 0x147438087a30b7e) (w 0x11c07f8004808f 0x101c05381e280a7 0x15e21183eb0812 0x1c6202cc04702a1)))) (q (q (q (w 0x19639e80ab00fe 0x173438c80890c4d 0x19438583bf005e 0x26bc01180410c02) (w 0x16426987250e7a 0x14c02380050946 0xbe02380050176 0x8c38f80ab1591)) (q (w 0x11e28e85bf00aa 0x2e43a2405382a2 0x8202cc6d9035e 0x2a9c16383ed07d6) (w 0x28b4338872d0252 0x1f401a82890f42 0x154028818700b2 0x8c05f800506b6))) (q (q (w 0x1e8401a402180a6 0x14c419c80570d96 0x11d402c82a1077e 0x1de401180bf01a2) (w 0x2fc01080d107d2 0x128c00280530046 0x1c7a010c02f008e 0x282a02cc1af0252)) (q (w 0x179c2d580658752 0x1774032866480cf 0x19600580670156 0x1410481f10051) (w 0x16ac1e081e28053 0x19e00580ab154e 0x1de122824b0099 0x1dc3f782830515)))))))) (q (q (q (q (q (q (w 0x13c0ac81830302 0x740cb804c809f 0x198c00c8017064a 0xe4c03a8073009e) (w 0x187c3328507142a 0xa4033871d0e26 0x204c081805900ca 0xd6c0058051030e)) (q (w 0x1a7402384a3000a 0xbc0118053017e 0x6bc49840178042 0xefc02b40198e22) (w 0x75200ec3ed0542 0x141c0e580630332 0x7449881c90e1e 0x22f40bb8958803b))) (q (q (w 0x17344ba861f0166 0x7438189a1077e 0x1400b84750032 0x14c05f80470946) (w 0x5e010802f0046 0x7638780410bf5 0x24c405483e90731 0x26e400e83bf0b9a)) (q (w 0x5c1d2805b0716 0xbc01180bf0d3a 0x40c00a40178042 0x25ac1bc83350752) (w 0x203a00ac00b1042 0x177200ec3a900e2 0x179c2ed801914ba 0xe941c585c68033)))) (q (q (q (w 0x179c4a780190436 0x17402f8015003a 0x1a7401180bf002e 0x5601780050042) (w 0x135436888030069 0x8c05f87a302a2 0x6a00bc005002a 0x45c39b40198096)) (q (w 0xfa40a884d507b2 0xc8c0f2834b108a 0x8c3d18019074a 0xbc00b8005002a) (w 0x663d180188037 0x1ce438489ab0c49 0x4943d1815109aa 0x8c00b801b0032))) (q (q (w 0x56002802f002a 0x1432384d30091 0x660438004802f 0x5e00a80170c99) (w 0x15431e80930c81 0x192a00dc017002a 0x18f4326864114ba 0x6e00a801b0c7e)) (q (w 0x192c10d80430bd9 0x5c31e801b1002 0x13540364017802a 0x1400a80170c8a) (w 0x1a9c28e8038802b 0x8a00bc0150d5a 0x1aaa00dc6a10076 0x1a8400d869f14ba))))) (q (q (q (q (w 0x2bf200dc0230d5a 0x2114308869f083a 0x147400d803300aa 0x6e09580230d5a) (w 0x5c00d804b0d49 0x5431986ad0a3a 0x14743264015800a 0x6e28e8150802f)) (q (w 0x219c54b820106f9 0x2a5c2d0823b115a 0x36c08e8380803b 0x2040884021842e) (w 0x7600e8215023e 0x8e08080e10651 0x6e41e1801f0059 0x55c00582e905aa))) (q (q (w 0x1a005c22f029e 0xbe42fe89cd0566 0x55c011835b0f86 0x540a781010386) (w 0x7e00a8231000f 0x1c00f810106ad 0x6e269801a800f 0x5400283cb11be)) (q (w 0x5404d80ac803f 0x8400f40298202 0x112c302401f800e 0x5140988853008a) (w 0x9403483cb0056 0x18c403581390042 0x1c002801f00fe 0x23418c4007802a)))) (q (q (q (w 0x1c2df8015000a 0x34c01383fa803f 0x9600382988043 0x87c30080a50405) (w 0xfc38c8177006e 0x84086802509a6 0x1c00a8005003e 0xfa451585e2803f)) (q (w 0x22401589310266 0x1c2c39e80df0c02 0x2fc01284d30e7e 0x524002801f0062) (w 0x2a003c007002a 0x8c014835511ea 0x53c003837b0752 0x12ac27a400b802a))) (q (q (w 0x4079814b00f2 0x7fc11c89e50232 0xea41c4838f01f2 0x40a180108003) (w 0xfc4038175102a 0x1401880bf0532 0x53c11783a91416 0x2c20f83bf06f6)) (q (w 0x600a8149000e 0xd0420f883f10c9 0x100406b841d086e 0x1de4231814710da) (w 0xdec1d4800101aa 0x600380150292 0xdbc110800d00dd 0x118c002812f028a)))))) (q (q (q (q (w 0xd3c4988a688017 0x8dc1f483d10016 0x1de40d98463017e 0xc40d483a5007a) (w 0x1c0008195003a 0x5c000c0150292 0x2d2003c0010032 0x52432583ef104e)) (q (w 0x2e0008641002a 0x17b2006c091028d 0xd3c326864b054a 0x18dc0058007001a) (w 0x2e00080150292 0x19ea006c01b0c99 0x191c051821f039a 0x10c3268641001a))) (q (q (w 0x1400a80010016 0x86c2f64005800e 0xc43258801000a 0xc00a81490002) (w 0x2001c0090003 0x3c00040058622 0x260098000800f 0x2005c3130001)) (q (w 0xc3b1800d80c2 0x3e0a880070012 0x3a008c1ef0001 0xc00885a709a6) (w 0xe42001c0070012 0xe22003c00b000a 0xbd2002c00b000a 0x12001c0070006)))) (q (w 0x58c36e40058726 0x400286e1010a 0x32c00040038006 0x78003001a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h79 h80 h95 h103 h115 h123 h125 h126 h128 h143
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1177 u95 95) u119 119),(R (R Z2273 u107 107) u124 124),Z3936⟩,⟨Z392,Z1395,(R u115 Z2623 115),(R Z4023 u107 107)⟩,⟨Z654,(R (R Z1654 u95 95) u128 128),(R (R Z2934 u59 59) u185 185),(R (R Z4123 u107 107) u126 126)⟩,⟨Z922,(R u103 Z1985 103),Z3505,Z922⟩⟩,⟨⟨(R u65 Z126 65),Z1212,Z2331,Z3953⟩,⟨(R u65 Z449 65),(R Z1471 u157 157),(R Z2699 u124 124),(R Z4041 u91 91)⟩,⟨Z716,(R u98 Z1735 98),(R u63 Z3127 63),Z4143⟩,⟨(R u82 Z1000 82),(R u103 Z2043 103),Z3661,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R Z2380 u126 126),(R Z3972 u79 79)⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),Z1513,Z2773,(R Z4063 u124 124)⟩,⟨Z786,(R u98 Z1827 98),(R u63 Z3234 63),(R (R Z4165 u121 121) u124 124)⟩,⟨Z1064,Z2089,Z3854,Z1064⟩⟩,⟨⟨Z329,(R u18 Z1299 18),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3998⟩,⟨(R Z614 u80 80),(R u63 Z1560 63),Z2878,Z4086⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R u63 Z3271 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),(R (R Z2191 u59 59) u171 171),Z3913,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R Z2299 u173 173),(R Z3940 u79 79)⟩,⟨(R Z403 u80 80),Z1401,(R u115 Z2630 115),Z4027⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1663 1) 34),Z2969,Z4128⟩,⟨(R u115 Z950 115),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3559,(R u115 Z950 115)⟩⟩,⟨⟨Z139,Z1216,Z2341,(R Z3958 u121 121)⟩,⟨(R Z484 u2 2),(R (R Z1495 u95 95) u125 125),Z2733,(R (R Z4047 u91 91) u121 121)⟩,⟨(R Z720 u80 80),(R u98 Z1740 98),(R u63 Z3137 63),(R Z4147 u121 121)⟩,⟨(R u82 Z1011 82),(R u103 Z2047 103),Z3756,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R u63 Z2392 63),(R (R Z3978 u79 79) u121 121)⟩,⟨(R Z588 u140 140),Z1525,(R Z2800 u126 126),Z4069⟩,⟨Z790,(R u98 Z1838 98),(R u63 Z3239 63),Z790⟩,⟨Z1072,(R u34 Z2122 34),Z3896,Z1072⟩⟩,⟨⟨(R u103 Z336 103),(R u82 Z1319 82),Z2488,Z4008⟩,⟨Z618,(R u63 Z1568 63),Z2897,(R Z4097 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),Z3317,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),Z2223,(R Z3917 u126 126),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1191,Z2320,(R Z3944 u91 91)⟩,⟨(R u1 Z426 1),Z1420,(R u123 (R u115 Z2640 115) 123),(R Z4032 u124 124)⟩,⟨Z675,(R u98 (R u65 Z1689 65) 98),Z3087,(R Z4132 u126 126)⟩,⟨(R u18 Z971 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3602,(R u18 Z971 18)⟩⟩,⟨⟨Z184,Z1223,Z2345,(R Z3963 u79 79)⟩,⟨Z498,(R (R Z1499 u95 95) u125 125),(R Z2749 u119 119),Z4052⟩,⟨Z778,(R u115 (R u103 Z1778 103) 115),Z3183,(R Z4152 u126 126)⟩,⟨Z1037,Z2054,Z3794,Z1037⟩⟩,⟨⟨Z262,(R (R Z1283 u91 91) u121 121),Z2435,(R Z3984 u91 91)⟩,⟨Z595,Z1532,(R u63 Z2808 63),Z4074⟩,⟨Z794,Z1852,(R u63 Z3246 63),Z794⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),(R Z3901 u91 91),(R u18 Z1082 18)⟩⟩,⟨⟨Z353,(R u82 Z1331 82),(R u34 (R u18 Z2557 18) 34),(R Z4013 u124 124)⟩,⟨Z630,(R u63 Z1573 63),(R (R Z2906 u119 119) u128 128),(R Z4114 u107 107)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3412,(R u82 Z906 82)⟩,⟨Z1136,Z2230,(R Z3923 u91 91),Z1136⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1202,(R (R Z2326 u111 111) u125 125),Z3948⟩,⟨(R u65 Z441 65),(R (R Z1444 u91 91) u124 124),Z2665,(R Z4036 u91 91)⟩,⟨Z704,(R u34 (R Z1729 u2 2) 34),(R (R Z3094 u59 59) u188 188),Z4137⟩,⟨(R u18 Z985 18),(R u103 Z2039 103),Z3637,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z200 1),Z1227,Z2362,(R Z3967 u79 79)⟩,⟨Z519,Z1507,Z2755,Z4058⟩,⟨Z782,(R u34 Z1801 34),(R Z3200 u190 190),(R Z4161 u126 126)⟩,⟨Z1053,Z2063,Z3823,Z1053⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1290 18),(R Z2459 u176 176),Z3992⟩,⟨Z607,(R Z1548 u126 126),Z2859,(R Z4078 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R u63 Z3267 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),(R Z3907 u107 107),(R u82 Z1103 82)⟩⟩,⟨⟨Z382,(R (R Z1364 u59 59) u155 155),(R u98 (R u82 Z2583 82) 98),Z4018⟩,⟨Z650,(R Z1630 u160 160),(R Z2911 u128 128),(R Z4119 u107 107)⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z3493,(R u82 Z912 82)⟩,⟨Z1156,Z2242,(R Z3929 u107 107),Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1179 u95 95) u119 119),Z2276,(R Z3937 u121 121)⟩,⟨Z395,Z1398,(R u115 Z2624 115),Z4024⟩,⟨Z663,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2935 u59 59) u185 185),Z4124⟩,⟨Z934,(R u103 Z1988 103),Z3525,Z934⟩⟩,⟨⟨(R u65 Z127 65),Z1213,Z2332,Z3954⟩,⟨(R u65 Z450 65),(R Z1473 u157 157),Z2700,(R Z4043 u91 91)⟩,⟨Z717,(R u98 Z1736 98),(R u63 Z3128 63),Z4144⟩,⟨(R u82 Z1007 82),(R u103 Z2044 103),Z3670,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R Z2381 u126 126),(R Z3974 u79 79)⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),Z1514,Z2776,(R Z4064 u126 126)⟩,⟨Z787,(R u98 Z1828 98),(R u63 Z3235 63),(R (R Z4166 u121 121) u126 126)⟩,⟨Z1065,Z2097,Z3866,Z1065⟩⟩,⟨⟨(R u103 Z330 103),(R u18 Z1303 18),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3999⟩,⟨Z615,(R u63 Z1562 63),(R Z2880 u184 184),Z4090⟩,⟨(R u82 (R u65 Z862 65) 82),Z1903,(R u63 Z3272 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z2193 u59 59) u171 171),Z3914,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1184,(R Z2300 u173 173),Z3941⟩,⟨(R Z404 u80 80),Z1403,(R u123 (R u115 Z2634 115) 123),Z4029⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1666 1) 34),Z2989,Z4129⟩,⟨(R u115 Z962 115),(R (R u103 Z2006 103) u111 111),Z3560,(R u115 Z962 115)⟩⟩,⟨⟨Z159,Z1217,Z2342,(R Z3959 u124 124)⟩,⟨Z486,(R (R Z1496 u95 95) u125 125),Z2736,(R (R Z4048 u91 91) u124 124)⟩,⟨(R Z721 u80 80),(R u98 (R Z1745 u66 66) 98),(R u63 Z3138 63),(R Z4148 u121 121)⟩,⟨Z1021,Z2051,Z3765,Z1021⟩⟩,⟨⟨Z244,Z1251,(R u63 Z2394 63),(R (R Z3979 u79 79) u124 124)⟩,⟨(R Z590 u140 140),Z1527,(R Z2801 u126 126),Z4070⟩,⟨Z791,(R u98 Z1839 98),(R u63 Z3240 63),Z791⟩,⟨Z1074,(R u34 Z2125 34),(R Z3897 u79 79),Z1074⟩⟩,⟨⟨(R u103 Z342 103),(R u82 Z1322 82),(R Z2511 u51 51),Z4010⟩,⟨Z621,(R u63 Z1569 63),Z2898,(R Z4098 u121 121)⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z3324,(R u82 Z901 82)⟩,⟨(R u82 Z1121 82),Z2224,Z3918,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1192,(R (R Z2323 u111 111) u125 125),Z3945⟩,⟨(R u65 Z434 65),Z1432,(R (R u115 Z2643 115) u119 119),(R Z4033 u126 126)⟩,⟨(R Z695 u142 142),(R u98 (R u65 Z1692 65) 98),Z3091,Z4133⟩,⟨(R u18 Z972 18),Z2011,Z3613,(R u18 Z972 18)⟩⟩,⟨⟨Z185,Z1224,Z2356,(R (R Z3964 u79 79) u91 91)⟩,⟨(R Z510 u66 66),Z1500,(R (R Z2750 u119 119) u125 125),(R Z4054 u107 107)⟩,⟨Z779,(R u103 Z1779 103),Z3196,Z4158⟩,⟨Z1038,Z2055,Z3799,Z1038⟩⟩,⟨⟨Z275,(R (R Z1285 u91 91) u121 121),Z2446,Z3986⟩,⟨Z599,Z1534,(R u63 Z2815 63),Z4075⟩,⟨Z795,(R Z1875 u39 39),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z795⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3902,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z377 u136 136),Z1337,(R u34 (R u18 Z2560 18) 34),(R Z4014 u124 124)⟩,⟨Z632,Z1606,(R (R Z2907 u119 119) u128 128),(R Z4115 u107 107)⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3488,(R u82 Z907 82)⟩,⟨Z1142,Z2233,Z3924,Z1142⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1205,(R (R Z2328 u111 111) u125 125),(R Z3950 u107 107)⟩,⟨(R u65 Z443 65),Z1447,(R Z2670 u51 51),(R Z4037 u91 91)⟩,⟨Z705,(R u98 Z1730 98),(R (R Z3096 u59 59) u188 188),(R Z4138 u121 121)⟩,⟨(R u82 Z997 82),(R u103 Z2040 103),Z3639,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1228,Z2364,(R Z3968 u79 79)⟩,⟨Z522,Z1508,Z2762,Z4060⟩,⟨Z783,(R u34 Z1810 34),(R Z3201 u190 190),(R Z4162 u121 121)⟩,⟨Z1057,Z2064,Z3825,Z1057⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1293 18),(R Z2460 u176 176),(R Z3995 u107 107)⟩,⟨Z611,(R Z1551 u126 126),Z2862,(R Z4081 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1892 103),(R u63 Z3268 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),(R u98 Z2158 98),Z3908,(R u82 Z1107 82)⟩⟩,⟨⟨Z383,(R (R Z1366 u59 59) u155 155),(R u98 (R u82 Z2586 82) 98),Z4019⟩,⟨Z651,(R Z1631 u160 160),Z2919,(R Z4120 u107 107)⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3495,(R u82 Z914 82)⟩,⟨Z1158,Z2262,Z3930,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1180 u95 95) u119 119),Z2283,(R Z3938 u124 124)⟩,⟨(R Z400 u80 80),Z1399,(R u123 (R u115 Z2628 115) 123),Z4025⟩,⟨Z664,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2938 u59 59) u185 185),Z4125⟩,⟨(R Z940 u51 51),(R u103 Z1991 103),Z3547,(R Z940 u51 51)⟩⟩,⟨⟨(R u65 Z128 65),Z1214,Z2333,Z3956⟩,⟨(R u65 Z452 65),Z1478,Z2704,(R Z4045 u91 91)⟩,⟨(R Z718 u80 80),(R u98 Z1737 98),(R u63 Z3135 63),Z4145⟩,⟨(R u82 Z1008 82),(R u103 Z2045 103),Z3697,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1239,(R u63 Z2385 63),(R Z3976 u79 79)⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1515,Z2782,Z4066⟩,⟨Z788,(R u98 Z1836 98),(R u63 Z3236 63),(R (R Z4167 u124 124) u126 126)⟩,⟨Z1069,(R (R Z2114 u107 107) u121 121),Z3868,Z1069⟩⟩,⟨⟨Z332,(R u18 Z1306 18),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4000⟩,⟨(R Z616 u80 80),(R u63 Z1563 63),(R Z2883 u184 184),Z4094⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R u63 Z3273 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R (R Z2195 u59 59) u171 171),(R Z3915 u121 121),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1187,(R Z2302 u173 173),Z3942⟩,⟨(R Z405 u80 80),Z1404,(R u123 (R u115 Z2635 115) 123),Z4030⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2990,(R Z4130 u121 121)⟩,⟨(R Z964 u91 91),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3582,(R Z964 u91 91)⟩⟩,⟨⟨Z172,Z1218,Z2343,(R Z3960 u126 126)⟩,⟨Z491,(R (R Z1497 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R (R Z4049 u91 91) u126 126)⟩,⟨Z722,Z1746,(R u63 Z3139 63),(R Z4149 u124 124)⟩,⟨Z1023,Z2052,Z3773,Z1023⟩⟩,⟨⟨Z249,Z1260,(R u63 Z2398 63),(R (R Z3980 u79 79) u126 126)⟩,⟨Z593,Z1528,(R Z2804 u126 126),Z4071⟩,⟨Z792,(R u98 Z1840 98),(R u63 Z3244 63),Z792⟩,⟨Z1075,(R u34 Z2126 34),Z3899,Z1075⟩⟩,⟨⟨(R u103 Z345 103),(R u82 Z1325 82),(R Z2539 u121 121),(R Z4011 u121 121)⟩,⟨Z622,(R u63 Z1571 63),Z2901,(R Z4100 u124 124)⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3327,(R u82 Z902 82)⟩,⟨Z1126,Z2228,(R Z3919 u79 79),Z1126⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1196,(R Z2324 u111 111),Z3946⟩,⟨(R u65 Z437 65),Z1437,Z2647,(R Z4034 u91 91)⟩,⟨Z702,(R u98 (R u65 Z1694 65) 98),(R (R Z3092 u59 59) u188 188),Z4134⟩,⟨(R u18 Z981 18),Z2025,Z3632,(R u18 Z981 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1225,Z2357,(R Z3965 u79 79)⟩,⟨Z512,Z1503,(R (R Z2752 u119 119) u125 125),Z4055⟩,⟨Z780,(R u115 (R u103 Z1791 103) 115),(R Z3198 u190 190),(R Z4159 u121 121)⟩,⟨Z1046,Z2056,Z3816,Z1046⟩⟩,⟨⟨Z287,(R (R Z1287 u91 91) u121 121),(R Z2456 u176 176),Z3987⟩,⟨Z601,Z1538,(R u63 Z2821 63),(R Z4076 u121 121)⟩,⟨Z796,(R u103 Z1880 103),(R u63 Z3265 63),Z796⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3903,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z378 u136 136),Z1349,(R u34 (R u18 Z2561 18) 34),(R Z4016 u126 126)⟩,⟨Z633,Z1617,(R (R Z2909 u119 119) u128 128),(R Z4116 u107 107)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3489,(R u82 Z909 82)⟩,⟨(R Z1153 u151 151),Z2235,Z3925,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1210,Z2329,Z3951⟩,⟨(R u65 Z446 65),(R Z1469 u157 157),(R u115 Z2679 115),(R (R Z4039 u91 91) u107 107)⟩,⟨Z714,(R u98 Z1731 98),(R u63 Z3125 63),(R Z4139 u124 124)⟩,⟨(R u82 Z998 82),(R u103 Z2041 103),Z3641,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1229,Z2368,(R (R Z3970 u79 79) u107 107)⟩,⟨Z524,Z1509,Z2767,Z4061⟩,⟨Z784,(R u34 Z1811 34),(R Z3203 u190 190),(R Z4163 u124 124)⟩,⟨Z1058,Z2067,Z3848,Z1058⟩⟩,⟨⟨Z300,(R u18 Z1296 18),Z2472,(R Z3996 u107 107)⟩,⟨(R Z612 u80 80),(R Z1552 u126 126),Z2869,(R Z4082 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1893 103),(R u63 Z3269 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),Z3909,(R u82 Z1108 82)⟩⟩,⟨⟨Z389,(R (R Z1367 u59 59) u155 155),(R u98 (R u82 Z2587 82) 98),Z4020⟩,⟨Z652,Z1643,Z2922,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),Z3496,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1161,Z2267,Z3931,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1181 u95 95) u119 119),(R Z2297 u173 173),(R Z3939 u126 126)⟩,⟨(R Z401 u80 80),Z1400,(R u123 (R u115 Z2629 115) 123),Z4026⟩,⟨(R Z665 u79 79),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2966,Z4126⟩,⟨Z949,(R u103 Z1997 103),Z3553,Z949⟩⟩,⟨⟨(R u65 Z129 65),Z1215,Z2339,Z3957⟩,⟨Z455,(R Z1494 u95 95),Z2732,(R Z4046 u91 91)⟩,⟨(R Z719 u80 80),(R u98 Z1739 98),(R u63 Z3136 63),Z4146⟩,⟨(R u82 Z1009 82),(R u103 Z2046 103),Z3704,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1247,(R u63 Z2388 63),(R Z3977 u79 79)⟩,⟨Z565,Z1516,Z2783,(R Z4068 u107 107)⟩,⟨Z789,(R u98 Z1837 98),(R u63 Z3238 63),Z789⟩,⟨Z1070,(R (R Z2116 u107 107) u121 121),Z3895,Z1070⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1316 82),(R (R Z2487 u80 80) u128 128),Z4007⟩,⟨(R Z617 u80 80),(R u63 Z1566 63),(R Z2884 u184 184),Z4096⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R u63 Z3274 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1119 82),(R (R Z2196 u59 59) u171 171),(R Z3916 u124 124),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1190,Z2307,Z3943⟩,⟨Z406,Z1413,(R u115 Z2636 115),(R Z4031 u121 121)⟩,⟨Z674,(R u34 (R u1 Z1669 1) 34),(R (R (R Z3012 u121 121) u124 124) u126 126),(R Z4131 u124 124)⟩,⟨Z970,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3585,Z970⟩⟩,⟨⟨Z175,Z1222,Z2344,(R Z3962 u79 79)⟩,⟨Z497,(R Z1498 u125 125),(R (R Z2748 u119 119) u125 125),Z4050⟩,⟨(R Z723 u80 80),(R (R Z1769 u39 39) u51 51),(R u63 Z3140 63),(R Z4150 u124 124)⟩,⟨Z1025,Z2053,Z3774,Z1025⟩⟩,⟨⟨Z261,Z1267,(R u63 Z2401 63),Z3982⟩,⟨Z594,Z1529,(R Z2805 u126 126),Z4072⟩,⟨Z793,Z1850,(R u63 Z3245 63),Z793⟩,⟨Z1076,(R u34 Z2128 34),Z3900,Z1076⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1328 82),(R u34 (R u18 Z2551 18) 34),(R Z4012 u121 121)⟩,⟨Z628,(R u63 Z1572 63),Z2904,(R Z4102 u126 126)⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z3328,(R u82 Z903 82)⟩,⟨Z1129,Z2229,Z3922,Z1129⟩⟩⟩,⟨⟨⟨Z88,Z1199,(R (R Z2325 u111 111) u125 125),Z3947⟩,⟨(R u65 Z440 65),(R (R Z1442 u91 91) u124 124),Z2664,(R Z4035 u91 91)⟩,⟨Z703,(R u98 (R u65 Z1695 65) 98),(R (R Z3093 u59 59) u188 188),Z4136⟩,⟨(R u18 Z984 18),Z2031,Z3633,(R u18 Z984 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1226,Z2359,(R Z3966 u79 79)⟩,⟨Z518,Z1504,Z2753,Z4056⟩,⟨Z781,(R u34 Z1800 34),(R Z3199 u190 190),(R Z4160 u124 124)⟩,⟨Z1051,Z2057,Z3820,Z1051⟩⟩,⟨⟨Z288,Z1288,(R Z2458 u176 176),Z3988⟩,⟨Z605,Z1540,(R (R Z2829 u39 39) u51 51),(R Z4077 u124 124)⟩,⟨Z797,(R u103 Z1881 103),(R u63 Z3266 63),Z797⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3905,(R u18 Z1094 18)⟩⟩,⟨⟨Z380,(R (R Z1363 u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),(R Z4017 u91 91)⟩,⟨Z634,(R Z1629 u160 160),(R (R Z2910 u119 119) u128 128),(R Z4117 u107 107)⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3491,(R u82 Z910 82)⟩,⟨(R Z1154 u151 151),Z2240,Z3927,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1211,Z2330,Z3952⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),(R u115 Z2680 115),(R Z4040 u91 91)⟩,⟨Z715,(R u98 Z1732 98),(R u63 Z3126 63),(R Z4140 u126 126)⟩,⟨(R u82 Z999 82),(R u103 Z2042 103),Z3642,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1234,Z2370,(R Z3971 u79 79)⟩,⟨Z531,Z1510,Z2768,(R Z4062 u121 121)⟩,⟨Z785,(R u98 Z1826 98),(R u63 Z3232 63),(R Z4164 u126 126)⟩,⟨Z1063,Z2076,Z3849,Z1063⟩⟩,⟨⟨Z308,(R u18 Z1297 18),(R (R Z2482 u111 111) u128 128),Z3997⟩,⟨(R Z613 u80 80),(R u63 Z1557 63),Z2871,Z4084⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1894 103),(R u63 Z3270 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),Z2183,Z3911,(R u82 Z1109 82)⟩⟩,⟨⟨Z391,Z1394,(R u123 (R u115 Z2622 115) 123),Z4021⟩,⟨Z653,(R (R Z1653 u80 80) u95 95),(R (R Z2933 u59 59) u185 185),(R (R Z4122 u107 107) u124 124)⟩,⟨Z917,Z1955,Z3500,Z917⟩,⟨Z1167,(R (R Z2270 u107 107) u124 124),Z3935,Z1167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
