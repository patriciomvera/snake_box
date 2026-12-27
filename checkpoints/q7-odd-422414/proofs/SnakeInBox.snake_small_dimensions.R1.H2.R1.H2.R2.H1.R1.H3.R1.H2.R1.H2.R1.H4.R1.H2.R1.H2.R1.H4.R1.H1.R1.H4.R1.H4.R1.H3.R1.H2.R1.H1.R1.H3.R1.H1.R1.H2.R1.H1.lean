import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 101717107974297) (lf 16242229475) (lf 17314168838)) (node (lf 14429905047) (lf 15638077641) (lf 16175177937) (lf 14429905047)) (node (lf 53328528744465) (lf 132505178546321) (lf 3285391) (lf 53328528744465)) (node (lf 8707709976289488486540) (lf 4501428942933745877066) (lf 117659958689846) (lf 8707709976289488486540))) (node (node (lf 96217938927759) (lf 103916399648939) (lf 1908841) (lf 96217938927759)) (node (lf 32437673631771) (lf 5436448843) (lf 1099011914909499570) (lf 32437673631771)) (node (lf 1482921) (lf 16309215443) (lf 3187075) (lf 1482921)) (node (lf 97318524526737) (lf 6510321749) (lf 133053390143546) (lf 97318524526737))) (node (node (lf 7674638256168252850312) (lf 103916332548268) (lf 4501501008774590709802) (lf 7674638256168252850312)) (node (lf 1286173) (lf 61028197556295) (lf 66527433523256) (lf 1286173)) (node (lf 11879653543) (lf 423386749323493398) (lf 117657945423896) (lf 11879653543)) (node (lf 133603213615283) (lf 1008927826794610844) (lf 131955220676686) (lf 133603213615283))) (node (node (lf 12147990677) (lf 56630687948871) (lf 130307833036972) (lf 12147990677)) (node (lf 88521357582479) (lf 62128917192783) (lf 67077994807388) (lf 88521357582479)) (node (lf 129205167038635) (lf 136903762043093) (lf 1294366) (lf 129205167038635)) (node (lf 279253966913945622) (lf 436900846807679008) (lf 128657893703776) (lf 279253966913945622)))) (node (node (node (lf 109962438312073) (lf 136901614297241) (lf 495453140528414790) (lf 109962438312073)) (node (lf 119307817394327) (lf 15638012041) (lf 16174948529) (lf 119307817394327)) (node (lf 123705863954589) (lf 1728595) (lf 3227941) (lf 123705863954589)) (node (lf 97318524510375) (lf 121510733439179) (lf 128655075131446) (lf 97318524510375))) (node (node (lf 95668115996815) (lf 103366643826858) (lf 136905372803303) (lf 95668115996815)) (node (lf 50031738740763) (lf 14027432139) (lf 136905641320661) (lf 50031738740763)) (node (lf 30239724216359) (lf 14564368595) (lf 102264245534736) (lf 30239724216359)) (node (lf 132503030849681) (lf 6510321693) (lf 1785946) (lf 132503030849681))) (node (node (lf 1466517) (lf 4228341815) (lf 129207851638955) (lf 1466517)) (node (lf 103914654638229) (lf 4058707078016750108686) (lf 16711884985) (lf 103914654638229)) (node (lf 12416589993) (lf 118761685926086) (lf 128653061865496) (lf 12416589993)) (node (lf 16308953267) (lf 6510338079) (lf 123159664394326) (lf 16308953267))) (node (node (lf 30238650343447) (lf 127008023109831) (lf 7584211023) (lf 30238650343447)) (node (lf 87971601760398) (lf 123709085573325) (lf 1007727) (lf 87971601760398)) (node (lf 128655344107691) (lf 123709622509721) (lf 123155906297886) (lf 128655344107691)) (node (lf 101717107957911) (lf 123709890896033) (lf 128658296356966) (lf 101717107957911)))) (node (node (node (lf 94568470151309) (lf 1116994424628740248) (lf 128108608643271) (lf 94568470151309)) (node (lf 119309428007049) (lf 120410416455883) (lf 63228563054643) (lf 119309428007049)) (node (lf 88521223381137) (lf 120410953392339) (lf 3244337) (lf 88521223381137)) (node (lf 792729753094504590) (lf 990912328639266970) (lf 1523770) (lf 792729753094504590))) (node (node (lf 1187857) (lf 1548349) (lf 136904835915945) (lf 1187857)) (node (lf 12550643867) (lf 14832771277) (lf 134706416484532) (lf 12550643867)) (node (lf 127005338443943) (lf 16443449557) (lf 128652524994576) (lf 127005338443943)) (node (lf 1080961228892078224) (lf 121510733455517) (lf 1966192) (lf 1080961228892078224))) (node (node (lf 1728663) (lf 4228309023) (lf 129758144315562) (lf 1728663)) (node (lf 6936696433977169445004) (lf 114363102478534) (lf 1007707) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 118211594469526) (lf 113260167282716) (lf 15637881001)) (node (lf 16443154611) (lf 6376054863) (lf 136353804124246) (lf 16443154611))) (node (node (lf 10671562903) (lf 1646665) (lf 7449960495) (lf 10671562903)) (node (lf 18144022470673) (lf 132505178595529) (lf 909375) (lf 18144022470673)) (node (lf 12684992683) (lf 123709622493337) (lf 136350046027806) (lf 12684992683)) (node (lf 101167352037526) (lf 15101272225) (lf 131957099724906) (lf 101167352037526)))) (node (node (node (lf 25840603766799) (lf 4501284810151336230954) (lf 127558852821190) (lf 25840603766799)) (node (lf 7969822186296669536392) (lf 119860593524939) (lf 549502383035138098) (lf 7969822186296669536392)) (node (lf 1008894837821505680) (lf 14698586323) (lf 3162443) (lf 1008894837821505680)) (node (lf 96218677297294) (lf 1810525) (lf 123157785346106) (lf 96218677297294))) (node (node (lf 114910844690577) (lf 4094124061) (lf 1925227) (lf 114910844690577)) (node (lf 14698143899) (lf 8707854109071898132620) (lf 66528305946681) (lf 14698143899)) (node (lf 126455515512999) (lf 9003002018649834406036) (lf 100065759117336) (lf 126455515512999)) (node (lf 102816619602099) (lf 1008927827197329612) (lf 119860592590926) (lf 102816619602099))) (node (node (lf 945853788618670228) (lf 1745097) (lf 132507057873101) (lf 945853788618670228)) (node (lf 8117414155484147122316) (lf 1712209) (lf 8255332411) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 53332287348761) (lf 131951865233436) (lf 58827026554891)) (node (lf 12685058197) (lf 53332555800657) (lf 131956025983066) (lf 12685058197))) (node (node (lf 118208171548823) (lf 14564270279) (lf 1974385) (lf 118208171548823)) (node (lf 53328528793617) (lf 132505178595473) (lf 2040033) (lf 53328528793617)) (node (lf 11879686285) (lf 9150562459341049888920) (lf 131953073193006) (lf 11879686285)) (node (lf 66524279136309) (lf 63229100089443) (lf 136355683172466) (lf 66524279136309))))) (node (node (node (node (lf 92919001391241) (lf 136901614297269) (lf 16242262243) (lf 92919001391241)) (node (lf 118209782210711) (lf 14027399305) (lf 16175177905) (lf 118209782210711)) (node (lf 10625756950164750401552) (lf 132506252353681) (lf 3350935) (lf 10625756950164750401552)) (node (lf 1433647) (lf 4501428942933745877018) (lf 119858981978166) (lf 1433647))) (node (node (lf 113810124972175) (lf 103916399583387) (lf 66528037642343) (lf 113810124972175)) (node (lf 50029859676187) (lf 6241755211) (lf 133605831098546) (lf 50029859676187)) (node (lf 1482925) (lf 16309248211) (lf 83572547584016) (lf 1482925)) (node (lf 132503030849709) (lf 53332555767837) (lf 136351925076026) (lf 132503030849709))) (node (node (lf 7674638256168252833928) (lf 103916332548252) (lf 130307900334283) (lf 7674638256168252833928)) (node (lf 121506840682651) (lf 4058707078566841499718) (lf 16712114393) (lf 121506840682651)) (node (lf 12416524455) (lf 423386199232135190) (lf 119856968712216) (lf 12416524455)) (node (lf 16308936883) (lf 6510338139) (lf 133054732320846) (lf 16308936883))) (node (node (lf 99516339658901) (lf 118211393167559) (lf 131957301805228) (lf 99516339658901)) (node (lf 720663361889681550) (lf 53331750412305) (lf 67077994807356) (lf 720663361889681550)) (node (lf 129205167055019) (lf 119311441764505) (lf 113260301500446) (lf 129205167055019)) (node (lf 279253966913847318) (lf 15101305049) (lf 131956428636256) (lf 279253966913847318)))) (node (node (node (lf 5033517067) (lf 136901614280857) (lf 495453140528414758) (lf 5033517067)) (node (lf 101715094462601) (lf 1663051) (lf 1085497268139327664) (lf 101715094462601)) (node (lf 88521357598865) (lf 63228026216531) (lf 3260709) (lf 88521357598865)) (node (lf 97318524510351) (lf 121510733373595) (lf 131953610063926) (lf 97318524510351))) (node (node (lf 113260302041231) (lf 103366643826842) (lf 132506789404873) (lf 113260302041231)) (node (lf 10671595675) (lf 14832738507) (lf 136905641320629) (lf 10671595675)) (node (lf 30239724199943) (lf 14832804051) (lf 1179664) (lf 30239724199943)) (node (lf 132503030833297) (lf 123709890978005) (lf 1835104) (lf 132503030833297))) (node (node (lf 1728661) (lf 4228341807) (lf 129758144512202) (lf 1728661)) (node (lf 121508719763613) (lf 114912858300559) (lf 1121530463204868280) (lf 121508719763613)) (node (lf 11879653513) (lf 972895731106496662) (lf 136349643374616) (lf 11879653513)) (node (lf 16308986035) (lf 6376087639) (lf 126458199326806) (lf 16308986035))) (node (node (lf 47830836387863) (lf 117661570236615) (lf 7584210991) (lf 47830836387863)) (node (lf 87421510402190) (lf 132505178595533) (lf 1007711) (lf 87421510402190)) (node (lf 128655344124075) (lf 136903762043081) (lf 126454441230366) (lf 128655344124075)) (node (lf 101717107859607) (lf 15101304993) (lf 131956831289446) (lf 101717107859607)))) (node (node (node (lf 112161729937549) (lf 1116994424628641944) (lf 128108608643239) (lf 112161729937549)) (node (lf 6789122479188201341064) (lf 129206509478091) (lf 549502933931933778) (lf 6789122479188201341064)) (node (lf 123705863938201) (lf 133605092925651) (lf 3277107) (lf 123705863938201)) (node (lf 96768768688294) (lf 120960977617050) (lf 113262180548666) (lf 96768768688294))) (node (node (lf 97316511015053) (lf 4094124085) (lf 128108608430249) (lf 97316511015053)) (node (lf 14698127515) (lf 15906513101) (lf 136355885252788) (lf 14698127515)) (node (lf 127005875314855) (lf 14564368533) (lf 131951059927056) (lf 127005875314855)) (node (lf 1466419) (lf 121510733389981) (lf 1982578) (lf 1466419))) (node (node (lf 1466523) (lf 4228243487) (lf 129207784521898) (lf 1466523)) (node (lf 8117288054694580748428) (lf 114363102478478) (lf 1007675) (lf 8117288054694580748428)) (node (lf 8560118009301034123400) (lf 1777753) (lf 119857237147676) (lf 8560118009301034123400)) (node (lf 12685090997) (lf 6376054815) (lf 123159932829786) (lf 12685090997))) (node (node (lf 12282175639) (lf 5436416071) (lf 7449927759) (lf 12282175639)) (node (lf 53328528793629) (lf 114912858284177) (lf 778303) (lf 53328528793629)) (node (lf 11611234445) (lf 123709622395033) (lf 1425454) (lf 11611234445)) (node (lf 100617260679318) (lf 15101206689) (lf 133056611369066) (lf 100617260679318)))) (node (node (node (lf 43432789811215) (lf 4501284810151336230938) (lf 127558852821158) (lf 43432789811215)) (node (lf 7969822190145161576584) (lf 128656686547147) (lf 134156727894226) (lf 7969822190145161576584)) (node (lf 1008894837687255184) (lf 16309199059) (lf 3162451) (lf 1008894837687255184)) (node (lf 1450033) (lf 6510321755) (lf 126456320278586) (lf 1450033))) (node (node (lf 7674566190327676371080) (lf 4094074909) (lf 61030211084331) (lf 7674566190327676371080)) (node (lf 120409073901723) (lf 1695823) (lf 66528238960728) (lf 120409073901723)) (node (lf 126456052383911) (lf 1761367) (lf 102264782405656) (lf 126456052383911)) (node (lf 12282405043) (lf 1008927827197329564) (lf 123159127523406) (lf 12282405043))) (node (node (lf 10537345173) (lf 1745101) (lf 132507057873069) (lf 10537345173)) (node (lf 8117414157133615890572) (lf 53331750412365) (lf 8255266907) (lf 8117414157133615890572)) (node (lf 10994736874783114616842) (lf 66526426882073) (lf 136349911810076) (lf 10994736874783114616842)) (node (lf 16443220149) (lf 436900847076180048) (lf 133055537627226) (lf 16443220149))) (node (node (lf 118209782161559) (lf 15638012103) (lf 508967238280806448) (lf 118209782161559)) (node (lf 18143888220177) (lf 123709085556881) (lf 1974497) (lf 18143888220177)) (node (lf 15906250925) (lf 9150593986187708924056) (lf 102266795671606) (lf 15906250925)) (node (lf 31339772715033) (lf 194621209395299) (lf 31339772715033) (lf 31339772715033))))) (node (node (node (node (lf 110511187435657) (lf 101717107875993) (lf 1892455) (lf 110511187435657)) (node (lf 1253401) (lf 15638143177) (lf 16175145169) (lf 1253401)) (node (lf 88521357631641) (lf 8265082710607389065360) (lf 3178785) (lf 88521357631641)) (node (lf 4058562945784431820814) (lf 4501428942933745811482) (lf 123157516910646) (lf 4058562945784431820814))) (node (node (lf 113811198713999) (lf 102816351084699) (lf 66527500755017) (lf 113811198713999)) (node (lf 50031738724379) (lf 7315497035) (lf 2007157) (lf 50031738724379)) (node (lf 12081004712) (lf 1744981) (lf 85771570872336) (lf 12081004712)) (node (lf 97318524493969) (lf 6510321741) (lf 1687630) (lf 97318524493969))) (node (node (lf 1237141) (lf 103916332482716) (lf 130307900334251) (lf 1237141)) (node (lf 121506572230797) (lf 4058707078566841499662) (lf 16712114361) (lf 121506572230797)) (node (lf 11342766217) (lf 119311441748167) (lf 123155503644696) (lf 11342766217)) (node (lf 12550856883) (lf 6510338135) (lf 136353267253326) (lf 12550856883))) (node (node (lf 954862087519273109) (lf 127007486189767) (lf 7584211051) (lf 954862087519273109)) (node (lf 87971601793174) (lf 62127843434513) (lf 67077994676284) (lf 87971601793174)) (node (lf 102266259734699) (lf 123709622509769) (lf 117658348077086) (lf 102266259734699)) (node (lf 279253416822489110) (lf 123709890961569) (lf 133055940280416) (lf 279253416822489110)))) (node (node (node (lf 95118293082253) (lf 136901614182553) (lf 495453140528185382) (lf 95118293082253)) (node (lf 119309428007061) (lf 58829979639883) (lf 1990771) (lf 119309428007061)) (node (lf 123705863954585) (lf 1522279351986061395) (lf 3326245) (lf 123705863954585)) (node (lf 97318524477583) (lf 120410684874907) (lf 133053121708086) (lf 97318524477583))) (node (node (lf 113261375783055) (lf 103366643761306) (lf 132506789404841) (lf 113261375783055)) (node (lf 102815008792731) (lf 15906480331) (lf 134706483601589) (lf 102815008792731)) (node (lf 56628540203047) (lf 16443416787) (lf 119856431841296) (lf 56628540203047)) (node (lf 132503030800529) (lf 123709890977997) (lf 1884262) (lf 132503030800529))) (node (node (lf 1269911) (lf 4228341791) (lf 129758144512170) (lf 1269911)) (node (lf 121508719730837) (lf 114912858267791) (lf 1007731) (lf 121508719730837)) (node (lf 15637815465) (lf 118761685926038) (lf 100066027552796) (lf 15637815465)) (node (lf 12416622771) (lf 6376087631) (lf 128657222615126) (lf 12416622771))) (node (node (lf 47832447000599) (lf 126457663258823) (lf 7449960551) (lf 47832447000599)) (node (lf 1318945) (lf 114912858316945) (lf 1007679) (lf 1318945)) (node (lf 3288703019) (lf 119311441666201) (lf 128653464518686) (lf 3288703019)) (node (lf 101167352135846) (lf 15101272273) (lf 133056342933606) (lf 101167352135846)))) (node (node (node (lf 112161730035853) (lf 1116994424494424216) (lf 128108608413863) (lf 112161730035853)) (node (lf 7969714099905612644488) (lf 129207314784459) (lf 549502933931933746) (lf 7969714099905612644488)) (node (lf 123705863938193) (lf 14430150867) (lf 3178821) (lf 123705863938193)) (node (lf 96768768688270) (lf 120960977551514) (lf 117660227125306) (lf 96768768688270))) (node (node (lf 97316511015049) (lf 33539064438813) (lf 1117020816129196200) (lf 97316511015049)) (node (lf 120409073885339) (lf 14027432077) (lf 2039929) (lf 120409073885339)) (node (lf 127005875364007) (lf 16443482325) (lf 136349106503696) (lf 127005875364007)) (node (lf 63225878470707) (lf 123709890928797) (lf 2031736) (lf 63225878470707))) (node (node (lf 1728667) (lf 178126521466952) (lf 1941613) (lf 1728667)) (node (lf 8117414157133615939732) (lf 114363102445710) (lf 8255332459) (lf 8117414157133615939732)) (node (lf 1400875) (lf 53332287348821) (lf 123155772080156) (lf 1400875)) (node (lf 12416622741) (lf 6375989279) (lf 126458467762266) (lf 12416622741))) (node (node (lf 14429659287) (lf 5973286983) (lf 7449927727) (lf 14429659287)) (node (lf 18144022437905) (lf 132506252353743) (lf 67077592039486) (lf 18144022437905)) (node (lf 15906218155) (lf 9150593986187843240136) (lf 126455514972206) (lf 15906218155)) (node (lf 1515577) (lf 1013430876934635680) (lf 136355146301546) (lf 1515577)))) (node (node (node (lf 43433863553039) (lf 4501284810151336165402) (lf 127558852591782) (lf 43433863553039)) (node (lf 7969822190145161560200) (lf 128657491853515) (lf 134156727894194) (lf 7969822190145161560200)) (node (lf 160532187676712) (lf 133605361377491) (lf 3162467) (lf 160532187676712)) (node (lf 62125695688721) (lf 53332555816989) (lf 128655343566906) (lf 62125695688721))) (node (node (lf 7674638247921714299016) (lf 103916399665309) (lf 4501501009324950700106) (lf 7674638247921714299016)) (node (lf 14698373275) (lf 61028331806795) (lf 66528238960696) (lf 14698373275)) (node (lf 126456052433063) (lf 423386749323591750) (lf 1245208) (lf 126456052433063)) (node (lf 133602945179827) (lf 1008927827197264028) (lf 126457662455886) (lf 133602945179827))) (node (node (lf 12147957909) (lf 14228750536) (lf 130307900154029) (lf 12147957909)) (node (lf 1302559) (lf 53331750412361) (lf 8255266875) (lf 1302559)) (node (lf 102816082665643) (lf 66526963769369) (lf 100066161770526) (lf 102816082665643)) (node (lf 9002857885867424759956) (lf 436900847076180000) (lf 136354072559706) (lf 9002857885867424759956))) (node (node (lf 12282224791) (lf 13490512009) (lf 508967238012370992) (lf 12282224791)) (node (lf 53328528777241) (lf 132505178579089) (lf 16644964576) (lf 53328528777241)) (node (lf 12684992653) (lf 1794139) (lf 1490998) (lf 12684992653)) (node (lf 66524279136297) (lf 133606435250403) (lf 66524279136297) (lf 66524279136297))))) (node (node (node (node (lf 109962438246537) (lf 136901614297257) (lf 61029942616163) (lf 109962438246537)) (node (lf 101715631349911) (lf 14564270217) (lf 16175145137) (lf 101715631349911)) (node (lf 88521357631633) (lf 8855446076609772716176) (lf 3178789) (lf 88521357631633)) (node (lf 4058562945234340462606) (lf 4501428942383386017818) (lf 126456051843126) (lf 4058562945234340462606))) (node (node (lf 113811198828687) (lf 846779546229620890) (lf 66527500754985) (lf 113811198828687)) (node (lf 50029859659787) (lf 6241787981) (lf 8121131123) (lf 50029859659787)) (node (lf 1368103) (lf 5973385299) (lf 86871082516496) (lf 1368103)) (node (lf 132503030849705) (lf 53332555702301) (lf 1753174) (lf 132503030849705))) (node (node (lf 1269909) (lf 103915929829532) (lf 130307900137643) (lf 1269909)) (node (lf 121508719730843) (lf 4058707078566841466894) (lf 16712016089) (lf 121508719730843)) (node (lf 15637749927) (lf 118211661586583) (lf 126454038577176) (lf 15637749927)) (node (lf 133603213631667) (lf 6510338127) (lf 119861129461846) (lf 133603213631667))) (node (node (lf 1237015) (lf 127008023060679) (lf 7584211047) (lf 1237015)) (node (lf 87971601793166) (lf 62128917192721) (lf 67077457805372) (lf 87971601793166)) (node (lf 128654538801323) (lf 136904298930391) (lf 119857371365406) (lf 128654538801323)) (node (lf 101717107957927) (lf 15101305041) (lf 136354475212896) (lf 101717107957927)))) (node (node (node (lf 112710479126669) (lf 1116994424628740264) (lf 495452590436827174) (lf 112710479126669)) (node (lf 119309428072601) (lf 12175328513094859710474) (lf 64329148555347) (lf 119309428072601)) (node (lf 123705863954577) (lf 1522279352254496851) (lf 3244331) (lf 123705863954577)) (node (lf 96218744414351) (lf 120960977617098) (lf 136351656640566) (lf 96218744414351))) (node (node (lf 113261375897743) (lf 102816283967642) (lf 136904835915977) (lf 113261375897743)) (node (lf 120407194837147) (lf 13758980237) (lf 136355885498548) (lf 120407194837147)) (node (lf 100617059377319) (lf 14832836821) (lf 123154966773776) (lf 100617059377319)) (node (lf 1080961229026328744) (lf 123709890977949) (lf 1917034) (lf 1080961229026328744))) (node (node (lf 1466519) (lf 4228309039) (lf 1062978719843958954) (lf 1466519)) (node (lf 121508719730829) (lf 113813078204559) (lf 1007723) (lf 121508719730829)) (node (lf 12416524425) (lf 118761685827734) (lf 1277980) (lf 12416524425)) (node (lf 12685058227) (lf 6376087583) (lf 133055269191766) (lf 12685058227))) (node (node (lf 47832447049751) (lf 126458200129735) (lf 7449960527) (lf 47832447049751)) (node (lf 18144022470681) (lf 123709085573321) (lf 909407) (lf 18144022470681)) (node (lf 11879686315) (lf 136903762043033) (lf 131951999451166) (lf 11879686315)) (node (lf 101167352135830) (lf 123709622460577) (lf 136354877866086) (lf 101167352135830)))) (node (node (node (lf 1171471) (lf 1531963) (lf 127008828350631) (lf 1171471)) (node (lf 7969822190145161576596) (lf 129207314800843) (lf 549502933931802674) (lf 7969822190145161576596)) (node (lf 123705863905425) (lf 133605361361107) (lf 3342661) (lf 123705863905425)) (node (lf 96768768655502) (lf 120410617757850) (lf 119859250413626) (lf 96768768655502))) (node (node (lf 114908697043081) (lf 4094124077) (lf 1117024664621220008) (lf 114908697043081)) (node (lf 12550660251) (lf 15906611405) (lf 66528306077785) (lf 12550660251)) (node (lf 100067236446375) (lf 14832803989) (lf 86871619387416) (lf 100067236446375)) (node (lf 1378164162030895155) (lf 123709890863261) (lf 117661569302606) (lf 1378164162030895155))) (node (node (lf 1728691) (lf 1679561) (lf 7584194667) (lf 1728691)) (node (lf 8117414157133615939724) (lf 113813011087502) (lf 8255332443) (lf 8117414157133615939724)) (node (lf 58827026571307) (lf 66526963769431) (lf 128653330300956) (lf 58827026571307)) (node (lf 16443187381) (lf 1843297) (lf 128657491050586) (lf 16443187381))) (node (node (lf 100615985504407) (lf 14027399367) (lf 7449731119) (lf 100615985504407)) (node (lf 53328528793625) (lf 123709085573265) (lf 2040049) (lf 53328528793625)) (node (lf 12685025453) (lf 8265118743802991411352) (lf 128654538260526) (lf 12685025453)) (node (lf 31339772813337) (lf 1859683) (lf 136355548954736) (lf 31339772813337)))) (node (node (node (lf 43433863667727) (lf 4501284809600976371738) (lf 127008761233574) (lf 43433863667727)) (node (lf 1269787) (lf 128657491869899) (lf 134156727763122) (lf 1269787)) (node (lf 1417385) (lf 14698602707) (lf 3252619) (lf 1417385)) (node (lf 11216124826914660876304) (lf 6241869853) (lf 131953878499386) (lf 11216124826914660876304))) (node (node (lf 7674638256168252850316) (lf 103916399599773) (lf 4501501009324950700074) (lf 7674638256168252850316)) (node (lf 981886983952629915) (lf 61028331806791) (lf 66528238829624) (lf 981886983952629915)) (node (lf 3825606697) (lf 423386749323591702) (lf 113259898847256) (lf 3825606697)) (node (lf 12550840499) (lf 995415378645057692) (lf 128656685744206) (lf 12550840499))) (node (node (lf 14295441557) (lf 1630279) (lf 131957302050988) (lf 14295441557)) (node (lf 88521357615247) (lf 62127843434569) (lf 8255135803) (lf 88521357615247)) (node (lf 129204361732267) (lf 123709622509781) (lf 102265185058846) (lf 129204361732267)) (node (lf 1499191) (lf 436900847076114464) (lf 126458870415456) (lf 1499191))) (node (node (lf 14429708439) (lf 14564335817) (lf 16175177961) (lf 14429708439)) (node (lf 53328528777233) (lf 123709085524113) (lf 3162371) (lf 53328528777233)) (node (lf 15906349229) (lf 67626206978131) (lf 113261912113206) (lf 15906349229)) (node (lf 66524279136281) (lf 15705358563) (lf 66524279136281) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca2fdc31d0691 0x16f22fec52b033a 0x9722ffc46708d2 0x9dc169460184fe) (w 0x11ac2ba460385ae 0x11d42bc45758bd6 0x103a2bac57508ce 0xd742a34605825a)) (q (w 0x1826026822a8c0f 0x182e01282ed05a5 0x181e2f786070bbd 0x1062306c09f0455) (w 0xdb412e460f87fa 0x184e21184ba8c23 0x13d230ac3c907c1 0xa5c1c7461789be))) (q (q (w 0x186e0a384368c33 0xb5430ec2a90c01 0xbb4179825c8c3f 0x188e0b181988c43) (w 0x39a312c1c703dd 0x13407346278156 0xd5c25f462981d2 0x18b605b822a8c57)) (q (w 0x7d425f462f8396 0x18ce21084ba8c63 0x158231ac24b0ae5 0x18e62be863784a2) (w 0x14f41a6807b00f2 0xd4c1ab835d0b4e 0x18f6191829c8c77 0x18fe232846d0bd5)))) (q (q (q (w 0xb5a320c0b90725 0x5440f6461f8c3e 0xf82321c133083a 0x43c074464586ae) (w 0x192604180ea8c8f 0x192e13d84150869 0xd3a326c1d70965 0x1032327c27704fe)) (q (w 0x108c26046518846 0x9b4175825c8ca7 0x8c4306465584ee 0x195e08985aa8c1b) (w 0x10a432cc1350835 0x16c42b9857d0b5a 0x1e407444298b6a 0x16942b085a7004e))) (q (q (w 0x9c073465b8ae6 0x197e1e483de8cbb 0x145a330c4d10b2d 0x198e28682550a06) (w 0xb42332c2ef04b9 0xeb4332466784d2 0x18461b186108ccb 0x19a62d583c50b4d)) (q (w 0x1694335c2e904b9 0x15841e985a68cdb 0x19c612685608cdf 0x163a339c13503e5) (w 0x19d62c2858106ae 0x144a33bc4cd09c9 0x6de28581b70a02 0x158a280c51504a9))))) (q (q (q (q (w 0x1692285c56f08d2 0x19e62d8851388d2 0x140e08e85030a19 0x143611680530451) (w 0x1c4072467b82ba 0x164433fc0b70cfb 0x1a0e18f834c8d03 0x15ca342c31f0b51)) (q (w 0x15f40138687849e 0x58c22846898b4a 0x1a3601380ea8d17 0x1132347c07f01c9) (w 0x2e4072469187fa 0x1a561e283de8d27 0xe0a34bc3fd0945 0x10b420e46998616))) (q (q (w 0x11942b6469b8262 0x4d420e469d8ade 0x1a8609a81988d3f 0x16c2351c4cd09e9) (w 0x13e427d85b50846 0x16a418585b28d4b 0x1aa623b85a48d4f 0x94c2b946ab8ae6)) (q (w 0x117422746ad8ac2 0xd32227c29302be 0x1ac61b186af862a 0x1ace23684670be1) (w 0x1cc35ac1c503dd 0x17c423885788d6f 0x11ac23285768af3 0x11c42f045778af2)))) (q (q (q (w 0x15541cf85d28af3 0x5c40bf84508d73 0x1af625384be8d77 0x84235fc06d03c5) (w 0x12fa108c2130242 0x6d410d421386b6 0x1b0e22b843e8d83 0x1b1608f8123041d)) (q (w 0x1b1e2c1812d0ba9 0x12fa364c3090925 0x115c27046cb86ba 0x1b3e0da84948d9b) (w 0x392368c1b30929 0xb6416a46d38156 0x7340e9822a8dab 0x1b6611c84e68daf))) (q (q (w 0x4283852109fd 0x60ab8159023a 0x19da0abc287000d 0x9dc13741598472) (w 0x13fe0ff86ca850f 0x125a283c45709cd 0xa1c16946db894e 0x5bc0b4428785ae)) (q (w 0x1b7e09381e28dbb 0xe4a370c3f90881 0x7fc25f46e38176 0x1b9e178825c8dcb) (w 0x1382374c12d030d 0x8e427246eb8732 0x652377c3a90ddb 0x12dc24946f182c6)))))) (q (q (q (q (q (w 0x1bce05c8396896f 0x1bd605e831f072d 0x61237bc05101c9 0x1a40f046f9825a) (w 0x2f41c946fb83fe 0x5c40bb81948dfb 0x1c060a081948dff 0x1c0e27784eb0881)) (q (w 0x145428dc5210a35 0x1c1625284be8a2b 0x199228cc5210a31 0xa5c1cb46658756) (w 0x1c2621084c08e0f 0x19bc385c0270ae5 0x1c3e25284bc8e1b 0xe3c388c0550729))) (q (q (w 0xe5c1f586f68e27 0x19a438ac0b9072a 0x169c1e585a90cde 0x1c342fe81848e2f) (w 0x13bc00b80270046 0xf442d2866f09e6 0x19a427d85b10b4e 0xfac028864089df)) (q (w 0x13bc05c80e701d6 0x16a43378669024e 0x16d238cc5a70796 0xccc032471b83fe) (w 0x972032c05903aa 0xd441a6826306be 0x16a4148831f0667 0x9b238ec561079e)))) (q (q (q (w 0x1c861a6871f84f2 0xc7c09a872386a2 0x3ac072810f005a 0x15842d480830172) (w 0x1c642d283d5079a 0xc7c16783508e4b 0x158404080b901d6 0xf1c1e485a90b4a)) (q (w 0x98c1a747278786 0x1541a8472986ca 0x1cae07480e5059e 0xd3c02a82cf0c91) (w 0x1c7439583f1069a 0x1c9c2d587250102 0xfac389471d8e32 0x11ea392c0b901ca))) (q (q (w 0x20c392447b88ae 0xf542b083c70b56 0x1c6438e83cd0b52 0xf961f2834c8e4b) (w 0xdf405c8685072d 0x392393c7190e3a 0x1cbe1a6872d87e2 0xf0c2d587190106)) (q (w 0x7ba398c7270b52 0x14c399c1390286 0xb4c04185a5004e 0xccc13482e90e62) (w 0x1c942d2871d06a2 0xf0c2d587190106 0x154398c7270b52 0x1cde13482d68e6b))))) (q (q (q (q (w 0x7bc0a186670271 0x9c18a80570cda 0x1ca4398873501d6 0x1c9c2d483c30b56) (w 0x169438e87190106 0xbbc33647278e4a 0xeb412e466d8b4a 0x1cd61d5838e8e63)) (q (w 0xccc39cc3ad071d 0x16a418f80810e77 0x15841e483cf0b56 0x1c7439285a50e4e) (w 0x8e42a7471d8e32 0x1c9e21184bc8e4b 0xd7c03f834d0e31 0x16a41e785610e32))) (q (q (w 0x1cf615d866d0e6a 0x158239fc32f04b9 0xf243a0c5a90de6 0x1cf43a1c5ab0786) (w 0x1d1601382d28e7b 0x16a439a873904b9 0xb442b08263079e 0x1d0c38e813d0e8a)) (q (w 0x1cd638c873d0cce 0x16941ea83cd0e81 0x1ca42d247358e6a 0x1d0613182d08e7b) (w 0x3a23a1c5a50cda 0xc5438c43f387e6 0xf3c2b047478e6a 0xc7c09e85a90e8a)))) (q (q (q (w 0x1c642d2866d0cce 0x1d1e3a387350e3a 0x1c4c05c83eb0d1d 0xf342d483d50ac2) (w 0x1a123a3c7190e8e 0x1d1c2d586858786 0x16aa39ac7190e6a 0xa4c1e187478666)) (q (w 0x2dc05c81690b52 0x65403f80eb00aa 0xd323a4c7350e32 0x1d361c9874b809a) (w 0xa4412e835f0756 0xf3c2d585a9063e 0x5043a485610792 0x98c09e813b023e))) (q (q (w 0x1cd438e871904d2 0xf961f283928e93 0x1fc3a7c0b901d5 0xf342b085a90ea3) (w 0x1c643a485a507aa 0x1d4e13c834c8e93 0x1c8618f82cf0e41 0xd7c12e82ab0c81)) (q (w 0xc7c3908267069a 0x15842d585a900fe 0x16941ea83c7079a 0x1cd438c8749059e) (w 0xd7c148825c8e43 0xf241ea85ab0b4a 0xd441a4807f0ac2 0x1c8439a8719063e))))))) (q (q (q (q (q (q (w 0xa4c20184188e93 0x51c190831504ba 0x9c03f813706a2 0xf341e785a50ac2) (w 0x1c8438e87490b52 0x1ca23aac7190e6a 0xa642d5856100fe 0x1c641be83c3079e)) (q (w 0x16aa3abc2570e6a 0x1fc1b285610792 0xc7c3acc3510692 0x1c643aa87570b52) (w 0x1d6438c47558e42 0x9c2b047578e42 0xc7c2d48299079e 0x1cd438c82570eae))) (q (q (w 0x1d5e38e8755027a 0xf3c3a4c7490b51 0x16941e687488eb3 0x1d5c3ac8561004e) (w 0x4f638e8755027a 0x19b418a835f0695 0xf0c2d285ab05aa 0x1fc3a785a9079a)) (q (w 0x1c7609e87210e32 0x15823a4c04d0725 0xb5238ec71d0eb2 0xf542d585a50cda) (w 0x1d3e09e87210792 0xd2a3aac64f05a9 0xf1c18f85ab06ca 0x1fc3aa85a50532)))) (q (q (q (w 0x95c12c874f0ac2 0x1c8439a87190e3a 0x48c0d8413d827a 0x1c6625386ec8697) (w 0xd7e1af836504b9 0x7d40ff81f10af9 0x1c8602a834c8e3b 0x16ac2b080e907e2)) (q (w 0xf2c1e183cf0b4e 0xf243a347358b52 0xa4405c85610cde 0xd3239ac735071a) (w 0x169c07483f1071a 0xf442b085ab0b52 0x16941ea83c7079a 0x107c2d6438d8e6a))) (q (q (w 0x1d1e07585608e6b 0x1d1a3a7c38d07aa 0xc7c19985ab0792 0x1d3c2d28291071a) (w 0x1d3c075866e8e9f 0xf3c3a3474f871a 0xe361c6874f0b52 0x1cd23a3c4a70925)) (q (w 0xd6c38e84030ca6 0x434320853d0c7a 0xa5c14880e507d6 0x19bc1e585a90172) (w 0xe34167813d0b4e 0x13ec2d884f90b6a 0xf3c39585608c7b 0xfc41af82910b52))))) (q (q (q (q (w 0xe34167863d069e 0x16ac34283508c7b 0xe34167863d0cd2 0x18f608f8214871b) (w 0xd7c395c2ab0725 0x158405c831f069a 0x16a41e385ab07aa 0x16941e885a7079a)) (q (w 0x1154270438d871a 0x1d3e1af834e8e6b 0x14f42da871d0d79 0xd3c1a9836906ce) (w 0xd4409e831d0b66 0xb4418c866c8eab 0x169c1e8838f0b4a 0xd423aac38d0eaa))) (q (q (w 0x1d563aa8669063e 0xc543abc66d05a1 0xf2c2d383c30b56 0x16a41e685a5071a) (w 0xf2c2d383510eaa 0x9723aac7550b52 0xd4432787598656 0x169416887550562)) (q (w 0xeb43a7464f871a 0xf1c1e685ab0b52 0x1d5a327c7550c9e 0xf2c2d285a90756) (w 0x193c2d3866907a2 0x1cf2327c38d0eaa 0x1cf62b0866f07aa 0x2e433780550e75)))) (q (q (q (w 0x1cc239dc5a9071a 0x2e42b0474f8756 0x16a439d85a507aa 0x1d5627c85b48e77) (w 0x97439e83eb01c9 0x1cec2d483ab075a 0xe342d4873b072a 0x16cc25384bc8e77)) (q (w 0xd3429e83210e3a 0x1a9409e83f1021a 0x130239ec4f90b6a 0xd4c1b4853d0e3a) (w 0x1a942da873d07ea 0xf3c2b0813d09f2 0xf342d286670b5a 0xe3439d83cb0b4e))) (q (q (w 0x1cf602a80e48e3b 0xf8c1f58757869a 0x169c1e785610e3a 0x164238ec73b0796) (w 0xb341f9473b8456 0xfce2d2871d0c9e 0xf343adc0b90b51 0xf342d4839507e6)) (q (w 0xcca1f9c38d07e6 0x169433682e90622 0x19bc1e783d50b52 0xfce38e83f30ac2) (w 0x16942b082cd01d1 0xeac2d483cd079e 0xfcc15883e904ba 0xfa6327871d04ee)))))) (q (q (q (q (q (w 0x158405c8685072d 0xf0c2d4838d0792 0xe361f486690b56 0xf241f4c07f0ac1) (w 0x1d0a1f9c38d0b56 0xaec13183490712 0xeb41af83ab04ba 0xfac07343f387e6)) (q (w 0x1a160da84968c9f 0xfcc2d283d507d1 0x1d241c643f3871a 0xfce1c6805107e6) (w 0xfcc2d483cf07d1 0x13e42d543e9871a 0x169c1e5875a87e7 0x139a38ec3e90cde))) (q (q (w 0x8ec000474389d6 0x107c1fb87430e06 0x4ac09684570b5a 0x16c4167870d0252) (w 0x153c27d864f09de 0x1c741c98399075e 0x16bc1458669027a 0x169403e857d052e)) (q (w 0x169c1e585a907a2 0x1441f4866f071a 0xfa438b4001871a 0x4dc20d40018002) (w 0x4ae177866a8253 0x4e209ec02705ad 0x1ccc0f9423b8286 0x1f4072805305df)))) (q (q (q (w 0xfa6382849e871b 0x7ca277c1db0965 0x108c23e4669838e 0x19be0e3822e8cd7) (w 0x1392331c6630239 0x9e41354703894a 0xeec12d83bc8e1b 0xef618e834c8777)) (q (w 0xe4c38bc3350935 0x43433f471d862e 0x1d2614b82d08e87 0x4723a9c75306a1) (w 0x13ac19f41b7836e 0x1d6e19884b289d7 0xe5a3aec39907b9 0x71c251472b8e56))) (q (q (w 0x1d8620b84008ebf 0x10723b1c1bb03dd 0xd323b2c28104ee 0xadc230476786ce) (w 0xe5c224822e8ed3 0xb84162476b8176 0x115c21e476d88d2 0x2221ec4cf08ca)) (q (w 0x1dc60a7876f84fa 0x9723b9c0a90709 0x11021b8c37306e2 0x76c1144373851a) (w 0xb8c1f0477583a2 0x108c1ae84c08eef 0x1dee08386288ef3 0x1df603583590681))))) (q (q (q (q (w 0xd423bfc0090085 0xe6c1c2478184d2 0x1c040cc478389a2 0x1e1623b84f48e03) (w 0x12723c3c10b01d1 0x1b41a04789838e 0x1e3603383408f17 0x6e00d82e30589)) (q (w 0xf723c7c06f0681 0x134427a4791873a 0x4cc216841a8f27 0x1e5e1cd83dc8f2b) (w 0x13823ccc1410271 0xea41ee479b8736 0x145e28b82548f3b 0xd323cfc4d309e9))) (q (q (w 0x108c20447a18102 0x1e96027834c8f47 0x86a3d3c39b07b5 0x1b923d4c239014a) (w 0xe7c1c246e586b6 0x1eb6029871c8f57 0xf723d7c26d0691 0x4e40f647b186a6)) (q (w 0x1ed603583408f67 0xcf23dbc0a90705 0x5240f847b984c2 0x1ef602881ee8f77) (w 0x10623dfc1330835 0x186c20f47c184d6 0x27c1c1461b8832 0x1f161cd83de8f87)))) (q (q (q (w 0xf723e3c20903e1 0xa5439c47c981e6 0x13441e784f48e73 0x128c0e884b28f97) (w 0x145412a41d18936 0x145626f877284ab 0x112a3b9c04f01c9 0x2dc07247cd8532)) (q (w 0x1f4614b86f28f9f 0x4a23e9c3ab0c31 0x1f5608f8129886e 0xb1a3ebc2690691) (w 0x51400447d984be 0x1f7619a84ee8fb7 0x1e0a358c0750d61 0x1a0431c47838786))) (q (q (w 0x1f8612481e48fbf 0x78237dc2510df5 0xf141a047e384a2 0x1f9e26883808fcb) (w 0x1df23f4c3c30f2d 0xf0c1c1477d8792 0x1e2e1ac878a8fd7 0x147208ec5090239)) (q (w 0x147c08e45098a42 0x14760a3864a823b 0x145228fc3c70ed9 0xf4c3c74515879e) (w 0x192e02a822a8a43 0x198a3b6c4db09e9 0xbba212c425084e 0x5c40b3442780a2)))))))) (q (q (q (q (q (q (q (w 0x154331c22f0456 0x139430683828f1f 0x1fb614683868c1b 0x1c5a3f7c0570939) (w 0xcb425147178656 0x1bc3f147f1893a 0x10f6146843c8fc7 0x127a3b6c46f0ed9)) (q (w 0x1f40f747f38612 0xc841a847f58392 0x1fe6134807f0fef 0x1f9a3fdc4d70d31) (w 0x2941c147fd851a 0xd6c035833e8fff 0x200e03e80e49003 0x114c402c17508c5))) (q (q (w 0x202626b84f4900f 0x1ee2405c46909e9 0x1c04c47b98616 0x11bc14682c2901b) (w 0x5661cf8158901f 0xd3221dc43b09c5 0xe7c1c148118612 0x15c21348138146)) (q (w 0x205626b8380884f 0x35e06d804701ad 0xd32186c2550619 0x1441a4481780f2) (w 0x10ac20c4819869e 0xfdc24a481b84ce 0x207e1338418903b 0x20861a6805703dd)))) (q (q (q (w 0xd3a411c3fd1035 0x8040f7482580f2 0x20a61fe81d0904f 0xb0a415c3fd0895) (w 0xcf2151c2a70546 0x2cc1c942a7861e 0x116414a844a8587 0x1d3618e874c905b)) (q (w 0x106a0a9c00302a5 0xf8213dc41f04f6 0xaac3e6482f85c2 0x1bf2418c3fd1056) (w 0x72c1174833863e 0x16241bc449106b 0x14c0f7483980b6 0x1e3e02b878e9077))) (q (q (w 0x114c225816108c5 0x20fe1338818907b 0x272420c1c703d9 0xb12421c09b008a) (w 0xea41ef4845851a 0xecc1d8825c908f 0x114c15b88049093 0x143c0ad48058896)) (q (w 0xb841ef415b823a 0x212e1a983e08a1f 0x3ac1a780170fb1 0x1876194861c909b) (w 0x972427c4590895 0x1062428c36b06c2 0x10bc40f4853885e 0xcbc1588600885f))))) (q (q (q (q (w 0x207e0e281f28c03 0x128a42ac1db0961 0x21660e488578646 0x8aa42dc2b104b9) (w 0x1340f7485d838e 0x12ac0e0849e90bf 0x20de41b84a290c3 0x1eca3f7c7ef0935)) (q (w 0xff421747b3838e 0x8c08380e6885f 0x2196402871290c7 0xcf2433c2690831) (w 0xca430c48698616 0x21b6148871290d7 0x592357c07f0d5d 0x1464147486f82ea))) (q (q (w 0xcb430c428f8a02 0x9a440c432d866a 0x21c614b88648a33 0xe52439c1db0455) (w 0x98c40c48759092 0x21ae197886a9033 0x213a43bc26505a1 0x1ac412e484f8526)) (q (w 0xa5c388861890f3 0x21ee04087808e23 0x19da02fc05f00b1 0xa2c1694677894e) (w 0x21fe155873e90fb 0x1e82440c323072d 0x12a424d47a18642 0xc8c05e83968953)))) (q (q (q (w 0x221614982d09107 0x1d02373c2eb0dcd 0xc841a6474185e2 0x1f9e14587e6910f) (w 0xdd2444c29d0ccd 0x1d62445c25704b6 0x6cc24c47598556 0x1b5612f86d4911b)) (q (w 0xe4a447c4a70975 0x224e05988918646 0x1e023ebc0510fad 0x186a44ac055009a) (w 0x214a30dc419050a 0xacc12e485384ca 0x2266185833e912f 0x8aa412c6111049))) (q (q (w 0x2276058889b8396 0x205244fc2630691 0xea427248158616 0x228e1fb840a9143) (w 0x10da452c02301d1 0x118a453c285029a 0xf72454c4b30246 0x1dac25148ab878a)) (q (w 0x22be055867c915b 0xda41a748b1820a 0x22d60b188349167 0xc7c1a882cf072d) (w 0xf1c425834c916f 0x22e60b1822e9097 0x22aa45dc3fd08a5 0x119423d48ab86b2)))))) (q (q (q (q (q (w 0x22f6112849e88f7 0x22fe1ac83c507c1 0x141a460c4d30af5 0x11842454507899e) (w 0xedc1da825c9187 0x182e149860a876b 0x231611681cf045d 0x231e19883290935)) (q (w 0x8b2464c1a90329 0xff446348cb82c6 0x233e0d18194919b 0x234605c807101d5) (w 0x234e380813b0331 0x228246ac48d0ec1 0x1cc246bc239094a 0x1b740cc4731865e))) (q (q (w 0x74c04946dd832e 0x236e0d4819691b3 0xb5246ec1310835 0xaa414e48df804e) (w 0x1134156829891c3 0x13d2472c45311c7 0x52c3b748e78496 0x4ea3b7c03b007e)) (q (w 0xff440348e9828e 0x72c42b48079056 0x704255849c90af 0x23b6098819291d7) (w 0x34c06a817d0025 0x23c6146838491df 0xe4a479c26504b9 0x61247ac25d065e)))) (q (q (q (w 0xbc416848f7824e 0x1b7e36f841e85e3 0x1fc2384c3530e11 0xc12463c8c70f4a) (w 0x73c12348f98552 0x8aa47ec17711f7 0x240607588ff809e 0xe5c1ca832b10b5)) (q (w 0xb52481c27710b7 0x241609e88e191c2 0x46a483c3f9081d 0x18741a749098412) (w 0x1fc349461d85aa 0x242e18e84a28d27 0xd34395827911e9 0x1cac47a490d86a2))) (q (q (w 0x243e09a81f091eb 0x792488c07d01d5 0x23c08d4913824e 0x107c0a38136922b) (w 0x1fc07449178832 0x114c437844a9233 0x246e134841e90df 0x240e16b890305a5)) (q (w 0x245a48ec26704b9 0xfdc207491f84d2 0xac418349218946 0x249603f80ea9247) (w 0x9a439b861d0f01 0xca41a2861e8c3b 0x1cde096840c8c3f 0x118a0c2c01d0309))))) (q (q (q (q (w 0x99c47a492782fe 0x18ca47ac351069a 0xc7c47a492986a6 0xc54197834c9257) (w 0x2e402880ea925b 0x21f616c887c925f 0x7c4498c04f03d9 0x24d61ad86bc9267)) (q (w 0x3a249bc051093d 0x134074493980e2 0x24f602380e49277 0x9ba21fc3f9087d) (w 0xfe424a493f84f2 0x113415684529283 0x7400f85269287 0x251e13082c6928b))) (q (q (w 0x15f24a4c2e508f9 0x1fa42d446878d0e 0x158407c852a9297 0x116c226494d8b56) (w 0x1134493822c929f 0x7c2b049279286 0x2e433e49518b4a 0x56625381588cfb)) (q (w 0x1faa4a9c4f307bd 0xc2c24b49558616 0x11ee172847a892f 0xfea4abc39f0a0d) (w 0x57409243fb8a12 0x19c433d85908a13 0x80410281250d5a 0x18ec3e449598c72)))) (q (q (q (w 0x13ec2d485ab073e 0x1c9c2d880bd00aa 0x16b42da84f3094e 0x12743f8864c8c77) (w 0x18ec4adc5b30f93 0x8bc0fa843907fe 0x127c1cf87028c77 0x100405e80550b52)) (q (w 0x8bc31d85af089a 0x64c276813503ce 0x5dc11f817f0a9e 0x142409289590462) (w 0x82410285610b22 0x19c435686390402 0x1c0e0c985728c77 0x1dc33485910496))) (q (q (w 0xfe436881f292b3 0x13b44ac85b3094e 0x5c403b85b50b5a 0x19da368c12502ee) (w 0x8fc4acc54f0752 0x414369495d8462 0x13ec2d5895d0486 0x16b425387270b62)) (q (w 0x1f242d981250b6a 0x81403b86d103ce 0x10e41ff863b03ea 0x41434046d183a6) (w 0x15f43628249048e 0x1b460e9863b0da2 0x5dc369c13b0325 0x834343812502e2))))))) (q (q (q (q (q (q (w 0x1b460e986d10412 0x1a24295847b0b61 0x6640cd81a10346 0x1a1c09285090326) (w 0x11ee2be82490b22 0x3b408288470a9d 0x1d0c2d582e30d02 0x65c01086890a56)) (q (w 0x1644343863b09e6 0x1c9e0a4857d0492 0x1c4423c0b701d5 0x11ec0e6862c92bb) (w 0x15f412485910e4e 0x16aa23dc6d10c76 0x129c4a0462d89f6 0x13b40d981c90b66))) (q (q (w 0x11ec10485b50b5a 0x11ec31d807703e6 0x1c9e0ac85b288f7 0x3a24a0c2e307bd) (w 0x1f224afc817011e 0x129c2d984b503ce 0x83c0e687c892c3 0xffc25385b312c2)) (q (w 0x12d423d81430872 0x11ec0a1813a92c3 0x13c4130840e92c7 0x124e2768492881f) (w 0xc241a8871f102d 0xfe420785a70926 0x256c15d81270b5a 0x79c31d8077096a)))) (q (q (q (w 0xffc4b0847b12c6 0x18ac2d3440f8872 0x43404785ab102e 0x4e2249c63b03ea) (w 0x2596074871f804e 0xe7c38f87c301d5 0x414249854f0612 0x13b420785a512ca)) (q (w 0x50c31d807709e6 0x103e4b0847b12c6 0x16442a786ef0b55 0x19f41138105021a) (w 0x234409c818f0172 0x258c0f3840f0b52 0x1b4431d84ed12c2 0x4ea09cc47b0286))) (q (q (w 0x50c09c85b50412 0x74c39d413988f6 0x83c124840f839a 0x5c4115447b8afa) (w 0x15cc1258591045e 0x8040f38135024a 0x83a23dc14308f6 0x124e0a181cd03ce)) (q (w 0x1b462be82490fbd 0x15cc05b824b0b21 0x2dc2c846ef826a 0x1bbc2be82490e77) (w 0xea44a086888ddf 0x153c29585ab01d6 0x414085810d010e 0x1bbc27986d101da))))) (q (q (q (q (w 0x2112368c63b0272 0x1f0e27984f105c6 0x1bbc368820908f5 0x164209cc1390c76) (w 0x15cc0f9824b038a 0x11ee2d28689004e 0x1b74368c6350b21 0x10e423d80eb016e)) (q (w 0x14ac2d583a91282 0x42c08680870a9e 0x18ec27980ed020a 0x9ec13540878272) (w 0x18ec04387ce88f7 0x21163e185a88fbf 0x200a3efc7df0b21 0x15f44b0c1f300a6))) (q (q (w 0x4e404387df0492 0x21e31d80710c76 0x4e60f380b7045d 0x16aa0f3c39f0ced) (w 0x13b4072810d1142 0x8b411f854f0462 0x19a42d984a7016e 0x18ec09c82090b6a)) (q (w 0x49404385af02c2 0x164434382050402 0x19f209cc5730496 0xe7c2d585a9021a) (w 0xff420f424b8752 0x16ac12589408cfb 0x3b4082810d0a9e 0x9c2d284f301ca)))) (q (q (q (w 0x4e431d80210a56 0x16b413085a68497 0x258e1fe841a8fbf 0x92e31d824b01d5) (w 0x49412482010af9 0x57c0a489658b22 0x259e0cc819702c6 0x16c422684231145)) (q (w 0x80409281a302f6 0x49c04385af09e2 0x92c37785ad0286 0x228e09c81890c76) (w 0x9240e982290b21 0x624451857d041e 0x124c2da81430272 0x58c0af89648927))) (q (q (w 0x16a43d5854e9147 0x114405d80ad0516 0x494124817b0b22 0x124c104820b0afa) (w 0x92c04f84f309da 0x50c45181950c76 0x4e404385af12ce 0x9844908726810f)) (q (w 0x13c420287230b4e 0x15f40f981270b4a 0x1bbc2d644938492 0x8242da81f30926) (w 0x153c2d482490afa 0x2ac02a80b90d02 0x21c01380df00a6 0x1c431d81390496)))))) (q (q (q (q (q (w 0x74c11440878c76 0x5240a181928273 0x124e27689548497 0xe5c39580270535) (w 0x6640af86dc8c77 0x8bc0b0878e8e4f 0x57437f822c8f57 0x4e60e681389147)) (q (w 0x3a2490c0b70b31 0x1dc4af4965821a 0x124e1ce849292bf 0x1dfc3e682a910dd) (w 0x5d444a8417005a 0x5ac177817302de 0x2e406f818f02ca 0xd3413c805303e6))) (q (q (w 0x5ae041805506a2 0x7cc4b3c6ef05dd 0x8524b4c08300a6 0x50c4b5c11b06ce) (w 0x48c04181f301d2 0x854176885092db 0x48c0b9896d007a 0x9b40c487710286)) (q (w 0x9e404181f3026a 0xbe43bc85b092db 0x21442d5803d0b6a 0x43c29e85ad002a) (w 0xa4c3a247798c16 0xd3408d833307de 0x25b40b487790106 0x25a409a818904da)))) (q (q (q (w 0xd3413c80ab03ea 0x3a402a83510ee2 0x14c0f9814302d6 0x24520b5c083010e) (w 0x6261a681a907e2 0x16d40c486530b61 0x7d42d681250406 0xd341a981430156)) (q (w 0x14c0f9813500aa 0x25aa0c4c08301d2 0x6540c481230342 0x7cc0a180ab010e) (w 0x5ac02a834d00a6 0x7cc4b3808301d2 0xb20b5c08300a6 0x1c7a0c4c723026a))) (q (q (w 0x1bbc39143338f02 0x7cc0a1816b0666 0x5ae041805300aa 0xb1a1f7c6a50819) (w 0x13cc3bb440d85ca 0x13c4171884c8e3f 0x16942d5808309e6 0x192401380210a56)) (q (w 0x1dde010852a8ee3 0x16923bcc16b0c92 0x3941a980ed0e3e 0x16ac32480270106) (w 0x1dc60b587710ef2 0x1d523bcc0830e59 0xc7c2d985a902b2 0x153c3bc834d0f42))))) (q (q (q (q (w 0x3942c887710212 0x5ae368808302d6 0x16443aac2490af9 0xd341a9871e8ee3) (w 0x2136055868e8ef3 0x246248ac3210e45 0x5ac3b849198042 0x1a3e05b868e92cf)) (q (w 0x1941a6496992ce 0x1e46279879080cb 0xa6e1cb872b0535 0x2dc03f877701d5) (w 0x18ec3a8477792ce 0x18ee0b180bb063e 0x8424a9c2e312a5 0x1940e2834d0992))) (q (q (w 0x13264b3807f010e 0x57436b82470455 0x2dc4b384c900ae 0x211434444c992ce) (w 0x207c2d780170b56 0x2b449280e1031e 0x58c3bb84c90212 0x259c34789670c76)) (q (w 0x1fae1cd87ea81c3 0x1de634487790b55 0x1de24b5c189103d 0xd344b5821106ce) (w 0x25a407687770062 0x259c05b80eb004e 0x8ba108c08700fe 0x2dc108877780ae)))) (q (q (q (w 0x19da070c96701c2 0x41c0c442118736 0x19407581430666 0x2dc34781c5103e) (w 0x1b5c09240658106 0x1a1c0e287ab0313 0x20c05b881f0286 0x259c070868700ca)) (q (w 0xea42a94065810e 0x129c2e140e18736 0x154e07083dc8667 0x14f223ec4f108f9) (w 0x1f123bcc6390cfe 0x58c47247ab85ce 0x259e0b1845291cb 0x16a23f9c4a50fe5))) (q (q (w 0xd643f249698736 0x25b605b80e692d7 0xfd41bcc4f906f1 0x16ac12b825b056a) (w 0xe644b480d311de 0x95c12d837892df 0x16ca1bcc8ef07ea 0x1f7433b8971893e)) (q (w 0x25ce11884f90b6a 0x23ba1bcc08506f2 0xde44b980d3056a 0xde442285aa86f3) (w 0x144022829b12de 0x8bc0b185af01ca 0x2dc3bc80850456 0x1a2401380170d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c4b680210a56 0x1de637b829a86f3 0x211612b8259077d 0xfdc24784a10b65) (w 0x13b41c0844109ca 0xa341cf84f309e2 0x3942d481db00a2 0x5742d78779048e)) (q (w 0x8bc118815502c6 0x1a2401380b70456 0xde42a7868712da 0x1ae21bcc0b70ee6) (w 0x141c2ec444181c2 0xe5c02b822a891f 0xde431c44a1817a 0xbec17f825c86f3))) (q (q (w 0x141e0d1812485ff 0x57c4a746b9834e 0x253e12d830491df 0x1ffa4b6c0050129) (w 0xc2c24c47ff89be 0x25be180825c8933 0x22124b9c0b50725 0x9e4307497585d6)) (q (w 0x10c420d4977850a 0x47c0af812892f3 0x106c0a681968253 0x4a409281650262) (w 0x25ee27d85688253 0x25f622c842b04b9 0xb4a4bfc183122d 0x941694981852e)))) (q (q (q (w 0x48c122498385ee 0x21c04b42438486 0x26161408436848b 0x261e1ab835b0a89) (w 0x261c2a583590bcd 0x17241ae85408a97 0x258603e8960930f 0x152e2a589870ba1)) (q (w 0x15222e8c39d0ffd 0x20823ffc5e106b2 0xffc25148218106 0x169c0328820930f) (w 0xd4c29e85ab06b2 0x4d41f785ac9043 0xd3c0f8825f024e 0xd6c2d3808302d6))) (q (q (w 0x208427c853d0b6a 0x13c410b83530ac2 0x85c3688755049a 0x1dc49e824482d7) (w 0x916024824487df 0xd5c2da88d70995 0xa2413e88250b4e 0x12404c800704ae)) (q (w 0x42c08285ab0a9e 0x7c40f7812f048a 0x13b41a9857d00ee 0x9240b586d1010e) (w 0xa0c0034245842e 0x4341f787708493 0x5ac10b8353048a 0x65a0b5c24d0ac2))))) (q (q (q (q (w 0x180a122c14d028e 0x1fb2126c257053a 0x11421f7c4f309da 0xacc228482182aa) (w 0x8e4050821a8567 0x235e031809c904b 0x13d249ec01f0afd 0xd94398498988e2)) (q (w 0x95c12d83768e63 0x262e19a885486ef 0x2262344c6890c71 0x57c46748998796) (w 0xf3e1e78812919f 0x1ee23d4c4d10f51 0x11a44a447b9879a 0x1e2e1e2878a9027))) (q (q (w 0x1de23fdc3cb0ff5 0xf4c40047798172 0x25261e583869003 0x1ed24c6c3c307bd) (w 0x11b448343d387a6 0x239e26f88e68f6b 0xf3a483c3c307b9 0xf2c43443cf89a2)) (q (w 0xdae1b5881890d3 0x20ba287c3c70a1d 0xf1c405482f878e 0x1db61e6876c878f) (w 0x2052405c0271209 0xe2c14e43cb8796 0x1fc4259849c8717 0x1e8e23387a2902b)))) (q (q (q (w 0x183a482c3990725 0x2944aa498f84d6 0xa5c481495589da 0x105620a88e89323) (w 0x1542474c4f30f39 0x5a2292c52505c6 0x1d140ca844702ea 0x8e433b4993804e)) (q (w 0x1694171852a932b 0x5cc0838014932f 0xa24020803d04ae 0x14ac0108195086a) (w 0x147446f85a505c6 0xa2616c8135025e 0x65c0138021132d 0x19c43aa862d0512))) (q (q (w 0x1d8a144c2170da2 0x3b447448df80fa 0x843bd86290a9e 0x16ac2d282e30a56) (w 0x5ac24584fb1326 0x19c410b86d105b2 0x264c27b82889327 0x1cf432085a88513)) (q (w 0xf6c07683990736 0x1f40b584f307c2 0x13ec2d587550ce2 0x265e43485a89327) (w 0x3aa144c2891325 0x15c391499380aa 0x7ba4ccc06503de 0x13b4450499b839e)))))) (q (q (q (q (q (w 0x251e4a385a69143 0x200a4cec0650b5a 0x984206499f8156 0x9c01085a50a56) (w 0x7240f9440d802e 0x13c420649a180fa 0x103610b86d109e6 0x264e24f807d1325)) (q (w 0x7244c984c50fe9 0x266420685a69327 0x16b44c9802700fa 0x16c436889a1026a) (w 0x1d5414482170ce2 0x7bc09a899c881b 0x5c27984f103e6 0x14ac172875500fa))) (q (q (w 0x19c401385a50042 0x16aa4c9c2170da2 0x3b44cec4f90e3e 0x1d5403e816b01ca) (w 0x9c2d280210a56 0xa242d8899300a6 0x264e33882170da2 0x80c4d1c15f0249)) (q (w 0xc2c1f781ef0b5e 0x27c05c85a900a6 0x1d54097867101d6 0x9843c682170da2) (w 0x10342d9816b09e6 0x65c09a85ad032a 0x85c36887551326 0x169c041899887df)))) (q (q (q (w 0x4d433882bb07de 0x1b443aa8993032e 0x93413743ef842e 0x57c206c80b049b) (w 0x7bc2648203024a 0x3ac05c80530156 0x1d5409781350ce2 0x169403e82170da2)) (q (w 0x65c0ca867107de 0x85c36887551326 0x13261ce895487df 0x1bbc0fa86530b59) (w 0x16d40b581f303de 0xfbc14485b100a6 0x153a329c7550ce2 0x1f4329478d81fa))) (q (q (w 0x1d52329c6710eaa 0x3ac405c67100fa 0x264e338865312ab 0x8540a887d90d3d) (w 0x7c40f98087039a 0x5c3aa84f309e2 0x264c010852b05ca 0x194c405868d0b4a)) (q (w 0xfbc14485b10ce2 0x251a1f7c2170da2 0x13cc27885ad1332 0x1a342d282e50eaa) (w 0x1f6633882170da2 0x14ac3ec813507dd 0x202c4c980170042 0x19c42d886d10ca6))))) (q (q (q (q (w 0xa261448755042e 0x9ee20d827b086d 0xfbe210825f0d3d 0x200a329c2af0029) (w 0x3a23ecc07d1076 0x1dc072480b80fa 0xa240cd847c928f 0x264e1cc867688fb)) (q (w 0x49433888df0ea9 0xa2431a81a50342 0x127c26485b291bf 0x153c05c80550b52) (w 0x169c03e877b0d1a 0x237c0e6806503ae 0x840d281a1024a 0x1d54338852b0b4a))) (q (q (w 0xb9c17086350512 0x48c27c82148993 0x7bc0f981430362 0x1f4346896500a6) (w 0xb942d285ab004e 0x18d414487550a56 0x202a3bdc4c908f2 0x1dec01085ab021e)) (q (w 0x132626486350eaa 0x191a3bdc30b1291 0x132433846478042 0x11344a184628993) (w 0x11f6264847c91bf 0x267223dc47b083d 0x16940d0852b02d6 0x49410b8727004e)))) (q (q (q (w 0x18d414481490406 0x19c43aa896101da 0x2ac27c89089293 0x25240c680eb01d2) (w 0x80c09281a100fa 0xa243aa81490b6a 0x20ea484c6710c6a 0x20ee03e868d00fa)) (q (w 0x13cc27c87a70b55 0x13ce2d484c902d6 0x24cc0c680b91221 0xa243aa85b509e6) (w 0x13ce48486710c6a 0x13c4487866b0b59 0x18d4144819b0eaa 0x16b2264c4f30992))) (q (q (w 0x73421181f3026a 0x21c0a4821508fa 0x18d414487550992 0x19c403e84f3096a) (w 0x1f40f9447d8eaa 0x7ba264c933039a 0x1e4431644f380ca 0x3a42d4854f01da)) (q (w 0x5ac03e80b90156 0x255423e85b10eaa 0x5ac0c684c882d7 0x69c0d181250eaa) (w 0xa2431a847d0b62 0x57c0c9416b8ce2 0x11f615684608513 0x7ba01ec0250079))))))) (q (q (q (q (q (q (w 0x71c3e444c980f6 0x19ae1db835e8c6b 0x19c6051839f0ff5 0x126a3aac1b90249) (w 0x2d41ca47a7863a 0x1fee0e382288f93 0xf72484c0b1044d 0x264c1c949118a96)) (q (w 0xd4413c873e9293 0x1340f9473f869a 0xd6c44c4955826a 0x23a607e88e892cb) (w 0x11324ccc04d045d 0x8aa4cec8df02f6 0x2040f749a5838a 0x26a609a81ec934f))) (q (q (w 0x1d52482c3091209 0x26ae0f781f10266 0x1fce1c187f309c9 0x13924d6c2610ac5) (w 0x129c27149af89a2 0x7fc35f49b188ae 0x26ce041890e8d7f 0x26d609c824b0249)) (q (w 0x26de10182070249 0x872439c8730f11 0x11c42f4421d82d6 0x136436049b988ea) (w 0x1df6130877c8d83 0x1b44ddc3591131 0x1bc0348540937b 0x14e403585808a83)))) (q (q (q (w 0x3dc29745418a82 0x41ed452f81ea 0xc7448643db86ba 0x9dc13f85fa8b03) (w 0x26fe1ea82c8921b 0x86a4e0c06f03c5 0x13442e9421b82d6 0x8bc224875e9387)) (q (w 0x271605e88830646 0x271e31a84c50f11 0x1afa4e4c1610ff5 0xc8c41b49cb825a) (w 0x17840e580bd1106 0x133426785d30bca 0x20de269859909a2 0x120e22684831339))) (q (q (w 0x27360e4893703dd 0xee249bc04f126d 0x273e06a80d1001e 0x1a124e8c47509e9) (w 0x94c2b046858616 0x17f62fe85b093a7 0x275623b84710b7d 0x127a4ebc149035d)) (q (w 0x15c3d249d9838e 0x98423982c68f4b 0x18f6091863c93b7 0x113446f817f0a19) (w 0x14431249dd82c6 0xe941d0851693bf 0x1d7c4e389de874b 0x2786498890e93bf))))) (q (q (q (q (w 0x10b446e49e3826a 0x2c40df822a93cb 0x7f40fc850293cf 0x9ec0a889e08a07) (w 0x22e24f0c659026a 0x27a60e2881f009a 0x27a24f5c3230df9 0x8407349e9826a)) (q (w 0x115c26784e293db 0x4d403e881e89c7 0x27c609c821493df 0x1e7a364c6c912e5) (w 0x4c44bc479f82d6 0x13d24f9c3fd12f3 0xeb443649f582d6 0x255e11c895690db))) (q (q (w 0x2096269816b1049 0x185a1e4c3c90f89 0x11b42e5461782d6 0x1b060b586c08f8b) (w 0x248e301892305a5 0x262210cc16b0431 0x15042b2498982d6 0x5bc0bd845093ef)) (q (w 0xbf617e896e93f3 0x1efa4b7c00d007d 0xe6428747bf82a2 0x73c0e981ec93f7) (w 0x27f6097893283db 0x17a2141c2830129 0x175a31fc63f0d66 0x1a52359c4cf09a2)))) (q (q (q (w 0xf741ab85c505c6 0x27fe26685da8d2b 0x91a500c39b0bb9 0x280e115822f02e2) (w 0x15ca3f9c4d10fe5 0xdfc2754a05832e 0xe6c4d7437f87ba 0x117622e845089d7)) (q (w 0x17ca4d7c4d113fd 0x17c24ffc4cf099a 0x9843024a078a1e 0x282e0b0845c9413) (w 0x14d2506c4650bb1 0x14d634a83dd06ae 0x1a5623784650b81 0xea42ad85250c89))) (q (q (w 0x11d42de45258a6a 0x1072322c4770a6b 0x5fc47d4a0f8862 0x13d43c285349423) (w 0x284e0d081948a6b 0x14f249ec93d0ab9 0x1b429b471b8e36 0x65a50ac33b0a82)) (q (w 0x16ca50bc1a5025e 0x13342d78a198c1e 0x83404c4a1b899e 0x136c2f940998006) (w 0x1bc44c4a1d89ae 0x1be623a86f8943f 0x21a21cec39d120d 0x5c0c34a2184be)))))) (q (q (q (q (q (w 0x11dc23585c09447 0x289e3b6856c944b 0x173a4c6c39b1319 0xe8c28b45cf899a) (w 0x98439b43a3874e 0x125e2748496874f 0x160a28bc1331265 0x25ba2e3c5c700de)) (q (w 0x13542ed47378356 0x1fa226aca1d0bae 0xff42bb45db86ae 0x3c069496f8aea) (w 0x58422d8180943b 0x13442ec4181801a 0x28ae11e81249453 0x115c2e04a2d847e))) (q (q (w 0x28ac2a84a2f8b7e 0x28c61cd85d68aa3 0x5f6120817d01a5 0x13d2519c8990b51) (w 0x3cc2a74a358da2 0x28e626c8590946f 0x148251dc16f0249 0x1f9251ec35704c2)) (q (w 0x167251fc26106ae 0xca41ba4a4189a6 0x15b6267856c86eb 0x1682330c4d30cc1) (w 0x14b2521c4d3099a 0x13442ea452d89a2 0x291e07b853c948b 0x1ac27a835906fd)))) (q (q (q (w 0x136e26d88f086ff 0x14ee29d835d0b45 0x3e607c81010a6d 0x3e429380f70a45) (w 0x148e1ac854681f3 0x2902273ca2f09cd 0xa5c4374527899e 0x151e13083d28a6f)) (q (w 0x269a2eac7e90ba9 0xe6c28748f18392 0x290630d834e945f 0xdea524c2b10771) (w 0x9a45204a4b84b6 0x9a430d87d69483 0x29360e282ee8faf 0x20435a4a4f8102))) (q (q (w 0x294e134834e94a3 0xd341a8827906f5 0x217e42f822a94ab 0x21923b1c0730ec5) (w 0x1ffc2e64865852a 0x295e05c88028fff 0x13ca1c5c2ab0715 0x60c2fe44f38106)) (q (w 0x279e11e89e68bfb 0x87a50ac1df1429 0x5ac3d4421f82d6 0xf461e889da8f53) (w 0x1742407c3cd101d 0x13c30445d18786 0x21ce0dc88728c13 0x1eaa4e2c1cb1389))))) (q (q (q (q (w 0x6ac0c043c38786 0x6ae2398a088303 0x266a36cc4d30db1 0x135c34247ab83a6) (w 0x137626e89888d0b 0xe9a37cc24f0df1 0xf543c243a788e6 0xf161e2852487ab)) (q (w 0x2702292c3fd0935 0x8fc0c0478584a2 0xf361e684da8303 0x26c21eac25307a9) (w 0x20b443244db899e 0x253e12c894e90cb 0x4924c4c0bb1005 0x26b42b5499b82ea))) (q (q (w 0x26c617283d0935b 0x10fa4e0c17f11bd 0xd5c2cc443f88ae 0x5642aa44578b2a) (w 0x17ac23985c08aab 0x170627a85958bfe 0x17b22f5c3571131 0x17322f9c5f308da)) (q (w 0x1af42f945ff8f8a 0x177c23985ba8be7 0x17e626685f88d7b 0x14a23e2c1c509e5) (w 0xd7c3d743c38786 0x2902294c31d0e72 0xc741c747398fae 0x20461a988108faf)))) (q (q (q (w 0x168a2dec46f0b79 0x1943ec445788ae 0x1896040862480cb 0xe5a3ecc3530f49) (w 0xb841e849db80a2 0x290652385609413 0x205252cc1010a55 0x19a2439c3ff10e6)) (q (w 0x200a399c1c70e66 0x8ec40f4a5b820e 0x19fa11dc0730d6e 0x843c346b78216) (w 0x297602b81f28f0f 0x153a52fc3d709f9 0x21c2644a618926 0xd5c1ae85a70a7a))) (q (q (w 0x3cc058854e8993 0x298e05b80f38ac2 0x24a532ca590a79 0x169a533c05b0222) (w 0x29a61a98357069a 0x87a51bca370ac1 0x20440f4a6b8366 0x29be0e2822e94db)) (q (w 0x1fb42d24a7182c6 0x24a3f6c5af0b52 0xea0abc09702ae 0x206412e4a73800a) (w 0x85240cc6b10c22 0x16409781d5011a 0xc8447887a103e6 0x168a046c0810392)))))))) (q (q (q (q (q (q (q (w 0x13442ee45a389a6 0x29d626785f491e3 0x170a4a3c105128d 0x28c24945c384c2) (w 0x124e2d985a70a9e 0x16ba3a3c3f90e8d 0xf7253bc5ad08da 0x1f452644c98992)) (q (w 0x1752526c4f50d5a 0x293423a85cb06ae 0x13222eac573149e 0x622264c1c50736) (w 0x17fc27a4a4d8c7a 0x13242ffc79706ae 0x13d253cc5d514e2 0x1ed42d745f38be6))) (q (q (w 0x97c53dc5ad0b66 0x49c2f98353069e 0x29440fa8081103e 0x175453884c914f2) (w 0x8bc0b188728993 0x129427545d5838e 0x8c42ea8733126e 0x16a426481c70456)) (q (w 0x170e2e185ec8993 0x15cc51a84750b59 0x176c2d345ed8992 0x28d60b5859090e7) (w 0x29e62d383570f2d 0x4940d1845b0915 0x19543da82010b3a 0x97c2cd85a10a76)))) (q (q (q (w 0x206422781248a77 0xd7429e85a50402 0x168623985ac8b37 0x10044fa8a7b0b36) (w 0x2041a9834f04be 0x49c097851d0a76 0xc5402b8a5d134e 0x1fa41a98a69069e)) (q (w 0x17b42648a790102 0x23453c44c994be 0x64a046c5ed0992 0x16a2264c1a7025e) (w 0x2362d484d1011a 0xf742a783990d91 0x16b42d783f90f3a 0xb4497451d8b66))) (q (q (w 0x25cc0838395052e 0x2284272854f0732 0x1ab44c489a50462 0x129c538857313a2) (w 0x16b4046851d0b66 0x1a0a272c5b3094e 0xd742d3853d00f6 0x139428ec35306ae)) (q (w 0x50c10a44e5811a 0xe4a29dc6d7010e 0x1154375459b884e 0x169414b844b072a) (w 0x16b427a8a7708e6 0x16cc253859102d6 0x15c3de45ed8802 0x23427285ec8cab))))) (q (q (q (q (w 0x17b63ef85a489cb 0x1396046889109c9 0x1fd424f83350c99 0x14743ae46c98392) (w 0x17a2375c08d0a3b 0x1bac27245bd8b7a 0x1eac066824689cb 0x714117817100b2)) (q (w 0x1bac03989108dd7 0xe6452189a5149e 0xf5c04684e50b36 0xbc426685c28dd7) (w 0x173c1ab833d04be 0xcac1e08875149e 0x166c37583090712 0x27fc4168a4307ae))) (q (q (w 0x10040468a5f09ca 0x139452189ff14e2 0x23428e8392867b 0x147637382d089cb) (w 0xcf4046832309c9 0xcf60588552811b 0x2c42b084930b51 0x17fc2d44493816e)) (q (w 0x232249c9ff0926 0x1d2c24944e5867a 0x1542728353011a 0x27fc2ff4493811a) (w 0x269a272c493146a 0x16a42f984e503ea 0x27fc0468a3500a6 0x15453444938926)))) (q (q (q (w 0x23424984e5809a 0x154e1d4854e8927 0x27fc51a8a7709e9 0x124e0468493017a) (w 0x114c1a882cf0329 0x239402680550906 0x1faa241ca4f02c6 0xd5c2d3459b8616)) (q (w 0x10042498483067a 0xcf604680bd011a 0x23427287970b51 0x153c2a987188907) (w 0x2cc52185910b66 0xcf6046833d0906 0x16f423684730b7d 0x14c02a84a28907))) (q (q (w 0x139616582988927 0x7bc53484a50c61 0x14c0268055093e 0x1ab2046c08d067a) (w 0x200a19ec0ed1006 0x8442d445bd81da 0x3b44e782310b66 0x84651b83d7129a)) (q (w 0x274211dc23b1481 0x8ec2e1c5ad0cc2 0x23419e85bd0ae6 0xcf6076838c8477) (w 0x15cc04680f30b85 0x23411d833d0d5a 0xcf60768a568477 0x16b423a86a30b65)))))) (q (q (q (q (q (w 0x8ec19e86ad0ae6 0x1cc41c438d811a 0x29041c683230392 0x23411d833d146e) (w 0x8ec19e8a370166 0x1c5c1dc423b811a 0x16cc3a385ae871b 0x71402c830913fe)) (q (w 0x16c03985ad14e2 0x12ea2e1ca371482 0xc241528a69084a 0xe0c2708233046e) (w 0xe6c25386770f06 0x2a42d98211064a 0x19842b085a90b22 0x28dc520805b00e6))) (q (q (w 0x8ec2de85ad0b86 0x10d42454211811a 0x34c1dc82570562 0x273c120800d02fe) (w 0x7bc18d812f0402 0x17540e4805903e6 0x6a4039805b0422 0x16f4520894d146e)) (q (w 0x8ec04680ed07ae 0x3fc295421194be 0x3a401080ff8a9e 0xa96076804d0156) (w 0x1694192c0251191 0x13d453b847302be 0x7bc0978201024a 0x1984029804d03e6)))) (q (q (q (w 0x25342d680f3146a 0xf5c10882a51482 0x3ce52f823b011a 0x3cc19e85d50b85) (w 0x2602108c08d0476 0x11cc2d2802505f2 0x16b42d986a314ee 0xf5c4a68211146a)) (q (w 0x8ec079833d14be 0x72402c4211811a 0x1cc02d82110646 0x3cc19e8a371482) (w 0xcf451b80b3011a 0x2262046c08d01e6 0x3ce03380770a96 0x27d2108c08d0b69))) (q (q (w 0x216c3a4423b8cc2 0x71c32142a5852e 0x10961f58392867b 0x10d60e483210945) (w 0x1fda156c2ad0e25 0xa5438944bb8102 0x145e3df851689c3 0xd7a2dec29106bd)) (q (w 0x170e33385190526 0x7422e7ca1513ed 0x17561ff87170642 0x1c5c0e887591009) (w 0x17fe31d822e8be7 0x205a318c3210f5d 0x221a375c0790e7a 0xc8c320471980fe))))) (q (q (q (q (w 0x193c02883928e7b 0x1d2e0bc80148e8f 0x1c523aec03b0082 0x24742fd4715852e) (w 0x1bae1b486ea8bf7 0x13d23cbc2770691 0x1c6c2be44f58002 0x1a5423485f08e37)) (q (w 0x123e24785d68be3 0x153c2d489570b5d 0x289c2b147bd8b62 0x43db47f58ace) (w 0x29223fbc3090f6f 0x14bc2b44817929e 0xf7a07cc0f90a8a 0x3bc2b0452f8002))) (q (q (w 0x27d2077c54f0a7a 0x43d845458002 0x206600083dc8f63 0x185a0ffc1ff0dbd) (w 0x1c5c1df46178002 0x1b7e41883fd056e 0x20e612b82590771 0x16ba42dc0011281)) (q (w 0xe32443c5a508de 0xe3641883fd056e 0x16923fbc7f70f5d 0xe343fb45a18b42) (w 0xe6430b8561110e 0x1c6441c82170cc2 0x17823fbc5a909f6 0x8ea1e6c5bb079a)))) (q (q (q (w 0x20c6000823b842e 0x16fa3fec0010ff9 0x8ec2f8c6950be2 0x216c29846958002) (w 0x1a563fb86948a63 0x74440283090fcd 0xe642ca83fd0e2e 0x1a543fb88310002)) (q (w 0x6760ce86f88d2b 0x17642dc84690475 0x8ee00086950fee 0x1a563fb85f10c2d) (w 0x10bc36f83b50719 0x5ac2e0823b0d2a 0x43fb82170cc2 0xb6c16e830c8477))) (q (q (w 0x8ec2d442db864e 0x221c30b423b87c6 0x8ee2d4823b071a 0x16a4186c5a10c2d) (w 0x41c1423b8476 0x10be51b85aa8707 0x1a562dd846f0bc1 0x1f9e02d80750129)) (q (w 0x16aa3dbc4df0f6d 0x99c48b47f794ca 0x13ec1dd426787fa 0x17c41bc84f4900b) (w 0x20142c886b30f42 0xeec1f183eb0476 0x211436f8630900b 0x18c61dd83e3100a))))))) (q (q (q (q (q (q (w 0xdea1e7c3cf0ac1 0x1c6441c832f09ee 0x1b7e31884fb020a 0x16742af846f0f95) (w 0x704284455f8b26 0x226c51a855e8383 0x18c406180cb0476 0x226c2cb455f8dbe)) (q (w 0x30c065823b0abe 0x275427a40c38c62 0x6a2afc6ad0ae6 0x8ec2c8401b8002) (w 0x201631c84f48dbf 0x70611681c10455 0x2c40e0823f0aa1 0x122a2a8c0c1085a))) (q (q (w 0x8fc3b48125034e 0x1544058889b047a 0x154631884fb102e 0x1a542a8846f0a61) (w 0x1a3c3598399100a 0x14c627d80c30dbe 0x4d42a8c08103e5 0x14c636f8531038e)) (q (w 0x23b41108321093d 0x8fc11e87dd024a 0x6a427b80b11136 0x18c436f85310d2b) (w 0x14c434a894c8a63 0x13ec06186df0d1e 0x1db42ce40c38c62 0x8ec06186d10b26)))) (q (q (q (w 0x1a560e586628a63 0xb6c1ee46d1815a 0xb6e0008381058a 0x30c29886d10abd) (w 0x30e2d486b30c62 0x2b434780cb1135 0x30e06185d487bb 0x15f21c0c0010701)) (q (w 0x14c64a885ad0df2 0xed2061c4f70185 0x13f42afc3e3107e 0x139a2eac6310186) (w 0xe642c8889d0462 0x178421e85e289cf 0x65c00b82da887b 0x15bc00d8533034a))) (q (q (w 0x6e246833b0a1e 0x6e00d828d140d 0x290410680030139 0x49421e801b129a) (w 0x105c066823f0196 0xe644308349113a 0x139c38c83f709f2 0x6e2c883210be2)) (q (w 0x6c26181cb093d 0x283a00dc5910642 0x25e409240cd8262 0x6c475889d047e) (w 0x30c359823b0b22 0x164200dc6310baa 0x31c34a420d913a 0x8ec00d8591041a))))) (q (q (q (q (w 0x8c4247401b8c62 0xe6400d8597113a 0x6e06186310476 0xf7431c87cb0fe9) (w 0x30c11d85910be2 0xffc21a40c38c62 0x6e2d4801b0186 0x20d2046c0010119)) (q (w 0x58c318889d018e 0xaac34540c38036 0xcbc3d740c7856e 0x30c36f420d8656) (w 0xff413385f28187 0x6c06184fb0b82 0x134406186870002 0x8ec33587a08477))) (q (q (w 0x429a423b8c62 0x99e343857309a2 0x6c11d838d0186 0x6c1c68a4e85b7) (w 0x1b7c061823b05b6 0x183211dc4f90187 0x31c13342db8002 0xe3410683b90dbe)) (q (w 0x31e11d88390036 0x1b7c50589b70c49 0x30c10683b90556 0x6c11d838d1072) (w 0x61200dc5a9018e 0x1712061c52b0bfa 0x11bc2fa40c78666 0xaf41ef41858b8a)))) (q (q (q (w 0x83600083850002 0xe1211dc00107c1 0x41a042678002 0xcce0008342857b) (w 0xe1a19fc001067d 0x416243418002 0xb1e00082c6858b 0x1a8a164c0010591)) (q (w 0x415343438002 0xe160008808854f 0x239a151c0010545 0x43c943878002) (w 0xf7600084dc871b 0x1e7a1efc0010fe5 0x41bf43e18002 0x10d6000869886ff))) (q (q (w 0x1fb221ec0010f39 0x4108448f8002 0x84614682c88003 0x13762a085cf0ab9) (w 0xaf2273c1090a9d 0x12ac092453380da 0x1f8c2b144ab8fde 0xe0a29ac5b70afe)) (q (w 0x197a2a0c30b0146 0xa44333455d85b2 0x16de42885188ac7 0x100a2e0c25f058d) (w 0x6840c9847b02be 0x175600f82c68b9f 0x24c22f1c2d90a5d 0x71448445f3826a)))))) (q (q (q (q (q (w 0x18360a489fc8bfb 0x1e02312c2d90475 0x8140a94631863e 0x1c8a0a9c133085a) (w 0x41c072465f884e 0xd4c11d4699815a 0x1b4605589468d47 0x10a0eec04f03b9)) (q (w 0x10a36fc0950c02 0x11a427a4719819e 0x1e4e01186288ed3 0x13923cec2010249) (w 0x1d8416a44e58552 0x58c0128199089a 0x9fc13c87488333 0x11ac4e9837e84f3))) (q (q (w 0xdfe1a9862484ff 0x189604f80ad14c1 0x16d23b0c9b10b61 0xfce1ad835907e6) (w 0x7141a68055045d 0x164452882030a12 0x18e4356812f02d6 0x74c325834c8f3f)) (q (w 0x4bc1a9879f042a 0x1ab45288087038a 0x192e0b585910c72 0x29323f6c6130b61) (w 0x164452880870f3e 0x1ab431c812f02d6 0x103e0b5840e8fe7 0x16ac11f88e90a9d)))) (q (q (q (w 0x8542848367044e 0x4bc3f9840f024a 0x2944043853d038a 0x5ac2c886390d5a) (w 0x1e442d542278c96 0x18f43cf8367081f 0x153c05e85a90c96 0x294404380b101de)) (q (w 0x18e4113816b0b22 0x16b435284c08f3f 0x16d40fa864b026a 0x4bc3cf81250406) (w 0x164431c86ad14a2 0x153c077840f02d6 0x2f405880870b52 0x1644325822714a2))) (q (q (w 0x14aa113c63902d6 0x7144cc440f8f86 0x1ac1ad82bc8c97 0x1fce47082d68f3f) (w 0x1fd60b5864b0b21 0xf7a163c2e5058d 0xf7e2a785a9073e 0x1343af8a7107fd)) (q (w 0x2016420813500a2 0x202625a808d0c59 0x202440bc4f70b69 0x202631c86ad13c6) (w 0xfe440486c30b61 0x13b40aa89e30b5a 0x16bc2d9863909e2 0x1ab4402864b0d5a))))) (q (q (q (q (w 0x1b0e31c816b0b22 0x164436181630c95 0x1b0e31c86ad02d6 0x1ad20f3c1e70a9d) (w 0x18e40b585910d86 0x153c33885a88d6b 0x164436b89e7017a 0x16cc35a856102d6)) (q (w 0x14241ff81d70f12 0x1ad40b5859102c6 0x18e43568135025e 0x164425a89f08ce3) (w 0x1b0e35a808702d6 0x27622fec23f0bf9 0xf3c18585b3098a 0x8bc05e80550b52))) (q (q (w 0x80c09285fd0a9e 0x169c33886c30b6a 0x16440f9812f044e 0x1ad431c86ad02d6) (w 0x18e40b58591038a 0xf3e31c87f5044f 0x226c2da89350b65 0x7d428481d30406)) (q (w 0x15442d380870a7a 0x18e435a81e903d6 0x134356816b0b22 0x129410945fd844e) (w 0x7d44b285b3126e 0x16d4043853d00ce 0x15442d385fd040e 0x89c1e781e903d6)))) (q (q (q (w 0x16ca0f4c6b50c72 0x19dc2d941eb92ca 0x1bf41cc87dd126e 0x182411881e90b52) (w 0x1442fe82070b6a 0xf3c31c86b5044e 0x234a0f4c16b0b22 0x97c199422782c6)) (q (w 0x16ac1cf84e6879f 0xfac45585aa89cf 0x1bf41cc80ed0a7a 0x1f41bc807100a2) (w 0x17f60f4816b0b22 0x16cc27c89bb0b55 0x13ac2d546398b52 0x18e424f84a509f2))) (q (q (w 0xfa42da46398b52 0x16d438d835b03d6 0x8c42d4853d0c72 0xfa61cd84e683d7) (w 0x1c42fe81eb0455 0x2dc03e804f00a2 0x19c0f4816b0b22 0x139e185838083d7)) (q (w 0x4922fec8bf0b55 0x217409987ab02e2 0x207a31cc6690cde 0x1b5c09286718266) (w 0x7ac0f480bb1356 0x29ba356c16b0b22 0x1ab435ac9a502e2 0x7a40b585910176)))))))))) (q (q (q (q (w 0x164405d86b48d5b 0x91a35ac1e902d6 0x7ba361c5ab0212 0x436147f5840e) (w 0x7143d581250fea 0x7ac07286b5134a 0x7a40b585910176 0x1a9420446ad8d5a)) (q (w 0xd5c38f46a589e2 0x39407686a50b56 0xcec3ef80210a56 0xc8c2d983f90d12) (w 0x1ab4343868d0536 0x5ac2c880bb01d6 0x16bc2d681e903d6 0x16d427b87608d4b))) (q (q (w 0x14ac34480170d4a 0x16b40f580eb0042 0x2ec35686871172 0x1a960b5859103d2) (w 0x232c22680cb1421 0x100437e829b02c6 0x39435281cb00ae 0x7ac35686870d1a)) (q (w 0x5ac2c881e90176 0x254c1f585aa8d4b 0x22e402b86fd0732 0x14ac34480e501da) (w 0x3ac35686870042 0x7ac0b585910176 0x11ea1f5c5a903d2 0xc8c1178403031e)))) (q (q (q (w 0x1a941f5829b00ae 0x3ac35686870d1a 0x5ac2c885a90176 0xfae0f5833b03d2) (w 0x129c36d81b305b5 0xc2c0f484ed07d2 0xb6e0b5859107d6 0x2b41c1839f0a9d)) (q (w 0x13b416d80e5013e 0x7ac0f4816b0b22 0x164216dc3eb0616 0x1a960f4816b0f9e) (w 0x9ea356c135083d 0x91620d8245090e 0x21c29e83590fd1 0x39407681c503de))) (w 0x7ac0f4816b0b22 0x2dc34385ab07d6 0x1ad60f4816b0b22 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136354878382177),(13,1094496220117393614),(30,62871780364736984255660168),(47,7859258829188887683222),(50,968374535937318975),(67,12416393279),(70,1117019163706990689),(76,75263602025642968384438417),(97,72540862334610372714422310),(99,1117025762320228430),(102,1121523314097250473),(107,990895282853224588),(112,119857237205085),(119,86871888822305),(121,5030592243527497689371073267327063),(124,1008893188151312417),(127,85771571437601),(142,218256548134952),(148,337599989592382756699835463724360445288590),(149,123709286916303),(156,102816753819818),(158,932356186829086879),(169,72846303851798961763590289),(171,55616786528941771532173456),(172,544998782937817117),(173,32038452888361113923944458),(181,516155),(190,544750745893543643508466991252),(192,8892389092256384262289),(194,1117021364273741935),(196,842274846687953050),(204,599234314308387893350470377617),(206,4169428061659701846030),(213,3800470679781707800623),(219,4206118886174890491944),(224,8965964399368870363290),(232,1117026313418997970),(238,9002857885867424538772),(243,702628070041542716),(244,1294399),(245,10134151231),(246,103916131229862),(255,571996609764109536384212213782),(262,302090920856209824533436432410),(264,4058765631409311236110),(265,544999332425170969),(268,549472143847866410),(269,549472143847866394),(270,549472143847800858),(271,549471593488007194),(275,8671005645374336917646),(285,53332220182560),(289,12685099164),(290,74961924229779896954830990),(292,114910240571529),(293,101716571013289),(294,70730646931632093518160014),(298,186372858675272),(307,549489738181591066),(316,1058466323519627465),(317,9150666051479267508390),(319,3204900521145651247840973782507545),(321,65289705903524282327285908),(323,1035945575932575886),(324,1058442681200779430),(327,32039633624114613744893962),(333,1053962723422486682),(337,495447091603677254),(338,8670956116774760267930),(339,102158438020457321854566470),(342,130306893635789),(345,1058460825156141226),(350,48384350666774),(353,120960977617053),(354,495439944778072078),(355,4169459600052776476686),(356,495439394686681102),(365,66528171712575),(375,1035928531555958934),(376,1085481323207401670),(382,132505379938449),(383,123709286916241),(390,126457662365755),(402,1085481321395208337),(406,1103511116020621519),(409,47834259308566),(414,8966158060200966676649),(415,48384350765078),(416,549489187821797402),(417,7718420542),(421,1080963428250878096),(431,123709622509772),(437,136903627759817),(440,123709622419609),(441,36876296263881448235851818),(442,9150593986187843231944),(443,1008925627905581208),(444,102816552321087),(447,119311038160928),(448,549489738181656650),(449,549489738181656602),(450,63229301317694),(451,60479246917679),(453,128657693171867),(454,7382720574),(462,436899197539844125),(465,1837521980522823709),(466,224306882388040),(467,3837386685927263756335),(474,123709890822301),(477,123160135155868),(478,1094495120471548054),(481,56220363783333575288897568),(482,74961001577306090384318496),(483,549501283456376894),(484,436899197002973215),(485,517964540790104138),(486,70730425516595134570651674),(487,109407246106646),(488,463918595744325646),(489,396364600662286361),(490,67075511279647),(493,544988887400448025),(494,7181131823),(495,8966099502408613199898),(496,901179),(498,68010157995616555272192150),(500,88521357107291),(501,6040510527),(503,1040432130981437511),(505,5973401625),(509,213862662881379),(518,579425459663930110099156361358),(519,43525277546257621069586446),(522,128106460790951),(530,1013430326775783578),(531,126457998663854),(532,8338468814851498491950),(535,123155906789409),(538,4501523518525920698394),(541,4501528032571982053419),(542,53332219789341),(543,36876480758350381239296042),(544,123159933321309),(551,8670987641972487217325),(555,9150593984536695742522),(558,1058458625931321514),(573,1040455773099507878),(574,130307833028780),(577,128658297176175),(583,8634058124472722538522),(585,16309305499),(587,4280162600086766542898),(588,4501523521824455581746),(592,120410080772283),(596,1121529913046376658),(597,1121529913046040744),(603,36876702128283715625492562),(605,133605092802743),(612,1085468127255675049),(618,133056612221051),(621,544998784414605372),(622,963870386419859479),(624,129207382008013),(625,63779258589244),(626,119860794843279),(627,4501523518525920698442),(629,63778184716348),(631,136355885252797),(633,968374537145278527),(634,8188182590),(639,544999333096251417),(640,213310893555784),(641,1842038771873669164),(643,1085466478122492072),(644,842272098110234792),(645,1080977170870689822),(646,12617998506),(647,508960090381475872),(649,13825351791),(650,414381198463688735),(651,127008761110697),(652,127008090284239),(653,3187027),(654,1085484072322023622),(655,508960089509019662),(656,396364600662482975),(657,8486186877131357364311),(658,1099011915513651410),(659,15704998011),(660,601709891971112877298493800648),(662,119856432111632),(663,53332488618016),(664,8486430115495793786927),(665,396364600662482969),(666,64685132227683028017020978),(667,8670987648569691291822),(669,9150427335406289895487),(672,36876480663764342361284637),(674,8188182587),(675,3800425643785433899033),(677,1117015867252736089),(680,118209782366374),(681,10469777501),(682,67705601827569014437273659),(686,941305654608658463),(687,1040455223813529757),(689,8523382168583667310797),(694,128653464657950),(698,131956831797359),(699,131957100232815),(700,1053965465556877359),(704,1094495120403939478),(714,131956832059503),(717,4501523521274699767834),(720,15436726383),(721,136351925100664),(731,1121523315238363340),(734,8302021240799134081227),(736,896276804355612686),(737,8671010169866900078799),(739,8043744286519219970071),(743,599232802376341099175820443793),(744,436899197137412125),(746,4058644027621698297887),(749,544988887333396512),(753,114905475416096),(757,4464630033127280664598),(758,126458200178759),(760,131957100494959),(761,1040432681274695831),(764,136355683197048),(765,73450766923757856256327884),(766,1008854150655770649),(767,66196621566123641020866714),(768,14832836817),(769,113813011112078),(770,4058747620858488348719),(771,9150621011629736509529),(772,12617998487),(773,1058459725644292241),(774,100617193644201),(775,1094503917638443206),(776,119311441690777),(777,544999334170386520),(778,436897547735531551),(779,7382720571),(780,1058466873409683663),(781,9150666051479267909830),(782,1040449725315334286),(783,977399330801049742),(784,116562259992721),(785,1058448728514674830),(786,463037635213070534461497204799),(787,87971601817742),(788,10738720910),(789,544999333096513592),(790,1974368),(791,133603280773279),(792,1040451924875927702),(793,128101225758808),(794,9150679559526753444023),(795,10603716663),(796,8966158054153384050838),(797,8080642281020750913695),(798,136351858401432),(799,131957100691567),(800,120960977617055),(801,1040440377856114857),(802,126457662529583),(803,1013406134097330321),(804,968374535870169230),(805,102816619511959),(806,136355885252793),(807,1013431422864801934),(808,4464621033075656671270),(809,111611974221965),(810,14161477815),(811,88521223381088),(812,1044962122311065775),(813,5903647201614279065630),(814,932341340871843994),(815,8486470661088258408598),(816,14631256187),(817,1053945129088696474),(818,1013431426891784399),(819,1040449725382910154),(820,1094477526070509718),(821,1013431426757615773),(822,123709286916174),(823,1094477526070542490),(824,1040434330542088342),(825,1040432131183337622),(826,9150593984536427307062),(827,66528171753532),(828,16107815023),(829,103366643802285),(830,1094503917571063974),(831,102815075917977),(832,87971601784890),(833,120411020517526),(834,4280162589091381600311),(835,12215238719),(836,100065155334207),(837,1062978718233223343),(838,932341340804694166),(839,118210050654367),(840,1094504467595583658),(841,120410952958111),(842,1094503364862263450),(843,1094503917571162290),(844,842260552030011537),(845,1085494517078286505),(846,1080992564033478686),(847,1044962120432017583),(848,1040432130981970062),(849,119303521828896),(850,10738647103),(851,133055537406035),(852,13825335343),(853,13825851503),(854,1040455772025577647),(855,118761685950623),(856,14430150809),(857,15705260155),(858,123156979966015),(859,102815008759953),(860,132503232192687),(861,129206173802669),(862,1035951073422860384),(863,4464503913093844484121),(864,517946946456313882),(866,136351858475181),(867,8486484158686758821927),(868,9150679556779517862047),(869,544999333096259609),(870,549502933797789788),(871,4501528034770401321015),(872,100615985537177),(873,8486322025807343861928),(874,113808983597127),(875,102816753819802),(876,59379802398749),(877,549505682710872114),(878,1053944579131490446),(879,4482848325663525781442146834940040),(880,36876480744837932821069866),(881,990912328639144095),(882,544999332425162777),(883,132505379938511),(884,33249260347934903093248014),(885,1013428124397068441),(886,549502932388110365),(887,1040423333815083071),(888,1058448728581857422),(889,120410617757855),(890,120410953302203),(891,116009215451290),(892,463901001410535438),(893,544965794837291033),(894,120960977617083),(895,103915594293390),(896,96218677321870),(897,96768433111086),(898,134698295296056),(899,1058466323049865370),(900,128107668250680),(901,113810124955694),(902,119311374598343),(903,134698295427128),(904,129207382008015),(905,14765744330),(906,1058469622188728479),(907,133605831188693),(908,547232368480420023590592848008),(909,136351656902713),(910,1094498968963555482),(912,118761685475478),(913,1035946125889749142),(914,10469482555),(915,837765749569536142),(916,1013428127551529110),(917,120410617782426),(918,1013429223841546390),(919,8302003222548575371414),(920,1013431426891849943),(921,8966153550553756844182),(922,130300316123228),(923,72845455256526777952116878),(924,9150666051479267893455),(925,10671579194),(926,133605428519071),(927,995413729243398294),(928,1085485721589465289),(929,123707608785049),(930,936862535503962271),(931,8302021208909202776206),(932,1058466322915647686),(933,112162065580173),(934,1094495670428696791),(935,123709890977992),(936,120410952949902),(937,118211594494102),(938,842273747646120104),(939,972895727750733974),(940,121510196502728),(941,136355885293748),(942,62871669612204502599975048),(943,1094498968359362743),(945,101167352160409),(946,127007620407462),(947,1121520016703504534),(948,67077793243198),(949,71032767710572707816292511),(950,58829979639870),(951,62871485144761566481203340),(952,12483739711),(953,98417029406874),(954,134702725243050),(955,116011027480730),(956,1053962723153674399),(957,4501523517975896342554),(958,3800466176182080233497),(959,515043509127709532471063355532),(960,1040449725517127830),(961,53332421459994),(962,391843957598109727),(963,788217356233130129),(964,1099011914909311159),(965,436896997308817433),(966,85768416796697),(967,128657021952174),(968,3579078226248483471389),(969,113810192195729),(970,1085494518957400233),(971,972895731106586825),(972,126455716888743),(973,549502933462163547),(974,833266547921584281),(975,544983388365512729),(976,133605160050871),(977,544997684231815238),(978,14497276083),(979,1099011914909573335),(980,50031738896413),(981,103916131229846),(982,1094498968963555507),(983,8486475169637500305608),(984,119303521927200),(985,73450729886136926427529384),(986,517972787932479526),(987,414381199000559647),(988,4243215057748501389391),(989,824256049930616982),(990,1080992568060379195),(991,1040455771153162409),(992,8560329705974331457736),(993,32342344752912631104413710),(994,968376736504078399),(995,1121496923670519958),(996,990912328102273181),(997,60479246942239),(998,8707921672962785788108),(1000,1058466323049865375),(1001,8670983144970466771151),(1002,614090803558139179633424580781),(1003,1094495670428688586),(1004,14429872217),(1005,109962371203209),(1006,136355885326525),(1007,126458199138375),(1008,265742617940377622),(1009,391843957598208031),(1010,436897548205604886),(1011,7969961801733878521992),(1012,53332421574688),(1013,549492486960726042),(1014,1080930438807871576),(1015,16376553698),(1016,133605831123122),(1017,1053962173465280654),(1018,1121496924475957398),(1019,123155504037921),(1020,1094501717474140319),(1021,1094478076094898346),(1022,481935743771099215),(1023,8634085150470546735193),(1024,544983389170819097),(1025,100616052662426),(1027,8966198612941531087050),(1029,100616052662414),(1030,534850550051423518200377278608),(1031,481935193277063238),(1032,118207567044691),(1033,508963937799503889),(1034,1117026313418735794),(1035,1974392),(1036,53332488683552),(1037,1085494518957662409),(1038,1022384193407967282),(1039,102816619479190),(1040,129758144315435),(1041,8966203116541158547657),(1042,32438948716573),(1043,824258249557745814),(1044,9150679564477508780242),(1045,1094504467595583690),(1046,1085496717980950733),(1047,508960090113040416),(1049,120960977658043),(1050,133603213525146),(1051,15033393248),(1053,932346290217803935),(1054,8855495625551522644155),(1056,1094477526137757862),(1057,972878685320454280),(1058,121510666248348),(1059,102815008735374),(1060,121510733349021),(1061,64987511112390551941013536),(1062,118208238706845),(1063,1085496717980852429),(1065,1121523315976560841),(1066,134706416484541),(1067,133605831172283),(1068,133605831172279),(1069,436899746691678225),(1070,1094478076094898330),(1071,846779546632380594),(1073,932332544577454225),(1074,129207784661197),(1075,1044962122311327951),(1076,517963990832963654),(1077,1058466323519676623),(1078,123709756661965),(1079,1058470170803519662),(1080,1080993118353580239),(1081,963836847221071904),(1082,986399382491603098),(1083,1040445877025063113),(1084,118211191832729),(1085,1040449725517127863),(1086,113808983597131),(1087,121510599155912),(1088,133605361270938),(1089,133605361270971),(1090,1058460275534569670),(1091,15705161839),(1092,70730683825120790760251596),(1093,1117015867454570701),(1094,806211411226935378),(1095,66528171851864),(1096,133605428519066),(1097,133605428519069),(1098,127008023109787),(1099,130306356682952),(1101,133603280773274),(1102,133603280773277),(1103,972895731106570441),(1105,842269349196808334),(1106,932333094467453073),(1107,1117024664621359281),(1108,9150688574425945243852),(1110,73450914497707145518530719),(1111,87971601817753),(1112,10671595673),(1113,1013428126947156118),(1114,1094503914618085530),(1115,8080642292014457733263),(1116,1058448728716075162),(1117,1094503917571096746),(1118,9003105598140983894171),(1119,436896997979717657),(1120,102266796204086),(1121,72846414752957380297097388),(1122,102816485294234),(1123,1094498968695120082),(1125,1058449279075868826),(1126,1094503917571219669),(1127,1085496714558021774),(1128,120407194804366),(1129,1035927981598785678),(1130,124807925784691),(1131,65288783476248604570755208),(1132,57128423418805974448898184),(1133,1085463728604979342),(1134,1044962122311000233),(1135,1080993118353195178),(1137,8670987648019868508330),(1138,8670987648019868377263),(1142,1040428282691272873),(1143,1085496717980590253),(1144,136354072584312),(1145,1040448076048335047),(1146,8523382168583801094294),(1147,6161707950666083065870),(1148,8265082710607321956496),(1149,103915862720668),(1150,103915862761628),(1151,103366643630231),(1152,846779544954421390),(1153,986402131404865678),(1154,120406858768467),(1155,436899747497443360),(1157,1094498968963571890),(1158,1094495120404390089),(1159,1040432681274695830),(1161,752135226322731030),(1162,1094501167718318230),(1163,1040455772025569454),(1164,968370137890807953),(1165,1040455773166624934),(1167,8523413693780991590574),(1168,1008893738108059706),(1169,72543814313632103021019278),(1170,118208171557006),(1171,8855495625550381531290),(1172,128107668250740),(1173,1040451924875493526),(1174,121510465020054),(1175,120410684514446),(1177,12349530278),(1179,16376553623),(1180,87971601784974),(1181,87971601801358),(1182,7600878300365559554063),(1183,126458401571015),(1185,129207784546474),(1186,711647911263723535),(1187,824246153520562329),(1188,8080619744877047865404),(1189,119853277708320),(1190,123155906691105),(1191,1008923428546789520),(1192,113260301246479),(1193,3579082724900308516881),(1194,1040432131183337627),(1196,702628070041591868),(1197,1117016964818419826),(1198,102815008759950),(1199,64987511270063823201181838),(1200,100616455323807),(1201,1094503917638443174),(1203,1058470170803527855),(1204,14630527069),(1205,436896997308571670),(1206,65289410570967669760229521),(1207,1094506666081501295),(1208,134154512908402),(1209,990912328639144093),(1210,1085496716705767622),(1211,1094503917571219657),(1213,132501755133982),(1214,8892398125847945208020),(1215,1040455772025569327),(1216,1058466322915647630),(1217,1013423729169260689),(1218,1117024664621293736),(1219,1094503367748239538),(1221,134706416558269),(1222,53332421509152),(1223,73450914556265487358607560),(1224,1058466322848104590),(1225,121504155983932),(1226,544998783004925981),(1227,981847946591658054),(1229,130304208887976),(1230,1080993118353236138),(1231,100616052662429),(1232,133602945056927),(1233,1058444880224018600),(1234,103366643867802),(1236,1040432681274720431),(1238,8486430102296889712670),(1239,16242131067),(1240,4169428079254035374094),(1241,8523364137141049614495),(1242,842274846889312426),(1244,128658296397871),(1246,4243188036150669795353),(1247,4058639521273291726862),(1248,8855504637700055998634),(1249,123159933050976),(1250,1094503916765667511),(1251,1094498966815842487),(1252,8966176069101918019757),(1253,36573806464468972835561497),(1254,134156727550135),(1258,128656685785135),(1259,1080965627274182828),(1260,1099011913835569335),(1261,120410080493719),(1262,1080993118353318063),(1263,133605830910135),(1264,9150666051479267631279),(1265,127005942538415),(1266,1085494518957334697),(1267,12550840477),(1268,1058472918575931567),(1269,133605428519099),(1270,788217906391629969),(1271,1040434330542137503),(1273,9187573052624927580329),(1276,129206173704365),(1277,995357646566055968),(1279,16242262139),(1280,1117012562409168989),(1281,842272098311438490),(1282,96768164479022),(1284,4169428084752130891790),(1286,1080983764786307162),(1289,788225053955334286),(1291,824254950418817166),(1292,1058473471284658290),(1293,127558852591739),(1294,66498483964537087903039633),(1295,4243161012903638130719),(1296,896279553872953431),(1297,5276264235127957438502),(1298,131955220668463),(1300,131956026073200),(1301,851283145454321821),(1302,103916399558813),(1303,508960090314367008),(1304,1053962166686457949),(1305,981847946591658006),(1308,12483256435),(1309,98967926169768),(1310,36573806509518714615291935),(1311,4464575989931483717654),(1312,86871619936289),(1313,16241868923),(1314,126458467934310),(1315,83569393541151),(1317,9150593986187239162008),(1319,1035946124346056878),(1320,118210050850999),(1321,1040450275608486038),(1322,74961665925842512922214550),(1323,120408805474463),(1324,79171347030041),(1325,824246153520562321),(1326,116010759012502),(1329,102814739865633),(1331,6789108968389319205000),(1333,806211407468380186),(1334,118210050842790),(1335,102816619511962),(1336,1058448729051619482),(1337,62871558931738411075223692),(1338,136355146326136),(1339,15705358447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a40b586250b21 0x16ba312c5ab07d6 0x5ac2c888e50f86 0x14ac00b83eb06fa) (w 0x1b0e2d281e90042 0xfdc201888d1171 0x5ac2c884ed0d86 0x16ac1f5830b091a)) (q (w 0x7ac0f486250d1a 0x7a431280eb0d6a 0xb6c2da84f903d6 0xbbc377863885b7) (w 0x1a1c33481c703d2 0x7ac177c16b0b22 0x7a40f5884689db 0x7a2312c16b0b22))) (q (q (w 0xde4076895307d2 0x2dc41a818f0cd2 0x16ac31280210a56 0x7ac0f4816b0b22) (w 0xb6c2d984ed07d6 0x5c42344ed89f2 0x5ac2c884f1058a 0xfac14681eb03d2)) (q (w 0x14ac27d85b105ca 0x1b5a146c1e9021e 0x7bc0a18215016e 0x5ac2c881c70cd2) (w 0x7a40f586a5021a 0xff43ef82bc858b 0x15f4343806d11ca 0x14f42d7835b058a)))) (q (q (q (w 0x7a4352810d051a 0xfac1be81eb0676 0x16d415d816b0b22 0x189406f8834851b) (w 0x5ac2c8868702c6 0x2dc29d40df83d2 0x7a40e3866903de 0xde2162c16b0b22)) (q (w 0x5ac2c882c501be 0x8420740df83d6 0x1a1c0f4840f802e 0xfac0f581e901d6) (w 0x37c2d7828d0b56 0x37e16d85b309da 0x164405687910a9d 0x37c07681e902d6))) (q (q (w 0x16ac1ab82c506f2 0x164427685b5051a 0x16cc1f581eb02d6 0x5ac39d40df85b6) (w 0x1a34177428d83d2 0x16cc06f85a5051a 0x37e0f581e905b6 0xde20f5c4fb0b61)) (q (w 0x1f142d3406580ca 0x5ac2c881e901be 0x13c02b83e4858b 0xb14343863b045e) (w 0x37c2d38065051a 0xb6e0b5859103d2 0xbbe226845b124d 0x37c2d3807f03d1))))) (q (q (q (q (w 0x16a41f487fc86f3 0xa3445c85af05b6 0x7a406f85a700ca 0x1a240b585910d0e) (w 0x7a414680eb058a 0x8421f5c3790612 0xd4400b868904be 0x16bc1f5837901d6)) (q (w 0x169c14684f11172 0x5ac2c881e901be 0xb6c2d482c50d0e 0x169c146872e8423) (w 0x84402781e901be 0x1642108c21100ae 0x13c0f4816b108e 0xfae171884a85b7))) (q (q (w 0x1a2401080570a56 0x169c03280ed05b6 0x5ac2c881e901be 0x1a1c02782110b56) (w 0xde40754065858a 0x13cc344828d058b 0x7a406f85a700ca 0x84420785aa851b)) (q (w 0x16a445c85af051a 0x19427986870bfe 0x16440f480df0b4e 0x2dc0f482c502d6) (w 0x1960b5859103d2 0x10d206fc1b50fc5 0x97c1e9416b873e 0x846467812483d3)))) (q (q (q (w 0xa362be89bd0a79 0x1b629e806d0af9 0x87a162c6c10af9 0x2a41a042db836a) (w 0xf4e23685e086f3 0x103e3e082770831 0x13d222dc15f1425 0xedc50e44ed80ca)) (q (w 0x13ce1cc881889e3 0x13d229dc2e70a5d 0x189623285ff899e 0x13d22e0c5c10839) (w 0x119c27a463988ca 0x1a2623884f48d0f 0x123a352c02305a9 0x16b2247c4d50d4e))) (q (q (w 0x115441044d58f46 0x8e611c86d9043a 0x1d7a353c04f1171 0x210409a805107fe) (w 0x5401d46b582c6 0x162361c2ab000a 0x77236cc097039a 0x66412186d90116)) (q (w 0xa74358826f0a4a 0x22e01d802505aa 0x25a0ccc1c30b65 0x182c0b183710272) (w 0x70e23285ae8273 0x21a415e85c70acd 0x31453983b483bb 0x1340238138818b)))))) (q (q (q (q (q (w 0xe2c09280c5017e 0xbdc012898307ea 0x15f42908560808f 0x169c04881250ec6) (w 0xda41b882af0076 0x260c023809186a6 0xbdc01282d504be 0x97c0488982808f)) (q (w 0x24617b802505aa 0x1d6419a83370115 0x9436183bf002a 0xf2c2d4408b8556) (w 0x75c49b85b3017f 0x98c46b80950b4e 0x22c1da8063000a 0xe64155812508c6))) (q (q (w 0xa2c023809107ea 0xbdc01282d51306 0x11e0d281a10352 0xfd41d786c30e9d) (w 0x22e17b829106e2 0x6840458939008d 0x13b2023c983004a 0x2462bb808b8d66)) (q (w 0x242062c8f703e5 0x11c1b884fb0526 0x4e64d784ec8123 0x4e4121c46b0b61) (w 0x1ac413785250273 0xa743ac825d066a 0x9be2b983f50556 0xec04e817913ad)))) (q (q (q (w 0x9bc422800500b6 0xfd427d8047059e 0x1b120bcc2f70122 0x27404a89d700e6) (w 0xcdc02d83be813b 0x5e416a8035013a 0x13ec1fa84f90556 0x24602382f70122)) (q (w 0x1cc04e80490189 0x21c4eb86c50ae6 0x1401d8843002e 0x13e41d7874f0e96) (w 0xdc427d83f50aee 0xbdc04882970522 0xe5a043c0470336 0x1cc21381f300a6))) (q (q (w 0x9944eb86c50f32 0x13e41f1874f1086 0xb4401a871309f6 0x21c02382f705a6) (w 0x7cc2bb88f68123 0x26c4eb86c513f2 0xf8c04e80450092 0x15cc27d84f90336)) (q (w 0x31612184ec813b 0x50420d83fd0271 0xae40bd81af08be 0xda41b888a7127e) (w 0x1942b9809d07ea 0xb4400b80350066 0xbdc27d84f905a6 0xce0488087008e))))) (q (q (q (q (w 0x86201aca470b55 0x69c47640478876 0x2461ad8532810f 0xc3a00cc0190339) (w 0x27615e8333064e 0xcca09cc3571031 0xd5c417417980de 0x446088896c833b)) (q (w 0x58c0ca81410c45 0x23b420088e48433 0x8640b181a5004a 0xa7605880d084df) (w 0x64a074c0ed01d1 0x6e60dc84c90a0e 0xd652080350ad1 0xabe40c8905067d))) (q (q (w 0x169a187c9af09e9 0xe2e2d983379466 0x13b2159c2a90565 0x27fc27a43bf88d6) (w 0xf8e0aa8a6a8797 0xf0e2cf83c30b2d 0x12aa213c4f70b61 0x14432a864d0fea)) (q (w 0x71c3c4875f0fe2 0x6260a181888877 0x11ea283c7e90b31 0x18dc27a4533826a) (w 0x24ec32e45c781ba 0xaa416a4637804e 0xd5c2da42a985ae 0x13dc1a987a10b4e)))) (q (q (q (w 0x129425f85b48c9b 0x1540f789d903ea 0x14f225fc1c7009a 0x1b0e0e3867300e6) (w 0x1b0c33183fd0875 0x19bc42e8171038e 0x12ee13484ba8877 0x193427b84bf0875)) (q (w 0x10ee2d584f70002 0x24dc4e6818903e5 0x21743378171038e 0x27ac27585a88c9b) (w 0x193411884a50fba 0x12ec2a584bf10ba 0x16ac21d808509ee 0x276402a864c8877))) (q (q (w 0x16ac21d8000897f 0xd5c11d443b89ee 0x13ec21d85a489d7 0x192c0b886088877) (w 0x19bc0b881888c9b 0x27c05e83de8d87 0x49411886c3047e 0x7bc0a184bf03ae)) (q (w 0x1fca1efc1c703e6 0x1ccc4b784171446 0x272405e81550ae6 0xf7c42e87fb0cf6) (w 0x49c25f81d7024a 0x71c0f981ef0286 0xf7e0e381ef138e 0xa1a33dc0510ebd))))))) (q (q (q (q (q (q (w 0x59c4b784491446 0x1ad409381330ae6 0x192c0aa80811082 0x12fc0ed864d024a) (w 0x59e1ef86090cf6 0x13142da82130a79 0x12fc252816703ea 0xf7c04085a700e6)) (q (w 0x59e21d80650b4a 0x7bc0f986c310b9 0xe6409c4213838e 0x10ee26785ae87bf) (w 0x153c2b080f10a55 0x12fe100876281e3 0x1752262c0ab14b5 0x6b40a945d588ee))) (q (q (w 0x13c608a84f082a7 0x1942163c469058d 0xadc156464d88ce 0xde626f8378855b) (w 0x61a019c1170065 0x136410d425384a6 0x137e23a86e88437 0x1032128c25103c5)) (q (w 0x37413f440d804e 0x77619d81dc84ff 0x232061c0650185 0x133436d408d896a) (w 0x93e12784de8ca3 0x9fa26fc0810cbd 0x133c023427f81ee 0x30e23b80c2808f)))) (q (q (q (w 0x1622177c16305dd 0x5fc2304589899e 0x197e184817888c3 0x19ee301889705a5) (w 0x67a35ac4d309e9 0x13d208ec11d0a22 0x744d8419f8cc2 0x14462698598803b)) (q (w 0x16a4361c7e90b55 0x1b6611d85aa8d8b 0x23b20bec17d01a9 0x16a236dc8dd029a) (w 0x72c25146e989a2 0x5043dd46ef8642 0x4b403482508e3f 0xf361e685d28e5f))) (q (q (w 0x1f9a399c07514cd 0x1d402c473b8c22 0x1b1e26886c68e97 0x11ce2e284730bdd) (w 0x109a147c2a1051d 0x1d662c8861708ce 0x1d7e225899b08a5 0x16a23b0c0010b55)) (q (w 0xd5c40b4763931a 0xd6415747898476 0x109432e47918b56 0x14f42d387910172) (w 0x23443a8806701da 0x9c05c868d0cba 0x1094013892e884b 0x16c423385ac884b))))) (q (q (q (q (w 0x1a34044865c8ea3 0x15ec26c858c8113 0x3fe07f85aa8af7 0x16922c6c4d30b21) (w 0x15ca170c5b105c2 0x14842be465d91a6 0xa7602d829c8f23 0x13b23ccc1b50f51)) (q (w 0x12ec4c347a188ea 0x99a25dc1c90642 0x75404a40a5814a 0xc24400409b8136) (w 0x99e3b485b083ab 0xb061a082c10665 0x97c2f684330c1d 0x10ce0e489548683))) (q (q (w 0x231a307c3fd0925 0x129c27f43138626 0x1eee2be85b50a7a 0x18441b182930a39) (w 0x1f0e52982690f83 0x15cc06e860b1299 0x252c076824f0cb6 0x10f232dc5a507ae)) (q (w 0xecc05c854f085e 0xcec32d8619116e 0xd1400b85a507ae 0x1474169857d02aa) (w 0xa4c175800108a2 0x18441b1836f08b2 0x16943e185ad06a6 0xfdc23a860485d7)))) (q (q (q (w 0x1e1a1a2c57d0ae6 0x3b4340445980e2 0x97c3c783508cb7 0x15cc09684390f6a) (w 0xb3c22946818afa 0x8bc02b83510e46 0x16b407586810b5e 0x205a340c48d0802)) (q (w 0x143c40c85b106ba 0x1a642d5853d01c2 0x1694016810f0216 0x1a6607280ed01d6) (w 0x1a0434c87770f01 0xfac2d5468186fa 0x8bc02b87a507e2 0x13d21f5c5a501da))) (q (q (w 0xfac2954777910e 0x394340868d0042 0x58c3bb43eb81d6 0x135e26b80650d1a) (w 0x199c1f882d90db1 0x247c1a984030892 0x93c2d686990a32 0xfac0aa84d70ae6)) (q (w 0x5c1be848d0afa 0xdf607280ed01d6 0x61a1f5c1610311 0x15cc1f585af08e2) (w 0x29445368127031e 0xdf400b806502aa 0x11dc1a143f181d6 0x1a06041881e89af)))))) (q (q (q (q (q (w 0x29440e283eb045d 0x71433143eb8d02 0x29bc1f885a90c76 0x20c10985b307d6) (w 0x169419187d087d7 0x1a060e588ac87e3 0x163234cc07f0b01 0xb22340c3230d02)) (q (w 0xd0416446d98fbe 0x1c7442c813704ba 0x1a6436c83fd08f6 0xc8c39583970516) (w 0x5c01080b90d56 0x3b43b942c98576 0xb24295885b0946 0xe241cc83f10b56))) (q (q (w 0x1b6427c88288593 0xb241d583f1002e 0x742164c3890516 0x16c427b83418e3a) (w 0xfc41c482c908d2 0xb261fe88911102 0xb241c4c5a109e9 0xfc415d80650172)) (q (w 0xfc605c86988593 0xb261f886810591 0x1b621f8c28b0db1 0x1c1c2d285a1002e) (w 0xc8c05983970516 0xfc2340c4050676 0x1c1c1cb85a50b42 0x101419d80170646)))) (q (q (q (w 0x1dce1f0859087e3 0x1f0e20287b58b42 0x18641cc858d0471 0x2f42c887c3052e) (w 0x153c1f8809f0646 0x168427642398d02 0x244a340c40507e3 0x15f423d81b300de)) (q (w 0x183c42c87070946 0x8e42d683fd0646 0xb242b080650676 0x13c30785808473) (w 0x8e42d383fd1216 0x19438383888f87 0x1f0c11c85a7063a 0x18641cc86ec8713))) (q (q (w 0x164424f8723094a 0x153c05e8053009a 0x169c18e83890166 0x16321c4c7c30472) (w 0x163230cc389017a 0x1864383802f116a 0x8e42d3831d0712 0xb2637482398592)) (q (w 0x13ec2d584ff102d 0x171c3a884a50a7a 0x158424f857d0592 0x1fc03a804f0102) (w 0x13ec36142c98642 0x1d4427a438986a6 0xd3403280f50712 0x18663d0857289ff))))) (q (q (q (q (w 0x16b427f852b004a 0x16a433083210e46 0x13fe164853d0472 0xbac2be87510b8d) (w 0xdbc1b485ab0002 0x1c8c15d834d09fe 0x8e433083210592 0x4302857c85d7)) (q (w 0x16ac3ac85ad08ea 0x1cb427fc5ad0b52 0x9c2b9886f07ee 0xd3411c82eb0ac2) (w 0x1c8c1a882cf04be 0x1bba175c3210592 0xbac0b388b5068a 0xd44391825f0576))) (q (q (w 0xb262d683210592 0x8ec17383890b61 0x14ac1a985ab129a 0x16d427d87ec85cf) (w 0x941a982e70ece 0x24541a684a5004e 0x14c02a804d093e 0x16b411c85a90592)) (q (w 0x13fc531894a85cf 0xfdc2b984fb0b56 0xd3412f83530926 0xbae02a804d06a2) (w 0xdbc2d580350fd1 0x16c430985b506ce 0xd34252835305d6 0x14c02a804d093e)))) (q (q (q (w 0xb9c11c85a90592 0x11ac0f542c98b5a 0x129c0da849683d7 0x1064263861a85cf) (w 0x23344bb825c85d7 0x2d4371842e868b 0xac41c743898726 0x243418e830511f2)) (q (w 0x1c1c45e8450860b 0xe3e18b8297065a 0x25cc1c485530a5d 0x16ac1c783ff0e2e) (w 0x1eb43f84389862e 0x27c1f1449787fe 0xcb43838451093e 0xe242c88497052e))) (q (q (w 0x16ba1c4c31705b2 0x134c2678591071e 0x1fc01443898712 0xa618a82d706a2) (w 0x1ac41cd83db0a79 0x9a420083890b52 0x13ec2d5848105b2 0xe2637384f70b6a)) (q (w 0x63c20e82c90801 0xe2416b8029004e 0x114417c86e7090a 0x16ca014c4810896) (w 0x13342c885a9071e 0x16d216bc4d309a2 0xb644a6838989d6 0xe3e27b84fb0b56)))))))) (q (q (q (q (q (q (q (w 0x13ec2d582d90f11 0x404458853c87b7 0x14ac2d5810181fe 0x13ec1c783db07c7) (w 0xf6c0768628871f 0x1e4224bc38f0042 0xd5c19d85ed0002 0x131e2b085ab0b6a)) (q (w 0x16cc2c884a70d9d 0x13b444383fd0de2 0x4d450d83f70afa 0x12140cb84c7081e) (w 0x13ec2da849704d6 0xbe419d84f70912 0xb0a207c38f0602 0x1142244c3191092))) (q (q (w 0x1684443841d031e 0x16a427284d109ea 0x1204032840f0912 0x125c217826b090a) (w 0xbe419d84fb05fa 0x13dc1c4838f0602 0xe3e16c84fb0b56 0x14bc1cc82c30aa5)) (q (w 0x1d8c16c85ab063e 0x16ca207c2d90b56 0x134426685a9060a 0x169c27d840e860b) (w 0xd7411d440f871e 0x131e1f1894c892f 0xbf448c86b10069 0x169c20780ed098e)))) (q (q (q (w 0x16a21c7c4fb071e 0x10bc207c38d0912 0x2ac37b44c780ca 0x103e032840e89cb) (w 0x3f429e86b50cb5 0x1aac263840f0a9e 0x16ac17c830105fa 0x103e032838f09f6)) (q (w 0x103c29581011299 0x14f2080c4fb0b56 0x4041ed440f892e 0xa4165861c87b7) (w 0x11c423a85af0b5a 0xb2e276838f0ae6 0xb5e26782d70b5d 0x253c03f84810596))) (q (q (w 0xc1427642cb89f6 0x13ec16586e70d56 0x13ac2d342cb871e 0x16ac16c82cb092f) (w 0x40427b85b509f6 0x169c18283d48597 0x16ac16c85a509d6 0x40427b85b509f6)) (q (w 0x25a2182c38f0ae6 0x16bc014852f052e 0xb5c2d384f508e2 0xb6418286e707b6) (w 0x15cc27d85ab0902 0xa60808065071e 0xa601482cb0ac1 0x16a42d980bb0d31))))) (q (q (q (q (w 0x134c26884cd0b22 0xb2e2da849709da 0xc444258075081d 0x16d403287cb0b52) (w 0x1aac1658561092e 0xa417c82fd0b4a 0x16ac2da838f0202 0xa616c84fb09ee)) (q (w 0x4061ab87c70b69 0xb2e2d4830b06f1 0x1d5216bc2bb02cd 0x7c60f881f302a2) (w 0x21ba182c57509d9 0x13442a143118526 0x192c11189da871f 0xb5c4ff89af052e))) (q (q (w 0x2f453743db8c12 0x131e3388400892f 0xebc04684cd0bc9 0x20f412385f90f2a) (w 0x4943fa84c710ca 0xe544d280570f56 0xf6c24b8161072e 0xb5c4ff89af052e)) (q (w 0x163416b89af017a 0x144026870685af 0x13fe0d9865087b7 0x1e2a2a1c47709d9) (w 0x23ec46545e584be 0x4841a545f99172 0x1816093864c8697 0xd0230dc25f02f1)))) (q (q (q (w 0x9ea1a0c4930646 0x4ea314c41b02a2 0x25a09dc145011a 0x1540258a030dae) (w 0x16402e8a028c97 0x2704226405d8c96 0x1936011861c8c97 0x972261c4c30a49)) (q (w 0x1e5c3d746518552 0xa7c00882b88cb7 0x194613486508023 0x177a338ca2f0b51) (w 0x4244cf45238a46 0x5c0c685c08d33 0x170602b829a831b 0x15c4ff8707135d))) (q (q (w 0x1b0e1ab843c8d6b 0x7ba128c12d04a1 0x73433946cf8412 0x65c20a82d48dc7) (w 0x1bb605b85f8882b 0x8ea377c26505e1 0x107236ac2bd0daa 0x22120a0c14d0282)) (q (w 0x5dc4da42e985d2 0xfae05b83ea883b 0x64c4d4841d0451 0x10840c64229826a) (w 0x63623482e51026 0x1a441ed82cb0b65 0x6840bd828b0056 0x99a0bdc56113f2)))))) (q (q (q (q (q (w 0x1c1c2d2802b0352 0x127c1ad8a430716 0x49410181d70b6a 0x1cc2d3853d02f6) (w 0x13403e80510102 0x19435081930496 0x26a44f48591026a 0xe5a0bdc67300ce)) (q (w 0x1544383847b0892 0x5ec0268051026a 0xfcc2d3417b8ce6 0x80c34b838a8407) (w 0x4d42a8806702f6 0x19cc039853d00a2 0x5440f4869e82f7 0x4d40dd8933042a))) (q (q (w 0x12d42d3808502f6 0x122c16385b083d3 0x97c135852b04ee 0x65c34f80170042) (w 0x54412585a5088a 0x85434687bf0e3e 0x13c49981cd00a6 0x4d425a81e90ac2)) (q (w 0x6320f4c08502f6 0x1ac1c5418d8336 0x169401387070ac2 0x6842d8852b031a) (w 0x57c39381930d72 0x15c4998207024a 0x5ec09a81bb00a6 0x7a42da89e90b4e)))) (q (q (q (w 0x16a20cdc5a707e6 0x6342d287070932 0x1a840d083f70a56 0x49410485b10c52) (w 0x15c49986b91476 0x6cc09a81bb00a6 0x183452185b302f6 0x14f42d3857313d2)) (q (w 0x268a0f4c5730336 0x278c0c981cd040a 0x4d40cd853d03d2 0x5ea0cdc57302f6) (w 0x6ec09241e98392 0x6342d2420382f6 0x14ac02780570f02 0x80c0d181a10b62))) (q (q (w 0x636306817b0d42 0x18340c681bb1475 0xa4245418d82f6 0x11142a284690b62) (w 0x1e043df81510b4a 0x7340af8a5d024a 0x6344f18193009e 0x5ec0f48a430336)) (q (w 0x15cc09a89e90b22 0x4041cb899682a3 0x13ec16785a70b56 0x18a4356825f1236) (w 0x1302080c9e3026a 0x854080847b0fb2 0x10842d981350b6a 0x7d40a884030cb2))))) (q (q (q (q (w 0x14c2b989e3039a 0x18e4214410180ae 0x77c080817b896a 0x27fc2d7840500ca) (w 0x145c02781510806 0x4d436e81510806 0x7c2080c57302a2 0x574110822511fe)) (q (w 0x100c32c81350202 0x1822080c57302a2 0x18f20c6c50903da 0x1efc0c6816900e6) (w 0x100c08086731352 0x4062b9813502a2 0x101403281df02f5 0x54420189ff0b5e))) (q (q (w 0x1e7c2b041018202 0x1cc03e85a70a7a 0x1ab412f85b50102 0x5a62b981510806) (w 0x10a40bdc46509d9 0x10140ef8169096a 0x54420189ff0b5e 0x1ae431c85b082d3)) (q (w 0x5a44878673039a 0x1944ff81010326 0x5442d78573026a 0xb5c31c85ae8203) (w 0xaf20b4c06502a2 0x16d41ad84c107de 0x14f40b485b109ee 0x169c033807303ea)))) (q (q (q (w 0x72425d86731352 0x5a608081510ae6 0x4d408089a10055 0x17ca0b4c1690ae6) (w 0x5bc0d8871f0292 0x4d40b481970d42 0x7542d3418d8ae6 0x1f42a889d90ac2)) (q (w 0x19cc2da853d0dba 0x6f427b81d70402 0x6344f181a7024a 0x5a4350819702de) (w 0x4040a88573026a 0x5be21d84f482d3 0x1940d485b108ca 0x5a40a885af0ae6))) (q (q (w 0x94443816e831b 0x5440b4818d032e 0x5a60328573026a 0x63623c846b0ea2) (w 0x2920cdc0650bfd 0x19f42d940a5873e 0xaa4007876e8377 0x242c2d941d585da)) (q (w 0x80e1a2874c83d3 0x16ca103c0690a79 0xfdc24882098946 0x49c3f042218612) (w 0x99e19884ee844b 0x492154c0650719 0x58c46282191146 0x5be032816e858f))))))) (q (q (q (q (q (q (w 0x16ca165c8350b65 0x13bc44d42e5922a 0x72c249849d0fe2 0xe2e34e84ec8663) (w 0xe362d784db0b61 0xfc0ca81730ca5 0x944c182f70066 0x15cc2d280ed01e2)) (q (w 0x10bc077846b08d2 0x13ec019c5b109ea 0x5ce21784d300ca 0x1d72019c0650065) (w 0xf9c1d6874f000a 0x16bc2d4823913d6 0x164401984cf09a2 0x3bc07880ed02e6))) (q (q (w 0xce21784fb085e 0x15221cfc8b90ae5 0x133c2df43ef899e 0x98426785e8883b) (w 0x5cc2c8441d883a 0x10a626a85b082e7 0x124641484ad0a49 0x16ca144c1a30511)) (q (w 0xc742d944998d22 0x6f60de85b2863b 0x16ca24ec49d0b65 0xff42d9449b8936) (w 0x127e24684b087fb 0x100a0e5c1cb0b65 0xc5c2d94403891a 0xc6e18d85b2862f)))) (q (q (q (w 0x16ca191c3230b65 0x71c2d943218642 0x128e24684ae838f 0x16ca0e4c1c90b65) (w 0x123420044ad8c5e 0x12be38e85b28803 0x16ca0e8c1d10b65 0x20a42d944b18cd2)) (q (w 0x133e41185b28983 0x16ca26ac7170b65 0x20ac2d944db8fe2 0x145e3f785b28a13) (w 0x16ca292c7b30b65 0x224c2d945499106 0x17a640385b28b7f 0x16ca2f9c48d10a9))) (q (q (w 0x12344c545ff90ae 0x18a644d85b28c1b 0x16ca317c9770b65 0x20542d946358c6a) (w 0x194e4c785b28c73 0x16ca32cc7a70b65 0xef42d946699082 0x16062c085b2877b)) (q (w 0x16ca33ec9c70b65 0x24dc2d94691938a 0x1a7e45d85b28d3b 0x16ca350c9eb0b65) (w 0x14a42d946ad93e6 0x1b2636485b28a53 0x16ca249c4930b65 0x22742d9401b8036))))) (q (q (q (q (w 0x1bde3eb85b28de3 0x16ca0e0c1c10b65 0x1a542d945fb8bf6 0x31e24680c68d2b) (w 0x16ca38bc73d0b65 0x12ac2d9466f8cde 0x173e24685ce8957 0x16ca137c48d04dd)) (q (w 0x258c2d946978d2e 0x1c7e42e85b28e3b 0x16ca0b3c1670b65 0x12344d742138426) (w 0x1c9e24689fe8e47 0x16ca254c4a90b65 0x1234247433d867a 0x15ee246857a891f))) (q (q (w 0x16ca187c48d061d 0x183c2d944bb8976 0xd161a285b28c1f 0x16ca39ec7f90b65) (w 0x123426342398472 0x1d3645a85b2898f 0x16ca189c3130b65 0x277c2d944338866)) (q (w 0xd061a085b28eab 0x16ca261c4c30b65 0xb242d947599342 0x1ad624686b48593) (w 0xf2a080c48d0201 0x80c2d943cb891a 0xcc619885b28407 0x16ca019c0330b65)))) (q (q (q (w 0xa4c12e448d8922 0x18fc2ca875f0923 0x1876013861c8b67 0x13b22cac59509e9) (w 0x23d42d4475d88de 0xf021bec37d0b42 0x32c39583e5125a 0xdf427643e59066)) (q (w 0x77c11780570d1a 0x120a1bec07f016e 0x49427685f113ca 0x2dc03f868d037e) (w 0xdf40b1840302ba 0x76406482468ebf 0x1d7c115805980b2 0x2dc03f815d0d1e))) (q (q (w 0xeec00840c986fa 0x97423f8485145a 0x206c27d841b13ca 0x8ac27685f10906) (w 0x100c064831500ae 0x5740b1863b031e 0x3ac010868d06fa 0x162008c0b700fe)) (q (w 0x72c314832102ba 0x1fc34780110596 0xfac2be4011816e 0x15c1f240118022) (w 0x1d3445c88cb0e46 0x2dc03f868f0876 0x18743bb40118022 0x1644269877100fe)))))) (q (q (q (q (q (w 0x2e449540598022 0x1cb440c85aa8193 0xd341a980e507d2 0x42442d85aa86fb) (w 0xc840da87a90a9e 0x841f4852b06fa 0x442c880eb01ca 0x153a1bec61d0b4a)) (q (w 0xdf4055860f0f32 0x442c880c90b52 0x213202cc05900fe 0xd5c2ee437d81da) (w 0x18406c43bb8ba6 0x366238857280c3 0xf962f385d10ab5 0x292a1f4ca0d0bad))) (q (q (w 0xea44ca43eb84ae 0x17460298970890b 0x83a31dc2ff07e9 0x1544b8420f83a6) (w 0x1d8e03283428ebf 0x27723b3c2950f91 0x11f4245477187fa 0x9417c82d3082a)) (q (w 0xe9e1d385a6882b 0x11f608f815d0da5 0x1b4e29e878d0b55 0x7a4249804f0b01) (w 0x16ec2ed85c483d3 0x1da42cf47778b72 0x135c29f45938b26 0x171406386e489af)))) (q (q (q (w 0x162a063c34308ee 0x129c342434388d2 0x14340c789008a7f 0x69c09246e5816e) (w 0x110405f47698be2 0xe43a2828b084a 0x121c0d8810f10c6 0x106c0a680b70c6e)) (q (w 0x2fe2018027032e 0x2574033871b03c5 0x9c2c780b701d6 0x18942d8448780ca) (w 0x121c03284f70b5e 0x231205fc0bf024e 0x864243c125016e 0x2fe01380bf02c6))) (q (q (w 0x100c0138245032d 0x49c0f1857c848b 0x257438d8065048a 0x3ac3538067096a) (w 0x169c05f8027016e 0x100c23d402793de 0x127c26540bf82c6 0x1c3413584fd04b2)) (q (w 0x3940a681410212 0x17e402781250d72 0x2dc4da88b9118a 0x64c013847b0806) (w 0x121a05fc027017e 0x2fe05f8131031e 0x1c9c39180bb0bf1 0x13d437688868283))))) (q (q (q (q (w 0x9c032823d0282 0x65c3b484f48283 0x49410c81310e4e 0x50603280270282) (w 0xf2a0a6c38d0b69 0x1b94311419380ca 0x9144438193048b 0x15cc05f80270282)) (q (w 0x2fe1e985de804f 0x45e17b811707e9 0x16420a0c3890b55 0x14444f42458e4a) (w 0xf2e51c84f48713 0x19426b80c70af9 0x175c5188906818f 0x121e0e6895a87a7))) (q (q (w 0x25c225ac07f0c39 0xe6c3db44d78fba 0xff4427834489eb 0x1a9e435851c8c3b) (w 0x196412e83350405 0x80e1fe84cf105a 0xa5c28c82690d4d 0x133e03a83bc866b)) (q (w 0x14da32cc4210e1d 0xd9c28c46a787fa 0x1bb61fe891e8dcb 0x1c9c391829712cd) (w 0x14402786968e1b 0xba41af470f8d1a 0x7a61fe81e885d3 0x136a0cbc1a7032d)))) (q (q (q (w 0xb5c27647258392 0x146430086668ed3 0x1e2e05e8a708f13 0x22a4226818f05a9) (w 0x9642f485170532 0x13e421b898504ae 0x6ec50c814709f6 0x18e20a3c3fd122e)) (q (w 0x1d540b281c90246 0x6ec0a3813507fa 0x22a428b412389f2 0x48c24c894312fa) (w 0x28640a3872509f2 0x99414c412387fa 0xff44a1869f04ba 0x6543ea41478246))) (q (q (w 0xb3c27d8463133a 0x1a7c24c81c90532 0x136c12c81231286 0x51e27c83fd028e) (w 0x9aa14cc2650921 0x10de27c84c10642 0xff414c87cd04ae 0x4a2248c5090246)) (q (w 0x72c27c81c90332 0x136c3e684fb059e 0x1424248825904b6 0x4a60a3812307fa) (w 0x96c248c4fb0bd1 0x14260a38129088e 0x48e28484370245 0x4a422382570921))))))))) (q (q (q (q (q (q (q (q (w 0x13e42594437828e 0xc443aa81370242 0xff428b825d031e 0x111c21b81230cf6) (w 0xc4628481470252 0x111e09084310965 0x106c22384ab04f5 0x48c42783110a2e)) (q (w 0x5d4284843704ba 0x48e1fe81470252 0x702094c131032d 0x5dc0d741479456) (w 0x2c412041758efe 0x60c0ba8121023e 0x13ec08a800f04ae 0x456007811501ae))) (q (q (w 0xfd20cbc48f0b4d 0xc841a641af875e 0x17e18a805e84f7 0xc461dc832b0e7d) (w 0x14f429580f50ac1 0xcae3f4858481eb 0xee62d583571295 0xa1628c828510cd)) (q (w 0xebc05784e50725 0x111e09186b2886f 0xff438e86590939 0x78c0d981270876) (w 0xc4c26041e183c2 0x130a0f1c3fd0642 0x78e0f1827b0642 0x9ee2d587eb0b51)))) (q (q (q (w 0xd02182c1830609 0xc8c14d431387fa 0x12461228676891f 0x172a24ec0650ed9) (w 0x19418744b38a46 0x47c0d388c2861f 0x1f9c0a780968987 0x44e02d83690226)) (q (w 0x53e11f81610a19 0x86610c826f0055 0x1d22137c0650b29 0x18fc27644e58c36) (w 0x138418c825c8a13 0xaf2270c8490726 0x1bc11d82bf857e 0x15dc09185748a2f))) (q (q (w 0x42c01180e28a47 0x165609a875881c7 0x27b22e5c07f03c5 0x1944e54107820e) (w 0x186e1f387188bd3 0x44c003827d1165 0x196603a80078fce 0x61a33bc0750699)) (q (w 0x1940f2418780ca 0xf1e03283c683cb 0x1afa1c2c0650709 0x1940ff46bf80ca) (w 0x1a1e032868683ff 0x1a22312c0650c49 0x1942c9468980ca 0xf2e03283ca8b27))))) (q (q (q (q (w 0x7820cfc065033d 0x2c4337406580ca 0x17c62f884ec83c3 0x13ce18e84f30725) (w 0x22fa21fc467087d 0x77c02c40f781ee 0x119e27d894c80b3 0x155a337c2c50b21)) (q (w 0x5e42c4455788ca 0x13962f184e48b13 0x217a2f1c31d0725 0x9446d41c7838e) (w 0x843134719826a 0x3f42a78a5901da 0x1c7631b85a481fb 0x2141eb80fd0069))) (q (q (w 0x1c96042803481fb 0x1aac36980230c4d 0x3f4392808501da 0xf5c04287f707ae) (w 0x11a438e857281fb 0x22ba313c5b108d6 0x14f407f894d01da 0x1aaa38ec3d701fa)) (q (w 0x1c7407e853d08b2 0x116622c85728e4b 0x3b431b82430ae5 0x13a43bd473f8e4a) (w 0x1c4071809f0c1e 0x260407e853d0b52 0x169c01182d30516 0x1cfc17c86a504d2)))) (q (q (q (w 0x16a2071c7250e3a 0xc8c0e842d38552 0x1c9603781e48d4b 0x3222f5c06f0bd5) (w 0x142c27640c980fe 0x1cfe23b82a88a17 0x17622b3c2a90acd 0x243a2dcc5b908d2)) (q (w 0x6d437d45d98dc6 0x1bee4f185728dc7 0x1db62d480a90b21 0xf2a0d0c1a11299) (w 0x7344b8477b842e 0x120c27641cd83ae 0x171e06c85c683af 0x153a2e8c3210ba1))) (q (q (w 0x1cea07dc52b01f6 0xecc424877f800a 0x3540e7817c8f1b 0x16c18f874b0f1a) (w 0x2534217803501da 0x19da0e7c42f0166 0x19de18f80ef06d2 0x19dc161c3af0585)) (q (w 0x3b434981cf063e 0x3a603c80e8839f 0x8c2d284770a89 0x1e1c2b9859101d2) (w 0x2134369807901fe 0x52c004407981da 0x14f2004c03b007e 0xdf407686eb01f6)))))) (q (q (q (q (q (w 0x3b4375403b80f2 0x3b403f875681d3 0x164434b87bc81f7 0x45402a805305ca) (w 0x6c27d835f0e5a 0x3ec03f86470ae6 0x79c2da40e981d2 0x3b442682450b52)) (q (w 0x153c4ca85b4822b 0xd9c08a41e78b22 0x3b43c980fb01d2 0xd7c35782fe81d3) (w 0x1e40e780e905f6 0x144c276403b8076 0xc0c074c5b100f3 0x1f9c089824881f7))) (q (q (w 0x3c41b480ed00ea 0xec07d811381ea 0x45640785ae81f7 0x34a0c8c1910ae5) (w 0xdc12e82b10e42 0x1d407687e70222 0x17540b4403780b6 0x183c08a42498cde)) (q (w 0xb6412f826d0492 0x73c3b685a50b52 0x8c4069836d0ac2 0x184415a860101b6) (w 0x10bc01a805b01da 0x1541a8803b01f6 0x184430082b501a6 0x3b403a805b006e)))) (q (q (q (w 0x3ec4a6842f006a 0x3ec01a86b10076 0x1a1c2d840378076 0x184428c80fb8b5a) (w 0xd44a682ed05f2 0x44a08ac0370076 0x45401b803b05ee 0x44e1c48728806f)) (q (w 0xda408ac3f5076a 0x3b407a894d01e2 0x44c1da81728493 0xec01b80ed07ea) (w 0xad6192857284db 0x15ca176c60b10f1 0xbb42d742fb804a 0x13b423a846d0ae6))) (q (q (w 0xec2d680370492 0xbb412b877e85db 0x924076826d085e 0x16b2136c03b006e) (w 0x6a427e42ed8c32 0x3b41768025007e 0xdb41b1825d001e 0xda421780370492)) (q (w 0x90201fc03b04da 0x940ba8121023e 0xedc00781d501ae 0xd7c08a417584ae) (w 0xd407784fb02ea 0xec0768249007e 0x13bc34e403f806e 0xfe01f83f0822b))))) (q (q (q (q (w 0x13b20eac07505c9 0xc8410584010b66 0x2641a68111012e 0x13dc03a805b0d62) (w 0xd4217894d06de 0xec076803f09f2 0x127422885ae807f 0x3440e9812502e2)) (q (w 0xd3404b800300aa 0x16c03a80ed0fce 0x2662d281cf0b52 0x6a41a986330915) (w 0x5c62da84a709fa 0x5c42b984770ec5 0x169400d809906de 0x3c15b82ab0f12))) (q (q (w 0xdc0e783b504ba 0x44200dc03f0d62 0x1d742d7409986da 0xe120b8c5a50c1e) (w 0x19cc16241d388ee 0x16940b881d30ae6 0x225411885910b52 0x34c06d809f00a6)) (q (w 0x26412e801b001e 0x1ac403a81cf01da 0x1a00dc05b007e 0x3b400d894d06d2) (w 0xec0b980750076 0xfd42af8172800f 0xfc01b803b01da 0x2660d485728037)))) (q (q (q (w 0x117a06dc4690b61 0x48c14f82b902fe 0x169406b80db0ec6 0x19ac00784fb02ea) (w 0x3bc07a801b06be 0xdc01f8007006a 0x163407681cf0076 0x18c11e80d0800f)) (q (w 0x3411f829c8037 0x10bc01a800701da 0x52436f400d929a 0x34c09280030e66) (w 0x2c403a805b0036 0x10bc01a800701da 0x17a00dc00d129a 0xc12e8125037e))) (q (q (w 0x2c403a805b0222 0x6c00786110e76 0xd4217894d001a 0xed2001c00701da) (w 0xfd404a805d000a 0xbfc02a80570096 0x3b403a86b1069a 0x360018369000e)) (q (w 0xda4006865901e1 0xfd2006c00301da 0xc8418a82ff1326 0x62c017401b869a) (w 0x44c13e876f0c36 0x8bc1fa83b5019e 0x8c400d80510692 0x1c05887a50456))))))) (q (q (q (q (q (q (w 0xc07684f90b6a 0xde00680ef01ea 0x128c27186970b5d 0x196c17f8339094a) (w 0x14401b82f707ce 0x8ac118801b008a 0x2c44f385b10f4a 0x13e42da84fb000e)) (q (w 0x3407780f501da 0x1e04017401b8006 0x184c1c685ad1172 0x1141188971094e) (w 0x2406b804b0092 0xfb43ad800f09e2 0xd4c1b2866b06be 0x2c44f385b10036))) (q (q (w 0x3d427c84fb0b6a 0x1c076800d01de 0x3b4003868f0006 0xd3c30f83508007) (w 0x2631b8572800f 0xaf2006c0750f01 0xb641ec82d504be 0x6e253862a801f)) (q (w 0xd32017c52709d9 0x1a7201bc31f00fe 0x68c2b9403b8e0a 0x1160ae8572807f) (w 0x15ca02ec8a30ae5 0x6cc110405f819a 0x25609681ab03ca 0x7fa066c7bb0b55)))) (q (q (q (w 0x15ca068c3fd0bca 0x8fc0e040d3858e 0x1dc42b940d7828e 0x44618584f481b7) (w 0xa9a089c5330ae5 0xa8c1d082dd04aa 0x15ca0a3c8190476 0xafc275415d92ce)) (q (w 0x5d635e84ec82e3 0x165c0bfc4570fd1 0x17bc23685f48317 0x68e0d1847c8357) (w 0x16620e7c5570ab1 0x6542b9418b8316 0x16ac1cd820c832b 0x67c27485910152))) (q (q (w 0x278c2e7879c83a7 0xb020ffc13502a6 0x2a40ff857d00de 0x119c01a85910616) (w 0x3740e980030b4e 0x11dc2b984e90576 0x74a0ffc4fb033e 0x14404d41d389f6)) (q (w 0x1426088dd024a 0x23bc12c862f0856 0x14404b409b87fa 0x1234031848706ea) (w 0x26c329842d024a 0xd42d783fd11de 0x13ec019800301da 0x3740ff81d308ce))))) (q (q (q (q (w 0x11dc2b9846f0576 0x170a031c5a9033e 0x2884168409785ea 0xde411d828b05b2) (w 0x141a04dc3570616 0x67e28c809706a6 0x67c27d817f0b31 0x13ec48d818a82ff)) (q (w 0x100c2ce80d9026a 0x18c15485a502fe 0x9ec184887a82ff 0x25e04b80a90e46) (w 0x25c2d3809b0c59 0x16bc2388100812f 0x16940bf85b5012e 0x14f204bc0630552))) (q (q (w 0x9a42be86e30f82 0xb9c2be409b8a32 0x108444740a98b4e 0x26c1a9840310ce) (w 0x16442da80a90a32 0x18c15485a5012e 0x26e03185a4812f 0x974132842b1431)) (q (w 0xff442781c909b6 0x1fa427d85988153 0xc24006417f86a6 0x199c1f5828b06f2) (w 0x1572006c5191112 0x13ec2d5800d0736 0x25c28c861d02fe 0x11fc24c400d8136)))) (q (q (q (w 0x6ec50c82d5031e 0x12344f28124812f 0x99412e809b8636 0xff442788ef012e) (w 0x25c04d86e6812f 0xcaa04bc3fd11de 0x176c2d5409b8cea 0x169c27d817f8b6a)) (q (w 0x1c24433400d801a 0x342d4419f8a32 0x169c2cd85aa801b 0x1c8c3b684fb0006) (w 0x16ba0ddc00d0b52 0x6ec16b80a90d12 0x37423387190ae6 0x74e031800d0b4a))) (q (q (w 0x135426d819902f9 0x21bc307805b0532 0x25e1fe8097122e 0x940d487370829) (w 0x16bc2e381ff85f2 0x13ec01a8661012e 0x74c2be81bb0066 0x3407684670b4a)) (q (w 0x185a006c0dd00c6 0x14642d3406388d2 0xba204bc35306ae 0x1e20ddc51904d2) (w 0x63430b40798e46 0x82e351851883a7 0x82c30882d91109 0x17ac2d3851904d2)))))) (q (q (q (q (q (w 0x14f430b84650b5e 0x16ac0e9857d0dc6 0x82e03c85910b52 0x1a120e9c1d30b21) (w 0x169c50f87e30972 0x185c23285af0376 0x82c0e9857d036a 0x1e62c885a900f2)) (q (w 0x16c4391818d09d9 0x14fc2be418d801a 0x1e400185a7031a 0x16a42c885b50b62) (w 0x4d436e4079801a 0x48c27e418d804a 0x14f203cc00d00f2 0x5ec2d741d38122))) (q (q (w 0x3433085b100f2 0x1e651c8592801b 0x1242105c9e10ae5 0x83638883991092) (w 0x167a110c8490e21 0x4e42d3423b877e 0xa5c1cc87890483 0x150c2d242498e22)) (q (w 0x206a136ca3904ab 0x20942a78849103a 0x15f40da8a39094e 0x16d400687130b22) (w 0xd5c28b84ec84f7 0x15f413d827d8b4e 0x16ac2da826d0202 0x1a0a13dca390b4a)))) (q (q (q (w 0xa76308829980ea 0x5c6037817109d9 0x15f4066829d04f9 0x9ec14a82550202) (w 0x16ac2da800d1472 0x134c12a427b8b4a 0x5a40b8857c84fb 0x169c269835704fa)) (q (w 0x1644006827b0406 0x5c62d285ab0b6a 0x5c42d884690795 0x5042d342038b4a) (w 0x16ac170800d03d2 0x8320a0c20302e2 0x16d20b8c2970dde 0x340a085ab0492))) (q (q (w 0x7a61a1857e8283 0x21da101c3230981 0x1c4c106c74f0cca 0x11a41f04249852e) (w 0x5042d284fb0b62 0x340a082490b22 0x99417982d08283 0x9ec424871284f7)) (q (w 0x122a14ec29704fb 0x13b435581a90e6a 0x16c4253842b0602 0x25341cc8849078e) (w 0xa7e2d285ab01ba 0x354028800511b1 0x16c1c984e102fa 0x253401a80ed0166))))) (q (q (q (q (w 0x3740b98a39053e 0xa7400681410b6a 0x5044a68173001a 0xec4101400581ba) (w 0x3740b9800d0b7e 0x3a2002c0050282 0x1c4451c800509f6 0x1406e8173075e)) (q (w 0xebc2df800d0282 0x3740a08173000a 0x16e0c98005801a 0x13b206ac34714b9) (w 0x5ce3938141910e 0x11940c9417d800a 0xa7623881928407 0xa7e2d781018202))) (q (q (w 0x67c31880750e35 0x140c1d1419f8b6a 0x9cc3608139046a 0x28406f85210c2a) (w 0x122412e40df86ae 0x20641d28271046b 0x153c1ab82370a06 0x6d4023427181be)) (q (w 0x97c32f4047894e 0xa441d9851d0722 0x153c059827104b6 0x1f8c2be85b501be) (w 0x16c0cf85a7008e 0x100c14f857d036a 0x16d42c8800d02fa 0x11e2d580050b5e)))) (q (q (q (w 0x4040ff83dd0ae5 0x11c076842f129a 0x16bc2c8817d01ba 0x80c2d84047800a) (w 0x11e00285af008e 0xc741a9803b0f01 0x2254279403b8a32 0x16bc238802e80b7)) (q (w 0x50206fc169000a 0xea080c0050a4e 0xc741a880750e36 0x16d406f810104d2) (w 0x154a01dc00d008e 0xd5c1ef88190b7e 0x16d4023803b0b4e 0xba006c00d0b56))) (q (q (w 0x7fc2d8403b800a 0x253401d80d908ca 0x40400680ed085e 0x1406e85af01be) (w 0x1cc42fd400d89f6 0x1bda01dc3ab075a 0xee28c803b0b7a 0x34023c17b0b61)) (q (w 0x3600285af0a4e 0x16ba03ac6250b61 0x1d42d74047808e 0x37e39381d680eb) (w 0x15f412f81790b4d 0x21d400082f10e82 0x1c1c14b854f0612 0x164404f876d0142)))))))) (q (q (q (q (q (q (q (w 0xf2c53b85a10ea2 0x7f40ad40a1801a 0x87c3c184bd0016 0x8cc11b8495080e) (w 0x2342be81b50436 0x11b42538a390b22 0x15f2005c5ad08ea 0x114c0aa808d05b6)) (q (w 0x28400585a9052e 0x16d451c85910802 0x341e58a770b42 0xf2c00687510c5a) (w 0x28627d85de8017 0x492080c1bd104d 0x14420adc45b142e 0x146c04e417b811a))) (q (q (w 0x26fc1e882a10a02 0xe0c40887e8813b 0x23435e417d8736 0xf2443e8514833f) (w 0x90406e82c90736 0x16a42c8839b061a 0x2c00685b50c5a 0x6f6006866101f6)) (q (w 0x16a40de8a770c2d 0xa1a0dec00d0b22 0x264414b832d0ba2 0x248c38841fd8472) (w 0x26040fe86e70c42 0x2c3da8239052e 0x14a2101c1bd001a 0x19b210dc31d0ea6)))) (q (q (q (w 0x8e415d898103fa 0x2c00682030f6a 0x29dc017400b837a 0x16b2005c00d0016) (w 0x4ec2d541bd947e 0x6a446d84fb0082 0x119c17c8573004a 0x1dcc3a885a108ea)) (q (w 0x2c07685b50b5a 0x822005c0dd001a 0xff40f1804f0642 0x14641b08650801b) (w 0x14641a9805a804b 0x3e402582828083 0x9e413d87070e92 0x3b442480b304ca))) (q (q (w 0x171202dc3db052e 0x16ba06ec5f708d2 0xe6427240d981b2 0xac437b40f98612) (w 0x51a09dc5630522 0x146430341478fd2 0xdac01241a986a6 0x78e3a28572804b)) (q (w 0x15ca0d4c1a90a95 0x60c09b412f825e 0x57e0af8572826f 0xb20b1c1630ae5) (w 0x69c2b9402d8306 0x5960c18164834f 0x15d209ac1350ae5 0x842b941fd8306))))) (q (q (q (q (w 0x63e0c785728043 0x15ca098c1310ae5 0x60c2bb41a5834a 0x87e22785728407) (w 0x15ca09ec13d0ae5 0x1c042b942338dfe 0x9c60c1878e846f 0x15ca139c1830a49)) (q (w 0x1a2c2b942798d36 0xa0e305857284f7 0x15ca14fc183123d 0x92c2b942a191da) (w 0xa8e47285728497 0x15ca153c8ef0ae5 0x1a342b942ab8c46 0xade41d85728563))) (q (q (w 0x15ca01ec03d0ae5 0x26cc2b942b9881a 0xb064da8572857f 0x15ca162c9e50ae5) (w 0x60c52742c78d5a 0xb6e0c185368593 0x15ca16ec4c90ae5 0x7042b942e794e2)) (q (w 0xba60c186628383 0x15ca176c1830d29 0x27b42b942118422 0xbce0c184de85e3) (w 0x15ca17ac8cb0ae5 0x173c2b942ef85de 0x21e043857285ef 0x15ca180c9a90ae5)))) (q (q (q (w 0x2242b941b98372 0xc0e21285728113 0x15ca186c6b90ae5 0x236c2b943258db6) (w 0xcb63a685728657 0x15ca19cc4330ae5 0x17e42b9434393ba 0x8a61148572868f)) (q (w 0x15ca144c2890ae5 0x10542b941a38346 0x16602c85728693 0x15ca008c0110ae5) (w 0x60c376434f896a 0xd86386857286bf 0x15ca1b1c70f0ae5 0x4a42b943658f16))) (q (q (w 0x35e06b85728253 0x15ca113c2270ae5 0x8642b943678986 0xdae2ca85728433) (w 0x148a083c1070ae5 0x6842b9436d8306 0xdd62ec85728343 0x3621bcc1830d4d)) (q (w 0x56c2b940d98306 0x60e0ff857282b7 0x169a0c6c18d0ae5 0xfec20541ff8006) (w 0x3b4004437d8a0a 0x179c2aa85d28713 0xe460058560871b 0x1b2a1d0c1050011)))))) (q (q (q (q (q (w 0x153c082853d0e36 0xe8e0ef84a702b2 0x19740f184490925 0x1c2c03f82b10052) (w 0x16a41cd83a30482 0x1dcc23a80090606 0x16b427e839103be 0x134c1f885910b56)) (q (w 0x2e44c840298b22 0xe8e03f85808483 0x16b407680090d01 0x16442d684d30f42) (w 0x3fa014c0290722 0xe960768459115e 0x112a1d6c0ab05e1 0x1c2c4c082970902))) (q (q (w 0xa601485b4876b 0x1d420e9c5ed03a5 0x163401484ed09f6 0x1774052855a8053) (w 0xede2c680fa814b 0xe52083c0ab020d 0x3e614b870701f2 0xa3a1cac1fd05a5)) (q (w 0x4442d440a7814e 0xa32088c5610b56 0xa363d4854f0742 0xa601484f7076d) (w 0x902147c3030ac1 0x1582120c5610e16 0x3c45f4303869e 0x3841d0853d00da)))) (q (q (q (w 0x16ac2d48357120e 0x158438581df0b6a 0xa400282410b4e 0x3e01480050606) (w 0x136401480050a15 0x169403185a88483 0x164412080c90b62 0x1692031c029001e)) (q (w 0x16d42d585b1033a 0x3e031800f0b4e 0x18e01480050ac1 0x3720cec1091099) (w 0x153c27685b902b2 0x3243918593033a 0x3c01481bb00c6 0x9241ad8a3281bb))) (q (q (w 0x4342d2853d00da 0x16c43bd862708d2 0x6760ef85a70b6a 0x1642084c109086d) (w 0x3c0148063033a 0x16c388400f81ba 0x18c004807880b7 0x189c3bd800f01da)) (q (w 0x3e00780ed00c6 0x6e02c801b0b4d 0x77c00d88b10e35 0x12142a7401b8b6a) (w 0xa42da85ab0036 0x1fda00dc0630b22 0x16607683a5075a 0x1e607f84590da5))))) (q (q (q (q (w 0x6e031801b00b2 0x3e00d84fb001d 0x3c00dc4d90189 0xcd44a540598b22) (w 0x2bc377887480c7 0x12142d4854f052e 0x25c03185a70bb6 0x3c2d583cb0d52)) (q (w 0x15842da859100b2 0x16427d8029000a 0x158407185aa801f 0x3c2c8877b00c7) (w 0x16427d8029000a 0x16612f897e801f 0x238c34f40af857a 0x11ec02880eb031e))) (q (q (w 0xd040928363091a 0xa9c16285cb0c1e 0xd0409140dd87fa 0x3761fe80dd09fa) (w 0x15842e583b90b4d 0xa40078313000a 0xc4c091419d8b6a 0x3c014819d0483)) (q (w 0x50e0a18124833b 0x142c6806309d9 0x3c1208029033a 0xd4c0ee40058052) (w 0x18e33c8772801f 0x67601480050b6e 0x59614b816508a1 0x153a0eec0b90561)))) (q (q (q (w 0x2ce07c88250166 0x3e60da85ab0ac2 0x3e4153c05b085d 0xa41ed81dd0b22) (w 0x289207cc5a70cf2 0x3e63b980f902ca 0x1427b8463033a 0x1c4c3c480f882cb)) (q (w 0x3e60148165052a 0x18a0cec36f0531 0x13dc0b282ad01f2 0xe6c27340f9800a) (w 0x5962c685990b2e 0x16a214ac5a70222 0x6d414a85ab051a 0x3e40ef85a702ca))) (q (q (w 0xa5608885a682cb 0x28120b2c28b02c9 0x180c20b83070072 0x4f438581e30012) (w 0x5942258591052a 0x3e401480050b6e 0x166201cc06308c6 0xdfc2d541658786)) (q (w 0xa6601485190cce 0xa0c0b28293052a 0x87214ac0f90072 0x2241d0809f048a) (w 0x52424f84cb06ee 0x105c50281b10696 0xacc22581550822 0x78c09e82830b1a))))))) (q (q (q (q (q (w 0x96c385867b004a 0x140b282950526 0xa401c828301f2 0x1fdc1d080fe804b) (w 0xe41418025129a 0xe633c82d2804b 0x18a044c679061d 0x90c3b94025804a)) (q (w 0x1427b802501f3 0xa3c0da80b2804b 0x16dc2d385910b56 0x14014829708ba) (w 0xa62059c02502be 0x1401485b70526 0x169c1468110827b 0x16ac2d481b5027a))) (q (q (w 0x3e405981df0b22 0x1634074800509ee 0xa9a059c00509ee 0x3b42c8801b0012) (w 0xa400284f70166 0x6e00284f700c6 0x25340d082fb0329 0x38c3bd411182be)) (q (w 0x8940c840e38222 0x6842b482fb00de 0x16440af81ff129a 0x16440da80e30012) (w 0x2cc07680250052 0x9427b80f8804b 0x6c0444025800a 0x13e400284f7004a)))) (q (q (q (w 0xc6c254401b800a 0x12ac10f825c804b 0xff442982c7004a 0xa400d800501f2) (w 0x11ac154401b80c6 0xa62d880258b52 0xbc407280710fed 0x1427b801a80e3)) (q (w 0x6e01083e2800b 0x13b2044c1c30b61 0x25c4a540b38406 0x38e2d585b5051e) (w 0x3e60028089005d 0x17d2017c005005d 0x1453b41118d12 0x9840a3413d805e))) (q (q (w 0x1c7422c853c828f 0x3642b085ab01fa 0x14071888681fb 0x364005802f027a) (w 0x1407e802f000a 0x3e427d800b005e 0x15f4002c0f909ee 0x38e03e81dc805f)) (q (w 0x3e61db8169005d 0x1fca00dc01b1015 0x80437d40fd849a 0x253401a82fb02b6) (w 0x253200dc0ed0036 0x142be801b031a 0x4f6385880a8037 0x2c2b8808d005d))))) (q (q (q (w 0x3e4005c00b12f6 0x3e20a4c0f909ee 0xbe401e415b876a 0x18f408d80150132) (w 0x1ac405581f30fb6 0xac409e82b700a6 0x1f4003826304ba 0x23405240158e16)) (q (w 0xa1c055828b071a 0x62c03e82b10e16 0xb5c200814902b6 0xdec1a6403d805e) (w 0x98c02a825b12be 0xf40038015056e 0x1f4158870b01f2 0x3e427d802f0292))) (q (q (w 0xd4c40c80be800f 0x2ac1a6844109da 0x3f4041864900aa 0x3e400384fb01c6) (w 0x524385802f05ae 0x3f2003c0f909ee 0x4bc10840158976 0xadc02a8759039a)) (w 0xf6385807d0562 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354878382177),(1,1761313),(2,1523767),(3,8486434621291558715424),(4,113810192195630),(5,1117025214175592606),(6,129208120172658),(7,65894463875667281285144646),(8,118210050646062),(10,70730646931628243616383090),(12,4169428061659701960721),(13,69823731156437244769058849),(14,4169428079254035619857),(16,87420906364974),(18,14630658095),(19,69823362131476081516896302),(20,16107913263),(22,113259362508847),(23,1523894),(25,86871888511009),(26,123155906756641),(27,120411020517535),(28,16107913422),(29,8523409192380924551282),(30,72846451533841790116184110),(31,132503030833198),(32,69823546725036846612226080),(34,102815948431406),(35,16108044410),(44,1040455770950918191),(45,581901642195339221187758891041),(46,842268248410013742),(47,1121523314097201198),(48,8117414168678488031372),(49,16107815098),(50,69820004526785198222139414),(54,100065759387671),(56,8264862008383767953441),(58,1966314),(60,1008893738174758945),(67,1085494515199189038),(68,16108044399),(69,15705260142),(70,126456119107681),(72,544983388365709337),(74,31133049962387730183086102),(75,1040445321497026649),(76,132503030603822),(77,74961665921322412633669664),(78,1271292217673326810013537533120834086962905102),(80,132506587021408),(83,2150160748464657939917601346150427),(84,8892389116447921987698),(87,69823804830769668088520726),(89,131957099806767),(95,1053968771675185248),(97,1080943080708104230),(98,16107126831),(99,74961001694404079950422063),(100,127008291610783),(102,1117015865105252467),(104,4766938221730504733202942062174230),(105,1058448727105191982),(106,968389931717550246),(107,6899838974626769027118),(108,15704383535),(109,8855495628299160141870),(110,9150643533476633919534),(111,128658297176179),(112,119857237205085),(113,986402130129838126),(116,16107815034),(119,86871888822305),(120,86871888756769),(121,5030592243527497689371073267327063),(122,86871620321313),(123,436896997979709465),(124,16107651118),(125,16108011642),(126,8634112174271495790734),(127,123155772473377),(128,824258247879999602),(131,87421711687726),(132,123709756268701),(136,1117021358636597295),(137,8523413693231168675886),(138,1117009268505239666),(139,8302025743848468324497),(142,4132304886632550826000),(145,1058472921126355058),(148,1085494515131858990),(149,123709286916303),(152,127004935774254),(154,127005875298350),(155,100066833784879),(156,544988887400505376),(157,8523382168583600185458),(160,15705161850),(161,101716906573991),(163,282283578217572281711678054432),(164,126456320737326),(166,1117024664687632444),(167,129205167038621),(168,129208119910446),(169,8892371075658583056529),(171,55616786528941771532173456),(172,544998782937817117),(174,1058470170803527726),(177,129205167022126),(179,102816619053134),(180,15503646766),(181,4501523517975895973914),(183,1917038),(184,596758131850837816149535563891),(185,15705161843),(186,1035951073422950496),(188,391858252256043039),(189,8486511182489788047481),(190,64985297377000917966258202),(191,1117015858997813280),(192,8892389092256384262289),(193,596757828733772537927501488174),(194,1117021364273741935),(195,495421800352890894),(196,842274846687944858),(197,74961665939354409704570912),(199,94019452526638),(201,15704416366),(203,8634058128876406464538),(204,12148170866),(205,901227),(206,136903896260761),(207,8486511193484904308847),(209,8892366574258851520558),(210,97318121644078),(211,132503030800430),(212,9150593980686123450457),(213,1117021365884354671),(215,8302021240248908120221),(219,4206118886174890491944),(220,72844680538322124657705006),(221,1058472921126330575),(222,8486047262793458638870),(224,6936818037214422122542),(227,846779546632380530),(228,12282388594),(229,12550824050),(231,1080992563899260956),(232,1117016966630621298),(233,69521130762129819476615223),(234,1035946125620879474),(235,128658297176186),(240,842273747042017394),(242,30239925518358),(243,1116994972639191132),(244,1080977172481302582),(245,15100403759),(246,103916131229862),(248,8597025012095827361942),(254,131956831281199),(255,704545),(257,131957099716655),(259,83566574952471),(260,124258908258418),(261,9150666051479267631150),(262,8523409193480704614602),(263,1116996623853338792),(265,842273745968218226),(268,581897712522198550910600110126),(269,581901340000777810079151997042),(272,1058466322848481437),(275,8671005645374336647214),(276,8523238035801391841326),(281,103915459821614),(282,120410215088285),(283,93469830922286),(284,129207314276466),(285,1080966173338058799),(288,1117021915708137586),(289,16107036719),(292,1058472921126363343),(293,101716235460654),(295,463901001343385614),(296,3800281511003024515094),(297,4058495388490882342926),(298,13825425455),(307,136355885293757),(310,113262180851759),(311,131956832059514),(312,128657021952047),(313,69520134538887692943245359),(316,1085494517078237230),(317,1062978718233223214),(318,8523382164185217736849),(319,34155733482338971839356953),(322,1040455773166624969),(324,1085496714423746606),(333,1053962723422486682),(334,128650578845743),(335,8523413693780991590447),(336,1040428282355720238),(337,8670987648019868377134),(338,8670956116774760267930),(340,901211),(341,1058448727910498350),(343,66194370657973198062354454),(344,932332544376094766),(346,1085481321059459118),(348,70730646931632093517832238),(351,8523364137141049483310),(352,842274846687969326),(353,123709756686493),(354,1085494518957285422),(356,1035946124346056751),(357,102815746965618),(361,1785966),(363,13893034107),(365,8670987648569691291695),(366,1085468126920122414),(368,131955220553809),(370,1035946125620854898),(371,1058448729051447342),(372,1053945129088532527),(373,1080990919330308294),(374,1053945127477592111),(375,8670987630975223283758),(377,1035946125621125167),(378,1058449279075696686),(379,571992983282032842037309366318),(381,113809185431598),(382,132505379938449),(383,123709286916241),(384,1040432681274720302),(386,131956831371311),(390,132503232192558),(391,14630674542),(392,8265136760400725508246),(393,1117021915708088434),(395,120410819158130),(398,120410953375858),(400,14430134386),(401,14698569842),(402,1040455770146414638),(405,1085458779393343534),(406,1058448727104962606),(408,136354609979506),(409,47834259308566),(411,981902374229180438),(412,1040432129639333934),(414,8523287577596651708530),(415,48384350765078),(417,1080993118353317934),(418,1058472920589369458),(419,8670811982342277775406),(420,596757828733772546724601143342),(421,131953543487632),(431,71032915266509249379713071),(432,8338860669252175552558),(434,1058466321506164782),(435,72846414752957380297039918),(437,1040432129907769390),(438,8855450585151161884719),(440,123709622419609),(441,36876296263881448235851818),(442,1040432131384459310),(444,71032915284523648157630511),(446,87349096820260003757482022),(448,549489738181656650),(449,549489738181656602),(450,7718420571),(451,60479246917679),(452,113810124161057),(453,1080992564033568798),(455,119856968982552),(456,16644522142),(458,131956832157743),(462,436899197539844125),(463,1058448728715903022),(465,986406526565695602),(467,7895674894539085504559),(477,9150593986729276547159),(478,986407080079573106),(482,74961001577306090384318496),(486,70730425570698803507068954),(487,109407246106646),(488,463918595744325646),(489,8634058069495463477280),(490,67075511279647),(493,129207314800791),(497,123155973799969),(498,74961665660079549385949243),(500,1080992568060010586),(503,128653062004760),(504,15436726394),(505,5973401625),(510,129208120270962),(512,15436898419),(513,15705333875),(519,684613670324011040),(526,8634112167668318134343),(531,2039920),(532,1080990362527088710),(535,123155906789409),(538,4501523518525920698394),(541,1917051),(542,53332219789341),(543,4501523530071866662954),(544,123159933321309),(547,1040455223611449458),(556,87421443252270),(560,130307833036989),(563,132501755527201),(569,1117019165250486383),(573,1040455773099507878),(577,128658297176175),(583,1053962723153625202),(585,15167873138),(587,120409074098346),(589,134155586912370),(592,120410080772283),(598,103366643671154),(599,1017933926604423282),(600,842273746773524594),(601,8486511197880870289497),(603,36876702128283715625492562),(607,12282405017),(610,100615985537169),(611,8375664083211111284851),(615,986407080079597682),(619,9150580471538992431218),(621,124259109585010),(622,963870386419859479),(630,999534),(631,136355885252797),(639,98414411800658),(644,131957100691578),(645,1080977170870779934),(646,12617998506),(647,508960090381475872),(652,127008090284239),(654,1085484072322023622),(655,508960089509019662),(656,396364600662482975),(662,119856432111632),(663,53332488618016),(664,8486430115495793786927),(666,64685132227683028017020978),(669,508960090381090833),(672,36876480663764342361284637),(673,8187928623),(675,3800425643785433899033),(676,120410080764018),(677,1117015867252736089),(680,118209782366374),(681,10469777501),(691,119857371529246),(694,128653464657950),(700,1053965465556877359),(701,837769594504372278),(708,70728875616289225422979103),(720,15436726383),(721,136351925100664),(731,1121523315238363340),(736,1053962723153830042),(749,544988887333396512),(753,990912328974418034),(756,4464575984431777832985),(758,126458200178759),(760,131957100494970),(761,134704403030131),(766,1008854150655770649),(767,124259512311922),(770,752167665808498758),(772,12617998487),(774,134705007009907),(776,119311441690777),(788,103366643630194),(790,1974368),(794,9150602976892477169778),(796,1117016964482875506),(797,8302025743848803926161),(798,136351858401432),(799,131957100691567),(800,120960977617055),(801,1040440377856114857),(802,126457662529583),(805,1080993118353334442),(806,8523364149783822516369),(807,1013431422864801934),(810,14161477815),(811,88521223381088),(814,1035927981263011886),(820,842274297670320242),(824,981846847683944480),(826,9150593984536427307062),(830,1017916332539568242),(831,102815075917977),(835,8188207207),(836,8188157999),(839,118210050654367),(840,1058466321506164850),(843,1058472920119394418),(844,123707340349597),(846,16375799922),(848,120960977428594),(850,1117016967100399730),(852,13825335343),(857,15705260155),(858,932343539492151411),(859,102815008759953),(861,129206173802669),(862,1035951073422860384),(863,544983387358937113),(865,544988887064510493),(866,123159932764192),(867,8486484158688973414439),(868,9150580471538589622386),(870,549502933797789788),(871,1121496924475826326),(872,100615985537177),(873,123155772538913),(874,62567150477271541508997142),(875,102816753819802),(876,8486466104705092763662),(880,36876480744837932821069866),(882,1121523315909517519),(883,132505379938511),(884,1785979),(887,1085494517682487497),(888,103366643654770),(889,120410617757855),(890,120410953302203),(892,463901001410535438),(893,127005942538286),(894,120960977617083),(897,96768433111086),(899,1058466323049865370),(901,113810124955694),(904,129207382008015),(905,14765744330),(906,1058469622188728479),(907,120960977199218),(909,136351656902713),(911,846779546565034098),(913,14630740083),(914,391843407506751519),(915,15704481907),(917,120410617782426),(919,3800281511003024515097),(924,9150666051479267893455),(926,1040449725315407986),(927,6107553839),(929,123707608785049),(931,8302021208909202776206),(936,16108011631),(938,124257364795506),(943,134152365236338),(944,136354878718135),(945,942190),(946,127007620407462),(947,8670960626971792859293),(948,13893034094),(949,71032767710572707816292511),(954,134702725243050),(955,74961665939350005014446112),(956,1053962723153674399),(958,3800466176182080233497),(960,1040449725517127830),(962,391843957598109727),(970,1085494518957400233),(973,549502933462163547),(976,8188125231),(977,544997684231815238),(981,103916131229846),(984,119303521927200),(988,4243215057748501389391),(996,990912328102273181),(1001,8670983144970466771151),(1009,391843957598208031),(1010,436897548205604886),(1017,1053962173465280654),(1023,8634085150470546735193),(1025,100616052662426),(1030,534850550051423518200377278608),(1039,102816619479190),(1049,120960977658043),(1051,15033393248),(1063,1085496717980852429),(1065,1121523315976560841),(1075,1044962122311327951),(1078,123709756661965),(1080,1080993118353580239),(1081,963836847221071904),(1087,121510599155912),(1090,1058460275534569670),(1093,1117015867454570701),(1098,127008023109787),(1106,932333094467453073),(1120,102266796204086),(1122,102816485294234),(1128,120407194804366),(1130,124807925784691),(1135,1080993118353195178),(1144,136354072584312),(1145,1040448076048335047),(1146,8523382168583801094294),(1150,103915862761628),(1153,986402131404865678),(1155,436899747497443360),(1165,1040455773166624934),(1168,1008893738108059706),(1170,118208171557006),(1172,128107668250740),(1175,120410684514446),(1182,7600878300365559554063),(1186,711647911263723535),(1187,824246153520562329),(1188,8080619744877047865404),(1189,119853277708320),(1190,123155906691105),(1191,1008923428546789520),(1192,113260301246479),(1196,702628070041591868),(1198,102815008759950),(1200,100616455323807),(1205,436896997308571670),(1208,134154512908402),(1210,1085496716705767622),(1215,1040455772025569327),(1216,1058466322915647630),(1224,1058466322848104590),(1231,100616052662429),(1234,103366643867802),(1238,8486430102296889712670),(1244,128658296397871),(1249,123159933050976),(1258,128656685785135),(1267,12550840477),(1277,995357646566055968),(1280,1117012562409168989),(1281,842272098311438490),(1284,4169428084752130891790),(1292,1058473471284658290),(1298,131955220668463),(1300,131956026073200),(1302,103916399558813),(1304,1053962166686457949),(1308,12483256435),(1310,36573806509518714615291935),(1314,126458467934310),(1320,118210050850999),(1322,74961665925842512922214550),(1323,120408805474463),(1326,116010759012502),(1329,102814739865633),(1338,136355146326136),(1339,15705358447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567623 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3e401e80e30029 0xbc00381490e16 0x2a003c02f02d2 0x2e00380f90712) (w 0x2c00484fb0035 0x13dc00380ed01f2 0xb5c182400781f2 0x161a004c007005e)) (q (w 0x2e00380050f42 0x2e00580051181 0x23405040158ed2 0x1c00a84750bde) (w 0x252a004c00b0012 0x2e004809702e2 0xa94383841714b9 0xa5c03e86ef0172))) (q (q (w 0xe44004800705b6 0x4c3d58060802b 0xc4408d863d042a 0x4cc0728885011e) (w 0x297432a80550dce 0x20c3c083290c9a 0xe4400482690a32 0x2c27e4013802a)) (q (w 0x1b441f2400b8b56 0x280418589070352 0x62c00585dd0bce 0x101400a80130b4e) (w 0x2401784fd0722 0x2c05480088017 0x16ba005c4fd005e 0x2c0038013853a)))) (q (q (q (w 0x16a42388384802b 0x2cc003401b8b5e 0xc8c3648716807b 0x54017839100a7) (w 0x1a2404b83d2802b 0x2416b800b000e 0x13b200ac015005e 0x5408840618af2)) (q (w 0xb5c005800700c2 0x1a642a7400b805e 0x8ec1c885a902b2 0x2c16b80070492) (w 0x2c27d802f0012 0x541bc8122802b 0x260058009000e 0xbc00482d70079))) (q (q (w 0x262da800b09f6 0x3fc36980771149 0x2e076899f01da 0x15f416b80c5000d) (w 0x2c27d8007800a 0xe4400480050afa 0x2427b80068013 0x26029802e800f)) (q (w 0x10d2005c0ab0da5 0x562d585a901c2 0xe4201ec00700c5 0x1682029c03d09ee) (w 0x18651c84ed000e 0x4941cb844905b9 0x2e41ba8a5d0226 0x1c144807d0192))))) (q (q (q (q (w 0x18e09a8053007a 0xdc03bc08f0429 0x20c15f837512c2 0x18c20187950226) (w 0x14c003802f026a 0xe7201bc03d00c2 0x160c29c854d06ba 0xcac09a85850b1e)) (q (w 0x140108459020e 0x9aa010c053007a 0x122c4a7876514aa 0x10b41028795088a) (w 0x49418682dd04f2 0x1bec03e837514ba 0x14c01e80070512 0x1dc4b04063826a))) (q (q (w 0xafc06a834d06ea 0x1e5420f81130106 0xbc09a80630806 0x14c00380370042) (w 0x150a010c03d00c2 0x1c002857f0af6 0x79a031c021006f 0x295a03bc5ab0aa6)) (q (w 0x10f42d540838216 0x13142a780c90a96 0x14c03180610106 0xb8c4a3840e80c3) (w 0x16d429580b900ee 0x14c01b80070b4a 0xde2d5802100c2 0x164435483870b51)))) (q (q (q (w 0xdc0108061800e 0x15f2010c03d09f6 0x3b40298005133e 0x1403c8052800b) (w 0x16010803d09f6 0x13dc002800704d9 0x67c2394005807a 0x1e003802f09da)) (q (w 0x862da86c30b55 0xbc003817b0b45 0x22003c03d09f6 0x4e2004c053000a) (w 0x16d401bc5ab0aa6 0x1c1b5805280c7 0x24030802f000a 0x85c002c03d09ee))) (q (q (w 0x142008342800f 0x1414b85488013 0xa5c0ae8401005f 0xcb4002403d800a) (w 0x1400480bd00a7 0x17dc21f85ee8013 0x142e0822e80c3 0x1e60df800480ef)) (q (w 0x12041c23d0009 0x58c002408f82c2 0x2860e58004812f 0x12052c0bd0009) (w 0x2ec00240a9816a 0x2b605680048157 0x12059c0b70009 0x8b400240b18162)))))) (q (q (q (q (q (w 0x2de1158004816b 0x1205cc22f0009 0x7140024045808a 0x2f611f80048177) (w 0x12064c2230009 0x1d0c00240d58cfe 0x3e63b5800481c3 0x12083c4b10009)) (q (w 0x9c400241118eea 0x4be13980048227 0x12099c27b0009 0xb2c002413d8dfa) (w 0x56628680048293 0x24820adc5ff0009 0x2574002415d800e 0x586314800482bf))) (q (q (w 0x120b1c2a30009 0x17400241658556 0x5c640f800480bb 0x120bdc68f0009) (w 0x18d4002418b8dae 0x6463348004831b 0x120cac4a10009 0xb04002419f8cfa)) (q (w 0x6c64f380048343 0x120dac6910009 0x60400241bf8d42 0x70e16480048303) (w 0x120e2ca510009 0x1adc00241cb85ce 0x7764d28004839b 0x120efc6f10009)))) (q (q (q (w 0x280c00241c18382 0x79e174800483c7 0x120f9c2ed0009 0xbd400242018f92) (w 0x8461cf8004840b 0x1210bc2ef0009 0x1c7c002421d945a 0x88e3048004843f)) (q (w 0x12112c8330009 0x6e4002416782ce 0x6260c480048373 0x6da109c2130009) (w 0xcf40024007800e 0x7c60f88004836f 0x12115c4c70009 0xd0c002422d892e))) (q (q (w 0x8ee1a38004845f 0x1211ec7550009 0x8a4002423f8662 0x91646280048453) (w 0x12124ca630009 0x4400241a38346 0x9e01380048023 0x12126c7670009)) (q (w 0x36c002426386c2 0x9b61b2800481b7 0x1206bc0d70009 0x1bd400241e183c2) (w 0x89e113800484e3 0x12069c0d30009 0x864002414f829e 0x71e0e380048433))))) (q (q (q (q (w 0x492002c4ad0009 0x56a02ec05d046e 0x18fc0b7423787fe 0x2e213dc00904e7) (w 0x25c0b74283814a 0x13b2143c09714ee 0x32c021428994ee 0x8ea021c247019e)) (q (w 0x51402182fd0762 0xc34092813d0e06 0x814122802b00ae 0x68c14180a501a6) (w 0x10e01e828704f6 0xa22067c0a10505 0x33c021813d8e4e 0x2641a44043850e))) (q (q (w 0x6ac04680be8133 0x13dc15d81670326 0x23613d804304da 0x33e136848302dd) (w 0xc3a021c043011a 0x8bc284408d8c7e 0x6ae35985088347 0x68e39184010345)) (q (w 0xaa2136c04d05c9 0x9ee02185a90ea2 0x11542d484a70f35 0x25c2da8401089a) (w 0x27c026817c8507 0x16a443980970292 0x1ba402185b50506 0x16ac13d84f70086)))) (q (q (q (w 0x5f415a894c82fb 0x58a0bec09704f6 0x5f41f8427b8802 0x4920bec0430dd2) (w 0x1acc14442838362 0x16b2021c04302fa 0x16d42be85a5147a 0xa1e241808a82fb)) (q (w 0x190407280cb0475 0x8441028057009e 0x100409e80ab042e 0x1c2c113413d8086) (w 0x4415c422784f6 0xa24241830e8513 0x4f6021813d044e 0x14c1ff84af0d49))) (q (q (w 0xa3609e80430156 0x10c147c0b300a5 0xa34144813d827a 0x1acc09e81d70086) (w 0x57209ec13d051a 0x38c06742498492 0xac2067c13d0086 0x174c2e4815d01e6)) (q (w 0x4415d81670002 0x1ee425b840881c7 0x178411e83f90616 0x9842e9843b07fe) (w 0x72a079c5c90bbe 0x1af42dd80f302ba 0x33c07180010bce 0x33e09e80430022))))))) (q (q (q (q (q (q (w 0xabc3ff86e10965 0x13dc31f40e38b4e 0x10ec468820901c6 0x4432e804f02aa) (w 0x19c01e83ff019e 0x14438589030516 0x19e02180ab0562 0x100410b84f711bd)) (q (w 0x2ac067809700a6 0x19c0eb80cf8086 0x5ba033c0cf0876 0x19c0ba803d017e) (w 0x3f2033c067106e 0x2fe008870b01a6 0xa1c05f827b00a5 0x2cc0338043017e))) (q (q (w 0x3b403840678086 0x10c059804300ce 0x19c03e82b080cf 0x72c0b740718086) (w 0x19c0e580710906 0x1422021c0430166 0xf4021806789f6 0x37a038c40104c6)) (q (w 0xb0a067c071012e 0x2e410b824700ae 0x33c03b824502b2 0x1c603884010086) (w 0x53411884ff016d 0x18639385af00c2 0x33e1d583170725 0xffa06fc03d046d)))) (q (q (q (w 0x33c18e81d100a6 0x91402e40e38086 0x15b420e858880bb 0x38c2d3830909da) (w 0x1c402980df0906 0x33c0b084ef0936 0x1c402983ff0086 0x100427d822e80e3)) (q (w 0x13ec03881a281c7 0x1c40d580530086 0x294038c04309f6 0x3f6071804281e7) (w 0x10c07e84fb0119 0x514381408d81e6 0xd2c123413d8296 0x1c0c17d81770162))) (q (q (w 0x108c205812702ca 0x3ec2748a451452 0x25c2da803d00e2 0x25c0ac822f07ee) (w 0x13ec139804309f6 0x17b4214403d8086 0x9b403841458b6a 0xfdc0a2803d011a)) (q (w 0x13ec01e80f302c6 0x3cc04540718086 0xf601e80710906 0x29410284fb0c95) (w 0x1c604b80430802 0xca046c0fd00a5 0x13e401e40f38162 0x1d1c158403d8086))))) (q (q (q (q (w 0x18207ec0ab0e16 0xa6c0aa830909f6 0x2ac03880fd00ee 0x19a030c03d0086) (w 0x10c0308723044e 0x2441f74061807a 0x4342768a75083a 0x14c241857d0ef2)) (q (w 0x169c02180ab01be 0x14e030803d0022 0x14c01e80b3017d 0x184147803c80cf) (w 0x120c029808a807b 0x16d201ec067007a 0x13e401e405383a6 0x38c0b3403d8086))) (q (q (w 0x18601e80430576 0x134413087a30bb9 0x59c2d3826f148a 0xfdc20084f904da) (w 0x10c2d8800902c6 0x13ec0468061007a 0x10c27d82730086 0x224108816e8013)) (q (w 0xc8c26b403d8422 0x25c0c94043837e 0x284030c0970112 0x1c942b04067807a) (w 0x5dc38181270afa 0x195c0494071824a 0x15f42b087e30e36 0x47c125813d0476)))) (q (q (q (w 0x169c27e83d700e2 0x15c10281b30f02 0x1260278049048a 0x169c276872503d1) (w 0xd444a487230ac2 0x5dc3818127082e 0x8c42da81b3024a 0x13c1228057040a)) (q (w 0xf40338049045e 0x69415040718012 0x124015807100ef 0x19c01e800901a6) (w 0xf43938046807b 0x89201ec0670292 0x1464142827110fe 0x19e4ac85aa8093))) (q (q (w 0xb1409281b100c5 0x169c02280970806 0x100c02484fb00e3 0x126004803d012e) (w 0x9a448d818f0fe5 0x100c0388089812e 0x2402484fb012e 0x6142764049807a)) (q (w 0x20c118872700ce 0x25c20182c5024a 0xf400484fb008a 0x492024c0b70092) (w 0xf420182c500f2 0x25c02480450012 0x10bc16282828093 0x114201804909f6)))))) (q (q (q (q (q (w 0x12601e8009012e 0x2f4033c4fb00cd 0x91411881250b6a 0x160a038c087016a) (w 0x1c401e40798136 0x25c2024c0490012 0x1c6190851904ce 0x55c26e81a9067d)) (q (w 0x4644b8869d0612 0x83c06b81db03b2 0x2362d38045024a 0x5e42c185db0b09) (w 0x96c27789710612 0x9e412f82cd06ce 0x10140468129085a 0x11404b809909f6))) (q (q (w 0x16d402180710b4e 0x1240b080a10ac2 0x122a021c03d0012 0x10ec0a0407188c2) (w 0x10e021808d812e 0xfdc23783730b51 0x60c31c85a5091e 0xcc2d7894d0106)) (q (w 0x10ec05b804301da 0x13ec0aa80970142 0x1240a4803d0092 0x13b40b583e8807b) (w 0x2c4052854f0087 0x100c00487390b4e 0xf404f80970876 0x12604b843b0be2)))) (q (q (q (w 0xeea041c0a50079 0x1e40378337086a 0x13ec2b085a70882 0x27c00480890162) (w 0x25c201803d0876 0xf3203cc0830092 0x154220834d0f62 0x27c27d804d0162)) (q (w 0x20c0248097007a 0x20c03c819700f2 0x1e604b803d013e 0x1e427d80b1085d) (w 0x1d2024c03d0092 0x842d34079812e 0x13ec0ef88950a9e 0x12401e80c900f2))) (q (q (w 0xca010c08d0012 0x324024802103be 0x22540044021807a 0x169c0b585a88093) (w 0x1c8c058854f0092 0x3a401e809f014a 0x19a024c0830e46 0x1c8c00a40678462)) (q (w 0x16d40338158802b 0xf401080b10092 0x29435980468093 0x2402480db007a) (w 0xd4401b85a680f3 0x124c0268055082e 0x13ec38180b10b6a 0x84024800900f2))))) (q (q (q (q (w 0x4443af4037807a 0xdc01f81250332 0x1240048079010e 0x124079803d0042) (w 0x5442014021807a 0xde00480210416 0x6dc13582590229 0x41c10f818b024a)) (q (w 0x1140b382bb0322 0xce409a81c90aa2 0xdc01ec1c90452 0x88a01bc0090042) (w 0x106c09281f103da 0x25c02284030f2a 0x240108037026a 0xfc0d083008093))) (q (q (w 0x4d402487030372 0xf40048021006e 0x10a010c0090042 0x11a01bc7270146) (w 0xf602b86b50e0e 0x7d429a84690ec5 0xf04209832f0996 0x1dc092821d05ee)) (q (w 0xf414d802b045e 0xe4c39588f50c1a 0x13c2d881b300ae 0x2e405a805d09f2) (w 0x1840048021048a 0xde01b81ce8057 0xf609280bd0169 0x132a01fc26900be)))) (q (q (q (w 0x118c12d85f3001e 0x10c412f82cf0266 0x53c10e81a100be 0x2d2007c0d3040a) (w 0x3c2018325043a 0x24010803f0b4e 0x160a007c02b00c2 0xfe39187250a82)) (q (w 0x1c0c2d381270ac2 0x13c47e84410f02 0x13e42a781b300ae 0x240108211040a) (w 0x10e007802b00c2 0x2428c826905d5 0xdc1f440478806 0x169c391838b09da))) (q (q (w 0xac0078043008e 0x492007c061048a 0xf201bc14f0432 0x2401b8403064a) (w 0xde007802b00c2 0xd442d3803f0a15 0x1104381812711aa 0x13c27c854f11fa)) (q (w 0x84410281b300ae 0x1c8c0308021045e 0x17c401b800f0056 0x914007802b0e46) (w 0x13e400a400f80c2 0x2401088950b4e 0x3c05280b1013e 0x540528038802b)))))))) (q (q (q (q (q (q (q (w 0x36c03a400f801e 0x13dc004800f002b 0x3e00481690042 0x8638582330169) (w 0x3a015c0510561 0x133407440378166 0x4401380450042 0x54004800f006e)) (q (w 0x53c03340158012 0x44013804502b2 0x1142da802102e6 0xdc27b8011004e) (w 0x8600a800f0012 0x95c3b280710009 0x69c13c870b04d6 0x4940988129085a))) (q (q (w 0x13dc06e8011008a 0x5400780090042 0x140598148800b 0x502002c021001e) (w 0x6640ed89710056 0x1421d81210382 0x2401084f701ba 0x3c0598015001e)) (q (w 0x472004c7a1000b 0x1be4127813f02da 0x133400485ac801f 0x5604a83328023) (w 0x8600286a90ec5 0xe0c1c080a70a5d 0x12013c39b06aa 0xde266802b818a)))) (q (q (q (w 0x13dc4ba86110199 0xdc0dd82690a32 0x18a01cc0110042 0xa5c27d86ef0442) (w 0x16aa01ec5a709ee 0xc2c0bc8275004e 0x169c03783370776 0xe427b803d09f6)) (q (w 0xdc26684390576 0x16a2013c0110042 0x9c009403982fe 0x1532009c561000a) (w 0xea414583990402 0x9e2bf851f0a1e 0x82009c0130af9 0x1201ec0130ed2))) (q (q (w 0x90c002403f8386 0x11627b8043807a 0xa5c389820d09f9 0x1405d81e6808f) (w 0x22540c582148093 0x184405d8643038a 0x114134851912ea 0xfc01080130086)) (q (w 0x129c494403f8026 0x26e42fa88670a32 0x114010803f0806 0xfe002803d08e2) (w 0xf6c0b8818903dd 0x2ec116808f014a 0x13ec01c85a6809b 0xfc0218045009a))))) (q (q (q (q (w 0x122026c0210026 0x13ec2bc4055814a 0x173402a85d70bb6 0x10c01f804d0bea) (w 0x14022803d08e2 0x8d421740138026 0xf442984fc807b 0x9f414b82910806)) (q (w 0x4c217894d0042 0xe64366403f8022 0x11c08b84a70b5e 0x16c427c83710b6a) (w 0x21b426680ef01e2 0x10e0108013007e 0xebc10082970225 0x8400280430586))) (q (q (w 0x4a01fc011007e 0x1c8c015404380b6 0x99420c403f807e 0xa44201803d0856) (w 0x84233827d0086 0xf6009842f007e 0x110c21681ad0915 0x6040d8897f024a)) (q (w 0x3641e782f905a2 0x142be806f061e 0xc2c0108467085e 0x7fc01f803d0b52) (w 0x12fc09240438026 0x6c01a842f0302 0x1401e804302a6 0x4c01a803f08ce)))) (q (q (q (w 0x158401f84fb0022 0x4e01680e68023 0x17b429e806d12d5 0xc3a00dc33b0b56) (w 0xb4492403d8156 0x169201fc011000a 0xb40af40438db2 0x31c2d34045839a)) (q (w 0x4840c5880c808f 0x91c12b84f71116 0x1aec065811b0782 0xc7c18c804b01ca) (w 0xa5c38881950046 0x12e4c8870707b6 0x2e2026c07d0021 0xc5402b851d0892))) (q (q (w 0x1414f82690f02 0xdc008807f0b5a 0x84002876308ea 0x100c14f89b880ab) (w 0x843b1800500aa 0xdc27b803880ab 0xdc008804b0b4e 0x11c42d780550042)) (q (w 0x177a010c0050ec6 0x49411587950002 0x77405c87ab011e 0xdc02684f70176) (w 0x84002876308ea 0x42000c0210092 0x11a000c0010166 0x40018005008a)))))) (q (q (q (q (q (w 0x200c01b801109ee 0x86008800101da 0x1401086a90079 0x8c1f140218022) (w 0x924011c0ed01ce 0x440008021006f 0x86087817a8003 0xe60008011007e)) (q (w 0xf6016810f01c9 0x10a01fc92f00a2 0x48409b847b0c8a 0x13c00b80f903c6) (w 0xa2c08780e501ce 0x401c803f0de6 0x193a01cc011000a 0xfc3208039005a))) (q (q (w 0xb60088001000a 0xb403e803d01d5 0xb60008011000a 0xe618784fb1449) (w 0xb60168001000a 0x4400281090071 0x42016c02d0002 0xb418780010e2a)) (q (w 0xb6000800503d6 0x13ec10140398326 0x4002802d0072 0x16c2000c0110166) (w 0x16942d6852b003a 0xff405740118b4e 0x762d38001000a 0x15842be872f0b59)))) (q (q (q (w 0xb8407b402d8a7a 0x169c2b085ab0a7a 0xe627b8001001a 0x15f42da806504a9) (w 0x7201ec001000a 0x3426e80390a96 0xd1431d40398002 0x2a41d7824d095e)) (q (w 0xff4076803301ea 0xf201fc0010246 0x137401c84f90e36 0x79201cc001001a) (w 0x14c4129816d000e 0x7ec10381f7025a 0x14f44a885ad005a 0x191400085610afa))) (q (q (w 0x1cfc2c14007800a 0x1e01c8006805b 0xff434b819f0ca9 0x169a01cc0010392) (w 0x40b3877d05e6 0x16ac29e85ad000a 0xf600380390ac2 0x91c0c3815503c1)) (q (w 0x71c090811f024e 0x59c23b812f0322 0x86a021c0050002 0x272022c0010102) (w 0xccc2a382df064e 0x169c2f6806b07a2 0x1a1c26885a9008a 0x16b429e816708ee))))) (q (q (q (q (w 0x401e84fb0b62 0xe400289510ac2 0x13dc1704007800e 0x16bc4ea819a807b) (w 0xe8a003c005000e 0x27ec2f140458156 0x16c433880030156 0x11e00185a50002)) (q (w 0x1144a5404989ee 0x16d41ae80030002 0x16ac29e80070092 0x1f941fe80588007) (w 0xd6403680050036 0x429e80030b4e 0x17f429e401b8b56 0x1b4c05681f28093))) (q (q (w 0x122025c001000a 0x1c00d804b007a 0x6e2d580030b4e 0x16d402980d102dd) (w 0xc2d3806d0036 0x1435480010b56 0x13e4001c57d0a7a 0x4b401080c28037)) (q (w 0x1402281230b5a 0x90402940218002 0x1c00080210b4e 0x6c001857d0b4a) (w 0x13ec03a800309f6 0x1f410940038006 0x1c16980010156 0xe00180050d52)))) (q (q (q (w 0x1e00083fd02b5 0x8fa00dc0ab055d 0x1b52010c00107fa 0x9fc1ac85a90472) (w 0x158429e85b10b56 0x59c26e85a7000a 0xf600080030576 0x15f42d685e90b69)) (q (w 0x10435940458a7a 0x16bc23885ab09da 0x10600280010006 0x146409d83530d89) (w 0x400186e50b6e 0x12e1fe88708093 0xc025820302dd 0xf2025c0050002))) (q (q (w 0x4024804b0246 0xf4101808a807b 0xf627b80050096 0xc024c001005d) (w 0xf400281fd02de 0x140fe82d309ee 0x1a2201ec4f7007a 0x1042d7803b088e)) (q (w 0xaec0b3800506be 0x15f201dc0030002 0x415d816700ca 0x16c4068862c8083) (w 0x13b4238846b0b5e 0x1401d85a70082 0x1a401e85b50e36 0xc15d81670afa))))))) (q (q (q (q (q (q (w 0xee2b0853d0002 0x16b2020c2391321 0x15f4034803b04a2 0x1c6c00285610a7a) (w 0xc15d8167007a 0x136c479403b8002 0x59c00280a112fe 0xf642780010576)) (q (w 0x12e2d784710335 0xec01a8005007e 0x59c0ff8005008a 0x13e400080030576) (w 0x252a01ac03b006a 0xfcc2d5806d0036 0x13e415d81670a7a 0xc01a873d0b4e))) (q (q (w 0x8421d401b8002 0x364276801b0077 0x6e002801b0042 0xfe00080ab0081) (w 0x7ca020c005072a 0x11600080050156 0x6c2d6847502dd 0xfc169404d800a)) (q (w 0x134002803f88ea 0xc00d80350b5a 0x2e00580228037 0x6c00584f90075) (w 0x80c2768003006a 0x1427c84fb0042 0xc01a801b0016 0x6c27c800a8047)))) (q (q (q (w 0x1afa026c003006a 0x124478838f0d8e 0x59c2be81ff000a 0xc00d80010576) (w 0x12621d804d0046 0x13ec024802301f5 0xc01a801b0016 0x2e016857e8007)) (q (w 0x9a00dc3b30499 0x8e2c2858b127a 0x52013c19d0005 0x142d285ad0bda) (w 0x6f42da401580de 0x542d3402d8b4a 0x1c01380050046 0x401784fd0ac2))) (q (q (w 0x761ab801c802b 0x8e001800103a9 0x1bc1f8802d106d 0x19d40a340278b4e) (w 0x9c2c2857f0b0e 0x191400080230b4e 0x5427b8007000a 0x6d4000802f0ac2)) (q (w 0x134400440158002 0x32004c5ad0b52 0xa4002400d8002 0x1cc3674027802a) (w 0xa600081c90006 0x23c2016c4f7004d 0xb400a89c3003a 0xf543bb401d8b4e))))) (q (q (q (q (w 0x342d3806f003a 0x2c0168015000a 0xff401e8015000a 0x22005c0270002) (w 0x2e2b0800b002a 0x9c01c84f70ec1 0x3627c800b8016 0x5600680010625)) (q (w 0xc0008369099d 0x16c421183a7003b 0x13ec002857d0b5a 0x342da800b0b4a) (w 0xc5c3e9400d802a 0x8e400689810256 0x22006c00b0002 0x2c000800d0246))) (q (q (w 0xda403d83bc8013 0x10a427685ed0dd2 0x10c0c683f70b6a 0xaec27d8003003e) (w 0x14000816708ee 0x1812006c0290072 0x1cc2b28107135a 0x59c15d8003003a)) (q (w 0x427d856f0ae2 0x342b380390ad6 0x240b384770052 0x2600080050016) (w 0x1694170895107a1 0x92005c5ab03fe 0x13dc00285b1000e 0x2544504400d8042)))) (q (q (q (w 0x16ac0ff80050b4a 0x2a44c840158b5a 0x1a1a00ec0010472 0xcc00a801d0dd2) (w 0x4004800d0b5a 0x740054015884e 0x401984ed0dd2 0x2e002800908ea)) (q (w 0x76004817d03fd 0xb540fc8017001d 0xbe4290825f0f0a 0xd5c0058479003a) (w 0x16b409680150b6a 0xc400285ab001a 0x240ff857d129a 0x1cc001400b8ac2))) (q (q (w 0x7bc0808142801b 0x784047800d020e 0x3600180010392 0xcc00684f90015) (w 0x16b2007c0010012 0x28642d2894507a2 0xa0413b82d905fe 0xdc414b825d035e)) (q (w 0x2a400d8201019e 0x7fc0768005075e 0xcc001800d0016 0x40a00ac0010012) (w 0x64096842306fa 0x142d885ad0b6a 0xdb400180850002 0x10e400280150246)))))) (q (q (q (q (w 0x13ec1eb857d0182 0x24019800d0016 0x262b0800f0002 0x26004804b0009) (w 0x14ea005c0d50005 0x42c29681050882 0x1c4e18a290016 0x10ec004800309ee)) (q (w 0x3601580078076 0x6000873d0281 0x15e42fa8a310271 0x169c02284ed08e2) (w 0x3427b80210002 0x60048005000e 0x2400080ed0015 0x240e680028003))) (q (q (w 0x1040238010800f 0x1c00480050b56 0x7f4045400b8002 0x114002800b0002) (w 0x8a005c0090016 0xf1441b400d8002 0x13dc002864509da 0x1c000800d0b4e)) (q (w 0x2ac00981050016 0x1c0048003000a 0x4002864505a6 0x1401f85ac8017) (w 0x2e00080090016 0x2c4dc80450115 0x60008009000a 0x3b401b80ad0025)))) (w 0x14003800101fe 0xc00480e10012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h59 h67 h69 h73 h95 h96 h126 h128 h143
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1423,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u73 Z554 73),(R u98 Z1837 98),(R u128 Z2899 128),(R u73 Z554 73)⟩,⟨Z795,Z2056,Z3324,Z795⟩,⟨Z1126,(R Z2297 u173 173),Z4039,Z1126⟩⟩,⟨⟨Z334,Z1478,Z2647,Z334⟩,⟨Z621,(R u34 Z1906 34),(R Z2963 u125 125),Z621⟩,⟨(R u82 Z907 82),(R u73 Z2106 73),Z3866,(R u82 Z907 82)⟩,⟨Z1211,(R u62 Z2341 62),Z4062,Z1211⟩⟩,⟨⟨Z404,(R (R Z1548 u96 96) u126 126),(R Z2726 u181 181),Z404⟩,⟨Z671,Z1970,(R (R (R Z3096 u59 59) u64 64) u188 188),Z671⟩,⟨(R u82 Z997 82),(R (R Z2195 u59 59) u171 171),Z3929,(R u82 Z997 82)⟩,⟨Z1268,(R Z2381 u126 126),Z4110,Z1268⟩⟩,⟨⟨(R u73 Z491 73),Z1763,(R (R Z2804 u114 114) u126 126),(R u73 Z491 73)⟩,⟨Z755,Z2019,(R (R (R u62 Z3198 62) u64 64) u190 190),Z755⟩,⟨Z1058,Z2252,(R (R Z3966 u32 32) u96 96),Z1058⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2460 u64 64) u176 176),Z4136,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1430,(R (R Z2615 u59 59) u179 179),(R (R Z191 u66 66) u67 67)⟩,⟨Z598,(R u98 Z1841 98),(R u128 Z2905 128),Z598⟩,⟨Z807,Z2064,Z3491,Z807⟩,⟨Z1156,Z2307,Z4045,Z1156⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1495 u95 95) u125 125),Z2678,(R (R Z347 u67 67) u69 69)⟩,⟨Z634,(R u98 Z1932 98),Z2994,Z634⟩,⟨Z922,(R u98 Z2145 98),Z3902,Z922⟩,⟨Z1218,(R u62 Z2345 62),(R (R Z4069 u32 32) u96 96),Z1218⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u63 Z1566 63),Z2745,(R u73 (R u65 Z440 65) 73)⟩,⟨Z709,(R Z1984 u167 167),(R u128 Z3116 128),Z709⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3935,(R u82 Z1007 82)⟩,⟨(R u73 Z1277 73),(R u63 Z2392 63),Z4115,(R u73 Z1277 73)⟩⟩,⟨⟨Z518,Z1789,(R u63 Z2814 63),Z518⟩,⟨(R (R Z775 u95 95) u111 111),Z2039,(R u63 Z3238 63),(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2256,Z3972,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1370,Z2476,Z4153,Z1370⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z1443 u96 96),Z2623,(R (R Z294 u66 66) u69 69)⟩,⟨Z611,Z1880,Z2932,Z611⟩,⟨Z814,Z2091,Z3547,Z814⟩,⟨(R Z1176 u95 95),(R Z2324 u111 111),(R (R Z4050 u32 32) u96 96),(R Z1176 u95 95)⟩⟩,⟨⟨Z353,Z1500,Z2682,Z353⟩,⟨(R u73 Z650 73),(R u98 Z1942 98),(R (R Z3016 u114 114) u126 126),(R u73 Z650 73)⟩,⟨Z950,(R u98 Z2157 98),Z3913,Z950⟩,⟨(R Z1234 u96 96),Z2362,(R (R Z4075 u32 32) u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u63 Z1572 63),(R (R Z2750 u119 119) u125 125),(R u73 (R u65 Z447 65) 73)⟩,⟨Z718,(R (R Z2005 u111 111) u119 119),(R u63 (R u62 Z3127 62) 63),Z718⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3949,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2399 63),Z4122,(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 Z539 73),Z1799,(R u63 Z2821 63),(R u73 Z539 73)⟩,⟨Z779,Z2043,(R u63 Z3245 63),Z779⟩,⟨(R u82 Z1107 82),Z2262,Z3979,(R u82 Z1107 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u128 Z2480 128),Z4158,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z308,(R Z1469 u157 157),(R (R Z2641 u119 119) u123 123),Z308⟩,⟨Z615,(R (R Z1900 u69 69) u97 97),(R (R Z2938 u59 59) u185 185),Z615⟩,⟨(R Z827 u96 96),(R u73 Z2097 73),Z3661,(R Z827 u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2329,Z4056,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z399,(R u62 Z1510 62),Z2700,Z399⟩,⟨(R u73 Z657 73),Z1955,Z3087,(R u73 Z657 73)⟩,⟨(R (R Z966 u67 67) u81 81),Z2166,Z3923,(R (R Z966 u67 67) u81 81)⟩,⟨Z1262,(R Z2376 u126 126),Z4104,Z1262⟩⟩,⟨⟨(R u73 Z455 73),(R u98 Z1736 98),Z2782,(R u73 Z455 73)⟩,⟨Z722,Z2011,(R u63 Z3137 63),Z722⟩,⟨Z1039,Z2230,Z3957,Z1039⟩,⟨(R u82 Z1331 82),Z2446,Z4129,(R u82 Z1331 82)⟩⟩,⟨⟨Z545,(R u98 Z1827 98),Z2859,Z545⟩,⟨Z786,Z2047,(R u128 (R u127 Z3296 127) 128),Z786⟩,⟨(R u82 Z1114 82),Z2273,Z4030,(R u82 Z1114 82)⟩,⟨Z1398,Z2499,Z4165,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1424,(R (R (R Z2539 u81 81) u97 97) u114 114),Z184⟩,⟨Z557,(R u98 Z1838 98),(R u128 Z2900 128),Z557⟩,⟨(R Z803 u32 32),Z2057,Z3328,(R Z803 u32 32)⟩,⟨Z1129,(R Z2299 u173 173),Z4040,Z1129⟩⟩,⟨⟨Z335,Z1481,Z2652,Z335⟩,⟨Z622,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z622⟩,⟨(R u82 Z910 82),(R u73 Z2109 73),Z3895,(R u82 Z910 82)⟩,⟨Z1212,Z2342,Z4063,Z1212⟩⟩,⟨⟨Z405,(R (R Z1549 u96 96) u126 126),Z2732,Z405⟩,⟨Z701,(R Z1979 u167 167),(R u128 Z3109 128),Z701⟩,⟨(R u82 Z998 82),(R (R Z2196 u59 59) u171 171),Z3930,(R u82 Z998 82)⟩,⟨(R u73 Z1271 73),(R u63 Z2385 63),Z4111,(R u73 Z1271 73)⟩⟩,⟨⟨Z497,Z1777,(R (R Z2805 u114 114) u126 126),Z497⟩,⟨(R Z772 u111 111),Z2020,(R (R (R u62 Z3199 62) u64 64) u190 190),(R Z772 u111 111)⟩,⟨Z1064,Z2253,Z3969,Z1064⟩,⟨(R (R Z1366 u59 59) u155 155),(R u128 Z2473 128),Z4137,(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1436,(R (R Z2616 u59 59) u179 179),(R u1 Z213 1)⟩,⟨Z599,Z1852,(R Z2908 u119 119),Z599⟩,⟨Z808,Z2076,Z3493,Z808⟩,⟨Z1158,Z2311,Z4046,Z1158⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1496 u95 95) u125 125),Z2679,(R (R Z348 u67 67) u69 69)⟩,⟨(R u73 Z645 73),(R u98 Z1936 98),Z2995,(R u73 Z645 73)⟩,⟨Z934,(R u98 Z2148 98),(R (R Z3903 u32 32) u96 96),Z934⟩,⟨Z1224,Z2356,(R (R Z4070 u32 32) u96 96),Z1224⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u63 Z1568 63),(R (R Z2747 u119 119) u125 125),(R u73 (R u65 Z441 65) 73)⟩,⟨Z713,Z1988,(R Z3121 u123 123),Z713⟩,⟨(R u82 Z1008 82),(R Z2218 u111 111),Z3938,(R u82 Z1008 82)⟩,⟨(R u73 Z1280 73),(R u63 Z2394 63),Z4118,(R u73 Z1280 73)⟩⟩,⟨⟨Z519,(R (R Z1794 u67 67) u97 97),(R u63 Z2815 63),Z519⟩,⟨(R (R Z776 u95 95) u111 111),Z2040,(R u63 Z3239 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2257,Z3975,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1375,(R u128 Z2477 128),Z4154,Z1375⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z1445 u96 96),Z2624,(R (R Z296 u66 66) u69 69)⟩,⟨Z612,Z1881,(R (R Z2933 u59 59) u185 185),Z612⟩,⟨Z816,Z2093,Z3559,Z816⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z4053,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z382,(R u62 Z1507 62),Z2683,Z382⟩,⟨(R u73 Z651 73),(R u98 Z1943 98),(R (R Z3017 u114 114) u126 126),(R u73 Z651 73)⟩,⟨Z952,(R u98 Z2158 98),Z3914,Z952⟩,⟨Z1235,Z2364,(R (R Z4076 u32 32) u96 96),Z1235⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u63 Z1573 63),(R (R Z2752 u119 119) u125 125),(R u73 (R u65 Z449 65) 73)⟩,⟨Z719,(R (R Z2008 u111 111) u119 119),(R u63 (R u62 Z3128 62) 63),Z719⟩,⟨Z1021,Z2223,Z3951,Z1021⟩,⟨(R u82 Z1325 82),(R u63 Z2401 63),Z4124,(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 Z541 73),(R u34 Z1800 34),(R u63 Z2823 63),(R u73 Z541 73)⟩,⟨Z781,Z2044,(R u63 Z3246 63),Z781⟩,⟨(R u82 Z1108 82),Z2267,(R (R Z4019 u32 32) u96 96),(R u82 Z1108 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u128 Z2481 128),Z4159,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z309,(R Z1470 u157 157),(R (R Z2642 u119 119) u123 123),Z309⟩,⟨Z616,(R (R Z1901 u69 69) u97 97),(R (R Z2959 u123 123) u125 125),Z616⟩,⟨(R Z829 u96 96),(R u73 Z2100 73),Z3697,(R Z829 u96 96)⟩,⟨Z1182,(R u62 Z2332 62),Z4059,Z1182⟩⟩,⟨⟨Z401,(R u62 Z1519 62),Z2704,Z401⟩,⟨Z660,Z1958,(R (R (R Z3092 u59 59) u64 64) u188 188),Z660⟩,⟨(R (R Z967 u67 67) u81 81),Z2170,Z3924,(R (R Z967 u67 67) u81 81)⟩,⟨(R u73 Z1264 73),(R Z2378 u126 126),Z4105,(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 Z486 73),(R u98 Z1739 98),Z2783,(R u73 Z486 73)⟩,⟨Z723,Z2013,(R u63 Z3138 63),Z723⟩,⟨(R Z1046 u17 17),Z2233,Z3959,(R Z1046 u17 17)⟩,⟨(R u82 Z1332 82),(R (R Z2456 u64 64) u176 176),Z4130,(R u82 Z1332 82)⟩⟩,⟨⟨Z548,(R u98 Z1828 98),(R (R Z2883 u64 64) u184 184),Z548⟩,⟨Z788,Z2052,(R u128 (R u127 Z3298 127) 128),Z788⟩,⟨(R u82 Z1115 82),Z2275,Z4034,(R u82 Z1115 82)⟩,⟨Z1402,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1402,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z1428,Z2594,Z185⟩,⟨Z565,(R u98 Z1839 98),(R u128 Z2902 128),Z565⟩,⟨Z804,Z2059,Z3469,Z804⟩,⟨(R Z1154 u151 151),(R Z2300 u173 173),Z4041,(R Z1154 u151 151)⟩⟩,⟨⟨Z336,Z1490,Z2655,Z336⟩,⟨Z628,(R u34 Z1911 34),Z2965,Z628⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2117,Z3896,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1214,(R u62 Z2343 62),(R (R Z4067 u32 32) u96 96),Z1214⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1550 u96 96) u126 126),Z2733,(R u73 (R u65 Z434 65) 73)⟩,⟨Z706,(R Z1982 u167 167),(R u128 Z3110 128),Z706⟩,⟨(R u82 Z999 82),Z2198,Z3931,(R u82 Z999 82)⟩,⟨(R u73 Z1273 73),(R u63 Z2388 63),Z4112,(R u73 Z1273 73)⟩⟩,⟨⟨(R Z511 u66 66),Z1778,(R u63 Z2808 63),(R Z511 u66 66)⟩,⟨(R (R Z773 u95 95) u111 111),Z2021,(R (R (R u62 Z3200 62) u64 64) u190 190),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2254,Z3970,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1367 u59 59) u155 155),Z2474,Z4138,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z287,Z1440,(R (R Z2619 u59 59) u179 179),Z287⟩,⟨Z607,Z1866,Z2912,Z607⟩,⟨Z810,(R (R Z2088 u9 9) u33 33),Z3496,Z810⟩,⟨Z1161,Z2320,Z4047,Z1161⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1497 u95 95) u125 125),Z2680,(R (R Z349 u67 67) u69 69)⟩,⟨Z647,(R u98 Z1937 98),Z3001,Z647⟩,⟨Z935,(R u98 Z2151 98),Z3908,Z935⟩,⟨Z1227,Z2357,(R (R Z4073 u32 32) u96 96),Z1227⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u63 Z1569 63),(R (R Z2748 u119 119) u125 125),(R u73 (R u65 Z443 65) 73)⟩,⟨Z716,Z1991,(R u63 (R u62 Z3125 62) 63),Z716⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z3944,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R u63 Z2396 63),Z4119,(R u82 Z1316 82)⟩⟩,⟨⟨Z522,(R (R Z1795 u67 67) u97 97),(R u63 Z2817 63),Z522⟩,⟨Z777,Z2041,(R u63 Z3240 63),Z777⟩,⟨(R u18 Z1077 18),Z2258,Z3976,(R u18 Z1077 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 Z2478 128),Z4155,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z1446 u96 96),Z2630,(R (R Z298 u66 66) u69 69)⟩,⟨Z613,Z1886,(R (R Z2934 u59 59) u185 185),Z613⟩,⟨Z818,(R u73 Z2094 73),Z3632,Z818⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z4054,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z385,Z1508,(R Z2697 u114 114),Z385⟩,⟨Z654,(R u98 Z1944 98),Z3071,Z654⟩,⟨Z961,(R u98 Z2160 98),Z3916,Z961⟩,⟨Z1248,Z2368,(R (R Z4077 u32 32) u96 96),Z1248⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,(R u73 (R u65 Z450 65) 73)⟩,⟨Z720,(R (R Z2009 u111 111) u119 119),(R u63 Z3135 63),Z720⟩,⟨Z1023,Z2224,Z3952,Z1023⟩,⟨(R u82 Z1328 82),(R u63 Z2402 63),Z4127,(R u82 Z1328 82)⟩⟩,⟨⟨(R u73 Z542 73),(R u34 Z1801 34),(R u63 Z2824 63),(R u73 Z542 73)⟩,⟨Z782,Z2045,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z782⟩,⟨(R u82 Z1109 82),Z2270,Z4028,(R u82 Z1109 82)⟩,⟨Z1394,(R Z2483 u111 111),Z4160,Z1394⟩⟩⟩,⟨⟨⟨Z310,(R Z1471 u157 157),(R (R Z2645 u119 119) u123 123),Z310⟩,⟨Z617,(R (R Z1903 u69 69) u97 97),(R (R Z2960 u123 123) u125 125),Z617⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2102,Z3765,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1192,Z2333,Z4060,Z1192⟩⟩,⟨⟨Z402,Z1532,(R Z2721 u181 181),Z402⟩,⟨(R u73 Z663 73),Z1961,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u73 Z663 73)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2191 u59 59) u171 171),(R (R Z3925 u32 32) u96 96),(R (R Z969 u67 67) u81 81)⟩,⟨Z1265,(R Z2379 u126 126),Z4108,Z1265⟩⟩,⟨⟨(R u73 Z488 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2789,(R u73 Z488 73)⟩,⟨Z724,Z2016,(R u63 Z3139 63),Z724⟩,⟨Z1051,Z2242,Z3964,Z1051⟩,⟨Z1337,(R (R Z2458 u64 64) u176 176),Z4131,Z1337⟩⟩,⟨⟨(R u73 Z550 73),(R u98 Z1829 98),(R (R Z2884 u64 64) u184 184),(R u73 Z550 73)⟩,⟨Z790,Z2053,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z790⟩,⟨(R u82 Z1119 82),Z2276,(R (R Z4035 u32 32) u96 96),(R u82 Z1119 82)⟩,⟨Z1403,Z2525,Z1403,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1429,Z2595,(R (R Z190 u66 66) u67 67)⟩,⟨Z597,(R u98 Z1840 98),(R u128 Z2903 128),Z597⟩,⟨Z805,Z2063,Z3488,Z805⟩,⟨(R Z1155 u151 151),(R Z2302 u173 173),Z4044,(R Z1155 u151 151)⟩⟩,⟨⟨Z346,(R Z1494 u95 95),Z2656,Z346⟩,⟨Z633,(R u34 Z1916 34),(R u62 Z2966 62),Z633⟩,⟨Z917,(R u34 Z2119 34),Z3897,Z917⟩,⟨Z1215,Z2344,(R (R Z4068 u32 32) u96 96),Z1215⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1552 u96 96) u126 126),Z2736,(R u73 (R u65 Z437 65) 73)⟩,⟨Z707,(R Z1983 u167 167),(R u128 Z3114 128),Z707⟩,⟨(R u82 Z1000 82),Z2211,Z3934,(R u82 Z1000 82)⟩,⟨Z1274,(R u63 Z2390 63),Z4114,Z1274⟩⟩,⟨⟨Z512,Z1780,(R u63 Z2811 63),Z512⟩,⟨(R (R Z774 u95 95) u111 111),Z2031,(R (R (R u62 Z3201 62) u64 64) u190 190),(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2255,Z3971,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1369,(R u128 Z2475 128),Z4139,Z1369⟩⟩⟩,⟨⟨⟨Z288,(R Z1442 u96 96),(R (R Z2620 u59 59) u179 179),Z288⟩,⟨Z610,(R Z1875 u33 33),Z2920,Z610⟩,⟨Z812,(R (R Z2089 u9 9) u33 33),Z3521,Z812⟩,⟨Z1167,(R (R Z2323 u111 111) u125 125),Z4048,Z1167⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1499 u95 95) u125 125),Z2681,(R (R Z352 u67 67) u69 69)⟩,⟨Z648,(R u98 Z1938 98),(R (R Z3013 u114 114) u126 126),Z648⟩,⟨Z948,(R u98 Z2154 98),Z3909,Z948⟩,⟨(R Z1230 u96 96),Z2359,(R (R Z4074 u32 32) u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u63 Z1571 63),(R Z2749 u119 119),(R u73 (R u65 Z446 65) 73)⟩,⟨Z717,Z1997,(R u63 (R u62 Z3126 62) 63),Z717⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),(R (R Z3946 u32 32) u96 96),(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2398 63),Z4121,(R u82 Z1319 82)⟩⟩,⟨⟨Z531,(R (R Z1796 u67 67) u97 97),(R u63 Z2820 63),Z531⟩,⟨Z778,Z2042,(R u63 Z3244 63),Z778⟩,⟨(R u82 Z1103 82),Z2259,Z3977,(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2479,Z4156,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z300,Z1447,Z2636,Z300⟩,⟨Z614,Z1892,(R (R Z2935 u59 59) u185 185),Z614⟩,⟨Z821,Z2096,Z3641,Z821⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z4055,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z392,(R u62 Z1509 62),(R Z2699 u114 114),Z392⟩,⟨(R u73 Z656 73),(R u98 Z1948 98),Z3085,(R u73 Z656 73)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2161 98),Z3919,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1260 u9 9) u17 17),Z2370,Z4103,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1735 98),(R u62 Z2755 62),(R u73 (R u65 Z452 65) 73)⟩,⟨Z721,(R (R Z2010 u111 111) u119 119),(R u63 Z3136 63),Z721⟩,⟨Z1027,Z2229,Z3956,Z1027⟩,⟨(R u82 Z1329 82),Z2435,Z4128,(R u82 Z1329 82)⟩⟩,⟨⟨Z544,(R u98 Z1826 98),(R u63 Z2826 63),Z544⟩,⟨Z784,Z2046,(R u128 (R u127 Z3295 127) 128),Z784⟩,⟨(R u82 Z1113 82),Z2271,Z4029,(R u82 Z1113 82)⟩,⟨Z1397,Z2488,Z4163,Z1397⟩⟩⟩,⟨⟨⟨Z320,(R Z1473 u157 157),(R (R Z2646 u119 119) u123 123),Z320⟩,⟨Z618,(R (R Z1904 u69 69) u97 97),(R (R Z2961 u123 123) u125 125),Z618⟩,⟨(R u82 Z906 82),(R u73 Z2103 73),Z3854,(R u82 Z906 82)⟩,⟨(R Z1208 u32 32),(R u62 Z2339 62),Z4061,(R Z1208 u32 32)⟩⟩,⟨⟨Z403,Z1534,(R Z2722 u181 181),Z403⟩,⟨(R Z668 u69 69),Z1964,(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z668 u69 69)⟩,⟨(R u18 Z981 18),(R (R Z2193 u59 59) u171 171),Z3928,(R u18 Z981 18)⟩,⟨(R u73 Z1267 73),(R Z2380 u126 126),Z4109,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 Z489 73),Z1746,(R (R Z2801 u114 114) u126 126),(R u73 Z489 73)⟩,⟨Z752,Z2017,(R u63 Z3140 63),Z752⟩,⟨Z1053,Z2250,Z3965,Z1053⟩,⟨Z1341,(R (R Z2459 u64 64) u176 176),Z4135,Z1341⟩⟩,⟨⟨(R u73 Z551 73),(R u98 Z1836 98),(R u128 Z2896 128),(R u73 Z551 73)⟩,⟨Z792,Z2055,Z3317,Z792⟩,⟨(R u82 Z1120 82),Z2282,Z4038,(R u82 Z1120 82)⟩,⟨Z1404,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1404,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
