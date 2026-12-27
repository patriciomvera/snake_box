import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 811075) (lf 126453501706256) (lf 9518817198302440800262)) (node (lf 7969822190145161576596) (lf 53332287348809) (lf 1335374) (lf 7969822190145161576596)) (node (lf 819750800901554310) (lf 68727060930667) (lf 639043) (lf 819750800901554310)) (node (lf 100617260679318) (lf 139104664395965) (lf 136355548954736) (lf 100617260679318))) (node (node (lf 13356032135) (lf 109964519030918) (lf 136349643374616) (lf 13356032135)) (node (lf 12550627467) (lf 1810525) (lf 100067235512366) (lf 12550627467)) (node (lf 61026049777679) (lf 132507057856721) (lf 16644595832) (lf 61026049777679)) (node (lf 4501284809600976371738) (lf 8658067553) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 43433863553039) (lf 495439944778072134) (lf 126454307012636) (lf 43433863553039)) (node (lf 35736342749209) (lf 133606435250403) (lf 12214599734) (lf 35736342749209)) (node (lf 62125695688721) (lf 68727597867123) (lf 15704342614) (lf 62125695688721)) (node (lf 139101174472891) (lf 3309863) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 14161436819) (lf 16309182611) (lf 1875998) (lf 14161436819)) (node (lf 1368227) (lf 127008761233574) (lf 126456320278586) (lf 1368227)) (node (lf 133602945163411) (lf 2039929) (lf 16108003440) (lf 133602945163411)) (node (lf 4228243487) (lf 83572547584016) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 1597575) (lf 1859779) (lf 138548129792016) (lf 1597575)) (node (lf 1269787) (lf 66526963769417) (lf 15435874339) (lf 1269787)) (node (lf 58827831894059) (lf 1135039063399366860) (lf 786499) (lf 58827831894059)) (node (lf 66524816023593) (lf 139104060407996) (lf 138555109113976) (lf 66524816023593))) (node (node (lf 2885902347) (lf 15638077641) (lf 10940022812) (lf 2885902347)) (node (lf 8117414157133615939724) (lf 53332555702301) (lf 13087653934) (lf 8117414157133615939724)) (node (lf 4058562945784431820814) (lf 132506990543024) (lf 786510) (lf 4058562945784431820814)) (node (lf 103366643826858) (lf 8658034753) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 43432789794823) (lf 1712209) (lf 136349911810076) (lf 43432789794823)) (node (lf 35736342732825) (lf 1876069) (lf 131953610063926) (lf 35736342732825)) (node (lf 132503030849681) (lf 1135041812513980628) (lf 16912449622) (lf 132503030849681)) (node (lf 138551351550138) (lf 3277117) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 1237015) (lf 16443449557) (lf 16241279006) (lf 1237015)) (node (lf 827437) (lf 132506789404873) (lf 136351925076026) (lf 827437)) (node (lf 4094074931) (lf 136905574121656) (lf 16912449637) (lf 4094074931)) (node (lf 4722659250934311682080) (lf 10939924496) (lf 4722659250934311682080) (lf 4722659250934311682080)))) (node (node (node (lf 1335443) (lf 1745097) (lf 102264782405656) (lf 1335443)) (node (lf 32437673615379) (lf 119311240331416) (lf 16107044899) (lf 32437673615379)) (node (lf 129204361715851) (lf 7584210991) (lf 15435874371) (lf 129204361715851)) (node (lf 136902151184537) (lf 1007735) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 11476787339) (lf 15772246155) (lf 105563585773596) (lf 11476787339)) (node (lf 279240771163602958) (lf 14832738461) (lf 131953073193006) (lf 279240771163602958)) (node (lf 96768768688270) (lf 4501537041969656250418) (lf 15704342606) (lf 96768768688270)) (node (lf 1548349) (lf 3187075) (lf 1548349) (lf 1548349))) (node (node (lf 79174434898054) (lf 53331750412305) (lf 12214255646) (lf 79174434898054)) (node (lf 88521223381137) (lf 2007269) (lf 105565599039546) (lf 88521223381137)) (node (lf 131954281685136) (lf 8121147479) (lf 16107044960) (lf 131954281685136)) (node (lf 4362592311) (lf 3342661) (lf 4362592311) (lf 4362592311))) (node (node (lf 47832447049751) (lf 48934106488855) (lf 12215148598) (lf 47832447049751)) (node (lf 56628540153895) (lf 1117024664621449416) (lf 12885540928) (lf 56628540153895)) (node (lf 4353710855362368126998) (lf 8389615723) (lf 133056342933606) (lf 4353710855362368126998)) (node (lf 106115490054320) (lf 105562780467216) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 11208302727) (lf 1026937276964864194) (lf 10201251864) (lf 11208302727)) (node (lf 102814874558603) (lf 1728715) (lf 16643981347) (lf 102814874558603)) (node (lf 1433647) (lf 7449927759) (lf 16107044931) (lf 1433647)) (node (lf 67624059232283) (lf 974911) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 112159850864778) (lf 15906513101) (lf 10469687324) (lf 112159850864778)) (node (lf 18144022470673) (lf 576514084792107040) (lf 105565330604086) (lf 18144022470673)) (node (lf 35737416622125) (lf 134156727894194) (lf 16912449614) (lf 35737416622125)) (node (lf 68723839311931) (lf 3244315) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10403111059) (lf 114912656949392) (lf 1597470) (lf 10403111059)) (node (lf 319523) (lf 4353927054535982366758) (lf 12482953274) (lf 319523)) (node (lf 63225878470707) (lf 7986896951) (lf 15436914790) (lf 63225878470707)) (node (lf 4228341807) (lf 3318163) (lf 4228341807) (lf 4228341807))) (node (node (lf 101715631349911) (lf 531473140380385302) (lf 1597475) (lf 101715631349911)) (node (lf 88859811120682653817520134) (lf 129758144512202) (lf 128655746220096) (lf 88859811120682653817520134)) (node (lf 101717107957911) (lf 8255266875) (lf 133056611369066) (lf 101717107957911)) (node (lf 1597507) (lf 9664380944) (lf 1597507) (lf 1597507))))) (node (node (node (node (lf 1138823) (lf 1630403) (lf 128652524994576) (lf 1138823)) (node (lf 7969822186296669536392) (lf 66526963769431) (lf 1335382) (lf 7969822186296669536392)) (node (lf 1035923583015338118) (lf 139104396091627) (lf 1597518) (lf 1035923583015338118)) (node (lf 1515577) (lf 139104597410012) (lf 138554572243056) (lf 1515577))) (node (node (lf 84122371432583) (lf 5436416071) (lf 138548666662936) (lf 84122371432583)) (node (lf 121506840682651) (lf 68725987057749) (lf 102266258800686) (lf 121506840682651)) (node (lf 2287612463763440320526) (lf 132507057856689) (lf 16912449603) (lf 2287612463763440320526)) (node (lf 103916399648939) (lf 8658067521) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 25840603750411) (lf 495439944778072078) (lf 128653330300956) (lf 25840603750411)) (node (lf 53328528793625) (lf 8634112179769926238370) (lf 15369420854) (lf 53328528793625)) (node (lf 62126769446929) (lf 139104933028083) (lf 16107044950) (lf 62126769446929)) (node (lf 139100906021021) (lf 3326247) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 86321931657363) (lf 5973385299) (lf 15435874334) (lf 86321931657363)) (node (lf 1400995) (lf 1908841) (lf 128655343566906) (lf 1400995)) (node (lf 837769598262853778) (lf 4722911483303528431672) (lf 16242221170) (lf 837769598262853778)) (node (lf 1581121) (lf 85771570872336) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 85772107743256) (lf 1204363)) (node (lf 17044376608787) (lf 66526963769369) (lf 15436374118) (lf 17044376608787)) (node (lf 90068884532266470469812234) (lf 7584211051) (lf 1597536) (lf 90068884532266470469812234)) (node (lf 106115288719513) (lf 1056891) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 5033385995) (lf 15638143177) (lf 95667980976156) (lf 5033385995)) (node (lf 8117414155484147122316) (lf 68725987057693) (lf 11677646894) (lf 8117414155484147122316)) (node (lf 4058562945234340462606) (lf 132506722107568) (lf 827470) (lf 4058562945234340462606)) (node (lf 103366643826842) (lf 8657969249) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 43433863667727) (lf 53331750412365) (lf 138548935098396) (lf 43433863667727)) (node (lf 53328528777233) (lf 1876195) (lf 133053121708086) (lf 53328528777233)) (node (lf 132504104607889) (lf 1135043461982748884) (lf 1876064) (lf 132504104607889)) (node (lf 138551150198940) (lf 3350935) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 47830836387863) (lf 14564368533) (lf 16643981342) (lf 47830836387863)) (node (lf 10773348927599370633250) (lf 136904835915977) (lf 138550948364346) (lf 10773348927599370633250)) (node (lf 7852236853) (lf 136905573990584) (lf 16913309820) (lf 7852236853)) (node (lf 4722659250934043246624) (lf 95667175669776) (lf 4722659250934043246624) (lf 4722659250934043246624)))) (node (node (node (lf 1597587) (lf 1876169) (lf 105563317338136) (lf 1597587)) (node (lf 32437673615371) (lf 1810643) (lf 16107462768) (lf 32437673615371)) (node (lf 129205167022219) (lf 7449960551) (lf 15436636262) (lf 129205167022219)) (node (lf 1531963) (lf 1007727) (lf 1531963) (lf 1531963))) (node (node (lf 11476885643) (lf 6241755211) (lf 10469531676) (lf 11476885643)) (node (lf 279240771163570190) (lf 16980353181) (lf 136351119769646) (lf 279240771163570190)) (node (lf 96768768655502) (lf 134706483585203) (lf 16107044942) (lf 96768768655502)) (node (lf 35738222026805) (lf 3227907) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 3422773267) (lf 62128917192721) (lf 12482723870) (lf 3422773267)) (node (lf 106113677893785) (lf 1892455) (lf 12482797626) (lf 106113677893785)) (node (lf 1466419) (lf 8121147447) (lf 16241279072) (lf 1466419)) (node (lf 4362592303) (lf 3244363) (lf 4362592303) (lf 4362592303))) (node (node (lf 100615582834835) (lf 65426915254295) (lf 12482723875) (lf 100615582834835)) (node (lf 30239724199943) (lf 1925227) (lf 12885688384) (lf 30239724199943)) (node (lf 4353710855362368028694) (lf 8389615675) (lf 136354877866086) (lf 4353710855362368028694)) (node (lf 106115490054304) (lf 9664225296) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 10201333784) (lf 10134610055)) (node (lf 10537361547) (lf 1728667) (lf 16644333688) (lf 10537361547)) (node (lf 26941189349391) (lf 7449927727) (lf 16107724912) (lf 26941189349391)) (node (lf 4501284810151336230954) (lf 576527830432464958) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 1171471) (lf 14027432077) (lf 10469769244) (lf 1171471)) (node (lf 35736342749213) (lf 576514084792041504) (lf 12214362166) (lf 35736342749213)) (node (lf 35737416622121) (lf 134156727763122) (lf 786518) (lf 35737416622121)) (node (lf 68723839311901) (lf 3178789) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013723795) (lf 1728595) (lf 639006) (lf 12013723795)) (node (lf 352291) (lf 4353927053985891008550) (lf 12483035194) (lf 352291)) (node (lf 92487031319405306755432466) (lf 7986798679) (lf 15704342629) (lf 92487031319405306755432466)) (node (lf 4228341791) (lf 3285391) (lf 4228341791) (lf 4228341791))) (node (node (lf 119307817394327) (lf 531472590289027094) (lf 1335363) (lf 119307817394327)) (node (lf 100617059360903) (lf 129758144512170) (lf 131954281152576) (lf 100617059360903)) (node (lf 101167352135846) (lf 4722929499901061201980) (lf 136355146301546) (lf 101167352135846)) (node (lf 581699) (lf 9664462864) (lf 581699) (lf 581699))))) (node (node (node (node (lf 1204359) (lf 1663171) (lf 131951059927056) (lf 1204359)) (node (lf 7969822190145161576584) (lf 53332287348761) (lf 1335392) (lf 7969822190145161576584)) (node (lf 1035927981061849222) (lf 139104396091597) (lf 704579) (lf 1035927981061849222)) (node (lf 66524816023607) (lf 139104597409980) (lf 136355683172466) (lf 66524816023607))) (node (node (lf 109960827576454) (lf 14564270279) (lf 10469228572) (lf 109960827576454)) (node (lf 121508719763613) (lf 53332555767837) (lf 105564793733166) (lf 121508719763613)) (node (lf 4058562945784431853606) (lf 132506990739664) (lf 16913031292) (lf 4058562945784431853606)) (node (lf 103916399648923) (lf 8658034801) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 43432789794827) (lf 495439944778039310) (lf 131951865233436) (lf 43432789794827)) (node (lf 53328528793617) (lf 8929260084949279064226) (lf 126456051843126) (lf 53328528793617)) (node (lf 106114751783057) (lf 139104664576213) (lf 16241279062) (lf 106114751783057)) (node (lf 139101174472861) (lf 3326251) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 117108525703317) (lf 6241820755) (lf 15704342558) (lf 117108525703317)) (node (lf 1466531) (lf 66528037642343) (lf 131953878499386) (lf 1466531)) (node (lf 1089971177395601554) (lf 136905641238745) (lf 16643981413) (lf 1089971177395601554)) (node (lf 35738222010417) (lf 9663922192) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 1335435) (lf 1679555) (lf 10200793112) (lf 1335435)) (node (lf 17044376608779) (lf 136903762026649) (lf 15704342563) (lf 17044376608779)) (node (lf 102816082649227) (lf 7584211047) (lf 1876035) (lf 102816082649227)) (node (lf 136902151184567) (lf 1056887) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 5033517067) (lf 1663051) (lf 100066027552796) (lf 5033517067)) (node (lf 17044242358287) (lf 16980353237) (lf 11677728814) (lf 17044242358287)) (node (lf 97318524510375) (lf 1990771) (lf 1876046) (lf 97318524510375)) (node (lf 103366643761306) (lf 8657838145) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 96216999387275) (lf 53331750412361) (lf 1335326) (lf 96216999387275)) (node (lf 53330676293661) (lf 1908965) (lf 136351656640566) (lf 53330676293661)) (node (lf 105564995960976) (lf 8121147507) (lf 15435874400) (lf 105564995960976)) (node (lf 138551351550108) (lf 3178821) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 47830836371475) (lf 16443482325) (lf 16912449566) (lf 47830836371475)) (node (lf 1867938) (lf 136905372803273) (lf 12885450816) (lf 1867938)) (node (lf 1499191) (lf 136904768684216) (lf 128658296356966) (lf 1499191)) (node (lf 106115557171377) (lf 100065222246416) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 873787397950750854) (lf 1876173) (lf 10201096216) (lf 873787397950750854)) (node (lf 10404224881745549475850) (lf 1810635) (lf 16241279011) (lf 10404224881745549475850)) (node (lf 837765199679471754) (lf 7449960527) (lf 15704342595) (lf 837765199679471754)) (node (lf 33539064422427) (lf 1007679) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 13624500363) (lf 6241787981) (lf 13087506460) (lf 13624500363)) (node (lf 1318945) (lf 1135028616360984732) (lf 138550143057966) (lf 1318945)) (node (lf 96218677297294) (lf 133605898215603) (lf 16241279054) (lf 96218677297294)) (node (lf 35738222026797) (lf 3293443) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 5570256915) (lf 132505178579089) (lf 12885426206) (lf 5570256915)) (node (lf 106113677861009) (lf 4353927054535982596166) (lf 13087752250) (lf 106113677861009)) (node (lf 32439284441139) (lf 7986896999) (lf 16643981408) (lf 32439284441139)) (node (lf 4362592287) (lf 3342667) (lf 4362592287) (lf 4362592287))) (node (node (lf 100615582834823) (lf 531473140380483654) (lf 12483584058) (lf 100615582834823)) (node (lf 56628540203047) (lf 4501501009324950700074) (lf 15369502784) (lf 56628540203047)) (node (lf 4353710854812276670486) (lf 8255332459) (lf 138553901154406) (lf 4353710854812276670486)) (node (lf 106115489988768) (lf 13087408144) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 11208351879) (lf 47834058006599) (lf 15369175064) (lf 11208351879)) (node (lf 12550643867) (lf 1663131) (lf 16912449571) (lf 12550643867)) (node (lf 26941189316623) (lf 7449731119) (lf 16241942642) (lf 26941189316623)) (node (lf 4501284810151336230938) (lf 8658067577) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 25840603766799) (lf 15906480269) (lf 10469810204) (lf 25840603766799)) (node (lf 53328528793629) (lf 576514084523606048) (lf 12214452278) (lf 53328528793629)) (node (lf 35737416622097) (lf 133605831098546) (lf 1876054) (lf 35737416622097)) (node (lf 95509714816837451367415836) (lf 3260709) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 14161207443) (lf 12470512450370236071954) (lf 704542) (lf 14161207443)) (node (lf 417827) (lf 127558852821190) (lf 12483076154) (lf 417827)) (node (lf 102816619585683) (lf 7986798647) (lf 15705350250) (lf 102816619585683)) (node (lf 4228309039) (lf 3252619) (lf 4228309039) (lf 4228309039))) (node (node (lf 101715631349909) (lf 1777753) (lf 1597603) (lf 101715631349909)) (node (lf 127005875364007) (lf 129207784521898) (lf 136352327729216) (lf 127005875364007)) (node (lf 101167352135830) (lf 4722929499900524331068) (lf 138554169589866) (lf 101167352135830)) (node (lf 614467) (lf 9664503824) (lf 614467) (lf 614467))))) (node (node (node (node (lf 1335431) (lf 1728707) (lf 136349106503696) (lf 1335431)) (node (lf 7969822190145161560200) (lf 66526426882073) (lf 1876003) (lf 7969822190145161560200)) (node (lf 1400875) (lf 1135037413930598604) (lf 1597526) (lf 1400875)) (node (lf 66524816023605) (lf 139104597278908) (lf 138554706460786) (lf 66524816023605))) (node (node (lf 1812062219) (lf 15638012103) (lf 10469269532) (lf 1812062219)) (node (lf 8117414157133615939732) (lf 68725987057741) (lf 11677491246) (lf 8117414157133615939732)) (node (lf 4058562945784431853582) (lf 132506990739632) (lf 704590) (lf 4058562945784431853582)) (node (lf 102816351084699) (lf 8658034785) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 25840603750407) (lf 495439394686681102) (lf 133051376877596) (lf 25840603750407)) (node (lf 53330676293663) (lf 8929278099347788546210) (lf 128655075131446) (lf 53330676293663)) (node (lf 132504104607919) (lf 1117027414004498644) (lf 16643981398) (lf 132504104607919)) (node (lf 105565801365660) (lf 3309875) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 116558702747794) (lf 16443416787) (lf 16107044894) (lf 116558702747794)) (node (lf 1859747) (lf 136905372803303) (lf 133053390143546) (lf 1859747)) (node (lf 1089973376418857106) (lf 136905574121688) (lf 16644874360) (lf 1089973376418857106)) (node (lf 4722659250934311747616) (lf 9663963152) (lf 4722659250934311747616) (lf 4722659250934311747616)))) (node (node (node (lf 1597579) (lf 1745091) (lf 10939990040) (lf 1597579)) (node (lf 32437673631771) (lf 136903761928345) (lf 15704809578) (lf 32437673631771)) (node (lf 129205167055019) (lf 7584211023) (lf 1876163) (lf 129205167055019)) (node (lf 136901614297241) (lf 1056831) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476770955) (lf 12175328511995280900106) (lf 102265050841116) (lf 11476770955)) (node (lf 279240771163602966) (lf 16980353229) (lf 15369355310) (lf 279240771163602966)) (node (lf 96768768688294) (lf 4501537042520553046066) (lf 15435874382) (lf 96768768688294)) (node (lf 102816283967642) (lf 3162371) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 96216999387271) (lf 62128917192783) (lf 11677319198) (lf 96216999387271)) (node (lf 53328528744465) (lf 1941733) (lf 138550679928886) (lf 53328528744465)) (node (lf 131953275027600) (lf 8121147495) (lf 15704342624) (lf 131953275027600)) (node (lf 4362592315) (lf 3227973) (lf 4362592315) (lf 4362592315))) (node (node (lf 47830836371463) (lf 16443416725) (lf 11678277678) (lf 47830836371463)) (node (lf 1368103) (lf 1080992019110461640) (lf 13087801408) (lf 1368103)) (node (lf 4353710855362368127014) (lf 8389615731) (lf 131956831289446) (lf 4353710855362368127014)) (node (lf 106115557105825) (lf 102264245534736) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 4764852231) (lf 1876181) (lf 13087473688) (lf 4764852231)) (node (lf 10537361555) (lf 1810587) (lf 16241680498) (lf 10537361555)) (node (lf 1053937981793255562) (lf 7449960495) (lf 15705071722) (lf 1053937981793255562)) (node (lf 67624059232299) (lf 974959) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 112710479126669) (lf 15906480331) (lf 10469621788) (lf 112710479126669)) (node (lf 18144022470681) (lf 576514084792107088) (lf 102266795671606) (lf 18144022470681)) (node (lf 1450033) (lf 134156727894226) (lf 16643981390) (lf 1450033)) (node (lf 35738222026781) (lf 3326211) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 12013707411) (lf 132505178546321) (lf 548894) (lf 12013707411)) (node (lf 105563922071696) (lf 4353927054535982596134) (lf 12482887738) (lf 105563922071696)) (node (lf 32439284424723) (lf 7986896983) (lf 16912449632) (lf 32439284424723)) (node (lf 4228341815) (lf 3342675) (lf 4228341815) (lf 4228341815))) (node (node (lf 83573018345606) (lf 531473140380483606) (lf 12886237248) (lf 83573018345606)) (node (lf 88859811084653856798556166) (lf 130307900137643) (lf 126456722931776) (lf 88859811084653856798556166)) (node (lf 101717107957927) (lf 8255332411) (lf 131957099724906) (lf 101717107957927)) (node (lf 106115221553312) (lf 9664315408) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208417415) (lf 56630687948871) (lf 128653061865496) (lf 11208417415)) (node (lf 12550627475) (lf 120960373571738) (lf 16912769148) (lf 12550627475)) (node (lf 61026184060943) (lf 70926084186161) (lf 16643981379) (lf 61026184060943)) (node (lf 4501284810151336165402) (lf 8658067569) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 43432789811215) (lf 44535523106831) (lf 15369207836) (lf 43432789811215)) (node (lf 18144022437905) (lf 63229100089443) (lf 12214517814) (lf 18144022437905)) (node (lf 62126769446959) (lf 2007157) (lf 15435874390) (lf 62126769446959)) (node (lf 106115557187741) (lf 3309861) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 12013756563) (lf 16309199059) (lf 786462) (lf 12013756563)) (node (lf 811043) (lf 127558852821158) (lf 15369453626) (lf 811043)) (node (lf 133603213631667) (lf 7986667575) (lf 16107044965) (lf 133603213631667)) (node (lf 4228309023) (lf 3187075) (lf 4228309023) (lf 4228309023))) (node (node (lf 6789122479188201341064) (lf 53332287348821) (lf 639011) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 1941613) (lf 138551351017536) (lf 127005875298439)) (node (lf 101167352037526) (lf 139104664527037) (lf 133057014022256) (lf 101167352037526)) (node (lf 680003) (lf 15369109520) (lf 680003) (lf 680003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e0a081430949 0x50c1f5813f07e1 0x93c18782408287 0xc34187852e8b17) (w 0x163e16082dc8b1b 0x2ca2c8c0c70579 0xc341cd459383aa 0x7440c2816e8b2b)) (q (w 0x166608781348b2f 0x166e03a80fb02fd 0x167612980cf0579 0x11522cfc1d90949) (w 0x14fa2d0c4b903be 0x151a2d1c34f06a2 0x168e2d1857306b6 0x16961a8835f0999))) (q (q (w 0x16942a38353097d 0x16a608481268b4f 0x128e0e981cf0945 0x13a42d5c2830579) (w 0xb7a2d6c4d909b6 0x16c617385af81fa 0x7a22d9c1d503d1 0x26c00a45b5839e)) (q (w 0xe8c2ab45b7812e 0x135423a85b68b73 0x149400a45b7813a 0x11dc00a45bb893e) (w 0x142c00a447789de 0x11d400a4485890a 0xb441c1447589aa 0x3f40c044d5859e)))) (q (q (q (w 0xabe15782188b7b 0x130425f82830999 0x14ec1a885548b7f 0x130c23880ec8b83) (w 0x14f424180ec88e3 0x15ac24f80ec8907 0xdea2e1c1c1093f 0x3940d445c586de)) (q (w 0xb441c245c781c6 0x171c07685c9859e 0x13a22e5c49f0b8f 0x11aa2e6c4d906a2) (w 0x116a2e7c45d06a2 0x11422e8c467061e 0xd0c1b545d383a2 0xdac16880ec8bab))) (q (q (w 0xb4419c45d781c2 0xcc0d445d98596 0x43c09745db8356 0x177e0a381f08bbb) (w 0x160a2f0c3430671 0xd9a25ac4b5028e 0xe742aa45e38686 0xe9c23545e58742)) (q (w 0xeac2aa45e788be 0xe9c27e45e9874a 0xea42aa45eb89e6 0x13322f5c5eb075a) (w 0x11822f6c4c1074e 0xd4429e45ef8166 0xc6422d45f18ace 0x6dc22545f388c6))))) (q (q (q (q (w 0xdbc1cd45f58372 0x129418e84f08bef 0x11540e9844e8bf3 0x7540f084a48bf7) (w 0x12a400a45fb8bf6 0x120400a44a988de 0xe9c2b944818a06 0xb4419b45fd8a9a)) (q (w 0x78409445ff8596 0x40e07081028c03 0x180e1ad83550a89 0x1384231808f0881) (w 0x15441d385808c0b 0xb441b445e98bd2 0x5740be4607859a 0xa0c259460980e6))) (q (q (w 0x6ec0f344ab8956 0x6760ac819c8967 0xc1a305c28b06c5 0x4240954307859e) (w 0xf7e1ef83ae8c1b 0x183e07580010776 0x1846236834108d5 0xebe1d883af0001)) (q (w 0x7a2180c30106f9 0x6c40f3437d826e 0x184e09b81ea8763 0xb1607382cb0589) (w 0x7aa30ac0f50251 0xc0c17d4617830a 0x186e0ac816e8c33 0x115230ec3030705)))) (q (q (q (w 0xab4157461f830a 0x18861d881aa855f 0x12c6258813d0809 0x12c2311c119027e) (w 0x42409244b18286 0x105c20780148c4b 0x41ef83cc881f 0x55c30743cd8416)) (q (w 0x57c0c0415582aa 0xf7e0af81ae82af 0x73220bc3430705 0xb2c161460f8702) (w 0xe841d684fe8587 0x18a60db85b48c4f 0x18ae250803d07d9 0xcf2316c06b015d))) (q (q (w 0xd341cd462f82be 0x12ce1d184b28c63 0x79a1a3c333068d 0xb9c19546338752) (w 0x18de06981f28c6b 0x2ba31cc03f0161 0xe6a31dc1db011e 0x57c19c463d863a)) (q (w 0x190611882fc8c7f 0x3b2321c03f0165 0x9e2237c4af08de 0x1c4057464580e2) (w 0x93415e464783be 0x192e12882bc8c93 0xae2326c21f04f1 0x6fc31b464f8556)))))) (q (q (q (q (q (w 0xf461e8820a8ca3 0xdcc1cd46538496 0x18de0e286368cab 0xb7a250c1df0941) (w 0x92415d46578042 0x196e05a82b88cb3 0x5ec0be801f0205 0x197e0dc819a8cbb)) (q (w 0x82a330c21f04e9 0x84110420b879e 0x105a1e7c2dd05be 0xbbc1b64663855e) (w 0x199e13e82b88ccb 0xe0a334c21f0b15 0x128422742ad855a 0x128604481ae889f))) (q (q (w 0x19ae0be801f02f5 0x19a162c2090589 0x39c161405780ae 0x59e072816680cf) (w 0xd22080c0e10201 0x39c16342c385a2 0x8861018220858f 0x4520b2c0e502c9)) (q (w 0x38c08b411581c6 0x4160708104822f 0xd2a0b1c0e502c5 0xb34178434985a2) (w 0xc26167830885e3 0xd1a1a5c1e30961 0xeb42c8434785a2 0x8be0fe822e8963)))) (q (q (q (w 0x56a06dc0db0215 0x7fc12e410b81ba 0x3e606c80f882b7 0x11c207bc0d901ed) (w 0xeac2ce425d8316 0x16762e185ca8b23 0x5c20ebc1d702e9 0xeb415c45c383be)) (q (w 0x19161af86448b97 0x3b2336c3a30bed 0xed40004007800e 0xede1db8000876b) (w 0x3aa000c3b30001 0xef407543b38776 0x3ae1df80ea8777 0x82a000c3dd0001))) (q (q (w 0xf6c1dd420b87ba 0xed61ec83b48777 0xf121dec3cb0785 0xf2c1db43bf8796) (w 0x3860708014876f 0x52073c0e70029 0x39400a40e381c6 0xf0e23d801481cb)) (q (w 0x521e2c44d0029 0x125c00a43cb8916 0xf6e249801487b3 0x521eec4290029) (w 0x123c00a44298936 0x561f48014889b 0x3b2006c00d01d9 0x11f407640118022))))) (q (q (q (q (w 0x19e104806681db 0xd1a163c2cb058d 0x824073434784ce 0x7e60fc83c281cf) (w 0xf12076c50f01d9 0x144c1e543c388b2 0xf2e28e83d8878b 0xf721ecc51b07b5)) (q (w 0x148421443db886a 0xfa628b844c87bb 0x165a00ac3f50029 0x7042e343f586a6) (w 0x10d606286388853 0x392226c3130735 0x45a23dc00d000e 0x6e42da40338066))) (q (q (w 0xf1e1da83c688fb 0x99e19c82670679 0xe6a245c0710b85 0xc1c192448f862a) (w 0x1bc03683b6860f 0x3fc0bf44938166 0x126e3098328892f 0x18b21ebc3b707ad)) (q (w 0xdf41954513816e 0x1c4059451b85ce 0x164a290c03f0a3b 0x6c4319459780e2) (w 0x171e03480ae8b87 0xe6a316c30f0735 0xddc1cd466f86ea 0x19ce0a781f68ce3)))) (q (q (q (w 0x172a33ac13703e9 0x8a41934677819a 0x8cc12042298652 0x31c0f34233846a) (w 0xb8411382de8cf3 0x19ee12782bc844f 0x6ba33ec09d0355 0x2640d6467f82ca)) (q (w 0xce01981aa8d03 0x5ea341c0690165 0xaac15d468582be 0x1a260a581f68d0f) (w 0xaea28dc6590a35 0x840804659849e 0x1a2e18283828043 0x8616f802105b9))) (q (q (w 0x2c20b3c1670301 0x9fc15b468d8112 0x8941e7468f8546 0xa3410c422585ba) (w 0x6440fb428d851e 0x1a4e0c8836c8d23 0x6a40d6805f02c9 0x596130833c80bf)) (q (w 0x125a130c1b90a35 0x63c010449780ea 0xdd4226469586da 0x2c40468492889b) (w 0x17161a085c48927 0x1a5234bc1c10351 0x54c198469585ce 0x1a660a9817a8663))))))) (q (q (q (q (q (q (w 0xb0a0ebc15903ad 0x1a761b4869b84d2 0x38234fc14f03e1 0x172a02ec01f00ba) (w 0x43c0d745cb8556 0xc061b883008d43 0xeca1bec37d0261 0x3aa351c1390276)) (q (w 0x19c2352c1390276 0x192c25e46a786aa 0x1aae04e81ac8d53 0x4c2356c147025d) (w 0x4f423e46af8292 0x1ace0a481328d63 0xbd235ac0cb0849 0x3bc09442f58212))) (q (q (w 0x1ae617182d68d6f 0xcf202dc05b01c9 0x3f40bf46bb82c6 0x38c07081348d7b) (w 0x1b0608082e08d7f 0x16d2361c11505f9 0x5041f746c5827e 0x1b2630385668d8f)) (q (w 0xb5a365c0f505b1 0x4240cd42d7857e 0xd961b283828d9b 0x66c1c1c0ef0d31) (w 0x6ec3194125824a 0x1b3e15f832e8d33 0x8de17d823705f9 0x1b46020804b07c9)))) (q (q (q (w 0x1b4422d803d07ed 0x19ee1d5867a8da3 0x1b4e0f081dd08a1 0x9da36ac04b0165) (w 0x10da36bc07106be 0x1b6626b845b011e 0x1394233808f0889 0xbe4167847a8db7)) (q (w 0xcdc03082070532 0x19a422f46dd8672 0x1174233846308b6 0x8dc18482fa88bb) (w 0xc261b9865e846f 0x197e278804b08a9 0x3436fc0070795 0x1c23a46e18ac6))) (q (q (w 0x4ba371c4df001a 0x3400380e301c2 0x118400646e581da 0x1ba623080068dcf) (w 0x1b9e37486e70785 0x42374c47103be 0x11c40ef86e908c2 0x1b8a375c18b0dd3)) (q (w 0x1b4c22746e38022 0x1b4e07680e2889f 0x174a372c0110dc9 0x1b9a2d0c5a103aa) (w 0x11da2e9c4610022 0x13d4003800d0022 0x3ec03a81808dcf 0xce413383488ddb))))) (q (q (q (q (w 0x174c0ea86e684cf 0xb6a375c6eb0693 0x94415d42db843e 0x167e2cf84d08ddf) (w 0xb82378c2270441 0x9442d546f38436 0x94412985328deb 0x128e251859e8def)) (q (w 0x16422cfc2510d0d 0xe3c1b145918516 0xd0c1c2438f8732 0x1a1e10f84bc8733) (w 0x133a37cc10f05f9 0xfc237dc4ff03a2 0x6b237ec3ed03a2 0x7c09946ff839a))) (q (q (w 0x5fc0bd805b0036 0x1c0e15783888e03 0xda41b5822b05dd 0x9a410886648457) (w 0x1aaa115c22b0586 0x7040f842698386 0x19961c582bc85df 0xc9a355c3ad03d5)) (q (w 0xeb41cd470585ce 0x1c2612b82188e0f 0x17942ab83a70b11 0x189c2dc84f28bcb) (w 0x189e0c6817a8b73 0xdb2255c4ab0959 0xa0c36444ad831a 0xa1c20d470b8a96)))) (q (q (q (w 0xa142aa42878506 0x1062143c2870842 0xb6220cc53b0516 0x10642a342d9843e) (w 0xc40974287850e 0xa441b340318266 0xb4410bc217059a 0x3a406d42918426)) (q (w 0xf4c1ea820b077e 0xadc01682a7045e 0xe6c09383730d1e 0x90c12281fd043a) (w 0x7ca016c24f0756 0x10b206dc191037e 0x23c05840e9811e 0x16a210ec42d0417))) (q (q (w 0x824163422f862e 0x176103805c856f 0xab206dc0d301b5 0xe8c23e42ad868a) (w 0xd16008847a858f 0xc021dfc39d0b89 0xeac32c4301873e 0xbd61bc82f487a7)) (q (w 0x18c21eac0cd0b95 0xeac3164419873a 0xdee1d1837a8843 0xc220e9c1d3024d) (w 0xe9c15e4309839e 0x11f62f485ac88f7 0x4921d4c3a90935 0xc44016412583b2)))))) (q (q (q (q (q (w 0x73e0e78260805b 0x14720ecc0ed0689 0xc5c17a41df83be 0xbd61d186b084c3) (w 0x11321a2c36f0831 0xeb40e743a386aa 0x10661d6851a839f 0x1b8a226c3570cdd)) (q (w 0x3ec0b3449b89be 0xb0432b822082cf 0x8e412c42218b1e 0x146e372846e8473) (w 0x102228ec32b059a 0x10da2a3c53904a2 0x4ca2c7c3e304a2 0xc9a2d4c03b01de))) (q (q (w 0x15d22d6c2cd059e 0x3822e2c539043e 0xb622e5c00d01da 0x89c17842d985ca) (w 0x19ec22f422785be 0xbe401a811485cb 0x76c2e9411585f6 0x3400886be83b7)) (q (w 0x18b607682f1800e 0x1c006801107b9 0xb8232bc5670c63 0xa2c1c742e18de2) (w 0x51c2d686e48517 0x12b634e84ac871f 0x19662e981e108dd 0x7842e9468f871e)))) (q (q (q (w 0x1afe141845e8d63 0x159c2b183410ad5 0x16ec1a086e08dc7 0x1c006801107ba) (w 0x4407346e38dc6 0x1bc61658007001a 0xeda1ddc3bb0791 0xc02045c08d0116)) (q (w 0x2840d7408d8556 0x18242cd83c28603 0x1c360ec81ae8793 0x6a2027c04f0269) (w 0x7c0be470f82be 0x5f2388c15f0d0a 0x1c5600f871383b2 0x1c5e004800f0785))) (q (q (w 0xb0a041c0750105 0x3ec09a42c382be 0x1c6e32784248e33 0xf9202cc059035d) (w 0x3f40bd41418282 0x1c7e0ec81aa8e3b 0x116a390c31d08b5 0xdbc1974723843e)) (q (w 0x34008840e865f 0x103e20e8007083a 0x44006800707d1 0x1c07147258aba) (w 0x1bc413347278022 0x3400384808e53 0x962395c52d0022 0xc9e193832b060a))))) (q (q (q (q (w 0x7c41c2832306d1 0x1cb615f82608657 0x82397c17b08e1 0x1b3c1e2473185ce) (w 0x5b41ac81590e62 0x3b407086f10e5e 0x1c940d4847506ea 0x1c37080e30c32)) (q (w 0x7640768011001a 0xcfc16883430de2 0x1b32195c5df0656 0x5641bb85df83b6) (w 0x1ab6356846e8d9b 0x6c430c87250d9a 0x1b8407181c10936 0x38437881d90bc2))) (q (q (w 0x1b24008800d000e 0x1cbc19580ed06c2 0x764008800701c2 0x3b41b086c9001a) (w 0x6761bb819c8657 0x1472366c2550431 0xbfc0e0849b04c2 0xf1415f83210646)) (q (w 0x4400383cb05ce 0xb3c0ec85e1001a 0xc8618187250de2 0x126c372826108dd) (w 0xf1415f83210352 0x38c17f832305ce 0xf2c181872501da 0x17840068011000e)))) (q (q (q (w 0x98637882cf03b2 0x1c07180e10d59 0xb3c00880ed001a 0x1cb434b849a8643) (w 0xc8408c8021078a 0x17841e580e304c2 0x76400880070e4a 0xc0c37880ed001a)) (q (w 0xcac0c682cf05fe 0xd7407a861a84c3 0x1a5c24d81dd83ba 0x38c1e285e10dc2) (w 0x634238818301ca 0xbfe19580ed0de2 0x58c2f081dd0dc1 0x11c40c181930643))) (q (q (w 0x186e19586f1031a 0x137c1c2c1c10709 0x1c16885590c36 0x126a17fc26105fe) (w 0xb442ac83850642 0x9840c182ff001a 0xcac378818d08e2 0x644109821684c3)) (q (w 0xcac130801105a2 0x1bc40c681190e62 0xe3c23742178656 0x138a10bc21704c3) (w 0x15c217fc37706ea 0x1c242432186ba 0x52195c00d0022 0x4400383db0196)))))))) (q (q (q (q (q (q (q (w 0x30c1fd40cb801a 0x3400a40bf817e 0xcae2a5832a8c37 0x3400880070789) (w 0x4437046ad8ab2 0x133407a85728d9f 0x1cce02582468e5f 0x5ca39ac31b043e)) (q (w 0x54c1fa473780e2 0x1ce605d81e687eb 0x180618e804b0c01 0x1b5239dc0710a75) (w 0x1cec22f473d80e2 0x1cfe0ea85d28e77 0x1d061ac835f0a89 0xd9e16882cd06cd))) (q (q (w 0x50e311814309f5 0x188e18e83170a61 0x9123a1c14503e9 0x9a23a2c21f0632) (w 0xa8c1e84747821e 0xa243244749854e 0x1926185839a8513 0x19223a5c0fd044d)) (q (w 0x1d4040474d86e2 0x1d261db87488103 0xda21d7c093075d 0x167c21c474f85ce) (w 0x167e01d81328873 0x4123a8c3ad03d1 0x6641cd401d803a 0x6660ed819c820b)))) (q (q (q (w 0xb1a0cec3770a89 0x2441d74753827e 0xab615686cc875f 0x1b3618183290452) (w 0x1d5602380430769 0xca2030c06102c5 0xdcc38341638606 0x6e4362470783b6)) (q (w 0x95438446c5875a 0x1c06018870084ab 0x1c0a353c1db0d4d 0x171c0be42298452) (w 0x1c26301839a8e07 0xdb23abc1b10b65 0xbae0c782eb051e 0x112a0b2c16102c9))) (q (q (w 0xe6a3acc4470682 0x13341b8831503a2 0x15ec27e85890a6e 0x1bec0c281e68eb7) (w 0x14da37dc4ff099e 0x1d7615c82830dde 0x1d7e1a883570b09 0x77a085c3c70215)) (q (w 0xfd431043c7807e 0xfd609980ef030a 0xfd43b0c64b09e1 0x16943ad85a10d52) (w 0xfd604e8131021e 0x1c2c318475b816a 0x35c2dc875b0506 0x12f40ef845a8c63))))) (q (q (q (q (w 0xec2dc82bd04a2 0x1d8e0ef846a8eb7 0x1d8c2df4765899a 0x18c401d875b0506) (w 0x4f430b4763816a 0x1d9c0ef84548ecf 0x1dae2dc86a88ed3 0x1da401e876708a9)) (q (w 0x16842dc876b0ecf 0x11ac01e87648ed3 0xf40ef47698ed2 0xa0c2df846b0ed7) (w 0x2d43b1846f0ed2 0x1aa430b87608ec7 0x14da354c1370b42 0x11ac3b28761807e))) (q (q (w 0x1d840ef46a98d52 0x1aa414185bf08d6 0x1d8e2dc80b50ec6 0x5fc08380ef0245) (w 0x6c40448069035a 0x48e0f480b10166 0x3ec380476d827a 0x26438647018012)) (q (w 0xf43b64099821a 0x434340470d88de 0xaf4128872a8d03 0x1a063ab86808edb) (w 0x1db23b7c03d0245 0x2641ee476d8b72 0x11ac385870d0e02 0xf72386c73f0506)))) (q (q (q (w 0x4dc304859b0d02 0x1dc43b7846e8ee3 0x11ac39f870d026e 0x18243b6828309fa) (w 0x16e405a80d70ec6 0x77c2d487368e1b 0x170e2e181aa8b53 0x191c0b8808902a6)) (q (w 0x1bf40c283e500e2 0xd441f880b507da 0x1c0404c80148dfb 0x1a0c0bf409987fe) (w 0x1c0438a861a8e03 0x2641f586d107fe 0x1a0400a409987ca 0x53409b86090b36))) (q (q (w 0xf9406b873f0132 0x1bf430483f1016a 0x2662dc870d080e 0x11bc1f5c75b07e9) (w 0xfd62dc86a90ed2 0x60c09980ef0e6d 0x184e0c186128d03 0x184c01e86810955)) (q (w 0x16fc23581df0076 0x1bac2dc83f50506 0xfac252403d8b4a 0x12e414187670d52) (w 0x2d406b803d09fa 0xf604c86eb0b72 0xf41f5c6fd080d 0xfd60bb85c2807b)))))) (q (q (q (q (q (w 0xfd40ab86e306c5 0x16e405a809d0306 0x3840c043f581ae 0x3b40088007001a) (w 0xa0c1fa418183b2 0x1bac373865706a2 0xf604c803d00f2 0x61404cc3d50859)) (q (w 0x1a6421643f58506 0x110c3a68444894b 0x52407783d50b32 0x77c2d487370076) (w 0x193c2128283094a 0x16842d285b907ea 0x7340d543f58506 0x6ac0d886fa839b))) (q (q (w 0x5c40a980af0112 0x133c236818500e2 0x16842d285b907ea 0x11161ea858887eb) (w 0x12404586530575 0x147c0ef86470a6e 0x133415584990aca 0x111413f82810b12)) (q (w 0x3441fa844908d6 0x22e05a85b9007a 0x13f421882830c9d 0xa0c04c444589fe) (w 0x41dc80948133 0x3cc02180530003 0x2cc0578433084e 0x1c4327873702e2)))) (q (q (q (w 0x2561418099030a 0x164a04cc2830e36 0x11b403885390096 0x16840c98099099e) (w 0xee6025853681e7 0x3cc266846b03be 0x1694222808b08de 0xf406885b9016a)) (q (w 0x4340ec83008117 0xf5421f83db0933 0x16ea252c59b0c12 0xa0c252856b0932) (w 0xdf224cc59b0c12 0xf740dd810d009a 0x166c24c85890892 0xdf639f86090b72))) (q (q (w 0x111a24cc68302f9 0xc7424c815f0bee 0x11bc2dc84370096 0xd4439f837d084a) (w 0x1132252c28307aa 0x44c37f4317862e 0x12ae2dc82b8889b 0xa242b2c49307a1)) (q (w 0xa9415485390096 0xdf423785b90956 0x15a429182830e7e 0x1294236844b093a) (w 0x57c1dc8498894b 0x19b2255c46f0773 0x5fc07f85730636 0xc5c2bd459380ea))))) (q (q (q (q (w 0x16142c983dd089a 0x11bc30485b90956 0x1624235873f06fa 0xc5e05a80d1094a) (w 0x11bc18b83b90ebd 0x1294235873f06fa 0x1c0a18bc0b501a2 0x171a1bec08902be)) (q (w 0x224235873f016a 0xbf41d1857a8773 0x3fc14e8573058a 0x69c050858507ba) (w 0xdf41dc817d02fe 0x1cfc252846b062e 0x182406885b9016a 0x16e405a808b088a))) (q (q (w 0x16a2045c03d01a2 0x264216842b0c26 0x193c21283510326 0xd8a18bc1830506) (w 0x193c0e6815f0eb2 0x114126874886fb 0x1b415c82bd086e 0x22405780b100de)) (q (w 0x109c212831706fa 0x16e43278433087a 0xa0c1a886eb0306 0x732022c5b9088a) (w 0x2bc0b8808902a6 0xc5e1a8818300e2 0x11b418b8181099d 0x11637580450ad6)))) (q (q (q (w 0x13f42c484b30891 0x60c3758079008a 0x2d401e80d10116 0x146a045c32b007b) (w 0x77c0f48137023e 0x47e303839b08e2 0xc5e1f682510979 0xdf60fd81ff04f5)) (q (w 0x3bc08e813308dd 0x42a08ec1370076 0x74a06ec0dd00a6 0x43c237862b027a) (w 0x42e08383ed098e 0x1b44237810f0e49 0xe4c1b8810b03be 0x6bc0d581b1023e))) (q (q (w 0x181c0ec410b8e7e 0x4ce09e85b2823f 0x14c2085c11f0215 0x11bc0878403007e) (w 0xc5c15d41d38da2 0x42a1eec1df0773 0x16e404580b501a2 0x1cfc1cd410b813a)) (q (w 0x42e08585d28857 0xbc0ec82150071 0x18841d881ad0156 0x1f439f80b5013a) (w 0x3442dc810b0306 0xaf413980b2805f 0xc5c25e803f0073 0x114403ec35f07da))))))) (q (q (q (q (q (q (w 0x16e405a802f06be 0x6f2017c73f01a2 0x1dac23740ab8776 0x6f61e385388217) (w 0x11b40688409016a 0xf2a017c02f099e 0xd6c1ab8571092e 0x125e0c7811e8777)) (q (w 0x1cfc05a80890e06 0x3436944ab831e 0x125c0d7817d00ea 0x63c30486070956) (w 0xbe2e9802f0116 0x12ae1af83570995 0x2d4044864708e1 0x12ce259842c8a37))) (q (q (w 0xf6a28dc51b0ba5 0x199c1b54573821a 0x16a636a846e8b27 0x7322e1c11f0399) (w 0x43c02745c783b2 0xbc28d85c2809f 0xcd436e45c38116 0xd7c24543338666)) (q (w 0x12cc2fbc153066b 0x7542e18183039a 0x12ce28d802f016a 0xc4429784190a65) (w 0x10642f9451b8636 0x10940dd839b0ba2 0x2d42dc835f03a2 0x146e18e851a83a3)))) (q (q (q (w 0x1092259c4b30ba5 0x12c0ef45c38556 0x12ce259849e8ba3 0x181c07e86af0455) (w 0x184e31e846e8457 0xf6c388859b0776 0x11ba315c609086e 0xeec115839b0a36)) (q (w 0x5f40bf815f034e 0x2bc05880690076 0xaac044818f0c12 0x63c050862b0376) (w 0xeec1cd41a78e7e 0xf0c2378711063a 0x69c22d80a10792 0x16e405a80d70e7e))) (q (q (w 0x15ca0d3c18f0c12 0x7321ddc6090b36 0x10642bf43c982be 0x8c04144198ae2) (w 0xb0c107826f01ca 0x8e0c7860906d6 0x111c1dd83570c25 0x6c40dd81ad086e)) (q (w 0x113422140838b72 0x6b621b83db062a 0x134086822b0269 0x1ec35e83c48457) (w 0x8ac24080230632 0x2d428d846f0b36 0x1062011c18f0c12 0xd6c1ab853507a6))))) (q (q (q (q (w 0x8e05a80230736 0xc740d6859b08dd 0xf6a0d6c4370c12 0x63c304859b0456) (w 0x3bc014812a8457 0x1b40bf800104df 0x2cc058806900de 0x6b4115846f0096)) (q (w 0x170c2198427086e 0x20c06b80230556 0x63c2dc80b50326 0x1cfc0d381cd0792) (w 0x181c0af86de8047 0xf0a041c18f0c12 0x69e0348075015e 0x224050808302fa))) (q (q (w 0xe540c78609016a 0x181c2e3802306de 0x1c2dd4023831e 0x63c30486070142) (w 0x63c30385c70046 0x1b9c045802f0966 0x77c25e40238656 0x1f4368839b063a)) (q (w 0x64408f402f88de 0x133c0de840880fb 0x22e377845a8107 0x11b42e183e50742) (w 0x6f62df82b8835b 0x1d7415c8283080d 0x11242c785aa8457 0x16242a385aa8777)))) (q (q (q (w 0x8ae11583bb0556 0x35406983bb816a 0x1b921e4c07d0bca 0x191c04481ab03de) (w 0x6441b086c9016a 0x7be06a80b50772 0x10b41f18521086d 0x102429085388773)) (q (w 0x7bc1dc82ab099e 0x35406980b5005e 0x1dac204402f8792 0x11bc25a86e483df) (w 0xe841d584cf03de 0x1b2406a80b5005e 0xf92017c19106c2 0xbc0d6408b8116))) (q (q (w 0xbe06a80d3016a 0x34c01785e50775 0x93c202402f81aa 0x7620d6c6f707ee) (w 0x1b441ee41ef8d92 0x6b40a3851c8773 0x12821e4c2bb0492 0x74e0ef864703a6)) (q (w 0xe2c1dc83c908dd 0xaac0e9842c8773 0x1f41dc808306e2 0xbc06a80d3016a) (w 0x11b42e1808a80fb 0x35406980b500fa 0xeea03ec02f0716 0x34c017807d0716)))))) (q (q (q (q (q (w 0x47a017c6e901aa 0x9c4122407d8316 0x172a041c2bd0166 0x1f40be817b00ea) (w 0xbc0c586070c12 0xc642ac408b8046 0xb34287852d079e 0x8aa0e9c2cb0426)) (q (w 0x2d404582458bca 0xcac01180d501a6 0x22e08e81de8047 0x18c435482830a6d) (w 0x8c15086ef0076 0x1d92138c0b50b72 0x2d4138848b030a 0x1bbc278810b0b4a))) (q (q (w 0x16e401182a1016a 0x16e415080b5037a 0x42e08f802302a6 0x1624038818502e1) (w 0x5c62d284ff099e 0x42e08f810b07d5 0x6f6087848f0af5 0x34422283f50cad)) (q (w 0x2d42dc811f0216 0x26436a853684e3 0x64c038827108de 0x169408580d1088a) (w 0x54c2d0811f02e2 0x11ba04cc0b50b72 0x16840c9809507ea 0x2562d285b9088a)))) (q (q (q (w 0x5c404a80990999 0x2d408580d1023e 0x2662e985a102a6 0x28e05280a30355) (w 0xdac13e82a10cb5 0xa5c0d5860f0b72 0x29601180990146 0xdbc36a81bd08dd)) (q (w 0x133429b858500e2 0x16942dc85a1012a 0xfd4079846e812b 0x11142d280950b12) (w 0x35c2dc80b5014a 0x6ac307833b035e 0x2640518293052e 0x18441bd40958046))) (q (q (w 0x1154228836f03a2 0xcec04a846908da 0xa5c0d581b10c1e 0xa8404c80a30526) (w 0xdc426740958046 0x60c2fb84708133 0xa5c0e64095812a 0x8c04a80a38146)) (q (w 0x9b416140958ba6 0x2d40c78592814b 0x25405285b90542 0x8c051803d0046) (w 0x2d403e82448047 0x8c01780d301aa 0x1ec2eb8244807b 0x62c01e817d02f6))))) (q (q (q (q (w 0x8c06980d5005e 0x1302011c32b016a 0xd6c262403d83be 0xc44299407d86be) (w 0x4ec07c4095863a 0xa439a81270256 0xf4400083bd0056 0xa8c153824d0162)) (q (w 0x1bc03682b9057a 0x636a831d0096 0x1c9a014c06b0da9 0x762015c0ed001a) (w 0x1bc42f040a386ce 0x3ce18d8614814b 0x3e620283030805 0x42e30b811d0165))) (q (q (w 0x61439b808b03d5 0x4762ff85628117 0x5c629883750a69 0x1b3a019c0330351) (w 0x1cf423841bd8ac6 0xbea122c72b03a3 0x912138c6f10056 0x9162e9846f016a)) (q (w 0x188c18883030a65 0x9240b14297863a 0xcac1d686e68547 0xd417b8116854f) (w 0x6ac1c48347053e 0xacc0e1809d070e 0x42c0b9403584d2 0x12f404585368217)))) (q (q (q (w 0x1992045c5a508b6 0xa942b24269849e 0xb0e15e82b90496 0xb0a17bc2490961) (w 0x12c2cb42898512 0x1ee03d87128587 0x5ea19dc1d90065 0x1c006834781c2)) (q (w 0x181c0ec80ed06f7 0x176a1c3c18f0c12 0xe1c12243b983b2 0xeee2e4871e870f) (w 0x22405081a70e25 0x69e1dd85c90c12 0x1a41e186d50901 0x2840d2817d0cd6))) (q (q (w 0xef618e872a834b 0x174c1e4c04b0931 0x2d40af872b07bb 0x5c60b8839a87d7) (w 0x143421f870b0511 0x195c02582c9090e 0xfa2144c5d30302 0xb261e583c50746)) (q (w 0x174c0ec804b0bdd 0xfa6141864c8747 0x1cac14480690745 0x44c0b843a3816a) (w 0x6bc1ee875f0902 0xef41f583a30cd6 0x11bc05a81a7034a 0x17ac3048023006a))))))))) (q (q (q (q (q (q (q (q (w 0x1b52089c245070e 0x44c195417180d2 0x6962e481808227 0x6940d881e70dcd) (w 0x17ac089818300f2 0x8c05a8245070e 0xac0d740798bf6 0x4ca0d2c1d90227)) (q (w 0x1e424141338362 0xaa415283d080f3 0x91635b817e834f 0x77a152c1df096d) (w 0xbd426742a98da2 0x1b4415282a907da 0xdcc21542a58906 0x1c84228846d06be))) (q (q (w 0x2d42dc82a508a6 0x4cc1c442a58906 0x4ce18e829707ee 0x20a0cbc197024d) (w 0x1b4415484bd062e 0x1302099c2b30266 0xf2099c1330552 0x35c3688133075a)) (q (w 0x174c1528483016a 0xf603c846f0946 0x146a099c21f0d95 0xc7429c84370556) (w 0xa9632a8538852f 0x12dc26b85d108a5 0x1b5431d84368553 0x82a17ac5d300e2)))) (q (q (q (w 0x114418bc42d0096 0x2d415482f5097a 0x128c01e80d108de 0x135a01ec0790906) (w 0x22a1c3c0710daa 0x22e2f580710daa 0x22c25e8317096d 0x1040ef408b8906)) (q (w 0x2d41f884f108aa 0xf425c848308de 0x115404786468083 0x134402080d10862) (w 0x120c05a803d0972 0x1a4122403d80f2 0x9340d340418166 0x69e24984b10572))) (q (q (w 0x1972126c0790935 0xdb4173831783b2 0xdb21d1c18f0c0e 0x25429782e700f6) (w 0x63c303831d0636 0x14e42a38082812b 0x1b4405a85b50372 0x18d411c870487bb)) (q (w 0x19541ad840105d6 0x4dc1a5813d0812 0x17d42da423987ba 0xd6c0e7852e87bb) (w 0xa9421b85330556 0x195422541cf8a72 0x2c2152c0b1011e 0xbdc31a43eb8db6))))) (q (q (q (q (w 0x2c4059860504e6 0x4dc152835b07d6 0xf7409f81cf0096 0x2d411c80d1039f) (w 0x10211cc46f012a 0x1ec1d142a58da2 0x181c05a82a50696 0xf42378095031e)) (q (w 0x10da03dc0790946 0x12c02042a58c52 0x198a152c18f054a 0x14c42ea8303051e) (w 0x67c1bb83790a6a 0x10dc36c8533036e 0x181c025811b0a06 0x1b6405842f7827e))) (q (q (w 0x3bc30684428697 0x2c40bf8163011e 0x2cc04180690492 0x63c237834b07d6) (w 0xa9409b813f05ee 0x8e403d80d1054b 0x128c23780b5012a 0xf40c780790906)) (q (w 0x10ea03dc5d3049a 0xfec04ac0d10416 0x4f40204239827a 0x12c04a80b507f6) (w 0x11bc05a8529063a 0x136c01e818f0946 0x1ec22f807900f6 0x2560c1804080f7)))) (q (q (q (w 0x9361f782510961 0xbde141804b034d 0x93406881a7085d 0x137426b82830096) (w 0x2d4274847309a6 0xef423741a78906 0x20e1288082849b 0x2c21a5c4070a6e)) (q (w 0xf761a88105820a 0x2d42da86d10696 0xe6c1bc80f88697 0x1a8a07cc1b10712) (w 0x1bc0c380b1075e 0x11ea1f5c6d50cf2 0xfaa1fac1630492 0x1c1c20482b301f2))) (q (q (w 0xff420383f706a2 0x4fc09e83f307ce 0x2d406b86d10696 0x128c03d81a70906) (w 0x3e6126807908de 0x6560588195024d 0xd2e0db84370096 0x7a2202c2c70a71)) (q (w 0x12c082434b8696 0x6dc224843706a2 0x14d43668530820b 0xdcc1bb83790a72) (w 0x140c36c8533033e 0x4dc025811b0a5a 0x10261058448836f 0x10cc21e842707d5)))))) (q (q (q (q (q (w 0xfae058808f0db2 0x58e29981630a61 0x4140db83eb0811 0x3e4068834b027e) (w 0x11bc05a81a7049a 0x1ec03c84830946 0xc740cb839a81f3 0x8e405a81e90096)) (q (w 0x170426d85290096 0x128c23780b501f2 0xf9207cc07b00f2 0x116c05a846b0dea) (w 0x416241807b01f2 0x41406886290849 0x1e407c8453016a 0xc0c12b82ac820b))) (q (q (w 0x11a43668464832f 0x11b41cd837706f2 0x173c23084670e0e 0x4fc09e83e508b2) (w 0xc742298105026e 0x1e4251846f08b6 0x3e422f80f900f6 0x1ec1d6832a80f7)) (q (w 0x2d404183f080f7 0x82c218408389e6 0x197c04180d181a2 0x11bc05a84f10bf2) (w 0x1ec26884830946 0x20e03d845500f2 0xd9207cc30304e1 0xa3c1468327060a)))) (q (q (q (w 0x13e411781370746 0x128c06b82b301f2 0x16e426884ef09ea 0x17ac27983ab09f6) (w 0x1ec32f803d0106 0x197c068807908de 0x1344251846f016a 0x1ec22a807b00f2)) (q (w 0x1e60ec80a4807b 0xdb203dc0c70c8d 0x31c0ef408385ce 0x31c1d685b281a3) (w 0x82410182dc81af 0xeb40ea839a81f3 0xeb40ea810a820b 0x6ec29c410b818e))) (q (q (w 0x2ba0d3c437052e 0x12942bd41b780da 0x9ac02b42398a82 0x120202bc08500fe) (w 0x74203fc0a1013e 0x11bc24180c703aa 0x75409140858e56 0x48e02580c7075a)) (q (w 0x11bc0c784970791 0x15820e8c0c703aa 0x4dc09f81d90b5a 0x31c0ea83c90246) (w 0x195c1a286e08247 0x57424f846f063a 0x27401a81ab02be 0x18cc32b403583aa))))) (q (q (q (q (w 0x48c0c180350362 0x74406381d508de 0x186a01ac72b010a 0x1a32091c0070022) (w 0x754237804b018e 0x5fc00c805684af 0x1caa00cc0750cd6 0xa7a02bc08503a2)) (q (w 0x83c102820d056a 0xeb411541d1840e 0xdc431e420d818e 0x83425282390b12) (w 0x57c072875f089a 0xf430480190792 0x75423780c7075a 0x21402b825703a2))) (q (q (w 0x19e200cc72b006a 0x11422485890376 0x640c181cd02f2 0x95c0ea80c7075a) (w 0x1cac01a808500ae 0xeb40b882888033 0x11606381d508de 0x1140c183b10775)) (q (w 0xeb402b82570032 0xd439581d5018e 0x12f200cc483010a 0x1cc41e240358c8e) (w 0x1c00886f1001a 0x864176836c808b 0x1b041644057851a 0x4c10286c30d76)))) (q (q (q (w 0x241038203001e 0x72405441718412 0x19401280868153 0x181c14680570422) (w 0x940328080804b 0x63c303828d00ae 0x15e0a68328804b 0x63c30382eb062d)) (q (w 0x19413680a68103 0x7241b580810432 0x1960c78607051a 0xdea040c00701c1) (w 0x63c303808783b2 0x50c020414d8022 0x18d2012c0c7004a 0xf1412483d9026e))) (q (q (w 0xd6c01c86c501ae 0x11d42dd86550372 0xeb4004800f0026 0x11bc025831d018e) (w 0xc7401241bb83aa 0x6ec0ea846f0096 0x3941a34025831e 0x21a04bc09b012e)) (q (w 0x35c0d880a700c6 0x8f411d80570286 0x11bc01282b10152 0x6ec3038007012e) (w 0xac40544025831e 0x25c0128065006e 0x63c30381bb000e 0x63c303814c804b))))))) (q (q (q (q (q (q (w 0x814346829e806f 0x941598037040e 0xf4042872b0096 0x120c06381d508de) (w 0x1b6401a40258032 0xbd410e4035818e 0x11bc01a804b0552 0x6424180c703aa)) (q (w 0x69c0e74035804a 0x31c1d681d509ae 0xc740e7849a806f 0xeb40ea846f006e) (w 0xa9424d4037818e 0xd40c78037077a 0xeb40ea846f004a 0x9600c8483018e))) (q (q (w 0x31c0ea8387096d 0x3440908736806b 0xc7425e8537030a 0xb0c267403783aa) (w 0xf606382c7080a 0x14ac29c81550611 0x10c08d850108fe 0x4ec09c80470096)) (q (w 0xf601e80c703be 0xdc01e8707099d 0x169c241846f006a 0x14dc0c2810a806f) (w 0x1c406381d50daa 0x10e2d38104807b 0x132418187570711 0x10c1bc8269098e)))) (q (q (q (w 0x10e2df80c7075a 0xde426586cd098d 0x13241f6810506ee 0x10c09b813f027a) (w 0xef401e84bd02e2 0x11bc01a82b309aa 0x169c24183ad03aa 0x754237808b006e)) (q (w 0xf540004035818e 0x5b406383ad03aa 0x25435540018506 0xde02580c703aa) (w 0x794055816b06c5 0x31c1d681d505ee 0xa0c26e84d308e6 0xed201ec13b0272))) (q (q (w 0x1bc036817f04de 0x10e05880b300d2 0x7540c181870d4a 0x15e0f380c70096) (w 0x13a40008037007a 0x134c26e84d70b9a 0x31c1d681d508e6 0xeb40ea86548003)) (q (w 0xf61818530806f 0x11c3aa83af036d 0x11fc28080c703aa 0x6241d980eb0082) (w 0x6d40d986ab0306 0x14ac23f80c703aa 0x75423783ad03d2 0x7540ca4047818e))))) (q (q (q (q (w 0x11c02581e9018e 0x31c1d681d508de 0x8a41bc803c808f 0x6c40dc85390736) (w 0x14b42818137075a 0xde1a88036807b 0x10c0cf80530ea9 0x58c35281090bbe)) (q (w 0x19e41248183030e 0x31c1d681d5057a 0x140409f81370506 0x58a021c52b08fe) (w 0xde429a8531032e 0xdc29c804306ee 0x14b429983f7007a 0x4dc1a881d50a06))) (q (q (w 0xf7201bc13d027e 0x12c06383ad03aa 0x10e1a88104807b 0x12742b4852300ad) (w 0x14e06383ad03aa 0x31c1d681d500ad 0x1244366849480af 0x121c23c83e7091a)) (q (w 0x145415182bc80c7 0xfd42ad40658a32 0x18c03280570abe 0xddc1bc837300a6) (w 0x4f401b803d0086 0xa0c0238137027e 0xd412680010cae 0x11bc00c8483004a)))) (q (q (q (w 0x38a000c0c7075a 0x660d485db0cd6 0x492000c0010655 0xe0c09540258212) (w 0x1a5201ac1090bbe 0x42e94037844a 0x2400983ca8003 0x19c07f80e68013)) (q (w 0x10e311839a807b 0x14da023c2510e89 0x195a029c4bd030a 0x12fa02bc471030a) (w 0x18e03e853f06ba 0x34003801107b5 0x1b6066875080cb 0x180c29f83570ae1))) (q (q (w 0x1c00883d880df 0x18419c407d801a 0xc743124085866e 0xb9c01b408b8a52) (w 0x600086e6806f 0x1bca04ac0bd03bd 0x2f4218409781de 0x29e05e820a8137)) (q (w 0x2a61ac83550989 0x2a605483210995 0x2a4055c04308dd 0x49c083805e81a3) (w 0x126c1bc872481af 0x139c1bc857881d7 0x2a402140ff85fe 0x7042e481d8820b)))))) (q (q (q (q (q (w 0xce0e08033020f 0x11bc000810501fe 0x42e0388174820b 0x13940ac848308ce) (w 0x46e1d584c901ea 0x1b440d687450a85 0x46c0e081f301aa 0x85c299857f0ade)) (q (w 0x11aa08dc3ab0152 0x13a40ac84830216 0x4a2085c3a70bda 0x4dc0a581218da2) (w 0x1614085812585de 0xe9c08d85e90e5e 0x2a423786230002 0xc7c396410b820a))) (q (q (w 0x154426080f50116 0x1cec0ba408b842e 0x4dc06a81208237 0x136c0e082ef03e6) (w 0x22e26080f50116 0x130407a81590235 0x46c09284da8237 0x153407a808b0bd2)) (q (w 0x42c2a784c10aa6 0x11bc3118001020a 0x3fc1cd408b8152 0x13a2082c0a90c46) (w 0xcaa085c58503ba 0x17b42fe810b074e 0x60c0c88429020a 0x22e23780010116)))) (q (q (q (w 0x42e03880bd0da9 0x14c4221854108ca 0x48634e86928237 0x188c07a82d70235) (w 0xb5410f84be8237 0x46c25e84c7057e 0x42c231411b8c46 0x131429784410a7e)) (q (w 0x15f2085c0a90236 0x151208dc36f06ea 0x132c2b885350266 0x36c09082e30216) (w 0x36e054846f0c46 0x346045811b01a1 0x11a4141821f0c89 0x16142b885350a8a))) (q (q (w 0x41406d80d10996 0x36e045846f0002 0x5cc2a2807108d1 0x344265857101ea) (w 0x2a423780db0306 0x153c337855281a3 0x2a4237862301a2 0xafc35c812081a3)) (q (w 0x161c2be80db81ea 0x188c1d084cf0aea 0x3d62f281910152 0x13042a980db0a99) (w 0x17940c880f50a9e 0x4054808b01a2 0x2aa045c46f0c46 0x12ac24140a981fe))))) (q (q (q (q (w 0xd6425f40ab8152 0x10a400040d18956 0x4dc06b40db8156 0x6fc22140d783ea) (w 0x12c36a80d7017a 0x1504232802300e2 0x35e31184c70a62 0x8402f82cd0055)) (q (w 0x10e42a4405f837e 0x34433740f587f2 0x405580db01ae 0x2a2055c46f0c46) (w 0x2a605584cb0e82 0x1514234804b0129 0x17c22384cb08de 0x2ac29a80a9056e))) (q (q (w 0x153a02fc08b0002 0xd6423786230cde 0x17e02f85530982 0x15f42bb82170af5) (w 0x18dc36d81a0812b 0x1324272810902b2 0xb82054c191042e 0x2ae0ba80ef000e)) (q (w 0x159c0ac848300e2 0x2a42f384cd09d2 0x2541c6838b08de 0x17c1d583a70742) (w 0x25600082b70116 0x14942f280370b05 0x1612054c3a10756 0x2a404a857f042e)))) (q (q (q (w 0xadc00083ab074e 0x2aa04ac05f0116 0x5642a5838d0e76 0xdc2a840ab8aa6) (w 0xde2ab85e5073e 0x25426080ab09b5 0x25602f808b056e 0x25402f84290151)) (q (w 0x2a600082b70116 0x2a42858429006d 0xadc045805f012a 0xd0c04240378002) (w 0x110c02580a680bf 0x22e271853108ca 0x25612e83530cad 0xd0c23785a70085))) (q (q (w 0x402021c037010a 0x10a053c227000e 0xde42bd40438de2 0x6442ea40a989d2) (w 0x2a613e82830152 0x2ae232837908a5 0x34605e80c507c5 0x195a021c0eb0085)) (q (w 0x17c2f440d7842e 0x10c1d386f101ae 0x421480370002 0x17e0a084668087) (w 0x11c402286d101e5 0x1a440a5813708de 0x76206bc1910c0e 0x1bc4133808505a2)))))))) (q (q (q (q (q (q (q (w 0xdc00080d701b7 0xdcc27140d78086 0x11c407980448203 0x72c0f8813708de) (w 0x11bc06a86d101a6 0x35c02181910c0e 0x8ac24140458002 0x2d406980d5008a)) (q (w 0x116021800101ae 0x11406bc3a1093d 0x19241ec40458086 0x1c940088007001a) (w 0x181c238835f01d6 0x402284830322 0xde41b884ea820b 0xeac1d085828217))) (q (q (w 0x41406d80368237 0x11602180450236 0x8541668259060d 0xcec0a580db8426) (w 0x52082c1bf03ea 0x3439582ab0dde 0x1940658011000e 0x181c24f86910296)) (q (w 0x41600081050322 0x16b4090c1d90e51 0x99c06d81d8824b 0x496092814b0de2) (w 0x49424f83a10209 0x3d429341058002 0x496011848281eb 0x1140218037020a)))) (q (q (q (w 0x49e3248560820b 0x76419e829b035d 0x64430386f10056 0x4841b881268253) (w 0x169c08d8725093e 0x10c02281050252 0x11b201bc001006e 0x3d2021c46506e2)) (q (w 0xdc19540458046 0x1c94012849a806f 0x23c21f402581d6 0x5f403985d3010e) (w 0x3b40cf819b02a6 0x3ac392849b0212 0x62c0f981b10c6e 0x110c047843480e7))) (q (q (w 0x138c29884650806 0x3b4008808681eb 0xdc0c585ad010f 0x8bc27441058002) (w 0x17c40434109874e 0x484075839a8243 0x3d408281370212 0x62c31b8623042e)) (q (w 0xdc03980d50da2 0x21a07ac00108de 0xd423e41058c0e 0xd6000818b08de) (w 0xde426c80a90579 0x22c311803501fe 0x6b408281b1016a 0x1cc06a86d101ea))))) (q (q (q (q (w 0x40c5863708de 0x2c42334035806e 0x1b4401a83ab0db6 0x1cc05a80d501ea) (w 0x401b818b0c6e 0x35407a869f08de 0xdc000818b00e6 0x354344403588de)) (q (w 0x34435a83e480e7 0x36e06d80868153 0x401b818b00e6 0x188c0124035806a) (w 0x7dc09b81f30362 0xdc237818b01aa 0x8bc22940258002 0x62c069867281eb))) (q (q (w 0x183436384e481ff 0x17c341817f01de 0x10407a405f8da2 0x22c31186d100be) (w 0xdc0c580ff0152 0x11bc01a80250002 0xd609281f6804b 0x62c039803301b5)) (q (w 0xce0128001006e 0x172403a83b900b5 0x62c30481c10032 0x188c28b82450033) (w 0x35436882ef026e 0x1060c581c103e6 0xdd41d580390735 0x1c5c317800907b2)))) (q (q (q (w 0x824103800f0a0e 0x182431180750032 0x35436881ad016a 0x1040c581c103e6) (w 0x4dc06a86d1048a 0x188c0e082ef03e6 0x401b818b08de 0x1582004c033004a)) (q (w 0x127c392843f011a 0x3540f981b1010e 0x7da007c18b0ca2 0x3c054811b008a) (w 0x53a00cc18b0ca2 0xcc0048019001e 0xcac0008037004a 0x841e240098cb2))) (q (q (w 0x3cc0038011001a 0x1bc408a82cf0646 0x4dc227846f08e2 0x7dc23780730da2) (w 0xf2a007c0010012 0x34042808f0332 0xdfc00380650022 0x126c2e98115059e)) (q (w 0x18dc0d884710de2 0x11a200cc00103e6 0x64004402186ee 0x96167802a8033) (w 0xce3788115046e 0xde15580bd07a5 0x6400780330011 0xc0c3788114801f)))))) (q (q (q (q (q (w 0x2c407484b68033 0x34c05a85d303be 0x113c23780d50da2 0x3e00780010906) (w 0xce0c880950735 0xe624d8373093d 0x640c885e50066 0x4004844f001e)) (q (w 0x120a00cc46f077a 0xf141ec822d0cd2 0x4400680a705fa 0x454167802b000e) (w 0x6439586f10656 0x4004800f0322 0xbf414e8112801f 0x16b4378802b03b2))) (q (q (w 0x34c0fa40198296 0x10a401a4033837e 0x120c06581de806b 0xd412e85d30656) (w 0x642d686d10066 0x3440ef84828067 0x174c238832b006b 0x3c00c86d10ca2)) (q (w 0x106000846f0012 0x77c0ec80c507fd 0xd404e84830356 0x7b412e832b0ba6) (w 0x6401986d10082 0x3c000846f0012 0x158401b843e8033 0xcac24f82370056)))) (q (q (q (w 0x7042e9872b0de2 0x7c406a814e8067 0x24328803303e6 0xd600c800f0002) (w 0xb2019c1bf0065 0xac24185610506 0xcac2e982370096 0x25432b872b0de2)) (q (w 0x64417984290b3a 0xb40178674805b 0xcc214832b0906 0x113c2378009006a) (w 0x3e00c800f0002 0x21a00cc0b90875 0x62c3788115059e 0xb60008009001e))) (q (q (w 0xf3c17d81a30cb9 0x3b410982cd059e 0xf0a017c0870de2 0x3bc03f84a90c02) (w 0x5ec33581ab0bb6 0x120c2e480228067 0x7c409b803303b2 0xb4304802f03e6)) (q (w 0x4007818b0012 0x26061840e8003 0x103a007c56100f9 0x439584830052) (w 0x400486b10232 0x48a011c5d30232 0x242e9402d87fe 0xbe1a884828013))))) (q (q (q (q (w 0xce06280cf0819 0xcc1f280c307c1 0xd608581008067 0x15f201bc1d90bc1) (w 0x108201ac10b006a 0x3843134041869e 0xdbc24f40458022 0xefa032c1bd00bf)) (q (w 0x70c24d40738556 0x2161d3836280fb 0x1b52045c18d0959 0xbc32b408d83c2) (w 0x23e3918462805f 0x25620f83790821 0x112053c207066d 0x3b40f78007001a))) (q (q (w 0x1160c6860706c2 0xb82058c37d0a09 0x1c006801101c2 0xa0c26d40b981da) (w 0xc6429940cb89b2 0x14a2067c58d0ade 0x117a068c54d0632 0x6605483fb0032)) (q (w 0x2a61a082bf065d 0xcaa069c3150a5d 0x35624186570506 0x6f2010c02108a5) (w 0x138206dc49b06ee 0xddc2a940e986ee 0xddc27440ed89b6 0x32a07ac58501e7)))) (q (q (q (w 0x3b407a8283033a 0x136c1bc854e81eb 0x5ec09681a881ff 0xc02082c1d90203) (w 0x26c22a4109821a 0x42e08886408137 0x446087815d035d 0x1092089c37709ad)) (q (w 0x26e04d80cd018e 0x45627880c708b5 0x46e27b80c708c5 0x392090c04d0d5d) (w 0x43c0d782fd040a 0x34c2b640e58222 0xc4c18c853081a7 0x31c27a40d381a6))) (q (q (w 0xb3c192411188c2 0xe742c14123859a 0xe7c2c04125874a 0x2fc22f4127873a) (w 0x14a2019c0330836 0x31c27c40bf822a 0x2dc22a41158a9e 0x102a05bc4310826)) (q (w 0x4942c440c18182 0x30605d80c0824b 0x13cc21d80bb08bd 0xe9c32b409b8136) (w 0x1d0c01940bb8656 0x3242124033816a 0x2de05b80c1081a 0x11aa060c1270249))))))) (q (q (q (q (q (q (w 0xfb2064c555018e 0x6c38c41258c72 0x29e10480a6824f 0x116a094c21f048d) (w 0x4ae29384bd066a 0x76097801d0261 0x12c2096c5c90055 0x1541e6412f849e)) (q (w 0xc441cd413184ca 0x1660ae80588267 0x38209cc15f0601 0x25c13d413b813e) (w 0x16bc237409782ea 0x3e607c83ce827b 0x19c20a0c2a70735 0x14c278414383b6))) (q (q (w 0x53e1a48140829b 0x8da082c10503e1 0xcfc0424155821e 0x5760878618810b) (w 0x20e3a7869b0105 0xf420b1c1850c65 0x5020b5c27f0502 0x634060414183c6)) (q (w 0x1340a840c1854e 0xc60868031026a 0x139209ac30f0485 0x5e408f41518cf6) (w 0x1de0008076823f 0x152a0b6c2e508cd 0x20c08141118222 0xc74384408382fe)))) (q (q (q (w 0x14b416f80650d5a 0xd2415382cb059a 0x5dc0c6846f03b2 0x57c001811f0106) (w 0x85412c81228007 0x43409081d90426 0x5dc01840038006 0x60416686070116)) (q (w 0x1562018c11f02be 0xb341cd82df0c06 0x19423783490622 0x304378800f03b2) (w 0x47c0af817f031a 0x5dc30387128107 0xc018811f0106 0x181c0c782908007))) (q (q (w 0x20e011832a8063 0xb412980d508f5 0x51400785670a96 0x2d4041846f020a) (w 0x11ba041c1f103e6 0x51c045c32b0046 0x22a041c1f10106 0x2a439240c1871e)) (q (w 0x1d2c11b834d0ab2 0x127c0de86f103de 0x2a60af815303b2 0x11bc011854b03b1) (w 0x20c0d180c10152 0x43c17d4083820e 0x182a060c55d0153 0x195c371840f069a))))) (q (q (q (q (w 0x60c0c581bd0656 0x41c0af85e50106 0xd840c681ee8107 0x1cc21f40838106) (w 0x18fc0de81b1037e 0xb3c1c2856b0596 0x7c2039c56705a2 0x8c25780730202)) (q (w 0x11404180870a96 0x4060a385ac80e7 0x4042b0828b0b29 0x11bc1a685af0ab2) (w 0x8c0de86e300ca 0x107431f8385074e 0xb3416785670a96 0x60c02282cb05a2))) (q (q (w 0x6a2011c0730316 0x22c372802b03da 0x8e04180730046 0xa1c01983a70571) (w 0xe2415080870316 0xa4c19b40338b92 0x1ce1c086f100cb 0x20e37281ed010d)) (q (w 0xbc03980db0841 0x4042b0849b03b6 0x20c296808309aa 0x103a017c0230066) (w 0x62c007802d0b22 0x1b940438147028a 0xb632b802f059e 0xe435680410e55)))) (q (q (q (w 0x11401686570e96 0x8c24d81db0de2 0xcac08c8261001e 0x47c0bf40238116) (w 0x79c0578454805b 0xce2ec802a805f 0x18ba020c15f07be 0x11607180e7040e)) (q (w 0x1c92039c1c10675 0x21e0de808386ea 0x162016c02d02f5 0x19c07380fd022e) (w 0x176043805d0c5e 0x174086800b00ed 0x21c388817d0d0a 0x1a140be805d0272))) (q (q (w 0x11da02ec0870e22 0xf0c1ed81c10e72 0xe2c2db80a10b76 0x1de0d88193072a) (w 0x60c0e080b7005d 0x144c211402f8362 0xbc021844b0a92 0x1c941b883950716)) (q (w 0x1dc03a809d00ba 0x1c3c1ef80590112 0x60c3928371010e 0x21c019806900ba) (w 0x81c1688080805f 0x27c01e862f0672 0xbc0ab80410142 0xde427c402f810e)))))) (q (q (q (q (w 0xde426d403389a2 0xce0198115018e 0xf61f783790805 0x110a017c02f01d5) (w 0x1d0a02cc42f06f2 0x16401e8001038a 0x30c05e80c5012a 0x2d407f80ab0066)) (q (w 0x70c33e4033806a 0x26c3a18072806b 0x7042e480b50032 0x6601980350136) (w 0xce24f83710e49 0x1a3c1a440198032 0xf61a18336806b 0x9e202cc31d0e65))) (q (q (w 0xd6c326405d86ae 0x1de0ff813080e7 0xcf2040c099098d 0x256043808b8de2) (w 0x3ac0e0812d0d2d 0x29404340998066 0xa6c0d2409d8066 0x3ac04e85670143)) (q (w 0x1142045c0870116 0xa4c04a409d8c3e 0x9dc14184f2814b 0x1882055c0710722) (w 0xe541c586470112 0x3ac04c80190156 0x22604a825b0116 0x19ec26480850d15)))) (q (q (q (w 0xd842df84c10722 0xbc04484c30432 0x81c04580330032 0x294043809504be) (w 0x22605080ea810b 0x2160428213012a 0x86417486f105b9 0x81c12a83a9060a)) (q (w 0x28432583e48143 0x86c047816d08be 0xe441ca838b04ea 0x1154230825f04b6) (w 0xcc00c80850d7e 0x21c04a808b0132 0x25426180888067 0xbc0458033030a))) (w 0x13cc14186d6810b 0xcc04e80850972 0x264017809504b6 0x338116)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(1,9298280512273448853643),(3,1867911),(4,10201341985),(6,1867915),(7,1966192),(8,1867923),(10,657604719695413264),(12,128654806835233),(14,1035927981665935530),(16,133053390217246),(17,1581239),(18,1941675),(20,26297051441430848226975769),(21,1867947),(22,136901547188390),(23,128655142830203),(24,16711983287),(25,1053940177594671183),(26,1974335),(27,1139547611231715554),(28,16912957563),(30,1139547611231699154),(32,133603213631642),(33,138554169581598),(34,73449143448125039587704966),(35,3800466176182080118798),(39,8670811983992216232071),(41,1116992768381034553),(43,136351656190009),(44,355825057190502431),(45,873796744135131270),(46,517962341498273814),(47,16912441459),(48,116010960470195),(49,15436529783),(50,134156727894237),(51,15705358563),(54,3578961118364319481885),(55,16242229367),(57,463919145969901590),(59,2028471242300489109506482273075206),(60,139104933011684),(61,3579060199205053390874),(62,139100905775162),(63,102814740168782),(64,1135035761172635702),(65,15704481907),(67,16242262139),(69,128654806835320),(70,355810211233259542),(71,126449676247070),(75,4685796203007814641245713563271190),(76,128655813918843),(77,12886179873),(81,16711876787),(83,16376553667),(84,1062978719843836079),(88,7919394838),(92,15504015586),(93,2031745),(95,12885540897),(96,8707894651362940936298),(100,136347495440417),(101,102262702284858),(103,16108011631),(104,15435948128),(105,15705358447),(106,2031705),(107,16912490593),(109,16241868923),(110,282270278373146871828672757766),(112,873790146729820294),(114,581900129672843494267743715462),(115,124804368777350),(116,1035930177131929702),(117,15704998011),(118,133053390217312),(121,1116994970424639603),(122,1117025760978100313),(123,10847144907794660253702),(124,127558852821192),(132,102816284008587),(133,129207784300683),(136,15369502753),(137,102262836715598),(141,1035933474257379361),(142,15369650290),(146,450653698544249363225538453530),(147,824254950485975175),(148,4058747614811778531342),(149,100060793077810),(151,4169401058206027358239),(153,4722915986902954262575),(154,508950743660183566),(157,7158178965549248233606),(158,1044962122311065646),(160,549504033107746878),(161,576525631207882811),(166,1116998272918601785),(167,105561304514670),(168,72542411802570718104207392),(170,9298240006267967332527),(173,1522279351851835410),(174,9335137998015013806255),(177,4464404833902378016800),(178,133605830877331),(179,73146875099735434166681735),(181,123314123386405015691821122),(192,15302320278),(222,1982578),(233,1876079),(235,4353949547791886106646),(236,1867955),(239,391843406298734606),(252,80273610948675),(267,139104932995265),(272,1094503917638443208),(281,495447091603677254),(283,1135039063265132714),(328,16711983256),(339,1572993),(343,1139536064882999490),(354,16242229475),(355,562985691509030944),(364,299617156988200271334299263014),(365,35667370426252420283228198),(376,125357346119822),(405,96),(408,6604483882421463040082),(409,133606435086515),(410,391843957598208031),(418,563016481593212990),(420,1572927),(435,16711983320),(460,1139547611231781052),(474,14942159955973048975366),(475,15089733908562725388294),(481,80273610948638),(482,1035908187906162790),(483,3210089283434741751825),(491,12507189738243388162054),(495,1094477526070542490),(500,36574359938868021761269782),(519,1245208),(523,1139547611231781084),(532,16980123835),(558,131956830978078),(567,1425454),(568,1490998),(577,86),(578,80273610948704),(589,1523770),(591,2064508),(618,16980418780),(709,508960089509019718),(716,1058448728514674830),(717,828762948495417479),(719,96768768655375),(721,16644882551),(724,6419822756108494430230),(726,16175112368),(727,1044962122311065775),(728,9187564043226314105007),(734,1040432131183337622),(738,1135033558256771143),(740,16980418748),(745,30),(748,16309330098),(750,1058448728581857446),(753,1139547611231748312),(761,15435948062),(772,842274297670213779),(782,1139544862318485724),(790,15302254734),(791,1094498968359362743),(793,4464404833902378024992),(799,1099011914909311159),(801,2914864804417272725521),(810,4722929497701635047483),(811,2031736),(816,4353895520541424107599),(827,436899747295928349),(829,508960090113040416),(831,8929066404872709161106),(835,819711762869313590),(848,1058448728716075162),(851,576523981604839483),(854,1884262),(857,1085463728604979342),(868,15369437304),(873,94018043199622),(875,396364601467789343),(882,15302262959),(883,1572928),(884,1491007),(886,824256600088977543),(888,227),(892,1058470170803527855),(910,1040432681274720431),(914,1917034),(917,78),(930,463918595744325646),(931,1139539910891790493),(937,4612194960923368480800),(944,1116958680366063631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x216019809909e1 0xcc04582830a51 0x3740b486328113 0x77c19a8017004e) (w 0xe441ca807b04f2 0x64c00c8087065a 0x14a4038808b01d6 0xbc25e850100a6)) (q (w 0x214019808b06c2 0x66019845b0112 0x120a017c1370b3d 0x2c02840198032) (w 0x32427e400b800a 0x14e01186e88067 0x9417e407b8692 0x1c4231402585f2))) (q (q (w 0x6440e34085898a 0xabc14885c90d92 0xd0c05383610566 0x2261098078810f) (w 0x21a045c2b3038d 0x21e06d80390112 0x36c01c84d500f1 0x1a1c0424087810e)) (q (w 0x23c13b82750dae 0xf1c25b408984ea 0x12f2047c4d707de 0x2560578071024a) (w 0x4aa04cc3150e49 0x81417e409d829a 0x1e2050c10f0412 0xa0c13a407986ce)))) (q (q (q (w 0x1d40028166814b 0x16e02d86a0800b 0x6e00f801b0b31 0x12f200fc18f02f9) (w 0x101a01fc3ed007e 0x35c19540758ec2 0x6f2053c2a7042e 0xeac19540ab867a)) (q (w 0x29e05d80a7001e 0x29c32a40b58736 0x19426a8036816f 0x96c04b40378686) (w 0x54c1c88395066e 0x204241804300e2 0x64043815f006e 0xb440ec8018806f))) (q (q (w 0x14c201bc6f1006e 0x22204bc53906e2 0xf412d807904fa 0x15b201ec15f0906) (w 0x25c10f85c506e2 0x6413e80a28113 0x10c040807104f2 0x19c1c8803d0112)) (q (w 0x21c0af8483006e 0xc6435640198032 0xf60538142806f 0x7aa021c2c10379) (w 0x29c15e4081814e 0x25e05382b88113 0x6f2051c0a70575 0x5840de40bb82be))))) (q (q (q (q (w 0x30e19682c4817b 0x6f2064c62f0379 0x29c35340d7882e 0x38e11081bc81bb) (w 0x6f207fc63f0379 0xcb403741018732 0x3b619680ec80df 0x82081c1650379)) (q (w 0xcb407a4021865a 0x41619981bc81eb 0x6f2083c3df0379 0x1940de410d8bc6) (w 0x11602281bc80cb 0x19fa020c0410379 0x17640de4115865a 0x36e19680da822f))) (q (q (w 0x12053c0a70265 0x1e40de4005865a 0x6600c81bc80f3 0x2d208cc2510111) (w 0x31400a411f810e 0xb3407c4015890a 0x2e2062c2cb0426 0x1caa05cc0c50de2)) (q (w 0xc4c05a40998132 0x1574054846e818b 0xb3c16583130636 0x1d14025846081f3) (w 0x120c237824f0d5a 0xe4054852d01c6 0xb3410982cb00be 0xe62b0854b059e)))) (q (q (q (w 0x6c403e806d087d 0x152c1a486e70b92 0x64c054846f027e 0x158437382cf0596) (w 0x198435640398072 0x35412d852d01c6 0x21c06d811d0906 0xe4416682130072)) (q (w 0xa8433b843e8073 0x43406b807d04fa 0x1b9c16782cd0202 0x15ac1bc80830a96) (w 0x12e01c855d06e2 0x1f421f80cd02c5 0xde42a583490362 0x130c2ae83710ad6))) (q (q (w 0x3ac07f86e70ace 0xe416880830096 0xdc42b585c90596 0x187201cc0390aba) (w 0x17c0418025052a 0x1352025c2d10596 0xe402582cb00ca 0xa64012406585a2)) (q (w 0x19424f83710aba 0xb2c01c804b023a 0x1c40a485a8804b 0x4442e9852d04b2) (w 0x85410983250b5a 0x120c1a482cf059a 0xb2c16880ff0986 0x12e1a483448073)))))) (q (q (q (q (q (w 0x14b2032c025029d 0x12c2b3406d863a 0xe4018846f00da 0x3e41a2404b893e) (w 0x159c02585af0d5a 0xd2416682cb0062 0x14b2018c49f0072 0x2a42ae8065062a)) (q (w 0xd64025c2cf0596 0x1f601880390986 0x1f4237806d0169 0x130c1ac80250692) (w 0x11ba018c0390062 0x18408e406d80da 0x4441634061822e 0x16b409b849f0dce))) (q (q (w 0x1352018c03109be 0xc403ec5c90116 0x14f2045c1930063 0xe403280cd86ae) (w 0x26201cc08b09be 0xb3c165806d0152 0x4f2018c0310072 0xb3416580cf0622)) (q (w 0x37201cc0310ac2 0xc42b086ad061a 0xc4405b406589be 0xc42b0834908de) (w 0x22e26f807d093e 0x5bc0c1836900ad 0x3bc1a486e705a2 0x130c16582cd05be)))) (q (q (q (w 0x22c2d784c302b2 0x19426f82cd0596 0x18401c80b480af 0xe6012834900ae) (w 0xe4356835b0a79 0x130c1af853c80af 0xb2c02b85af00cb 0x1d4a01cc039059a)) (q (w 0x127c01c846f0222 0x158437384df00fa 0x33407f40398062 0x19401c82d10596) (w 0x15c025803880af 0xe4053846e8073 0xd2402b80310ac2 0xf40304025804a))) (q (q (w 0x94011842909be 0xd64030403183a6 0x8c26184290062 0x4142ae4031804a) (w 0x17c1b88117023a 0x302018c031093e 0xb3c165806d0616 0xe401880b48073)) (q (w 0x14c01240318ac2 0x9401180648073 0x12c01c80308097 0x14b4187803c8063) (w 0x12c01884df00c2 0xc601280230ac2 0xc942d6814b04b1 0xb3c16682150426))))) (q (q (q (q (w 0xf0a012c0250062 0x940064015802a 0xc601286e4801b 0x1a008c0250021) (w 0x940ec4007804a 0x12e01281808073 0xbc2015c0250055 0x943164053804a)) (q (w 0x1541eb815a804b 0x87c039827b04c6 0x2cc05780270092 0x15e03880b080ab) (w 0x15a02fc059094d 0x16202bc50506be 0x16628081fd03f6 0x29202bc05708ad))) (q (q (w 0x1422030c1ff03f6 0x7f40fd85010b16 0x1bc417e40658a32 0xa420a402b8056) (w 0xa628084a70002 0x7e2021c0430b61 0x63c00f859b017a 0x2c41428069082a)) (q (w 0x1444118835b04ea 0x7fc0fd80430056 0x8c27680c70052 0xd428480570976) (w 0x7e282845700ca 0x314014c0b90a21 0x6428a8065006a 0xd6c014401f803e)))) (q (q (q (w 0x18200fc505003e 0xa6284850506a2 0x7e014801f0a3d 0x7c28883550161) (w 0x15c02584ba8053 0x115a014c02900d2 0x804198403580b2 0x7e1cb801f03fe)) (q (w 0x60c040802f0165 0x7c2de871d00d2 0x13b422b80c70692 0x12ec07e85090046) (w 0xa401a84a700ae 0x146435983f2803f 0x91c2c582510076 0x14240fe81fb0482))) (q (q (w 0x15c25d802f81fa 0x7c0148035094e 0xe4c017401f8a02 0x12ec00f80290a02) (w 0x115c280805f00ae 0x39200fc1fd03f6 0x3ec08580a10276 0x3cc16c84828053)) (q (w 0x3bc01480870226 0xb4c06183910726 0x3d40978020805f 0xddc01184d101da) (w 0x39201ac113010e 0x12a021c10b00fe 0x14ea00dc0430036 0x6c09a824f0252))))))) (q (q (q (q (q (q (w 0x1be42cc822d0076 0x30c1c9802f006a 0xec012401b85a6 0x20c00d800e805f) (w 0x6405a401b81d2 0xd603d80b48033 0xb6c244403b81a6 0x62021c0d901be)) (q (w 0x14200cc07b00c6 0xc400682370292 0x43c01286f1000e 0x400c811f00f2) (w 0x6603d806304fa 0x22202bc02f03bd 0x28a02cc05d047e 0x3dc125821f0466))) (q (q (w 0xed41db83c102d6 0x2cc049804900b2 0x7c03d808d015e 0x16603d80ae8093) (w 0x190a02ec07b0165 0x1ec0a0405f80f6 0x19603d809480c3 0x7e00f807b00a9)) (q (w 0xd202ac34f07d1 0x1c40eb406986ae 0x1e6043803480db 0x1ee02e823f04f1) (w 0x182407080030211 0x40c7859b005a 0x43c0a4801c8007 0x8d403b402d82aa)))) (q (q (q (w 0xd6c01a40778446 0x1fe037803480fb 0x20626880c708a5 0x1e003800d0029) (w 0x136a006c11b0a99 0xe435040158102 0x103c14284828103 0x1ec044408b8656)) (q (w 0x14ac23f807680f7 0x5c03d80970112 0x9dc02c805d004e 0x9e05c86ac802f) (w 0x9e202cc48306b6 0x5e0398529002e 0x9e035808b004e 0x5c297807b0a99))) (q (q (w 0x120c02c8026802f 0x20414e86f8804f 0x9e01385d280b3 0xcaa035c1450061) (w 0x1a2004c0270012 0x2420740278632 0x1a6017805c8013 0x1a6034807108e1)) (q (w 0x166203bc0570981 0xa4025812700a2 0x1ee085849b021e 0xa74012800b0229) (w 0x23c005c10f0df2 0x30c241807b0186 0x81436982fc8103 0x1402880530026))))) (q (q (q (q (w 0x212002c10b0012 0x5a009c05d004e 0x5e05680750506 0x5c0ef80130979) (w 0xddc002806f00ca 0x30c24180810326 0x4e00480010172 0x136c00bc07b0015)) (q (w 0x30c01e80090002 0x2e400980d100de 0x1774014801c8027 0xc200ec149021e) (w 0x400980518292 0x6c01340538012 0x6e24184e109ae 0x12c14e804f00b5))) (q (q (w 0x42c05086f90052 0x30c00480010036 0x135c06581508037 0x19ec04e402789d2) (w 0x1a841418153001e 0x9c37c829d0cae 0x120c06180090002 0x2e400980530036)) (q (w 0x400d848300ee 0x14c00980b90012 0x1bc02980cf007a 0xb4005400f8172) (w 0x24050815d0006 0x14400240038186 0x13141e38400800b 0xfb401f80468017)))) (q (q (q (w 0x3c41fe80488027 0x4c038806d00be 0x19404880430016 0x6e24d806f006e) (w 0x9e00480310001 0x6c27980d100c1 0x1439580270292 0x1bc2418003010e)) (q (w 0x30c0048001001e 0x1bc03c40038172 0x2e40078003019e 0x30c004800100b2) (w 0x8401a40038172 0xc05c806f0be6 0x740c98016800b 0x30c0048001000a))) (q (q (w 0x8b422e400f8172 0xc00780050df2 0x2e406180090002 0x20c037803a8007) (w 0x26a001c0b90006 0xddc24f80150e8e 0x24000808306de 0x1605c807f0006)) (q (w 0x1408d8319017d 0x12001c0030172 0xe05c800301a2 0x40358011000d) (w 0x1a424140058012 0x1400480010046 0x2aa001c5d30006 0x1bc401c802b0532)))))) (q (q (q (q (w 0xd6c00f40078006 0xc02f840107ce 0x4600c8072801f 0x2e42d180070075) (w 0x9200ac00701d6 0x9cc08c4017809a 0xf1400b800f0802 0x40c241835b0a5e)) (q (w 0xc05c800700ce 0x400a818f0b36 0x21c06980350012 0x3e00a80b9000e) (w 0xf94128802f0e89 0x118c22d83c3002e 0x19c0818483001e 0x166c00180b9000e))) (q (q (w 0x240008015031e 0x18c01a400f8656 0x2e400380d3001e 0x32007c015010e) (w 0x54043800f00fa 0x120c05c800701a6 0x32414d8106800f 0x3e00180e7008a)) (q (w 0x1bb4007809f0081 0x400180bb0212 0x15c000400f8012 0x11c200ac4830012) (w 0x174c0038015001e 0x1c402a80be802b 0x174c007848308e2 0x5405c800d000e)))) (q (q (w 0x5e00a80330656 0x120c23880710021 0x1c00185d3001e 0x2e400683190012) (w 0xe00b8015017e 0xc004806b0001 0x15c009800a800f 0x1c2e9832b0e56)) (q (w 0x120c00480010172 0xc00280030046 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h84 h86 h90 h95 h109 h111 h125 h128 h184
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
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
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1669 1) 34),Z3912,(R (R u1 Z18 1) u2 2)⟩,⟨Z614,Z2228,(R Z3994 u103 103),Z614⟩,⟨(R Z964 u84 84),Z2755,(R Z4079 u103 103),(R Z964 u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3222,Z4163,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1794 u103 103) u107 107),Z3938,(R u65 Z130 65)⟩,⟨(R u109 Z664 109),Z2329,Z4017,(R u109 Z664 109)⟩,⟨Z1148,Z2897,Z4100,Z1148⟩,⟨(R Z1473 u157 157),(R u63 Z3267 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z310,(R (R Z1979 u47 47) u167 167),Z3955,Z310⟩,⟨Z783,Z2525,(R Z4041 u112 112),Z783⟩,⟨Z1192,Z2966,(R Z4119 u107 107),Z1192⟩,⟨Z1530,Z3505,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z452 65),(R u109 Z2109 109),(R Z3974 u79 79),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2646 u119 119) u123 123),Z4059,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1277,Z3071,Z4146,Z1277⟩,⟨(R u63 Z1573 63),Z3895,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1695 65) 98),Z3917,(R u65 Z27 65)⟩,⟨Z618,Z2240,Z4005,Z618⟩,⟨Z1038,(R Z2805 u86 86),(R Z4085 u112 112),Z1038⟩,⟨Z1412,(R (R Z3227 u125 125) u128 128),Z4167,Z1412⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1837 98),Z3942,(R u1 Z211 1)⟩,⟨Z721,Z2344,Z4021,Z721⟩,⟨(R Z1154 u151 151),(R (R Z2909 u119 119) u128 128),(R (R Z4105 u103 103) u112 112),(R Z1154 u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3271 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z318,Z2011,Z3959,Z318⟩,⟨Z789,Z2541,Z4046,Z789⟩,⟨Z1218,(R Z3016 u90 90),(R Z4123 u107 107),Z1218⟩,⟨(R (R Z1548 u86 86) u90 90),Z3602,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨Z512,(R u98 Z2157 98),(R Z3978 u79 79),Z512⟩,⟨(R u18 Z896 18),Z2679,Z4063,(R u18 Z896 18)⟩,⟨(R u18 Z1293 18),(R (R Z3119 u123 123) u128 128),Z4151,(R u18 Z1293 18)⟩,⟨(R Z1630 u160 160),Z3899,(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),Z3924,(R u65 Z31 65)⟩,⟨Z630,(R (R Z2271 u107 107) u112 112),Z4009,Z630⟩,⟨Z1065,(R u63 Z2815 63),Z4091,Z1065⟩,⟨Z1439,(R u63 Z3237 63),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z1898 109),Z3946,(R u65 Z232 65)⟩,⟨(R (R Z748 u47 47) u143 143),(R u109 Z2364 109),Z4030,(R (R Z748 u47 47) u143 143)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2938 u185 185),(R Z4109 u103 103),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1500,Z3318,Z1500,Z1500⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2020,(R Z3964 u79 79),(R (R Z348 u79 79) u103 103)⟩,⟨Z814,(R u98 (R u82 Z2587 82) 98),Z4050,Z814⟩,⟨(R (R Z1234 u84 84) u86 86),(R u63 Z3024 63),(R Z4137 u112 112),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u63 Z1560 63),Z3641,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z531,Z2179,Z3984,Z531⟩,⟨Z926,(R Z2699 u84 84),(R Z4067 u103 103),Z926⟩,⟨(R Z1364 u155 155),(R u63 Z3126 63),Z4155,(R Z1364 u155 155)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3903,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 (R Z1745 u66 66) 98),(R Z3929 u107 107),(R u65 Z117 65)⟩,⟨Z652,(R u111 (R u109 Z2313 109) 111),Z4013,Z652⟩,⟨Z1129,(R u63 Z2823 63),Z4095,Z1129⟩,⟨Z1457,(R u63 Z3243 63),Z1457,Z1457⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1943 98),(R Z3950 u107 107),(R (R Z296 u66 66) u86 86)⟩,⟨Z779,(R (R Z2458 u47 47) u176 176),Z4035,Z779⟩,⟨Z1184,(R (R Z2960 u123 123) u125 125),(R Z4113 u103 103),Z1184⟩,⟨Z1504,Z3445,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2059 u103 103) u112 112),(R Z3968 u79 79),(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2619 u179 179),(R Z4054 u107 107),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1248,(R u63 Z3031 63),Z4142,Z1248⟩,⟨(R u63 Z1568 63),Z3756,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z597,(R (R Z2195 u47 47) u171 171),Z3990,Z597⟩,⟨Z941,(R (R Z2747 u119 119) u125 125),Z4074,Z941⟩,⟨Z1370,(R u63 Z3139 63),Z4159,Z1370⟩,⟨Z1659,(R Z3907 u107 107),Z1659,Z1659⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1689 65) 98),Z3913,(R u65 Z24 65)⟩,⟨Z615,Z2229,(R Z3996 u107 107),Z615⟩,⟨(R Z966 u84 84),Z2781,(R Z4080 u103 103),(R Z966 u84 84)⟩,⟨Z1394,(R (R Z3224 u125 125) u128 128),Z4164,Z1394⟩⟩,⟨⟨Z172,(R u34 Z1800 34),Z3939,Z172⟩,⟨Z701,Z2341,Z4018,Z701⟩,⟨(R Z1150 u151 151),Z2898,Z4101,(R Z1150 u151 151)⟩,⟨Z1478,(R u63 Z3268 63),Z1478,Z1478⟩⟩,⟨⟨Z314,(R (R Z1982 u47 47) u167 167),Z3956,Z314⟩,⟨Z784,Z2537,Z4043,Z784⟩,⟨Z1202,Z2992,(R Z4120 u107 107),Z1202⟩,⟨Z1536,Z3506,Z1536,Z1536⟩⟩,⟨⟨Z486,(R u34 Z2119 34),(R Z3975 u79 79),Z486⟩,⟨(R u82 (R u65 Z862 65) 82),Z2647,Z4060,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1282 u90 90),(R Z3094 u188 188),Z4148,(R Z1282 u90 90)⟩,⟨Z1606,Z3896,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),Z3918,(R u65 Z28 65)⟩,⟨Z619,Z2242,Z4006,Z619⟩,⟨Z1048,(R u63 Z2808 63),(R Z4086 u112 112),Z1048⟩,⟨Z1426,(R u63 Z3232 63),Z1426,Z1426⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1839 98),Z3943,(R u1 Z212 1)⟩,⟨Z722,Z2345,(R Z4023 u107 107),Z722⟩,⟨(R Z1155 u151 151),(R (R Z2910 u119 119) u128 128),(R Z4106 u103 103),(R Z1155 u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3272 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z320,Z2013,Z3960,Z320⟩,⟨Z792,(R u98 (R u82 Z2577 82) 98),Z4047,Z792⟩,⟨Z1228,(R Z3017 u90 90),(R Z4134 u112 112),Z1228⟩,⟨(R (R Z1551 u86 86) u90 90),Z3613,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨Z519,(R u98 Z2158 98),(R Z3979 u79 79),Z519⟩,⟨(R u18 (R Z900 u2 2) 18),Z2681,Z4064,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1306 18),(R (R Z3120 u123 123) u128 128),Z4152,(R u18 Z1306 18)⟩,⟨(R Z1631 u160 160),Z3900,(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1737 98),Z3925,(R u65 Z32 65)⟩,⟨Z632,(R u111 (R u109 Z2303 109) 111),Z4010,Z632⟩,⟨Z1069,(R u63 Z2817 63),Z4092,Z1069⟩,⟨Z1447,(R u63 Z3238 63),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1910 34),Z3947,(R u65 Z237 65)⟩,⟨(R (R Z749 u47 47) u143 143),(R u109 Z2365 109),Z4032,(R (R Z749 u47 47) u143 143)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2948,(R Z4110 u103 103),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1501,Z3321,Z1501,Z1501⟩⟩,⟨⟨(R u1 Z423 1),Z2031,(R Z3965 u79 79),(R u1 Z423 1)⟩,⟨Z815,Z2594,Z4051,Z815⟩,⟨Z1235,(R u63 Z3025 63),(R Z4138 u112 112),Z1235⟩,⟨(R u63 Z1562 63),Z3665,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z541,Z2180,Z3985,Z541⟩,⟨Z934,Z2700,(R Z4070 u112 112),Z934⟩,⟨(R Z1366 u155 155),(R u63 Z3128 63),Z4156,(R Z1366 u155 155)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3904,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,(R Z3931 u112 112),(R u65 Z125 65)⟩,⟨(R u109 Z653 109),(R u111 (R u109 Z2315 109) 111),Z4014,(R u109 Z653 109)⟩,⟨Z1132,(R u63 Z2824 63),Z4096,Z1132⟩,⟨(R Z1469 u157 157),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨Z300,(R u98 Z1944 98),(R Z3952 u112 112),Z300⟩,⟨Z780,(R (R Z2459 u47 47) u176 176),Z4036,Z780⟩,⟨Z1187,(R (R Z2961 u123 123) u125 125),(R (R Z4115 u107 107) u112 112),Z1187⟩,⟨Z1516,Z3488,Z1516,Z1516⟩⟩,⟨⟨(R u65 Z446 65),Z2064,(R (R Z3969 u79 79) u103 103),(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2620 u179 179),(R Z4056 u112 112),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1260,(R u63 Z3035 63),Z4143,Z1260⟩,⟨(R u63 Z1569 63),Z3823,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z598,(R (R Z2196 u47 47) u171 171),Z3991,Z598⟩,⟨Z960,(R (R Z2748 u119 119) u125 125),Z4075,Z960⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3200 u190 190),Z4160,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3909 u112 112),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1692 65) 98),Z3914,(R u65 Z25 65)⟩,⟨Z616,Z2230,(R Z4000 u112 112),Z616⟩,⟨(R Z967 u84 84),Z2793,(R Z4081 u107 107),(R Z967 u84 84)⟩,⟨Z1401,(R (R Z3225 u125 125) u128 128),Z4165,Z1401⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1827 98),(R Z3940 u79 79),(R (R Z190 u66 66) u84 84)⟩,⟨Z713,Z2342,Z4019,Z713⟩,⟨(R Z1151 u151 151),(R (R Z2906 u119 119) u128 128),Z4102,(R Z1151 u151 151)⟩,⟨Z1479,(R u63 Z3269 63),Z1479,Z1479⟩⟩,⟨⟨Z315,(R (R Z1983 u47 47) u167 167),Z3957,Z315⟩,⟨Z786,Z2538,Z4044,Z786⟩,⟨Z1216,Z2997,(R Z4121 u107 107),Z1216⟩,⟨Z1542,Z3525,Z1542,Z1542⟩⟩,⟨⟨Z498,(R u34 Z2122 34),(R Z3976 u79 79),Z498⟩,⟨(R u82 (R u65 Z864 65) 82),Z2652,Z4061,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1285 u90 90),Z3111,Z4149,(R Z1285 u90 90)⟩,⟨Z1617,(R Z3897 u79 79),Z1617,Z1617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1731 98),(R Z3919 u79 79),(R u65 Z29 65)⟩,⟨Z620,Z2265,Z4007,Z620⟩,⟨Z1063,(R u63 Z2811 63),Z4088,Z1063⟩,⟨Z1427,(R u63 Z3233 63),Z1427,Z1427⟩⟩,⟨⟨(R u1 Z213 1),Z1852,Z3944,(R u1 Z213 1)⟩,⟨Z735,(R u109 Z2361 109),(R Z4025 u112 112),Z735⟩,⟨Z1156,Z2912,(R Z4107 u103 103),Z1156⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3274 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z329,Z2016,(R Z3962 u79 79),Z329⟩,⟨Z793,(R u98 (R u82 Z2583 82) 98),Z4048,Z793⟩,⟨(R (R Z1229 u84 84) u86 86),(R u63 Z3019 63),(R Z4135 u112 112),(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R Z1552 u86 86) u90 90),Z3632,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨Z525,(R u98 Z2160 98),(R Z3980 u79 79),Z525⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2690,Z4065,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1341,(R (R Z3122 u123 123) u128 128),Z4153,Z1341⟩,⟨Z1643,Z3901,Z1643,Z1643⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1740 98),Z3926,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z643 u45 45),(R u111 (R u109 Z2304 109) 111),Z4011,(R Z643 u45 45)⟩,⟨(R Z1070 u86 86),(R u63 Z2820 63),Z4093,(R Z1070 u86 86)⟩,⟨Z1455,(R u63 Z3240 63),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1916 34),Z3948,(R u65 Z239 65)⟩,⟨Z777,(R Z2381 u112 112),Z4033,Z777⟩,⟨(R (R Z1181 u95 95) u119 119),Z2958,(R Z4111 u103 103),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1502,Z3325,Z1502,Z1502⟩⟩,⟨⟨(R u1 Z424 1),Z2053,(R Z3966 u79 79),(R u1 Z424 1)⟩,⟨Z820,(R Z2615 u179 179),Z4052,Z820⟩,⟨Z1236,(R u63 Z3029 63),(R Z4139 u112 112),Z1236⟩,⟨(R u63 Z1563 63),Z3670,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z546,(R (R Z2191 u47 47) u171 171),Z3986,Z546⟩,⟨Z935,(R Z2722 u181 181),Z4072,Z935⟩,⟨(R Z1367 u155 155),(R u63 Z3135 63),Z4157,(R Z1367 u155 155)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3905,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1751,Z3933,(R u65 Z126 65)⟩,⟨(R u109 Z654 109),(R u111 (R u109 Z2317 109) 111),Z4015,(R u109 Z654 109)⟩,⟨Z1135,(R u63 Z2826 63),Z4098,Z1135⟩,⟨(R Z1470 u157 157),(R u63 Z3265 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z308,(R u98 Z1950 98),Z3953,Z308⟩,⟨Z781,(R (R Z2460 u47 47) u176 176),(R Z4038 u103 103),Z781⟩,⟨Z1190,(R (R Z2964 u123 123) u125 125),(R Z4117 u107 107),Z1190⟩,⟨Z1525,Z3493,Z1525,Z1525⟩⟩,⟨⟨(R u65 Z447 65),(R Z2089 u45 45),(R (R Z3970 u79 79) u107 107),(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2641 u119 119) u123 123),Z4057,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1273,(R u63 Z3036 63),Z4144,Z1273⟩,⟨(R u63 Z1571 63),Z3854,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z603,Z2223,Z3992,Z603⟩,⟨Z961,(R (R Z2752 u119 119) u125 125),Z4077,Z961⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3201 u190 190),Z4161,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3910,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1694 65) 98),Z3916,(R u65 Z26 65)⟩,⟨Z617,Z2233,Z4002,Z617⟩,⟨Z1023,(R Z2804 u86 86),(R Z4082 u107 107),Z1023⟩,⟨Z1407,(R (R Z3226 u125 125) u128 128),Z4166,Z1407⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1828 98),Z3941,(R u1 Z205 1)⟩,⟨Z720,Z2343,Z4020,Z720⟩,⟨(R Z1153 u151 151),(R (R Z2907 u119 119) u128 128),(R (R Z4103 u103 103) u107 107),(R Z1153 u151 151)⟩,⟨Z1490,(R u63 Z3270 63),Z1490,Z1490⟩⟩,⟨⟨Z317,(R (R Z1984 u47 47) u167 167),Z3958,Z317⟩,⟨Z787,Z2539,Z4045,Z787⟩,⟨Z1217,(R Z3015 u90 90),(R Z4122 u107 107),Z1217⟩,⟨(R (R Z1547 u86 86) u90 90),Z3560,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z2151 98),(R Z3977 u79 79),(R (R Z510 u66 66) u90 90)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2678,Z4062,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1286 u90 90),(R (R Z3118 u123 123) u128 128),Z4150,(R Z1286 u90 90)⟩,⟨(R Z1629 u160 160),Z3898,(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1732 98),Z3921,(R u65 Z30 65)⟩,⟨Z621,Z2269,Z4008,Z621⟩,⟨Z1064,(R u63 Z2814 63),Z4090,Z1064⟩,⟨Z1430,(R u63 Z3236 63),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z226 65),(R Z1877 u45 45),Z3945,(R u65 Z226 65)⟩,⟨(R (R Z747 u47 47) u143 143),(R u109 Z2363 109),Z4027,(R (R Z747 u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2934 u185 185),(R Z4108 u103 103),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3317,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z332,Z2019,(R Z3963 u79 79),Z332⟩,⟨Z795,(R u98 (R u82 Z2586 82) 98),Z4049,Z795⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z3023 63),(R Z4136 u112 112),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u63 Z1557 63),Z3635,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z530,(R u98 Z2163 98),Z3982,Z530⟩,⟨Z917,(R Z2696 u84 84),Z4066,Z917⟩,⟨(R Z1363 u155 155),(R u63 Z3125 63),Z4154,(R Z1363 u155 155)⟩,⟨Z1646,Z3902,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1742 98),Z3927,(R u1 Z101 1)⟩,⟨(R u109 Z651 109),(R u111 (R u109 Z2306 109) 111),Z4012,(R u109 Z651 109)⟩,⟨(R Z1072 u86 86),(R u63 Z2821 63),Z4094,(R Z1072 u86 86)⟩,⟨Z1456,(R u63 Z3241 63),Z1456,Z1456⟩⟩,⟨⟨Z288,(R u98 Z1937 98),(R Z3949 u103 103),Z288⟩,⟨Z778,(R (R Z2456 u47 47) u176 176),Z4034,Z778⟩,⟨Z1182,(R (R Z2959 u123 123) u125 125),(R Z4112 u103 103),Z1182⟩,⟨Z1503,Z3327,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z440 65),Z2056,(R Z3967 u79 79),(R u65 Z440 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2616 u179 179),(R Z4053 u103 103),(R (R Z827 u79 79) u112 112)⟩,⟨Z1247,(R u63 Z3030 63),(R Z4140 u112 112),Z1247⟩,⟨(R u63 Z1566 63),Z3706,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z2193 u47 47) u171 171),Z3988,(R (R Z560 u79 79) u107 107)⟩,⟨Z940,Z2736,Z4073,Z940⟩,⟨Z1369,(R u63 Z3137 63),Z4158,Z1369⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z3906 u103 103),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1763,Z3935,(R u65 Z128 65)⟩,⟨(R u109 Z663 109),(R (R u109 Z2327 109) u125 125),Z4016,(R u109 Z663 109)⟩,⟨Z1139,Z2874,Z4099,Z1139⟩,⟨(R Z1471 u157 157),(R u63 Z3266 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z309,Z1965,Z3954,Z309⟩,⟨Z782,Z2499,(R Z4039 u107 107),Z782⟩,⟨Z1191,Z2965,(R Z4118 u107 107),Z1191⟩,⟨Z1529,Z3495,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z449 65),(R u109 Z2096 109),(R (R Z3972 u79 79) u112 112),(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2642 u119 119) u123 123),Z4058,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1274,(R u63 Z3037 63),Z4145,Z1274⟩,⟨(R u63 Z1572 63),Z3866,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z612,Z2224,(R Z3993 u103 103),Z612⟩,⟨Z963,Z2753,Z4078,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),Z3221,Z4162,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3911,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
