import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1482915) (lf 14832738507) (lf 8389615723)) (node (lf 9731956875) (lf 7449436199) (lf 16443416725) (lf 3342697)) (node (lf 118207768879251) (lf 252231819058266134) (lf 123709823778976) (lf 105563719991326)) (node (lf 18144022454287) (lf 1532063) (lf 925807) (lf 123158187999296))) (node (node (lf 10134560903) (lf 7046897705) (lf 13960298638) (lf 1056863)) (node (lf 6493974569610265067656) (lf 62126769446929) (lf 118211594469526) (lf 117657408552976)) (node (lf 84122774184073) (lf 66524816023577) (lf 61029808136231) (lf 12885426211)) (node (lf 53328528793629) (lf 12953460897) (lf 4501537042520553046098) (lf 1015875))) (node (node (lf 900812294652502150) (lf 3959775243) (lf 132506252353741) (lf 8657969217)) (node (lf 14161191059) (lf 63225878470707) (lf 4501428942383386017818) (lf 105563317338136)) (node (lf 32437673615379) (lf 67623924949019) (lf 132506789404841) (lf 16643981347)) (node (lf 53330676293649) (lf 127008023060679) (lf 68727597867061) (lf 16643981402))) (node (node (lf 7453250302387237781643) (lf 12684992683) (lf 133055269994707) (lf 3244337)) (node (lf 954862087250813074) (lf 7852236853) (lf 6510338139) (lf 102265050841116)) (node (lf 837756402512576650) (lf 68723570860077) (lf 129758144512202) (lf 1015862)) (node (lf 123708011454617) (lf 15638077641) (lf 7986798679) (lf 131956831289446)))) (node (node (node (lf 1204363) (lf 98967590600866) (lf 15906513101) (lf 8255332443)) (node (lf 10671480971) (lf 60476361097230) (lf 65426915254295) (lf 3252619)) (node (lf 118208171532435) (lf 531454995955236886) (lf 63229100089443) (lf 123155906297886)) (node (lf 423355959239426062) (lf 35738222010401) (lf 1974385) (lf 131954281152576))) (node (node (lf 11208351879) (lf 15637749927) (lf 62128917192781) (lf 974959)) (node (lf 7674638256168252850312) (lf 132503030833297) (lf 53332287348761) (lf 126453501706256)) (node (lf 101715094446217) (lf 136901614280857) (lf 4353927053985891008550) (lf 737315)) (node (lf 35736342749201) (lf 680003) (lf 134706483716307) (lf 126458199326806))) (node (node (lf 5033287691) (lf 102815948431499) (lf 123709085524113) (lf 3195139)) (node (lf 12013756563) (lf 133603213615283) (lf 68725987057755) (lf 123155503644696)) (node (lf 50031738740763) (lf 549472143847800858) (lf 136905372803241) (lf 12482723894)) (node (lf 88521357598865) (lf 15503777927) (lf 134706483601589) (lf 128657893703776))) (node (node (lf 95118293049483) (lf 11879686285) (lf 1744981) (lf 3350935)) (node (lf 17044108140551) (lf 12148170901) (lf 6376087583) (lf 10469720092)) (node (lf 86322065875085) (lf 68723839311901) (lf 129207784521898) (lf 12482986042)) (node (lf 8265006124671624773776) (lf 1663051) (lf 66528440164409) (lf 131957099724906)))) (node (node (node (lf 1105927) (lf 6912663591) (lf 15906480269) (lf 8255135803)) (node (lf 2951695242168969052172) (lf 4362477613) (lf 4353854988144777674774) (lf 85771570872336)) (node (lf 963853893275631750) (lf 35737953558569) (lf 128658297348258) (lf 131951999451166)) (node (lf 10805829775) (lf 576496490458316832) (lf 132506789224625) (lf 14362001475))) (node (node (lf 13356032135) (lf 12416524425) (lf 16174948557) (lf 8658067577)) (node (lf 1812127763) (lf 132504104607889) (lf 53332287332377) (lf 136349106503696)) (node (lf 828750302635278484) (lf 136901614182553) (lf 127558852821158) (lf 15435874339)) (node (lf 35736342732825) (lf 1745097) (lf 134156727894226) (lf 136353804124246))) (node (node (lf 11476770955) (lf 837764100167843978) (lf 1728595) (lf 3178773)) (node (lf 1220629) (lf 1089973376486105250) (lf 68725987057741) (lf 131951596797976)) (node (lf 87421711769739) (lf 12550824091) (lf 1117020816129196200) (lf 737334)) (node (lf 88521223381137) (lf 5436416071) (lf 136355885252788) (lf 15033401440))) (node (node (lf 112711552966797) (lf 15906218125) (lf 6241853525) (lf 3162439)) (node (lf 30238650327059) (lf 16443187381) (lf 4722803383716721393696) (lf 131951865233436)) (node (lf 121506572181645) (lf 103916399665309) (lf 132507057873101) (lf 128655343566906)) (node (lf 811043) (lf 129206375243915) (lf 136905641238713) (lf 133057014022256)))) (node (node (node (lf 4764852231) (lf 126455045701766) (lf 14027382927) (lf 4722929499900524331068)) (node (lf 97317584773263) (lf 7583703081) (lf 118211594469526) (lf 9664118800)) (node (lf 31338296188951) (lf 66524279136281) (lf 860261) (lf 442403)) (node (lf 1318945) (lf 12953559217) (lf 132506722107568) (lf 15704342595))) (node (node (lf 92919001391241) (lf 1400875) (lf 14027399313) (lf 8658034801)) (node (lf 5570256915) (lf 1466419) (lf 51133398278171) (lf 10200834072)) (node (lf 1269787) (lf 1531963) (lf 66528037642343) (lf 16107044899)) (node (lf 53330676293661) (lf 12027736542807803314182) (lf 133605831098546) (lf 15435874394))) (node (node (lf 13624270987) (lf 4094009387) (lf 133605092925651) (lf 3326245)) (node (lf 117108257235091) (lf 1482805) (lf 123160135106764) (lf 86871887822876)) (node (lf 102815008776331) (lf 35738222026797) (lf 4501501009324950700074) (lf 15704342582)) (node (lf 123705863938193) (lf 5436416009) (lf 8121147447) (lf 16241279077))) (node (node (lf 2080514063) (lf 7449485355) (lf 16443416787) (lf 3342675)) (node (lf 47830836371463) (lf 65424767508519) (lf 123709890896033) (lf 10603487262)) (node (lf 8117414157133615939724) (lf 864795044787683500) (lf 130307833036972) (lf 12483264570)) (node (lf 1859747) (lf 5167996941) (lf 136905574121656) (lf 16241361010))))) (node (node (node (node (lf 1138823) (lf 1417385) (lf 15906480331) (lf 8389615707)) (node (lf 87420906365063) (lf 7449403407) (lf 1761367) (lf 3309933)) (node (lf 87421443301511) (lf 531455546046693414) (lf 15101198496) (lf 10603749406)) (node (lf 17044242358287) (lf 12886425758) (lf 7449960551) (lf 12885729344))) (node (node (lf 11208302727) (lf 11879653543) (lf 13960265870) (lf 1007735)) (node (lf 7674566190327676371080) (lf 91882494649641645356941328) (lf 53332287348821) (lf 9664413712)) (node (lf 101715094462613) (lf 94300641436780481642561560) (lf 4353927054535982596166) (lf 12886237248)) (node (lf 18144022437905) (lf 869298094524989600) (lf 4501537042520553046066) (lf 14362034262))) (node (node (lf 1138699) (lf 7181131819) (lf 123709085556881) (lf 8657838145)) (node (lf 10403111059) (lf 63225610002451) (lf 1810525) (lf 10201096216)) (node (lf 50029859659795) (lf 67623924883483) (lf 136904835915977) (lf 16644333688)) (node (lf 88521357631641) (lf 118210990497927) (lf 112434528969722038816768052) (lf 1015898))) (node (node (lf 1155085) (lf 11611234445) (lf 117661972979858) (lf 3162419)) (node (lf 954862087519248530) (lf 4279914871868140961812) (lf 6510338135) (lf 105563585773596)) (node (lf 1286173) (lf 68723570860061) (lf 129758144512170) (lf 105565599039546)) (node (lf 123708011454609) (lf 14027399305) (lf 7986798647) (lf 133056342933606)))) (node (node (node (lf 1335435) (lf 1368103) (lf 14027432077) (lf 8255332411)) (node (lf 10671480967) (lf 60476361064462) (lf 65426781003799) (lf 3187075)) (node (lf 118208171532423) (lf 1515577) (lf 106993846205060452603936802) (lf 10604027934)) (node (lf 423355409148067854) (lf 35738221944865) (lf 62129856716849) (lf 133053792796736))) (node (node (lf 13355835527) (lf 12416589993) (lf 62128917192777) (lf 974943)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 66526426882121) (lf 128652524994576)) (node (lf 101715631349897) (lf 106115288604825) (lf 128108608643271) (lf 1335386)) (node (lf 53328528793617) (lf 811075) (lf 134706483716275) (lf 128657222615126))) (node (node (lf 2885902347) (lf 129205167038635) (lf 132505178546321) (lf 3293443)) (node (lf 14161240211) (lf 133602810945683) (lf 53332555816989) (lf 10201374744)) (node (lf 50031738707987) (lf 549471593488007194) (lf 132506789159081) (lf 12885426230)) (node (lf 123705863954585) (lf 127008023044231) (lf 136905641074869) (lf 131956428636256))) (node (node (lf 112710479093899) (lf 15906250925) (lf 5973385299) (lf 3178821)) (node (lf 30238650343447) (lf 16443154611) (lf 6376054815) (lf 123155772080156)) (node (lf 103914386186389) (lf 106115557187765) (lf 1941613) (lf 123157785346106)) (node (lf 319523) (lf 12175328511995280900106) (lf 4722911483303528562744) (lf 133056611369066)))) (node (node (node (lf 1006706695) (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 4722929499901061333084)) (node (lf 79724190736521) (lf 7583703085) (lf 4353854987594686316566) (lf 86871082516496)) (node (lf 963857191877664902) (lf 35737953558553) (lf 133056343859362) (lf 133051511095326)) (node (lf 10671579287) (lf 576496490458251296) (lf 132506990739664) (lf 737347))) (node (node (lf 7305658333200028598407) (lf 15637881001) (lf 14027432081) (lf 8658067569)) (node (lf 3422740499) (lf 864788446778294416) (lf 66526963769417) (lf 9664692240)) (node (lf 828746454143238280) (lf 864792845361676440) (lf 127558852591782) (lf 15436374118)) (node (lf 53328528777241) (lf 1745101) (lf 134156727894194) (lf 14362312790))) (node (node (lf 13624254603) (lf 1053936882281627786) (lf 63228026200147) (lf 3178789)) (node (lf 10182981059645553156114) (lf 1089970077883973778) (lf 68725987057693) (lf 133051108442136)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1117024664621220008) (lf 15033172022)) (node (lf 106113677893785) (lf 5973286983) (lf 8121147507) (lf 15435874405))) (node (node (lf 918828891648401546) (lf 8707709976289488486540) (lf 7852466261) (lf 3211591)) (node (lf 47830836371475) (lf 16443220149) (lf 4722803383716721328160) (lf 133051376877596)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 132507057873069) (lf 131953878499386)) (node (lf 1368227) (lf 15772246155) (lf 16712106216) (lf 136355548954736)))) (node (node (node (lf 2617434119) (lf 1384489) (lf 13624729743) (lf 1056891)) (node (lf 97316510998665) (lf 4362477585) (lf 14430126230) (lf 102264245534736)) (node (lf 3246879176145877778452) (lf 66524816023605) (lf 893029) (lf 1335350)) (node (lf 18144022470681) (lf 12953559201) (lf 1085497268139327664) (lf 16107044931))) (node (node (lf 110511187435657) (lf 3959791659) (lf 16175079633) (lf 8658034785)) (node (lf 10134659219) (lf 32439284441139) (lf 4501428942933745877066) (lf 10939990040)) (node (lf 32437673631771) (lf 33539064487979) (lf 108807751488355205353373736) (lf 16107462768)) (node (lf 35736342700049) (lf 14430052551) (lf 2007157) (lf 15704342618))) (node (node (lf 11476885643) (lf 4094042157) (lf 118211795902611) (lf 3162407)) (node (lf 99516339658901) (lf 3825639475) (lf 1008927826794610844) (lf 10469269532)) (node (lf 837756402579759250) (lf 35738222026781) (lf 4501501008774590709802) (lf 16107044918)) (node (lf 123708011454621) (lf 14027399367) (lf 7986896999) (lf 16643981413))) (node (node (lf 2080497675) (lf 3288653839) (lf 14295916693) (lf 3318163)) (node (lf 47832447049751) (lf 65424767508503) (lf 15101296848) (lf 10940039198)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 131957301805228) (lf 12885450816)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 16712007864) (lf 16644014200))))) (node (node (node (node (lf 1204359) (lf 1482921) (lf 13758980237) (lf 8389615675)) (node (lf 9731956871) (lf 26391097950222) (lf 48934106587207) (lf 3309941)) (node (lf 118208171548823) (lf 531455546046693398) (lf 123709823778976) (lf 117658348077086)) (node (lf 423355959239458838) (lf 1581121) (lf 909419) (lf 126456722931776))) (node (node (lf 13355786375) (lf 12416524455) (lf 13557612686) (lf 1007727)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 53332287348809) (lf 123154966773776)) (node (lf 101715631349911) (lf 106115288703129) (lf 4353927054535982596134) (lf 14362001443)) (node (lf 35736342749209) (lf 581699) (lf 4501537042520552914994) (lf 123159664394326))) (node (node (lf 1812062219) (lf 7181000715) (lf 132505178579089) (lf 3162371)) (node (lf 12013723795) (lf 92487031319405306755432466) (lf 53332555817045) (lf 117657945423896)) (node (lf 32437673615371) (lf 549472143847866410) (lf 136904835915945) (lf 1015843)) (node (lf 88521357631633) (lf 15503909063) (lf 136905641320661) (lf 15033213024))) (node (node (lf 86321394720907) (lf 15906218155) (lf 133055135768722) (lf 3309875)) (node (lf 1237015) (lf 12416622771) (lf 6510338079) (lf 10469531676)) (node (lf 3394471143134332141588) (lf 68723839311925) (lf 1062978719843958954) (lf 12482797626)) (node (lf 7084274890716363292816) (lf 15638012041) (lf 7986667575) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 3691323431) (lf 15906611405) (lf 8255266907)) (node (lf 711647915559436422) (lf 60475958411278) (lf 4353854988144777773126) (lf 3219847)) (node (lf 711652314142883974) (lf 35737953558581) (lf 106994141370980030466244642) (lf 126454441230366)) (node (lf 88521357582479) (lf 35737953509409) (lf 132507057856721) (lf 136352327729216))) (node (node (lf 11208417415) (lf 11879653513) (lf 62128917192721) (lf 909407)) (node (lf 1204243) (lf 132504104607913) (lf 66526426882073) (lf 131951059927056)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 128108608643239) (lf 15033172003)) (node (lf 53330676293663) (lf 11953940565911115726914) (lf 134706483585203) (lf 131955757547606))) (node (node (lf 9597722763) (lf 129204227498123) (lf 132506252353681) (lf 3326211)) (node (lf 14161436819) (lf 133603213598867) (lf 68725718605901) (lf 126454038577176)) (node (lf 50031738707979) (lf 103916399648939) (lf 136904835670185) (lf 548918)) (node (lf 123705863954577) (lf 1035945575462789254) (lf 136355885498580) (lf 133055940280416))) (node (node (lf 95118293082253) (lf 12684992653) (lf 6241820755) (lf 3293509)) (node (lf 47830836387863) (lf 12685090997) (lf 1843297) (lf 126454307012636)) (node (lf 103914386186381) (lf 106115557187757) (lf 68727060930667) (lf 12483076154)) (node (lf 352291) (lf 15772262603) (lf 4722911483303528431672) (lf 136355146301546)))) (node (node (node (lf 1543626759) (lf 127004935774343) (lf 14027415751) (lf 4722929499901061333052)) (node (lf 97316511015053) (lf 4362477609) (lf 118211661586583) (lf 9663963152)) (node (lf 963857191810515078) (lf 66524816023607) (lf 133056612294818) (lf 136350046027806)) (node (lf 10671546511) (lf 576496490189815840) (lf 132506990739632) (lf 15033172035))) (node (node (lf 84122371432583) (lf 15637749897) (lf 15101206729) (lf 8658067553)) (node (lf 5570224147) (lf 1080969475564863656) (lf 53332287234073) (lf 85772107743256)) (node (lf 828750302635278472) (lf 1116998273120764072) (lf 127008761233574) (lf 15704342563)) (node (lf 35736342732817) (lf 14228750536) (lf 134156727763122) (lf 15033172058))) (node (node (lf 10403045515) (lf 1417261) (lf 63228026216531) (lf 3227941)) (node (lf 86321931657363) (lf 8929061900174174208146) (lf 123709890928797) (lf 136349643374616)) (node (lf 102814874558603) (lf 1548349) (lf 1925227) (lf 827446)) (node (lf 123705863938201) (lf 7047028807) (lf 8121147495) (lf 15704342629))) (node (node (lf 1171471) (lf 3288686631) (lf 6241820693) (lf 3342663)) (node (lf 47832446984211) (lf 16443154581) (lf 4722803383716452892704) (lf 136349911810076)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 130307900154029) (lf 133053390143546)) (node (lf 1400995) (lf 128656552321162) (lf 136905574121656) (lf 16107143280)))) (node (node (node (lf 4764917767) (lf 3825541159) (lf 13960298694) (lf 1056887)) (node (lf 114910844559501) (lf 7583834161) (lf 118211594469526) (lf 105562780467216)) (node (lf 3246879176145877778440) (lf 35737953443865) (lf 958565) (lf 12482723875)) (node (lf 18144022470673) (lf 12953526449) (lf 1990771) (lf 16241279043))) (node (node (lf 756688309946753158) (lf 7181017131) (lf 15101206673) (lf 8658034753)) (node (lf 10403094675) (lf 63225610018867) (lf 4501428942933745877018) (lf 10200989720)) (node (lf 50029859676187) (lf 33539064422427) (lf 136905372803303) (lf 16241279011)) (node (lf 53328528744465) (lf 15503794375) (lf 68727597867123) (lf 16107044954))) (node (node (lf 13624369291) (lf 7315365933) (lf 133604958691475) (lf 3162411)) (node (lf 117108525703317) (lf 4094107701) (lf 121510263619740) (lf 10940022812)) (node (lf 837756402579759242) (lf 68723839311931) (lf 130307900334283) (lf 16241279030)) (node (lf 106113677861009) (lf 15638012103) (lf 7986896983) (lf 1015909))) (node (node (lf 2080497671) (lf 7449485351) (lf 16443482325) (lf 3162467)) (node (lf 47832446984199) (lf 65424633258023) (lf 123709823778976) (lf 10603642910)) (node (lf 8117414157133615890572) (lf 1581243) (lf 7584211051) (lf 117660629778496)) (node (lf 1384611) (lf 7315529805) (lf 136905574121656) (lf 1384611))))) (node (node (node (node (lf 1335431) (lf 1482925) (lf 14832771277) (lf 8255332459)) (node (lf 10671497359) (lf 60476361097254) (lf 48934106587159) (lf 3342709)) (node (lf 118207768879239) (lf 531455546046595094) (lf 1859683) (lf 10603937822)) (node (lf 423355959239458830) (lf 35738222010417) (lf 909415) (lf 128655746220096))) (node (node (lf 10134610055) (lf 11342766217) (lf 1712209) (lf 1007711)) (node (lf 7674638256168252850316) (lf 132504104607917) (lf 66526963769431) (lf 9664503824)) (node (lf 101715094462601) (lf 136902151184565) (lf 4353927054535982366758) (lf 14362632278)) (node (lf 53328528793625) (lf 614467) (lf 4501537041969656250418) (lf 14362124374))) (node (node (lf 2885804043) (lf 90068884532266470469812234) (lf 132506252353737) (lf 3187075)) (node (lf 14161207443) (lf 102816485367955) (lf 53332555817037) (lf 10201284632)) (node (lf 50029859659787) (lf 549472143847866394) (lf 136905372803273) (lf 1335420)) (node (lf 123705863954589) (lf 14430036103) (lf 136905641320629) (lf 126458870415456))) (node (node (lf 112709673787531) (lf 12685025453) (lf 133055269986450) (lf 3309881)) (node (lf 17044108140563) (lf 12685058227) (lf 6376087639) (lf 117658213859356)) (node (lf 3394471143134332141580) (lf 68723839311917) (lf 129758144315562) (lf 117660227125306)) (node (lf 8264866511433774596240) (lf 1044949476249747592) (lf 2039929) (lf 15436054630)))) (node (node (node (lf 89070240874630) (lf 3691307015) (lf 14832738445) (lf 8255266875)) (node (lf 1187857) (lf 1450033) (lf 4353854988144777773078) (lf 83572547584016)) (node (lf 963857191877664914) (lf 66524279136309) (lf 133606435250403) (lf 128653464518686)) (node (lf 10805829783) (lf 576496490458316848) (lf 132507057856689) (lf 12885917760))) (node (node (lf 13355901063) (lf 15637815465) (lf 15101206733) (lf 576527830432464990)) (node (lf 1812111379) (lf 132503030800529) (lf 66526963769429) (lf 133050571571216)) (node (lf 720660063086346376) (lf 136902151184537) (lf 127558852821190) (lf 15033720928)) (node (lf 18143888220177) (lf 1679561) (lf 133605898215603) (lf 133055269191766))) (node (node (lf 10403029131) (lf 129205167022219) (lf 8855446076609772716176) (lf 3350935)) (node (lf 7748434236364146507923) (lf 837768498751226002) (lf 68725718605853) (lf 128653061865496)) (node (lf 87421711769747) (lf 12550824107) (lf 1080992019110232232) (lf 14362001462)) (node (lf 123708011454623) (lf 1646665) (lf 134706416484532) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 15906349229) (lf 7852433491) (lf 3342661)) (node (lf 47832447000599) (lf 12416622741) (lf 4722803383716721393744) (lf 128653330300956)) (node (lf 103914386137229) (lf 106115557187741) (lf 110016382146554406048989228) (lf 126456320278586)) (node (lf 417827) (lf 13758980235) (lf 4722911483302723125304) (lf 15704490090)))) (node (node (node (lf 2617368583) (lf 92370185240710) (lf 14027415695) (lf 4722929499901061201980)) (node (lf 97316511015049) (lf 3288670225) (lf 14430126278) (lf 10939924496)) (node (lf 1253401) (lf 66524279136297) (lf 827491) (lf 10604216350)) (node (lf 720663361889681550) (lf 12953559225) (lf 132506990543024) (lf 15435874371))) (node (node (lf 110511187370119) (lf 8560118009301034123400) (lf 16174948553) (lf 8658067521)) (node (lf 3422773267) (lf 1080961228892078224) (lf 66526963769369) (lf 86871619387416)) (node (lf 828750302635262088) (lf 1116994424494424216) (lf 1908841) (lf 15704809578)) (node (lf 53328528777233) (lf 1630279) (lf 1099011914909499570) (lf 827482))) (node (node (lf 11476787339) (lf 3288703019) (lf 102157552558725185994768402) (lf 3309861)) (node (lf 99516071190675) (lf 1089973376418857106) (lf 123709890863261) (lf 10201563160)) (node (lf 102815008776339) (lf 35738222026805) (lf 61030211084363) (lf 15435874358)) (node (lf 106113677893777) (lf 5973352521) (lf 8121147479) (lf 16107044965))) (node (node (lf 17043571204103) (lf 3288686607) (lf 14832804051) (lf 3342667)) (node (lf 30238650327047) (lf 9002857885867424759956) (lf 4722803382616941264928) (lf 10469998620)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 132507057627309) (lf 136351925076026)) (node (lf 1466531) (lf 5436448843) (lf 16712106168) (lf 136355683172466)))) (node (node (node (lf 9597689991) (lf 3825606697) (lf 114362766901390) (lf 1056879)) (node (lf 114910844559497) (lf 7583703057) (lf 14430027926) (lf 9664225296)) (node (lf 88520954929301) (lf 66524816023593) (lf 1892455) (lf 12483584058)) (node (lf 35736342749213) (lf 12953526433) (lf 64329148424243) (lf 16643981379))) (node (node (lf 900812294115631238) (lf 58827831877675) (lf 16174948497) (lf 8657969249)) (node (lf 12013707411) (lf 32439284424723) (lf 4501428942933745811482) (lf 102264782405656)) (node (lf 50031738724379) (lf 32439015923739) (lf 132506789404873) (lf 16241680498)) (node (lf 53330676293657) (lf 13490512007) (lf 68727597867093) (lf 16241279066))) (node (node (lf 13624500363) (lf 11879686315) (lf 133605092909203) (lf 3309867)) (node (lf 117110136348821) (lf 7852204085) (lf 1008927826794610844) (lf 10469425180)) (node (lf 837755303000948874) (lf 68723570860085) (lf 130307900137643) (lf 16643981366)) (node (lf 123705863905425) (lf 13490512009) (lf 7986896951) (lf 128658296356966))) (node (node (lf 87420906365067) (lf 7449485327) (lf 14832803989) (lf 3342691)) (node (lf 87421443301523) (lf 65424633159703) (lf 15101296800) (lf 102265185058846)) (node (lf 1302559) (lf 1581215) (lf 7584211047) (lf 12885639232)) (node (lf 1417379) (lf 14027432139) (lf 8389615731) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a723fec29f0d49 0x148a3ffc29f053a 0x16043f048018baa 0x1e414448038b0e) (w 0x201e14d8394900b 0x1f3a404c2110a51 0x612405c7c70a72 0x15c046480d8292)) (q (w 0x20462198420901f 0x17aa409c2a10729 0x5243b54815862a 0x2066287852e902f) (w 0x206e3dc81490edd 0x20763f0842d0d51 0x154a40fc3150605 0x9c21148218452))) (q (q (w 0x10cc21c83b49047 0x209e1f783b4904b 0xe52414c211050d 0xd6c378482b853a) (w 0x20be21c8422905b 0x1da2418c107093d 0x1ea2419c60d0c1e 0x1f8241ac5d50bae)) (q (w 0x1e8a41bc57d0b06 0x1ec241cc4e109c6 0x20d641a87e50bc2 0x20e43d284e70f69) (w 0x20ee0a481869073 0x20f62eb85e50ebd 0x20f43d885d90e9d 0x17542ec8756907b)))) (q (q (q (w 0x1d7c2f187e4907f 0x1394383483f907e 0x13a4384484189c2 0xa22421c8410f6a) (w 0x6a435248458486 0xb340074847835a 0x1a2c331484983ee 0x212e1ae838e8cc7)) (q (w 0x127a426c2f10ba1 0x14e4293484f87b6 0x214e075818890a3 0xb941674855834e) (w 0x21661ae839090af 0x3a42dc43b0a05 0x111c281485d8e4e 0x2186273870690bf))) (q (q (w 0x218e3b486030ef1 0x3a432c6370fa1 0x1d1c007472b8e56 0x1c8e391800e90cf) (w 0x3a397c72f001d 0x53c0a8871f8e3e 0x21ae1e2841c90d3 0x1cba436c0890e55)) (q (w 0x240ad486f8112 0x10bc1da415b82ba 0x1f4427087c282bb 0x21ce15c834690e3) (w 0x1d2a43ac0c30229 0x21e63be88778bca 0x21ee37e85e50e09 0x1ec238dc71b001d))))) (q (q (q (q (w 0x21f63be874f062a 0x1d7a43fc5e50ec1 0x22063a9874f094e 0x1f3a441c5810515) (w 0x22163a98781062a 0x822443c5ff0c2d 0x19ac1d647278e4e 0x1d1e3a382089113)) (q (w 0x222e38285d70e29 0x223637e85d90e29 0x193e0fd864f0cb1 0x1e3232cc0890e45) (w 0x1f3a447c74b0bb2 0x158a448c7530bb2 0x138c27948938a1e 0x225e3188716912b))) (q (q (w 0x226631b86310f19 0x226e3f3853d0fe9 0x12f244ec3bb0845 0x14f43d4489f88aa) (w 0x18c43e748a18f5a 0x18ec3af48a38c6a 0x18cc36848a58ea6 0x16404648a78dae)) (q (w 0xed2454c423083a 0x22ae280841d0802 0x20cc3b886110f75 0x22ae21788aa9067) (w 0x1e8a430c8610e09 0x218643084eb09d2 0x22b6388857d0e1d 0x22be1ae835b0ded)))) (q (q (q (w 0x1f02458c5ff0c5d 0x1c3a459c71509d2 0x4f43da48b58a12 0x116c24d48b78dd6) (w 0x88c11485989173 0x16541f085509177 0x15fc3f448bd8b2e 0x16143f448bf8b06)) (q (w 0x16143e448c18b02 0x1f4426787b49187 0x9bc2b348c58dd6 0x10242bd48c784c2) (w 0x232e1e484229193 0xd22466c3690721 0x23461b188cf8486 0xcde1018207066d))) (q (q (w 0xa32469c621100d 0xd1a46ac21100f2 0x15c05048d78582 0x10242bc48d980a2) (w 0x23762cc859511b7 0x237e10182070669 0x1a8a470c22b0565 0x13843bf808711a6)) (q (w 0x1d4410887b891a7 0x239625b85ec91c7 0x168a473c56d0c25 0x8cc1f348e98582) (w 0x23b6213842291d7 0xc22477c3630c31 0x23ce10888f18582 0x194c47ac68b0c89)))))) (q (q (q (q (q (w 0x91447bc1fb0002 0x14dc2f5423d847a 0x23e62de8714848b 0x23ee3f683150f0d) (w 0xe4a47cc8f90e2d 0x191400048fd86d2 0xf6c1e646458c8e 0x13de25b84f68c8f)) (q (w 0x1862472c31911c9 0xbc21148ff8ada 0x240e2dd86149203 0xd12482c5bd0b49) (w 0xc6418349078582 0x242e18983069213 0x191e21286470841 0xe4a486c87d0721))) (q (q (w 0x82c183490f851e 0x244e14783949223 0x245618983150da9 0xc1a48bc2430eed) (w 0xc642f649198422 0x247621b83b49237 0x184a48fc2110519 0x7e428949218986)) (q (w 0x16c02e85688a27 0x15c02c85689247 0x249e108828a924b 0xc541ca4929853e) (w 0x24b61ad83909257 0xb04181492f8c42 0x24ce18a87009263 0x1f3449ac2c10b4d)))) (q (q (q (w 0x24e60758304926f 0xb04182493b8632 0x24fe3168528927b 0x108a4a0c2ab0141) (w 0xd541c94943886e 0x21bc270886c928b 0x13843b5486d8116 0x13843dc49478ed2)) (q (w 0x10ec27d49498f8e 0x253631088129297 0x253e14e829b0d59 0x1e324a8c1910a05) (w 0xd8c3c749538632 0xef421149558692 0x25661dd849e92af 0x11dc27d8415093d))) (q (q (w 0x256e4ac849b076a 0x5724aec3c50849 0x154210415d886a 0x25861dd83b492bf) (w 0x10724b1c3630dc5 0x22c32c49658776 0x255631389548cb3 0x164c2cb822f0aa1)) (q (w 0x1d8c09c895492cf 0x256c3c049698dc6 0x1dfc27384e10efa 0x90c4b4496b87da) (w 0x25a63b1896b0f0e 0x1e0438081c70a01 0x1384274840107fe 0x25ac02e877f07ea))))) (q (q (q (q (w 0x13a41c0870092d7 0x25a64b589690efe 0x25524b5c62b1211 0xfb409f87870486) (w 0x71c4ad87630dc6 0x1e0438081970702 0x139c27084e90efa 0x22aa4aac9690efe)) (q (w 0x106c1d783b30322 0x256c4aa84e90e02 0x22ae3bf84e70efa 0x25563c084e10efd) (w 0x15ac30948ab9156 0x25b62b4878692d3 0x116c4b7c15d0839 0x13843c084250cb2))) (q (q (w 0x1c0445584e70efa 0x1df4250877f09d2 0xed24b8c77f09ce 0x25d6427897388ee) (w 0x25de3be84e70efd 0x17cc2fd82f10b9d 0x25ee065849a92f3 0x13a438089510841)) (q (w 0x25b24bec8ab0efe 0x84414382390486 0xe043b187ff0e96 0x126c3c284590a26) (w 0x574455862d078a 0x10ec3c4843d12e2 0x1dfa455c97712fa 0x2554455870109d2)))) (q (q (q (w 0x255610885249157 0x140a4b6c2c10b49 0x13fa4b8c8ab031e 0x25c4380497d831e) (w 0x1dfc270878109d2 0xc2c29b85fa92e3 0x18b431583070a4e 0x25ae108896a92ff)) (q (w 0x153a4c0c2e50665 0x260e2f985f70466 0x125c4c2c47712f9 0x57445584e90e02) (w 0x1dfc270878112e2 0x18b4315852692e3 0x22ac072897e930f 0x25ac3c6497f8422))) (q (q (w 0x1b0445580e512fe 0x25c41db83c50f0a 0x13a438081050e96 0x22ae4bb88ab0efe) (w 0x15842b482651191 0x25c621d841c92d7 0x19aa35dc6bb001d 0x19ae1d6800111ea)) (q (w 0x23d615d82bf11ed 0x17424bbc53912a9 0x11dc27f497f85e6 0x7f400749898936) (w 0x262e22383b483fb 0x13fa4c6c3e10769 0xa2a4c7c503080e 0x8441844991853e))))))) (q (q (q (q (q (q (w 0x1d9c27387689327 0x265e3108394932b 0x266636284e70d8d 0x1ef24cdc4cf0c31) (w 0x1e3a4cec7ad09ce 0x10924cfc6350c86 0x2686044819700ba 0xe4a4d1c47d0b61)) (q (w 0x8cc2fb49a586b6 0x1e434c49a78be6 0x23962ec88e49353 0x26ae27580ed0309) (w 0x26b627086350c5d 0x14ca4d7c611113d 0x16c24d8c3e107b6 0x4ec4d549b38a1e))) (q (q (w 0x233631b88cc936b 0x15e24dbc63d0721 0xab42ca49b9881a 0x941ef80409377) (w 0x16624dfc231137b 0x122427849c18a7a 0x52425f44898c3a 0x1106220898a9387)) (q (w 0x16642c9826b1371 0x271609d81849317 0x271e347819d0d69 0x2ac053801f0081) (w 0x1061e284a0803f 0x128630184c9097d 0xfa4afc05d12bd 0x19a433b49c98462)))) (q (q (q (w 0xfae00083eb0c9a 0x108a33bc5d50c5d 0x3bc24849cb810e 0x273e07d8490939b) (w 0x6124d5c1a71355 0x150429849d181f6 0x275625b84f093a7 0x148a4ebc4c909e1)) (q (w 0x132430949d98a6e 0x19be33783ac93b7 0x4b24eec6050c5d 0x8544e949df806a) (w 0x20024f0c2090af6 0x109c27948018a72 0x2796301862e93c7 0xd1a4f3c24f1091))) (q (q (w 0x4fc1a349e986c6 0xbc24d49eb86c6 0xac20e49ed892e 0xb942fb49ef8842) (w 0x246e256891a93e3 0x18ba4f9c5bb0c25 0x27bc1e649f58c66 0x103427d49f7883a)) (q (w 0x12f24fcc3b50812 0x138425d49fb8292 0x27fe274862e93fb 0x151429882250bf5) (w 0x14bc41085349403 0x280e29e85f29043 0xf2429a80290845 0x180c26489fc940b))))) (q (q (q (q (w 0x281e075818493fb 0x27da504c0350145 0x19b41d64a0b87da 0x19b630189fe875b) (w 0x16c42dc82eb0ba1 0x2836218896693ff 0x13ca4f8c9f10b69 0x17144c14a0f8992)) (q (w 0x284e07d83049423 0x270a4ecc9d90be5 0x4fc25f49c38c22 0x130c2794a158c22) (w 0x286615c8344942f 0xd361a6826104a1 0x286e20083ff09f5 0x164a50ec3c5092d))) (q (q (w 0xc4c1ca4a1f8a7a 0x14460fc85109443 0x85a16ac1f705a9 0x7cc10c421783e6) (w 0x14560fc85148433 0x942169c1f705a5 0x7d4129425183ea 0xb5e0fb82d684a7)) (q (w 0xb3a168c1f705a1 0x7dc42b42cf83ee 0x21b6436884290af 0xd324bfc47d12fd) (w 0x7b4123434d83ee 0x14ee28c853a848f 0xb122e1c51d0b85 0x146c2b742c583de)))) (q (q (q (w 0x115e1d484568adf 0xee2109c1eb0425 0x7c428543b9874a 0x14360f8850c8a17) (w 0x22e242ac4e510a9 0x18ec47248b98202 0x288e274880c91cb 0x1222250c4e10941)) (q (w 0x178c49f448989c6 0x234630288d0927f 0xfaa4d6c6031359 0x234c42043eb874e) (w 0x8f60f6823c9083 0x275a469c6030975 0x13940c249d789c2 0x148e2bf8522944b))) (q (q (w 0x273a513c4e10979 0x18dc45849cf8bca 0x273625489cc9163 0x2782514c5e50c5d) (w 0x192c00049e1800e 0x193632680008c97 0x7ea000c6490001 0x19540fd46498ca6)) (q (w 0x7ee32b81fa8ca7 0x19c232ac68b0cf9 0x1a2c32d46578d16 0x1976345865c8cb7) (w 0x194a000c68d0001 0x19ec32546538d12 0xeb633d83ac8c97 0x3a326c6690c99)))))) (q (q (q (q (q (w 0x80400741f383e6 0x7e60fc800e8403 0x3a0fac1f5001d 0x7fc00741f783ee) (w 0x19a637d800e83ff 0x3a338c733001d 0x1cec007467b8e7e 0x1a2636e800e8cfb)) (q (w 0x3a345c743001d 0x1a5c007468d8e6e 0x1e0038208801f 0x822005c00b0411) (w 0xeac285400d801a 0x142e1d5850c8413 0x142a104c5170411 0x18dc425450b8a2e))) (q (q (w 0x1a5e2ec881e8a1b 0x270a36ec4eb13a1 0x18d44eb46fb89d2 0x1cde27589ce8e67) (w 0x19b239dc4e7135d 0x17944e6466d8c6a 0x80c2a885988e7f 0x259c3a1c57904d6)) (q (w 0x2c00381f6903f 0x26be20084209097 0x270e23180cd0b65 0xe4a4e6c40d0b2d) (w 0x5241a349cf86ba 0x1996325866493a3 0x1b724ebc0ef091d 0x11dc4d14a2b827a)))) (q (q (q (w 0x16cc23c85b89347 0x28be02c83f4945b 0x15e2518c423083a 0x28ce2c9859904d6) (w 0x234a51ac2e7059d 0xd9c3274a37899e 0x266e1b1899a9473 0x287251dc5c51405)) (q (w 0x15c1294a3d88b2 0x29064898596947f 0xae4521c4510b69 0x291e2ec862e948b) (w 0x262a524c075030d 0x243c2cc4a4b8a7a 0x3ec0c4490f8a7a 0x293e307862e949b))) (q (q (w 0x259a44fc609113d 0x141c2d04a5192d2 0x295609f84bc94a7 0x133c52bc3690c2d) (w 0x15ea52cc5bd0c12 0x29762b48a5b84ca 0x1a0a52fc5bb0b41 0x9742b7c56f075a)) (q (w 0x1a0e303862e84bb 0x18ba530c30b0729 0xc844a64a638c16 0x26de1ae89b694cb) (w 0xee22d0c4550b41 0x17da33ac64d0cea 0x176c3174a6794c2 0x29ae228849a94d3))))) (q (q (q (q (w 0x29b609e84cf0979 0x382537c6090975 0x3860be8179017a 0x126a538c20b0a61) (w 0x141c2d34a73820a 0x29de11a813494eb 0x127c24b80c708c9 0x14ba53dc3c114f3)) (q (w 0xf042974a7d8a7e 0xf061e0849e94ff 0x2a061ee83db0b25 0x2a0e2cb83e10b29) (w 0x126a542c105093d 0x143c4ff4a8788b2 0x2a2e28785609513 0x28a546c3750015))) (q (q (w 0xac41d14a8f880a 0x2a4e01682169523 0xb3a473c5bd11cd 0xf742984a9585d6) (w 0xf2c24f4a978a6a 0x2a6e06a80ce9533 0x29ea54ec44109f5 0x14fc5194a7b8762)) (q (w 0x3945354a9f875e 0x2a8e4a783949543 0x2a961d8854712f1 0xe4244ac4271129) (w 0x103452d4aa78616 0x243a52dc5610ad2 0x42c54c490f93c6 0x2aa6085849e93c7)))) (q (q (q (w 0x14c42978031042d 0x1582555ca010063 0x151c1da4aad8ae2 0x2ac62a1852e955f) (w 0x25e253fc54314fd 0x14f45018ab388fa 0x2ade2b88592956b 0x17da55cc13b0691)) (q (w 0xcbc2fd4abb8b9e 0x2afe29e8aaa957b 0x2b061d883e112f1 0x173a561c53d12f1) (w 0xe409a4ac585e6 0x153c10285ce958f 0x110455b4ac99306 0x2b2e2878aaa956f))) (q (q (w 0x1282566c35d121d 0x3945124acf8292 0x27ce2b689f295a3 0x2b4e2e382c90b69) (w 0x29fa4e1c9c30b61 0x15c41da4a7f8a1e 0x2b5e1e2852e95ab 0xed256cc4550919)) (q (w 0x9941284adb87da 0x2b7e2e585f695bb 0x208e1e38823093d 0xed2570c0810849) (w 0x12a44eb4ae388f2 0x123400e83b893af 0xeec53c401d891e 0x15c2104ae58762)))))))) (q (q (q (q (q (q (q (w 0x2ba61f9856915cf 0x33a556c3ed1559 0x16f444340d981b2 0x2bae22e83b4910f) (w 0x11cc1d686850b85 0xf7420e42e185c2 0x11ce1f98420875b 0x1164342c5c50b61)) (q (w 0x1864170861295db 0x20461f6881085c3 0x1072577c4030b25 0x10c448e4af187da) (w 0x28742d48ad6923b 0x151c5194af39406 0x259257ac3b5086e 0x117c24d4965886e))) (q (q (w 0x2b2e29e8aca95ef 0x215a505c3af1415 0x8ac2cc4af9818a 0x2bf628889a295f7) (w 0xf144358a2f0845 0x2bfe07d8a22945f 0x28ca3a1c4030e85 0x1d0c4b34aef95de)) (q (w 0x2c062a089ba8e87 0x2872581c40112e5 0x2c161e2849f018e 0x102583c2230a65) (w 0x2a4a584c0cb0186 0x14d4297849f0452 0xcc42fd4b0b878a 0xef45584b0d8a8a)))) (q (q (q (w 0x2c3e20483b49563 0x123a588c3bf0845 0x24c0974b1388aa 0x2c5e0a78196962b) (w 0x2c661dd845f092d 0x5ca58dc15d09f5 0x208c4544b1d86ea 0x16745524b1f8776)) (q (w 0x2c8e1dd84969643 0xed2592c6630589 0xe7c2fd4b2788fa 0x2cae22a8a6e9653) (w 0x1492596c32d0bf5 0x10140394b2f8a0e 0x2cce28788209663 0x2cd601680c703e5))) (q (q (w 0x1d6259bc3c7093d 0xf1441f4b398c1a 0x53c38d4b3b907a 0x2cfe2b38758967b) (w 0x1d7a5a0c5b50eb9 0x143c2b44b438642 0x109421983f4968b 0x2cf60a88b3c968f)) (q (w 0x2d062dd85bd1681 0x2d2625484e309e9 0x23fa5a5c2a10725 0xa741c948ff8c02) (w 0x5040a2864c969b 0xc6c1b28390969f 0xa4414a864896a3 0x50c0a3864a96a7))))) (q (q (q (q (w 0x135c26a83b496ab 0x7ea5acc4fb16af 0x298a5adc291052a 0x8d42fd4a638bb6) (w 0x1c6a5aec9bd137e 0x2d7e003800d0016 0xd225b0ca230e91 0x15c42cb4b6386aa)) (q (w 0x2d9e1ff83f496cb 0x26f25b4c43d0a01 0x2dae05180a7045a 0x2db61bb837516bd) (w 0x2f60bc80bd02f9 0x2ac11a83e5003d 0x214040871a96df 0x2a2c2878a5c96e3))) (q (q (w 0xb242e385b294bb 0x2c4e2ee8b1296e7 0x5d40bb826d00e5 0x2dde09f88d096eb) (w 0x2de6061895f0e35 0x2dee192832b16bd 0x2df609e84e9030d 0x1b625bfc3bd0769)) (q (w 0x2342104b81836e 0x2e1612185589707 0x2e1e1e380850845 0x17ca5c4c5070ab5) (w 0x2b244bc4ab39566 0x2b262048ae892f3 0x127a52fca5f0be5 0x14d25c5c497166a)))) (q (q (q (w 0x90c2ad49119222 0x2e3e316828a971b 0x18845c8c3130721 0xc4c1824b9386b6) (w 0x2e5e085872e972b 0x16c25ccc0c503ed 0x108a5cdc5b9152a 0xd6c5c84b6796ce)) (q (w 0x96612c88f69723 0x1caa5cac62b1729 0x85a5cec10b0212 0x2e7e29785350452) (w 0x20e45d0c3c5093d 0xfcc5c687ba9747 0x2e7c212850707d2 0x2e8c0858b9d032a))) (q (q (w 0x18b41e283810ed2 0x2e3641c88430c4e 0xa6c3de843f0d45 0x6fc5104ba3853a) (w 0x108c5d18a850d8e 0x2a140ca849e950b 0x1d441bf88ab0c42 0x154411a80a8950b)) (q (w 0x1caa5d2c5990d46 0x14c5ae83b51172 0x165c05380a90806 0x2e8c3de86a30842) (w 0x265c147829d0536 0xeec1e388ab1082 0x2e9e0a8819696bb 0xbd4436872b01c6)))))) (q (q (q (q (q (w 0x29cc09884790182 0xc4c2fb86c7020a 0xdfc45587510616 0x20e43da8a85078e) (w 0x5443954ba99086 0x41453981970196 0x1a8c36386e9010e 0x2eae0e081bf0372)) (q (w 0xa6c5d18ba50f79 0x21044cb828f053a 0x21061dd88ab16ba 0x210418a8ba90f81) (w 0x22ac54283c71756 0x20e4421837f0ea2 0x1b1a420cb8d0f6a 0xdfc4214a85837e))) (q (q (w 0x2e360d88b9296bb 0x4c24d2c1b51349 0x1d45c74b9381aa 0x210c04386a50536) (w 0x21042708b5d1156 0x114422f8936971f 0xf145cf80410a0e 0x18ac5c782110f8e)) (q (w 0xe043b587530c4e 0x424002884109c2 0x65a49bc8391086 0x20e4084893712f6) (w 0x257c39749379086 0x1a945c7c43f170e 0x2e8e14e829b0f96 0x108c4af83c70e5d)))) (q (q (q (w 0x2ea623d8130974b 0xc2c18986c914e6 0x54437581b5132e 0x10c41da8b370e5e) (w 0x2e8c3a98b8f0d4a 0x2e944278b5d1156 0x24dc4368843032e 0x2e3e41c884109c2)) (q (w 0xed40da84330d49 0x260c1858479132e 0x261c40585370bf6 0x147c3e58211076e) (w 0x26840a886eb0936 0x213c5ae88ab1746 0x24dc4368197174a 0x2e3c42187531072))) (q (q (w 0x1f1a405c84109c2 0x1cbc4d0880b078a 0x138441c8843166e 0x2532405c9371082) (w 0x24644a4494d8376 0xc4c072862b078a 0x20e440581050d92 0x210c3a98b5d1156)) (q (w 0x1a924a4c84109c2 0xa7414d87cb087e 0x2e8e3158306971f 0x8443e38b89173d) (w 0xfcc3e482431746 0xc4c4a4842507d2 0x42c082872f0d92 0x24dc436880b01ca))))) (q (q (q (q (w 0x22ac1c087530ed6 0x20e442084e116ba 0x202e42186270c5a 0x17ea41cc08b1195) (w 0x2b742b0484187c2 0xf041da486d8ad2 0x1b1408486ba8783 0x25261e28534926f)) (q (w 0xe5256ec37f1155 0x8445d14b5d90fa 0x2e8e1e28b9e9713 0x17da5d2c5070a51) (w 0x197432449039206 0x2eae14e8a208cbb 0x2eb635284e10d45 0x2ebe36484e10d8d))) (q (q (w 0x2ec63a984e10ea1 0xdfc455835d10e1 0x21c64218381128e 0xc4c5d681c9175d) (w 0x18841c983910536 0xdfc455880b0332 0x202e5d888711086 0xed2421c3c50a65)) (q (w 0xf7424f487192b2 0x2eb61218344928f 0x2ebe014802b0a69 0x4425d8c41b10d9) (w 0x1f1a5d9c0030012 0xefc4a14bb58422 0x28cc1ee8422877f 0x14f42984943886e)))) (q (q (q (w 0x2ee626a815c976f 0x2ef627f8bbb8a06 0x40c3954bbf9016 0x10f42814bc181fe) (w 0x24225e2c80b1787 0xa6c1c9490981de 0x2f261ee83cc978f 0x66431088fd0f85)) (q (w 0x1a8c14d81c70dd2 0x73c45584e7039a 0x108247ec8611016 0x216c4054bcb87de) (w 0x26544d288aa979b 0x2184310838106fe 0x26745e286a3053e 0x265647e84e7179a))) (q (q (w 0x1ba24cec3150a19 0x139c47e8995177e 0x265618988cc91fb 0x15a25e2c5470b25) (w 0x27725e6c5630806 0x1ccc3bf4bcf8c66 0x2ed65da875297a3 0x18cc5e9c3691699)) (q (w 0x1c040d5869c97ab 0x17944eb4bd78f02 0x1c4409d86f093af 0x15cc2b14bd98ee6) (w 0x1d442f287a297b7 0x1d8451b86de97bb 0x218451bc3030ea2 0x188c2608bdc97bf))))))) (q (q (q (q (q (q (w 0xf2429a820b17be 0xfa415c83f303ee 0x20ac43c4bdf90c2 0x1bc251bca370c3a) (w 0x28dc3de8711027a 0x21841f482b917be 0x7dc1e485350416 0x8c097819907e6)) (q (w 0x7dc1e48535166a 0xd44199817b07e6 0x268c23d838106fa 0x11444c183b515da) (w 0x15a45e68bdb0616 0x92c2b1827104de 0x17dc172884b10ae 0x16cc2d880cd134e))) (q (q (w 0x28de32087f486a3 0xccc09280ab163d 0xf941c0837d128e 0xd441d889c307c2) (w 0x92c2b1827104d6 0x17dc172884b10ae 0x16c406685f3134e 0xf842fc43518b66)) (q (w 0x2c003867a928f 0x2c003871e963f 0x11542d24bdf801a 0x2f8e23b846497c3) (w 0x34003800b0cd1 0xda426788fe97cb 0x2fa6267861297cf 0x21362d98a2d1099)))) (q (q (q (w 0x14c25f5c50f0a69 0x11dc2314bed8a1e 0xde01b812e97df 0x2fc626484cb0ded) (w 0xed25f9c4410b31 0x134c3e14bf588b6 0x1aba5f8cbf10dd2 0x13725fbc6b30b7a)) (q (w 0x5725fcc4ff131e 0x10b45074bfb8b8a 0x290e2dd8a42941f 0x2ff61d783b109b9) (w 0x13fa462cbf11189 0x141c2ac4bf197fa 0x2ffe2b6870e8ab3 0x300624d89ed0219))) (q (q (w 0x110e22184490769 0x1bf2601c5730acd 0x2143344c058bca 0x180c3834c078102) (w 0x268c27d4c098e2e 0x14bc1ed88ba9817 0x4ba2a5c54b0a62 0x78c2814c0d8076)) (q (w 0xec42208a9e981f 0x30463218394953f 0x1652609ca2d0769 0x184452a4c158a7a) (w 0x305e1be870094ab 0x169a60cc5df0df9 0x190c5104c1b88aa 0x307e22583b4983b))))) (q (q (q (q (w 0x1c1a610c53d0e19 0x244364c238992 0x171c612c9e7059e 0x309e28785b10b72) (w 0x143c2e38a0117c9 0x2a2c2878ac89853 0x19a41f98a5d07e6 0x30a42d98a03019a)) (q (w 0x2baa564c3c90a1e 0x934545866907da 0xef41e48ac904ca 0xed422e86689593) (w 0x2b242b48bcd07e6 0x2b261de83c90a1e 0xed45e683ed184d 0x143c56485b10b8a))) (q (q (w 0x1b62564c3bd0792 0x1c1c0bd860317d2 0x2ba43344aeb8196 0x17441798aea95d3) (w 0x2ba406089c30b76 0x1044204871713fe 0x2a2c31c856b081a 0xecc55683ed0e22)) (q (w 0x1232574c7150a1e 0x29744a58709094e 0x2bae1aa817a891b 0x218433483f30919) (w 0x268c382845108ba 0x30942b4448d8a1e 0x27ac36c4be98a1e 0x9441a6826302f6)))) (q (q (q (w 0x309637f86030572 0x132461289690ac5 0x180c318894b0e12 0x5ec36c496987e6) (w 0x15ec4cd827104de 0x309638b86030ad6 0x94410185530061 0x1bfc4b48c251126)) (q (w 0xfcc33488490192 0x1c1c38b863117d2 0x16c42dd85c90902 0xed44d18a2d091a) (w 0x2b2438a888b15d2 0x143c1e283c9077a 0x334167448d876e 0x25a627d880a9117))) (q (q (w 0x15c4564c53f0769 0x143c0018b9e95d3 0x2dcc1284be9891a 0x16cc1648250984b) (w 0xdf440a8700984f 0x16ec40c853704a2 0x1bf438a87170c62 0x81c6128c27111a)) (q (w 0x2056287848d17d2 0x118c612c005173d 0x2e2c287848d08f2 0x92c5f4888b0b66) (w 0x14d4114881517ca 0x222e24688190a1e 0x16e25f4cc25059d 0x2f941258be91116)))))) (q (q (q (q (q (w 0x143c29a8229102a 0x2fa240ac48d1032 0x1972445c50f091a 0x11c123830f062e) (w 0xa7c143828b0606 0x2e7c5d780a50d26 0x222c19c86fd111a 0x17442d982b90b02)) (q (w 0x154c1d883e107ca 0x155438586f90e2a 0x206429a82290416 0x9541038711091a) (w 0x2f342bd827104d6 0x197628788150ac6 0x150c1da85c506a1 0x20545e6848d1032))) (q (q (w 0x244232ec65d0a1e 0x4cc35b831901de 0x14d45cf802d0046 0x223422c87050dfa) (w 0x172417282e90b62 0x2ba438a8be5145a 0x8a432e853d17b6 0x158c24688190a6a)) (q (w 0x582246c50f102a 0x181438b465d80ba 0x18ec3fd46f98dfe 0x1e0240ac8a30fa2) (w 0x3072432c99f10ca 0x73c281488b837e 0x267e1f085529147 0x2fa625384ad0d91)))) (q (q (q (w 0x2fa436a84a90f9d 0x1e9425b86c4983b 0x309e4c783b4984b 0x263c27f83e1164d) (w 0x33416a4c298a06 0x1ec216ac2eb0b5a 0x2952615cc1d184a 0x12a43674c2d8996)) (q (w 0x12a43e64c2f8f92 0xf8c01f4c318da6 0xddc1ba8be49867 0xab41538be4986b) (w 0x22342f18c20986f 0x31454a4c218dfa 0x28b422c849b0b62 0xcb41938be4952b))) (q (q (w 0x30ee24687129873 0xebc4a14c3d8e1a 0x30fe2a488dc9287 0xfa503c19b140d) (w 0x7043844c4187be 0x4da423c8470d26 0x16044ee4c438136 0x8404f8b78988b)) (q (w 0x310c0b98131026e 0xa9c5af4b798746 0x10142104c47855a 0x312603a89a90146) (w 0x108a625c13b030d 0x26a462482ab137a 0xdfc37e83a100ea 0x313621989a89893))))) (q (q (q (q (w 0xa2411c8243167d 0x31342c083ff0812 0x2d7c152844e967f 0xed423e85cb09fe) (w 0xf842c8875b167e 0xdfc37e83a1051e 0x8bc2fb837d0e92 0x1b7a59fc39d0bf6)) (q (w 0x1a640be81ab1896 0x2d7c15282691352 0x312e23e85cb0902 0x4ec626c1790dbd) (w 0x6ac13481870272 0x313e4d48699056e 0x2d7c2e38a630eb9 0x18fc2c0837d0e92))) (q (q (w 0x285a628c7570eb6 0x1a6462781ab085a 0x150c6288a17854a 0x1d6c31f8c4b076a) (w 0x1d241bf86fd0732 0x17ec11785f706fa 0x140c3a9880b073a 0xed2625c3a1167e)) (q (w 0x311c2a38c4f8b96 0xe742fd85f71896 0x18d43028a689897 0x1d5c3b0875d0b0e) (w 0x29a6623853d0b8e 0x1b7a628c83b0ea1 0x4c45bc80e5138a 0x312c1cc8c511892)))) (q (q (q (w 0x8bc10382b705ea 0x140c405875314d2 0x17dc2fd83a1167e 0x1bf41be8749073a) (w 0x2de435e4c4b86fe 0x312c0d081a70dbe 0xe6410382f5056e 0x202c3a98a69045e)) (q (w 0x17ec1d08b3f0a06 0xdf43a4839d0bee 0x2d7a17ac37f0dfa 0x1d6c31f82f5142e) (w 0x140c405875314d2 0x17dc2fd822f167e 0x1bf41cc839d0742 0xbd61be874906fe))) (q (q (w 0x4e409d84c31899 0x2440c384f300c6 0xa941558b5e80c7 0xdf462887488123) (w 0x2441bf86fd1352 0xf8c0728134942f 0xed40a485030316 0x13fc26b84d50ea2)) (q (w 0x6743a986bd0dbe 0xe8450b81ab0346 0x26a41be8749073a 0x24434c837f0dfa) (w 0x285e274875089af 0x140a534c13b11a1 0x8401f4b3f8742 0x4dc098809f1897))))))))) (q (q (q (q (q (q (q (q (w 0x110422182b6989b 0xd8c09d834698a3 0x1d8436f82b90c0a 0x11f423f84d505ee) (w 0xe641ce8b3f18a2 0x81c102837d0e92 0xdfc37e8a1709ae 0x13de0d384f6967f)) (q (w 0x11fc27b8c4d0d79 0x313621384c30762 0x1af2628c0db026d 0x137c1f18c5109ee) (w 0x1d7c1ce8c4d076a 0x1bf450b84d7040a 0x1d4c26183a106fe 0x109c17a8b3f114a))) (q (q (w 0x2c0c21044df880e 0x61c07280750936 0x285c2788881030a 0x1d4c261837f0dfa) (w 0x137c17a8b3f114a 0xae42dd82f689ef 0x5941a3861701a2 0x2dc20b2c60506c6)) (q (w 0x125c24f88a9018e 0x22041dd88230846 0xdfc37e8a1709e2 0x2cfc45287530986) (w 0x137e27b84df05ea 0x137c27bc1490ea1 0xdfc37e837d0e92 0x1b7c06d8b7889bf)))) (q (q (q (w 0x69c0d086990d7a 0x2cfc3a984df0356 0x285c26b8399073a 0x137e1d0837f0dfa) (w 0x5f40988c431895 0x2cfe10280db18a2 0x2dc61bf89ef1705 0x2dc459880bd0cb9)) (q (w 0x81c1bf837d12be 0xed4624818696f3 0x1af409c81a701be 0x135c26f85010ea6) (w 0xe841bf86fd142e 0x19bc03d864c9893 0x10ac07380e9030e 0x13c427a818507f6))) (q (q (w 0x1bc1da8469034e 0xac43ad8c4902fa 0x1c643a6813916f2 0x1af425b88a50eaa) (w 0x1bf450b84d7167e 0x1d4c1ce839906fe 0x1d7c1d084df0a02 0x1ac5b840e785ea)) (q (w 0x37c1da840500de 0xe64073817702f2 0xdfc37e8a1709ae 0x59206fc3a109be) (w 0xe743b080e789a6 0x229450b84d70732 0xdf43a4813b05ea 0x1d4c1bf86fd0342))))) (q (q (q (q (w 0x3a61d084df0a02 0x1d840d0813b01cd 0xe641ce80df0dbe 0x285c26b837d0e92) (w 0x22943a9837f0dfa 0xbd41d084df0a02 0xeec4d5874e81bf 0x310c35e80e78846)) (q (w 0x4e40278073012a 0x3a436f817702fa 0x135c1038399073a 0x1d4c1bf86fd142e) (w 0xebc1d084df0a02 0x2924073416581be 0x36c35e81a701be 0x285c26b80e90dbe))) (q (q (w 0x137c280875302ca 0x13dc1bf86fd0742 0xdfc37e837d0e92 0x6ac27f875281bf) (w 0xe84073c37f0dfa 0x161442240e989be 0x1d4c452806282cb 0x1a6415b80e90876)) (q (w 0xdf43a48399051e 0x135c103820505ea 0xe841bf86fd142e 0x1d72031c0df084e) (w 0x174c41f8b3b1666 0x1814422862f0eb2 0x1d6c45285810ec2 0x18c1588439087a)))) (q (q (q (w 0x1d7c1be8749051e 0xdfc37e8a1705ea 0x2a4c299406381be 0x20fc41e8b3b1742) (w 0x16043b086050c5e 0x10f43ad899f114a 0x37c03189a90562 0xbd450b84d7040a)) (q (w 0xdfc1be86fd0e92 0x17dc23e84fe80c7 0x3a61948c5081bf 0x4bc176819302e5) (w 0x1c6a0c9c0db18a2 0x23f215bc0ff0206 0x11f456242f58906 0x10160658be28733))) (q (q (w 0x2f5a26bc0531661 0x2fa461244df908e 0x21160438c0689ef 0x212a423c637139d) (w 0x10dc5e2484b801a 0x221e3188886914b 0x2c4a47ec63311fd 0x13a453648ff89ce)) (q (w 0x27ae30189ea9357 0x2b6241dc4e91075 0x18c45a84a498bba 0x13ae2758a4c94db) (w 0x1cfa526c60f1709 0x139c44f473f89c6 0x266e302899a913f 0x246a473c60711cd)))))) (q (q (q (q (q (w 0x80c61f491b8bca 0x64e0e181929527 0x296256cc6330c25 0x18dc30b4a598c62) (w 0x2cee27384c09663 0x13ca59fc4e70975 0x19045f34b5189c2 0x2de62be89f496e3)) (q (w 0x18ba5c2c63b09e9 0x18f45204bd78c62 0x240e319890297c7 0x13c2488c5d91221) (w 0x177c52f4be789c2 0x2fa63198c4494bf 0x43e08780050225 0x275a089c6031355))) (q (q (w 0x139c52449ab89c6 0x29262c28a4c93af 0x2eaa473c63911cd 0x190c4e74a4d8c82) (w 0x2de63008b78939f 0x20aa273c4e71655 0x190c5664b2b8c82 0x243e321890e959b)) (q (w 0x1a0a271c4e317d1 0x68437b46838bba 0x17442d94be98fa2 0xda45984c07945a) (w 0x20062bf8800984b 0x15462a883af0af1 0x15e621083e91675 0x154a61fc1b30dc5)))) (q (q (q (w 0x942621c531152e 0x31162b1856100be 0x2a2c02f825f04a1 0x22c1df4c499126) (w 0x313617985f4877f 0x15ea59dc4551675 0x1fda629c563179a 0x1a2a62ac7e30a72)) (q (w 0x1a2e003800b001a 0x191e00183f30c8d 0x1f343da88ff0f49 0x1ebc2de87b298af) (w 0x10fc21d81e698b3 0x316e267888683cf 0x1c005800d03f1 0x7ce00681f298bb))) (q (q (w 0x1fc262fc4790b9d 0x25e2630c7f50b7a 0x16ec56c497988fa 0x153c1f083ac98c7) (w 0x319626788fc875b 0x23f2633c4c911f9 0x12b447f4c6986d2 0x31b614f869298d7)) (q (w 0x185a2a8c55111b9 0x1c52521c4bd1486 0x15fc3864c6f910e 0x31ce246870e98e3) (w 0x17fc3008c758e26 0xcb42a285fa98ef 0x25464a8842298f3 0x256a5a5c3691695))))) (q (q (q (q (w 0x6440c784210802 0x266440585031016 0x266636384e90d6e 0x2d2e31081b51695) (w 0x1adc5a5837f0d81 0x1b1c36b86b509d2 0x10f436884d50d1e 0x202c4cc843b02ba)) (q (w 0x120c08589369333 0x2c00686ba926f 0x1c3464b4b800e 0x7d263dc00d0016) (w 0x17ea63ec00d000e 0x178c4aa4c7f8a92 0x1f7a640c5850a12 0x1ba2641c5870b0a))) (q (q (w 0x61c41d8c858276 0x322629e8030990f 0xd22645c0790515 0x182c46b4c8d8c1e) (w 0x32160a48c84991f 0x324607784a911fd 0x1f8a4b9c97313d9 0x3ac3624c938bc6)) (q (w 0x178c2934c9581f6 0x177c1824c978422 0x90c3ac4c998582 0x18ec4ea4c9b8e92) (w 0x275640587cd0da6 0x2c00680070e5d 0x5dc0278072993b 0x177c4984c9f82fa)))) (q (q (q (w 0x4fc0a486d89943 0x329609e86e09947 0x1afc37f80ed0ecd 0x1af4076874e994f) (w 0x69c3524ca9992a 0x2c0074cab8346 0x340038670995b 0x3458f4caf8016)) (q (w 0x1b8403c8b7c963f 0x1e40d5883a9963 0x32d621f85989967 0x96265bc0fb060d) (w 0x32e61458287008e 0x281a65dc30b0745 0x2e6424d4a078276 0xafe15f8308997b))) (q (q (w 0x7d2208c4110af5 0x136265fc101020e 0x33060bb817300de 0x2b260188aad1591) (w 0x25b2661c0790311 0x14f42fd496d88aa 0x2b22663c2f1198b 0x81466385cd0a1e)) (q (w 0x177c2f287ae9593 0x17dc61485fa998f 0x202c3174c298396 0x253c3ff87889993) (w 0x1d6410887de8fff 0xb3a665c28b02ca 0xd361a68ccd8012 0x29c051822d0569))))))) (q (q (q (q (q (q (w 0x1b340d2870c856b 0x33462c08926999f 0x140a669c0c50935 0x34c08d4cd58396) (w 0x9ac05340d38ca2 0x1d441d465184e2 0x336603c870499af 0x28e266dcc590bd5)) (q (w 0x5c1094a3986ca 0x193a00bc2870512 0x2172109c317061e 0xfa437d4cdd82a6) (w 0x337e03281728df7 0x5e324865b002d 0x18143d78c5911d1 0x143c3d4465b8f66))) (q (q (w 0x108a474c5e3198e 0x2144654ce180ea 0x339626487a299c7 0x274a673c2230061) (w 0x82c10887a90a1e 0x33a60a2864493a7 0x1e8a675c28f108d 0x14f42fa4ced8292)) (q (w 0x33c648387ae99df 0x33ce18585f710f9 0x33d61ae86370721 0x277267bc44d0b2d) (w 0x2b3c3d14cf98c6e 0xfb42b34acf87d2 0x18146644cfb8ae2 0x27464e887a29993)))) (q (q (q (w 0x2f0c3504cfd8c0a 0x6640d681a90f4a 0x13fc26a844299ff 0x6642814d018a06) (w 0x170e34385c29a07 0x118a343c43b19a9 0x33d2682c5b9145a 0x28ec2204d07862a)) (q (w 0x342e0ed84fe9a13 0x17da686c8550d89 0x283a687c5c7064e 0xd8c6324a0f8c66) (w 0x3144010811498cb 0xb2c17482e50262 0x344e22185029a23 0xed2322c0f70c89))) (q (q (w 0x20f43174d159476 0x1396272880c9a2f 0x24aa406c26902e5 0x190c1c94d198c7a) (w 0x347632083949a37 0xd1a68fc33118fd 0x11342824d218c16 0x348e486877c8a0b)) (q (w 0x211a692c54717e5 0xbf41a24d27853a 0x2a9a695c2871a53 0x2fca553c35d0c6e) (w 0x1ea43d688a11476 0x1d9c67a87b29a5b 0x217407f8b169a5f 0x338c043842107e6))))) (q (q (q (q (w 0x1b9c36286a1087e 0x6640dc81bf0382 0x1eb43d587a91a5e 0x1e942c085850b0e) (w 0x34c667c87b29a5f 0x20f443e8d2f1016 0x34be3b3877d0706 0x287c210855d1555)) (q (w 0x1a84699c43f010e 0x2284672890f0382 0x161c3d687ab0f52 0x34d61ae85810b0a) (w 0x149429483d50a75 0x1ea42f18cf887ab 0x33e61f684208a77 0xd7431b86050c2d))) (q (q (w 0x23a41a885bb19ca 0x1ecc69a8d31198e 0x18146954d378e9e 0x345269cc35d1a57) (w 0x30542cc84090896 0xa6c3d688a10d42 0x90c69c828f053a 0x34c46638d370f56)) (q (w 0x34bc69a853b0a3e 0x1d3c3b3880b0f4a 0x112e1c1877d0f66 0x2ab45cf8c0b16fd) (w 0x140a29dc43b0a1e 0x1a840e68d15889a 0x34be14e829b0f5a 0x1df41c1844b0a1a)))) (q (q (q (w 0x34c643e87670f66 0x1b1269ac40d0769 0x143418583131852 0xe0c2258d311a5e) (w 0x1d9c3d9874f0efa 0x30a63028ab88897 0x28b42d98ac9180d 0xb043d78ac98a1e)) (q (w 0x2b22697c3050572 0x1ecc3b386051432 0x16143d585810f5a 0x1d3c67885870f52) (w 0x28663d987670c0a 0x2b3e3d98acf1689 0x18a456789310f5d 0x1d3c50c82390502))) (q (q (w 0x16143d587a50ece 0x1b9a678c5870f52 0x196a614c1d31852 0x84c33f8209159e) (w 0x33c450c82390476 0x1d9c3a787250f4e 0x1eac31487a50e0a 0x1ec42c387a90b0a)) (q (w 0x32a418c8d2e9433 0x18a43a781d30d8a 0x16143d585810f5a 0x33c63d885870f52) (w 0x1c9c0be826317b5 0xc12688cd1101ba 0xed44d18d111952 0xa1410589d3152e)))))) (q (q (q (q (q (w 0x2ab431487050e9e 0x1eb42c387a90a1e 0xae42c287ab0b02 0x19440288250850b) (w 0xac421f80a70b2e 0x1d403c86a1159e 0x1eb43d28ac9050a 0x1ea42c287ab0b02)) (q (w 0x1b9c67883550b0e 0x1c143d98a1906c6 0x196a028c7670896 0x1e9c327867f0412) (w 0x161c2c286290e4a 0xa163d9835f06c2 0xb04142820d0605 0x1d3c3b380510f5e))) (q (q (w 0x14650c87b10c52 0x143c624858f0061 0x19fc15682090cb6 0x14418582130746) (w 0x18a43a787250f4e 0x16143d585810f5a 0xd543d885870f52 0xd8c3738cf106c2)) (q (w 0x112c38287b31432 0xc5c47b40518ece 0xc2449880f101ee 0x90419d8acf0f5e) (w 0xd7c02882390502 0x1e9c3c88a1906c2 0x1ecc3a787670e4a 0x1eac31487a50e0a)))) (q (q (q (w 0x1ec42c387a90b0a 0x84e1b186e680a3 0x1d3c56482b90605 0x1eac2c087ad0c52) (w 0xa162c387a90b0a 0x1ecc67882131851 0xb9c1a68ace8427 0x1b141098ac90746)) (q (w 0x1d9c142830b0632 0x1eb43d2844b0e9e 0x1ea42c287ab0b02 0x24c2142c7b10b0e) (w 0x1ebc18bc27d0c52 0xe8c1aa89d08677 0xc2c18c86c50426 0xa143d782c10676))) (q (q (w 0x144147827904fa 0x1d9c302874f0f62 0x1463d987050896 0x3432109c2b11969) (w 0x84c3508079157a 0x144450874f0f4a 0x112c2c085870f5a 0x181468b40518e0a)) (q (w 0x202c3d987a50c6a 0x60c18442858ece 0x144142433b851a 0x18d44ee8766850b) (w 0x34a4146434d8f66 0x32d232dc7b30c0a 0xd124e9c7ad1142 0x274c149829911ea))))) (q (q (q (q (w 0x1c943d38791051e 0x1e43508d2b0c0a 0x1ecc32d807b00fa 0x1d3c1a685e30ece) (w 0x28660a08ce88cb7 0xbf410686490696 0x1e44146820f05fb 0x1d3c30287250f4e)) (q (w 0xc02564c35f06c2 0xcbc14c8ca911ea 0xa3c1d189d30616 0x1c943d38791050e) (w 0x1e4417e43018e9e 0x1f430287250f4e 0x1e435081d70602 0x1b9c564807b00fa))) (q (q (w 0xd541b1836106be 0x1d3c1a685e30cb6 0xbf622587670f66 0x1ecc3d286351991) (w 0x2ac41da43018ece 0x1ea41a885c5179a 0xc041a6c5e311d2 0xbf411c82430f56)) (q (w 0x1e94405874f0ece 0xc0666389dc85fb 0x18d4028828505fa 0x1ecc3a7880b0f4a) (w 0x14ea028c7050ece 0xa1621d850f140a 0x1b9c17ec1db0a05 0x14ee2c087ad0876)))) (q (q (q (w 0xd8c32dc13b191d 0x1ebc38287b30a76 0x1eb43d587a9050a 0x1d3c2c085850b0e) (w 0x18c441e89dd050b 0x112c3b387b30f62 0x191229dc86100a2 0x844696464581e2)) (q (w 0x23a6144828d051e 0x23a2502c1e31785 0x1a8403c8289053e 0x23a6382874f140a) (w 0x19fc340850b07a9 0xa3c14b8d2d0c9e 0x167439287a70516 0x83447a42978bce))) (q (q (w 0xf5611d8241041e 0x1a84340c44d181d 0x18cc3d683d5052e 0x1e9c3c882bb0c5e) (w 0x8ec302874f0e4a 0x309a14bccfd0486 0x2af409a85c507ca 0x394654832f0bee)) (q (w 0xd8c37381db0316 0x23a43828ced052e 0x112c02882850a76 0x1d3a14bc7670f66) (w 0x2814350434d869a 0x218414b43d580f2 0x90c3d5834d07aa 0x1c1429d88e90472)))))))) (q (q (q (q (q (q (q (w 0x1d9c2258051050a 0x1814676834a852f 0x1d3c16087050f66 0x18c4180434d8f5e) (w 0x1c12180c8610f66 0x37455d453b93a2 0x32a4197813101b6 0x1b9c0c581db01ca)) (q (w 0x181429d8363067a 0x1ebc16087050f66 0xc043d883d50e9e 0x1c14142834d0e9e) (w 0x1d9c028829710c2 0xc2c49840518896 0x112c1bf8050850b 0x1f403d864a80a3))) (q (q (w 0xc066548704852f 0x17da19ec43b0b31 0x78427f434d865e 0x13240a48a4287ab) (w 0x18140a488730c0a 0x97c13585668897 0x16642bb8aae8a77 0x111460f48738b2e)) (q (w 0x1c9a498c87311d3 0x29a4e8c2af0552 0x77c2814a0580da 0x10f40ec85029577) (w 0xa744e986a09593 0x307e0ef84fe959f 0x309e26a84410a05 0x30a637985bd0ded)))) (q (q (q (w 0x20de41b88bf0fbd 0x312630086030f75 0x1efa5e8cbd10f1d 0x19941624cc98bfe) (w 0x1fec26487c08ccb 0xdc41b98b5e99d3 0x33c6399875099db 0x13aa495c29b1255)) (q (w 0x150465a4cfd80f2 0x1a0e2c286829a1b 0x124a521c6031485 0x1992688c3a50752) (w 0x1d62332c1ef016e 0x12346384d1789d6 0x159a246c8ad0e22 0x180c66445758aea))) (q (q (w 0x18042ff87ea98e3 0x34a636e87609993 0x16b62d685af06a1 0x3052509c5e51425) (w 0x15d2695c26f04ce 0x15f43de45758496 0x34be1f2803e9a5b 0x31c43e186090ff1)) (q (w 0x34c631987ca98e3 0x34de2f285e10ead 0x10fc2a482af0b31 0x34f603783b49a77) (w 0x2d0e48a8b430d79 0x254e48a89530d81 0x120c65480ef0d6d 0x33c667887609a7f))))) (q (q (q (q (w 0x31f26a0c24b17b5 0xca42fb4c7d8016 0x1d2c67e869c9a87 0x121e24384bc99fb) (w 0x249a6a2cadb0ac1 0x19cc1dc49278b0e 0xaa4157884a9a8f 0x352e18a882a9a93)) (q (w 0x121e27884870309 0x13c40c284b9091d 0x353e2f1866c9a9b 0x1a8a5a8c4c916a1) (w 0x1c5a6a8c6b30992 0xda43fa4c239846 0x4f43de4d538de2 0x17fc3d74d558de2))) (q (q (w 0x52430884869aaf 0x18a43128be0890f 0x356663a870c97c3 0x20ea6adc6050f85) (w 0xd74423834904ee 0x1bd213bc6110292 0x1b726aec6df0bb2 0x3ec3a84d5f835a)) (q (w 0x50c3354d618f46 0x359651586909ac7 0x184c30b83fd04b9 0x28161548a0484bb) (w 0x30426b3c07516f9 0xfdc25f4c11835a 0x33726b4c4c709e6 0x1b40bc4cdd82aa)))) (q (q (q (w 0x35b625387329ad7 0x32b26b7c0390141 0x212a656c007001a 0x140b04d7185d6) (w 0x143c4604d738006 0x10fc5024d759006 0x35e639987609aef 0x35ee3fa86050ee5)) (q (w 0x17da6bec5731905 0x5243a44c4f989e 0x360603781749aff 0x4b26c1c47d02ed) (w 0x32c43b44d8581b6 0x18446ad4cb18d36 0x245e48b87ec9ab7 0x30426c3c5410b31))) (q (q (w 0x36c0984d89862a 0x352e31e8d4a9b17 0x28a686c2af1a19 0x15cc1394d8d80ca) (w 0x4b26c7c06d0496 0x7043484d918072 0x15b456c4d938372 0x178c2ef8c3c95b3)) (q (w 0xca42e385f6987b 0x1f0c30687ee9b2b 0x129c2f74c499892 0x4ba6cbc643062a) (w 0x180c3de4d9988fe 0xdc43934d9b8fea 0x367e06e81369b3b 0x1d3a43fc87f0f65)))))) (q (q (q (q (q (w 0x34de69b87a90bc6 0x2c003800d0d11 0x1c542ea870c9b43 0x369606e81309b47) (w 0x19f26d3c0dd02f9 0x36a60058007001a 0x1a3260dc2c11835 0x13243dd4dab82a2)) (q (w 0x9b40ba4dad8fde 0x33442b426d86f2 0x192a6d7c5b10b66 0x28aa0a5c14b029a) (w 0x171c2fa414d8342 0x36ce47f877e9b63 0x1d8a6dac1a10dc5 0xfa42504db78c16))) (q (q (w 0x36ee12f8c7c9b73 0x1d5a60ccc190e25 0x1d726dec5df0bb6 0x1b82649cdbd1926) (w 0x181c3f74dbf8342 0x37061538c5c8c0f 0xcac5bd85d90d15 0x183c37f4dc3864a)) (q (w 0x6ac3484dc58e1e 0xb40974dc78342 0x310e10b8c429b93 0x3412636cc6d0e21) (w 0x29a438a4dcb9096 0x29a63bb87fb0dea 0x104a6e6c1ab0d35 0x1fd204fc09f0136)))) (q (q (q (w 0x1c5a6e7c63f0c6a 0x20ec38b4be997d2 0x180438b4dd18ef2 0x2e043494dd38e1e) (w 0x59437f4b819b8e 0x375630587129b8f 0x1bf2431cd5b10c5 0x17643584c3d987a)) (q (w 0x1b845be87689ab7 0x182c30287f89baf 0x1de42ff87749bb3 0x180c3514ddb9bb2) (w 0x377e30187b89bbb 0x1baa6eecddd0d65 0x1b743844de1833a 0x1e40ce8b7c9bc7))) (q (q (w 0x379e0d584e49bcb 0x37a60d681a70d81 0x37ae0d681bf0d6d 0x37b636386110d7d) (w 0x37be3ad85d90fe5 0x37c635e85e30d99 0x37ce3a886110e91 0x353625480ed1a99)) (q (w 0x372e0068c5d1b95 0x3400580070e55 0x69c0d086b49beb 0x1adc0d986d89bef) (w 0x5243bb41b39bee 0x12a435b4df78f82 0x1b5c25487b29bf3 0xa941588da89bf7))))) (q (q (q (q (w 0x79e0f385969bfb 0x37fe0d581bd0d6d 0x37fc34981a70d1d 0x75c15283a29bff) (w 0x380e1ba8b1e9c03 0x38161bb83751be9 0x1fe2703ca230ee1 0x592303ccc90c0e)) (q (w 0x182664c079053e 0x37443e14e098802 0x38061bb8e009ba3 0x382e3bc81490f85) (w 0x127a706c40709b1 0x52434d49bf937e 0x6240c280790d46 0x174c2ea87e29c1f))) (q (q (w 0x2a361bb8a8c9c23 0x1fda534ca690fd9 0x90c3f74e138bb6 0xfcc5704e158ef2) (w 0xf1453d882095c3 0x384470987e49c2f 0xdbc0eb83a29c23 0x287423c8a789c27)) (q (w 0x93c2b44e19878a 0x2c00381f29c37 0xab42a088dc83e7 0x2a341d14e1d8406) (w 0x288c3744a8d83a6 0x12a43d64e1f938a 0x30bc3d54e218da2 0x1afc2548766985f)))) (q (q (q (w 0x9c613884109c47 0x370a208c105126d 0xaac6fe4937865e 0x30b62708c2c9b87) (w 0x283a65bc5e5196d 0x17646cb4a0f89c2 0x363e1548d8e9b2f 0x2422477c60511dd)) (q (w 0x146c2b749098bb2 0x25b6304896c8adf 0x2f0a5d6c60f1759 0xec46924dfd83a2) (w 0x34e63148d389a4b 0x330a5e3c1a9178d 0x182460d4cc38352 0x389631d85ec9837))) (q (q (w 0x2c4a47ac1ef11e9 0x17542f74b1389c2 0x27d62ff89f49c4f 0x363a225c4e10895) (w 0x17944b644e186e6 0x24ae31e892a92db 0x332a60dc5e51835 0xaa44984ccb9906)) (q (w 0x112e31a844a9263 0x1f226c7c26518f9 0x2ddc3834e298ada 0x1a6c30886a296ef) (w 0x1ed4511876a9c57 0x264603c89909c5b 0x1bda62dc36318b5 0x68c3634e2f827e))))))) (q (q (q (q (q (q (w 0x1a42718c7070d46 0x379437b4e338346 0x379638b86b30f86 0x1bda4e3c9c70d6d) (w 0x327271ac7170336 0x66c4e24e3786ea 0x38ee1ba83a29c73 0x38ce4e3819b1c65)) (q (w 0x1ee2688cd110f21 0x1daa71ec6ed027e 0x1f9a3b3c767094e 0x22f271fc7ef0b06) (w 0x378438445518aa2 0x4da6f0cb810d4a 0x1eca619c5031866 0x1dba720c7d1094e))) (q (q (w 0x1eea721c7710b06 0x1aaa722c7b90b06 0x1ff43e54e4780f2 0x392e0cd86ea9c93) (w 0x29161a38a4514a9 0x1b62726c2b913d5 0x2dde37f870f16ee 0x393e369819b0de5)) (q (w 0xd224c4c9890885 0x1c1c1b182431946 0x1bfc36c87170e1e 0x18443dc4e519066) (w 0x6bc3494e538ede 0x271e71989c70db2 0x38ce3b9857f0edd 0x1c9c34584a71939)))) (q (q (q (w 0x37566ea86fe9cab 0x1dda72bc60b0eed 0x183c3e447678ece 0x32c437f4e598ed6) (w 0x396e15583a29963 0x1f92400c3b71001 0x314a72ec7f30afe 0xc845954e5f83ea)) (q (w 0x37a46f587009cc3 0x6f60de869c9cc7 0x39963b181bf0d7d 0x1dfa733c47d0b69) (w 0x74466f460d8c1a 0x39a6040847299bf 0x17a631785e91655 0x1caa0dec1bd0d81))) (q (q (w 0x4b2735c71f0c22 0x1c02736c0d503a2 0x7440b94db59b6a 0x13d42c583949cdf) (w 0x1d8c308877e8b17 0x162e2c5862e9ce3 0x36d40dc81ad0db1 0x1e140d6870c9b6b)) (q (w 0x1c8c0d686689ce7 0x39de0d68e709ceb 0x1fea73cc03b0145 0xd643274e7b9a4e) (w 0x7bc0f885a686b3 0x1e142c187869cfb 0x2b9e02f8ae69cff 0x7e410081f7180d))))) (q (q (q (q (w 0x28362b88a0c83ef 0x10741d7840312cd 0x1ccc3bc4e819462 0x16f41ae8b309d07) (w 0x355c3d94e858992 0x3a1e48e841c9aaf 0x3a2638685830e1d 0x3a2e06480cb0b71)) (q (w 0x3a360e081bf0d1d 0x39a273bce770df1 0x6e43444e8f887e 0x1b8c0db869c8d13) (w 0x13a438641b79b26 0x13a438b4d938f72 0x13a43954e918f86 0x13a43884e938cd2))) (q (q (w 0x33243514e958f7a 0x332627487bb0ed2 0x1ada74bc0590845 0x25ba74cc6c709d2) (w 0x25be4058459092a 0x76c0f18cc916ed 0x3a5c4b74b779016 0x202c22c815d092a)) (q (w 0x3a6e543815c9993 0x2fd64ac8bf50935 0x3a763dd84e90e1d 0x1c4a74fc47b025d) (w 0x22aa274c7bf09d2 0x33247494ea19656 0x103440f4cc9892e 0x207e74083bb12ce)))) (q (q (q (w 0x3a062cb8099101d 0x11ca749ccfb0842 0x7e44a444738112 0x2e2e1e28b051716) (w 0x294a751c42300b2 0x28f40ae4a5388a2 0x3a9e0f088aa9d4b 0x1bf2754c0eb1931)) (q (w 0x208c5c54a17942e 0x2872755c86b07e6 0x189c3158e1714a6 0x3a62529c4e910c2) (w 0x202c18c83151d4e 0x3a9e2f58e99942e 0x14e4315862109fe 0x3a442de8a531b26))) (q (q (w 0x10ec74a88b309d2 0x432529c80b12d2 0x127c2fb802d024a 0xf1470c8b051292) (w 0xc2c5c44b0590c2 0xedc29185370bf6 0x11e424d849701ca 0x2c146c989830a12)) (q (w 0x13a43158e9d0a2a 0x57474a8ac1142e 0x22aa291c80b10c2 0x17dc185839f1546) (w 0x66443086211c32 0x261e1088986960b 0x2e266c98b89142d 0x11e424b841512d5)))))) (q (q (q (q (q (w 0x148c58285131306 0x13fc4a5843d02ba 0x202c52984fb1582 0x34fc180452390c2) (w 0x28bc1f78b8a8603 0x3a6427f496b90d6 0x116450e8a111166 0x10ec21a886102ba)) (q (w 0x2e24405852312d2 0x3a6c22c80e5143a 0x148c430896902ba 0x144c52d45239016) (w 0x22ec011821692d3 0x294e29f853307ce 0xcca560c37d1155 0x17cc178812b0462))) (q (q (w 0x150c59483e70bf6 0x28ba095c503077a 0x10ec40f886b0802 0x207e43085231016) (w 0x3a7440f88e71d29 0x3a4427488b30986 0x21ac4b348e78a46 0x2942517c401081a)) (q (w 0x189c310843b1d56 0x3a442de88610986 0x2946459880b0a46 0x18ac3108ea70a05) (w 0x3aac6c985391016 0x3a544598e910b7a 0x218457288e714a2 0x10544b44b0589d2)))) (q (q (q (w 0x57423b8497143a 0x2b944738a51160a 0x13a443085231016 0x18ac31085ea91cf) (w 0x2ddc7504a518a72 0x2b02582ce990332 0x66474c8b051656 0x22cc40f8e951d22)) (q (w 0x2bf240fc80b0a06 0x207c0ae8459143a 0x218447385231016 0xedc108893e903f) (w 0x11644d184970a0e 0x364c50b8a2f076a 0x239c40f85231d56 0x2c0c52d4ac190c2))) (q (q (w 0x255257ec9a313fe 0x18ae50b862b0c5a 0x2bf42838e950a72 0x22cc7558d931582) (w 0x148c40f886111ce 0x25644118cc88a73 0x239c29c83bb1632 0x20046c9453990c2)) (q (w 0x1164283850f092e 0x10d40ae8e9515fa 0x239c40f85390876 0x2184291880b1166) (w 0x13a4284862a8a73 0x2acc29b8e9d1b26 0x14e4411896b0a46 0x25e44c144e990c2))))) (q (q (q (q (w 0x25c41db89868c57 0x14dc6c98a170802 0x208c4b585231316 0x148a400c8611016) (w 0x27cc4c1481f9346 0x207c1da88011d2a 0x208c4b5851109d2 0x14e426186270c42)) (q (w 0x3a742918e9110c2 0x1004206856089d3 0x1592400c47d076a 0x100420684211d02) (w 0x125c1db8c968acb 0x18b42b283b508ee 0x364c4118503142e 0x14dc2748eab0a26))) (q (q (w 0x148c43085391566 0x103474945659016 0xedc49f462d8802 0x11644d184970a0e) (w 0x148c108862d076a 0x364c4118503142e 0x1594430880b1d56 0x2be42da456589d2)) (q (w 0x22ce24d881f8bee 0x77c4558bab1331 0x10842b3880f03c6 0x11f41da8401081a) (w 0x208c2b28e951306 0x148c31084e91d56 0x21842818199142e 0x2ff2274c80b0a72)))) (q (q (q (w 0x208c086456583aa 0x2b9458c89590aca 0x202c291850309d2 0x28744c144e990c2) (w 0x5742b2c47708fa 0x24fe21d88e7886a 0x148c430853909d2 0x6d434744e99016)) (q (w 0x14e61bf84e88a47 0x218627488a31015 0x228e0d881bb0d21 0x23324aac089032d) (w 0x202c0cc81cb1686 0x2dc43df496b89d2 0x30a42de8c610fd6 0x354c52886ec8fd7))) (q (q (w 0x189c3f58b3106d2 0x25e60848af68fd7 0x1fd43de84cf0fd5 0x148c35a47eb8de2) (w 0x140c0c7849a8a47 0x1a424c3c80b09d2 0x189c5fb86b3184a 0xed423b898693e7)) (q (w 0x261e40584fb145e 0x218445586211545 0x13a428181cd0332 0x22ac5a189871016) (w 0x13a428181cb10c2 0x4245fa49879016 0x7fc72f4a1789d2 0x1b9c4b587b2945f)))))))))) (q (q (q (q (q (w 0x22ac0e3898705ea 0x202c274850310c2 0x25ae1c0805090c3 0x1444c3c38109d1) (w 0x7e2551c2f514a3 0x2542560c5111072 0x218440584e90776 0x218617a84e912d6)) (q (w 0x1ac24a8cb8d0ee5 0x244c2cc49f393e6 0x28be0fc8a2e9227 0x16641f3822d0079) (w 0x2bf65a18394807b 0x13a4554c3c71551 0x2dc62ae841c960b 0x73c45581991199))) (q (q (w 0x1a425bbc80b09d2 0x1aca5c4c621100e 0x18845c48b77100e 0x22ac0e681c70332) (w 0x2dde40584e9039e 0x1d8436f85bb14ad 0x2ddc18583130bee 0x22ac0e386270c42)) (q (w 0x72c0e789990986 0x13ec405886109d2 0x88c54946279016 0x2186644853d0a62) (w 0x189e40586270a05 0x202c5bbc1cb09fd 0x2c0c4b74b8989d2 0xf1450e8b8b1342)))) (q (q (q (w 0x2c1427c843509d2 0x1d6a4b7c6271016 0x16dc15c894d172a 0x3a6c23b847d01ca) (w 0x189c405843b02ba 0x45c5a1896f0a22 0x228c4ca8690929b 0x10f434c86b316ae)) (q (w 0x2534313880b086a 0x1fca4a6c4e915ba 0x189c405843b0fd6 0x1fac40989f28fd7) (w 0x10f43108b431146 0x2b7408b86271016 0x253428a8e1716ae 0x130c21a843b09d2))) (q (q (w 0x5723f5c6271016 0x2664539881388ee 0x189c40584e90fd6 0x202c75286268fd7) (w 0x1d6c4a886f0929b 0x13a40e386270876 0x2e3434d49519016 0x18841ca82a10d22)) (q (w 0x71c0cc8627087a 0x18864a8880b09d2 0x18843af8a650d31 0x189c405843d12a2) (w 0x24bc35a46218332 0x2d0c4c386210d7e 0x71c0cc87eb1712 0x202c27f880b09d2))))) (q (q (q (q (w 0x29442748add0fd6 0x56433e462185ea 0x2d5c27f415782ae 0x1fae28a8ba282b3) (w 0x126a497cb05129a 0x11e4274856512fa 0x10ec21a892f1306 0x189c310880b02ba)) (q (w 0x24be1fa84248c43 0x1dca310c6211545 0x3bc64c49518702 0x2efc451899692df) (w 0x10ec27c8999129e 0x2d0c313880b087a 0x3a6a29cc5391156 0x189c274880b031e))) (q (q (w 0x14e629c880b09fe 0x253429c8a1102b9 0x189c40584350876 0x14e417a80508a73) (w 0x158412688c88a73 0x1054289886d0ad2 0x13a40c7849f078a 0x202c313843b0c42)) (q (w 0x22ae17a80510a72 0x28bc50e83f312d1 0x285c27f8b0508ee 0x10ec217862102ba) (w 0x22ac310c6271016 0x261c17a80510a72 0x4d417780e28a73 0x3a6c31048ab825e)))) (q (q (q (w 0x72c1c08051020a 0x189c40584e90a72 0x228c29142f585ea 0x148e17a862e89d3) (w 0x1b7a29cc9530e95 0x18863b0875911a2 0x189e31c86310fe9 0x1dba317ce2f0f85)) (q (w 0x127a405c749124e 0x1e3a451c02b004e 0x1b8c3bf878718ca 0xbd470f494d8f12) (w 0x18c431987f292a7 0x6a40cf869092d3 0x265617a89fa930f 0x265e3a585e30f09))) (q (q (w 0x26663a98a470f9d 0x37fc3648cab0e11 0x1f240d6878693e7 0x285e0d6877e93f7) (w 0x291e35181c10efd 0x1c1a528c1c10d55 0x27ec3874a17942e 0x1c1c0cf86e894cb)) (q (w 0x1b040cd87009547 0x69435a4add8dc6 0x285617a8a14960b 0x1dfa5c4c2f5179d) (w 0x6fc3674a85950a 0xbd42784b8d8f0e 0x9e3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,18278953995426495997129022812151152674),(14,807172572689305748580954947656),(15,515043509127709532471063355532),(24,127558852821160),(27,7416311777694326096007),(30,596757224307841808043638653062),(32,127008023134358),(40,14362820694),(49,12953460790),(72,869293696008462390),(79,71334740848004539675189385),(94,8117414157133615882380),(105,64469342855604394662855955021918552082),(108,64383048328715367900954771),(111,1121520016569073824),(112,544757697290793403921059741836),(115,8117436675124839587857),(116,9187293788211378331784),(135,117658348617879),(137,562999986703556637),(149,1121523315909460169),(165,122407096840672632358789126),(166,3579078225698190778397),(171,8855279415932480438384),(172,123708481208477),(173,102265185861787),(174,15101231313),(178,58827831902222),(201,6678437513345541177480),(217,711654513232846881),(219,864776900026572833),(222,7084234350619175419937),(243,72846488287706254392131736),(249,98967590600871),(250,94018043199622),(251,1117026308049682566),(252,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(260,194620672491619),(265,132506721984657),(267,11275657350),(268,15436406918),(286,264949393987766173110248816646),(290,8596759265629327753272),(291,10994736881380184383498),(296,102266125508746),(297,128654404575370),(300,16616688737389691836617105506075492358),(302,1427417854162500322854617336213607913999630402),(310,4462605538907061055616509398958228),(312,16108069005),(315,4612095881731566207007),(322,6825826795254442287142),(331,14942159955973921456143),(346,594274090083926924079702065292),(347,716156463526002742),(351,4353697344012589121555),(354,11289920815357093109778),(359,102266662445202),(360,133053390684339),(361,133052988022930),(362,134704335896755),(363,133053390676114),(368,1427417854162581457445396562946634865632149570),(378,95),(382,123709018349725),(384,963857191876878359),(395,4243251068951186563121),(411,136351858401432),(413,292187096760756198360211513371),(414,132506722246832),(422,136905573802137),(424,1121530463943221474),(428,1012665177679282912195445588002),(460,134706416558269),(470,1080992019110248616),(476,1468229558448218118),(479,132504641331335),(480,1040449725651320982),(490,123709823656089),(501,32039338462675541940060166),(514,133055739748507),(520,968361341193633816),(544,132506252378321),(545,123709286916241),(549,73446855664506345412321311),(555,12470404365078758055954),(569,129206576210059),(579,2596388618048186549767325564010527),(580,4390761989290101833751),(582,1094506661450473502),(592,563003285842771994),(619,111611974123661),(623,1008911880251637793),(624,8892389092256384262289),(625,4612217505312334864443),(626,3579078210303484485654),(627,517964540790104138),(628,702645114417717281),(629,391843406298734606),(632,576514084792107040),(635,1008923974476701785),(642,1085491220019675281),(645,194621209395299),(646,562985691509096496),(648,15705358563),(649,16242229475),(650,16242262243),(657,70376932425838),(668,1116998270905221177),(669,129206173704365),(677,1085494518957547689),(680,74962293200719305290121384),(684,8375371309099063795754),(690,9187559534128390643912),(695,277331515939597768003812868140),(698,1058458625931436205),(700,62869382044766838754787354),(709,21270122678718304475098229727021170720),(720,36876591452328370553708631),(726,1121529913650340019),(737,15053083660431359901748),(756,2596450523211174950003156474929184),(771,16242262139),(774,105561371533376),(784,1053928078671527962),(787,16107184249),(789,9187568551774012547272),(790,596758131481853393978254409862),(791,85770228949019),(802,117570471175457090184601610),(803,1058472370631721099),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,8744693534779314937998),(809,14647165183078376472610),(810,3187043),(811,3187015),(812,864778549428609088),(813,4243021385370123362333),(814,914332989542064274),(817,3186995),(818,282270278373146871828672757766),(820,711649014735487006),(821,2028448957264014187361744988487686),(822,4612217503663067455519),(823,15052993570294320398402),(824,1035908187906162790),(826,252561531298705554139634548742),(827,4722915988552020713566),(829,1089951383434608754),(830,1080944184179867760),(832,132506252222609),(833,576523981403439191),(834,1121529913046376658),(835,132506251944089),(836,47153494035810483368894497),(837,1116991675178483832),(838,1053922586415644778),(843,544971292731129894),(861,684627416971264024),(878,391843406298734618),(892,102265185591326),(893,914281307998478367),(909,80273610948662),(911,837749804301860922),(913,864771402066083904),(915,963869287847886934),(917,80273610948698),(919,1008886590141939808),(921,563003285842886688),(923,396364600662482975),(925,4243165518152532975642),(927,436896997308817433),(929,74962293200719307437859016),(931,98967590600828),(947,9150593984536695742522),(1013,1089999768188018822),(1022,1008885488952279089),(1023,131954281414705),(1024,1103511116490449096),(1025,16108011631),(1026,495422350108647441),(1027,576496490189684753),(1028,4353927053985891008567),(1029,1035930172769304590),(1030,56826044448500371395133588),(1031,770202407363797126),(1032,129206374768782),(1033,123709890912465),(1034,16644833409),(1035,8264979067335235330075),(1036,1094503917638443206),(1037,1035930175721955355),(1038,8855473062466563088465),(1039,9187577560621192265879),(1040,9150666051479267770566),(1041,14430109831),(1042,14228791441),(1043,116561857282187),(1044,495452587550965802),(1045,576522879072927776),(1046,8855139778499468304443),(1047,110514207334542),(1048,118210788794503),(1049,15704998011),(1050,136354878636151),(1051,131957100691567),(1052,127007552954503),(1053,409860003831472142),(1054,16644751479),(1055,16644882551),(1056,136903225057464),(1057,127558852731046),(1058,80274080784414),(1059,562985691509030944),(1060,1094477525801844870),(1061,98968060395688),(1062,1117026313418776754),(1063,118211527385238),(1064,36574359983911165934223398),(1065,3468235601431167705102),(1066,436879402505281550),(1067,102266997989522),(1068,4722929468561154310176),(1069,16175079584),(1070,963850593868234838),(1071,132506252288160),(1072,1121528814071767266),(1073,1523835),(1074,15033958529),(1075,80273610948732),(1076,6862904954082770862138),(1077,127008023118026),(1078,1058470170803519626),(1079,8264857497636577525856),(1080,118211728736406),(1081,9187564032779745624237),(1082,963857192078991494),(1083,105561102934080),(1084,117660630048832),(1085,117658348347422),(1086,1117010368217661497),(1087,14362312823),(1088,1117015867252219958),(1089,62125628506126),(1090,1117015865775882297),(1091,563016481593065532),(1092,14315123807345938333762),(1093,436884901674221593),(1094,136350046019614),(1095,136352327721024),(1096,136354475204704),(1097,1094504467595583658),(1098,7711315536895384674336),(1099,86870076629022),(1100,136352327803005),(1101,1121524408642306150),(1102,118211460276366),(1103,517964540790104090),(1104,9187528005075795230806),(1105,14429577351),(1106,136905372827849),(1107,131951596937240),(1108,936857584748593286),(1109,64078972100324597892792456),(1110,1080992564033478686),(1111,85766269542459),(1112,4612217506412718964801),(1113,9187577560621528006842),(1114,8633787858466026315806),(1115,1008892084880662555),(1116,118211795427475),(1117,132505111175335),(1118,9150670557827942449320),(1119,131957099716711),(1120,16108044399),(1121,128657893744736),(1122,15033663581),(1123,129206173802669),(1124,131957301846188),(1125,127007552815239),(1126,562985691307573277),(1127,549497982438301722),(1128,563008781253058586),(1129,4612109407376003186762),(1130,4058747597217109106705),(1131,4501523500931586908186),(1132,6494024117452704669832),(1133,130307833077932),(1134,1085496168627437740),(1135,136352328261805),(1136,864792845160382608),(1137,15435776039),(1138,544999333096251417),(1139,9187559536327816569041),(1140,132505379938449),(1141,7674750867052342616200),(1142,13288718417),(1143,4722929492202868924445),(1144,4353949547791886106646),(1145,4353949571981410492438),(1146,2028404386284037923462673126735878),(1147,2028404384168011861222355525255174),(1148,1116979576859156510),(1149,9150639008432972570679),(1150,563012083009683516),(1151,517963990832963606),(1152,114359343890567),(1153,75262421235846822455246908),(1154,37783433413511580656222258),(1155,4501523500931586908202),(1156,544983387358937113),(1157,4353724365610353369110),(1158,614082944101024231350946201632),(1159,5050916748227246663339448310661152),(1160,69823804902845401987997718),(1161,72846340857850704607772704),(1162,1116976274834137143),(1163,1117021362931564587),(1164,531481384637095958),(1165,4722911482202070376473),(1166,16174973137),(1167,495452587550916622),(1168,8154037410059590205548),(1169,129207784136843),(1170,129207784038539),(1171,56628540211214),(1172,4169459613245909377038),(1173,544971292730982417),(1174,4722659249284775673885),(1175,1053954476279447690),(1176,1121528812594897041),(1177,7084261359569871495198),(1178,36876591447815424003498039),(1179,869296444452053111),(1180,4353683833214512390169),(1181,4464643520833666670617),(1182,4353949547791953354774),(1183,1121520017106198737),(1184,58336906516558436010918024),(1185,132506856267918),(1186,851250702679670816),(1187,1121530461661241528),(1188,127008761372838),(1189,16175079644),(1190,8855491103256975245371),(1191,131951059542065),(1192,131952066560058),(1193,702593979610554390),(1194,720663361889681547),(1195,127007553298574),(1196,14430052502),(1197,1013428127350218902),(1198,127008023068814),(1199,13959913611),(1200,118211728736455),(1201,7084252354570109820987),(1202,132505581207753),(1203,9150670557827942711496),(1204,136355549028477),(1205,14362599510),(1206,4280162589091381600311),(1207,4243142982560129671193),(1208,132506252296390),(1209,995413728840712327),(1210,8154429270512010625174),(1211,36574359983911165934452791),(1212,133605092483219),(1213,118207903088787),(1214,123709823377559),(1215,136355885326525),(1216,864792845294567576),(1217,1121530463741853896),(1218,1013427028307992727),(1219,702640711069343775),(1220,8302003221998886633617),(1221,1085496168627806416),(1222,128107333427404),(1223,15101173920),(1224,508967233582784529),(1225,531481384569946134),(1226,4501419935184131153951),(1227,126456723071040),(1228,74961665533979860606386270),(1229,4722929492202801815581),(1230,4612230989720387510320),(1231,1117024664621293736),(1232,891800697821118603),(1233,133605831188693),(1234,4722659249284238778385),(1235,16712106153),(1236,79168461332495),(1237,436896998114123801),(1238,563014831990120539),(1239,121509995192462),(1240,127007620407462),(1241,1099011915513651410),(1242,3209999198797743497241),(1243,4612230989720387518496),(1244,130307833176236),(1245,1085497268139204777),(1246,109412682498185),(1247,968375634912002185),(1248,1121528813870252208),(1249,1099011914909532372),(1250,3468253615829677219862),(1251,711654513233231905),(1252,900821639964467334),(1253,114362498146449),(1254,1085489020191482032),(1255,4612122903329330561056),(1256,8892294512816187121750),(1257,75263528270187470340800598),(1258,73148276912643758413807648),(1259,517963990832963654),(1260,75264634813603872468910150),(1261,38690238463189494440665179),(1262,4722929497701635309627),(1263,55616491349509745386070151),(1264,71637378225854510466957447),(1265,127008022716551),(1266,4722929497701635309659),(1267,8966176068551625236614),(1268,4612235490020875804698),(1269,562999985160208413),(1270,14430126215),(1271,13960298631),(1272,1121530463943016629),(1273,1008893188151312417),(1274,4612217506412920422494),(1275,1035945575999684808),(1276,130307229122760),(1277,8634085138372831223839),(1278,563003285842837578),(1279,1117026313418997970),(1280,136904701657257),(1281,136905574195431),(1282,72845455256526777952116878),(1283,3468253628474060939289),(1284,62870046267194771252543623),(1285,1058472370632261837),(1286,9150670557278186873032),(1287,4612194978517701885969),(1288,9187573055373639852232),(1289,391843957598208031),(1290,414381198463688733),(1291,864777996384026657),(1292,117570471193471488694116358),(1293,15101173963),(1294,15503909074),(1295,1121528814205984976),(1296,4722659247085215547417),(1297,409860003831472150),(1298,436866758121570326),(1299,4501442453732627988506),(1300,4722915982503632887863),(1301,3357699264821437128733),(1302,133605831123122),(1303,1080993112984207494),(1304,128656820764870),(1305,1085496168627699916),(1306,103916332540050),(1307,131950053392449),(1308,123617277192009961460531234),(1309,1121529914053157077),(1310,133606166683861),(1311,128654404575375),(1312,72846488431803294284185632),(1313,4929066279031579845472555744329754),(1314,40546382799059404216483635499561623578),(1315,864770299802632225),(1316,59380809351227),(1317,9187564044875917402320),(1318,508942495712018457),(1319,4722897968105995878459),(1320,8633724803123037872161),(1321,1085494517749588166),(1322,3468402267056396263453),(1323,38690238463189493366661149),(1324,4612231017210325770269),(1325,1080993118353596618),(1326,8966198612941531087050),(1327,75264192109763250392547383),(1328,833236304170188832),(1329,4722884457306845331515),(1330,8634085138376321482785),(1331,9187577497389541752864),(1332,9150639005137928159352),(1333,14429634643),(1334,563016478237302816),(1335,4243174525901812154442),(1336,127558852821031),(1337,118211594150041),(1338,8375371313497579864114),(1339,8597011493599558443158),(1340,133055337103558),(1341,133056410869961),(1342,1085494518957547718),(1343,9187573052624927908041),(1344,132506990485703),(1345,132506990485680),(1346,864774697849143329),(1347,133605092925590),(1348,9150679564477508780242),(1349,1094504467595583690),(1350,58337459990950886725853323),(1351,62871706699349633019265160),(1352,8892199941622528737425),(1353,1121528814071316649),(1354,1094498968695120058),(1355,127008761258150),(1356,127008022642823),(1357,63475173277808086433841299),(1358,132506252443860),(1359,1085496168560730313),(1360,14429085719),(1361,711654509071835169),(1362,136905439977673),(1363,833234654902837280),(1364,14429708423),(1365,136904768807138),(1366,132506923581645),(1367,1121528814004502732),(1368,136904701657289),(1369,136905439903965),(1370,1121529364297343197),(1371,8892389116998885998797),(1372,4501275802401184669725),(1373,123709018022033),(1374,136904768495769),(1375,136905372786914),(1376,8634098657971364053130),(1377,1121529364297343188),(1378,134706416484541),(1379,6789163015433339715729),(1380,15100780689),(1381,1121529914053189863),(1382,41377110001486067257503549450413891616),(1383,616558823589182087951727075344),(1384,680096872194629658),(1385,1121529911972421813),(1386,1085497818096500936),(1387,127558852821207),(1388,4612235521361185693788),(1389,129206845006024),(1390,7084261378817700397089),(1391,136903493353653),(1392,129205905006731),(1393,134704336044232),(1394,16242106569),(1395,13960044683),(1396,8892398125847945208020),(1397,8117274542246028476477),(1398,1121529913046393045),(1399,1085496168627699915),(1400,129206576586950),(1401,9187573055923530031319),(1402,1121528814071611596),(1403,133605092409491),(1404,102266997989527),(1405,1085495067505270953),(1406,9150269678076404564000),(1407,3357699267022003896351),(1408,1085497268072095913),(1409,121510196502728),(1410,5756068733877083168796),(1411,1044962120431968425),(1412,127008022683795),(1413,15503999191),(1414,136904701190297),(1415,130306356682952),(1416,114362699333767),(1417,4243188036150737166358),(1418,48362678163893039809028237),(1419,5903674262249538740366),(1420,133605092827283),(1421,15101296852),(1422,58337349238422802915295372),(1423,1089970077414260850),(1424,136905372541043),(1425,14430126281),(1426,14352080331592878678034),(1427,134705007132872),(1428,136904768495777),(1429,62126769504288),(1430,136904768495785),(1431,8375353294700285845542),(1432,4612235521359776063548),(1433,74962367014719950362837190),(1434,116009685147786),(1435,14429634695),(1436,128651115585590),(1437,4501523517975896342554),(1438,716158662817660982),(1439,4501419935184466886730),(1440,7748434220419281494070),(1441,136349642924089),(1442,1094503917571096746),(1443,8634017587679573688458),(1444,4722803379867624931353),(1445,810742502202212376),(1446,576522879072960544),(1447,123615100291544634567647238),(1448,4722929486155488034848),(1449,14315123796898967068706),(1450,122407096840658888262115334),(1451,123709890822301),(1452,123709018407069),(1453,14905419607257672720418),(1454,614082944101024231350946103328),(1455,98967590600758),(1456,6862598652675005603862),(1457,851247403742085146),(1458,1085496716772876464),(1459,1053953926523633802),(1460,123709823385745),(1461,62871485144761566481203340),(1462,869298643206905910),(1463,70427603630808318149271692),(1464,1067482319538487494),(1465,1121529913046163637),(1466,544755278406032920444406988938),(1467,123709823377561),(1468,563014832191529054),(1469,869296444452053046),(1470,409845160357371918),(1471,127007821758663),(1472,711654512695975969),(1473,7674755348658985713798),(1474,4464548966684519170080),(1475,118211459817607),(1476,563014832191553595),(1477,127008022544518),(1478,8633941001194523336737),(1479,1008921221939077169),(1480,38688024570140332564652057),(1481,6789122481387425939603),(1483,67707778714526292569571424),(1484,98416425255046),(1485,1094498968359354514),(1486,968361341193633882),(1487,127008761233542),(1488,15503909014),(1489,127008761372806),(1490,8375353294700218466342),(1491,5903674262249538699403),(1492,7859263336087452590230),(1494,58827899101234),(1495,127008760782983),(1496,8670987637573165375626),(1497,117657945956491),(1498,126458870366247),(1499,1121528813870399654),(1500,123709890896029),(1501,123709890494621),(1502,15100805277),(1504,716156463526002778),(1505,15100805265),(1506,1121528814205796553),(1507,576496490458112017),(1508,1049465171377447046),(1509,114362967769227),(1510,129207784546474),(1512,864744460675186720),(1513,4722929494949835833373),(1514,563012080190619677),(1515,4612235524110300332126),(1516,8855274911783164182555),(1517,1085496717980573866),(1518,14362271834),(1519,837768498281513018),(1520,4280162600086766542898),(1521,72846488431799445993488416),(1522,810742502202261534),(1523,4722803382617142657056),(1524,1008893188419584033),(1525,1094503917571063974),(1526,1094503917638443174),(1527,121510397894802),(1528,123708548317340),(1529,1085495068646342832),(1531,1089950282781990928),(1532,123709286514844),(1533,1121531013698953425),(1534,14832705692),(1535,8633787863964255625246),(1536,968389379210018962),(1537,1085496716369961130),(1538,86869405261854),(1539,1117026313418735794),(1540,10604208158),(1541,1094498969366208720),(1542,7416311777694326096017),(1543,123709018349713),(1544,436884901741330463),(1545,1094498967956816050),(1546,1121528814205984944),(1547,102814940921886),(1548,133051511136286),(1549,4243192539750297198647),(1550,1117015863091470423),(1551,123709823328401),(1552,1085495613905100830),(1553,86867928915998),(1554,4612235521359776063517),(1555,1085491220086784157),(1557,1117015867252736089),(1558,436899197137412125),(1559,8634085150470546735193),(1560,8929233021562488823895),(1561,557128634464950065476003823750),(1562,7121294485151041167390),(1563,8892199937224012447774),(1564,9187347845151808798750),(1565,1058472916629209118),(1566,129203220439070),(1567,7084252339176946802713),(1568,896308694488260742),(1569,9150666051479267508358),(1570,1062978719843827884),(1571,1085473625149415478),(1572,1917051),(1573,900812294585450633),(1574,1121523863249158325),(1575,1121508470824566965),(1576,6789217058629136621704),(1577,1080993118353195178),(1578,9150675058121249792105),(1579,8929233055646141317142),(1580,1089988765688963158),(1581,4612231017210325721117),(1582,124806650757288),(1583,134706416476340),(1585,9039467613148895084636),(1587,4612194984015663161404),(1588,4612194984015327404061),(1589,4464630029828476837910),(1590,1080950781651591198),(1591,74959230550247482564509726),(1592,1982587),(1593,1094501713648107550),(1594,1040418382992457758),(1595,1040418383730794526),(1596,136904701386921),(1597,1053941280395296874),(1598,98967590625448),(1599,136905372401833),(1600,517972787999858743),(1601,15705358447),(1602,85765866643483),(1603,5755807521800093687822),(1604,1121528813870399656),(1605,495422349840211985),(1606,481918149437243418),(1607,517946946456313882),(1608,4243188036150669795353),(1609,16242229367),(1610,963853886832238615),(1611,495453140528185399),(1612,517946396499173398),(1613,128655343140907),(1614,1008905284121591904),(1615,544755279439118145865691332752),(1616,517946396499173414),(1617,711654509138894875),(1618,6862891406993494630427),(1619,7896044219949998620695),(1620,117657944973335),(1621,1008885483583037465),(1622,810742502202146832),(1623,1035926881885814886),(1624,6862900449932648857632),(1625,436899195593678865),(1626,132506721845393),(1627,391843957598109727),(1628,149740858133950313615905911818421281112070),(1629,869298093987987513),(1630,968389380619190406),(1631,968367938397724810),(1632,554661217604986372478236524689),(1633,423374101181284369),(1634,136905372786872),(1635,133055269232695),(1637,1053968760601706510),(1638,102266662445195),(1639,8486213926217247629345),(1640,508963386433077262),(1641,118211594313875),(1642,123709018071193),(1643,644064778452729887),(1644,963857187447382031),(1645,599227661268384919014746013752),(1646,7896048723000072126550),(1647,56825306493165181198278795),(1648,13960265743),(1649,127007552839815),(1650,963839046244343894),(1651,1044962122311016615),(1652,136347495702621),(1653,797205857883873312),(1654,851283145185796150),(1655,1121530463808970936),(1656,53332219969568),(1657,1098995969708179513),(1658,562985691509096480),(1659,1085497267669303441),(1660,129206576586894),(1661,132506923409578),(1662,7084198290483860209695),(1663,963817603619627039),(1664,123705796829329),(1665,15101198369),(1666,1094498968627724434),(1667,4612230989720387510304),(1668,9187573055923462873297),(1669,123709823656093),(1670,132506654679185),(1671,136905506693301),(1672,963835197752107030),(1673,123709286514833),(1674,132506251952273),(1675,8633553655887474974734),(1676,544971292731113504),(1677,436884902009765920),(1678,508942495779258400),(1679,136905372278937),(1680,517946946456272922),(1681,74961296887332059491041312),(1682,1121528813467541680),(1683,563012080190840864),(1684,558494184697487386),(1685,1121528813870096557),(1686,131948845293658),(1687,1049431081818857606),(1688,1080987064529297504),(1689,75264524660127665413677201),(1690,130306960687304),(1691,15436791927),(1692,37783322480813119646335018),(1693,136905372278929),(1694,954873082702602381),(1696,1085496717980688557),(1697,136905573703833),(1698,1062978719844040904),(1699,1765467133854670854),(1700,1085466478256726161),(1701,544997681681326112),(1702,2596440612436604687426136234516505),(1703,37782990610577471851388959),(1704,79171347521552),(1706,1080949679992332315),(1707,133055269265494),(1708,711631420401696798),(1709,1116971880411488272),(1710,136349911801884),(1711,3579060199205053390874),(1712,117653784223767),(1713,136128068440738034159215693611858126782470),(1714,386280816944244037240253308944),(1715,644064776640782365),(1716,316949525873647335261576888346),(1717,66497856833787026402918545),(1718,4612231007314721300512),(1719,53198971783200660266270860),(1720,134702188298408),(1721,102265185853575),(1722,133606770761839),(1723,8892109854235006476430),(1724,436899197540024352),(1725,131953878589552),(1726,1085497817760637039),(1727,837719562094108699),(1728,66498483964537087903039633),(1729,74054565611136138632970388),(1730,55617266144289887205113992),(1731,1085494517749383337),(1732,4464548950739385712671),(1733,6789217058629136621718),(1734,62870046285209169762017416),(1735,130304208887976),(1736,55616823422429918951276689),(1738,136905506594969),(1739,4464580493531110973495),(1740,8154420235271450837128),(1741,16107135088),(1742,64684505060910222651138134),(1743,7859141725703172726920),(1744,810742502202245148),(1745,1117019162029252638),(1746,7859141725703172726934),(1747,66498779238544706291048588),(1748,1080962878159519856),(1749,70728027219221609805037674),(1750,128649974784093),(1751,1099011914909302969),(1752,1121529913448792245),(1753,7084067686645966045206),(1754,864778000343506977),(1755,864793391291850816),(1756,914299450343251994),(1757,98967926169768),(1758,15436013683),(1759,6862891410292029530143),(1760,8892353066758370107560),(1761,869293696008462448),(1762,1053944577990287390),(1763,6862900422988171296782),(1764,6161933180681942270087),(1765,1094492369276207272),(1766,6862837367096501084191),(1767,16107184225),(1768,837756400431267854),(1769,128653464657950),(1770,1089973375009251358),(1771,6862891388849807941646),(1772,16241352763),(1773,16241868923),(1774,9664684048),(1775,126452226809958),(1776,1008893188419747873),(1777,67705675501939922676482074),(1778,86871888756860),(1779,3579078210303417303057),(1780,864774697848676383),(1781,711652310518341665),(1782,102264782938136),(1783,136355548946544),(1784,126454038716440),(1785,12483256374),(1786,98967590600794),(1787,1116994970222583835),(1788,5829855727767865974814),(1789,963853891463290969),(1790,123705595469969),(1792,869295894763380881),(1793,73147133381172415805235314),(1794,869298643206905946),(1795,70729023113682817101586454),(1796,66800715464475091397607563),(1797,102262903136283),(1798,123160135106769),(1799,6862837365445488795670),(1800,136355684073591),(1801,7121285486749087408273),(1802,128655343714347),(1804,134706416640215),(1805,1058470170803527819),(1806,1085496168560468137),(1808,8855401009271242760281),(1809,7896044216647773003834),(1810,4464643554371925901368),(1811,4722911475606074622008),(1812,8634085101539662078048),(1813,102264246067216),(1814,8264979067331275907094),(1816,711652313672663073),(1817,1080990366889271354),(1818,711654511353274393),(1819,67706967192906584519057504),(1820,3468253615279787155478),(1821,7121271974300937879709),(1822,1035913683047768091),(1823,128658296504431),(1824,1008923972597653593),(1825,1053968769125048378),(1826,128658296397914),(1827,1053921484755689487),(1828,1080987065535692849),(1829,8264843959342521901081),(1830,806213058883444765),(1831,8928926776787827171359),(1832,1053944577990557726),(1833,126456320450662),(1834,74961665921321318558793817),(1835,1116994970424639603),(1836,1053965470590263392),(1837,7121289990348245041297),(1838,1117024664419237999),(1840,544997681681137689),(1841,864778000075071521),(1842,7084387477404552478753),(1843,1094496219781808306),(1844,129206576095371),(1845,837749804301860987),(1846,55616380669045303061651592),(1847,56825306493165181198278796),(1848,105565599522880),(1849,8486367051903113371681),(1850,58034269170230913495998497),(1851,7084387480704832512033),(1852,62871558931738411075223692),(1853,9150125554641991589920),(1854,549504033443430435),(1855,1053968769527701568),(1857,6862625694617493258272),(1858,309521886523473348041890078779),(1859,132505379881158),(1860,1053968767246000158),(1861,133605830647955),(1862,684626314707607585),(1863,132506922918027),(1867,114362834010251),(1869,1094498418939273366),(1871,7859263322892843270280),(1873,8523364150336531513478),(1876,4243016880121228550169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2792488c3191221 0xc5442c49e585ea 0x13625cac6370ea2 0x1f225d5c3af0762) (w 0x171c5014a5194a2 0x1b240dd86a4977f 0x33ac2cb4bcf9d1a 0x285e50b87b497eb)) (q (w 0x30a63e385e30ea5 0x32ba4e6c4071399 0x10344b34c618bc6 0x14ec4e64c65880e) (w 0x178c3a84cc98802 0x1e342ea878499d7 0x354e14f89269a7f 0x1d626c9c07f0d19))) (q (q (w 0x1e226ffc7df0bc6 0x1c4270bc6330c6e 0x178c3ad4bff97fe 0x178c34c4e1f8fc2) (w 0x28264518a089c5f 0x13ca313c6270ff5 0x67c58244f385ea 0x38a671487ca960b)) (q (w 0x1ee272fc2510acd 0x178c3b04ceb99d6 0x12f617a84bc9d03 0x1f22746c3c31061) (w 0x67c3844b8d971a 0x36d66da87810dd6 0x126c5cd80c50b71 0x61617a81849d23)))) (q (q (q (w 0x3a4e06a8101025d 0x11444cac6111329 0x1dfc0dc86e89d2b 0x2f3c0de87809d33) (w 0x3a760758184837b 0x2912416c82d0f11 0x291617a8611027e 0x22643fd863d0f1d)) (q (w 0x1adc0d886d88c7b 0x1e3a44ccadd160a 0x189a56ec6f7033e 0x66c74e462792d2) (w 0x1f0c31b877e8337 0x1aa4108869892d3 0x30066698c00960b 0x2662669c4771ccd))) (q (q (w 0xbd40c3499985ea 0x399e40386a4830f 0x7e225dc2f50975 0x1f42750c15502a6) (w 0x4e40c34e299c52 0x385c51b878e9d4b 0x1f84108875a946f 0x373c69887d09c2f)) (q (w 0x373e09181729a63 0x3a9e22481cd0a05 0x3462429c2f510a5 0x6d43494eab851e) (w 0x6e43e54ead8db2 0x6b438a4eaf8de2 0x6b437e4eb18f9e 0x2ce43a84eb38ea6))))) (q (q (q (q (w 0x3ad62a485929673 0x1fda4c3c9871d59 0x1d7a756c5d90bbe 0x3ade756875d0ba6) (w 0x62253dca7b16ad 0xbd427a418985ea 0x62e17a818a89eb 0x13ba25fc2f5097d)) (q (w 0xbd424844ef85ea 0x124e17a84928923 0x1302247c2f5091d 0xbd445844c185ea) (w 0x234e17a88d29163 0x28a24e2c2f51389 0xbd45eb4a2985ea 0x29be17a8a6e97af))) (q (q (w 0x243a566c2f51599 0xbd4531490f85ea 0x7617a801c94c7 0x2de252ac2f514a9) (w 0xbd45c24b7985ea 0x293e17a8a4e970b 0x281a643c2f5190d 0xbd45214a0785ea)) (q (w 0x27d617a89f49487 0x1a0a4eec2f513b9 0xbd4243468385ea 0x35a617a8d68890f) (w 0x3532661c2f51985 0xbd433b4d4d85ea 0x383e17a8e0e8cef 0x344271cc2f51c71)))) (q (q (q (w 0xbd42c54d1185ea 0xbd617a85e88b17 0x1fe22f4c1390981 0x4f40c24eb98c6a) (w 0x186c1f484be9d77 0x3af46b384209d7b 0x6640e78713027a 0x1bcc261843b10b6)) (q (w 0x18dc3c587bf16ae 0x359e552894b0ff2 0x2cb275fc37f0e25 0xc9c56f4b2d8a92) (w 0x3b0609d818695bf 0xc0437e4ec3833a 0x18dc3be43019952 0x18dc3a54ec58f66))) (q (q (w 0x18dc3c24ec78ec2 0x133c50a4ec98fce 0x3b3607784909d97 0x372a767c2a710e5) (w 0x17cc2fd85c70456 0x34945e2854704d6 0x15cc29d8596978b 0x1c5c31b87008a77)) (q (w 0x3b465098ec69a4b 0x17cc2c985c51a69 0xc2c15c8ed09a6b 0x13742e285f70b6a) (w 0x34944fb84011606 0x34d429e8b571d8a 0x16d2768cd671296 0x171423b85f71302)))))) (q (q (q (q (q (w 0xed420089f69303 0x14f476881cb1302 0x252c6b38d350a92 0x26066b38bc50a06) (w 0x2f164bc847310cd 0x11dc29d89f118b9 0x137475e89a30b8a 0x2f14692862d027a)) (q (w 0x152428188230986 0x26040b18bfd1a6a 0x18b66b3894b12d2 0x108404c81911bc9) (w 0x302c1da8a1b139a 0x14f4281862d0a22 0x252c0b18bfd1a6a 0xf204cc6371ace))) (q (q (w 0x7640ea85470776 0x2c0c24b403d96ae 0x4f475e416392e2 0x26437b462d9a4a) (w 0x140c411803d0c6e 0x349204cc94b1302 0x1d4371819916fa 0x27c44bc865893e3)) (q (w 0x18b24f8c5030842 0x27c450d895b031e 0x208c01e80990dc6 0x130c6b389810a06) (w 0xf621d89691296 0x80c11589b90b35 0x18b607281888133 0x260637683630edd)))) (q (q (q (w 0xf42a38b2910bd 0xe844e683b493e3 0x2f1662e89a310b6 0x268c692c5730a21) (w 0x2ca426e85970a7a 0xa9c4e681db09f2 0x27c46878bc510b6 0x252c6b3803d165a)) (q (w 0x2f166438dd693e3 0x2952562cac50bed 0x1c5c37f8455099e 0x1b1a643c7070db2) (w 0x27c464386e9136a 0x6640e781db03c2 0x6145118ca4936b 0x76c4f88c87194b))) (q (q (w 0x1da269ac199039e 0x44c36b49b5936a 0x115469a80ed0d6a 0x76c0e78c87136a) (w 0x144076c9f103c2 0x245818b82936b 0x11942208a9d000a 0x78c0e785f708f2)) (q (w 0x273426e4441954a 0xe7c2204a9d953a 0x27c42ce89b50936 0x26d61cf85f68883) (w 0x1674063846508f2 0x26d25c1c44113e2 0x108450d83f51002 0x27b40868009011a))))) (q (q (q (q (w 0x11040f181e1039e 0x144c0ed8bfd1706 0x167421d894b156a 0x3b6076805113e2) (w 0x1a82220c0790311 0xdf4076480199b2 0x25740408b8a81db 0x5241be8774936b)) (q (w 0xa7c14582ff0316 0x85c299853d0fe2 0x30641e287bf0c52 0x26d4357895d00ea) (w 0xbfe7568cc71926 0x5243e68e4f1449 0x1dd46b984ff02ee 0x17dc1be839f072e))) (q (q (w 0x287470c897308f6 0x306421183ff076a 0x3940858107004e 0xf143df8ae5166e) (w 0x26d67568c93198e 0xc4c29e882b0fe1 0x30643698533034a 0x42c083802d0f16)) (q (w 0x3ab430e8b37136a 0x20ae6498cc7078a 0x1faa4dac4c90ff1 0x324c4158b8b07e6) (w 0x31e417f47eb998e 0x1fac4ae80891d5a 0xbfe6498cc70006 0x1e2c24f80e51985)))) (q (q (q (w 0x20460c86af05fe 0x1fac4ae83c50112 0x2e2a17fccc71926 0x257417f882b9146) (w 0xbfe6498cc70fd6 0x5d23f5c4c309e5 0x2a8426049ed80ca 0x2e0e1aa8b4c9543)) (q (w 0x12d625884b50cdd 0xcca643c61d0729 0x4f40cd4c9385e2 0x33661bf878a8337) (w 0x62269ac1390309 0x23343794d6780ea 0x375e0dd88069ae7 0x62270cc0810845))) (q (q (w 0xfa44694e4f8356 0x3ab603c8e4e91a7 0x17ec2fb854715c5 0x11b405c866a95c7) (w 0x11d4057866a8173 0x6c10e8258815f 0xa2c14480b10096 0xe4c16e8189030e)) (q (w 0x151c2cc401b872a 0x2c62698c248097 0x96650f826b1381 0x1eba23ac5731829) (w 0xbd427a466b9742 0xbd631186290c3a 0xe3a75ec2ff0eb9 0x192c0fd830d06ae))))))) (q (q (q (q (q (q (w 0x834107823b0482 0x65a768c28b0512 0x1abc0a78ed3810e 0x6640dc86f30382) (w 0x19ea76ac1ad0e26 0x28a76bc08300fe 0x3740b48ed991d2 0x16042914edb825e)) (q (w 0x3b6c76fc7f11dbb 0x54433d80351bb6 0xe0476a8ed7032e 0x70435786431d7a) (w 0x6fc36981b90de6 0x3b560cc81ad0e26 0x190c76dcebd0a45 0x3b62770c7f10b02))) (q (q (w 0x1fda76cc12101ba 0xa3c09385f7133a 0x1fe421f80a70146 0x3b640ba81730732) (w 0xe043ba8ddb1dc2 0x3b5c33d806502a2 0x1d7476a80ff0206 0x1c4c36986f30d5e)) (q (w 0x6b40df81b90382 0x129c277499d8332 0x250458f4ed58c76 0x5b61bb837502da) (w 0x250675e863f1db9 0x2c7a66cc99d19b1 0x36c0508e010556 0x1fc276bc1210246)))) (q (q (q (w 0x25063c582b11282 0x28401c81271519 0x1540aa8ddb1282 0x1abc369878b00ca) (w 0x2a361928b1e9283 0xa94770c2ab026e 0x3b82771ced70142 0x3b86379816900da)) (q (w 0xe8c546c32b1519 0x5b4771806d1dc2 0x250433d80270042 0x1abc369878b0186) (w 0x8409b416d8de6 0x250601c81368043 0xe8c1ba816f163e 0x2c7a770c06d151a))) (q (q (w 0x3b84155809b18a2 0x3b86379806d151a 0xdd458f82ab1add 0x3b8476b817306ee) (w 0x20433d4d6f8de6 0x3b5e01381370176 0x3b5a770c1490315 0xe8c1ba8b1f0072)) (q (w 0x36c58e4ed7951a 0x3b5c04a82ab163e 0xddc6e78e00812b 0x5b46b7809500da) (w 0x68436986af0de6 0x336438981a70356 0x2564ce878b0332 0xed44278ed50f5d))))) (q (q (q (q (w 0x1fdc0558427080e 0xcbc261847f0252 0xddc700817902e6 0x2c7a0b6c2a500da) (w 0x5b454680db158e 0x5cc01c8e02958f 0x5b45468ac7025a 0x5bc72d8b1e958f)) (q (w 0x2c7a58eca8d01b6 0x4b401c809b1c76 0x5b45468ac7163a 0x6ac0d086af0de6) (w 0x1e2c0cc837f0e26 0x389a0b6c095133a 0x14cc25387e318aa 0x228c01580290f5e))) (q (q (w 0x2ac02a899f0cf6 0xc2c09480d50142 0x3b5233dc7f70fe2 0x1d40c54ac7884e) (w 0x2b1c09c80a7163b 0x101424d87af01f6 0x2aa563c17d0986 0x4a406e867b11d2)) (q (w 0xcbc3fb863b158e 0xa9403683771c02 0x2c7a33dc75d0406 0x2a341ba816b1b22) (w 0xaac6c58b1e82d7 0x19ec546816b0746 0x6ac0d086af0de6 0x2544ce878b0332)))) (q (q (q (w 0x26743c58ebf02da 0x1b4c0d38ebe812b 0x2564ce878b012a 0x1f320b5c19d1d7d) (w 0x1bca0b6c0951a06 0x1abc27f8b5702d6 0x66442f816d089a 0x1fe20b5c0950f9a)) (q (w 0xdf43ba8ebd1712 0x5ae0b587f10b02 0x3b6a0b6c19909fd 0x19ee3c587f90c6e) (w 0x1c4c4cec43519a9 0x6d43798b570352 0x5ac3c580950f9a 0x2046c64a8d8d5e))) (q (q (w 0x31566ed8edc958f 0x1bcc0cf87130702 0x2543e68ebd1bfa 0x5ac3c587f90c6e) (w 0x11346814637951a 0x2543e686370fe2 0x2543e6816d151a 0x18de3208edc82db)) (q (w 0x2a3627f8ea716ad 0x3366032815102e9 0x1c4c3578a8d0de5 0x1b4c0d281bb0362) (w 0x1f340b5878b02da 0x154a04ac199012a 0x2cac3f8416b840a 0x2a3614e801a82db)))))) (q (q (q (q (q (w 0x35be3d780fb0eb9 0x1b026c5c63f1a99 0x2d9c2124d8d8346 0x36461db849296cf) (w 0x31aa6e7c4550975 0x109c5c24e0381de 0x42c08487229c4f 0x182630485229c77)) (q (w 0xf42ce8ab31295 0x396e4328a370c7a 0x27dc4b483e91b9d 0x130c55a8e5b0a8e) (w 0x167430d843b1296 0x219431e8a37007a 0x10ec43249699d8a 0x325c76349f7946e))) (q (q (w 0x2acc29b8ec90c3e 0x2a9455a8163076e 0x18f401e859d12d2 0x21944fb84fb146e) (w 0x58e57f874a807b 0x24741da8a1f1415 0x3244360463d914a 0x152457d48658e96)) (q (w 0x27de1608a1292d3 0x2cea505c2c10ee5 0x25a42fd4a3787d2 0x17f619485fc92d3) (w 0x148a29ccb430a71 0x1e40c34ab3807a 0x202e665880a95f7 0x22de27988b70309)))) (q (q (q (w 0x254e4a98ca50ed1 0x28825a1c60b0a45 0x377c3f34c97834a 0x297e2838a5e994b) (w 0x1c12245c48b0309 0x10fc2cb4ccb8702 0x377e41e85229b9f 0xe0438281ad09e5)) (q (w 0x201a72dc643084e 0x3afe1c28ea7807a 0x3b163828801030d 0x332e67f8ccb00a1) (w 0x1df467fc37d00a1 0x217c0ac4ccb9996 0x3b266658ec49d8f 0x2a40b48027025d))) (q (q (w 0x1eb276bc0350156 0x298409a4ee3853a 0xd409c8ccb15a2 0x1444b5870519ba) (w 0x1df401e8dfd0f4a 0x2ac4748ee294c3 0x337401a80dd02d2 0x2b440974ee3851e)) (q (w 0x332c3be8a611dc6 0xd44b581390e0a 0x37f43d2805119ba 0x1eb2530c05106fa) (w 0xdcc6ce4ad19a96 0x36760e88a6099bb 0x1c14665862d025d 0x23a45684ee380ea))))) (q (q (q (q (w 0x8ac05587b115a3 0x7f409a80650662 0x1df43a78ccb022a 0x35406e805106fa) (w 0x3b960e880391dc6 0x2b4405583e71a79 0xcc411582330f62 0x3b94013802b026a)) (q (w 0x1d3c6658ee301ba 0xdf43be803903a2 0x11140554ad180a2 0x17ec43e444580de) (w 0x8bc3be8ccb1656 0xd543f581769a7b 0x8ac05484270722 0x74466581370616))) (q (q (w 0xf401c8dfd0f4a 0x3674028837d0efa 0xf6c01947eb95a2 0x19403781fd076a) (w 0x48c11582250142 0x35406e803903a2 0x8dc037898c9dc7 0x4540168d3d0142)) (q (w 0x23a43d68ee3026a 0xe4028837d03a2 0x1fac06a80dd15a2 0xed401783e69a7b) (w 0x194037813503fa 0x2a4051822b045e 0x1fac06e80d51a7a 0x25ac01c81d115a2)))) (q (q (q (w 0x1fae41280a287cf 0x18420083b50076 0x37406a885d0492 0x3374036817302f2) (w 0x744530805107ce 0xa3c72d80a895a3 0x332c074887d072a 0xf40bb84c30f4a)) (q (w 0x1c9c06d837d0efa 0x33740e88dfd14c2 0x34f6568805107ce 0x11dc17b8127019d) (w 0x34f401d83b508fa 0x103c032885d058e 0x1c9c06d817702e6 0x1441f38cdd15a2))) (q (q (w 0x13ca207c1d114c2 0x130c0178ccb11da 0x1c9c07487b10c76 0x5dc207803500da) (w 0x33740e88a6102e6 0x37f43d2805107ce 0x1c9c03687ea8c77 0x18ec530c0dd01b6)) (q (w 0x103c01a81d107ce 0x4bc0e88a608c77 0xf9c20780350c76 0x332c316440f83a2) (w 0x103c03a896b0e0a 0x74458a81728c5b 0x103c02883e719ba 0x20442e43e78c5a)))))))) (q (q (q (q (q (q (q (w 0x36741f380d5010a 0x17943ac43e7881e 0xbb4626440f8f56 0x34345e386a08c5b) (w 0xd54695862d0e4e 0x178c45087ad0c3a 0x32c100462d8e0a 0x257c67189d115a6)) (q (w 0x4e476489d3087e 0x18ee1c087ad0bc6 0x17c212852b0be5 0x171c5b98253147e) (w 0x17142f9485d840e 0x2b9c63e88250a8a 0xbe414349d38492 0xa74314861d072a))) (q (q (w 0x97c1328c150f5a 0x1d3c41e8d371996 0x14411c837d0efa 0xbee17d8c8685f3) (w 0x1a8414d8a3f8882 0x217417c825313a6 0x331c41e8d371996 0x1df41c087050e9e)) (q (w 0x2b3a129c05106fa 0x2afa17cc28f0536 0x18b41a98a030b56 0x331c41e8d370f5a) (w 0xdf43be83810e9e 0x299a316c25300a2 0xf9c36249d39996 0x1b9c526880114c3)))) (q (q (q (w 0x17c448183690036 0x16ac43f8aab0ada 0x1e4439287a713a6 0x188c314861d1996) (w 0xe04382883d1a6e 0x331c028837d0efa 0xf9c37349038e9e 0x29345e988010d8a)) (q (w 0x1e4439287a70036 0x18a430e874f1996 0xdf43be83810e0a 0x299e17c89d380a2) (w 0x1df417c890306a5 0x1d3c2f1805106fa 0x18b4129840f107a 0x1874665862d1706))) (q (q (w 0x94e028837d0efa 0x2b2c43f89d30f59 0x1df417c8cc71a6e 0x1d3c2f1805106fa) (w 0x178c53342f9907a 0x94c31d837d0efa 0x331c69b883d05f2 0x94e3d980510e9e)) (q (w 0x36c217cc42d09e5 0xdb4393462d864e 0x324c2fd436b86d6 0x1804291463b8be6) (w 0x274e31985229207 0x2d7217cc63f05f1 0xa7464b463f9996 0x332c52686c494cf))))) (q (q (q (q (w 0x2aee21e8aba9557 0x2982567c5ff0a45 0x1d3a530c6e70626 0x2aae67f877d1556) (w 0x2aac1f38bd30dcd 0x33fc3be803d1996 0x200400d4aab8f66 0xf43be829d1556)) (q (w 0x1e9c4b5870519fe 0x160466587910e4a 0x2b461be877c9557 0x332c3be887d1199) (w 0x7547634b158bce 0x2e0e09c8ec496bb 0xf9e1f3892b0d41 0x332c3d28e2509ee))) (q (q (w 0x1df43a7831504a6 0x13de3738c5919fe 0x332c22688070d41 0x1e9405884f697a7) (w 0x1ecc55587ad17a6 0x1d3c18a803d1aae 0x2c662c8cff0efa 0x15cc3938eab1b0d)) (q (w 0x332c18a80b11482 0x1df401e85150a26 0x1d3c55587ad19fe 0x29061c08b8289ef) (w 0x1df46658ebf0d41 0x33943d24b8399fe 0x27042b58bd30c26 0x144c5c189d1182a)))) (q (q (q (w 0x1df401e8d570f66 0x1ec455587ad19fe 0x16ec5014b8389ee 0x1ec4662830b1706) (w 0x144c55587ad09ee 0xf4129824489ef 0x21f462c80b11226 0x2aac3d68ccb0f62)) (q (w 0x2c667f877d007a 0xe4c1ca836914c1 0x280a489c74f1996 0x2c429e85fb05e2) (w 0x2aac3d6851309ee 0x332c5a887a28163 0x1ecc21d87a5084e 0x148a27bcaab0f5a))) (q (q (w 0x1e9612987a39aae 0x33fc55f863f0ef9 0xa3c3d285870f52 0x2c455587ad0b32) (w 0x161429140b189ee 0x94c43e8cda89ef 0x2c429e87b10a6e 0x2c667f8aab0f5a)) (q (w 0x2c43d485870f45 0xdf401e40b184a6 0x2c602880b10c7f 0x1e8e23b80cb08c5) (w 0x18fc66585491219 0x1df40288aab0f5a 0x243630084f68f4b 0x1df43d98ccb1199)))))) (q (q (q (q (q (w 0x1e946798cdd0dce 0x1e9667f835500a2 0x1b9a530c90d0f55 0x1ec41b58cdd162a) (w 0x1443d488a10a82 0xdae3d98aab0f5a 0x14431f8ccb1a45 0x21ca55fc35519fe)) (q (w 0xed413388c707fe 0x15242a385c50e4e 0x2aac3d687ab157e 0x240c3d282f30162) (w 0x18fc129836b0b0e 0x1eca1b5c0510f66 0xf9c37347a5962a 0x1df43a78ccb0f4a))) (q (q (w 0x24e405b82c487cf 0x2bf45a98663030a 0xf9c362830114da 0x1c943d383810e0a) (w 0x94c19c874f1996 0x1ecc31f80b10b3a 0x21f43be87b100a2 0x1eac2878d40858b)) (q (w 0xf9e2c385850f52 0xd42162ccff0589 0x102c1394663965e 0xed4125857310e6) (w 0x198c2e385c50e4e 0x14dc02880b104a6 0x1eb42a3854906d6 0x22843a782110b0e)))) (q (q (q (w 0x94c5308aab058a 0xdae02887b30c7e 0x198e2c38b2f16e5 0x1b9e1088587165d) (w 0x2f6c392c9030f55 0x198c3938dbb0dce 0x1d3c45085870422 0x1ecc31f80b104a6)) (q (w 0xdac117853700a2 0x20a21b5caab0f5a 0xdac16246638b0e 0x14431f890c858b) (w 0xdae3d582530f66 0x2c43d4850f0061 0xaca373c36b058a 0x18fc10282071226))) (q (q (w 0x1df414780510f66 0x29041a942b399fe 0x198a3d2cccb0e4f 0x274414787a50472) (w 0x88c29847a58f5a 0x2c43d486e70a1e 0x1e921b5c36b058a 0xa3c31f8ccb128a)) (q (w 0x14455582b30efa 0xace3a7836b19fe 0x249c373c96b1001 0xdac15982c91a92) (w 0x1eb4058874f051e 0x1b9a159c0511556 0x1ecc31f89271226 0x1a821b5c74f00a2))))) (q (q (q (q (w 0xdac14d86a1996a 0xacc1628aab0f5a 0x23721b5c05115a2 0x81410380310a1e) (w 0x143c1ed8c128dcf 0x9bc393474f9032 0x332c3a788dd04ca 0x9962cc85950812)) (q (w 0x94c1f385730e49 0x2c402887b30c7e 0xb1455587ad0b2a 0x279c2b442538566) (w 0x206428789e1082a 0x23c132825311ba 0x16642ca840900a2 0xacc1b587a90dce))) (q (q (w 0x2aac3d680b1058a 0xb1455587ad0d42 0x225c38a40b18566 0x5411f88f684a7) (w 0x6140c38c8d008e 0x128c252866e808f 0x9961c28ab2847f 0x5d2159c8870ebd)) (q (w 0xdfc01e42c58816 0xf9e0b287e886d7 0x1dfa251ca6b0979 0x133c37746a19546) (w 0x358438346e78fde 0x1d8a392c9d70922 0x1dca393c777062a 0x1e023a7c7bd0292)))) (q (q (q (w 0x9bc4dc47a59bd2 0x1ec62ef85228f53 0x3af23d9c4ad1d99 0x52455048018bb6) (w 0x161c33d48299446 0xfa441487be90fb 0x21f41bf87130eea 0x1f8c04a84211bb6)) (q (w 0x354a414c423078a 0x161c293487d80f2 0x331429b87e30422 0x225e75e832f157a) (w 0x1bcc3df856b1335 0x10ec17e83a103ce 0x1fe444b8c3110b6 0x216a0f3c37f0eba))) (q (q (w 0x1b4c3e6889783c2 0x79c3fb84ad094e 0x1fdc31887f883cf 0x79c75c87cd13e2) (w 0x12b62b8863c83cf 0x1fe231ec4c90f7d 0xe043ba809510b2 0x1e2c3ae8315007a)) (q (w 0x211c3fc485986fe 0x25422686af0536 0xdfc3c583810eea 0x1b4c5c886f29143) (w 0x25428181cb038e 0xf41c087750eba 0x2286450837f0f16 0xe046ed837f0cf5))))))) (q (q (q (q (q (q (w 0x1f8c31e890e91ef 0x1fe41ae88f70b0e 0x1e2c1c08775012a 0x1f3442c87f706fe) (w 0x349c3fc463d9142 0x1dd404a863d0fe2 0x18f61bf878b0702 0x18f438981490f7d)) (q (w 0x1dd413b87f890b3 0x1efc04a863d0e26 0x39407d866a9143 0x23de07d84928cd7) (w 0x18c43f889f10fed 0x76c42d49038c66 0x78450386d2921f 0x1fc448786f310b6))) (q (q (w 0x18f43898edb0b02 0x1dd4450878b0eba 0x1bcc48187f88de7 0x1f3475c8ede8de7) (w 0x1cda379cebd0de6 0x108c3d783b703ce 0x1e4357843f1052 0x1d7431e871300ea)) (q (w 0x1bcc450878b0eea 0x79c42c818683cf 0x1dd431e8713012a 0x79c6ec877483cf) (w 0x1bce1ff8a8e83cf 0x1c4a0f3c37d03cd 0x744606463d8c7a 0x20a629b8d968eeb)))) (q (q (q (w 0x5ca42cc0790035 0x20944ab48a182a6 0x244e0ee80aa9207 0x1b324a2c8030a45) (w 0x255e38687c7034e 0x1c243d2c1a50f49 0x1a3a4b5ce630d92 0x17fc369499b8952)) (q (w 0x177475e49d18dae 0x29866d9877c9483 0x1bb43548369178d 0x29ae01e87850fce) (w 0x1192536ce210f95 0x2a862fb8a8f88f2 0x1c02551c3f10acd 0x1c22555c711169a))) (q (q (w 0xda45554abf9846 0x2aae38086d90e2e 0x36d426f815513d9 0x2afc2794ad18332) (w 0x16043e54afd8e12 0x25741f98514962b 0xda43484b2f9292 0x1bdc76087169707)) (q (w 0x18443da4b918ef2 0x303631a871697a7 0x301409e848b0225 0x301626484868917) (w 0x4e40b9806d1351 0x48c1b981850312 0x43c07286fd024a 0x5cc01088749827))))) (q (q (q (q (w 0x1faa010c10f03a2 0x3540908115004e 0x1b40e8802101ba 0x150c0ac4021821e) (w 0x1d6c50787530bf6 0x304c0108699198a 0x175c3af8d3706e6 0x1d6a2a1c5e50906)) (q (w 0x7543a98cc5141e 0x304c01086990a86 0x175c2f2875f021e 0x861b984831a6e) (w 0x283c3ad889504b1 0x28ec49845438992 0x20944d784d890eb 0x1af40e88da502f2))) (q (q (w 0xc2c16e81fb063a 0x1d45958b4d052e 0x6140c481390286 0x1a6403688750eb6) (w 0x1bf412a8a410a86 0x1c643a685d70ebe 0xdcc3aa84831a6e 0x21dc24586df0042)) (q (w 0x12242f28753007a 0x862f287530992 0x26a212acd0904b1 0x1bf465481871bfa) (w 0x2a3216ec4830bca 0x1bf431482dd0306 0x1d6c3aa87190e9a 0x1d7c2418d3704aa)))) (q (q (q (w 0xb762f28a410bae 0xb740c48ac91351 0xf437e86df0042 0x8643b848b0bca) (w 0x14f446e828f0035 0x175c3af86fd0c52 0x143c3aa87190e9a 0x17942418d371482)) (q (w 0xb74546875a85bb 0x1c643a686fd0c52 0x372a16ec5e50eaa 0x290416e8b731402) (w 0x120c69b85d70ebe 0x34ec4d442dd8bca 0x2d540798184863b 0xd9c00b81fb047a))) (q (q (w 0x1d6400bc39306ca 0x1784520862917da 0xa743aa87190e9a 0x120c69b85e50eb6) (w 0x17843148016847b 0x17943aa87190e9a 0x10345754017853a 0x54c06083b504e2)) (q (w 0x16e45168d450726 0x279c558824f03ea 0x5c207850f18a6 0x1f414e823d042a) (w 0x86c2a2831d0eb6 0x34dc2eb875f1482 0x24ba00bc5e50906 0x3a8423183c90766)))))) (q (q (q (q (q (w 0xd4a11ec15502a6 0xb2403a823d10ba 0x33b45b9850f15a6 0x34dc16e801716be) (w 0x120c37e875f0dbe 0x8452085d70bca 0x5e43b848b007a 0x862f98bfb16b1)) (q (w 0x5e2f280170e91 0x8f621283ff0845 0x1f2c138c7fd1105 0x1a2c318874685bb) (w 0x12262538e24863b 0x3712245ce191151 0xcac1d144d986fe 0x67434e45438556))) (q (q (w 0x1a2e4c386e30e02 0x1f423fec37d1065 0x27ec300878f035a 0xbfe2ef82fe90bb) (w 0xf243bc3b3156d 0x10d409540ed81da 0x1e9608b87a48257 0x33622a1c1dd0a85)) (q (w 0x15fc4284883838a 0x22562e9890490a3 0x214a2b2c3b10ac9 0xec450848dd834a) (w 0x261e2c3891e920b 0x2624f3c3af18c9 0x177430440998466 0x27ee066849a8c13)))) (q (q (q (w 0x3b5a508c5dd0921 0x178c4c94a4183a2 0x19063208a66951b 0x122a481c3b11205) (w 0x69c6a6448b8006 0x19de31c867694cf 0x1c9205cc3a90171 0x190c2c547258906)) (q (w 0x2ade0e88ed88b17 0xe4a555cd311555 0x21421c9c385007a 0x17fc44a48518baa) (w 0x27ee06289fa912b 0x362a33bc5810ced 0x17743924ad3834e 0x2aae6da8aaa8e4b))) (q (q (w 0x1a575c6dd0161 0x236a5a6c32b064a 0x21d660a89c110ea 0x108a306c60d0f0d) (w 0x24cc37e48db9ace 0x2fee4128b869267 0x1832609c107166d 0xa8a306c83306fa)) (q (w 0x1302151c6530cc2 0x18c43584653827e 0x18c43bc46618d66 0x3940c54c318eee) (w 0x1c5422a8894989b 0x67437448958e0e 0x1bdc31986f098a7 0x1f444f287b498b3))))) (q (q (q (q (w 0x1f44302876a98cb 0x315e27a8c56990f 0x12a46fd84c90d8d 0x323624184f509e6) (w 0x1b22649ce650ed5 0x1d82654c1b31c96 0x331e3a88cb58c06 0x336636380eb0ea1)) (q (w 0x5840ad804f02f9 0x9b6136817682b7 0x336e35f83210eed 0x4cc09881dd007d) (w 0x33762ec85228267 0x16e2672ce2f0d51 0x1e3a679c45f13f6 0x94267fc77f0c06))) (q (q (w 0xb342dc4ccd999a 0x1540b042cd88be 0x303660687089a13 0x1992630cc6116bd) (w 0xc241838d2385b6 0x351674087e69a7b 0x1c526a6ceb10f19 0x1c9c3a449339266)) (q (w 0x1e2418a87f28e4f 0x3ac5124d538eb6 0x1d242f1876e944b 0x362e0808e6c9aaf) (w 0x1e126cec1d11d25 0x1e3c3a5877f1a9e 0x283c6144d4f8f02 0x35146758e1f19ca)))) (q (q (q (w 0x36c608080ce9b4b 0x22bc37083690ef1 0x84465a88e2915f 0x56c0bb4cb5994a) (w 0x1c0426f818882b7 0x1d432c815d104a 0x117c22c8425083a 0x36ce24f80e5092e)) (q (w 0x15a26ecc075130d 0x26f26c7c5611b1e 0x29605380a503a2 0x280c0958b2709f5) (w 0x21de29e843b10ee 0x2c9e3c4857f0f09 0x37a63fa857f0fcd 0x214a6fdcc2b091d))) (q (q (w 0x6d43524e2180ea 0x6de0db86eb0f02 0x363a717c37f0df1 0x3ad2500c50f1402) (w 0x171c1a84e4b8ae2 0x1b8430286f69cb7 0x39962e283b49cc7 0x363a736c1ab15f5)) (q (w 0x2f4c6494e819cb6 0x2f4e7388ded037e 0x3aae3bb86110f81 0xeec48e8e9712c9) (w 0x1c4c2618c6e9d63 0x228606a88a09d6b 0x27aa75cc5bb15b1 0x3a5c4354ec58582))))))))) (q (q (q (q (q (q (q (q (w 0xf1450e847702ba 0x108c20089609d2f 0x31b2200c15d0842 0x394449382cd108a) (w 0x249a728c0750b12 0x39443888597051e 0x3946288870d00ea 0x20aa763c9f104a5)) (q (w 0x1bf42f1870d1d2e 0x15962b284009d93 0x108c21a8b031439 0x15946d183c512ba) (w 0x22322b2c87b1d92 0x2bce610887b15e6 0x3b1c579858513c9 0x31cc2ce87170e0e))) (q (q (w 0x12342b289d295e7 0x302457985658e22 0x21ac23049d38e2e 0x118623b8b0302ba) (w 0x2bce1be86370e01 0x2bcc22a8a550dfd 0x118436c8a1d0e0a 0x2d5c3838c090986)) (q (w 0x1c444e98c190e26 0x274c55a8eb488c3 0x1662579c71708c2 0xda460b4245848a) (w 0x1c5462d86ff15e6 0x274c3898461156a 0x2d5c36c87170e0e 0xd8c6518c8e88c3)))) (q (q (q (w 0x1c5c383837d0dfe 0x1bf43898b570db2 0x30242c3852293a7 0xf4230870d1002) (w 0x161c386480193a6 0xe7c61e8ab293a7 0x33245f24af39812 0x17142e38549076a)) (q (w 0x274c57985f70bf6 0x1c02579c80108c2 0x2f942618ecf14ae 0x17ec2dd85c70a92) (w 0x1b6438b8c090bee 0x268c2ce8ec716ae 0x2bcc40084610a22 0xa9c3804a5789f2))) (q (q (w 0x171c612859b17ca 0x1bf22cdc5bb0be2 0x166c4e184011ca2 0xed42068a570132) (w 0x13e457985111346 0x1b6438b8c090986 0x216c400846116ae 0xda460b86fe8133)) (q (w 0x302426188ef0c32 0x3b1c5ab86d90e2e 0x259c2b588010b3a 0x216c27c84610132) (w 0x302438b88010aca 0x100619283a28133 0x11863b9857d0ee1 0x12f209fc13f097d))))) (q (q (q (q (w 0xbbc09744f9827a 0x328c3704565826a 0x166e6428769027a 0x17c63a581a90d31) (w 0x23be3bf81a90d45 0x1bc252bcd7f0ea1 0x217a579c711033e 0x3a8c435485f83c2)) (q (w 0xeec56d4c179046 0xafe07a82be9833 0x876110821d0a49 0x12a110c3b30959) (w 0x3b02025c3b5123a 0x143c74544ad80f2 0x116465e8a2c9843 0x1e341ae87fa984b))) (q (q (w 0x321670e8dc098e7 0x328e1218d390a45 0x184a65ecdaf0bed 0x6e43604cc98c6a) (w 0x1baa6bfc6b50d92 0x378c3a94da38362 0x370612186629b5f 0x2bc2057c3d9015d)) (q (w 0x41c39143d98862 0x129c2474af18202 0x394600286589bc7 0x2d540a4865f048d) (w 0x249c0c58257028e 0x1d43a580fb130e 0x44390877b0aaa 0x1df43bf8e510e02)))) (q (q (q (w 0xa40158beb0f0a 0xa60158027093e 0x6644b58d011131 0x1d404681890057) (w 0x1c8c0848af10e02 0x117c24d80e50052 0x14a2123c0290e46 0x2e9232fc2110b0e)) (q (w 0x24943c2877b8b0e 0x1d2c2f182470422 0x1646d983b70f0a 0x91a014c029011a) (w 0x3222014c0290102 0x88e5db8c150446 0x1c42123c2351a5d 0x1df63c486ad0352))) (q (q (w 0x36322f8c5f10df9 0x1a3a578c69d16ba 0x2bc40d281a916ba 0x2d5606a812e95e3) (w 0x2f825d2c4551329 0x3b525f0c5bd0582 0x129c7134d2f8992 0x36ce01a8dc89b1b)) (q (w 0x41436084b71709 0x40c0cb4dc98f1a 0x129c5c24e278106 0x216614d8858970b) (w 0x39463f383690dd9 0x1edc3ec85a10f4d 0x1476638851d0a2e 0x1c422d0c5871359)))))) (q (q (q (q (q (w 0x21b23d3c6ad00f2 0x12041da4e8b87da 0x1f42240c8410bee 0x3a8e3b587cb1a4e) (w 0x226268ec30b1a39 0x240275ac199177a 0x9dc3dc4ec7804e 0x10340bc4ec98e1a)) (q (w 0x1b5a038c07104e6 0x159a139c6c70c06 0x1fba766c3f315ce 0xfbc7434ed78c6a) (w 0x3b6624b8ae308f2 0xfbc0338ae700c1 0x36d2033c08112be 0x226634588991576))) (q (q (w 0x1cfa4afc1991785 0x174c4fa473f876e 0xf9411a855293eb 0x3b6e21f8ec695cf) (w 0x27d62c089f50de9 0x25fe51a897f0b69 0x1e3430e8c730721 0x34043584c738bb2)) (q (w 0x6c40dd88910dea 0x6c60cc85d9037e 0x179476fcba10161 0x54403f81969dc7) (w 0x414771883e9dcb 0xdfc3c681b10daa 0x6c62f280b10bb2 0x179405881051741)))) (q (q (q (w 0x12545cd4ee3907e 0x14e46394ee7973e 0xdfc3bb81b11dc6 0x1c540d8c5d90702) (w 0x31745db4c738bb2 0x2a541da4bb783e6 0x8f41da4ee3979a 0x3bae1e28c169dd3)) (q (w 0x2c47758a3d1239 0x28f62ef8ebd0bca 0x126c48e85c5103d 0x33ec7258dba9ddb) (w 0x17142e383b5139a 0x328c3c2481f903e 0x188c314861d054e 0x392e1478a3d0bc6))) (q (q (w 0x16de2fb8af90b6d 0xed46578e4b1399 0x15242db85c50b8e 0x207c6ff85111316) (w 0x125c24d83bb0fce 0x28f441f85e31dda 0x2c42ef8ebd0672 0x2654386481f8bca)) (q (w 0x3ac458184210112 0x116448e88230ce2 0x33ac40f845108be 0x3af42f280b10986) (w 0x207e51e85e30bbe 0x33ac0448cb30e19 0x13ec2108ce50f8e 0x28f421883ef00ce))))) (q (q (q (q (w 0x22ca40fc81f0bc6 0xed4459c4590b8a 0x25961f989651317 0x11642e285b70935) (w 0x207c4b2851115ea 0x177c75e85e50162 0x16de51e883f0672 0xed44118b190ce1)) (q (w 0x94240fc8b3123a 0x10c467d83ed0a76 0x27bc6798670939b 0x207c4e685110862) (w 0x2c419c85b70bc6 0x20fc2ef8ebd0bca 0x171c65e4cf3947a 0x15242cb8e4b195e))) (q (q (w 0x1f9c6798aef0806 0x27342888dff0862 0x20fc2db85e3103e 0x3af42f280b10672) (w 0x25a22dbca3d0bbe 0xdfc3c245498a92 0xfcc517481f8382 0xf8428883ad1046)) (q (w 0x32f44d385f31632 0x3af42f280b11306 0x20fc2db83390bbe 0x18744908b1a875b) (w 0x16ec2f187e70c46 0x3af441f83ad0b8a 0x276c3e349218bbe 0xeb42dd8ceb1242)))) (q (q (q (w 0x187431185e30fce 0x2ca4660880e9243 0xd744c087850042 0x159c11c834906aa) (w 0x2ec1f681490842 0x126c1da870d0186 0x19c422f8b1912f2 0x15b46ff8ecd1046)) (q (w 0x2c431189210ad6 0x16dc70f83390bca 0x17142f187e719d6 0x177c75e883f075a) (w 0xfb41018e5e8043 0x19c458c83b50a9e 0x15b46ff8ecd1046 0xce42f280b10ad6))) (q (q (w 0x178c3f385b71c3e 0x842ef8ebd0b8a 0x8630983ad107e 0xeb42dd86230c3a) (w 0x178c3f38ceb0992 0x2c6c26180208177 0x188c30e80bb0f8e 0x17142dd85e30fce)) (q (w 0x177c75e883f075a 0x1c340d584f28043 0x209467284270c3a 0x840ae87c70992) (w 0x3af441f83ad0b8a 0x178c3f38ceb0bbe 0x109c30e84f28177 0x840ae87c70992))))))) (q (q (q (q (q (q (w 0x3af441f83ad0b8a 0x178c3f38ceb0bbe 0x1f1c67280bb103e 0x178c010815d104a) (w 0x3af441f83ad0b8a 0x71477240218bbe 0xeb61e28ee88177 0x3240fca1d08b2)) (q (w 0x3a42490c37506ee 0xb324b4c4970a56 0x25a624b89690a56 0x28624c0c63516a1) (w 0x1de0c4818500ee 0x170a4edc0eb0881 0x15ac51c8cc906ca 0xa3c14a8dcf0ff2))) (q (q (w 0x13c444583910962 0x13b43ec873d13aa 0x3af41898edd0fe2 0x79c01e878b037e) (w 0x31c436987bf136a 0x79c33d43658eba 0x170e189875c8963 0xf440381e70f16)) (q (w 0x79c3c586d3037e 0x33121b2c3650d5e 0x19ee4e0825911c2 0x1b4c35781bb1d4d) (w 0x1b4c2e181e70f16 0x35ca403c1e70f16 0x140c3e6488b83b2 0x11343fc888b06ca)))) (q (q (q (w 0x1e2c1b287cd012a 0x2540b6880703ce 0x1b4c2e181e70f16 0x330a0b6c1e70f16) (w 0x72c389875d0cd6 0x1f8c0f3878b10b6 0x1fc455d86af0b0e 0x12c20b6c16d0b02)) (q (w 0x5b60b6836598e2 0x1302258c171026d 0x148a05ac185016a 0xf475e858118e2) (w 0x50c05a45c383ce 0x3945d08d6e816b 0x9fc0c485870fc6 0x1ccc3df466b812a))) (q (q (w 0x5b43e684a7012a 0xbc42fd46d38f5e 0x96429e8b1f0be6 0x161c3f1843f1a76) (w 0x1fdc6c4875c8e27 0x1e2c3e6866b0e26 0x170c3f8816d03ce 0x1b4c3fb436586ca)) (q (w 0x161c3f1867b0ff2 0x1abc42c85810fe2 0xf43c5809506ca 0x1cf43ce87d903ce) (w 0x21642c387e31dd6 0x1e2c04a83650d5e 0x1e743ec81e7007a 0x2d443fc43658e7a))))) (q (q (q (q (w 0xf43df8365084e 0x79c0b680950f9a 0x8bc58340958c7a 0x3a5c4b98b8a82db) (w 0x78428141e789fe 0xd961ae88ce845f 0x2de209fc4cf027d 0x17545eb45c38ba6)) (q (w 0x161c36a86d704e6 0x3ac435d45d38d9a 0xec4758463d9632 0xec431e8aa48cd7) (w 0x19ee49386bc8c7b 0x6641cf88cd0d81 0x252c23e85f70616 0x1d433d46af90b6))) (q (q (w 0x2a7450d828f0842 0x2d5c35a86af076a 0x252c21d88230c7a 0x174e36b86cd0ba6) (w 0x174c31ec43b1dd5 0x1b4469386d68ba7 0xe0435f86c10ba6 0x1b3c65186d68cf7)) (q (w 0x1b4e74b8df08d5f 0x57433b89050da9 0x1b4474b86cd1bda 0x140c3698c550ba6) (w 0x19ec0cc819712fa 0xe0401e85d30da2 0x19ee13286c08cef 0x19ec6f88b450d5d)))) (q (q (q (w 0xd6c6478095053a 0x16c0a88ded0d6a 0x1af433b813900ba 0xe0435f86c1007a) (w 0x2242e986d10b02 0x278c4bc86ba8cef 0x18dc2ef8021012a 0x1b042e986d10d7a)) (q (w 0xe0433b8ded0d7e 0x19ee26189948cef 0x207a357cdf10a45 0x3a5c36a882b0256) (w 0x1af42918df10bb2 0x174c368858104e6 0xbfc31b46d3807a 0x1b042e986d10d7a))) (q (q (w 0x216217fc6d313a2 0x1b0e36586c30d72 0x1a3c5648bd50d69 0x1adc360803d0d86) (w 0x174c36885810cee 0xbfc27f81990dae 0x1b5a33bc37d05ff 0x1b0e04a82c113d2)) (q (w 0x1b5c3198eeb0d5d 0x218c2e986d10b02 0x241436146af8cee 0x4ec0ae88630d7a) (w 0x1ad427f81cf0d6e 0x174c35788e71a16 0x1b0e33b86bf05fe 0x1b0c5d080e512a5)))))) (q (q (q (q (q (w 0x342c0cc81cf0d6e 0x174c35788e709fe 0x1ada357c67705fe 0x6640e786c71446) (w 0x10bc5d081e701ca 0xbfc33b86bf086a 0x27140728e9a83cf 0x76c0e786b50d6e)) (q (w 0xbfc33b86bf0332 0x1b5c72686b4885f 0x5743638b5719a6 0x1afc21784ff086a) (w 0x298c04a442f8cee 0x79c366857f085e 0x1b4431c86770d7e 0x79e35786d50ba6))) (q (q (w 0x126c363845114a9 0x13ec261818501ca 0x73c35b813b0332 0x79c28181db0d6a) (w 0x79e33b86bf05fe 0x221c64784b90b49 0x18142ec85bd0582 0x164c2ae853085ff)) (q (w 0x14ac2c78562885f 0xe040548251085e 0x281468689bd042e 0x3a3c67180870842) (w 0x1b3c217c43f1396 0x161c2c286d10d9a 0x18ec60e44b98b02 0x174e5f580948a63)))) (q (q (q (w 0xa1a31cc6431451 0x2222321c3490716 0x2f4a357c4c5098e 0xe143648deb0702) (w 0x29fc2878ee28d6b 0x319c69c86cf0472 0x177c3688095053a 0x26b46f881b10b6e)) (q (w 0x324c1ae86390d8a 0x1af425c86d70702 0x1b246f583851afe 0x12e635a8199179e) (w 0x10cc11e806f16d5 0xed41dd89ca8c73 0x9d41a246b5904a 0x1b1a13ac2c11942))) (q (q (w 0x18d436b46c38972 0x112e22580948d8b 0x1a8a362c6c50d91 0x6ac3e746d38882) (w 0x1f02389c7150d62 0x1e416e473d91fe 0x216a16ecbb50d4a 0x1fa476b87c901da)) (q (w 0x245c3188e148ebb 0x1d7601e837d0eba 0x1d763ae86330fdd 0x263c27f8b5d09b9) (w 0x18cc197877301be 0xf41be8e151862 0x38523c5c75d0486 0x1d74121876b0c6a))))) (q (q (q (q (w 0x309c0cd86e08f3b 0x18cc3b984ff0ed2 0xdfc37f8c9b1c2a 0x90c3ce878b0d7e) (w 0x1e2e01e837d0eba 0x1ab23d7c919195d 0x1d6a3dfc6b30c66 0x1d1a3e6c7610c66)) (q (w 0x1c423eccc9d0c6a 0x19da3f1c7170c66 0x1f9a33bc30101d6 0x1fc603c87f51252) (w 0x1bfa33bc6770881 0x73c35f869b13b6 0x326c3ce81e103c6 0x1d74121803d0c7e))) (q (q (w 0x1f9a3aec78b0332 0x1b523c5c7c70c6a 0x7843cec6d70c62 0x1a923fbc03d102a) (w 0x1f0a3fcc6b30c6a 0x3b5c3e448079922 0x1d4c31a87609117 0x21843318cae919f)) (q (w 0xb946238c5d063a 0xa9c156828f0eba 0x18c43af48e7807a 0x110407589178ec2) (w 0x3b43fb82530cc2 0x1fde01e8199039e 0x187c12988050cc1 0x239c1bf85f70eba)))) (q (q (q (w 0xab415882a71ae2 0x1efa473c28f007a 0x1f8c147861f100a 0x37c689803d06fe) (w 0x34c401e83a1073a 0x3ac0f343a18c4e 0x239c3ae83a0900b 0xf41be8bc48743)) (q (w 0x15662b5855891cf 0x2466467861d1271 0x1b12494c61f0519 0xae4185832f1232) (w 0xf41bf8c0d102a 0x33bc2d585149233 0xb5424d45ab90c2 0x39407d80b10bee))) (q (q (w 0x24642d5878b151a 0x2054698837d0572 0xb561bf8c0d119e 0x3b428145ab807a) (w 0x250c3a184209233 0x1d0e03a843b1232 0x108c118832f1379 0x78c21e80a90746)) (q (w 0x189c3f180790f7e 0x198248cc075007a 0x270412980790d02 0xf448c843b0e86) (w 0x1d0e607803c8d03 0x2d5c11789c711cd 0x13ec473c03d06fe 0xf41bf8253153e)))))))) (q (q (q (q (q (q (q (w 0x3344ff49198e86 0x81c1d882d1059e 0x144427d89b911ce 0x94c2cb87431232) (w 0x1d0e01e837d06fe 0x1d0a473cd0b0079 0xb9416847438876 0x3b44f883a30b3a)) (q (w 0x1d0e01e837d0e86 0x62407581e70601 0x1f3401e819903c2 0x284c05849198fc6) (w 0x215c57c80cd0936 0x1f8c48c83a30616 0x16ac34087430f9a 0xf41d0837d06fe))) (q (q (w 0xb141da43a18572 0xb16281884116ae 0x1e43df819d0311 0xb1462c8d130f7e) (w 0x37c24d80b101f6 0xdfc31387cd0fc6 0x2fc01e83970736 0x28d406280c9019a)) (q (w 0xb161d0803d06fa 0x27c42ce837d05a1 0xb141d082e7007a 0xdb41a28c308737) (w 0x1d7401e861b063a 0xe8417383550572 0x14145ba45ab8736 0x76c4ff89a30766)))) (q (q (q (w 0x2406480cd017e 0x80c1738a3506f6 0xdf401e8e1d0a22 0xb1401e85ab0742) (w 0xdfc12940cd8736 0x33431f82d0858b 0x1de2066c3a105ce 0xb521cdc76b0c6a)) (q (w 0x1452066c03d019a 0xb5629e88610c5a 0x187430d833b0695 0xdf41cd82c10c3e) (w 0x30343ae803d012a 0xcee467821106d6 0x171c3ec891d1d9d 0xf42d98a2d1526))) (q (q (w 0x147c2888815019a 0x18d437540cd8676 0xa3c331433b8dee 0x336467875d019a) (w 0xb5464285590b29 0x187c30d853d10c2 0x3343c5436b807a 0x1d74445881506d6)) (q (w 0x198446a8252819b 0xdae3ae861f122e 0x2b121d0c61f123d 0xdac4f880df0b3a) (w 0x1fdc01e837f072e 0x18c43f2436b819a 0x241c3ab45058fce 0x167428a88610ede))))) (q (q (q (q (w 0xd543ae861b13e2 0x1566066836b0c7e 0x94a2d5c85b0199 0x76c0e786f51572) (w 0xf430d86310b56 0x156461883550eba 0x3b0a2d5c0cd0c7e 0x1bdc162861b80f2)) (q (w 0xc72162cc31007a 0x16ac162837506ee 0x156433085051c3a 0xb1601e836b0c7e) (w 0x78c28087a919ed 0x334162844d007a 0x3340f187f6858b 0x3b0c37b431d807a))) (q (q (w 0x3343408a690c62 0x94c1be8c31058a 0xdae330803d06fe 0x2a7c1b58b5711cd) (w 0x140c22680cd0a0a 0x245c1d080cd063a 0xdfc06686810eba 0x24a21b5c03d058a)) (q (w 0x271c0c343a18eba 0x140c27f844d184e 0x14163a486fd0292 0x13fc5038c270dd9) (w 0x844386876f0d9a 0x21841d088e30a0a 0x27c4197859d0a2a 0x1a0418e83a306d6)))) (q (q (q (w 0xf4162837d06fe 0x10ec21042c5819a 0xdae2dc8094863b 0xb1415887f710b5) (w 0x84a066c03d019a 0x186c36f42c58a6e 0x18cc3b943a18d32 0x1f8c62c8b911d82)) (q (w 0xf40cc81cf03b6 0x18cc3f445059a62 0x1e43f145598fde 0xdfc37e45ab8f7e) (w 0x73c2d585048b73 0xf40668d3103c6 0x73c3df87e30cee 0xf40cc81e103c6))) (q (q (w 0x14160668d310f9a 0x1fd45ec88d10ee5 0x281c3bc461b82fe 0x186e30d86330dae) (w 0x1f3230fc1a313b5 0x1f8c1be85590c36 0x340462c803d06fe 0x15660668d310a0a)) (q (w 0x156419780df1a25 0x3346988627007a 0x37c4c645598a0a 0xcbc55e898f0a06) (w 0x187c45340df807a 0x1f8c2ac87bf01be 0x1f34698850506fe 0x33601e80cd0c4e)))))) (q (q (q (q (q (w 0x68c07585ab0311 0xf41bf87e30f7e 0x18cc3bc45058f9a 0x281c62c45598ee6) (w 0xdf42ac85051a02 0x1f3401e837f0fc6 0x264a282c85b114e 0xc0422045598c3a)) (q (w 0x6640f3868f0d6e 0x141401e81cf03c6 0x16ac42987e28c37 0xf40e781e30332) (w 0x3b630d850501da 0x26a431f8ec10e91 0x66407686df0dfa 0xf40e781db03c6))) (q (q (w 0x276c12940ed8a0a 0x6640f181cf0cc2 0xf448b879d0a0a 0xdf462240ed81da) (w 0xf444b80ec84a7 0x3b40f080df0c4e 0x144c12940df807a 0x144a076c2071a1e)) (q (w 0x231c5ed83ff1cca 0xa9c2cb83a304c2 0x17dc06f80ed0fb2 0x331401e8b2d019a) (w 0x1f6456f83b484a7 0x151c12985730ae2 0x33401e80df165a 0xcbc06f8abd1a62)))) (q (q (q (w 0x12b419d4253807a 0x74c606839b0ff2 0x37c129819903ba 0x77601e837d06fe) (w 0xdf41cd8e390675 0x233c1bf8c0d01d6 0x37c0ee86c5007a 0x2b7c55283b484a7)) (q (w 0x10fc3fc433b9a1e 0x56a1ffc0df00f2 0x17dc22e847b073e 0x25466985c50b6a) (w 0x1e2c2ac82b90582 0x2a0c60a8377076a 0x1f64153857304a6 0xe6c59680cd0676))) (q (q (w 0xdfc60680eb06fa 0x774362803d119e 0x32ac0c4425381be 0x1f64767893107fe) (w 0x3ac596851f01da 0xf4467837f181a 0xecc06f81dd0d8a 0xf606682530ae2)) (q (w 0xf43c58acb1585 0x37c06682530766 0x27ca01ec0df1a62 0x2052066c1991522) (w 0x325201ec0df007a 0x2d843a840df900a 0x377a0eec6fd01db 0xf42914253807a))))) (q (q (q (q (w 0xe6e57b80948677 0x2eda1ffc03d13b9 0x4da256c259177e 0x141657385530466) (w 0x1b02291c03d13c9 0x70400745598d86 0x1e1230dc7230b57 0x1d2230ec6a90352)) (q (w 0x66c378461f9076 0x1c4436887bd0eb6 0xf8c62581308337 0x189e1028c5101b6) (w 0x18c634981a50d1d 0x18c40dd81a90d6d 0x18ce1ae8c8e8c63 0x26ca31acc090675))) (q (q (w 0x108231fca890b92 0xf43d84661904a 0x1a065bc86b28cef 0x2d0a362c8930129) (w 0xf45674743807a 0x1e2e01e8cdc8ebb 0x252164c2c90129 0x171c04a42cb8596)) (q (w 0x17262e480948b8f 0x2522d9c5b30129 0x16d404a45b18b62 0x143e28780948b6b) (w 0x173a2e6c59d0b99 0x212404a45cf8b3a 0x14562ce85148f3b 0x2522d7c5af0129)))) (q (q (q (w 0xf41ca45a98b52 0xe3e01e838e872b 0x1192169c59d05a5 0xf427a44658b3a) (w 0x13c601e84f089eb 0x17ba2f6c03d0bd9 0xf42f545ef807a 0x116622c80948bd7)) (q (w 0x119a22ec45d0129 0x117c04a44678b3a 0x184e01e861288bf 0x185230cc03d0c31) (w 0xf42794615807a 0x13be01e84ee89e7 0xb5a30bc03d0c2d 0x167416842d78b3a))) (q (q (w 0x17162e2809485a3 0x144a1c8c03d0721 0xf451445138b3a 0x1efe54480948f63) (w 0x2523e6c59d14f1 0x206404a47d99476 0x1fde01e891a8fc7 0x2523fcc9a30129)) (q (w 0x2bb404a4805945a 0x20662ce8ab4902b 0x252420ca7f0129 0x2a2c04a48499596) (w 0xb8601e82e09117 0x2b92449c9c30129 0x2ccc04a48978b3a 0x233e58c8094914f))))))) (q (q (q (q (q (w 0x25246ac03d17cd 0xf4510435186a2 0x241e52e809491cf 0x269248bcb730129) (w 0x16741cc4919807a 0x10162ce84048733 0x25248dcc0b0129 0x16745fb484d909a)) (q (w 0x24a66038094923f 0x25249cc03d149d 0x2e6c04a4943952a 0x25f6682809492e7) (w 0x263601e8a430129 0x1a0a4c9cb450129 0x123404a4683807a 0x121e01e8486891b))) (q (q (w 0x35a212ec03d04b9 0x35d404a4995807a 0x269601e8bc69347 0x38424dac03d14cd) (w 0x26cc04a49b98b3a 0x26f62ce8dda9367 0x252482c9050129 0x3a6c04a41f783ee)) (q (w 0x27562ce8dd49387 0x2524edc59d1d6d 0x291404a49dd9d22 0x25e64bc809493c7) (w 0x252315c59d0c55 0xf400d45ad8b5a 0x182601e86088037 0x325a4f2cdcb0129)))) (q (q (q (w 0xf476849f1807a 0x281e687809493ff 0x22da509c03d1bad 0x167462f48b7807a) (w 0x24b601e892c9437 0x2d22510cbed0129 0x18b404a4a29807a 0x243601e890c8c5b)) (q (w 0x3232516c03d1809 0x21d404a4a39807a 0x28ee2ce8aa090eb 0x31c212ac2550129) (w 0x16743034a3d8b3a 0x27462ce89d08c0f 0x2cba521c03d18c9 0x16745474a458b3a))) (q (q (w 0x1a163428094949f 0x252500ca010129 0xf41224a559cb6 0x13de01e84f6848b) (w 0x20024ccc03d1331 0xf457e48018b3a 0xb36166809494bb 0x2162531ce810129)) (q (w 0x308404a4859807a 0x25fe4bf809494cf 0x3b72534c03d1ccd 0xf44a24a79807a) (w 0x25964b28094928b 0x25228ec59d0a39 0x207c04a4a7f9dce 0x22ce4598094903f))))) (q (q (q (q (w 0x252541cc250129 0x32f404a4a87950e 0xf42ce8c569513 0x25a64b48094807b) (w 0x29ea014c0290129 0x334c04a459d8b3a 0x262e4c5809494f7 0x252256c4ad0129)) (q (w 0x18fc04a4a8b9b2a 0x18fe4168772812b 0xcea416cea30f01 0x181c19d4a8f8bb6) (w 0x2a562f1833a9523 0x13ca54ec56b0c31 0x276c19d4a9f884e 0x2a9651e833a9543))) (q (q (w 0x2ad63da84a70f81 0x1bd255cce450675 0x2b0e3bb87cf185a 0x2922562cd2d0f75) (w 0x22d6386870f116a 0x292605e816102f1 0x2b2e3ac857d0eb5 0x23b2567c1e101bd)) (q (w 0x20dc19d48ed80ea 0x1dbc640874895bf 0x6fc25c4ae58ee2 0x1bbc0d0870e8973) (w 0x2bde460833a95db 0xcea57cc56b0c29 0xdfc3a54afd9b7a 0x6842dc4b078dfa)))) (q (q (w 0x2a962ee8aa49633 0x73e0e781cb0a71 0xe8a3aec75d0ec1 0x177453c4b1f80c6) (w 0x1260248b3a9653 0x1af43a5832f163d 0x244a597c1a7035a 0x4dc0b780dd104a)) (w 0x68436f8b6d0072 0xcbc1d1837f0dfa 0x9138332 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,475416732267682800230327599136),(13,2231312664359215139251617049862158),(14,98531808189609219535290440),(15,515043509127709532471063355532),(16,126451823632439),(20,581901339631721300074712416320),(21,864778000075464737),(24,127558852821160),(27,7416311777694326096007),(30,67707741622845122499837974),(32,127008023134358),(35,1193225992035504769351963476334033625973735442),(36,36876480659258539616886795),(37,1121528812595151024),(40,14362820694),(49,12953460790),(51,114362967793803),(56,507612242114560930430376452250),(59,963137300016918435932225585169),(72,869293696008462390),(74,9150643533480057020530),(76,1013431425616298014),(79,71334740848004539675189385),(82,515043206896254627164032450700),(87,136128400686889749762659555718424179056646),(88,1753174),(90,4501415422235299274771),(92,2028471242300489109506482273075206),(93,716158662482206859),(94,8117414157133615882380),(102,596754805902741702082668199969),(105,64469342855604394662855955021918552082),(108,64383048328715367900954771),(111,1013393482733314071),(112,544757697290793403921059741836),(115,8117436675124839587857),(116,9187293788211378331784),(118,837699219652599830),(135,117658348617879),(137,562999986703556637),(149,136904701649097),(153,495234353174107023802549567622),(159,4612235507614672707613),(165,122407096840672632358789126),(166,3579078225698190778397),(171,8855279415932480438384),(172,123708481208477),(173,544750443661998666759114227858),(174,15101231313),(177,58031797040771971437297695),(178,58827831902222),(181,1117024664621220021),(182,127006882013353),(194,17594266632214),(195,17594266632206),(196,17594266599438),(197,17044175241230),(201,6678437513345541177480),(205,1080950782457741424),(216,136350113128503),(217,711654513232846881),(219,1008911880117420065),(222,1008911879848984609),(231,1117016413451837497),(238,837756395733647382),(243,123709487775768),(249,98967590600871),(250,94018043199622),(251,1116972981198831730),(252,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(260,194620672491619),(265,132506721984657),(267,11275657350),(268,15436406918),(270,4353927053985890902057),(272,1121528814138736845),(273,1121528814205984994),(279,123709018349721),(286,13758939278),(287,123314123386405015691821122),(290,72845455270016133740003384),(291,128102769434758),(296,102266125508746),(297,136353804140654),(298,9187564043226246914162),(300,1121528813870252205),(302,170161456540441796331366764112777616883778),(306,67078129041473),(310,544751652587908354480348020884),(312,8264789925497070206990),(313,10201554968),(314,36876480519631560019206193),(315,4612095881731566207007),(322,6825826795254442287142),(331,14942159955973921456143),(337,2271877482961575959455378239143952),(345,9150148073741452017718),(346,594274090083926924079702065292),(347,716156463526002742),(351,4353823447002319732755),(354,132504104345705),(356,102816485367922),(357,99517816004722),(358,1017931725836279922),(359,102266662445202),(360,102266662445171),(361,98968060182643),(362,9187564044875917172917),(363,102266595065971),(366,8855473106449846763551),(368,170161456621576387110593497139729249402946),(378,36574396877392164984201248),(380,508960090381090833),(381,4390617853758443618327),(382,123709018349725),(383,37783396492986988374745143),(384,117658348617751),(395,4243251068951186563121),(398,132506252296334),(411,136351858401432),(413,8188248174),(414,132506722246832),(422,136905573802137),(424,1121530463406276722),(428,1012665177679282912195445588002),(434,4612235516410161750042),(437,124258908258418),(455,35738154893360),(456,35738154893344),(457,35738154827808),(458,35737886392352),(460,134705007009907),(461,118207567519858),(464,702640710666862623),(470,1040449725651288206),(476,1468229558448218118),(479,132504641331335),(480,1040449725651320982),(490,123709823656089),(492,132506923409606),(499,8855491059270000443406),(501,32039338462675541940060166),(511,68727396483131),(512,7121289988699447361689),(514,121510196109427),(519,128657222721642),(520,968361341193633816),(535,596758131850572077381295734929),(544,17594266599441),(545,123709286916241),(546,72845344589573134576918664),(549,37783138157505163148353567),(555,12470404365078758055954),(556,118211795902578),(558,117112149532786),(559,118211661160562),(560,1080992565912526906),(562,116562393710707),(563,117661905338483),(569,129206576210059),(570,9187564045425672847533),(576,1121511219872071829),(579,29319845736439718850330655),(580,4464643554371925893176),(581,114362498138251),(582,1080950779638833182),(583,531473140380483606),(584,531473140380385302),(585,531472590289027094),(592,563003285842771994),(593,7932775558715596824602),(598,9187564043225106022514),(600,66799940656189649328382088),(602,123314123386405014953541657),(604,8264825945497660825633),(605,549489738181656650),(606,549489738181656602),(607,549489738181591066),(608,549489187821797402),(619,111611974123661),(620,1053948428160032798),(623,1008911880251637793),(624,8892389092256384262289),(625,4612217505312334864443),(626,3579078210303484485654),(627,517964540790104138),(628,702645114417717281),(629,391843406298734606),(631,53332488683600),(632,53332488683552),(633,53332488618016),(634,53332220182560),(635,8188248171),(636,4501419935184130924573),(642,74962256302711064495333524),(645,194621209395299),(646,562985691509096496),(647,129208120270962),(648,15705358563),(649,15436898419),(650,15705333875),(654,117655663960165),(657,68727396483163),(664,70125962543777011645227095),(668,136352327991353),(669,1085496716772851885),(673,869298093518168209),(676,136905372598441),(677,1085494518957547689),(680,74962293200719305290121384),(684,1008911879848075288),(690,815239503753166984),(695,277331515939597768003812868140),(698,1058458625931436205),(700,62869382044766838754787354),(709,302093037066712476841127903264),(717,837756402578743323),(718,8523409193480435769459),(720,563014831520358491),(724,134705409843314),(725,44131105699797615593922593),(726,1121525513992953970),(727,124808731189362),(728,134155586912370),(729,134155586650226),(730,134154512908402),(731,132499137585207),(732,12952453150),(737,563016481593237611),(738,136905641074802),(739,136905640812658),(740,134704470073458),(742,136355885252723),(743,134704402956403),(745,1058472919313989746),(756,698125018559299658),(757,545000433883349048),(758,545000433883217976),(759,545000433077911608),(760,864777999537848353),(766,1121530463204581529),(771,15704481907),(772,63229301317719),(774,15704481856),(777,563017031416119388),(778,563017031416119356),(779,563017031415988284),(780,563017030879117372),(781,58033826439365945212018721),(782,8486367044206531452959),(783,6862598652675005603854),(784,1053928078671527962),(787,63173163291923003515019408),(789,9187559539076595515507),(790,1121523863517569138),(791,85770228949019),(792,711652313672458273),(793,4612203968122623287322),(794,86869338341406),(795,67078129066049),(796,7563885732483159957646),(797,1121523863450353816),(798,132506655138007),(799,8855301948774091194429),(800,508942495712010265),(801,302090617444014654430241890330),(802,117570471175457090184601610),(803,1058472370631721099),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,8744693534779314937998),(809,4501415426636164587549),(810,3187043),(811,3187015),(812,864778549428609088),(813,4243021385370123362333),(814,914332989542064274),(815,531481387455791159),(816,116561789722766),(817,56628540211242),(818,282270278373146871828672757766),(820,711649014735487006),(821,132505581199499),(822,4612217503663067455519),(823,15052993570294320398402),(824,1035908187906162790),(826,252561531298705554139634548742),(827,67077927714871),(829,995345550931353631),(830,1080944184179867760),(832,648583225111568400),(833,7718395991),(834,1121520566325100658),(835,132506251944089),(836,47153494035810483368894497),(837,864778000343892001),(838,1053922586415644778),(843,544971292731129894),(848,864778000343449633),(855,117269494288334069109948482),(858,968390481808711825),(861,684627416971264024),(865,1008889883777048600),(866,1062978720179241074),(873,648567826512338966),(878,391843406298734618),(883,1053928081825964123),(889,7564079388915934544008),(892,102265185591326),(893,914281307998478367),(905,9150593953747551846433),(909,80273610948662),(911,837749804301860922),(913,864771402066083904),(914,711631968949428294),(915,1116998273186873401),(917,80273610948698),(919,1008886590141939808),(921,563003285842886688),(923,396364600662482975),(925,4243165518152532975642),(926,9150125555743046950934),(927,896269657999597593),(929,64878904459323),(931,98967590600828),(935,1080966172666748955),(942,64878904459318),(947,9150593984536695742522),(954,7416298266895443984529),(957,1022381993511927846),(958,8855301933380123099169),(965,67078330368055),(974,842271545871089778),(977,121510397894811),(978,1008911871862104089),(979,1080950781652107279),(980,130307833176253),(983,569506826079594215734887505942),(984,67077591982135),(985,4464643538427195088921),(991,9150643533480191475826),(998,118211728687219),(1004,1121528813870293106),(1009,1058473471284658290),(1013,7822140142917352784008),(1016,72544035237658487500824593),(1019,544999332425162777),(1020,124259646742642),(1022,15705055355),(1023,131954281414705),(1024,8302030238648714027038),(1025,16108011631),(1026,124259109585010),(1027,4575310497569269276697),(1028,4353927053985891008567),(1029,1053968769124532238),(1030,56826044448500371395133588),(1031,770202407363797126),(1032,129206374768782),(1033,123709890912465),(1034,1121520566459342962),(1035,8264979067335235330075),(1036,1121528813870358643),(1037,1035930175721955355),(1038,8855473062466563088465),(1039,1040449724845506674),(1040,9150666051479267770566),(1041,14430109831),(1042,14228791441),(1043,116561857282187),(1044,8596727727235715833911),(1045,127008022585482),(1046,8855446067262715068448),(1047,110514207334542),(1048,118210788794503),(1049,15704998011),(1050,136354878636151),(1051,131957100691567),(1052,127007552954503),(1053,409860003831472142),(1054,16644751479),(1055,16644882551),(1056,9187537021627811831922),(1057,127558852731046),(1058,80274080784414),(1059,562985691509030944),(1060,1121528814138876018),(1061,98968060395688),(1062,1117016964818419826),(1063,118211527385238),(1064,544997684231585830),(1065,247715573772001294),(1066,436879402505281550),(1067,102266997989522),(1068,272377034223536996606460289041),(1069,16175079584),(1070,8634085138373972074527),(1071,1085491218744877209),(1072,1121528814071767266),(1073,1523835),(1074,58034047669667897658761280),(1075,80273610948732),(1076,6862904954082770862138),(1077,127008023118026),(1078,1058470170803519626),(1079,8264857497636577525856),(1080,118211728736406),(1081,9187564032779745624237),(1082,75264524655623512339390578),(1083,1121528814138876129),(1084,117660630048832),(1085,117658348347422),(1086,508963386432938001),(1087,14362312823),(1088,1117015867252219958),(1089,8117283551094550700171),(1090,1117015865775882297),(1091,563016481593065532),(1092,14315123807345938333762),(1093,1062978720179503218),(1094,136350046019614),(1095,136352327721024),(1096,136354475204704),(1097,1099002568255373426),(1098,74959230550247482228883486),(1099,14430052467),(1100,105563720744993),(1101,1121524408642306150),(1102,118211460276366),(1103,517964540790104090),(1104,56826413324833400894414988),(1105,14429577351),(1106,136905372827849),(1107,74962256311735308865028210),(1108,936857584748593286),(1109,64078972100324597892792456),(1110,1080992564033478686),(1111,102265050898493),(1112,563014832325771329),(1113,1121514519010951282),(1114,70730646661361683405430814),(1115,67705601696945379494584342),(1116,118211795427475),(1117,132505111175335),(1118,9150670557827942449320),(1119,131957099716711),(1120,16108044399),(1121,128657893744736),(1122,15033663581),(1123,129206173802669),(1124,131957301846188),(1125,127007552815239),(1126,562985691307573277),(1127,118210990071922),(1128,563008781253058586),(1129,914299450007707730),(1130,436899747497443360),(1131,4501523500931586908186),(1132,6494024117452704669832),(1133,936857576291950614),(1134,292764214429425678),(1135,136352328261805),(1136,864792845160382608),(1137,15435776039),(1138,544999333096251417),(1139,292764215570333721),(1140,132505379938449),(1141,7674750867052342616200),(1142,13288218639),(1143,864770299332403231),(1144,4353949547791886106646),(1145,4353949571981410492438),(1146,2028404386284037923462673126735878),(1147,4353823459647710224415),(1148,1116979576859156510),(1149,9150639008432972570679),(1150,563012083009683516),(1151,517963990832963606),(1152,114359343890567),(1153,127007083077774),(1154,1121528264047370354),(1155,8855495628300301713522),(1156,544983387358937113),(1157,4353724365610353369110),(1158,8389574763),(1159,132506252222621),(1160,69823804902845401920643094),(1161,616552476728858827167296307233),(1162,1116976274834137143),(1163,1121520564580032626),(1164,292766414593564689),(1165,1017937225139748978),(1166,16174973137),(1167,648584874647511056),(1168,869298643206906003),(1169,129207784136843),(1170,129207784038539),(1171,56628540211214),(1172,1117016964482875506),(1173,544971292730982417),(1174,292766415130460189),(1175,1053954476279447690),(1176,1121528812594897041),(1177,1116998271307816990),(1178,36876591447815424003498039),(1179,869296444452053111),(1180,64878568890427),(1181,4464643520833666670617),(1182,4353949547791953354774),(1183,1121520017106198737),(1184,6789163015433339699345),(1185,1017931727581429874),(1186,131956831371382),(1187,1121530461661241528),(1188,127008761372838),(1189,16175079644),(1190,8855491103256975245371),(1191,131951059542065),(1192,131952066560058),(1193,837755294745616406),(1194,720663361889681547),(1195,8486511167094544711713),(1196,14430052502),(1197,1013428127350218902),(1198,127008023068814),(1199,15100682273),(1200,118211728736455),(1201,7084252354570109820987),(1202,616566986015689259033583247474),(1203,9150670557827942711496),(1204,8597223188074167689330),(1205,1008911880251703329),(1206,4280162589091381600311),(1207,4243142982560129671193),(1208,132506252296390),(1209,1017928976990093426),(1210,8154429270512010625174),(1211,36574359983911165934452791),(1212,118208171499634),(1213,118207903088787),(1214,1017931175476478066),(1215,74961555222847426533671026),(1216,563003285842821152),(1217,1121530463741853896),(1218,1013427028307992727),(1219,56628540162062),(1220,8302003221998886633617),(1221,9187446934790850691186),(1222,53801811172330366824841242),(1223,15101173920),(1224,508967233582784529),(1225,1058472919582457970),(1226,4501442453181932240922),(1227,126456723071040),(1228,1117015861078376544),(1229,5608458770086332391440),(1230,123708548309145),(1231,1117024664621293736),(1232,891800697821118603),(1233,131956629979247),(1234,35738154688529),(1235,16712106153),(1236,79168461332495),(1237,436896998114123801),(1238,563014831990120539),(1239,121509995192462),(1240,127007620407462),(1241,1099007517198532722),(1242,4353868500592926908441),(1243,4612230989720387518496),(1244,136354877857907),(1245,1085497268139204777),(1246,12483256435),(1247,968375634912002185),(1248,1121528813870252208),(1249,1013428127685329010),(1250,265729972281516054),(1251,711654513233231905),(1252,900821639964467334),(1253,114362498146449),(1254,1085496716571394186),(1255,4612122903329330561056),(1256,83571139043352),(1257,126454441304094),(1258,837756400364838942),(1259,517963990832963654),(1260,75264634813603872468910150),(1261,16643973235),(1262,1017931727380103282),(1263,55616491349509745386070151),(1264,71637378225854510466957447),(1265,73748681268522382959009821),(1266,963869287847886962),(1267,1117025214175879373),(1268,4612235490020875804698),(1269,562999985160208413),(1270,66496823744058005491163275),(1271,13960298631),(1272,292764215570325529),(1273,1008893188151312417),(1274,9150287690829002579996),(1275,4243142982560129671199),(1276,130307229122760),(1277,14429872275),(1278,563003285842837578),(1279,18278913346430690826672200882550095886),(1280,9187537021626939244658),(1281,136905574195431),(1282,72845455256526777952116878),(1283,136902151151730),(1284,64987437370481044064665735),(1285,8855274888140710928435),(1286,9150670557278186873032),(1287,4612194978517701885969),(1288,517962341498273814),(1289,35737886203921),(1290,414381198463688733),(1291,1008911880251195425),(1292,117570471193471488694116358),(1293,134704335847539),(1294,15503909074),(1295,1121528814205984976),(1296,1058473471284396146),(1297,409860003831472150),(1298,3578916065873425023001),(1299,4501442453732627988506),(1300,436896997979717657),(1301,3357699264821437128733),(1302,37782510941182860168790047),(1303,1080993112984207494),(1304,128656820764870),(1305,1085496168627699916),(1306,103916332540050),(1307,7489927596308643373082),(1308,684600475513389088),(1309,1121512318041210995),(1310,1007731),(1311,35967941457989170121400337),(1312,62870636581025026764054663),(1313,123153222058080),(1314,8523364127242693206131),(1315,864770299802632225),(1316,544750443661998666759114162314),(1317,9187564044875917402320),(1318,508942495712018457),(1319,134704335569011),(1320,8634085111984552419361),(1321,1085494517749588166),(1322,1121525514999603314),(1323,102258205515803),(1324,4612231017210325770269),(1325,1080993118353596618),(1326,1008893183318556702),(1327,75264192582645060697997367),(1328,7896071217903967928342),(1329,9187537018878160076914),(1330,8634085138376321482785),(1331,1058472916428152946),(1332,8264789916149141143584),(1333,8486367050806420357151),(1334,8855446079355061403737),(1335,517964540790063178),(1336,127558852821031),(1337,118211594150041),(1338,8375371313497579864114),(1339,8597011493599558443158),(1340,8188248177),(1341,121510330515570),(1342,1085494518957547718),(1343,571996610391591617800491286642),(1344,132506990485703),(1345,8338896712343852466290),(1346,864774697849143329),(1347,118211795402866),(1348,1121530462801969266),(1349,136901345615986),(1350,56628540227606),(1351,67077927714919),(1352,128650780237934),(1353,1121528814071316649),(1354,67077592113207),(1355,127008761258150),(1356,127008022642823),(1357,63475173277808086433841299),(1358,1067421839351578684),(1359,114905475416096),(1360,136347630067822),(1361,1062978718434410635),(1362,7718420567),(1363,833234654902837280),(1364,14429708423),(1365,8855446067260836511774),(1366,132506923581645),(1367,1121528814004502732),(1368,136904701657289),(1369,105561304514670),(1370,1117015858930720855),(1371,596734554919356978718689050764),(1372,1053968764830138458),(1373,15100747921),(1374,136904768495769),(1375,123155906273310),(1376,8634098657971364053130),(1377,74961665795207331362594898),(1378,131957099716698),(1379,7674566196924947456136),(1380,15100780689),(1381,131957099716662),(1382,5050916748228279694518374927654944),(1383,8301904116411758010391),(1384,554663635604321152065554440225),(1385,35667481079691416485224473),(1386,1085497818096500936),(1387,127558852821207),(1388,4612235521361185693788),(1389,129206845006024),(1390,864776898683871263),(1391,1080992568865407094),(1392,129205905006731),(1393,1121528812528042168),(1394,8634112156672665124922),(1395,136355549880457),(1396,8892398125847945208020),(1397,963800558974787610),(1398,8633787881006215995425),(1399,1085496168627699915),(1400,72846082531392026856136735),(1401,8855148809891133005857),(1402,1121528814071611596),(1403,131957099806838),(1404,1067421839351775292),(1405,17594266632209),(1406,126452025417838),(1407,3357699267022003896351),(1408,1085497268072095913),(1409,121510196502728),(1410,126453501190160),(1411,4295409694),(1412,127008022683795),(1413,15503999191),(1414,136904701190297),(1415,130306356682952),(1416,114362699333767),(1417,4243188036150737166358),(1418,131956428628064),(1419,5903674262249538740366),(1420,869248058020601885),(1421,15101296852),(1422,78617161973782),(1423,869298094524858422),(1424,136905372541043),(1425,14430126281),(1426,14352080331592878678034),(1427,1080990367291924544),(1428,67077927739479),(1429,62126769504288),(1430,136905372475561),(1431,75262568967411651234242591),(1432,4612235521359776063548),(1434,116009685147786),(1435,14429634695),(1436,15704481846),(1437,4501523517975896342554),(1438,716158662817660982),(1439,4501419935184466886730),(1440,7748434220419281494070),(1443,8634017587679573688458),(1445,810742502202212376),(1446,869296444452053127),(1447,123615100291544634567647238),(1449,14315123796898967068706),(1450,5903665252851260743816),(1451,123709890822301),(1452,123709018407069),(1453,14905419607257672720418),(1454,132506251927705),(1455,98967590600758),(1457,851247403742085146),(1458,1085496716772876464),(1459,128656149168266),(1460,123709823385745),(1462,869298643206905910),(1463,70427603630808318149271692),(1464,1067482319538487494),(1466,544755278406032920444406988938),(1467,123709823377561),(1468,68727396507755),(1469,869296444452053046),(1470,409845160357371918),(1471,127007821758663),(1472,711654512695975969),(1473,5756032738067560767504),(1474,544988887064903712),(1475,118211459817607),(1476,563014832191553595),(1477,127008022544518),(1478,8634085138375918829601),(1479,1008921221939077169),(1481,6789122481387425939603),(1482,4612231003464685543456),(1483,67707778714526292569571424),(1484,98416425255046),(1486,968361341193633882),(1487,127008761233542),(1488,15503909014),(1489,127008761372806),(1490,4243165518152532975647),(1491,5903674262249538699403),(1492,7859263336087452590230),(1493,15034196169),(1494,58827899101234),(1495,127008760782983),(1496,8670987637573165375626),(1497,117657945956491),(1498,126458870366247),(1499,9187564043223227007144),(1500,123709890896029),(1501,123709890494621),(1502,15100805277),(1504,716156463526002778),(1505,15100805265),(1508,1049465171377447046),(1509,114362967769227),(1510,129207784546474),(1512,864744460675186720),(1515,563017031751745646),(1517,1085496717980573866),(1518,14362271834),(1519,837768498281513018),(1520,309521584070639497802768932919),(1521,72846488431799445993488416),(1522,810742502202261534),(1524,1008893188419584033),(1527,121510397894802),(1528,123708548317340),(1529,1085495068646342832),(1530,72846488431801645016768544),(1532,123709286514844),(1533,118211728253063),(1534,14832705692),(1535,8855491084563197567006),(1536,968389380619354264),(1537,1085496716369961130),(1540,10604208158),(1544,436884901741330463),(1545,14429659271),(1547,127008023118022),(1548,1058464124160794823),(1549,4243192539750297198647),(1551,123709823328401),(1553,86867928915998),(1556,126458870554720),(1557,1117015867252736089),(1558,436899197137412125),(1559,8634085150470546735193),(1561,557128634464950065476003823750),(1562,7121294485151041167390),(1563,8892199937224012447774),(1564,9187347845151808798750),(1565,1058472916629209118),(1566,129203220439070),(1567,7084252339176946802713),(1568,896308694488260742),(1569,9150666051479267508358),(1570,1062978719843827884),(1571,1085473625149415478),(1572,1917051),(1574,83015208484878),(1575,1121508470824566965),(1576,6789217058629136621704),(1577,702611022107893777),(1581,4612231017210325721117),(1582,124806650757288),(1584,1035926881885814903),(1585,9039467613148895084636),(1587,4612194984015663161404),(1588,4612194984015327404061),(1589,4464630029828476837910),(1590,1080950781651591198),(1591,74959230550247482564509726),(1593,136347428249630),(1594,1040418382992457758),(1595,1040418383730794526),(1596,136904701386921),(1597,1053941280395296874),(1598,98967590625448),(1599,136905372401833),(1601,15705358447),(1602,72846414748464225292026033),(1603,123157785567328),(1604,1121528813870399656),(1605,495422349840211985),(1607,517946946456313882),(1612,517946396499173398),(1614,1008905284121591904),(1615,544755279439118145865691332752),(1616,517946396499173414),(1618,15436046438),(1619,7896044219949998620695),(1620,8264852999535111446559),(1622,810742502202146832),(1623,1035926881885814886),(1624,6862900449932648857632),(1625,436899195593678865),(1626,15436046375),(1627,391843957598109727),(1628,149740858133950313615905911818421281112070),(1629,869298093987987513),(1631,968367938397724810),(1632,554661217604986372478236524689),(1633,35736208457745),(1634,136905372786872),(1635,1007670),(1636,4612235521360850067548),(1637,14362001441),(1638,837768498751307947),(1639,8486213926217247629345),(1640,508963386433077262),(1642,123709018071193),(1643,644064778452729887),(1644,83568923762711),(1645,9150422813657874776121),(1647,56825306493165181198278795),(1648,13960265743),(1649,127007552839815),(1650,126453501845520),(1651,1044962122311016615),(1652,136347495702621),(1653,15436013658),(1654,851283145185796150),(1656,53332219969568),(1658,562985691509096480),(1660,129206576586894),(1661,132506923409578),(1662,7084198290483860209695),(1663,12885909568),(1664,123705796829329),(1665,15101198369),(1667,4612230989720387510304),(1668,837756402512576655),(1669,123709823656093),(1670,132506654679185),(1672,117655663566870),(1674,132506251952273),(1675,8633553655887474974734),(1676,544971292731113504),(1677,436884902009765920),(1678,833228057832980512),(1679,136905372278937),(1680,517946946456272922),(1681,282270278373169389826809610246),(1682,1085497817761079469),(1683,563012080190840864),(1684,558494184697487386),(1685,1121528813870096557),(1687,4612231007314721300560),(1689,75264524660127665413677201),(1690,85214298890262),(1691,15436791927),(1693,136905372278929),(1694,19608425295947942055127092274273533958),(1695,1117019164310954048),(1696,1085496717980688557),(1697,136905573703833),(1698,15436054647),(1699,1765467133854670854),(1700,1085466478256726161),(1701,544997681681326112),(1702,9150593972440189042721),(1703,8486511185783423500319),(1704,79171347521552),(1705,1117024661869035577),(1706,1080949679992332315),(1707,126456320417850),(1708,711631420401696798),(1709,1116971880411488272),(1710,136349911801884),(1711,3579060199205053390874),(1712,117653784223767),(1713,136128068440738034159215693611858126782470),(1714,386280816944244037240253308944),(1715,78617229123606),(1717,66497856833787026402918545),(1718,4612231007314721300512),(1723,8892109854235006476430),(1724,436899197540024352),(1725,131953878589552),(1726,1085497817760637039),(1728,66498483964537087903039633),(1729,74054565611136138632970388),(1730,55617266144289887205113992),(1731,1085494517749383337),(1732,4464548950739385712671),(1733,64986551913254707258335368),(1734,941318849084186656),(1735,1058470170803470504),(1736,896281202871910422),(1737,70728027169676516144496746),(1739,4464580493531110973495),(1740,8154420235271450837128),(1741,16107135088),(1742,7932807100959110078600),(1743,7859141725703172726920),(1744,810742502202245148),(1745,8264843959344669401113),(1746,8855473106449846951968),(1747,66498779238544706291048588),(1748,1080962878159519856),(1749,70728027219221609805037674),(1750,128649974784093),(1751,8264852966545400528922),(1752,64987511238522682488291475),(1753,6161933180681942343815),(1754,1008911880251736097),(1755,864793391291850816),(1756,914299450343251994),(1757,98967926169768),(1758,15436013683),(1759,6862891410292029530143),(1760,481941788937347120),(1761,869293696008462448),(1762,1053944577990287390),(1763,6862900422988171296782),(1764,5030569953956813064871640381784096),(1766,6862837367096501084191),(1767,132506990280849),(1768,837756400431267854),(1769,128653464657950),(1772,78621994049578),(1774,9664684048),(1776,1008893188419747873),(1777,4464643543925894299670),(1778,86871888756860),(1779,3579078210303417303057),(1780,131956831387759),(1782,102264782938136),(1783,136355548946544),(1784,126454038716440),(1785,12483256374),(1786,98967590600794),(1787,1116994970222583835),(1788,5829855727767865974814),(1789,614085967227338111151822749718),(1790,123705595469969),(1791,128658296463466),(1792,869295894763380881),(1793,4464630029828477083673),(1794,869298643206905946),(1795,70729023113682817101586454),(1796,66800715464475091397607563),(1797,102262903136283),(1798,123160135106769),(1799,837748697675849750),(1801,7121285486749087408273),(1803,131956831289383),(1804,114362498031755),(1805,1058470170803527819),(1806,1085496168560468137),(1807,131956831346800),(1808,644044985431482393),(1809,7896044216647773003834),(1810,4464643554371925901368),(1811,5903674260600472608903),(1812,1080992568462647392),(1813,102264246067216),(1814,8264979067331275907094),(1815,106115355336734),(1816,711652313672663073),(1817,1080990366889271354),(1818,711654511353274393),(1819,67706967192906584519057504),(1821,7932964730244871307328),(1822,1035913683047768091),(1823,128658296504431),(1824,1008923972597653593),(1825,1053968769125048378),(1827,1053921484755689487),(1828,1080987065535692849),(1831,436866207761702926),(1832,1035913683047817277),(1833,126456320450662),(1834,74961665921321318558793817),(1835,1116994970424639603),(1836,1053965470590263392),(1838,1117024664419237999),(1840,544997681681137689),(1841,102265051373596),(1844,129206576095371),(1845,837749804301860987),(1846,53328394534929),(1847,56825306493165181198278796),(1848,105565599522880),(1849,8486367051903113371681),(1850,58034269170230913495998497),(1851,7084387480704832512033),(1852,62871558931738411075223692),(1853,9150125554641991589920),(1854,549504033443430435),(1855,1053968769527701568),(1857,6862625694617493258272),(1858,309521886523473348041890078779),(1859,132505379881158),(1860,1053968767246000158),(1861,1058470171004846218),(1862,118210990121095),(1863,132506922918027),(1865,7932820613957418115208),(1866,950310105017442335),(1868,864776896872398881),(1870,247715573772009497),(1871,7859263322892843270280),(1872,1022419930287661190),(1874,85214298890254),(1876,4243016880121228550169),(1877,136351925100664),(1878,53328394502161),(1879,8855446047466539458593),(1881,1008893182312103969),(1882,1013415479879073825),(1884,9039467613148895076444),(1885,409845160357371926),(1887,35737886261265),(1890,4612203982416274448413),(1891,13959880839),(1892,69519064361974502640803872),(1893,562999986166915101),(1894,129758144364683),(1897,720663361889681553),(1898,544988887400505424),(1900,75264672261092504791089291),(1901,132501285773447),(1903,15503376470),(1904,409860003764289550),(1909,15503909072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cce0d381bf160d 0x65c0518065056d 0x2d1629187609687 0x2c6636f8b190ea5) (w 0x140c0ce843d0d31 0x1bf436f81991632 0x257c34c4b1986fe 0x1d2c0dc8753036a)) (q (w 0x13f258cc6df1632 0x138c3a444b18962 0x3acc031874a89c7 0x2d260cc812d056e) (w 0x2445a18eb30e95 0x12c45a480db02d2 0x66405180a900ca 0x389c7594b439632))) (q (q (w 0x3541d1871b0e96 0x1940cc816f02d2 0x66409b8b499632 0x367c221409d813a) (w 0x27658c8199013a 0xde25a8c199026d 0x1d7a5b0c2670702 0x41424080b11daa)) (q (w 0x5e40cb84c3080e 0x12062138b190332 0x12040a882b70269 0x2443a58eb316c2) (w 0x37f43a98b5101b6 0x6645a1809d0142 0x20c38d409d9632 0x374412448180fe)))) (q (q (q (w 0x1c6a5b0cb191687 0x2dae02a80c3004e 0x2d860cc8b61026d 0x1d2c5b9cdfd1d65) (w 0x2d225c8cb190122 0x2c640cc80ab0962 0x2e42258cb5116c2 0x12042588b1901b6)) (q (w 0x2c6404e8b5101aa 0x5a4713871a813b 0x66415b812f01aa 0x1d2c5b98b1900ca) (w 0x27458c806d16f6 0x2c640cc8d0082d3 0xde613383788963 0x2841c081931cde))) (q (q (w 0x3acc15b807f02a2 0x2c640cc83850962 0x64e04e812302d2 0x2db40508b6b02e5) (w 0x664192832b0122 0x3aca258c1231632 0x64c3a54b499a02 0x64e0b4809d0962)) (q (w 0x3acc1c0850d0e91 0x284051828f0886 0x5a404e830b0ec2 0x6640c9812f01ba) (w 0x12045a444b19632 0x64c09780d50962 0x1d82258cb190332 0x2c441e837d09c6))))) (q (q (q (q (w 0x28404e832f1146 0x23a43ad84430ea6 0x12c43a580910156 0x4bc06e81690aca) (w 0x138e58c81990326 0x130c4278ed50161 0x1540388179076a 0x1d4c271871b00ae)) (q (w 0x2ac05084270886 0x2dec048875f16da 0x12c43a5832f0656 0x4bc2b280dd01aa) (w 0x66404e81690326 0x15c038409d9632 0x37406a83b50e36 0x1c658c819902e6))) (q (q (w 0x3acc24080ff1725 0x1c45b6874b066a 0x1c658c8199040e 0x3acc24080ff0261) (w 0x39bc17683750e96 0x6640388b5f01b6 0x20f42f640719632 0xc2c24d8b411102)) (q (w 0x32c0648b6d0746 0x3acc38d874b0186 0x1d7c0388b3d00aa 0xec58c87610332) (w 0x24c04b8039006a 0x21c7594071813a 0x1d4c03889130e96 0x2c646fe809d012e)))) (q (q (q (w 0x24e6fe8b1880e3 0xed41338407014d 0x25fc17985c516be 0xaca04bca350b6a) (w 0x2fbc04b83990bee 0x3fc44180650986 0x49c0908105056e 0x1d2c7598b3d032e)) (q (w 0x6641aa8b6d19da 0xd401d8b190ec2 0x24c038809d0072 0x48466f82b6812f) (w 0x2c640cc8b3d032e 0x25c038809d006a 0x1d2c0938b1e82d3 0x66404981691d66))) (q (q (w 0x13ba0c9c09d012e 0x29c24d84271102 0x10140988b7b054a 0x2cbc759874b00e2) (w 0x24c3a981690dfa 0x2c640b981930986 0x215a133c199012e 0x1fe42da8ea10192)) (q (w 0x29c20383b508fa 0x2c640cc8b7b054a 0x2c640b987a30266 0x20944d741338332) (w 0x99c0998a87076a 0x25c0388039006a 0x24c0b48eb30e96 0x1c60c9809d0076)))))) (q (q (q (q (q (w 0x1c40368b7b0261 0x3acc3a58b190332 0x1c60c9809302d2 0x36c09480910745) (w 0xe8a099cb190332 0x5f4036809b16f6 0x3acc3a5813300e2 0x274049809702d2)) (q (w 0x39a038cb190332 0x24e03886990332 0x17c40e08b770ea5 0x1c434c80930e96) (w 0x1d4c4ce8b568127 0x2c643a585f10382 0x25e04980710d32 0x2763a981ab0b71))) (q (q (w 0x1c458c8bb90d32 0x272049c0970126 0x1a6404b8093045e 0x6ec583407180e2) (w 0x2d5c22486990346 0x2c640cc84ff0a06 0x1d4a049c0710d7a 0x1c435e80931666)) (q (w 0x25e69b833a8127 0x342a04ecb450ea1 0x3afa073c1db1776 0x1d2c29c86990126) (w 0x1bf2099cac901ce 0x24c1bf837d0c3e 0x64e0e38bbc82d3 0x2bf20ddc5ff0ec1)))) (q (q (q (w 0x6ec3ab81c78b0e 0x75409581328377 0x4ae0dd850316b2 0x1d6c2fb82a11a39) (w 0x287431e8b1b08f2 0x1a64685874b0126 0x17740588ac90b3a 0x6ee0dd875d13b6)) (q (w 0x1d6a095c43b0255 0x6ec09582678b02 0x17145ab8b1a8257 0x1d5c28783511562) (w 0x1d6c095857f1596 0x15242a3863a8377 0xace21d8b5d16b2 0x4cc15bc1d51779))) (q (q (w 0x2ef40ed82b30267 0x1c643aa88588567 0x64c37e80930e9a 0x76c3a58ac90d32) (w 0x4cc15981bb177a 0x6ee431833a8267 0xcea159c5bb0bd5 0x6e43b543359906)) (q (w 0x32221ccc7630dc2 0x2a0453e44438406 0x1dac0a686fe8893 0x120605886e10ed2) (w 0xe42258ca3d0ced 0x27246cc44e38e4e 0x28a22cec47f0262 0xd409b45f1884e))))) (q (q (q (q (w 0xcac005461f969a 0x8d409b463b864a 0x1cbc0d5800e8c7b 0x244e53c87108ebb) (w 0x1b424cec5810ced 0x4245cb49af94f2 0xe2e1c582749393 0x1e02514c1bf1b45)) (q (w 0x28a62ac8a29187e 0x1ed253ec1b30e11 0x2672540c6e90342 0x6e43764acb8c16) (w 0x12d2583c7c70f0a 0x115400e44b58c9a 0x2c662de87f6803b 0x25b2597c32917bd))) (q (q (w 0x1a24391496d8b7a 0x1dcc61686f08d13 0x266e4cd86a49667 0xcea59ecce90f9d) (w 0x258c3c74b418afa 0x15fc19d4963915e 0x2d460a48c8e9693 0x2d6618a84a70b15)) (q (w 0x2045b0ce750e5d 0x161c19d4b6b89be 0x19ac4138e8696e7 0x2dde4128e18904f) (w 0x107e0408825083d 0x161c64183f30ce1 0x29144d8881e9723 0x14c02e8174948b)))) (q (q (q (w 0x2e5e2c28e469727 0x1e224f6c1d113d9 0x253c1c94b9b835a 0x1e434087a69773) (w 0x374c19d46818312 0x1fc63f886b2977f 0xcea5e2ce410ff5 0x22bc3b14bc79066)) (q (w 0x2dd46f048af92c6 0xecc23b8b7492c7 0x1f7c1088990979f 0x1d825e9c7590d56) (w 0x2f4c3f447f18fe2 0x2f56246863497a7 0x1bd4348892b0dc5 0x6140c4813d1352))) (q (q (w 0x260c27f819903aa 0xbc01685d301ca 0x23bc42c86a29257 0x24ac39487b70efe) (w 0x174c69b80e51a22 0x2f541ea802f005a 0xfd401685d31a6e 0x9c00184250766)) (q (w 0xec423c8115005e 0x31c5f7846708c6 0x15fc3dc48ef821e 0x200c477492b8f7a) (w 0x9c21283f50ba6 0xb400184630766 0x31c08a802f08ce 0x23bc2278ec691df))))))) (q (q (q (q (q (q (w 0x118c1d983b1022a 0x6644b1444f818e 0x11ec1d981611c1e 0x5865f7894b08c6) (w 0x2dd245bc8c5116d 0x49426f88b71a6a 0x11ec1d98ae306fa 0x252c763842702c2)) (q (w 0xc227846317de 0x394063810f022a 0x1f1c6b687e6916f 0x13ca477c7b90fca) (w 0x23ba4b1c6a51aa2 0xdf426f4b7596e6 0x58445b8b7517ab 0x252c00180b101ca))) (q (q (w 0x174c69b8bef089e 0x4540178467005a 0x2f540c44161818e 0x5844318ddd00f2) (w 0x2fbc227894b01ca 0xc4974161818e 0x3b1a45bc027005e 0x168438b492f953e)) (q (w 0x2dd638687090e0e 0x22dc2e981611a6e 0xbc016844f1296 0xecc2338bef022a) (w 0x1c5a0b0c0c708c6 0x1c242468707135a 0x12366f187e4889f 0x22de3e08de30f69)))) (q (q (q (w 0x12ac26681471ac5 0x180c24784bb0982 0x1cb43ca87c50fa2 0x1232255c7b50f9e) (w 0x2f14247448d8afe 0x39445b848d135a 0x1fd2246cd370162 0x12343de87f31a5e)) (q (w 0x34dc05880e50956 0x12ae46284f2891b 0x34dc22789830919 0x109c1f483f50ba6) (w 0xc2288ec7084a 0x9c017802d0022 0x11a41d983b108ce 0x307c76d846308f2))) (q (q (w 0x454087816117de 0x26b4433410f818e 0x19c42f18b9102c3 0x107438d872f0e56) (w 0x20945fd8eeb1c32 0x43c22c8495018e 0x231c1a981ba889f 0x1ef4471899088d3)) (q (w 0x1aa2246c7070d46 0x62403881ab124e 0x334438844cd80ea 0x1d426686fd0e1a) (w 0x1ffc31d8236899b 0x11a400584cd051e 0x86420483b507c2 0x10742b385af1346))))) (q (q (q (q (w 0x2494413805500ae 0x116441f81f707e6 0x11a62878b9e846f 0xfcc1f18b0f0acd) (w 0x133604688a9101e 0x8dc3e58bb504e1 0x39404684cd104e 0x11a42278459018e)) (q (w 0x1d40878495020e 0x137c0c48a5c846f 0x10241da8947065e 0x249421385670b52) (w 0x234454880f07e6 0x39411b807508b2 0x43c083844f092a 0x10744648566846f))) (q (q (w 0x8041f9882700ae 0x11640638237040e 0x8de0878495020e 0x108c1f9891d145d) (w 0x31c0838237084a 0x8de0878459092a 0x1fc4138c4c9125d 0x27cc52e82dd091a)) (q (w 0xb42e9844f1006 0x116424a891d084e 0x31c11b810d1046 0x1dc4444237821e) (w 0x1e4c39487b70ed2 0x354470584c909a2 0x13cc0c284f508e2 0x1c24611892e80ef)))) (q (q (q (w 0x113e22086b285bb 0x113c13884410d49 0x4344f982dd0da6 0x258a227c0c701ca) (w 0x11c64548441084e 0x12f20bac1d302e9 0x2602246c8c50b36 0xfcc20e84cd884e)) (q (w 0x1c2438387170cd2 0x1340ba441d88e2 0x11c61f9842500aa 0x11c4268c75d0cd1) (w 0x41c20e84df1bc2 0x11ec06380e5089e 0x125411b87cd08ee 0x234c2b4441d821e))) (q (q (w 0x1cbc39588670992 0x11440838cbf03f2 0x12d2227c10f018e 0x1b5c3d087450fba) (w 0x11427a866d098e 0x16040c48185016a 0x24bc3fa87610bbe 0x46072801104e2)) (q (w 0x443a9899d0f95 0x1ef2008c427147a 0xb740088751133a 0x2e1c21f8237147a) (w 0x9c21283e9083a 0x1254063844f021a 0x69c35f4011821e 0x16044d640b58dfe)))))) (q (q (q (q (q (w 0x177c5a887170e22 0x1c1c0d386c684e3 0x9c41aa815a85bb 0xb740d981990672) (w 0xdbc2f4817684e3 0xb7413880b508e3 0x66423d8a3d0366 0x9c21283e912d6)) (q (w 0x113c0868b87087e 0x24c0638477083a 0x8dc24a87cd0022 0x2d42138c451021e) (w 0x11c40ad876b06aa 0x9c438487b51952 0x25ac013842507d2 0x664049844f021a))) (q (q (w 0x28f406384510022 0x8dc3e6847708f6 0x1074570810f092a 0x3a008c10f092a) (w 0x1c6c33e867110fa 0x1e9c72742378cd2 0x1f1a138c6ad0f96 0x1c3220ec6a91d5a)) (q (w 0x312437e844f952a 0xeb2238c0111d12 0x305c59a882b1362 0xcfc59244b5892a) (w 0xc2405b86af05b6 0x156c26084bb060e 0x2dc2f98c72816f 0xf8456b85070b52)))) (q (q (q (w 0xeb410583e9079e 0x1c2c2288a4512ba 0x116438387090e06 0x23f41aa8352816f) (w 0x16bc61187171b8e 0x15402b8ba318da 0x12d400180b700ea 0x247441288ad0e22)) (q (w 0x1bf462480e508b2 0x305c38480110e1e 0x2de0878471092a 0x14544a4802d1745) (w 0x440878471016e 0xb45d18218816f 0x86608780110a2a 0x36f41d6cc490669))) (q (q (w 0x145408782191292 0x2c1469e42198022 0x26a403c807d0d3e 0x356a021c3390086) (w 0x322c11286990bf2 0xf86105852d042e 0x1ffc1f08d671489 0x305c5d185a906fa)) (q (w 0x209c46083e18676 0x4340aa89ed08b2 0x2dc10c80c70006 0x43c24a80111892) (w 0x1104672447181ca 0x230419d8471098f 0x3124072815513da 0x116441380b70022))))) (q (q (q (q (w 0xc086810f092a 0x622238c219018e 0x10e26381850086 0xf8c09b8225042d) (w 0x305c001881f148a 0x10c1be81e91ace 0x2dc072847116ee 0x43c24a821908b2)) (q (w 0x7a60638003021a 0x2a2c10b899f0a65 0x2ddc1028043182e 0x1164413800301c6) (w 0xc62483e08087 0x38e22c88271182 0x353c34089a519c9 0xdbe1aa836f17a6))) (q (q (w 0x1a426b804d0849 0x2304071836f02f2 0x1a60aa8459104e 0x10c0348825158d) (w 0x3940f4811f0242 0x116405b8011092a 0xc086810f0432 0x38342114043818e)) (q (w 0x3940218d6708b2 0x43c24a8219016e 0x1a607288da8087 0xed471683cf00ed) (w 0x20940c48075047a 0x10c0348459084e 0x125410c80b701ca 0x13dc3554043821e)))) (q (q (q (w 0x1f240b2876a80ef 0x1dc0d58079053e 0x3124072882504e2 0x116441380b70022) (w 0x10c08784950432 0x9c443e807681c7 0x39e41da411f883a 0x20420f83ef00a6)) (q (w 0x38c775811f02cb 0x2dc0088c4901ca 0x125410c8459104e 0x31c001810d021e) (w 0x38e02180930332 0x355a08fc82502c9 0x16a45d181658042 0x1764389832f0bee))) (q (q (w 0x47c26f8bd501c6 0x43402181990126 0x116424a80c70006 0x27ca021c10f0432) (w 0x2d9a071c75d020e 0x3b1a0f4c18900ea 0x38c0f44271923a 0x4424a80c701ca)) (q (w 0x38e0878043016e 0x209405b849500d1 0x43c10c845901c6 0x209424a842280d3) (w 0x43c10c845901c6 0x90c1be871e816f 0x2dac3468671130e 0x31c05b8075004e)))))))) (q (q (q (q (q (q (q (w 0x116402184b50022 0x1a4049810f0432 0x43455d808c8023 0x12540638b67004e) (w 0x232021c011021e 0x9c086850303be 0x15a2034c0c70022 0x7d40fc8069082e)) (q (w 0x10e02180c7004e 0x10f40638b8b046d 0x10c00884230876 0x1e22034c10f092a) (w 0x1c4435680b79986 0x4cc2ef80e394f2 0x10ec21e839f03ca 0x10ec21e80e283cb))) (q (q (w 0x342c53c819a81c7 0x7942fb89db01c6 0x41c51e843b09fe 0x2c0c22c847900d2) (w 0x108c212843502ba 0x43c24a80e50086 0x204c28140438022 0x2bda034c1e107aa)) (q (w 0x244a071c9db0876 0xfcc21280750312 0x276c27f819901c6 0x10ec22c8477147a) (w 0x1254072848b02ba 0x38e08780110086 0x43c02184950915 0x28ec09284fe8337)))) (q (q (q (w 0x66c0ae845908ee 0x434008810f01c6 0x4606380430006 0x10e008898502b9) (w 0x38e0638cd50221 0x1254281818d0845 0x2402087c0430022 0x4408780e30116)) (q (w 0x2b0c3e040438086 0x43e509800e81c7 0x10fc0de899b09e9 0x10fc0de4125884e) (w 0x66e02187d0831b 0x1f2a0f2c43f14d1 0x1f1c0f281e99692 0x180c1fa85d31d8e))) (q (q (w 0x119c23187b50766 0x2ecc016802f0336 0x31c24185e50222 0x1b243a987810626) (w 0x794211419b8086 0x12544378b2b0f96 0xc4c0cd80b10216 0x31c3a987810d92)) (q (w 0x2e8a0cdc0430022 0x2c20f2c0110216 0x10c22880e51bf6 0x6c45c8833a8433) (w 0x16475f800e846f 0x8da14fc4231396 0x42c063851503ca 0x79600881b10432))))) (q (q (q (q (w 0x209c4e5810f0d75 0x12540f28459123a 0x31c0d882190216 0x5ec255410f8022) (w 0xccc02e805305da 0x11dc57189a707ea 0x2474218847b08f2 0x42c24a829f084e)) (q (w 0x43c0218011018e 0x3afc092410f8336 0x43c05881111d8e 0x31240cd8043018e) (w 0x4962648760821f 0x114462487510976 0x43e0cd810f07d2 0x22c017823d15c5))) (q (q (w 0x79600880c70222 0x3b6438d83130d75 0x79408584950bee 0x31c087830b0a72) (w 0x39fc4d6410f8022 0x177c6e48a030f1e 0x109c3bf847908b2 0x125471d8423104e)) (q (w 0x4406386590336 0x2c20f2c10f0e96 0x1b043a581e51356 0x43e0cd8451021e) (w 0x3b1c0f2c4271471 0x66c06380b10222 0x178c2c381608433 0x2e745c5871b0ce2)))) (q (q (q (w 0x43c1f982190216 0x43e0cd8011018e 0x38ec2088a4d0e35 0x4408580c70cfa) (w 0x8666248ade82c3 0x2e8c28a89a30675 0x3124008810b0432 0x223c17a875e846f)) (q (w 0x8944a38c731bde 0x16a440f8427042e 0x3bac5228ba30a2a 0x351214fc08902fe) (w 0x108c4128ce5141e 0x33ac70f8dbd08b2 0x2241f98237053e 0x44085849502c2))) (q (q (w 0x118a087c10f0336 0x79421141618766 0x2c4088808b005e 0x44063819b021e) (w 0x1bac329876a821f 0x178c33841118f6a 0x43a0cdcb8b0e36 0x2792087c01106fe)) (q (w 0x119c0ff81fd0402 0x41408180c707e6 0x38a0f2c011021e 0x20cc2478111094e) (w 0x20b454f8a3081c7 0x23142888a030a56 0x38e07185f31512 0x1d24265835b13c5)))))) (q (q (q (q (q (w 0x21e45ee87530dbe 0x63c5c980e30bca 0x11ec23c837f0702 0x394233846307ea) (w 0x2c41f4804308a2 0x43c082816117de 0x38e0f280c70022 0xedc24a84930161)) (q (w 0x1082087c45101ca 0x1c6c2648089153e 0x2f742f287530ec2 0x125401780b1021e) (w 0x38c0218011018e 0x5840ca842482c3 0x1c7a071c01101c6 0x844072838111e2))) (q (q (w 0x4406380e30126 0x1c8c41285aa82c3 0x38c008837f100a 0x31c39781f91732) (w 0x108a0b0c1610086 0x5840088195021e 0x2c46c88b9e82c3 0x3940b086711746)) (q (w 0x58606381f908a2 0x178c6658b0b0ce1 0x31c0fc81610bca 0xfd20b0c0e30126) (w 0x31c29a84670a1e 0x8f4212810b166a 0x440b0808b005e 0x10fc4c18dfa831f)))) (q (q (q (w 0x118c1d8837f037a 0x179422885130b52 0x10c1a88c2a83cb 0x11e400881030216) (w 0x179422880e5091e 0x119c07180930162 0x31c008810b08c6 0x2c40c781e507ea)) (q (w 0x40c7638425047a 0x584045802f0216 0x10c00880c701ca 0x2e4a045c0e30126) (w 0x10e435a8b0308f6 0x8f41bf81bd1452 0x2ecc24a84250846 0x22407181990086))) (q (q (w 0x442085c0110116 0x20cc46284bb1d32 0xfcc5c9837f0702 0x2240cc842507d2) (w 0x118c5f7847b021e 0x22c02180c708a2 0x42c08280b10bca 0x4607180930022)) (q (w 0x4424b40439646 0x2b9477088b48117 0x16642b585371572 0x2494405828f0b2e) (w 0xdf451e8dbd0a26 0x5ca071c41900ea 0x259406e817512fe 0x27742888cfb076a))))) (q (q (q (q (w 0x15c02a804d01c6 0x1361be8a1d03a6 0x1ee43b78de70d51 0x5a2071c70d0f8e) (w 0x238c10886fd1352 0x20fc07185870a52 0xdf44ee88b30a0e 0xb046e6876a81c7)) (q (w 0x383c04982110612 0x1bfa085cdbd083a 0x42c38686fd11e6 0x10fc071810b9b7a) (w 0xdf40268421123a 0x1361db8a1d01ce 0x28f43ab899d0fc1 0x1dcc428877681c7))) (q (q (w 0xc2429b82c1157a 0x772087c2110a4e 0x36f4071810f0126 0x200c1db80e506fa) (w 0x4540868011143a 0x24c27240e38006 0x30a40b28d5719d6 0x14441be81bb187a)) (q (w 0x200c071837d13ba 0x287407380e5009a 0x43404580110086 0x125a026c003022a) (w 0x14441be89dd01c6 0x4450e804d07e6 0x26ea071c003022a 0x1ea431d800b0c7a)))) (q (q (q (w 0x5cc0ba837506ee 0x38c33583b501ba 0xfcc02e83ef00a6 0x45408681d3009a) (w 0x38240bc404d8006 0x59419d405380d6 0x38e4de833a80d7 0x4544a48927195d)) (q (w 0x1c0f98c5d00f2 0xa9c6238c37195a 0x1eba086c28f0562 0x7cc62e81151292) (w 0x394003893716f6 0x7fa087c3250616 0x14d40854111820e 0x349445e410b92e6))) (q (q (w 0x2c455285d282c3 0x216c085816107ea 0x42e6bb823d084a 0x17ac2f785bd1789) (w 0x1c1a0b4ce0f0e26 0x56c261816909ce 0x14cc29b83f50ba6 0x8f441e80b102c2)) (q (w 0x58621283e91aee 0x58429a8d7d1179 0xb401780270216 0xddc1be8111022a) (w 0x4442d810d021e 0x74c091832f064a 0xbe185804d01ca 0x42e45e85710aa1))))))) (q (q (q (q (q (q (w 0x42a086c4c91991 0xcea085c8bd0aee 0x2bc08e410f8b6e 0x3562057c3fb0236) (w 0x344208dc5850b0e 0x2e820b0c79101f6 0x1c0a0b4ca1d0022 0x18043d041758702)) (q (w 0x17940b48790831f 0x5860b481608377 0x16140c781bb0675 0x6ee0dd816083cb) (w 0xea41d5860b1269 0x5d60dd8174846f 0x5ec3c98ecb0dc9 0xb3c05f80c90ff2))) (q (q (w 0x2ab449487a1076a 0x3114103826104c6 0xe9c36284490446 0x1e640ba87650a1e) (w 0x105445d40bf83ca 0x2e7c4c985411442 0x24a44f08ccd1096 0x5ee2b985710a1e)) (q (w 0x246c3ca89fd0f25 0x814018858d15d2 0x2fc3d0884902f6 0x1e6428783a9074e) (w 0x8da05fc17503ca 0x1d9205fc0bf0bbe 0x6ec38180bf0702 0x5d629b82b2817f)))) (q (q (q (w 0x6ee1d583a50cbd 0xed20f2c7970bc6 0x2fc0f242238b8a 0x16040c7833a817f) (w 0x1e5a0c7c0bf0f36 0x17943c885e302d2 0x1e5a0c7c18f046f 0x1c0c2ef81bb02c2)) (q (w 0x180c3c941618702 0x29e43cd41bb8f42 0x8542e9423d817e 0x92c0fa8c7d0796) (w 0xb341da8bcd049e 0x1e4448b8841102a 0x8f42ec85e50f3e 0x6ec0f287990a1e))) (q (q (w 0x1e820b0c18f02c2 0x1e6c2c082371712 0x1d340b08765017e 0x5742e2899e817f) (w 0x212c36285731196 0xdac4b982eb069e 0x143f182290b62 0x5862e9850f175e)) (q (w 0x246c2d6843b114d 0x63e28783b1100a 0x5840c7816908c5 0x11743424161800a) (w 0x5860b08468831f 0x5842878bcd16fd 0x79620a891a8377 0x143c0dd81611326))))) (q (q (q (q (w 0x8de1de8ada8377 0x222c0f2888b02c2 0x241a0f2c1610a1e 0x143c1d987f91296) (w 0x8f60dd81e50abe 0xb3c28782050061 0x8f44fc81e4853f 0x241c6738bf28567)) (q (w 0x143c1d78a9707ba 0x6ec0f2855f02c2 0x165a0b0c2b3047a 0x3a7438441bb91d2) (w 0xdf43c741e58d92 0x36622d80d8847b 0x123a159c43f170d 0x11469140b98172))) (q (q (w 0x1b742758309196e 0x68c38042ed817e 0xbd631886c10d3a 0x1e04199c4a717a1) (w 0xdbe4408d78869f 0xedc1e287370161 0xe962878928873f 0x1aca1d3c38110c5)) (q (w 0x69c0d187d11592 0x8f21d4c7171c6a 0x218c1d38717034a 0x1fbc42487e6847b) (w 0x16ca1d3c5850b0e 0x31242878a2102ea 0xc1418382b90416 0x2a0c3df41758bb2)))) (q (q (q (w 0xeae287800908be 0x5ae167816b053d 0x5ac49482051885 0x25cc22c83c1075e) (w 0x5ae54c83ab0a1e 0x5aa14fca870781 0x15c451784031c36 0x2a641d5829f0a1e)) (q (w 0xeac0fa805f1116 0x143c14f8bcd1532 0xfc452a8a0080bf 0x17e02f850f053e) (w 0xb2c10b82031999 0xb344b4836b1442 0x2a6402f81f508be 0x17e287829f179a))) (q (q (w 0x3b7a0b5c27f0729 0x1d6c0fac0e501f6 0x354c132816b0312 0x2c5a14fc945070a) (w 0xe0438841c5838a 0x50c00c8674859b 0x61424984a5008a 0x11542ee88ff0312)) (q (w 0x3ec47f4385817e 0xf062de86148757 0x117a1e7c5e10a49 0xf86080849b147a) (w 0x143c3f1849506d5 0x101c03343ef80be 0x209473443f189b6 0xb41e585d287eb)))))) (q (q (q (q (q (w 0x109c277402d9532 0xfae1fc83ea8797 0x1eb21fcc6dd0f59 0x1e22208c5e512f2) (w 0x6b4166441586fe 0x6b456487ca859b 0xc4c75444178efa 0xcac1928da8883b)) (q (w 0x27fc1c6838a883f 0x2fc0cc819700ea 0x72c59987ca8717 0x2ee20e5c3390386) (w 0x72476944358372 0x18fc3c484350393 0x200a21ac6f106fe 0x148c21cc8c102c2))) (q (q (w 0x1ef421a87cb0fea 0x1d6c2f2838101fe 0x11265d88b9e886b 0xf9c49387e10a1e) (w 0x240028087129e 0xf9e03a87730eb6 0x72c2838449032d 0x200c1c087731836)) (q (w 0x1154341833b0fd2 0x1ef40048005147a 0x1eb43ad85e501fe 0x70c1f381968397) (w 0xdfc3c48381086a 0x72e0e587ad01fe 0x25121f3c5df12f1 0x3fc4bc8ba1147a)))) (q (q (q (w 0x72e0e5875b07ce 0x10d62f28d7b0675 0x200c4608ec514cd 0x10d63b987bd086a) (w 0x2c241f3880307fd 0x1dcc3fa84350f5a 0x53c378800502ae 0x17a0abc75b0396)) (q (w 0x1cfc5cf41cb8212 0x72c3e587ad0eb6 0x200c46089a302c2 0xf9e0ab86d1000a) (w 0x55c36889ab0eb5 0x1ef41f387ad08aa 0x10d40c987ca886b 0x7360e68bc2886b))) (q (q (w 0x7343e583811665 0x1ef41f387ad08aa 0xc4c49641cd886a 0x1d6c35681af082a) (w 0x1bc40ab86d112a2 0x29d20abc435039a 0x200c0208ba308a2 0x1dcc16086290c4a)) (q (w 0x55c084875b0702 0x1042020c00507ce 0x1844020833b0bbe 0x4264a8875b0f7a) (w 0x2da0abc1010735 0x37c0ec86ad03b6 0x1c445de81d50eb6 0x200c42c40b78212))))) (q (q (q (q (w 0x24f43b941cd817e 0x35540c241d58bbe 0xf9e0848711016e 0x6640ce8bc30d59) (w 0x1c4405b86f107ce 0x1e9c5be43e78212 0x1ef438886ad033a 0x2aec08480b70de2)) (q (w 0x42438883e701be 0x17140ae40b78eb6 0x7860f0834d0a06 0x36a21a6c0e50735) (w 0xcbc09b8a070072 0x1bc41978e0101aa 0x6843c486d10d5a 0x6640d681a70356))) (q (q (w 0x1d6c05b87cb07f2 0x25021f3c1090e22 0x1b721fcc1d301aa 0x4c2208c6ad0356) (w 0xbdc2e48cc10186 0xfe44908da90596 0x1bc40e980d50822 0x1ef405b87cb029a)) (q (w 0x42438887ad0eb6 0xe8c061880c87f3 0x3541fc83770262 0x1f2c0a686f103a6) (w 0x1eb43ad87bd016e 0x17421fcc1090e22 0x32c208c5b508fa 0x1b40be81730192)))) (q (q (q (w 0x248436e81ab0d5a 0xfe41958325083e 0x53437880d503a6 0x1ef405b87cb07ce) (w 0x42438887ad0eb6 0x1d6c6af8788829b 0x1b440d386dc87cf 0x1c443d683e7029a)) (q (w 0x1d6c05b87cb0212 0x1c441a68184829b 0x5321a6c14d0212 0x1c440d386d102ae) (w 0xd3405b87cb0212 0x53622f8db0816f 0x19321a6c0bf0c95 0x2fc44443f9817e))) (q (q (w 0x107e05f866e882b 0xb82000c0bf0001 0x2fc5a742e1817e 0x116e05f856e886b) (w 0xa5a233c0bf1971 0x2fc3224297817e 0x11c605f88f488d3 0x97223cc0bf1431)) (q (w 0x2fc332425d817e 0x52e05f814a88f7 0x11a00dc0bf0035 0x2fc11f4047817e) (w 0x120e05f8858847f 0x2ba255c0bf0d5d 0x387c4a240af817e 0x1d6c70b8306817f))))))))) (q (q (q (q (q (q (q (q (w 0x366c05f44b59c3e 0xb343c440bf82d2 0x5fc65442cd8f96 0x132e0bf859a898f) (w 0x29f2026c0090099 0x13b425c44c7898e 0xafe2f282be8973 0x1eca26bc583151d)) (q (w 0x175c24444db8bae 0x13be2f283088913 0x13da293cc850a21 0x175c5ac45298bbe) (w 0x154603e83f88a5b 0x156e26f8af10d15 0xcea2afc16900a1 0x3ec478456f9372))) (q (q (w 0x1dc468387ec8aef 0x166e3f787590f0e 0x38ac37c81ab190d 0x16ae6418a908b53) (w 0xbe638882f90d25 0xcea2d6c90d0e1d 0xb0c18445af9b8a 0x17264de86768587)) (q (w 0xa943a38b4d1b09 0xd403780a10556 0x6ac0d686b30f1e 0x1c5c0cc87d117d2) (w 0x3a341da898f0ba3 0x1b5c543819910ce 0x219a2f0c39b0752 0xe6e2f0839b1146)))) (q (q (q (w 0x2f22f0c199131d 0x28443380391242 0x6b43c781990ba2 0x1acc03781a70dae) (w 0x2fa438b87d10356 0x1bc0cc80a7080e 0x1c5c3e881ab0d66 0xdf43bc440797d2)) (q (w 0x1d8415887f51596 0x101424d45d18f1e 0x35449080bd02e6 0x2ac042803910ce) (w 0x66441285d1080e 0x1e3c03783b30736 0x69c36b8be9035a 0x17843e881ab0d66))) (q (q (w 0xf0c43344058e2e 0x30606e80c1076a 0xed401288b910cd 0x126c0608775025e) (w 0x10140cc8be9093e 0x3044c4822e8183 0x2b243e840c18332 0x3043c78add035a)) (q (w 0x3061d486d70e2e 0xf6c74984650931 0x8bc5ab84d507c6 0x1bdc3c787d11a16) (w 0x1acc0ce81a90356 0xe6c1d486d70182 0x65a060c7170332 0x3b344e6439b9246))))) (q (q (q (q (w 0xc121d4c4310ae2 0xc1618a85ed0b3e 0x15f43fa889b1465 0x172c3a344058fde) (w 0xef41da8a030a92 0x2dc4297440784b2 0x1fd444d8a1f080e 0xcea202c51f080a)) (q (w 0x2d7436b44079c7e 0x135641a833a8933 0x1e24388841715e5 0x167e0b48aea882f) (w 0x1b740728ba100a1 0x2ba0eac74f03aa 0x13c427a8013028e 0x69c08e818510aa))) (q (q (w 0x2be25b801381d6 0x91208ec50f1099 0x270447c87150632 0x255c21f82b10126) (w 0x25ac08d89f30e22 0x161c2c081170c52 0x13b40d3837f048b 0x2e3421787848ba3)) (q (w 0x6642e88a290f12 0x16042c281bf022e 0x13b40d382450b0e 0x10bc1bf81bc885f) (w 0x13b408b81a7048a 0x1ab40d58710822f 0x30c6c185cc848b 0x2e643ae809505ee)))) (q (q (q (w 0xc94098804d0022 0x27cc0cc837501b6 0xc941958cac885f 0x174629b85ea8b9b) (w 0x1c542b988f90b2a 0xcbc1ce8be50b2b 0x27cc314830b064a 0xdfc08d85850e1e)) (q (w 0x30c03981728bd3 0x134128866919f6 0xa9c61b80db0262 0xdf40cc85e90746) (w 0x30d42c2870f13e6 0x9c4098407386fe 0xbdc67d8c9f08fa 0xa9c61b825101b6))) (q (q (w 0x1652138c0030746 0xc2c1978b4d073a 0x1cc00282d704e2 0x27cc3148199186a) (w 0x46c1be85850e1e 0xd5430a407386fe 0x1c5c47c856b0746 0xab4580832b165a)) (q (w 0x66408d870d00e6 0x161c1bf89f30c4a 0x1acc31283c080e7 0xe8c389835502f6) (w 0x2c0419585fb0ad6 0x66410282ad0a82 0x1aac1bf89f306fa 0x9c62c386a90b0a)))))) (q (q (q (q (q (w 0xb5e1bb83751959 0x14ac4548ec70261 0xbde2c8858f188a 0x157455e89ef085d) (w 0xbdc01886270b26 0xe8c1538cad01b6 0xbde16b89f30332 0x143c160891f0b45)) (q (w 0xf0631486250a0e 0x2c45248ba50ff1 0x93413186a31aa2 0x24741e08bdb1616) (w 0x173438985730b2e 0xb5c17b832f073a 0x1aac354869b04e2 0x161c12280730356))) (q (q (w 0xdf42c289f30b02 0x24c276819906fe 0x1cc1bf8b8080e7 0x9162c0878880e7) (w 0x9140e085810d59 0x8c4620424d80e6 0x143c098812f173e 0x98e1c084488463)) (q (w 0x14ac29d88e10b31 0x4ba138c4190836 0x4c41388533048e 0xef452942d7842e) (w 0x33ec5e7891d076a 0x80c1688251019e 0x8c413182d7040a 0x3fc0a780d5032e)))) (q (q (q (w 0x143a007c381001e 0x13ba101c5071836 0x1584160858d14e2 0x332c118c20312e6) (w 0x65c4ae80e50022 0x54423983f3148e 0x6dc0cc80090112 0x161c35485850d56)) (q (w 0x9341c0869b0126 0x946276807309be 0x163409688df1889 0x14d429780230a7a) (w 0x291c66582030047 0x40c48e883101ba 0x94400788390792 0x1aa41c080930d36))) (q (q (w 0x6642c285870d56 0x6dc26f81170ab2 0x3e12684ed00e6 0x2cdc6658c1b0efd) (w 0x2f3c48e42518ec6 0x5b41688d87019e 0x3540cb82d7040a 0x141c12881f9029e)) (q (w 0x6644d080930a1e 0x137c1c081b709be 0x4b41168d86819f 0x65c16b82710832) (w 0x137c0db814f01aa 0x2e9a0b6c3c90332 0xf240b687230cb2 0x6dc26f8199019e))))) (q (q (q (q (w 0x5b6044839a819f 0x53c116c263032d 0x6641e4816d0e46 0x247406e802284a3) (w 0x9445cf88390702 0x6dc26f8199019e 0x33e2c387848047 0x1d8a128c5850f0d)) (q (w 0xfcc3bf83810462 0x332c072801108e6 0x3fc08280930e46 0x33c12880230206) (w 0x137c126800f0382 0x45c27680730ab2 0x8e01c812e801f 0x296a067c50f12e5))) (q (q (w 0x37466588830406 0xfcc1fa81050f7a 0xe043b980930176 0xcc06e8db28463) (w 0xf240818035104a 0x424118867d19c6 0xce0cc80870b02 0x91401985811d5d)) (q (w 0x3c27681170ab2 0x299c3128b3a8067 0x1a2407f81c90272 0x45c2ac8e8f1d32) (w 0x10841f4883909da 0x272c1e28ccb010e 0x4260078033087e 0x7da118c0ff0389)))) (q (q (q (w 0x7f45db8e5513ae 0x35dc11882010e56 0xedc1e28ccb0212 0x3a3c21f88391396) (w 0x3c0cc80870066 0xce27681170ab2 0x1bfa084cb9b0e21 0x1e3a126c763035a)) (q (w 0x4da128c717035a 0x31746c742638662 0xb4607f8b5484e3 0x24ea16bca0b0eb5) (w 0x50c0c242f78582 0xe7614e801a8737 0xf063bf81490ec5 0x106608380350ac9))) (q (q (w 0xed2217c8871a99 0x36fc37f444981ba 0xcec1be86f888e7 0x69c639811708fb) (w 0x1be419d452f8126 0x14be1bf852e8a67 0x29c00f88cf1089 0x14d445988248a6b)) (q (w 0x8440b489568a6b 0xa9429a8ca10a77 0xc2c1968c3900da 0x6644f9837d0126) (w 0x328408c83088a6b 0x46629d82c10bbe 0xed229dc0210675 0x17ec5f285c50a9a))))))) (q (q (q (q (q (q (w 0x16d22a6ca070bee 0x14ea2b0c2cb0b8e 0x2ac5b782271086 0x117c2b08be50556) (w 0x10cc0378639108a 0x14d470081190a9a 0x6cc1be8863016a 0x13b4049819913e6)) (q (w 0xdfc29781a7022e 0x14be19c85c88233 0x17d429ac5bb0c29 0x2b2c049453b8a8a) (w 0x15862b98dce8a9b 0x14a4367854d0da2 0x24c1be82a50d7e 0xdd4066458d947a))) (q (q (w 0x3365968b4b064e 0x163e155832d0745 0x1b441be854d0d7d 0x3364f9858d019a) (w 0x13b408c81b3140e 0x1afc22586d68b1b 0x2d2c2c7837d06aa 0x27cc36381990b1a)) (q (w 0x4640d980cd0d6e 0x31344df444b89da 0x209405380ab00ea 0x380435f81491166) (w 0x112c1be806d054a 0x27cc3638199019a 0x46435b81b309da 0x6ce19b8e00819b)))) (q (q (q (w 0xcde2c381690d99 0x112e08c837d1bd9 0x16d219bc3370675 0x25da2c6c2f105ca) (w 0x176419b45918a0e 0x112c04980cd0daa 0x12c404940cd8232 0x3361bf80cc8233)) (q (w 0xcea19bc1e70d91 0x904238444b98e6 0xd261a383490476 0x56a2cacbb5060d) (w 0x114422f87b50cf6 0x1c24461852f0b1a 0x1652177c2ef0ed6 0x163629785b30a1e))) (q (q (w 0xf1421f8b711745 0x1f2c3e382b31b9e 0x16342d9c5810b0e 0xe8c17882e505de) (w 0x6cc18c8c9d06ea 0x1c2407588910f9e 0x6ce1be876b066e 0x3844128bab003d)) (q (w 0x3274459806d003f 0x1dac19383970a5e 0x3862d981b306fa 0xb961d18e011c6d) (w 0x1b429788b3003d 0xe5c0708c9d1186 0x1dac0d982e5064e 0x3341bf819906fa))))) (q (q (q (q (w 0x39644cc40e18126 0x6ce19688c306fa 0x38a427b853b1851 0x6641d183551526) (w 0x39644cc87d10f92 0x33446181b31c26 0x15141f741b381c2 0xae4160833b1852)) (q (w 0x30a45da830885df 0x26641778c7905e3 0xcdc1bf870901d6 0x321c2d98093019a) (w 0x3840668e130ed6 0x210c3e342ef8366 0x28842ca43ef8b0e 0x1daa1f7c3ef0a5e))) (q (q (w 0xcb444883ef06fa 0xbbc1858233044a 0x1c2407580e10366 0xdfc06683370126) (w 0x22442ca40e19592 0x1f2472c84f68367 0x22440d9802d0467 0x1f2c2c0876b0a5e)) (q (w 0x1f2c2c0852f140e 0xa941558c9d0562 0x153450342ef8ed6 0xbbc196c3190f9e) (w 0x327438480eb0f96 0xa94564837d0ed6 0xdfc07082b10556 0xbbe04980cd066e)))) (q (q (q (w 0x1f2c19b832d0125 0x174a196c0cd0ed6 0x8cc04a805f092a 0x14bc50388910366) (w 0x1dac1778217065a 0x3274075858106fa 0xa9456487090f96 0x24c07082b10556)) (q (w 0x3361bf80cd066e 0xcea070c50f0061 0x257c26341b39892 0x271a066c37f019a) (w 0xdfc06689f301ce 0x85e0008672819b 0x8ce37b89f50de1 0x1acc62d837d0d35))) (q (q (w 0x8cc0ce86b10d46 0x140c5fe8099127e 0x216c0cc80e709fe 0x81461942ef8332) (w 0x29ec1be8857059e 0x574080810708fe 0xcb628184ff1386 0x2f0c0cc80cd05de)) (q (w 0x1340fe42ef8332 0x11a40c541fd820e 0x362c0fe8134866f 0x66406680390656) (w 0x1bc42783b487df 0x4a409180a10152 0x48e1d1815b01ba 0x5e4192806d0e8d)))))) (q (q (q (q (q (w 0xddc3a3447f8746 0x404060449586ea 0x48a263cd0900aa 0x1d1c263806d017a) (w 0x12541d1847f064a 0x11fe0cc80cd07de 0x292405e80550245 0x37d4263c06d02f2)) (q (w 0x14ee70283a3064a 0xc9464e8377098d 0x11fc29d84c905ca 0xfbc0cc80cd05de) (w 0x25ec737447f8986 0x40406a800d00da 0x330468480a4898f 0x11dc1da882500de))) (q (q (w 0x56c24d849f0eea 0x11de41280aa814b 0x35ac62e453b82e2 0x14ec09189291a12) (w 0x374094849b08ca 0x131c42b832f014a 0x29e2052c3a3064a 0x7fc7358da9126e)) (q (w 0x294083804d005e 0xbbc1d18325098e 0xbe1f78199019a 0x2f7c0a48b511319) (w 0x24847028a35092a 0xd541ba8377186a 0xfbc049847f005e 0x41c4ef402f86fa)))) (q (q (q (w 0x36c0808130814b 0x80402681308247 0xc9406d80a50246 0x132474a836a814b) (w 0x15344258c5d0e8e 0x370c5f28c9d1bea 0xbbc1be80a517be 0xa941f78199019a)) (q (w 0x68464e402f805e 0x126a052cda117ca 0x230a091c8ab1d3e 0x148c3da41ff8b66) (w 0x22445f481ff07df 0xa941d1832f0342 0xbbc0178543014a 0x2a020ffc0cd0332))) (q (q (w 0x35741ff4465891a 0x1b8415283a3065e 0x150c052819906fa 0x7fc01782ef019a) (w 0xffe0ff802f0dee 0x1614378856115d9 0x7fc37583ff0b02 0x3342a180a5054a)) (q (w 0x1c420ffc2ef005e 0x16142c0870f0ac2 0x7fc639847d054a 0x29415283a3065e) (w 0x33404981990a86 0xe5c052c02f05de 0x14ac50d849683ff 0x144c6378abd0bee))))) (q (q (q (q (w 0xb045d6870f0ac6 0x2ffc63185f687ff 0x31cc61e85b70e22 0x134c1ff811b0676) (w 0x9bc5f486f908e6 0x334049836d04c2 0xbbc38480a506aa 0x7fe0ff802f0db2)) (q (w 0xdea1ffc5810e85 0xbc0ff847d86fa 0x11f405241ff814a 0x2bb43e4447d805e) (w 0x1bac32d876a88ff 0x9bc1528dce891b 0x1bc224ac0a508fa 0xbc0d084730a9a))) (q (q (w 0x29423e836d03fe 0x11f41b6848d092a 0xd5401782ef0126 0xdea1b6c1ff014a) (w 0x11fa23ec0a5005e 0x12365f486eb11a2 0x12343628c291711 0x11f4130826f17d2)) (q (w 0x1f2c3b5813b0b02 0x294177802f0dd6 0x2e2223ec36d03fe 0x24c36281651006) (w 0x17da246c1a10de2 0x2de46ae832f0a6a 0x398c246847f0ada 0x334130826f17d2)))) (q (q (q (w 0x1bc4239835505de 0xbc23e837b0342 0xdf41b681ff014a 0x2941378dce83ff) (w 0xdf41bd81ff0562 0x165a052c02f014a 0x231443188e9153a 0x1bd20ffc5b508b2)) (q (w 0x221c3e787150342 0x2fa42fb81ff118a 0xe8c1aa82f305ce 0xbbc01781990562) (w 0x7fe06680a5064a 0x1f2c38881a10de1 0x9be228846484c3 0x16c4173c5910dd9))) (q (q (w 0x13dc576826f012a 0x17dc11986f51aba 0x7fc13085810126 0x33405283250342) (w 0xdaa1b6c02f05de 0x2bb4137809505ce 0x8cc37a8d5d09ee 0x68413085810126)) (q (w 0x8cc2a685c68467 0x7fc130836d05d6 0x294017847305de 0x281c44883ee8467) (w 0x4ec5f48363191e 0x24c11986eb0ed6 0x7fc1308581014a 0x112a119c2ef005e)))))))) (q (q (q (q (q (q (w 0x14bc545426f8b02 0x1604066809304de 0x98405282330dfe 0x296177802f03fe) (w 0x398c64381a10df1 0xbe177802f014a 0xba052cbb5050d 0x11e419b402f86fa)) (q (w 0x8ec106820f0c92 0x686144828b0482 0x208c080804d0401 0x36c19286270262) (w 0x334177802f1bc2 0x13426841ff8332 0xbc6f080cd0202 0xcac098420d85de))) (q (q (w 0xde08380368467 0xfa120c3df093d 0x3340cc82410466 0x664097820d005e) (w 0x33460980cd041a 0x3a3408583b4807f 0x41c1d1832b1532 0x32b40d58c9c8217)) (q (w 0x83615682a7186e 0x8ce003800b09a1 0x1764120c0730675 0x122a137c09304c3) (w 0x161c3e3891d078a 0xa263c58092850f 0xa241438b3709a1 0x37406a823303fa)))) (q (q (q (w 0xbc6f080cd007e 0xcea153c1ff05de 0xddc08584d1050e 0x3740cc826f054e) (w 0x7fc106803f01aa 0x334177802f1bc2 0x16a404985d90bce 0x42e177802f06fa)) (q (w 0x1f4435981ab0e2d 0xe8c1bb823284df 0x42c389832f18fe 0x3540ff8199041a) (w 0xbc6f080cd007e 0x7f453b410b85de 0x91a0fecabd065e 0x9609a849f004a))) (q (q (w 0x8cc012804d0221 0x6641978abd03fa 0x33401f80d503fe 0x96177802f1bc2) (w 0xaec2e0835f05c5 0x1dac2c081a1061e 0x1cb43e287090f96 0x90438486a500f2)) (q (w 0x1362d480930bb2 0x1c4c04985a904c1 0xbbc017837d004a 0xdf4389804d1c92) (w 0xfc068810b004a 0xbc13782ef005e 0xb3a012c37f05de 0x1f1a017c8571b0a))))) (q (q (q (q (w 0xfe3c286a90382 0x282026c1b10675 0x1b8a066c0a90816 0x346274869d035e) (w 0xed400383c311d5 0x2822003c06f00da 0x140c26f410b8332 0x2aa401281990216)) (q (w 0x446281896a8217 0x2aa401281990216 0x940cc81108217 0x5c401b41119552) (w 0x1a01bc4fd16ae 0x106409a812f01ba 0x41c01b84df006a 0x940cc810b0222))) (q (q (w 0x140c6da40079552 0x2aa40128199000e 0xde73987c6800f 0x25aa085c24d0ed5) (w 0x56434541119d6a 0x2aa4012819909be 0xaa0acc00707c6 0x2aa40128159006a)) (q (w 0x2aa40128eb48057 0x1c06e815c82b3 0x6640ac8107025e 0x56408381230056) (w 0x48e01580050332 0x5665bc85e30125 0x3040ac856714c9 0x1bcc54c80370006)))) (q (q (q (w 0x4d41158dbb0812 0x3a341da80cd0832 0x37447484171146 0x25ac0158107025e) (w 0x9426f80071b6a 0x1e55481230332 0x1f42015ce77190d 0x36c1bc40c184a2)) (q (w 0x33603289ed02f2 0x32c0128a731451 0x4140db81c902be 0x2c1a083c0251452) (w 0x28a408285871742 0x43c15a4123804a 0xec1da84130ca2 0x319c37b410f8146))) (q (q (w 0x25340dc8eaf0dde 0xed42048567115e 0xfc4087884f11d2 0x3a640918677150e) (w 0x13c02e80930732 0x41c03f819700b6 0x945148105036e 0x174330404f8332)) (q (w 0x6dc083807f032e 0x940cc8a29020a 0x16c6478a8680b7 0x13c3c086eb06b6) (w 0x1fc0cb80930272 0xe640db8105020e 0x13e01281991452 0x1f2c5d08e8f1391)))))) (q (q (w 0x16e2c385810f8e 0x1764e481c50e5d 0x257411c8bb50c85 0x54403283f300c2) (w 0x1dac003808700ba 0x13c02d80250f02 0x2e3c11c80a4820f 0xfcc734806112ba)) (w 0x41c02e813900ca 0x1e04003805b010e 0x2dc04f004a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769933346462318598),(3,14429511713),(5,98967590600843),(6,98967590600851),(7,79172287078433),(8,1728663),(9,2028481148239097681589660148817945),(11,475416732267682800230327599136),(13,272377034186566947265375887374),(14,807172573168957124943756845128),(15,304928229116587880633407265461721013297292),(16,126451823632439),(17,6235720156976914792593),(18,14429986849),(20,581901339631721300074712416320),(21,8265006138415519850529),(22,1058472920454586482),(23,460567799948254469769303048328),(24,127558852821160),(25,71032915162900064906256417),(27,8486511185786645037089),(30,67707741622845122499837974),(31,8486511185785705512993),(32,1080951331609247855),(33,14430052503),(35,145657469609199642671983077534381105168402),(36,36876480659258539616886795),(37,1121528812595151024),(38,1116980126950473783),(39,67707778836127881226043425),(40,14362820694),(41,507612241893141447603477659787),(45,4766920918982368109224560486514721),(47,1058472920454709362),(49,12953460790),(51,114362967793803),(52,123709219676313),(53,1035930177064779831),(56,10268098593),(57,869273900369584161),(59,1053921485830144016),(69,14430027927),(72,869293696008462390),(73,442401),(74,9150643533480057020530),(75,126458199490670),(76,1013431425616298014),(78,7919747126),(79,71334740848004539675189385),(87,2454419179369517882660587839938585),(88,1753174),(90,6862900447730471485473),(91,1080944732324888602),(92,1315880095114135659205300180146420103166115846),(93,716158662482206859),(94,8117414157133615882380),(95,16107888752),(96,1008911880251473953),(102,36557664567296283110920755034629218443),(103,8671010161618616205426),(104,7084252369418885275673),(105,64469342855604394662855955021918552082),(108,64987621918987124745617555),(111,1013393482733314071),(112,1058473471284412530),(113,102262501171310),(115,15101075613),(116,9187293788211378331784),(118,837699219652599830),(132,8855301933377975492641),(133,8265006138415519318049),(134,4612235521360850067547),(136,105563720712225),(137,562999986703556637),(139,61029405171737),(140,7718420513),(141,86869069914142),(142,9150643533478379274354),(143,7822311287950268309643),(146,53332555817014),(149,123705595158582),(153,15100780598),(159,4612235507614672707613),(165,14942272559708702466054),(166,64986330538815023928729714),(171,118207768846450),(173,544750443661998666759114227858),(174,15101231313),(176,129208120254578),(177,58031797040771971437297695),(178,126456320417847),(180,1892567),(181,499935296524386319),(182,8670987616130876752011),(186,69820004526785198222139414),(189,614091106010995561614577926258),(194,17594266632214),(195,17594266632206),(196,17594266599438),(197,17044175241230),(198,8892339564756386119713),(199,1121520566324584562),(201,15100797085),(205,968354193495605367),(216,136350113128503),(217,15704440942),(219,1008911880117420065),(221,1085497266796888209),(222,1008911879848984609),(226,5866771763054372855950),(227,126452025417831),(228,716157013416132753),(229,8671010164365583343730),(230,594280735781251940540660047889),(231,1117016413451837497),(234,4868350289393844615085501807067167),(238,837756395733647382),(240,1121520015226642546),(242,67705675754146449611554842),(243,123709487775768),(244,8855446028775244750944),(249,98967590600871),(250,126997284249623),(251,1116972981198831730),(252,124804368777350),(253,14905419600110310195234),(256,99515601338502),(257,71032915320488666857955383),(260,194620672491619),(265,132506721984657),(267,1472695771055865862),(268,131957100691574),(270,4353927053985890902057),(272,1121528814138736845),(273,1121531011081502834),(278,4766938253466504877801756089729158),(279,123709018349721),(280,5866771764703640297614),(283,1058472920253817031),(286,68177975582745),(287,15052993577442018517068),(290,131954281144384),(291,128102769434758),(297,136353804140654),(298,9187564043226246914162),(300,1121528813870252205),(302,20771662175346898966231294447360548936),(305,9187239745015581409416),(306,67078129041473),(307,16107036726),(310,544751652587908354480348020884),(312,1058456975187476648),(313,10201554968),(314,36876480519631560019206193),(315,4612095881731566207007),(322,6825826795254442287142),(324,67078330368033),(331,1823976542863245327),(335,614090799536262534418621792287),(337,2271877482961575959455378239143952),(345,132505580740743),(346,594274090083926924079702065292),(347,15100780697),(351,391845606865551379),(353,4353949545591721869331),(354,132504104345705),(356,102816485367922),(357,99517816004722),(358,8855446067262782308385),(359,102266662445202),(360,5903674262249740066952),(361,98968060182643),(362,9187564044875917172917),(363,1080966172868739123),(366,711652310518546465),(368,20771662185251023817211120256314605640),(370,4543737651690220044629892014415968),(374,19608425347941423705113066569419898886),(376,8486511133003174264854),(378,864778000075456545),(379,36574359992890324420911129),(380,72541378996576721530257438),(381,4390617853758443618327),(382,123709018349725),(383,37783396492986988374745143),(384,117658348617751),(386,299617157061888157440742449174),(395,4243251068951186563121),(398,132506252296334),(406,68010010322557285465981042),(409,7084094713191532593184),(410,128658296488054),(413,8188248174),(414,132506722246832),(420,302087594944998184267169349638),(422,1823976541990764550),(423,8265006102676626735136),(424,1121530463406276722),(428,1012665177679282912195445588002),(434,4612235516410161750042),(437,124258908258418),(439,74961665921275683389489184),(444,864795044787683505),(450,2332729673507765141238047370895382),(453,14525389882545827819879295774640319200737173446674),(455,35738154893360),(456,35738154893344),(457,35738154827808),(458,35737886392352),(461,409845160357314579),(462,279807698028176911841041309710),(463,1040440921235578911),(464,702640710666862623),(466,9150643533478043730034),(467,1121528806688833647),(468,132506923409594),(469,4243161012903638130719),(470,15705358454),(476,1468229558448218118),(479,132504641331335),(480,864793387331739675),(485,114905475416152),(487,4058752127208774098982),(490,123709823656089),(492,132506923409606),(496,118207768846459),(499,72542633231058545368358938),(501,32039301384531013370200070),(506,129206844530827),(508,1841990940500246534),(511,64878904483899),(512,7121289988699447361689),(514,75264155603633600939819119),(515,1053968764964388982),(519,128657222721642),(520,9150580471538388451442),(522,1747451636638908488),(523,1080969474289303585),(526,4243043903368260214809),(527,1837523629186318408),(535,5030592236877483191144747245207585),(538,15089702383366206349318),(540,131956495761519),(544,17594266599441),(545,1121528813870399661),(546,72845344589573134576918664),(548,918844285683703957),(551,8486213909725110001694),(555,12470404365078758055954),(556,118211795902578),(557,33853944816845430664527916),(558,117112149532786),(559,118211661160562),(560,1080992565912526906),(563,18278913334047361019008721475162226694),(564,14351814606019314769930),(568,247605841542286926641138581510),(569,6862900449929494741025),(570,9187564045425672847533),(571,7822212208757929246856),(572,14351832620417824284678),(573,34456525915544701768908806),(576,67707741942639184050602039),(577,33249149680969713839235089),(579,29319845736439718850330655),(580,544999333096513592),(583,531473140380483606),(584,531473140380385302),(585,531472590289027094),(588,1085491215791521816),(592,563003285842771994),(593,7932775558715596824602),(597,14315123814493904920648),(598,9187564043225106022514),(600,7718420535),(602,1080990361922764822),(604,684600475781701665),(605,549489738181656650),(606,549489738181656602),(607,549489738181591066),(608,549489187821797402),(613,102265050619931),(614,941321048107474976),(618,1117019165787373678),(619,67077927690343),(620,1053948428160032798),(621,544983388365709337),(623,1008911880251637793),(624,8892389092256384262289),(625,74960485203536582145425440),(626,3579078210303484485654),(627,517964540790104138),(629,391843406298734606),(631,391843407506751510),(632,53332488683552),(633,53332488618016),(634,53332220182560),(635,8188248171),(636,4501419935184130924573),(642,74962256302711064495333524),(645,194621209395299),(646,562985691509096496),(647,129208120270962),(648,15705358563),(649,15436898419),(650,15705333875),(654,117655663960165),(657,68727396483163),(659,8892384610648331813041),(660,67077927690295),(662,302093943761077187263253110816),(663,63229301055543),(664,70125962543777011645227095),(665,837756400029253662),(668,136352327991353),(673,869298093518168209),(676,136905372598441),(677,1085494518957547689),(680,15089589791725382131722),(684,1008911879848075288),(685,8892195421527541555231),(687,15503671382),(690,815239503753166984),(695,1117019159613300846),(698,1058458625931436205),(699,35667554821614120716255263),(700,62869382044766838754787354),(709,302093037066712476841127903264),(711,9187347846800874930321),(717,9150639008438341681184),(718,547233880043450850055872970886),(719,1040361752640086042),(720,563014831520358491),(725,128658296455283),(726,1053929182612865054),(727,8633913982896099409950),(730,134154512908402),(732,12952453150),(737,563016481593237611),(738,136905641074802),(739,136905640812658),(740,102262299803703),(743,134704402956403),(744,1049405241550602296),(745,1058472919313989746),(752,15101173793),(758,545000433883217976),(760,941305654273114137),(766,1121530463204581529),(771,15704481907),(772,63229301317719),(774,15704481856),(777,563017031416119388),(779,563017031415988284),(780,563017030879117372),(781,58033826439365945212018721),(782,8486367044206531452959),(783,58337017197027276717432967),(784,1053928078671527962),(789,9187559539076595515507),(790,1121523863517569138),(791,85770228949019),(793,4612203968122623287322),(794,86869338341406),(795,67078129066049),(796,7563885732483159957646),(800,508942495712010265),(801,302090617444014654430241890330),(803,1058472370631721099),(804,14315123789751604543522),(807,15089887040847405711394),(810,3187043),(811,3187015),(814,914332989542064274),(816,116561789722766),(817,56628540211242),(824,1035908187906162790),(827,67077927714871),(833,7718395991),(835,132506251944089),(837,864778000343892001),(838,1053922586415644778),(843,544971292731129894),(848,864778000343449633),(858,968390481808711825),(865,1008889883777048600),(878,391843406298734618),(883,1053928081825964123),(893,914281307998478367),(909,80273610948662),(911,837749804301860922),(913,864771402066083904),(914,711631968949428294),(915,1116998273186873401),(917,80273610948698),(919,1008886590141939808),(921,563003285842886688),(925,4243165518152532975642),(926,9150125555743046950934),(927,896269657999597593),(929,64878904459323),(931,98967590600828),(935,1080966172666748955),(947,9150593984536695742522),(954,7416298266895443984529),(957,1022381993511927846),(958,8855301933380123099169),(965,67078330368055),(974,842271545871089778),(977,121510397894811),(978,1008911871862104089),(979,1080950781652107279),(984,67077591982135),(1004,1121528813870293106),(1009,1058473471284658290),(1013,7822140142917352784008),(1019,544999332425162777),(1020,124259646742642),(1022,15705055355),(1023,131954281414705),(1024,8302030238648714027038),(1025,16108011631),(1026,124259109585010),(1027,4575310497569269276697),(1028,4353927053985891008567),(1032,129206374768782),(1034,1121520566459342962),(1035,8264979067335235330075),(1036,1121528813870358643),(1037,1035930175721955355),(1038,8855473062466563088465),(1040,9150666051479267770566),(1041,14430109831),(1042,14228791441),(1044,8596727727235715833911),(1046,8855446067262715068448),(1047,110514207334542),(1049,15704998011),(1051,131957100691567),(1052,127007552954503),(1053,409860003831472142),(1054,16644751479),(1055,16644882551),(1058,80274080784414),(1059,562985691509030944),(1060,1121528814138876018),(1061,98968060395688),(1065,247715573772001294),(1067,102266997989522),(1069,16175079584),(1070,8634085138373972074527),(1071,1085491218744877209),(1072,1121528814071767266),(1073,1523835),(1074,58034047669667897658761280),(1075,80273610948732),(1076,6862904954082770862138),(1077,127008023118026),(1078,1058470170803519626),(1080,118211728736406),(1081,9187564032779745624237),(1082,75264524655623512339390578),(1083,1121528814138876129),(1084,117660630048832),(1085,117658348347422),(1087,14362312823),(1088,1117015867252219958),(1090,1117015865775882297),(1094,136350046019614),(1095,136352327721024),(1097,1099002568255373426),(1098,74959230550247482228883486),(1099,14430052467),(1100,105563720744993),(1102,118211460276366),(1103,517964540790104090),(1104,56826413324833400894414988),(1106,136905372827849),(1111,105565599793213),(1112,563014832325771329),(1113,1121514519010951282),(1116,118211795427475),(1119,131957099716711),(1120,16108044399),(1121,128657893744736),(1126,562985691307573277),(1130,436899747497443360),(1131,4501523500931586908186),(1132,6494024117452704669832),(1134,292764214429425678),(1135,136352328261805),(1137,15435776039),(1138,544999333096251417),(1139,292764215570333721),(1140,132505379938449),(1142,13288218639),(1143,9150621011626380943392),(1147,4353823459647710224415),(1148,1116979576859156510),(1149,9150639008432972570679),(1150,563012083009683516),(1151,517963990832963606),(1153,127007083077774),(1154,1121528264047370354),(1156,544983387358937113),(1157,4353724365610353369110),(1158,8389574763),(1159,132506252222621),(1160,69823804902845401920643094),(1161,1080950780175761438),(1162,1116976274834137143),(1163,1121520564580032626),(1164,292766414593564689),(1166,16174973137),(1169,129207784136843),(1171,56628540211214),(1173,131956831281242),(1174,292766415130460189),(1176,1121528812594897041),(1177,1116998271307816990),(1180,64878568890427),(1185,1017931727581429874),(1186,131956831371382),(1189,16175079644),(1193,837755294745616406),(1194,720663361889681547),(1195,8486511167094544711713),(1196,14430052502),(1197,1013428127350218902),(1199,15100682273),(1200,118211728736455),(1201,1008885486737162256),(1203,9150670557827942711496),(1205,1008911880251703329),(1206,37783396492986990186684471),(1207,4243142982560129671193),(1208,132506252296390),(1210,8154429270512010625174),(1212,118208171499634),(1214,1017931175476478066),(1215,74961555222847426533671026),(1216,563003285842821152),(1217,1121530463741853896),(1219,56628540162062),(1221,9187446934790850691186),(1226,4501442453181932240922),(1227,126456723071040),(1230,67077927739447),(1233,131956629979247),(1235,16712106153),(1236,79168461332495),(1238,563014831990120539),(1239,1080947481640878104),(1241,1099007517198532722),(1242,4353868500592926908441),(1243,4612230989720387518496),(1244,136354877857907),(1246,12483256435),(1248,1121528813870252208),(1249,1013428127685329010),(1250,265729972281516054),(1255,4612122903329330561056),(1256,83571139043352),(1257,126454441304094),(1258,837756400364838942),(1259,517963990832963654),(1260,75264634813603872468910150),(1261,16643973235),(1266,963869287847886962),(1267,1117025214175879373),(1268,4612235490020875804698),(1269,562999985160208413),(1270,66496713050082214595928203),(1271,13960298631),(1272,292764215570325529),(1275,4243142982560129671199),(1277,14429872275),(1282,72845455256526777952116878),(1283,136902151151730),(1286,9150670557278186873032),(1288,517962341498273814),(1290,414381198463688733),(1291,1008911880251195425),(1296,1058473471284396146),(1297,409860003831472150),(1298,3578916065873425023001),(1299,4501442453732627988506),(1300,1008911880117485601),(1301,3357699264821437128733),(1302,37782510941182860168790047),(1304,128656820764870),(1306,103916332540050),(1307,7489927596308643373082),(1310,1007731),(1311,35967941457989170121400337),(1312,62870636581025026764054663),(1313,123153222058080),(1315,864770299802632225),(1317,9187564044875917402320),(1318,508942495712018457),(1319,134704335569011),(1320,8634085111984552419361),(1321,1085494517749588166),(1322,1121525514999603314),(1323,102258205515803),(1324,4612231017210325770269),(1327,75264192582645060697997367),(1328,7896071217903967928342),(1329,9187537018878160076914),(1330,8634085138376321482785),(1331,1058472916428152946),(1333,8486367050806420357151),(1334,8855446079355061403737),(1335,517964540790063178),(1337,118211594150041),(1340,8188248177),(1341,121510330515570),(1343,571996610391591617800491286642),(1346,864774697849143329),(1347,118211795402866),(1349,136901345615986),(1350,56628540227606),(1354,67077592113207),(1355,127008761258150),(1357,63475173277808086433841299),(1360,136347630067822),(1361,1062978718434410635),(1363,833234654902837280),(1364,14429708423),(1365,8855446067260836511774),(1366,132506923581645),(1367,1121528814004502732),(1368,136904701657289),(1369,105561304514670),(1370,1117015858930720855),(1371,596734554919356978718689050764),(1373,15100747921),(1374,136904768495769),(1375,123155906273310),(1376,8634098657971364053130),(1378,131957099716698),(1379,7674566196924947456136),(1380,15100780689),(1382,5050916748228279694518374927654944),(1383,8301904116411758010391),(1384,554663635604321152065554440225),(1385,35667481079691416485224473),(1386,1085497818096500936),(1388,4612235521361185693788),(1390,864776898683871263),(1395,136355549880457),(1398,8633787881006215995425),(1399,1085496168627699915),(1402,1121528814071611596),(1403,131957099806838),(1404,1067421839351775292),(1405,17594266632209),(1406,126452025417838),(1407,3357699267022003896351),(1410,126453501190160),(1411,8486511185786510819361),(1413,15503999191),(1414,136904701190297),(1416,114362699333767),(1417,4243188036150737166358),(1418,131956428628064),(1420,4612231017210057252889),(1421,15101296852),(1422,78617161973782),(1423,869298094524858422),(1424,136905372541043),(1427,1080990367291924544),(1428,67077927739479),(1429,62126769504288),(1431,75262495293066586417733690),(1432,4612235521359776063548),(1436,15704481846),(1437,4501523517975896342554),(1438,136354475212893),(1439,4501419935184466886730),(1440,67078129066091),(1441,941338644052091025),(1442,64878568759350),(1443,8634017587679573688458),(1444,67078129066087),(1449,14315123796898967068706),(1451,123709890822301),(1453,14905419607257672720418),(1454,132506251927705),(1455,98967590600758),(1456,67706930159792552986853409),(1457,851247403742085146),(1458,1085496716772876464),(1460,123709823385745),(1461,67706930159792553322397729),(1462,869298643206905910),(1465,8188248167),(1466,1035951070201692190),(1468,68727396507755),(1470,409845160357371918),(1471,127007821758663),(1473,5756032738067560767504),(1474,544988887064903712),(1476,563014832191553595),(1478,8634085138375918829601),(1480,1035939524524425327),(1482,4612231003464685543456),(1483,1053921485091233807),(1487,127008761233542),(1488,15503909014),(1490,4243165518152532975647),(1492,7859263336087452590230),(1494,58827899101234),(1498,126458870366247),(1499,9187564043223227007144),(1501,123709890494621),(1502,15100805277),(1503,1053929182143037470),(1504,716156463526002778),(1505,15100805265),(1507,128655343665262),(1508,1049465171377447046),(1509,114362967769227),(1512,864744460675186720),(1515,563017031751745646),(1518,14362271834),(1519,837768498281513018),(1520,309521584070639497802768932919),(1521,72846488431799445993488416),(1528,123708548317340),(1530,72846488431801645016768544),(1532,123709286514844),(1534,14832705692),(1536,968389380619354264),(1537,1085496716369961130),(1540,10604208158),(1544,436884901741330463),(1545,14429659271),(1548,1058464124160794823),(1549,4243192539750297198647),(1553,86867928915998),(1556,126458870554720),(1559,8634085150470546735193),(1565,1058472916629209118),(1566,129203220439070),(1570,1062978719843827884),(1572,1917051),(1575,1121508470824566965),(1576,6789217058629136621704),(1577,702611022107893777),(1581,4612231017210325721117),(1582,124806650757288),(1584,1035926881885814903),(1588,4612194984015327404061),(1589,4464630029828476837910),(1593,136347428249630),(1594,1040418382992457758),(1595,1040418383730794526),(1596,136904701386921),(1597,1053941280395296874),(1601,15705358447),(1603,123157785567328),(1605,495422349840211985),(1607,517946946456313882),(1612,517946396499173398),(1616,517946396499173414),(1618,15436046438),(1619,7896044219949998620695),(1623,1035926881885814886),(1624,6862900449932648857632),(1625,436899195593678865),(1626,15436046375),(1627,391843957598109727),(1629,869298093987987513),(1633,35736208457745),(1634,136905372786872),(1635,1007670),(1637,14362001441),(1639,8486213926217247629345),(1643,644064778452729887),(1644,83568923762711),(1645,9150422813657874776121),(1648,13960265743),(1649,127007552839815),(1650,126453501845520),(1653,15436013658),(1656,53332219969568),(1658,562985691509096480),(1660,129206576586894),(1661,132506923409578),(1662,7084198290483860209695),(1663,12885909568),(1664,123705796829329),(1665,15101198369),(1667,4612230989720387510304),(1670,132506654679185),(1674,132506251952273),(1675,8633553655887474974734),(1676,544971292731113504),(1677,436884902009765920),(1679,136905372278937),(1680,517946946456272922),(1683,563012080190840864),(1684,558494184697487386),(1685,1121528813870096557),(1689,75264524660127665413677201),(1691,15436791927),(1693,136905372278929),(1695,1117019164310954048),(1696,1085496717980688557),(1697,136905573703833),(1698,15436054647),(1699,1765467133854670854),(1700,1085466478256726161),(1701,544997681681326112),(1702,9150593972440189042721),(1705,1117024661869035577),(1706,1080949679992332315),(1707,126456320417850),(1712,117653784223767),(1714,386280816944244037240253308944),(1718,4612231007314721300512),(1723,8892109854235006476430),(1725,131953878589552),(1728,66498483964537087903039633),(1732,4464548950739385712671),(1733,64986551913254707258335368),(1734,941318849084186656),(1737,70728027169676516144496746),(1739,4464580493531110973495),(1741,16107135088),(1742,7932807100959110078600),(1746,8855473106449846951968),(1747,66498779238544706291048588),(1749,70728027219221609805037674),(1750,128649974784093),(1751,8264852966545400528922),(1754,1008911880251736097),(1755,864793391291850816),(1756,914299450343251994),(1758,15436013683),(1760,481941788937347120),(1767,132506990280849),(1768,837756400431267854),(1769,128653464657950),(1772,78621994049578),(1774,9664684048),(1778,86871888756860),(1780,131956831387759),(1782,102264782938136),(1784,126454038716440),(1785,12483256374),(1786,98967590600794),(1787,1116994970222583835),(1788,5829855727767865974814),(1790,123705595469969),(1791,128658296463466),(1792,869295894763380881),(1793,4464630029828477083673),(1794,869298643206905946),(1795,70729023113682817101586454),(1797,102262903136283),(1799,837748697675849750),(1805,1058470170803527819),(1806,1085496168560468137),(1807,131956831346800),(1808,644044985431482393),(1809,7896044216647773003834),(1810,4464643554371925901368),(1811,5903674260600472608903),(1813,102264246067216),(1814,8264979067331275907094),(1815,106115355336734),(1816,711652313672663073),(1817,1080990366889271354),(1822,1035913683047768091),(1823,128658296504431),(1825,1053968769125048378),(1832,1035913683047817277),(1833,126456320450662),(1835,1116994970424639603),(1836,1053965470590263392),(1838,1117024664419237999),(1840,544997681681137689),(1844,129206576095371),(1846,53328394534929),(1847,56825306493165181198278796),(1848,105565599522880),(1849,8486367051903113371681),(1853,9150125554641991589920),(1854,549504033443430435),(1855,1053968769527701568),(1857,6862625694617493258272),(1858,309521886523473348041890078779),(1861,1058470171004846218),(1863,132506922918027),(1865,7932820613957418115208),(1874,85214298890254),(1877,136351925100664),(1882,1013415479879073825),(1884,9039467613148895076444),(1885,409845160357371926),(1887,35737886261265),(1891,13959880839),(1892,69519064361974502640803872),(1894,129758144364683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c29788b30099 0x13602d88c30ed6 0xec40d885df1315 0x156408b833b0766) (w 0x1340498025020a 0x374142813080b7 0x7e410884b91286 0x594434872b0e46)) (q (w 0x2e840cb81c50ce2 0x134043805b0176 0x24c00380250332 0x2044346404d809e) (w 0x161c32186b50486 0x4e443487230422 0x2e840cb81c50ce2 0x1c01281990176))) (q (q (w 0x13c02680870126 0x65431c86b480b7 0x664026805b020a 0x5444aa404d809e) (w 0x249c0b4803e80b7 0x1d4038805d804a 0xa6c397814f032e 0x16c00387810d4a)) (q (w 0x66401281bd020a 0x166412382d0814b 0x17414787ff123a 0x53c0cb88b900ea) (w 0x16c05280930c36 0x6f408280070332 0x136027804d004a 0x25d4539404f8bc2)))) (q (q (q (w 0x3440f3405b820a 0x13fc0128bbd00b6 0x66402785030332 0x136026895f009a) (w 0x1bfa027cadd0e2d 0x1aaa02dc6e1033e 0x1f2a02ecc750352 0x15fc4d640a58212)) (q (w 0x1c62f1807081a3 0x285c08480d10181 0x25ac0b4803700e2 0x17142da40d1804a) (w 0x7a2083c459020b 0x5a401b807101a2 0x944b584df087e 0xadc3454071809a))) (q (q (w 0x94038843d05ea 0x10c4ac4071809a 0x3460388d028087 0xdc6a685d516e5) (w 0x346012804d01a2 0x3044c18eb9082d 0xe401d800b1aee 0x2047348ac714ca)) (q (w 0x137c6da896b0332 0x55c5b040818986 0x25ac0038a8b0102 0x42601281990a06) (w 0x4c449883290019 0x43e08080d51172 0x19c57a85cb1a85 0x43c5b08e690102))))) (q (q (q (q (w 0x1c44b862b1a76 0x140c4b584df1b6a 0x20608480250332 0x3602084c52f0125) (w 0x22e424d83b50196 0x2762065c10101aa 0x126c24f8a4f076e 0xbcc1bc410f8bb6)) (q (w 0x49c09085f702b6 0x29942c18509021e 0x1947348ac7014e 0x225c0658b6116d6) (w 0xdc26f8db5000e 0x664281808112d6 0x13403880d1004a 0x37404f83b48197))) (q (q (w 0x2c0be865d04d6 0xe401d8379019a 0x2dac0328ac7014e 0x36d44b5819916c2) (w 0x32c545815709be 0x140c4b580070102 0x94026819900e2 0xee431816901a2)) (q (w 0x1e740a980d50299 0x25ac01d800716c2 0x182026c0251b6a 0x554004800716d6) (w 0x36d402680650076 0x5ca030c02509be 0x4da038c0db06e2 0x28c040c22b1686)))) (q (q (q (w 0x15c005803911b2 0x137c03280710492 0x25ac6da804d02aa 0x15e0cc803b004a) (w 0xe405180810141 0x3744b0811e8103 0xdcc0b98053013f 0x18402c80810016)) (q (w 0x554032807100ae 0x25ac01d8199009a 0x13601284df1b6a 0x92402bc2d306a5) (w 0xdcc4508b6102aa 0x1c0cc820700da 0x137c6da896b0076 0x15a02cc04d004a))) (q (q (w 0x15e0cc803b00e2 0x2a8a030c2af0889 0x16f42e18a6515f2 0x2044d38d4c8103) (w 0xe403082cd009a 0x137c02c800b12d6 0xec01281991b6a 0x28f406083b30b9e)) (q (w 0x10ba030c025009a 0x66456882630986 0x27c26f896b0072 0x15c1aa80c100c2) (w 0x2c004804d09be 0x25ac6da815500e2 0x1640cc803b004a 0x177c5bc80c080af)))))) (q (q (q (q (q (w 0xb3402680250126 0x93c46c8a65055e 0x1c4005803900ae 0x25ac01d819902aa) (w 0x16401284df1b6a 0x1c4011800c8017 0x2d840a9810101aa 0xec00381990016)) (q (w 0x9426f8db512d6 0xb1c06c400b80b2 0x1dd401c83b5001a 0x3a4c0a9810101aa) (w 0x2c032806f16c2 0x25ac6da84df00b2 0xec00380250332 0x1c21e8d03000f))) (q (q (w 0x2c5de868a8017 0xe040128199000e 0x16041ce40078076 0x29941c088328017) (w 0x2d1a006c4ed0ffa 0x144456080238792 0xbc041800312fa 0x1bbc0cc80070702)) (q (w 0x1e1c52880350372 0x13b45c68a650206 0xc0118ce2804b 0x323c1c48ca08007) (w 0x9400187df0422 0x1d640418e270272 0x1e1c52883810ee2 0x13b45328199171a)))) (q (q (q (w 0x292c273897e8007 0x27b473783e90986 0x230421f8ab70842 0x1940038ccb1906) (w 0xba473740238022 0x1faa012ca35059e 0x1fba01dc0dd0242 0xd5426185bb0c2e)) (q (w 0x13407185b4809b 0x8c01d89ed1cde 0x1fc20787bb0022 0x54403280250176) (w 0x341c080030d1a 0x1bbc5328199000e 0x2e343c38a510372 0x53c0e4400389da))) (q (q (w 0x6e4377800301fe 0x1e1c5328b8d14a2 0x35409b400389da 0x9c6c981148047) (w 0x945a1812c804b 0x1c05080ab0046 0x31ec19582ab0072 0x664001837706ea)) (q (w 0x8c0b781368047 0xddc63d832b0072 0x8e001819906ea 0xc941d1809b18a1) (w 0x150c0cc806d18f6 0x452012c0030046 0x380430f81311b56 0x380463d80db1cde))))) (q (q (q (q (w 0x8c2a180070332 0x1a32013c0250006 0xf2c0538a4100aa 0x664737817d0986) (w 0xcbc3f684a7004a 0x31ec15280071996 0x8c2a18027064a 0x4a423b403b8006)) (q (w 0x31ec152803b01ba 0x150c0cc8027064a 0x9e01280030046 0xcbc192873b0821) (w 0x39bc09c87a30986 0x32406187bb0262 0x228405e8e6f0ee2 0x8c012802701aa))) (q (q (w 0xc0038ccb0332 0x96207833a8047 0x1b3c003800d022e 0x3c19d40238046) (w 0x1c207800d0046 0x2bb41bf8002801b 0xcbc6624003801a 0x1eac25387ed001b)) (q (w 0x103a011cc8302d2 0x1dc2013cdff02d2 0x36b4278403b86fa 0x8c19d404d8006) (w 0x8e6248027009a 0x1f7c45f80270365 0x381a011c1690046 0x1eac07d800306fa)))) (q (q (q (w 0xdfc38787590046 0x1ff419d40238f76 0x5a46ff8c83004f 0x218a012c025009b) (w 0x17c44e0405586fa 0x320c43082d50a4e 0xc02a80251182 0x8c367804d0f56)) (q (w 0x9447287ec804b 0x13601186cf0eb2 0x1cd403e847901a5 0x1fb425b83190006) (w 0x1b3c3ac80eb004a 0x17042df81410046 0x28940c487ef009a 0x1c3c07580250fda))) (q (q (w 0xc01186cf0eb2 0x389201dc37f0076 0x134c3f7404d8b7a 0xedc26d403b8076) (w 0x12dc01d84f080ab 0x8c36780250fda 0x130c5d240238006 0xee43d833a804b)) (q (w 0x1c743b680af0dfd 0x1cfc48840578e92 0x772030c50f00b3 0x148448440658632) (w 0x288c61d870d09b6 0x2c40ee806500ae 0x196306833a80af 0x2e2038c305091d))))))) (q (q (q (q (q (q (w 0xf4400c804507f6 0x28440c2818909e2 0x1ca43db803d0f6a 0x2c4c3b4401991fe) (w 0x4a03fc76b007b 0x5ac0c440818626 0xfb411140838626 0x7432b84aa8137)) (q (w 0x13c427a89d707a2 0x27e3ec8930803b 0x1cf2050c8170f69 0x1c607d8a6100e2) (w 0x2ae3b487671d05 0xcea05cc9d50675 0x3e41fc40bb9c66 0xe144ca823f01e6))) (q (q (w 0x160c3f6401d803a 0x160c3ac40bd8fca 0x1d8457f87788187 0x46a340c98f86) (w 0x7b40f5828c8197 0x34609986de819b 0x34e1ae8c5b191e 0x295c00e80491075)) (q (w 0x115473e87530e92 0x28200eca3d0bba 0x7407d86dd070a 0x28f42ee851d1cfa) (w 0x1d5a00ec0b108aa 0x1d22024c75b0afe 0x2ac3b540db8902 0x3e6593833a8157)))) (q (q (q (w 0x43e28583f90cfd 0x1f4208fc7b11995 0x2e543e141219a0e 0x48e3b4877f0f82) (w 0x1e343af86330ff5 0x6945ae86c6824f 0x4a63bf817f0d42 0x1b8a093c149024d)) (q (w 0x142096c6c116ba 0x4be07280fb00be 0x4520a6c149030a 0x4dc0988035018e) (w 0x5fc0948a16818f 0x147c0b4801c822b 0x4a63b38732803b 0x15e209bc4a71b5d))) (q (q (w 0x1d4c41d80751b1a 0x5240bf81370756 0x4a43b5413788aa 0x1afc6538c6a8253) (w 0x44c3708129056e 0x5fc0b4805108aa 0x34a2089c7790eee 0x58c0a4813701a6)) (q (w 0x44c093816900a2 0x2bfc02840d3947a 0x4de2018be28227 0x28c20a7c1610251) (w 0x4de21d8971026e 0x254c5ae84db0d7d 0x53c0948137076e 0x1de43a4872701f6))))) (q (q (q (q (w 0x14406987630eee 0x53e0a68760826f 0x1d4a0a8caff0ebd 0x34a40a88d07145a) (w 0x18620a8c1630292 0x133c09f833b0aae 0xd743ac81330dbe 0x58c43180c915fe)) (q (w 0x9dc0a740c982a2 0x20f409b80c902c6 0x326069816900a2 0x16f41ae8af917e9) (w 0x48a09bc43b01a7 0x130c44f40c98192 0x3041b28a648247 0x35344b680c0829f))) (q (q (w 0x1c665817f0216 0x140401286be82a3 0x6640d281511576 0x10fc08a80071996) (w 0x324049817f0ab6 0xfa458e842082a3 0x28f40a883c11676 0x5fc2ad843f022a)) (q (w 0x1c665809301f6 0xb2c13641518192 0x35411b87f9100a 0x7dc5cf886d14ce) (w 0x10fc671850f1d1e 0x218c0cc896b029e 0x345408581491132 0x5fc0cc855b02a2)))) (q (q (q (w 0x62a06ac0c9022a 0x1e04253839f19c2 0x42c6a6814901aa 0x10fc04980fb1a2a) (w 0x1c665855b022a 0x3260bf80c90332 0x157a06ac1690ecd 0x354c0ea414f894e)) (q (w 0x1daa0a8c0c90eb6 0x56606a87270b16 0x1ed43a8852d0abd 0x32400e87c10f7a) (w 0x49c3bb401d947a 0x56e22a88f6824f 0x5440938d4b0e91 0xa8448c86de824f))) (q (q (w 0x14436e812b0d32 0x142095c14902d2 0x1d40b48421146e 0x4ac21e81491076) (w 0x7451e8151024e 0x5a46b08c98803b 0x1da43e08751062a 0x22144fb401d803a)) (q (w 0x332c0bf810b0126 0x49e00e8007035a 0x4ae3be8abb0da1 0x4aa0a8c5810c11) (w 0x3240bf8093133a 0x49c00e81a5147a 0x49e07d855e803b 0x1dfc3a5815f9446)))))) (q (q (q (q (q (w 0x25b43c741638ec6 0x58c0038ccb0126 0x743bf87630f1a 0x5ae0978174803b) (w 0xcea0b7c5d70abd 0x5a441e417188c2 0x1dcc0b5815882e7 0x3243bb87490e4e)) (q (w 0x56600e816102e6 0x74064814d0eb5 0x22042c5414d82b2 0x18dc0a6416b8ea6) (w 0x5360b981590c22 0x20cc0b980c902e1 0xf9c0284159829a 0x52406487cb02d2))) (q (q (w 0x57c3af417982b2 0x107c1ac804682fb 0x2654262842b01e6 0x1d642438b851446) (w 0xc6c18f87550e32 0x6560a48315110a 0x1440ca8aff02d5 0x5cc0bc817d02d2)) (q (w 0x5ae0ac814d1066 0x288c1ad80f3008d 0x1c6409987590dbe 0xc5418d831f0eaa) (w 0x24b436f40478292 0x144023815f0266 0x5640b5817d02d2 0x5d42964047829a)))) (q (q (q (w 0x4bc3da816900a2 0x1f0418a87bd02c2 0x20cc562826481e7 0x5cc023875101e6) (w 0x11e0b1801d0192 0x3ce003883d178d 0x288454b84490a09 0x19c745414d8a1e)) (q (w 0x2d0453240678866 0x57e55d86ce82b3 0x204465b820b0299 0x221407d818b00ea) (w 0x5844b584df0142 0x5fc44c81990192 0x332c04981ad003a 0x1f2a0a6c047000e))) (q (q (w 0x20f40d6817f02b2 0x4aa0acc833000e 0x3ca0b1c1a502fe 0x172079c047029a) (w 0x58c079857d02be 0x3240d2814d02b2 0x17600e817f008e 0xe7c03a882f1041)) (q (w 0x129c04980fb0316 0x58428784df0f02 0x3241e0801d02fe 0x1c665805d0f1a) (w 0x15f4144401d808e 0x1e343c4801d0f0e 0x324023805d1ce2 0x11e5ad8392803b))))) (q (q (q (q (w 0x1bd202ece7b0fe5 0x124a064c6d516ba 0x294a079c4a50772 0xc220a6c3bd086e) (w 0x2da417a4159867e 0xcea0afc199056e 0x24e43f641639c86 0x15ba05ec9b9017a)) (q (w 0x30c3ab416b803a 0x2ee4dc80ba8187 0x52423c87b70c91 0x26e472b833a82f3) (w 0x65636e805082fb 0x18620d0c9bd02d5 0x161c3f241af8986 0x97427941b1803a))) (q (q (w 0x389425984af0b12 0x1db44dc87270992 0x743bc87690b7a 0x6840d88555137a) (w 0x742c387e68383 0x3a145ca41c58342 0x6840d889bd038a 0x221467a41a18382)) (q (w 0x6860d0876b0fa2 0x1fd20d8c9bd0175 0x26f44dc87e71692 0x5f672e817c8383) (w 0x26e4742892b0675 0x6c40e0801d02fa 0x5f60d089bd003a 0x1f2c3e8857f17ad)))) (q (q (q (w 0x6840be87cf0f8e 0x5f64de801d1372 0x58e4de89b902c5 0x5f44de89b9080d) (w 0x2f40b141a1803a 0x30a05ec01d02fa 0x68405e833b1a0e 0x5f40b189bd1372)) (q (w 0x2d7436640bd803a 0x37c64c40c38dda 0xc845ae87790ec2 0x1d820b1cb5d0dae) (w 0x22bc37b813b191e 0x2f43fd877902c6 0x4ec6f4816a8277 0x5aa09dc9bd003a))) (q (q (w 0x1d7a0b1c13b0bfe 0x5ae3bb86d5083a 0x165c2b581af1295 0x1bd43588919051e) (w 0x10ec0b58b5d1576 0x4ec2ff877706ba 0x174419e416b817a 0x16f466d8395051e)) (q (w 0x2d7445784e282fb 0x2f400e89b902fa 0x4da0bec13b02d6 0x17fc06941378bfe) (w 0x4ec09b817c81a7 0x2e2205ec16b017a 0x26e43bb87f31cba 0x2ee2ff80ba826f)))))))) (q (q (q (q (q (q (q (w 0x26dc09b83150091 0x2f409b80bb02c6 0xcea024c01d0276 0x744dc80491b6e) (w 0x2f6024878e8177 0x116a09bc0490781 0x13cc27883fd07ae 0x12f41b08453021a)) (q (w 0x13243a582c11a42 0x160c2de8db70ec6 0x4dc3bf87850afe 0x12405d878d017a) (w 0x10c5ab40bd803a 0x115424d8050821b 0xc741f484c108a2 0x6140c380e500ea))) (q (q (w 0x2f43c083c11b6e 0x12405d801d164e 0x1f1a024c0490efe 0x22741da40bb8186) (w 0x20fc19d40bd904a 0xed209bc01d0187 0xea409dc3bb150e 0x2a1c05e4163893e)) (q (w 0x5f6431813682d7 0x117c4fd81011535 0x108441183f30e3e 0x6242798075084e) (w 0x1db405786bf0992 0x2be72187490e3a 0x12ea080c10d1295 0x126c20a845107ee)))) (q (q (q (w 0x12cc25780e508d2 0x132439980af09e6 0x1db431281010ed6 0x1ddc71987490e3a) (w 0x1afc02a8422815f 0x13ac5ae843b00ea 0x51c05780510252 0x38cc3a487690996)) (q (w 0x108202ac1390eee 0x61c03a849f1832 0x6140728a87123a 0x1c9c02a8749032a) (w 0x5f43bc8e331c86 0x108a02ac01d0092 0x127a057c4211832 0x61407281018276))) (q (q (w 0x10c4210410d9c16 0x3744086807507da 0x1f9c2bf87f502fe 0x34a4028410d9c7e) (w 0x1240be8e0b021a 0x35b4028410d803a 0x4ee67c83b48253 0x4ea0cac5871d91)) (q (w 0x4ee54383bb123a 0x5f402a81950219 0x127a02ac17f003a 0xa427280e50276) (w 0x1d8c3a5811302fe 0x130c4a5410d8efe 0x1d418e83e9097e 0xf043bf87631076))))) (q (q (q (q (w 0x7408687811ce2 0x39c407c804900aa 0x12600e80551a7e 0x270c21083ed12b5) (w 0x12473f833a81f3 0x7402a8d3f1ce2 0x7400384d48093 0x187455d8cce80ab)) (q (w 0x2aec2ad410d82fe 0x2aec3be413b82fe 0x5fc01580548343 0x5fc01b85870092) (w 0x37b2015c049003a 0x68202ace2b1bfa 0x4342bf8eb516ba 0x22640158055026e))) (q (q (w 0x6940d4801d02fe 0x161c0be402b8092 0xae00e802b0f0a 0x17f2024c5490959) (w 0x33400d40558b8e 0x1da44c08778821b 0x15c42a3898a826f 0x2bf20bec5970b32)) (q (w 0x355c19d41a190c6 0x6c65168760835f 0x39620e0c78b0eed 0x23b427a41c58046) (w 0x1d220eac39f0312 0x5a402885dd0e86 0x74c58f41dd8b92 0x94a0f3c32f16da)))) (q (q (q (w 0x3b40728ba11be6 0x7ae2e285f683d3 0x7b63a881b10e91 0x14418081e10ea6) (w 0x2e840f481dd02fe 0x752076c0ed01ca 0x3b40f0c0fb094e 0x1ed40b0802683d3)) (q (w 0x77451187c103d2 0x3b402880fb107a 0x3b40f08050804f 0x1ec20f0c0270eee) (w 0x7843b581610ffa 0x3b40ee8051004e 0x3804707402782d2 0x1b1c6fa81e1865e))) (q (q (w 0x388c0f08bde83d3 0x281c63c81e90292 0x39c05081d50952 0x14407d81850996) (w 0x5a401380ed03ba 0x3b62c28770804f 0x75627582830611 0x77629f854b01c1)) (q (w 0x168c3e185bd0f81 0x7a6133802683c3 0x1442c0874f0db9 0x52402c86c683f3) (w 0x16636e80fb1bee 0x5a401381f903d1 0x11540928a2683d3 0x496028875114ae)))))) (q (q (q (q (q (w 0xb0407d862903a9 0x1440138625024a 0x75406a803c83ab 0x1894028812501f6) (w 0xf60b484ed004e 0x373c228809502f5 0x32cc2648699144e 0x161401180630ec2)) (q (w 0xf40f480270c4a 0x5da04aca570ea2 0x4961cb885714ce 0x31600880c5019d) (w 0x74c06e81250261 0x37628787f9100a 0x31407d895300b2 0x53455683b5100a))) (q (q (w 0x1614011850f03d2 0x14404a803d004e 0x374062880480b3 0x53435f83b5012b) (w 0x1ddc2878057155a 0x3b427680db0ed2 0x14402c874901f6 0xf40f4802702fe)) (q (w 0xa04184403d82d2 0x941ea40578696 0xbdc0b486d100a2 0x1d6c3de87730fe6) (w 0x160401e86290f96 0x48c0284059804e 0x1d4452b81691296 0xbf437440db8ea6)))) (q (q (q (w 0x2bfc3da89c50876 0xf402c80db01f6 0x2aec65840dd8abe 0x1de458c86bf16ba) (w 0x1ddc3b5816900a2 0x5fc02c80db01ba 0x10e43e54059807a 0x5843ac40db8b02)) (q (w 0x44c3b840dd8ea6 0x1b9c37d40ed8f76 0x10ec07680e710d6 0x36c46187710f76) (w 0x9c2c2805901ba 0x4bc71640ed807a 0x16406e80ed02c2 0x9e01e80270b0a))) (q (q (w 0x383a01ec51510c1 0x84c0bf8abd0602 0x9c0f4853d02d2 0x24c003811e804f) (w 0x3b64318059804e 0x3ec0c5828309dd 0x160416b874f0227 0x24c0038ccb01da)) (q (w 0x9427f411f804e 0x960038ccb0332 0x67435f82b70dc1 0x132a091c69b0346) (w 0xc461412581ce 0x2d8c1d140038b0a 0x32642bb830b0502 0x381420082dc825f))))) (q (q (q (q (w 0x5fc0a480a11bea 0x66409741318332 0x1c66580fb0bca 0x132a097c0930c16) (w 0x373c2b9812f0262 0x4240018d0d0562 0x44a097c027023e 0x1c665800f0142)) (q (w 0x9c08480930582 0x343b34113825e 0x3ec47f8768801b 0x2d40068ccb0126) (w 0x47c089876b02fe 0x216a006c027000e 0xa041a541138332 0xb0430585e50aee))) (q (q (w 0x4c60898026825f 0x712006c00d023e 0x1e403b411f8c1e 0x21420d8b9e80ef) (w 0x2562878094810b 0xed443680851205 0x31a033c06707ea 0xb3c067885705d2)) (q (w 0x1b443a780b712fa 0x36c2c081a700e6 0x6640bf89a31182 0x3b40068027000e) (w 0x21628781dc80e7 0x284265809505b9 0x2ab41da817f0292 0x3b400180850a1e)))) (q (q (q (w 0x15c039800d004e 0x2ab41da88050572 0x332c04980fb0bca 0x2142878625000e) (w 0x1cc01380ed0006 0x20cc02c4057801a 0x19a02cc0270006 0x3402c850f012a)) (q (w 0x11cc05a81ab0d36 0x15c013817f0ed6 0x340988072801b 0x8e01187c8801b) (w 0x1d5a013cdbd0e85 0x47c294800d09ae 0xa4c23840578046 0x32ec18340598532))) (q (q (w 0x19e6e08211051e 0x2d7c0368943003d 0x2c7c0f383270122 0xd5441f81d70b1e) (w 0x39b430c833b0d32 0x13242b680510c42 0x20dc2888761145a 0x15c011811f001a)) (q (w 0x1d6c52b87510ea6 0x47c006883700d6 0x1c69b84f6803f 0x8c08f800d003e) (w 0x168c2378456803f 0x1c04b40578b4e 0x1ce401806a80db 0x1643314085801a))))))) (q (q (q (q (q (q (w 0x14dc55e4091867e 0x142c18785251bee 0xa6433f830302f2 0x249c21a833f0476) (w 0x60c07b8cd9130e 0x34471881b02ca 0x24204ac1490e52 0x2540c4830900fa)) (q (w 0x206c3a788e30f6e 0x340b28149028a 0x2560f8810e8123 0x2f2048c5550121) (w 0x200c01340979022 0x1d404b40a1801a 0x22cc57d81870d32 0x28452b833b107e))) (q (q (w 0x21400f800d1006 0x2840d880508143 0x21604287530ea2 0x2860c188e30519) (w 0xd0c0508a8d1ca5 0x38aa050c6110682 0x61c03a8079012e 0x39407d8051150e)) (q (w 0x200c04280a10c16 0x2840c2800d003e 0x37cc042800d1006 0x7e006806d010a) (w 0x261a036c00d00d9 0x3ec0c0821102b2 0x119a042c0071996 0x200c00f409784b6)))) (q (q (q (w 0x13da00fc863001a 0x295c050c00d02ca 0x2de6598698816b 0x1d421f8db90841) (w 0x1d443b080b71076 0x7c01180a1016a 0x2d62c3881a8143 0x115c235846d09e1)) (q (w 0x87c0fd82df0b4a 0x261c4938ca10476 0x15c28b82090422 0x10d41a6867f0cf2) (w 0xb0407b8183019a 0x15e0a081450292 0x2de0b288e30611 0x2d405b80fb00ad))) (q (q (w 0xb040b285550292 0x1f9c26484a280af 0x14433b85870f72 0x28402b80e501f6) (w 0x28402b8185001a 0x58c0284057801a 0x149205bc0e501f6 0x206c47186a3058a)) (q (w 0x62403e8079012a 0x50405a8555001a 0x340b28149028a 0x7c0508057016e) (w 0x28402b80b7030a 0x161c0134057803e 0x24740be40278eae 0xcec41f80631166))))) (q (q (q (q (w 0x15c01387570b0e 0x9e050800d003e 0x15c01381ed00a1 0x30a405a833a804f) (w 0xb9202bc027001a 0xc2c0e982b10a86 0x2bec65086eb0d4a 0xd1c0f2835506c6)) (q (w 0xb0402b8bb50fa2 0x9c3a9801f02fe 0x13dc0114063801a 0x340138c290143) (w 0x1a9403a816a816f 0xea457d818700a2 0x2dc0c280e501f6 0x9c3a9806300ae))) (q (q (w 0x2d40844027803e 0x4bc33b4057801a 0x24c0038ccb00ae 0x34dc0504057804e) (w 0x18e0138007001a 0x9a050c54715a9 0x1b600680b500da 0x2a41ee80350799)) (q (w 0xac421f82130846 0x1c0cc89570d52 0x7ec04b83488153 0x8741e782970a32) (w 0xc1c04a81ef0576 0x2a410882bf0612 0x62c03a807d00f6 0x332c07d8d3702fe)))) (q (q (q (w 0x2a204bc093000e 0x1b404b8587163a 0x6ac02b80630aaa 0x3ec00f800d02fe) (w 0x9c04980071996 0x2145b1806680af 0x34dc0cc80230486 0x24c0038ccb01f6)) (q (w 0x1e404b40238f8e 0x161c178818b0582 0x1f1c011855500da 0x332c04980fb00ae) (w 0x7c0068027000e 0xb6c23d401f90c6 0x84403e8309060e 0x340d74023808a))) (q (q (w 0x343b78587003e 0x21c200fc863003e 0x9e1da83bb0116 0x8e0c280230311) (w 0x12745f883c70b39 0xf545e18bf900d2 0x37c5678051056e 0x1d2400f80e501f6)) (q (w 0x1140738952808b 0x49400f4045803e 0x18e6de894480af 0x2440c24067801a) (w 0x344018067008a 0x1445e1832c80d3 0x7c07d80df159e 0x5403d83ea80db)))))) (q (q (q (q (q (w 0x20ec50a80b302ce 0x1d8426189e906c6 0x4cc36f871907aa 0xc0466b80f8802b) (w 0x1b43a88a57002a 0x155400f817f01ca 0x254a00ac067008a 0x7c00a80690266)) (q (w 0x2dcc3ab401590c6 0x346de80df008b 0x7c00a843b045e 0x132a02bc057030a) (w 0xc02033c01f121e 0x612034c0e50202 0x10ec117806900ce 0x7c00a80570752))) (q (q (w 0x48a00ac86302fe 0x19e0cc80579786 0x19c33b80251255 0x54049801f001a) (w 0x54089801e804b 0x15c00f4025804a 0x314a02bc0150332 0x5fc71886a3056e)) (q (w 0x874233834880cf 0xc2404a82db00b2 0x1a5458282bf060e 0x1e43d386a90d4e) (w 0x5240c5807b00fa 0x15540bf895f00ce 0x24c66580fb1a6e 0x9402b8803000e)))) (q (q (q (w 0x216c006801f002a 0x218c00a8199003e 0x96073801e802b 0x2b6202bc015178d) (w 0x1b7c6a285bb099e 0x37fc67580431306 0x20fc0b28e1f1a6e 0x3441b883300ae)) (q (w 0x612006c025002a 0x7a00ac01f159e 0x1d22006c00d10b6 0x9426580150742) (w 0x7c00681e30332 0x157a00ace2f001b 0x1c4200fc1650bca 0x10e00680258b02))) (q (q (w 0x3438381690251 0x235455e8df880af 0x1c540b4853d00a2 0x1c5c38389d300ae) (w 0xcec55f800d004a 0x343848015003e 0x109c024401586fe 0x1d4c27884f31102)) (q (w 0x3400a85b8803f 0x177c60d81e0802b 0xcea012c2c1147a 0x218c0354051987a) (w 0x16640386d680af 0x1362033ce3d11ad 0x321c19d4069801a 0x216291870680db))))) (q (q (q (q (w 0x140c223809909fd 0x1aa048c00d0117 0x161c04240958b0e 0x3438b870d02ca) (w 0x1c665408586fe 0x342f28532812f 0x344e98015012e 0x224323409986fe)) (q (w 0x2ce2c087b08153 0x5404b88950e2d 0x26461d86ff0582 0x2e461d40b5801a) (w 0x25c2f2800d0132 0x14f410940b7802a 0x2dc2c0800f0e22 0x1c2404c8015016a))) (q (q (w 0xc2d74099801a 0x25c2f2800d0132 0x5204cc37f002a 0x2c200ac0990126) (w 0x2d6254809982d2 0x5404284b102c1 0xee0b4803a816f 0x3404280b700d2)) (q (w 0x18b45db406986fe 0x387401e853d04aa 0xdfc0218068816f 0x10c04880148087) (w 0x1b6462d87068123 0x5438b809103b6 0x24600687150dfe 0x1a400685850e1d)))) (q (q (q (w 0x24461d808480d3 0x1a61bf800d00d2 0x1a40428877016d 0x342dc80150086) (w 0x560a581fa801b 0x1c5c1ae82ff0e0d 0x340158b748087 0x2cac6bd406982ca)) (q (w 0x1ce4318072810b 0x1d8c3c7860500d5 0x343c28587001a 0x19fc28588088123) (w 0x108c3278ca1076e 0x21c148829506ae 0x1acc68c8391087e 0x1f9c75f82110b0e))) (q (q (w 0x5943bc87450fba 0x2dcc3b740b7862a 0x155405b8d070173 0x244039806902ca) (w 0x37640cb40b790c6 0x1f9a066c139067e 0x2e2073c16516e6 0x3341a440b982ca)) (q (w 0x1a5c18380e501fa 0xc541c782950422 0x20142ae8966819b 0x3b1c01a83b5005e) (w 0x1ee45c88be1077e 0x21c40884210462 0x3c2c38b07087e 0x59407380b90676))))))))) (q (q (q (q (q (q (q (q (w 0x6fc36180970332 0x1a403980b70122 0x332017c863001a 0x1f1c64387d106ba) (w 0xbc3b587810f8a 0x3405b8199012e 0x1f92017c06902ca 0x5940178eab16e6)) (q (w 0x1e1468387e6805f 0x3403585870ede 0x1ae0068e7080d3 0x1e12034c86300d1) (w 0x1aa2048c00d012a 0xe3c14d8503089a 0x2543b787e706ba 0x1a40cc8091062a))) (q (q (w 0xbe431802f00e6 0x3aac01780950fc9 0xc4c4b7402f805e 0x24610883ce80d3) (w 0x72204aca230efd 0x182450b40b78272 0x3d41c540b9812e 0x1a6a066c09701ca)) (q (w 0x1bfc02d81a91a02 0x2eec0af405b8332 0x4e406640e78332 0x3402d8762819b) (w 0x349c13b87bc80b7 0x3d6536873281db 0x1a6a073c0e71131 0x66437081b51786)))) (q (q (q (w 0x426459802681ef 0x1afc71180ef00fd 0x273a03fc76b0162 0xb041ae834504f2) (w 0x1dbc3c287c70fce 0x15c431800d0b0e 0x7ac55785fa81df 0x1dbc3c28aa7021f)) (q (w 0x3bc1d483a70b0e 0xbc039800d00ae 0xdc2c380b881df 0x16843b4411f801a) (w 0x48e3b5876f0ef2 0x4963f385870ced 0xd745e080b7191d 0x26b43bf8a85148e))) (q (q (w 0x48c09280070152 0x59443180ef023e 0xd407440b7801a 0x35dc1188caf0ce2) (w 0x21c3c28b070d86 0x3c2c381171a76 0x47c0548199016e 0x1c0068073005e)) (q (w 0x334178400f81de 0x1f1c1ae8587191e 0x3c3c0872d0f8a 0x47c09182c1024a) (w 0x34077886302ca 0x2a65b98784801f 0x2c1c21f80871409 0x24201fc199007e))))) (q (q (q (q (w 0x14dc01f80918b0e 0x17141a885f30a0e 0x27942b988a5076a 0x1c08783310652) (w 0x6fc054403f812e 0x1f1a054c03f0ab2 0x164c29b80a90122 0x279452a85070aba)) (q (w 0x34ec0438d770842 0xfc0de8a29087e 0x25c00783a90706 0x340778199000e) (w 0xbc039886302ca 0x37c48586be801f 0x844241869b1576 0x1dbc3b186ff0b0e))) (q (q (w 0x594006871d0eda 0x161c0ca8784807f 0x3401f81250676 0xfe007886302ca) (w 0x1d8c3bc85871161 0x21e00681650ede 0x21c19d858700cd 0x3401f8193115e)) (q (w 0x3c089886302ca 0x215c2fb403f80e6 0xf342e28a7b000a 0x64c5fe842309ba) (w 0x140c1c1894b0322 0x10ec01f83a90212 0xbc039800d001e 0x6ec0508598801f)))) (q (q (q (w 0x18bc647402f91d2 0x10c38a403f915e 0x19e47c85ec8087 0x1f0a039c5bb0911) (w 0x19da043c4991c06 0xc543058395062e 0x1d8c12287428123 0x34007801d18e6)) (q (w 0x2a62c080e28143 0x70205bc0331629 0x1432066c7730b02 0x1fd406fc35d04ea) (w 0x26f406687430b02 0x3c00e8c73062a 0x1fca050c0a1001a 0x31cc050877707fe))) (q (q (w 0x286006800f003a 0x2c2066cc730e85 0x1e343c081690666 0x4b2074c00d001e) (w 0x16f43bf8c5b0fee 0x3a40b480b10f1e 0x3400787630f1a 0x1343bc40e98142)) (q (w 0x1ddc393876b01aa 0x2d4c423404d801a 0x82401240d58caa 0x2c467a830d01aa) (w 0x1d043ed87fb02d2 0x147c2aa804d0122 0x34007801d18e6 0x1a1c35f402581d2)))))) (q (q (q (q (q (w 0x5a405887791632 0x34007801d0dfe 0xfa026c0a1004a 0x2c4069800d010e) (w 0x3c02681690876 0xfe01280e90142 0x1fec03489eb0191 0xb040b480b10f82)) (q (w 0x3a4012803f0eee 0x38a012c0a1001e 0x34085876b0066 0x3f41078308807f) (w 0x1c040198780809b 0xcc06f87d0810f 0x21c30583150086 0x94639803f019a))) (q (q (w 0x10e006800f003a 0x10c38a80330f9d 0x74639803f019a 0xfe012800d001e) (w 0x28401f81130049 0x17c0e58a7e804b 0x2e7a016c50f005a 0x3940818491076e)) (q (w 0x8142a980e0807f 0x25f423182cf0762 0x143c2c08041019e 0x3400e8c3b005a) (w 0x345e8882c8087 0xc54042833a80bf 0xb405884a700be 0x9461d882d0086)))) (q (q (q (w 0x34007801d18e6 0x1ddc02e878c80bf 0xe9202ec00d00be 0xef45cf405f859e) (w 0x21648e83b51072 0x30ec016834f0161 0x2aa048c00d003a 0x3400e8c3b005a)) (q (w 0x81422e82ce8143 0x14dc2dd80311366 0xc546398d970bda 0x30ec01680b1094e) (w 0x143c402800d003a 0x212055c025001e 0x1cc4494085955a 0xb4058850f0156))) (q (q (w 0x3c012801d1876 0x2840908315001a 0x1ce00780250122 0xd141a3823b0029) (w 0x33d4188830d009a 0x21440282b9002b 0x1d043ed87fb06ba 0x1cc3e087770f1a)) (q (w 0x143c639805d10c6 0x7461d802d0162 0x5840078025001a 0xc2026c025001e) (w 0x143c5738a21044e 0x237c11281f28063 0xfe01f81350aca 0x156401f88291441))))) (q (q (q (q (w 0x66428781bf094e 0xcea01fc031012e 0x74639806b010e 0x176007804d001a) (w 0x134639803f00d9 0x7461d804300ba 0xfe0078025001a 0x4d462880ff00bd)) (q (w 0x156437a838f0616 0xa740df81b906ba 0x1ddc3f987cf0ff6 0x30ec0cc8031007e) (w 0x3c026800d003a 0xcea018c05d004a 0x215c5d440338066 0xfe2878805019e))) (q (q (w 0x5b40028a670459 0x20e2021c50f0332 0x10c397803f031a 0x21440280c502da) (w 0x6642878c730066 0x134006801d1876 0x3c012803110c6 0x76007802502c2)) (q (w 0x964318a790ee5 0x343b182030efd 0x1643e84031801e 0x1c0409380948067) (w 0x92021c00f001a 0x177c00a404d8bbe 0x26400ac35d0582 0x1f5c3c487f50f7a)))) (q (q (q (w 0x13433b85810e72 0x136431800f001a 0x3405c85810149 0x1dcc0a8876880b3) (w 0x2dc297405d812e 0x34026805900ba 0x2c345974059801e 0x1640b4807f198a)) (q (w 0x2b3202ec00f003a 0xca45db405f8992 0x1dfa035ccc5161a 0x52036c78110ca) (w 0x1a436386cb0d72 0x2c4035803300da 0x218c006816900ba 0x56007801d00b2))) (q (q (w 0x1ac4b58d330379 0x3402c80150a7a 0x1daa00ac01d001e 0x16412c8427026e) (w 0xce00a800f003a 0xc442382030f85 0x110c14780b10066 0x7402c847502d2)) (q (w 0x6da018c015001e 0x9a440c81bd1b4e 0x11d4695891d087e 0x74006805904b2) (w 0xc40cc8015001e 0x1e240a8877e802b 0x16c0c980f68063 0x39a019c00d0ec6))))))) (q (q (q (q (q (q (w 0x6d43564059801a 0x64c2c08bc30de2 0xcc02c80310a5e 0x2c4006804d0332) (w 0x21dc007801502d2 0x5600a801d001e 0x5a405885e504c9 0x343b187730b02)) (q (w 0x298a018c00f10c6 0x1fd2019c3510136 0x179402180ed14f2 0x218c01881690162) (w 0x3c00a855518ea 0x962f280248063 0x27ac01f81c30de1 0x25f400884630572))) (q (q (w 0x1ef402080f5019e 0x943d885810fea 0x3401680b1105a 0x54007850f10c6) (w 0x5400781610062 0x63c74583b48023 0x15ec62240098012 0xb3c23182070766)) (q (w 0x2ac400480cf12fa 0x7400880070a1e 0x122004c015001e 0x2ab42e283b507b6) (w 0x2429e83510fc6 0x3c00e80150a1e 0x6a468086b28013 0x3e0cc8717009e)))) (q (q (q (w 0x46431800902e1 0x442f280991aad 0x5600683828023 0x2f1a00ec5e50131) (w 0x5a401040258012 0x23045e340218162 0x862f28020805b 0x4401080090059)) (q (w 0x8613e83948023 0xb60048c8300ad 0x76016801d0049 0x166a012ca4b09f5) (w 0x3400e80090b0a 0x7400480030063 0xfc0898030807f 0x17c3dd40318022))) (q (q (w 0xc3c387710fde 0x2400685851186 0xb40088031003a 0x2421d8024803b) (w 0x74008802d0062 0x3401586fd0013 0x1b7c1f4813e8023 0x313a00ec133063a)) (q (w 0x117408240259642 0x1d6c69387608057 0x1d5c2c380c2805b 0x1c32018c8630012) (w 0x53c678403f96e6 0x1d4c004875f0062 0x24343c740418012 0x26dc3b040438f0e))))) (q (q (q (q (w 0x2a43ad885b039e 0x1d24006874b0022 0x155406e80090082 0x10427680310012) (w 0x1d642c289388023 0x1d7c00487490022 0x5bc01840118012 0x24c004875f0022)) (q (w 0x1d440840118012 0x10a417084f08063 0x1324020c4f30856 0x108202bc56d009b) (w 0xb43a4405995de 0xb6004800d0e96 0x16e3ab8d3716e5 0x1d8402ec05f0ea1))) (q (q (w 0x1d5c2c381a080bf 0xea408440698012 0x218c02f805b00d2 0x1d24006874b0022) (w 0x24745e5405f8012 0x2eb415c810715ea 0x1614044833b1b7a 0x5a43b0835d0eb2)) (q (w 0x1c6c57e897880e7 0x16140b48aa900e6 0x17402d40738eb2 0x1d4c02f876100e6) (w 0x24006874b0e92 0x44016801510c6 0x1d84044801c801b 0x2aa44bc87510e36)))) (q (q (q (w 0x1d5c2c3833b1a6e 0x5443180090e92 0x56034802d001a 0x5400688770079) (w 0x10ec024802d0022 0x440068015005a 0xce4004c0090126 0x461be8008801b)) (q (w 0x2200ac2c90011 0x1e74004401d8496 0xf60aa8008805b 0x22024c1530011) (w 0x245c004405b8702 0x17e2ba800880bb 0x22034c4e10011 0x3400b40739c36))) (q (q (w 0x266a08008802f 0x8a03fc00d05d9 0x124100400d801a 0x180c3fd4023807a) (w 0xda41c9403d8f82 0x1d2c09986df0ec2 0x21609e80d08093 0x6240c384eb1ac2)) (q (w 0x8d42a740878162 0x2ad40ad88808113 0x2464ed80b10e4a 0x2f7204ac45509f1) (w 0x5e058887f002e 0x1e343a584a700e1 0x28f403140718162 0xaf418683028133)))))) (q (q (q (q (q (w 0x1e3c00780c08137 0x1b32007c0630bfe 0x214c36640a19a3e 0x8618a80208153) (w 0x132432483671661 0x51c07580bb08d2 0x61c0c48b7d0136 0x1f9c2de80210f72)) (q (w 0x36f42c387310fa6 0x2f406c86708043 0x3943668e8f0566 0x27c435482b90162) (w 0x1e434b8cb7060e 0x8403a828304fe 0x1e1465783150436 0x2bf42c38aad0fca))) (q (q (w 0x26428980091b7a 0x1146de803f0022 0x26e6de83351b7a 0x109c21d843f12c5) (w 0x2de03a84230157 0x2860c480eb0141 0x2e603c8d3b0d51 0x36f45b98caf0142)) (q (w 0x144c04c809b0012 0x26c6de803e8137 0x36f40228dbd066a 0x95c3c182a28137) (w 0x249c4c3838d043e 0x108c1db80908143 0x28403a843f0276 0x442ad8539011e)))) (q (q (q (w 0x7bc18380070b12 0x25c07d8309057a 0x31604982111b7a 0x39cc0cf81a50175) (w 0x71c00880c98f0a 0x28204cc09b0132 0x1624008855b011e 0x36f404c803e811f)) (q (w 0x2d744e84099947a 0x17fc11e80c1009e 0x1b341948024809f 0x2642898aad13e2) (w 0x4403187850e1a 0x172c6a180a8804b 0x144c13f8aad0096 0x36f4012833b051e))) (q (q (w 0x9638680630132 0x1e140128d190fc9 0x9fc010409b8022 0x36f404d82950676) (w 0x443c2870d00c6 0xb0a010c0250fca 0x2dcc010402581e2 0x866de80451b7a)) (q (w 0x9613d8025052d 0x28f46de80210669 0xfa459d81148043 0x249c11c81810ad2) (w 0x25c28980c90cc6 0x440498dbd007e 0x84008804f0042 0xc8a022cdbd0b56))))) (q (q (q (q (w 0x9442d86670f4a 0xe3410f81ef011e 0x3142f38cb70612 0x36f407d80c90422) (w 0x44049809705b2 0xfc04c80210332 0x846de8011009e 0x440074025808a)) (q (w 0x3a94007c0250042 0x394414b80468043 0xacc3388023015a 0x1e435486dd0162) (w 0x144c49182d90042 0x443c287d30e62 0x2ea010c00f0272 0x61425080eb14b2))) (q (q (w 0x10fc21087b907d2 0x1e405c86a90fca 0x846578ea500ea 0x2400887e70f0a) (w 0x2dcc00781390a26 0x866de803f1b7a 0x1284261894b0ea5 0x10843a883e9097e)) (q (w 0x1a6421f818700ea 0x1d843a585870906 0x1c643aa87570dfa 0x4400781390042) (w 0x16ac51e8dbd128a 0x7d40c4400f9b7a 0x2a8414183068043 0x1d6a011c5df122a)))) (q (q (q (w 0x1fd2022c0b11652 0x3a023ca3d133a 0x3cc46a404f82d2 0x43e586730992) (w 0x177c6aa81431592 0x3ec39c807d00f6 0x3ec0c287bd08aa 0x16043d381690162)) (q (w 0x84023851f0962 0x39f410b4001801e 0xf4c242839b0772 0x2c400c8091156a) (w 0x86010800e8033 0x11543e188b10efd 0x13c1db80b10926 0x177c2cf8183016e))) (q (q (w 0x8403c800f0002 0x101421f86b2808f 0x10fc12c40638b12 0x1b434e808f80d6) (w 0x1a8c04786c680db 0x34ec29888d48133 0x26e364868f0992 0x26c0358a5f0011)) (q (w 0x1b44f8809908aa 0x21dc29e822100c6 0x1fea031c0b1147a 0x1b63c787d11b12) (w 0x1dfc3c08d6d0f19 0x1ed46c487c08133 0x10841f48b3e8137 0x28603c80750156)))))))) (q (q (q (q (q (q (w 0x11540508d191679 0x1b603680990136 0x1a7451581d90dc5 0x3594351409b8efe) (w 0x26c01181df056e 0x3ec031806d10b6 0x11c13f804f0162 0x451e802100f2)) (q (w 0x3042010c011001e 0x177c00c404791f6 0x1f403d80b101f6 0x8c0ef80768033) (w 0x1e400c885b0136 0x181c2ef851f0312 0x2c407d800110c2 0x3c01085151616))) (q (q (w 0x31dc4ce40018022 0x1c44000800f0e2e 0xfa460140198002 0x86035801d14de) (w 0x235438a80b50d6e 0x1c5c3848abf1ada 0x1c1422a8019001e 0x8e0008707009e)) (q (w 0x18e38089331199 0x18c42f880107a9 0x1fdc35b8b5d0db2 0x8c43b88f90e2a) (w 0x1c5c00c804f0e0a 0x1c5c2d68001001e 0x1a62000c5df0002 0x5a402240198906)))) (q (q (q (w 0x400787610bfe 0x2d401086bc8047 0x35b422a88d50ebe 0x1d843a987510992) (w 0x252010c1690162 0x252c36f87510986 0x1d842ff80210266 0x1d62010c1690162)) (q (w 0x2c401180210d06 0x3c00086fd02d2 0x3e1f980728003 0x1e02010c0990f1d) (w 0x25c2ee800700e2 0x1d41f484248047 0x292022c18b0982 0x404b85dd14f2))) (q (q (w 0x18e008804f947a 0x16043c481a50255 0x18e03180010232 0x1ae24983b70089) (w 0x32a031c01100c5 0x32dc0a38143041e 0xf4c73e8315008a 0x24447f8023076e)) (q (w 0x28f46a685dd000e 0x25c04980fb08aa 0x156c4b5808f0a3e 0x8e0008063022a) (w 0x28f408a845500d5 0x24c01280fb0272 0x401180970bba 0x40cc885b00c6))))) (q (q (q (q (w 0x1c5a011c01100c6 0x19a012c0230bfe 0x1c5425385dd1266 0x13c26f896b011e) (w 0x8c3848001012e 0x404b85dd007e 0x244a01fc0250046 0x8c00080970bba)) (q (w 0x66401f808b004a 0x600880230002 0x1aca011c4d318d1 0x9675f83911706) (w 0x584000c05b0001 0xa6c0178698807f 0x9cc19d402f851e 0x13e017810c808b))) (q (q (w 0xcea031c90d0e2d 0x178c00640679672 0x1b043a5878501d6 0x2b4c3bf406b8e02) (w 0x1b043c4878110f2 0x1aa036c0b10e02 0x39843af406b8002 0x366a038c6bd0eb6)) (q (w 0x26ba039c265149a 0x1d4a039c07304e6 0x1af43ad875115a6 0x29b404087bc80ef) (w 0x36c36887d70e72 0x1b403b80730b02 0x5c0588c3b02c2 0x6ca036c00102d2)))) (q (q (q (w 0x5a400b806d1182 0x10ec03a805880db 0x30bc00940598312 0x1cd43ea87590f76) (w 0xcec2c288c30d9e 0x5a44248cc50616 0x312429e80590002 0xcea009c0011092)) (q (w 0x312400980598236 0x21240b48301002e 0x1ac009c00100da 0x1de00686cc80db) (w 0x29e203dc0010c82 0x2063a887610c06 0x3004083407b80f6 0x204405e808b88b2))) (q (q (w 0x330c03a86a9011f 0x46f885e311ba 0x1a6403a808e8123 0x2560008cc30312) (w 0x403a808f1351 0x1ec0488094811f 0x1160758044812b 0x1c643aa808f0015)) (q (w 0x6a04cc095008a 0x3ac38c8755011e 0xa7404a80991be2 0x4c401806d017e) (w 0x30f46048a78812b 0x12d204ac0bf012a 0x2663ad86d10626 0x1ec35b88e70df9)))))) (q (q (q (w 0xc0469b8099053a 0x124026875280f7 0x1d542b6829d0002 0x35146f88ceb149a) (w 0x25462482191bfe 0x179c036807b017e 0x41c025404d8026 0x3a3c147802d16ca)) (q (w 0x37744f882b3087e 0x1dc661833b0002 0x32ba03bc0450002 0x2e4354807b9262) (w 0x40c4800d1986 0x144402e8815008a 0x2d7a03bc00100ee 0x402e88151262))) (q (q (w 0xb4015802e812b 0x23c747801b0e36 0xacc69d80950a22 0x1c643aa84830d32) (w 0x242015c00100ee 0x1ea017cdf101d6 0xbc288805d102a 0x3ac6618ce51a76)) (q (w 0xbe0008df10bc6 0x1d54045808f009d 0x134036802b005e 0x252027c0010026) (w 0x120c67240779a76 0x1d54027851100ee 0x134015802f0e32 0x15c01300da)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,128657893744673),(3,1761313),(4,132506923581613),(5,34155844045680685720264718),(6,35667518000181366768263190),(7,15772434571),(8,193),(9,9187518985785000001568),(10,12148170866),(11,963875883977728032),(12,356559980463870499880037515295),(13,272377034186566947265375887374),(14,15772000427),(15,596756922666741215356690808864),(16,9150593972435423854624),(17,4612194984015662948381),(18,702640711069532192),(19,14430142668),(20,581901339631721300074712416320),(21,616559126411185039833762627615),(22,98415552807026),(24,129206374768655),(25,9187537018878025859186),(27,8486511185786645037089),(29,1040418383529361438),(30,16644006008),(31,15772475617),(32,20771662185251024001714594189012598816),(33,128655746318400),(34,5608341683640564178967),(35,5030616995676350311238299594129439),(36,1013415472898900000),(37,1121528812595151024),(38,9187559518181646336032),(40,1058432782038843422),(41,507612241893141447603477659787),(42,1121523862712033394),(43,20771662185251024001710090589385220128),(44,711635819253612574),(45,159),(46,136904365744242),(47,129206375235757),(48,4766938221730504733202942062174230),(49,86869338316830),(50,128650780196928),(51,128650780196918),(52,1085496714423672977),(53,8486367051906468544544),(54,9187343326707431505952),(56,9150666008037752750112),(57,72541157518561391717834784),(59,9187564040476796526646),(63,2393606609856020066349125359288326),(64,7919771702),(65,33550089818751115611807766),(66,1013359947561558043),(67,1013427566050271246),(68,1080992019110232201),(69,9187446939735834165362),(73,442401),(75,704545),(78,7919747126),(79,9187564043222757023858),(82,8855446067260836151329),(87,1058464124160835726),(88,1753174),(89,67077793308727),(95,16107888752),(97,136354877882478),(99,529902114440249911282972655761),(115,123707944321057),(124,8670983142767215100018),(128,118211191423090),(131,1121514519010885746),(135,1121528812058116210),(136,105563720712225),(141,86869069914142),(142,9150643533478379274354),(153,15100780598),(171,118207768846450),(174,15101231313),(176,129208120254578),(180,1892567),(185,16644890743),(186,69820004526785198222139414),(194,17594266632214),(196,17594266599438),(205,968354193495605367),(217,15704440942),(230,594280735781251940540660047889),(245,136903493353586),(251,1116972981198831730),(272,1121528814138736845),(287,15052993577442018517068),(298,9187564043226246914162),(306,67078129041473),(312,1058456975187476648),(313,10201554968),(335,614090799536262534418621792287),(345,132505580740743),(346,594274090083926924079702065292),(347,15100780697),(380,72541378996576721530257438),(381,4390617853758443618327),(384,117658348617751),(413,8188248174),(437,124258908258418),(439,74961665921275683389489184),(461,409845160357314579),(466,9150643533478043730034),(470,15705358454),(492,132506923409606),(496,118207768846459),(523,1080969474289303585),(540,131956495761519),(544,17594266599441),(546,72845344589573134576918664),(551,8486213909725110001694),(577,33249149680969713839235089),(614,941321048107474976),(623,1008911880251637793),(629,391843406298734606),(633,53332488618016),(647,129208120270962),(648,15705358563),(657,68727396483163),(668,136352327991353),(676,136905372598441),(680,15089589791725382131722),(745,1058472919313989746),(777,563017031416119388),(779,563017031415988284),(794,86869338341406),(816,116561789722766),(909,80273610948662),(917,80273610948698),(921,563003285842886688),(931,98967590600828),(957,1022381993511927846),(979,1080950781652107279),(1009,1058473471284658290),(1025,16108011631),(1026,124259109585010),(1032,129206374768782),(1034,1121520566459342962),(1038,8855473062466563088465),(1041,14430109831),(1042,14228791441),(1054,16644751479),(1055,16644882551),(1058,80274080784414),(1060,1121528814138876018),(1061,98968060395688),(1070,8634085138373972074527),(1072,1121528814071767266),(1075,80273610948732),(1081,9187564032779745624237),(1082,75264524655623512339390578),(1094,136350046019614),(1095,136352327721024),(1100,105563720744993),(1116,118211795427475),(1120,16108044399),(1121,128657893744736),(1143,9150621011626380943392),(1150,563012083009683516),(1154,1121528264047370354),(1166,16174973137),(1176,1121528812594897041),(1189,16175079644),(1214,1017931175476478066),(1216,563003285842821152),(1227,126456723071040),(1236,79168461332495),(1242,4353868500592926908441),(1266,963869287847886962),(1267,1117025214175879373),(1271,13960298631),(1272,292764215570325529),(1286,9150670557278186873032),(1296,1058473471284396146),(1311,35967941457989170121400337),(1313,123153222058080),(1333,8486367050806420357151),(1340,8188248177),(1349,136901345615986),(1354,67077592113207),(1365,8855446067260836511774),(1366,132506923581645),(1368,136904701657289),(1369,105561304514670),(1373,15100747921),(1403,131957099806838),(1405,17594266632209),(1410,126453501190160),(1413,15503999191),(1414,136904701190297),(1416,114362699333767),(1421,15101296852),(1436,15704481846),(1442,64878568759350),(1454,132506251927705),(1455,98967590600758),(1471,127007821758663),(1483,1053921485091233807),(1487,127008761233542),(1503,1053929182143037470),(1508,1049465171377447046),(1532,123709286514844),(1534,14832705692),(1540,10604208158),(1544,436884901741330463),(1545,14429659271),(1553,86867928915998),(1556,126458870554720),(1565,1058472916629209118),(1566,129203220439070),(1572,1917051),(1582,124806650757288),(1584,1035926881885814903),(1593,136347428249630),(1594,1040418382992457758),(1601,15705358447),(1605,495422349840211985),(1618,15436046438),(1623,1035926881885814886),(1626,15436046375),(1633,35736208457745),(1635,1007670),(1644,83568923762711),(1649,127007552839815),(1650,126453501845520),(1653,15436013658),(1661,132506923409578),(1662,7084198290483860209695),(1663,12885909568),(1675,8633553655887474974734),(1677,436884902009765920),(1679,136905372278937),(1691,15436791927),(1693,136905372278929),(1698,15436054647),(1700,1085466478256726161),(1701,544997681681326112),(1733,64986551913254707258335368),(1741,16107135088),(1742,7932807100959110078600),(1746,8855473106449846951968),(1767,132506990280849),(1769,128653464657950),(1774,9664684048),(1778,86871888756860),(1786,98967590600794),(1791,128658296463466),(1808,644044985431482393),(1832,1035913683047817277),(1863,132506922918027),(1885,409845160357371926),(1894,129758144364683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1bf43868c091529 0x2ba015c0130056 0x320c3ab86cd1c42 0x247401585870236) (w 0x13400980010116 0xec42ae80328057 0x1d402585970842 0x13ac69d843f051e)) (q (w 0x330c1398ddd13e2 0x3124110800104ca 0xbe69b80b104ca 0xbc2c380830d99) (w 0xbc08d8634805f 0xbe0008d370602 0x26d43a980850309 0xbc37e86bd0ea2))) (q (q (w 0xac05883011a6e 0x4e009804d00da 0xae00081750e95 0x1e1c03081610f01) (w 0x2c4015833b0b0a 0x223c3c6853902d2 0x43a580eb0026 0xae03587010d82)) (q (w 0x2dfa017c07300e1 0x40168b9f100a 0x54114884a8097 0xf244be87e30ba6) (w 0x2ab4002c04b000a 0x3c017804d8012 0x5a40d980010a1e 0x5ca017c02b0026)))) (q (q (q (w 0x20c3ac404f8026 0x132030c5850d9e 0xc04030850f001e 0x18942c0829f02d2) (w 0xac009804f005e 0x2234031402f8002 0x4009802f18ea 0x20fc0068ca4805f)) (q (w 0x13641f833b0002 0x4c017883f013a 0x33640228b44809f 0x4c017883f009e) (w 0x13e6248264808b 0x1d5c36680eb0105 0xbc01580450b0e 0x11600080588057))) (q (q (w 0xbc41f802b1812 0x4402d81110026 0x36000800c8027 0xca015c3e50111) (w 0x4c2878ab1161a 0x1334057402f8002 0x4014878f0efe 0x1e43308ddc80b3)) (q (w 0x29e465a828b00ea 0x2fc4018059053a 0x66a02cc02707da 0x39444f78ecd1b3a) (w 0x346c213881d0ad6 0x132414e84f30082 0x178c67587850fa6 0x179c02c86231a8a))))) (q (q (q (q (w 0x401383ed017e 0xc435240618026 0x1f1439681cd0016 0x367438d400b8f02) (w 0x27bc76686990dbe 0x109c216856b06d2 0xa7427980411a36 0x33ac3aa874b0992)) (q (w 0x16403086231a8a 0xac05f85e70016 0x17c13883310bf6 0x241401383ed1516) (w 0x2e01780130002 0xbe46c588451021 0x2c3848c231556 0x9c419885fb0056))) (q (q (w 0x241401383ed00be 0xbc00080131516 0xae07d800c8017 0x2f22018c74b0f0a) (w 0xed421185fb1622 0x37740f58811104a 0x304464580750616 0x32d46cd829d0516)) (q (w 0x200c19d80011006 0x1d4c01587c68083 0x18d405880310082 0xbc401800b002e) (w 0x8fc0a385508017 0x6141cd81890852 0x1dfc07d89810e66 0x1d2c3c087890f1e)))) (q (q (q (w 0x142017c7210f06 0xbc05840419812 0x143c61d8b0b005f 0x352c01e40518002) (w 0x166005805114f2 0x17e3a9836f0ea1 0x166005816900b2 0x14402c8d9b053d)) (q (w 0x5cc0008c3b0016 0xac05840518016 0x1c4405f875b0fc2 0x148c3c7402b907e) (w 0x18640180598efe 0xf66a5803d0675 0x20fc0308803107e 0x144015883f0102))) (q (q (w 0x4424400b8016 0x1e3c2c385228057 0x1463c2877f132e 0x159c60983f30e55) (w 0x4c6fa801d0ae6 0x304c1f9886680c3 0x1d1c00e85730ace 0x347c1f080610c06)) (q (w 0x18600080131516 0xcea031c2a91b9d 0x41a030c00b00c2 0x304c01383f3005a) (w 0x742b98cfb0ace 0x1842c38caf003b 0x40098d1f1516 0x1aa2016c00b0056)))))) (q (q (q (q (q (w 0x27942b98063001a 0x43c19883291986 0xb4058822101f6 0x2c01580510026) (w 0x15cc031402d8002 0x1a64545854916be 0x161c4c08483084e 0x1d4c3a887570ec2)) (q (w 0x4c01687190eaa 0x4005802b00a2 0x400e8012805b 0x347c5458c61003b) (w 0x4c000802d1a6e 0x102016c00b0056 0x401680418236 0x2ab40078004805b))) (q (q (w 0x428780091616 0xedc3bd40058016 0x3940808aad07b2 0x32943128001009a) (w 0x2641f8cb5198e 0xacc05788b903ed 0x1aa403a843f1d1e 0x40098cc30312)) (q (w 0xebc506400f8b0e 0xcec00780e50202 0x2c02880090002 0x260168005107e) (w 0x17c07d800d11dd 0x1441f80090162 0x30f40224005805a 0x232002c0051812)))) (q (q (q (w 0x208c20681df1d9a 0x2c6c0138bf9015e 0x448282b702ba 0x3172004c013007e) (w 0x347c5fe8033003a 0x2a2c0048b5d1296 0x29aa004c0130002 0x3ec00682b71576)) (q (w 0xfc00480b1002e 0x2412004c0050026 0x77c5fc8503089a 0x1b7c09e8afb0d32) (w 0xfc00487510266 0x2600280130002 0x3401480e501f1 0x1d2c3c280310162))) (q (q (w 0x140008161107e 0x3aec348400b8012 0x4a007c4410d46 0x1ac200ec00102ae) (w 0xf405f40299a96 0x40b0883f0872 0x3940068a6a805b 0x252c55d89e70202)) (q (w 0x20fc009802d16ba 0x24005800102c2 0x2aec009402d800a 0x1e401487a68067) (w 0x2400580330312 0xb405880fb000a 0x2d7455d800e8017 0xb405880fb0016))))) (q (q (q (q (w 0x2aca005c0050026 0x1d5c2c387610c06 0x58441f800b0ea2 0x10400280010012) (w 0x33fc05940058002 0x1404b8093014a 0x2ab4671804a8013 0x143c004843f1d1e)) (q (w 0x2600284df0002 0x161c04b85e500b1 0x2401b80050126 0x16045214009800a) (w 0x24c04b85e5082e 0x2e0028009035a 0x35c063400f8056 0xe9408e836b12fa))) (q (q (w 0xa6000850f0026 0x288410a8e8f0095 0x35242a08039088a 0x1a401480151096) (w 0x4c287800f0016 0x444c80070332 0x290a003c00509be 0x6b404980970bca)) (q (w 0x1c01b85870012 0x179431a4007800a 0x46c00280970126 0x140738001000e) (w 0x27c1578c5c800b 0x14f402a886110ea 0xba003c0130002 0x5c132400982d2)))) (q (q (q (w 0x1462488c102d2 0x2e5c0c440098012 0x5c07d80070366 0x1400481690162) (w 0x2e4cb8042800f 0x97c01a80530335 0x4e415a80a70146 0x740c4818500ea)) (q (w 0xbec037801303a2 0x23f4013882506aa 0x178c01184c90dda 0x30a46758da51a8a) (w 0x205414e8a791bfe 0x2c6248001017e 0x343f0400b8a22 0x2c400b80fb14f2))) (q (q (w 0x140038c490016 0x364cb833a8017 0x3e00380050759 0x339200ac2fb0311) (w 0x21cc498828f147e 0x3c2f18caf123a 0x4c68f881500a2 0x1444005800100ba)) (q (w 0xc2005c005000e 0x2c058801704ca 0x140038c831892 0xcec0b48016800f) (w 0x1d642c28b390017 0x15c3b0400f800a 0x1d542f380010eb6 0x1614033401d8ea2))))))) (q (q (q (q (w 0x1dc00c40238eb2 0x144400e80231a6e 0x1d6459c8585001e 0x1c643aa874b0ea6) (w 0x2a003c005000e 0x1c000811b1ba6 0x178c5df400b800a 0x46c37e800b0e1a)) (q (w 0x1e0028001000e 0x1614461827f008d 0x8407d818904ca 0x1c0b480b1107a) (w 0x7a005c0051892 0x1d843a884c902d2 0x4004800b0ea6 0x1464180648013))) (q (q (w 0x13c0038009107e 0x2441f80051906 0x374c0224009800e 0x2400286fd18e6) (w 0x1442e4007800e 0x14001833b000e 0x1c04b80930bca 0x25c04985e5177e)) (q (w 0xe00280070006 0x2c2003c0051891 0x30a004c26519fa 0xcc001400b9906) (w 0x279412a8af6801f 0x2a2c5868169002e 0x1c00180050026 0x2e5c68b40178002)))) (q (q (q (w 0x20f400780090b0a 0x1400b81690162 0x1c0064009800e 0x3600280091906) (w 0x1a4436d80790035 0x185c28d8369070e 0xc2c2fb85bb0c26 0x2c6c0128de50986)) (q (w 0x1c0018013056e 0x2054006800f1906 0x1400485110002 0xa6c00a8048802f) (w 0x1fa00acce500f2 0x26a403e8b0501f6 0x5c058808700f2 0x4007800d002a))) (q (q (w 0x2a006c0090006 0x1c004800d000a 0x408d803a8013 0x2408d86fd089e) (w 0xcea000c001000e 0x230404985e5000e 0xc009889916ba 0x16c0008097000a)) (w 0x22 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h91 h95 h97 h103 h108 h109 h114 h126 h184
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z903 82),(R u98 Z1936 98),(R u63 Z3126 63)⟩,⟨(R u103 Z330 103),(R u23 Z1142 23),(R u98 Z2163 98),Z3800⟩,⟨Z542,(R (R Z1362 u31 31) u155 155),(R (R Z2485 u111 111) u128 128),Z3966⟩,⟨Z726,(R u127 (R u95 Z1595 95) 127),(R u63 (R u23 Z2815 23) 63),Z4070⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z985 18),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u63 Z3235 63)⟩,⟨Z400,Z1202,(R (R Z2222 u111 111) u123 123),Z3907⟩,⟨Z593,Z1413,Z2613,Z3987⟩,⟨Z781,(R u95 Z1640 95),(R Z2933 u185 185),(R Z4101 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),(R u23 Z1037 23),Z2051,(R u63 Z3273 63)⟩,⟨(R u65 Z441 65),Z1248,(R Z2302 u173 173),Z3925⟩,⟨Z630,Z1466,Z2680,Z4013⟩,⟨Z797,Z1780,Z2978,(R Z4131 u109 109)⟩⟩,⟨⟨Z244,(R u82 Z1107 82),(R (R Z2111 u97 97) u109 109),Z3547⟩,⟨(R Z509 u66 66),(R u18 Z1306 18),(R u63 Z2385 63),Z3945⟩,⟨(R Z670 u109 109),Z1509,(R (R Z2747 u119 119) u125 125),(R (R Z4049 u91 91) u126 126)⟩,⟨Z822,(R u98 Z1837 98),(R u63 Z3035 63),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1943 98),(R u63 Z3136 63)⟩,⟨(R u103 Z341 103),(R (R (R u23 Z1153 23) u31 31) u151 151),Z2180,Z3854⟩,⟨Z551,(R (R Z1367 u31 31) u155 155),Z2499,Z3972⟩,⟨(R (R Z749 u31 31) u143 143),Z1618,Z2859,Z4075⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1000 82),Z2025,(R u63 Z3241 63)⟩,⟨Z404,Z1224,Z2230,Z3912⟩,⟨Z605,Z1436,(R Z2620 u179 179),(R Z3997 u109 109)⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),Z2946,Z4118⟩⟩,⟨⟨(R u1 Z207 1),Z1057,Z2055,Z3319⟩,⟨(R u65 Z449 65),Z1268,Z2332,Z3931⟩,⟨Z634,(R (R Z1471 u31 31) u157 157),Z2691,(R Z4034 u91 91)⟩,⟨Z808,(R u103 Z1791 103),Z3001,Z4136⟩⟩,⟨⟨Z281,(R u82 Z1114 82),Z2117,Z3613⟩,⟨Z517,(R u82 Z1322 82),(R u63 Z2398 63),(R Z3951 u109 109)⟩,⟨Z702,Z1516,(R (R Z2752 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨Z827,Z1852,Z3081,Z4158⟩⟩⟩,⟨⟨⟨Z88,(R u23 Z935 23),(R u98 Z1950 98),(R u63 Z3140 63)⟩,⟨(R Z377 u136 136),(R u23 Z1184 23),(R Z2195 u171 171),Z3896⟩,⟨(R Z562 u91 91),Z1399,(R (R Z2537 u97 97) u114 114),Z3977⟩,⟨(R u95 Z758 95),(R (R Z1629 u31 31) u160 160),Z2904,Z4081⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1010 82),(R u103 Z2040 103),(R u63 Z3265 63)⟩,⟨(R u1 Z417 1),Z1228,Z2236,Z3916⟩,⟨(R Z614 u108 108),Z1440,(R (R Z2642 u119 119) u123 123),Z4005⟩,⟨Z789,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z4122⟩⟩,⟨⟨(R u65 Z226 65),(R Z1070 u87 87),Z2064,Z3412⟩,⟨Z459,(R Z1283 u91 91),Z2343,Z3936⟩,⟨Z646,(R u95 Z1485 95),(R Z2697 u114 114),(R (R Z4040 u91 91) u109 109)⟩,⟨Z814,(R u34 Z1800 34),(R (R Z3017 u114 114) u126 126),(R Z4140 u126 126)⟩⟩,⟨⟨Z293,(R u82 Z1121 82),(R u34 Z2128 34),Z3642⟩,⟨Z524,(R u82 Z1329 82),(R Z2458 u176 176),Z3957⟩,⟨Z715,Z1532,Z2782,Z4060⟩,⟨(R u18 (R u1 Z840 1) 18),Z1888,Z3112,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z969 u87 87) u91 91),(R u103 Z1991 103),(R Z3201 u190 190)⟩,⟨Z387,(R u23 Z1189 23),(R (R Z2218 u108 108) u111 111),(R Z3901 u91 91)⟩,⟨Z571,Z1404,(R u34 (R u18 Z2557 18) 34),(R Z3983 u91 91)⟩,⟨Z777,(R u95 Z1634 95),(R (R Z2910 u119 119) u128 128),Z4093⟩⟩,⟨⟨Z184,Z1023,(R u103 Z2044 103),(R u63 Z3269 63)⟩,⟨(R u1 Z424 1),Z1235,Z2283,Z3920⟩,⟨Z618,Z1447,Z2652,Z4009⟩,⟨Z793,(R Z1769 u39 39),(R (R Z2964 u123 123) u125 125),(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1081 18),Z2093,Z3496⟩,⟨Z489,Z1288,(R (R Z2376 u109 109) u126 126),Z3940⟩,⟨Z658,Z1502,(R Z2722 u181 181),(R Z4045 u91 91)⟩,⟨Z818,(R u34 Z1812 34),(R u63 Z3025 63),Z4147⟩⟩,⟨⟨(R u23 Z308 23),(R u23 Z1133 23),(R u98 Z2151 98),Z3706⟩,⟨Z530,Z1350,Z2476,Z3961⟩,⟨Z721,(R Z1548 u126 126),(R (R Z2804 u114 114) u126 126),(R Z4064 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1912 34),(R (R Z3121 u108 108) u123 123),(R Z4166 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z906 82),(R u98 Z1937 98),(R u63 Z3127 63)⟩,⟨Z331,(R u23 Z1148 23),Z2170,Z3816⟩,⟨Z543,(R (R Z1363 u31 31) u155 155),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3967⟩,⟨Z735,(R u95 (R (R Z1600 u87 87) u91 91) 95),(R u63 Z2817 63),Z4071⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z997 82),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u63 Z3237 63)⟩,⟨Z401,Z1208,Z2224,(R Z3908 u109 109)⟩,⟨Z594,Z1420,(R Z2615 u179 179),Z3988⟩,⟨Z782,(R Z1658 u128 128),(R Z2934 u185 185),(R Z4114 u109 109)⟩⟩,⟨⟨Z194,(R u23 Z1038 23),Z2052,(R u63 Z3274 63)⟩,⟨(R u65 Z443 65),Z1251,Z2329,Z3926⟩,⟨Z631,Z1467,Z2681,Z4014⟩,⟨Z804,Z1781,Z2989,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨Z247,(R u82 Z1108 82),(R (R Z2112 u97 97) u109 109),Z3553⟩,⟨(R Z510 u66 66),(R Z1311 u154 154),(R u63 Z2388 63),Z3946⟩,⟨Z671,Z1510,(R (R Z2748 u119 119) u125 125),Z4050⟩,⟨Z823,(R u98 Z1838 98),(R u63 Z3036 63),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z917,(R u98 Z1944 98),(R u63 Z3137 63)⟩,⟨(R u103 Z344 103),(R (R (R u23 Z1154 23) u31 31) u151 151),Z2186,Z3866⟩,⟨Z556,Z1394,Z2511,Z3973⟩,⟨(R (R Z750 u31 31) u143 143),Z1620,Z2869,Z4076⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1007 82),Z2028,(R u63 Z3242 63)⟩,⟨Z405,Z1225,Z2231,Z3913⟩,⟨Z608,Z1437,Z2623,(R Z3998 u109 109)⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),Z2947,Z4119⟩⟩,⟨⟨(R u1 Z211 1),Z1058,Z2056,Z3325⟩,⟨(R u65 Z450 65),Z1271,Z2333,Z3932⟩,⟨Z637,(R (R Z1473 u31 31) u157 157),Z2692,(R Z4035 u91 91)⟩,⟨Z810,Z1792,Z3007,Z4137⟩⟩,⟨⟨Z282,(R u82 Z1115 82),(R u34 Z2119 34),Z3632⟩,⟨Z518,(R u82 Z1323 82),(R u63 Z2401 63),Z3952⟩,⟨Z703,Z1527,Z2753,Z4056⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1875 u39 39),(R Z3093 u188 188),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z941,Z1955,(R Z3198 u190 190)⟩,⟨Z380,(R u23 Z1186 23),(R Z2196 u171 171),Z3897⟩,⟨(R Z563 u91 91),Z1400,(R (R Z2538 u97 97) u114 114),Z3978⟩,⟨(R u95 Z762 95),(R (R Z1630 u31 31) u160 160),(R (R Z2906 u119 119) u128 128),(R Z4083 u109 109)⟩⟩,⟨⟨Z139,(R u82 Z1011 82),(R u103 Z2041 103),(R u63 Z3266 63)⟩,⟨(R u1 Z420 1),(R Z1229 u87 87),Z2240,(R Z3917 u126 126)⟩,⟨(R Z615 u108 108),(R Z1441 u91 91),(R (R Z2645 u119 119) u123 123),Z4006⟩,⟨Z790,(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1072 u87 87),Z2070,Z3488⟩,⟨(R Z484 u2 2),(R Z1285 u91 91),Z2345,Z3937⟩,⟨Z650,(R Z1498 u125 125),(R Z2699 u114 114),(R Z4041 u91 91)⟩,⟨Z815,(R u34 Z1801 34),(R u63 Z3019 63),Z4141⟩⟩,⟨⟨(R Z296 u66 66),Z1126,(R u34 Z2131 34),Z3644⟩,⟨Z525,(R u82 Z1332 82),(R Z2459 u176 176),Z3958⟩,⟨Z718,Z1534,Z2783,Z4061⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1894 103),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z970,(R u103 Z1997 103),(R u63 Z3232 63)⟩,⟨Z391,(R u23 Z1190 23),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3902⟩,⟨(R Z588 u140 140),Z1407,(R u34 (R u18 Z2560 18) 34),(R Z3984 u91 91)⟩,⟨Z778,(R u95 Z1635 95),(R Z2911 u128 128),Z4095⟩⟩,⟨⟨Z185,(R u23 Z1025 23),(R u103 Z2045 103),(R u63 Z3270 63)⟩,⟨(R u65 Z434 65),Z1236,(R Z2297 u173 173),Z3921⟩,⟨Z621,Z1452,Z2673,Z4010⟩,⟨Z794,(R u103 Z1777 103),Z2965,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1087 18),Z2094,Z3498⟩,⟨Z497,(R u18 Z1290 18),(R Z2377 u109 109),Z3941⟩,⟨(R Z667 u109 109),Z1503,(R Z2726 u181 181),(R Z4046 u91 91)⟩,⟨Z819,(R u98 Z1826 98),(R u63 Z3029 63),Z4149⟩⟩,⟨⟨(R u23 Z314 23),(R u23 Z1135 23),(R u98 Z2152 98),Z3756⟩,⟨Z531,Z1351,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3962⟩,⟨Z722,(R Z1551 u126 126),(R (R Z2805 u114 114) u126 126),Z4065⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4167 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z907 82),(R u98 Z1938 98),(R u63 Z3128 63)⟩,⟨(R u103 Z333 103),(R (R (R u23 Z1150 23) u31 31) u151 151),Z2172,Z3848⟩,⟨Z545,(R (R Z1364 u31 31) u155 155),(R (R Z2487 u108 108) u128 128),Z3970⟩,⟨(R (R Z747 u31 31) u143 143),Z1606,(R u63 (R u23 Z2821 23) 63),Z4073⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z998 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R u63 Z3238 63)⟩,⟨Z402,Z1222,Z2228,Z3909⟩,⟨Z597,Z1432,(R Z2616 u179 179),Z3995⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),(R Z2935 u185 185),Z4115⟩⟩,⟨⟨(R u1 Z205 1),(R u23 Z1039 23),Z2053,Z3317⟩,⟨(R u65 Z446 65),Z1260,Z2330,Z3929⟩,⟨Z632,(R (R Z1469 u31 31) u157 157),Z2682,(R Z4015 u126 126)⟩,⟨Z805,(R u103 Z1789 103),Z2994,Z4133⟩⟩,⟨⟨Z275,(R u82 Z1109 82),(R (R Z2115 u97 97) u109 109),Z3560⟩,⟨Z512,(R u82 Z1316 82),(R u63 Z2392 63),Z3947⟩,⟨(R Z694 u142 142),Z1513,(R Z2749 u119 119),Z4051⟩,⟨Z824,(R u98 Z1841 98),(R u63 Z3037 63),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u23 Z922 23),(R u98 Z1948 98),(R u63 Z3138 63)⟩,⟨(R Z347 u87 87),(R (R (R u23 Z1155 23) u31 31) u151 151),(R Z2191 u171 171),Z3868⟩,⟨(R Z559 u91 91),Z1395,Z2513,Z3975⟩,⟨Z755,Z1623,Z2897,Z4077⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1008 82),Z2031,(R u63 Z3244 63)⟩,⟨Z406,Z1226,Z2233,Z3914⟩,⟨Z612,Z1438,Z2624,Z3999⟩,⟨Z787,(R u34 (R Z1729 u2 2) 34),Z2948,Z4120⟩⟩,⟨⟨(R u65 Z221 65),Z1059,Z2057,Z3327⟩,⟨(R u65 Z452 65),Z1280,Z2337,Z3934⟩,⟨Z638,Z1478,Z2693,(R Z4036 u91 91)⟩,⟨Z812,(R Z1796 u97 97),(R (R Z3012 u114 114) u126 126),Z4138⟩⟩,⟨⟨Z287,(R u82 Z1119 82),(R u34 Z2122 34),Z3639⟩,⟨Z519,(R u82 Z1325 82),Z2435,Z3955⟩,⟨Z705,Z1528,Z2755,Z4057⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1881 103),(R Z3094 u188 188),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z953,(R u103 Z1985 103),(R Z3199 u190 190)⟩,⟨Z382,(R u23 Z1187 23),Z2211,Z3898⟩,⟨(R Z564 u91 91),Z1401,(R (R Z2539 u97 97) u114 114),Z3979⟩,⟨(R u95 Z767 95),(R (R Z1631 u31 31) u160 160),(R (R Z2907 u119 119) u128 128),Z4085⟩⟩,⟨⟨Z172,(R u82 Z1012 82),(R u103 Z2042 103),(R u63 Z3267 63)⟩,⟨(R u1 Z421 1),(R Z1230 u87 87),Z2241,Z3918⟩,⟨(R Z616 u108 108),(R Z1442 u91 91),(R (R Z2646 u119 119) u123 123),Z4007⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2961 u123 123) u125 125),(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1076,Z2076,Z3491⟩,⟨Z486,Z1286,Z2368,Z3938⟩,⟨Z652,Z1500,Z2700,(R Z4042 u91 91)⟩,⟨Z816,(R u34 Z1802 34),(R u63 Z3023 63),Z4143⟩⟩,⟨⟨Z300,(R u23 Z1130 23),(R u34 Z2135 34),Z3651⟩,⟨Z528,(R u82 Z1334 82),(R Z2460 u176 176),Z3959⟩,⟨Z719,Z1538,Z2789,Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1903 u97 97) u109 109),(R (R Z3119 u123 123) u128 128),(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z972 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3233 63)⟩,⟨Z395,(R u23 Z1191 23),(R (R Z2220 u108 108) u123 123),Z3903⟩,⟨(R Z590 u140 140),Z1411,(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨Z779,(R u95 Z1637 95),Z2912,Z4097⟩⟩,⟨⟨(R Z188 u66 66),(R u23 Z1027 23),(R u103 Z2046 103),(R u63 Z3271 63)⟩,⟨(R u65 Z437 65),Z1239,(R Z2299 u173 173),(R Z3923 u91 91)⟩,⟨Z622,Z1455,Z2678,Z4011⟩,⟨Z795,(R u103 Z1778 103),Z2966,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1094 18),Z2100,Z3517⟩,⟨Z498,(R u18 Z1299 18),(R (R Z2380 u109 109) u126 126),Z3942⟩,⟨(R Z668 u109 109),Z1504,Z2732,(R Z4047 u91 91)⟩,⟨Z820,(R u98 Z1828 98),(R u63 Z3030 63),(R Z4151 u126 126)⟩⟩,⟨⟨(R u23 Z317 23),(R u23 Z1136 23),(R u98 Z2160 98),Z3765⟩,⟨Z532,Z1356,(R (R Z2483 u108 108) u111 111),(R Z3964 u91 91)⟩,⟨Z723,(R u127 (R u95 Z1583 95) 127),(R u63 Z2808 63),Z4068⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),(R (R Z3123 u108 108) u128 128),(R u82 Z901 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z910 82),(R u98 Z1942 98),(R u63 Z3135 63)⟩,⟨(R u103 Z335 103),(R (R (R u23 Z1151 23) u31 31) u151 151),Z2174,Z3849⟩,⟨Z547,(R (R Z1366 u31 31) u155 155),Z2488,(R Z3971 u109 109)⟩,⟨(R (R Z748 u31 31) u143 143),Z1617,(R u63 (R u23 Z2824 23) 63),Z4074⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z999 82),Z2011,(R u63 Z3239 63)⟩,⟨Z403,Z1223,Z2229,Z3910⟩,⟨Z599,Z1433,(R Z2619 u179 179),Z3996⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),(R Z2938 u185 185),Z4116⟩⟩,⟨⟨(R u1 Z206 1),Z1048,Z2054,Z3318⟩,⟨(R u65 Z447 65),Z1267,Z2331,(R Z3930 u109 109)⟩,⟨Z633,(R (R Z1470 u31 31) u157 157),Z2690,(R Z4016 u126 126)⟩,⟨Z807,(R u103 Z1790 103),Z2995,Z4135⟩⟩,⟨⟨Z277,(R u82 Z1113 82),(R (R Z2116 u97 97) u109 109),Z3586⟩,⟨Z513,(R u82 Z1319 82),(R u63 Z2394 63),Z3950⟩,⟨(R Z695 u142 142),Z1515,(R (R Z2750 u119 119) u125 125),Z4054⟩,⟨Z825,(R Z1850 u108 108),Z3071,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u23 Z934 23),(R u98 Z1949 98),(R u63 Z3139 63)⟩,⟨Z353,Z1182,(R Z2193 u171 171),Z3895⟩,⟨(R Z561 u91 91),Z1398,Z2525,Z3976⟩,⟨(R u95 Z756 95),(R (R Z1628 u31 31) u160 160),Z2898,(R Z4078 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1009 82),(R u103 Z2039 103),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨(R u1 Z411 1),Z1227,Z2235,Z3915⟩,⟨(R Z613 u108 108),Z1439,(R (R Z2641 u119 119) u123 123),Z4000⟩,⟨Z788,(R u98 Z1735 98),Z2958,Z4121⟩⟩,⟨⟨(R u65 Z225 65),Z1069,Z2063,Z3328⟩,⟨Z455,(R Z1282 u91 91),Z2339,Z3935⟩,⟨Z645,(R u95 Z1484 95),(R Z2696 u114 114),(R Z4039 u91 91)⟩,⟨Z813,Z1799,(R (R Z3016 u114 114) u126 126),Z4139⟩⟩,⟨⟨Z288,(R u82 Z1120 82),(R u34 Z2125 34),Z3641⟩,⟨Z522,(R u82 Z1328 82),(R Z2456 u176 176),Z3956⟩,⟨Z714,Z1529,Z2776,Z4059⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1882 103),(R Z3096 u188 188),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z964 u87 87) u91 91),(R u103 Z1988 103),(R Z3200 u190 190)⟩,⟨Z385,(R u23 Z1188 23),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3899⟩,⟨Z565,Z1403,(R u34 (R u18 Z2551 18) 34),(R Z3980 u126 126)⟩,⟨(R Z772 u111 111),(R u95 Z1633 95),(R (R Z2909 u119 119) u128 128),Z4091⟩⟩,⟨⟨Z176,Z1021,(R u103 Z2043 103),(R u63 Z3268 63)⟩,⟨(R u1 Z423 1),(R Z1231 u87 87),Z2242,Z3919⟩,⟨(R Z617 u108 108),(R Z1444 u91 91),Z2647,Z4008⟩,⟨Z792,Z1746,(R Z2962 u123 123),(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),Z2086,Z3495⟩,⟨Z488,(R Z1287 u91 91),Z2370,(R Z3939 u126 126)⟩,⟨Z656,Z1501,Z2703,(R Z4044 u91 91)⟩,⟨Z817,(R u34 Z1810 34),(R u63 Z3024 63),Z4145⟩⟩,⟨⟨Z305,(R u23 Z1132 23),(R u98 Z2148 98),Z3670⟩,⟨Z529,Z1337,(R Z2461 u176 176),(R Z3960 u126 126)⟩,⟨Z720,Z1540,Z2795,Z4063⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z981 18),(R (R u103 Z2006 103) u111 111),(R u63 Z3234 63)⟩,⟨Z398,(R u23 Z1192 23),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3904⟩,⟨Z592,Z1412,Z2594,Z3986⟩,⟨Z780,(R u95 Z1638 95),Z2922,Z4099⟩⟩,⟨⟨(R Z190 u66 66),Z1032,(R u103 Z2047 103),(R u63 Z3272 63)⟩,⟨(R u65 Z440 65),Z1247,(R Z2300 u173 173),Z3924⟩,⟨Z628,Z1464,Z2679,Z4012⟩,⟨Z796,(R u103 Z1779 103),Z2977,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1103 82),Z2106,Z3524⟩,⟨Z504,(R u18 Z1303 18),(R Z2381 u126 126),(R Z3944 u91 91)⟩,⟨(R Z669 u109 109),Z1507,Z2736,(R Z4048 u91 91)⟩,⟨Z821,(R u98 Z1829 98),(R u63 Z3031 63),Z4153⟩⟩,⟨⟨Z328,(R u23 Z1139 23),(R u98 Z2161 98),Z3774⟩,⟨Z539,Z1361,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3965⟩,⟨Z724,(R u127 (R u95 Z1589 95) 127),(R u63 Z2811 63),(R Z4069 u109 109)⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R u63 Z3125 63),(R u82 Z902 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
